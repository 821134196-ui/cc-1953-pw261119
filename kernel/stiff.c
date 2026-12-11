/*
 * stiff.c — sparse stiffness assembly kernel.
 *
 * Assembles two-node truss/bar elements from many vendors into one global
 * stiffness table (CSR, duplicates summed, exact cancellations dropped),
 * and publishes tables through a versioned store with atomic switch-over.
 *
 * Subcommands:
 *   stiff bench    <elements.txt> [parts]  assemble + one probe SpMV, print stats
 *   stiff publish  <dbdir> <elements.txt>  validate, build, atomic version switch
 *   stiff probe    <dbdir>                 read current version, one SpMV, checksum
 *   stiff selftest                         built-in self-checks
 *
 * Element file format (vendor-neutral text):
 *   TRUSS1 <num_nodes>
 *   E <a> <b> <k>        k: integer, decimal, or p/q rational
 *   ...
 *   END <num_E_lines> <fnv1a64_hex_of_all_E_line_bytes>
 *
 * The END trailer detects interrupted uploads: a truncated or corrupted
 * file has no valid trailer and is rejected, so queries keep pointing at
 * the previously published table.  An element referencing a node >=
 * num_nodes is reported with its line/byte position and the version
 * switch is refused.
 *
 * Local model of one element (local dof 0 = node a, local dof 1 = node b):
 *   K_local = [[ k, -k], [-k, k]]  on local dofs (0,1)
 *   g       = [a, b]               local-to-global directed map
 * Reversing the element (swapping a and b) moves the coefficients
 * accordingly and leaves the global bilinear form unchanged (proved in
 * Lean, see ../lean/Stiffness/Reversal.lean).
 */
#define _GNU_SOURCE
#define _POSIX_C_SOURCE 200809L

#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <time.h>
#include <unistd.h>

/* ------------------------------------------------------------------ */
/* Types                                                               */
/* ------------------------------------------------------------------ */

typedef struct {
    uint32_t a, b;   /* global node ids (local dofs 0 and 1) */
    double   k;      /* stiffness coefficient                */
} Elem;

typedef struct {
    uint32_t n_nodes;
    size_t   n_elems;
    Elem    *elems;
} ElemSet;

typedef struct {
    uint32_t  n;       /* global dofs              */
    uint64_t  nnz;     /* stored entries           */
    uint64_t *rowptr;  /* n+1                      */
    uint32_t *col;     /* nnz                      */
    double   *val;     /* nnz                      */
} Csr;

/* publish/parse result codes */
enum {
    ST_OK = 0,
    ST_ERR_IO = 1,
    ST_ERR_BAD_NODE = 2,   /* element references nonexistent node */
    ST_ERR_INCOMPLETE = 3, /* interrupted upload: bad/missing trailer */
    ST_ERR_SYNTAX = 4
};

typedef struct {
    int      code;         /* ST_* */
    size_t   line;         /* 1-based line of the problem   */
    size_t   byte_off;     /* 0-based byte offset           */
    uint32_t bad_node;     /* offending node id, if any     */
    uint32_t n_decl;       /* declared node count           */
    char     detail[160];
} StErr;

/* ------------------------------------------------------------------ */
/* Small utilities                                                     */
/* ------------------------------------------------------------------ */

static double now_s(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static long peak_rss_mib(void) {
    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    return ru.ru_maxrss / 1024; /* Linux: KiB */
}

static uint64_t fnv1a_update(uint64_t h, const char *p, size_t len) {
    for (size_t i = 0; i < len; i++) {
        h ^= (unsigned char)p[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static void csr_free(Csr *m) {
    if (!m) return;
    free(m->rowptr);
    free(m->col);
    free(m->val);
    free(m);
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) { fprintf(stderr, "out of memory (%zu bytes)\n", n); exit(70); }
    return p;
}

static void *xcalloc(size_t cnt, size_t sz) {
    void *p = calloc(cnt ? cnt : 1, sz ? sz : 1);
    if (!p) { fprintf(stderr, "out of memory\n"); exit(70); }
    return p;
}

/* deterministic probe vector x(j) in [0,1) */
static double probe_x(uint32_t j) {
    return (double)(((uint64_t)j * 2654435761u) % 1000u) / 1000.0;
}

/* ------------------------------------------------------------------ */
/* Element file parsing                                                */
/* ------------------------------------------------------------------ */

static const char *skip_sp(const char *p, const char *end) {
    while (p < end && (*p == ' ' || *p == '\t')) p++;
    return p;
}

static const char *parse_u32(const char *p, const char *end, uint32_t *out) {
    if (p >= end || !isdigit((unsigned char)*p)) return NULL;
    uint64_t v = 0;
    while (p < end && isdigit((unsigned char)*p)) {
        v = v * 10 + (uint64_t)(*p - '0');
        if (v > 0x7fffffffULL) return NULL;
        p++;
    }
    *out = (uint32_t)v;
    return p;
}

static const char *parse_u64(const char *p, const char *end, uint64_t *out) {
    if (p >= end || !isdigit((unsigned char)*p)) return NULL;
    uint64_t v = 0;
    while (p < end && isdigit((unsigned char)*p)) {
        v = v * 10 + (uint64_t)(*p - '0');
        p++;
    }
    *out = v;
    return p;
}

static const char *parse_hex64(const char *p, const char *end, uint64_t *out) {
    uint64_t v = 0;
    int nd = 0;
    while (p < end && isxdigit((unsigned char)*p)) {
        int c = *p;
        int d = (c <= '9') ? c - '0' : (c <= 'F') ? c - 'A' + 10 : c - 'a' + 10;
        v = (v << 4) | (uint64_t)d;
        p++; nd++;
    }
    if (nd == 0 || nd > 16) return NULL;
    *out = v;
    return p;
}

/* number: decimal (strtod) optionally followed by "/denominator" */
static const char *parse_number(const char *p, const char *end, double *out) {
    char *ep = NULL;
    double num = strtod(p, &ep);
    if (ep == p || ep > end) return NULL;
    p = ep;
    if (p < end && *p == '/') {
        p++;
        double den = strtod(p, &ep);
        if (ep == p || ep > end || den == 0.0) return NULL;
        p = ep;
        num /= den;
    }
    *out = num;
    return p;
}

static void st_err(StErr *e, int code, size_t line, size_t off, const char *fmt, ...) {
    e->code = code;
    e->line = line;
    e->byte_off = off;
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(e->detail, sizeof e->detail, fmt, ap);
    va_end(ap);
}

/*
 * A parse failure on the final line of the file when that line has no
 * terminating newline means the upload was cut off mid-record: report it
 * as an interrupted upload, not a syntax error.
 */
static void st_err_rec(StErr *e, int cut, size_t line, size_t off, const char *syntax_msg) {
    if (cut)
        st_err(e, ST_ERR_INCOMPLETE, line, off,
               "upload incomplete: record truncated at end of file");
    else
        st_err(e, ST_ERR_SYNTAX, line, off, "%s", syntax_msg);
}

/*
 * Parse and fully validate an element file.  Nothing is published on the
 * basis of a partially valid file: either the whole file (header, every
 * element, trailer) checks out, or an error with position is returned.
 */
static int parse_elements(const char *path, ElemSet *out, StErr *err) {
    memset(err, 0, sizeof *err);
    FILE *f = fopen(path, "rb");
    if (!f) {
        st_err(err, ST_ERR_IO, 0, 0, "cannot open: %s", strerror(errno));
        return err->code;
    }
    struct stat st;
    if (fstat(fileno(f), &st) != 0) { fclose(f); st_err(err, ST_ERR_IO, 0, 0, "stat failed"); return err->code; }
    size_t sz = (size_t)st.st_size;
    char *buf = xmalloc(sz + 1);
    if (sz && fread(buf, 1, sz, f) != sz) {
        fclose(f); free(buf);
        st_err(err, ST_ERR_IO, 0, 0, "short read");
        return err->code;
    }
    fclose(f);
    buf[sz] = '\0';

    const char *p = buf, *end = buf + sz;
    size_t line = 1;
    int rc = ST_OK;

    /* header: TRUSS1 <n> */
    if ((size_t)(end - p) < 6 || memcmp(p, "TRUSS1", 6) != 0) {
        st_err(err, ST_ERR_SYNTAX, line, (size_t)(p - buf), "expected 'TRUSS1 <num_nodes>' header");
        goto fail;
    }
    p += 6;
    p = skip_sp(p, end);
    uint32_t n_nodes = 0;
    if (!(p = parse_u32(p, end, &n_nodes)) || n_nodes == 0) {
        st_err(err, ST_ERR_SYNTAX, line, (size_t)(p - buf), "bad node count in header");
        goto fail;
    }
    p = skip_sp(p, end);
    if (p >= end || *p != '\n') {
        st_err(err, ST_ERR_SYNTAX, line, (size_t)(p - buf), "junk after header");
        goto fail;
    }
    p++; line++;

    /* count E lines for one exact allocation */
    size_t n_cap = 0;
    for (const char *q = p; q < end;) {
        const char *nl = memchr(q, '\n', (size_t)(end - q));
        const char *next = nl ? nl + 1 : end;
        if (q < end && q[0] == 'E' && (q + 1 >= end || q[1] == ' ')) n_cap++;
        q = next;
    }

    Elem *elems = xmalloc(n_cap * sizeof(Elem));
    size_t ne = 0;
    uint64_t hash = 1469598103934665603ULL; /* FNV offset basis */
    int saw_end = 0;

    while (p < end) {
        const char *line_start = p;
        const char *nl = memchr(p, '\n', (size_t)(end - p));
        const char *line_end = nl ? nl : end;
        const char *next = nl ? nl + 1 : end;
        const int cut = (nl == NULL); /* unterminated final line: upload may be cut here */

        if (line_end > line_start && line_start[0] == 'E' &&
            (line_start + 1 == line_end || line_start[1] == ' ')) {
            p = line_start + 1;
            p = skip_sp(p, line_end);
            uint32_t a, b;
            double k;
            if (!(p = parse_u32(p, line_end, &a))) { st_err_rec(err, cut, line, (size_t)(line_start - buf), "bad first node id"); goto fail_elems; }
            p = skip_sp(p, line_end);
            if (!(p = parse_u32(p, line_end, &b))) { st_err_rec(err, cut, line, (size_t)(line_start - buf), "bad second node id"); goto fail_elems; }
            p = skip_sp(p, line_end);
            if (!(p = parse_number(p, line_end, &k))) { st_err_rec(err, cut, line, (size_t)(line_start - buf), "bad stiffness coefficient"); goto fail_elems; }
            p = skip_sp(p, line_end);
            if (p != line_end) { st_err_rec(err, cut, line, (size_t)(line_start - buf), "junk after element record"); goto fail_elems; }
            if (a >= n_nodes || b >= n_nodes) {
                err->bad_node = (a >= n_nodes) ? a : b;
                err->n_decl = n_nodes;
                st_err(err, ST_ERR_BAD_NODE, line, (size_t)(line_start - buf),
                       "element references node %u but only %u nodes declared",
                       err->bad_node, n_nodes);
                goto fail_elems;
            }
            elems[ne].a = a; elems[ne].b = b; elems[ne].k = k;
            ne++;
            hash = fnv1a_update(hash, line_start, (size_t)(next - line_start));
        } else if (line_end - line_start >= 3 && memcmp(line_start, "END", 3) == 0) {
            p = line_start + 3;
            p = skip_sp(p, line_end);
            uint64_t want_count, want_hash;
            if (!(p = parse_u64(p, line_end, &want_count))) { st_err_rec(err, cut, line, (size_t)(line_start - buf), "bad END count"); goto fail_elems; }
            p = skip_sp(p, line_end);
            if (!(p = parse_hex64(p, line_end, &want_hash))) { st_err_rec(err, cut, line, (size_t)(line_start - buf), "bad END checksum"); goto fail_elems; }
            p = skip_sp(p, line_end);
            if (p != line_end) { st_err(err, ST_ERR_SYNTAX, line, (size_t)(p - buf), "junk after END record"); goto fail_elems; }
            if (want_count != (uint64_t)ne || want_hash != hash) {
                st_err(err, ST_ERR_INCOMPLETE, line, (size_t)(line_start - buf),
                       "upload incomplete: trailer says %llu elements/%016llx, file has %llu/%016llx",
                       (unsigned long long)want_count, (unsigned long long)want_hash,
                       (unsigned long long)ne, (unsigned long long)hash);
                goto fail_elems;
            }
            saw_end = 1;
            p = next;
            /* only trailing blank space allowed after END */
            while (p < end && (*p == '\n' || *p == ' ' || *p == '\t' || *p == '\r')) p++;
            if (p != end) {
                st_err(err, ST_ERR_SYNTAX, line, (size_t)(p - buf), "content after END record");
                goto fail_elems;
            }
            break;
        } else if (line_end == line_start) {
            /* blank line: skip */
        } else {
            st_err(err, ST_ERR_SYNTAX, line, (size_t)(line_start - buf), "unrecognized record");
            goto fail_elems;
        }
        p = next;
        line++;
    }

    if (!saw_end) {
        st_err(err, ST_ERR_INCOMPLETE, line, sz,
               "upload incomplete: missing END trailer (file ends after %zu elements)", ne);
        goto fail_elems;
    }

    out->n_nodes = n_nodes;
    out->n_elems = ne;
    out->elems = elems;
    free(buf);
    return ST_OK;

fail_elems:
    free(elems);
fail:
    free(buf);
    rc = err->code;
    return rc;
}

/* ------------------------------------------------------------------ */
/* Assembly: element list -> CSR (duplicates summed, zeros dropped)    */
/* ------------------------------------------------------------------ */

static int cmp_u32(const void *pa, const void *pb) {
    uint32_t a = *(const uint32_t *)pa, b = *(const uint32_t *)pb;
    return (a > b) - (a < b);
}

static void sort_u32(uint32_t *a, size_t n) {
    if (n <= 16) { /* insertion sort for the common tiny rows */
        for (size_t i = 1; i < n; i++) {
            uint32_t v = a[i];
            size_t j = i;
            while (j > 0 && a[j - 1] > v) { a[j] = a[j - 1]; j--; }
            a[j] = v;
        }
    } else {
        qsort(a, n, sizeof(uint32_t), cmp_u32);
    }
}

static Csr *assemble(const Elem *elems, size_t ne, uint32_t n) {
    uint64_t *rp = xcalloc((size_t)n + 1, sizeof(uint64_t));

    /* pass 1: row sizes (with duplicates) */
    for (size_t e = 0; e < ne; e++) {
        rp[elems[e].a + 1] += 2;
        rp[elems[e].b + 1] += 2;
    }
    uint64_t maxrow = 0;
    for (uint32_t i = 0; i < n; i++) {
        rp[i + 1] += rp[i];
        if (rp[i + 1] - rp[i] > maxrow) maxrow = rp[i + 1] - rp[i];
    }
    uint64_t nnz_dup = rp[n];

    uint32_t *col = xmalloc(nnz_dup * sizeof(uint32_t));
    double   *val = xmalloc(nnz_dup * sizeof(double));

    /* pass 2: scatter local 2x2 blocks; rp reused as write cursors */
    for (size_t e = 0; e < ne; e++) {
        uint32_t a = elems[e].a, b = elems[e].b;
        double k = elems[e].k;
        uint64_t i;
        i = rp[a]++; col[i] = a; val[i] =  k;
        i = rp[a]++; col[i] = b; val[i] = -k;
        i = rp[b]++; col[i] = a; val[i] = -k;
        i = rp[b]++; col[i] = b; val[i] =  k;
    }
    /* restore row pointers: rp[i] now holds the end of row i */
    for (uint32_t i = n; i >= 1; i--) rp[i] = rp[i - 1];
    rp[0] = 0;

    /* pass 3: consolidate each row — sum duplicate columns, drop exact zeros */
    Csr *m = xcalloc(1, sizeof *m);
    m->n = n;
    m->rowptr = xmalloc(((size_t)n + 1) * sizeof(uint64_t));
    uint32_t *col2 = xmalloc(nnz_dup * sizeof(uint32_t));
    double   *val2 = xmalloc(nnz_dup * sizeof(double));
    double   *acc  = xmalloc((size_t)n * sizeof(double));
    uint32_t *mark = xmalloc((size_t)n * sizeof(uint32_t));
    memset(mark, 0xFF, (size_t)n * sizeof(uint32_t)); /* mark[c] != any row */
    uint32_t *touched = xmalloc((maxrow ? maxrow : 1) * sizeof(uint32_t));

    uint64_t out = 0;
    m->rowptr[0] = 0;
    for (uint32_t i = 0; i < n; i++) {
        uint32_t tc = 0;
        for (uint64_t idx = rp[i]; idx < rp[i + 1]; idx++) {
            uint32_t c = col[idx];
            if (mark[c] != i) { mark[c] = i; acc[c] = val[idx]; touched[tc++] = c; }
            else acc[c] += val[idx];
        }
        sort_u32(touched, tc);
        for (uint32_t t = 0; t < tc; t++) {
            uint32_t c = touched[t];
            if (acc[c] != 0.0) { col2[out] = c; val2[out] = acc[c]; out++; }
        }
        m->rowptr[i + 1] = out;
    }

    free(rp); free(col); free(val); free(acc); free(mark); free(touched);
    m->nnz = out;
    m->col = realloc(col2, (out ? out : 1) * sizeof(uint32_t));
    m->val = realloc(val2, (out ? out : 1) * sizeof(double));
    if (!m->col || !m->val) { fprintf(stderr, "out of memory\n"); exit(70); }
    return m;
}

/* C = A + B for same-shaped CSRs with sorted columns; exact zeros dropped. */
static Csr *csr_add(const Csr *A, const Csr *B) {
    uint32_t n = A->n;
    Csr *C = xcalloc(1, sizeof *C);
    C->n = n;
    C->rowptr = xmalloc(((size_t)n + 1) * sizeof(uint64_t));
    uint64_t cap = A->nnz + B->nnz;
    C->col = xmalloc((cap ? cap : 1) * sizeof(uint32_t));
    C->val = xmalloc((cap ? cap : 1) * sizeof(double));
    uint64_t out = 0;
    C->rowptr[0] = 0;
    for (uint32_t i = 0; i < n; i++) {
        uint64_t pa = A->rowptr[i], ea = A->rowptr[i + 1];
        uint64_t pb = B->rowptr[i], eb = B->rowptr[i + 1];
        while (pa < ea && pb < eb) {
            uint32_t ca = A->col[pa], cb = B->col[pb];
            if (ca < cb)      { C->col[out] = ca; C->val[out++] = A->val[pa++]; }
            else if (cb < ca) { C->col[out] = cb; C->val[out++] = B->val[pb++]; }
            else {
                double s = A->val[pa] + B->val[pb];
                pa++; pb++;
                if (s != 0.0) { C->col[out] = ca; C->val[out++] = s; }
            }
        }
        while (pa < ea) { C->col[out] = A->col[pa]; C->val[out++] = A->val[pa++]; }
        while (pb < eb) { C->col[out] = B->col[pb]; C->val[out++] = B->val[pb++]; }
        C->rowptr[i + 1] = out;
    }
    C->nnz = out;
    C->col = realloc(C->col, (out ? out : 1) * sizeof(uint32_t));
    C->val = realloc(C->val, (out ? out : 1) * sizeof(double));
    if (!C->col || !C->val) { fprintf(stderr, "out of memory\n"); exit(70); }
    return C;
}

/* Assemble in `parts` contiguous partitions and merge; empty partitions
 * contribute the zero matrix. */
static Csr *assemble_partitioned(const Elem *elems, size_t ne, uint32_t n, int parts) {
    if (parts <= 1) return assemble(elems, ne, n);
    Csr *acc = NULL;
    for (int p = 0; p < parts; p++) {
        size_t lo = ne * (size_t)p / (size_t)parts;
        size_t hi = ne * (size_t)(p + 1) / (size_t)parts;
        Csr *c = assemble(elems + lo, hi - lo, n);
        if (!acc) { acc = c; continue; }
        Csr *sum = csr_add(acc, c);
        csr_free(acc);
        csr_free(c);
        acc = sum;
    }
    return acc;
}

/* ------------------------------------------------------------------ */
/* Probe: one sparse matrix-vector product with a deterministic vector */
/* ------------------------------------------------------------------ */

static double spmv_probe(const Csr *m, double *t_sec) {
    double t0 = now_s();
    uint32_t n = m->n;
    double *y = xcalloc(n, sizeof(double));
    for (uint32_t i = 0; i < n; i++) {
        double s = 0.0;
        for (uint64_t idx = m->rowptr[i]; idx < m->rowptr[i + 1]; idx++)
            s += m->val[idx] * probe_x(m->col[idx]);
        y[i] = s;
    }
    double chk = 0.0;
    for (uint32_t i = 0; i < n; i++) chk += y[i] * (double)(1 + (i & 7));
    free(y);
    if (t_sec) *t_sec = now_s() - t0;
    return chk;
}

/* ------------------------------------------------------------------ */
/* Versioned table store                                               */
/* ------------------------------------------------------------------ */

#define TABLE_MAGIC "STIFTBL1"

static int table_write(const char *path, uint64_t version, const Csr *m) {
    FILE *f = fopen(path, "wb");
    if (!f) return -1;
    uint64_t n = m->n, nnz = m->nnz;
    fwrite(TABLE_MAGIC, 1, 8, f);
    fwrite(&version, 8, 1, f);
    fwrite(&n, 8, 1, f);
    fwrite(&nnz, 8, 1, f);
    fwrite(m->rowptr, 8, n + 1, f);
    fwrite(m->col, 4, nnz ? nnz : 0, f);
    fwrite(m->val, 8, nnz ? nnz : 0, f);
    int bad = ferror(f);
    fflush(f);
    int fd = fileno(f);
    if (fd >= 0) fsync(fd);
    fclose(f);
    return bad ? -1 : 0;
}

static Csr *table_read(const char *path, uint64_t *version_out) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    char magic[8];
    uint64_t version, n, nnz;
    if (fread(magic, 1, 8, f) != 8 || memcmp(magic, TABLE_MAGIC, 8) != 0 ||
        fread(&version, 8, 1, f) != 1 || fread(&n, 8, 1, f) != 1 ||
        fread(&nnz, 8, 1, f) != 1 || n > 0x7fffffffULL) { fclose(f); return NULL; }
    Csr *m = xcalloc(1, sizeof *m);
    m->n = (uint32_t)n;
    m->nnz = nnz;
    m->rowptr = xmalloc((n + 1) * sizeof(uint64_t));
    m->col = xmalloc((nnz ? nnz : 1) * sizeof(uint32_t));
    m->val = xmalloc((nnz ? nnz : 1) * sizeof(double));
    if (fread(m->rowptr, 8, n + 1, f) != n + 1 ||
        (nnz && fread(m->col, 4, nnz, f) != nnz) ||
        (nnz && fread(m->val, 8, nnz, f) != nnz)) {
        csr_free(m); fclose(f); return NULL;
    }
    fclose(f);
    if (version_out) *version_out = version;
    return m;
}

static uint64_t current_version(const char *dbdir, char *target, size_t tlen) {
    char link[4096];
    snprintf(link, sizeof link, "%s/current", dbdir);
    ssize_t r = readlink(link, target, tlen - 1);
    if (r <= 0) return 0;
    target[r] = '\0';
    uint64_t v = 0;
    const char *p = strstr(target, "table.v");
    if (p && sscanf(p, "table.v%llu.bin", (unsigned long long *)&v) == 1) return v;
    return 0;
}

/* ------------------------------------------------------------------ */
/* Commands                                                            */
/* ------------------------------------------------------------------ */

static int cmd_bench(const char *elem_path, int parts) {
    ElemSet es = {0, 0, NULL};
    StErr err;
    double t0 = now_s();
    int rc = parse_elements(elem_path, &es, &err);
    if (rc != ST_OK) {
        fprintf(stderr, "%s:%zu (byte %zu): %s\n", elem_path, err.line, err.byte_off, err.detail);
        return rc;
    }
    double t_parse = now_s() - t0;

    t0 = now_s();
    Csr *m = assemble_partitioned(es.elems, es.n_elems, es.n_nodes, parts);
    double t_asm = now_s() - t0;

    double t_spmv;
    double chk = spmv_probe(m, &t_spmv);

    printf("elements=%zu\n", es.n_elems);
    printf("nodes=%u\n", m->n);
    printf("nnz=%llu\n", (unsigned long long)m->nnz);
    printf("parts=%d\n", parts);
    printf("parse_s=%.3f\n", t_parse);
    printf("assemble_s=%.3f\n", t_asm);
    printf("spmv_s=%.3f\n", t_spmv);
    printf("total_s=%.3f\n", t_parse + t_asm + t_spmv);
    printf("peak_rss_mib=%ld\n", peak_rss_mib());
    printf("checksum=%.10g\n", chk);

    csr_free(m);
    free(es.elems);
    return 0;
}

static int cmd_publish(const char *dbdir, const char *elem_path) {
    if (mkdir(dbdir, 0755) != 0 && errno != EEXIST) {
        fprintf(stderr, "publish: cannot create %s: %s\n", dbdir, strerror(errno));
        return ST_ERR_IO;
    }
    ElemSet es = {0, 0, NULL};
    StErr err;
    int rc = parse_elements(elem_path, &es, &err);
    if (rc != ST_OK) {
        /* Refuse the switch: whatever `current` points to stays untouched. */
        if (rc == ST_ERR_BAD_NODE)
            fprintf(stderr, "%s:%zu (byte %zu): element references node %u, "
                    "but only %u nodes declared — refusing to switch version\n",
                    elem_path, err.line, err.byte_off, err.bad_node, err.n_decl);
        else
            fprintf(stderr, "%s:%zu (byte %zu): %s — keeping previous version\n",
                    elem_path, err.line, err.byte_off, err.detail);
        return rc;
    }

    Csr *m = assemble(es.elems, es.n_elems, es.n_nodes);
    free(es.elems);

    char target[512];
    uint64_t v = current_version(dbdir, target, sizeof target) + 1;

    char tmp[4096], fin[4096], ltmp[4096], lfin[4096];
    snprintf(tmp, sizeof tmp, "%s/.table.v%llu.bin.tmp.%d", dbdir, (unsigned long long)v, (int)getpid());
    snprintf(fin, sizeof fin, "%s/table.v%llu.bin", dbdir, (unsigned long long)v);
    if (table_write(tmp, v, m) != 0) {
        fprintf(stderr, "publish: write failed — keeping previous version\n");
        unlink(tmp);
        csr_free(m);
        return ST_ERR_IO;
    }
    if (rename(tmp, fin) != 0) {
        fprintf(stderr, "publish: rename failed — keeping previous version\n");
        unlink(tmp);
        csr_free(m);
        return ST_ERR_IO;
    }
    /* atomic switch of the query-visible pointer */
    snprintf(ltmp, sizeof ltmp, "%s/.current.tmp.%d", dbdir, (int)getpid());
    snprintf(lfin, sizeof lfin, "%s/current", dbdir);
    char rel[512];
    snprintf(rel, sizeof rel, "table.v%llu.bin", (unsigned long long)v);
    unlink(ltmp);
    if (symlink(rel, ltmp) != 0 || rename(ltmp, lfin) != 0) {
        fprintf(stderr, "publish: switch failed — keeping previous version\n");
        unlink(ltmp);
        csr_free(m);
        return ST_ERR_IO;
    }
    int dfd = open(dbdir, O_RDONLY | O_DIRECTORY);
    if (dfd >= 0) { fsync(dfd); close(dfd); }

    printf("published version=%llu nodes=%u nnz=%llu\n",
           (unsigned long long)v, m->n, (unsigned long long)m->nnz);
    csr_free(m);
    return 0;
}

static int cmd_probe(const char *dbdir) {
    char target[512];
    uint64_t v = current_version(dbdir, target, sizeof target);
    if (v == 0) {
        fprintf(stderr, "probe: no published table in %s\n", dbdir);
        return 1;
    }
    char path[4096];
    snprintf(path, sizeof path, "%s/%s", dbdir, target);
    uint64_t version = 0;
    Csr *m = table_read(path, &version);
    if (!m) {
        fprintf(stderr, "probe: cannot read %s\n", path);
        return 1;
    }
    double t;
    double chk = spmv_probe(m, &t);
    printf("version=%llu nodes=%u nnz=%llu checksum=%.10g spmv_s=%.3f peak_rss_mib=%ld\n",
           (unsigned long long)version, m->n, (unsigned long long)m->nnz, chk, t,
           peak_rss_mib());
    csr_free(m);
    return 0;
}

/* ------------------------------------------------------------------ */
/* Self-checks                                                         */
/* ------------------------------------------------------------------ */

static int failures = 0;

static void check(int cond, const char *name) {
    if (cond) printf("PASS %s\n", name);
    else { printf("FAIL %s\n", name); failures++; }
}

static double csr_get(const Csr *m, uint32_t r, uint32_t c) {
    for (uint64_t i = m->rowptr[r]; i < m->rowptr[r + 1]; i++)
        if (m->col[i] == c) return m->val[i];
    return 0.0;
}

static int csr_equal(const Csr *a, const Csr *b) {
    if (a->n != b->n || a->nnz != b->nnz) return 0;
    if (memcmp(a->rowptr, b->rowptr, ((size_t)a->n + 1) * sizeof(uint64_t)) != 0) return 0;
    if (memcmp(a->col, b->col, (size_t)a->nnz * sizeof(uint32_t)) != 0) return 0;
    if (memcmp(a->val, b->val, (size_t)a->nnz * sizeof(double)) != 0) return 0;
    return 1;
}

static Csr *asm1(const Elem *elems, size_t ne, uint32_t n) {
    return assemble(elems, ne, n);
}

static void selftest_duplicate_dofs(void) {
    /* two elements on the same dof pair must sum; a self-loop (both local
     * dofs on the same global dof) cancels to zero and is dropped */
    Elem es[] = {{0, 1, 2.0}, {0, 1, 3.0}, {2, 2, 7.0}};
    Csr *m = asm1(es, 3, 3);
    check(m->nnz == 4 &&
          csr_get(m, 0, 0) == 5.0 && csr_get(m, 0, 1) == -5.0 &&
          csr_get(m, 1, 0) == -5.0 && csr_get(m, 1, 1) == 5.0 &&
          csr_get(m, 2, 2) == 0.0,
          "duplicate-dofs-summed");
    csr_free(m);
}

static void selftest_empty_partition(void) {
    /* merging partitions, some of them empty, equals direct assembly */
    Elem es[] = {{0, 1, 1.0}, {2, 3, 2.0}, {1, 2, 0.5}};
    Csr *whole = asm1(es, 3, 4);
    Csr *parted = assemble_partitioned(es, 3, 4, 7); /* 7 parts, most empty */
    check(csr_equal(whole, parted), "empty-partitions-merge");
    csr_free(whole);
    csr_free(parted);
}

static void selftest_exact_cancellation(void) {
    /* k and -k on the same dof pair cancel exactly: nothing is stored */
    Elem es[] = {{0, 1, 1.5}, {0, 1, -1.5}};
    Csr *m = asm1(es, 2, 2);
    check(m->nnz == 0, "exact-cancellation-drops-entry");
    double chk = spmv_probe(m, NULL);
    check(chk == 0.0, "exact-cancellation-zero-probe");
    csr_free(m);
}

static void selftest_reversal(void) {
    /* numeric mirror of the Lean reversal theorem: swapping the two nodes
     * of every element (and moving the coefficients accordingly) leaves
     * the assembled table unchanged */
    Elem fwd[] = {{0, 1, 2.0}, {1, 2, 3.0}, {0, 2, 0.25}};
    Elem rev[] = {{1, 0, 2.0}, {2, 1, 3.0}, {2, 0, 0.25}};
    Csr *a = asm1(fwd, 3, 3);
    Csr *b = asm1(rev, 3, 3);
    check(csr_equal(a, b), "reversal-invariance");
    csr_free(a);
    csr_free(b);
}

static int write_file(const char *path, const char *content) {
    FILE *f = fopen(path, "wb");
    if (!f) return -1;
    fputs(content, f);
    fclose(f);
    return 0;
}

static void selftest_version_store(const char *tmp) {
    char db[4096], f1[4096], f2[4096], f3[4096], f4[4096];
    snprintf(db, sizeof db, "%s/db", tmp);
    snprintf(f1, sizeof f1, "%s/good.txt", tmp);
    snprintf(f2, sizeof f2, "%s/badnode.txt", tmp);
    snprintf(f3, sizeof f3, "%s/truncated.txt", tmp);
    snprintf(f4, sizeof f4, "%s/empty.txt", tmp);

    /* FNV-1a of "E 0 1 2\nE 1 2 3\n" */
    uint64_t h = 1469598103934665603ULL;
    const char *body = "E 0 1 2\nE 1 2 3\n";
    h = fnv1a_update(h, body, strlen(body));
    char good[256];
    snprintf(good, sizeof good, "TRUSS1 3\n%sEND 2 %llx\n", body, (unsigned long long)h);
    check(write_file(f1, good) == 0 && cmd_publish(db, f1) == 0, "publish-good");

    /* element referencing a nonexistent node: report position, refuse */
    const char *badnode = "TRUSS1 3\nE 0 1 2\nE 1 99 1\nEND 2 0\n";
    check(write_file(f2, badnode) == 0, "write-badnode");
    check(cmd_publish(db, f2) == ST_ERR_BAD_NODE, "bad-node-ref-refused");

    /* interrupted upload: file truncated before the trailer */
    const char *trunc = "TRUSS1 3\nE 0 1 2\nE 1 2 3\nE 0 2 1\n";
    check(write_file(f3, trunc) == 0, "write-truncated");
    check(cmd_publish(db, f3) == ST_ERR_INCOMPLETE, "interrupted-upload-refused");

    /* after both refusals, queries still see version 1 */
    char target[512];
    check(current_version(db, target, sizeof target) == 1, "queries-still-on-previous-version");

    /* empty element list is a valid table (zero matrix) */
    char empty[128];
    snprintf(empty, sizeof empty, "TRUSS1 3\nEND 0 %llx\n",
             1469598103934665603ULL); /* FNV of empty input */
    check(write_file(f4, empty) == 0 && cmd_publish(db, f4) == 0, "publish-empty-element-list");
    check(current_version(db, target, sizeof target) == 2, "version-advanced-after-good-publish");
}

static int cmd_selftest(void) {
    selftest_duplicate_dofs();
    selftest_empty_partition();
    selftest_exact_cancellation();
    selftest_reversal();
    char tmp[] = "/tmp/stiff-selftest-XXXXXX";
    if (!mkdtemp(tmp)) { fprintf(stderr, "mkdtemp failed\n"); return 1; }
    selftest_version_store(tmp);
    if (failures) { printf("selftest: %d FAILURES\n", failures); return 1; }
    printf("selftest: all checks passed\n");
    return 0;
}

/* ------------------------------------------------------------------ */

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "bench") == 0) {
        if (argc < 3) { fprintf(stderr, "usage: stiff bench <elements.txt> [parts]\n"); return 64; }
        int parts = argc >= 4 ? atoi(argv[3]) : 1;
        if (parts < 1) parts = 1;
        return cmd_bench(argv[2], parts);
    }
    if (argc >= 2 && strcmp(argv[1], "publish") == 0) {
        if (argc < 4) { fprintf(stderr, "usage: stiff publish <dbdir> <elements.txt>\n"); return 64; }
        return cmd_publish(argv[2], argv[3]);
    }
    if (argc >= 2 && strcmp(argv[1], "probe") == 0) {
        if (argc < 3) { fprintf(stderr, "usage: stiff probe <dbdir>\n"); return 64; }
        return cmd_probe(argv[2]);
    }
    if (argc >= 2 && strcmp(argv[1], "selftest") == 0) return cmd_selftest();

    fprintf(stderr,
        "usage:\n"
        "  stiff bench <elements.txt> [parts]   assemble + one probe SpMV\n"
        "  stiff publish <dbdir> <elements.txt> validate + atomic version switch\n"
        "  stiff probe <dbdir>                  probe the current version\n"
        "  stiff selftest                       built-in self-checks\n");
    return 64;
}
