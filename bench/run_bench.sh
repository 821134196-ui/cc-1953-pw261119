#!/usr/bin/env bash
# Benchmark: 1.2M two-node elements, assembly + one probe SpMV.
# Limits: peak RSS <= 768 MiB, total wall time <= 60 s (2 vCPU budget; the
# kernel is single-threaded).
set -euo pipefail
cd "$(dirname "$0")/.."

ELEMENTS=${ELEMENTS:-bench/elements_1.2m.txt}
LIMIT_MIB=768
LIMIT_S=60

# build the kernel: prefer system cc, fall back to zig (pip ziglang)
if command -v cc >/dev/null 2>&1; then
  cc -O2 -std=c11 -Wall -Wextra -o kernel/stiff kernel/stiff.c
elif [ -x /tmp/toolenv/bin/python ]; then
  /tmp/toolenv/bin/python -m ziglang cc -O2 -std=c11 -Wall -Wextra -o kernel/stiff kernel/stiff.c
elif command -v make >/dev/null 2>&1; then
  make -C kernel >/dev/null
else
  echo "no C compiler found (need cc, or zig via 'pip install ziglang')" >&2
  exit 1
fi

if [ ! -f "$ELEMENTS" ]; then
  echo "generating $ELEMENTS ..."
  python3 -I bench/gen_elements.py "$ELEMENTS" 1200000 700000
fi

echo "running: ./kernel/stiff bench $ELEMENTS 1"
out=$(./kernel/stiff bench "$ELEMENTS" 1)
echo "$out"

peak=$(echo "$out" | sed -n 's/^peak_rss_mib=//p')
total=$(echo "$out" | sed -n 's/^total_s=//p')

fail=0
awk -v p="$peak" -v lim="$LIMIT_MIB" 'BEGIN{exit !(p+0 <= lim)}' \
  && echo "PASS memory: ${peak} MiB <= ${LIMIT_MIB} MiB" \
  || { echo "FAIL memory: ${peak} MiB > ${LIMIT_MIB} MiB"; fail=1; }
awk -v t="$total" -v lim="$LIMIT_S" 'BEGIN{exit !(t+0 <= lim)}' \
  && echo "PASS time: ${total}s <= ${LIMIT_S}s" \
  || { echo "FAIL time: ${total}s > ${LIMIT_S}s"; fail=1; }

# sanity: partitioned assembly (arbitrary partition, incl. empty ones)
# must give the identical table and probe checksum
out8=$(./kernel/stiff bench "$ELEMENTS" 8)
chk1=$(echo "$out"  | sed -n 's/^checksum=//p')
chk8=$(echo "$out8" | sed -n 's/^checksum=//p')
nnz1=$(echo "$out"  | sed -n 's/^nnz=//p')
nnz8=$(echo "$out8" | sed -n 's/^nnz=//p')
if [ "$chk1" = "$chk8" ] && [ "$nnz1" = "$nnz8" ]; then
  echo "PASS partition-merge: 8-part assembly identical (nnz=$nnz1)"
else
  echo "FAIL partition-merge: nnz $nnz1 vs $nnz8, checksum $chk1 vs $chk8"
  fail=1
fi

exit $fail
