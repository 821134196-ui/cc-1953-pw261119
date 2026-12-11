#!/usr/bin/env bash
# End-to-end test of the versioned table store:
#  - interrupted upload: queries keep pointing at the previous version
#  - element referencing a nonexistent node: position reported, switch refused
#  - good publish: atomic switch to the new version
set -u
cd "$(dirname "$0")/.."

STIFF=${STIFF:-./kernel/stiff}
if [ ! -x "$STIFF" ]; then
  if command -v cc >/dev/null 2>&1; then
    cc -O2 -std=c11 -o kernel/stiff kernel/stiff.c
  else
    /tmp/toolenv/bin/python -m ziglang cc -O2 -std=c11 -o kernel/stiff kernel/stiff.c
  fi
  STIFF=./kernel/stiff
fi

DB=$(mktemp -d /tmp/stiff-e2e-XXXXXX)
fail=0
check() { # check <name> <cond...>
  local name=$1; shift
  if "$@"; then echo "PASS $name"; else echo "FAIL $name"; fail=1; fi
}

# fnv-1a 64 of the E-lines, computed with python3
checksum() {
  python3 -I - "$1" <<'EOF'
import sys
h = 1469598103934665603
with open(sys.argv[1], "rb") as f:
    data = f.read()
body = data.split(b"\n", 1)[1]  # everything after the header line
for byte in body:
    h ^= byte
    h = (h * 1099511628211) & 0xFFFFFFFFFFFFFFFF
print(f"{h:016x}")
EOF
}

# --- v1: a valid 3-element list -----------------------------------------
cat > "$DB/v1.txt" <<'EOF'
TRUSS1 4
E 0 1 2
E 1 2 3
E 2 3 1/2
EOF
printf 'END 3 %s\n' "$(checksum "$DB/v1.txt")" >> "$DB/v1.txt"

out=$($STIFF publish "$DB/store" "$DB/v1.txt")
check "publish-v1" [ $? -eq 0 ]
probe1=$($STIFF probe "$DB/store")
check "probe-v1" grep -q "version=1" <<<"$probe1"

# --- interrupted upload: file truncated at three different points -------
# v1.txt layout: 9-byte header, then E lines at bytes 9..35, END at 35..
for cut in 30 35 40; do
  head -c $cut "$DB/v1.txt" > "$DB/truncated.txt"
  out=$($STIFF publish "$DB/store" "$DB/truncated.txt" 2>&1)
  rc=$?
  check "interrupted-upload-byte$cut-refused" [ $rc -eq 3 ]
  check "interrupted-upload-byte$cut-message" grep -qi "incomplete" <<<"$out"
  probe_after=$($STIFF probe "$DB/store")
  check "query-still-v1-after-byte$cut" [ "$probe_after" = "$probe1" ]
done

# --- corrupted upload: trailer checksum mismatch -------------------------
sed 's/^E 0 1 2$/E 0 1 9/' "$DB/v1.txt" > "$DB/corrupt.txt"
out=$($STIFF publish "$DB/store" "$DB/corrupt.txt" 2>&1)
check "corrupt-upload-refused" [ $? -eq 3 ]
probe_after2=$($STIFF probe "$DB/store")
check "query-still-v1-after-corrupt" [ "$probe_after2" = "$probe1" ]

# --- element referencing a nonexistent node ------------------------------
cat > "$DB/badnode.txt" <<'EOF'
TRUSS1 4
E 0 1 2
E 3 17 1
END 2 0000000000000000
EOF
out=$($STIFF publish "$DB/store" "$DB/badnode.txt" 2>&1)
rc=$?
check "bad-node-refused" [ $rc -eq 2 ]
check "bad-node-position" grep -q ":3 (byte " <<<"$out"
check "bad-node-message" grep -q "node 17" <<<"$out"
probe_after3=$($STIFF probe "$DB/store")
check "query-still-v1-after-badnode" [ "$probe_after3" = "$probe1" ]

# --- v2: valid update, atomic switch -------------------------------------
cat > "$DB/v2.txt" <<'EOF'
TRUSS1 4
E 0 2 5
E 1 3 7
EOF
printf 'END 2 %s\n' "$(checksum "$DB/v2.txt")" >> "$DB/v2.txt"
out=$($STIFF publish "$DB/store" "$DB/v2.txt")
check "publish-v2" [ $? -eq 0 ]
probe2=$($STIFF probe "$DB/store")
check "probe-v2" grep -q "version=2" <<<"$probe2"
check "v2-differs-from-v1" [ "$probe2" != "$probe1" ]

rm -rf "$DB"
if [ $fail -eq 0 ]; then echo "e2e: all checks passed"; fi
exit $fail
