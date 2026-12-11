#!/usr/bin/env python3
"""Deterministic generator for the 1.2M-element benchmark parts list.

Format (see kernel/stiff.c):
    TRUSS1 <num_nodes>
    E <a> <b> <k>      k as p/q rational (exact binary fractions)
    END <count> <fnv1a64 hex of all E-line bytes>

Usage: gen_elements.py <out.txt> [num_elements] [num_nodes]
"""
import sys

FNV_OFFSET = 1469598103934665603
FNV_PRIME = 1099511628211
MASK = (1 << 64) - 1


def fnv1a_update(h: int, data: bytes) -> int:
    for byte in data:
        h ^= byte
        h = (h * FNV_PRIME) & MASK
    return h


def main() -> None:
    out_path = sys.argv[1]
    n_elems = int(sys.argv[2]) if len(sys.argv) > 2 else 1_200_000
    n_nodes = int(sys.argv[3]) if len(sys.argv) > 3 else 700_000

    # xorshift64* — deterministic across runs and platforms
    state = 0x9E3779B97F4A7C15

    def rnd() -> int:
        nonlocal state
        state ^= (state >> 12) & MASK
        state &= MASK
        state ^= (state << 25) & MASK
        state &= MASK
        state ^= (state >> 27) & MASK
        state &= MASK
        return (state * 2685821657736338717) & MASK

    h = FNV_OFFSET
    lines = []
    for i in range(n_elems):
        a = rnd() % n_nodes
        # banded connectivity, truss-like: near neighbours plus some long bars
        span = 1 + rnd() % 64 if rnd() % 4 else 1 + rnd() % 4096
        b = (a + span) % n_nodes
        # every 16th element repeats the previous pair (duplicate dofs)
        if i % 16 == 15 and lines:
            a, b, _ = lines[-1]
        num = 1 + rnd() % 9
        den = 1 << (rnd() % 4)  # 1, 2, 4, 8 -> exact in binary64
        k = f"{num}/{den}" if den > 1 else str(num)
        lines.append((a, b, k))

    with open(out_path, "w", newline="") as f:
        f.write(f"TRUSS1 {n_nodes}\n")
        for a, b, k in lines:
            line = f"E {a} {b} {k}\n"
            h = fnv1a_update(h, line.encode())
            f.write(line)
        f.write(f"END {n_elems} {h:016x}\n")

    print(f"wrote {n_elems} elements over {n_nodes} nodes to {out_path}")


if __name__ == "__main__":
    main()
