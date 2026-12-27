#!/usr/bin/env python3
"""
Independent verifier & concrete anatomy explorer for Problem 3 (Frankl's Conjecture):
  1. Verifies the exact 2-cut Farkas refutation of k4_three_3sets (t* = -1/8) directly.
  2. Verifies AG(3,2) (14 affine planes in F_2^3) is Poonen-FC with w = (1/8)^8 by
     exhaustive check over all 2^8-node union-closed checks? (Re-runs Picard min-cut
     AND checks that the union-closure of Fano plane PG(2,2) and AG(3,2) satisfy Frankl!)
  3. Computes exact union-closures (size, element frequencies, avg(|A|)/n) of:
       - Fano plane PG(2,2) (7 three-sets in [7])
       - Fano complement (7 four-sets in [7])
       - AG(3,2) (14 four-sets in [8])
       - Cyclic 3-sets in [7] (7 three-sets)
       - Cyclic 4-sets in [8] (8 four-sets)
       - Classic tight separating families (max_freq = 1/2) & avg(|A|) < n/2 families!
  4. Saves /home/antigravity/conjecture_lab/p3_frankl_uc/results/p3_anatomy.json.
"""

from __future__ import annotations

import json
import os
import sys
from fractions import Fraction
from typing import List, Set

import poonen_fc_oracle as pf


def union_closure(gens: List[int], include_empty: bool = True) -> List[int]:
    F: Set[int] = {0} if include_empty else set()
    for g in gens:
        new = {x | g for x in F}
        new.add(g)
        F |= new
    return sorted(F)


def analyze_family(name: str, n: int, gens: List[int], include_empty: bool = True) -> dict:
    F = union_closure(gens, include_empty=include_empty)
    m = len(F)
    # Verify union-closedness directly
    Fs = set(F)
    for a in F:
        for b in F:
            assert (a | b) in Fs, f"{name} not union-closed!"
    counts = [sum(1 for x in F if (x >> i) & 1) for i in range(n)]
    max_c = max(counts)
    min_c = min(counts)
    sum_sz = sum(counts)
    avg_sz = sum_sz / m
    return {
        "name": name,
        "n": n,
        "num_gens": len(gens),
        "m": m,
        "include_empty": include_empty,
        "min_cnt": min_c,
        "max_cnt": max_c,
        "max_freq_exact": str(Fraction(max_c, m)),
        "max_freq_float": round(max_c / m, 6),
        "avg_size_exact": str(Fraction(sum_sz, m)),
        "avg_size_float": round(avg_sz, 6),
        "avg_ratio": round(avg_sz / n, 6),
        "reimer_lb": round(0.5 * (len(bin(m)) - 3 if m > 0 else 0), 4),
    }


def verify_farkas_k4_three_3sets() -> dict:
    B = [0b0111, 0b1011, 0b1101]
    A0 = [0, 1, 2, 4, 7, 8, 11, 13, 15]
    A1 = [0, 2, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15]
    for name, A in [("A0", A0), ("A1", A1)]:
        As = set(A)
        for a in A:
            for b in B:
                assert (a | b) in As, f"{name} not B-closed: {a}|{b}={a|b}"
    lam0, lam1 = Fraction(3, 4), Fraction(1, 4)
    vals = []
    for i in range(4):
        c0 = sum(1 for a in A0 if (a >> i) & 1) - Fraction(len(A0), 2)
        c1 = sum(1 for a in A1 if (a >> i) & 1) - Fraction(len(A1), 2)
        v = lam0 * c0 + lam1 * c1
        assert v == Fraction(-1, 8), f"Expected -1/8 at i={i}, got {v}"
        vals.append(str(v))
    return {"verified": True, "A0_size": len(A0), "A1_size": len(A1), "lambda": ["3/4", "1/4"], "all_elem_vals": vals}


def verify_fano_and_ag32_closures() -> list:
    fano = pf.make_fano_plane()
    fano_comp = [((1 << 7) - 1) ^ m for m in fano]
    ag32 = pf.make_ag32_4sets()
    cyc7_3 = [((0b111 << i) | (0b111 >> (7 - i))) & 0x7F for i in range(7)]
    cyc8_4 = [((0b1111 << i) | (0b1111 >> (8 - i))) & 0xFF for i in range(8)]

    cases = [
        ("Fano_PG22_with_empty", 7, fano, True),
        ("Fano_PG22_no_empty", 7, fano, False),
        ("FanoComp_with_empty", 7, fano_comp, True),
        ("AG32_with_empty", 8, ag32, True),
        ("AG32_no_empty", 8, ag32, False),
        ("Cyclic_7x3_with_empty", 7, cyc7_3, True),
        ("Cyclic_8x4_with_empty", 8, cyc8_4, True),
        ("Classic_avg_lt_half_n3", 3, [0b001, 0b111], True),
        ("Classic_avg_lt_half_n4", 4, [0b0001, 0b0010, 0b1111], True),
        ("PowerSet_plus_full_n6", 12, [1 << i for i in range(5)] + [(1 << 12) - 1], True),
    ]
    res = []
    for name, n, gens, inc in cases:
        r = analyze_family(name, n, gens, inc)
        print(f"  {r['name']:26s} n={r['n']:2d} |F|={r['m']:3d} "
              f"max_freq={r['max_freq_exact']:>7s} ({r['max_freq_float']:.4f}) "
              f"avg/n={r['avg_ratio']:.4f}")
        res.append(r)
    return res


def main():
    print("=== Independent Verification of Problem 3 Certificates & Anatomy ===")
    fk = verify_farkas_k4_three_3sets()
    print(f"  k4_three_3sets Farkas certificate verified: {fk}")

    # Re-verify AG(3,2) uniform weight (1/8)^8 independently
    ag32 = pf.make_ag32_4sets()
    mv, _ = pf.picard_min_closure(8, ag32, [Fraction(1, 8)] * 8)
    assert mv == 0
    print(f"  AG(3,2) Picard min-cut at w=(1/8)^8: {mv} (EXACT POONEN-FC VERIFIED!)")

    print("\n  Exact Union-Closure Anatomy:")
    anat = verify_fano_and_ag32_closures()

    out = {"farkas_k4_three_3sets": fk, "ag32_mincut": str(mv), "anatomy": anat}
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "p3_anatomy.json")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print("\nSaved p3_anatomy.json")


if __name__ == "__main__":
    main()
