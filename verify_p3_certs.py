#!/usr/bin/env python3
"""
Independent verifier & concrete anatomy explorer for Frankl's Union-Closed Sets Conjecture (AC-FC):
  1. Verifies the exact 2-cut Farkas refutation of k4_three_3sets (Farkas upper bound t* <= -1/8; exact gap t* = -1/4).
  2. Verifies df8 exact single-edge deletion minimax gaps (-1/2 for triangles, -1/4 for cone edges).
  3. Verifies AG(3,2) (14 affine planes in F_2^3) is AC-FC with w = (1/8)^8 via Picard min-cut.
  4. Computes exact union-closures (size, element frequencies, avg(|A|)/n) of:
       - Fano plane PG(2,2) (7 three-sets in [7])
       - Fano complement (7 four-sets in [7])
       - AG(3,2) (14 four-sets in [8])
       - Cyclic 3-sets in [7] (7 three-sets)
       - Cyclic 4-sets in [8] (8 four-sets)
       - Classic tight separating families (max_freq = 1/2) & avg(|A|) < n/2 families!
  5. Saves results/p3_anatomy.json.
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
    ex = pf.is_poonen_fc(4, B, exact_gap=True)
    assert ex["is_fc"] is False and ex["t_star_exact"] is True and ex["t_star"] == "-1/4", (
        f"Unexpected exact gap for k4_three_3sets: {ex}"
    )
    return {
        "verified": True,
        "A0_size": len(A0),
        "A1_size": len(A1),
        "lambda": ["3/4", "1/4"],
        "all_elem_vals": vals,
        "farkas_ub": "-1/8",
        "exact_t_star": ex["t_star"],
    }


def verify_df8_exact_deletions() -> dict:
    raw = [(0, 1, 3), (2, 4, 5), (0, 2, 6), (1, 2, 6), (0, 4, 6), (3, 4, 6), (1, 5, 6), (3, 5, 6)]
    df8 = [(1 << a) | (1 << b) | (1 << c) for a, b, c in raw]
    w_df8 = [Fraction(1, 8)] * 6 + [Fraction(1, 4)]
    mv_w, _ = pf.picard_min_closure(7, df8, w_df8)
    assert mv_w == 0, f"df8 failed at w_df8: {mv_w}"
    mv_u, _ = pf.picard_min_closure(7, df8, [Fraction(1, 7)] * 7)
    assert mv_u == Fraction(-9, 14), f"df8 unexpected uniform min-cut: {mv_u}"
    dels = []
    for idx, e in enumerate(df8):
        sub = [df8[j] for j in range(len(df8)) if j != idx]
        rs = pf.is_poonen_fc(7, sub, max_cuts=200, exact_gap=True)
        assert rs["is_fc"] is False and rs["t_star_exact"] is True, f"df8 deletion {idx} failed: {rs}"
        is_cone = bool((e >> 6) & 1)
        expected = "-1/4" if is_cone else "-1/2"
        assert rs["t_star"] == expected, f"df8 drop {raw[idx]}: got {rs['t_star']}, expected {expected}"
        dels.append({
            "dropped": "{" + ",".join(str(x) for x in raw[idx]) + "}",
            "kind": "cone" if is_cone else "triangle",
            "t_star": rs["t_star"],
            "cuts_used": rs["cuts_used"],
        })
    return {
        "min_cut_w": str(mv_w),
        "uniform_min_cut": str(mv_u),
        "triangle_t_star": "-1/2",
        "cone_t_star": "-1/4",
        "deletions": dels,
    }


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
    print("=== Independent Verification of AC-FC Certificates & Anatomy ===")
    fk = verify_farkas_k4_three_3sets()
    print(f"  k4_three_3sets Farkas certificate verified (UB=-1/8, exact t*={fk['exact_t_star']}): {fk}")

    df8_del = verify_df8_exact_deletions()
    print(f"  df8 exact 8/8 deletions verified: triangles={df8_del['triangle_t_star']}, cone={df8_del['cone_t_star']}, unif_cut={df8_del['uniform_min_cut']}")

    # Re-verify AG(3,2) uniform weight (1/8)^8 independently
    ag32 = pf.make_ag32_4sets()
    mv, _ = pf.picard_min_closure(8, ag32, [Fraction(1, 8)] * 8)
    assert mv == 0
    print(f"  AG(3,2) Picard min-cut at w=(1/8)^8: {mv} (EXACT AC-FC VERIFIED!)")

    print("\n  Exact Union-Closure Anatomy:")
    anat = verify_fano_and_ag32_closures()

    out = {"farkas_k4_three_3sets": fk, "df8_exact_deletions": df8_del, "ag32_mincut": str(mv), "anatomy": anat}
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "p3_anatomy.json")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print("\nSaved p3_anatomy.json")


if __name__ == "__main__":
    main()
