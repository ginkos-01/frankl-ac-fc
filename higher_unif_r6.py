#!/usr/bin/env python3
"""
Exact verification of Theorem 5 and Corollary 5.1 (r = 4, 5 linear AC-FC families):
  Exact verification of Higher-Uniformity Linear-Size Action-Closed FC (AC-FC) Families:
    1. Theorem 5: 64-node fiber proof & 5-bucket disjoint accounting for D_m^(4)
       (2-pair telescoping potential phi(s0, s1) = -1_{s0=0 or (s0,s1)=(1,0)}).
    2. Global verification & K_5^(4)-freeness of D_m^(4) (k=2m, |E|=5m) for m = 3, 4, 5, 6.
    3. Weight uniqueness & universal AC-FC single-edge minimality of D_m^(4)
       (verified for m in {3, 4, 5, 6, 8, 10, 15, 20}, plus exact oracle at m = 3, 4).
    4. Corollary 5.1: Odd-k linear-size strictly non-uniform 4-uniform family P_{2m+1}^(4)
       (k=2m+1 >= 11, |E|=5(m+1), w_0=1/(m+1), w_i=1/(2(m+1))), verified at m = 5 (k=11)
       plus 1-line non-uniformity independent sets for m in {5, 6, 7, 10, 15}.
    5. 5-uniform linear-size family D_m^(5) (k=2m, |E|=14m) at m = 4, 5, and complete
       threshold K_{2r-2}^(r) (AC-FC) vs K_{2r-3}^(r) (non-AC-FC) for r = 2..5.
"""

from __future__ import annotations

import itertools
import json
import os
import sys
import time
from fractions import Fraction
from typing import Dict, List, Sequence, Set, Tuple

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, BASE_DIR)
import poonen_fc_oracle as pf


def mask_from(verts: Sequence[int]) -> int:
    m = 0
    for v in verts:
        m |= 1 << v
    return m


def is_independent(T_mask: int, edges: Sequence[int]) -> bool:
    for e in edges:
        if (T_mask & e) == e:
            return False
    return True


def is_k5_free_4graph(k: int, edges: Sequence[int]) -> bool:
    eset = set(edges)
    for quint in itertools.combinations(range(k), 5):
        if all(mask_from(sub) in eset for sub in itertools.combinations(quint, 4)):
            return False
    return True


def make_Dm4(m: int) -> Tuple[int, List[int]]:
    assert m >= 3
    k = 2 * m
    P = [(2 * i, 2 * i + 1) for i in range(m)]
    eset: Set[int] = set()
    for i in range(m):
        p0, p1, p2 = P[i], P[(i + 1) % m], P[(i + 2) % m]
        pm = mask_from(p0)
        eset.add(pm | mask_from(p1))
        for x in p1:
            for y in p2:
                eset.add(pm | (1 << x) | (1 << y))
    edges = sorted(eset)
    assert len(edges) == 5 * m
    return k, edges


def make_P_odd_4(m: int) -> Tuple[int, List[int], List[Fraction], List[Tuple[int, int]]]:
    assert m >= 5
    k = 2 * m + 1
    pairs: List[Tuple[int, int]] = [(0, 1), (3, 4), (5, 6), (0, 2)]
    for j in range(4, m + 1):
        pairs.append((2 * j - 1, 2 * j))
    assert len(pairs) == m + 1
    eset: Set[int] = set()
    for i in range(m + 1):
        p0 = pairs[i]
        p1 = pairs[(i + 1) % (m + 1)]
        p2 = pairs[(i + 2) % (m + 1)]
        assert not (set(p0) & set(p1)) and not (set(p0) & set(p2)) and not (set(p1) & set(p2)), (
            f"Triple not pairwise disjoint at i={i}: {p0}, {p1}, {p2}"
        )
        pm = mask_from(p0)
        eset.add(pm | mask_from(p1))
        for x in p1:
            for y in p2:
                eset.add(pm | (1 << x) | (1 << y))
    edges = sorted(eset)
    assert len(edges) == 5 * (m + 1)
    w = [Fraction(1, m + 1)] + [Fraction(1, 2 * (m + 1))] * (2 * m)
    assert sum(w, Fraction(0)) == 1
    return k, edges, w, pairs


def make_Dm5(m: int) -> Tuple[int, List[int]]:
    assert m >= 4
    k = 2 * m
    P = [(2 * i, 2 * i + 1) for i in range(m)]
    eset: Set[int] = set()
    for i in range(m):
        pm = mask_from(P[i])
        p1, p2, p3 = P[(i + 1) % m], P[(i + 2) % m], P[(i + 3) % m]
        # 8 edges: P_i U {x1, x2, x3}
        for x in p1:
            for y in p2:
                for z in p3:
                    eset.add(pm | (1 << x) | (1 << y) | (1 << z))
        # 2 edges: P_i U {x1} U P_{i+2}
        p2m = mask_from(p2)
        for x in p1:
            eset.add(pm | (1 << x) | p2m)
        # 2 edges: P_i U P_{i+1} U {x2} and 2 edges: P_i U P_{i+1} U {x3}
        p1m = mask_from(p1)
        for y in p2:
            eset.add(pm | p1m | (1 << y))
        for z in p3:
            eset.add(pm | p1m | (1 << z))
    edges = sorted(eset)
    assert len(edges) == 14 * m
    return k, edges


def verify_64node_fiber() -> Dict:
    """Verify exact 64-node fiber proof for Theorem 5 (2-pair telescoping potential)."""
    P0, P1, P2 = (0, 1), (2, 3), (4, 5)
    a1, b1 = P1
    a2, b2 = P2
    gens = [mask_from(P0 + P1)] + [mask_from((0, 1, x, y)) for x in P1 for y in P2]
    assert len(gens) == 5

    def phi(s0: int, s1: int) -> int:
        return -1 if (s0 == 0 or (s0 == 1 and s1 == 0)) else 0

    neg_sets: List[int] = []
    pos_sets: List[int] = []
    for mask in range(64):
        s0 = (mask & 3).bit_count()
        s1 = ((mask >> 2) & 3).bit_count()
        s2 = ((mask >> 4) & 3).bit_count()
        c = (s0 - 1) + phi(s1, s2) - phi(s0, s1)
        c_alt = (1 if (s0 == 2 or (s0 == 1 and s1 == 0)) else 0) - (1 if (s1 == 0 or (s1 == 1 and s2 == 0)) else 0)
        assert c == c_alt
        if c == -1:
            neg_sets.append(mask)
        elif c == 1:
            pos_sets.append(mask)
            assert s0 == 2
        else:
            assert c == 0
    assert len(neg_sets) == 10 and len(pos_sets) == 10

    # Exact integer Dinic min-cut on 2^6
    d = pf.Dinic(66)
    c_pos = 0
    for mask in range(64):
        prof = -1 if mask in pos_sets else (1 if mask in neg_sets else 0)
        if prof > 0:
            d.add_edge(64, mask, prof)
            c_pos += prof
        elif prof < 0:
            d.add_edge(mask, 65, -prof)
        for g in gens:
            nxt = mask | g
            if nxt != mask:
                d.add_edge(mask, nxt, 10 ** 6)
    min_sum = d.max_flow(64, 65) - c_pos
    assert min_sum == 0

    # Verify the 5-bucket disjoint accounting of the zero-computer proof
    def closure_of(seed: int) -> Set[int]:
        seen = {seed}
        stack = [seed]
        while stack:
            u = stack.pop()
            for g in gens:
                v = u | g
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        return seen

    pos_set_all = set(pos_sets)
    # Bucket 0: empty set forces ALL 10 positive sets
    cl_empty = closure_of(0)
    assert pos_set_all.issubset(cl_empty)

    # Buckets 1-5: partition the remaining 9 negative sets and their disjoint positive target sets
    P_a1 = {mask_from(P0) | (1 << a1) | mask_from(V2) for V2 in ((a2,), (b2,), (a2, b2))}
    P_b1 = {mask_from(P0) | (1 << b1) | mask_from(V2) for V2 in ((a2,), (b2,), (a2, b2))}
    P_a2 = {mask_from(P0 + P1) | (1 << a2)}
    P_b2 = {mask_from(P0 + P1) | (1 << b2)}
    P_p2 = {mask_from(P0 + P1 + P2)}
    # Verify pairwise disjointness and exact union == pos_set_all
    buckets_pos = [P_a1, P_b1, P_a2, P_b2, P_p2]
    assert sum(len(b) for b in buckets_pos) == 9
    union_bp: Set[int] = set()
    for b in buckets_pos:
        assert not (union_bp & b)
        union_bp |= b
    assert union_bp.issubset(pos_set_all)
    leftover_pos = pos_set_all - union_bp
    assert leftover_pos == {mask_from(P0 + P1)}

    N_a1 = [mask_from(U0) | (1 << a1) for U0 in ((), (0,), (1,))]
    N_b1 = [mask_from(U0) | (1 << b1) for U0 in ((), (0,), (1,))]
    assert set([0] + N_a1 + N_b1 + [1 << a2, 1 << b2, mask_from(P2)]) == set(neg_sets)
    for u in N_a1:
        assert P_a1.issubset(closure_of(u))
    for u in N_b1:
        assert P_b1.issubset(closure_of(u))
    assert P_a2.issubset(closure_of(1 << a2))
    assert P_b2.issubset(closure_of(1 << b2))
    assert P_p2.issubset(closure_of(mask_from(P2)))

    print(f"  64-node fiber: |neg|=10, |pos|=10, min_sum={min_sum}, 5 disjoint positive buckets (3+3+1+1+1=9 + P0UP1)  OK")
    return {
        "neg_count": len(neg_sets),
        "pos_count": len(pos_sets),
        "min_sum": min_sum,
        "five_bucket_disjoint_verified": True,
        "leftover_pos_with_empty": pf.fmt_sets(6, sorted(leftover_pos)),
    }


def verify_Dm4() -> Dict:
    global_rows = []
    for m in [3, 4, 5, 6]:
        t0 = time.time()
        k, edges = make_Dm4(m)
        w = [Fraction(1, k)] * k
        mv, _ = pf.picard_min_closure(k, edges, w)
        assert mv == 0
        k5f = is_k5_free_4graph(k, edges)
        if m == 3:
            assert not k5f  # K_6^(4)
        else:
            assert k5f
        row = {"m": m, "k": k, "num_edges": len(edges), "k5_free": k5f, "unif_min_cut": str(mv), "elapsed_sec": round(time.time() - t0, 3)}
        global_rows.append(row)
        print(f"  D_{m}^(4) (k={k:2d}, |E|={len(edges):2d}, K5free={str(k5f):5s}): unif_min_cut={mv} ({row['elapsed_sec']}s)")

    # Theorem 5(c): weight uniqueness & universal single-edge minimality
    min_rows = []
    for m in [3, 4, 5, 6, 8, 10, 15, 20]:
        k, edges = make_Dm4(m)
        a = [2 * i for i in range(m)]
        b = [2 * i + 1 for i in range(m)]
        # Uniqueness independent sets: transversals + T_j = P_j U {a_i : i not in {j, j+1}}
        assert is_independent(mask_from(a), edges)
        assert is_independent(mask_from(b), edges)
        for j in range(m):
            nj = (j + 1) % m
            Tj = mask_from([a[j], b[j]] + [a[i] for i in range(m) if i not in (j, nj)])
            assert is_independent(Tj, edges) and Tj.bit_count() == m

        # Type 1 deletion: e1 = P_0 U P_1 -> T1* = P_0 U P_1 U {a_3, ..., a_{m-1}}
        e1 = mask_from((a[0], b[0], a[1], b[1]))
        sub1 = [e for e in edges if e != e1]
        assert len(sub1) == len(edges) - 1
        T1 = mask_from([a[0], b[0], a[1], b[1]] + [a[i] for i in range(3, m)])
        assert (T1 & e1) == e1
        assert is_independent(T1, sub1), f"m={m}: T1 not indep!"
        assert T1.bit_count() == m + 1

        # Type 2 deletion: e2 = P_0 U {a_1, a_2} -> T2* = P_0 U {a_1, a_2, a_3, ..., a_{m-1}}
        e2 = mask_from((a[0], b[0], a[1], a[2]))
        sub2 = [e for e in edges if e != e2]
        assert len(sub2) == len(edges) - 1
        T2 = mask_from([a[0], b[0]] + [a[i] for i in range(1, m)])
        assert (T2 & e2) == e2
        assert is_independent(T2, sub2), f"m={m}: T2 not indep!"
        assert T2.bit_count() == m + 1

        row = {
            "m": m,
            "k": k,
            "num_edges": len(edges),
            "T1_size": T1.bit_count(),
            "T2_size": T2.bit_count(),
            "T_weight_unif": str(Fraction(m + 1, k)),
        }
        if m in (3, 4):
            r1 = pf.is_poonen_fc(k, sub1)
            r2 = pf.is_poonen_fc(k, sub2)
            assert r1["is_fc"] is False and r2["is_fc"] is False
            row["exact_drop_type1_t"] = r1["t_star"]
            row["exact_drop_type2_t"] = r2["t_star"]
        min_rows.append(row)
        extra = f" | exact t*=({row['exact_drop_type1_t']}, {row['exact_drop_type2_t']})" if m in (3, 4) else ""
        print(f"  D_{m:2d}^(4) minimality: |T1*|=|T2*|={m+1} (w={Fraction(m+1,k)} > 1/2)  OK{extra}")

    return {"global_verification": global_rows, "uniqueness_and_minimality": min_rows}


def verify_P_odd_4() -> Dict:
    rows = []
    for m in [5, 6, 7, 10, 15]:
        k, edges, w, pairs = make_P_odd_4(m)
        J = [1, 2] + list(range(4, m + 1))
        T_nu = mask_from([1, 2] + [pairs[j][0] for j in J])
        assert T_nu.bit_count() == m + 1
        assert is_independent(T_nu, edges)
        w_unif_nu = Fraction(m + 1, k)
        assert w_unif_nu > Fraction(1, 2)

        row = {"m": m, "k": k, "num_edges": len(edges), "T_nu_weight_unif": str(w_unif_nu)}
        if m == 5:
            t0 = time.time()
            k5f = is_k5_free_4graph(k, edges)
            assert k5f
            mv, _ = pf.picard_min_closure(k, edges, w)
            assert mv == 0
            mv_u, _ = pf.picard_min_closure(k, edges, [Fraction(1, k)] * k)
            assert mv_u < 0
            row["k5_free"] = k5f
            row["theorem_min_cut"] = str(mv)
            row["uniform_min_cut"] = str(mv_u)
            row["elapsed_sec"] = round(time.time() - t0, 3)
            print(f"  P_11^(4) (k=11, |E|={len(edges)}, K5free={k5f}): thm_cut={mv} | unif_cut={mv_u} | T_nu={w_unif_nu} ({row['elapsed_sec']}s)")
        else:
            print(f"  P_{k:2d}^(4) (k={k:2d}, |E|={len(edges):2d}): triple-disjoint OK | T_nu={w_unif_nu} (>1/2)  OK")
        rows.append(row)
    return {"verified": rows}


def verify_Dm5_and_complete() -> Dict:
    d5_rows = []
    for m in [4, 5]:
        t0 = time.time()
        k, edges = make_Dm5(m)
        mv, _ = pf.picard_min_closure(k, edges, [Fraction(1, k)] * k)
        assert mv == 0
        row = {"m": m, "k": k, "num_edges": len(edges), "unif_min_cut": str(mv), "elapsed_sec": round(time.time() - t0, 3)}
        d5_rows.append(row)
        print(f"  D_{m}^(5) (k={k:2d}, |E|={len(edges):2d}): unif_min_cut={mv} ({row['elapsed_sec']}s)")

    comp_rows = []
    for r in [2, 3, 4, 5]:
        k_ok = 2 * r - 2
        e_ok = [mask_from(c) for c in itertools.combinations(range(k_ok), r)]
        mv_ok, _ = pf.picard_min_closure(k_ok, e_ok, [Fraction(1, k_ok)] * k_ok)
        assert mv_ok == 0
        row = {"r": r, "k_ok": k_ok, "m_ok": len(e_ok), "unif_cut_ok": str(mv_ok)}
        if r >= 3:
            k_bad = 2 * r - 3
            e_bad = [mask_from(c) for c in itertools.combinations(range(k_bad), r)]
            mv_bad, _ = pf.picard_min_closure(k_bad, e_bad, [Fraction(1, k_bad)] * k_bad)
            assert mv_bad < 0
            row["k_bad"] = k_bad
            row["m_bad"] = len(e_bad)
            row["unif_cut_bad"] = str(mv_bad)
        comp_rows.append(row)
        print(f"  Complete r={r}: K_{k_ok}^({r}) (|E|={len(e_ok):2d}) -> {mv_ok}" + (f" | K_{k_bad}^({r}) -> {mv_bad}" if r >= 3 else ""))
    return {"Dm5": d5_rows, "complete_threshold": comp_rows}


def main():
    t0 = time.time()
    os.makedirs(os.path.join(BASE_DIR, "results"), exist_ok=True)
    print("=== 1. Theorem 5: 64-Node Fiber Proof for D_m^(4) ===")
    fib = verify_64node_fiber()
    print("\n=== 2. D_m^(4) Global Verification, K_5^(4)-Freeness & AC-FC Minimality ===")
    dm4 = verify_Dm4()
    print("\n=== 3. Corollary 5.1: Odd-k Non-Uniform 4-Uniform Family P_{2m+1}^(4) ===")
    podd4 = verify_P_odd_4()
    print("\n=== 4. 5-Uniform D_m^(5) & Complete Threshold K_{2r-2}^(r) ===")
    d5c = verify_Dm5_and_complete()

    out = {"fiber_64": fib, "Dm4": dm4, "P_odd_4": podd4, **d5c, "elapsed_sec": round(time.time() - t0, 2)}
    out_path = os.path.join(BASE_DIR, "results", "p3_r6_higher_unif.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {out_path} in {out['elapsed_sec']}s")


if __name__ == "__main__":
    main()
