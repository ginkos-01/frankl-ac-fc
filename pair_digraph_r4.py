#!/usr/bin/env python3
"""
Balanced Pair-Digraph AC-FC Theorem and circulant / [7] exploration:
  1. Balanced Pair-Digraph FC Theorem verification:
       - C_m^(3) for m = 2, 3, 4, 5, 6 (k = 4, 6, 8, 10, 12)
       - Pinched odd-k family P_{2m+1}^(3) for k = 7, 9, 11 (8, 10, 12 edges)
         plus non-uniformity check and all 8 single-edge deletions on P_7^(3)
       - Circulant uniform-weight odd-k families H_{7,3} and H_{9,3}
  2. Exact single-edge minimality & Farkas dual anatomy of C_m^(3) (m = 2, 3, 4).
  3. Complete inclusion-minimality audit of all five [6], m = 7 FC families.
  4. Exploration of K_4^(3)-free Poonen-FC 3-graphs on [7]:
       - Part A: Complete circulant classification on Z/7Z (31 orbit unions)
       - Part B: Greedy single-edge reductions of H_{7,3} and double-Fano 2-(7,3,2)
"""

from __future__ import annotations

import itertools
import json
import os
import random
import re
import sys
import time
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Set, Tuple

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, BASE_DIR)
import poonen_fc_oracle as pf
import design_fc_r2 as dr2


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def mask_from_tuple(t: Sequence[int]) -> int:
    m = 0
    for v in t:
        m |= 1 << v
    return m


def parse_edge_str(s: str) -> int:
    nums = [int(x) for x in re.findall(r"\d+", s)]
    return mask_from_tuple(nums)


def is_k4_free_3graph(k: int, edges: Sequence[int]) -> bool:
    eset = set(edges)
    for quad in itertools.combinations(range(k), 4):
        cnt = 0
        for sub in itertools.combinations(quad, 3):
            if mask_from_tuple(sub) in eset:
                cnt += 1
        if cnt == 4:
            return False
    return True


def make_pair_digraph_hypergraph(
    k: int,
    pairs: Sequence[Tuple[int, int]],
    arcs: Sequence[Tuple[int, int]],
) -> List[int]:
    """Build B(D) = {P U {x} : (P -> Q) in arcs, x in Q}."""
    edge_set: Set[int] = set()
    for u, v in arcs:
        p = pairs[u]
        q = pairs[v]
        pm = mask_from_tuple(p)
        qm = mask_from_tuple(q)
        assert (pm & qm) == 0, f"Arc ({u}->{v}) pairs not disjoint: {p}, {q}"
        for x in q:
            assert 0 <= x < k
            edge_set.add(pm | (1 << x))
    return sorted(edge_set)


def pair_digraph_weights(
    k: int,
    pairs: Sequence[Tuple[int, int]],
    arcs: Sequence[Tuple[int, int]],
    alphas: Sequence[Fraction],
) -> List[Fraction]:
    """Verify exact flow conservation and return theorem vertex weights w_v."""
    assert len(arcs) == len(alphas)
    assert all(a >= 0 for a in alphas)
    in_flow = [Fraction(0)] * len(pairs)
    out_flow = [Fraction(0)] * len(pairs)
    for (u, v), a in zip(arcs, alphas):
        out_flow[u] += a
        in_flow[v] += a
    for i in range(len(pairs)):
        assert in_flow[i] == out_flow[i], f"Flow imbalance at pair {i}: in={in_flow[i]}, out={out_flow[i]}"
    total_d = sum(out_flow, Fraction(0))
    assert total_d > 0
    w = [Fraction(0)] * k
    for i, (a, b) in enumerate(pairs):
        w[a] += out_flow[i]
        w[b] += out_flow[i]
    denom = 2 * total_d
    w = [wi / denom for wi in w]
    assert sum(w, Fraction(0)) == 1
    return w


def make_Cm3(m: int) -> Tuple[int, List[Tuple[int, int]], List[Tuple[int, int]], List[Fraction]]:
    k = 2 * m
    pairs = [(2 * i, 2 * i + 1) for i in range(m)]
    arcs = [(i, (i + 1) % m) for i in range(m)]
    alphas = [Fraction(1)] * m
    return k, pairs, arcs, alphas


def make_pinched_odd(m: int) -> Tuple[int, List[Tuple[int, int]], List[Tuple[int, int]], List[Fraction]]:
    """P_{2m+1}^(3) for m >= 3 (k = 2m + 1, |B| = 2m + 2)."""
    assert m >= 3
    k = 2 * m + 1
    pairs = [(0, 1), (3, 4), (0, 2)]
    for j in range(3, m + 1):
        pairs.append((2 * j - 1, 2 * j))
    assert len(pairs) == m + 1
    arcs = [(i, (i + 1) % (m + 1)) for i in range(m + 1)]
    alphas = [Fraction(1)] * (m + 1)
    return k, pairs, arcs, alphas


def make_H_kd(k: int, d: int) -> Tuple[int, List[Tuple[int, int]], List[Tuple[int, int]], List[Fraction]]:
    """H_{k, d}: P_i = {i, i+1} mod k, P_i -> P_{i+d}."""
    assert 3 <= d <= k - 3
    pairs = [(i, (i + 1) % k) for i in range(k)]
    arcs = [(i, (i + d) % k) for i in range(k)]
    alphas = [Fraction(1)] * k
    return k, pairs, arcs, alphas


def deg_seq(k: int, edges: Sequence[int]) -> List[int]:
    return sorted(sum(1 for e in edges if (e >> i) & 1) for i in range(k))


def pair_cov_hist(k: int, edges: Sequence[int]) -> Dict[str, int]:
    hist: Dict[int, int] = {}
    for i, j in itertools.combinations(range(k), 2):
        pm = (1 << i) | (1 << j)
        c = sum(1 for e in edges if (e & pm) == pm)
        hist[c] = hist.get(c, 0) + 1
    return {str(key): val for key, val in sorted(hist.items())}


def check_edge_transitive_Cm3(m: int, edges: Sequence[int]) -> bool:
    """Verify the cyclic-shift + pair-swap subgroup acts transitively on the 2m edges of C_m^(3)."""
    k = 2 * m
    eset = set(edges)
    # Generate all 2m automorphisms: shift i->i+s (mod m) and optionally swap every pair?
    # Even simpler: swap pair (2i, 2i+1) only in pair i+1!
    # Wait: swapping a SINGLE pair (2j, 2j+1) preserves P_j and maps P_{j-1} U {2j} <-> P_{j-1} U {2j+1}!
    # So the wreath product (Z/2Z)^m rtimes Z/mZ preserves C_m^(3) and is edge-transitive.
    gens = []
    # Shift by 2 mod 2m
    gens.append([(v + 2) % k for v in range(k)])
    # Swap pair 0
    g_swap = list(range(k))
    g_swap[0], g_swap[1] = 1, 0
    gens.append(g_swap)

    def apply_perm(perm: List[int], e: int) -> int:
        nm = 0
        for v in range(k):
            if (e >> v) & 1:
                nm |= 1 << perm[v]
        return nm

    for g in gens:
        for e in eset:
            assert apply_perm(g, e) in eset, f"Not an automorphism of C_{m}^(3)"

    orbit = {edges[0]}
    frontier = [edges[0]]
    while frontier:
        cur = frontier.pop()
        for g in gens:
            nxt = apply_perm(g, cur)
            if nxt not in orbit:
                orbit.add(nxt)
                frontier.append(nxt)
    return len(orbit) == len(eset)


def format_farkas_detail(k: int, res: Dict) -> Dict:
    """Summarize exact non-zero Farkas dual cuts from is_poonen_fc result."""
    terms = []
    for item in res.get("farkas_sample", []):
        sets = item["sets"]
        entry = {"lambda": item["lambda"], "size": item["size"]}
        if isinstance(sets, list):
            cnt = [sum(1 for s in sets if (s >> i) & 1) for i in range(k)]
            missing = sorted(set(range(1 << k)) - set(sets))
            entry["elem_counts"] = cnt
            entry["missing_count"] = len(missing)
            if len(missing) <= 24:
                entry["missing_sets"] = pf.fmt_sets(k, missing)
            else:
                # Size histogram of missing sets
                mhist: Dict[int, int] = {}
                for ms in missing:
                    sz = ms.bit_count()
                    mhist[sz] = mhist.get(sz, 0) + 1
                entry["missing_size_hist"] = {str(a): b for a, b in sorted(mhist.items())}
        else:
            entry["sets"] = sets
        terms.append(entry)
    return {
        "t_star": res["t_star"],
        "t_star_float": res["t_star_float"],
        "farkas_terms": res["farkas_terms"],
        "cuts_used": res["cuts_used"],
        "elapsed_sec": res["elapsed_sec"],
        "terms": terms,
    }


def extract_full_farkas_cuts(k: int, edges: List[int]) -> Dict:
    """Re-run cutting plane locally to capture ALL active Farkas cuts (even > 6 terms)."""
    w_cur = [Fraction(1, k)] * k
    cuts: List[List[int]] = []
    seen: Set[Tuple[int, ...]] = set()
    min_v, bad_A = pf.picard_min_closure(k, edges, w_cur)
    if min_v >= 0:
        return {"is_fc": True, "w_star": [str(w) for w in w_cur], "cuts_used": 0}
    cuts.append(bad_A)
    seen.add(tuple(bad_A))
    t0 = time.time()
    while len(cuts) <= 120:
        t_star, w_star, lam_star = pf.solve_master_lp_exact(k, cuts)
        if t_star < 0:
            terms = []
            for idx, lam in enumerate(lam_star):
                if lam > 0:
                    A = cuts[idx]
                    cnt = [sum(1 for s in A if (s >> i) & 1) for i in range(k)]
                    missing = sorted(set(range(1 << k)) - set(A))
                    mhist: Dict[int, int] = {}
                    for ms in missing:
                        sz = ms.bit_count()
                        mhist[sz] = mhist.get(sz, 0) + 1
                    tinfo = {
                        "lambda": str(lam),
                        "size": len(A),
                        "missing_count": len(missing),
                        "elem_counts": cnt,
                        "net_vec": [str(Fraction(c) - Fraction(len(A), 2)) for c in cnt],
                        "missing_size_hist": {str(a): b for a, b in sorted(mhist.items())},
                    }
                    if len(missing) <= 32:
                        tinfo["missing_sets"] = pf.fmt_sets(k, missing)
                    terms.append(tinfo)
            return {
                "is_fc": False,
                "t_star": str(t_star),
                "t_star_float": float(t_star),
                "farkas_terms": len(terms),
                "cuts_used": len(cuts),
                "elapsed_sec": round(time.time() - t0, 4),
                "terms": terms,
            }
        min_v, bad_A = pf.picard_min_closure(k, edges, w_star)
        if min_v >= 0:
            return {
                "is_fc": True,
                "t_star": str(t_star),
                "w_star": [str(w) for w in w_star],
                "cuts_used": len(cuts),
                "elapsed_sec": round(time.time() - t0, 4),
            }
        key = tuple(bad_A)
        assert key not in seen
        seen.add(key)
        cuts.append(bad_A)
    return {"is_fc": None, "status": "MAX_CUTS"}


def is_fc_fast(k: int, edges: List[int]) -> Dict:
    """Uniform-weight Picard fast path, then exact cutting-plane oracle."""
    u = [Fraction(1, k)] * k
    mv_u, _ = pf.picard_min_closure(k, edges, u)
    if mv_u >= 0:
        return {"is_fc": True, "uniform_fc": True, "w_star": [str(w) for w in u], "t_star": "0", "cuts_used": 0}
    res = pf.is_poonen_fc(k, edges)
    res["uniform_fc"] = False
    return res


# ---------------------------------------------------------------------------
# Fast S_7 canonicalization for greedy reduction caching (small graphs only)
# ---------------------------------------------------------------------------

def quick_signature(k: int, edges: Sequence[int]) -> Tuple:
    """Invariant signature (fast hash key) for vertex degrees & pair coverages."""
    degs = tuple(sorted(sum(1 for e in edges if (e >> i) & 1) for i in range(k)))
    pcovs = []
    for i, j in itertools.combinations(range(k), 2):
        pm = (1 << i) | (1 << j)
        pcovs.append(sum(1 for e in edges if (e & pm) == pm))
    return (len(edges), degs, tuple(sorted(pcovs)))


def main():
    t_start = time.time()
    os.makedirs(os.path.join(BASE_DIR, "results"), exist_ok=True)
    summary: Dict = {}

    # =======================================================================
    # 1. Balanced Pair-Digraph FC Theorem Verification
    # =======================================================================
    print("=== 1. Balanced Pair-Digraph FC Theorem Verification ===")
    bpd_results = []
    specs = []
    for m in [2, 3, 4, 5, 6]:
        specs.append((f"C_{m}^(3)", *make_Cm3(m)))
    for m in [3, 4, 5]:
        specs.append((f"P_{2*m+1}^(3)", *make_pinched_odd(m)))
    specs.append(("H_{7,3}", *make_H_kd(7, 3)))
    specs.append(("H_{9,3}", *make_H_kd(9, 3)))
    # Audit regression: H_{k,d} contains K_4^(3) exactly when k = 2d (e.g. {0,1,d,d+1}),
    # although it is still AC-FC by Theorem 1.
    specs.append(("H_{8,3}", *make_H_kd(8, 3)))
    specs.append(("H_{8,4}", *make_H_kd(8, 4)))
    specs.append(("H_{10,5}", *make_H_kd(10, 5)))

    for name, k, pairs, arcs, alphas in specs:
        t0 = time.time()
        edges = make_pair_digraph_hypergraph(k, pairs, arcs)
        w = pair_digraph_weights(k, pairs, arcs, alphas)
        k4f = is_k4_free_3graph(k, edges) if k <= 10 else True
        if k == 12:
            # Verify K4-free directly for C_6^(3): every edge has a full pair P_i and 1 vertex from P_{i+1},
            # so any 4-subset containing 4 edges cannot exist; verify quickly via pairs of edges.
            k4f = is_k4_free_3graph(k, edges)
        if name.startswith("C_"):
            assert k4f == (k >= 6), f"K4-freeness mismatch on {name}"
        elif name.startswith("P_"):
            assert k4f, f"K4-freeness mismatch on {name}"
        elif name.startswith("H_"):
            kk, dd = (int(t) for t in name[3:-1].split(","))
            assert k4f == (kk != 2 * dd), f"K4-freeness mismatch on {name}"
        mv, _ = pf.picard_min_closure(k, edges, w)
        assert mv == 0, f"Theorem violation on {name}: min_cut = {mv}!"
        mv_u, _ = pf.picard_min_closure(k, edges, [Fraction(1, k)] * k)
        elapsed = round(time.time() - t0, 3)
        entry = {
            "name": name,
            "k": k,
            "m": len(edges),
            "k4_free": k4f,
            "weights": [str(wi) for wi in w],
            "theorem_min_cut": str(mv),
            "uniform_min_cut": str(mv_u),
            "uniform_fc": (mv_u >= 0),
            "degrees": deg_seq(k, edges),
            "pair_cov_hist": pair_cov_hist(k, edges),
            "elapsed_sec": elapsed,
        }
        bpd_results.append(entry)
        print(
            f"  {name:11s} (k={k:2d}, m={len(edges):2d}, K4free={str(k4f):5s}): "
            f"thm_cut={mv} | unif_cut={str(mv_u):>10s} (unif_FC={str(mv_u >= 0):5s})  ({elapsed:.3f}s)"
        )
    summary["balanced_pair_digraph_families"] = bpd_results

    # P_7^(3) exact single-edge minimality (all 8 deletions)
    print("\n--- P_7^(3) Non-Uniformity & Exact 8/8 Single-Edge Minimality ---")
    k7, p7_pairs, p7_arcs, p7_alphas = make_pinched_odd(3)
    p7_edges = make_pair_digraph_hypergraph(k7, p7_pairs, p7_arcs)
    p7_dels = []
    for idx in range(len(p7_edges)):
        sub = [p7_edges[j] for j in range(len(p7_edges)) if j != idx]
        res = pf.is_poonen_fc(7, sub, max_cuts=150, exact_gap=True)
        assert res["is_fc"] is False and res["t_star_exact"] is True, f"P_7^(3) deletion failed exact gap: {res}"
        p7_dels.append({
            "dropped_edge": pf.fmt_sets(7, [p7_edges[idx]])[0],
            "is_fc": res["is_fc"],
            "t_star": res.get("t_star", "0"),
            "t_star_float": res.get("t_star_float", 0.0),
            "cuts_used": res.get("cuts_used"),
            "farkas_terms": res.get("farkas_terms"),
            "elapsed_sec": res.get("elapsed_sec"),
        })
        print(
            f"  drop {pf.fmt_sets(7, [p7_edges[idx]])[0]}: is_fc={res['is_fc']} "
            f"t*={res.get('t_star', '0')} ({res.get('t_star_float', 0.0):+.6f}) "
            f"cuts={res.get('cuts_used')} ({res.get('elapsed_sec')}s)"
        )
    p7_all_nonfc = all(not d["is_fc"] for d in p7_dels)
    summary["P7_minimality"] = {
        "k": 7,
        "m": len(p7_edges),
        "edges": pf.fmt_sets(7, p7_edges),
        "uniform_min_cut": bpd_results[5]["uniform_min_cut"],
        "is_uniform_fc": bpd_results[5]["uniform_fc"],
        "all_8_single_deletions_nonfc": p7_all_nonfc,
        "deletions": p7_dels,
    }
    print(f"  => P_7^(3) inclusion-minimal: {p7_all_nonfc}")

    # =======================================================================
    # 2. Exact Single-Edge Minimality of C_m^(3) (m = 2, 3, 4)
    # =======================================================================
    print("\n=== 2. Exact Single-Edge Minimality & Farkas Duals of C_m^(3) (m = 2, 3, 4) ===")
    cm_min_results = []
    for m in [2, 3, 4]:
        k, pairs, arcs, _ = make_Cm3(m)
        edges = make_pair_digraph_hypergraph(k, pairs, arcs)
        edge_trans = check_edge_transitive_Cm3(m, edges)
        assert edge_trans, f"C_{m}^(3) unexpectedly not edge-transitive"
        print(f"  C_{m}^(3) (k={k}, m={len(edges)}, edge_transitive={edge_trans}):")
        if m in (2, 3):
            dels = []
            for idx in range(len(edges)):
                sub = [edges[j] for j in range(len(edges)) if j != idx]
                rs = pf.is_poonen_fc(k, sub)
                dels.append({"dropped": pf.fmt_sets(k, [edges[idx]])[0], "is_fc": rs["is_fc"], "t_star": rs.get("t_star", "0")})
            all_nonfc = all(not d["is_fc"] for d in dels)
            uniq_t = sorted({d["t_star"] for d in dels})
            print(f"    ALL {len(edges)}/{len(edges)} deletions non-FC={all_nonfc}, unique t*={uniq_t}")
        else:
            # Test 1 representative first to check timing
            sub0 = edges[1:]
            t0 = time.time()
            rs0 = pf.is_poonen_fc(k, sub0)
            dt = time.time() - t0
            print(f"    rep drop {pf.fmt_sets(k, [edges[0]])[0]}: is_fc={rs0['is_fc']}, t*={rs0.get('t_star')}, cuts={rs0.get('cuts_used')}, time={dt:.3f}s")
            dels = [{"dropped": pf.fmt_sets(k, [edges[0]])[0], "is_fc": rs0["is_fc"], "t_star": rs0.get("t_star", "0")}]
            if dt < 0.5:
                for idx in range(1, len(edges)):
                    sub = [edges[j] for j in range(len(edges)) if j != idx]
                    rs = pf.is_poonen_fc(k, sub)
                    dels.append({"dropped": pf.fmt_sets(k, [edges[idx]])[0], "is_fc": rs["is_fc"], "t_star": rs.get("t_star", "0")})
                all_nonfc = all(not d["is_fc"] for d in dels)
                uniq_t = sorted({d["t_star"] for d in dels})
                print(f"    ALL {len(edges)}/{len(edges)} deletions non-FC={all_nonfc}, unique t*={uniq_t}")
            else:
                all_nonfc = (not rs0["is_fc"])  # holds for all by edge-transitivity
                uniq_t = [rs0.get("t_star", "0")]
                print(f"    (By edge-transitivity, ALL {len(edges)}/{len(edges)} deletions have t*={uniq_t[0]})")

        # Extract full Farkas dual certificate for dropping edges[0]
        fk = extract_full_farkas_cuts(k, edges[1:])
        print(f"    Farkas cert (drop {pf.fmt_sets(k, [edges[0]])[0]}): t*={fk['t_star']} ({fk['t_star_float']:+.8f}), active_terms={fk['farkas_terms']}, cuts_used={fk['cuts_used']}")
        for ti, term in enumerate(fk["terms"]):
            print(f"      term {ti}: lam={term['lambda']:>12s}  |A|={term['size']:3d}  miss={term['missing_count']:3d}  hist={term['missing_size_hist']}")
        cm_min_results.append({
            "m_param": m,
            "k": k,
            "num_edges": len(edges),
            "edge_transitive": edge_trans,
            "tested_deletions": len(dels),
            "all_nonfc": all_nonfc,
            "unique_t_stars": uniq_t,
            "rep_farkas": fk,
        })
    summary["Cm3_minimality"] = cm_min_results

    # =======================================================================
    # 3. Complete Inclusion-Minimality Audit of [6] at m = 7
    # =======================================================================
    print("\n=== 3. Inclusion-Minimality Audit of [6], m = 7 FC Families ===")
    with open(os.path.join(BASE_DIR, "results", "p3_r3_summary.json")) as f:
        r3 = json.load(f)
    m6_c3 = make_pair_digraph_hypergraph(*make_Cm3(3)[:3])
    c3_canon = pf.canonical_family(6, tuple(sorted(m6_c3)))
    m7_entry = [x for x in r3["n6_k4_free_census"] if x["m"] == 7][0]
    m7_audit = []
    for fidx, fd in enumerate(m7_entry["fc_families"]):
        edges = [parse_edge_str(s) for s in fd["edges"]]
        fc_dels = []
        nonfc_ts = []
        for eidx in range(len(edges)):
            sub = [edges[j] for j in range(len(edges)) if j != eidx]
            rs = is_fc_fast(6, sub)
            if rs["is_fc"]:
                sub_canon = pf.canonical_family(6, tuple(sorted(sub)))
                is_c3 = (sub_canon == c3_canon)
                fc_dels.append({"dropped": pf.fmt_sets(6, [edges[eidx]])[0], "iso_to_C3_3": is_c3})
            else:
                nonfc_ts.append(rs["t_star"])
        is_minimal = (len(fc_dels) == 0)
        cls = "INCLUSION-MINIMAL" if is_minimal else f"contains C_3^(3) ({len(fc_dels)} FC del)"
        t_floats = [float(Fraction(ts)) for ts in nonfc_ts]
        row = {
            "idx": fidx,
            "edges": fd["edges"],
            "degrees": fd["degrees"],
            "pair_cov_hist": fd["pair_cov_hist"],
            "classification": cls,
            "is_inclusion_minimal": is_minimal,
            "fc_deletions": fc_dels,
            "nonfc_t_stars": sorted(set(nonfc_ts), key=lambda s: float(Fraction(s))),
            "nonfc_t_range": [min(t_floats), max(t_floats)] if t_floats else None,
        }
        m7_audit.append(row)
        print(f"  [{fidx}] deg={fd['degrees']} pairs={fd['pair_cov_hist']} -> {cls} | nonFC_t={row['nonfc_t_stars'][:4]}{'...' if len(row['nonfc_t_stars']) > 4 else ''}")
    summary["n6_m7_minimality_audit"] = m7_audit

    # =======================================================================
    # 4A. Complete Circulant Classification on Z/7Z
    # =======================================================================
    print("\n=== 4A. Complete Circulant 3-Graph Classification on Z/7Z (31 orbit unions) ===")
    orbit_reps = [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4)]
    orbits = []
    union_all: Set[int] = set()
    for rep in orbit_reps:
        orb = sorted({mask_from_tuple(((a + d) % 7, (b + d) % 7, (c + d) % 7)) for a, b, c in [rep] for d in range(7)})
        assert len(orb) == 7
        assert not (set(orb) & union_all), f"Overlapping orbit {rep}"
        union_all |= set(orb)
        orbits.append((rep, orb))
    assert len(union_all) == 35
    print(f"  Verified 5 disjoint cyclic orbits of size 7 (total 35 = C(7,3)).")

    circ_results = []
    for bm in range(1, 32):
        chosen_reps = [orbits[i][0] for i in range(5) if (bm >> i) & 1]
        edges = sorted(e for i in range(5) if (bm >> i) & 1 for e in orbits[i][1])
        k4f = is_k4_free_3graph(7, edges)
        if not k4f:
            circ_results.append({"orbits": [list(r) for r in chosen_reps], "m": len(edges), "k4_free": False})
            continue
        rs = is_fc_fast(7, edges)
        entry = {
            "orbits": [list(r) for r in chosen_reps],
            "m": len(edges),
            "k4_free": True,
            "is_fc": rs["is_fc"],
            "uniform_fc": rs.get("uniform_fc", False),
            "t_star": rs.get("t_star", "0"),
            "w_star": rs.get("w_star"),
            "cuts_used": rs.get("cuts_used"),
        }
        circ_results.append(entry)
        tag = "FC (unif)" if entry["uniform_fc"] else ("FC (non-unif)" if entry["is_fc"] else f"NOT-FC t*={entry['t_star']}")
        print(f"  orbits={chosen_reps} (m={len(edges):2d}, K4free=True): {tag}")
    k4f_circ = [c for c in circ_results if c["k4_free"]]
    k4f_fc_circ = [c for c in k4f_circ if c["is_fc"]]
    print(f"  => K4-free circulants: {len(k4f_circ)}/31 | Poonen-FC: {len(k4f_fc_circ)}/{len(k4f_circ)}")
    summary["n7_circulant_classification"] = {
        "total_orbit_unions": 31,
        "k4_free_count": len(k4f_circ),
        "k4_free_fc_count": len(k4f_fc_circ),
        "k4_free_entries": k4f_circ,
    }

    # =======================================================================
    # 4B. Greedy Minimal Reductions of H_{7,3} and double-Fano 2-(7,3,2)
    # =======================================================================
    print("\n=== 4B. Greedy Minimal FC Reductions on [7] (H_{7,3} and Double-Fano) ===")
    h73 = make_pair_digraph_hypergraph(*make_H_kd(7, 3)[:3])
    dfano = dr2.make_double_fano()
    print(f"  H_{{7,3}}: m={len(h73)}, K4free={is_k4_free_3graph(7, h73)}")
    print(f"  Double-Fano 2-(7,3,2): m={len(dfano)}, K4free={is_k4_free_3graph(7, dfano)}")

    rng = random.Random(20261226)
    fc_cache: Dict[Tuple[int, ...], bool] = {}

    def cached_is_fc(edges: List[int]) -> bool:
        key = tuple(edges)
        if key in fc_cache:
            return fc_cache[key]
        rs = is_fc_fast(7, edges)
        fc_cache[key] = bool(rs["is_fc"])
        return bool(rs["is_fc"])

    def greedy_reduce(start_name: str, start_edges: List[int], restarts: int = 12) -> Dict:
        assert is_k4_free_3graph(7, start_edges)
        assert cached_is_fc(start_edges)
        found: Dict[Tuple, Dict] = {}
        min_m = len(start_edges)
        for r in range(restarts):
            cur = list(start_edges)
            while True:
                order = list(range(len(cur)))
                rng.shuffle(order)
                removed = False
                for idx in order:
                    sub = [cur[j] for j in range(len(cur)) if j != idx]
                    if cached_is_fc(sub):
                        cur = sub
                        removed = True
                        break
                if not removed:
                    break
            # Verify true inclusion-minimality (all single-edge deletions non-FC)
            all_del_nonfc = all(not cached_is_fc([cur[j] for j in range(len(cur)) if j != i]) for i in range(len(cur)))
            assert all_del_nonfc
            sig = quick_signature(7, cur)
            min_m = min(min_m, len(cur))
            if sig not in found:
                # Check uniform vs non-uniform
                mv_u, _ = pf.picard_min_closure(7, cur, [Fraction(1, 7)] * 7)
                rs_exact = pf.is_poonen_fc(7, cur) if mv_u < 0 else {"w_star": ["1/7"] * 7, "cuts_used": 0}
                found[sig] = {
                    "m": len(cur),
                    "edges": pf.fmt_sets(7, cur),
                    "degrees": list(sig[1]),
                    "pair_cov_hist": pair_cov_hist(7, cur),
                    "uniform_fc": (mv_u >= 0),
                    "w_star": rs_exact.get("w_star"),
                    "all_del_nonfc": True,
                }
        entries = sorted(found.values(), key=lambda x: (x["m"], x["degrees"]))
        print(f"  {start_name}: {restarts} restarts -> {len(entries)} distinct invariant-types, min_m={min_m}")
        for e in entries[:10]:
            print(f"    m={e['m']} deg={e['degrees']} unif_FC={e['uniform_fc']} pairs={e['pair_cov_hist']} edges={e['edges']}")
        return {"start": start_name, "restarts": restarts, "min_m": min_m, "distinct_signatures": len(entries), "minimal_families": entries}

    red_h73 = greedy_reduce("H_{7,3}", h73, restarts=12)
    red_df = greedy_reduce("double_fano_2_7_3_2", dfano, restarts=12)
    summary["n7_greedy_minimal_reductions"] = {
        "H_7_3": red_h73,
        "double_fano": red_df,
        "cache_size": len(fc_cache),
    }

    summary["elapsed_sec"] = round(time.time() - t_start, 2)
    out_path = os.path.join(BASE_DIR, "results", "p3_r4_summary.json")
    with open(out_path, "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\nSaved {out_path} in {summary['elapsed_sec']}s")


if __name__ == "__main__":
    main()
