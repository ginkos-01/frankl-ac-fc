#!/usr/bin/env python3
"""
Complete Exact Poonen-FC Classification of ALL non-isomorphic K_4^(3)-free
3-uniform hypergraphs on [7] with m = 8, min_deg >= 1, and no common vertex.
Combines C++ Dinic pre-screen hits (results/n7_m8_fc.txt) with parallel 4-core
exact Fraction Simplex + Dinic oracle on 100% of results/n7_m8_candidates.txt.
"""

from __future__ import annotations

import itertools
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from typing import Dict, List, Optional, Tuple

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, BASE_DIR)
import poonen_fc_oracle as pf
import pair_digraph_r4 as r4
import theorems_r5 as tr5


def worker_eval(item: Tuple[int, List[int]]) -> Dict:
    idx, edges = item
    try:
        res = pf.is_poonen_fc(7, edges, max_cuts=120)
        return {"idx": idx, "edges": edges, "res": res, "error": None}
    except Exception as exc:
        return {"idx": idx, "edges": edges, "res": None, "error": str(exc)}


def aut_order_7(edges: List[int]) -> int:
    eset = set(edges)
    # Use vertex degree partition to speed up S_7 check
    degs = [sum(1 for e in edges if (e >> i) & 1) for i in range(7)]
    buckets: Dict[int, List[int]] = {}
    for v in range(7):
        buckets.setdefault(degs[v], []).append(v)
    groups = [buckets[d] for d in sorted(buckets)]

    def gen_perms(gi: int, cur: List[int]):
        if gi == len(groups):
            yield cur
            return
        g = groups[gi]
        for p in itertools.permutations(g):
            for a, b in zip(g, p):
                cur[a] = b
            yield from gen_perms(gi + 1, cur)

    cnt = 0
    buf = [0] * 7
    for perm in gen_perms(0, buf):
        ok = True
        for e in edges:
            nm = 0
            for i in range(7):
                if (e >> i) & 1:
                    nm |= 1 << perm[i]
            if nm not in eset:
                ok = False
                break
        if ok:
            cnt += 1
    return cnt


def is_iso_7(e1: List[int], e2: List[int]) -> bool:
    if len(e1) != len(e2):
        return False
    d1 = [sum(1 for e in e1 if (e >> i) & 1) for i in range(7)]
    d2 = [sum(1 for e in e2 if (e >> i) & 1) for i in range(7)]
    if sorted(d1) != sorted(d2):
        return False
    b1: Dict[int, List[int]] = {}
    b2: Dict[int, List[int]] = {}
    for v in range(7):
        b1.setdefault(d1[v], []).append(v)
        b2.setdefault(d2[v], []).append(v)
    ds = sorted(b1)
    s2 = set(e2)

    def rec(gi: int, pmap: List[int]) -> bool:
        if gi == len(ds):
            for e in e1:
                nm = 0
                for i in range(7):
                    if (e >> i) & 1:
                        nm |= 1 << pmap[i]
                if nm not in s2:
                    return False
            return True
        g1, g2 = b1[ds[gi]], b2[ds[gi]]
        for perm in itertools.permutations(g2):
            for a, b in zip(g1, perm):
                pmap[a] = b
            if rec(gi + 1, pmap):
                return True
        return False

    return rec(0, [0] * 7)


def make_known_m8() -> Dict[str, List[int]]:
    p7 = r4.make_pair_digraph_hypergraph(*r4.make_pinched_odd(3)[:3])
    df8 = sorted(r4.parse_edge_str(s) for s in [
        "{0,1,3}", "{2,4,5}", "{0,2,6}", "{1,2,6}",
        "{0,4,6}", "{3,4,6}", "{1,5,6}", "{3,5,6}",
    ])
    _, g2, _ = tr5.make_Gm3(2)
    return {"P_7^(3)": sorted(p7), "df8 (cone(C6)+2T)": sorted(df8), "G_2^(3) (cone(2xC3)+2T)": sorted(g2)}


def relabel_to_6_if_isolated(edges: List[int]) -> Optional[List[int]]:
    verts = sorted({i for e in edges for i in range(7) if (e >> i) & 1})
    if len(verts) > 6:
        return None
    vmap = {v: i for i, v in enumerate(verts)}
    return sorted(sum(1 << vmap[i] for i in range(7) if (e >> i) & 1) for e in edges)


def main():
    t0 = time.time()
    cand_path = os.path.join(BASE_DIR, "results", "n7_m8_candidates.txt")
    fc_path = os.path.join(BASE_DIR, "results", "n7_m8_fc.txt")

    candidates: List[Tuple[int, List[int]]] = []
    with open(cand_path) as f:
        for idx, line in enumerate(f):
            line = line.strip()
            if line:
                candidates.append((idx, [int(x) for x in line.split()]))

    pre_fc: List[Tuple[str, List[int]]] = []
    if os.path.exists(fc_path):
        with open(fc_path) as f:
            for line in f:
                parts = line.strip().split()
                if parts:
                    pre_fc.append((parts[0], [int(x) for x in parts[1:]]))

    print(f"=== Complete Exact [7], m=8 K_4^(3)-free Poonen-FC Classification ===")
    print(f"  Pre-screened FC hits: {len(pre_fc)} | Candidates for exact oracle: {len(candidates)}")

    all_fc_raw: List[Dict] = []
    for tag, edges in pre_fc:
        rs = pf.is_poonen_fc(7, edges, max_cuts=120)
        assert rs["is_fc"] is True, f"Pre-screen hit failed exact check: {tag} {edges}"
        all_fc_raw.append({"source": f"cpp_{tag}", "edges": sorted(edges), "res": rs})

    errors = 0
    maxcuts = 0
    best_t: Optional[Fraction] = None
    best_info = None
    done = 0
    t_or = time.time()
    with ProcessPoolExecutor(max_workers=4) as ex:
        for item in ex.map(worker_eval, candidates, chunksize=25):
            done += 1
            if item["error"] is not None:
                errors += 1
                print(f"  [ERROR idx={item['idx']}]: {item['error']}")
                continue
            res = item["res"]
            if res.get("is_fc") is True:
                all_fc_raw.append({"source": f"oracle_{item['idx']}", "edges": sorted(item["edges"]), "res": res})
                best_t = Fraction(0)
            elif res.get("is_fc") is False:
                tv = Fraction(res["t_star"])
                if best_t is None or tv > best_t:
                    best_t = tv
                    best_info = (res["t_star"], r4.deg_seq(7, item["edges"]), pf.fmt_sets(7, item["edges"]))
            else:
                maxcuts += 1
                print(f"  [MAX_CUTS idx={item['idx']}]: {res}")
            if done % 500 == 0 or done == len(candidates):
                print(
                    f"  progress {done}/{len(candidates)} | oracle_fc={len(all_fc_raw)-len(pre_fc)} "
                    f"| errors={errors} maxcuts={maxcuts} | dt={time.time()-t_or:.1f}s"
                )

    print(f"\n  Oracle complete: total FC hits = {len(all_fc_raw)} (errors={errors}, maxcuts={maxcuts})")

    # Build reference canonical forms for C_3^(3) and [6], m=7 FC families
    c3_canon = pf.canonical_family(6, tuple(sorted(r4.make_pair_digraph_hypergraph(*r4.make_Cm3(3)[:3]))))
    r3_path = os.path.join(BASE_DIR, "results", "p3_r3_summary.json")
    n6_m7_canons = {}
    with open(r3_path) as f:
        r3 = json.load(f)
    m7_fams = [x for x in r3["n6_k4_free_census"] if x["m"] == 7][0]["fc_families"]
    for i, fd in enumerate(m7_fams):
        ed = sorted(r4.parse_edge_str(s) for s in fd["edges"])
        n6_m7_canons[i] = pf.canonical_family(6, tuple(ed))

    known_m8 = make_known_m8()

    # Audit every FC hit!
    minimal_fams = []
    reducible_fams = []
    for hidx, item in enumerate(all_fc_raw):
        edges = item["edges"]
        assert r4.is_k4_free_3graph(7, edges)
        w_star = [Fraction(x) for x in item["res"]["w_star"]]
        mv_check, _ = pf.picard_min_closure(7, edges, w_star)
        assert mv_check == 0, f"FC hit {hidx} failed w* verification: {mv_check}"
        mv_u, _ = pf.picard_min_closure(7, edges, [Fraction(1, 7)] * 7)
        unif_fc = (mv_u >= 0)

        # Test all 8 single-edge deletions
        fc_dels = []
        nonfc_ts = []
        for ei in range(len(edges)):
            sub = [edges[j] for j in range(len(edges)) if j != ei]
            rs_del = pf.is_poonen_fc(7, sub, max_cuts=120)
            if rs_del["is_fc"] is True:
                sub6 = relabel_to_6_if_isolated(sub)
                tag = "7v_m7_pendant_C3"
                if sub6 is not None:
                    sc = pf.canonical_family(6, tuple(sub6))
                    matched = [f"n6_m7[{k}]" for k, v in n6_m7_canons.items() if v == sc]
                    tag = matched[0] if matched else "n6_m7_other"
                fc_dels.append({"dropped": pf.fmt_sets(7, [edges[ei]])[0], "reduces_to": tag, "w_star_sub": rs_del["w_star"]})
            else:
                nonfc_ts.append(rs_del["t_star"])

        degs = r4.deg_seq(7, edges)
        pairs = r4.pair_cov_hist(7, edges)
        w_zero = sum(1 for wi in w_star if wi == 0)
        is_min = (len(fc_dels) == 0)

        if is_min:
            exact_del_ts = []
            for ei in range(len(edges)):
                sub = [edges[j] for j in range(len(edges)) if j != ei]
                rs_ex = pf.is_poonen_fc(7, sub, max_cuts=200, exact_gap=True)
                assert rs_ex["is_fc"] is False and rs_ex["t_star_exact"] is True, (
                    f"Exact deletion gap failed: {rs_ex}"
                )
                exact_del_ts.append(rs_ex["t_star"])
            aut = aut_order_7(edges)
            known_match = [k for k, ref in known_m8.items() if is_iso_7(edges, ref)]
            rec = {
                "id": len(minimal_fams),
                "source": item["source"],
                "known_match": known_match[0] if known_match else "NEW",
                "edges": pf.fmt_sets(7, edges),
                "degrees": degs,
                "pair_cov_hist": pairs,
                "w_star": [str(x) for x in w_star],
                "uniform_fc": unif_fc,
                "uniform_min_cut": str(mv_u),
                "aut_order": aut,
                "cuts_used": item["res"]["cuts_used"],
                "zero_weight_vertices": w_zero,
                "nonfc_del_t_stars": sorted(set(exact_del_ts), key=lambda s: float(Fraction(s))),
                "nonfc_del_t_stars_exact": True,
            }
            minimal_fams.append(rec)
            print(
                f"  [MINIMAL #{rec['id']:2d}] {rec['known_match']:24s} deg={degs} unif_FC={unif_fc} "
                f"unif_cut={mv_u} |Aut|={aut} w*={rec['w_star']} edges={rec['edges']}"
            )
        else:
            red_types = sorted({d["reduces_to"] for d in fc_dels})
            reducible_fams.append({
                "source": item["source"],
                "degrees": degs,
                "pair_cov_hist": pairs,
                "w_star": [str(x) for x in w_star],
                "uniform_fc": unif_fc,
                "zero_weight_vertices": w_zero,
                "fc_del_count": len(fc_dels),
                "reduces_to": red_types,
                "edges": pf.fmt_sets(7, edges),
            })

    # Summarize reducible breakdown
    red_summary: Dict[str, int] = {}
    for rf in reducible_fams:
        key = ",".join(rf["reduces_to"])
        red_summary[key] = red_summary.get(key, 0) + 1

    print(f"\n=== SUMMARY [7], m=8 (md>=1, no_common) ===")
    print(f"  Pre-screen FC: {len(pre_fc)} | Oracle tested: {len(candidates)} | Errors: {errors} | MaxCuts: {maxcuts}")
    print(f"  TOTAL FC: {len(all_fc_raw)} -> INCLUSION-MINIMAL: {len(minimal_fams)} | REDUCIBLE: {len(reducible_fams)}")
    print(f"  Minimal uniform-FC count: {sum(1 for x in minimal_fams if x['uniform_fc'])}")
    print(f"  Reducible breakdown: {red_summary}")

    out = {
        "m": 8,
        "pre_screen_fc": len(pre_fc),
        "oracle_candidates_tested": len(candidates),
        "errors": errors,
        "max_cuts_exceeded": maxcuts,
        "total_fc_md1_nocommon": len(all_fc_raw),
        "inclusion_minimal_count": len(minimal_fams),
        "reducible_count": len(reducible_fams),
        "reducible_breakdown": red_summary,
        "inclusion_minimal_families": minimal_fams,
        "reducible_families": reducible_fams,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    out_path = os.path.join(BASE_DIR, "results", "p3_r5_n7_m8_census.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"Saved {out_path} in {out['elapsed_sec']}s")


if __name__ == "__main__":
    main()
