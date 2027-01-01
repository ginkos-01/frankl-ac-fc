#!/usr/bin/env python3
r"""
Exact Rational Poonen FC-Family Oracle for Frankl's Union-Closed Sets Conjecture (1979).

Uses:
  1. Exact Integer Dinic Max-Flow / Min-Cut (Picard's maximum-weight closure reduction)
     on the union-closure digraph D_B over V = 2^{[k]} (arcs A -> A U B for B in B).
  2. Exact Rational Two-Phase Simplex Solver (in pure `fractions.Fraction`, with Bland's
     anti-cycling rule!) for the cutting-plane master LP:
       maximize t
       subject to w_i >= 0, sum_{i=1}^k w_i = 1,
                  sum_{i=1}^k n_i(A_m) w_i - (1/2)|A_m| >= t  for all cuts A_m.
  3. Terminates in finite exact steps with EITHER:
       - Exact Rational FC Certificate w* in Q_{>=0}^k (sum w_i* = 1) verified by ONE final
         exact integer Min-Cut check showing min_A (sum_{i in A} w_i* - 1/2) >= 0 for ALL
         nonempty B-closed A subset 2^{[k]}!
       - Exact Rational Farkas Dual Certificate lambda_m in Q_{>=0} (sum lambda_m = 1) on
         B-closed families A_1,...,A_M such that sum_m lambda_m (n_i(A_m) - (1/2)|A_m|) < 0
         for EVERY i in [k] (proving B is NOT AC-FC!). By default (exact_gap=False),
         is_poonen_fc stops as soon as the master LP drops below 0, returning a sound
         Farkas upper bound (t_star_exact=False, guaranteeing t*_{AC-FC} <= t_ub < 0);
         passing exact_gap=True continues adding violated cuts to minimax convergence
         (min_v == t_star, t_star_exact=True) to compute the exact gap t*_{AC-FC}.

IMPORTANT TERMINOLOGY CLARIFICATION (Standard Poonen-FC vs. Action-Closed FC):
  - *Standard Poonen-FC* (Poonen 1992): there exist weights w in Delta_{k-1} such that
    sum_{A in A} (sum_{i in A} w_i - 1/2) >= 0 for every *union-closed* B-absorbing family
    A subset 2^{[k]} (satisfying BOTH A U A = A AND A U B subset A (equivalently A U <B> subset A); i.e., internal union-closure).
  - *Action-Closed FC (AC-FC / Picard linear-closure FC)*: what `picard_min_closure` and
    `is_poonen_fc` actually decide! They drop internal union-closure A U A = A and require
    sum_{A in A} (sum_{i in A} w_i - 1/2) >= 0 for ALL B-closed families A subset 2^{[k]}
    (only A in A, B in B => A U B in A).
  - Implication:  AC-FC  ==>  Standard Poonen-FC  ==>  Frankl's conjecture for all G >= B.
  - Strictly stronger: k4_three_3sets (Poonen 1992), star_{k,3} (contains three 3-subsets of a 4-set; Poonen 1992), and Fano
    (Maric et al. 2012) are standard Poonen-FC, yet FAIL AC-FC (e.g. Theorem 2 proves
    t*_{AC}(star_{k,3}) = -1/(2(k-2))).
  - All positive certificates (`is_fc == True`, `min_cut == 0`) strictly certify BOTH
    AC-FC and standard Poonen-FC. Negative Farkas certificates refute AC-FC (NOT standard
    Poonen-FC). Function names are preserved for backward compatibility.

CLOSURE DIGRAPH D_B:
  For every A subset [k] and every B in B: add directed arc A -> (A U B) if A U B != A.
  Any out-closed subset A satisfies: A in A, B in B => A U B in A (no exception for empty set).
"""

from __future__ import annotations

import itertools
import json
import math
import time
from collections import deque
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Set, Tuple


# ---------------------------------------------------------------------------
# Exact Integer Dinic Max-Flow / Min-Cut (Picard Maximum-Weight Closure)
# ---------------------------------------------------------------------------

class Dinic:
    def __init__(self, n: int):
        self.n = n
        self.adj: List[List[List[int]]] = [[] for _ in range(n)]

    def add_edge(self, u: int, v: int, cap: int):
        self.adj[u].append([v, cap, len(self.adj[v])])
        self.adj[v].append([u, 0, len(self.adj[u]) - 1])

    def max_flow(self, s: int, t: int) -> int:
        flow = 0
        n = self.n
        adj = self.adj
        INF = sum(cap for _, cap, _ in adj[s] if cap > 0) + 1
        while True:
            level = [-1] * n
            level[s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                for v, cap, _ in adj[u]:
                    if cap > 0 and level[v] < 0:
                        level[v] = level[u] + 1
                        q.append(v)
            if level[t] < 0:
                break
            it = [0] * n

            def dfs(u: int, pushed: int) -> int:
                if u == t or pushed == 0:
                    return pushed
                while it[u] < len(adj[u]):
                    e = adj[u][it[u]]
                    v, cap, rev = e
                    if cap > 0 and level[v] == level[u] + 1:
                        tr = dfs(v, min(pushed, cap))
                        if tr > 0:
                            e[1] -= tr
                            adj[v][rev][1] += tr
                            return tr
                    it[u] += 1
                return 0

            # Iterative stack DFS would be faster, but recursion depth <= 2^k <= 256 for k<=8!
            while True:
                p = dfs(s, INF)
                if p == 0:
                    break
                flow += p
        return flow

    def s_side(self, s: int) -> List[int]:
        seen = [False] * self.n
        seen[s] = True
        q = deque([s])
        while q:
            u = q.popleft()
            for v, cap, _ in self.adj[u]:
                if cap > 0 and not seen[v]:
                    seen[v] = True
                    q.append(v)
        return [u for u in range(self.n) if seen[u]]


def picard_min_closure(
    k: int,
    generators: List[int],
    weights: List[Fraction],
) -> Tuple[Fraction, List[int]]:
    r"""Find a B-closed family A subset 2^{[k]} minimizing sum_{A in A} (sum_{i in A} w_i - 1/2).
    Uses EXACT integer arithmetic in Dinic Min-Cut!
    Derivation:
      Let profit p(A) = -c(A) = 1/2 - sum_{i in A} w_i.
      Minimizing sum_{A in A} c(A) is equivalent to MAXIMIZING sum_{A in A} p(A) over closed sets A!
      In Picard's reduction:
        - Source s -> A with capacity p(A) if p(A) > 0
        - A -> Sink t with capacity -p(A) = c(A) if p(A) < 0
        - A -> A | B with capacity INF for all B in B (if A|B != A)
      For any finite cut (S, T) with s in S, t in T, let A = S \ {s}.
      Because INF arcs cannot go S -> T, A is closed under U B!
      Cut capacity = sum_{A in T, p(A)>0} p(A) + sum_{A in S, p(A)<0} (-p(A))
                   = C_pos - sum_{A in A} p(A)
                   = C_pos + sum_{A in A} c(A)!
      Therefore:
        min_{closed A} sum_{A in A} c(A) = min_cut - C_pos!
    """
    N = 1 << k
    # Common denominator for weights and 1/2
    D = 2
    for w in weights:
        D = math.lcm(D, w.denominator)
    w_int = [int(w * D) for w in weights]
    half_D = D // 2

    # Compute exact integer profit p_int[A] = half_D - sum_{i in A} w_int[i]
    p_int = [0] * N
    p_int[0] = half_D
    for mask in range(1, N):
        lsb = mask & -mask
        bit = lsb.bit_length() - 1
        p_int[mask] = p_int[mask ^ lsb] - w_int[bit]

    s = N
    t = N + 1
    din = Dinic(N + 2)
    C_pos = 0
    for mask in range(N):
        if p_int[mask] > 0:
            din.add_edge(s, mask, p_int[mask])
            C_pos += p_int[mask]
        elif p_int[mask] < 0:
            din.add_edge(mask, t, -p_int[mask])

    INF = C_pos + 1
    for mask in range(N):
        for B in generators:
            nxt = mask | B
            if nxt != mask:
                din.add_edge(mask, nxt, INF)

    mc = din.max_flow(s, t)
    min_val_int = mc - C_pos  # <= 0 because A = empty gives 0
    S = [u for u in din.s_side(s) if u < N]
    return Fraction(min_val_int, D), S


# ---------------------------------------------------------------------------
# Exact Rational Two-Phase Simplex (with Bland's rule)
# ---------------------------------------------------------------------------

def solve_master_lp_exact(
    k: int,
    cuts: List[List[int]],
) -> Tuple[Fraction, List[Fraction], List[Fraction]]:
    """Solve EXACTLY in fractions.Fraction:
      maximize t
      s.t.  w_i >= 0  (i = 0..k-1)
            sum_{i=0}^{k-1} w_i = 1
            sum_{i=0}^{k-1} a_{m,i} w_i - t >= b_m   (m = 0..M-1)
      where a_{m,i} = n_i(A_m), b_m = (1/2) * |A_m|.
    Wait: since we have a TINY number of variables k <= 8 and possibly many cuts M,
    SOLVING THE **DUAL** LP IS MUCH FASTER AND GIVES THE FARKAS CERTIFICATE DIRECTLY!
      Dual LP:
        minimize sum_{m=0}^{M-1} (-b_m) * lambda_m + z   (Wait: check sign!)
      Let's derive the dual cleanly!
        Primal:
          max  t
          s.t. sum_{i=0}^{k-1} w_i = 1                       (dual var: y, free)
               sum_{i=0}^{k-1} a_{m,i} w_i - t >= b_m        (dual var: lambda_m >= 0)
               w_i >= 0
          Equivalently:
               -sum_{i} a_{m,i} w_i + t <= -b_m              (lambda_m >= 0)
               sum_{i} w_i = 1                               (y free)
        Dual:
          min  y - sum_m b_m * lambda_m
          s.t. y - sum_m a_{m,i} * lambda_m >= 0   (for all i = 0..k-1)   <=>  sum_m a_{m,i} lambda_m <= y
               sum_m lambda_m = 1
               lambda_m >= 0!
        Equivalently (let s_i = y - sum_m a_{m,i} lambda_m >= 0):
          max  sum_m b_m * lambda_m - y
          s.t. sum_m a_{m,i} lambda_m + s_i - y = 0  (for all i = 0..k-1)
               sum_m lambda_m = 1
               lambda_m >= 0, s_i >= 0, y >= 0 (note y >= 0 automatically since a_{m,i} >= 0, lambda_m >= 0!).
        OH! THAT'S SO CLEAN! ONLY k + 1 ROWS!!
        Let's check strong duality:
          opt_primal = t* = opt_dual = -(max sum_m b_m lambda_m - y) = y* - sum_m b_m lambda_m*!
          Wait: check with a tiny example!
          Suppose k = 1, A_0 = {{0}} => a_{0,0} = 1, b_0 = 1/2.
          Primal: w_0 = 1, t <= 1*1 - 1/2 = 1/2 => t* = 1/2.
          Dual: lambda_0 = 1, sum a lambda = 1 <= y => min y = 1. y - b_0 lambda_0 = 1 - 1/2 = 1/2! MATCH!
        AND check the Farkas certificate when t* < 0:
          sum_m lambda_m * (a_{m,i} - b_m) = sum_m a_{m,i} lambda_m - sum_m b_m lambda_m
                                           <= y* - sum_m b_m lambda_m* = t* < 0   FOR ALL i in [k]!!
          WHOA! So the optimal dual solution lambda* IS literally the exact Farkas certificate!
        AND the simplex multipliers on the k rows give w_i* directly!
    Returns (t_star, w_star, lambda_star).
    """
    M = len(cuts)
    assert M >= 1
    # Build matrix of a_{m,i} and b_m
    a_mat = []
    b_vec = []
    for A in cuts:
        cnt = [0] * k
        for mask in A:
            for i in range(k):
                if (mask >> i) & 1:
                    cnt[i] += 1
        a_mat.append([Fraction(c) for c in cnt])
        b_vec.append(Fraction(len(A), 2))

    # Variables: [lambda_0..lambda_{M-1}, s_0..s_{k-1}, y]
    # Total vars = n_vars = M + k + 1
    # Constraints (rows = k + 1):
    #   Row i (0..k-1): sum_m a_{m,i} * lambda_m + s_i - y = 0
    #   Row k:          sum_m lambda_m = 1
    # Wait: to start with a trivial feasible basis (NO Phase 1 needed!!):
    #   Set lambda_0 = 1, y = max_i a_{0,i}, s_i = y - a_{0,i} >= 0!
    #   Wait: just put the initial basis explicitly with rows pivoted!
    #   Even simpler: use exact Two-Phase Simplex with 1 artificial var for row k,
    #   OR notice {s_0..s_{k-1}, lambda_0} IS a valid feasible basis if we set
    #   s_i = -a_{0,i}? No, s_i needs to be >= 0! So add y to basis at row i* = argmax_i a_{0,i}!
    #   CHECK:
    #     Row i*:  sum_m a_{m,i*} lambda_m + s_{i*} - y = 0  => y = a_{0,i*} + ... >= 0
    #     Row i != i*: subtract row i* from row i?
    #       (row i - row i*): sum_m (a_{m,i} - a_{m,i*}) lambda_m + s_i - s_{i*} = 0
    #       With lambda_0 = 1, s_{i*} = 0: s_i = a_{0,i*} - a_{0,i} >= 0!
    #   OH!! ZERO ARTIFICIAL VARIABLES, ZERO PHASE 1, INSTANT FEASIBLE BASIS!
    #   Let's verify:
    #     basis = [s_0, ..., s_{i*-1}, y, s_{i*+1}, ..., s_{k-1}, lambda_0]
    #     Let's double check by building the raw tableau and pivoting {lambda_0, y}!
    n_rows = k + 1
    n_vars = M + k + 1
    idx_s = M
    idx_y = M + k

    # Tableau: rows 0..n_rows-1, cols 0..n_vars (last col = RHS)
    # Objective to MAXIMIZE: sum_m b_m * lambda_m - y
    # Standard simplex: row obj = c^T (wait: store reduced costs z_j - c_j in row n_rows;
    #   if we minimize (y - sum_m b_m lambda_m), then obj row has cost c_j = +1 for y, -b_m for lambda_m, 0 for s_i.
    #   With z_j - c_j convention for MINIMIZATION: enter any col with z_j - c_j > 0?
    #   Let's be 100% explicit: row obj stores r_j = c_j - sum_r c_{B[r]} * T[r][j], RHS = -sum_r c_{B[r]} * T[r][rhs].
    #   Wait: let Z = sum c_j x_j. After eliminating basic vars:
    #     Z - sum_j (c_j - c_B^T A_j) x_j = c_B^T b
    #     => Z = c_B^T b + sum_{j nonbasic} r_j x_j !
    #   To MINIMIZE Z: pick any nonbasic j with r_j < 0 (Bland's rule: smallest j with r_j < 0!).
    #   When all r_j >= 0: OPTIMAL, Z* = c_B^T b, and dual vars w_i = shadow price of row i!
    T = [[Fraction(0)] * (n_vars + 1) for _ in range(n_rows + 1)]
    # Constraint rows
    for i in range(k):
        for m in range(M):
            T[i][m] = a_mat[m][i]
        T[i][idx_s + i] = Fraction(1)
        T[i][idx_y] = Fraction(-1)
        T[i][n_vars] = Fraction(0)
    # Sum lambda_m = 1
    for m in range(M):
        T[k][m] = Fraction(1)
    T[k][n_vars] = Fraction(1)

    # Objective: minimize y - sum b_m * lambda_m
    c = [Fraction(0)] * n_vars
    for m in range(M):
        c[m] = -b_vec[m]
    c[idx_y] = Fraction(1)
    for j in range(n_vars):
        T[n_rows][j] = c[j]
    # Also track the inverse-basis columns for rows 0..k-1? Better: just keep c_B and compute w directly
    # from the reduced costs of slack variables s_0..s_{k-1}!!
    # CHECK: What is the reduced cost of s_i at optimality?
    #   r_{s_i} = c_{s_i} - sum_{l=0}^{k-1} pi_l * delta_{i,l} = 0 - pi_i = -pi_i!
    #   WAIT: Check sign!
    #   Z = y - sum b_m lambda_m.
    #   Add pi_i * (sum_m a_{m,i} lambda_m + s_i - y) + mu * (sum_m lambda_m - 1) = 0:
    #   Z = -mu + sum_m (pi . a_m + mu - b_m) lambda_m + sum_i pi_i s_i + (1 - sum_i pi_i) y!
    #   At optimality, ALL coefficients >= 0:
    #     pi_i >= 0  (i.e. r_{s_i} = pi_i >= 0!)
    #     1 - sum_i pi_i >= 0  (i.e. r_y = 1 - sum_i pi_i >= 0; wait if y is basic, r_y = 0 => sum_i pi_i = 1!)
    #     pi . a_m - b_m >= -mu = Z* = t*  (for ALL m!)
    #   HOLD ON! SO **w_i* = r_{s_i} = T[n_rows][idx_s + i]**!!
    #   Wait: what if sum_i r_{s_i} < 1 (when y = 0, i.e., all cuts are empty?)?
    #   If sum w_i < 1, adding (1 - sum w_i) to any w_i only increases a_{m,i} w_i (since a_{m,i} >= 0)!
    #   AND if r_y = 0 (always true when some cut has a_{m,i} > 0), sum w_i == 1 EXACTLY!

    def pivot(pr: int, pc: int):
        pv = T[pr][pc]
        inv_pv = Fraction(1, pv) if isinstance(pv, Fraction) else Fraction(1) / pv
        row_p = T[pr]
        for j in range(n_vars + 1):
            row_p[j] /= pv
        for r in range(n_rows + 1):
            if r == pr:
                continue
            factor = T[r][pc]
            if factor == 0:
                continue
            row_r = T[r]
            for j in range(n_vars + 1):
                if row_p[j] != 0:
                    row_r[j] -= factor * row_p[j]

    # Initial feasible basis: pivot lambda_0 on row k, then y on row i* = argmax_i a_{0,i}
    basis = [idx_s + i for i in range(k)] + [-1]
    pivot(k, 0)
    basis[k] = 0
    # Now T[i][n_vars] = -a_{0,i} for i=0..k-1
    i_star = max(range(k), key=lambda i: a_mat[0][i])
    pivot(i_star, idx_y)
    basis[i_star] = idx_y
    # Verify feasibility!
    for r in range(n_rows):
        assert T[r][n_vars] >= 0, f"Initial basis infeasible at row {r}: {T[r][n_vars]}"

    # Bland's rule simplex loop
    iters = 0
    max_iters = 5000
    while iters < max_iters:
        iters += 1
        # Smallest j with T[n_rows][j] < 0
        pc = -1
        for j in range(n_vars):
            if T[n_rows][j] < 0:
                pc = j
                break
        if pc == -1:
            break
        # Minimum ratio test (Bland tie-break: smallest basis[r])
        pr = -1
        best_ratio = None
        for r in range(n_rows):
            if T[r][pc] > 0:
                ratio = T[r][n_vars] / T[r][pc]
                if pr == -1 or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[pr]):
                    best_ratio = ratio
                    pr = r
        if pr == -1:
            raise RuntimeError("Dual LP unbounded (should never happen)")
        pivot(pr, pc)
        basis[pr] = pc

    if iters >= max_iters:
        raise RuntimeError(f"Simplex hit max_iters={max_iters}")

    # Note: in our row_obj convention:
    #   Z - sum_j r_j x_j = -T[n_rows][n_vars] ? Let's check!
    #   Before pivoting, Z = 0 + sum c_j x_j, so T[n_rows][n_vars] = 0.
    #   When we subtract factor * row_p (where row_p has x_j + ... = b_p),
    #   Z - sum (c_j - factor * a_pj) x_j = 0 - factor * b_p = -Z_current!
    #   So Z* = -T[n_rows][n_vars]!
    t_star = -T[n_rows][n_vars]
    w_star = [T[n_rows][idx_s + i] for i in range(k)]
    # Check sum w_star <= 1 and w_star >= 0
    assert all(w >= 0 for w in w_star), f"Negative w_star: {w_star}"
    sw = sum(w_star, Fraction(0))
    if sw < 1:
        # Spread remaining mass evenly (still >= 0, sum == 1, only increases a.w!)
        rem = (Fraction(1) - sw) / k
        w_star = [w + rem for w in w_star]
    elif sw > 1:
        raise RuntimeError(f"sum(w_star) = {sw} > 1")

    lam_star = [Fraction(0)] * M
    for r in range(n_rows):
        if 0 <= basis[r] < M:
            lam_star[basis[r]] = T[r][n_vars]

    # Exact sanity verify of primal and dual feasibility!
    for m in range(M):
        lhs = sum(a_mat[m][i] * w_star[i] for i in range(k)) - b_vec[m]
        assert lhs >= t_star, f"Primal violated at cut {m}: {lhs} < {t_star}"
    assert sum(lam_star, Fraction(0)) == 1
    for i in range(k):
        dval = sum(lam_star[m] * (a_mat[m][i] - b_vec[m]) for m in range(M))
        assert dval <= t_star, f"Dual violated at i={i}: {dval} > {t_star}"

    return t_star, w_star, lam_star


# ---------------------------------------------------------------------------
# Cutting-Plane Poonen FC Oracle
# ---------------------------------------------------------------------------

def is_poonen_fc(
    k: int,
    generators: List[int],
    max_cuts: int = 80,
    exact_gap: bool = False,
) -> Dict:
    """Exact decision procedure for whether B = generators (subset 2^{[k]}) is an AC-FC family.
    Returns exact rational certificate (w* if AC-FC, or Farkas dual lambda* if NOT AC-FC).
    When exact_gap=False (default), stops early once the master LP drops below 0 (returning a
    sound Farkas upper bound with t_star_exact=False). When exact_gap=True, continues adding
    violated cuts until minimax convergence (min_v == t_star, t_star_exact=True).
    """
    t0 = time.time()
    # Start with uniform weights w = (1/k, ..., 1/k) and get first violated cut from Picard!
    w_cur = [Fraction(1, k)] * k
    cuts: List[List[int]] = []
    seen_cuts: Set[Tuple[int, ...]] = set()

    min_v, bad_A = picard_min_closure(k, generators, w_cur)
    if min_v >= 0:
        return {
            "k": k,
            "is_fc": True,
            "t_star": "0",
            "t_star_exact": True,
            "w_star": [str(w) for w in w_cur],
            "min_closure_val": str(min_v),
            "cuts_used": 0,
            "elapsed_sec": round(time.time() - t0, 4),
        }
    cuts.append(bad_A)
    seen_cuts.add(tuple(bad_A))

    while len(cuts) <= max_cuts:
        t_star, w_star, lam_star = solve_master_lp_exact(k, cuts)
        active = []
        if t_star < 0:
            for m, lam in enumerate(lam_star):
                if lam > 0:
                    active.append({
                        "lambda": str(lam),
                        "size": len(cuts[m]),
                        "sets": cuts[m] if len(cuts[m]) <= 32 else f"<{len(cuts[m])} sets>",
                    })
            if not exact_gap:
                # EXACT FARKAS REFUTATION (sound upper bound on t*_AC-FC)!
                return {
                    "k": k,
                    "is_fc": False,
                    "t_star": str(t_star),
                    "t_star_float": float(t_star),
                    "t_star_exact": False,
                    "farkas_terms": len(active),
                    "farkas_sample": active[:6],
                    "cuts_used": len(cuts),
                    "elapsed_sec": round(time.time() - t0, 4),
                }
        # Separation oracle: check w_star via exact integer Dinic Min-Cut!
        min_v, bad_A = picard_min_closure(k, generators, w_star)
        if min_v >= 0:
            # EXACT AC-FC PROOF!
            return {
                "k": k,
                "is_fc": True,
                "t_star": "0",
                "t_star_exact": True,
                "w_star": [str(w) for w in w_star],
                "min_closure_val": str(min_v),
                "cuts_used": len(cuts),
                "elapsed_sec": round(time.time() - t0, 4),
            }
        if exact_gap and min_v >= t_star:
            assert min_v == t_star, f"Minimax gap mismatch: min_v={min_v}, t_star={t_star}"
            return {
                "k": k,
                "is_fc": False,
                "t_star": str(t_star),
                "t_star_float": float(t_star),
                "t_star_exact": True,
                "w_star": [str(w) for w in w_star],
                "farkas_terms": len(active),
                "farkas_sample": active[:6],
                "cuts_used": len(cuts),
                "elapsed_sec": round(time.time() - t0, 4),
            }
        key = tuple(bad_A)
        if key in seen_cuts:
            raise RuntimeError(f"Cut repeated! min_v={min_v}, t_star={t_star}")
        seen_cuts.add(key)
        cuts.append(bad_A)

    return {"k": k, "is_fc": None, "status": "MAX_CUTS", "cuts_used": len(cuts)}


# ---------------------------------------------------------------------------
# Symmetry reduction: non-isomorphic k-uniform families (small k <= 6)
# ---------------------------------------------------------------------------

def canonical_family(k: int, masks: Tuple[int, ...]) -> Tuple[int, ...]:
    """Brute-force S_k canonical form for k <= 6."""
    best = None
    for perm in itertools.permutations(range(k)):
        mapped = []
        for m in masks:
            nm = 0
            for i in range(k):
                if (m >> i) & 1:
                    nm |= 1 << perm[i]
            mapped.append(nm)
        cand = tuple(sorted(mapped))
        if best is None or cand < best:
            best = cand
    return best


def noniso_r_uniform(k: int, r: int, m_size: int) -> List[Tuple[int, ...]]:
    """All non-isomorphic families of m_size subsets of size r in [k] (k <= 6)."""
    all_sets = []
    for comb in itertools.combinations(range(k), r):
        mask = 0
        for i in comb:
            mask |= 1 << i
        all_sets.append(mask)
    if math.comb(len(all_sets), m_size) > 50000:
        raise ValueError("Too many raw combinations")
    seen = set()
    res = []
    for fam in itertools.combinations(all_sets, m_size):
        cf = canonical_family(k, fam)
        if cf not in seen:
            seen.add(cf)
            res.append(cf)
    return sorted(res)


def fmt_sets(k: int, masks: Sequence[int]) -> List[str]:
    out = []
    for m in masks:
        out.append("{" + ",".join(str(i) for i in range(k) if (m >> i) & 1) + "}")
    return out


def make_fano_plane() -> List[int]:
    """Fano plane PG(2, 2): 7 lines of size 3 in {0..6}."""
    lines = [
        (0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6),
        (4, 5, 0), (5, 6, 1), (6, 0, 2),
    ]
    return [(1 << a) | (1 << b) | (1 << c) for a, b, c in lines]


def make_ag32_4sets() -> List[int]:
    """AG(3, 2) affine planes: 14 subsets of size 4 in {0..7}."""
    # Represent points 0..7 as vectors in F_2^3. A plane is {x : v.x = c} for nonzero v in F_2^3, c in {0,1}.
    planes = []
    for v in range(1, 8):
        for c in (0, 1):
            mask = 0
            for x in range(8):
                parity = bin(v & x).count("1") & 1
                if parity == c:
                    mask |= 1 << x
            planes.append(mask)
    return planes


def main():
    t0 = time.time()
    print("=== Exact Rational Poonen FC-Family Oracle (Frankl Conjecture) ===")

    # 1. Self-tests (positive + negative controls)
    print("\n1. Self-tests (k=1,2,3,4):")
    tests = [
        ("k1_singleton", 1, [0b1], True),
        ("k2_pair", 2, [0b11], True),
        ("k3_triple", 3, [0b111], False),
        ("k3_two_pairs", 3, [0b011, 0b101], True),
        ("k3_three_pairs", 3, [0b011, 0b101, 0b110], True),
        ("k4_two_3sets", 4, [0b0111, 0b1011], False),
        ("k4_three_3sets", 4, [0b0111, 0b1011, 0b1101], False),
        ("k4_four_3sets", 4, [0b0111, 0b1011, 0b1101, 0b1110], True),
    ]
    for name, k, gens, expected in tests:
        r = is_poonen_fc(k, gens)
        print(f"  {name:18s}: FC={str(r['is_fc']):5s} cuts={r['cuts_used']:2d} "
              f"{'w=' + str(r['w_star']) if r['is_fc'] else 't*=' + str(r['t_star'])}")
        assert r["is_fc"] == expected, f"Self-test {name} failed: got {r}"

    # 2. Complete classification of 3-sets in [5] (Vaughan/Poonen!)
    print("\n2. Complete Classification of 3-sets in [5]:")
    k5_results = []
    for m in range(1, 7):
        fams = noniso_r_uniform(5, 3, m)
        fc_cnt = 0
        non_fc_cnt = 0
        for fam in fams:
            r = is_poonen_fc(5, list(fam))
            if r["is_fc"]:
                fc_cnt += 1
            else:
                non_fc_cnt += 1
            if m in (3, 4):
                k5_results.append({
                    "m": m,
                    "sets": fmt_sets(5, fam),
                    "is_fc": r["is_fc"],
                    "cert": r.get("w_star", r.get("t_star")),
                    "cuts": r["cuts_used"],
                })
        print(f"  m={m} 3-sets in [5]: {len(fams):2d} iso-types -> FC={fc_cnt:2d}, NOT-FC={non_fc_cnt:2d}")
    for row in k5_results:
        if row["m"] == 3 or (row["m"] == 4 and not row["is_fc"]):
            print(f"    m={row['m']} {row['sets']} -> FC={row['is_fc']} ({row['cert']})")

    # 3. Classic k=6 classification: four 3-sets in [6] and cyclic / symmetric 3-sets
    print("\n3. Complete Classification of 3-sets in [6] (m=4):")
    fams_6_3_4 = noniso_r_uniform(6, 3, 4)
    fc_6_4 = 0
    k6_m4_summary = []
    for fam in fams_6_3_4:
        # Only test families whose union covers all 6 elements (Wait: test ALL for completeness!)
        r = is_poonen_fc(6, list(fam))
        if r["is_fc"]:
            fc_6_4 += 1
            k6_m4_summary.append({"sets": fmt_sets(6, fam), "is_fc": True, "w_star": r["w_star"], "cuts": r["cuts_used"]})
    print(f"  m=4 3-sets in [6]: {len(fams_6_3_4)} iso-types -> FC={fc_6_4}, NOT-FC={len(fams_6_3_4) - fc_6_4}")
    for row in k6_m4_summary[:5]:
        print(f"    FC: {row['sets']} w*={row['w_star']} (cuts={row['cuts']})")

    # 4. Also test three 3-sets in [6] (Wait: are ANY FC?) and eight 4-sets in [6]!
    fams_6_3_3 = noniso_r_uniform(6, 3, 3)
    fc_6_3 = sum(1 for fam in fams_6_3_3 if is_poonen_fc(6, list(fam))["is_fc"])
    print(f"  m=3 3-sets in [6]: {len(fams_6_3_3)} iso-types -> FC={fc_6_3}")

    # Test cyclic 4-sets in [6] (6 sets) and all 8-sets? Skip huge noniso, test structured!
    cyc_6_4 = [((0b1111 << i) | (0b1111 >> (6 - i))) & 0b111111 for i in range(6)]
    r_cyc64 = is_poonen_fc(6, cyc_6_4)
    print(f"  Cyclic 6 four-sets in [6]: FC={r_cyc64['is_fc']} ({r_cyc64.get('w_star', r_cyc64.get('t_star'))})")

    # 5. Deep Frontier: k=7 (Fano plane & subsets & complement!) and k=8 (AG(3,2) planes!)
    print("\n4. Frontier Families on k = 7 and k = 8:")
    fano = make_fano_plane()
    fano_comp = [((1 << 7) - 1) ^ m for m in fano]
    ag32 = make_ag32_4sets()
    k78_cases = [
        ("Fano_7x3_in_7", 7, fano),
        ("Fano_6x3_in_7", 7, fano[:6]),
        ("Fano_5x3_in_7", 7, fano[:5]),
        ("Fano_4x3_in_7", 7, fano[:4]),
        ("FanoComp_7x4_in_7", 7, fano_comp),
        ("FanoComp_6x4_in_7", 7, fano_comp[:6]),
        ("Cyclic_7x3_in_7", 7, [((0b111 << i) | (0b111 >> (7 - i))) & 0x7F for i in range(7)]),
        ("All_3sets_star_in_7", 7, [(1 << 0) | (1 << a) | (1 << b) for a, b in itertools.combinations(range(1, 7), 2)]),
        ("K7_triples_minus_0", 7, [((1 << a) | (1 << b) | (1 << c)) for a, b, c in itertools.combinations(range(7), 3) if 0 in (a, b, c)][:7]),
        ("AG32_14x4_in_8", 8, ag32),
        ("AG32_12x4_in_8", 8, ag32[:12]),
        ("AG32_10x4_in_8", 8, ag32[:10]),
        ("AG32_7x4_in_8_one_per_dir", 8, ag32[::2]),  # 7 four-sets through 0!
        ("Cyclic_8x4_in_8", 8, [((0b1111 << i) | (0b1111 >> (8 - i))) & 0xFF for i in range(8)]),
    ]
    k78_results = []
    for name, k, gens in k78_cases:
        r = is_poonen_fc(k, gens, max_cuts=60)
        print(f"  {name:26s} (k={k}, |B|={len(gens):2d}): FC={str(r['is_fc']):5s} "
              f"cuts={r['cuts_used']:2d} t={r['elapsed_sec']:.2f}s "
              f"{'w=' + str(r['w_star']) if r.get('is_fc') else 't*=' + str(r.get('t_star', r.get('status')))}")
        k78_results.append({"name": name, "k": k, "m": len(gens), **r})

    # Notice: test Fano_7x3_in_7 exact uniform weight w = (1/7, ..., 1/7) directly!
    # Wait: by symmetry of Fano plane, w_star = (1/7, ..., 1/7) — our code checks it in 1 step!
    out = {
        "k5_classification": k5_results,
        "k6_3sets_m4": {"total_iso": len(fams_6_3_4), "fc_count": fc_6_4, "fc_examples": k6_m4_summary},
        "k6_3sets_m3": {"total_iso": len(fams_6_3_3), "fc_count": fc_6_3},
        "k7_k8_frontier": k78_results,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    import os
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "poonen_fc.json")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
