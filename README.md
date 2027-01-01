# Action-Closed Frankl-Complete (`AC-FC`) Families

[![Verify AC-FC Proofs and Scripts](https://github.com/ginkos-01/frankl-ac-fc/actions/workflows/verify.yml/badge.svg)](https://github.com/ginkos-01/frankl-ac-fc/actions/workflows/verify.yml)
[![Lean 4.37.1](https://img.shields.io/badge/Lean-4.37.1%20%7C%20zero%20Mathlib%20%7C%20zero%20sorry-blue)](lean/ACFC.lean)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25747546.svg)](https://doi.org/10.5281/zenodo.25747546)

**Author:** Chun Kwok (郭鎮 / [`ginkos-01`](https://github.com/ginkos-01)), Independent Researcher, Hong Kong  
**Timeline:** Research initiated in early 2024; formalized and completed in December 2026.

A self-contained structural theory, exact-rational verification suite, complete $K_4^{(3)}$-free small classifications ($n \le 7$, $m \le 8$), and **dependency-free Lean 4.37.1 kernel formalization** (19 main theorems, zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`) of **Action-Closed Frankl-Complete (`AC-FC`)** families for **Frankl's Union-Closed Sets Conjecture (1979)**.

- **Paper (PDF):** [`paper/acfc_frankl.pdf`](paper/acfc_frankl.pdf) (source: [`paper/acfc_frankl.tex`](paper/acfc_frankl.tex))
- **Lean 4.37.1 Proof:** [`lean/ACFC.lean`](lean/ACFC.lean) (4,243 lines, 0 errors, 0 warnings)
- **Chinese Technical Notes & Report:** [`NOTES_Cm3_and_Obstruction.md`](NOTES_Cm3_and_Obstruction.md), [`REPORT.md`](REPORT.md)

---

## Core Definition & Honest Positioning

A family $\mathcal{A} \subseteq 2^{[k]}$ is $\mathcal{B}$-*action-closed* if $S \in \mathcal{A},\, B \in \mathcal{B} \implies S \cup B \in \mathcal{A}$.

- **Standard Poonen-FC** (Poonen 1992): requires $\sum_{S \in \mathcal{A}} (w(S) - \frac{1}{2}) \ge 0$ for every $\mathcal{A}$ that is *both* union-closed ($\mathcal{A} \uplus \mathcal{A} = \mathcal{A}$) and $\mathcal{B}$-action-closed.
- **Action-Closed FC (`AC-FC`)**: drops the internal union-closure constraint $\mathcal{A} \uplus \mathcal{A} = \mathcal{A}$, retaining only the Picard linear/max-weight-closure condition.

$$\text{AC-FC} \;\Longrightarrow\; \text{Standard Poonen-FC} \;\Longrightarrow\; \text{Frankl's Conjecture}, \qquad \text{Standard Poonen-FC} \;\not\Longrightarrow\; \text{AC-FC}.$$

> **What this work does *not* claim:** It does not improve the universal frequency lower bound for Frankl's conjecture (Gilmer 2022 at `0.01` → Alweiss–Huang–Sellke / Chase–Lovett / Sawin 2022 at `(3−√5)/2 ≈ 0.381966` → Liu 2023 at `0.3823455` → Costa–Sadhu, `arXiv:2610.02295` at `0.38288525`, with further unrefereed preprint improvements continuing in late 2026), nor does it improve standard Poonen-FC threshold algorithms (Pulaj 2020/2023). All positive certificates (Theorems 1 & 5, `df8`) strictly imply standard Poonen-FC; all negative, minimality, and classification results (Theorems 2–4, $[5]$–$[7]$ census) apply specifically to `AC-FC`.

---

## Main Results

1. **Theorem 1 — Balanced Pair-Digraph `AC-FC` Theorem** ([`pair_digraph_r4.py`](pair_digraph_r4.py)): Arc-disjoint pair-digraphs with nonzero balanced circulations generate `AC-FC` 3-uniform hypergraphs with explicit rational weights, yielding infinite families $\mathcal{C}_m^{(3)}$ ($m \ge 2$, $k=2m$, $|\mathcal{B}|=2m$; $K_4^{(3)}$-free for $m \ge 3$, while $\mathcal{C}_2^{(3)} = K_4^{(3)}$), strictly non-uniform odd-vertex $\mathcal{P}_{2m+1}^{(3)}$ ($m \ge 3$, $k=2m+1$, $|\mathcal{B}|=2m+2$; $K_4^{(3)}$-free), and $6$-regular circulant $\mathcal{H}_{k,d}$ ($k \ge 7$, $3 \le d \le k-3$, $|\mathcal{B}|=2k$; $K_4^{(3)}$-free iff $k \ne 2d$).
2. **Theorem 2 — Generalized Common-Vertex Separation Theorem** ([`design_fc_r2.py`](design_fc_r2.py)): Every hypergraph on $[k]$ ($k \ge 4$) whose edges all share vertex `0` and have size $\ge 3$ fails `AC-FC` with $t^*_{\text{AC}} \le -\frac{1}{2(k-2)}$ (exact equality for $\mathrm{star}_{k,3}$, $k=4,\dots,10$), quantitatively separating polynomial-time Picard max-flow from standard Poonen-FC ($\mathrm{star}_{k,3}$ is standard FC since it contains three 3-subsets of a 4-set, an FC-family by Poonen 1992; cf. also Vaughan 2004).
3. **Theorem 3 — Weight Uniqueness & Universal `AC-FC` Edge-Minimality of $\mathcal{C}_m^{(3)}$** ([`theorems_r5.py`](theorems_r5.py)): All $m \ge 2$ via an explicit $(2m+2)$-cut independent-set Farkas certificate achieving $-\frac{1}{m(m+3)}$ on every vertex.
4. **Theorem 4 — Non-Uniformity, Weight Uniqueness & Universal `AC-FC` Edge-Minimality of $\mathcal{P}_{2m+1}^{(3)}$** ([`theorems_r5.py`](theorems_r5.py)): All $m \ge 3$.
5. **Theorem 5 & Corollary 5.1 — $2$-Pair Telescoping Potential for $r=4$** ([`higher_unif_r6.py`](higher_unif_r6.py)):
   - $\mathcal{D}_m^{(4)}$ ($m \ge 3$, $k=2m$, $|\mathcal{B}|=5m$, $K_5^{(4)}$-free for $m \ge 4$): uniform `AC-FC`, unique weights, universal single-edge minimality.
   - $\mathcal{P}_{2m+1}^{(4)}$ ($m \ge 5$, $k=2m+1$, $|\mathcal{B}|=5(m+1)$): odd-vertex non-uniform `AC-FC`.
   - Computationally verified: 5-uniform $\mathcal{D}_4^{(5)}, \mathcal{D}_5^{(5)}$ ($|\mathcal{B}|=56, 70$) and complete threshold $K_{2r-2}^{(r)}$ ($r=2,\dots,5$).
6. **Complete $K_4^{(3)}$-Free `AC-FC` Classification ($n \le 7$, $m \le 8$)** ([`k4free_n7_gen.cpp`](k4free_n7_gen.cpp), [`screen_n7_exact.py`](screen_n7_exact.py), [`screen_n7_m8_exact.py`](screen_n7_m8_exact.py)):

| $n$ | $m$ | Non-iso | $\delta \ge 1$ | No apex | `AC-FC` | Minimal | Uniform minimal |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 4–7 | 15 | 15 | 11 | 0 | 0 | 0 |
| 6 | 4–5 | 61 | 51 | 42 | 0 | 0 | 0 |
| 6 | 6 | 86 | 82 | 77 | 1 | 1 | 1 ($\mathcal{C}_3^{(3)}$) |
| 6 | 7 | 138 | 137 | 133 | 5 | 3 | 3 |
| 6 | 8 | 188 | 188 | 186 | 23 | 2 | 1 |
| 7 | 6 | 495 | 409 | 394 | 0 | 0 | 0 |
| 7 | 7 | 1,688 | 1,550 | 1,530 | 2 | 0 | 0 |
| 7 | 8 | 5,212 | 5,024 | 5,002 | 54 | 2 | 0 |

*Convention:* The last three columns count **spanning** ($\delta \ge 1$, isolated-vertex-free) hypergraphs on $[n]$; adding an isolated vertex leaves `AC-FC` and inclusion-minimality unchanged. On $[5]$, no $K_4^{(3)}$-free $3$-graph has $m=8$ edges. On $[6]$ at $m=8$, one of the two minimal `AC-FC` families is already strictly non-uniform with $w = (\frac{1}{4}, \frac{1}{4}, (\frac{1}{8})^4)$.

The two unique spanning ($\delta \ge 1$) inclusion-minimal `AC-FC` $K_4^{(3)}$-free 3-graphs on $[7]$ with $m=8$ are both strictly non-uniform with $w = (\frac{1}{4}, (\frac{1}{8})^6)$: $\mathcal{P}_7^{(3)} \cong \mathcal{G}_2^{(3)}$ and `df8 = cone_x(C_6) + {0,1,3} + {2,4,5}`.

---

## Lean 4.37.1 Kernel Verification (19 Main Theorems)

[`lean/ACFC.lean`](lean/ACFC.lean) compiles standalone with **Lean 4.37.1** (pinned in [`lean-toolchain`](lean-toolchain)), zero Mathlib, zero `sorry`, zero custom axioms, and zero `native_decide`. Every theorem below is audited by `#print axioms` to use only standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`, or none):

| Group | Lean Theorems |
|---|---|
| Core & Bridge | `acfc_implies_standard_poonen_fc` (no axioms), `acfc_implies_frankl`, `indep_set_bound`, `flow_soundness` |
| Theorem 1 | `balanced_pair_digraph_acfc`, `Cm3_is_ACFC` ($m \ge 2$), `PinchedOdd3_is_ACFC` ($m \ge 3$) |
| Theorem 2 | `common_vertex_not_ACFC` ($k \ge 4$) |
| Theorem 3 | `Cm3_weight_unique`, `Cm3_edge_minimal` ($m \ge 2$) |
| Theorem 4 | `PinchedOdd3_strictly_nonuniform`, `PinchedOdd3_weight_unique`, `PinchedOdd3_edge_minimal` ($m \ge 3$) |
| Theorem 5 & Cor. 5.1 | `four_unif_fiber_nonneg`, `Dm4_is_ACFC`, `Dm4_weight_unique`, `Dm4_edge_minimal` ($m \ge 3$), `PinchedOdd4_is_ACFC` ($m \ge 5$) |
| Finite Certificate | `df8_is_ACFC` (79-arc flow on $2^7 = 128$ states via pure kernel `decide`; capacities in [`results/df8_flow_cert.json`](results/df8_flow_cert.json) doubled to match `2*ws - 8`) |

> **Scope note:** The $K_4^{(3)}$-free / $K_5^{(4)}$-free graph properties, $\mathcal{H}_{k,d}$, strict non-uniformity of $\mathcal{P}_{2m+1}^{(4)}$, exact numerical gap values in Theorems 2–3, and the exhaustive $[7], m \le 8$ enumeration are verified in the paper and exact Python/C++ scripts rather than inside Lean. In addition, `ACFC` in `lean/ACFC.lean` is stated over integer/rational weights (`Fin k → Int`, equivalent to real $\Delta_{k-1}$ since the polytope is defined by finitely many integer linear inequalities), and `balanced_pair_digraph_acfc` takes the telescoping identity `htelescope` as an explicit hypothesis (discharged inside Lean for `Cm3_is_ACFC` and `PinchedOdd3_is_ACFC`). `bash verify_all.sh` runs the 6 core Python scripts plus the Lean check; the exhaustive $[7]$ census (`k4free_n7_gen.cpp`, `screen_n7_exact.py`, `screen_n7_m8_exact.py`) and auxiliary benchmarks (`entropy_barrier.py`, `extremal_uc.cpp`) are run separately.

---

## Quick Verification

```bash
# Run all 6 exact Python scripts, static Lean purity check, Lean 4.37.1 compile, and 19-theorem axiom audit
bash verify_all.sh

# Or verify the Lean 4.37.1 formalization alone (~20s, zero dependencies)
lean lean/ACFC.lean

# Optional: reproduce the exhaustive [7], m <= 8 census (~2 min total)
g++ -O3 -std=c++17 k4free_n7_gen.cpp -o k4free_n7_gen && ./k4free_n7_gen
python3 screen_n7_exact.py && python3 screen_n7_m8_exact.py
```

*(Automated on every push via [GitHub Actions](.github/workflows/verify.yml).)*

---

## Citation

Machine-readable metadata is provided in [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json). Archived on Zenodo at [`https://doi.org/10.5281/zenodo.25747546`](https://doi.org/10.5281/zenodo.25747546).

```bibtex
@misc{kwok2026acfc,
  author       = {Kwok, Chun},
  title        = {Action-Closed {F}rankl-Complete Families: Pair-Digraph Circulations, Telescoping Potentials, Sharp Separation, and Complete Small Classifications},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25747546},
  note         = {Research initiated in early 2024; formalized and completed in December 2026. Dependency-free Lean~4.37.1 formalization (19 main theorems).},
  howpublished = {\url{https://github.com/ginkos-01/frankl-ac-fc}}
}
```

## License

[MIT License](LICENSE) — Copyright (c) 2024–2026 Chun Kwok (`ginkos-01`).
