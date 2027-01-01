# Action-Closed FC（AC-FC）與 Frankl 聯集封閉族猜想 — 研究報告

> **核心概念正名**：
> 本報告所有理論與判定機皆嚴格區分 **標準 Poonen-FC（Poonen 1992）**（要求對所有同時**自身聯集封閉**且對 $\mathcal{B}$ 吸收的族 $\mathcal{A} \subseteq 2^{[k]}$ 皆有 $\sum_{S \in \mathcal{A}}(w(S)-\frac{1}{2}) \ge 0$）與 **Action-Closed FC（`AC-FC` / Picard 線性閉包強 FC 族）**（移除內部聯集封閉約束 $\mathcal{A} \uplus \mathcal{A} = \mathcal{A}$，僅要求對 $\mathcal{B}$ 吸收）。兩者滿足 **`AC-FC ⟹ 標準 Poonen-FC ⟹ Frankl 猜想`**，反之不成立。
> 詳見完整數學筆記 [`NOTES_Cm3_and_Obstruction.md`](NOTES_Cm3_and_Obstruction.md)。

## 1. 與國際研究前沿之定位對照（截至 2026 年 12 月）

- **全域熵下界（`entropy_barrier.py`）**：截至 `arXiv:2610.02295`（Costa–Sadhu）已達 `0.38288525`，2026 年底另有尚未經同儕審查的預印本繼續小幅推進；本專案重現 Boppana/Sawin（`0.381966`）與無權近似聯集封閉障礙族（`n=800, max_freq=0.45, failure=1.239×10⁻¹⁹`），屬診斷與驗證，**未推進全域下界**。
- **小規模窮舉（`extremal_uc.cpp`）**：國際已知 $n \le 12, |\mathcal{F}| \le 46$ 成立；本專案窮舉 $n \le 4$ 與 `n=8..14` SA 搜索（最佳 `10/17`）僅作基準驗證。
- **標準 Poonen-FC（Pulaj 2020/2023）**：國際已透過切割平面＋精確有理數整數規劃證明 $\mathrm{FC}(3,n) = \lfloor n/2 \rfloor + 1$（`k4_three_3sets`、`star_{k,3}`、`Fano` 皆為標準 FC）。本專案的 `poonen_fc_oracle.py` 採用多項式時間 Dinic/Picard 最小割，實際判定的是更強的 **AC-FC** 性質。
- **真正原創貢獻 — AC-FC 結構與分離理論**：建立了 **5 個零電腦主定理**（涵蓋 $r = 3, 4$ 之線性邊數無窮族、奇數頂點嚴格非均權族、普遍邊極小性、權重唯一性、與標準 Poonen-FC 的精確分離定理）及 **`[5],[6],[7]`（$m \le 8$）完整 $K_4^{(3)}$-free AC-FC 分類**。

## 2. 五個零電腦主定理總覽（[`NOTES_Cm3_and_Obstruction.md`](NOTES_Cm3_and_Obstruction.md)）

1. **定理 1（Balanced Pair-Digraph AC-FC Theorem，`pair_digraph_r4.py`）**：弧兩端不相交且具非零平衡循環流的配對有向圖 $D = (\mathcal{P}, A)$ 生成之 $\mathcal{B}(D) = \{P \cup \{x\} : (P \to Q) \in A,\, x \in Q\}$ 必為 AC-FC，顯式權重 $w_v = \frac{\sum_{P \ni v} d(P)}{2 \sum_P d(P)}$。涵蓋三個無窮族：$\mathcal{C}_m^{(3)}$（`m≥2`；`m≥3` 時 $K_4^{(3)}$-free，$\mathcal{C}_2^{(3)} = K_4^{(3)}$）、$\mathcal{P}_{2m+1}^{(3)}$（`m≥3`，非均權，$K_4^{(3)}$-free）、$\mathcal{H}_{k,d}$（`k≥7`、`3≤d≤k−3`；僅當 `k≠2d` 時 $K_4^{(3)}$-free）。
2. **定理 2（廣義共同頂點分離定理，`design_fc_r2.py`, `k4free_n6_r3.py`）**：對一切 $k \ge 4$、所有邊含頂點 `0` 且大小 $\ge 3$ 的超圖，必有 $t^*_{\text{AC}} \le -\frac{1}{2(k-2)} < 0$（`star_{k,3}` 於 `k=4..10` 精確取等）。這從理論上精確解釋為何標準 Poonen-FC 判定無法以最大流替代 ILP。
3. **定理 3（$\mathcal{C}_m^{(3)}$ AC-FC 權重唯一性與普遍邊極小性，`theorems_r5.py`）**：顯式 $(2m+2)$-割獨立集 Farkas 證書給出 $t^*_{\text{AC}}(\mathcal{C}_m^{(3)} \setminus \{e\}) \le -\frac{1}{m(m+3)}$（已驗證 `m=2..20`）。
4. **定理 4（$\mathcal{P}_{2m+1}^{(3)}$ AC-FC 權重唯一性、嚴格非均權與普遍邊極小性，`theorems_r5.py`）**：1 行非均權證書 $w_{\text{unif}}(T_{\text{nu}}) = \frac{m+1}{2m+1} > \frac{1}{2}$、閉環權重鏈與 $2m+2$ 條邊顯式 $w(T^*(e)) = \frac{1}{2} + \frac{1}{2(m+1)}$ 獨立集證書（已驗證 `m=3..15`）。
5. **定理 5（2-配對望遠鏡勢能與 $r=4$ 線性邊數 AC-FC 族 $\mathcal{D}_m^{(4)}$，`higher_unif_r6.py`）**：
   - $\mathcal{D}_m^{(4)} = \{P_i \cup P_{i+1}\} \cup \{P_i \cup \{x,y\} : x\in P_{i+1}, y\in P_{i+2}\}$（`k=2m, |E|=5m`）經 64 元纖維 5 桶不相交證明為均權 AC-FC（`m≥4` 時 $K_5^{(4)}$-free；`m=3` 為 $K_6^{(4)}$），且具唯一均權與普遍單邊極小性（驗證 `m=3..20`）。
   - **推論 5.1**：奇數頂點非均權 4-均勻族 $\mathcal{P}_{2m+1}^{(4)}$（`k=2m+1≥11, |E|=5(m+1)`）；已驗證 $\mathcal{P}_{11}^{(4)}$ 為 $K_5^{(4)}$-free、`thm_cut=0`、`unif_cut=-47/11`。
   - 另驗證 5-均勻線性族 $\mathcal{D}_m^{(5)}$（`m=4: k=8, |E|=56`、`m=5: k=10, |E|=70` 皆 `unif_min_cut=0`）及完全超圖臨界 $K_{2r-2}^{(r)}$（`r=2..5` 皆 `0`，$K_{2r-3}^{(r)}$ 皆 `<0`）。

## 3. 候選無窮非均權族 $\mathcal{G}_m^{(3)}$ 與 `[5],[6],[7]`（$m \le 8$）完整 AC-FC 分類

- **$\mathcal{G}_m^{(3)} = \operatorname{cone}_x(m \times C_3) \cup \{T_0, \dots, T_{m-1}\}$**（`k=3m+1, |E|=4m`，底點 $m$ 個不相交三角形位於 $\{3j,3j+1,3j+2\}$；`m=2` 取 $T_0=\{0,1,3\}, T_1=\{2,4,5\}$，`m≥3` 取循環橫截三元組 $T_i=\{3i, 3((i+1)\bmod m)+1, 3((i+2)\bmod m)+2\}$）：`m=2,3,4` 皆 $K_4^{(3)}$-free 且 `min_cut(w)=0, unif_cut<0`（$m \ge 5$ 尚未證明）；且 **$\mathcal{G}_2^{(3)} \cong \mathcal{P}_7^{(3)}$**。
- **`[5]`（`m=4..7`）**：`0/15` AC-FC。
- **`[6]`（`m=4..8`，473 型）**：`m=6` 唯一 `1/86`（$\mathcal{C}_3^{(3)}$）；`m=7` 共 `5/138`（`3` 個極小，`2` 個含 $\mathcal{C}_3^{(3)}$）；`m=8` 共 `23/188`（`2` 個極小，其中 `1` 個均權、`1` 個嚴格非均權 $w=(\frac{1}{4},\frac{1}{4},(\frac{1}{8})^4)$）。
- **`[7]`（`m=6,7,8`，`k4free_n7_gen.cpp` + `screen_n7_exact.py` + `screen_n7_m8_exact.py`，`errors=0, maxcuts=0`）**：
  - *註記*：以下 `[7]` 之 AC-FC 與極小計數均僅統計**無孤立點（spanning, $\delta \ge 1$）**超圖；含孤立點者等價於 `[6]` 分類。
  - `m=6`（495 總 / 409 無孤立點）：無孤立點 `0/409` AC-FC（全數經精確 Farkas 反證排除）。
  - `m=7`（1688 總 / 1550 無孤立點）：無孤立點 `2/1550` AC-FC（皆為 $\mathcal{C}_3^{(3)}$ + 1 懸掛邊，`w_0=0`）。
  - `m=8`（5212 總 / 5024 無孤立點 / 5002 無共同頂點）：無孤立點 **`54` 個 AC-FC**（`52` 可約，**恰 `2` 個包含極小，皆非均權 $w=(\frac{1}{4},(\frac{1}{8})^6)$、`unif_cut=-9/14`**）：
    1. $\mathcal{P}_7^{(3)} \cong \mathcal{G}_2^{(3)} = \operatorname{cone}_x(2\times C_3) + \{0,1,3\} + \{2,4,5\}$（`|Aut|=8`）。
    2. `df8 = cone_x(C_6) + {0,1,3} + {2,4,5}`（`|Aut|=12`；刪三角形精確 $t^*_{\text{AC}} = -\frac{1}{2}$，刪錐邊精確 $t^*_{\text{AC}} = -\frac{1}{4}$）。

## 4. Lean 4.37.1 零依賴核心形式化與論文

- **Lean 4.37.1 核心形式化（[`lean/ACFC.lean`](lean/ACFC.lean)）**：完全零 Mathlib 依賴、零 `sorry`、零自訂 `axiom`、零 `native_decide`（僅使用核心規約 `decide`），形式化 19 條核心主定理並通過 `#print axioms` 稽核（僅含標準核心公理 `propext`, `Classical.choice`, `Quot.sound` 或無公理；註：`ACFC` 在 Lean 內以整數／有理權重 `Fin k → Int` 敘述，因有限整係數多面體之有理與實數可行性等價；`balanced_pair_digraph_acfc` 將伸縮恆等式 `htelescope` 作為顯式假設，並於 `Cm3_is_ACFC` 與 `PinchedOdd3_is_ACFC` 內完整證畢；而 $K_4^{(3)}/K_5^{(4)}$-free 性質、$\mathcal{H}_{k,d}$、$\mathcal{P}_{2m+1}^{(4)}$ 非均權性、數值缺口與 `[7]` 普查則由論文與精確腳本驗證）：
  - 核心橋接與工具：`acfc_implies_standard_poonen_fc`、`acfc_implies_frankl`、`indep_set_bound`、`flow_soundness`
  - 定理 1：`balanced_pair_digraph_acfc`、`Cm3_is_ACFC`（`m≥2`）、`PinchedOdd3_is_ACFC`（`m≥3`）
  - 定理 2：`common_vertex_not_ACFC`（`k≥4`）
  - 定理 3：`Cm3_weight_unique`、`Cm3_edge_minimal`（`m≥2`）
  - 定理 4：`PinchedOdd3_strictly_nonuniform`、`PinchedOdd3_weight_unique`、`PinchedOdd3_edge_minimal`（`m≥3`）
  - 定理 5 與推論 5.1：`four_unif_fiber_nonneg`、`Dm4_is_ACFC`、`Dm4_weight_unique`、`Dm4_edge_minimal`（`m≥3`）、`PinchedOdd4_is_ACFC`（`m≥5`）
  - 有限核心證書：`df8_is_ACFC`（於重標號 $A=\{0,1,2\}, B=\{3,4,5\}, x=6$ 下將 `results/df8_flow_cert.json` 之 79 弧半縮放容量加倍以匹配 $2w(S)-8$，以 4 段各 32 狀態之純核心 `decide` 驗證全部 $2^7=128$ 狀態）
- **投稿級 LaTeX 論文稿（[`paper/acfc_frankl.tex`](paper/acfc_frankl.tex)）**：`amsart` 格式，第 7 節精確對齊上述全部 19 個 Lean 定理名稱與文獻基準。

## 5. 一鍵驗證
```bash
bash verify_all.sh
```
（包含 6 個核心精確 Python 腳本、`lean/ACFC.lean` 靜態純淨度檢查、`lean lean/ACFC.lean` 編譯與 19 條主定理 `#print axioms` 稽核；耗時較長的 `[7]` 普查 `k4free_n7_gen.cpp` / `screen_n7_exact.py` / `screen_n7_m8_exact.py` 與輔助基準腳本 `entropy_barrier.py` / `extremal_uc.cpp` 需另行執行。）
