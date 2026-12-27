# P3 交接指南：Action-Closed FC（AC-FC）結構理論與 Frankl 聯集封閉族猜想

> 本文件已更新至**第七輪完美收口定稿版**：除了精確區分 **Action-Closed FC（`AC-FC`）** 與 **標準 Poonen-FC**、完整定理 1–5 與分類外，已完成零依賴 **Lean 4.37.1 形式化**（`lean/ACFC.lean`，19 條主定理零 `sorry`、零 Mathlib、零 `native_decide`）及 `amsart` 論文初稿（`paper/acfc_frankl.tex`）。

## 一、定義與核心成果

- **定義**：`AC-FC` 移除內部聯集封閉約束 $\mathcal{A} \uplus \mathcal{A} = \mathcal{A}$，故嚴格滿足 **`AC-FC ⟹ 標準 Poonen-FC ⟹ Frankl 猜想`**（反之不成立：`k4_three_3sets`、`star_{k,3}`、`Fano` 皆為標準 Poonen-FC 但非 AC-FC）。
- **五個零電腦主定理（`NOTES_Cm3_and_Obstruction.md`）**：
  1. **定理 1（Balanced Pair-Digraph AC-FC，`pair_digraph_r4.py`）**：$r=3$ 無窮族 $\mathcal{C}_m^{(3)}$、$\mathcal{P}_{2m+1}^{(3)}$（非均權）、$\mathcal{H}_{k,d}$。
  2. **定理 2（廣義共同頂點分離定理，`design_fc_r2.py`, `k4free_n6_r3.py`）**：證明 `star_{k,3}` 在 AC-FC 下精確失敗於 $t^*_{\text{AC}} = -\frac{1}{2(k-2)}$（對比 Vaughan 2004 標準 FC）。
  3. **定理 3（$\mathcal{C}_m^{(3)}$ AC-FC 唯一權重與普遍邊極小，`theorems_r5.py`）**：$(2m+2)$-割證書 $-\frac{1}{m(m+3)}$（驗證 `m=2..20`）。
  4. **定理 4（$\mathcal{P}_{2m+1}^{(3)}$ AC-FC 唯一權重、非均權與普遍邊極小，`theorems_r5.py`）**：`m=3..15` 全數驗證。
  5. **定理 5（2-配對望遠鏡勢能與 $\mathcal{D}_m^{(4)}$、`higher_unif_r6.py`）**：$r=4$ 線性族 `k=2m, |E|=5m`（`m=3..6` 均權 AC-FC、`m=4..6` $K_5^{(4)}$-free、`m=3..20` 唯一權重與單邊極小）；推論 5.1 奇數非均權 $\mathcal{P}_{2m+1}^{(4)}$（`P_11^(4)` 驗證 `thm_cut=0, unif_cut=-47/11`）；另驗證 $\mathcal{D}_4^{(5)}, \mathcal{D}_5^{(5)}$ 與 $K_{2r-2}^{(r)}$（`r=2..5`）。
- **無窮非均權族 $\mathcal{G}_m^{(3)}$**（`k=3m+1, |E|=4m`，`m=2,3,4` 驗證；$\mathcal{G}_2^{(3)} \cong \mathcal{P}_7^{(3)}$）。
- **`[5],[6],[7]`（$m \le 8$）完整 $K_4^{(3)}$-free AC-FC 分類**：
  - `[5]`（`m=4..7`）：`0/15`；`[6]`（`m=4..7`）：`m=6` 唯一 $\mathcal{C}_3^{(3)}$、`m=7` 共 `5` 個（`3` 極小）。
  - `[7], m=6`：`0/409` 無孤立點；`m=7`：`2/1550`（皆 $\mathcal{C}_3^{(3)}$ + 懸掛邊）。
  - `[7], m=8`（`5212` 總 / `5024` 無孤立點 / `5002` 無共同頂點）：`54` 個 AC-FC（`52` 可約 + **恰 `2` 個極小，皆非均權** $\mathcal{P}_7^{(3)} \cong \mathcal{G}_2^{(3)}$ 與 `df8`）。
- **第七輪 Lean 4.37.1 形式化與論文**：
  - `lean/ACFC.lean`：零 Mathlib、零 `sorry`、零自訂 `axiom`、零 `native_decide`，以純核心驗證全部 **19 條主定理**（含 `df8_is_ACFC` 之 79 弧整數流證書，128 狀態分 4 段純核心 `decide`），`#print axioms` 全數通過。
  - `paper/acfc_frankl.tex`：`amsart` 論文稿，完整同步上述全部 19 個 Lean 定理名稱。

## 二、檔案地圖

- 形式化與論文：`lean/ACFC.lean`、`paper/acfc_frankl.tex`
- 文檔：`NOTES_Cm3_and_Obstruction.md`、`REPORT.md`、`README.md`、`HANDOFF.md`
- 核心程式：`poonen_fc_oracle.py`（已於 docstring 正名 AC-FC）、`design_fc_r2.py`、`k4free_n6_r3.py`、`pair_digraph_r4.py`、`theorems_r5.py`、`higher_unif_r6.py`
- 大規模分類：`k4free_n7_gen.cpp`、`screen_n7_exact.py`、`screen_n7_m8_exact.py`
- 輔助／驗證：`verify_p3_certs.py`、`entropy_barrier.py`、`extremal_uc.cpp`、`verify_all.sh`
- 結果：`results/p3_r2_summary.json` .. `results/p3_r6_higher_unif.json`、`results/p3_r4_n7_census.json`、`results/p3_r5_n7_m8_census.json`、`results/df8_flow_cert.json`
- 完整打包：`/home/antigravity/p3_frankl_uc_complete.tar.gz`

## 三、一鍵驗證
```bash
bash /home/antigravity/p3_frankl_uc/verify_all.sh
```
（自動執行全部 6 個 Python 驗證腳本、`lean/ACFC.lean` 靜態純淨度檢查、`lean lean/ACFC.lean` 編譯與 19 條主定理 `#print axioms` 稽核。）
