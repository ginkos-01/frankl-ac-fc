# Action-Closed FC（AC-FC）結構理論：五個零電腦主定理與完整分類

> **重要定義釐清（嚴格區分標準 Poonen-FC 與 AC-FC）**
> - **標準 Poonen-FC（Poonen 1992）**：存在權重 $w \in \Delta_{k-1}$，使對每個**同時自身聯集封閉（$\mathcal{A} \uplus \mathcal{A} = \mathcal{A}$）且對 $\mathcal{B}$ 吸收（$\mathcal{A} \uplus \mathcal{B} \subseteq \mathcal{A}$）**的族 $\mathcal{A} \subseteq 2^{[k]}$，皆有 $\sum_{S \in \mathcal{A}} (w(S) - \frac{1}{2}) \ge 0$。
> - **Action-Closed FC（`AC-FC`，或 Picard 線性閉包強 FC 族）**：**移除**內部聯集封閉約束 $\mathcal{A} \uplus \mathcal{A} = \mathcal{A}$，要求對**一切**滿足 $S \in \mathcal{A}, B \in \mathcal{B} \implies S \cup B \in \mathcal{A}$ 的族 $\mathcal{A} \subseteq 2^{[k]}$，皆有 $\sum_{S \in \mathcal{A}} (w(S) - \frac{1}{2}) \ge 0$。
> - **邏輯蘊含關係**：
>   $$\text{AC-FC} \;\Longrightarrow\; \text{標準 Poonen-FC} \;\Longrightarrow\; \text{對一切含 }\mathcal{B}\text{ 之聯集封閉族 }\mathcal{G}\text{ 皆滿足 Frankl 猜想}.$$
>   反之**不成立**（`k4_three_3sets` [Poonen 1992]、`star_{k,3}` [含 4-集之三個 3-子集，Poonen 1992]、`Fano` [Marić et al. 2012] 皆為標準 Poonen-FC，卻嚴格**不是** AC-FC）。因此：**本專案一切正面證書（定理 1、定理 5、`min_cut = 0`）皆嚴格證明比標準 Poonen-FC 更強的 AC-FC 性質；一切負面／極小性／分類結論（定理 2、3、4、5(c) 與 `[5]–[7]` 普查）均針對 AC-FC 框架成立。**

---

## 1. 定理 1：Balanced Pair-Digraph AC-FC 定理（$r = 3$，零電腦證明）

> **定理 1**
> 設 $X$ 為有限底集，$\mathcal{P} \subseteq \binom{X}{2}$，$D = (\mathcal{P}, A)$ 為 $\mathcal{P}$ 上之有向圖，滿足：
> 1. **（弧兩端不相交）** 對每條弧 $(P \to Q) \in A$，皆有 $P \cap Q = \emptyset$。
> 2. **（非零平衡循環流）** 存在不全為零的 $\alpha : A \to \mathbb{R}_{\ge 0}$，使每個 $P \in \mathcal{P}$ 滿足流量守恆 $\sum_{Q:(P\to Q)\in A}\alpha(P\to Q) = \sum_{Q:(Q\to P)\in A}\alpha(Q\to P) =: d(P)$。
>
> 定義 3-均勻超圖 $\mathcal{B}(D) := \{P \cup \{x\} : (P \to Q) \in A,\, x \in Q\}$。則 $\mathcal{B}(D)$ 為 **AC-FC**（故亦為標準 Poonen-FC），且具顯式有理權重：
> $$w_v := \frac{\sum_{P \in \mathcal{P} : v \in P} d(P)}{2 \sum_{P \in \mathcal{P}} d(P)} \qquad (v \in X).$$

**證明（5 行）**：設 $\mathcal{A} \subseteq 2^X$ 為任意 $\mathcal{B}(D)$-封閉族。固定弧 $(P \to Q)$（$Q = \{x_1, x_2\}$），令 $c_{P \to Q}(S) := \mathbf{1}_{P \subseteq S} - \mathbf{1}_{Q \cap S = \emptyset} \in \{-1, 0, +1\}$。按餘集 $R \subseteq X \setminus (P \cup Q)$ 劃分纖維 $\mathcal{A}_R$：負貢獻 $c_{P \to Q}(S) = -1$ 僅出現於 $S = R \cup U$（$U \subsetneq P$，至多 **3** 個）；若至少存在一個，則 $P \cup \{x_1\}, P \cup \{x_2\} \in \mathcal{B}(D)$ 迫使 $R \cup P \cup \{x_1\},\, R \cup P \cup \{x_2\},\, R \cup P \cup Q$ 三個相異 $+1$ 集全數落入 $\mathcal{A}_R$。故 $\sum_{S \in \mathcal{A}} c_{P \to Q}(S) \ge 0$。乘上 $\alpha(P \to Q)$ 求和並利用 $|P|=2$ 時 $\mathbf{1}_{P \subseteq S} - \mathbf{1}_{P \cap S = \emptyset} = |S \cap P| - 1$，得
$$0 \le \sum_{S \in \mathcal{A}} \sum_{P \in \mathcal{P}} d(P)\bigl(|S \cap P| - 1\bigr) = \Bigl(2 \sum_{P \in \mathcal{P}} d(P)\Bigr) \sum_{S \in \mathcal{A}} \Bigl(\sum_{v \in S} w_v - \frac{1}{2}\Bigr). \qquad \blacksquare$$

**三個無窮 AC-FC 推論族**（$K_4^{(3)}$-free 條件見各項）：
- $\mathcal{C}_m^{(3)}$（所有 $m \ge 2$）：$k = 2m, |\mathcal{B}| = 2m$，3-正則，均權 $w_v = \frac{1}{2m}$；$m \ge 3$ 時 $K_4^{(3)}$-free（$\mathcal{C}_2^{(3)} = K_4^{(3)}$）。
- $\mathcal{P}_{2m+1}^{(3)}$（所有 $m \ge 3$，奇數 $k = 2m+1$）：$P_0=\{0,1\}, P_1=\{3,4\}, P_2=\{0,2\}, P_j=\{2j-1,2j\}$（$3\le j\le m$），$|\mathcal{B}| = 2m+2 = k+1$，非均權 $w_0 = \frac{1}{m+1},\, w_{i \ge 1} = \frac{1}{2(m+1)}$，$K_4^{(3)}$-free。
- $\mathcal{H}_{k, d}$（所有 $k \ge 7,\, 3 \le d \le k-3$）：$X=\mathbb{Z}/k\mathbb{Z},\, P_i=\{i,i+1\},\, P_i \to P_{i+d}$，$|\mathcal{B}|=2k$，6-正則均權；**當且僅當 $k \ne 2d$ 時** $K_4^{(3)}$-free（$k = 2d$ 時 $\{0,1,d,d+1\}$ 構成 $K_4^{(3)}$）。

---

## 2. 定理 2：廣義共同頂點分離定理（解釋為何最大流鬆弛不等價於標準 Poonen-FC）

> **定理 2**
> 設 $k \ge 4$，$\mathcal{B} \subseteq 2^{[k]}$ 每條邊皆含頂點 `0` 且大小 $\ge 3$（含一切 $r \ge 3$ 之 $\mathrm{star}_{k, r}$）。定義兩個 $\mathcal{B}$-封閉族（注意：皆**非**自身聯集封閉）：
> $$\mathcal{A}_1 := 2^{[k]} \setminus \bigl(\{\{0, i\} : i \ge 1\} \cup \{[k] \setminus \{0\}\}\bigr), \qquad \mathcal{A}_2 := 2^{[k]} \setminus \bigl(\{[k] \setminus \{0, i\} : i \ge 1\} \cup \{[k] \setminus \{0\}\}\bigr).$$
> 對任意 $w \in \Delta_{k-1}$ 有 $v_w(\mathcal{A}_1) = -(k-3)w_0 + \frac{k-4}{2}$、$v_w(\mathcal{A}_2) = (k-1)w_0 - \frac{k-2}{2}$。取 $\lambda_1 = \frac{k-1}{2(k-2)},\, \lambda_2 = \frac{k-3}{2(k-2)}$ 得
> $$\min\bigl(v_w(\mathcal{A}_1), v_w(\mathcal{A}_2)\bigr) \le -\frac{1}{2(k-2)} < 0. \qquad \blacksquare$$

- **定量分離意義**：$\mathrm{star}_{k, 3}$ 含 $\{0,1,2,3\}$ 的三個 3-子集（Poonen 1992 之 FC 族；Vaughan 2004 亦證任三個共點 3-集皆為標準 FC），故為**標準 Poonen-FC**；定理 2 證明它在 **AC-FC（Picard 最大流鬆弛）** 下精確失敗於 $t^*_{\text{AC}}(\mathrm{star}_{k,3}) = -\frac{1}{2(k-2)}$（`k = 4..10` 精確取等號），說明判定標準 Poonen-FC 時（如 Pulaj 2020/2023 的整數規劃方法）不能丟棄內部聯集封閉約束 $x_A + x_B - 1 \le x_{A \cup B}$、改用多項式時間最大流。

---

## 3. 定理 3：$\mathcal{C}_m^{(3)}$ 權重唯一性與普遍 AC-FC 單邊極小性（所有 $m \ge 2$）

> **獨立集引理（1 行）**：若 $\mathcal{B}$ 以 $w \in \Delta_{k-1}$ 為 AC-FC 且 $T \in \mathcal{I}(\mathcal{B})$（不含任何邊），則 $\mathcal{A} = 2^X \setminus \{T\}$ 為 $\mathcal{B}$-封閉，故 $w(T) \le \frac{1}{2}$。

> **定理 3**
> 1. $\mathcal{C}_m^{(3)}$ 唯一可行的 AC-FC 權重即均權 $w_v = \frac{1}{2m}$。
> 2. 刪除任一邊 $e$（由邊傳遞性取 $e = P_0 \cup \{a_1\}$），顯式 $(2m+2)$-割獨立集 Farkas 證書：
>    - $T_0^{(a)} = P_0\cup\{a_1\}\cup\{a_i:i\ge 2\},\, T_0^{(b)} = P_0\cup\{a_1\}\cup\{b_i:i\ge 2\}$，各賦 $\lambda = \frac{m}{m(m+3)}$；
>    - $U^{(a)} = \{b_1\}\cup\{a_i:i\neq 1\},\, U^{(b)} = \{b_1\}\cup\{b_i:i\neq 1\}$，各賦 $\lambda = \frac{m}{m(m+3)}$；
>    - 對 $j=1,\dots,m-1$：$T_j^{(a)} = P_j\cup\{a_i:i\notin\{j,j+1\}\},\, T_j^{(b)} = P_j\cup\{b_i:i\notin\{j,j+1\}\}$，各賦 $\lambda = \frac{j}{m(m+3)}$。
>
>    滿足 $\sum \lambda = 1$，且對每個 $v \in [2m]$ 精確有 $\sum_T \lambda_T(\frac{1}{2} - \mathbf{1}_{v\in T}) = -\frac{1}{m(m+3)} < 0$（[`theorems_r5.py`](theorems_r5.py) 已於 `m = 2, 3, 4, 5, 6, 7, 8, 10, 15, 20` 驗證）。 $\blacksquare$

---

## 4. 定理 4：$\mathcal{P}_{2m+1}^{(3)}$ 權重唯一性、嚴格非均權與普遍 AC-FC 邊極小性（所有 $m \ge 3$）

對 $\mathcal{P}_{2m+1}^{(3)}$（$J := \{1, 3, \dots, m\}$，$P_j = \{a_j, b_j\}$）：
1. **嚴格非均權（1 行）**：$T_{\text{nu}} = \{1,2\}\cup\{a_j:j\in J\}$ 為獨立集，故 $w_{\text{unif}}(T_{\text{nu}}) = \frac{m+1}{2m+1} > \frac{1}{2}$。
2. **唯一權重**：橫截獨立集及其補集鎖定 $w_0 = w_1 + w_2$ 與 $w(a_j) = w(b_j) = u_j$；再由 $S_0,\dots,S_m$ 組成閉環 $w_1 \le u_1 \le w_2 \le u_3 \le \dots \le u_m \le w_1$，唯一決定 $w_0 = \frac{1}{m+1},\, w_{i \ge 1} = \frac{1}{2(m+1)}$。
3. **普遍 AC-FC 邊極小性**：對全部 $2m+2$ 條邊皆存在顯式獨立集 $T^*(e)$（不含 $\mathcal{P}_{2m+1}^{(3)}\setminus\{e\}$ 任何邊），且 $w(T^*(e)) = \frac{1}{2} + \frac{1}{2(m+1)} > \frac{1}{2}$（[`theorems_r5.py`](theorems_r5.py) 已於 `m = 3, 4, 5, 6, 7, 8, 10, 15` 全數驗證）。

---

## 5. 定理 5：線性邊數 4-均勻 AC-FC 無窮族 $\mathcal{D}_m^{(4)}$ 與奇數族 $\mathcal{P}_{2m+1}^{(4)}$

> **定理 5（2-配對望遠鏡勢能定理，$r = 4$，零電腦證明）**
> 設 $m \ge 3$，$X = [2m]$，$P_i = \{2i, 2i+1\}$（$i \in \mathbb{Z}/m\mathbb{Z}$）。定義 4-均勻超圖（$5m$ 條邊）：
> $$\mathcal{D}_m^{(4)} := \bigl\{P_i \cup P_{i+1} : i \in \mathbb{Z}/m\mathbb{Z}\bigr\} \cup \bigl\{P_i \cup \{x, y\} : i \in \mathbb{Z}/m\mathbb{Z},\; x \in P_{i+1},\; y \in P_{i+2}\bigr\}.$$
> 則：
> 1. **（AC-FC）** $\mathcal{D}_m^{(4)}$ 為 **AC-FC**（故亦為標準 Poonen-FC），權重為均權 $w_v = \frac{1}{2m}$；且 $m \ge 4$ 時為 **$K_5^{(4)}$-free**（$m = 3$ 恰為 $K_6^{(4)}$）。
> 2. **（AC-FC 唯一權重與普遍單邊極小性）** 唯一可行 AC-FC 權重即均權；且刪除任一第 1 類邊（如 $P_0 \cup P_1$）或第 2 類邊（如 $P_0 \cup \{a_1, a_2\}$），皆存在大小 $m+1$ 的獨立集 $T_1^* = P_0 \cup P_1 \cup \{a_3, \dots, a_{m-1}\}$ 與 $T_2^* = P_0 \cup \{a_1, a_2, a_3, \dots, a_{m-1}\}$（$w(T^*) = \frac{m+1}{2m} > \frac{1}{2}$）。

### 證明（2-配對望遠鏡勢能 ＋ 5 桶不相交配對）
對相鄰 3 對 $(P_i, P_{i+1}, P_{i+2})$，記 $s_j := |S \cap P_j| \in \{0, 1, 2\}$，引入 2-配對勢能
$$\phi(s_0, s_1) := -\mathbf{1}_{s_0 = 0 \;\text{or}\; (s_0, s_1) = (1, 0)}.$$
定義局部費用函數
$$c_i(S) := (s_i - 1) + \phi(s_{i+1}, s_{i+2}) - \phi(s_i, s_{i+1}) = \mathbf{1}_{s_i = 2 \;\text{or}\; (s_i, s_{i+1}) = (1, 0)} - \mathbf{1}_{s_{i+1} = 0 \;\text{or}\; (s_{i+1}, s_{i+2}) = (1, 0)} \in \{-1, 0, +1\}.$$
固定外部餘集 $R$ 的 64 元纖維 $\mathcal{A}_R$（僅由 $P_i \cup P_{i+1}$ 與 $P_i \cup \{x, y\}$ 的 5 條生成邊作用）。其中 $c_i = -1$ 恰有 **10** 個集合，$c_i = +1$ 恰有 **10** 個集合（全數滿足 $s_i = 2$）：
- 若 $(\emptyset, \emptyset, \emptyset) \in \mathcal{A}_R$，封閉性迫使全部 10 個 $+1$ 集進入 $\mathcal{A}_R$，淨和 $\ge 0$。
- 否則將其餘 9 個 $-1$ 集劃分為 5 個獨立桶，各自強制 **5 組兩兩不相交**的 $+1$ 目標集（總計 $3+3+1+1+1 = 9$，另留 $(P_i, P_{i+1}, \emptyset)$）：
  1. $\{(U_0, \{a_1\}, \emptyset) : U_0 \subsetneq P_i\}$（3 集） $\longrightarrow$ $\{(P_i, \{a_1\}, V_2) : V_2 \neq \emptyset\}$（3 集）；
  2. $\{(U_0, \{b_1\}, \emptyset) : U_0 \subsetneq P_i\}$（3 集） $\longrightarrow$ $\{(P_i, \{b_1\}, V_2) : V_2 \neq \emptyset\}$（3 集）；
  3. $(\emptyset, \emptyset, \{a_2\}) \longrightarrow (P_i, P_{i+1}, \{a_2\})$；
  4. $(\emptyset, \emptyset, \{b_2\}) \longrightarrow (P_i, P_{i+1}, \{b_2\})$；
  5. $(\emptyset, \emptyset, P_{i+2}) \longrightarrow (P_i, P_{i+1}, P_{i+2})$。

故每個纖維上 $\sum_{S \in \mathcal{A}_R} c_i(S) \ge 0$；對 $i \in \mathbb{Z}/m\mathbb{Z}$ 求和後 $\phi(s_{i+1}, s_{i+2}) - \phi(s_i, s_{i+1})$ 望遠鏡相消，得
$$0 \le \sum_{S \in \mathcal{A}} \sum_{i=0}^{m-1} \bigl(|S \cap P_i| - 1\bigr) = 2m \sum_{S \in \mathcal{A}} \Bigl(\frac{|S|}{2m} - \frac{1}{2}\Bigr). \qquad \blacksquare$$

> **推論 5.1（奇數頂點非均權 4-均勻族 $\mathcal{P}_{2m+1}^{(4)}$，所有 $m \ge 5$）**：在 $(m+1)$-圈（$m+1 \ge 6$）上令 $P_0=\{0,1\},\, P_1=\{3,4\},\, P_2=\{5,6\},\, P_3=\{0,2\},\, P_j=\{2j-1,2j\}$（$4 \le j \le m$），則每個連續三元組 $(P_i, P_{i+1}, P_{i+2})$ 皆兩兩不相交，故套用定理 5 同一個 64 元纖維引理即得 **$|\mathcal{B}| = 5(m+1)$ 條 4-邊、非均權 $w_0 = \frac{1}{m+1},\, w_{i \ge 1} = \frac{1}{2(m+1)}$ 之 AC-FC 族**（`higher_unif_r6.py` 已驗證 $\mathcal{P}_{11}^{(4)}$：$K_5^{(4)}$-free、`thm_cut = 0`、`unif_cut = -47/11`、$T_{\text{nu}} = 6/11 > 1/2$）。

> **更高均勻度驗證（[`higher_unif_r6.py`](higher_unif_r6.py)）**：
> - 5-均勻線性族 $\mathcal{D}_m^{(5)}$（$k = 2m, |\mathcal{B}| = 14m$）：於 `m = 4`（`k=8, |E|=56`）與 `m = 5`（`k=10, |E|=70`）驗證 `unif_min_cut = 0`。
> - 完全超圖臨界點：對 $r = 2, 3, 4, 5$，$K_{2r-2}^{(r)}$（`|E| = 1, 4, 15, 56`）皆 `unif_min_cut = 0`，而 $K_{2r-3}^{(r)}$（$r=3,4,5$）分別給出 `-1/2, -1, -5/2`。

---

## 6. 候選無窮非均權族 $\mathcal{G}_m^{(3)}$ 與 `[5]`、`[6]`、`[7]`（$m \le 8$）完整 AC-FC 分類

- **$\mathcal{G}_m^{(3)} = \operatorname{cone}_x(m \times C_3) \cup \{T_0, \dots, T_{m-1}\}$**（$k = 3m+1,\, |\mathcal{B}| = 4m$，$w_x = \frac{1}{4}, w_v = \frac{1}{4m}$；$m$ 個不相交三角形置於 $\{3j,3j+1,3j+2\}$，$m=2$ 時 $T_0=\{0,1,3\}, T_1=\{2,4,5\}$，$m\ge 3$ 時 $T_i=\{3i, 3((i+1)\bmod m)+1, 3((i+2)\bmod m)+2\}$）：已驗證 `m = 2, 3, 4` 皆 $K_4^{(3)}$-free、`min_cut(w) = 0`、`unif_cut < 0`；$m \ge 5$ 尚未證明（且 **$\mathcal{G}_2^{(3)} \cong \mathcal{P}_7^{(3)}$**）。
- **`[5]`、`[6]`、`[7]`（$m \le 8$）全體 $K_4^{(3)}$-free AC-FC 分類**（[`k4free_n7_gen.cpp`](k4free_n7_gen.cpp)、[`screen_n7_exact.py`](screen_n7_exact.py)、[`screen_n7_m8_exact.py`](screen_n7_m8_exact.py)，`errors=0, maxcuts=0`）：

| 頂點 | $m$ | 總非同構型 | `min_deg≥1` | 無共同頂點 | AC-FC 總數 | 包含極小 | 均權極小 | 備註 |
|:---:|---:|---:|---:|---:|---:|---:|---:|---|
| `[5]` | 4–7 | 15 | 15 | 11 | **0** | 0 | 0 | 全非 AC-FC（`m=8` 無 $K_4^{(3)}$-free 圖） |
| `[6]` | 4–5 | 61 | 51 | 42 | **0** | 0 | 0 | 全非 AC-FC（皆具精確 Farkas 反證） |
| `[6]` | 6 | 86 | 82 | 77 | **1** | **1** | **1** | 唯一 $\mathcal{C}_3^{(3)}$ |
| `[6]` | 7 | 138 | 137 | 133 | **5** | **3** | **3** | `[0],[1],[4]` 極小；`[2],[3]` 含 $\mathcal{C}_3^{(3)}$ |
| `[6]` | 8 | 188 | 188 | 186 | **23** | **2** | **1** | 1 均權極小、1 非均權極小 $w=(\frac{1}{4},\frac{1}{4},(\frac{1}{8})^4)$ |
| `[7]` | 6 | 495 | 409 | 394 | **0** | 0 | 0 | 無孤立點全非 AC-FC（皆具精確 Farkas 反證） |
| `[7]` | 7 | 1688 | 1550 | 1530 | **2** | **0** | 0 | 皆為 $\mathcal{C}_3^{(3)}$ + 1 懸掛邊（`w_0=0`） |
| `[7]` | **8** | **5212** | **5024** | **5002** | **54** | **2** | **0** | 52 可約；**恰 2 個極小皆非均權** |

> *統計慣例*：後三欄（AC-FC 總數、包含極小、均權極小）均僅統計**無孤立點（`min_deg ≥ 1`, spanning）**之超圖；加入孤立點不改變 AC-FC 與包含極小性。

`[7], m = 8` 無孤立點（`min_deg ≥ 1`）唯一 2 個 AC-FC 包含極小族（皆具度序列 `[3,3,3,3,3,3,6]`、$w = (\frac{1}{4}, (\frac{1}{8})^6)$、`unif_cut = -9/14`）：
1. $\mathcal{P}_7^{(3)} \cong \mathcal{G}_2^{(3)} = \operatorname{cone}_x(2 \times C_3) \cup \{\{0,1,3\}, \{2,4,5\}\}$（`|Aut| = 8`；刪邊精確 $t^*_{\text{AC}} \in \{-\frac{7}{18}, -\frac{3}{8}, -\frac{1}{4}\}$）。
2. `df8 = cone_x(C_6) + {0,1,3} + {2,4,5}`（`|Aut| = 12`；刪三角形精確 $t^*_{\text{AC}} = -\frac{1}{2}$，刪錐邊精確 $t^*_{\text{AC}} = -\frac{1}{4}$）。

---

## 7. 與國際研究前沿之精確文獻對照（截至 2026 年 12 月）

| 研究軸線 | 國際文獻基準（SOTA） | 本專案定位與原創價值 |
|---|---|---|
| 熵方法全域下界 | Gilmer (2022, `0.01`) → Alweiss–Huang–Sellke / Chase–Lovett / Sawin (2022, `0.381966`) → Liu (2023, `0.3823455`) → Costa–Sadhu (`arXiv:2610.02295`, **`0.38288525`**；2026 年底另有未經同儕審查預印本繼續推進) | `entropy_barrier.py` 為獨立驗證與近似封閉障礙診斷（未推進全域常數下界） |
| 小規模窮舉 | $n \le 12$、$|\mathcal{F}| \le 46$ 已證成立（Bošnjak–Marković、Roberts–Simpson 等） | `extremal_uc.cpp`（$n \le 4$）僅作基準驗證 |
| 標準 Poonen-FC（3-集與高均勻度） | Poonen (1992)、Vaughan (2004)、Morris (2006)、Marić et al. (2012)、Pulaj (2020 *Math. Comp.*, 2023 *Exp. Math.*: 證明 $\mathrm{FC}(3,n)=\lfloor n/2\rfloor+1$) | **未超越**標準 Poonen-FC 門檻演算法；但定理 2 精確量化了 Picard 最大流鬆弛與標準 Poonen-FC 之分離缺口 |
| **Action-Closed FC（AC-FC）結構理論** | 文獻幾乎未單獨系統刻劃此線性／吸收閉包強子類 | **本專案核心原創貢獻**：零電腦定理 1–5（含 $r=3$ 平衡配對有向圖、$r=4$ 望遠鏡勢能線性族 $\mathcal{D}_m^{(4)}$、奇數非均權族 $\mathcal{P}_{2m+1}^{(3)}, \mathcal{P}_{2m+1}^{(4)}$、普遍邊極小性與權重唯一性）及 $n \le 7, m \le 8$ 完整分類 |

---

## 8. Lean 4.37.1 零依賴核心形式化與論文

為降低對人類或 AI 文字推導的信任門檻，上述主定理的核心 AC-FC／障礙／權重唯一性／邊極小性陳述與有限證書 `df8` 已在零 Mathlib 依賴、零 `sorry`、零自訂 `axiom`、零 `native_decide`（僅核心 `decide`）的單檔 [`lean/ACFC.lean`](lean/ACFC.lean)（Lean 4.37.1）中形式化，共計 **19 條主定理**，全部通過 `#print axioms` 稽核（僅依賴標準 Lean 核心公理 `propext`, `Classical.choice`, `Quot.sound` 或無公理）。需說明：Lean 內 `ACFC` 以整數／有理權重 `Fin k → Int` 敘述（有限整係數多面體之有理與實數可行性等價）；`balanced_pair_digraph_acfc` 將伸縮恆等式 `htelescope` 作為顯式假設（於 `Cm3_is_ACFC` 與 `PinchedOdd3_is_ACFC` 內完整證畢）；而 $K_4^{(3)}/K_5^{(4)}$-free 性質、$\mathcal{H}_{k,d}$、$\mathcal{P}_{2m+1}^{(4)}$ 非均權性、各數值缺口與 `[7]` 普查則由論文與精確腳本驗證。詳見投稿級 `amsart` 論文稿 [`paper/acfc_frankl.tex`](paper/acfc_frankl.tex) 第 7 節；`bash verify_all.sh` 執行 6 個核心 Python 腳本與 Lean 稽核（`[7]` 普查與輔助基準腳本另行執行）。
