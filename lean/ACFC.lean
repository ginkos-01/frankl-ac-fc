/-!
# Action-Closed Frankl-Complete (AC-FC) Families — Dependency-Free Lean 4 Formalization

Self-contained kernel-verified proofs (zero Mathlib, zero `sorry`, zero custom axioms,
zero `native_decide`) of:
  * Core definitions: `ACFC`, `StandardPoonenFC`, `acfc_implies_standard_poonen_fc`,
    and the fiber-decomposition bridge `acfc_implies_frankl`.
  * Independent-Set Lemma (`indep_set_bound`) and integer flow soundness (`flow_soundness`).
  * Theorem 1 (`balanced_pair_digraph_acfc`) and all-parameter corollaries
    `Cm3_is_ACFC` (all `m ≥ 2`) and `PinchedOdd3_is_ACFC` (all `m ≥ 3`).
  * Theorem 2 (`common_vertex_not_ACFC`, all `k ≥ 4`).
  * Theorem 3 (`Cm3_weight_unique`, `Cm3_edge_minimal`, all `m ≥ 2`).
  * Theorem 4 (`PinchedOdd3_strictly_nonuniform`, `PinchedOdd3_weight_unique`,
    `PinchedOdd3_edge_minimal`, all `m ≥ 3`).
  * Theorem 5 (`Dm4_is_ACFC`, `Dm4_weight_unique`, `Dm4_edge_minimal`, all `m ≥ 3`)
    and Corollary 5.1 (`PinchedOdd4_is_ACFC`, all `m ≥ 5`).
  * Kernel-checked 79-arc integer flow certificate `df8_is_ACFC`.
-/

set_option autoImplicit false

namespace ACFC

-- ============================================================================
-- Section 1: Finite Subsets, Summation over 2^[k], and Core Definitions
-- ============================================================================

abbrev Subset (k : Nat) := Fin k → Bool

def snoc {k : Nat} (s : Subset k) (b : Bool) : Subset (k + 1) :=
  fun i => if h : i.val < k then s ⟨i.val, h⟩ else b

def init {k : Nat} (s : Subset (k + 1)) : Subset k :=
  fun i => s ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩

def lastBit {k : Nat} (s : Subset (k + 1)) : Bool :=
  s ⟨k, Nat.lt_succ_self k⟩

theorem snoc_init_last {k : Nat} (s : Subset (k + 1)) :
    snoc (init s) (lastBit s) = s := by
  funext i
  simp only [snoc, init, lastBit]
  split
  · rfl
  · next h =>
    have hi : i.val = k := Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.le_of_not_lt h)
    congr 1; exact Fin.ext hi.symm

def unionS {k : Nat} (s b : Subset k) : Subset k :=
  fun i => s i || b i

def complS {k : Nat} (s : Subset k) : Subset k :=
  fun i => !(s i)

def setBit {k : Nat} (s : Subset k) (p : Fin k) (b : Bool) : Subset k :=
  fun i => if i = p then b else s i

def tripleS {k : Nat} (p0 p1 x : Fin k) : Subset k :=
  fun i => decide (i = p0 || i = p1 || i = x)

def quadS {k : Nat} (p0 p1 x y : Fin k) : Subset k :=
  fun i => decide (i = p0 || i = p1 || i = x || i = y)

def eqS : (k : Nat) → Subset k → Subset k → Bool
  | 0, _, _ => true
  | k + 1, s, t => (lastBit s == lastBit t) && eqS k (init s) (init t)

theorem eqS_iff {k : Nat} (s t : Subset k) : eqS k s t = true ↔ s = t := by
  induction k with
  | zero =>
    simp only [eqS, true_iff]
    funext i; exact i.elim0
  | succ k ih =>
    simp only [eqS, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · intro ⟨hl, hi⟩
      rw [← snoc_init_last s, ← snoc_init_last t, hl, hi]
    · intro h; subst h; exact ⟨rfl, rfl⟩

@[simp] theorem setBit_self {k : Nat} (s : Subset k) (p : Fin k) (b : Bool) :
    setBit s p b p = b := by simp [setBit]

theorem setBit_ne {k : Nat} (s : Subset k) {p q : Fin k} (h : q ≠ p) (b : Bool) :
    setBit s p b q = s q := by simp [setBit, h]

-- Recursive summation over all 2^k subsets of Fin k
def sumAll : (k : Nat) → (Subset k → Int) → Int
  | 0, f => f (fun i => i.elim0)
  | k + 1, f => sumAll k (fun s => f (snoc s false)) + sumAll k (fun s => f (snoc s true))

theorem sumAll_zero (k : Nat) : sumAll k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumAll, ih]

theorem sumAll_congr {k : Nat} {f g : Subset k → Int} (h : ∀ s, f s = g s) :
    sumAll k f = sumAll k g := by
  induction k with
  | zero => exact h _
  | succ k ih =>
    simp only [sumAll]
    rw [ih (fun s => h (snoc s false)), ih (fun s => h (snoc s true))]

theorem sumAll_add {k : Nat} (f g : Subset k → Int) :
    sumAll k (fun s => f s + g s) = sumAll k f + sumAll k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumAll, ih]; omega

theorem sumAll_sub {k : Nat} (f g : Subset k → Int) :
    sumAll k (fun s => f s - g s) = sumAll k f - sumAll k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumAll, ih]; omega

theorem sumAll_neg {k : Nat} (f : Subset k → Int) :
    sumAll k (fun s => -f s) = -sumAll k f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumAll, ih]; omega

theorem sumAll_mul {k : Nat} (c : Int) (f : Subset k → Int) :
    sumAll k (fun s => c * f s) = c * sumAll k f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumAll, ih, Int.mul_add]

theorem sumAll_nonneg {k : Nat} {f : Subset k → Int} (h : ∀ s, 0 ≤ f s) :
    0 ≤ sumAll k f := by
  induction k with
  | zero => exact h _
  | succ k ih =>
    have h1 := ih (fun s => h (snoc s false))
    have h2 := ih (fun s => h (snoc s true))
    simp only [sumAll]; omega

theorem sumAll_compl {k : Nat} (f : Subset k → Int) :
    sumAll k (fun s => f (complS s)) = sumAll k f := by
  induction k with
  | zero => apply congrArg f; funext i; exact i.elim0
  | succ k ih =>
    simp only [sumAll]
    have h1 : (fun s => f (complS (snoc s false))) = (fun s => f (snoc (complS s) true)) := by
      funext s; apply congrArg f; funext i; simp only [complS, snoc]; split <;> simp
    have h2 : (fun s => f (complS (snoc s true))) = (fun s => f (snoc (complS s) false)) := by
      funext s; apply congrArg f; funext i; simp only [complS, snoc]; split <;> simp
    rw [h1, h2, ih (fun s => f (snoc s true)), ih (fun s => f (snoc s false))]; omega

theorem sumAll_single {k : Nat} (t : Subset k) (c : Int) :
    sumAll k (fun s => if eqS k s t then c else 0) = c := by
  induction k with
  | zero => simp [sumAll, eqS]
  | succ k ih =>
    simp only [sumAll, eqS]
    have hinit_f : ∀ (s : Subset k), init (snoc s false) = s := by
      intro s; funext i; simp [init, snoc, i.isLt]
    have hinit_t : ∀ (s : Subset k), init (snoc s true) = s := by
      intro s; funext i; simp [init, snoc, i.isLt]
    have hlast_f : ∀ (s : Subset k), lastBit (snoc s false) = false := by
      intro s; simp [lastBit, snoc]
    have hlast_t : ∀ (s : Subset k), lastBit (snoc s true) = true := by
      intro s; simp [lastBit, snoc]
    simp only [hlast_f, hlast_t, hinit_f, hinit_t]
    cases hb : lastBit t with
    | false =>
      have h0 : (fun s : Subset k => if ((true == false) && eqS k s (init t)) = true then c else 0) = (fun _ => 0) := by
        funext s; simp
      have h1 : (fun s : Subset k => if ((false == false) && eqS k s (init t)) = true then c else 0) =
                (fun s : Subset k => if eqS k s (init t) = true then c else 0) := by
        funext s; simp
      rw [h0, h1, sumAll_zero, ih (init t)]; omega
    | true =>
      have h0 : (fun s : Subset k => if ((false == true) && eqS k s (init t)) = true then c else 0) = (fun _ => 0) := by
        funext s; simp
      have h1 : (fun s : Subset k => if ((true == true) && eqS k s (init t)) = true then c else 0) =
                (fun s : Subset k => if eqS k s (init t) = true then c else 0) := by
        funext s; simp
      rw [h0, h1, sumAll_zero, ih (init t)]; omega

theorem sumAll_split_at {k : Nat} (p : Fin k) (f : Subset k → Int) :
    sumAll k f = sumAll k (fun s => if s p = false then f s + f (setBit s p true) else 0) := by
  induction k with
  | zero => exact p.elim0
  | succ k ih =>
    simp only [sumAll]
    by_cases hp : p.val < k
    · let p' : Fin k := ⟨p.val, hp⟩
      have hsnoc_p : ∀ (s : Subset k) b, snoc s b p = s p' := by intro s b; simp [snoc, p', hp]
      have hset_snoc : ∀ (s : Subset k) b, setBit (snoc s b) p true = snoc (setBit s p' true) b := by
        intro s b; funext i; simp only [setBit, snoc]
        by_cases hi : i.val < k
        · simp only [hi, dite_true]
          have hiff : (i = p) ↔ ((⟨i.val, hi⟩ : Fin k) = p') := by
            constructor <;> (intro h; exact Fin.ext (by simpa [p'] using congrArg Fin.val h))
          by_cases he : i = p
          · rw [ite_eq_left he, ite_eq_left (hiff.mp he)]
          · rw [ite_eq_right he, ite_eq_right (fun hc => he (hiff.mpr hc))]
        · have hne : i ≠ p := fun h => hi (by simpa [h] using hp)
          simp [hi, hne]
      rw [ih p' (fun s => f (snoc s false)), ih p' (fun s => f (snoc s true))]
      congr 1
      · apply sumAll_congr; intro s; simp [hsnoc_p, hset_snoc]
      · apply sumAll_congr; intro s; simp [hsnoc_p, hset_snoc]
    · have hp_eq : p = ⟨k, Nat.lt_succ_self k⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp p.isLt) (Nat.le_of_not_lt hp))
      subst hp_eq
      have hset_last : ∀ (s : Subset k), setBit (snoc s false) ⟨k, Nat.lt_succ_self k⟩ true = snoc s true := by
        intro s; funext i; simp only [setBit, snoc]
        by_cases hi : i.val < k
        · have hne : i ≠ ⟨k, Nat.lt_succ_self k⟩ := fun h => by have := congrArg Fin.val h; omega
          simp [hi, hne]
        · have he : i = ⟨k, Nat.lt_succ_self k⟩ :=
            Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.le_of_not_lt hi))
          simp [he]
      have h1 : (fun s : Subset k => if snoc s false ⟨k, Nat.lt_succ_self k⟩ = false then
          f (snoc s false) + f (setBit (snoc s false) ⟨k, Nat.lt_succ_self k⟩ true) else 0) =
          (fun s : Subset k => f (snoc s false) + f (snoc s true)) := by
        funext s; simp [snoc, hset_last]
      have h2 : (fun s : Subset k => if snoc s true ⟨k, Nat.lt_succ_self k⟩ = false then
          f (snoc s true) + f (setBit (snoc s true) ⟨k, Nat.lt_succ_self k⟩ true) else 0) =
          (fun _ => 0) := by
        funext s; simp [snoc]
      rw [h1, h2, sumAll_add, sumAll_zero]; omega

-- Summation over Fin k
def sumFin : (k : Nat) → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, w => sumFin k (fun i => w i.castSucc) + w (Fin.last k)

theorem sumFin_congr {k : Nat} {f g : Fin k → Int} (h : ∀ i, f i = g i) :
    sumFin k f = sumFin k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem sumFin_zero (k : Nat) : sumFin k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]

theorem sumFin_nonneg {k : Nat} {w : Fin k → Int} (h : ∀ i, 0 ≤ w i) : 0 ≤ sumFin k w := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    have h1 := ih (w := fun i => w i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    simp only [sumFin]; omega

theorem sumFin_le {k : Nat} {f g : Fin k → Int} (h : ∀ i, f i ≤ g i) : sumFin k f ≤ sumFin k g := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    have h1 := ih (f := fun i => f i.castSucc) (g := fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    simp only [sumFin]; omega

theorem sumFin_add {k : Nat} (f g : Fin k → Int) :
    sumFin k (fun i => f i + g i) = sumFin k f + sumFin k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumFin, ih]; omega

theorem sumFin_sub {k : Nat} (f g : Fin k → Int) :
    sumFin k (fun i => f i - g i) = sumFin k f - sumFin k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumFin, ih]; omega

theorem sumFin_neg {k : Nat} (f : Fin k → Int) :
    sumFin k (fun i => -f i) = -sumFin k f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumFin, ih]; omega

theorem sumFin_mul {k : Nat} (c : Int) (f : Fin k → Int) :
    sumFin k (fun i => c * f i) = c * sumFin k f := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih => simp only [sumFin, ih, Int.mul_add]

theorem sumFin_single {k : Nat} (p : Fin k) (f : Fin k → Int) :
    sumFin k (fun i => if i = p then f i else 0) = f p := by
  induction k with
  | zero => exact p.elim0
  | succ k ih =>
    simp only [sumFin]
    by_cases hp : p.val < k
    · let p' : Fin k := ⟨p.val, hp⟩
      have h1 : sumFin k (fun i : Fin k => if i.castSucc = p then f i.castSucc else 0) =
                sumFin k (fun i : Fin k => if i = p' then f i.castSucc else 0) := by
        apply sumFin_congr; intro i
        have hiff : (i.castSucc = p) ↔ (i = p') := by
          constructor <;> (intro h; exact Fin.ext (by simpa [p'] using congrArg Fin.val h))
        by_cases he : i = p'
        · rw [ite_eq_left (hiff.mpr he), ite_eq_left he]
        · rw [ite_eq_right (fun hc => he (hiff.mp hc)), ite_eq_right he]
      have hne : Fin.last k ≠ p := fun h => by
        have := congrArg Fin.val h; simp [Fin.last] at this; omega
      rw [h1, ih p' (fun i => f i.castSucc), ite_eq_right hne]
      have hp_eq : p'.castSucc = p := Fin.ext rfl
      rw [hp_eq]; omega
    · have hp_eq : p = Fin.last k :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp p.isLt) (Nat.le_of_not_lt hp))
      subst hp_eq
      have hz : sumFin k (fun i : Fin k => if i.castSucc = Fin.last k then f i.castSucc else 0) = 0 := by
        rw [sumFin_congr (fun i => ite_eq_right (fun h => by
          have := congrArg Fin.val h; simp [Fin.last] at this; have := i.isLt; omega))]
        exact sumFin_zero k
      rw [hz]; simp

def weightSum {k : Nat} (w : Fin k → Int) (s : Subset k) : Int :=
  sumFin k (fun i => if s i then w i else 0)

def totalW {k : Nat} (w : Fin k → Int) : Int := sumFin k w

def valW {k : Nat} (w : Fin k → Int) (s : Subset k) : Int :=
  2 * weightSum w s - totalW w

def familyVal {k : Nat} (w : Fin k → Int) (A : Subset k → Bool) : Int :=
  sumAll k (fun s => if A s then valW w s else 0)

theorem weightSum_compl {k : Nat} (w : Fin k → Int) (s : Subset k) :
    weightSum w (complS s) + weightSum w s = totalW w := by
  simp only [weightSum, totalW]
  rw [← sumFin_add];  apply sumFin_congr; intro i
  simp only [complS]
  have : ∀ b : Bool, (if !b then w i else 0) + (if b then w i else 0) = w i := by
    intro b; cases b <;> simp
  exact this (s i)

theorem valW_compl {k : Nat} (w : Fin k → Int) (s : Subset k) :
    valW w (complS s) = -valW w s := by
  have h := weightSum_compl w s
  simp only [valW]; omega

theorem sumAll_valW_eq_zero {k : Nat} (w : Fin k → Int) :
    sumAll k (valW w) = 0 := by
  have h1 := sumAll_compl (valW w)
  have h2 : sumAll k (fun s => valW w (complS s)) = -sumAll k (valW w) := by
    rw [sumAll_congr (valW_compl w), sumAll_neg]
  omega

theorem weightSum_setBit {k : Nat} (w : Fin k → Int) (s : Subset k) (p : Fin k) (b : Bool) :
    weightSum w (setBit s p b) =
      weightSum w s + (if b then w p else 0) - (if s p then w p else 0) := by
  have h1 : sumFin k (fun i => if setBit s p b i then w i else 0) =
      sumFin k (fun i => if s i then w i else 0) +
      sumFin k (fun i => if i = p then ((if b then w i else 0) - (if s i then w i else 0)) else 0) := by
    rw [← sumFin_add]; apply sumFin_congr; intro i; simp only [setBit]
    split
    · next hi => subst hi; omega
    · omega
  simp only [weightSum]
  rw [h1, sumFin_single]; omega

theorem totalW_const_one (k : Nat) : totalW (fun _ : Fin k => (1 : Int)) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [totalW, sumFin] at *; omega

theorem sumAll_const_one (k : Nat) : sumAll k (fun _ => 1) = (2 ^ k : Nat) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumAll, ih, Nat.pow_succ]; omega

theorem sumAll_swap_fin {k m : Nat} (f : Fin m → Subset k → Int) :
    sumAll k (fun s => sumFin m (fun i => f i s)) = sumFin m (fun i => sumAll k (f i)) := by
  induction m with
  | zero => simp [sumFin, sumAll_zero]
  | succ m ih => simp only [sumFin]; rw [sumAll_add, ih]

theorem sumAll_elem_count_val {k : Nat} (w : Fin k → Int) (A : Subset k → Bool) :
    familyVal w A = 2 * sumFin k (fun i => w i * sumAll k (fun s => if A s && s i then 1 else 0))
                    - totalW w * sumAll k (fun s => if A s then 1 else 0) := by
  have h1 : familyVal w A =
      2 * sumAll k (fun s => sumFin k (fun i => w i * (if A s && s i then (1 : Int) else 0)))
      - totalW w * sumAll k (fun s => if A s then (1 : Int) else 0) := by
    simp only [familyVal, valW]
    rw [← sumAll_mul, ← sumAll_mul, ← sumAll_sub]
    apply sumAll_congr; intro s
    cases hA : A s with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      have hz : sumFin k (fun i => w i * (0 : Int)) = 0 := by
        rw [sumFin_congr (fun i => Int.mul_zero (w i))]; exact sumFin_zero k
      rw [hz]; omega
    | true =>
      simp only [Bool.true_and, ite_true]
      have heq : sumFin k (fun i => w i * if s i = true then (1 : Int) else 0) = weightSum w s := by
        simp only [weightSum]; apply sumFin_congr; intro i
        cases s i <;> simp
      rw [heq]; omega
  rw [h1, sumAll_swap_fin]
  congr 2; apply sumFin_congr; intro i; exact sumAll_mul (w i) _

-- ============================================================================
-- Section 2: Action-Closed FC vs Standard Poonen-FC & Bridge to Frankl
-- ============================================================================

def IsActionClosed {k : Nat} (B : List (Subset k)) (A : Subset k → Bool) : Prop :=
  ∀ s b, b ∈ B → A s = true → A (unionS s b) = true

def IsUnionClosed {k : Nat} (A : Subset k → Bool) : Prop :=
  ∀ s t, A s = true → A t = true → A (unionS s t) = true

def ValidWeight {k : Nat} (w : Fin k → Int) : Prop :=
  (∀ i, 0 ≤ w i) ∧ 0 < totalW w

def ACFC (k : Nat) (B : List (Subset k)) (w : Fin k → Int) : Prop :=
  ValidWeight w ∧ ∀ A, IsActionClosed B A → 0 ≤ familyVal w A

def StandardPoonenFC (k : Nat) (B : List (Subset k)) (w : Fin k → Int) : Prop :=
  ValidWeight w ∧ ∀ A, IsUnionClosed A → IsActionClosed B A → 0 ≤ familyVal w A

theorem acfc_implies_standard_poonen_fc {k : Nat} {B : List (Subset k)} {w : Fin k → Int}
    (h : ACFC k B w) : StandardPoonenFC k B w :=
  ⟨h.1, fun A _ hac => h.2 A hac⟩

def liftS {k r : Nat} (b : Subset k) : Subset (k + r) :=
  fun i => if h : i.val < k then b ⟨i.val, h⟩ else false

def splitConcat {k r : Nat} (s : Subset k) (t : Subset r) : Subset (k + r) :=
  fun i => if h : i.val < k then s ⟨i.val, h⟩ else t ⟨i.val - k, by omega⟩

theorem sumAll_split_concat (k r : Nat) (f : Subset (k + r) → Int) :
    sumAll (k + r) f = sumAll r (fun t => sumAll k (fun s => f (splitConcat s t))) := by
  induction r with
  | zero =>
    simp only [Nat.add_zero, sumAll]
    apply sumAll_congr; intro s; apply congrArg f; funext i; simp [splitConcat, i.isLt]
  | succ r ih =>
    change sumAll (k + r) (fun u => f (snoc u false)) + sumAll (k + r) (fun u => f (snoc u true)) =
           sumAll r (fun t => sumAll k (fun s => f (splitConcat s (snoc t false)))) +
           sumAll r (fun t => sumAll k (fun s => f (splitConcat s (snoc t true))))
    rw [ih, ih]
    congr 1
    · apply sumAll_congr; intro t; apply sumAll_congr; intro s; apply congrArg f; funext i
      simp only [snoc, splitConcat]
      have hi : i.val < k + r + 1 := i.isLt
      by_cases h2 : i.val < k
      · have h1 : i.val < k + r := by omega
        simp [h1, h2]
      · by_cases h3 : i.val - k < r
        · have h1 : i.val < k + r := by omega
          simp [h1, h2, h3]
        · have h1 : ¬ (i.val < k + r) := by omega
          simp [h1, h2, h3]
    · apply sumAll_congr; intro t; apply sumAll_congr; intro s; apply congrArg f; funext i
      simp only [snoc, splitConcat]
      have hi : i.val < k + r + 1 := i.isLt
      by_cases h2 : i.val < k
      · have h1 : i.val < k + r := by omega
        simp [h1, h2]
      · by_cases h3 : i.val - k < r
        · have h1 : i.val < k + r := by omega
          simp [h1, h2, h3]
        · have h1 : ¬ (i.val < k + r) := by omega
          simp [h1, h2, h3]

theorem unionS_splitConcat_lift {k r : Nat} (s b : Subset k) (t : Subset r) :
    unionS (splitConcat s t) (liftS b) = splitConcat (unionS s b) t := by
  funext i; simp only [unionS, splitConcat, liftS]
  by_cases h : i.val < k <;> simp [h]

theorem acfc_implies_frankl {k r : Nat} {B : List (Subset k)} {w : Fin k → Int}
    (hac : ACFC k B w) (G : Subset (k + r) → Bool)
    (hG : IsActionClosed (B.map liftS) G) :
    ∃ i : Fin k,
      sumAll (k + r) (fun u => if G u then 1 else 0) ≤
      2 * sumAll (k + r) (fun u => if G u && u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k r)⟩ then 1 else 0) := by
  have hfib : ∀ t : Subset r, 0 ≤ familyVal w (fun s => G (splitConcat s t)) := by
    intro t; apply hac.2; intro s b hb hs
    have := hG (splitConcat s t) (liftS b) (List.mem_map_of_mem hb) hs
    rwa [unionS_splitConcat_lift] at this
  have htot : 0 ≤ sumAll r (fun t => familyVal w (fun s => G (splitConcat s t))) := sumAll_nonneg hfib
  have hsum_eq :
      sumAll r (fun t => familyVal w (fun s => G (splitConcat s t))) =
      sumFin k (fun i => w i *
        (2 * sumAll (k + r) (fun u => if G u && u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k r)⟩ then 1 else 0)
         - sumAll (k + r) (fun u => if G u then 1 else 0))) := by
    have hlin : ∀ t, familyVal w (fun s => G (splitConcat s t)) =
        sumFin k (fun i => w i *
          (2 * sumAll k (fun s => if G (splitConcat s t) && s i then 1 else 0)
           - sumAll k (fun s => if G (splitConcat s t) then 1 else 0))) := by
      intro t
      rw [sumAll_elem_count_val]; simp only [totalW]
      have hpull : ∀ (m : Nat) (g : Fin m → Int) (c : Int),
          sumFin m g * c = sumFin m (fun i => g i * c) := by
        intro m g c; induction m with
        | zero => simp [sumFin]
        | succ m ih => simp only [sumFin, Int.add_mul, ih]
      rw [hpull, ← sumFin_mul, ← sumFin_sub]
      apply sumFin_congr; intro i
      rw [Int.mul_sub, Int.mul_left_comm]
    rw [sumAll_congr hlin, sumAll_swap_fin]
    apply sumFin_congr; intro i
    rw [sumAll_mul, sumAll_sub, sumAll_mul, sumAll_split_concat, sumAll_split_concat]
    congr 2; congr 1; apply sumAll_congr; intro t; apply sumAll_congr; intro s
    simp [splitConcat, i.isLt]
  rw [hsum_eq] at htot
  apply Classical.byContradiction
  intro hno
  have hall : ∀ i : Fin k,
      2 * sumAll (k + r) (fun u => if G u && u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k r)⟩ then 1 else 0)
      - sumAll (k + r) (fun u => if G u then 1 else 0) ≤ -1 := by
    intro i
    have hni : ¬ (_ ≤ _) := fun hi => hno ⟨i, hi⟩
    omega
  have hle : sumFin k (fun i => w i *
      (2 * sumAll (k + r) (fun u => if G u && u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k r)⟩ then 1 else 0)
       - sumAll (k + r) (fun u => if G u then 1 else 0))) ≤ -totalW w := by
    have hstep := sumFin_le (k := k) (g := fun i => -w i) (fun i => by
      have hm := Int.mul_le_mul_of_nonneg_left (hall i) (hac.1.1 i)
      rw [Int.mul_neg, Int.mul_one] at hm; exact hm)
    rw [sumFin_neg] at hstep; exact hstep
  have := hac.1.2; omega

-- ============================================================================
-- Section 3: Independent-Set Lemma & Integer Flow Soundness
-- ============================================================================

def IsIndep {k : Nat} (B : List (Subset k)) (T : Subset k) : Prop :=
  ∀ b ∈ B, ∃ i : Fin k, b i = true ∧ T i = false

theorem indep_set_bound {k : Nat} {B : List (Subset k)} {w : Fin k → Int} {T : Subset k}
    (hac : ACFC k B w) (hT : IsIndep B T) :
    2 * weightSum w T ≤ totalW w := by
  have hcl : IsActionClosed B (fun s => !(eqS k s T)) := by
    intro s b hb hs
    obtain ⟨i, hbi, hTi⟩ := hT b hb
    have hne : unionS s b ≠ T := fun he => by
      have := congrFun he i; simp [unionS, hbi, hTi] at this
    have hf : eqS k (unionS s b) T = false := by
      cases h : eqS k (unionS s b) T
      · rfl
      · exact absurd ((eqS_iff _ _).mp h) hne
    simp [hf]
  have hv := hac.2 (fun s => !(eqS k s T)) hcl
  have hdiff : familyVal w (fun s => !(eqS k s T)) =
      sumAll k (valW w) - sumAll k (fun s => if eqS k s T then valW w T else 0) := by
    simp only [familyVal]; rw [← sumAll_sub]; apply sumAll_congr; intro s
    have : ∀ (b : Bool) (x y : Int), (b = true → x = y) →
        (if !b then x else 0) = x - (if b then y else 0) := by
      intro b x y hxy; cases b
      · simp
      · simp [hxy rfl]
    exact this (eqS k s T) (valW w s) (valW w T) (fun h => congrArg (valW w) ((eqS_iff s T).mp h))
  rw [hdiff, sumAll_valW_eq_zero, sumAll_single] at hv
  simp only [valW] at hv; omega

-- Integer flow soundness over Nat-indexed states 0..N-1
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_nonneg {n : Nat} {f : Nat → Int} (h : ∀ s, s < n → 0 ≤ f s) :
    0 ≤ sumRange n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    have h1 := ih (fun s hs => h s (Nat.lt_succ_of_lt hs))
    have h2 := h n (Nat.lt_succ_self n)
    simp only [sumRange]; omega

theorem sumRange_add {n : Nat} (f g : Nat → Int) :
    sumRange n (fun s => f s + g s) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]; omega

theorem sumRange_single {n t : Nat} (ht : t < n) (c : Int) :
    sumRange n (fun s => if s = t then c else 0) = c := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumRange]
    by_cases he : n = t
    · subst he
      have hz : ∀ m, m ≤ n → sumRange m (fun s => if s = n then c else 0) = 0 := by
        intro m hm; induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [sumRange, ihm (Nat.le_of_succ_le hm), ite_eq_right (by omega : m ≠ n)]
          omega
      simp [hz n (Nat.le_refl n)]
    · rw [ih (by omega), ite_eq_right he]; omega

def outFlow (arcs : List (Nat × Nat × Int)) (s : Nat) : Int :=
  arcs.foldr (fun a acc => (if a.1 = s then a.2.2 else 0) + acc) 0

def inFlow (arcs : List (Nat × Nat × Int)) (s : Nat) : Int :=
  arcs.foldr (fun a acc => (if a.2.1 = s then a.2.2 else 0) + acc) 0

theorem sumRange_flow_diff (N : Nat) (arcs : List (Nat × Nat × Int)) (A : Nat → Bool)
    (hbounds : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N ∧ 0 ≤ a.2.2)
    (hclosed : ∀ a ∈ arcs, A a.1 = true → A a.2.1 = true) :
    sumRange N (fun s => if A s then outFlow arcs s - inFlow arcs s else 0) ≤ 0 := by
  induction arcs with
  | nil =>
    have hz : ∀ n, sumRange n (fun s => if A s then (0 : Int) - 0 else 0) = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ihn => rw [sumRange, ihn, Int.sub_self, ite_self, Int.add_zero]
    simp only [outFlow, inFlow, List.foldr_nil, hz]; exact Int.le_refl 0
  | cons a rest ih =>
    have ⟨h1, h2, hcap⟩ := hbounds a (List.mem_cons_self ..)
    have hcl := hclosed a (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hbounds x (List.mem_cons_of_mem _ hx))
                     (fun x hx => hclosed x (List.mem_cons_of_mem _ hx))
    have hstep : (fun s => if A s then outFlow (a :: rest) s - inFlow (a :: rest) s else 0) =
        (fun s => ((if s = a.1 then (if A a.1 then a.2.2 else 0) else 0)
                 + (if s = a.2.1 then (if A a.2.1 then -a.2.2 else 0) else 0))
                + (if A s then outFlow rest s - inFlow rest s else 0)) := by
      funext s
      simp only [outFlow, inFlow, List.foldr_cons]
      by_cases hs1 : s = a.1 <;> by_cases hs2 : s = a.2.1
      · rw [ite_eq_left hs1, ite_eq_left hs2, ite_eq_left hs1.symm, ite_eq_left hs2.symm, hs1]
        have heq : a.2.1 = a.1 := hs2.symm.trans hs1
        rw [heq]; cases A a.1 <;> simp <;> omega
      · rw [ite_eq_left hs1, ite_eq_right hs2, ite_eq_left hs1.symm, ite_eq_right (Ne.symm hs2), hs1]
        cases A a.1 <;> simp <;> omega
      · rw [ite_eq_right hs1, ite_eq_left hs2, ite_eq_right (Ne.symm hs1), ite_eq_left hs2.symm, hs2]
        cases A a.2.1 <;> simp <;> omega
      · rw [ite_eq_right hs1, ite_eq_right hs2, ite_eq_right (Ne.symm hs1), ite_eq_right (Ne.symm hs2)]
        cases A s <;> simp
    rw [hstep, sumRange_add, sumRange_add, sumRange_single h1, sumRange_single h2]
    cases hAu : A a.1 with
    | false => cases A a.2.1 <;> simp <;> omega
    | true => simp [hcl hAu]; omega

theorem flow_soundness (N : Nat) (val : Nat → Int) (arcs : List (Nat × Nat × Int))
    (hbounds : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N ∧ 0 ≤ a.2.2)
    (hbal : ∀ s, s < N → 0 ≤ val s + outFlow arcs s - inFlow arcs s)
    (A : Nat → Bool)
    (hclosed : ∀ a ∈ arcs, A a.1 = true → A a.2.1 = true) :
    0 ≤ sumRange N (fun s => if A s then val s else 0) := by
  have h1 : 0 ≤ sumRange N (fun s => if A s then val s + outFlow arcs s - inFlow arcs s else 0) :=
    sumRange_nonneg (fun s hs => by
      have hb := hbal s hs
      cases A s
      · simp only [Bool.false_eq_true, ite_false]; exact Int.le_refl 0
      · simp only [ite_true]; exact hb)
  have hsplit : sumRange N (fun s => if A s then val s + outFlow arcs s - inFlow arcs s else 0) =
      sumRange N (fun s => if A s then val s else 0) +
      sumRange N (fun s => if A s then outFlow arcs s - inFlow arcs s else 0) := by
    rw [← sumRange_add]; congr 1; funext s; cases A s <;> simp <;> omega
  have h2 := sumRange_flow_diff N arcs A hbounds hclosed
  omega

-- ============================================================================
-- Section 4: Theorem 1 — Balanced Pair-Digraph AC-FC Theorem
-- ============================================================================

def indPair {k : Nat} (p0 p1 : Fin k) (s : Subset k) : Int :=
  if s p0 && s p1 then 1 else 0

def indDisj {k : Nat} (q0 q1 : Fin k) (s : Subset k) : Int :=
  if !(s q0) && !(s q1) then 1 else 0

def pairArcCost {k : Nat} (p0 p1 q0 q1 : Fin k) (s : Subset k) : Int :=
  indPair p0 p1 s - indDisj q0 q1 s

-- Instant 2-branch proof of the 16-element fiber inequality
theorem pair_arc_fiber_16 (A : Bool → Bool → Bool → Bool → Bool)
    (h1 : ∀ a b c d, A a b c d = true → A true true true d = true)
    (h2 : ∀ a b c d, A a b c d = true → A true true c true = true) :
    let g := fun a b c d => if A a b c d then ((if a && b then (1 : Int) else 0) - (if !c && !d then 1 else 0)) else 0
    0 ≤ (g false false false false + g false false false true) +
        (g false false true false + g false false true true) +
        ((g false true false false + g false true false true) +
         (g false true true false + g false true true true)) +
        (((g true false false false + g true false false true) +
          (g true false true false + g true false true true)) +
         ((g true true false false + g true true false true) +
          (g true true true false + g true true true true))) := by
  intro g
  have hpos_ge : ∀ a b c d, (c = true ∨ d = true) → 0 ≤ g a b c d := by
    intro a b c d hcd; simp only [g]
    cases A a b c d <;> cases a <;> cases b <;> cases c <;> cases d <;> simp_all
  have h0001 := hpos_ge false false false true (Or.inr rfl)
  have h0010 := hpos_ge false false true false (Or.inl rfl)
  have h0011 := hpos_ge false false true true  (Or.inl rfl)
  have h0101 := hpos_ge false true false true  (Or.inr rfl)
  have h0110 := hpos_ge false true true false  (Or.inl rfl)
  have h0111 := hpos_ge false true true true   (Or.inl rfl)
  have h1001 := hpos_ge true false false true  (Or.inr rfl)
  have h1010 := hpos_ge true false true false  (Or.inl rfl)
  have h1011 := hpos_ge true false true true   (Or.inl rfl)
  have h1100 : 0 ≤ g true true false false := by simp only [g]; cases A true true false false <;> decide
  have hneg_ge : ∀ a b, -1 ≤ g a b false false := by
    intro a b; simp only [g]; cases A a b false false <;> cases a <;> cases b <;> decide
  have hn00 := hneg_ge false false
  have hn01 := hneg_ge false true
  have hn10 := hneg_ge true false
  by_cases hneg : A false false false false = true ∨ A false true false false = true ∨ A true false false false = true
  · have ht1 : A true true true false = true := by rcases hneg with h | h | h <;> exact h1 _ _ _ _ h
    have ht2 : A true true false true = true := by rcases hneg with h | h | h <;> exact h2 _ _ _ _ h
    have ht3 : A true true true true = true := h2 true true true false ht1
    have hp1 : g true true false true = 1 := by simp [g, ht2]
    have hp2 : g true true true false = 1 := by simp [g, ht1]
    have hp3 : g true true true true  = 1 := by simp [g, ht3]
    omega
  · have hz0 : g false false false false = 0 := by
      cases h : A false false false false
      · simp [g, h]
      · exact absurd (Or.inl h) hneg
    have hz1 : g false true false false = 0 := by
      cases h : A false true false false
      · simp [g, h]
      · exact absurd (Or.inr (Or.inl h)) hneg
    have hz2 : g true false false false = 0 := by
      cases h : A true false false false
      · simp [g, h]
      · exact absurd (Or.inr (Or.inr h)) hneg
    have hp1 := hpos_ge true true false true (Or.inr rfl)
    have hp2 := hpos_ge true true true false (Or.inl rfl)
    have hp3 := hpos_ge true true true true  (Or.inl rfl)
    omega

-- Reusable coordinate-splitting helper for both 4-bit (Thm 1) and 6-bit (Thm 5) fibers
def sumBool (f : Bool → Int) : Int := f false + f true

theorem setBit_self_false {k : Nat} (s : Subset k) (p : Fin k) (h : s p = false) :
    setBit s p false = s := by
  funext i; simp only [setBit]; by_cases hi : i = p
  · rw [hi, ite_eq_left rfl, h]
  · rw [ite_eq_right hi]

theorem sumAll_split_step {k : Nat} (p : Fin k) (P : Subset k → Bool) (g : Subset k → Int)
    (hP : ∀ s b, P (setBit s p b) = P s) :
    sumAll k (fun s => if P s then g s else 0) =
      sumAll k (fun s => if (!s p) && P s then sumBool (fun b => g (setBit s p b)) else 0) := by
  rw [sumAll_split_at p]
  apply sumAll_congr; intro s
  by_cases hp : s p = false
  · simp only [hp, ite_true, Bool.not_false, Bool.true_and, sumBool]
    rw [hP s true, setBit_self_false s p hp]
    cases P s <;> simp
  · have hpt : s p = true := by cases h : s p <;> simp_all
    simp [hpt]

-- Helper: rewrite 4 nested split sums cleanly without huge simp lists
def set4 {k : Nat} (s : Subset k) (p0 p1 q0 q1 : Fin k) (a b c d : Bool) : Subset k :=
  setBit (setBit (setBit (setBit s p0 a) p1 b) q0 c) q1 d

theorem split4_eq {k : Nat} (p0 p1 q0 q1 : Fin k)
    (hp01 : p0 ≠ p1) (hp0q0 : p0 ≠ q0) (hp0q1 : p0 ≠ q1)
    (hp1q0 : p1 ≠ q0) (hp1q1 : p1 ≠ q1) (hq01 : q0 ≠ q1)
    (f : Subset k → Int) :
    sumAll k f = sumAll k (fun s =>
      if s p0 = false && s p1 = false && s q0 = false && s q1 = false then
        let g := fun a b c d => f (set4 s p0 p1 q0 q1 a b c d)
        (g false false false false + g false false false true) +
        (g false false true false + g false false true true) +
        ((g false true false false + g false true false true) +
         (g false true true false + g false true true true)) +
        (((g true false false false + g true false false true) +
          (g true false true false + g true false true true)) +
         ((g true true false false + g true true false true) +
          (g true true true false + g true true true true)))
      else 0) := by
  have h0 : sumAll k f = sumAll k (fun s => if true then f s else 0) := by simp
  rw [h0]
  rw [sumAll_split_step q1 (fun _ => true) f (fun _ _ => rfl)]
  rw [sumAll_split_step q0 _ _ (by intro s b; simp [setBit_ne _ hq01.symm])]
  rw [sumAll_split_step p1 _ _ (by intro s b; simp [setBit_ne _ hp1q0.symm, setBit_ne _ hp1q1.symm])]
  rw [sumAll_split_step p0 _ _ (by intro s b; simp [setBit_ne _ hp01.symm, setBit_ne _ hp0q0.symm, setBit_ne _ hp0q1.symm])]
  apply sumAll_congr; intro s
  simp only [sumBool, Bool.and_true, set4]
  have hcond : ((!s p0) && (!s p1) && (!s q0) && (!s q1)) =
      (s p0 == false && s p1 == false && s q0 == false && s q1 == false) := by
    cases s p0 <;> cases s p1 <;> cases s q0 <;> cases s q1 <;> rfl
  rw [show (!s p0 && (!s p1 && (!s q0 && !s q1))) = ((!s p0) && (!s p1) && (!s q0) && (!s q1)) by
        simp [Bool.and_assoc]]
  rw [hcond]
  cases hc : (s p0 == false && s p1 == false && s q0 == false && s q1 == false)
  · simp
  · simp only [ite_true]

theorem pair_arc_fiber_nonneg {k : Nat} (p0 p1 q0 q1 : Fin k)
    (hp01 : p0 ≠ p1) (hp0q0 : p0 ≠ q0) (hp0q1 : p0 ≠ q1)
    (hp1q0 : p1 ≠ q0) (hp1q1 : p1 ≠ q1) (hq01 : q0 ≠ q1)
    (A : Subset k → Bool)
    (hcl0 : ∀ s, A s = true → A (unionS s (tripleS p0 p1 q0)) = true)
    (hcl1 : ∀ s, A s = true → A (unionS s (tripleS p0 p1 q1)) = true) :
    0 ≤ sumAll k (fun s => if A s then pairArcCost p0 p1 q0 q1 s else 0) := by
  rw [split4_eq p0 p1 q0 q1 hp01 hp0q0 hp0q1 hp1q0 hp1q1 hq01]
  apply sumAll_nonneg; intro s
  split
  · let AA (a b c d : Bool) : Bool := A (set4 s p0 p1 q0 q1 a b c d)
    have hget : ∀ a b c d,
        set4 s p0 p1 q0 q1 a b c d p0 = a ∧ set4 s p0 p1 q0 q1 a b c d p1 = b ∧
        set4 s p0 p1 q0 q1 a b c d q0 = c ∧ set4 s p0 p1 q0 q1 a b c d q1 = d := by
      intro a b c d
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [set4, setBit, hp01, hp0q0, hp0q1, hp1q0, hp1q1, hq01]
    have hnorm : ∀ (u : Subset k) (a b c d : Bool),
        u p0 = a → u p1 = b → u q0 = c → u q1 = d →
        (∀ i, i ≠ p0 → i ≠ p1 → i ≠ q0 → i ≠ q1 → u i = s i) → u = set4 s p0 p1 q0 q1 a b c d := by
      intro u a b c d g0 g1 g2 g3 gr; funext i; simp only [set4, setBit]
      by_cases e0 : i = p0
      · rw [e0, ite_eq_right hp0q1, ite_eq_right hp0q0, ite_eq_right hp01, ite_eq_left rfl, g0]
      · by_cases e1 : i = p1
        · rw [e1, ite_eq_right hp1q1, ite_eq_right hp1q0, ite_eq_left rfl, g1]
        · by_cases e2 : i = q0
          · rw [e2, ite_eq_right hq01, ite_eq_left rfl, g2]
          · by_cases e3 : i = q1
            · rw [e3, ite_eq_left rfl, g3]
            · rw [ite_eq_right e3, ite_eq_right e2, ite_eq_right e1, ite_eq_right e0, gr i e0 e1 e2 e3]
    have hA0 : ∀ a b c d, AA a b c d = true → AA true true true d = true := by
      intro a b c d hA
      have heq : unionS (set4 s p0 p1 q0 q1 a b c d) (tripleS p0 p1 q0) = set4 s p0 p1 q0 q1 true true true d :=
        hnorm _ _ _ _ _ (by simp [unionS, tripleS]) (by simp [unionS, tripleS]) (by simp [unionS, tripleS])
          (by obtain ⟨_,_,_,g3⟩ := hget a b c d; simp [unionS, tripleS, g3, hp0q1.symm, hp1q1.symm, hq01.symm])
          (by intro i e0 e1 e2 e3; simp [unionS, tripleS, set4, setBit, e0, e1, e2, e3])
      have := hcl0 _ hA; rwa [heq] at this
    have hA1 : ∀ a b c d, AA a b c d = true → AA true true c true = true := by
      intro a b c d hA
      have heq : unionS (set4 s p0 p1 q0 q1 a b c d) (tripleS p0 p1 q1) = set4 s p0 p1 q0 q1 true true c true :=
        hnorm _ _ _ _ _ (by simp [unionS, tripleS]) (by simp [unionS, tripleS])
          (by obtain ⟨_,_,g2,_⟩ := hget a b c d; simp [unionS, tripleS, g2, hp0q0.symm, hp1q0.symm, hq01])
          (by simp [unionS, tripleS])
          (by intro i e0 e1 e2 e3; simp [unionS, tripleS, set4, setBit, e0, e1, e2, e3])
      have := hcl1 _ hA; rwa [heq] at this
    have hval : ∀ a b c d, (if A (set4 s p0 p1 q0 q1 a b c d) then pairArcCost p0 p1 q0 q1 (set4 s p0 p1 q0 q1 a b c d) else 0) =
        (if AA a b c d then ((if a && b then (1 : Int) else 0) - (if !c && !d then 1 else 0)) else 0) := by
      intro a b c d; obtain ⟨g0, g1, g2, g3⟩ := hget a b c d
      simp [AA, pairArcCost, indPair, indDisj, g0, g1, g2, g3]
    simp only [hval]
    exact pair_arc_fiber_16 AA hA0 hA1
  · exact Int.le_refl 0

theorem pair_contrib_eq {k : Nat} (p0 p1 : Fin k) (s : Subset k) :
    indPair p0 p1 s - indDisj p0 p1 s =
      (if s p0 then 1 else 0) + (if s p1 then 1 else 0) - 1 := by
  simp only [indPair, indDisj]; cases s p0 <;> cases s p1 <;> decide

structure PairArc (k : Nat) where
  p0 : Fin k
  p1 : Fin k
  q0 : Fin k
  q1 : Fin k
  wt : Int
  hwt : 0 ≤ wt
  hp01 : p0 ≠ p1
  hp0q0 : p0 ≠ q0
  hp0q1 : p0 ≠ q1
  hp1q0 : p1 ≠ q0
  hp1q1 : p1 ≠ q1
  hq01 : q0 ≠ q1

def edgesOfArcs {k : Nat} (arcs : List (PairArc k)) : List (Subset k) :=
  arcs.flatMap (fun a => [tripleS a.p0 a.p1 a.q0, tripleS a.p0 a.p1 a.q1])

theorem balanced_pair_digraph_acfc {k : Nat}
    (arcs : List (PairArc k)) (w : Fin k → Int) (hvalid : ValidWeight w)
    (c : Int) (hc : 0 < c)
    (htelescope : ∀ s : Subset k,
      arcs.foldr (fun a acc => a.wt * pairArcCost a.p0 a.p1 a.q0 a.q1 s + acc) 0 =
      c * valW w s) :
    ACFC k (edgesOfArcs arcs) w := by
  refine ⟨hvalid, fun A hA => ?_⟩
  have hsum_nonneg : ∀ (xs : List (PairArc k)),
      (∀ a ∈ xs, ∀ s, A s = true → A (unionS s (tripleS a.p0 a.p1 a.q0)) = true) →
      (∀ a ∈ xs, ∀ s, A s = true → A (unionS s (tripleS a.p0 a.p1 a.q1)) = true) →
      0 ≤ sumAll k (fun s => if A s then xs.foldr (fun a acc => a.wt * pairArcCost a.p0 a.p1 a.q0 a.q1 s + acc) 0 else 0) := by
    intro xs h0 h1
    induction xs with
    | nil => simp [sumAll_zero]
    | cons a rest ih =>
      have hterm : 0 ≤ sumAll k (fun s => if A s then a.wt * pairArcCost a.p0 a.p1 a.q0 a.q1 s else 0) := by
        have hrew : (fun s => if A s then a.wt * pairArcCost a.p0 a.p1 a.q0 a.q1 s else 0) =
                    (fun s => a.wt * (if A s then pairArcCost a.p0 a.p1 a.q0 a.q1 s else 0)) := by
          funext s; cases A s <;> simp
        rw [hrew, sumAll_mul]
        exact Int.mul_nonneg a.hwt
          (pair_arc_fiber_nonneg a.p0 a.p1 a.q0 a.q1 a.hp01 a.hp0q0 a.hp0q1 a.hp1q0 a.hp1q1 a.hq01
            A (h0 a (List.mem_cons_self ..)) (h1 a (List.mem_cons_self ..)))
      have hrest := ih (fun x hx => h0 x (List.mem_cons_of_mem _ hx))
                       (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      have hsplit : (fun s => if A s then (a :: rest).foldr (fun x acc => x.wt * pairArcCost x.p0 x.p1 x.q0 x.q1 s + acc) 0 else 0) =
          (fun s => (if A s then a.wt * pairArcCost a.p0 a.p1 a.q0 a.q1 s else 0) +
                    (if A s then rest.foldr (fun x acc => x.wt * pairArcCost x.p0 x.p1 x.q0 x.q1 s + acc) 0 else 0)) := by
        funext s; simp only [List.foldr_cons]; cases A s <;> simp
      rw [hsplit, sumAll_add]; omega
  have hmain := hsum_nonneg arcs
    (fun a ha s hs => hA s _ (List.mem_flatMap.mpr ⟨a, ha, by simp⟩) hs)
    (fun a ha s hs => hA s _ (List.mem_flatMap.mpr ⟨a, ha, by simp⟩) hs)
  have heq : sumAll k (fun s => if A s then arcs.foldr (fun a acc => a.wt * pairArcCost a.p0 a.p1 a.q0 a.q1 s + acc) 0 else 0) =
      c * familyVal w A := by
    simp only [familyVal]; rw [← sumAll_mul]
    apply sumAll_congr; intro s; cases A s <;> simp [htelescope]
  rw [heq] at hmain
  apply Classical.byContradiction
  intro hlt
  have := Int.mul_le_mul_of_nonneg_left (show familyVal w A ≤ -1 by omega) (Int.le_of_lt hc)
  omega

theorem foldr_shift_mod (L : Nat) (hL : 0 < L) (g : Nat → Int) :
    (List.range L).foldr (fun j acc => g ((j + 1) % L) + acc) 0 =
    (List.range L).foldr (fun j acc => g j + acc) 0 := by
  cases L with
  | zero => omega
  | succ n =>
    have hpull : ∀ (xs : List Nat) (h : Nat → Int) (a : Int),
        xs.foldr (fun j acc => h j + acc) a = xs.foldr (fun j acc => h j + acc) 0 + a := by
      intro xs h a; induction xs with
      | nil => simp
      | cons x xs ih => simp only [List.foldr_cons, ih]; omega
    have hlhs : (List.range (n + 1)).foldr (fun j acc => g ((j + 1) % (n + 1)) + acc) 0 =
        (List.range n).foldr (fun j acc => g (j + 1) + acc) 0 + g 0 := by
      rw [List.range_succ, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil, Int.add_zero, Nat.mod_self]
      rw [hpull]
      congr 1
      have heq : ∀ (xs : List Nat), (∀ x ∈ xs, x < n) →
          xs.foldr (fun j acc => g ((j + 1) % (n + 1)) + acc) 0 =
          xs.foldr (fun j acc => g (j + 1) + acc) 0 := by
        intro xs hxs; induction xs with
        | nil => rfl
        | cons x xs ih =>
          have hx := hxs x (List.mem_cons_self ..)
          simp only [List.foldr_cons, Nat.mod_eq_of_lt (by omega : x + 1 < n + 1)]
          rw [ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
      exact heq (List.range n) (fun x hx => List.mem_range.mp hx)
    have hrhs : (List.range (n + 1)).foldr (fun j acc => g j + acc) 0 =
        g 0 + (List.range n).foldr (fun j acc => g (j + 1) + acc) 0 := by
      rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    rw [hlhs, hrhs]; omega

def cycleArcs {k : Nat} (L : Nat) (hL : 0 < L) (P : Fin L → Fin k × Fin k)
    (hdist : ∀ i : Fin L,
      let ni : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩
      (P i).1 ≠ (P i).2 ∧ (P i).1 ≠ (P ni).1 ∧ (P i).1 ≠ (P ni).2 ∧
      (P i).2 ≠ (P ni).1 ∧ (P i).2 ≠ (P ni).2 ∧ (P ni).1 ≠ (P ni).2) :
    List (PairArc k) :=
  (List.finRange L).map (fun i =>
    let ni : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩
    let d := hdist i
    ⟨(P i).1, (P i).2, (P ni).1, (P ni).2, 1, by omega, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2⟩)

theorem map_finRange_val (L : Nat) : (List.finRange L).map Fin.val = List.range L := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2; simp

theorem sum_cycleArcs {k L : Nat} (hL : 0 < L) (P : Fin L → Fin k × Fin k)
    (hdist : ∀ i : Fin L,
      let ni : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩
      (P i).1 ≠ (P i).2 ∧ (P i).1 ≠ (P ni).1 ∧ (P i).1 ≠ (P ni).2 ∧
      (P i).2 ≠ (P ni).1 ∧ (P i).2 ≠ (P ni).2 ∧ (P ni).1 ≠ (P ni).2)
    (s : Subset k) :
    (cycleArcs L hL P hdist).foldr (fun a acc => a.wt * pairArcCost a.p0 a.p1 a.q0 a.q1 s + acc) 0 =
    (List.finRange L).foldr (fun i acc => ((if s (P i).1 then (1 : Int) else 0) + (if s (P i).2 then 1 else 0) - 1) + acc) 0 := by
  simp only [cycleArcs, List.foldr_map, Int.one_mul, pairArcCost]
  have hsplit : ∀ (xs : List (Fin L)) (f g : Fin L → Int),
      xs.foldr (fun i acc => (f i - g i) + acc) 0 =
      xs.foldr (fun i acc => f i + acc) 0 - xs.foldr (fun i acc => g i + acc) 0 := by
    intro xs f g; induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.foldr_cons, ih]; omega
  rw [hsplit]
  let gn : Nat → Int := fun j => if hj : j < L then indDisj (P ⟨j, hj⟩).1 (P ⟨j, hj⟩).2 s else 0
  have hshift :
      (List.finRange L).foldr (fun i acc => indDisj (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).1 (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).2 s + acc) 0 =
      (List.finRange L).foldr (fun i acc => indDisj (P i).1 (P i).2 s + acc) 0 := by
    have h1 : (List.finRange L).foldr (fun i acc => indDisj (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).1 (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).2 s + acc) 0 =
              (List.range L).foldr (fun j acc => gn ((j + 1) % L) + acc) 0 := by
      rw [← map_finRange_val L, List.foldr_map]
      congr 1; funext i acc; simp [gn, Nat.mod_lt _ hL]
    have h2 : (List.finRange L).foldr (fun i acc => indDisj (P i).1 (P i).2 s + acc) 0 =
              (List.range L).foldr (fun j acc => gn j + acc) 0 := by
      rw [← map_finRange_val L, List.foldr_map]
      congr 1; funext i acc; simp [gn, i.isLt]
    rw [h1, h2]; exact foldr_shift_mod L hL gn
  rw [hshift, ← hsplit]
  congr 1; funext i acc; rw [pair_contrib_eq]

theorem foldr_finRange_eq_sumFin (m : Nat) (f : Fin m → Int) :
    (List.finRange m).foldr (fun i acc => f i + acc) 0 = sumFin m f := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    have hmap : List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange,
          List.getElem_map, List.getElem_singleton]
        split
        · exact Fin.ext rfl
        · next hge =>
          have : i = m := by simp at hi1; omega
          exact Fin.ext (by simp [Fin.last, this])
    rw [hmap, List.foldr_append, List.foldr_map]
    simp only [List.foldr_cons, List.foldr_nil, Int.add_zero]
    have hpull : ∀ (xs : List (Fin m)) (h : Fin m → Int) (a : Int),
        xs.foldr (fun i acc => h i + acc) a = xs.foldr (fun i acc => h i + acc) 0 + a := by
      intro xs h a; induction xs with
      | nil => simp
      | cons x xs ihx => simp only [List.foldr_cons, ihx]; omega
    rw [hpull, ih (fun i => f i.castSucc)]; rfl

theorem sumFin_sub_const (m : Nat) (f : Fin m → Int) (c : Int) :
    sumFin m (fun i => f i - c) = sumFin m f - (m : Int) * c := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]; omega

-- Corollary 1.1: C_m^(3) (all m ≥ 2) is uniform AC-FC
def pairCm3 (m : Nat) (i : Fin m) : Fin (2 * m) × Fin (2 * m) :=
  (⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩)

theorem pairCm3_dist (m : Nat) (hm : m ≥ 2) (i : Fin m) :
    let ni : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    (pairCm3 m i).1 ≠ (pairCm3 m i).2 ∧ (pairCm3 m i).1 ≠ (pairCm3 m ni).1 ∧
    (pairCm3 m i).1 ≠ (pairCm3 m ni).2 ∧ (pairCm3 m i).2 ≠ (pairCm3 m ni).1 ∧
    (pairCm3 m i).2 ≠ (pairCm3 m ni).2 ∧ (pairCm3 m ni).1 ≠ (pairCm3 m ni).2 := by
  have hne : i.val ≠ (i.val + 1) % m := by
    intro h; by_cases hlt : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · rw [show i.val + 1 = m by omega, Nat.mod_self] at h; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;>
    simp only [pairCm3] at this <;> omega

def Cm3 (m : Nat) (hm : m ≥ 2) : List (Subset (2 * m)) :=
  edgesOfArcs (cycleArcs m (by omega) (pairCm3 m) (pairCm3_dist m hm))

theorem weightSum_pairs_2m (m : Nat) (s : Subset (2 * m)) :
    sumFin m (fun i => (if s ⟨2 * i.val, by omega⟩ then (1 : Int) else 0) +
                       (if s ⟨2 * i.val + 1, by omega⟩ then 1 else 0)) =
    weightSum (fun _ => 1) s := by
  have hgen : ∀ n (hn : n ≤ m),
      sumFin n (fun i => (if s ⟨2 * i.val, by omega⟩ then (1 : Int) else 0) +
                         (if s ⟨2 * i.val + 1, by omega⟩ then 1 else 0)) =
      sumFin (2 * n) (fun j => if s ⟨j.val, by omega⟩ then 1 else 0) := by
    intro n hn; induction n with
    | zero => rfl
    | succ n ih =>
      have hi := ih (Nat.le_of_succ_le hn)
      change sumFin n (fun i => (if s ⟨2 * i.val, by omega⟩ then (1 : Int) else 0) +
                                (if s ⟨2 * i.val + 1, by omega⟩ then 1 else 0)) +
             ((if s ⟨2 * n, by omega⟩ then 1 else 0) + (if s ⟨2 * n + 1, by omega⟩ then 1 else 0)) =
             sumFin (2 * n) (fun j => if s ⟨j.val, by omega⟩ then 1 else 0) +
             (if s ⟨2 * n, by omega⟩ then 1 else 0) +
             (if s ⟨2 * n + 1, by omega⟩ then 1 else 0)
      rw [hi]; omega
  exact hgen m (Nat.le_refl m)

theorem Cm3_is_ACFC (m : Nat) (hm : m ≥ 2) :
    ACFC (2 * m) (Cm3 m hm) (fun _ => 1) := by
  let raw := cycleArcs m (by omega) (pairCm3 m) (pairCm3_dist m hm)
  let doubled : List (PairArc (2 * m)) := raw.map (fun a => ⟨a.p0, a.p1, a.q0, a.q1, 2, by omega, a.hp01, a.hp0q0, a.hp0q1, a.hp1q0, a.hp1q1, a.hq01⟩)
  have hedges : edgesOfArcs doubled = Cm3 m hm := by
    simp [edgesOfArcs, doubled, Cm3, raw, List.flatMap_map]
  rw [← hedges]
  apply balanced_pair_digraph_acfc doubled (fun _ => 1)
    ⟨fun _ => Int.le_of_lt Int.zero_lt_one, by rw [totalW_const_one]; exact Int.ofNat_lt.mpr (by omega : 0 < 2 * m)⟩ 1 (by omega)
  intro s
  have hdbl : doubled.foldr (fun a acc => a.wt * pairArcCost a.p0 a.p1 a.q0 a.q1 s + acc) 0 =
      2 * raw.foldr (fun a acc => a.wt * pairArcCost a.p0 a.p1 a.q0 a.q1 s + acc) 0 := by
    simp only [doubled, raw, cycleArcs, List.foldr_map, Int.one_mul]
    clear hedges doubled raw
    induction (List.finRange m) with
    | nil => simp
    | cons x xs ih => simp only [List.foldr_cons, ih]; omega
  rw [hdbl, sum_cycleArcs (by omega) (pairCm3 m) (pairCm3_dist m hm) s,
      foldr_finRange_eq_sumFin, sumFin_sub_const]
  have hwp : sumFin m (fun i => (if s (pairCm3 m i).1 then (1 : Int) else 0) +
                                (if s (pairCm3 m i).2 then 1 else 0)) = weightSum (fun _ => 1) s :=
    weightSum_pairs_2m m s
  rw [hwp, valW, totalW_const_one]
  omega

-- Corollary 1.2: Pinched odd-vertex family P_{2m+1}^(3) (all m ≥ 3) is non-uniform AC-FC
def pairPodd3 (m : Nat) (hm : m ≥ 3) (i : Fin (m + 1)) : Fin (2 * m + 1) × Fin (2 * m + 1) :=
  if h0 : i.val = 0 then (⟨0, by omega⟩, ⟨1, by omega⟩)
  else if h1 : i.val = 1 then (⟨3, by omega⟩, ⟨4, by omega⟩)
  else if h2 : i.val = 2 then (⟨0, by omega⟩, ⟨2, by omega⟩)
  else (⟨2 * i.val - 1, by omega⟩, ⟨2 * i.val, by omega⟩)

theorem pairPodd3_dist (m : Nat) (hm : m ≥ 3) (i : Fin (m + 1)) :
    let ni : Fin (m + 1) := ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩
    (pairPodd3 m hm i).1 ≠ (pairPodd3 m hm i).2 ∧
    (pairPodd3 m hm i).1 ≠ (pairPodd3 m hm ni).1 ∧
    (pairPodd3 m hm i).1 ≠ (pairPodd3 m hm ni).2 ∧
    (pairPodd3 m hm i).2 ≠ (pairPodd3 m hm ni).1 ∧
    (pairPodd3 m hm i).2 ≠ (pairPodd3 m hm ni).2 ∧
    (pairPodd3 m hm ni).1 ≠ (pairPodd3 m hm ni).2 := by
  intro ni
  have hval : ∀ j : Fin (m + 1),
      ((pairPodd3 m hm j).1.val, (pairPodd3 m hm j).2.val) =
      if j.val = 0 then (0, 1)
      else if j.val = 1 then (3, 4)
      else if j.val = 2 then (0, 2)
      else (2 * j.val - 1, 2 * j.val) := by
    intro j; simp only [pairPodd3]
    by_cases h0 : j.val = 0
    · simp [h0]
    · by_cases h1 : j.val = 1
      · simp [h1]
      · by_cases h2 : j.val = 2
        · simp [h2]
        · simp [h0, h1, h2]
  have hi : i.val < m + 1 := i.isLt
  have hni : ni.val = if i.val + 1 < m + 1 then i.val + 1 else 0 := by
    change (i.val + 1) % (m + 1) = _
    by_cases hlt : i.val + 1 < m + 1
    · rw [Nat.mod_eq_of_lt hlt, ite_eq_left hlt]
    · rw [ite_eq_right hlt, show i.val + 1 = m + 1 by omega, Nat.mod_self]
  have h1 := hval i
  have h2 := hval ni
  have hne_pair : ∀ (x y : Nat × Nat),
      (pairPodd3 m hm i).1.val = x.1 → (pairPodd3 m hm i).2.val = x.2 →
      (pairPodd3 m hm ni).1.val = y.1 → (pairPodd3 m hm ni).2.val = y.2 →
      x.1 ≠ x.2 → x.1 ≠ y.1 → x.1 ≠ y.2 → x.2 ≠ y.1 → x.2 ≠ y.2 → y.1 ≠ y.2 →
      (pairPodd3 m hm i).1.val ≠ (pairPodd3 m hm i).2.val ∧
      (pairPodd3 m hm i).1.val ≠ (pairPodd3 m hm ni).1.val ∧
      (pairPodd3 m hm i).1.val ≠ (pairPodd3 m hm ni).2.val ∧
      (pairPodd3 m hm i).2.val ≠ (pairPodd3 m hm ni).1.val ∧
      (pairPodd3 m hm i).2.val ≠ (pairPodd3 m hm ni).2.val ∧
      (pairPodd3 m hm ni).1.val ≠ (pairPodd3 m hm ni).2.val := by
    intro x y hx1 hx2 hy1 hy2 d1 d2 d3 d4 d5 d6
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hnp : (pairPodd3 m hm i).1.val ≠ (pairPodd3 m hm i).2.val ∧
      (pairPodd3 m hm i).1.val ≠ (pairPodd3 m hm ni).1.val ∧
      (pairPodd3 m hm i).1.val ≠ (pairPodd3 m hm ni).2.val ∧
      (pairPodd3 m hm i).2.val ≠ (pairPodd3 m hm ni).1.val ∧
      (pairPodd3 m hm i).2.val ≠ (pairPodd3 m hm ni).2.val ∧
      (pairPodd3 m hm ni).1.val ≠ (pairPodd3 m hm ni).2.val := by
    by_cases hi0 : i.val = 0
    · have hlt : i.val + 1 < m + 1 := by omega
      have hni1 : ni.val = 1 := by rw [hni, ite_eq_left hlt]; omega
      simp [hi0, hni1] at h1 h2; exact hne_pair (0,1) (3,4) (congrArg Fin.val h1.1) h1.2 h2.1 h2.2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hi1 : i.val = 1
      · have hlt : i.val + 1 < m + 1 := by omega
        have hni2 : ni.val = 2 := by rw [hni, ite_eq_left hlt]; omega
        simp [hi1, hni2] at h1 h2; exact hne_pair (3,4) (0,2) h1.1 h1.2 (congrArg Fin.val h2.1) h2.2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hi2 : i.val = 2
        · have hlt : i.val + 1 < m + 1 := by omega
          have hni3 : ni.val = 3 := by rw [hni, ite_eq_left hlt]; omega
          simp [hi2, hni3] at h1 h2; exact hne_pair (0,2) (5,6) (congrArg Fin.val h1.1) h1.2 h2.1 h2.2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases him : i.val = m
          · have hlt : ¬ i.val + 1 < m + 1 := by omega
            have hni0 : ni.val = 0 := by rw [hni, ite_eq_right hlt]
            simp [hi0, hi1, hi2, hni0] at h1 h2; exact hne_pair (2*i.val-1, 2*i.val) (0,1) h1.1 h1.2 (congrArg Fin.val h2.1) h2.2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          · have hlt : i.val + 1 < m + 1 := by omega
            have hnie : ni.val = i.val + 1 := by rw [hni, ite_eq_left hlt]
            have hn0 : ni.val ≠ 0 := by omega
            have hn1 : ni.val ≠ 1 := by omega
            have hn2 : ni.val ≠ 2 := by omega
            simp [hi0, hi1, hi2] at h1; rw [hnie, ite_eq_right (by omega : ¬ i.val + 1 = 0), ite_eq_right (by omega : ¬ i.val + 1 = 1), ite_eq_right (by omega : ¬ i.val + 1 = 2)] at h2; exact hne_pair (2*i.val-1, 2*i.val) (2*(i.val+1)-1, 2*(i.val+1)) h1.1 h1.2 (Prod.mk.inj h2).1 (Prod.mk.inj h2).2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨fun h => hnp.1 (congrArg Fin.val h),
         fun h => hnp.2.1 (congrArg Fin.val h),
         fun h => hnp.2.2.1 (congrArg Fin.val h),
         fun h => hnp.2.2.2.1 (congrArg Fin.val h),
         fun h => hnp.2.2.2.2.1 (congrArg Fin.val h),
         fun h => hnp.2.2.2.2.2 (congrArg Fin.val h)⟩

def PinchedOdd3 (m : Nat) (hm : m ≥ 3) : List (Subset (2 * m + 1)) :=
  edgesOfArcs (cycleArcs (m + 1) (by omega) (pairPodd3 m hm) (pairPodd3_dist m hm))

def wPodd3 (m : Nat) : Fin (2 * m + 1) → Int :=
  fun v => if v.val = 0 then 2 else 1

theorem totalW_wPodd3 (m : Nat) : totalW (wPodd3 m) = 2 * (m : Int) + 2 := by
  have hgen : ∀ n (hn : n ≤ 2 * m + 1),
      sumFin n (fun j => wPodd3 m ⟨j.val, by omega⟩) = if n = 0 then 0 else (n : Int) + 1 := by
    intro n hn; induction n with
    | zero => rfl
    | succ n ih =>
      have hi := ih (Nat.le_of_succ_le hn)
      change sumFin n (fun j => wPodd3 m ⟨j.val, by omega⟩) + wPodd3 m ⟨n, by omega⟩ = _
      rw [hi]
      by_cases h0 : n = 0
      · subst h0; simp [wPodd3]
      · simp only [wPodd3, ite_eq_right h0, Nat.succ_ne_zero, ite_false]; omega
  have := hgen (2 * m + 1) (Nat.le_refl _)
  simp only [totalW]
  have hne : 2 * m + 1 ≠ 0 := by omega
  rw [ite_eq_right hne] at this
  have : sumFin (2 * m + 1) (wPodd3 m) = sumFin (2 * m + 1) (fun j => wPodd3 m ⟨j.val, j.isLt⟩) := rfl
  rw [this]; omega

theorem weightSum_pairs_Podd3 (m : Nat) (hm : m ≥ 3) (s : Subset (2 * m + 1)) :
    sumFin (m + 1) (fun i =>
      (if s (pairPodd3 m hm i).1 then (1 : Int) else 0) +
      (if s (pairPodd3 m hm i).2 then 1 else 0)) = weightSum (wPodd3 m) s := by
  have hgen : ∀ n (hn : 3 ≤ n) (hle : n ≤ m + 1),
      sumFin n (fun i => (if s (pairPodd3 m hm ⟨i.val, by omega⟩).1 then (1 : Int) else 0) +
                         (if s (pairPodd3 m hm ⟨i.val, by omega⟩).2 then 1 else 0)) =
      sumFin (2 * n - 1) (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) := by
    intro n hn hle; induction n with
    | zero => omega
    | succ n ih =>
      by_cases h3 : n < 3
      · have hn2 : n = 2 := by omega
        subst hn2
        change ((0 : Int) + ((if s ⟨0, _⟩ then 1 else 0) + (if s ⟨1, _⟩ then 1 else 0)) +
                ((if s ⟨3, _⟩ then 1 else 0) + (if s ⟨4, _⟩ then 1 else 0)) +
                ((if s ⟨0, _⟩ then 1 else 0) + (if s ⟨2, _⟩ then 1 else 0))) =
               ((0 : Int) + (if s ⟨0, _⟩ then 2 else 0) + (if s ⟨1, _⟩ then 1 else 0) +
                (if s ⟨2, _⟩ then 1 else 0) + (if s ⟨3, _⟩ then 1 else 0) +
                (if s ⟨4, _⟩ then 1 else 0))
        have hb : ∀ (a b c d e : Bool),
          ((0 : Int) + ((if a then 1 else 0) + (if b then 1 else 0)) +
           ((if d then 1 else 0) + (if e then 1 else 0)) +
           ((if a then 1 else 0) + (if c then 1 else 0))) =
          ((0 : Int) + (if a then 2 else 0) + (if b then 1 else 0) +
           (if c then 1 else 0) + (if d then 1 else 0) + (if e then 1 else 0)) := by decide
        exact hb _ _ _ _ _
      · have hi := ih (by omega) (Nat.le_of_succ_le hle)
        have hstep : sumFin (2 * (n + 1) - 1) (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) =
            sumFin (2 * n - 1) (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) +
            (if s ⟨2 * n - 1, by omega⟩ then 1 else 0) + (if s ⟨2 * n, by omega⟩ then 1 else 0) := by
          have haux : ∀ (a : Nat) (ha : a + 2 ≤ 2 * m + 1) (ha0 : a ≥ 1),
              sumFin (a + 2) (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) =
              sumFin a (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) +
              (if s ⟨a, by omega⟩ then 1 else 0) + (if s ⟨a + 1, by omega⟩ then 1 else 0) := by
            intro a ha ha0
            have hn0 : a ≠ 0 := by omega
            have hn1 : a + 1 ≠ 0 := by omega
            change sumFin a (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) +
                   (if s ⟨a, by omega⟩ then wPodd3 m ⟨a, by omega⟩ else 0) +
                   (if s ⟨a + 1, by omega⟩ then wPodd3 m ⟨a + 1, by omega⟩ else 0) = _
            simp only [wPodd3, ite_eq_right hn0, ite_eq_right hn1]
          have hsub : 2 * (n + 1) - 1 = (2 * n - 1) + 2 := by omega
          have heq1 : (2 * n - 1) + 1 = 2 * n := by omega
          have hcast : ∀ (p q : Nat) (hpq : p = q) (hp : p ≤ 2 * m + 1),
              sumFin p (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) =
              sumFin q (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) := by
            intro p q hpq hp; subst hpq; rfl
          rw [hcast (2 * (n + 1) - 1) ((2 * n - 1) + 2) hsub (by omega), haux (2 * n - 1) (by omega) (by omega)]
          have hfin : (⟨(2 * n - 1) + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * n, by omega⟩ := Fin.ext heq1
          rw [hfin]
        change sumFin n (fun i => (if s (pairPodd3 m hm ⟨i.val, by omega⟩).1 then (1 : Int) else 0) +
                                  (if s (pairPodd3 m hm ⟨i.val, by omega⟩).2 then 1 else 0)) +
               ((if s (pairPodd3 m hm ⟨n, by omega⟩).1 then 1 else 0) +
                (if s (pairPodd3 m hm ⟨n, by omega⟩).2 then 1 else 0)) = _
        rw [hi, hstep]
        have hp : pairPodd3 m hm ⟨n, by omega⟩ = (⟨2 * n - 1, by omega⟩, ⟨2 * n, by omega⟩) := by
          have h0 : ¬ n = 0 := by omega
          have h1 : ¬ n = 1 := by omega
          have h2 : ¬ n = 2 := by omega
          simp only [pairPodd3, h0, h1, h2, dite_false]
        rw [hp]
        rw [Int.add_assoc]
  have hres := hgen (m + 1) (by omega) (Nat.le_refl _)
  have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hlhs : sumFin (m + 1) (fun i => (if s (pairPodd3 m hm i).1 then (1 : Int) else 0) +
                                       (if s (pairPodd3 m hm i).2 then 1 else 0)) =
              sumFin (m + 1) (fun i => (if s (pairPodd3 m hm ⟨i.val, i.isLt⟩).1 then (1 : Int) else 0) +
                                       (if s (pairPodd3 m hm ⟨i.val, i.isLt⟩).2 then 1 else 0)) := rfl
  have hcast_end : ∀ (p q : Nat) (hpq : p = q) (hp : p ≤ 2 * m + 1),
      sumFin p (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) =
      sumFin q (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) := by
    intro p q hpq hp; subst hpq; rfl
  rw [hlhs, hres, hcast_end (2 * (m + 1) - 1) (2 * m + 1) h2m (by omega)]
  rfl

theorem PinchedOdd3_is_ACFC (m : Nat) (hm : m ≥ 3) :
    ACFC (2 * m + 1) (PinchedOdd3 m hm) (wPodd3 m) := by
  let raw := cycleArcs (m + 1) (by omega) (pairPodd3 m hm) (pairPodd3_dist m hm)
  let doubled : List (PairArc (2 * m + 1)) :=
    raw.map (fun a => ⟨a.p0, a.p1, a.q0, a.q1, 2, by omega, a.hp01, a.hp0q0, a.hp0q1, a.hp1q0, a.hp1q1, a.hq01⟩)
  have hedges : edgesOfArcs doubled = PinchedOdd3 m hm := by
    simp [edgesOfArcs, doubled, PinchedOdd3, raw, List.flatMap_map]
  rw [← hedges]
  apply balanced_pair_digraph_acfc doubled (wPodd3 m)
    ⟨fun v => by simp only [wPodd3]; split <;> omega, by rw [totalW_wPodd3]; omega⟩ 1 (by omega)
  intro s
  have hdbl : doubled.foldr (fun a acc => a.wt * pairArcCost a.p0 a.p1 a.q0 a.q1 s + acc) 0 =
      2 * raw.foldr (fun a acc => a.wt * pairArcCost a.p0 a.p1 a.q0 a.q1 s + acc) 0 := by
    simp only [doubled, raw, cycleArcs, List.foldr_map, Int.one_mul]
    clear hedges doubled raw
    induction (List.finRange (m + 1)) with
    | nil => simp
    | cons x xs ih => simp only [List.foldr_cons, ih]; omega
  rw [hdbl, sum_cycleArcs (by omega) (pairPodd3 m hm) (pairPodd3_dist m hm) s,
      foldr_finRange_eq_sumFin, sumFin_sub_const, weightSum_pairs_Podd3 m hm s,
      valW, totalW_wPodd3]
  omega

-- ============================================================================
-- Section 5: Theorem 2 — Generalized Common-Vertex Obstruction (all k ≥ 4)
-- ============================================================================

def cardS {k : Nat} (s : Subset k) : Int := weightSum (fun _ => 1) s

theorem sumFin_indicator_compl_eq (k : Nat) (f : Fin k → Int) (p : Fin k) :
    sumFin k (fun i => if i = p then 0 else f i) = sumFin k f - f p := by
  have h1 : sumFin k (fun i => if i = p then 0 else f i) + sumFin k (fun i => if i = p then f i else 0) =
      sumFin k f := by
    rw [← sumFin_add]; apply sumFin_congr; intro i
    by_cases hi : i = p <;> simp [hi]
  rw [sumFin_single p f] at h1; omega

theorem weightSum_ge_of_subset {k : Nat} {w : Fin k → Int} (hw : ∀ i, 0 ≤ w i)
    {s t : Subset k} (hsub : ∀ i, s i = true → t i = true) :
    weightSum w s ≤ weightSum w t := by
  simp only [weightSum]
  apply sumFin_le; intro i
  cases hs : s i
  · simp only [Bool.false_eq_true, ite_false]
    cases t i
    · exact Int.le_refl 0
    · exact hw i
  · rw [hsub i hs]; exact Int.le_refl _

theorem sumAll_any_eq {k : Nat} (xs : List (Subset k)) (hnd : xs.Nodup) (f : Subset k → Int) :
    sumAll k (fun s => if xs.any (eqS k s) then f s else 0) =
      xs.foldr (fun t acc => f t + acc) 0 := by
  induction xs with
  | nil => simp [sumAll_zero]
  | cons x xs ih =>
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hsplit : (fun s => if (x :: xs).any (eqS k s) then f s else 0) =
        (fun s => (if eqS k s x then f x else 0) + (if xs.any (eqS k s) then f s else 0)) := by
      funext s; simp only [List.any_cons]
      by_cases he : eqS k s x = true
      · have hsx : s = x := (eqS_iff s x).mp he
        subst hsx
        have hfalse : xs.any (eqS k s) = false := by
          cases ha : xs.any (eqS k s)
          · rfl
          · obtain ⟨y, hy, hsy⟩ := List.any_eq_true.mp ha
            exact absurd ((eqS_iff s y).mp hsy ▸ hy) hnot
        simp [he, hfalse]
      · have hf : eqS k s x = false := by cases h : eqS k s x <;> simp_all
        simp [hf]
    rw [hsplit, sumAll_add, sumAll_single, ih hnd', List.foldr_cons]

theorem familyVal_not {k : Nat} (w : Fin k → Int) (O : Subset k → Bool) :
    familyVal w (fun s => !(O s)) = -familyVal w O := by
  have h1 : familyVal w (fun s => !(O s)) + familyVal w O = sumAll k (valW w) := by
    simp only [familyVal]; rw [← sumAll_add]; apply sumAll_congr; intro s
    by_cases h : O s = true <;> simp [h]
  rw [sumAll_valW_eq_zero] at h1; omega

def compl0 (k : Nat) : Subset k := fun i => !(i.val == 0)
def pair0 (k : Nat) (j : Fin k) : Subset k := fun i => (i.val == 0) || (i == j)
def compl0j (k : Nat) (j : Fin k) : Subset k := fun i => !(i.val == 0) && !(i == j)

theorem common_vertex_not_ACFC (k : Nat) (hk : k ≥ 4) (B : List (Subset k))
    (hcommon : ∀ b ∈ B, b ⟨0, by omega⟩ = true ∧ cardS b ≥ 3)
    (w : Fin k → Int) (hw : ValidWeight w) : ¬ ACFC k B w := by
  intro hac
  let v0 : Fin k := ⟨0, by omega⟩
  let nz : List (Fin k) := (List.finRange k).filter (fun i => !(i.val == 0))
  let O1 : List (Subset k) := compl0 k :: nz.map (pair0 k)
  let O2 : List (Subset k) := compl0 k :: nz.map (compl0j k)
  have hnz_mem : ∀ i : Fin k, i ∈ nz ↔ i ≠ v0 := by
    intro i; simp [nz, v0, Fin.ext_iff]
  have hnz_nd : nz.Nodup := (List.nodup_finRange k).filter _
  have hpair_inj : ∀ i j : Fin k, i ≠ v0 → j ≠ v0 → pair0 k i = pair0 k j → i = j := by
    intro i j hi hj heq
    have h := congrFun heq i
    have hi0 : (i.val == 0) = false := by
      cases hb : (i.val == 0)
      · rfl
      · exact absurd (Fin.ext (beq_iff_eq.mp hb)) hi
    simp only [pair0, hi0, Bool.false_or, beq_self_eq_true] at h
    exact beq_iff_eq.mp h.symm
  have hcompl_inj : ∀ i j : Fin k, i ≠ v0 → j ≠ v0 → compl0j k i = compl0j k j → i = j := by
    intro i j hi hj heq
    have h := congrFun heq i
    have hi0 : (i.val == 0) = false := by cases hb : (i.val == 0) with | false => rfl | true => exact absurd (Fin.ext (beq_iff_eq.mp hb)) hi
    simp only [compl0j, hi0, Bool.not_false, Bool.true_and, beq_self_eq_true, Bool.not_true] at h
    cases hb : (i == j)
    · simp [hb] at h
    · exact beq_iff_eq.mp hb
  have hO1_nd : O1.Nodup := by
    apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨j, _, hj⟩ := List.mem_map.mp hmem
      have := congrFun hj v0; simp [compl0, pair0, v0] at this
    · have : ∀ (xs : List (Fin k)), xs.Nodup → (∀ i ∈ xs, i ≠ v0) → (xs.map (pair0 k)).Nodup := by
        intro xs hxd hxn; induction xs with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
          have ⟨hxnot, hxd'⟩ := List.nodup_cons.mp hxd
          apply List.nodup_cons.mpr; refine ⟨?_, ih hxd' (fun i hi => hxn i (List.mem_cons_of_mem _ hi))⟩
          intro hm; obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hm
          exact hxnot (hpair_inj x y (hxn x (List.mem_cons_self ..)) (hxn y (List.mem_cons_of_mem _ hy)) hxy.symm ▸ hy)
      exact this nz hnz_nd (fun i hi => (hnz_mem i).mp hi)
  have hO2_nd : O2.Nodup := by
    apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨j, hj, hje⟩ := List.mem_map.mp hmem
      have := congrFun hje j
      have hj0 : (j.val == 0) = false := by
        cases hb : (j.val == 0) with | false => rfl | true => exact absurd (Fin.ext (beq_iff_eq.mp hb)) ((hnz_mem j).mp hj)
      simp [compl0, compl0j, hj0] at this
    · have : ∀ (xs : List (Fin k)), xs.Nodup → (∀ i ∈ xs, i ≠ v0) → (xs.map (compl0j k)).Nodup := by
        intro xs hxd hxn; induction xs with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
          have ⟨hxnot, hxd'⟩ := List.nodup_cons.mp hxd
          apply List.nodup_cons.mpr; refine ⟨?_, ih hxd' (fun i hi => hxn i (List.mem_cons_of_mem _ hi))⟩
          intro hm; obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hm
          exact hxnot (hcompl_inj x y (hxn x (List.mem_cons_self ..)) (hxn y (List.mem_cons_of_mem _ hy)) hxy.symm ▸ hy)
      exact this nz hnz_nd (fun i hi => (hnz_mem i).mp hi)
  have hcard_pair0 : ∀ j : Fin k, j ≠ v0 → cardS (pair0 k j) = 2 := by
    intro j hj
    have h1 : cardS (pair0 k j) =
        sumFin k (fun i => (if i = v0 then (1 : Int) else 0) + (if i = j then 1 else 0)) := by
      simp only [cardS, weightSum]; apply sumFin_congr; intro i
      simp only [pair0]
      by_cases e0 : i = v0
      · subst e0; simp [v0, hj.symm]
      · have hne0 : (i.val == 0) = false := by
          cases hb : (i.val == 0) with | false => rfl | true => exact absurd (Fin.ext (beq_iff_eq.mp hb)) e0
        by_cases ej : i = j
        · subst ej; simp [e0, hne0]
        · simp [e0, hne0, ej]
    rw [h1, sumFin_add, sumFin_single, sumFin_single]; rfl
  have hw_compl0 : weightSum w (compl0 k) = totalW w - w v0 := by
    have h1 : weightSum w (compl0 k) = sumFin k (fun i => if i = v0 then 0 else w i) := by
      simp only [weightSum]; apply sumFin_congr; intro i
      simp only [compl0]
      by_cases e0 : i = v0
      · subst e0; simp [v0]
      · have hne0 : (i.val == 0) = false := by
          cases hb : (i.val == 0) with | false => rfl | true => exact absurd (Fin.ext (beq_iff_eq.mp hb)) e0
        simp [e0, hne0]
    rw [h1, sumFin_indicator_compl_eq]; rfl
  have hw_pair0 : ∀ j : Fin k, j ≠ v0 → weightSum w (pair0 k j) = w v0 + w j := by
    intro j hj
    have h1 : weightSum w (pair0 k j) =
        sumFin k (fun i => (if i = v0 then w i else 0) + (if i = j then w i else 0)) := by
      simp only [weightSum]; apply sumFin_congr; intro i
      simp only [pair0]
      by_cases e0 : i = v0
      · subst e0; simp [v0, hj.symm]
      · have hne0 : (i.val == 0) = false := by
          cases hb : (i.val == 0) with | false => rfl | true => exact absurd (Fin.ext (beq_iff_eq.mp hb)) e0
        by_cases ej : i = j
        · subst ej; simp [e0, hne0]
        · simp [e0, hne0, ej]
    rw [h1, sumFin_add, sumFin_single, sumFin_single]
  have hw_compl0j : ∀ j : Fin k, j ≠ v0 → weightSum w (compl0j k j) = totalW w - w v0 - w j := by
    intro j hj
    have h1 : weightSum w (compl0j k j) + weightSum w (pair0 k j) = totalW w := by
      simp only [weightSum, totalW]; rw [← sumFin_add]; apply sumFin_congr; intro i
      simp only [compl0j, pair0]
      have hb : ∀ (a b : Bool), (if (!a && !b) then w i else 0) + (if (a || b) then w i else 0) = w i := by
        intro a b; cases a <;> cases b <;> simp
      exact hb _ _
    rw [hw_pair0 j hj] at h1; omega
  have hsum_nz : ∀ (g : Fin k → Int),
      nz.foldr (fun j acc => g j + acc) 0 = sumFin k g - g v0 := by
    intro g
    have h1 : nz.foldr (fun j acc => g j + acc) 0 =
        (List.finRange k).foldr (fun j acc => (if j = v0 then 0 else g j) + acc) 0 := by
      simp only [nz]
      have haux : ∀ (xs : List (Fin k)),
          (xs.filter (fun i => !(i.val == 0))).foldr (fun j acc => g j + acc) 0 =
          xs.foldr (fun j acc => (if j = v0 then 0 else g j) + acc) 0 := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filter_cons, List.foldr_cons]
          by_cases hx : x = v0
          · subst hx; simp [v0, ih]
          · have hne0 : (x.val == 0) = false := by
              cases hb : (x.val == 0) with | false => rfl | true => exact absurd (Fin.ext (beq_iff_eq.mp hb)) hx
            simp [hx, hne0, ih]
      exact haux (List.finRange k)
    rw [h1, foldr_finRange_eq_sumFin, sumFin_indicator_compl_eq]
  have hfold_lin : ∀ (xs : List (Fin k)) (a b : Int) (f : Fin k → Int),
      xs.foldr (fun j acc => (a * f j + b) + acc) 0 =
        a * xs.foldr (fun j acc => f j + acc) 0 + (xs.length : Int) * b := by
    intro xs a b f; induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, List.length_cons, ih, Int.natCast_succ, Int.mul_add, Int.add_mul,
        Int.one_mul]; omega
  have hnz_len : (nz.length : Int) = (k : Int) - 1 := by
    have h1 : nz.foldr (fun _ acc => (1 : Int) + acc) 0 = (nz.length : Int) := by
      clear hnz_nd hO1_nd hO2_nd
      induction nz with
      | nil => rfl
      | cons x xs ih => simp only [List.foldr_cons, List.length_cons, ih, Int.natCast_succ]; omega
    rw [← h1, hsum_nz]
    change totalW (fun _ : Fin k => (1 : Int)) - 1 = (k : Int) - 1
    rw [totalW_const_one]
  -- A1 = 2^[k] \ O1 is B-action-closed
  have hcl1 : IsActionClosed B (fun s => !(O1.any (eqS k s))) := by
    intro s b hb _
    have ⟨hb0, hb3⟩ := hcommon b hb
    have hno : ∀ t ∈ O1, unionS s b ≠ t := by
      intro t ht heq
      simp only [O1, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨j, hj, rfl⟩
      · have := congrFun heq v0; simp [unionS, hb0, compl0, v0] at this
      · have hle : cardS b ≤ cardS (unionS s b) :=
          weightSum_ge_of_subset (fun _ => Int.le_of_lt Int.zero_lt_one)
            (fun i hi => by simp [unionS, hi])
        rw [heq, hcard_pair0 j ((hnz_mem j).mp hj)] at hle; omega
    have hf : O1.any (eqS k (unionS s b)) = false := by
      cases ha : O1.any (eqS k (unionS s b))
      · rfl
      · obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp ha
        exact absurd ((eqS_iff _ _).mp hte) (hno t ht)
    simp [hf]
  -- A2 = 2^[k] \ O2 is B-action-closed
  have hcl2 : IsActionClosed B (fun s => !(O2.any (eqS k s))) := by
    intro s b hb _
    have ⟨hb0, _⟩ := hcommon b hb
    have hno : ∀ t ∈ O2, unionS s b ≠ t := by
      intro t ht heq
      simp only [O2, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨j, _, rfl⟩
      · have := congrFun heq v0; simp [unionS, hb0, compl0, v0] at this
      · have := congrFun heq v0; simp [unionS, hb0, compl0j, v0] at this
    have hf : O2.any (eqS k (unionS s b)) = false := by
      cases ha : O2.any (eqS k (unionS s b))
      · rfl
      · obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp ha
        exact absurd ((eqS_iff _ _).mp hte) (hno t ht)
    simp [hf]
  have hv1 := hac.2 _ hcl1
  have hv2 := hac.2 _ hcl2
  rw [familyVal_not] at hv1 hv2
  have hval1 : familyVal w (fun s => O1.any (eqS k s)) =
      2 * ((k : Int) - 3) * w v0 - ((k : Int) - 4) * totalW w := by
    simp only [familyVal]
    rw [sumAll_any_eq O1 hO1_nd (valW w)]
    simp only [O1, List.foldr_cons, List.foldr_map]
    have hmap : nz.foldr (fun j acc => valW w (pair0 k j) + acc) 0 =
        nz.foldr (fun j acc => (2 * w j + (2 * w v0 - totalW w)) + acc) 0 := by
      have haux : ∀ (xs : List (Fin k)), (∀ j ∈ xs, j ≠ v0) →
          xs.foldr (fun j acc => valW w (pair0 k j) + acc) 0 =
          xs.foldr (fun j acc => (2 * w j + (2 * w v0 - totalW w)) + acc) 0 := by
        intro xs hxs; induction xs with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.foldr_cons]
          rw [valW, hw_pair0 x (hxs x (List.mem_cons_self ..)),
              ih (fun j hj => hxs j (List.mem_cons_of_mem _ hj)), Int.mul_add]; omega
      exact haux nz (fun j hj => (hnz_mem j).mp hj)
    rw [hmap, hfold_lin, hsum_nz, hnz_len, valW, hw_compl0]
    change 2 * (totalW w - w v0) - totalW w + (2 * (totalW w - w v0) + ((k : Int) - 1) * (2 * w v0 - totalW w)) = _
    have hex1 : ((k : Int) - 1) * (2 * w v0 - totalW w) = 2 * ((k : Int) - 1) * w v0 - ((k : Int) - 1) * totalW w := by
      rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm ((k : Int) - 1) 2, Int.mul_assoc]
    have hex2 : 2 * ((k : Int) - 3) * w v0 = 2 * ((k : Int) - 1) * w v0 - 4 * w v0 := by
      have : 2 * ((k : Int) - 3) = 2 * ((k : Int) - 1) - 4 := by omega
      rw [this, Int.sub_mul]
    have hex3 : ((k : Int) - 4) * totalW w = ((k : Int) - 1) * totalW w - 3 * totalW w := by
      have : (k : Int) - 4 = ((k : Int) - 1) - 3 := by omega
      rw [this, Int.sub_mul]
    rw [hex1, hex2, hex3]; omega
  have hval2 : familyVal w (fun s => O2.any (eqS k s)) =
      ((k : Int) - 2) * totalW w - 2 * ((k : Int) - 1) * w v0 := by
    simp only [familyVal]
    rw [sumAll_any_eq O2 hO2_nd (valW w)]
    simp only [O2, List.foldr_cons, List.foldr_map]
    have hmap : nz.foldr (fun j acc => valW w (compl0j k j) + acc) 0 =
        nz.foldr (fun j acc => ((-2) * w j + (totalW w - 2 * w v0)) + acc) 0 := by
      have haux : ∀ (xs : List (Fin k)), (∀ j ∈ xs, j ≠ v0) →
          xs.foldr (fun j acc => valW w (compl0j k j) + acc) 0 =
          xs.foldr (fun j acc => ((-2) * w j + (totalW w - 2 * w v0)) + acc) 0 := by
        intro xs hxs; induction xs with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.foldr_cons]
          rw [valW, hw_compl0j x (hxs x (List.mem_cons_self ..)),
              ih (fun j hj => hxs j (List.mem_cons_of_mem _ hj)), Int.neg_mul, Int.mul_sub, Int.mul_sub]; omega
      exact haux nz (fun j hj => (hnz_mem j).mp hj)
    rw [hmap, hfold_lin, hsum_nz, hnz_len, valW, hw_compl0]
    change 2 * (totalW w - w v0) - totalW w + ((-2) * (totalW w - w v0) + ((k : Int) - 1) * (totalW w - 2 * w v0)) = _
    have hex1 : ((k : Int) - 1) * (totalW w - 2 * w v0) = ((k : Int) - 1) * totalW w - 2 * ((k : Int) - 1) * w v0 := by
      rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm ((k : Int) - 1) 2, Int.mul_assoc]
    have hex2 : ((k : Int) - 2) * totalW w = ((k : Int) - 1) * totalW w - totalW w := by
      have : (k : Int) - 2 = ((k : Int) - 1) - 1 := by omega
      rw [this, Int.sub_mul, Int.one_mul]
    rw [hex1, hex2]; omega
  rw [hval1] at hv1
  rw [hval2] at hv2
  have hc1 : 0 ≤ ((k : Int) - 1) * (-(2 * ((k : Int) - 3) * w v0 - ((k : Int) - 4) * totalW w)) :=
    Int.mul_nonneg (by omega) hv1
  have hc2 : 0 ≤ ((k : Int) - 3) * (-(((k : Int) - 2) * totalW w - 2 * ((k : Int) - 1) * w v0)) :=
    Int.mul_nonneg (by omega) hv2
  have hsum : ((k : Int) - 1) * (-(2 * ((k : Int) - 3) * w v0 - ((k : Int) - 4) * totalW w)) +
              ((k : Int) - 3) * (-(((k : Int) - 2) * totalW w - 2 * ((k : Int) - 1) * w v0)) =
              -2 * totalW w := by
    let K : Int := k
    let W : Int := totalW w
    let w0 : Int := w v0
    have h1 : (K - 1) * (-(2 * (K - 3) * w0 - (K - 4) * W)) =
        (K - 1) * (K - 4) * W - 2 * ((K - 1) * (K - 3)) * w0 := by
      rw [Int.neg_sub, Int.mul_sub]
      congr 1
      · rw [Int.mul_assoc]
      · rw [← Int.mul_assoc (K - 1) (2 * (K - 3)) w0, show (K - 1) * (2 * (K - 3)) = 2 * ((K - 1) * (K - 3)) by rw [← Int.mul_assoc, Int.mul_comm (K - 1) 2, Int.mul_assoc]]
    have h2 : (K - 3) * (-((K - 2) * W - 2 * (K - 1) * w0)) =
        2 * ((K - 1) * (K - 3)) * w0 - (K - 3) * (K - 2) * W := by
      rw [Int.neg_sub, Int.mul_sub]
      congr 1
      · rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (K - 3) 2,
            Int.mul_assoc 2, Int.mul_comm (K - 3) (K - 1), ← Int.mul_assoc]
      · rw [Int.mul_assoc]
    have hpoly : (K - 1) * (K - 4) - (K - 3) * (K - 2) = -2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      simp only [Int.one_mul]; omega
    have hmul : ((K - 1) * (K - 4) - (K - 3) * (K - 2)) * W = -2 * W :=
      congrArg (· * W) hpoly
    rw [Int.sub_mul] at hmul
    show (K - 1) * (-(2 * (K - 3) * w0 - (K - 4) * W)) +
         (K - 3) * (-((K - 2) * W - 2 * (K - 1) * w0)) = -2 * W
    rw [h1, h2]; omega
  have := hw.2; omega

-- ============================================================================
-- Section 6: Theorem 3 — Weight Uniqueness & Edge-Minimality of C_m^(3)
-- ============================================================================

def removeEdge {k : Nat} (B : List (Subset k)) (e : Subset k) : List (Subset k) :=
  B.filter (fun b => !(eqS k b e))

theorem isIndep_removeEdge_of_isIndep {k : Nat} {B : List (Subset k)} {e T : Subset k}
    (hT : IsIndep B T) : IsIndep (removeEdge B e) T :=
  fun b hb => hT b (List.mem_filter.mp hb).1

theorem sumFin_pairs_2m (m : Nat) (f : Fin (2 * m) → Int) :
    sumFin (2 * m) f =
      sumFin m (fun i => f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) := by
  have hgen : ∀ n (hn : n ≤ m),
      sumFin (2 * n) (fun j => f ⟨j.val, by omega⟩) =
      sumFin n (fun i => f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) := by
    intro n hn; induction n with
    | zero => rfl
    | succ n ih =>
      have hi := ih (Nat.le_of_succ_le hn)
      change sumFin (2 * n) (fun j => f ⟨j.val, by omega⟩) + f ⟨2 * n, by omega⟩ + f ⟨2 * n + 1, by omega⟩ =
             sumFin n (fun i => f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) +
             (f ⟨2 * n, by omega⟩ + f ⟨2 * n + 1, by omega⟩)
      rw [hi]; omega
  exact hgen m (Nat.le_refl m)

theorem cyclic_le_eq {m : Nat} (hm : 0 < m) (u : Fin m → Int)
    (hle : ∀ i : Fin m, u i ≤ u ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) :
    ∀ i j : Fin m, u i = u j := by
  have hstep : ∀ d (i : Fin m), u i ≤ u ⟨(i.val + d) % m, Nat.mod_lt _ hm⟩ := by
    intro d; induction d with
    | zero =>
      intro i
      have hfin : (⟨(i.val + 0) % m, Nat.mod_lt _ hm⟩ : Fin m) = i :=
        Fin.ext (show (i.val + 0) % m = i.val by rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt])
      rw [hfin]; exact Int.le_refl _
    | succ d ih =>
      intro i
      have h1 := ih i
      have h2 := hle ⟨(i.val + d) % m, Nat.mod_lt _ hm⟩
      have heq : ((i.val + d) % m + 1) % m = (i.val + (d + 1)) % m := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      have hfin : (⟨((i.val + d) % m + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(i.val + (d + 1)) % m, Nat.mod_lt _ hm⟩ :=
        Fin.ext heq
      have h2' : u ⟨(i.val + d) % m, Nat.mod_lt _ hm⟩ ≤ u ⟨(i.val + (d + 1)) % m, Nat.mod_lt _ hm⟩ := by
        rwa [hfin] at h2
      exact Int.le_trans h1 h2'
  have hle_all : ∀ i j : Fin m, u i ≤ u j := by
    intro i j
    let d := (j.val + m - i.val) % m
    have := hstep d i
    have heq : (i.val + d) % m = j.val := by
      simp only [d, Nat.add_mod_mod]
      have hi := i.isLt; have hj := j.isLt
      have hadd : i.val + (j.val + m - i.val) = j.val + m := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hfin : (⟨(i.val + d) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := Fin.ext heq
    rwa [hfin] at this
  intro i j; exact Int.le_antisymm (hle_all i j) (hle_all j i)

theorem Cm3_mem_iff {m : Nat} (hm : m ≥ 2) (b : Subset (2 * m)) :
    b ∈ Cm3 m hm ↔ ∃ i : Fin m,
      let ni : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      b = tripleS (pairCm3 m i).1 (pairCm3 m i).2 (pairCm3 m ni).1 ∨
      b = tripleS (pairCm3 m i).1 (pairCm3 m i).2 (pairCm3 m ni).2 := by
  simp only [Cm3, edgesOfArcs, cycleArcs, List.mem_flatMap, List.mem_map, List.mem_finRange,
    true_and, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, h⟩; exact ⟨i, h⟩
  · rintro ⟨i, h⟩; exact ⟨_, ⟨i, rfl⟩, h⟩

theorem Cm3_weight_unique_of_indep (m : Nat) (hm : m ≥ 2) (w : Fin (2 * m) → Int)
    (hind : ∀ T, IsIndep (Cm3 m hm) T → 2 * weightSum w T ≤ totalW w) :
    ∀ v : Fin (2 * m), 2 * (m : Int) * w v = totalW w := by
  let tr (sel : Fin m → Bool) : Subset (2 * m) :=
    fun v => if v.val % 2 = 0 then sel ⟨v.val / 2, by omega⟩ else !(sel ⟨v.val / 2, by omega⟩)
  have htr_ind : ∀ sel, IsIndep (Cm3 m hm) (tr sel) := by
    intro sel b hb
    obtain ⟨i, h | h⟩ := (Cm3_mem_iff hm b).mp hb <;>
    · subst h
      cases hs : sel i
      · exact ⟨(pairCm3 m i).1, by simp [tripleS, pairCm3], by simp [tr, pairCm3, hs]⟩
      · exact ⟨(pairCm3 m i).2, by simp [tripleS, pairCm3], by
          have hd : (2 * i.val + 1) / 2 = i.val := by omega
          have hm2 : (2 * i.val + 1) % 2 ≠ 0 := by omega
          simp [tr, pairCm3, hd, hs]⟩
  have htr_eq : ∀ sel, 2 * weightSum w (tr sel) = totalW w := by
    intro sel
    have h1 := hind (tr sel) (htr_ind sel)
    have hcompl : complS (tr sel) = tr (fun i => !(sel i)) := by
      funext v; simp only [complS, tr]
      by_cases hpar : v.val % 2 = 0 <;> simp [hpar]
    have h2 := hind (tr (fun i => !(sel i))) (htr_ind (fun i => !(sel i)))
    rw [← hcompl] at h2
    have hwc := weightSum_compl w (tr sel)
    omega
  have hpair_eq : ∀ j : Fin m, w (pairCm3 m j).1 = w (pairCm3 m j).2 := by
    intro j
    let s1 : Fin m → Bool := fun i => decide (i = j)
    let s2 : Fin m → Bool := fun _ => false
    have e1 := htr_eq s1; have e2 := htr_eq s2
    have hdiff : weightSum w (tr s1) - weightSum w (tr s2) =
        w (pairCm3 m j).1 - w (pairCm3 m j).2 := by
      simp only [weightSum]
      rw [← sumFin_sub, sumFin_pairs_2m]
      have hterm : (fun i : Fin m =>
          ((if tr s1 ⟨2 * i.val, by omega⟩ then w ⟨2 * i.val, by omega⟩ else 0) -
           (if tr s2 ⟨2 * i.val, by omega⟩ then w ⟨2 * i.val, by omega⟩ else 0)) +
          ((if tr s1 ⟨2 * i.val + 1, by omega⟩ then w ⟨2 * i.val + 1, by omega⟩ else 0) -
           (if tr s2 ⟨2 * i.val + 1, by omega⟩ then w ⟨2 * i.val + 1, by omega⟩ else 0))) =
          (fun i : Fin m => if i = j then w (pairCm3 m i).1 - w (pairCm3 m i).2 else 0) := by
        funext i
        have h0 : tr s1 ⟨2 * i.val, by omega⟩ = decide (i = j) := by simp [tr, s1]
        have h1 : tr s2 ⟨2 * i.val, by omega⟩ = false := by simp [tr, s2]
        have h2 : tr s1 ⟨2 * i.val + 1, by omega⟩ = !decide (i = j) := by
          have hd : (2 * i.val + 1) / 2 = i.val := by omega
          simp [tr, s1, hd]
        have h3 : tr s2 ⟨2 * i.val + 1, by omega⟩ = true := by simp [tr, s2]
        rw [h0, h1, h2, h3]
        by_cases hij : i = j <;> simp [hij, pairCm3] <;> omega
      rw [hterm, sumFin_single]
    omega
  let u : Fin m → Int := fun i => w (pairCm3 m i).1
  have hsum_u : 2 * sumFin m u = totalW w := by
    simp only [totalW, sumFin_pairs_2m]
    rw [← sumFin_mul]; apply sumFin_congr; intro i
    have := hpair_eq i; simp only [pairCm3] at this; simp only [u, pairCm3]; omega
  have hu_le : ∀ j : Fin m, u j ≤ u ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro j
    let nj : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hnj_ne : nj ≠ j := fun h => by
      have hv := congrArg Fin.val h; simp only [nj] at hv
      by_cases hlt : j.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show j.val + 1 = m by omega, Nat.mod_self] at hv; omega
    let Tj : Subset (2 * m) := fun v =>
      let idx : Fin m := ⟨v.val / 2, by omega⟩
      decide (idx = j) || (decide (idx ≠ nj) && decide (v.val % 2 = 0))
    have hTj_ind : IsIndep (Cm3 m hm) Tj := by
      intro b hb
      obtain ⟨i, h | h⟩ := (Cm3_mem_iff hm b).mp hb
      · subst h
        by_cases hij : i = j
        · subst hij
          refine ⟨(pairCm3 m nj).1, by simp [tripleS, nj], ?_⟩
          simp [Tj, pairCm3, hnj_ne]
        · refine ⟨(pairCm3 m i).2, by simp [tripleS], ?_⟩
          have hd : (2 * i.val + 1) / 2 = i.val := by omega
          simp [Tj, pairCm3, hd, hij]
      · subst h
        by_cases hij : i = j
        · subst hij
          refine ⟨(pairCm3 m nj).2, by simp [tripleS, nj], ?_⟩
          have hd : (2 * nj.val + 1) / 2 = nj.val := by omega
          simp [Tj, pairCm3, hd, hnj_ne]
        · refine ⟨(pairCm3 m i).2, by simp [tripleS], ?_⟩
          have hd : (2 * i.val + 1) / 2 = i.val := by omega
          simp [Tj, pairCm3, hd, hij]
    have hTj_val : weightSum w Tj = sumFin m u + u j - u nj := by
      have h1 : weightSum w Tj =
          sumFin m (fun i => u i + (if i = j then u i else 0) - (if i = nj then u i else 0)) := by
        simp only [weightSum, sumFin_pairs_2m]; apply sumFin_congr; intro i
        have hp := hpair_eq i; simp only [pairCm3] at hp
        have hd1 : (2 * i.val + 1) / 2 = i.val := by omega
        have h2e : (2 * i.val) % 2 = 0 := by omega
        have h2o : (2 * i.val + 1) % 2 = 1 := by omega
        by_cases hij : i = j
        · subst hij
          have hne' : i ≠ nj := hnj_ne.symm
          simp [Tj, hd1, h2e, h2o, hne', u, pairCm3, hp]
        · by_cases hinj : i = nj
          · subst hinj
            simp [Tj, hd1, h2e, h2o, hij, u, pairCm3, hp]
          · simp [Tj, hd1, h2e, h2o, hij, hinj, u, pairCm3, hp]
      rw [h1, sumFin_sub, sumFin_add, sumFin_single, sumFin_single]
    have hle := hind Tj hTj_ind
    show u j ≤ u nj
    omega
  have hu_eq := cyclic_le_eq (by omega) u hu_le
  have hmu : (m : Int) * u ⟨0, by omega⟩ = sumFin m u := by
    have hconst : ∀ n (hn : n ≤ m), sumFin n (fun i => u ⟨i.val, by omega⟩) = (n : Int) * u ⟨0, by omega⟩ := by
      intro n hn; induction n with
      | zero => simp [sumFin]
      | succ n ih =>
        have hi := ih (Nat.le_of_succ_le hn)
        change sumFin n (fun i => u ⟨i.val, by omega⟩) + u ⟨n, by omega⟩ = _
        rw [hi, hu_eq ⟨n, by omega⟩ ⟨0, by omega⟩, Int.natCast_succ, Int.add_mul, Int.one_mul]
    exact (hconst m (Nat.le_refl m)).symm
  intro v
  let iv : Fin m := ⟨v.val / 2, by omega⟩
  have hvw : w v = u iv := by
    by_cases hpar : v.val % 2 = 0
    · have hv : v = (pairCm3 m iv).1 := Fin.ext (by simp [pairCm3, iv]; omega)
      rw [hv]
    · have hv : v = (pairCm3 m iv).2 := Fin.ext (by simp [pairCm3, iv]; omega)
      rw [hv, ← hpair_eq iv]
  rw [hvw, hu_eq iv ⟨0, by omega⟩]
  rw [Int.mul_assoc, hmu, hsum_u]

theorem Cm3_weight_unique (m : Nat) (hm : m ≥ 2) (w : Fin (2 * m) → Int)
    (h : ACFC (2 * m) (Cm3 m hm) w) :
    ∀ v : Fin (2 * m), 2 * (m : Int) * w v = totalW w :=
  Cm3_weight_unique_of_indep m hm w (fun _ hT => indep_set_bound h hT)

theorem Cm3_edge_minimal (m : Nat) (hm : m ≥ 2) (e : Subset (2 * m)) (he : e ∈ Cm3 m hm)
    (w : Fin (2 * m) → Int) : ¬ ACFC (2 * m) (removeEdge (Cm3 m hm) e) w := by
  intro hac
  have huniq := Cm3_weight_unique_of_indep m hm w
    (fun _ hT => indep_set_bound hac (isIndep_removeEdge_of_isIndep hT))
  obtain ⟨i, hside⟩ := (Cm3_mem_iff hm e).mp he
  let ni : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hni_ne : ni ≠ i := fun h => by
    have hv := congrArg Fin.val h; simp only [ni] at hv
    by_cases hlt : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [show i.val + 1 = m by omega, Nat.mod_self] at hv; omega
  have hside' : e = tripleS (pairCm3 m i).1 (pairCm3 m i).2 (pairCm3 m ni).1 ∨
                e = tripleS (pairCm3 m i).1 (pairCm3 m i).2 (pairCm3 m ni).2 := hside
  let x : Fin (2 * m) := if eqS (2 * m) e (tripleS (pairCm3 m i).1 (pairCm3 m i).2 (pairCm3 m ni).1)
    then (pairCm3 m ni).1 else (pairCm3 m ni).2
  have hx_mem : x = (pairCm3 m ni).1 ∨ x = (pairCm3 m ni).2 := by
    simp only [x]
    cases eqS (2 * m) e (tripleS (pairCm3 m i).1 (pairCm3 m i).2 (pairCm3 m ni).1)
    · exact Or.inr rfl
    · exact Or.inl rfl
  have he_eq : e = tripleS (pairCm3 m i).1 (pairCm3 m i).2 x := by
    rcases hside' with h | h
    · have ht : eqS (2 * m) e (tripleS (pairCm3 m i).1 (pairCm3 m i).2 (pairCm3 m ni).1) = true :=
        (eqS_iff _ _).mpr h
      have hx1 : x = (pairCm3 m ni).1 := by simp only [x, ht, ite_true]
      rw [hx1]; exact h
    · have hne : tripleS (pairCm3 m i).1 (pairCm3 m i).2 (pairCm3 m ni).2 ≠
          tripleS (pairCm3 m i).1 (pairCm3 m i).2 (pairCm3 m ni).1 := by
        intro hc
        have h1 := congrFun hc (pairCm3 m ni).2
        have d := pairCm3_dist m hm i
        have hL : tripleS (pairCm3 m i).1 (pairCm3 m i).2 (pairCm3 m ni).2 (pairCm3 m ni).2 = true := by
          simp [tripleS]
        have hR : tripleS (pairCm3 m i).1 (pairCm3 m i).2 (pairCm3 m ni).1 (pairCm3 m ni).2 = false := by
          simp only [tripleS, decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq]
          exact fun hc => hc.elim (fun hc2 => hc2.elim d.2.2.1.symm d.2.2.2.2.1.symm) d.2.2.2.2.2.symm
        rw [hL, hR] at h1; exact Bool.noConfusion h1
      have hf : eqS (2 * m) e (tripleS (pairCm3 m i).1 (pairCm3 m i).2 (pairCm3 m ni).1) = false := by
        cases hb : eqS (2 * m) e (tripleS (pairCm3 m i).1 (pairCm3 m i).2 (pairCm3 m ni).1)
        · rfl
        · exact absurd (h.symm.trans ((eqS_iff _ _).mp hb)) hne
      have hx2 : x = (pairCm3 m ni).2 := by simp only [x, hf, Bool.false_eq_true, ite_false]
      rw [hx2]; exact h
  have hx_div : x.val / 2 = ni.val := by
    rcases hx_mem with hx | hx
    · rw [hx]; simp [pairCm3]
    · rw [hx]; simp only [pairCm3]; omega
  let Tstar : Subset (2 * m) := fun v =>
    let idx : Fin m := ⟨v.val / 2, by omega⟩
    decide (idx = i) || decide (v = x) || (decide (idx ≠ ni) && decide (v.val % 2 = 0))
  have hTstar_pair_ni : ∀ v : Fin (2 * m), v.val / 2 = ni.val → v ≠ x → Tstar v = false := by
    intro v hdiv hnex
    have hidx : (⟨v.val / 2, by omega⟩ : Fin m) = ni := Fin.ext hdiv
    simp only [Tstar, hidx, hni_ne, hnex, ne_eq, not_true_eq_false, decide_false, Bool.false_or,
      Bool.false_and]
  have hTstar_odd : ∀ j : Fin m, j ≠ i → (pairCm3 m j).2 ≠ x → Tstar (pairCm3 m j).2 = false := by
    intro j hji hnex
    have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
    have hidx : (⟨(pairCm3 m j).2.val / 2, by omega⟩ : Fin m) = j := Fin.ext hdiv
    have hmod : (pairCm3 m j).2.val % 2 ≠ 0 := by simp only [pairCm3]; omega
    simp only [Tstar, hidx, hji, hnex, hmod, decide_false, Bool.false_or, Bool.and_false]
  have hT_ind : IsIndep (removeEdge (Cm3 m hm) e) Tstar := by
    intro b hb
    have ⟨hb_in, hb_ne_bool⟩ := List.mem_filter.mp hb
    have hb_ne : b ≠ e := fun h => by
      have : eqS (2 * m) b e = true := (eqS_iff b e).mpr h
      simp [this] at hb_ne_bool
    obtain ⟨j, hj⟩ := (Cm3_mem_iff hm b).mp hb_in
    let nj : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hj' : b = tripleS (pairCm3 m j).1 (pairCm3 m j).2 (pairCm3 m nj).1 ∨
               b = tripleS (pairCm3 m j).1 (pairCm3 m j).2 (pairCm3 m nj).2 := hj
    have hni_miss : ∀ (q : Fin m), q = ni →
        ∃ v : Fin (2 * m), (v = (pairCm3 m q).1 ∨ v = (pairCm3 m q).2) ∧ Tstar v = false := by
      intro q hq
      rcases hx_mem with hx | hx
      · exact ⟨(pairCm3 m q).2, Or.inr rfl, hTstar_pair_ni _ (by rw [hq]; simp only [pairCm3]; omega)
          (by rw [hq, hx]; exact (pairCm3_dist m hm i).2.2.2.2.2.symm)⟩
      · exact ⟨(pairCm3 m q).1, Or.inl rfl, hTstar_pair_ni _ (by rw [hq]; simp [pairCm3])
          (by rw [hq, hx]; exact (pairCm3_dist m hm i).2.2.2.2.2)⟩
    by_cases hji : j = i
    · have hnjeq : nj = ni := by subst hji; rfl
      have hne_pair_ni := (pairCm3_dist m hm i).2.2.2.2.2
      rcases hj' with h | h
      · rcases hx_mem with hx | hx
        · exact absurd (by rw [h, hji, hnjeq, he_eq, hx]) hb_ne
        · exact ⟨(pairCm3 m ni).1, by rw [h, hnjeq]; simp [tripleS],
            hTstar_pair_ni _ (by simp [pairCm3]) (by rw [hx]; exact hne_pair_ni)⟩
      · rcases hx_mem with hx | hx
        · exact ⟨(pairCm3 m ni).2, by rw [h, hnjeq]; simp [tripleS],
            hTstar_pair_ni _ (by simp only [pairCm3]; omega) (by rw [hx]; exact hne_pair_ni.symm)⟩
        · exact absurd (by rw [h, hji, hnjeq, he_eq, hx]) hb_ne
    · by_cases hjni : j = ni
      · obtain ⟨v, hv | hv, hvf⟩ := hni_miss j hjni
        · exact ⟨v, by rcases hj' with h | h <;> rw [h, hv] <;> simp [tripleS], hvf⟩
        · exact ⟨v, by rcases hj' with h | h <;> rw [h, hv] <;> simp [tripleS], hvf⟩
      · have hne_x : (pairCm3 m j).2 ≠ x := fun hc => by
          have := congrArg (fun v : Fin (2 * m) => v.val / 2) hc
          have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
          simp only [pairCm3, hdiv, hx_div] at this
          exact hjni (Fin.ext this)
        exact ⟨(pairCm3 m j).2, by rcases hj' with h | h <;> rw [h] <;> simp [tripleS],
          hTstar_odd j hji hne_x⟩
  have hcard : cardS Tstar = (m : Int) + 1 := by
    simp only [cardS, weightSum, sumFin_pairs_2m]
    have hterm : sumFin m (fun j =>
        (if Tstar ⟨2 * j.val, by omega⟩ then (1 : Int) else 0) +
        (if Tstar ⟨2 * j.val + 1, by omega⟩ then 1 else 0)) =
        sumFin m (fun j => 1 + (if j = i then (1 : Int) else 0)) := by
      apply sumFin_congr; intro j
      have hd0 : (2 * j.val) / 2 = j.val := by omega
      have hd1 : (2 * j.val + 1) / 2 = j.val := by omega
      have hm0 : (2 * j.val) % 2 = 0 := by omega
      have hm1 : (2 * j.val + 1) % 2 ≠ 0 := by omega
      have hidx0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin m) = j := Fin.ext hd0
      have hidx1 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin m) = j := Fin.ext hd1
      by_cases hji : j = i
      · have t0 : Tstar ⟨2 * j.val, by omega⟩ = true := by
          simp only [Tstar, hidx0, decide_eq_true hji, Bool.true_or]
        have t1 : Tstar ⟨2 * j.val + 1, by omega⟩ = true := by
          simp only [Tstar, hidx1, decide_eq_true hji, Bool.true_or]
        rw [t0, t1, ite_eq_left hji]; simp
      · by_cases hjni : j = ni
        · have hne0_f : (⟨2 * j.val, by omega⟩ : Fin (2 * m)) = (pairCm3 m ni).1 :=
            Fin.ext (by simp [pairCm3, hjni])
          have hne1_f : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) = (pairCm3 m ni).2 :=
            Fin.ext (by simp [pairCm3, hjni])
          have hne_pair_ni := (pairCm3_dist m hm i).2.2.2.2.2
          rcases hx_mem with hx | hx
          · have t0 : Tstar ⟨2 * j.val, by omega⟩ = true := by
              rw [hne0_f, ← hx]; simp [Tstar]
            have t1 : Tstar ⟨2 * j.val + 1, by omega⟩ = false :=
              hTstar_pair_ni _ (by rw [hne1_f]; simp only [pairCm3]; omega)
                (by rw [hne1_f, hx]; exact hne_pair_ni.symm)
            simp [t0, t1, hji]
          · have t0 : Tstar ⟨2 * j.val, by omega⟩ = false :=
              hTstar_pair_ni _ (by rw [hne0_f]; simp [pairCm3])
                (by rw [hne0_f, hx]; exact hne_pair_ni)
            have t1 : Tstar ⟨2 * j.val + 1, by omega⟩ = true := by
              rw [hne1_f, ← hx]; simp [Tstar]
            simp [t0, t1, hji]
        · have hne1 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) ≠ x := fun hc => by
            have := congrArg (fun v : Fin (2 * m) => v.val / 2) hc
            simp only [hd1, hx_div] at this; exact hjni (Fin.ext this)
          have t0 : Tstar ⟨2 * j.val, by omega⟩ = true := by
            simp [Tstar, hji, hjni]
          have t1 : Tstar ⟨2 * j.val + 1, by omega⟩ = false := by
            simp [Tstar, hidx1, hji, hne1]
          simp [t0, t1, hji]
    rw [hterm, sumFin_add, sumFin_single]
    change totalW (fun _ : Fin m => (1 : Int)) + 1 = (m : Int) + 1
    rw [totalW_const_one]
  have hw_T : 2 * (m : Int) * weightSum w Tstar = cardS Tstar * totalW w := by
    have : 2 * (m : Int) * weightSum w Tstar = sumFin (2 * m) (fun v => if Tstar v then totalW w else 0) := by
      simp only [weightSum]; rw [← sumFin_mul]; apply sumFin_congr; intro v
      cases Tstar v <;> simp [huniq v]
    rw [this]
    simp only [cardS, weightSum]
    have haux : ∀ (n : Nat) (f : Fin n → Bool) (c : Int),
        sumFin n (fun v => if f v then c else 0) = sumFin n (fun v => if f v then (1 : Int) else 0) * c := by
      intro n f c; induction n with
      | zero => simp [sumFin]
      | succ n ih =>
        simp only [sumFin, ih (fun i => f i.castSucc), Int.add_mul]
        cases f (Fin.last n) <;> simp
    exact haux (2 * m) Tstar (totalW w)
  have hb := indep_set_bound hac hT_ind
  have hb' : 2 * (2 * (m : Int) * weightSum w Tstar) ≤ 2 * (m : Int) * totalW w := by
    have := Int.mul_le_mul_of_nonneg_left hb (by omega : (0 : Int) ≤ 2 * (m : Int))
    rw [show 2 * (m : Int) * (2 * weightSum w Tstar) = 2 * (2 * (m : Int) * weightSum w Tstar) by
        rw [← Int.mul_assoc, Int.mul_comm (2 * (m : Int)) 2, Int.mul_assoc]] at this
    exact this
  rw [hw_T, hcard] at hb'
  have : 2 * (((m : Int) + 1) * totalW w) = 2 * (m : Int) * totalW w + 2 * totalW w := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, ← Int.mul_assoc]
  rw [this] at hb'
  have := hac.1.2; omega

-- ============================================================================
-- Section 7: Theorem 4 — Non-Uniformity, Uniqueness & Minimality of P_{2m+1}^(3)
-- ============================================================================

theorem sumFin_Podd3_decomp (m : Nat) (hm : m ≥ 3) (f : Fin (2 * m + 1) → Int) :
    sumFin (2 * m + 1) f =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
      sumFin (m - 1) (fun p =>
        f ⟨2 * p.val + 3, by omega⟩ + f ⟨2 * p.val + 4, by omega⟩) := by
  have hgen : ∀ n (hn : n ≤ m - 1),
      sumFin (2 * n + 3) (fun j => f ⟨j.val, by omega⟩) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
      sumFin n (fun p => f ⟨2 * p.val + 3, by omega⟩ + f ⟨2 * p.val + 4, by omega⟩) := by
    intro n hn; induction n with
    | zero => simp [sumFin]
    | succ n ih =>
      have hi := ih (Nat.le_of_succ_le hn)
      change sumFin (2 * n + 3) (fun j => f ⟨j.val, by omega⟩) +
             f ⟨2 * n + 3, by omega⟩ + f ⟨2 * n + 4, by omega⟩ =
             f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
             (sumFin n (fun p => f ⟨2 * p.val + 3, by omega⟩ + f ⟨2 * p.val + 4, by omega⟩) +
              (f ⟨2 * n + 3, by omega⟩ + f ⟨2 * n + 4, by omega⟩))
      rw [hi]; omega
  have hres := hgen (m - 1) (Nat.le_refl _)
  have heq : 2 * (m - 1) + 3 = 2 * m + 1 := by omega
  have hcast : ∀ (p q : Nat) (hpq : p = q) (hp : p ≤ 2 * m + 1),
      sumFin p (fun j => f ⟨j.val, by omega⟩) = sumFin q (fun j => f ⟨j.val, by omega⟩) := by
    intro p q hpq hp; subst hpq; rfl
  rw [show sumFin (2 * m + 1) f = sumFin (2 * m + 1) (fun j => f ⟨j.val, j.isLt⟩) from rfl,
      ← hcast (2 * (m - 1) + 3) (2 * m + 1) heq (by omega), hres]

theorem PinchedOdd3_mem_iff {m : Nat} (hm : m ≥ 3) (b : Subset (2 * m + 1)) :
    b ∈ PinchedOdd3 m hm ↔ ∃ i : Fin (m + 1),
      let ni : Fin (m + 1) := ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩
      b = tripleS (pairPodd3 m hm i).1 (pairPodd3 m hm i).2 (pairPodd3 m hm ni).1 ∨
      b = tripleS (pairPodd3 m hm i).1 (pairPodd3 m hm i).2 (pairPodd3 m hm ni).2 := by
  simp only [PinchedOdd3, edgesOfArcs, cycleArcs, List.mem_flatMap, List.mem_map, List.mem_finRange,
    true_and, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, h⟩; exact ⟨i, h⟩
  · rintro ⟨i, h⟩; exact ⟨_, ⟨i, rfl⟩, h⟩

-- Helper: a subset missing vertex 0 and every even vertex ≥ 4 avoids every pair P_i of PinchedOdd3
theorem pairPodd3_pair_eq (m : Nat) (hm : m ≥ 3) (i : Fin (m + 1)) :
    (i.val = 0 → pairPodd3 m hm i = (⟨0, by omega⟩, ⟨1, by omega⟩)) ∧
    (i.val = 1 → pairPodd3 m hm i = (⟨3, by omega⟩, ⟨4, by omega⟩)) ∧
    (i.val = 2 → pairPodd3 m hm i = (⟨0, by omega⟩, ⟨2, by omega⟩)) ∧
    (i.val ≥ 3 → pairPodd3 m hm i = (⟨2 * i.val - 1, by omega⟩, ⟨2 * i.val, by omega⟩)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [pairPodd3, h]
  · simp [pairPodd3, h]
  · simp [pairPodd3, h]
  · have h0 : ¬ i.val = 0 := by omega
    have h1 : ¬ i.val = 1 := by omega
    have h2 : ¬ i.val = 2 := by omega
    simp only [pairPodd3, h0, h1, h2, dite_false]

-- Helper: every pair P_i of PinchedOdd3 misses some vertex of T if T avoids a vertex of each pair
theorem isIndep_Podd3_of_miss_pair {m : Nat} (hm : m ≥ 3) (T : Subset (2 * m + 1))
    (hmiss : ∀ i : Fin (m + 1), T (pairPodd3 m hm i).1 = false ∨ T (pairPodd3 m hm i).2 = false) :
    IsIndep (PinchedOdd3 m hm) T := by
  intro b hb
  obtain ⟨i, h | h⟩ := (PinchedOdd3_mem_iff hm b).mp hb <;>
  · subst h
    rcases hmiss i with h1 | h2
    · exact ⟨(pairPodd3 m hm i).1, by simp [tripleS], h1⟩
    · exact ⟨(pairPodd3 m hm i).2, by simp [tripleS], h2⟩

theorem sumFin_Podd3_weight_const {m : Nat} (_hm : m ≥ 3) {w : Fin (2 * m + 1) → Int}
    (T : Subset (2 * m + 1))
    (huniq : ∀ v : Fin (2 * m + 1), 2 * ((m : Int) + 1) * w v = wPodd3 m v * totalW w) :
    2 * ((m : Int) + 1) * weightSum w T = weightSum (wPodd3 m) T * totalW w := by
  have h1 : 2 * ((m : Int) + 1) * weightSum w T =
      sumFin (2 * m + 1) (fun v => if T v then wPodd3 m v * totalW w else 0) := by
    simp only [weightSum]; rw [← sumFin_mul]; apply sumFin_congr; intro v
    cases T v <;> simp [huniq v]
  rw [h1]; simp only [weightSum]
  have haux : ∀ (n : Nat) (f : Fin n → Bool) (g : Fin n → Int) (c : Int),
      sumFin n (fun v => if f v then g v * c else 0) =
      sumFin n (fun v => if f v then g v else 0) * c := by
    intro n f g c; induction n with
    | zero => simp [sumFin]
    | succ n ih =>
      simp only [sumFin, ih (fun i => f i.castSucc) (fun i => g i.castSucc), Int.add_mul]
      cases f (Fin.last n) <;> simp
  exact haux (2 * m + 1) T (wPodd3 m) (totalW w)

theorem PinchedOdd3_strictly_nonuniform (m : Nat) (hm : m ≥ 3) :
    ¬ ACFC (2 * m + 1) (PinchedOdd3 m hm) (fun _ => 1) := by
  intro hac
  let Tnu : Subset (2 * m + 1) := fun v => decide (v.val = 2) || decide (v.val % 2 = 1)
  have hmiss : ∀ i : Fin (m + 1), Tnu (pairPodd3 m hm i).1 = false ∨ Tnu (pairPodd3 m hm i).2 = false := by
    intro i; have hp := pairPodd3_pair_eq m hm i
    by_cases h0 : i.val = 0
    · left; rw [hp.1 h0]; simp [Tnu]
    · by_cases h1 : i.val = 1
      · right; rw [hp.2.1 h1]; simp [Tnu]
      · by_cases h2 : i.val = 2
        · left; rw [hp.2.2.1 h2]; simp [Tnu]
        · right; rw [hp.2.2.2 (by omega)]
          have hne2 : 2 * i.val ≠ 2 := by omega
          have hmod : (2 * i.val) % 2 ≠ 1 := by omega
          simp [Tnu, hne2]
  have hcard : weightSum (fun _ : Fin (2 * m + 1) => (1 : Int)) Tnu = (m : Int) + 1 := by
    simp only [weightSum, sumFin_Podd3_decomp m hm]
    have hq : sumFin (m - 1) (fun p =>
        (if Tnu ⟨2 * p.val + 3, by omega⟩ then (1 : Int) else 0) +
        (if Tnu ⟨2 * p.val + 4, by omega⟩ then 1 else 0)) =
        sumFin (m - 1) (fun _ => (1 : Int)) := by
      apply sumFin_congr; intro p
      have h1 : Tnu ⟨2 * p.val + 3, by omega⟩ = true := by
        simp [Tnu, show (2 * p.val + 3) % 2 = 1 by omega]
      have h2 : Tnu ⟨2 * p.val + 4, by omega⟩ = false := by
        simp [Tnu, show 2 * p.val + 4 ≠ 2 by omega]
      rw [h1, h2]; rfl
    rw [hq]
    have hc : sumFin (m - 1) (fun _ : Fin (m - 1) => (1 : Int)) = ((m - 1 : Nat) : Int) :=
      totalW_const_one (m - 1)
    have h0 : Tnu ⟨0, by omega⟩ = false := by simp [Tnu]
    have h1 : Tnu ⟨1, by omega⟩ = true := by simp [Tnu]
    have h2 : Tnu ⟨2, by omega⟩ = true := by simp [Tnu]
    rw [h0, h1, h2, hc]; simp only [Bool.false_eq_true, ite_false, ite_true]; omega
  have hb := indep_set_bound hac (isIndep_Podd3_of_miss_pair hm Tnu hmiss)
  rw [hcard, totalW_const_one] at hb
  omega

theorem PinchedOdd3_weight_unique_of_indep (m : Nat) (hm : m ≥ 3) (w : Fin (2 * m + 1) → Int)
    (hind : ∀ T, IsIndep (PinchedOdd3 m hm) T → 2 * weightSum w T ≤ totalW w) :
    ∀ v : Fin (2 * m + 1), 2 * ((m : Int) + 1) * w v = wPodd3 m v * totalW w := by
  let v0 : Fin (2 * m + 1) := ⟨0, by omega⟩
  let v1 : Fin (2 * m + 1) := ⟨1, by omega⟩
  let v2 : Fin (2 * m + 1) := ⟨2, by omega⟩
  let trP (use0 : Bool) (sel : Fin (m - 1) → Bool) : Subset (2 * m + 1) := fun v =>
    if v.val = 0 then use0
    else if v.val < 3 then !use0
    else let p : Fin (m - 1) := ⟨(v.val - 3) / 2, by omega⟩
         if (v.val - 3) % 2 = 0 then sel p else !(sel p)
  have htr_ind : ∀ use0 sel, IsIndep (PinchedOdd3 m hm) (trP use0 sel) := by
    intro use0 sel; apply isIndep_Podd3_of_miss_pair hm; intro i
    have hp := pairPodd3_pair_eq m hm i
    by_cases h0 : i.val = 0
    · rw [hp.1 h0]; cases use0
      · left; simp [trP]
      · right; simp [trP]
    · by_cases h1 : i.val = 1
      · rw [hp.2.1 h1]; cases hs : sel ⟨0, by omega⟩
        · left; simp [trP, hs]
        · right; simp [trP, hs]
      · by_cases h2 : i.val = 2
        · rw [hp.2.2.1 h2]; cases use0
          · left; simp [trP]
          · right; simp [trP]
        · rw [hp.2.2.2 (by omega)]
          let p : Fin (m - 1) := ⟨i.val - 2, by omega⟩
          have hd0 : (2 * i.val - 1 - 3) / 2 = i.val - 2 := by omega
          have hm0 : (2 * i.val - 1 - 3) % 2 = 0 := by omega
          have hd1 : (2 * i.val - 3) / 2 = i.val - 2 := by omega
          have hm1 : (2 * i.val - 3) % 2 ≠ 0 := by omega
          have hge1 : ¬ 2 * i.val - 1 = 0 := by omega
          have hge2 : ¬ 2 * i.val - 1 < 3 := by omega
          have hge3 : ¬ 2 * i.val = 0 := by omega
          have hge4 : ¬ 2 * i.val < 3 := by omega
          cases hs : sel p
          · left; simp [trP, hge1, hge2, hd0, hm0, p, hs]
          · right; simp [trP, hge3, hge4, hd1, hm1, p, hs]
  have htr_eq : ∀ use0 sel, 2 * weightSum w (trP use0 sel) = totalW w := by
    intro use0 sel
    have h1 := hind _ (htr_ind use0 sel)
    have hcompl : complS (trP use0 sel) = trP (!use0) (fun p => !(sel p)) := by
      funext v; simp only [complS, trP]
      by_cases h0 : v.val = 0
      · simp [h0]
      · by_cases h3 : v.val < 3
        · simp [h0, h3]
        · by_cases hp : (v.val - 3) % 2 = 0 <;> simp [h0, h3, hp]
    have h2 := hind _ (htr_ind (!use0) (fun p => !(sel p)))
    rw [← hcompl] at h2
    have hwc := weightSum_compl w (trP use0 sel)
    omega
  -- w 0 = w 1 + w 2
  have hw0 : w v0 = w v1 + w v2 := by
    have e1 := htr_eq true (fun _ => false)
    have e2 := htr_eq false (fun _ => false)
    have hdiff : weightSum w (trP true (fun _ => false)) - weightSum w (trP false (fun _ => false)) =
        w v0 - (w v1 + w v2) := by
      simp only [weightSum, sumFin_Podd3_decomp m hm]
      have hq : sumFin (m - 1) (fun p =>
          (if trP true (fun _ => false) ⟨2 * p.val + 3, by omega⟩ then w ⟨2 * p.val + 3, by omega⟩ else 0) +
          (if trP true (fun _ => false) ⟨2 * p.val + 4, by omega⟩ then w ⟨2 * p.val + 4, by omega⟩ else 0)) =
          sumFin (m - 1) (fun p =>
          (if trP false (fun _ => false) ⟨2 * p.val + 3, by omega⟩ then w ⟨2 * p.val + 3, by omega⟩ else 0) +
          (if trP false (fun _ => false) ⟨2 * p.val + 4, by omega⟩ then w ⟨2 * p.val + 4, by omega⟩ else 0)) := by
        apply sumFin_congr; intro p
        have h1 : ¬ 2 * p.val + 3 = 0 := by omega
        have h2 : ¬ 2 * p.val + 3 < 3 := by omega
        have h3 : ¬ 2 * p.val + 4 = 0 := by omega
        have h4 : ¬ 2 * p.val + 4 < 3 := by omega
        simp [trP, h2, h4]
      rw [hq]; simp [trP, v0, v1, v2]; omega
    omega
  -- w (2p+3) = w (2p+4) =: u p
  have hu_pair : ∀ p : Fin (m - 1), w ⟨2 * p.val + 3, by omega⟩ = w ⟨2 * p.val + 4, by omega⟩ := by
    intro p
    let s1 : Fin (m - 1) → Bool := fun q => decide (q = p)
    let s2 : Fin (m - 1) → Bool := fun _ => false
    have e1 := htr_eq true s1; have e2 := htr_eq true s2
    have hdiff : weightSum w (trP true s1) - weightSum w (trP true s2) =
        w ⟨2 * p.val + 3, by omega⟩ - w ⟨2 * p.val + 4, by omega⟩ := by
      simp only [weightSum, sumFin_Podd3_decomp m hm]
      have h012 : (if trP true s1 ⟨0, by omega⟩ then w ⟨0, by omega⟩ else 0) +
                  (if trP true s1 ⟨1, by omega⟩ then w ⟨1, by omega⟩ else 0) +
                  (if trP true s1 ⟨2, by omega⟩ then w ⟨2, by omega⟩ else 0) =
                  (if trP true s2 ⟨0, by omega⟩ then w ⟨0, by omega⟩ else 0) +
                  (if trP true s2 ⟨1, by omega⟩ then w ⟨1, by omega⟩ else 0) +
                  (if trP true s2 ⟨2, by omega⟩ then w ⟨2, by omega⟩ else 0) := by simp [trP]
      have hq : sumFin (m - 1) (fun q =>
          (if trP true s1 ⟨2 * q.val + 3, by omega⟩ then w ⟨2 * q.val + 3, by omega⟩ else 0) +
          (if trP true s1 ⟨2 * q.val + 4, by omega⟩ then w ⟨2 * q.val + 4, by omega⟩ else 0)) -
          sumFin (m - 1) (fun q =>
          (if trP true s2 ⟨2 * q.val + 3, by omega⟩ then w ⟨2 * q.val + 3, by omega⟩ else 0) +
          (if trP true s2 ⟨2 * q.val + 4, by omega⟩ then w ⟨2 * q.val + 4, by omega⟩ else 0)) =
          w ⟨2 * p.val + 3, by omega⟩ - w ⟨2 * p.val + 4, by omega⟩ := by
        rw [← sumFin_sub]
        have hterm : sumFin (m - 1) (fun q =>
            ((if trP true s1 ⟨2 * q.val + 3, by omega⟩ then w ⟨2 * q.val + 3, by omega⟩ else 0) +
             (if trP true s1 ⟨2 * q.val + 4, by omega⟩ then w ⟨2 * q.val + 4, by omega⟩ else 0)) -
            ((if trP true s2 ⟨2 * q.val + 3, by omega⟩ then w ⟨2 * q.val + 3, by omega⟩ else 0) +
             (if trP true s2 ⟨2 * q.val + 4, by omega⟩ then w ⟨2 * q.val + 4, by omega⟩ else 0))) =
            sumFin (m - 1) (fun q => if q = p then w ⟨2 * q.val + 3, by omega⟩ - w ⟨2 * q.val + 4, by omega⟩ else 0) := by
          apply sumFin_congr; intro q
          have h1 : ¬ 2 * q.val + 3 = 0 := by omega
          have h2 : ¬ 2 * q.val + 3 < 3 := by omega
          have h3 : ¬ 2 * q.val + 4 = 0 := by omega
          have h4 : ¬ 2 * q.val + 4 < 3 := by omega
          have hd0 : (2 * q.val + 3 - 3) / 2 = q.val := by omega
          have hm0 : (2 * q.val + 3 - 3) % 2 = 0 := by omega
          have hd1 : (2 * q.val + 4 - 3) / 2 = q.val := by omega
          have hm1 : ¬ (2 * q.val + 4 - 3) % 2 = 0 := by omega
          have a0 : trP true s1 ⟨2 * q.val + 3, by omega⟩ = decide (q = p) := by
            simp only [trP, h1, h2, hm0, ite_false, ite_true, s1]
            exact congrArg (fun x => decide (x = p)) (Fin.ext hd0)
          have a1 : trP true s1 ⟨2 * q.val + 4, by omega⟩ = !decide (q = p) := by
            simp only [trP, h3, h4, hm1, ite_false, s1]
            exact congrArg (fun x => !decide (x = p)) (Fin.ext hd1)
          have b0 : trP true s2 ⟨2 * q.val + 3, by omega⟩ = false := by simp [trP, h2, s2]
          have b1 : trP true s2 ⟨2 * q.val + 4, by omega⟩ = true := by simp [trP, h4, s2]
          rw [a0, a1, b0, b1]
          by_cases hqp : q = p <;> simp [hqp] <;> omega
        rw [hterm, sumFin_single]
      omega
    omega
  let u : Fin (m - 1) → Int := fun p => w ⟨2 * p.val + 3, by omega⟩
  have hsum_tot : 2 * (w v0 + sumFin (m - 1) u) = totalW w := by
    simp only [totalW, sumFin_Podd3_decomp m hm]
    have hq : sumFin (m - 1) (fun p => w ⟨2 * p.val + 3, by omega⟩ + w ⟨2 * p.val + 4, by omega⟩) =
        2 * sumFin (m - 1) u := by
      rw [← sumFin_mul]; apply sumFin_congr; intro p
      have := hu_pair p; simp only [u]; omega
    rw [hq]; change 2 * (w v0 + sumFin (m - 1) u) = w v0 + w v1 + w v2 + 2 * sumFin (m - 1) u
    omega
  -- Clean weight evaluation helper for subsets defined by (use0, use1, use2) and per-pair behavior on Q_p
  have hw_eval : ∀ (T : Subset (2 * m + 1)) (delta : Int),
      sumFin (m - 1) (fun p =>
        (if T ⟨2 * p.val + 3, by omega⟩ then w ⟨2 * p.val + 3, by omega⟩ else 0) +
        (if T ⟨2 * p.val + 4, by omega⟩ then w ⟨2 * p.val + 4, by omega⟩ else 0)) =
      sumFin (m - 1) u + delta →
      weightSum w T = (if T v0 then w v0 else 0) + (if T v1 then w v1 else 0) +
                      (if T v2 then w v2 else 0) + sumFin (m - 1) u + delta := by
    intro T delta hq
    simp only [weightSum, sumFin_Podd3_decomp m hm, hq]; simp only [v0, v1, v2]; omega
  -- Helper: PinchedOdd3 independence when only ONE pair idx0 is allowed to be full in T,
  -- and T avoids BOTH vertices of its successor pair (idx0 + 1) % (m + 1)
  have hind_one : ∀ (T : Subset (2 * m + 1)) (idx0 : Fin (m + 1)),
      (∀ i : Fin (m + 1), i ≠ idx0 → T (pairPodd3 m hm i).1 = false ∨ T (pairPodd3 m hm i).2 = false) →
      (let n0 : Fin (m + 1) := ⟨(idx0.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩
       T (pairPodd3 m hm n0).1 = false ∧ T (pairPodd3 m hm n0).2 = false) →
      IsIndep (PinchedOdd3 m hm) T := by
    intro T idx0 hother ⟨hn1, hn2⟩ b hb
    obtain ⟨i, h | h⟩ := (PinchedOdd3_mem_iff hm b).mp hb
    · subst h
      by_cases hi : i = idx0
      · have hn_eq : (⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨(idx0.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ := Fin.ext (by rw [hi])
        exact ⟨(pairPodd3 m hm ⟨(idx0.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩).1, by simp [tripleS, hn_eq], hn1⟩
      · rcases hother i hi with h1 | h2
        · exact ⟨(pairPodd3 m hm i).1, by simp [tripleS], h1⟩
        · exact ⟨(pairPodd3 m hm i).2, by simp [tripleS], h2⟩
    · subst h
      by_cases hi : i = idx0
      · have hn_eq : (⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨(idx0.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ := Fin.ext (by rw [hi])
        exact ⟨(pairPodd3 m hm ⟨(idx0.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩).2, by simp [tripleS, hn_eq], hn2⟩
      · rcases hother i hi with h1 | h2
        · exact ⟨(pairPodd3 m hm i).1, by simp [tripleS], h1⟩
        · exact ⟨(pairPodd3 m hm i).2, by simp [tripleS], h2⟩
  -- Helper: default odd-vertex subset on Q_p with overrides
  let mkSub (b0 b1 b2 : Bool) (ov : Fin (m - 1) → Bool × Bool) : Subset (2 * m + 1) := fun v =>
    if v.val = 0 then b0
    else if v.val = 1 then b1
    else if v.val = 2 then b2
    else let p : Fin (m - 1) := ⟨(v.val - 3) / 2, by omega⟩
         if (v.val - 3) % 2 = 0 then (ov p).1 else (ov p).2
  have hmk_vals : ∀ b0 b1 b2 ov,
      mkSub b0 b1 b2 ov v0 = b0 ∧ mkSub b0 b1 b2 ov v1 = b1 ∧ mkSub b0 b1 b2 ov v2 = b2 ∧
      ∀ p : Fin (m - 1),
        mkSub b0 b1 b2 ov ⟨2 * p.val + 3, by omega⟩ = (ov p).1 ∧
        mkSub b0 b1 b2 ov ⟨2 * p.val + 4, by omega⟩ = (ov p).2 := by
    intro b0 b1 b2 ov
    refine ⟨by simp [mkSub, v0], by simp [mkSub, v1], by simp [mkSub, v2], fun p => ⟨?_, ?_⟩⟩
    · simp only [mkSub, show ¬ 2 * p.val + 3 = 0 by omega, show ¬ 2 * p.val + 3 = 1 by omega,
        show ¬ 2 * p.val + 3 = 2 by omega, show (2 * p.val + 3 - 3) % 2 = 0 by omega, ite_false, ite_true]
      exact congrArg (fun x => (ov x).1) (Fin.ext (by omega : (2 * p.val + 3 - 3) / 2 = p.val))
    · simp only [mkSub, show ¬ 2 * p.val + 4 = 0 by omega, show ¬ 2 * p.val + 4 = 1 by omega,
        show ¬ 2 * p.val + 4 = 2 by omega, show ¬ (2 * p.val + 4 - 3) % 2 = 0 by omega, ite_false]
      exact congrArg (fun x => (ov x).2) (Fin.ext (by omega : (2 * p.val + 4 - 3) / 2 = p.val))
  have hmk_qsum : ∀ b0 b1 b2 (ov : Fin (m - 1) → Bool × Bool) (f : Fin (m - 1) → Int),
      (∀ p, (if (ov p).1 then u p else 0) + (if (ov p).2 then u p else 0) = u p + f p) →
      sumFin (m - 1) (fun p =>
        (if mkSub b0 b1 b2 ov ⟨2 * p.val + 3, by omega⟩ then w ⟨2 * p.val + 3, by omega⟩ else 0) +
        (if mkSub b0 b1 b2 ov ⟨2 * p.val + 4, by omega⟩ then w ⟨2 * p.val + 4, by omega⟩ else 0)) =
      sumFin (m - 1) u + sumFin (m - 1) f := by
    intro b0 b1 b2 ov f hf
    rw [← sumFin_add]; apply sumFin_congr; intro p
    have ⟨_, _, _, hq⟩ := hmk_vals b0 b1 b2 ov
    rw [(hq p).1, (hq p).2, ← hu_pair p]
    exact hf p
  have hmiss_q : ∀ b0 b1 b2 (ov : Fin (m - 1) → Bool × Bool) (i : Fin (m + 1)),
      i.val ≠ 0 → i.val ≠ 2 →
      let q : Fin (m - 1) := if i.val = 1 then ⟨0, by omega⟩ else ⟨i.val - 2, by omega⟩
      (mkSub b0 b1 b2 ov (pairPodd3 m hm i).1 = (ov q).1 ∧
       mkSub b0 b1 b2 ov (pairPodd3 m hm i).2 = (ov q).2) := by
    intro b0 b1 b2 ov i h0 h2
    have ⟨_, _, _, hq⟩ := hmk_vals b0 b1 b2 ov
    have hp := pairPodd3_pair_eq m hm i
    by_cases h1 : i.val = 1
    · rw [hp.2.1 h1]; simp only [h1, ite_true]
      exact hq ⟨0, by omega⟩
    · rw [hp.2.2.2 (by omega)]; simp only [h1, ite_false]
      have hge3 : i.val ≥ 3 := by omega
      have h3 : (⟨2 * (i.val - 2) + 3, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h4 : (⟨2 * (i.val - 2) + 4, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * i.val, by omega⟩ := Fin.ext (by dsimp; omega)
      simpa [h3, h4] using hq ⟨i.val - 2, by omega⟩
  -- 1. S0: {0, 1} ∪ {Q_p odd : p ≥ 1}, drops Q_0  →  w1 ≤ u 0
  have h_w1_u0 : w v1 ≤ u ⟨0, by omega⟩ := by
    let ov : Fin (m - 1) → Bool × Bool := fun p => if p.val = 0 then (false, false) else (true, false)
    let T := mkSub true true false ov
    have hv := hmk_vals true true false ov
    have hindT : IsIndep (PinchedOdd3 m hm) T := hind_one T ⟨0, by omega⟩
      (fun i hi => by
        have h0 : i.val ≠ 0 := fun hc => hi (Fin.ext hc)
        by_cases h2 : i.val = 2
        · right; rw [(pairPodd3_pair_eq m hm i).2.2.1 h2]; simp [T, mkSub]
        · right; change mkSub true true false ov (pairPodd3 m hm i).2 = false; rw [(hmiss_q true true false ov i h0 h2).2]
          dsimp only [ov]; by_cases hq1 : i.val = 1 <;> (try simp only [hq1, ite_true, ite_false]) <;> split <;> rfl)
      (by have h1 : ((0 : Nat) + 1) % (m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
          have hmq := hmiss_q true true false ov ⟨(0 + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ (by dsimp; rw [h1]; omega) (by dsimp; rw [h1]; omega)
          constructor
          · change mkSub true true false ov _ = false; rw [hmq.1]; simp [ov, h1]
          · change mkSub true true false ov _ = false; rw [hmq.2]; simp [ov, h1])
    have hwT := hw_eval T (-u ⟨0, by omega⟩) (by
      have h := hmk_qsum true true false ov (fun p => if p = ⟨0, by omega⟩ then -u p else 0) (fun p => by
        by_cases hp : p = ⟨0, by omega⟩
        · simp [ov, hp]; omega
        · have hv0 : p.val ≠ 0 := fun hc => hp (Fin.ext hc); simp [ov, hp, hv0])
      have hs := sumFin_single (⟨0, by omega⟩ : Fin (m - 1)) (fun p => -u p)
      rwa [hs] at h)
    dsimp only [T] at hwT; simp only [hv.1, hv.2.1, hv.2.2.1, Bool.false_eq_true, ite_true, ite_false] at hwT
    have hle := hind T hindT; dsimp only [T] at hle; rw [hwT, ← hsum_tot] at hle; omega
  -- 2. S1: {1} ∪ Q_0 ∪ {Q_p odd : p ≥ 1}  →  u 0 ≤ w2
  have h_u0_w2 : u ⟨0, by omega⟩ ≤ w v2 := by
    let ov : Fin (m - 1) → Bool × Bool := fun p => if p.val = 0 then (true, true) else (true, false)
    let T := mkSub false true false ov
    have hv := hmk_vals false true false ov
    have hindT : IsIndep (PinchedOdd3 m hm) T := hind_one T ⟨1, by omega⟩
      (fun i hi => by
        have h1 : i.val ≠ 1 := fun hc => hi (Fin.ext hc)
        by_cases h0 : i.val = 0
        · left; rw [(pairPodd3_pair_eq m hm i).1 h0]; simp [T, mkSub]
        · by_cases h2 : i.val = 2
          · left; rw [(pairPodd3_pair_eq m hm i).2.2.1 h2]; simp [T, mkSub]
          · right; change mkSub false true false ov (pairPodd3 m hm i).2 = false; rw [(hmiss_q false true false ov i h0 h2).2]
            simp only [ov, h1, ite_false]; have : i.val - 2 ≠ 0 := by omega
            simp [this])
      (by have h2 : (1 + 1) % (m + 1) = 2 := Nat.mod_eq_of_lt (by omega)
          have hp2 := (pairPodd3_pair_eq m hm ⟨(1 + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩).2.2.1 h2
          exact ⟨by rw [hp2]; simp [T, mkSub], by rw [hp2]; simp [T, mkSub]⟩)
    have hwT := hw_eval T (u ⟨0, by omega⟩) (by
      have h := hmk_qsum false true false ov (fun p => if p = ⟨0, by omega⟩ then u p else 0) (fun p => by
        by_cases hp : p = ⟨0, by omega⟩
        · simp [ov, hp]
        · have hv0 : p.val ≠ 0 := fun hc => hp (Fin.ext hc); simp [ov, hp, hv0])
      have hs := sumFin_single (⟨0, by omega⟩ : Fin (m - 1)) u
      rwa [hs] at h)
    dsimp only [T] at hwT; simp only [hv.1, hv.2.1, hv.2.2.1, Bool.false_eq_true, ite_true, ite_false] at hwT
    have hle := hind T hindT; dsimp only [T] at hle; rw [hwT, ← hsum_tot] at hle; omega
  -- 3. S2: {0, 2} ∪ {Q_p odd : p ≠ 1}, drops Q_1  →  w2 ≤ u 1
  have h_w2_u1 : w v2 ≤ u ⟨1, by omega⟩ := by
    let ov : Fin (m - 1) → Bool × Bool := fun p => if p.val = 1 then (false, false) else (true, false)
    let T := mkSub true false true ov
    have hv := hmk_vals true false true ov
    have hindT : IsIndep (PinchedOdd3 m hm) T := hind_one T ⟨2, by omega⟩
      (fun i hi => by
        have h2 : i.val ≠ 2 := fun hc => hi (Fin.ext hc)
        by_cases h0 : i.val = 0
        · right; rw [(pairPodd3_pair_eq m hm i).1 h0]; simp [T, mkSub]
        · right; change mkSub true false true ov (pairPodd3 m hm i).2 = false; rw [(hmiss_q true false true ov i h0 h2).2]
          dsimp only [ov]; by_cases hq1 : i.val = 1 <;> (try simp only [hq1, ite_true, ite_false]) <;> split <;> rfl)
      (by have h3 : (2 + 1) % (m + 1) = 3 := Nat.mod_eq_of_lt (by omega)
          have hmq := hmiss_q true false true ov ⟨(2 + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ (by dsimp; rw [h3]; omega) (by dsimp; rw [h3]; omega)
          constructor
          · change mkSub true false true ov _ = false; rw [hmq.1]; simp [ov, h3]
          · change mkSub true false true ov _ = false; rw [hmq.2]; simp [ov, h3])
    have hwT := hw_eval T (-u ⟨1, by omega⟩) (by
      have h := hmk_qsum true false true ov (fun p => if p = ⟨1, by omega⟩ then -u p else 0) (fun p => by
        by_cases hp : p = ⟨1, by omega⟩
        · simp [ov, hp]; omega
        · have hv1 : p.val ≠ 1 := fun hc => hp (Fin.ext hc); simp [ov, hp, hv1])
      have hs := sumFin_single (⟨1, by omega⟩ : Fin (m - 1)) (fun p => -u p)
      rwa [hs] at h)
    dsimp only [T] at hwT; simp only [hv.1, hv.2.1, hv.2.2.1, Bool.false_eq_true, ite_true, ite_false] at hwT
    have hle := hind T hindT; dsimp only [T] at hle; rw [hwT, ← hsum_tot] at hle; omega
  -- 4. S_j (1 ≤ p < m - 2): {0} ∪ Q_p ∪ {Q_q odd : q ≠ p, p+1}, drops Q_{p+1}  →  u p ≤ u (p+1)
  have h_u_step : ∀ (p : Nat) (hp1 : 1 ≤ p) (hplt : p + 1 < m - 1),
      u ⟨p, by omega⟩ ≤ u ⟨p + 1, hplt⟩ := by
    intro p hp1 hplt
    let pa : Fin (m - 1) := ⟨p, by omega⟩
    let pb : Fin (m - 1) := ⟨p + 1, hplt⟩
    have hne : pa ≠ pb := fun h => by have := congrArg Fin.val h; simp [pa, pb] at this
    let ov : Fin (m - 1) → Bool × Bool := fun q =>
      if q.val = p then (true, true) else if q.val = p + 1 then (false, false) else (true, false)
    let T := mkSub true false false ov
    have hv := hmk_vals true false false ov
    have hindT : IsIndep (PinchedOdd3 m hm) T := hind_one T ⟨p + 2, by omega⟩
      (fun i hi => by
        have hip : i.val ≠ p + 2 := fun hc => hi (Fin.ext hc)
        by_cases h0 : i.val = 0
        · right; rw [(pairPodd3_pair_eq m hm i).1 h0]; simp [T, mkSub]
        · by_cases h2 : i.val = 2
          · right; rw [(pairPodd3_pair_eq m hm i).2.2.1 h2]; simp [T, mkSub]
          · right; change mkSub true false false ov (pairPodd3 m hm i).2 = false; rw [(hmiss_q true false false ov i h0 h2).2]
            have hneq : (if i.val = 1 then (0 : Nat) else i.val - 2) ≠ p := by
              split <;> omega
            simp only [ov]
            by_cases h1 : i.val = 1
            · simp only [h1, ite_true]; split
              · omega
              · split <;> rfl
            · simp only [h1, ite_false]; split
              · omega
              · split <;> rfl)
      (by have hn : (p + 2 + 1) % (m + 1) = p + 3 := Nat.mod_eq_of_lt (by omega)
          have hmq := hmiss_q true false false ov ⟨(p + 2 + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ (by dsimp; rw [hn]; omega) (by dsimp; rw [hn]; omega)
          constructor
          · change mkSub true false false ov _ = false; rw [hmq.1]
            simp [ov, hn, show ¬ p + 3 = 1 by omega, show p + 3 - 2 = p + 1 by omega]
          · change mkSub true false false ov _ = false; rw [hmq.2]
            simp [ov, hn, show ¬ p + 3 = 1 by omega, show p + 3 - 2 = p + 1 by omega])
    have hwT := hw_eval T (u pa - u pb) (by
      have h := hmk_qsum true false false ov
        (fun q => (if q = pa then u q else 0) - (if q = pb then u q else 0)) (fun q => by
          by_cases ha : q = pa
          · have hqv : q.val = p := congrArg Fin.val ha
            have hb : q ≠ pb := ha ▸ hne
            have h1 : (ov q).1 = true := by simp [ov, hqv]
            have h2 : (ov q).2 = true := by simp [ov, hqv]
            rw [h1, h2, ite_eq_left ha, ite_eq_right hb]; simp
          · by_cases hb : q = pb
            · have hqv : q.val = p + 1 := congrArg Fin.val hb
              have h1 : (ov q).1 = false := by simp [ov, hqv]
              have h2 : (ov q).2 = false := by simp [ov, hqv]
              rw [h1, h2, ite_eq_right ha, ite_eq_left hb]; simp; omega
            · have hv1 : q.val ≠ p := fun hc => ha (Fin.ext hc)
              have hv2 : q.val ≠ p + 1 := fun hc => hb (Fin.ext hc)
              have h1 : (ov q).1 = true := by simp [ov, hv1, hv2]
              have h2 : (ov q).2 = false := by simp [ov, hv1, hv2]
              rw [h1, h2, ite_eq_right ha, ite_eq_right hb]; simp)
      rw [sumFin_sub, sumFin_single pa u, sumFin_single pb u] at h; exact h)
    dsimp only [T] at hwT; simp only [hv.1, hv.2.1, hv.2.2.1, Bool.false_eq_true, ite_true, ite_false] at hwT
    have hle := hind T hindT; dsimp only [T] at hle; rw [hwT, ← hsum_tot] at hle; dsimp only [pa, pb] at hle; omega
  -- 5. S_m: {2} ∪ Q_{m-2} ∪ {Q_p odd : p < m-2}  →  u (m-2) ≤ w1
  have h_um_w1 : u ⟨m - 2, by omega⟩ ≤ w v1 := by
    let pm : Fin (m - 1) := ⟨m - 2, by omega⟩
    let ov : Fin (m - 1) → Bool × Bool := fun q => if q.val = m - 2 then (true, true) else (true, false)
    let T := mkSub false false true ov
    have hv := hmk_vals false false true ov
    have hindT : IsIndep (PinchedOdd3 m hm) T := hind_one T ⟨m, by omega⟩
      (fun i hi => by
        have him : i.val ≠ m := fun hc => hi (Fin.ext hc)
        by_cases h0 : i.val = 0
        · left; rw [(pairPodd3_pair_eq m hm i).1 h0]; simp [T, mkSub]
        · by_cases h2 : i.val = 2
          · left; rw [(pairPodd3_pair_eq m hm i).2.2.1 h2]; simp [T, mkSub]
          · right; change mkSub false false true ov (pairPodd3 m hm i).2 = false; rw [(hmiss_q false false true ov i h0 h2).2]
            simp only [ov]
            by_cases h1 : i.val = 1
            · simp [h1, show ¬ 0 = m - 2 by omega]
            · simp [h1, show ¬ i.val - 2 = m - 2 by omega])
      (by have hn : (m + 1) % (m + 1) = 0 := Nat.mod_self _
          have hp0 := (pairPodd3_pair_eq m hm ⟨(m + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩).1 hn
          exact ⟨by rw [hp0]; simp [T, mkSub], by rw [hp0]; simp [T, mkSub]⟩)
    have hwT := hw_eval T (u pm) (by
      have h := hmk_qsum false false true ov (fun q => if q = pm then u q else 0) (fun q => by
        by_cases hqm : q = pm
        · have hv' : q.val = m - 2 := congrArg Fin.val hqm
          have h1 : (ov q).1 = true := by simp [ov, hv']
          have h2 : (ov q).2 = true := by simp [ov, hv']
          rw [h1, h2, ite_eq_left hqm]; simp
        · have hv' : q.val ≠ m - 2 := fun hc => hqm (Fin.ext hc); simp [ov, hqm, hv'])
      have hs := sumFin_single pm u
      rwa [hs] at h)
    dsimp only [T] at hwT; simp only [hv.1, hv.2.1, hv.2.2.1, Bool.false_eq_true, ite_true, ite_false] at hwT
    have hle := hind T hindT; dsimp only [T] at hle; rw [hwT, ← hsum_tot] at hle; dsimp only [pm] at hle; omega
  -- Close the cyclic chain: w1 ≤ u 0 ≤ w2 ≤ u 1 ≤ ... ≤ u (m-2) ≤ w1
  have hu_chain : ∀ p : Fin (m - 1), 1 ≤ p.val → u ⟨1, by omega⟩ ≤ u p ∧ u p ≤ u ⟨m - 2, by omega⟩ := by
    have hmono : ∀ d k (hk : 1 ≤ k) (hdk : k + d < m - 1), u ⟨k, by omega⟩ ≤ u ⟨k + d, hdk⟩ := by
      intro d; induction d with
      | zero => intro k hk hdk; exact Int.le_refl _
      | succ d ih =>
        intro k hk hdk
        exact Int.le_trans (ih k hk (by omega)) (h_u_step (k + d) (by omega) hdk)
    intro p hp1; refine ⟨?_, ?_⟩
    · have h1 := hmono (p.val - 1) 1 (by omega) (by have := p.isLt; omega)
      have heq : (⟨1 + (p.val - 1), by have := p.isLt; omega⟩ : Fin (m - 1)) = p := Fin.ext (by dsimp; omega)
      rwa [heq] at h1
    · have h2 := hmono (m - 2 - p.val) p.val hp1 (by have := p.isLt; omega)
      have heq : (⟨p.val + (m - 2 - p.val), by have := p.isLt; omega⟩ : Fin (m - 1)) = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [heq] at h2
  have hu_eq : ∀ p : Fin (m - 1), u p = w v1 := by
    intro p
    by_cases hp0 : p.val = 0
    · rw [show p = ⟨0, by omega⟩ from Fin.ext hp0]
      have h1 := (hu_chain ⟨1, by omega⟩ (Nat.le_refl 1)).2; omega
    · have ⟨hlo, hhi⟩ := hu_chain p (by omega); omega
  have hw2_eq : w v2 = w v1 := by have h1 := (hu_chain ⟨1, by omega⟩ (Nat.le_refl 1)).2; omega
  have hsum_u : sumFin (m - 1) u = ((m - 1 : Nat) : Int) * w v1 := by
    have hconst : ∀ n (hn : n ≤ m - 1), sumFin n (fun p => u ⟨p.val, by omega⟩) = (n : Int) * w v1 := by
      intro n hn; induction n with
      | zero => simp [sumFin]
      | succ n ih =>
        change sumFin n (fun p => u ⟨p.val, by omega⟩) + u ⟨n, by omega⟩ = _
        rw [ih (Nat.le_of_succ_le hn), hu_eq ⟨n, by omega⟩, Int.natCast_succ, Int.add_mul, Int.one_mul]
    exact hconst (m - 1) (Nat.le_refl _)
  have htot : 2 * ((m : Int) + 1) * w v1 = totalW w := by
    rw [← hsum_tot, hw0, hw2_eq, hsum_u, show ((m - 1 : Nat) : Int) = (m : Int) - 1 by omega,
        Int.sub_mul, Int.one_mul]
    rw [show 2 * ((m : Int) + 1) * w v1 = 2 * ((m : Int) * w v1) + 2 * w v1 by
        rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.mul_assoc]]; omega
  intro v
  by_cases hv0 : v.val = 0
  · rw [show v = v0 from Fin.ext hv0, show wPodd3 m v0 = 2 by simp [wPodd3, v0], hw0, hw2_eq,
        show w v1 + w v1 = 2 * w v1 by omega, ← Int.mul_assoc, Int.mul_comm (2 * ((m : Int) + 1)) 2,
        Int.mul_assoc, htot]
  · rw [show wPodd3 m v = 1 by simp [wPodd3, hv0], Int.one_mul]
    by_cases hv1 : v.val = 1
    · rw [show v = v1 from Fin.ext hv1, htot]
    · by_cases hv2 : v.val = 2
      · rw [show v = v2 from Fin.ext hv2, hw2_eq, htot]
      · let pv : Fin (m - 1) := ⟨(v.val - 3) / 2, by omega⟩
        by_cases hpar : (v.val - 3) % 2 = 0
        · rw [show v = ⟨2 * pv.val + 3, by omega⟩ from Fin.ext (by simp [pv]; omega)]
          change 2 * ((m : Int) + 1) * u pv = totalW w; rw [hu_eq pv]; exact htot
        · rw [show v = ⟨2 * pv.val + 4, by omega⟩ from Fin.ext (by simp [pv]; omega), ← hu_pair pv]
          change 2 * ((m : Int) + 1) * u pv = totalW w; rw [hu_eq pv]; exact htot

theorem PinchedOdd3_weight_unique (m : Nat) (hm : m ≥ 3) (w : Fin (2 * m + 1) → Int)
    (h : ACFC (2 * m + 1) (PinchedOdd3 m hm) w) :
    ∀ v : Fin (2 * m + 1), 2 * ((m : Int) + 1) * w v = wPodd3 m v * totalW w :=
  PinchedOdd3_weight_unique_of_indep m hm w (fun _ hT => indep_set_bound h hT)

-- Clean universal helper for PinchedOdd3 edge-minimality:
-- if e = P_i ∪ {x} (with x ∈ P_{i+1}), and T misses every pair P_j (j ≠ i),
-- and T ∩ P_{i+1} = {x}, then T is (PinchedOdd3 \ {e})-independent!
theorem isIndep_Podd3_removeEdge {m : Nat} (hm : m ≥ 3)
    (i : Fin (m + 1)) (x : Fin (2 * m + 1)) (e : Subset (2 * m + 1))
    (hx : let ni : Fin (m + 1) := ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩
          x = (pairPodd3 m hm ni).1 ∨ x = (pairPodd3 m hm ni).2)
    (he : e = tripleS (pairPodd3 m hm i).1 (pairPodd3 m hm i).2 x)
    (T : Subset (2 * m + 1))
    (hother : ∀ j : Fin (m + 1), j ≠ i → T (pairPodd3 m hm j).1 = false ∨ T (pairPodd3 m hm j).2 = false)
    (htarg : let ni : Fin (m + 1) := ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩
             ∀ v, (v = (pairPodd3 m hm ni).1 ∨ v = (pairPodd3 m hm ni).2) → v ≠ x → T v = false) :
    IsIndep (removeEdge (PinchedOdd3 m hm) e) T := by
  intro b hb
  have ⟨hb_in, hb_ne_b⟩ := List.mem_filter.mp hb
  have hb_ne : b ≠ e := fun h => by have := (eqS_iff b e).mpr h; simp [this] at hb_ne_b
  obtain ⟨j, hj | hj⟩ := (PinchedOdd3_mem_iff hm b).mp hb_in
  · subst hj
    by_cases hji : j = i
    · have hn_eq : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ := Fin.ext (by rw [hji])
      have hd := (pairPodd3_dist m hm i).2.2.2.2.2
      rcases hx with hx1 | hx2
      · exact absurd (by rw [hn_eq, hji, he, hx1]) hb_ne
      · exact ⟨(pairPodd3 m hm ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩).1, by
          simp [tripleS, hn_eq],
          htarg _ (Or.inl rfl) (by rw [hx2]; exact hd)⟩
    · rcases hother j hji with h1 | h2
      · exact ⟨(pairPodd3 m hm j).1, by simp [tripleS], h1⟩
      · exact ⟨(pairPodd3 m hm j).2, by simp [tripleS], h2⟩
  · subst hj
    by_cases hji : j = i
    · have hn_eq : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ := Fin.ext (by rw [hji])
      have hd := (pairPodd3_dist m hm i).2.2.2.2.2
      rcases hx with hx1 | hx2
      · exact ⟨(pairPodd3 m hm ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩).2, by
          simp [tripleS, hn_eq],
          htarg _ (Or.inr rfl) (by rw [hx1]; exact hd.symm)⟩
      · exact absurd (by rw [hn_eq, hji, he, hx2]) hb_ne
    · rcases hother j hji with h1 | h2
      · exact ⟨(pairPodd3 m hm j).1, by simp [tripleS], h1⟩
      · exact ⟨(pairPodd3 m hm j).2, by simp [tripleS], h2⟩

theorem PinchedOdd3_edge_minimal (m : Nat) (hm : m ≥ 3) (e : Subset (2 * m + 1))
    (he : e ∈ PinchedOdd3 m hm) (w : Fin (2 * m + 1) → Int) :
    ¬ ACFC (2 * m + 1) (removeEdge (PinchedOdd3 m hm) e) w := by
  intro hac
  have huniq := PinchedOdd3_weight_unique_of_indep m hm w
    (fun _ hT => indep_set_bound hac (isIndep_removeEdge_of_isIndep hT))
  obtain ⟨i, hside⟩ := (PinchedOdd3_mem_iff hm e).mp he
  let ni : Fin (m + 1) := ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩
  have hside' : e = tripleS (pairPodd3 m hm i).1 (pairPodd3 m hm i).2 (pairPodd3 m hm ni).1 ∨
                e = tripleS (pairPodd3 m hm i).1 (pairPodd3 m hm i).2 (pairPodd3 m hm ni).2 := hside
  let x : Fin (2 * m + 1) :=
    if eqS (2 * m + 1) e (tripleS (pairPodd3 m hm i).1 (pairPodd3 m hm i).2 (pairPodd3 m hm ni).1)
    then (pairPodd3 m hm ni).1 else (pairPodd3 m hm ni).2
  have hx : x = (pairPodd3 m hm ni).1 ∨ x = (pairPodd3 m hm ni).2 := by
    simp only [x]
    cases eqS (2 * m + 1) e (tripleS (pairPodd3 m hm i).1 (pairPodd3 m hm i).2 (pairPodd3 m hm ni).1)
    · exact Or.inr rfl
    · exact Or.inl rfl
  have he_eq : e = tripleS (pairPodd3 m hm i).1 (pairPodd3 m hm i).2 x := by
    rcases hside' with h | h
    · have ht : eqS (2 * m + 1) e _ = true := (eqS_iff _ _).mpr h
      simp only [x, ht, ite_true]; exact h
    · have d := pairPodd3_dist m hm i
      have hne : tripleS (pairPodd3 m hm i).1 (pairPodd3 m hm i).2 (pairPodd3 m hm ni).2 ≠
                 tripleS (pairPodd3 m hm i).1 (pairPodd3 m hm i).2 (pairPodd3 m hm ni).1 := fun hc => by
        have hv := congrFun hc (pairPodd3 m hm ni).2
        have hL : tripleS (pairPodd3 m hm i).1 (pairPodd3 m hm i).2 (pairPodd3 m hm ni).2 (pairPodd3 m hm ni).2 = true := by
          simp [tripleS]
        have hR : tripleS (pairPodd3 m hm i).1 (pairPodd3 m hm i).2 (pairPodd3 m hm ni).1 (pairPodd3 m hm ni).2 = false := by
          simp only [tripleS, decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq]
          exact fun hx' => hx'.elim (fun hx2 => hx2.elim d.2.2.1.symm d.2.2.2.2.1.symm) d.2.2.2.2.2.symm
        rw [hL, hR] at hv; exact Bool.noConfusion hv
      have hf : eqS (2 * m + 1) e (tripleS (pairPodd3 m hm i).1 (pairPodd3 m hm i).2 (pairPodd3 m hm ni).1) = false := by
        cases hb : eqS (2 * m + 1) e (tripleS (pairPodd3 m hm i).1 (pairPodd3 m hm i).2 (pairPodd3 m hm ni).1)
        · rfl
        · exact absurd (h.symm.trans ((eqS_iff _ _).mp hb)) hne
      simp only [x, hf, Bool.false_eq_true, ite_false]; exact h
  -- Shared contradiction from weightSum (wPodd3 m) Tstar = m + 2
  have hcontra : ∀ (Tstar : Subset (2 * m + 1)),
      IsIndep (removeEdge (PinchedOdd3 m hm) e) Tstar →
      weightSum (wPodd3 m) Tstar = (m : Int) + 2 → False := by
    intro Tstar hTind hwt
    have hb := indep_set_bound hac hTind
    have hb' : 2 * (2 * ((m : Int) + 1) * weightSum w Tstar) ≤ 2 * ((m : Int) + 1) * totalW w := by
      have := Int.mul_le_mul_of_nonneg_left hb (by omega : (0 : Int) ≤ 2 * ((m : Int) + 1))
      rw [show 2 * ((m : Int) + 1) * (2 * weightSum w Tstar) = 2 * (2 * ((m : Int) + 1) * weightSum w Tstar) by
          rw [← Int.mul_assoc, Int.mul_comm (2 * ((m : Int) + 1)) 2, Int.mul_assoc]] at this
      exact this
    rw [sumFin_Podd3_weight_const hm Tstar huniq, hwt] at hb'
    have hexp : 2 * (((m : Int) + 2) * totalW w) = 2 * ((m : Int) + 1) * totalW w + 2 * totalW w := by
      rw [show (m : Int) + 2 = ((m : Int) + 1) + 1 by omega, Int.add_mul, Int.one_mul, Int.mul_add, ← Int.mul_assoc]
    rw [hexp] at hb'; have := hac.1.2; omega
  -- Helper: compute weightSum (wPodd3 m) of Tstar = base ∪ {x} on {0,1,2} ∪ Q_p!
  let wBase (T : Subset (2 * m + 1)) (b0 b1 b2 : Bool) (ov : Fin (m - 1) → Bool × Bool) : Prop :=
    T ⟨0, by omega⟩ = b0 ∧ T ⟨1, by omega⟩ = b1 ∧ T ⟨2, by omega⟩ = b2 ∧
    ∀ p : Fin (m - 1), T ⟨2 * p.val + 3, by omega⟩ = (ov p).1 ∧ T ⟨2 * p.val + 4, by omega⟩ = (ov p).2
  have hwt_mk : ∀ (T : Subset (2 * m + 1)) (b0 b1 b2 : Bool) (ov : Fin (m - 1) → Bool × Bool),
      wBase T b0 b1 b2 ov →
      ((if b0 then (2 : Int) else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0)) +
      sumFin (m - 1) (fun p => (if (ov p).1 then (1 : Int) else 0) + (if (ov p).2 then 1 else 0)) =
      (m : Int) + 2 →
      weightSum (wPodd3 m) T = (m : Int) + 2 := by
    intro T b0 b1 b2 ov ⟨h0, h1, h2, hq⟩ hsum
    simp only [weightSum, sumFin_Podd3_decomp m hm, h0, h1, h2]
    have hq_eq : sumFin (m - 1) (fun p =>
        (if T ⟨2 * p.val + 3, by omega⟩ then wPodd3 m ⟨2 * p.val + 3, by omega⟩ else 0) +
        (if T ⟨2 * p.val + 4, by omega⟩ then wPodd3 m ⟨2 * p.val + 4, by omega⟩ else 0)) =
        sumFin (m - 1) (fun p => (if (ov p).1 then (1 : Int) else 0) + (if (ov p).2 then 1 else 0)) := by
      apply sumFin_congr; intro p
      rw [(hq p).1, (hq p).2]; simp [wPodd3]
    rw [hq_eq, show wPodd3 m ⟨0, by omega⟩ = 2 by simp [wPodd3],
        show wPodd3 m ⟨1, by omega⟩ = 1 by simp [wPodd3],
        show wPodd3 m ⟨2, by omega⟩ = 1 by simp [wPodd3]]
    exact hsum
  -- Universal Tstar(i, x) constructor covering all 5 arc types cleanly!
  -- Each T* has the exact form: add {x} to the uniqueness set S_i (except i=1,x=2 and i=m,x=1 take {1,2})!
  let take0 : Bool :=
    if i.val = 0 then true
    else if i.val = 1 then decide (x.val = 0)
    else if i.val = 2 then true
    else if i.val = m then decide (x.val = 0)
    else true
  let take1 : Bool :=
    if i.val = 0 then true
    else if i.val = 1 then decide (x.val ≠ 0)
    else if i.val = 2 then false
    else if i.val = m then decide (x.val ≠ 0)
    else false
  let take2 : Bool :=
    if i.val = 0 then false
    else if i.val = 1 then decide (x.val ≠ 0)
    else if i.val = 2 then true
    else if i.val = m then decide (x.val ≠ 0)
    else false
  let ovStar (p : Fin (m - 1)) : Bool × Bool :=
    if i.val = 0 then
      if p.val = 0 then (decide (x.val = 3), decide (x.val = 4)) else (true, false)
    else if i.val = 1 then
      if p.val = 0 then (true, true) else (true, false)
    else if i.val = 2 then
      if p.val = 1 then (decide (x.val = 5), decide (x.val = 6)) else (true, false)
    else if i.val = m then
      if p.val = m - 2 then (true, true) else (true, false)
    else
      if p.val = i.val - 2 then (true, true)
      else if p.val = i.val - 1 then (decide (x.val = 2 * i.val + 1), decide (x.val = 2 * i.val + 2))
      else (true, false)
  let Tstar : Subset (2 * m + 1) := fun v =>
    if v.val = 0 then take0
    else if v.val = 1 then take1
    else if v.val = 2 then take2
    else let p : Fin (m - 1) := ⟨(v.val - 3) / 2, by omega⟩
         if (v.val - 3) % 2 = 0 then (ovStar p).1 else (ovStar p).2
  have hbase : wBase Tstar take0 take1 take2 ovStar := by
    refine ⟨by simp [Tstar], by simp [Tstar], by simp [Tstar], fun p => ⟨?_, ?_⟩⟩
    · simp only [Tstar, show ¬ 2 * p.val + 3 = 0 by omega, show ¬ 2 * p.val + 3 = 1 by omega,
        show ¬ 2 * p.val + 3 = 2 by omega, show (2 * p.val + 3 - 3) % 2 = 0 by omega, ite_false, ite_true]
      exact congrArg (fun q => (ovStar q).1) (Fin.ext (by omega : (2 * p.val + 3 - 3) / 2 = p.val))
    · simp only [Tstar, show ¬ 2 * p.val + 4 = 0 by omega, show ¬ 2 * p.val + 4 = 1 by omega,
        show ¬ 2 * p.val + 4 = 2 by omega, show ¬ (2 * p.val + 4 - 3) % 2 = 0 by omega, ite_false]
      exact congrArg (fun q => (ovStar q).2) (Fin.ext (by omega : (2 * p.val + 4 - 3) / 2 = p.val))
  have hsum_q_one : ∀ (a : Nat) (ha : a < m - 1),
      (∀ p : Fin (m - 1), p.val ≠ a → ovStar p = (true, false)) →
      (if (ovStar ⟨a, ha⟩).1 then (1 : Int) else 0) + (if (ovStar ⟨a, ha⟩).2 then 1 else 0) = 2 →
      sumFin (m - 1) (fun p => (if (ovStar p).1 then (1 : Int) else 0) + (if (ovStar p).2 then 1 else 0)) =
      (m : Int) := by
    intro a ha hrest hpa
    have heq : sumFin (m - 1) (fun p => (if (ovStar p).1 then (1 : Int) else 0) + (if (ovStar p).2 then 1 else 0)) =
        sumFin (m - 1) (fun p => (1 : Int) + if p = ⟨a, ha⟩ then 1 else 0) := by
      apply sumFin_congr; intro p
      by_cases hp : p = ⟨a, ha⟩
      · subst hp; simp only [ite_true]; omega
      · have hv : p.val ≠ a := fun hc => hp (Fin.ext hc)
        simp [hp, hrest p hv]
    rw [heq, sumFin_add, sumFin_single,
        show sumFin (m - 1) (fun _ : Fin (m - 1) => (1 : Int)) = ((m - 1 : Nat) : Int) from totalW_const_one (m - 1)]
    omega
  have hsum_q_two : ∀ (a b : Nat) (ha : a < m - 1) (hb : b < m - 1) (hab : a ≠ b),
      (∀ p : Fin (m - 1), p.val ≠ a → p.val ≠ b → ovStar p = (true, false)) →
      (if (ovStar ⟨a, ha⟩).1 then (1 : Int) else 0) + (if (ovStar ⟨a, ha⟩).2 then 1 else 0) = 2 →
      (if (ovStar ⟨b, hb⟩).1 then (1 : Int) else 0) + (if (ovStar ⟨b, hb⟩).2 then 1 else 0) = 1 →
      sumFin (m - 1) (fun p => (if (ovStar p).1 then (1 : Int) else 0) + (if (ovStar p).2 then 1 else 0)) =
      (m : Int) := by
    intro a b ha hb hab hrest hpa hpb
    have heq : sumFin (m - 1) (fun p => (if (ovStar p).1 then (1 : Int) else 0) + (if (ovStar p).2 then 1 else 0)) =
        sumFin (m - 1) (fun p => (1 : Int) + if p = ⟨a, ha⟩ then 1 else 0) := by
      apply sumFin_congr; intro p
      by_cases hp : p = ⟨a, ha⟩
      · subst hp; simp only [ite_true]; omega
      · by_cases hpb' : p = ⟨b, hb⟩
        · subst hpb'; simp only [hp, ite_false]; omega
        · simp [hp, hrest p (fun hc => hp (Fin.ext hc)) (fun hc => hpb' (Fin.ext hc))]
    rw [heq, sumFin_add, sumFin_single,
        show sumFin (m - 1) (fun _ : Fin (m - 1) => (1 : Int)) = ((m - 1 : Nat) : Int) from totalW_const_one (m - 1)]
    omega
  have hwt : weightSum (wPodd3 m) Tstar = (m : Int) + 2 := by
    apply hwt_mk Tstar take0 take1 take2 ovStar hbase
    have hpi := pairPodd3_pair_eq m hm
    by_cases h0 : i.val = 0
    · have hni1 : ni.val = 1 := by simp [ni, h0, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
      have hx34 : x.val = 3 ∨ x.val = 4 := by
        rcases hx with h | h <;> rw [h, (hpi ni).2.1 hni1] <;> (first | (left; rfl) | (right; rfl))
      have h012 : (if take0 then (2 : Int) else 0) + (if take1 then 1 else 0) + (if take2 then 1 else 0) = 3 := by
        simp [take0, take1, take2, h0]
      have hqs : sumFin (m - 1) (fun p => (if (ovStar p).1 then (1 : Int) else 0) + (if (ovStar p).2 then 1 else 0)) =
          ((m - 1 : Nat) : Int) := by
        have : sumFin (m - 1) (fun p => (if (ovStar p).1 then (1 : Int) else 0) + (if (ovStar p).2 then 1 else 0)) =
               sumFin (m - 1) (fun _ => (1 : Int)) := by
          apply sumFin_congr; intro p; by_cases hp0 : p.val = 0
          · rcases hx34 with hx' | hx' <;> simp [ovStar, h0, hp0, hx']
          · simp [ovStar, h0, hp0]
        rw [this]; exact totalW_const_one (m - 1)
      rw [h012, hqs]; omega
    · by_cases h1 : i.val = 1
      · have hni2 : ni.val = 2 := by simp [ni, h1, Nat.mod_eq_of_lt (by omega : 2 < m + 1)]
        have hx02 : x.val = 0 ∨ x.val = 2 := by
          rcases hx with h | h <;> rw [h, (hpi ni).2.2.1 hni2] <;> (first | (left; rfl) | (right; rfl))
        have h012 : (if take0 then (2 : Int) else 0) + (if take1 then 1 else 0) + (if take2 then 1 else 0) = 2 := by
          rcases hx02 with hx' | hx' <;> simp [take0, take1, take2, h1, hx']
        rw [h012, hsum_q_one 0 (by omega) (fun p hp => by simp [ovStar, h1, hp]) (by simp [ovStar, h1])]; omega
      · by_cases h2 : i.val = 2
        · have hni3 : ni.val = 3 := by simp [ni, h2, Nat.mod_eq_of_lt (by omega : 3 < m + 1)]
          have hx56 : x.val = 5 ∨ x.val = 6 := by
            rcases hx with h | h <;> rw [h, (hpi ni).2.2.2 (by omega)] <;> simp [hni3]
          have h012 : (if take0 then (2 : Int) else 0) + (if take1 then 1 else 0) + (if take2 then 1 else 0) = 3 := by
            simp [take0, take1, take2, h2]
          have hqs : sumFin (m - 1) (fun p => (if (ovStar p).1 then (1 : Int) else 0) + (if (ovStar p).2 then 1 else 0)) =
              ((m - 1 : Nat) : Int) := by
            have : sumFin (m - 1) (fun p => (if (ovStar p).1 then (1 : Int) else 0) + (if (ovStar p).2 then 1 else 0)) =
                   sumFin (m - 1) (fun _ => (1 : Int)) := by
              apply sumFin_congr; intro p; by_cases hp1 : p.val = 1
              · rcases hx56 with hx' | hx' <;> simp [ovStar, h2, hp1, hx']
              · simp [ovStar, h2, hp1]
            rw [this]; exact totalW_const_one (m - 1)
          rw [h012, hqs]; omega
        · by_cases hm' : i.val = m
          · have hm0 : m ≠ 0 := by omega
            have hm1 : m ≠ 1 := by omega
            have hm2 : m ≠ 2 := by omega
            have hni0 : ni.val = 0 := by simp [ni, hm', Nat.mod_self]
            have hx01 : x.val = 0 ∨ x.val = 1 := by
              rcases hx with h | h <;> rw [h, (hpi ni).1 hni0] <;> (first | (left; rfl) | (right; rfl))
            have h012 : (if take0 then (2 : Int) else 0) + (if take1 then 1 else 0) + (if take2 then 1 else 0) = 2 := by
              rcases hx01 with hx' | hx' <;> simp [take0, take1, take2, hm', hm0, hm1, hm2, hx'] <;> omega
            rw [h012, hsum_q_one (m - 2) (by omega)
              (fun p hp => by have : p.val ≠ m - 2 := hp; simp [ovStar, hm', hm0, hm1, hm2, this])
              (by simp [ovStar, hm', hm0, hm1, hm2])]; omega
          · have hltm : i.val < m := by omega
            have hge3 : 3 ≤ i.val := by omega
            have hni_eq : ni.val = i.val + 1 := by simp [ni, Nat.mod_eq_of_lt (by omega : i.val + 1 < m + 1)]
            have hxab : x.val = 2 * i.val + 1 ∨ x.val = 2 * i.val + 2 := by
              rcases hx with h | h
              · left; rw [h, (hpi ni).2.2.2 (by omega)]; dsimp; omega
              · right; rw [h, (hpi ni).2.2.2 (by omega)]; dsimp; omega
            have h012 : (if take0 then (2 : Int) else 0) + (if take1 then 1 else 0) + (if take2 then 1 else 0) = 2 := by
              simp [take0, take1, take2, h0, h1, h2, hm']
            rw [h012, hsum_q_two (i.val - 2) (i.val - 1) (by omega) (by omega) (by omega)
              (fun p hpa hpb => by simp [ovStar, h0, h1, h2, hm', hpa, hpb])
              (by simp [ovStar, h0, h1, h2, hm'])
              (by rcases hxab with hx' | hx' <;>
                    simp [ovStar, h0, h1, h2, hm', show i.val - 1 ≠ i.val - 2 by omega, hx'])]; omega
  -- Helper mapping pair j ≠ 0, 2 to its ovStar coordinate
  have hmiss_q' : ∀ j : Fin (m + 1), j.val ≠ 0 → j.val ≠ 2 →
      let q : Fin (m - 1) := if j.val = 1 then ⟨0, by omega⟩ else ⟨j.val - 2, by omega⟩
      Tstar (pairPodd3 m hm j).1 = (ovStar q).1 ∧ Tstar (pairPodd3 m hm j).2 = (ovStar q).2 := by
    intro j hj0 hj2; have hp := pairPodd3_pair_eq m hm j
    by_cases hj1 : j.val = 1
    · rw [hp.2.1 hj1]; simp only [hj1, ite_true]; exact hbase.2.2.2 ⟨0, by omega⟩
    · rw [hp.2.2.2 (by omega)]; simp only [hj1, ite_false]
      have h3 : (⟨2 * (j.val - 2) + 3, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * j.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h4 : (⟨2 * (j.val - 2) + 4, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp; omega)
      simpa [h3, h4] using hbase.2.2.2 ⟨j.val - 2, by omega⟩
  apply hcontra Tstar _ hwt
  apply isIndep_Podd3_removeEdge hm i x e hx he_eq Tstar
  · intro j hji
    have hjval : j.val ≠ i.val := fun hc => hji (Fin.ext hc)
    have hpi := pairPodd3_pair_eq m hm
    by_cases h0 : i.val = 0
    · by_cases hj2 : j.val = 2
      · right; rw [(hpi j).2.2.1 hj2, hbase.2.2.1]; simp [take2, h0]
      · have hj0 : j.val ≠ 0 := by omega
        have ⟨a1, a2⟩ := hmiss_q' j hj0 hj2
        by_cases hj1 : j.val = 1
        · have hni1 : ni.val = 1 := by simp [ni, h0, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
          have hx34 : x.val = 3 ∨ x.val = 4 := by
            rcases hx with h | h <;> rw [h, (hpi ni).2.1 hni1] <;> (first | (left; rfl) | (right; rfl))
          rcases hx34 with hx' | hx'
          · right; rw [a2]; simp [ovStar, h0, hj1, hx']
          · left; rw [a1]; simp [ovStar, h0, hj1, hx']
        · right; rw [a2]; simp [ovStar, h0, hj1, show j.val - 2 ≠ 0 by omega]
    · by_cases h1 : i.val = 1
      · have hni2 : ni.val = 2 := by simp [ni, h1, Nat.mod_eq_of_lt (by omega : 2 < m + 1)]
        have hx02 : x.val = 0 ∨ x.val = 2 := by
          rcases hx with h | h <;> rw [h, (hpi ni).2.2.1 hni2] <;> (first | (left; rfl) | (right; rfl))
        by_cases hj0 : j.val = 0
        · rcases hx02 with hx' | hx'
          · right; rw [(hpi j).1 hj0, hbase.2.1]; simp [take1, h1, hx']
          · left; rw [(hpi j).1 hj0, hbase.1]; simp [take0, h1, hx']
        · by_cases hj2 : j.val = 2
          · rcases hx02 with hx' | hx'
            · right; rw [(hpi j).2.2.1 hj2, hbase.2.2.1]; simp [take2, h1, hx']
            · left; rw [(hpi j).2.2.1 hj2, hbase.1]; simp [take0, h1, hx']
          · right; rw [(hmiss_q' j hj0 hj2).2]
            have hj1 : j.val ≠ 1 := by omega
            simp [ovStar, h1, hj1, show j.val - 2 ≠ 0 by omega]
      · by_cases h2 : i.val = 2
        · by_cases hj0 : j.val = 0
          · right; rw [(hpi j).1 hj0, hbase.2.1]; simp [take1, h2]
          · have hj2 : j.val ≠ 2 := by omega
            have ⟨a1, a2⟩ := hmiss_q' j hj0 hj2
            by_cases hj3 : j.val = 3
            · have hni3 : ni.val = 3 := by simp [ni, h2, Nat.mod_eq_of_lt (by omega : 3 < m + 1)]
              have hx56 : x.val = 5 ∨ x.val = 6 := by
                rcases hx with h | h <;> rw [h, (hpi ni).2.2.2 (by omega)] <;> simp [hni3]
              rcases hx56 with hx' | hx'
              · right; rw [a2]; simp [ovStar, h2, hj3, hx']
              · left; rw [a1]; simp [ovStar, h2, hj3, hx']
            · right; rw [a2]
              by_cases hj1 : j.val = 1
              · simp [ovStar, h2, hj1]
              · simp [ovStar, h2, hj1, show j.val - 2 ≠ 1 by omega]
        · by_cases hm' : i.val = m
          · have hm0 : m ≠ 0 := by omega
            have hm1 : m ≠ 1 := by omega
            have hm2 : m ≠ 2 := by omega
            have hni0 : ni.val = 0 := by simp [ni, hm', Nat.mod_self]
            have hx01 : x.val = 0 ∨ x.val = 1 := by
              rcases hx with h | h <;> rw [h, (hpi ni).1 hni0] <;> (first | (left; rfl) | (right; rfl))
            by_cases hj0 : j.val = 0
            · rcases hx01 with hx' | hx'
              · right; rw [(hpi j).1 hj0, hbase.2.1]; simp [take1, hm', hm0, hm1, hm2, hx']
              · left; rw [(hpi j).1 hj0, hbase.1]; simp [take0, hm', hm0, hm1, hm2, hx']
            · by_cases hj2 : j.val = 2
              · rcases hx01 with hx' | hx'
                · right; rw [(hpi j).2.2.1 hj2, hbase.2.2.1]; simp [take2, hm', hm0, hm1, hm2, hx']
                · left; rw [(hpi j).2.2.1 hj2, hbase.1]; simp [take0, hm', hm0, hm1, hm2, hx']
              · right; rw [(hmiss_q' j hj0 hj2).2]
                by_cases hj1 : j.val = 1
                · simp [ovStar, hm', hm0, hm1, hm2, hj1, show ¬ 0 = m - 2 by omega]
                · simp [ovStar, hm', hm0, hm1, hm2, hj1, show j.val - 2 ≠ m - 2 by omega]
          · have hltm : i.val < m := by omega
            have hge3 : 3 ≤ i.val := by omega
            have hni_eq : ni.val = i.val + 1 := by simp [ni, Nat.mod_eq_of_lt (by omega : i.val + 1 < m + 1)]
            have hxab : x.val = 2 * i.val + 1 ∨ x.val = 2 * i.val + 2 := by
              rcases hx with h | h
              · left; rw [h, (hpi ni).2.2.2 (by omega)]; dsimp; omega
              · right; rw [h, (hpi ni).2.2.2 (by omega)]; dsimp; omega
            by_cases hj0 : j.val = 0
            · right; rw [(hpi j).1 hj0, hbase.2.1]; simp [take1, h0, h1, h2, hm']
            · by_cases hj2 : j.val = 2
              · right; rw [(hpi j).2.2.1 hj2, hbase.2.2.1]; simp [take2, h0, h1, h2, hm']
              · have ⟨a1, a2⟩ := hmiss_q' j hj0 hj2
                by_cases hjn : j.val = i.val + 1
                · rcases hxab with hx' | hx'
                  · right; rw [a2]; simp [ovStar, h0, h1, h2, hm', show j.val ≠ 1 by omega,
                      show j.val - 2 = i.val - 1 by omega, show i.val - 1 ≠ i.val - 2 by omega, hx']
                  · left; rw [a1]; simp [ovStar, h0, h1, h2, hm', show j.val ≠ 1 by omega,
                      show j.val - 2 = i.val - 1 by omega, show i.val - 1 ≠ i.val - 2 by omega, hx']
                · right; rw [a2]
                  by_cases hj1 : j.val = 1
                  · simp [ovStar, h0, h1, h2, hm', hj1, show ¬ 0 = i.val - 2 by omega, show ¬ 0 = i.val - 1 by omega]
                  · simp [ovStar, h0, h1, h2, hm', hj1, show j.val - 2 ≠ i.val - 2 by omega, show j.val - 2 ≠ i.val - 1 by omega]
  · dsimp only; intro v hv hvnx
    have hpi := pairPodd3_pair_eq m hm ni
    by_cases h0 : i.val = 0
    · have hni1 : ni.val = 1 := by simp [ni, h0, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
      have hx34 : x.val = 3 ∨ x.val = 4 := by
        rcases hx with h | h
        · left; rw [h, hpi.2.1 hni1]
        · right; rw [h, hpi.2.1 hni1]
      cases hv with
      | inl hvv =>
        rw [hvv] at hvnx ⊢; rw [hpi.2.1 hni1] at hvnx ⊢
        have hxv : x.val = 4 := by rcases hx34 with h | h; exact absurd (Fin.ext h.symm) hvnx; exact h
        have hq := (hbase.2.2.2 ⟨0, by omega⟩).1; dsimp at hq; rw [hq]; simp [ovStar, h0, hxv]
      | inr hvv =>
        rw [hvv] at hvnx ⊢; rw [hpi.2.1 hni1] at hvnx ⊢
        have hxv : x.val = 3 := by rcases hx34 with h | h; exact h; exact absurd (Fin.ext h.symm) hvnx
        have hq := (hbase.2.2.2 ⟨0, by omega⟩).2; dsimp at hq; rw [hq]; simp [ovStar, h0, hxv]
    · by_cases h1 : i.val = 1
      · have hni2 : ni.val = 2 := by simp [ni, h1, Nat.mod_eq_of_lt (by omega : 2 < m + 1)]
        have hx02 : x.val = 0 ∨ x.val = 2 := by
          rcases hx with h | h
          · left; rw [h, hpi.2.2.1 hni2]
          · right; rw [h, hpi.2.2.1 hni2]
        cases hv with
        | inl hvv =>
          rw [hvv] at hvnx ⊢; rw [hpi.2.2.1 hni2] at hvnx ⊢
          have hxv : x.val = 2 := by rcases hx02 with h | h; exact absurd (Fin.ext h.symm) hvnx; exact h
          dsimp only; rw [hbase.1]; simp [take0, h1, hxv]
        | inr hvv =>
          rw [hvv] at hvnx ⊢; rw [hpi.2.2.1 hni2] at hvnx ⊢
          have hxv : x.val = 0 := by rcases hx02 with h | h; exact h; exact absurd (Fin.ext h.symm) hvnx
          dsimp only; rw [hbase.2.2.1]; simp [take2, h1, hxv]
      · by_cases h2 : i.val = 2
        · have hni3 : ni.val = 3 := by simp [ni, h2, Nat.mod_eq_of_lt (by omega : 3 < m + 1)]
          have hx56 : x.val = 5 ∨ x.val = 6 := by
            rcases hx with h | h
            · left; rw [h, hpi.2.2.2 (by omega)]; simp [hni3]
            · right; rw [h, hpi.2.2.2 (by omega)]; simp [hni3]
          cases hv with
          | inl hvv =>
            rw [hvv] at hvnx ⊢; rw [hpi.2.2.2 (by omega)] at hvnx ⊢
            simp only [hni3] at hvnx ⊢
            have hxv : x.val = 6 := by rcases hx56 with h | h; exact absurd (Fin.ext h.symm) hvnx; exact h
            have hq := (hbase.2.2.2 ⟨1, by omega⟩).1; dsimp at hq; rw [hq]; simp [ovStar, h2, hxv]
          | inr hvv =>
            rw [hvv] at hvnx ⊢; rw [hpi.2.2.2 (by omega)] at hvnx ⊢
            simp only [hni3] at hvnx ⊢
            have hxv : x.val = 5 := by rcases hx56 with h | h; exact h; exact absurd (Fin.ext h.symm) hvnx
            have hq := (hbase.2.2.2 ⟨1, by omega⟩).2; dsimp at hq; rw [hq]; simp [ovStar, h2, hxv]
        · by_cases hm' : i.val = m
          · have hm0 : m ≠ 0 := by omega
            have hm1 : m ≠ 1 := by omega
            have hm2 : m ≠ 2 := by omega
            have hni0 : ni.val = 0 := by simp [ni, hm', Nat.mod_self]
            have hx01 : x.val = 0 ∨ x.val = 1 := by
              rcases hx with h | h
              · left; rw [h, hpi.1 hni0]
              · right; rw [h, hpi.1 hni0]
            cases hv with
            | inl hvv =>
              rw [hvv] at hvnx ⊢; rw [hpi.1 hni0] at hvnx ⊢
              have hxv : x.val = 1 := by rcases hx01 with h | h; exact absurd (Fin.ext h.symm) hvnx; exact h
              dsimp only; rw [hbase.1]; simp [take0, hm', hm0, hm1, hm2, hxv]
            | inr hvv =>
              rw [hvv] at hvnx ⊢; rw [hpi.1 hni0] at hvnx ⊢
              have hxv : x.val = 0 := by rcases hx01 with h | h; exact h; exact absurd (Fin.ext h.symm) hvnx
              dsimp only; rw [hbase.2.1]; simp [take1, hm', hm0, hm1, hm2, hxv]
          · have hltm : i.val < m := by omega
            have hge3 : 3 ≤ i.val := by omega
            have hni_eq : ni.val = i.val + 1 := by simp [ni, Nat.mod_eq_of_lt (by omega : i.val + 1 < m + 1)]
            have hxab : x.val = 2 * i.val + 1 ∨ x.val = 2 * i.val + 2 := by
              rcases hx with h | h
              · left; rw [h, hpi.2.2.2 (by omega)]; dsimp; omega
              · right; rw [h, hpi.2.2.2 (by omega)]; dsimp; omega
            have hq3 : (⟨2 * (i.val - 1) + 3, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * ni.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hq4 : (⟨2 * (i.val - 1) + 4, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * ni.val, by omega⟩ := Fin.ext (by dsimp; omega)
            cases hv with
            | inl hvv =>
              rw [hvv] at hvnx ⊢; rw [hpi.2.2.2 (by omega)] at hvnx ⊢
              have hxv : x.val = 2 * i.val + 2 := by
                rcases hxab with h | h
                · exact absurd (Fin.ext (by dsimp; omega)) hvnx
                · exact h
              rw [← hq3, (hbase.2.2.2 ⟨i.val - 1, by omega⟩).1]
              simp [ovStar, h0, h1, h2, hm', show i.val - 1 ≠ i.val - 2 by omega, hxv]
            | inr hvv =>
              rw [hvv] at hvnx ⊢; rw [hpi.2.2.2 (by omega)] at hvnx ⊢
              have hxv : x.val = 2 * i.val + 1 := by
                rcases hxab with h | h
                · exact h
                · exact absurd (Fin.ext (by dsimp; omega)) hvnx
              rw [← hq4, (hbase.2.2.2 ⟨i.val - 1, by omega⟩).2]
              simp [ovStar, h0, h1, h2, hm', show i.val - 1 ≠ i.val - 2 by omega, hxv]

-- ============================================================================
-- Section 8: Theorem 5 & Corollary 5.1 — 4-Uniform Telescoping Potential
-- ============================================================================

def set6 {k : Nat} (s : Subset k) (p0 p1 q0 q1 r0 r1 : Fin k) (a b c d e f : Bool) : Subset k :=
  setBit (setBit (setBit (setBit (setBit (setBit s p0 a) p1 b) q0 c) q1 d) r0 e) r1 f

theorem split6_eq {k : Nat} (p0 p1 q0 q1 r0 r1 : Fin k)
    (hp01 : p0 ≠ p1) (hp0q0 : p0 ≠ q0) (hp0q1 : p0 ≠ q1) (hp0r0 : p0 ≠ r0) (hp0r1 : p0 ≠ r1)
    (hp1q0 : p1 ≠ q0) (hp1q1 : p1 ≠ q1) (hp1r0 : p1 ≠ r0) (hp1r1 : p1 ≠ r1)
    (hq01 : q0 ≠ q1) (hq0r0 : q0 ≠ r0) (hq0r1 : q0 ≠ r1)
    (hq1r0 : q1 ≠ r0) (hq1r1 : q1 ≠ r1) (hr01 : r0 ≠ r1)
    (fn : Subset k → Int) :
    sumAll k fn = sumAll k (fun s =>
      if (!s p0) && (!s p1) && (!s q0) && (!s q1) && (!s r0) && (!s r1) then
        sumBool (fun a => sumBool (fun b => sumBool (fun c =>
          sumBool (fun d => sumBool (fun e => sumBool (fun f =>
            fn (set6 s p0 p1 q0 q1 r0 r1 a b c d e f)))))))
      else 0) := by
  have h0 : sumAll k fn = sumAll k (fun s => if true then fn s else 0) := by simp
  rw [h0]
  rw [sumAll_split_step r1 (fun _ => true) fn (fun _ _ => rfl)]
  rw [sumAll_split_step r0 _ _ (by intro s b; simp [setBit_ne _ hr01.symm])]
  rw [sumAll_split_step q1 _ _ (by intro s b; simp [setBit_ne _ hq1r0.symm, setBit_ne _ hq1r1.symm])]
  rw [sumAll_split_step q0 _ _ (by intro s b; simp [setBit_ne _ hq01.symm, setBit_ne _ hq0r0.symm, setBit_ne _ hq0r1.symm])]
  rw [sumAll_split_step p1 _ _ (by intro s b; simp [setBit_ne _ hp1q0.symm, setBit_ne _ hp1q1.symm, setBit_ne _ hp1r0.symm, setBit_ne _ hp1r1.symm])]
  rw [sumAll_split_step p0 _ _ (by intro s b; simp [setBit_ne _ hp01.symm, setBit_ne _ hp0q0.symm, setBit_ne _ hp0q1.symm, setBit_ne _ hp0r0.symm, setBit_ne _ hp0r1.symm])]
  apply sumAll_congr; intro s
  simp only [Bool.and_true, set6, Bool.and_assoc]

def b2i (x : Bool) : Int := if x then 1 else 0
def phi2 (s0 s1 : Int) : Int := if s0 == 0 || (s0 == 1 && s1 == 0) then -1 else 0
def fourCostB (a b c d e f : Bool) : Int :=
  (b2i a + b2i b - 1) + phi2 (b2i c + b2i d) (b2i e + b2i f) - phi2 (b2i a + b2i b) (b2i c + b2i d)

theorem four_unif_fiber_64 (A : Bool → Bool → Bool → Bool → Bool → Bool → Bool)
    (h0 : ∀ a b c d e f, A a b c d e f = true → A true true true true e f = true)
    (h1 : ∀ a b c d e f, A a b c d e f = true → A true true true d true f = true)
    (h2 : ∀ a b c d e f, A a b c d e f = true → A true true true d e true = true)
    (h3 : ∀ a b c d e f, A a b c d e f = true → A true true c true true f = true)
    (h4 : ∀ a b c d e f, A a b c d e f = true → A true true c true e true = true) :
    0 ≤ sumBool (fun a => sumBool (fun b => sumBool (fun c =>
          sumBool (fun d => sumBool (fun e => sumBool (fun f =>
            if A a b c d e f then fourCostB a b c d e f else 0)))))) := by
  let g (a b c d e f : Bool) : Int := if A a b c d e f then fourCostB a b c d e f else 0
  have hge0 : ∀ a b c d e f, fourCostB a b c d e f = 0 → 0 ≤ g a b c d e f := by
    intro a b c d e f h; simp only [g, h, ite_self]; exact Int.le_refl 0
  have hpos : ∀ a b c d e f, fourCostB a b c d e f = 1 →
      0 ≤ g a b c d e f ∧ (A a b c d e f = true → g a b c d e f = 1) := by
    intro a b c d e f h; simp only [g, h]
    cases A a b c d e f <;> simp
  have hneg : ∀ a b c d e f, fourCostB a b c d e f = -1 →
      -1 ≤ g a b c d e f ∧ (A a b c d e f = false → g a b c d e f = 0) := by
    intro a b c d e f h; simp only [g, h]
    cases A a b c d e f <;> simp
  have hslice : ∀ a b c d e f, fourCostB a b c d e f = 0 → g a b c d e f = 0 := by
    intro a b c d e f h; simp only [g, h, ite_self]
  have hsimp :
      sumBool (fun a => sumBool (fun b => sumBool (fun c =>
        sumBool (fun d => sumBool (fun e => sumBool (fun f =>
          if A a b c d e f then fourCostB a b c d e f else 0)))))) =
      (g true true true true false false + g true true true true false true +
       g true true true true true false + g true true true true true true +
       g true true true false false true + g true true true false true false +
       g true true true false true true + g true true false true false true +
       g true true false true true false + g true true false true true true) +
      (g false false false false false false +
       g false false true false false false + g false true true false false false +
       g true false true false false false +
       g false false false true false false + g false true false true false false +
       g true false false true false false +
       g false false false false false true + g false false false false true false +
       g false false false false true true) := by
    change sumBool (fun a => sumBool (fun b => sumBool (fun c =>
      sumBool (fun d => sumBool (fun e => sumBool (fun f => g a b c d e f)))))) = _
    simp only [sumBool,
      hslice false false false true false true (by decide),
      hslice false false false true true false (by decide),
      hslice false false false true true true (by decide),
      hslice false false true false false true (by decide),
      hslice false false true false true false (by decide),
      hslice false false true false true true (by decide),
      hslice false false true true false false (by decide),
      hslice false false true true false true (by decide),
      hslice false false true true true false (by decide),
      hslice false false true true true true (by decide),
      hslice false true false false false false (by decide),
      hslice false true false false false true (by decide),
      hslice false true false false true false (by decide),
      hslice false true false false true true (by decide),
      hslice false true false true false true (by decide),
      hslice false true false true true false (by decide),
      hslice false true false true true true (by decide),
      hslice false true true false false true (by decide),
      hslice false true true false true false (by decide),
      hslice false true true false true true (by decide),
      hslice false true true true false false (by decide),
      hslice false true true true false true (by decide),
      hslice false true true true true false (by decide),
      hslice false true true true true true (by decide),
      hslice true false false false false false (by decide),
      hslice true false false false false true (by decide),
      hslice true false false false true false (by decide),
      hslice true false false false true true (by decide),
      hslice true false false true false true (by decide),
      hslice true false false true true false (by decide),
      hslice true false false true true true (by decide),
      hslice true false true false false true (by decide),
      hslice true false true false true false (by decide),
      hslice true false true false true true (by decide),
      hslice true false true true false false (by decide),
      hslice true false true true false true (by decide),
      hslice true false true true true false (by decide),
      hslice true false true true true true (by decide),
      hslice true true false false false false (by decide),
      hslice true true false false false true (by decide),
      hslice true true false false true false (by decide),
      hslice true true false false true true (by decide),
      hslice true true false true false false (by decide),
      hslice true true true false false false (by decide)]
    simp only [Int.add_zero, Int.zero_add]
    omega
  rw [hsimp]
  -- 10 positive terms
  obtain ⟨pp1, pt1⟩ := hpos true true true true false false (by decide)
  obtain ⟨pp2, pt2⟩ := hpos true true true true false true  (by decide)
  obtain ⟨pp3, pt3⟩ := hpos true true true true true false  (by decide)
  obtain ⟨pp4, pt4⟩ := hpos true true true true true true   (by decide)
  obtain ⟨pp5, pt5⟩ := hpos true true true false false true (by decide)
  obtain ⟨pp6, pt6⟩ := hpos true true true false true false (by decide)
  obtain ⟨pp7, pt7⟩ := hpos true true true false true true  (by decide)
  obtain ⟨pp8, pt8⟩ := hpos true true false true false true (by decide)
  obtain ⟨pp9, pt9⟩ := hpos true true false true true false (by decide)
  obtain ⟨pp10, pt10⟩ := hpos true true false true true true (by decide)
  -- 10 negative terms
  obtain ⟨nn0, nf0⟩ := hneg false false false false false false (by decide)
  obtain ⟨nn1, nf1⟩ := hneg false false true false false false (by decide)
  obtain ⟨nn2, nf2⟩ := hneg false true true false false false (by decide)
  obtain ⟨nn3, nf3⟩ := hneg true false true false false false (by decide)
  obtain ⟨nn4, nf4⟩ := hneg false false false true false false (by decide)
  obtain ⟨nn5, nf5⟩ := hneg false true false true false false (by decide)
  obtain ⟨nn6, nf6⟩ := hneg true false false true false false (by decide)
  obtain ⟨nn7, nf7⟩ := hneg false false false false false true (by decide)
  obtain ⟨nn8, nf8⟩ := hneg false false false false true false (by decide)
  obtain ⟨nn9, nf9⟩ := hneg false false false false true true (by decide)
  cases hA0 : A false false false false false false with
  | true =>
    have a1 := h0 _ _ _ _ _ _ hA0
    have a5 := h1 _ _ _ _ _ _ hA0
    have a6 := h2 _ _ _ _ _ _ hA0
    have a7 := h2 _ _ _ _ _ _ a5
    have a2 := h0 _ _ _ _ _ _ a5
    have a3 := h0 _ _ _ _ _ _ a6
    have a4 := h0 _ _ _ _ _ _ a7
    have a8 := h3 _ _ _ _ _ _ hA0
    have a9 := h4 _ _ _ _ _ _ hA0
    have a10 := h4 _ _ _ _ _ _ a8
    have _ := pt1 a1; have _ := pt2 a3; have _ := pt3 a2; have _ := pt4 a4
    have _ := pt5 a6; have _ := pt6 a5; have _ := pt7 a7; have _ := pt8 a9
    have _ := pt9 a8; have _ := pt10 a10
    omega
  | false =>
    have hz0 := nf0 hA0
    -- Bucket 1: (U0, {a1}, ∅) → (P0, {a1}, V2 ≠ ∅)
    have hb1 : 0 ≤ (g true true true false false true + g true true true false true false + g true true true false true true) +
                   (g false false true false false false + g false true true false false false + g true false true false false false) := by
      by_cases h : A false false true false false false = true ∨ A false true true false false false = true ∨ A true false true false false false = true
      · have t5 : A true true true false false true = true := by rcases h with h | h | h <;> exact h2 _ _ _ _ _ _ h
        have t6 : A true true true false true false = true := by rcases h with h | h | h <;> exact h1 _ _ _ _ _ _ h
        have t7 : A true true true false true true = true := h2 _ _ _ _ _ _ t6
        have _ := pt5 t5; have _ := pt6 t6; have _ := pt7 t7; omega
      · have f1 : A false false true false false false = false := by cases x : A false false true false false false with | false => rfl | true => exact absurd (Or.inl x) h
        have f2 : A false true true false false false = false := by cases x : A false true true false false false with | false => rfl | true => exact absurd (Or.inr (Or.inl x)) h
        have f3 : A true false true false false false = false := by cases x : A true false true false false false with | false => rfl | true => exact absurd (Or.inr (Or.inr x)) h
        have _ := nf1 f1; have _ := nf2 f2; have _ := nf3 f3; omega
    -- Bucket 2: (U0, {b1}, ∅) → (P0, {b1}, V2 ≠ ∅)
    have hb2 : 0 ≤ (g true true false true false true + g true true false true true false + g true true false true true true) +
                   (g false false false true false false + g false true false true false false + g true false false true false false) := by
      by_cases h : A false false false true false false = true ∨ A false true false true false false = true ∨ A true false false true false false = true
      · have t8 : A true true false true false true = true := by rcases h with h | h | h <;> exact h4 _ _ _ _ _ _ h
        have t9 : A true true false true true false = true := by rcases h with h | h | h <;> exact h3 _ _ _ _ _ _ h
        have t10 : A true true false true true true = true := h4 _ _ _ _ _ _ t9
        have _ := pt8 t8; have _ := pt9 t9; have _ := pt10 t10; omega
      · have f4 : A false false false true false false = false := by cases x : A false false false true false false with | false => rfl | true => exact absurd (Or.inl x) h
        have f5 : A false true false true false false = false := by cases x : A false true false true false false with | false => rfl | true => exact absurd (Or.inr (Or.inl x)) h
        have f6 : A true false false true false false = false := by cases x : A true false false true false false with | false => rfl | true => exact absurd (Or.inr (Or.inr x)) h
        have _ := nf4 f4; have _ := nf5 f5; have _ := nf6 f6; omega
    -- Buckets 3, 4, 5: (∅, ∅, V2 ≠ ∅) → (P0, P1, V2)
    have hb3 : 0 ≤ g true true true true false true + g false false false false false true := by
      cases hx : A false false false false false true
      · have _ := nf7 hx; omega
      · have _ := pt2 (h0 _ _ _ _ _ _ hx); omega
    have hb4 : 0 ≤ g true true true true true false + g false false false false true false := by
      cases hx : A false false false false true false
      · have _ := nf8 hx; omega
      · have _ := pt3 (h0 _ _ _ _ _ _ hx); omega
    have hb5 : 0 ≤ g true true true true true true + g false false false false true true := by
      cases hx : A false false false false true true
      · have _ := nf9 hx; omega
      · have _ := pt4 (h0 _ _ _ _ _ _ hx); omega
    omega


def pairCard {k : Nat} (p0 p1 : Fin k) (s : Subset k) : Int :=
  b2i (s p0) + b2i (s p1)

def fourCost {k : Nat} (p0 p1 q0 q1 r0 r1 : Fin k) (s : Subset k) : Int :=
  (pairCard p0 p1 s - 1) +
    phi2 (pairCard q0 q1 s) (pairCard r0 r1 s) -
    phi2 (pairCard p0 p1 s) (pairCard q0 q1 s)

theorem four_unif_fiber_nonneg {k : Nat} (p0 p1 q0 q1 r0 r1 : Fin k)
    (hp01 : p0 ≠ p1) (hp0q0 : p0 ≠ q0) (hp0q1 : p0 ≠ q1) (hp0r0 : p0 ≠ r0) (hp0r1 : p0 ≠ r1)
    (hp1q0 : p1 ≠ q0) (hp1q1 : p1 ≠ q1) (hp1r0 : p1 ≠ r0) (hp1r1 : p1 ≠ r1)
    (hq01 : q0 ≠ q1) (hq0r0 : q0 ≠ r0) (hq0r1 : q0 ≠ r1)
    (hq1r0 : q1 ≠ r0) (hq1r1 : q1 ≠ r1) (hr01 : r0 ≠ r1)
    (A : Subset k → Bool)
    (hcl0 : ∀ s, A s = true → A (unionS s (quadS p0 p1 q0 q1)) = true)
    (hcl1 : ∀ s, A s = true → A (unionS s (quadS p0 p1 q0 r0)) = true)
    (hcl2 : ∀ s, A s = true → A (unionS s (quadS p0 p1 q0 r1)) = true)
    (hcl3 : ∀ s, A s = true → A (unionS s (quadS p0 p1 q1 r0)) = true)
    (hcl4 : ∀ s, A s = true → A (unionS s (quadS p0 p1 q1 r1)) = true) :
    0 ≤ sumAll k (fun s => if A s then fourCost p0 p1 q0 q1 r0 r1 s else 0) := by
  rw [split6_eq p0 p1 q0 q1 r0 r1 hp01 hp0q0 hp0q1 hp0r0 hp0r1 hp1q0 hp1q1 hp1r0 hp1r1 hq01 hq0r0 hq0r1 hq1r0 hq1r1 hr01]
  apply sumAll_nonneg; intro s
  split
  · let AA (a b c d e f : Bool) : Bool := A (set6 s p0 p1 q0 q1 r0 r1 a b c d e f)
    have hget : ∀ a b c d e f,
        set6 s p0 p1 q0 q1 r0 r1 a b c d e f p0 = a ∧
        set6 s p0 p1 q0 q1 r0 r1 a b c d e f p1 = b ∧
        set6 s p0 p1 q0 q1 r0 r1 a b c d e f q0 = c ∧
        set6 s p0 p1 q0 q1 r0 r1 a b c d e f q1 = d ∧
        set6 s p0 p1 q0 q1 r0 r1 a b c d e f r0 = e ∧
        set6 s p0 p1 q0 q1 r0 r1 a b c d e f r1 = f := by
      intro a b c d e f
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [set6, setBit, hp01, hp0q0, hp0q1, hp0r0, hp0r1, hp1q0, hp1q1, hp1r0, hp1r1, hq01, hq0r0, hq0r1, hq1r0, hq1r1, hr01]
    have hnorm : ∀ (u : Subset k) (a b c d e f : Bool),
        u p0 = a → u p1 = b → u q0 = c → u q1 = d → u r0 = e → u r1 = f →
        (∀ i, i ≠ p0 → i ≠ p1 → i ≠ q0 → i ≠ q1 → i ≠ r0 → i ≠ r1 → u i = s i) →
        u = set6 s p0 p1 q0 q1 r0 r1 a b c d e f := by
      intro u a b c d e f g0 g1 g2 g3 g4 g5 gr
      funext i; simp only [set6, setBit]
      by_cases e0 : i = p0
      · rw [e0, ite_eq_right hp0r1, ite_eq_right hp0r0, ite_eq_right hp0q1, ite_eq_right hp0q0, ite_eq_right hp01, ite_eq_left rfl, g0]
      · by_cases e1 : i = p1
        · rw [e1, ite_eq_right hp1r1, ite_eq_right hp1r0, ite_eq_right hp1q1, ite_eq_right hp1q0, ite_eq_left rfl, g1]
        · by_cases e2 : i = q0
          · rw [e2, ite_eq_right hq0r1, ite_eq_right hq0r0, ite_eq_right hq01, ite_eq_left rfl, g2]
          · by_cases e3 : i = q1
            · rw [e3, ite_eq_right hq1r1, ite_eq_right hq1r0, ite_eq_left rfl, g3]
            · by_cases e4 : i = r0
              · rw [e4, ite_eq_right hr01, ite_eq_left rfl, g4]
              · by_cases e5 : i = r1
                · rw [e5, ite_eq_left rfl, g5]
                · rw [ite_eq_right e5, ite_eq_right e4, ite_eq_right e3, ite_eq_right e2, ite_eq_right e1, ite_eq_right e0, gr i e0 e1 e2 e3 e4 e5]
    have hA0 : ∀ a b c d e f, AA a b c d e f = true → AA true true true true e f = true := by
      intro a b c d e f hA
      obtain ⟨_, _, _, _, g4, g5⟩ := hget a b c d e f
      have heq : unionS (set6 s p0 p1 q0 q1 r0 r1 a b c d e f) (quadS p0 p1 q0 q1) = set6 s p0 p1 q0 q1 r0 r1 true true true true e f :=
        hnorm _ _ _ _ _ _ _ (by simp [unionS, quadS]) (by simp [unionS, quadS]) (by simp [unionS, quadS]) (by simp [unionS, quadS])
          (by simp [unionS, quadS, g4, hp0r0.symm, hp1r0.symm, hq0r0.symm, hq1r0.symm])
          (by simp [unionS, quadS, g5, hp0r1.symm, hp1r1.symm, hq0r1.symm, hq1r1.symm])
          (by intro i e0 e1 e2 e3 e4 e5; simp [unionS, quadS, set6, setBit, e0, e1, e2, e3, e4, e5])
      have := hcl0 _ hA; rwa [heq] at this
    have hA1 : ∀ a b c d e f, AA a b c d e f = true → AA true true true d true f = true := by
      intro a b c d e f hA
      obtain ⟨_, _, _, g3, _, g5⟩ := hget a b c d e f
      have heq : unionS (set6 s p0 p1 q0 q1 r0 r1 a b c d e f) (quadS p0 p1 q0 r0) = set6 s p0 p1 q0 q1 r0 r1 true true true d true f :=
        hnorm _ _ _ _ _ _ _ (by simp [unionS, quadS]) (by simp [unionS, quadS]) (by simp [unionS, quadS])
          (by simp [unionS, quadS, g3, hp0q1.symm, hp1q1.symm, hq01.symm, hq1r0])
          (by simp [unionS, quadS])
          (by simp [unionS, quadS, g5, hp0r1.symm, hp1r1.symm, hq0r1.symm, hr01.symm])
          (by intro i e0 e1 e2 e3 e4 e5; simp [unionS, quadS, set6, setBit, e0, e1, e2, e3, e4, e5])
      have := hcl1 _ hA; rwa [heq] at this
    have hA2 : ∀ a b c d e f, AA a b c d e f = true → AA true true true d e true = true := by
      intro a b c d e f hA
      obtain ⟨_, _, _, g3, g4, _⟩ := hget a b c d e f
      have heq : unionS (set6 s p0 p1 q0 q1 r0 r1 a b c d e f) (quadS p0 p1 q0 r1) = set6 s p0 p1 q0 q1 r0 r1 true true true d e true :=
        hnorm _ _ _ _ _ _ _ (by simp [unionS, quadS]) (by simp [unionS, quadS]) (by simp [unionS, quadS])
          (by simp [unionS, quadS, g3, hp0q1.symm, hp1q1.symm, hq01.symm, hq1r1])
          (by simp [unionS, quadS, g4, hp0r0.symm, hp1r0.symm, hq0r0.symm, hr01])
          (by simp [unionS, quadS])
          (by intro i e0 e1 e2 e3 e4 e5; simp [unionS, quadS, set6, setBit, e0, e1, e2, e3, e4, e5])
      have := hcl2 _ hA; rwa [heq] at this
    have hA3 : ∀ a b c d e f, AA a b c d e f = true → AA true true c true true f = true := by
      intro a b c d e f hA
      obtain ⟨_, _, g2, _, _, g5⟩ := hget a b c d e f
      have heq : unionS (set6 s p0 p1 q0 q1 r0 r1 a b c d e f) (quadS p0 p1 q1 r0) = set6 s p0 p1 q0 q1 r0 r1 true true c true true f :=
        hnorm _ _ _ _ _ _ _ (by simp [unionS, quadS]) (by simp [unionS, quadS])
          (by simp [unionS, quadS, g2, hp0q0.symm, hp1q0.symm, hq01, hq0r0])
          (by simp [unionS, quadS]) (by simp [unionS, quadS])
          (by simp [unionS, quadS, g5, hp0r1.symm, hp1r1.symm, hq1r1.symm, hr01.symm])
          (by intro i e0 e1 e2 e3 e4 e5; simp [unionS, quadS, set6, setBit, e0, e1, e2, e3, e4, e5])
      have := hcl3 _ hA; rwa [heq] at this
    have hA4 : ∀ a b c d e f, AA a b c d e f = true → AA true true c true e true = true := by
      intro a b c d e f hA
      obtain ⟨_, _, g2, _, g4, _⟩ := hget a b c d e f
      have heq : unionS (set6 s p0 p1 q0 q1 r0 r1 a b c d e f) (quadS p0 p1 q1 r1) = set6 s p0 p1 q0 q1 r0 r1 true true c true e true :=
        hnorm _ _ _ _ _ _ _ (by simp [unionS, quadS]) (by simp [unionS, quadS])
          (by simp [unionS, quadS, g2, hp0q0.symm, hp1q0.symm, hq01, hq0r1])
          (by simp [unionS, quadS])
          (by simp [unionS, quadS, g4, hp0r0.symm, hp1r0.symm, hq1r0.symm, hr01])
          (by simp [unionS, quadS])
          (by intro i e0 e1 e2 e3 e4 e5; simp [unionS, quadS, set6, setBit, e0, e1, e2, e3, e4, e5])
      have := hcl4 _ hA; rwa [heq] at this
    have hval : ∀ a b c d e f,
        (if A (set6 s p0 p1 q0 q1 r0 r1 a b c d e f) then fourCost p0 p1 q0 q1 r0 r1 (set6 s p0 p1 q0 q1 r0 r1 a b c d e f) else 0) =
        (if AA a b c d e f then fourCostB a b c d e f else 0) := by
      intro a b c d e f; obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hget a b c d e f
      simp [AA, fourCost, pairCard, fourCostB, g0, g1, g2, g3, g4, g5]
    simp only [hval]
    exact four_unif_fiber_64 AA hA0 hA1 hA2 hA3 hA4
  · exact Int.le_refl 0

-- Cyclic 4-uniform family from a cycle of L ≥ 3 pairs with pairwise-disjoint consecutive triples
def edgesOfTriple {k : Nat} (p q r : Fin k × Fin k) : List (Subset k) :=
  [quadS p.1 p.2 q.1 q.2, quadS p.1 p.2 q.1 r.1, quadS p.1 p.2 q.1 r.2,
   quadS p.1 p.2 q.2 r.1, quadS p.1 p.2 q.2 r.2]

def tripleDist {k : Nat} (p q r : Fin k × Fin k) : Prop :=
  p.1 ≠ p.2 ∧ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.1 ≠ r.1 ∧ p.1 ≠ r.2 ∧
  p.2 ≠ q.1 ∧ p.2 ≠ q.2 ∧ p.2 ≠ r.1 ∧ p.2 ≠ r.2 ∧
  q.1 ≠ q.2 ∧ q.1 ≠ r.1 ∧ q.1 ≠ r.2 ∧
  q.2 ≠ r.1 ∧ q.2 ≠ r.2 ∧ r.1 ≠ r.2

def cyclic4Edges {k L : Nat} (hL : 0 < L) (P : Fin L → Fin k × Fin k) : List (Subset k) :=
  (List.finRange L).flatMap fun i =>
    edgesOfTriple (P i) (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩) (P ⟨(i.val + 2) % L, Nat.mod_lt _ hL⟩)

theorem cyclic_four_unif_acfc {k L : Nat} (hL : 0 < L) (P : Fin L → Fin k × Fin k)
    (hdist : ∀ i : Fin L,
      tripleDist (P i) (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩) (P ⟨(i.val + 2) % L, Nat.mod_lt _ hL⟩))
    (w : Fin k → Int) (hw : ValidWeight w)
    (hbal : ∀ s : Subset k,
      sumFin L (fun i => pairCard (P i).1 (P i).2 s - 1) = weightSum w s - (L : Int))
    (hW : totalW w = 2 * (L : Int)) :
    ACFC k (cyclic4Edges hL P) w := by
  refine ⟨hw, fun A hac => ?_⟩
  have hterm : ∀ i : Fin L,
      0 ≤ sumAll k (fun s => if A s then
        fourCost (P i).1 (P i).2
          (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).1 (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).2
          (P ⟨(i.val + 2) % L, Nat.mod_lt _ hL⟩).1 (P ⟨(i.val + 2) % L, Nat.mod_lt _ hL⟩).2 s
        else 0) := by
    intro i
    have d := hdist i
    have hmem : ∀ x, x ∈ edgesOfTriple (P i) (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩)
        (P ⟨(i.val + 2) % L, Nat.mod_lt _ hL⟩) → x ∈ cyclic4Edges hL P := fun x hx =>
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hx⟩
    exact four_unif_fiber_nonneg _ _ _ _ _ _
      d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1
      d.2.2.2.2.2.1 d.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2.1
      d.2.2.2.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2.2.2.2.1
      d.2.2.2.2.2.2.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      A
      (fun s hs => hac s _ (hmem _ (by simp [edgesOfTriple])) hs)
      (fun s hs => hac s _ (hmem _ (by simp [edgesOfTriple])) hs)
      (fun s hs => hac s _ (hmem _ (by simp [edgesOfTriple])) hs)
      (fun s hs => hac s _ (hmem _ (by simp [edgesOfTriple])) hs)
      (fun s hs => hac s _ (hmem _ (by simp [edgesOfTriple])) hs)
  have hsum_nn : 0 ≤ sumFin L (fun i =>
      sumAll k (fun s => if A s then
        fourCost (P i).1 (P i).2
          (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).1 (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).2
          (P ⟨(i.val + 2) % L, Nat.mod_lt _ hL⟩).1 (P ⟨(i.val + 2) % L, Nat.mod_lt _ hL⟩).2 s
        else 0)) := sumFin_nonneg hterm
  rw [← sumAll_swap_fin] at hsum_nn
  have htelescope : ∀ s : Subset k,
      sumFin L (fun i =>
        fourCost (P i).1 (P i).2
          (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).1 (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).2
          (P ⟨(i.val + 2) % L, Nat.mod_lt _ hL⟩).1 (P ⟨(i.val + 2) % L, Nat.mod_lt _ hL⟩).2 s) =
      sumFin L (fun i => pairCard (P i).1 (P i).2 s - 1) := by
    intro s
    simp only [fourCost]
    rw [sumFin_sub, sumFin_add]
    let gn : Nat → Int := fun j =>
      if hj : j < L then
        phi2 (pairCard (P ⟨j, hj⟩).1 (P ⟨j, hj⟩).2 s)
             (pairCard (P ⟨(j + 1) % L, Nat.mod_lt _ hL⟩).1 (P ⟨(j + 1) % L, Nat.mod_lt _ hL⟩).2 s)
      else 0
    have hshift :
        sumFin L (fun i => phi2
          (pairCard (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).1 (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).2 s)
          (pairCard (P ⟨(i.val + 2) % L, Nat.mod_lt _ hL⟩).1 (P ⟨(i.val + 2) % L, Nat.mod_lt _ hL⟩).2 s)) =
        sumFin L (fun i => phi2
          (pairCard (P i).1 (P i).2 s)
          (pairCard (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).1 (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).2 s)) := by
      rw [← foldr_finRange_eq_sumFin, ← foldr_finRange_eq_sumFin]
      have h1 : (List.finRange L).foldr (fun i acc => phi2
          (pairCard (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).1 (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).2 s)
          (pairCard (P ⟨(i.val + 2) % L, Nat.mod_lt _ hL⟩).1 (P ⟨(i.val + 2) % L, Nat.mod_lt _ hL⟩).2 s) + acc) 0 =
          (List.range L).foldr (fun j acc => gn ((j + 1) % L) + acc) 0 := by
        rw [← map_finRange_val L, List.foldr_map]
        congr 1; funext i acc
        have hmod : ((i.val + 1) % L + 1) % L = (i.val + 2) % L := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        have hf : (⟨((i.val + 1) % L + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨(i.val + 2) % L, Nat.mod_lt _ hL⟩ :=
          Fin.ext hmod
        simp only [gn, Nat.mod_lt _ hL, dite_true, hf]
      have h2 : (List.finRange L).foldr (fun i acc => phi2
          (pairCard (P i).1 (P i).2 s)
          (pairCard (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).1 (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).2 s) + acc) 0 =
          (List.range L).foldr (fun j acc => gn j + acc) 0 := by
        rw [← map_finRange_val L, List.foldr_map]
        congr 1; funext i acc; simp only [gn, i.isLt, dite_true]
      rw [h1, h2]; exact foldr_shift_mod L hL gn
    rw [hshift]; omega
  have hsum_eq : 2 * sumAll k (fun s => sumFin L (fun i => if A s then
      fourCost (P i).1 (P i).2
        (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).1 (P ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩).2
        (P ⟨(i.val + 2) % L, Nat.mod_lt _ hL⟩).1 (P ⟨(i.val + 2) % L, Nat.mod_lt _ hL⟩).2 s
      else 0)) = familyVal w A := by
    rw [← sumAll_mul]; simp only [familyVal, valW, hW]; apply sumAll_congr; intro s
    cases hAs : A s
    · simp [sumFin_zero]
    · simp only [ite_true, htelescope s, hbal s]
      rw [Int.mul_sub]
  omega

-- Theorem 5(1): D_m^(4) (all m ≥ 3) is uniform AC-FC
theorem pairCm3_tripleDist (m : Nat) (hm : m ≥ 3) (i : Fin m) :
    tripleDist (pairCm3 m i)
      (pairCm3 m ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)
      (pairCm3 m ⟨(i.val + 2) % m, Nat.mod_lt _ (by omega)⟩) := by
  have hi := i.isLt
  have h01 : i.val ≠ (i.val + 1) % m := by
    by_cases h : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [show i.val + 1 = m by omega, Nat.mod_self]; omega
  have h02 : i.val ≠ (i.val + 2) % m := by
    by_cases h : i.val + 2 < m
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [show (i.val + 2) % m = i.val + 2 - m by
          rw [show i.val + 2 = (i.val + 2 - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega]; omega
  have h12 : (i.val + 1) % m ≠ (i.val + 2) % m := by
    by_cases h1 : i.val + 1 < m
    · by_cases h2 : i.val + 2 < m
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
      · rw [Nat.mod_eq_of_lt h1, show i.val + 2 = m by omega, Nat.mod_self]; omega
    · rw [show i.val + 1 = m by omega, Nat.mod_self,
          show i.val + 2 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> have hv := congrArg Fin.val h <;> simp only [pairCm3] at hv <;> omega

def Dm4 (m : Nat) (hm : m ≥ 3) : List (Subset (2 * m)) :=
  cyclic4Edges (by omega) (pairCm3 m)

theorem Dm4_is_ACFC (m : Nat) (hm : m ≥ 3) :
    ACFC (2 * m) (Dm4 m hm) (fun _ => 1) := by
  apply cyclic_four_unif_acfc (by omega) (pairCm3 m) (pairCm3_tripleDist m hm) (fun _ => 1)
    ⟨fun _ => Int.le_of_lt Int.zero_lt_one, by rw [totalW_const_one]; exact Int.ofNat_lt.mpr (by omega : 0 < 2 * m)⟩
  · intro s
    rw [show sumFin m (fun i => pairCard (pairCm3 m i).1 (pairCm3 m i).2 s - 1) =
            sumFin m (fun i => pairCard (pairCm3 m i).1 (pairCm3 m i).2 s) - (m : Int) * 1 from sumFin_sub_const m _ 1]
    have hwp : sumFin m (fun i => pairCard (pairCm3 m i).1 (pairCm3 m i).2 s) = weightSum (fun _ => 1) s := by
      simp only [pairCard, b2i]; exact weightSum_pairs_2m m s
    rw [hwp]; omega
  · rw [totalW_const_one]; omega

-- Theorem 5(2): Weight uniqueness of D_m^(4) via direct reduction to C_m^(3)!
theorem Dm4_mem_iff {m : Nat} (hm : m ≥ 3) (b : Subset (2 * m)) :
    b ∈ Dm4 m hm ↔ ∃ i : Fin m,
      let q := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      let r := ⟨(i.val + 2) % m, Nat.mod_lt _ (by omega)⟩
      b ∈ edgesOfTriple (pairCm3 m i) (pairCm3 m q) (pairCm3 m r) := by
  simp only [Dm4, cyclic4Edges, List.mem_flatMap, List.mem_finRange, true_and]

theorem isIndep_Dm4_of_isIndep_Cm3 {m : Nat} (hm : m ≥ 3) {T : Subset (2 * m)}
    (hT : IsIndep (Cm3 m (by omega)) T) : IsIndep (Dm4 m hm) T := by
  intro b hb
  obtain ⟨i, hbi⟩ := (Dm4_mem_iff hm b).mp hb
  let q : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  have h1 : IsIndep (Cm3 m (by omega)) T := hT
  have hq1 := h1 (tripleS (pairCm3 m i).1 (pairCm3 m i).2 (pairCm3 m q).1)
    ((Cm3_mem_iff (by omega) _).mpr ⟨i, Or.inl rfl⟩)
  have hq2 := h1 (tripleS (pairCm3 m i).1 (pairCm3 m i).2 (pairCm3 m q).2)
    ((Cm3_mem_iff (by omega) _).mpr ⟨i, Or.inr rfl⟩)
  simp only [edgesOfTriple, List.mem_cons, List.not_mem_nil, or_false] at hbi
  rcases hbi with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨v, hv, hvf⟩ := hq1
    refine ⟨v, ?_, hvf⟩
    simp only [tripleS, quadS, decide_eq_true_eq, Bool.or_eq_true] at hv ⊢
    rcases hv with (rfl | rfl) | rfl
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inr rfl)
  · obtain ⟨v, hv, hvf⟩ := hq1
    refine ⟨v, ?_, hvf⟩
    simp only [tripleS, quadS, decide_eq_true_eq, Bool.or_eq_true] at hv ⊢
    rcases hv with (rfl | rfl) | rfl
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inr rfl)
  · obtain ⟨v, hv, hvf⟩ := hq1
    refine ⟨v, ?_, hvf⟩
    simp only [tripleS, quadS, decide_eq_true_eq, Bool.or_eq_true] at hv ⊢
    rcases hv with (rfl | rfl) | rfl
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inr rfl)
  · obtain ⟨v, hv, hvf⟩ := hq2
    refine ⟨v, ?_, hvf⟩
    simp only [tripleS, quadS, decide_eq_true_eq, Bool.or_eq_true] at hv ⊢
    rcases hv with (rfl | rfl) | rfl
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inr rfl)
  · obtain ⟨v, hv, hvf⟩ := hq2
    refine ⟨v, ?_, hvf⟩
    simp only [tripleS, quadS, decide_eq_true_eq, Bool.or_eq_true] at hv ⊢
    rcases hv with (rfl | rfl) | rfl
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inr rfl)

theorem Dm4_weight_unique_of_indep (m : Nat) (hm : m ≥ 3) (w : Fin (2 * m) → Int)
    (hind : ∀ T, IsIndep (Dm4 m hm) T → 2 * weightSum w T ≤ totalW w) :
    ∀ v : Fin (2 * m), 2 * (m : Int) * w v = totalW w :=
  Cm3_weight_unique_of_indep m (by omega) w (fun _ hT => hind _ (isIndep_Dm4_of_isIndep_Cm3 hm hT))

theorem Dm4_weight_unique (m : Nat) (hm : m ≥ 3) (w : Fin (2 * m) → Int)
    (h : ACFC (2 * m) (Dm4 m hm) w) :
    ∀ v : Fin (2 * m), 2 * (m : Int) * w v = totalW w :=
  Dm4_weight_unique_of_indep m hm w (fun _ hT => indep_set_bound h hT)

-- Theorem 5(2): Universal AC-FC edge-minimality of D_m^(4) (all m ≥ 3)
theorem Dm4_edge_minimal (m : Nat) (hm : m ≥ 3) (e : Subset (2 * m)) (he : e ∈ Dm4 m hm)
    (w : Fin (2 * m) → Int) : ¬ ACFC (2 * m) (removeEdge (Dm4 m hm) e) w := by
  intro hac
  have huniq := Dm4_weight_unique_of_indep m hm w
    (fun _ hT => indep_set_bound hac (isIndep_removeEdge_of_isIndep hT))
  obtain ⟨i, hei⟩ := (Dm4_mem_iff hm e).mp he
  let q : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let r : Fin m := ⟨(i.val + 2) % m, Nat.mod_lt _ (by omega)⟩
  have td := pairCm3_tripleDist m hm i
  have hqi : q ≠ i := fun hc => by
    have hv := congrArg Fin.val hc; simp only [q] at hv
    by_cases h : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h] at hv; omega
    · rw [show i.val + 1 = m by omega, Nat.mod_self] at hv; omega
  have hri : r ≠ i := fun hc => by
    have hv := congrArg Fin.val hc; simp only [r] at hv
    by_cases h : i.val + 2 < m
    · rw [Nat.mod_eq_of_lt h] at hv; omega
    · rw [show (i.val + 2) % m = i.val + 2 - m by
          rw [show i.val + 2 = (i.val + 2 - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega] at hv; omega
  have hrq : r ≠ q := fun hc => by
    have hv := congrArg Fin.val hc; simp only [q, r] at hv
    by_cases h1 : i.val + 1 < m
    · by_cases h2 : i.val + 2 < m
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
      · rw [Nat.mod_eq_of_lt h1, show i.val + 2 = m by omega, Nat.mod_self] at hv; omega
    · rw [show i.val + 1 = m by omega, Nat.mod_self,
          show i.val + 2 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hcontra : ∀ (Tstar : Subset (2 * m)),
      IsIndep (removeEdge (Dm4 m hm) e) Tstar →
      cardS Tstar = (m : Int) + 1 → False := by
    intro Tstar hTind hcard
    have hw_T : 2 * (m : Int) * weightSum w Tstar = cardS Tstar * totalW w := by
      have : 2 * (m : Int) * weightSum w Tstar = sumFin (2 * m) (fun v => if Tstar v then totalW w else 0) := by
        simp only [weightSum]; rw [← sumFin_mul]; apply sumFin_congr; intro v
        cases Tstar v <;> simp [huniq v]
      rw [this]; simp only [cardS, weightSum]
      have haux : ∀ (n : Nat) (f : Fin n → Bool) (c : Int),
          sumFin n (fun v => if f v then c else 0) = sumFin n (fun v => if f v then (1 : Int) else 0) * c := by
        intro n f c; induction n with
        | zero => simp [sumFin]
        | succ n ih => simp only [sumFin, ih (fun i => f i.castSucc), Int.add_mul]; cases f (Fin.last n) <;> simp
      exact haux (2 * m) Tstar (totalW w)
    have hb := indep_set_bound hac hTind
    have hb' : 2 * (2 * (m : Int) * weightSum w Tstar) ≤ 2 * (m : Int) * totalW w := by
      have := Int.mul_le_mul_of_nonneg_left hb (by omega : (0 : Int) ≤ 2 * (m : Int))
      rw [show 2 * (m : Int) * (2 * weightSum w Tstar) = 2 * (2 * (m : Int) * weightSum w Tstar) by
          rw [← Int.mul_assoc, Int.mul_comm (2 * (m : Int)) 2, Int.mul_assoc]] at this
      exact this
    rw [hw_T, hcard] at hb'
    have hexp : 2 * (((m : Int) + 1) * totalW w) = 2 * (m : Int) * totalW w + 2 * totalW w := by
      rw [Int.add_mul, Int.one_mul, Int.mul_add, ← Int.mul_assoc]
    rw [hexp] at hb'; have := hac.1.2; omega
  have hq_succ : ∀ (j : Fin m), j = i → (⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = q :=
    fun j hj => Fin.ext (by rw [hj])
  have hr_succ : ∀ (j : Fin m), j = i → (⟨(j.val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = r :=
    fun j hj => Fin.ext (by rw [hj])
  have hq_succ_q : ∀ (j : Fin m), j = q → (⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = r :=
    fun j hj => Fin.ext (by
      have hv := congrArg Fin.val hj; simp only [q, r] at hv ⊢
      rw [hv, Nat.mod_add_mod, Nat.add_assoc])
  simp only [edgesOfTriple, List.mem_cons, List.not_mem_nil, or_false] at hei
  -- Helper: any Type 2 edge e = P_i ∪ {x, y} with x ∈ P_q, y ∈ P_r
  have htype2 : ∀ (x y : Fin (2 * m)),
      (x = (pairCm3 m q).1 ∨ x = (pairCm3 m q).2) →
      (y = (pairCm3 m r).1 ∨ y = (pairCm3 m r).2) →
      e = quadS (pairCm3 m i).1 (pairCm3 m i).2 x y → False := by
    intro x y hx hy he_eq
    let Tstar : Subset (2 * m) := fun v =>
      let idx : Fin m := ⟨v.val / 2, by omega⟩
      decide (idx = i) || decide (v = x) || decide (v = y) ||
      (decide (idx ≠ q) && decide (idx ≠ r) && decide (v.val % 2 = 0))
    have hx_div : x.val / 2 = q.val := by rcases hx with h | h <;> (rw [h]; simp only [pairCm3]; omega)
    have hy_div : y.val / 2 = r.val := by rcases hy with h | h <;> (rw [h]; simp only [pairCm3]; omega)
    have hmiss_q : ∀ v : Fin (2 * m), v.val / 2 = q.val → v ≠ x → Tstar v = false := by
      intro v hd hnx
      have hidx : (⟨v.val / 2, by omega⟩ : Fin m) = q := Fin.ext hd
      have hny : v ≠ y := fun hc => by
        have := congrArg (fun z : Fin (2 * m) => z.val / 2) hc
        rw [hd, hy_div] at this; exact hrq (Fin.ext this.symm)
      simp [Tstar, hidx, hqi, hnx, hny]
    have hmiss_r : ∀ v : Fin (2 * m), v.val / 2 = r.val → v ≠ y → Tstar v = false := by
      intro v hd hny
      have hidx : (⟨v.val / 2, by omega⟩ : Fin m) = r := Fin.ext hd
      have hnx : v ≠ x := fun hc => by
        have := congrArg (fun z : Fin (2 * m) => z.val / 2) hc
        rw [hd, hx_div] at this; exact hrq (Fin.ext this)
      simp [Tstar, hidx, hri, hnx, hny]
    have hq_miss : ∃ v : Fin (2 * m), (v = (pairCm3 m q).1 ∨ v = (pairCm3 m q).2) ∧ Tstar v = false := by
      rcases hx with hx1 | hx2
      · exact ⟨(pairCm3 m q).2, Or.inr rfl, hmiss_q _ (by simp only [pairCm3]; omega) (by rw [hx1]; exact td.2.2.2.2.2.2.2.2.2.1.symm)⟩
      · exact ⟨(pairCm3 m q).1, Or.inl rfl, hmiss_q _ (by simp [pairCm3]) (by rw [hx2]; exact td.2.2.2.2.2.2.2.2.2.1)⟩
    have hr_miss : ∃ v : Fin (2 * m), (v = (pairCm3 m r).1 ∨ v = (pairCm3 m r).2) ∧ Tstar v = false := by
      rcases hy with hy1 | hy2
      · exact ⟨(pairCm3 m r).2, Or.inr rfl, hmiss_r _ (by simp only [pairCm3]; omega) (by rw [hy1]; exact td.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm)⟩
      · exact ⟨(pairCm3 m r).1, Or.inl rfl, hmiss_r _ (by simp [pairCm3]) (by rw [hy2]; exact td.2.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
    apply hcontra Tstar
    · intro b hb
      have ⟨hb_in, hb_ne_b⟩ := List.mem_filter.mp hb
      have hb_ne : b ≠ e := fun h => by have := (eqS_iff b e).mpr h; simp [this] at hb_ne_b
      obtain ⟨j, hbj⟩ := (Dm4_mem_iff hm b).mp hb_in
      simp only [edgesOfTriple, List.mem_cons, List.not_mem_nil, or_false] at hbj
      by_cases hji : j = i
      · have hqj := hq_succ j hji
        have hrj := hr_succ j hji
        obtain ⟨vq, hvq, hvqf⟩ := hq_miss
        obtain ⟨vr, hvr, hvrf⟩ := hr_miss
        rcases hbj with h | h | h | h | h
        · rcases hvq with hvv | hvv <;>
          · exact ⟨vq, by rw [h, hqj, hvv]; simp [quadS], hvqf⟩
        · by_cases hx1 : x = (pairCm3 m q).1 <;> by_cases hy1 : y = (pairCm3 m r).1
          · exact absurd (by rw [h, hji, he_eq, hx1, hy1]) hb_ne
          · exact ⟨(pairCm3 m r).1, by rw [h, hrj]; simp [quadS], hmiss_r _ (by simp [pairCm3]) (Ne.symm hy1)⟩
          · exact ⟨(pairCm3 m q).1, by rw [h, hqj]; simp [quadS], hmiss_q _ (by simp [pairCm3]) (Ne.symm hx1)⟩
          · exact ⟨(pairCm3 m q).1, by rw [h, hqj]; simp [quadS], hmiss_q _ (by simp [pairCm3]) (Ne.symm hx1)⟩
        · by_cases hx1 : x = (pairCm3 m q).1 <;> by_cases hy2 : y = (pairCm3 m r).2
          · exact absurd (by rw [h, hji, he_eq, hx1, hy2]) hb_ne
          · exact ⟨(pairCm3 m r).2, by rw [h, hrj]; simp [quadS], hmiss_r _ (by simp only [pairCm3]; omega) (Ne.symm hy2)⟩
          · exact ⟨(pairCm3 m q).1, by rw [h, hqj]; simp [quadS], hmiss_q _ (by simp [pairCm3]) (Ne.symm hx1)⟩
          · exact ⟨(pairCm3 m q).1, by rw [h, hqj]; simp [quadS], hmiss_q _ (by simp [pairCm3]) (Ne.symm hx1)⟩
        · by_cases hx2 : x = (pairCm3 m q).2 <;> by_cases hy1 : y = (pairCm3 m r).1
          · exact absurd (by rw [h, hji, he_eq, hx2, hy1]) hb_ne
          · exact ⟨(pairCm3 m r).1, by rw [h, hrj]; simp [quadS], hmiss_r _ (by simp [pairCm3]) (Ne.symm hy1)⟩
          · exact ⟨(pairCm3 m q).2, by rw [h, hqj]; simp [quadS], hmiss_q _ (by simp only [pairCm3]; omega) (Ne.symm hx2)⟩
          · exact ⟨(pairCm3 m q).2, by rw [h, hqj]; simp [quadS], hmiss_q _ (by simp only [pairCm3]; omega) (Ne.symm hx2)⟩
        · by_cases hx2 : x = (pairCm3 m q).2 <;> by_cases hy2 : y = (pairCm3 m r).2
          · exact absurd (by rw [h, hji, he_eq, hx2, hy2]) hb_ne
          · exact ⟨(pairCm3 m r).2, by rw [h, hrj]; simp [quadS], hmiss_r _ (by simp only [pairCm3]; omega) (Ne.symm hy2)⟩
          · exact ⟨(pairCm3 m q).2, by rw [h, hqj]; simp [quadS], hmiss_q _ (by simp only [pairCm3]; omega) (Ne.symm hx2)⟩
          · exact ⟨(pairCm3 m q).2, by rw [h, hqj]; simp [quadS], hmiss_q _ (by simp only [pairCm3]; omega) (Ne.symm hx2)⟩
      · by_cases hjq : j = q
        · obtain ⟨vq, hvq, hvqf⟩ := hq_miss
          rcases hvq with hvv | hvv <;>
            exact ⟨vq, by rcases hbj with h | h | h | h | h <;> (rw [h, hjq, hvv]; simp [quadS]), hvqf⟩
        · by_cases hjr : j = r
          · obtain ⟨vr, hvr, hvrf⟩ := hr_miss
            rcases hvr with hvv | hvv <;>
              exact ⟨vr, by rcases hbj with h | h | h | h | h <;> (rw [h, hjr, hvv]; simp [quadS]), hvrf⟩
          · have hidx : (⟨(pairCm3 m j).2.val / 2, by omega⟩ : Fin m) = j := Fin.ext (by simp only [pairCm3]; omega)
            have hnx : (pairCm3 m j).2 ≠ x := fun hc => by
              have := congrArg (fun z : Fin (2 * m) => z.val / 2) hc
              simp only [pairCm3] at this; rw [hx_div] at this; exact hjq (Fin.ext (by omega))
            have hny : (pairCm3 m j).2 ≠ y := fun hc => by
              have := congrArg (fun z : Fin (2 * m) => z.val / 2) hc
              simp only [pairCm3] at this; rw [hy_div] at this; exact hjr (Fin.ext (by omega))
            have hm2 : (pairCm3 m j).2.val % 2 ≠ 0 := by simp only [pairCm3]; omega
            exact ⟨(pairCm3 m j).2, by rcases hbj with h | h | h | h | h <;> (rw [h]; simp [quadS]),
              by simp [Tstar, hidx, hji, hnx, hny, hm2]⟩
    · simp only [cardS, weightSum, sumFin_pairs_2m]
      have hterm : sumFin m (fun j =>
          (if Tstar ⟨2 * j.val, by omega⟩ then (1 : Int) else 0) +
          (if Tstar ⟨2 * j.val + 1, by omega⟩ then 1 else 0)) =
          sumFin m (fun j => (1 : Int) + if j = i then 1 else 0) := by
        apply sumFin_congr; intro j
        have hidx0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        have hidx1 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        by_cases hji : j = i
        · have t0 : Tstar ⟨2 * j.val, by omega⟩ = true := by dsimp only [Tstar]; rw [hidx0]; simp [hji]
          have t1 : Tstar ⟨2 * j.val + 1, by omega⟩ = true := by dsimp only [Tstar]; rw [hidx1]; simp [hji]
          rw [t0, t1]; simp [hji]
        · by_cases hjq : j = q
          · rcases hx with hx1 | hx2
            · have t0 : Tstar ⟨2 * j.val, by omega⟩ = true := by
                have heq : (⟨2 * j.val, by omega⟩ : Fin (2 * m)) = x := Fin.ext (by dsimp; rw [hx1, hjq]; simp [pairCm3])
                simp [Tstar, heq]
              have t1 : Tstar ⟨2 * j.val + 1, by omega⟩ = false :=
                hmiss_q _ (by dsimp; rw [hjq]; omega) (by intro hc; have := congrArg Fin.val hc; simp [hx1, pairCm3, hjq] at this)
              simp [t0, t1, hji]
            · have t0 : Tstar ⟨2 * j.val, by omega⟩ = false :=
                hmiss_q _ (by dsimp; rw [hjq]; omega) (by intro hc; have := congrArg Fin.val hc; simp [hx2, pairCm3, hjq] at this)
              have t1 : Tstar ⟨2 * j.val + 1, by omega⟩ = true := by
                have heq : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) = x := Fin.ext (by dsimp; rw [hx2, hjq]; simp [pairCm3])
                simp [Tstar, heq]
              simp [t0, t1, hji]
          · by_cases hjr : j = r
            · rcases hy with hy1 | hy2
              · have t0 : Tstar ⟨2 * j.val, by omega⟩ = true := by
                  have heq : (⟨2 * j.val, by omega⟩ : Fin (2 * m)) = y := Fin.ext (by dsimp; rw [hy1, hjr]; simp [pairCm3])
                  simp [Tstar, heq]
                have t1 : Tstar ⟨2 * j.val + 1, by omega⟩ = false :=
                  hmiss_r _ (by dsimp; rw [hjr]; omega) (by intro hc; have := congrArg Fin.val hc; simp [hy1, pairCm3, hjr] at this)
                simp [t0, t1, hji]
              · have t0 : Tstar ⟨2 * j.val, by omega⟩ = false :=
                  hmiss_r _ (by dsimp; rw [hjr]; omega) (by intro hc; have := congrArg Fin.val hc; simp [hy2, pairCm3, hjr] at this)
                have t1 : Tstar ⟨2 * j.val + 1, by omega⟩ = true := by
                  have heq : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) = y := Fin.ext (by dsimp; rw [hy2, hjr]; simp [pairCm3])
                  simp [Tstar, heq]
                simp [t0, t1, hji]
            · have hnx1 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) ≠ x := fun hc => by
                have := congrArg (fun z : Fin (2 * m) => z.val / 2) hc; dsimp at this; rw [hx_div] at this; exact hjq (Fin.ext (by omega))
              have hny1 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) ≠ y := fun hc => by
                have := congrArg (fun z : Fin (2 * m) => z.val / 2) hc; dsimp at this; rw [hy_div] at this; exact hjr (Fin.ext (by omega))
              have t0 : Tstar ⟨2 * j.val, by omega⟩ = true := by simp [Tstar, hjq, hjr]
              have t1 : Tstar ⟨2 * j.val + 1, by omega⟩ = false := by simp [Tstar, hidx1, hji, hnx1, hny1]
              simp [t0, t1, hji]
      rw [hterm, sumFin_add, sumFin_single]
      change totalW (fun _ : Fin m => (1 : Int)) + 1 = (m : Int) + 1
      rw [totalW_const_one]
  rcases hei with he1 | he2 | he3 | he4 | he5
  · -- Type 1: e = P_i ∪ P_q. T1* = P_i ∪ P_q ∪ {2j : j ∉ {i, q, r}} (size m + 1)
    let T1 : Subset (2 * m) := fun v =>
      let idx : Fin m := ⟨v.val / 2, by omega⟩
      decide (idx = i) || decide (idx = q) || (decide (idx ≠ r) && decide (v.val % 2 = 0))
    have hmiss_r : ∀ v : Fin (2 * m), v.val / 2 = r.val → T1 v = false := by
      intro v hd; have hidx : (⟨v.val / 2, by omega⟩ : Fin m) = r := Fin.ext hd
      simp [T1, hidx, hri, hrq]
    apply hcontra T1
    · intro b hb
      have ⟨hb_in, hb_ne_b⟩ := List.mem_filter.mp hb
      have hb_ne : b ≠ e := fun h => by have := (eqS_iff b e).mpr h; simp [this] at hb_ne_b
      obtain ⟨j, hbj⟩ := (Dm4_mem_iff hm b).mp hb_in
      simp only [edgesOfTriple, List.mem_cons, List.not_mem_nil, or_false] at hbj
      by_cases hji : j = i
      · have hrj := hr_succ j hji
        rcases hbj with h | h | h | h | h
        · exact absurd (by rw [h, hji, he1]) hb_ne
        · exact ⟨(pairCm3 m r).1, by rw [h, hrj]; simp [quadS], hmiss_r _ (by simp [pairCm3])⟩
        · exact ⟨(pairCm3 m r).2, by rw [h, hrj]; simp [quadS], hmiss_r _ (by simp only [pairCm3]; omega)⟩
        · exact ⟨(pairCm3 m r).1, by rw [h, hrj]; simp [quadS], hmiss_r _ (by simp [pairCm3])⟩
        · exact ⟨(pairCm3 m r).2, by rw [h, hrj]; simp [quadS], hmiss_r _ (by simp only [pairCm3]; omega)⟩
      · by_cases hjq : j = q
        · have hrj := hq_succ_q j hjq
          rcases hbj with h | h | h | h | h
          · exact ⟨(pairCm3 m r).1, by rw [h, hrj]; simp [quadS], hmiss_r _ (by simp [pairCm3])⟩
          · exact ⟨(pairCm3 m r).1, by rw [h, hrj]; simp [quadS], hmiss_r _ (by simp [pairCm3])⟩
          · exact ⟨(pairCm3 m r).1, by rw [h, hrj]; simp [quadS], hmiss_r _ (by simp [pairCm3])⟩
          · exact ⟨(pairCm3 m r).2, by rw [h, hrj]; simp [quadS], hmiss_r _ (by simp only [pairCm3]; omega)⟩
          · exact ⟨(pairCm3 m r).2, by rw [h, hrj]; simp [quadS], hmiss_r _ (by simp only [pairCm3]; omega)⟩
        · have hidx : (⟨(pairCm3 m j).2.val / 2, by omega⟩ : Fin m) = j := Fin.ext (by simp only [pairCm3]; omega)
          have hm2 : (pairCm3 m j).2.val % 2 ≠ 0 := by simp only [pairCm3]; omega
          exact ⟨(pairCm3 m j).2, by rcases hbj with h | h | h | h | h <;> (rw [h]; simp [quadS]),
            by simp [T1, hidx, hji, hjq, hm2]⟩
    · simp only [cardS, weightSum, sumFin_pairs_2m]
      have hterm : sumFin m (fun j =>
          (if T1 ⟨2 * j.val, by omega⟩ then (1 : Int) else 0) +
          (if T1 ⟨2 * j.val + 1, by omega⟩ then 1 else 0)) =
          sumFin m (fun j => (1 : Int) + (if j = i then 1 else 0) + (if j = q then 1 else 0) - (if j = r then 1 else 0)) := by
        apply sumFin_congr; intro j
        have hidx0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        have hidx1 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        by_cases hji : j = i
        · have h0 : T1 ⟨2 * j.val, by omega⟩ = true := by dsimp only [T1]; rw [hidx0]; simp [hji]
          have h1 : T1 ⟨2 * j.val + 1, by omega⟩ = true := by dsimp only [T1]; rw [hidx1]; simp [hji]
          rw [h0, h1]; simp [hji, hqi.symm, hri.symm]
        · by_cases hjq : j = q
          · have h0 : T1 ⟨2 * j.val, by omega⟩ = true := by dsimp only [T1]; rw [hidx0]; simp [hjq]
            have h1 : T1 ⟨2 * j.val + 1, by omega⟩ = true := by dsimp only [T1]; rw [hidx1]; simp [hjq]
            rw [h0, h1]; simp [hjq, hqi, hrq.symm]
          · by_cases hjr : j = r
            · have h0 : T1 ⟨2 * j.val, by omega⟩ = false := by dsimp only [T1]; rw [hidx0]; simp [hjr, hri, hrq]
              have h1 : T1 ⟨2 * j.val + 1, by omega⟩ = false := by dsimp only [T1]; rw [hidx1]; simp [hjr, hri, hrq]
              rw [h0, h1]; simp [hjr, hri, hrq]
            · have h0 : T1 ⟨2 * j.val, by omega⟩ = true := by dsimp only [T1]; rw [hidx0]; simp [hjr]
              have h1 : T1 ⟨2 * j.val + 1, by omega⟩ = false := by dsimp only [T1]; rw [hidx1]; simp [hji, hjq]
              simp [h0, h1, hji, hjq, hjr]
      rw [hterm, sumFin_sub, sumFin_add, sumFin_add, sumFin_single, sumFin_single, sumFin_single]
      change totalW (fun _ : Fin m => (1 : Int)) + 1 + 1 - 1 = (m : Int) + 1
      rw [totalW_const_one]; omega
  · exact htype2 (pairCm3 m q).1 (pairCm3 m r).1 (Or.inl rfl) (Or.inl rfl) he2
  · exact htype2 (pairCm3 m q).1 (pairCm3 m r).2 (Or.inl rfl) (Or.inr rfl) he3
  · exact htype2 (pairCm3 m q).2 (pairCm3 m r).1 (Or.inr rfl) (Or.inl rfl) he4
  · exact htype2 (pairCm3 m q).2 (pairCm3 m r).2 (Or.inr rfl) (Or.inr rfl) he5

-- Corollary 5.1: Pinched odd-vertex 4-uniform family P_{2m+1}^(4) (all m ≥ 5)
def pairPodd4 (m : Nat) (hm : m ≥ 5) (i : Fin (m + 1)) : Fin (2 * m + 1) × Fin (2 * m + 1) :=
  if h0 : i.val = 0 then (⟨0, by omega⟩, ⟨1, by omega⟩)
  else if h1 : i.val = 1 then (⟨3, by omega⟩, ⟨4, by omega⟩)
  else if h2 : i.val = 2 then (⟨5, by omega⟩, ⟨6, by omega⟩)
  else if h3 : i.val = 3 then (⟨0, by omega⟩, ⟨2, by omega⟩)
  else (⟨2 * i.val - 1, by omega⟩, ⟨2 * i.val, by omega⟩)

theorem pairPodd4_tripleDist (m : Nat) (hm : m ≥ 5) (i : Fin (m + 1)) :
    tripleDist (pairPodd4 m hm i)
      (pairPodd4 m hm ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩)
      (pairPodd4 m hm ⟨(i.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩) := by
  let q : Fin (m + 1) := ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩
  let r : Fin (m + 1) := ⟨(i.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩
  have hval : ∀ j : Fin (m + 1),
      (pairPodd4 m hm j).1.val = (if j.val = 0 then 0 else if j.val = 1 then 3 else if j.val = 2 then 5 else if j.val = 3 then 0 else 2 * j.val - 1) ∧
      (pairPodd4 m hm j).2.val = (if j.val = 0 then 1 else if j.val = 1 then 4 else if j.val = 2 then 6 else if j.val = 3 then 2 else 2 * j.val) := by
    intro j; simp only [pairPodd4]
    by_cases h0 : j.val = 0
    · simp [h0]
    · by_cases h1 : j.val = 1
      · simp [h1]
      · by_cases h2 : j.val = 2
        · simp [h2]
        · by_cases h3 : j.val = 3
          · simp [h3]
          · simp [h0, h1, h2, h3]
  have hdisj : (pairPodd4 m hm i).1.val ≠ (pairPodd4 m hm i).2.val ∧
      (pairPodd4 m hm i).1.val ≠ (pairPodd4 m hm q).1.val ∧ (pairPodd4 m hm i).1.val ≠ (pairPodd4 m hm q).2.val ∧
      (pairPodd4 m hm i).1.val ≠ (pairPodd4 m hm r).1.val ∧ (pairPodd4 m hm i).1.val ≠ (pairPodd4 m hm r).2.val ∧
      (pairPodd4 m hm i).2.val ≠ (pairPodd4 m hm q).1.val ∧ (pairPodd4 m hm i).2.val ≠ (pairPodd4 m hm q).2.val ∧
      (pairPodd4 m hm i).2.val ≠ (pairPodd4 m hm r).1.val ∧ (pairPodd4 m hm i).2.val ≠ (pairPodd4 m hm r).2.val ∧
      (pairPodd4 m hm q).1.val ≠ (pairPodd4 m hm q).2.val ∧
      (pairPodd4 m hm q).1.val ≠ (pairPodd4 m hm r).1.val ∧ (pairPodd4 m hm q).1.val ≠ (pairPodd4 m hm r).2.val ∧
      (pairPodd4 m hm q).2.val ≠ (pairPodd4 m hm r).1.val ∧ (pairPodd4 m hm q).2.val ≠ (pairPodd4 m hm r).2.val ∧
      (pairPodd4 m hm r).1.val ≠ (pairPodd4 m hm r).2.val := by
    have ⟨ai, bi⟩ := hval i; have ⟨aq, bq⟩ := hval q; have ⟨ar, br⟩ := hval r
    have hi := i.isLt
    have hq_eq : q.val = if i.val + 1 < m + 1 then i.val + 1 else 0 := by
      change (i.val + 1) % (m + 1) = _
      by_cases h : i.val + 1 < m + 1
      · rw [Nat.mod_eq_of_lt h, ite_eq_left h]
      · rw [ite_eq_right h, show i.val + 1 = m + 1 by omega, Nat.mod_self]
    have hr_eq : r.val = if i.val + 2 < m + 1 then i.val + 2 else i.val + 2 - (m + 1) := by
      change (i.val + 2) % (m + 1) = _
      by_cases h : i.val + 2 < m + 1
      · rw [Nat.mod_eq_of_lt h, ite_eq_left h]
      · rw [ite_eq_right h, show i.val + 2 = (i.val + 2 - (m + 1)) + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    rw [ai, bi, aq, bq, ar, br, hq_eq, hr_eq]
    by_cases c0 : i.val = 0
    · simp [c0, show 1 < m + 1 by omega, show 2 < m + 1 by omega]
    · by_cases c1 : i.val = 1
      · simp [c1, show 2 < m + 1 by omega, show 3 < m + 1 by omega]
      · by_cases c2 : i.val = 2
        · simp [c2, show 3 < m + 1 by omega, show 4 < m + 1 by omega]
        · by_cases c3 : i.val = 3
          · simp [c3, show 4 < m + 1 by omega, show 5 < m + 1 by omega]
          · by_cases cm : i.val = m
            · simp [cm, show ¬ m + 1 < m + 1 by omega, show ¬ m + 2 < m + 1 by omega,
                    show m + 2 - (m + 1) = 1 by omega,
                    show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega, show m ≠ 3 by omega]
              omega
            · by_cases cm1 : i.val + 1 = m
              · simp [cm1, show m < m + 1 by omega,
                      show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show i.val ≠ 2 by omega, show i.val ≠ 3 by omega,
                      show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega, show m ≠ 3 by omega]
                omega
              · have h1l : i.val + 1 < m + 1 := by omega
                have h2l : i.val + 2 < m + 1 := by omega
                simp [h1l, h2l, c0, c1, c2, c3,
                      show i.val + 1 ≠ 2 by omega, show i.val + 1 ≠ 3 by omega,
                      show i.val + 2 ≠ 1 by omega, show i.val + 2 ≠ 3 by omega]
                exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                       by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  exact ⟨fun h => hdisj.1 (congrArg Fin.val h),
         fun h => hdisj.2.1 (congrArg Fin.val h),
         fun h => hdisj.2.2.1 (congrArg Fin.val h),
         fun h => hdisj.2.2.2.1 (congrArg Fin.val h),
         fun h => hdisj.2.2.2.2.1 (congrArg Fin.val h),
         fun h => hdisj.2.2.2.2.2.1 (congrArg Fin.val h),
         fun h => hdisj.2.2.2.2.2.2.1 (congrArg Fin.val h),
         fun h => hdisj.2.2.2.2.2.2.2.1 (congrArg Fin.val h),
         fun h => hdisj.2.2.2.2.2.2.2.2.1 (congrArg Fin.val h),
         fun h => hdisj.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val h),
         fun h => hdisj.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val h),
         fun h => hdisj.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val h),
         fun h => hdisj.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val h),
         fun h => hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val h),
         fun h => hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val h)⟩

def PinchedOdd4 (m : Nat) (hm : m ≥ 5) : List (Subset (2 * m + 1)) :=
  cyclic4Edges (by omega) (pairPodd4 m hm)

theorem weightSum_pairs_Podd4 (m : Nat) (hm : m ≥ 5) (s : Subset (2 * m + 1)) :
    sumFin (m + 1) (fun i => pairCard (pairPodd4 m hm i).1 (pairPodd4 m hm i).2 s) =
    weightSum (wPodd3 m) s := by
  have hgen : ∀ n (hn : 4 ≤ n) (hle : n ≤ m + 1),
      sumFin n (fun i => pairCard (pairPodd4 m hm ⟨i.val, by omega⟩).1 (pairPodd4 m hm ⟨i.val, by omega⟩).2 s) =
      sumFin (2 * n - 1) (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) := by
    intro n hn hle; induction n with
    | zero => omega
    | succ n ih =>
      by_cases h4 : n < 4
      · have hn3 : n = 3 := by omega
        subst hn3
        simp only [pairCard, b2i, wPodd3, sumFin, pairPodd4]
        have hb : ∀ (a0 a1 a2 a3 a4 a5 a6 : Bool),
          ((0 : Int) + ((if a0 then 1 else 0) + (if a1 then 1 else 0)) +
           ((if a3 then 1 else 0) + (if a4 then 1 else 0)) +
           ((if a5 then 1 else 0) + (if a6 then 1 else 0)) +
           ((if a0 then 1 else 0) + (if a2 then 1 else 0))) =
          ((0 : Int) + (if a0 then 2 else 0) + (if a1 then 1 else 0) + (if a2 then 1 else 0) +
           (if a3 then 1 else 0) + (if a4 then 1 else 0) + (if a5 then 1 else 0) + (if a6 then 1 else 0)) := by decide
        exact hb (s ⟨0, by omega⟩) (s ⟨1, by omega⟩) (s ⟨2, by omega⟩) (s ⟨3, by omega⟩)
                 (s ⟨4, by omega⟩) (s ⟨5, by omega⟩) (s ⟨6, by omega⟩)
      · have hi := ih (by omega) (Nat.le_of_succ_le hle)
        have hstep : sumFin (2 * (n + 1) - 1) (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) =
            sumFin (2 * n - 1) (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) +
            (if s ⟨2 * n - 1, by omega⟩ then 1 else 0) + (if s ⟨2 * n, by omega⟩ then 1 else 0) := by
          have haux : ∀ (a : Nat) (ha : a + 2 ≤ 2 * m + 1) (ha0 : a ≥ 1),
              sumFin (a + 2) (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) =
              sumFin a (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) +
              (if s ⟨a, by omega⟩ then 1 else 0) + (if s ⟨a + 1, by omega⟩ then 1 else 0) := by
            intro a ha ha0
            have hn0 : a ≠ 0 := by omega
            have hn1 : a + 1 ≠ 0 := by omega
            change sumFin a (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) +
                   (if s ⟨a, by omega⟩ then wPodd3 m ⟨a, by omega⟩ else 0) +
                   (if s ⟨a + 1, by omega⟩ then wPodd3 m ⟨a + 1, by omega⟩ else 0) = _
            simp only [wPodd3, ite_eq_right hn0, ite_eq_right hn1]
          have hsub : 2 * (n + 1) - 1 = (2 * n - 1) + 2 := by omega
          have heq1 : (2 * n - 1) + 1 = 2 * n := by omega
          have hcast : ∀ (p q : Nat) (hpq : p = q) (hp : p ≤ 2 * m + 1),
              sumFin p (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) =
              sumFin q (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) := by
            intro p q hpq hp; subst hpq; rfl
          rw [hcast (2 * (n + 1) - 1) ((2 * n - 1) + 2) hsub (by omega), haux (2 * n - 1) (by omega) (by omega)]
          have hfin : (⟨(2 * n - 1) + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * n, by omega⟩ := Fin.ext heq1
          rw [hfin]
        change sumFin n (fun i => pairCard (pairPodd4 m hm ⟨i.val, by omega⟩).1 (pairPodd4 m hm ⟨i.val, by omega⟩).2 s) +
               pairCard (pairPodd4 m hm ⟨n, by omega⟩).1 (pairPodd4 m hm ⟨n, by omega⟩).2 s = _
        rw [hi, hstep]
        have hp : pairPodd4 m hm ⟨n, by omega⟩ = (⟨2 * n - 1, by omega⟩, ⟨2 * n, by omega⟩) := by
          simp only [pairPodd4, show ¬ n = 0 by omega, show ¬ n = 1 by omega,
                     show ¬ n = 2 by omega, show ¬ n = 3 by omega, dite_false]
        rw [hp]; simp only [pairCard, b2i]; omega
  have hres := hgen (m + 1) (by omega) (Nat.le_refl _)
  have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hcast_end : ∀ (p q : Nat) (hpq : p = q) (hp : p ≤ 2 * m + 1),
      sumFin p (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) =
      sumFin q (fun j => if s ⟨j.val, by omega⟩ then wPodd3 m ⟨j.val, by omega⟩ else 0) := by
    intro p q hpq hp; subst hpq; rfl
  change sumFin (m + 1) (fun i => pairCard (pairPodd4 m hm ⟨i.val, i.isLt⟩).1 (pairPodd4 m hm ⟨i.val, i.isLt⟩).2 s) = _
  rw [hres, hcast_end (2 * (m + 1) - 1) (2 * m + 1) h2m (by omega)]
  rfl

theorem PinchedOdd4_is_ACFC (m : Nat) (hm : m ≥ 5) :
    ACFC (2 * m + 1) (PinchedOdd4 m hm) (wPodd3 m) := by
  apply cyclic_four_unif_acfc (by omega) (pairPodd4 m hm) (pairPodd4_tripleDist m hm) (wPodd3 m)
    ⟨fun v => by simp only [wPodd3]; split <;> omega, by rw [totalW_wPodd3]; omega⟩
  · intro s
    rw [show sumFin (m + 1) (fun i => pairCard (pairPodd4 m hm i).1 (pairPodd4 m hm i).2 s - 1) =
            sumFin (m + 1) (fun i => pairCard (pairPodd4 m hm i).1 (pairPodd4 m hm i).2 s) - ((m + 1 : Nat) : Int) * 1
        from sumFin_sub_const (m + 1) _ 1]
    rw [weightSum_pairs_Podd4 m hm s]; omega
  · rw [totalW_wPodd3]; omega

-- ============================================================================
-- Section 9: Kernel-Checked 79-Arc Integer Flow Certificate for df8
-- ============================================================================

def maskBit (m i : Nat) : Bool := (m / 2 ^ i) % 2 == 1

def maskToSubset (k n : Nat) : Subset k := fun i => maskBit n i.val

theorem sumRange_congr {n : Nat} {f g : Nat → Int} (h : ∀ s, s < n → f s = g s) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun s hs => h s (Nat.lt_succ_of_lt hs)), h n (Nat.lt_succ_self n)]

theorem sumRange_add_right (a b : Nat) (g : Nat → Int) :
    sumRange (a + b) g = sumRange a g + sumRange b (fun n => g (a + n)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [sumRange, ih]; omega

theorem maskBit_lt_pow {k n : Nat} (hn : n < 2 ^ k) : maskBit n k = false := by
  simp only [maskBit, Nat.div_eq_of_lt hn]; rfl

theorem maskBit_add_pow_self {k n : Nat} (hn : n < 2 ^ k) : maskBit (2 ^ k + n) k = true := by
  simp only [maskBit]
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [Nat.add_comm, Nat.add_div_right n hp, Nat.div_eq_of_lt hn]
  rfl

theorem maskBit_add_pow_lt {k i n : Nat} (hi : i < k) : maskBit (2 ^ k + n) i = maskBit n i := by
  simp only [maskBit]
  have hp : 0 < 2 ^ i := Nat.two_pow_pos i
  have hsplit : 2 ^ k = 2 * 2 ^ (k - i - 1) * 2 ^ i := by
    rw [show 2 ^ k = 2 ^ (1 + (k - i - 1) + i) from congrArg (2 ^ ·) (by omega),
        Nat.pow_add, Nat.pow_add, Nat.pow_one]
  rw [hsplit, Nat.add_comm, Nat.add_mul_div_right n (2 * 2 ^ (k - i - 1)) hp]
  have hmod : (n / 2 ^ i + 2 * 2 ^ (k - i - 1)) % 2 = (n / 2 ^ i) % 2 := by
    omega
  rw [hmod]

theorem maskToSubset_snoc_false {k n : Nat} (hn : n < 2 ^ k) :
    maskToSubset (k + 1) n = snoc (maskToSubset k n) false := by
  funext i; simp only [maskToSubset, snoc]
  by_cases hi : i.val < k
  · simp [hi]
  · have he : i.val = k := by omega
    simp [he, maskBit_lt_pow hn]

theorem maskToSubset_snoc_true {k n : Nat} (hn : n < 2 ^ k) :
    maskToSubset (k + 1) (2 ^ k + n) = snoc (maskToSubset k n) true := by
  funext i; simp only [maskToSubset, snoc]
  by_cases hi : i.val < k
  · simp [hi, maskBit_add_pow_lt hi]
  · have he : i.val = k := by omega
    simp [he, maskBit_add_pow_self hn]

theorem sumAll_eq_sumRange (k : Nat) (f : Subset k → Int) :
    sumAll k f = sumRange (2 ^ k) (fun n => f (maskToSubset k n)) := by
  induction k with
  | zero =>
    simp only [sumAll, Nat.pow_zero, sumRange, Int.zero_add]
    apply congrArg f; funext i; exact i.elim0
  | succ k ih =>
    simp only [sumAll]
    rw [ih (fun s => f (snoc s false)), ih (fun s => f (snoc s true))]
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [Nat.pow_succ]; omega]
    rw [sumRange_add_right]
    congr 1
    · exact sumRange_congr (fun n hn => congrArg f (maskToSubset_snoc_false hn).symm)
    · exact sumRange_congr (fun n hn => congrArg f (maskToSubset_snoc_true hn).symm)

-- df8 = cone_x(C_6) ∪ {{0,1,3}, {2,4,5}} relabelled with A={0,1,2}, B={3,4,5}, x=6.
-- Note: arc capacities in results/df8_flow_cert.json are half-scaled (satisfy ws - 4 + out - in ≥ 0),
-- so df8ArcsScaled doubles every capacity to match valW = 2*ws - 8 in flow_soundness.
def df8EdgeMasks : List Nat := [7, 56, 73, 81, 74, 98, 84, 100]
def df8ArcsNat : List (Nat × Nat × Nat) :=
  [(0, 7, 1), (0, 56, 1), (0, 74, 2), (1, 75, 1), (1, 85, 1), (1, 99, 1),
   (2, 83, 1), (2, 86, 1), (2, 102, 1), (3, 59, 1), (3, 87, 1), (4, 60, 1),
   (4, 77, 1), (4, 78, 1), (5, 61, 1), (5, 79, 1), (6, 62, 1), (6, 79, 1),
   (7, 63, 1), (7, 103, 1), (8, 89, 1), (8, 92, 1), (8, 106, 1), (9, 107, 2),
   (10, 91, 2), (11, 95, 1), (12, 93, 2), (13, 111, 1), (14, 95, 1), (16, 90, 1),
   (16, 114, 1), (16, 116, 1), (17, 115, 2), (18, 118, 2), (19, 87, 1), (20, 94, 2),
   (21, 95, 1), (22, 23, 1), (23, 119, 1), (24, 31, 1), (24, 122, 1), (25, 123, 1),
   (26, 122, 1), (28, 126, 1), (32, 39, 1), (32, 105, 1), (32, 113, 1), (33, 117, 2),
   (34, 58, 2), (35, 119, 1), (36, 109, 2), (37, 111, 1), (38, 111, 1), (39, 119, 1),
   (40, 47, 1), (40, 121, 1), (41, 121, 1), (42, 123, 1), (44, 125, 1), (48, 55, 2),
   (49, 123, 1), (50, 55, 1), (52, 125, 1), (55, 127, 2), (56, 63, 1), (56, 124, 1),
   (58, 126, 2), (60, 125, 1), (64, 71, 1), (64, 120, 1), (65, 101, 1), (66, 71, 1),
   (68, 124, 1), (71, 127, 1), (72, 108, 1), (74, 110, 2), (80, 87, 1), (87, 127, 1),
   (96, 103, 1)]

def maskW7 (s : Nat) : Nat :=
  (if maskBit s 0 then 1 else 0) + (if maskBit s 1 then 1 else 0) +
  (if maskBit s 2 then 1 else 0) + (if maskBit s 3 then 1 else 0) +
  (if maskBit s 4 then 1 else 0) + (if maskBit s 5 then 1 else 0) +
  (if maskBit s 6 then 2 else 0)

def outFlowNat (arcs : List (Nat × Nat × Nat)) (s : Nat) : Nat :=
  arcs.foldr (fun a acc => (if a.1 == s then a.2.2 else 0) + acc) 0

def inFlowNat (arcs : List (Nat × Nat × Nat)) (s : Nat) : Nat :=
  arcs.foldr (fun a acc => (if a.2.1 == s then a.2.2 else 0) + acc) 0

def df8BalState (s : Nat) : Bool :=
  Nat.ble (4 + inFlowNat df8ArcsNat s) (maskW7 s + outFlowNat df8ArcsNat s)

def checkRange (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => df8BalState (lo + n) && checkRange lo n

def df8ArcsValid : Bool :=
  df8ArcsNat.all fun a =>
    Nat.blt a.1 128 && Nat.blt a.2.1 128 && Nat.blt 0 a.2.2 &&
    df8EdgeMasks.any fun e =>
      (List.range 7).all fun i => (maskBit a.1 i || maskBit e i) == maskBit a.2.1 i

-- Split 128 states into 4 chunks of 32 (pure kernel `decide`, default `maxRecDepth`, zero axioms!)
theorem df8_arcs_ok : df8ArcsValid = true := by decide
theorem df8_bal_0 : checkRange 0 32 = true := by decide
theorem df8_bal_1 : checkRange 32 32 = true := by decide
theorem df8_bal_2 : checkRange 64 32 = true := by decide
theorem df8_bal_3 : checkRange 96 32 = true := by decide

theorem checkRange_sound (lo n : Nat) (h : checkRange lo n = true) :
    ∀ s, lo ≤ s → s < lo + n → df8BalState s = true := by
  induction n with
  | zero => intro s h1 h2; omega
  | succ n ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    intro s h1 h2
    by_cases he : s = lo + n
    · rw [he]; exact h.1
    · exact ih h.2 s h1 (by omega)

theorem df8_bal_all : ∀ s, s < 128 → df8BalState s = true := by
  intro s hs
  by_cases h1 : s < 32
  · exact checkRange_sound 0 32 df8_bal_0 s (by omega) (by omega)
  · by_cases h2 : s < 64
    · exact checkRange_sound 32 32 df8_bal_1 s (by omega) (by omega)
    · by_cases h3 : s < 96
      · exact checkRange_sound 64 32 df8_bal_2 s (by omega) (by omega)
      · exact checkRange_sound 96 32 df8_bal_3 s (by omega) (by omega)

def df8Subsets : List (Subset 7) := df8EdgeMasks.map (maskToSubset 7)
def df8Weights : Fin 7 → Int := fun i => if i.val = 6 then 2 else 1
def df8ArcsScaled : List (Nat × Nat × Int) :=
  df8ArcsNat.map (fun a => (a.1, a.2.1, 2 * (a.2.2 : Int)))

theorem outFlow_scale (arcs : List (Nat × Nat × Nat)) (s : Nat) :
    outFlow (arcs.map (fun a => (a.1, a.2.1, 2 * (a.2.2 : Int)))) s = 2 * (outFlowNat arcs s : Int) := by
  induction arcs with
  | nil => simp [outFlow, outFlowNat]
  | cons a rest ih =>
    simp only [List.map_cons, outFlow, outFlowNat, List.foldr_cons]
    change (if a.1 = s then 2 * (a.2.2 : Int) else 0) +
           outFlow (rest.map (fun a => (a.1, a.2.1, 2 * (a.2.2 : Int)))) s =
           2 * (((if (a.1 == s) = true then a.2.2 else 0) + outFlowNat rest s : Nat) : Int)
    rw [ih]
    by_cases h : a.1 = s
    · simp only [h, beq_self_eq_true, ite_true]; omega
    · have hb : (a.1 == s) = false := beq_false_of_ne h
      simp only [h, hb, Bool.false_eq_true, ite_false]; omega

theorem inFlow_scale (arcs : List (Nat × Nat × Nat)) (s : Nat) :
    inFlow (arcs.map (fun a => (a.1, a.2.1, 2 * (a.2.2 : Int)))) s = 2 * (inFlowNat arcs s : Int) := by
  induction arcs with
  | nil => simp [inFlow, inFlowNat]
  | cons a rest ih =>
    simp only [List.map_cons, inFlow, inFlowNat, List.foldr_cons]
    change (if a.2.1 = s then 2 * (a.2.2 : Int) else 0) +
           inFlow (rest.map (fun a => (a.1, a.2.1, 2 * (a.2.2 : Int)))) s =
           2 * (((if (a.2.1 == s) = true then a.2.2 else 0) + inFlowNat rest s : Nat) : Int)
    rw [ih]
    by_cases h : a.2.1 = s
    · simp only [h, beq_self_eq_true, ite_true]; omega
    · have hb : (a.2.1 == s) = false := beq_false_of_ne h
      simp only [h, hb, Bool.false_eq_true, ite_false]; omega

theorem weightSum_df8 (s : Nat) : weightSum df8Weights (maskToSubset 7 s) = (maskW7 s : Int) := by
  have hbool : ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool),
      (((((((0 : Int) + (if b0 then 1 else 0)) + (if b1 then 1 else 0)) + (if b2 then 1 else 0)) +
          (if b3 then 1 else 0)) + (if b4 then 1 else 0)) + (if b5 then 1 else 0)) +
        (if b6 then 2 else 0) =
      (((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
        (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
        (if b6 then 2 else 0) : Nat) : Int) := by decide
  exact hbool (maskBit s 0) (maskBit s 1) (maskBit s 2) (maskBit s 3)
              (maskBit s 4) (maskBit s 5) (maskBit s 6)

theorem totalW_df8 : totalW df8Weights = 8 := by decide

theorem df8_is_ACFC : ACFC 7 df8Subsets df8Weights := by
  refine ⟨⟨fun i => by dsimp only [df8Weights]; split <;> omega, by rw [totalW_df8]; omega⟩, ?_⟩
  intro A hac
  let ANat : Nat → Bool := fun s => if s < 128 then A (maskToSubset 7 s) else false
  have hbounds : ∀ a ∈ df8ArcsScaled, a.1 < 128 ∧ a.2.1 < 128 ∧ 0 ≤ a.2.2 := by
    intro a ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    have hv := List.all_eq_true.mp df8_arcs_ok a0 ha0
    simp only [Bool.and_eq_true, Nat.blt_eq] at hv
    exact ⟨hv.1.1.1, hv.1.1.2, by dsimp; omega⟩
  have hbal : ∀ s, s < 128 →
      0 ≤ valW df8Weights (maskToSubset 7 s) + outFlow df8ArcsScaled s - inFlow df8ArcsScaled s := by
    intro s hs
    have hb := df8_bal_all s hs
    simp only [df8BalState, Nat.ble_eq] at hb
    simp only [valW, weightSum_df8, totalW_df8, df8ArcsScaled, outFlow_scale, inFlow_scale]
    omega
  have hclosed : ∀ a ∈ df8ArcsScaled, ANat a.1 = true → ANat a.2.1 = true := by
    intro a ha hAu
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    have hv := List.all_eq_true.mp df8_arcs_ok a0 ha0
    simp only [Bool.and_eq_true, Nat.blt_eq, List.any_eq_true, List.all_eq_true, beq_iff_eq] at hv
    have hu : a0.1 < 128 := hv.1.1.1
    have hvv : a0.2.1 < 128 := hv.1.1.2
    obtain ⟨e, he, hbits⟩ := hv.2
    have hunion : unionS (maskToSubset 7 a0.1) (maskToSubset 7 e) = maskToSubset 7 a0.2.1 := by
      funext i
      exact hbits i.val (List.mem_range.mpr i.isLt)
    simp only [ANat, hu, hvv, ite_true] at hAu ⊢
    have := hac (maskToSubset 7 a0.1) (maskToSubset 7 e) (List.mem_map_of_mem he) hAu
    rwa [hunion] at this
  have hflow := flow_soundness 128 (fun s => valW df8Weights (maskToSubset 7 s)) df8ArcsScaled
    hbounds hbal ANat hclosed
  have hfam : familyVal df8Weights A =
      sumRange 128 (fun s => if ANat s then valW df8Weights (maskToSubset 7 s) else 0) := by
    simp only [familyVal]
    rw [sumAll_eq_sumRange 7]
    exact sumRange_congr (fun s hs => by simp only [ANat, show s < 128 from hs, ite_true])
  rw [hfam]; exact hflow

end ACFC

-- ============================================================================
-- Axiom Audit for All 19 Main Theorems (only standard Lean kernel axioms allowed)
-- ============================================================================
#print axioms ACFC.acfc_implies_standard_poonen_fc
#print axioms ACFC.acfc_implies_frankl
#print axioms ACFC.indep_set_bound
#print axioms ACFC.flow_soundness
#print axioms ACFC.balanced_pair_digraph_acfc
#print axioms ACFC.Cm3_is_ACFC
#print axioms ACFC.PinchedOdd3_is_ACFC
#print axioms ACFC.common_vertex_not_ACFC
#print axioms ACFC.Cm3_weight_unique
#print axioms ACFC.Cm3_edge_minimal
#print axioms ACFC.PinchedOdd3_strictly_nonuniform
#print axioms ACFC.PinchedOdd3_weight_unique
#print axioms ACFC.PinchedOdd3_edge_minimal
#print axioms ACFC.four_unif_fiber_nonneg
#print axioms ACFC.Dm4_is_ACFC
#print axioms ACFC.Dm4_weight_unique
#print axioms ACFC.Dm4_edge_minimal
#print axioms ACFC.PinchedOdd4_is_ACFC
#print axioms ACFC.df8_is_ACFC

