module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Arithmetic Expression Trees and Mahler–Popken Integer Complexity

Self-contained definitions and classical bounds for `AddMulExpr`, `integerComplexity`, and
`integerComplexityENat` used by `arXiv:2403.20073`.
-/

@[expose] public section

namespace Papers.arxiv_2403_20073.Nat

/-- Binary expression tree built from natural-number leaves, addition, and multiplication. -/
inductive AddMulExpr : Type
  | leaf (val : ℕ)
  | add (left right : AddMulExpr)
  | mul (left right : AddMulExpr)
  deriving DecidableEq, Repr

namespace AddMulExpr

/-- Evaluation of an `AddMulExpr` in `ℕ`. -/
def eval : AddMulExpr → ℕ
  | .leaf val => val
  | .add e₁ e₂ => e₁.eval + e₂.eval
  | .mul e₁ e₂ => e₁.eval * e₂.eval

/-- Evaluation of a leaf node. -/
@[simp, grind =]
theorem eval_leaf (val : ℕ) : (AddMulExpr.leaf val).eval = val := rfl

/-- Evaluation of an addition node. -/
@[simp, grind =]
theorem eval_add (e₁ e₂ : AddMulExpr) : (AddMulExpr.add e₁ e₂).eval = e₁.eval + e₂.eval := rfl

/-- Evaluation of a multiplication node. -/
@[simp, grind =]
theorem eval_mul (e₁ e₂ : AddMulExpr) : (AddMulExpr.mul e₁ e₂).eval = e₁.eval * e₂.eval := rfl

/-- Number of leaf nodes in an `AddMulExpr`. -/
def leafCount : AddMulExpr → ℕ
  | .leaf _ => 1
  | .add e₁ e₂ => e₁.leafCount + e₂.leafCount
  | .mul e₁ e₂ => e₁.leafCount + e₂.leafCount

/-- A leaf has leaf count `1`. -/
@[simp, grind =]
theorem leafCount_leaf (val : ℕ) : (AddMulExpr.leaf val).leafCount = 1 := rfl

/-- Leaf count of an addition node. -/
@[simp, grind =]
theorem leafCount_add (e₁ e₂ : AddMulExpr) :
    (AddMulExpr.add e₁ e₂).leafCount = e₁.leafCount + e₂.leafCount := rfl

/-- Leaf count of a multiplication node. -/
@[simp, grind =]
theorem leafCount_mul (e₁ e₂ : AddMulExpr) :
    (AddMulExpr.mul e₁ e₂).leafCount = e₁.leafCount + e₂.leafCount := rfl

/-- Every expression tree has at least `1` leaf. -/
theorem one_le_leafCount (e : AddMulExpr) : 1 ≤ e.leafCount := by
  induction e with
  | leaf _ => exact le_rfl
  | add _ _ ih₁ _ => simp only [leafCount_add]; omega
  | mul _ _ ih₁ _ => simp only [leafCount_mul]; omega

/-- Predicate asserting that every leaf value satisfies `p`. -/
def AllLeaves (p : ℕ → Prop) : AddMulExpr → Prop
  | .leaf val => p val
  | .add e₁ e₂ => e₁.AllLeaves p ∧ e₂.AllLeaves p
  | .mul e₁ e₂ => e₁.AllLeaves p ∧ e₂.AllLeaves p

/-- `AllLeaves` on a leaf node. -/
@[simp, grind =]
theorem allLeaves_leaf (p : ℕ → Prop) (val : ℕ) :
    (AddMulExpr.leaf val).AllLeaves p ↔ p val := Iff.rfl

/-- `AllLeaves` on an addition node. -/
@[simp, grind =]
theorem allLeaves_add (p : ℕ → Prop) (e₁ e₂ : AddMulExpr) :
    (AddMulExpr.add e₁ e₂).AllLeaves p ↔ e₁.AllLeaves p ∧ e₂.AllLeaves p := Iff.rfl

/-- `AllLeaves` on a multiplication node. -/
@[simp, grind =]
theorem allLeaves_mul (p : ℕ → Prop) (e₁ e₂ : AddMulExpr) :
    (AddMulExpr.mul e₁ e₂).AllLeaves p ↔ e₁.AllLeaves p ∧ e₂.AllLeaves p := Iff.rfl

/-- Computable decidability helper for `AllLeaves p`. -/
def decidableAllLeaves {p : ℕ → Prop} [DecidablePred p] :
    ∀ e : AddMulExpr, Decidable (e.AllLeaves p)
  | .leaf val => inferInstanceAs (Decidable (p val))
  | .add e₁ e₂ => @instDecidableAnd _ _ (decidableAllLeaves e₁) (decidableAllLeaves e₂)
  | .mul e₁ e₂ => @instDecidableAnd _ _ (decidableAllLeaves e₁) (decidableAllLeaves e₂)

/-- Decidability of `AllLeaves p` when `p` is decidable. -/
instance instDecidablePredAllLeaves {p : ℕ → Prop} [DecidablePred p] :
    DecidablePred (AllLeaves p) := decidableAllLeaves

/-- Monotonicity of `AllLeaves` in the leaf predicate. -/
theorem AllLeaves.mono {p q : ℕ → Prop} {e : AddMulExpr} (h : e.AllLeaves p)
    (hpq : ∀ x, p x → q x) : e.AllLeaves q := by
  induction e with
  | leaf val => exact hpq val h
  | add _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mul _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- If every leaf is at least `1`, then `1 ≤ e.eval`. -/
theorem one_le_eval_of_allLeaves {e : AddMulExpr} (h : e.AllLeaves (fun x ↦ 1 ≤ x)) :
    1 ≤ e.eval := by
  induction e with
  | leaf val => exact h
  | add _ _ ih₁ ih₂ =>
    have h1 := ih₁ h.1
    have h2 := ih₂ h.2
    simp only [eval_add]
    omega
  | mul _ _ ih₁ ih₂ =>
    have h1 := ih₁ h.1
    have h2 := ih₂ h.2
    simp only [eval_mul]
    exact _root_.Nat.mul_pos h1 h2

/-- Predicate asserting that every leaf of `e` equals `1`. -/
def IsUnary (e : AddMulExpr) : Prop :=
  e.AllLeaves (· = 1)

/-- Unfolding equivalence for `IsUnary`. -/
theorem isUnary_iff {e : AddMulExpr} : e.IsUnary ↔ e.AllLeaves (· = 1) := Iff.rfl

/-- A leaf is unary iff its constant is `1`. -/
@[simp, grind =]
theorem isUnary_leaf (val : ℕ) : (AddMulExpr.leaf val).IsUnary ↔ val = 1 := Iff.rfl

/-- An addition node is unary iff both subtrees are unary. -/
@[simp, grind =]
theorem isUnary_add (e₁ e₂ : AddMulExpr) :
    (AddMulExpr.add e₁ e₂).IsUnary ↔ e₁.IsUnary ∧ e₂.IsUnary := Iff.rfl

/-- A multiplication node is unary iff both subtrees are unary. -/
@[simp, grind =]
theorem isUnary_mul (e₁ e₂ : AddMulExpr) :
    (AddMulExpr.mul e₁ e₂).IsUnary ↔ e₁.IsUnary ∧ e₂.IsUnary := Iff.rfl

/-- Every unary expression evaluates to at least `1`. -/
theorem IsUnary.one_le_eval {e : AddMulExpr} (h : e.IsUnary) : 1 ≤ e.eval :=
  one_le_eval_of_allLeaves (h.mono fun _ hx ↦ hx ▸ le_rfl)

/-- Canonical unary expression tree summing `n` ones (with `ofOnes 0 = leaf 1`). -/
def ofOnes : ℕ → AddMulExpr
  | 0 => .leaf 1
  | 1 => .leaf 1
  | n + 2 => .add (ofOnes (n + 1)) (.leaf 1)

/-- `ofOnes n` is always unary. -/
theorem isUnary_ofOnes (n : ℕ) : (ofOnes n).IsUnary := by
  induction n with
  | zero => simp [ofOnes]
  | succ n ih =>
    cases n with
    | zero => simp [ofOnes]
    | succ k => simp [ofOnes, ih]

/-- For `1 ≤ n`, `ofOnes n` evaluates to `n`. -/
theorem eval_ofOnes {n : ℕ} (hn : 1 ≤ n) : (ofOnes n).eval = n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ k => simp [ofOnes, ih (by omega)]

/-- For `1 ≤ n`, `ofOnes n` has `n` leaves. -/
theorem leafCount_ofOnes {n : ℕ} (hn : 1 ≤ n) : (ofOnes n).leafCount = n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ k => simp [ofOnes, ih (by omega)]

end AddMulExpr

/-- The Mahler–Popken integer complexity `‖n‖`, equal to the least leaf count of a unary
expression tree evaluating to `n` (and `0` at `n = 0`). -/
noncomputable def integerComplexity (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ e : AddMulExpr, e.IsUnary ∧ e.eval = n ∧ e.leafCount = k}

/-- Definitional unfolding of `integerComplexity`. -/
theorem integerComplexity_def (n : ℕ) :
    integerComplexity n =
      sInf {k : ℕ | ∃ e : AddMulExpr, e.IsUnary ∧ e.eval = n ∧ e.leafCount = k} := rfl

/-- Extended Mahler–Popken integer complexity valued in `ℕ∞`. -/
noncomputable def integerComplexityENat (n : ℕ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ e : AddMulExpr, e.IsUnary ∧ e.eval = n ∧ (e.leafCount : ℕ∞) = k}

/-- Definitional unfolding of `integerComplexityENat`. -/
theorem integerComplexityENat_def (n : ℕ) :
    integerComplexityENat n =
      sInf {k : ℕ∞ | ∃ e : AddMulExpr, e.IsUnary ∧ e.eval = n ∧ (e.leafCount : ℕ∞) = k} := rfl

/-- Every unary tree bounds `integerComplexity e.eval` above by `e.leafCount`. -/
theorem integerComplexity_le_of_isUnary {e : AddMulExpr} (he : e.IsUnary) :
    integerComplexity e.eval ≤ e.leafCount :=
  _root_.Nat.sInf_le ⟨e, he, rfl, rfl⟩

/-- Every positive integer `1 ≤ n` admits a minimal unary tree of leaf count
`integerComplexity n`. -/
theorem exists_isUnary_eval_eq_and_leafCount_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : AddMulExpr, e.IsUnary ∧ e.eval = n ∧ e.leafCount = integerComplexity n := by
  have hne :
      ({k : ℕ | ∃ e : AddMulExpr, e.IsUnary ∧ e.eval = n ∧ e.leafCount = k}).Nonempty :=
    ⟨n, AddMulExpr.ofOnes n, AddMulExpr.isUnary_ofOnes n,
      AddMulExpr.eval_ofOnes hn, AddMulExpr.leafCount_ofOnes hn⟩
  simpa only [Set.mem_ofPred_eq, ← integerComplexity_def] using _root_.Nat.sInf_mem hne

private lemma le_one_of_cube_le_three {a : ℕ} (ha : a ^ 3 ≤ 3) : a ≤ 1 := by
  by_contra h
  have h2 : 2 ^ 3 ≤ a ^ 3 := _root_.Nat.pow_le_pow_left (by omega) 3
  omega

private lemma cube_succ_le_three_mul_cube {b : ℕ} (hb : 3 ≤ b) : (b + 1) ^ 3 ≤ 3 * b ^ 3 := by
  have hsq : 3 * b ^ 2 ≤ b ^ 3 := by
    have : 3 * b ^ 2 ≤ b * b ^ 2 := _root_.Nat.mul_le_mul_right (b ^ 2) hb
    simpa [pow_succ'] using this
  have hlin : 3 * b + 1 ≤ b ^ 3 := by
    have h9 : 9 ≤ b ^ 2 := by nlinarith
    have h9b : 9 * b ≤ b ^ 3 := by
      have : 9 * b ≤ b ^ 2 * b := _root_.Nat.mul_le_mul_right b h9
      simpa [pow_succ] using this
    omega
  have hexp : (b + 1) ^ 3 = b ^ 3 + 3 * b ^ 2 + 3 * b + 1 := by ring
  omega

private lemma cube_add_le_three_pow_add_of_k1_eq_one {a b k₂ : ℕ}
    (hk₂ : 1 ≤ k₂) (ha : a ^ 3 ≤ 3 ^ 1) (hb : b ^ 3 ≤ 3 ^ k₂) :
    (a + b) ^ 3 ≤ 3 ^ (1 + k₂) := by
  have ha1 : a ≤ 1 := le_one_of_cube_le_three (by simpa using ha)
  rcases le_or_gt b 2 with hb2 | hb3
  · rcases eq_or_lt_of_le hb2 with rfl | hb1
    · have hk2 : 2 ≤ k₂ := by
        by_contra hlt
        have : k₂ = 1 := by omega
        subst this
        omega
      have hpow : 3 ^ (1 + 2) ≤ 3 ^ (1 + k₂) :=
        _root_.Nat.pow_le_pow_right (by decide) (by omega)
      have hle : (a + 2) ^ 3 ≤ 3 ^ 3 := _root_.Nat.pow_le_pow_left (by omega) 3
      exact hle.trans hpow
    · have hpow : 3 ^ (1 + 1) ≤ 3 ^ (1 + k₂) :=
        _root_.Nat.pow_le_pow_right (by decide) (by omega)
      have hle : (a + b) ^ 3 ≤ 2 ^ 3 := _root_.Nat.pow_le_pow_left (by omega) 3
      omega
  · have hstep : (a + b) ^ 3 ≤ (b + 1) ^ 3 := _root_.Nat.pow_le_pow_left (by omega) 3
    calc (a + b) ^ 3 ≤ (b + 1) ^ 3 := hstep
      _ ≤ 3 * b ^ 3 := cube_succ_le_three_mul_cube hb3
      _ ≤ 3 * 3 ^ k₂ := _root_.Nat.mul_le_mul_left 3 hb
      _ = 3 ^ (1 + k₂) := by rw [pow_add, pow_one]

private lemma cube_add_le_three_pow_add {a b k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (ha : a ^ 3 ≤ 3 ^ k₁) (hb : b ^ 3 ≤ 3 ^ k₂) :
    (a + b) ^ 3 ≤ 3 ^ (k₁ + k₂) := by
  by_cases h1 : k₁ = 1
  · subst h1; exact cube_add_le_three_pow_add_of_k1_eq_one hk₂ ha hb
  · by_cases h2 : k₂ = 1
    · subst h2
      rw [add_comm a b, add_comm k₁ 1]
      exact cube_add_le_three_pow_add_of_k1_eq_one hk₁ hb ha
    · have hm_le : max k₁ k₂ + 2 ≤ k₁ + k₂ := by omega
      have hpow : 3 ^ (max k₁ k₂ + 2) ≤ 3 ^ (k₁ + k₂) :=
        _root_.Nat.pow_le_pow_right (by decide) hm_le
      have hmax : (a + b) ^ 3 ≤ 8 * max a b ^ 3 := by
        have hle : a + b ≤ 2 * max a b := by omega
        calc (a + b) ^ 3 ≤ (2 * max a b) ^ 3 := _root_.Nat.pow_le_pow_left hle 3
          _ = 8 * max a b ^ 3 := by ring
      have hm3 : max a b ^ 3 ≤ 3 ^ max k₁ k₂ := by
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]
          exact hb.trans (_root_.Nat.pow_le_pow_right (by decide) (le_max_right k₁ k₂))
        · rw [max_eq_left hba]
          exact ha.trans (_root_.Nat.pow_le_pow_right (by decide) (le_max_left k₁ k₂))
      calc (a + b) ^ 3 ≤ 8 * max a b ^ 3 := hmax
        _ ≤ 8 * 3 ^ max k₁ k₂ := _root_.Nat.mul_le_mul_left 8 hm3
        _ ≤ 9 * 3 ^ max k₁ k₂ := _root_.Nat.mul_le_mul_right _ (by decide)
        _ = 3 ^ (max k₁ k₂ + 2) := by rw [pow_add]; ring
        _ ≤ 3 ^ (k₁ + k₂) := hpow

private lemma eval_pow_three_le_three_pow_leafCount {e : AddMulExpr} (he : e.IsUnary) :
    e.eval ^ 3 ≤ 3 ^ e.leafCount := by
  induction e with
  | leaf val =>
    rw [AddMulExpr.isUnary_leaf] at he
    subst he
    decide
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := (AddMulExpr.isUnary_add e₁ e₂).mp he
    simp only [AddMulExpr.eval_add, AddMulExpr.leafCount_add]
    exact cube_add_le_three_pow_add e₁.one_le_leafCount e₂.one_le_leafCount (ih₁ h₁) (ih₂ h₂)
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := (AddMulExpr.isUnary_mul e₁ e₂).mp he
    simp only [AddMulExpr.eval_mul, AddMulExpr.leafCount_mul, mul_pow, pow_add]
    exact _root_.Nat.mul_le_mul (ih₁ h₁) (ih₂ h₂)

/-- Selfridge's exponential bound: `n ^ 3 ≤ 3 ^ ‖n‖` for every `1 ≤ n`. -/
theorem pow_three_le_three_pow_integerComplexity {n : ℕ} (hn : 1 ≤ n) :
    n ^ 3 ≤ 3 ^ integerComplexity n := by
  obtain ⟨e, he, heval, hleaf⟩ := exists_isUnary_eval_eq_and_leafCount_eq hn
  rw [← hleaf, ← heval]
  exact eval_pow_three_le_three_pow_leafCount he

/-- Classical lower bound `3 * log₃(n) ≤ ‖n‖` for every `1 ≤ n`. -/
theorem three_mul_logb_three_le_integerComplexity {n : ℕ} (hn : 1 ≤ n) :
    3 * Real.logb 3 (n : ℝ) ≤ (integerComplexity n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have hpow : (n : ℝ) ^ 3 ≤ (3 : ℝ) ^ integerComplexity n := by
    exact_mod_cast pow_three_le_three_pow_integerComplexity hn
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) hn_pos hpow
  simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 3)] using hlog

private lemma integerComplexity_add_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    integerComplexity (n + k) ≤ integerComplexity n + integerComplexity k := by
  obtain ⟨e₁, h₁, hv₁, hl₁⟩ := exists_isUnary_eval_eq_and_leafCount_eq hn
  obtain ⟨e₂, h₂, hv₂, hl₂⟩ := exists_isUnary_eval_eq_and_leafCount_eq hk
  have h := integerComplexity_le_of_isUnary (e := .add e₁ e₂) (by simp [h₁, h₂])
  simpa [hv₁, hv₂, hl₁, hl₂] using h

private lemma integerComplexity_mul_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    integerComplexity (n * k) ≤ integerComplexity n + integerComplexity k := by
  obtain ⟨e₁, h₁, hv₁, hl₁⟩ := exists_isUnary_eval_eq_and_leafCount_eq hn
  obtain ⟨e₂, h₂, hv₂, hl₂⟩ := exists_isUnary_eval_eq_and_leafCount_eq hk
  have h := integerComplexity_le_of_isUnary (e := .mul e₁ e₂) (by simp [h₁, h₂])
  simpa [hv₁, hv₂, hl₁, hl₂] using h

private lemma integerComplexity_le_self {n : ℕ} (hn : 1 ≤ n) : integerComplexity n ≤ n := by
  have h := integerComplexity_le_of_isUnary (AddMulExpr.isUnary_ofOnes n)
  rwa [AddMulExpr.eval_ofOnes hn, AddMulExpr.leafCount_ofOnes hn] at h

private lemma integerComplexity_le_three_mul_natLog_two {n : ℕ} (hn : 2 ≤ n) :
    integerComplexity n ≤ 3 * _root_.Nat.log 2 n := by
  induction n using _root_.Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hlt | hge
    · have hlog : 1 ≤ _root_.Nat.log 2 n := by
        rw [_root_.Nat.le_log_iff_pow_le (by decide) (by omega), pow_one]
        exact hn
      have hself := integerComplexity_le_self (by omega : 1 ≤ n)
      omega
    · have hdiv2 : 2 ≤ n / 2 := by omega
      have hdiv_lt : n / 2 < n := _root_.Nat.div_lt_self (by omega) (by decide)
      have hih := ih (n / 2) hdiv_lt hdiv2
      have hlog : _root_.Nat.log 2 n = _root_.Nat.log 2 (n / 2) + 1 :=
        _root_.Nat.log_of_one_lt_of_le (by decide) (by omega)
      have h2 : integerComplexity 2 ≤ 2 := integerComplexity_le_self (by decide)
      have h1 : integerComplexity 1 ≤ 1 := integerComplexity_le_self le_rfl
      have hmul :
          integerComplexity (2 * (n / 2)) ≤ integerComplexity 2 + integerComplexity (n / 2) :=
        integerComplexity_mul_le (by decide) (by omega)
      rcases _root_.Nat.mod_two_eq_zero_or_one n with heven | hodd
      · have hEq : 2 * (n / 2) = n := by omega
        rw [hEq] at hmul
        omega
      · have hEq : 2 * (n / 2) + 1 = n := by omega
        have hadd := integerComplexity_add_le (n := 2 * (n / 2)) (k := 1) (by omega) le_rfl
        rw [hEq] at hadd
        omega

/-- Classical upper bound `‖n‖ ≤ 3 * log₂(n)` for every `2 ≤ n`. -/
theorem integerComplexity_le_three_mul_logb_two {n : ℕ} (hn : 2 ≤ n) :
    (integerComplexity n : ℝ) ≤ 3 * Real.logb 2 (n : ℝ) := by
  have hnat : (integerComplexity n : ℝ) ≤ 3 * (_root_.Nat.log 2 n : ℝ) := by
    exact_mod_cast integerComplexity_le_three_mul_natLog_two hn
  have hpow : ((2 : ℕ) ^ _root_.Nat.log 2 n : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast _root_.Nat.pow_log_le_self 2 (by omega)
  have hlog : (_root_.Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  linarith

/-- Exact evaluation `‖6‖ = 5`. -/
theorem integerComplexity_six : integerComplexity 6 = 5 := by
  have hle : integerComplexity 6 ≤ 5 := by
    let e : AddMulExpr :=
      .mul (.add (.leaf 1) (.leaf 1)) (.add (.add (.leaf 1) (.leaf 1)) (.leaf 1))
    have h := integerComplexity_le_of_isUnary (e := e) (by simp [e])
    simpa [e] using h
  have hge : 5 ≤ integerComplexity 6 := by
    have hpow := pow_three_le_three_pow_integerComplexity (n := 6) (by decide)
    by_contra hlt
    have hle4 : integerComplexity 6 ≤ 4 := by omega
    have h3 : 3 ^ integerComplexity 6 ≤ 3 ^ 4 := _root_.Nat.pow_le_pow_right (by decide) hle4
    omega
  omega

end Papers.arxiv_2403_20073.Nat

end
