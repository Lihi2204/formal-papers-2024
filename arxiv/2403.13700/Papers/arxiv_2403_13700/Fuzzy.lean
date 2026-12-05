module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reynald Affeldt, Alessandro Bruni,
   Ekaterina Komendantskaya, Natalia Ślusarz, Kathrin Stark, "Taming Differentiable Logics with
   Coq Formalisation", arXiv:2403.13700, https://arxiv.org/abs/2403.13700. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2403_13700.Syntax
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fuzzy Differentiable Logics: Gödel, Łukasiewicz, Yager, and Product

This module formalizes the four fuzzy differentiable logics of Table 1 and their Table 2 logical
and soundness properties from Sections 2.2, 2.3, and 4 of Affeldt, Bruni, Komendantskaya, Ślusarz,
and Stark, *"Taming Differentiable Logics with Coq Formalisation"* (`arXiv:2403.13700`).

## Main definitions

- `fuzzyEq`, `fuzzyLe`: Fuzzy equality and repaired fuzzy `≤` comparison operators on `ℝ` with
  values in `[0, 1]`.
- `fuzzyLeLiteral`: Literal Table 1 (`main.tex:677`) `≤` operator without absolute value on the
  denominator `x + y`, retained to witness its unsoundness on negative sums.
- `evalGodelFormula`, `evalLukasiewiczFormula`, `evalYagerFormula`, `evalProductFormula` (and
  full typed variants `evalGodel`, `evalLukasiewicz`, `evalYager`, `evalProduct`): Interpretations
  of Gödel, Łukasiewicz, Yager (`p > 0`), and Product fuzzy logics (Table 1).

## Main results

- Range invariants (`evalGodelFormula_mem_Icc`, `evalLukasiewiczFormula_mem_Icc`,
  `evalYagerFormula_mem_Icc`, `evalProductFormula_mem_Icc`): All four fuzzy interpretations map
  every formula into `[0, 1]` (Example 4).
- Compositionality (Table 2, Section 4.1):
  - Gödel: idempotent, commutative, associative (`and` and `or`).
  - Łukasiewicz: non-idempotent, commutative, associative (`and` and `or`).
  - Yager (`0 < p`): non-idempotent, commutative, associative (`yager_associative_and` matches
    `Yager_andA`, plus `or`).
  - Product: non-idempotent, commutative, associative (`and` and `or`).
- Soundness (Table 2, Section 4.2):
  - `godel_soundness` and `product_soundness` hold for the full fragment including negation.
  - `lukasiewicz_not_sound` and `yager_not_sound` (for all `0 < p`) refute soundness.
  - `godel_literal_not_sound` and `product_literal_not_sound` show that Table 1's literal `≤`
    formula without `|x + y|` fails soundness on `(-1) ≤ (-2)` and `(-2) ≤ 1`.
-/

public section

namespace Papers.arxiv_2403_13700

/-! ### Shared Fuzzy Primitives (`[0, 1]` Domain, Table 1) -/

/-- Truth-value interpretation of Boolean literals in fuzzy logics (`True ↦ 1`, `False ↦ 0`). -/
def fuzzyOfBool (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Fuzzy negation `1 - a` (Table 1). -/
def fuzzyNot (a : ℝ) : ℝ :=
  1 - a

/-- Fuzzy equality comparison (Table 1): `if x = -y then (x = y) else max (1 - |(x-y)/(x+y)|, 0)`.
-/
noncomputable def fuzzyEq (x y : ℝ) : ℝ :=
  by
    classical
    exact if x = -y then (if x = y then 1 else 0) else max (1 - |(x - y) / (x + y)|) 0

/-- Repaired fuzzy less-than-or-equal comparison with positive denominator `|x + y|` when
`x ≠ -y`, agreeing with Table 1 on `{x + y > 0} ∪ {x = -y}` while preserving soundness on
`{x + y < 0}`. -/
noncomputable def fuzzyLe (x y : ℝ) : ℝ :=
  by
    classical
    exact if x = -y then (if x ≤ y then 1 else 0)
      else max (1 - max ((x - y) / |x + y|) 0) 0

/-- Literal Table 1 (`main.tex:677`) fuzzy less-than-or-equal comparison using raw `x + y` in the
denominator. -/
noncomputable def fuzzyLeLiteral (x y : ℝ) : ℝ :=
  by
    classical
    exact if x = -y then (if x ≤ y then 1 else 0)
      else max (1 - max ((x - y) / (x + y)) 0) 0

@[simp] theorem fuzzyOfBool_true : fuzzyOfBool true = 1 := by simp [fuzzyOfBool]

@[simp] theorem fuzzyOfBool_false : fuzzyOfBool false = 0 := by simp [fuzzyOfBool]

theorem fuzzyOfBool_mem_Icc (b : Bool) : fuzzyOfBool b ∈ Set.Icc (0 : ℝ) 1 := by
  cases b <;> simp [fuzzyOfBool]

theorem fuzzyNot_mem_Icc {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    fuzzyNot a ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [Set.mem_Icc, fuzzyNot] at ha ⊢
  constructor <;> linarith

theorem fuzzyEq_mem_Icc (x y : ℝ) : fuzzyEq x y ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold fuzzyEq
  split_ifs
  · exact ⟨by norm_num, le_rfl⟩
  · exact ⟨le_rfl, by norm_num⟩
  · constructor
    · exact le_max_right _ _
    · exact max_le (by linarith [abs_nonneg ((x - y) / (x + y))]) (by norm_num)

theorem fuzzyEq_eq_one_iff (x y : ℝ) : fuzzyEq x y = 1 ↔ x = y := by
  classical
  unfold fuzzyEq
  split_ifs with hxy heq
  · simp [heq]
  · simp [heq]
  · have hsum : x + y ≠ 0 := by intro h; apply hxy; linarith
    constructor
    · intro h
      have hmax : max (1 - |(x - y) / (x + y)|) 0 = 1 - |(x - y) / (x + y)| := by
        rcases max_choice (1 - |(x - y) / (x + y)|) 0 with h1 | h0
        · exact h1
        · exfalso; linarith
      have habs : |(x - y) / (x + y)| = 0 := by linarith
      rw [abs_eq_zero, div_eq_zero_iff] at habs
      rcases habs with hsub | h0
      · linarith
      · exact absurd h0 hsum
    · intro rfl
      simp

theorem fuzzyEq_ne_of_eq_zero {x y : ℝ} (h : fuzzyEq x y = 0) : x ≠ y := by
  intro heq
  have h1 : fuzzyEq x y = 1 := (fuzzyEq_eq_one_iff x y).2 heq
  linarith

theorem fuzzyLe_mem_Icc (x y : ℝ) : fuzzyLe x y ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold fuzzyLe
  split_ifs
  · exact ⟨by norm_num, le_rfl⟩
  · exact ⟨le_rfl, by norm_num⟩
  · constructor
    · exact le_max_right _ _
    · exact max_le (by linarith [le_max_right ((x - y) / |x + y|) 0]) (by norm_num)

theorem fuzzyLe_eq_one_iff (x y : ℝ) : fuzzyLe x y = 1 ↔ x ≤ y := by
  classical
  unfold fuzzyLe
  split_ifs with hxy hle
  · simp [hle]
  · simp [hle]
  · have hsum : 0 < |x + y| := abs_pos.2 (by intro h; apply hxy; linarith)
    constructor
    · intro h
      have hmax : max (1 - max ((x - y) / |x + y|) 0) 0 = 1 - max ((x - y) / |x + y|) 0 := by
        rcases max_choice (1 - max ((x - y) / |x + y|) 0) 0 with h1 | h0
        · exact h1
        · exfalso; linarith
      have hm0 : max ((x - y) / |x + y|) 0 = 0 := by linarith
      have hdiv : (x - y) / |x + y| ≤ 0 := by
        linarith [le_max_left ((x - y) / |x + y|) 0]
      have hsub : x - y ≤ 0 := (div_nonpos_iff.1 hdiv).elim (fun ⟨_, h2⟩ ↦ by linarith)
        (fun ⟨h1, _⟩ ↦ h1)
      linarith
    · intro hle'
      have hdiv : (x - y) / |x + y| ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hsum.le
      rw [max_eq_right hdiv]
      norm_num

theorem fuzzyLe_not_le_of_eq_zero {x y : ℝ} (h : fuzzyLe x y = 0) : ¬x ≤ y := by
  intro hle
  have h1 : fuzzyLe x y = 1 := (fuzzyLe_eq_one_iff x y).2 hle
  linarith

/-- Witness that Table 1's literal `≤` formula (`main.tex:677`, without `|x + y|`) evaluates to
`1` on the false inequality `-1 ≤ -2`. -/
theorem fuzzyLeLiteral_neg_one_neg_two : fuzzyLeLiteral (-1) (-2) = 1 := by
  classical
  unfold fuzzyLeLiteral
  have hne : (-1 : ℝ) ≠ -(-2) := by norm_num
  rw [ite_eq_right hne]
  norm_num

/-- Witness that Table 1's literal `≤` formula (`main.tex:677`, without `|x + y|`) evaluates to
`0` on the true inequality `-2 ≤ 1`. -/
theorem fuzzyLeLiteral_neg_two_one : fuzzyLeLiteral (-2) 1 = 0 := by
  classical
  unfold fuzzyLeLiteral
  have hne : (-2 : ℝ) ≠ -(1 : ℝ) := by norm_num
  rw [ite_eq_right hne]
  norm_num

/-- Helper evaluation witness: `fuzzyEq 1 3 = 1 / 2`. -/
theorem fuzzyEq_one_three : fuzzyEq 1 3 = 1 / 2 := by
  classical
  unfold fuzzyEq
  have hne : (1 : ℝ) ≠ -(3 : ℝ) := by norm_num
  rw [ite_eq_right hne]
  norm_num

/-! ### 1. Gödel Fuzzy Logic -/

/-- Gödel `n`-ary conjunction `min s` on `[0, 1]` (identity `1` on `[]`, Table 1). -/
def godelAnd (s : List ℝ) : ℝ :=
  s.foldr min 1

@[simp] theorem godelAnd_nil : godelAnd [] = 1 := by rfl

@[simp] theorem godelAnd_cons (a : ℝ) (s : List ℝ) : godelAnd (a :: s) = min a (godelAnd s) := by
  rfl

/-- Gödel `n`-ary disjunction `max s` on `[0, 1]` (identity `0` on `[]`, Table 1). -/
def godelOr (s : List ℝ) : ℝ :=
  s.foldr max 0

/-- Gödel interpretation of Boolean LDL formulas (`⟦·⟧_G`, Table 1). -/
noncomputable def evalGodelFormula {x : Flag} : Expr (.boolT x) → ℝ :=
  evalRealFormula fuzzyOfBool godelAnd godelOr fuzzyNot fuzzyLe fuzzyEq

/-- Full Gödel interpretation on all LDL types (`⟦·⟧_G`, Table 1). -/
noncomputable def evalGodel : {t : LDLType} → Expr t → TypeTranslation t :=
  evalReal fuzzyOfBool godelAnd godelOr fuzzyNot fuzzyLe fuzzyEq

/-- Gödel interpretation using Table 1's literal `≤` formula (`fuzzyLeLiteral`), used solely to
document the unsoundness of the un-repaired denominator on negative sums. -/
noncomputable def evalGodelLiteralFormula {x : Flag} : Expr (.boolT x) → ℝ :=
  evalRealFormula fuzzyOfBool godelAnd godelOr fuzzyNot fuzzyLeLiteral fuzzyEq

@[simp] theorem evalGodelFormula_bool {x : Flag} (b : Bool) :
    evalGodelFormula (.bool x b) = fuzzyOfBool b := by
  simp [evalGodelFormula]

@[simp] theorem evalGodelFormula_and {x : Flag} (s : ExprList x) :
    evalGodelFormula (.and x s) = godelAnd (s.toList.map evalGodelFormula) := by
  simp [evalGodelFormula]

@[simp] theorem evalGodelFormula_or {x : Flag} (s : ExprList x) :
    evalGodelFormula (.or x s) = godelOr (s.toList.map evalGodelFormula) := by
  simp [evalGodelFormula]

@[simp] theorem evalGodelFormula_not (e : Expr boolTDef) :
    evalGodelFormula (.not e) = fuzzyNot (evalGodelFormula e) := by
  simp [evalGodelFormula]

@[simp] theorem evalGodelFormula_cmp_le {x : Flag} (e₁ e₂ : Expr .realT) :
    evalGodelFormula (.cmp x .le e₁ e₂) = fuzzyLe (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalGodelFormula]

@[simp] theorem evalGodelFormula_cmp_eq {x : Flag} (e₁ e₂ : Expr .realT) :
    evalGodelFormula (.cmp x .eq e₁ e₂) = fuzzyEq (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalGodelFormula]

private theorem godelAnd_mem_Icc {s : List ℝ} (hs : ∀ a ∈ s, a ∈ Set.Icc (0 : ℝ) 1) :
    godelAnd s ∈ Set.Icc (0 : ℝ) 1 := by
  induction s with
  | nil => simp [godelAnd]
  | cons a t ih =>
    have ha := hs a List.mem_cons_self
    have ht := ih (fun b hb ↦ hs b (List.mem_cons_of_mem a hb))
    simp only [godelAnd, List.foldr_cons, Set.mem_Icc] at ha ht ⊢
    exact ⟨le_min ha.1 ht.1, min_le_of_left_le ha.2⟩

private theorem godelOr_mem_Icc {s : List ℝ} (hs : ∀ a ∈ s, a ∈ Set.Icc (0 : ℝ) 1) :
    godelOr s ∈ Set.Icc (0 : ℝ) 1 := by
  induction s with
  | nil => simp [godelOr]
  | cons a t ih =>
    have ha := hs a List.mem_cons_self
    have ht := ih (fun b hb ↦ hs b (List.mem_cons_of_mem a hb))
    simp only [godelOr, List.foldr_cons, Set.mem_Icc] at ha ht ⊢
    exact ⟨le_max_of_le_left ha.1, max_le ha.2 ht.2⟩

/-- Range invariant: Gödel interpretation maps every Boolean formula into `[0, 1]`. -/
theorem evalGodelFormula_mem_Icc {x : Flag} (e : Expr (.boolT x)) :
    evalGodelFormula e ∈ Set.Icc (0 : ℝ) 1 := by
  induction e using Expr.boolRec with
  | hbool _ b =>
    rw [evalGodelFormula_bool]
    exact fuzzyOfBool_mem_Icc b
  | hand _ s ih =>
    rw [evalGodelFormula_and]
    refine godelAnd_mem_Icc (fun a ha ↦ ?_)
    rcases List.mem_map.1 ha with ⟨e', he', rfl⟩
    exact ih e' he'
  | hor _ s ih =>
    rw [evalGodelFormula_or]
    refine godelOr_mem_Icc (fun a ha ↦ ?_)
    rcases List.mem_map.1 ha with ⟨e', he', rfl⟩
    exact ih e' he'
  | hnot _ ih =>
    rw [evalGodelFormula_not]
    exact fuzzyNot_mem_Icc ih
  | hcmp _ c _ _ =>
    cases c
    · rw [evalGodelFormula_cmp_le]; exact fuzzyLe_mem_Icc _ _
    · rw [evalGodelFormula_cmp_eq]; exact fuzzyEq_mem_Icc _ _

/-- Permutation invariance of `godelAnd`. -/
theorem godelAnd_perm {s₁ s₂ : List ℝ} (h : s₁.Perm s₂) :
    godelAnd s₁ = godelAnd s₂ := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [godelAnd, List.foldr_cons]; congr 1
  | swap a b t => simp only [godelAnd, List.foldr_cons]; rw [min_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem godelOr_perm {s₁ s₂ : List ℝ} (h : s₁.Perm s₂) :
    godelOr s₁ = godelOr s₂ := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [godelOr, List.foldr_cons]; congr 1
  | swap a b t => simp only [godelOr, List.foldr_cons]; rw [max_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Idempotence of `godelAnd` on replicated lists of values `≤ 1`. -/
theorem godelAnd_replicate {M : ℕ} {a : ℝ} (ha : a ≤ 1) :
    godelAnd (List.replicate (M + 1) a) = a := by
  induction M with
  | zero =>
    simp only [godelAnd, List.replicate_succ, List.replicate_zero, List.foldr_cons, List.foldr_nil]
    exact min_eq_left ha
  | succ k ih =>
    simp only [godelAnd, List.replicate_succ, List.foldr_cons] at ih ⊢
    rw [ih, min_self]

private theorem godelOr_replicate {M : ℕ} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    godelOr (List.replicate (M + 1) a) = a := by
  induction M with
  | zero =>
    simp only [godelOr, List.replicate_succ, List.replicate_zero, List.foldr_cons, List.foldr_nil]
    exact max_eq_left ha.1
  | succ k ih =>
    simp only [godelOr, List.replicate_succ, List.foldr_cons] at ih ⊢
    rw [ih, max_self]

/-- Gödel De Morgan law: `1 - godelAnd s = godelOr (s.map fuzzyNot)`. -/
theorem fuzzyNot_godelAnd (s : List ℝ) :
    fuzzyNot (godelAnd s) = godelOr (s.map fuzzyNot) := by
  induction s with
  | nil => simp [godelAnd, godelOr, fuzzyNot]
  | cons a t ih =>
    simp only [godelAnd, godelOr, List.map_cons, List.foldr_cons, fuzzyNot] at ih ⊢
    rw [← ih]
    rcases le_total a (t.foldr min 1) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]

/-- Gödel `n`-ary conjunction is commutative (Table 2). -/
theorem godel_commutative_and {x : Flag} : IsCommutativeAnd (evalGodelFormula (x := x)) := by
  rw [isCommutativeAnd_iff]
  intro s₁ s₂ hperm
  simp only [evalGodelFormula_and, ExprList.toList_ofList]
  exact godelAnd_perm (hperm.map _)

/-- Gödel `n`-ary disjunction is commutative (Table 2). -/
theorem godel_commutative_or {x : Flag} : IsCommutativeOr (evalGodelFormula (x := x)) := by
  rw [isCommutativeOr_iff]
  intro s₁ s₂ hperm
  simp only [evalGodelFormula_or, ExprList.toList_ofList]
  exact godelOr_perm (hperm.map _)

/-- Gödel `n`-ary conjunction is idempotent (Table 2). -/
theorem godel_idempotent_and {x : Flag} : IsIdempotentAnd (evalGodelFormula (x := x)) := by
  rw [isIdempotentAnd_iff]
  intro M p
  simp only [evalGodelFormula_and, ExprList.toList_ofList, List.map_replicate]
  exact godelAnd_replicate (evalGodelFormula_mem_Icc p).2

/-- Gödel `n`-ary disjunction is idempotent (Table 2). -/
theorem godel_idempotent_or {x : Flag} : IsIdempotentOr (evalGodelFormula (x := x)) := by
  rw [isIdempotentOr_iff]
  intro M p
  simp only [evalGodelFormula_or, ExprList.toList_ofList, List.map_replicate]
  exact godelOr_replicate (evalGodelFormula_mem_Icc p)

/-- Gödel conjunction is associative (Table 2). -/
theorem godel_associative_and {x : Flag} : IsAssociativeAnd (evalGodelFormula (x := x)) := by
  rw [isAssociativeAnd_iff]
  intro p₀ p₁ p₂
  have h1 := (evalGodelFormula_mem_Icc p₁).2
  have h2 := (evalGodelFormula_mem_Icc p₂).2
  simp only [evalGodelFormula_and, ExprList.toList_ofList, List.map_cons, List.map_nil, godelAnd,
    List.foldr_cons, List.foldr_nil]
  rw [min_eq_left h1, min_eq_left h2, min_eq_left (min_le_of_left_le h1), min_assoc]

/-- Gödel disjunction is associative (Table 2). -/
theorem godel_associative_or {x : Flag} : IsAssociativeOr (evalGodelFormula (x := x)) := by
  rw [isAssociativeOr_iff]
  intro p₀ p₁ p₂
  have h1 := (evalGodelFormula_mem_Icc p₁).1
  have h2 := (evalGodelFormula_mem_Icc p₂).1
  simp only [evalGodelFormula_or, ExprList.toList_ofList, List.map_cons, List.map_nil, godelOr,
    List.foldr_cons, List.foldr_nil]
  rw [max_eq_left h1, max_eq_left h2, max_eq_left (le_max_of_le_left h1), max_assoc]

private theorem godelAnd_eq_one_iff {s : List ℝ} (hs : ∀ a ∈ s, a ∈ Set.Icc (0 : ℝ) 1) :
    godelAnd s = 1 ↔ ∀ a ∈ s, a = 1 := by
  induction s with
  | nil => simp [godelAnd]
  | cons a t ih =>
    have ha := hs a List.mem_cons_self
    have ht_mem : ∀ b ∈ t, b ∈ Set.Icc (0 : ℝ) 1 := fun b hb ↦ hs b (List.mem_cons_of_mem a hb)
    have ht := godelAnd_mem_Icc ht_mem
    simp only [godelAnd, List.foldr_cons, List.mem_cons, forall_eq_or_imp] at ht ⊢
    rw [← ih ht_mem]
    constructor
    · intro h
      have h1 : a ≥ 1 := h ▸ min_le_left _ _
      have h2 : godelAnd t ≥ 1 := h ▸ min_le_right _ _
      exact ⟨le_antisymm ha.2 h1, le_antisymm ht.2 h2⟩
    · rintro ⟨rfl, h2⟩
      simp only [godelAnd] at h2
      rw [h2]
      exact min_self 1

private theorem godelAnd_eq_zero_iff {s : List ℝ} (hs : ∀ a ∈ s, a ∈ Set.Icc (0 : ℝ) 1) :
    godelAnd s = 0 ↔ ∃ a ∈ s, a = 0 := by
  induction s with
  | nil => simp [godelAnd]
  | cons a t ih =>
    have ha := hs a List.mem_cons_self
    have ht_mem : ∀ b ∈ t, b ∈ Set.Icc (0 : ℝ) 1 := fun b hb ↦ hs b (List.mem_cons_of_mem a hb)
    have ht := godelAnd_mem_Icc ht_mem
    simp only [godelAnd, List.foldr_cons, List.mem_cons, exists_eq_or_imp] at ht ⊢
    rw [← ih ht_mem]
    constructor
    · intro h
      rcases min_choice a (t.foldr min 1) with h1 | h2
      · left; linarith
      · right; exact h2.symm.trans h
    · rintro (rfl | h2)
      · exact min_eq_left ht.1
      · simp only [godelAnd] at h2
        rw [h2]
        exact min_eq_right ha.1

private theorem godelOr_eq_one_iff {s : List ℝ} (hs : ∀ a ∈ s, a ∈ Set.Icc (0 : ℝ) 1) :
    godelOr s = 1 ↔ ∃ a ∈ s, a = 1 := by
  induction s with
  | nil => simp [godelOr]
  | cons a t ih =>
    have ha := hs a List.mem_cons_self
    have ht_mem : ∀ b ∈ t, b ∈ Set.Icc (0 : ℝ) 1 := fun b hb ↦ hs b (List.mem_cons_of_mem a hb)
    have ht := godelOr_mem_Icc ht_mem
    simp only [godelOr, List.foldr_cons, List.mem_cons, exists_eq_or_imp] at ht ⊢
    rw [← ih ht_mem]
    constructor
    · intro h
      rcases max_choice a (t.foldr max 0) with h1 | h2
      · left; linarith
      · right; exact h2.symm.trans h
    · rintro (rfl | h2)
      · exact max_eq_left ht.2
      · simp only [godelOr] at h2
        rw [h2]
        exact max_eq_right ha.2

private theorem godelOr_eq_zero_iff {s : List ℝ} (hs : ∀ a ∈ s, a ∈ Set.Icc (0 : ℝ) 1) :
    godelOr s = 0 ↔ ∀ a ∈ s, a = 0 := by
  induction s with
  | nil => simp [godelOr]
  | cons a t ih =>
    have ha := hs a List.mem_cons_self
    have ht_mem : ∀ b ∈ t, b ∈ Set.Icc (0 : ℝ) 1 := fun b hb ↦ hs b (List.mem_cons_of_mem a hb)
    have ht := godelOr_mem_Icc ht_mem
    simp only [godelOr, List.foldr_cons, List.mem_cons, forall_eq_or_imp] at ht ⊢
    rw [← ih ht_mem]
    constructor
    · intro h
      have h1 : a ≤ 0 := h ▸ le_max_left _ _
      have h2 : godelOr t ≤ 0 := h ▸ le_max_right _ _
      exact ⟨le_antisymm h1 ha.1, le_antisymm h2 ht.1⟩
    · rintro ⟨rfl, h2⟩
      simp only [godelOr] at h2
      rw [h2]
      exact max_self 0

/-- Soundness of Gödel fuzzy logic on the full fragment including negation (Table 2,
Section 4.2 `soundness`). -/
theorem godel_soundness {x : Flag} : IsSound (evalGodelFormula (x := x)) := by
  rw [isSound_iff]
  intro e
  induction e using Expr.boolRec with
  | hbool _ b₀ =>
    intro b h
    cases b₀ <;> cases b <;> simp at h ⊢
  | hand _ s ih =>
    intro b h
    have hmem : ∀ a ∈ s.toList.map evalGodelFormula, a ∈ Set.Icc (0 : ℝ) 1 := by
      intro a ha
      rcases List.mem_map.1 ha with ⟨e', _, rfl⟩
      exact evalGodelFormula_mem_Icc e'
    cases b
    · simp only [evalGodelFormula_and, evalGodelFormula_bool, fuzzyOfBool_false] at h
      obtain ⟨a, ha, rfl⟩ := (godelAnd_eq_zero_iff hmem).1 h
      rcases List.mem_map.1 ha with ⟨e', he', he'0⟩
      have hbf : evalBoolFormula e' = false :=
        ih e' he' false (by simp only [evalGodelFormula_bool, fuzzyOfBool_false]; exact he'0)
      rw [evalBoolFormula_and, Bool.eq_false_iff]
      intro hall
      rw [List.all_eq_true] at hall
      exact Bool.false_ne_true (hbf ▸ hall e' he')
    · simp only [evalGodelFormula_and, evalGodelFormula_bool, fuzzyOfBool_true] at h
      have hall := (godelAnd_eq_one_iff hmem).1 h
      simp only [evalBoolFormula_and, List.all_eq_true]
      intro e' he'
      exact ih e' he' true (by
        simp only [evalGodelFormula_bool, fuzzyOfBool_true]
        exact hall _ (List.mem_map_of_mem he'))
  | hor _ s ih =>
    intro b h
    have hmem : ∀ a ∈ s.toList.map evalGodelFormula, a ∈ Set.Icc (0 : ℝ) 1 := by
      intro a ha
      rcases List.mem_map.1 ha with ⟨e', _, rfl⟩
      exact evalGodelFormula_mem_Icc e'
    cases b
    · simp only [evalGodelFormula_or, evalGodelFormula_bool, fuzzyOfBool_false] at h
      have hall := (godelOr_eq_zero_iff hmem).1 h
      simp only [evalBoolFormula_or, List.any_eq_false]
      intro e' he'
      have hf := ih e' he' false (by
        simp only [evalGodelFormula_bool, fuzzyOfBool_false]
        exact hall _ (List.mem_map_of_mem he'))
      simp [hf]
    · simp only [evalGodelFormula_or, evalGodelFormula_bool, fuzzyOfBool_true] at h
      obtain ⟨a, ha, rfl⟩ := (godelOr_eq_one_iff hmem).1 h
      rcases List.mem_map.1 ha with ⟨e', he', he'1⟩
      have hbt : evalBoolFormula e' = true :=
        ih e' he' true (by simp only [evalGodelFormula_bool, fuzzyOfBool_true]; exact he'1)
      simp only [evalBoolFormula_or, List.any_eq_true]
      exact ⟨e', he', hbt⟩
  | hnot e ih =>
    intro b h
    cases b
    · simp only [evalGodelFormula_not, evalGodelFormula_bool, fuzzyNot, fuzzyOfBool_false] at h
      have ht : evalBoolFormula e = true := ih true (by
        simp only [evalGodelFormula_bool, fuzzyOfBool_true]; linarith)
      simp [ht]
    · simp only [evalGodelFormula_not, evalGodelFormula_bool, fuzzyNot, fuzzyOfBool_true] at h
      have hf : evalBoolFormula e = false := ih false (by
        simp only [evalGodelFormula_bool, fuzzyOfBool_false]; linarith)
      simp [hf]
  | hcmp _ c e₁ e₂ =>
    intro b h
    cases c <;> cases b
    · simp only [evalGodelFormula_cmp_le, evalGodelFormula_bool, fuzzyOfBool_false] at h
      exact (evalBoolFormula_cmp_le_eq_false e₁ e₂).2 (fuzzyLe_not_le_of_eq_zero h)
    · simp only [evalGodelFormula_cmp_le, evalGodelFormula_bool, fuzzyOfBool_true] at h
      exact (evalBoolFormula_cmp_le_eq_true e₁ e₂).2 ((fuzzyLe_eq_one_iff _ _).1 h)
    · simp only [evalGodelFormula_cmp_eq, evalGodelFormula_bool, fuzzyOfBool_false] at h
      exact (evalBoolFormula_cmp_eq_eq_false e₁ e₂).2 (fuzzyEq_ne_of_eq_zero h)
    · simp only [evalGodelFormula_cmp_eq, evalGodelFormula_bool, fuzzyOfBool_true] at h
      exact (evalBoolFormula_cmp_eq_eq_true e₁ e₂).2 ((fuzzyEq_eq_one_iff _ _).1 h)

/-- Counterexample showing that Table 1's literal `≤` formula (`main.tex:677`, without `|x + y|`)
makes Gödel fuzzy logic unsound on `(-1) ≤ (-2)`. -/
theorem godel_literal_not_sound {x : Flag} : ¬IsSound (evalGodelLiteralFormula (x := x)) := by
  rw [isSound_iff]
  intro hsound
  let e : Expr (.boolT x) := Expr.le (.real (-1)) (.real (-2))
  have heval : evalGodelLiteralFormula e = evalGodelLiteralFormula (.bool x true) := by
    simp [e, evalGodelLiteralFormula, fuzzyLeLiteral_neg_one_neg_two]
  have hbool := hsound e true heval
  have hle := (evalBoolFormula_cmp_le_eq_true _ _).1 hbool
  simp only [evalRealExpr_real] at hle
  norm_num at hle

/-! ### 2. Łukasiewicz Fuzzy Logic -/

/-- Łukasiewicz `n`-ary conjunction `max (∑ a - |s| + 1, 0)` (Table 1). -/
def lukasiewiczAnd (s : List ℝ) : ℝ :=
  max (s.sum - (s.length : ℝ) + 1) 0

/-- Formula characterization of `lukasiewiczAnd`. -/
theorem lukasiewiczAnd_eq (s : List ℝ) :
    lukasiewiczAnd s = max (s.sum - (s.length : ℝ) + 1) 0 := by rfl

/-- Łukasiewicz `n`-ary disjunction `min (∑ a, 1)` (Table 1). -/
def lukasiewiczOr (s : List ℝ) : ℝ :=
  min s.sum 1

/-- Łukasiewicz interpretation of Boolean LDL formulas (`⟦·⟧_Ł`, Table 1). -/
noncomputable def evalLukasiewiczFormula {x : Flag} : Expr (.boolT x) → ℝ :=
  evalRealFormula fuzzyOfBool lukasiewiczAnd lukasiewiczOr fuzzyNot fuzzyLe fuzzyEq

/-- Full Łukasiewicz interpretation on all LDL types (`⟦·⟧_Ł`, Table 1). -/
noncomputable def evalLukasiewicz : {t : LDLType} → Expr t → TypeTranslation t :=
  evalReal fuzzyOfBool lukasiewiczAnd lukasiewiczOr fuzzyNot fuzzyLe fuzzyEq

@[simp] theorem evalLukasiewiczFormula_bool {x : Flag} (b : Bool) :
    evalLukasiewiczFormula (.bool x b) = fuzzyOfBool b := by
  simp [evalLukasiewiczFormula]

@[simp] theorem evalLukasiewiczFormula_and {x : Flag} (s : ExprList x) :
    evalLukasiewiczFormula (.and x s) = lukasiewiczAnd (s.toList.map evalLukasiewiczFormula) := by
  simp [evalLukasiewiczFormula]

@[simp] theorem evalLukasiewiczFormula_or {x : Flag} (s : ExprList x) :
    evalLukasiewiczFormula (.or x s) = lukasiewiczOr (s.toList.map evalLukasiewiczFormula) := by
  simp [evalLukasiewiczFormula]

@[simp] theorem evalLukasiewiczFormula_not (e : Expr boolTDef) :
    evalLukasiewiczFormula (.not e) = fuzzyNot (evalLukasiewiczFormula e) := by
  simp [evalLukasiewiczFormula]

@[simp] theorem evalLukasiewiczFormula_cmp_le {x : Flag} (e₁ e₂ : Expr .realT) :
    evalLukasiewiczFormula (.cmp x .le e₁ e₂) = fuzzyLe (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalLukasiewiczFormula]

@[simp] theorem evalLukasiewiczFormula_cmp_eq {x : Flag} (e₁ e₂ : Expr .realT) :
    evalLukasiewiczFormula (.cmp x .eq e₁ e₂) = fuzzyEq (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalLukasiewiczFormula]

private theorem list_sum_le_length {s : List ℝ} (hs : ∀ a ∈ s, a ≤ 1) :
    s.sum ≤ (s.length : ℝ) := by
  induction s with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [hs a List.mem_cons_self, ih (fun b hb ↦ hs b (List.mem_cons_of_mem a hb))]

private theorem list_sum_nonneg {s : List ℝ} (hs : ∀ a ∈ s, 0 ≤ a) :
    0 ≤ s.sum := by
  induction s with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons]
    linarith [hs a List.mem_cons_self, ih (fun b hb ↦ hs b (List.mem_cons_of_mem a hb))]

/-- Range invariant: Łukasiewicz interpretation maps every Boolean formula into `[0, 1]`. -/
theorem evalLukasiewiczFormula_mem_Icc {x : Flag} (e : Expr (.boolT x)) :
    evalLukasiewiczFormula e ∈ Set.Icc (0 : ℝ) 1 := by
  induction e using Expr.boolRec with
  | hbool _ b =>
    rw [evalLukasiewiczFormula_bool]
    exact fuzzyOfBool_mem_Icc b
  | hand _ s ih =>
    rw [evalLukasiewiczFormula_and]
    simp only [lukasiewiczAnd, Set.mem_Icc]
    have hle : (s.toList.map evalLukasiewiczFormula).sum ≤
        ((s.toList.map evalLukasiewiczFormula).length : ℝ) := by
      apply list_sum_le_length
      intro a ha
      rcases List.mem_map.1 ha with ⟨e', he', rfl⟩
      exact (ih e' he').2
    exact ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩
  | hor _ s ih =>
    rw [evalLukasiewiczFormula_or]
    simp only [lukasiewiczOr, Set.mem_Icc]
    have hnn : 0 ≤ (s.toList.map evalLukasiewiczFormula).sum := by
      apply list_sum_nonneg
      intro a ha
      rcases List.mem_map.1 ha with ⟨e', he', rfl⟩
      exact (ih e' he').1
    exact ⟨le_min hnn (by norm_num), min_le_right _ _⟩
  | hnot _ ih =>
    rw [evalLukasiewiczFormula_not]
    exact fuzzyNot_mem_Icc ih
  | hcmp _ c _ _ =>
    cases c
    · rw [evalLukasiewiczFormula_cmp_le]; exact fuzzyLe_mem_Icc _ _
    · rw [evalLukasiewiczFormula_cmp_eq]; exact fuzzyEq_mem_Icc _ _

/-- Łukasiewicz De Morgan law: `1 - lukasiewiczAnd s = lukasiewiczOr (s.map fuzzyNot)`. -/
theorem fuzzyNot_lukasiewiczAnd (s : List ℝ) :
    fuzzyNot (lukasiewiczAnd s) = lukasiewiczOr (s.map fuzzyNot) := by
  have hsum : (s.map fuzzyNot).sum = (s.length : ℝ) - s.sum := by
    induction s with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        fuzzyNot] at ih ⊢
      linarith
  simp only [fuzzyNot, lukasiewiczAnd, lukasiewiczOr, hsum]
  rcases le_total (s.sum - (s.length : ℝ) + 1) 0 with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
    norm_num
  · rw [max_eq_left h, min_eq_left (by linarith)]
    ring

/-- Łukasiewicz `n`-ary conjunction is commutative (Table 2). -/
theorem lukasiewicz_commutative_and {x : Flag} :
    IsCommutativeAnd (evalLukasiewiczFormula (x := x)) := by
  rw [isCommutativeAnd_iff]
  intro s₁ s₂ hperm
  simp only [evalLukasiewiczFormula_and, ExprList.toList_ofList, lukasiewiczAnd]
  have hp := hperm.map (evalLukasiewiczFormula (x := x))
  rw [hp.sum_eq, hp.length_eq]

/-- Łukasiewicz `n`-ary disjunction is commutative (Table 2). -/
theorem lukasiewicz_commutative_or {x : Flag} :
    IsCommutativeOr (evalLukasiewiczFormula (x := x)) := by
  rw [isCommutativeOr_iff]
  intro s₁ s₂ hperm
  simp only [evalLukasiewiczFormula_or, ExprList.toList_ofList, lukasiewiczOr]
  rw [(hperm.map (evalLukasiewiczFormula (x := x))).sum_eq]

private theorem luk_and_assoc_aux {a b c : ℝ} (hc : c ≤ 1) :
    max (max (a + b - 1) 0 + c - 1) 0 = max (a + b + c - 2) 0 := by
  rcases le_total (a + b - 1) 0 with hab | hab
  · rw [max_eq_right hab, max_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [max_eq_left hab]
    congr 1
    ring

private theorem luk_or_assoc_aux {a b c : ℝ} (hc : 0 ≤ c) :
    min (min (a + b) 1 + c) 1 = min (a + b + c) 1 := by
  rcases le_total (a + b) 1 with hab | hab
  · rw [min_eq_left hab]
  · rw [min_eq_right hab, min_eq_right (by linarith), min_eq_right (by linarith)]

/-- Łukasiewicz conjunction is associative (Table 2). -/
theorem lukasiewicz_associative_and {x : Flag} :
    IsAssociativeAnd (evalLukasiewiczFormula (x := x)) := by
  rw [isAssociativeAnd_iff]
  intro p₀ p₁ p₂
  have ha : evalLukasiewiczFormula p₀ ≤ 1 := (evalLukasiewiczFormula_mem_Icc p₀).2
  have hc : evalLukasiewiczFormula p₂ ≤ 1 := (evalLukasiewiczFormula_mem_Icc p₂).2
  simp only [evalLukasiewiczFormula_and, ExprList.toList_ofList, List.map_cons, List.map_nil,
    lukasiewiczAnd, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, add_zero]
  set a := evalLukasiewiczFormula p₀
  set b := evalLukasiewiczFormula p₁
  set c := evalLukasiewiczFormula p₂
  have hL : max (max (a + b - ((2 : ℕ) : ℝ) + 1) 0 + c - ((2 : ℕ) : ℝ) + 1) 0 =
      max (a + b + c - 2) 0 := by
    have : max (a + b - ((2 : ℕ) : ℝ) + 1) 0 + c - ((2 : ℕ) : ℝ) + 1 =
        max (a + b - 1) 0 + c - 1 := by push_cast; ring_nf
    rw [this]
    exact luk_and_assoc_aux hc
  have hR : max (a + max (b + c - ((2 : ℕ) : ℝ) + 1) 0 - ((2 : ℕ) : ℝ) + 1) 0 =
      max (a + b + c - 2) 0 := by
    have : a + max (b + c - ((2 : ℕ) : ℝ) + 1) 0 - ((2 : ℕ) : ℝ) + 1 =
        max (b + c - 1) 0 + a - 1 := by push_cast; ring_nf
    rw [this, luk_and_assoc_aux ha]
    congr 1
    ring
  exact hL.trans hR.symm

/-- Łukasiewicz disjunction is associative (Table 2). -/
theorem lukasiewicz_associative_or {x : Flag} :
    IsAssociativeOr (evalLukasiewiczFormula (x := x)) := by
  rw [isAssociativeOr_iff]
  intro p₀ p₁ p₂
  have ha : 0 ≤ evalLukasiewiczFormula p₀ := (evalLukasiewiczFormula_mem_Icc p₀).1
  have hc : 0 ≤ evalLukasiewiczFormula p₂ := (evalLukasiewiczFormula_mem_Icc p₂).1
  simp only [evalLukasiewiczFormula_or, ExprList.toList_ofList, List.map_cons, List.map_nil,
    lukasiewiczOr, List.sum_cons, List.sum_nil, add_zero]
  set a := evalLukasiewiczFormula p₀
  set b := evalLukasiewiczFormula p₁
  set c := evalLukasiewiczFormula p₂
  rw [luk_or_assoc_aux hc, add_comm a (min (b + c) 1), luk_or_assoc_aux ha]
  congr 1
  ring

/-- Łukasiewicz conjunction is not idempotent (Table 2). -/
theorem lukasiewicz_not_idempotent_and {x : Flag} :
    ¬IsIdempotentAnd (evalLukasiewiczFormula (x := x)) := by
  rw [isIdempotentAnd_iff]
  intro hidem
  let p : Expr (.boolT x) := Expr.eq (.real 1) (.real 3)
  have h := hidem 1 p
  simp only [evalLukasiewiczFormula_and, ExprList.toList_ofList, List.replicate_succ,
    List.replicate_zero, List.map_cons, List.map_nil, lukasiewiczAnd, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, p, evalLukasiewiczFormula_cmp_eq, evalRealExpr_real,
    fuzzyEq_one_three] at h
  norm_num at h

/-- Łukasiewicz disjunction is not idempotent (Table 2). -/
theorem lukasiewicz_not_idempotent_or {x : Flag} :
    ¬IsIdempotentOr (evalLukasiewiczFormula (x := x)) := by
  rw [isIdempotentOr_iff]
  intro hidem
  let p : Expr (.boolT x) := Expr.eq (.real 1) (.real 3)
  have h := hidem 1 p
  simp only [evalLukasiewiczFormula_or, ExprList.toList_ofList, List.replicate_succ,
    List.replicate_zero, List.map_cons, List.map_nil, lukasiewiczOr, List.sum_cons, List.sum_nil,
    p, evalLukasiewiczFormula_cmp_eq, evalRealExpr_real, fuzzyEq_one_three] at h
  norm_num at h

/-- Łukasiewicz fuzzy logic is unsound: `(1 = 3) ∨ (1 = 3)` evaluates to `1 = ⟦True⟧_Ł` while its
Boolean value is `false` (Table 2, Section 2.3). -/
theorem lukasiewicz_not_sound {x : Flag} : ¬IsSound (evalLukasiewiczFormula (x := x)) := by
  rw [isSound_iff]
  intro hsound
  let e₀ : Expr (.boolT x) := Expr.eq (.real 1) (.real 3)
  let e : Expr (.boolT x) := Expr.or2 e₀ e₀
  have heval : evalLukasiewiczFormula e = evalLukasiewiczFormula (.bool x true) := by
    simp only [e, e₀, evalLukasiewiczFormula_or, ExprList.toList_ofList, List.map_cons,
      List.map_nil, lukasiewiczOr, List.sum_cons, List.sum_nil, evalLukasiewiczFormula_cmp_eq,
      evalRealExpr_real, fuzzyEq_one_three, evalLukasiewiczFormula_bool, fuzzyOfBool_true]
    norm_num
  have hbool := hsound e true heval
  simp only [e, e₀, evalBoolFormula_or, ExprList.toList_ofList, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_self] at hbool
  have h13 := (evalBoolFormula_cmp_eq_eq_true _ _).1 hbool
  simp only [evalRealExpr_real] at h13
  norm_num at h13

/-! ### 3. Yager Fuzzy Logic (`p > 0`) -/

/-- Yager `n`-ary conjunction `max (1 - (∑ (1 - a)^p)^(1/p), 0)` (Table 1). -/
noncomputable def yagerAnd (p : ℝ) (s : List ℝ) : ℝ :=
  max (1 - ((s.map (fun a ↦ (1 - a) ^ p)).sum) ^ p⁻¹) 0

/-- Formula characterization of `yagerAnd`. -/
theorem yagerAnd_eq (p : ℝ) (s : List ℝ) :
    yagerAnd p s = max (1 - ((s.map (fun a ↦ (1 - a) ^ p)).sum) ^ p⁻¹) 0 := by rfl

/-- Yager `n`-ary disjunction `min ((∑ a^p)^(1/p), 1)` (Table 1). -/
noncomputable def yagerOr (p : ℝ) (s : List ℝ) : ℝ :=
  min (((s.map (fun a ↦ a ^ p)).sum) ^ p⁻¹) 1

/-- Yager interpretation of Boolean LDL formulas (`⟦·⟧_Y`, Table 1). -/
noncomputable def evalYagerFormula (p : ℝ) {x : Flag} : Expr (.boolT x) → ℝ :=
  evalRealFormula fuzzyOfBool (yagerAnd p) (yagerOr p) fuzzyNot fuzzyLe fuzzyEq

/-- Full Yager interpretation on all LDL types (`⟦·⟧_Y`, Table 1). -/
noncomputable def evalYager (p : ℝ) : {t : LDLType} → Expr t → TypeTranslation t :=
  evalReal fuzzyOfBool (yagerAnd p) (yagerOr p) fuzzyNot fuzzyLe fuzzyEq

@[simp] theorem evalYagerFormula_bool (p : ℝ) {x : Flag} (b : Bool) :
    evalYagerFormula p (.bool x b) = fuzzyOfBool b := by
  simp [evalYagerFormula]

@[simp] theorem evalYagerFormula_and (p : ℝ) {x : Flag} (s : ExprList x) :
    evalYagerFormula p (.and x s) = yagerAnd p (s.toList.map (evalYagerFormula p)) := by
  simp [evalYagerFormula]

@[simp] theorem evalYagerFormula_or (p : ℝ) {x : Flag} (s : ExprList x) :
    evalYagerFormula p (.or x s) = yagerOr p (s.toList.map (evalYagerFormula p)) := by
  simp [evalYagerFormula]

@[simp] theorem evalYagerFormula_not (p : ℝ) (e : Expr boolTDef) :
    evalYagerFormula p (.not e) = fuzzyNot (evalYagerFormula p e) := by
  simp [evalYagerFormula]

@[simp] theorem evalYagerFormula_cmp_le (p : ℝ) {x : Flag} (e₁ e₂ : Expr .realT) :
    evalYagerFormula p (.cmp x .le e₁ e₂) = fuzzyLe (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalYagerFormula]

@[simp] theorem evalYagerFormula_cmp_eq (p : ℝ) {x : Flag} (e₁ e₂ : Expr .realT) :
    evalYagerFormula p (.cmp x .eq e₁ e₂) = fuzzyEq (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalYagerFormula]

/-- Range invariant: Yager interpretation maps every Boolean formula into `[0, 1]`. -/
theorem evalYagerFormula_mem_Icc (p : ℝ) {x : Flag} (e : Expr (.boolT x)) :
    evalYagerFormula p e ∈ Set.Icc (0 : ℝ) 1 := by
  induction e using Expr.boolRec with
  | hbool _ b =>
    rw [evalYagerFormula_bool]
    exact fuzzyOfBool_mem_Icc b
  | hand _ s ih =>
    rw [evalYagerFormula_and]
    simp only [yagerAnd, Set.mem_Icc]
    have hnn : 0 ≤ ((s.toList.map (evalYagerFormula p)).map (fun a ↦ (1 - a) ^ p)).sum := by
      apply list_sum_nonneg
      intro y hy
      rcases List.mem_map.1 hy with ⟨a, ha, rfl⟩
      rcases List.mem_map.1 ha with ⟨e', he', rfl⟩
      exact Real.rpow_nonneg (sub_nonneg.2 (ih e' he').2) p
    exact ⟨le_max_right _ _, max_le (by linarith [Real.rpow_nonneg hnn p⁻¹]) (by norm_num)⟩
  | hor _ s ih =>
    rw [evalYagerFormula_or]
    simp only [yagerOr, Set.mem_Icc]
    have hnn : 0 ≤ ((s.toList.map (evalYagerFormula p)).map (fun a ↦ a ^ p)).sum := by
      apply list_sum_nonneg
      intro y hy
      rcases List.mem_map.1 hy with ⟨a, ha, rfl⟩
      rcases List.mem_map.1 ha with ⟨e', he', rfl⟩
      exact Real.rpow_nonneg (ih e' he').1 p
    exact ⟨le_min (Real.rpow_nonneg hnn p⁻¹) (by norm_num), min_le_right _ _⟩
  | hnot _ ih =>
    rw [evalYagerFormula_not]
    exact fuzzyNot_mem_Icc ih
  | hcmp _ c _ _ =>
    cases c
    · rw [evalYagerFormula_cmp_le]; exact fuzzyLe_mem_Icc _ _
    · rw [evalYagerFormula_cmp_eq]; exact fuzzyEq_mem_Icc _ _

/-- Yager De Morgan law: `1 - yagerAnd p s = yagerOr p (s.map fuzzyNot)`. -/
theorem fuzzyNot_yagerAnd (p : ℝ) (s : List ℝ) :
    fuzzyNot (yagerAnd p s) = yagerOr p (s.map fuzzyNot) := by
  simp only [fuzzyNot, yagerAnd, yagerOr, List.map_map]
  have hcomp : ((fun a : ℝ ↦ a ^ p) ∘ fuzzyNot) = (fun a : ℝ ↦ (1 - a) ^ p) := rfl
  rw [hcomp]
  set r := (List.map (fun x ↦ (1 - x) ^ p) s).sum ^ p⁻¹
  rcases le_total (1 - r) 0 with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
    norm_num
  · rw [max_eq_left h, min_eq_left (by linarith)]
    ring

/-- Yager `n`-ary conjunction is commutative (Table 2). -/
theorem yager_commutative_and (p : ℝ) {x : Flag} :
    IsCommutativeAnd (evalYagerFormula p (x := x)) := by
  rw [isCommutativeAnd_iff]
  intro s₁ s₂ hperm
  simp only [evalYagerFormula_and, ExprList.toList_ofList, yagerAnd]
  rw [((hperm.map (evalYagerFormula p (x := x))).map (fun a ↦ (1 - a) ^ p)).sum_eq]

/-- Yager `n`-ary disjunction is commutative (Table 2). -/
theorem yager_commutative_or (p : ℝ) {x : Flag} :
    IsCommutativeOr (evalYagerFormula p (x := x)) := by
  rw [isCommutativeOr_iff]
  intro s₁ s₂ hperm
  simp only [evalYagerFormula_or, ExprList.toList_ofList, yagerOr]
  rw [((hperm.map (evalYagerFormula p (x := x))).map (fun a ↦ a ^ p)).sum_eq]

private theorem min_rpow_inv_rpow {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    (min (x ^ p⁻¹) 1) ^ p = min x 1 := by
  rcases le_total x 1 with h | h
  · have h1 : x ^ p⁻¹ ≤ 1 := by
      simpa using Real.rpow_le_rpow hx h (inv_nonneg.2 hp.le)
    rw [min_eq_left h1, min_eq_left h, Real.rpow_inv_rpow hx hp.ne']
  · have h1 : 1 ≤ x ^ p⁻¹ := by
      simpa using Real.rpow_le_rpow (by norm_num) h (inv_nonneg.2 hp.le)
    rw [min_eq_right h1, min_eq_right h, Real.one_rpow]

private theorem min_rpow_inv_add_eq {p u v : ℝ} (hp : 0 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min (((min (u ^ p⁻¹) 1) ^ p + v) ^ p⁻¹) 1 = min ((u + v) ^ p⁻¹) 1 := by
  rw [min_rpow_inv_rpow hp hu]
  rcases le_total u 1 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have h1 : 1 ≤ (1 + v) ^ p⁻¹ := by
      simpa using Real.rpow_le_rpow (by norm_num) (by linarith : (1 : ℝ) ≤ 1 + v)
        (inv_nonneg.2 hp.le)
    have h2 : 1 ≤ (u + v) ^ p⁻¹ := by
      simpa using Real.rpow_le_rpow (by norm_num) (by linarith : (1 : ℝ) ≤ u + v)
        (inv_nonneg.2 hp.le)
    rw [min_eq_right h1, min_eq_right h2]

private theorem one_sub_max_one_sub (r : ℝ) : 1 - max (1 - r) 0 = min r 1 := by
  rcases le_total (1 - r) 0 with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
    norm_num
  · rw [max_eq_left h, min_eq_left (by linarith)]
    ring

/-- Yager conjunction is associative for all `p > 0` (Table 2, Section 4.1 `Yager_andA`). -/
theorem yager_associative_and {p : ℝ} (hp : 0 < p) {x : Flag} :
    IsAssociativeAnd (evalYagerFormula p (x := x)) := by
  rw [isAssociativeAnd_iff]
  intro p₀ p₁ p₂
  have h0 := evalYagerFormula_mem_Icc p p₀
  have h1 := evalYagerFormula_mem_Icc p p₁
  have h2 := evalYagerFormula_mem_Icc p p₂
  simp only [evalYagerFormula_and, ExprList.toList_ofList, List.map_cons, List.map_nil, yagerAnd,
    List.sum_cons, List.sum_nil, add_zero]
  set a := (1 - evalYagerFormula p p₀) ^ p
  set b := (1 - evalYagerFormula p p₁) ^ p
  set c := (1 - evalYagerFormula p p₂) ^ p
  have ha : 0 ≤ a := Real.rpow_nonneg (sub_nonneg.2 h0.2) p
  have hb : 0 ≤ b := Real.rpow_nonneg (sub_nonneg.2 h1.2) p
  have hc : 0 ≤ c := Real.rpow_nonneg (sub_nonneg.2 h2.2) p
  suffices h : 1 - max (1 - ((1 - max (1 - (a + b) ^ p⁻¹) 0) ^ p + c) ^ p⁻¹) 0 =
      1 - max (1 - (a + (1 - max (1 - (b + c) ^ p⁻¹) 0) ^ p) ^ p⁻¹) 0 by linarith
  rw [one_sub_max_one_sub, one_sub_max_one_sub, one_sub_max_one_sub, one_sub_max_one_sub]
  rw [min_rpow_inv_add_eq hp (add_nonneg ha hb) hc]
  rw [add_comm a ((min ((b + c) ^ p⁻¹) 1) ^ p), min_rpow_inv_add_eq hp (add_nonneg hb hc) ha]
  ring_nf

/-- Yager disjunction is associative for all `p > 0` (Table 2). -/
theorem yager_associative_or {p : ℝ} (hp : 0 < p) {x : Flag} :
    IsAssociativeOr (evalYagerFormula p (x := x)) := by
  rw [isAssociativeOr_iff]
  intro p₀ p₁ p₂
  have h0 := evalYagerFormula_mem_Icc p p₀
  have h1 := evalYagerFormula_mem_Icc p p₁
  have h2 := evalYagerFormula_mem_Icc p p₂
  simp only [evalYagerFormula_or, ExprList.toList_ofList, List.map_cons, List.map_nil, yagerOr,
    List.sum_cons, List.sum_nil, add_zero]
  set a := (evalYagerFormula p p₀) ^ p
  set b := (evalYagerFormula p p₁) ^ p
  set c := (evalYagerFormula p p₂) ^ p
  have ha : 0 ≤ a := Real.rpow_nonneg h0.1 p
  have hb : 0 ≤ b := Real.rpow_nonneg h1.1 p
  have hc : 0 ≤ c := Real.rpow_nonneg h2.1 p
  rw [min_rpow_inv_add_eq hp (add_nonneg ha hb) hc]
  rw [add_comm a ((min ((b + c) ^ p⁻¹) 1) ^ p), min_rpow_inv_add_eq hp (add_nonneg hb hc) ha]
  ring_nf

/-- Yager conjunction is not idempotent for any `p > 0` (Table 2). -/
theorem yager_not_idempotent_and {p : ℝ} (hp : 0 < p) {x : Flag} :
    ¬IsIdempotentAnd (evalYagerFormula p (x := x)) := by
  rw [isIdempotentAnd_iff]
  intro hidem
  let e : Expr (.boolT x) := Expr.eq (.real 1) (.real 3)
  have h := hidem 1 e
  simp only [evalYagerFormula_and, ExprList.toList_ofList, List.replicate_succ, List.replicate_zero,
    List.map_cons, List.map_nil, yagerAnd, List.sum_cons, List.sum_nil, add_zero, e,
    evalYagerFormula_cmp_eq, evalRealExpr_real, fuzzyEq_one_three] at h
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at h
  have hsum : (1 / 2 : ℝ) ^ p + (1 / 2 : ℝ) ^ p = 2 * (1 / 2 : ℝ) ^ p := by ring
  rw [hsum, Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) p),
      Real.rpow_rpow_inv (by norm_num) hp.ne'] at h
  have h2gt : (1 : ℝ) < (2 : ℝ) ^ p⁻¹ := Real.one_lt_rpow (by norm_num) (inv_pos.2 hp)
  have hlt : 1 - (2 : ℝ) ^ p⁻¹ * (1 / 2) < 1 / 2 := by linarith
  have hmax : max (1 - (2 : ℝ) ^ p⁻¹ * (1 / 2)) 0 < 1 / 2 := max_lt hlt (by norm_num)
  linarith

/-- Yager disjunction is not idempotent for any `p > 0` (Table 2). -/
theorem yager_not_idempotent_or {p : ℝ} (hp : 0 < p) {x : Flag} :
    ¬IsIdempotentOr (evalYagerFormula p (x := x)) := by
  rw [isIdempotentOr_iff]
  intro hidem
  let e : Expr (.boolT x) := Expr.eq (.real 1) (.real 3)
  have h := hidem 1 e
  simp only [evalYagerFormula_or, ExprList.toList_ofList, List.replicate_succ, List.replicate_zero,
    List.map_cons, List.map_nil, yagerOr, List.sum_cons, List.sum_nil, add_zero, e,
    evalYagerFormula_cmp_eq, evalRealExpr_real, fuzzyEq_one_three] at h
  have hsum : (1 / 2 : ℝ) ^ p + (1 / 2 : ℝ) ^ p = 2 * (1 / 2 : ℝ) ^ p := by ring
  rw [hsum, Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) p),
      Real.rpow_rpow_inv (by norm_num) hp.ne'] at h
  have h2gt : (1 : ℝ) < (2 : ℝ) ^ p⁻¹ := Real.one_lt_rpow (by norm_num) (inv_pos.2 hp)
  have hgt : 1 / 2 < (2 : ℝ) ^ p⁻¹ * (1 / 2) := by linarith
  have hmin : 1 / 2 < min ((2 : ℝ) ^ p⁻¹ * (1 / 2)) 1 := lt_min hgt (by norm_num)
  linarith

/-- Yager fuzzy logic is unsound for every `p > 0`: taking `k = ⌈2^p⌉` copies of `(1 = 3)` in a
disjunction evaluates to `1 = ⟦True⟧_Y` while its Boolean value is `false` (Table 2,
Example 4). -/
theorem yager_not_sound {p : ℝ} (hp : 0 < p) {x : Flag} :
    ¬IsSound (evalYagerFormula p (x := x)) := by
  rw [isSound_iff]
  intro hsound
  let e₀ : Expr (.boolT x) := Expr.eq (.real 1) (.real 3)
  let k : ℕ := Nat.ceil ((2 : ℝ) ^ p)
  let e : Expr (.boolT x) := Expr.orList x (List.replicate k e₀)
  have heval : evalYagerFormula p e = evalYagerFormula p (.bool x true) := by
    simp only [e, e₀, evalYagerFormula_or, ExprList.toList_ofList, List.map_replicate, yagerOr,
      List.sum_replicate, nsmul_eq_mul, evalYagerFormula_cmp_eq, evalRealExpr_real,
      fuzzyEq_one_three, evalYagerFormula_bool, fuzzyOfBool_true]
    have hk : (2 : ℝ) ^ p ≤ (k : ℝ) := Nat.le_ceil _
    have hpow : (1 / 2 : ℝ) ^ p = ((2 : ℝ) ^ p)⁻¹ := by
      rw [one_div, Real.inv_rpow (by norm_num)]
    have hge1 : 1 ≤ (k : ℝ) * (1 / 2 : ℝ) ^ p := by
      rw [hpow, ← div_eq_mul_inv]
      have hpos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
      exact (one_le_div hpos).2 hk
    have hrpow : 1 ≤ ((k : ℝ) * (1 / 2 : ℝ) ^ p) ^ p⁻¹ := by
      simpa using Real.rpow_le_rpow (by norm_num) hge1 (inv_nonneg.2 hp.le)
    exact min_eq_right hrpow
  have hbool := hsound e true heval
  simp only [e, e₀, evalBoolFormula_or, ExprList.toList_ofList, List.any_eq_true,
    List.mem_replicate] at hbool
  rcases hbool with ⟨e', ⟨_, rfl⟩, he'⟩
  have h13 := (evalBoolFormula_cmp_eq_eq_true _ _).1 he'
  simp only [evalRealExpr_real] at h13
  norm_num at h13

/-! ### 4. Product Fuzzy Logic -/

/-- Product `n`-ary conjunction `∏ a` (Table 1). -/
def productAnd (s : List ℝ) : ℝ :=
  s.prod

/-- Formula characterization of `productAnd`. -/
theorem productAnd_eq_prod (s : List ℝ) : productAnd s = s.prod := by rfl

/-- Product `n`-ary disjunction `fold (fun x y ↦ x + y - x * y) 0 s` (Table 1). -/
def productOr (s : List ℝ) : ℝ :=
  s.foldr (fun x y ↦ x + y - x * y) 0

/-- Product interpretation of Boolean LDL formulas (`⟦·⟧_P`, Table 1). -/
noncomputable def evalProductFormula {x : Flag} : Expr (.boolT x) → ℝ :=
  evalRealFormula fuzzyOfBool productAnd productOr fuzzyNot fuzzyLe fuzzyEq

/-- Full Product interpretation on all LDL types (`⟦·⟧_P`, Table 1). -/
noncomputable def evalProduct : {t : LDLType} → Expr t → TypeTranslation t :=
  evalReal fuzzyOfBool productAnd productOr fuzzyNot fuzzyLe fuzzyEq

/-- Product interpretation using Table 1's literal `≤` formula (`fuzzyLeLiteral`), used solely to
document the unsoundness of the un-repaired denominator on negative sums. -/
noncomputable def evalProductLiteralFormula {x : Flag} : Expr (.boolT x) → ℝ :=
  evalRealFormula fuzzyOfBool productAnd productOr fuzzyNot fuzzyLeLiteral fuzzyEq

@[simp] theorem evalProductFormula_bool {x : Flag} (b : Bool) :
    evalProductFormula (.bool x b) = fuzzyOfBool b := by
  simp [evalProductFormula]

@[simp] theorem evalProductFormula_and {x : Flag} (s : ExprList x) :
    evalProductFormula (.and x s) = productAnd (s.toList.map evalProductFormula) := by
  simp [evalProductFormula]

@[simp] theorem evalProductFormula_or {x : Flag} (s : ExprList x) :
    evalProductFormula (.or x s) = productOr (s.toList.map evalProductFormula) := by
  simp [evalProductFormula]

@[simp] theorem evalProductFormula_not (e : Expr boolTDef) :
    evalProductFormula (.not e) = fuzzyNot (evalProductFormula e) := by
  simp [evalProductFormula]

@[simp] theorem evalProductFormula_cmp_le {x : Flag} (e₁ e₂ : Expr .realT) :
    evalProductFormula (.cmp x .le e₁ e₂) = fuzzyLe (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalProductFormula]

@[simp] theorem evalProductFormula_cmp_eq {x : Flag} (e₁ e₂ : Expr .realT) :
    evalProductFormula (.cmp x .eq e₁ e₂) = fuzzyEq (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalProductFormula]

/-- Closed-form De Morgan characterization of `productOr`: `productOr s = 1 - ∏ (1 - a)`. -/
theorem productOr_eq_one_sub_prod (s : List ℝ) :
    productOr s = 1 - (s.map fuzzyNot).prod := by
  induction s with
  | nil => simp [productOr]
  | cons a t ih =>
    simp only [productOr, List.foldr_cons, List.map_cons, List.prod_cons, fuzzyNot] at ih ⊢
    rw [ih]
    ring

/-- Product De Morgan law: `1 - productAnd s = productOr (s.map fuzzyNot)`. -/
theorem fuzzyNot_productAnd (s : List ℝ) :
    fuzzyNot (productAnd s) = productOr (s.map fuzzyNot) := by
  rw [productOr_eq_one_sub_prod, List.map_map]
  have hcomp : fuzzyNot ∘ fuzzyNot = id := by
    funext a
    simp [fuzzyNot]
  rw [hcomp, List.map_id]
  rfl

private theorem list_prod_mem_Icc {s : List ℝ} (hs : ∀ a ∈ s, a ∈ Set.Icc (0 : ℝ) 1) :
    s.prod ∈ Set.Icc (0 : ℝ) 1 := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have ha := hs a List.mem_cons_self
    have ht := ih (fun b hb ↦ hs b (List.mem_cons_of_mem a hb))
    simp only [List.prod_cons, Set.mem_Icc] at ha ht ⊢
    refine ⟨mul_nonneg ha.1 ht.1, ?_⟩
    calc a * t.prod ≤ 1 * 1 := mul_le_mul ha.2 ht.2 ht.1 (by norm_num)
      _ = 1 := mul_one 1

/-- Range invariant: Product interpretation maps every Boolean formula into `[0, 1]`. -/
theorem evalProductFormula_mem_Icc {x : Flag} (e : Expr (.boolT x)) :
    evalProductFormula e ∈ Set.Icc (0 : ℝ) 1 := by
  induction e using Expr.boolRec with
  | hbool _ b =>
    rw [evalProductFormula_bool]
    exact fuzzyOfBool_mem_Icc b
  | hand _ s ih =>
    rw [evalProductFormula_and]
    simp only [productAnd]
    refine list_prod_mem_Icc (fun a ha ↦ ?_)
    rcases List.mem_map.1 ha with ⟨e', he', rfl⟩
    exact ih e' he'
  | hor _ s ih =>
    rw [evalProductFormula_or, productOr_eq_one_sub_prod]
    apply fuzzyNot_mem_Icc
    refine list_prod_mem_Icc (fun a ha ↦ ?_)
    rcases List.mem_map.1 ha with ⟨b, hb, rfl⟩
    rcases List.mem_map.1 hb with ⟨e', he', rfl⟩
    exact fuzzyNot_mem_Icc (ih e' he')
  | hnot _ ih =>
    rw [evalProductFormula_not]
    exact fuzzyNot_mem_Icc ih
  | hcmp _ c _ _ =>
    cases c
    · rw [evalProductFormula_cmp_le]; exact fuzzyLe_mem_Icc _ _
    · rw [evalProductFormula_cmp_eq]; exact fuzzyEq_mem_Icc _ _

/-- Product `n`-ary conjunction is commutative (Table 2). -/
theorem product_commutative_and {x : Flag} : IsCommutativeAnd (evalProductFormula (x := x)) := by
  rw [isCommutativeAnd_iff]
  intro s₁ s₂ hperm
  simp only [evalProductFormula_and, ExprList.toList_ofList, productAnd]
  exact (hperm.map _).prod_eq

/-- Product `n`-ary disjunction is commutative (Table 2). -/
theorem product_commutative_or {x : Flag} : IsCommutativeOr (evalProductFormula (x := x)) := by
  rw [isCommutativeOr_iff]
  intro s₁ s₂ hperm
  simp only [evalProductFormula_or, ExprList.toList_ofList, productOr_eq_one_sub_prod]
  rw [((hperm.map _).map fuzzyNot).prod_eq]

/-- Product conjunction is associative (Table 2). -/
theorem product_associative_and {x : Flag} : IsAssociativeAnd (evalProductFormula (x := x)) := by
  rw [isAssociativeAnd_iff]
  intro p₀ p₁ p₂
  simp only [evalProductFormula_and, ExprList.toList_ofList, List.map_cons, List.map_nil,
    productAnd, List.prod_cons, List.prod_nil, mul_one]
  ring

/-- Product disjunction is associative (Table 2). -/
theorem product_associative_or {x : Flag} : IsAssociativeOr (evalProductFormula (x := x)) := by
  rw [isAssociativeOr_iff]
  intro p₀ p₁ p₂
  simp only [evalProductFormula_or, ExprList.toList_ofList, List.map_cons, List.map_nil,
    productOr, List.foldr_cons, List.foldr_nil]
  ring

/-- Product conjunction is not idempotent (Table 2). -/
theorem product_not_idempotent_and {x : Flag} : ¬IsIdempotentAnd (evalProductFormula (x := x)) := by
  rw [isIdempotentAnd_iff]
  intro hidem
  let e : Expr (.boolT x) := Expr.eq (.real 1) (.real 3)
  have h := hidem 1 e
  simp only [evalProductFormula_and, ExprList.toList_ofList, List.replicate_succ,
    List.replicate_zero, List.map_cons, List.map_nil, productAnd, List.prod_cons, List.prod_nil,
    e, evalProductFormula_cmp_eq, evalRealExpr_real, fuzzyEq_one_three] at h
  norm_num at h

/-- Product disjunction is not idempotent (Table 2). -/
theorem product_not_idempotent_or {x : Flag} : ¬IsIdempotentOr (evalProductFormula (x := x)) := by
  rw [isIdempotentOr_iff]
  intro hidem
  let e : Expr (.boolT x) := Expr.eq (.real 1) (.real 3)
  have h := hidem 1 e
  simp only [evalProductFormula_or, ExprList.toList_ofList, List.replicate_succ,
    List.replicate_zero, List.map_cons, List.map_nil, productOr, List.foldr_cons, List.foldr_nil,
    e, evalProductFormula_cmp_eq, evalRealExpr_real, fuzzyEq_one_three] at h
  norm_num at h

private theorem list_prod_eq_one_iff {s : List ℝ} (hs : ∀ a ∈ s, a ∈ Set.Icc (0 : ℝ) 1) :
    s.prod = 1 ↔ ∀ a ∈ s, a = 1 := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have ha := hs a List.mem_cons_self
    have ht_mem : ∀ b ∈ t, b ∈ Set.Icc (0 : ℝ) 1 := fun b hb ↦ hs b (List.mem_cons_of_mem a hb)
    have ht := list_prod_mem_Icc ht_mem
    simp only [List.prod_cons, List.mem_cons, forall_eq_or_imp]
    rw [← ih ht_mem]
    constructor
    · intro h
      have ha1 : a = 1 := by
        by_contra hne
        have hlt : a < 1 := lt_of_le_of_ne ha.2 hne
        have hprod : a * t.prod < 1 := by
          calc a * t.prod ≤ a * 1 := mul_le_mul_of_nonneg_left ht.2 ha.1
            _ = a := mul_one a
            _ < 1 := hlt
        linarith
      subst ha1
      exact ⟨rfl, by simpa using h⟩
    · rintro ⟨rfl, h2⟩
      simp [h2]

/-- Soundness of Product fuzzy logic on the full fragment including negation (Table 2,
Section 4.2 `soundness`). -/
theorem product_soundness {x : Flag} : IsSound (evalProductFormula (x := x)) := by
  rw [isSound_iff]
  intro e
  induction e using Expr.boolRec with
  | hbool _ b₀ =>
    intro b h
    cases b₀ <;> cases b <;> simp at h ⊢
  | hand _ s ih =>
    intro b h
    have hmem : ∀ a ∈ s.toList.map evalProductFormula, a ∈ Set.Icc (0 : ℝ) 1 := by
      intro a ha
      rcases List.mem_map.1 ha with ⟨e', _, rfl⟩
      exact evalProductFormula_mem_Icc e'
    cases b
    · simp only [evalProductFormula_and, evalProductFormula_bool, fuzzyOfBool_false,
        productAnd] at h
      rw [List.prod_eq_zero_iff] at h
      rcases List.mem_map.1 h with ⟨e', he', he'0⟩
      have hbf : evalBoolFormula e' = false :=
        ih e' he' false (by simp only [evalProductFormula_bool, fuzzyOfBool_false]; exact he'0)
      rw [evalBoolFormula_and, Bool.eq_false_iff]
      intro hall
      rw [List.all_eq_true] at hall
      exact Bool.false_ne_true (hbf ▸ hall e' he')
    · simp only [evalProductFormula_and, evalProductFormula_bool, fuzzyOfBool_true,
        productAnd] at h
      have hall := (list_prod_eq_one_iff hmem).1 h
      simp only [evalBoolFormula_and, List.all_eq_true]
      intro e' he'
      exact ih e' he' true (by
        simp only [evalProductFormula_bool, fuzzyOfBool_true]
        exact hall _ (List.mem_map_of_mem he'))
  | hor _ s ih =>
    intro b h
    have hmem : ∀ a ∈ (s.toList.map evalProductFormula).map fuzzyNot, a ∈ Set.Icc (0 : ℝ) 1 := by
      intro a ha
      rcases List.mem_map.1 ha with ⟨b, hb, rfl⟩
      rcases List.mem_map.1 hb with ⟨e', _, rfl⟩
      exact fuzzyNot_mem_Icc (evalProductFormula_mem_Icc e')
    cases b
    · simp only [evalProductFormula_or, evalProductFormula_bool, fuzzyOfBool_false,
        productOr_eq_one_sub_prod] at h
      have hprod1 : ((s.toList.map evalProductFormula).map fuzzyNot).prod = 1 := by linarith
      have hall := (list_prod_eq_one_iff hmem).1 hprod1
      simp only [evalBoolFormula_or, List.any_eq_false]
      intro e' he'
      have he'0 : evalProductFormula e' = 0 := by
        have hnot1 := hall _ (List.mem_map_of_mem (f := fuzzyNot) (List.mem_map_of_mem he'))
        simp only [fuzzyNot] at hnot1
        linarith
      have hf := ih e' he' false (by
        simp only [evalProductFormula_bool, fuzzyOfBool_false]; exact he'0)
      simp [hf]
    · simp only [evalProductFormula_or, evalProductFormula_bool, fuzzyOfBool_true,
        productOr_eq_one_sub_prod] at h
      have hprod0 : ((s.toList.map evalProductFormula).map fuzzyNot).prod = 0 := by linarith
      rw [List.prod_eq_zero_iff] at hprod0
      rcases List.mem_map.1 hprod0 with ⟨v, hv, hv0⟩
      rcases List.mem_map.1 hv with ⟨e', he', rfl⟩
      have he'1 : evalProductFormula e' = 1 := by simp only [fuzzyNot] at hv0; linarith
      have hbt := ih e' he' true (by
        simp only [evalProductFormula_bool, fuzzyOfBool_true]; exact he'1)
      simp only [evalBoolFormula_or, List.any_eq_true]
      exact ⟨e', he', hbt⟩
  | hnot e ih =>
    intro b h
    cases b
    · simp only [evalProductFormula_not, evalProductFormula_bool, fuzzyNot, fuzzyOfBool_false] at h
      have ht : evalBoolFormula e = true := ih true (by
        simp only [evalProductFormula_bool, fuzzyOfBool_true]; linarith)
      simp [ht]
    · simp only [evalProductFormula_not, evalProductFormula_bool, fuzzyNot, fuzzyOfBool_true] at h
      have hf : evalBoolFormula e = false := ih false (by
        simp only [evalProductFormula_bool, fuzzyOfBool_false]; linarith)
      simp [hf]
  | hcmp _ c e₁ e₂ =>
    intro b h
    cases c <;> cases b
    · simp only [evalProductFormula_cmp_le, evalProductFormula_bool, fuzzyOfBool_false] at h
      exact (evalBoolFormula_cmp_le_eq_false e₁ e₂).2 (fuzzyLe_not_le_of_eq_zero h)
    · simp only [evalProductFormula_cmp_le, evalProductFormula_bool, fuzzyOfBool_true] at h
      exact (evalBoolFormula_cmp_le_eq_true e₁ e₂).2 ((fuzzyLe_eq_one_iff _ _).1 h)
    · simp only [evalProductFormula_cmp_eq, evalProductFormula_bool, fuzzyOfBool_false] at h
      exact (evalBoolFormula_cmp_eq_eq_false e₁ e₂).2 (fuzzyEq_ne_of_eq_zero h)
    · simp only [evalProductFormula_cmp_eq, evalProductFormula_bool, fuzzyOfBool_true] at h
      exact (evalBoolFormula_cmp_eq_eq_true e₁ e₂).2 ((fuzzyEq_eq_one_iff _ _).1 h)

/-- Counterexample showing that Table 1's literal `≤` formula (`main.tex:677`, without `|x + y|`)
makes Product fuzzy logic unsound on `(-2) ≤ 1` (false-negative witness). -/
theorem product_literal_not_sound {x : Flag} : ¬IsSound (evalProductLiteralFormula (x := x)) := by
  rw [isSound_iff]
  intro hsound
  let e : Expr (.boolT x) := Expr.le (.real (-2)) (.real 1)
  have heval : evalProductLiteralFormula e = evalProductLiteralFormula (.bool x false) := by
    simp [e, evalProductLiteralFormula, fuzzyLeLiteral_neg_two_one]
  have hbool := hsound e false heval
  have hnotle := (evalBoolFormula_cmp_le_eq_false _ _).1 hbool
  simp only [evalRealExpr_real] at hnotle
  exact hnotle (by norm_num)

end Papers.arxiv_2403_13700
