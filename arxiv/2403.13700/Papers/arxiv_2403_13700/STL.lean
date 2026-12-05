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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.EReal.Operations
public import Papers.arxiv_2403_13700.Syntax
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# STL Differentiable Logic on `ℝ` and `EReal`

This module formalizes both the real-valued (`True ↦ 1`, `False ↦ -1`) and extended-real
(`True ↦ ⊤`, `False ↦ ⊥`) semantics of the Signal Temporal Logic (STL) differentiable logic
(Table 1, Fig. 3, Fig. 4, Section 4.1, Section 4.2, and Table 3 `stl.v` / `stl_ereal.v`) from
Affeldt, Bruni, Komendantskaya, Ślusarz, and Stark, *"Taming Differentiable Logics with Coq
Formalisation"* (`arXiv:2403.13700`).

## Main definitions

- `listMin`, `minDev`, `stlAndGt0`, `stlAndLt0`, `stlAnd`, `stlOr`: STL `n`-ary conjunction and
  disjunction parameterized by `ν > 0` (Table 1, Fig. 3, Fig. 4).
- `evalSTLFormula`, `evalSTL`: Real-valued STL interpretation (`stl_translation`, Fig. 3).
- `evalSTLERealFormula`, `evalSTLEReal`: Extended-real STL interpretation (`stl_ereal.v`,
  Section 4.2).
- `isSTL`, `isSTLEReal`: Interval truth predicates (`is_stl`, Section 4.2).

## Main results

- `evalSTLFormula_epsDeltaRobust`: Evaluates Example 5 (`epsDeltaRobust`) to
  `δ - ‖f(x) - f(v)‖_{L∞}`, matching Example 3.
- Logical properties (Table 2): commutativity, idempotence, De Morgan duality, and failure of
  associativity (`stl_not_associative_and`, `stl_not_associative_or`, and `EReal` counterparts)
  for every `ν > 0`.
- Soundness (Table 2, Section 4.2):
  - `stl_nary_inversion_and_true` (`stl_nary_inversion_andE1`) and full `and`/`or` inversion
    lemmas.
  - `stl_soundness` (`stl_soundness`, Section 4.2) on the negation-free fragment `Expr boolTUndef`.
  - `stl_not_sound_with_neg`: Counterexample `¬(3 = 3)` refuting interval soundness on
    `Expr boolTDef` (Section 4.2).
  - `stl_ereal_soundness_interval` and `stl_ereal_soundness` (Definition 1) on `Expr boolTUndef`.
  - `stl_ereal_finite_of_noBool`: Constant-free formulas never evaluate to `⊥` or `⊤`
    (Section 4.2).
-/

public section

namespace Papers.arxiv_2403_13700

/-! ### 1. STL List Operations (Table 1, Fig. 3, Fig. 4) -/

/-- Iterated minimum of a nonempty list `a₀ :: s` (`\big[minr/a0]_(i <- A) i`, Fig. 3). -/
def listMin (a₀ : ℝ) (s : List ℝ) : ℝ :=
  s.foldr min a₀

/-- Relative deviation from the minimum (`min_dev`, Fig. 4): `(x - r) * r⁻¹` where
`r = a.foldr min x`. -/
noncomputable def minDev (x : ℝ) (a : List ℝ) : ℝ :=
  let r := a.foldr min x
  (x - r) * r⁻¹

/-- Positive-minimum branch of STL `n`-ary conjunction (`stl_and_gt0`, Fig. 4). -/
noncomputable def stlAndGt0 (ν : ℝ) (a : List ℝ) : ℝ :=
  (a.map (fun x ↦ x * Real.exp (-ν * minDev x a))).sum *
    ((a.map (fun x ↦ Real.exp (-ν * minDev x a))).sum)⁻¹

/-- Negative-minimum branch of STL `n`-ary conjunction (`stl_and_lt0`, Fig. 4). -/
noncomputable def stlAndLt0 (ν : ℝ) (a : List ℝ) : ℝ :=
  (a.map (fun x ↦ a.foldr min x * Real.exp (minDev x a) *
      Real.exp (ν * minDev x a))).sum *
    ((a.map (fun x ↦ Real.exp (ν * minDev x a))).sum)⁻¹

/-- Full real-valued STL `n`-ary conjunction (`and_S`, Table 1 and Fig. 3; `1` on `[]`). -/
noncomputable def stlAnd (ν : ℝ) : List ℝ → ℝ
  | [] => 1
  | a₀ :: s =>
    let aMin := listMin a₀ s
    if aMin < 0 then stlAndLt0 ν (a₀ :: s)
    else if 0 < aMin then stlAndGt0 ν (a₀ :: s)
    else 0

/-- Full real-valued STL `n`-ary disjunction (`or_S`, Table 1), defined by De Morgan duality. -/
noncomputable def stlOr (ν : ℝ) (a : List ℝ) : ℝ :=
  -stlAnd ν (a.map (fun x ↦ -x))

/-- Truth-value interpretation of Boolean literals in real-valued STL (`True ↦ 1`, `False ↦ -1`,
Section 4.2). -/
def stlOfBool (b : Bool) : ℝ :=
  if b then 1 else -1

/-- STL negation `-a` (Table 1, Fig. 3). -/
def stlNot (a : ℝ) : ℝ :=
  -a

/-- STL less-than-or-equal comparison `y - x` (Table 1, Fig. 3). -/
def stlLe (x y : ℝ) : ℝ :=
  y - x

/-- STL equality comparison `-|y - x|` (Table 1). -/
def stlEq (x y : ℝ) : ℝ :=
  -|y - x|

/-- Real-valued STL interpretation of Boolean LDL formulas (`stl_translation`, Fig. 3). -/
noncomputable def evalSTLFormula (ν : ℝ) {x : Flag} : Expr (.boolT x) → ℝ :=
  evalRealFormula stlOfBool (stlAnd ν) (stlOr ν) stlNot stlLe stlEq

/-- Full real-valued STL interpretation on all LDL types (`stl_translation`, Fig. 3). -/
noncomputable def evalSTL (ν : ℝ) : {t : LDLType} → Expr t → TypeTranslation t :=
  evalReal stlOfBool (stlAnd ν) (stlOr ν) stlNot stlLe stlEq

/-- Interval truth predicate for real-valued STL (`is_stl`, Section 4.2): `0 ≤ x` for `true`,
`x < 0` for `false`. -/
def isSTL (b : Bool) (x : ℝ) : Prop :=
  if b then 0 ≤ x else x < 0

@[simp] theorem stlOfBool_true : stlOfBool true = 1 := by simp [stlOfBool]

@[simp] theorem stlOfBool_false : stlOfBool false = -1 := by simp [stlOfBool]

@[simp] theorem isSTL_true (x : ℝ) : isSTL true x ↔ 0 ≤ x := by simp [isSTL]

@[simp] theorem isSTL_false (x : ℝ) : isSTL false x ↔ x < 0 := by simp [isSTL]

@[simp] theorem evalSTLFormula_bool (ν : ℝ) {x : Flag} (b : Bool) :
    evalSTLFormula ν (.bool x b) = stlOfBool b := by
  simp [evalSTLFormula]

@[simp] theorem evalSTLFormula_and (ν : ℝ) {x : Flag} (s : ExprList x) :
    evalSTLFormula ν (.and x s) = stlAnd ν (s.toList.map (evalSTLFormula ν)) := by
  simp [evalSTLFormula]

@[simp] theorem evalSTLFormula_or (ν : ℝ) {x : Flag} (s : ExprList x) :
    evalSTLFormula ν (.or x s) = stlOr ν (s.toList.map (evalSTLFormula ν)) := by
  simp [evalSTLFormula]

@[simp] theorem evalSTLFormula_not (ν : ℝ) (e : Expr boolTDef) :
    evalSTLFormula ν (.not e) = -evalSTLFormula ν e := by
  simp [evalSTLFormula, stlNot]

@[simp] theorem evalSTLFormula_cmp_le (ν : ℝ) {x : Flag} (e₁ e₂ : Expr .realT) :
    evalSTLFormula ν (.cmp x .le e₁ e₂) = evalRealExpr e₂ - evalRealExpr e₁ := by
  simp [evalSTLFormula, stlLe]

@[simp] theorem evalSTLFormula_cmp_eq (ν : ℝ) {x : Flag} (e₁ e₂ : Expr .realT) :
    evalSTLFormula ν (.cmp x .eq e₁ e₂) = -|evalRealExpr e₂ - evalRealExpr e₁| := by
  simp [evalSTLFormula, stlEq]

/-- STL evaluation of the `ε`-`δ`-robustness running example matches Example 3 (`main.tex:521`):
`⟦‖f(x) - f(v)‖_{L∞} ≤ δ⟧_STL = δ - ‖f(x) - f(v)‖_{L∞}`. -/
theorem evalSTLFormula_epsDeltaRobust (ν : ℝ) {n m : ℕ} (delta : Expr .realT)
    (f : Expr (.funT (n + 1) (m + 1))) (v x : Expr (.vectorT (n + 1))) :
    evalSTLFormula ν (epsDeltaRobust delta f v x) =
      evalRealExpr delta - ‖evalFunExpr f (evalVecExpr x) - evalFunExpr f (evalVecExpr v)‖ := by
  rw [evalSTLFormula, evalRealFormula_epsDeltaRobust, stlLe]

/-! ### 2. `listMin` and `minDev` Algebraic Lemmas -/

/-- `listMin a₀ s` is a lower bound for all elements of `a₀ :: s`. -/
theorem listMin_le_of_mem {a₀ : ℝ} {s : List ℝ} {x : ℝ} (hx : x ∈ a₀ :: s) :
    listMin a₀ s ≤ x := by
  induction s generalizing a₀ with
  | nil =>
    simp only [List.mem_singleton] at hx
    subst hx
    simp [listMin]
  | cons b t ih =>
    simp only [listMin, List.foldr_cons]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hmem
    · exact min_le_of_right_le (ih List.mem_cons_self)
    · exact min_le_left x _
    · exact min_le_of_right_le (ih (List.mem_cons_of_mem a₀ hmem))

/-- `listMin a₀ s` is attained by some element of `a₀ :: s`. -/
theorem listMin_mem (a₀ : ℝ) (s : List ℝ) : listMin a₀ s ∈ a₀ :: s := by
  induction s with
  | nil => simp [listMin]
  | cons b t ih =>
    simp only [listMin, List.foldr_cons]
    rcases min_choice b (t.foldr min a₀) with h | h
    · rw [h]; exact List.mem_cons_of_mem a₀ List.mem_cons_self
    · rw [h]
      simp only [List.mem_cons] at ih ⊢
      rcases ih with h1 | h2
      · left; exact h1
      · right; right; exact h2

/-- Universal characterization of `r ≤ listMin a₀ s`. -/
theorem le_listMin_iff {a₀ r : ℝ} {s : List ℝ} :
    r ≤ listMin a₀ s ↔ ∀ x ∈ a₀ :: s, r ≤ x := by
  constructor
  · intro hr x hx
    exact hr.trans (listMin_le_of_mem hx)
  · intro hall
    exact hall (listMin a₀ s) (listMin_mem a₀ s)

/-- Universal characterization of `r < listMin a₀ s`. -/
theorem lt_listMin_iff {a₀ r : ℝ} {s : List ℝ} :
    r < listMin a₀ s ↔ ∀ x ∈ a₀ :: s, r < x := by
  constructor
  · intro hr x hx
    exact lt_of_lt_of_le hr (listMin_le_of_mem hx)
  · intro hall
    exact hall (listMin a₀ s) (listMin_mem a₀ s)

/-- Folding `min` with initial value `x` over a list `a` equals `min x (listMin a₀ s)`. -/
theorem foldr_min_eq_min_listMin (x a₀ : ℝ) (s : List ℝ) :
    (a₀ :: s).foldr min x = min x (listMin a₀ s) := by
  induction s with
  | nil => simp [listMin, min_comm]
  | cons b t ih =>
    simp only [List.foldr_cons, listMin] at ih ⊢
    rw [min_left_comm a₀ b, ih, min_left_comm x b]

/-- For any element `x ∈ a₀ :: s`, folding `min` with initial value `x` recovers `listMin a₀ s`. -/
theorem foldr_min_eq_listMin_of_mem {a₀ : ℝ} {s : List ℝ} {x : ℝ} (hx : x ∈ a₀ :: s) :
    (a₀ :: s).foldr min x = listMin a₀ s := by
  rw [foldr_min_eq_min_listMin, min_eq_right (listMin_le_of_mem hx)]

/-- Permutation invariance of `a.foldr min x`. -/
theorem foldr_min_perm {s₁ s₂ : List ℝ} (h : s₁.Perm s₂) (x : ℝ) :
    s₁.foldr min x = s₂.foldr min x := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.foldr_cons]; congr 1
  | swap a b t => simp only [List.foldr_cons]; rw [min_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Permutation invariance of `listMin` on nonempty lists. -/
theorem listMin_perm {a₀ b₀ : ℝ} {s₁ s₂ : List ℝ} (h : (a₀ :: s₁).Perm (b₀ :: s₂)) :
    listMin a₀ s₁ = listMin b₀ s₂ := by
  apply le_antisymm
  · rw [le_listMin_iff]
    intro x hx
    exact listMin_le_of_mem (h.symm.subset hx)
  · rw [le_listMin_iff]
    intro x hx
    exact listMin_le_of_mem (h.subset hx)

/-- `listMin` of a replicated list equals the replicated value. -/
theorem listMin_replicate (n : ℕ) (a : ℝ) : listMin a (List.replicate n a) = a := by
  induction n with
  | zero => simp [listMin]
  | succ k ih =>
    simp only [listMin, List.replicate_succ, List.foldr_cons] at ih ⊢
    rw [ih, min_self]

/-- `minDev` is invariant under permutations of its list argument. -/
theorem minDev_perm {s₁ s₂ : List ℝ} (h : s₁.Perm s₂) (x : ℝ) :
    minDev x s₁ = minDev x s₂ := by
  simp only [minDev, foldr_min_perm h x]

/-- On a replicated list of `a`, `minDev a (replicate (M + 1) a) = 0`. -/
theorem minDev_replicate (M : ℕ) (a : ℝ) : minDev a (List.replicate (M + 1) a) = 0 := by
  simp only [minDev, List.replicate_succ, foldr_min_eq_listMin_of_mem List.mem_cons_self,
    listMin_replicate, sub_self, zero_mul]

/-! ### 3. Logical Properties of Real-Valued STL (Table 2) -/

/-- Permutation invariance of `stlAnd ν`. -/
theorem stlAnd_perm (ν : ℝ) {s₁ s₂ : List ℝ} (h : s₁.Perm s₂) :
    stlAnd ν s₁ = stlAnd ν s₂ := by
  cases s₁ with
  | nil =>
    have h2 : s₂ = [] := h.nil_eq.symm
    subst h2
    rfl
  | cons a₀ t₁ =>
    cases s₂ with
    | nil => exact absurd h.symm.nil_eq.symm (List.cons_ne_nil a₀ t₁)
    | cons b₀ t₂ =>
      have hmin : listMin a₀ t₁ = listMin b₀ t₂ := listMin_perm h
      simp only [stlAnd, hmin]
      split_ifs
      · simp only [stlAndLt0]
        have hnum : (a₀ :: t₁).map (fun x ↦ (a₀ :: t₁).foldr min x *
            Real.exp (minDev x (a₀ :: t₁)) * Real.exp (ν * minDev x (a₀ :: t₁))) =
            (a₀ :: t₁).map (fun x ↦ (b₀ :: t₂).foldr min x *
            Real.exp (minDev x (b₀ :: t₂)) * Real.exp (ν * minDev x (b₀ :: t₂))) := by
          apply List.map_congr_left
          intro x _
          rw [foldr_min_perm h x, minDev_perm h x]
        have hden : (a₀ :: t₁).map (fun x ↦ Real.exp (ν * minDev x (a₀ :: t₁))) =
            (a₀ :: t₁).map (fun x ↦ Real.exp (ν * minDev x (b₀ :: t₂))) := by
          apply List.map_congr_left
          intro x _
          rw [minDev_perm h x]
        rw [hnum, hden, (h.map _).sum_eq, (h.map _).sum_eq]
      · simp only [stlAndGt0]
        have hnum : (a₀ :: t₁).map (fun x ↦ x * Real.exp (-ν * minDev x (a₀ :: t₁))) =
            (a₀ :: t₁).map (fun x ↦ x * Real.exp (-ν * minDev x (b₀ :: t₂))) := by
          apply List.map_congr_left
          intro x _
          rw [minDev_perm h x]
        have hden : (a₀ :: t₁).map (fun x ↦ Real.exp (-ν * minDev x (a₀ :: t₁))) =
            (a₀ :: t₁).map (fun x ↦ Real.exp (-ν * minDev x (b₀ :: t₂))) := by
          apply List.map_congr_left
          intro x _
          rw [minDev_perm h x]
        rw [hnum, hden, (h.map _).sum_eq, (h.map _).sum_eq]
      · rfl

/-- Real-valued STL `n`-ary conjunction is commutative (Table 2). -/
theorem stl_commutative_and (ν : ℝ) {x : Flag} : IsCommutativeAnd (evalSTLFormula ν (x := x)) := by
  rw [isCommutativeAnd_iff]
  intro s₁ s₂ hperm
  simp only [evalSTLFormula_and, ExprList.toList_ofList]
  exact stlAnd_perm ν (hperm.map _)

/-- Real-valued STL `n`-ary disjunction is commutative (Table 2). -/
theorem stl_commutative_or (ν : ℝ) {x : Flag} : IsCommutativeOr (evalSTLFormula ν (x := x)) := by
  rw [isCommutativeOr_iff]
  intro s₁ s₂ hperm
  simp only [evalSTLFormula_or, ExprList.toList_ofList, stlOr]
  congr 1
  exact stlAnd_perm ν ((hperm.map _).map _)

/-- Idempotence of `stlAnd ν` on replicated lists. -/
theorem stlAnd_replicate (ν : ℝ) (M : ℕ) (a : ℝ) :
    stlAnd ν (List.replicate (M + 1) a) = a := by
  simp only [List.replicate_succ, stlAnd, listMin_replicate]
  have hpos : ((M : ℝ) + 1) ≠ 0 := by positivity
  split_ifs with hlt hgt
  · simp only [stlAndLt0, ← List.replicate_succ, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, minDev_replicate, mul_zero, Real.exp_zero, mul_one, Nat.cast_add, Nat.cast_one]
    have hmin : (List.replicate (M + 1) a).foldr min a = a := by
      rw [List.replicate_succ, foldr_min_eq_listMin_of_mem List.mem_cons_self, listMin_replicate]
    rw [hmin]
    field_simp
  · simp only [stlAndGt0, ← List.replicate_succ, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, minDev_replicate, mul_zero, Real.exp_zero, mul_one, Nat.cast_add, Nat.cast_one]
    field_simp
  · linarith

/-- Real-valued STL `n`-ary conjunction is idempotent (Table 2). -/
theorem stl_idempotent_and (ν : ℝ) {x : Flag} : IsIdempotentAnd (evalSTLFormula ν (x := x)) := by
  rw [isIdempotentAnd_iff]
  intro M p
  simp only [evalSTLFormula_and, ExprList.toList_ofList, List.map_replicate]
  exact stlAnd_replicate ν M _

/-- Real-valued STL `n`-ary disjunction is idempotent (Table 2). -/
theorem stl_idempotent_or (ν : ℝ) {x : Flag} : IsIdempotentOr (evalSTLFormula ν (x := x)) := by
  rw [isIdempotentOr_iff]
  intro M p
  simp only [evalSTLFormula_or, ExprList.toList_ofList, List.map_replicate, stlOr,
    stlAnd_replicate, neg_neg]

/-- STL De Morgan law: `-stlAnd ν s = stlOr ν (s.map (- ·))`. -/
theorem stlNot_stlAnd (ν : ℝ) (s : List ℝ) :
    stlNot (stlAnd ν s) = stlOr ν (s.map stlNot) := by
  simp only [stlNot, stlOr, List.map_map]
  have hcomp : ((fun x : ℝ ↦ -x) ∘ stlNot) = id := by
    funext x
    exact neg_neg x
  rw [hcomp, List.map_id]

/-- Closed-form binary STL conjunction on `1 < y` (`0 < 1 < y`):
`stlAnd ν [1, y] = 1 + (y - 1) * exp (-ν * (y - 1)) / (1 + exp (-ν * (y - 1)))`. -/
theorem stlAnd_pair_one_of_one_lt (ν : ℝ) {y : ℝ} (hy : 1 < y) :
    stlAnd ν [1, y] = 1 + (y - 1) * Real.exp (-ν * (y - 1)) / (1 + Real.exp (-ν * (y - 1))) := by
  have hmin : listMin 1 [y] = 1 := by
    simp only [listMin, List.foldr_cons, List.foldr_nil]
    exact min_eq_right hy.le
  simp only [stlAnd, hmin]
  rw [ite_eq_right (by norm_num : ¬(1 : ℝ) < 0), ite_eq_left (by norm_num : (0 : ℝ) < 1)]
  simp only [stlAndGt0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hmd1 : minDev 1 [1, y] = 0 := by
    simp only [minDev, foldr_min_eq_listMin_of_mem List.mem_cons_self, hmin, sub_self, zero_mul]
  have hmdy : minDev y [1, y] = y - 1 := by
    simp only [minDev, foldr_min_eq_listMin_of_mem (List.mem_cons_of_mem 1 List.mem_cons_self),
      hmin, inv_one, mul_one]
  rw [hmd1, hmdy, mul_zero, Real.exp_zero, one_mul]
  have hden : 1 + Real.exp (-ν * (y - 1)) ≠ 0 := by positivity
  field_simp
  ring

private theorem stlAnd_one_two_ne_nested (ν : ℝ) :
    stlAnd ν [stlAnd ν [1, 1], 2] ≠ stlAnd ν [1, stlAnd ν [1, 2]] := by
  have h11 : stlAnd ν [1, 1] = 1 := by simpa using stlAnd_replicate ν 1 1
  rw [h11]
  set L := stlAnd ν [1, 2]
  have hL_eq : L = 1 + Real.exp (-ν) / (1 + Real.exp (-ν)) := by
    have hraw := stlAnd_pair_one_of_one_lt ν (by norm_num : (1 : ℝ) < 2)
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h21, one_mul, mul_one] at hraw
    exact hraw
  have hL_gt1 : 1 < L := by
    rw [hL_eq]
    have hpos : 0 < Real.exp (-ν) / (1 + Real.exp (-ν)) := by positivity
    linarith
  have hR_eq : stlAnd ν [1, L] =
      1 + (L - 1) * Real.exp (-ν * (L - 1)) / (1 + Real.exp (-ν * (L - 1))) :=
    stlAnd_pair_one_of_one_lt ν hL_gt1
  have hfrac_lt : Real.exp (-ν * (L - 1)) / (1 + Real.exp (-ν * (L - 1))) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hlt : stlAnd ν [1, L] < L := by
    rw [hR_eq]
    have hmul : (L - 1) * (Real.exp (-ν * (L - 1)) / (1 + Real.exp (-ν * (L - 1)))) <
        (L - 1) * 1 :=
      mul_lt_mul_of_pos_left hfrac_lt (sub_pos.2 hL_gt1)
    have hre : (L - 1) * Real.exp (-ν * (L - 1)) / (1 + Real.exp (-ν * (L - 1))) =
        (L - 1) * (Real.exp (-ν * (L - 1)) / (1 + Real.exp (-ν * (L - 1)))) := by ring
    linarith
  exact ne_of_gt hlt

/-- Real-valued STL conjunction is not associative:
`⟦(p₀ ∧ p₁) ∧ p₂⟧_STL ≠ ⟦p₀ ∧ (p₁ ∧ p₂)⟧_STL` on `p₀ = p₁ = (0 ≤ 1)`, `p₂ = (0 ≤ 2)`
(Table 2). -/
theorem stl_not_associative_and (ν : ℝ) {x : Flag} :
    ¬IsAssociativeAnd (evalSTLFormula ν (x := x)) := by
  rw [isAssociativeAnd_iff]
  intro hassoc
  let p₀ : Expr (.boolT x) := Expr.le (.real 0) (.real 1)
  let p₂ : Expr (.boolT x) := Expr.le (.real 0) (.real 2)
  have h := hassoc p₀ p₀ p₂
  simp only [evalSTLFormula_and, ExprList.toList_ofList, List.map_cons, List.map_nil, p₀, p₂,
    evalSTLFormula_cmp_le, evalRealExpr_real, sub_zero] at h
  exact stlAnd_one_two_ne_nested ν h

/-- Real-valued STL disjunction is not associative (Table 2). -/
theorem stl_not_associative_or (ν : ℝ) {x : Flag} :
    ¬IsAssociativeOr (evalSTLFormula ν (x := x)) := by
  rw [isAssociativeOr_iff]
  intro hassoc
  let p₀ : Expr (.boolT x) := Expr.le (.real 1) (.real 0)
  let p₂ : Expr (.boolT x) := Expr.le (.real 2) (.real 0)
  have h := hassoc p₀ p₀ p₂
  simp only [evalSTLFormula_or, ExprList.toList_ofList, List.map_cons, List.map_nil, p₀, p₂,
    evalSTLFormula_cmp_le, evalRealExpr_real, stlOr, zero_sub, neg_neg] at h
  exact stlAnd_one_two_ne_nested ν (neg_inj.1 h)

/-! ### 4. Sign Characterization, Inversion Lemmas, and Soundness of Real-Valued STL -/

private theorem list_sum_pos_of_pos {s : List ℝ} (hne : s ≠ []) (hpos : ∀ a ∈ s, 0 < a) :
    0 < s.sum := by
  induction s with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    simp only [List.sum_cons]
    have ha := hpos a List.mem_cons_self
    cases t with
    | nil => simp [ha]
    | cons b u =>
      have ht := ih (List.cons_ne_nil b u) (fun c hc ↦ hpos c (List.mem_cons_of_mem a hc))
      linarith

private theorem list_sum_neg_of_neg {s : List ℝ} (hne : s ≠ []) (hneg : ∀ a ∈ s, a < 0) :
    s.sum < 0 := by
  induction s with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    simp only [List.sum_cons]
    have ha := hneg a List.mem_cons_self
    cases t with
    | nil => simp [ha]
    | cons b u =>
      have ht := ih (List.cons_ne_nil b u) (fun c hc ↦ hneg c (List.mem_cons_of_mem a hc))
      linarith

private theorem stlAndLt0_neg (ν : ℝ) {a₀ : ℝ} {s : List ℝ} (hmin : listMin a₀ s < 0) :
    stlAndLt0 ν (a₀ :: s) < 0 := by
  simp only [stlAndLt0]
  have hnum : ((a₀ :: s).map (fun x ↦ (a₀ :: s).foldr min x * Real.exp (minDev x (a₀ :: s)) *
      Real.exp (ν * minDev x (a₀ :: s)))).sum < 0 := by
    apply list_sum_neg_of_neg (by simp)
    intro y hy
    rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
    rw [foldr_min_eq_listMin_of_mem hx]
    have hexp : 0 < Real.exp (minDev x (a₀ :: s)) * Real.exp (ν * minDev x (a₀ :: s)) := by
      positivity
    have hmul : listMin a₀ s * (Real.exp (minDev x (a₀ :: s)) *
        Real.exp (ν * minDev x (a₀ :: s))) < 0 := mul_neg_of_neg_of_pos hmin hexp
    linarith [mul_assoc (listMin a₀ s) (Real.exp (minDev x (a₀ :: s)))
      (Real.exp (ν * minDev x (a₀ :: s)))]
  have hden : 0 < ((a₀ :: s).map (fun x ↦ Real.exp (ν * minDev x (a₀ :: s)))).sum := by
    apply list_sum_pos_of_pos (by simp)
    intro y hy
    rcases List.mem_map.1 hy with ⟨x, _, rfl⟩
    positivity
  exact mul_neg_of_neg_of_pos hnum (inv_pos.2 hden)

private theorem stlAndGt0_pos (ν : ℝ) {a₀ : ℝ} {s : List ℝ} (hmin : 0 < listMin a₀ s) :
    0 < stlAndGt0 ν (a₀ :: s) := by
  simp only [stlAndGt0]
  have hnum : 0 < ((a₀ :: s).map (fun x ↦ x * Real.exp (-ν * minDev x (a₀ :: s)))).sum := by
    apply list_sum_pos_of_pos (by simp)
    intro y hy
    rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
    have hxpos : 0 < x := lt_of_lt_of_le hmin (listMin_le_of_mem hx)
    positivity
  have hden : 0 < ((a₀ :: s).map (fun x ↦ Real.exp (-ν * minDev x (a₀ :: s)))).sum := by
    apply list_sum_pos_of_pos (by simp)
    intro y hy
    rcases List.mem_map.1 hy with ⟨x, _, rfl⟩
    positivity
  exact mul_pos hnum (inv_pos.2 hden)

/-- Sign characterization of `stlAnd`: `0 ≤ stlAnd ν s ↔ ∀ a ∈ s, 0 ≤ a`. -/
theorem stlAnd_nonneg_iff (ν : ℝ) (s : List ℝ) :
    0 ≤ stlAnd ν s ↔ ∀ a ∈ s, 0 ≤ a := by
  cases s with
  | nil => simp [stlAnd]
  | cons a₀ t =>
    simp only [stlAnd, ← le_listMin_iff]
    split_ifs with hlt hgt
    · constructor
      · intro hge; exact absurd hge (not_le_of_gt (stlAndLt0_neg ν hlt))
      · intro h0; linarith
    · exact ⟨fun _ ↦ hgt.le, fun _ ↦ (stlAndGt0_pos ν hgt).le⟩
    · have h0 : listMin a₀ t = 0 := by linarith
      simp [h0]

/-- Strict-positivity characterization of `stlAnd`: `0 < stlAnd ν s ↔ ∀ a ∈ s, 0 < a`. -/
theorem stlAnd_pos_iff (ν : ℝ) (s : List ℝ) :
    0 < stlAnd ν s ↔ ∀ a ∈ s, 0 < a := by
  cases s with
  | nil => simp [stlAnd]
  | cons a₀ t =>
    simp only [stlAnd, ← lt_listMin_iff]
    split_ifs with hlt hgt
    · constructor
      · intro hpos; exact absurd hpos (not_lt_of_ge (stlAndLt0_neg ν hlt).le)
      · intro h0; linarith
    · exact ⟨fun _ ↦ hgt, fun _ ↦ stlAndGt0_pos ν hgt⟩
    · have h0 : listMin a₀ t = 0 := by linarith
      simp [h0]

/-- Sign characterization of `stlOr`: `0 ≤ stlOr ν s ↔ ∃ a ∈ s, 0 ≤ a`. -/
theorem stlOr_nonneg_iff (ν : ℝ) (s : List ℝ) :
    0 ≤ stlOr ν s ↔ ∃ a ∈ s, 0 ≤ a := by
  simp only [stlOr, Left.nonneg_neg_iff]
  rw [← not_lt, stlAnd_pos_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Left.neg_pos_iff]
  push Not
  rfl

/-- `n`-ary conjunction inversion lemma (`stl_nary_inversion_andE1`, Section 4.2):
if `isSTL true (evalSTLFormula ν (.and _ s))`, then every conjunct satisfies `isSTL true`. -/
theorem stl_nary_inversion_and_true (ν : ℝ) {x : Flag} (s : ExprList x)
    (h : isSTL true (evalSTLFormula ν (.and x s))) :
    ∀ e ∈ s.toList, isSTL true (evalSTLFormula ν e) := by
  simp only [isSTL_true, evalSTLFormula_and, stlAnd_nonneg_iff] at h ⊢
  intro e he
  exact h _ (List.mem_map_of_mem he)

/-- `n`-ary conjunction inversion lemma for `false`: if `isSTL false (evalSTLFormula ν (.and _ s))`,
then some conjunct satisfies `isSTL false`. -/
theorem stl_nary_inversion_and_false (ν : ℝ) {x : Flag} (s : ExprList x)
    (h : isSTL false (evalSTLFormula ν (.and x s))) :
    ∃ e ∈ s.toList, isSTL false (evalSTLFormula ν e) := by
  simp only [isSTL_false, evalSTLFormula_and] at h ⊢
  have hnot : ¬0 ≤ stlAnd ν (s.toList.map (evalSTLFormula ν)) := not_le_of_gt h
  rw [stlAnd_nonneg_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨a, ha, hlt⟩
  rcases List.mem_map.1 ha with ⟨e, he, rfl⟩
  exact ⟨e, he, hlt⟩

/-- `n`-ary disjunction inversion lemma for `true`. -/
theorem stl_nary_inversion_or_true (ν : ℝ) {x : Flag} (s : ExprList x)
    (h : isSTL true (evalSTLFormula ν (.or x s))) :
    ∃ e ∈ s.toList, isSTL true (evalSTLFormula ν e) := by
  simp only [isSTL_true, evalSTLFormula_or, stlOr_nonneg_iff] at h ⊢
  rcases h with ⟨a, ha, hge⟩
  rcases List.mem_map.1 ha with ⟨e, he, rfl⟩
  exact ⟨e, he, hge⟩

/-- `n`-ary disjunction inversion lemma for `false`. -/
theorem stl_nary_inversion_or_false (ν : ℝ) {x : Flag} (s : ExprList x)
    (h : isSTL false (evalSTLFormula ν (.or x s))) :
    ∀ e ∈ s.toList, isSTL false (evalSTLFormula ν e) := by
  simp only [isSTL_false, evalSTLFormula_or] at h ⊢
  have hnot : ¬0 ≤ stlOr ν (s.toList.map (evalSTLFormula ν)) := not_le_of_gt h
  rw [stlOr_nonneg_iff] at hnot
  push Not at hnot
  intro e he
  exact hnot _ (List.mem_map_of_mem he)

/-- Exact soundness characterization of real-valued STL on the negation-free fragment
`Expr boolTUndef` (Table 2, Section 4.2). -/
theorem stl_soundness_iff (ν : ℝ) (e : Expr boolTUndef) (b : Bool) :
    isSTL b (evalSTLFormula ν e) ↔ evalBoolFormula e = b := by
  suffices h0 : 0 ≤ evalSTLFormula ν e ↔ evalBoolFormula e = true by
    cases b
    · simp only [isSTL_false, Bool.eq_false_iff]
      constructor
      · intro hlt ht; linarith [h0.2 ht]
      · intro hnt; exact lt_of_not_ge (fun hge ↦ hnt (h0.1 hge))
    · simpa only [isSTL_true] using h0
  induction e using Expr.boolUndefRec with
  | hbool b₀ => cases b₀ <;> simp
  | hand s ih =>
    rw [evalSTLFormula_and, stlAnd_nonneg_iff, evalBoolFormula_and, List.all_eq_true]
    constructor
    · intro hall e' he'
      exact (ih e' he').1 (hall _ (List.mem_map_of_mem he'))
    · intro hall a ha
      rcases List.mem_map.1 ha with ⟨e', he', rfl⟩
      exact (ih e' he').2 (hall e' he')
  | hor s ih =>
    rw [evalSTLFormula_or, stlOr_nonneg_iff, evalBoolFormula_or, List.any_eq_true]
    constructor
    · rintro ⟨a, ha, hge⟩
      rcases List.mem_map.1 ha with ⟨e', he', rfl⟩
      exact ⟨e', he', (ih e' he').1 hge⟩
    · rintro ⟨e', he', hbt⟩
      exact ⟨evalSTLFormula ν e', List.mem_map_of_mem he', (ih e' he').2 hbt⟩
  | hcmp c e₁ e₂ =>
    cases c
    · rw [evalSTLFormula_cmp_le, evalBoolFormula_cmp_le_eq_true]
      constructor <;> intro h <;> linarith
    · rw [evalSTLFormula_cmp_eq, evalBoolFormula_cmp_eq_eq_true]
      constructor
      · intro h
        have habs : |evalRealExpr e₂ - evalRealExpr e₁| = 0 :=
          le_antisymm (by linarith) (abs_nonneg _)
        rw [abs_eq_zero] at habs
        linarith
      · intro h
        rw [h, sub_self, abs_zero, neg_zero]

/-- Soundness of real-valued STL on the negation-free fragment (`stl_soundness`, Section 4.2,
Table 2). -/
theorem stl_soundness (ν : ℝ) (e : Expr boolTUndef) (b : Bool)
    (h : isSTL b (evalSTLFormula ν e)) : evalBoolFormula e = b :=
  (stl_soundness_iff ν e b).1 h

/-- Interval soundness fails for STL when structural negation is included (`Expr boolTDef`,
Section 4.2 `main.tex:1178-1180`): `¬(3 = 3)` evaluates to `0 ≥ 0` while its Boolean value is
`false`. -/
theorem stl_not_sound_with_neg (ν : ℝ) :
    ¬∀ (e : Expr boolTDef) (b : Bool), isSTL b (evalSTLFormula ν e) → evalBoolFormula e = b := by
  intro hsound
  let e : Expr boolTDef := .not (Expr.eq (.real 3) (.real 3))
  have histl : isSTL true (evalSTLFormula ν e) := by
    simp [e]
  have hbool := hsound e true histl
  have h33 : evalBoolFormula (Expr.eq (x := .defined) (.real 3) (.real 3)) = true :=
    (evalBoolFormula_cmp_eq_eq_true _ _).2 rfl
  simp [e, h33] at hbool

/-! ### 5. Extended-Real STL (`[⊥, ⊤]`, `True ↦ ⊤`, `False ↦ ⊥`, `stl_ereal.v`) -/

/-- Truth-value interpretation of Boolean literals in extended-real STL (`True ↦ ⊤`, `False ↦ ⊥`,
Table 1 and Section 4.2). -/
noncomputable def stlERealOfBool (b : Bool) : EReal :=
  if b then ⊤ else ⊥

/-- Extract the list of finite real entries from an `EReal` list (omitting `⊤` and `⊥`). -/
noncomputable def erealFiniteValues (s : List EReal) : List ℝ :=
  by
    classical
    exact s.filterMap (fun x ↦ if x = ⊤ ∨ x = ⊥ then none else some x.toReal)

/-- Extended-real STL `n`-ary conjunction (`stl_ereal.v`, Section 4.2): `⊥` if any conjunct is `⊥`,
`⊤` if all conjuncts are `⊤` (including `[]`), and `stlAnd ν` on the finite conjuncts otherwise.
-/
noncomputable def stlERealAnd (ν : ℝ) (s : List EReal) : EReal :=
  by
    classical
    exact if (⊥ : EReal) ∈ s then ⊥
      else match erealFiniteValues s with
      | [] => ⊤
      | fin => (stlAnd ν fin : EReal)

/-- Extended-real STL `n`-ary disjunction by De Morgan duality. -/
noncomputable def stlERealOr (ν : ℝ) (s : List EReal) : EReal :=
  -stlERealAnd ν (s.map (fun x ↦ -x))

/-- Extended-real STL `≤` comparison. -/
def stlERealLe (x y : ℝ) : EReal :=
  (stlLe x y : EReal)

/-- Extended-real STL `=` comparison. -/
def stlERealEq (x y : ℝ) : EReal :=
  (stlEq x y : EReal)

/-- Extended-real STL interpretation of Boolean LDL formulas (`stl_ereal.v`, Section 4.2). -/
noncomputable def evalSTLERealFormula (ν : ℝ) {x : Flag} : Expr (.boolT x) → EReal :=
  evalERealFormula stlERealOfBool (stlERealAnd ν) (stlERealOr ν) (fun a ↦ -a) stlERealLe stlERealEq

/-- Full extended-real STL interpretation on all LDL types (`stl_ereal.v`, Section 4.2). -/
noncomputable def evalSTLEReal (ν : ℝ) : {t : LDLType} → Expr t → ERealTypeTranslation t :=
  evalEReal stlERealOfBool (stlERealAnd ν) (stlERealOr ν) (fun a ↦ -a) stlERealLe stlERealEq

/-- Interval truth predicate for extended-real STL (`0 ≤ x` for `true`, `x < 0` for `false`). -/
def isSTLEReal (b : Bool) (x : EReal) : Prop :=
  if b then 0 ≤ x else x < 0

@[simp] theorem stlERealOfBool_true : stlERealOfBool true = ⊤ := by simp [stlERealOfBool]

@[simp] theorem stlERealOfBool_false : stlERealOfBool false = ⊥ := by simp [stlERealOfBool]

@[simp] theorem isSTLEReal_true (x : EReal) : isSTLEReal true x ↔ 0 ≤ x := by simp [isSTLEReal]

@[simp] theorem isSTLEReal_false (x : EReal) : isSTLEReal false x ↔ x < 0 := by simp [isSTLEReal]

@[simp] theorem evalSTLERealFormula_bool (ν : ℝ) {x : Flag} (b : Bool) :
    evalSTLERealFormula ν (.bool x b) = stlERealOfBool b := by
  simp [evalSTLERealFormula]

@[simp] theorem evalSTLERealFormula_and (ν : ℝ) {x : Flag} (s : ExprList x) :
    evalSTLERealFormula ν (.and x s) = stlERealAnd ν (s.toList.map (evalSTLERealFormula ν)) := by
  simp [evalSTLERealFormula]

@[simp] theorem evalSTLERealFormula_or (ν : ℝ) {x : Flag} (s : ExprList x) :
    evalSTLERealFormula ν (.or x s) = stlERealOr ν (s.toList.map (evalSTLERealFormula ν)) := by
  simp [evalSTLERealFormula]

@[simp] theorem evalSTLERealFormula_not (ν : ℝ) (e : Expr boolTDef) :
    evalSTLERealFormula ν (.not e) = -evalSTLERealFormula ν e := by
  simp [evalSTLERealFormula]

@[simp] theorem evalSTLERealFormula_cmp_le (ν : ℝ) {x : Flag} (e₁ e₂ : Expr .realT) :
    evalSTLERealFormula ν (.cmp x .le e₁ e₂) = ((evalRealExpr e₂ - evalRealExpr e₁ : ℝ) : EReal) :=
  by simp [evalSTLERealFormula, stlERealLe, stlLe]

@[simp] theorem evalSTLERealFormula_cmp_eq (ν : ℝ) {x : Flag} (e₁ e₂ : Expr .realT) :
    evalSTLERealFormula ν (.cmp x .eq e₁ e₂) =
      ((- |evalRealExpr e₂ - evalRealExpr e₁| : ℝ) : EReal) := by
  simp [evalSTLERealFormula, stlERealEq, stlEq]

private theorem erealFiniteValues_perm {s₁ s₂ : List EReal} (h : s₁.Perm s₂) :
    (erealFiniteValues s₁).Perm (erealFiniteValues s₂) := by
  classical
  simp only [erealFiniteValues]
  exact h.filterMap _

private theorem mem_erealFiniteValues_iff {s : List EReal} {r : ℝ} :
    r ∈ erealFiniteValues s ↔ (r : EReal) ∈ s := by
  classical
  simp only [erealFiniteValues, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hopt⟩
    by_cases hbt : x = ⊤ ∨ x = ⊥
    · rw [ite_eq_left hbt] at hopt
      cases hopt
    · rw [ite_eq_right hbt, Option.some.injEq] at hopt
      push Not at hbt
      rw [← hopt, EReal.coe_toReal hbt.1 hbt.2]
      exact hx
  · intro hr
    refine ⟨(r : EReal), hr, ?_⟩
    simp [EReal.coe_ne_top, EReal.coe_ne_bot]

/-- Permutation invariance of `stlERealAnd ν`. -/
theorem stlERealAnd_perm (ν : ℝ) {s₁ s₂ : List EReal} (h : s₁.Perm s₂) :
    stlERealAnd ν s₁ = stlERealAnd ν s₂ := by
  classical
  simp only [stlERealAnd, h.mem_iff]
  split_ifs
  · rfl
  · have hfp := erealFiniteValues_perm h
    cases hf₁ : erealFiniteValues s₁ with
    | nil =>
      rw [hf₁] at hfp
      rw [hfp.nil_eq]
    | cons a t =>
      cases hf₂ : erealFiniteValues s₂ with
      | nil =>
        rw [hf₁, hf₂] at hfp
        exact absurd hfp.symm.nil_eq.symm (List.cons_ne_nil a t)
      | cons b u =>
        rw [hf₁, hf₂] at hfp
        simp only [EReal.coe_eq_coe_iff]
        exact stlAnd_perm ν hfp

/-- Extended-real STL `n`-ary conjunction is commutative (Table 2). -/
theorem stl_ereal_commutative_and (ν : ℝ) {x : Flag} :
    IsCommutativeAnd (evalSTLERealFormula ν (x := x)) := by
  rw [isCommutativeAnd_iff]
  intro s₁ s₂ hperm
  simp only [evalSTLERealFormula_and, ExprList.toList_ofList]
  exact stlERealAnd_perm ν (hperm.map _)

/-- Extended-real STL `n`-ary disjunction is commutative (Table 2). -/
theorem stl_ereal_commutative_or (ν : ℝ) {x : Flag} :
    IsCommutativeOr (evalSTLERealFormula ν (x := x)) := by
  rw [isCommutativeOr_iff]
  intro s₁ s₂ hperm
  simp only [evalSTLERealFormula_or, ExprList.toList_ofList, stlERealOr]
  congr 1
  exact stlERealAnd_perm ν ((hperm.map _).map _)

private theorem erealFiniteValues_replicate_coe (M : ℕ) (r : ℝ) :
    erealFiniteValues (List.replicate (M + 1) (r : EReal)) = List.replicate (M + 1) r := by
  classical
  induction M with
  | zero =>
    simp [erealFiniteValues, EReal.coe_ne_top, EReal.coe_ne_bot]
  | succ k ih =>
    simp only [List.replicate_succ, erealFiniteValues, List.filterMap_cons] at ih ⊢
    simp [EReal.coe_ne_top, EReal.coe_ne_bot]

private theorem erealFiniteValues_replicate_top (n : ℕ) :
    erealFiniteValues (List.replicate n (⊤ : EReal)) = [] := by
  classical
  induction n with
  | zero => simp [erealFiniteValues]
  | succ k ih =>
    simp only [List.replicate_succ, erealFiniteValues, List.filterMap_cons] at ih ⊢
    simp [ih]

/-- Idempotence of `stlERealAnd ν` on replicated lists. -/
theorem stlERealAnd_replicate (ν : ℝ) (M : ℕ) (a : EReal) :
    stlERealAnd ν (List.replicate (M + 1) a) = a := by
  classical
  induction a using EReal.rec with
  | bot =>
    simp [stlERealAnd]
  | top =>
    have hnbot : (⊥ : EReal) ∉ List.replicate (M + 1) (⊤ : EReal) := by
      simp [List.mem_replicate]
    simp only [stlERealAnd, ite_eq_right hnbot, erealFiniteValues_replicate_top]
  | coe r =>
    have hnbot : (⊥ : EReal) ∉ List.replicate (M + 1) (r : EReal) := by
      simp [List.mem_replicate]
    simp only [stlERealAnd, ite_eq_right hnbot, erealFiniteValues_replicate_coe]
    rw [List.replicate_succ]
    simp only [← List.replicate_succ, stlAnd_replicate]

/-- Extended-real STL `n`-ary conjunction is idempotent (Table 2). -/
theorem stl_ereal_idempotent_and (ν : ℝ) {x : Flag} :
    IsIdempotentAnd (evalSTLERealFormula ν (x := x)) := by
  rw [isIdempotentAnd_iff]
  intro M p
  simp only [evalSTLERealFormula_and, ExprList.toList_ofList, List.map_replicate]
  exact stlERealAnd_replicate ν M _

/-- Extended-real STL `n`-ary disjunction is idempotent (Table 2). -/
theorem stl_ereal_idempotent_or (ν : ℝ) {x : Flag} :
    IsIdempotentOr (evalSTLERealFormula ν (x := x)) := by
  rw [isIdempotentOr_iff]
  intro M p
  simp only [evalSTLERealFormula_or, ExprList.toList_ofList, List.map_replicate, stlERealOr,
    stlERealAnd_replicate, neg_neg]

private theorem stlERealAnd_coe_pair (ν : ℝ) (r₁ r₂ : ℝ) :
    stlERealAnd ν [(r₁ : EReal), (r₂ : EReal)] = (stlAnd ν [r₁, r₂] : EReal) := by
  classical
  have hfin : erealFiniteValues [(r₁ : EReal), (r₂ : EReal)] = [r₁, r₂] := by
    simp [erealFiniteValues, EReal.coe_ne_top, EReal.coe_ne_bot]
  simp [stlERealAnd, hfin]

/-- Extended-real STL conjunction is not associative (Table 2). -/
theorem stl_ereal_not_associative_and (ν : ℝ) {x : Flag} :
    ¬IsAssociativeAnd (evalSTLERealFormula ν (x := x)) := by
  rw [isAssociativeAnd_iff]
  intro hassoc
  let p₀ : Expr (.boolT x) := Expr.le (.real 0) (.real 1)
  let p₂ : Expr (.boolT x) := Expr.le (.real 0) (.real 2)
  have h := hassoc p₀ p₀ p₂
  simp only [evalSTLERealFormula_and, ExprList.toList_ofList, List.map_cons, List.map_nil, p₀, p₂,
    evalSTLERealFormula_cmp_le, evalRealExpr_real, sub_zero, stlERealAnd_coe_pair,
    EReal.coe_eq_coe_iff] at h
  exact stlAnd_one_two_ne_nested ν h

/-- Extended-real STL disjunction is not associative (Table 2). -/
theorem stl_ereal_not_associative_or (ν : ℝ) {x : Flag} :
    ¬IsAssociativeOr (evalSTLERealFormula ν (x := x)) := by
  rw [isAssociativeOr_iff]
  intro hassoc
  let p₀ : Expr (.boolT x) := Expr.le (.real 1) (.real 0)
  let p₂ : Expr (.boolT x) := Expr.le (.real 2) (.real 0)
  have h := hassoc p₀ p₀ p₂
  simp only [evalSTLERealFormula_or, ExprList.toList_ofList, List.map_cons, List.map_nil, p₀, p₂,
    evalSTLERealFormula_cmp_le, evalRealExpr_real, zero_sub, stlERealOr, EReal.coe_neg, neg_neg,
    stlERealAnd_coe_pair] at h
  rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_eq_coe_iff] at h
  exact stlAnd_one_two_ne_nested ν (neg_inj.1 h)

/-- Sign characterization of `stlERealAnd`: `0 ≤ stlERealAnd ν s ↔ ∀ a ∈ s, 0 ≤ a`. -/
theorem stlERealAnd_nonneg_iff (ν : ℝ) (s : List EReal) :
    0 ≤ stlERealAnd ν s ↔ ∀ a ∈ s, 0 ≤ a := by
  classical
  simp only [stlERealAnd]
  split_ifs with hbot
  · constructor
    · intro h0; exact absurd h0 (by simp)
    · intro hall; exact absurd (hall ⊥ hbot) (by simp)
  · cases hfin : erealFiniteValues s with
    | nil =>
      simp only [le_top, true_iff]
      intro a ha
      induction a using EReal.rec with
      | bot => exact absurd ha hbot
      | top => exact le_top
      | coe r =>
        have hr : r ∈ erealFiniteValues s := mem_erealFiniteValues_iff.2 ha
        rw [hfin] at hr
        cases hr
    | cons r t =>
      simp only [← EReal.coe_zero, EReal.coe_le_coe_iff, stlAnd_nonneg_iff]
      constructor
      · intro hall a ha
        induction a using EReal.rec with
        | bot => exact absurd ha hbot
        | top => exact le_top
        | coe q =>
          have hq : q ∈ r :: t := hfin ▸ mem_erealFiniteValues_iff.2 ha
          exact EReal.coe_le_coe_iff.2 (hall q hq)
      · intro hall q hq
        have hqs : (q : EReal) ∈ s := mem_erealFiniteValues_iff.1 (hfin.symm ▸ hq)
        exact EReal.coe_le_coe_iff.1 (hall _ hqs)

/-- Strict-positivity characterization of `stlERealAnd`: `0 < stlERealAnd ν s ↔ ∀ a ∈ s, 0 < a`. -/
theorem stlERealAnd_pos_iff (ν : ℝ) (s : List EReal) :
    0 < stlERealAnd ν s ↔ ∀ a ∈ s, 0 < a := by
  classical
  simp only [stlERealAnd]
  split_ifs with hbot
  · constructor
    · intro h0; exact absurd h0 (by simp)
    · intro hall; exact absurd (hall ⊥ hbot) (by simp)
  · cases hfin : erealFiniteValues s with
    | nil =>
      simp only [EReal.zero_lt_top, true_iff]
      intro a ha
      induction a using EReal.rec with
      | bot => exact absurd ha hbot
      | top => exact EReal.zero_lt_top
      | coe r =>
        have hr : r ∈ erealFiniteValues s := mem_erealFiniteValues_iff.2 ha
        rw [hfin] at hr
        cases hr
    | cons r t =>
      simp only [← EReal.coe_zero, EReal.coe_lt_coe_iff, stlAnd_pos_iff]
      constructor
      · intro hall a ha
        induction a using EReal.rec with
        | bot => exact absurd ha hbot
        | top => exact EReal.zero_lt_top
        | coe q =>
          have hq : q ∈ r :: t := hfin ▸ mem_erealFiniteValues_iff.2 ha
          exact EReal.coe_lt_coe_iff.2 (hall q hq)
      · intro hall q hq
        have hqs : (q : EReal) ∈ s := mem_erealFiniteValues_iff.1 (hfin.symm ▸ hq)
        exact EReal.coe_lt_coe_iff.1 (hall _ hqs)

/-- Sign characterization of `stlERealOr`: `0 ≤ stlERealOr ν s ↔ ∃ a ∈ s, 0 ≤ a`. -/
theorem stlERealOr_nonneg_iff (ν : ℝ) (s : List EReal) :
    0 ≤ stlERealOr ν s ↔ ∃ a ∈ s, 0 ≤ a := by
  simp only [stlERealOr]
  have hneg : 0 ≤ -stlERealAnd ν (s.map (fun x ↦ -x)) ↔ stlERealAnd ν (s.map (fun x ↦ -x)) ≤ 0 :=
    by
      constructor
      · intro h; simpa using EReal.neg_le_neg_iff.2 h
      · intro h; simpa using EReal.neg_le_neg_iff.2 h
  rw [hneg, ← not_lt, stlERealAnd_pos_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have hposneg : ∀ a : EReal, 0 < -a ↔ a < 0 := fun a ↦ by
    constructor
    · intro h; simpa using EReal.neg_lt_neg_iff.2 h
    · intro h; simpa using EReal.neg_lt_neg_iff.2 h
  simp only [hposneg]
  push Not
  rfl

/-- Exact soundness characterization of extended-real STL on `Expr boolTUndef` (Table 2,
Section 4.2, `stl_ereal.v`). -/
theorem stl_ereal_soundness_iff (ν : ℝ) (e : Expr boolTUndef) (b : Bool) :
    isSTLEReal b (evalSTLERealFormula ν e) ↔ evalBoolFormula e = b := by
  suffices h0 : 0 ≤ evalSTLERealFormula ν e ↔ evalBoolFormula e = true by
    cases b
    · simp only [isSTLEReal_false, Bool.eq_false_iff]
      constructor
      · intro hlt ht; exact absurd (h0.2 ht) (not_le_of_gt hlt)
      · intro hnt; exact lt_of_not_ge (fun hge ↦ hnt (h0.1 hge))
    · simpa only [isSTLEReal_true] using h0
  induction e using Expr.boolUndefRec with
  | hbool b₀ => cases b₀ <;> simp
  | hand s ih =>
    rw [evalSTLERealFormula_and, stlERealAnd_nonneg_iff, evalBoolFormula_and, List.all_eq_true]
    constructor
    · intro hall e' he'
      exact (ih e' he').1 (hall _ (List.mem_map_of_mem he'))
    · intro hall a ha
      rcases List.mem_map.1 ha with ⟨e', he', rfl⟩
      exact (ih e' he').2 (hall e' he')
  | hor s ih =>
    rw [evalSTLERealFormula_or, stlERealOr_nonneg_iff, evalBoolFormula_or, List.any_eq_true]
    constructor
    · rintro ⟨a, ha, hge⟩
      rcases List.mem_map.1 ha with ⟨e', he', rfl⟩
      exact ⟨e', he', (ih e' he').1 hge⟩
    · rintro ⟨e', he', hbt⟩
      exact ⟨evalSTLERealFormula ν e', List.mem_map_of_mem he', (ih e' he').2 hbt⟩
  | hcmp c e₁ e₂ =>
    cases c
    · rw [evalSTLERealFormula_cmp_le, evalBoolFormula_cmp_le_eq_true, ← EReal.coe_zero,
        EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith
    · rw [evalSTLERealFormula_cmp_eq, evalBoolFormula_cmp_eq_eq_true, ← EReal.coe_zero,
        EReal.coe_le_coe_iff]
      constructor
      · intro h
        have habs : |evalRealExpr e₂ - evalRealExpr e₁| = 0 :=
          le_antisymm (by linarith) (abs_nonneg _)
        rw [abs_eq_zero] at habs
        linarith
      · intro h
        rw [h, sub_self, abs_zero, neg_zero]

/-- Interval soundness of extended-real STL on `Expr boolTUndef` (Section 4.2, `stl_ereal.v`). -/
theorem stl_ereal_soundness_interval (ν : ℝ) (e : Expr boolTUndef) (b : Bool)
    (h : isSTLEReal b (evalSTLERealFormula ν e)) : evalBoolFormula e = b :=
  (stl_ereal_soundness_iff ν e b).1 h

/-- Definition 1 soundness of extended-real STL on `Expr boolTUndef` (Section 4.2). -/
theorem stl_ereal_soundness (ν : ℝ) : IsSound (evalSTLERealFormula ν (x := .undefined)) := by
  rw [isSound_iff]
  intro e b h
  apply stl_ereal_soundness_interval ν e b
  rw [h, evalSTLERealFormula_bool]
  cases b <;> simp

/-- Predicate asserting that a Boolean LDL expression contains no Boolean literals and no empty
`n`-ary connectives, witnessing Section 4.2's remark (`main.tex:1167-1168`) that such formulas
never evaluate to `⊥` or `⊤` in extended-real STL. -/
inductive HasNoBoolOrEmpty : {x : Flag} → Expr (.boolT x) → Prop where
  /-- Any atomic comparison is finite. -/
  | cmp {x : Flag} (c : Comparison) (e₁ e₂ : Expr .realT) : HasNoBoolOrEmpty (.cmp x c e₁ e₂)
  /-- Negation preserves finiteness. -/
  | not {e : Expr boolTDef} : HasNoBoolOrEmpty e → HasNoBoolOrEmpty (.not e)
  /-- Nonempty conjunction of finite formulas is finite. -/
  | and {x : Flag} {s : ExprList x} :
      s.toList ≠ [] → (∀ e ∈ s.toList, HasNoBoolOrEmpty e) → HasNoBoolOrEmpty (.and x s)
  /-- Nonempty disjunction of finite formulas is finite. -/
  | or {x : Flag} {s : ExprList x} :
      s.toList ≠ [] → (∀ e ∈ s.toList, HasNoBoolOrEmpty e) → HasNoBoolOrEmpty (.or x s)

/-- Constant-free formulas with nonempty connectives always evaluate to finite reals in
extended-real STL (never `⊥` or `⊤`), formally confirming Section 4.2 (`main.tex:1167-1168`). -/
theorem stl_ereal_finite_of_hasNoBoolOrEmpty (ν : ℝ) {x : Flag} {e : Expr (.boolT x)}
    (he : HasNoBoolOrEmpty e) :
    evalSTLERealFormula ν e ≠ ⊤ ∧ evalSTLERealFormula ν e ≠ ⊥ := by
  classical
  induction he with
  | cmp c e₁ e₂ =>
    cases c
    · rw [evalSTLERealFormula_cmp_le]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    · rw [evalSTLERealFormula_cmp_eq]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  | not _ ih =>
    rw [evalSTLERealFormula_not]
    exact ⟨fun h ↦ ih.2 (EReal.neg_eq_top_iff.1 h), fun h ↦ ih.1 (EReal.neg_eq_bot_iff.1 h)⟩
  | @and _ s hne _ ih =>
    rw [evalSTLERealFormula_and]
    simp only [stlERealAnd]
    have hnbot : (⊥ : EReal) ∉ s.toList.map (evalSTLERealFormula ν) := by
      intro hmem
      rcases List.mem_map.1 hmem with ⟨e', he', he'b⟩
      exact (ih e' he').2 he'b
    rw [ite_eq_right hnbot]
    cases hfin : erealFiniteValues (s.toList.map (evalSTLERealFormula ν)) with
    | nil =>
      obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hne
      have hfin0 := ih e₀ he₀
      have hcoe : ((evalSTLERealFormula ν e₀).toReal : EReal) = evalSTLERealFormula ν e₀ :=
        EReal.coe_toReal hfin0.1 hfin0.2
      have hmem : (evalSTLERealFormula ν e₀).toReal ∈
          erealFiniteValues (s.toList.map (evalSTLERealFormula ν)) := by
        rw [mem_erealFiniteValues_iff, hcoe]
        exact List.mem_map_of_mem he₀
      rw [hfin] at hmem
      cases hmem
    | cons r t =>
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  | @or _ s hne _ ih =>
    rw [evalSTLERealFormula_or]
    simp only [stlERealOr, stlERealAnd]
    have hnbot :
        (⊥ : EReal) ∉ (s.toList.map (evalSTLERealFormula ν)).map (fun x : EReal ↦ -x) := by
      intro hmem
      rcases List.mem_map.1 hmem with ⟨y, hy, hyb⟩
      rcases List.mem_map.1 hy with ⟨e', he', rfl⟩
      exact (ih e' he').1 (EReal.neg_eq_bot_iff.1 hyb)
    rw [ite_eq_right hnbot]
    cases hfin : erealFiniteValues
        ((s.toList.map (evalSTLERealFormula ν)).map (fun x : EReal ↦ -x)) with
    | nil =>
      obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hne
      have hfin0 := ih e₀ he₀
      have hntop : -evalSTLERealFormula ν e₀ ≠ ⊤ := fun h ↦ hfin0.2 (EReal.neg_eq_top_iff.1 h)
      have hnbot' : -evalSTLERealFormula ν e₀ ≠ ⊥ := fun h ↦ hfin0.1 (EReal.neg_eq_bot_iff.1 h)
      have hcoe : ((-evalSTLERealFormula ν e₀).toReal : EReal) = -evalSTLERealFormula ν e₀ :=
        EReal.coe_toReal hntop hnbot'
      have hmem : (-evalSTLERealFormula ν e₀).toReal ∈ erealFiniteValues
          ((s.toList.map (evalSTLERealFormula ν)).map (fun x : EReal ↦ -x)) := by
        rw [mem_erealFiniteValues_iff, hcoe]
        exact List.mem_map_of_mem (f := fun x : EReal ↦ -x) (List.mem_map_of_mem he₀)
      rw [hfin] at hmem
      cases hmem
    | cons r t =>
      exact ⟨fun h ↦ EReal.coe_ne_bot _ (EReal.neg_eq_top_iff.1 h),
        fun h ↦ EReal.coe_ne_top _ (EReal.neg_eq_bot_iff.1 h)⟩

/-- Non-vacuity witness for `HasNoBoolOrEmpty`: the `ε`-`δ`-robustness formula `epsDeltaRobust`
(Example 5) satisfies `HasNoBoolOrEmpty`, hence always evaluates to a finite real in
extended-real STL. -/
theorem hasNoBoolOrEmpty_epsDeltaRobust {n m : ℕ} (delta : Expr .realT)
    (f : Expr (.funT (n + 1) (m + 1))) (v x : Expr (.vectorT (n + 1))) :
    HasNoBoolOrEmpty (epsDeltaRobust delta f v x) :=
  HasNoBoolOrEmpty.cmp .le _ _

/-- Branch lemma for `stlAnd` when the list minimum is negative. -/
theorem stlAnd_cons_of_min_neg (ν : ℝ) {a₀ : ℝ} {s : List ℝ} (hmin : listMin a₀ s < 0) :
    stlAnd ν (a₀ :: s) = stlAndLt0 ν (a₀ :: s) := by
  simp only [stlAnd]
  exact ite_eq_left hmin

/-- Branch lemma for `stlAnd` when the list minimum is positive. -/
theorem stlAnd_cons_of_min_pos (ν : ℝ) {a₀ : ℝ} {s : List ℝ} (hmin : 0 < listMin a₀ s) :
    stlAnd ν (a₀ :: s) = stlAndGt0 ν (a₀ :: s) := by
  simp only [stlAnd]
  rw [ite_eq_right (not_lt_of_gt hmin), ite_eq_left hmin]

/-- Permutation invariance of `stlAndLt0 ν`. -/
theorem stlAndLt0_perm (ν : ℝ) {s₁ s₂ : List ℝ} (h : s₁.Perm s₂) :
    stlAndLt0 ν s₁ = stlAndLt0 ν s₂ := by
  simp only [stlAndLt0]
  have hnum : s₁.map (fun x ↦ s₁.foldr min x * Real.exp (minDev x s₁) *
      Real.exp (ν * minDev x s₁)) =
      s₁.map (fun x ↦ s₂.foldr min x * Real.exp (minDev x s₂) *
      Real.exp (ν * minDev x s₂)) := by
    apply List.map_congr_left
    intro x _
    rw [foldr_min_perm h x, minDev_perm h x]
  have hden : s₁.map (fun x ↦ Real.exp (ν * minDev x s₁)) =
      s₁.map (fun x ↦ Real.exp (ν * minDev x s₂)) := by
    apply List.map_congr_left
    intro x _
    rw [minDev_perm h x]
  rw [hnum, hden, (h.map _).sum_eq, (h.map _).sum_eq]

/-- Permutation invariance of `stlAndGt0 ν`. -/
theorem stlAndGt0_perm (ν : ℝ) {s₁ s₂ : List ℝ} (h : s₁.Perm s₂) :
    stlAndGt0 ν s₁ = stlAndGt0 ν s₂ := by
  simp only [stlAndGt0]
  have hnum : s₁.map (fun x ↦ x * Real.exp (-ν * minDev x s₁)) =
      s₁.map (fun x ↦ x * Real.exp (-ν * minDev x s₂)) := by
    apply List.map_congr_left
    intro x _
    rw [minDev_perm h x]
  have hden : s₁.map (fun x ↦ Real.exp (-ν * minDev x s₁)) =
      s₁.map (fun x ↦ Real.exp (-ν * minDev x s₂)) := by
    apply List.map_congr_left
    intro x _
    rw [minDev_perm h x]
  rw [hnum, hden, (h.map _).sum_eq, (h.map _).sum_eq]

/-- Idempotence of `stlAndLt0 ν` on replicated lists. -/
theorem stlAndLt0_replicate (ν : ℝ) (M : ℕ) (p : ℝ) :
    stlAndLt0 ν (List.replicate (M + 1) p) = p := by
  have hpos : ((M : ℝ) + 1) ≠ 0 := by positivity
  simp only [stlAndLt0, List.map_replicate, List.sum_replicate, nsmul_eq_mul, minDev_replicate,
    mul_zero, Real.exp_zero, mul_one, Nat.cast_add, Nat.cast_one]
  have hmin : (List.replicate (M + 1) p).foldr min p = p := by
    rw [List.replicate_succ, foldr_min_eq_listMin_of_mem List.mem_cons_self, listMin_replicate]
  rw [hmin]
  field_simp

/-- Idempotence of `stlAndGt0 ν` on replicated lists. -/
theorem stlAndGt0_replicate (ν : ℝ) (M : ℕ) (p : ℝ) :
    stlAndGt0 ν (List.replicate (M + 1) p) = p := by
  have hpos : ((M : ℝ) + 1) ≠ 0 := by positivity
  simp only [stlAndGt0, List.map_replicate, List.sum_replicate, nsmul_eq_mul, minDev_replicate,
    mul_zero, Real.exp_zero, mul_one, Nat.cast_add, Nat.cast_one]
  field_simp

private theorem listMin_add_replicate_of_neg (M : ℕ) (p : ℝ) {h : ℝ} (hh : h < 0) :
    listMin (p + h) (List.replicate M p) = p + h := by
  induction M with
  | zero => simp [listMin]
  | succ k ih =>
    simp only [listMin, List.replicate_succ, List.foldr_cons] at ih ⊢
    rw [ih, min_eq_right (by linarith)]

private theorem listMin_add_replicate_of_pos (M : ℕ) (p : ℝ) {h : ℝ} (hh : 0 < h) :
    listMin (p + h) (List.replicate M p) = if M = 0 then p + h else p := by
  induction M with
  | zero => simp [listMin]
  | succ k ih =>
    simp only [listMin, List.replicate_succ, List.foldr_cons, Nat.succ_ne_zero, ↓reduceIte] at ih ⊢
    cases k with
    | zero =>
      simp only [List.replicate_zero, List.foldr_nil]
      exact min_eq_left (by linarith)
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at ih
      rw [ih, min_self]

/-- Closed-form reduction of `stlAndLt0 ν ((p + h) :: replicate M p)` for `h < 0`. -/
theorem stlAndLt0_add_replicate_of_neg (ν : ℝ) (M : ℕ) (p : ℝ) {h : ℝ} (hh : h < 0) :
    stlAndLt0 ν ((p + h) :: List.replicate M p) =
      ((p + h) + (M : ℝ) * ((p + h) * Real.exp (-h / (p + h)) *
          Real.exp (ν * (-h / (p + h))))) *
        (1 + (M : ℝ) * Real.exp (ν * (-h / (p + h))))⁻¹ := by
  have hmin : listMin (p + h) (List.replicate M p) = p + h :=
    listMin_add_replicate_of_neg M p hh
  have hfold_head : ((p + h) :: List.replicate M p).foldr min (p + h) = p + h := by
    rw [foldr_min_eq_listMin_of_mem List.mem_cons_self, hmin]
  have hmd_head : minDev (p + h) ((p + h) :: List.replicate M p) = 0 := by
    simp [minDev, hfold_head]
  have hfold_tail : ∀ x ∈ List.replicate M p,
      ((p + h) :: List.replicate M p).foldr min x = p + h := by
    intro x hx
    rw [foldr_min_eq_listMin_of_mem (List.mem_cons_of_mem _ hx), hmin]
  have hmd_tail : ∀ x ∈ List.replicate M p,
      minDev x ((p + h) :: List.replicate M p) = -h / (p + h) := by
    intro x hx
    have hxp : x = p := (List.mem_replicate.1 hx).2
    rw [minDev, hfold_tail x hx, hxp, div_eq_mul_inv]
    ring
  simp only [stlAndLt0, List.map_cons, List.sum_cons, hfold_head, hmd_head, mul_zero,
    Real.exp_zero, mul_one]
  have hnum_tail : (List.replicate M p).map (fun x ↦ ((p + h) :: List.replicate M p).foldr min x *
      Real.exp (minDev x ((p + h) :: List.replicate M p)) *
      Real.exp (ν * minDev x ((p + h) :: List.replicate M p))) =
      List.replicate M ((p + h) * Real.exp (-h / (p + h)) *
        Real.exp (ν * (-h / (p + h)))) := by
    rw [List.map_replicate]
    cases M with
    | zero => rfl
    | succ k =>
      have hp_mem : p ∈ List.replicate (k + 1) p := List.mem_replicate.2 ⟨Nat.succ_ne_zero k, rfl⟩
      rw [hfold_tail p hp_mem, hmd_tail p hp_mem]
  have hden_tail : (List.replicate M p).map
      (fun x ↦ Real.exp (ν * minDev x ((p + h) :: List.replicate M p))) =
      List.replicate M (Real.exp (ν * (-h / (p + h)))) := by
    rw [List.map_replicate]
    cases M with
    | zero => rfl
    | succ k =>
      have hp_mem : p ∈ List.replicate (k + 1) p := List.mem_replicate.2 ⟨Nat.succ_ne_zero k, rfl⟩
      rw [hmd_tail p hp_mem]
  rw [hnum_tail, hden_tail, List.sum_replicate, List.sum_replicate, nsmul_eq_mul, nsmul_eq_mul]

/-- Closed-form reduction of `stlAndLt0 ν ((p + h) :: replicate M p)` for `h > 0`. -/
theorem stlAndLt0_add_replicate_of_pos (ν : ℝ) (M : ℕ) (p : ℝ) {h : ℝ} (hh : 0 < h) :
    stlAndLt0 ν ((p + h) :: List.replicate M p) =
      (if M = 0 then p + h else
        (p * Real.exp (h / p) * Real.exp (ν * (h / p)) + (M : ℝ) * p) *
          (Real.exp (ν * (h / p)) + (M : ℝ))⁻¹) := by
  cases M with
  | zero =>
    simp only [List.replicate_zero, ↓reduceIte, stlAndLt0, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, minDev, List.foldr_cons, List.foldr_nil, min_self,
      sub_self, zero_mul, mul_zero, Real.exp_zero, mul_one, inv_one]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hmin : listMin (p + h) (List.replicate (k + 1) p) = p := by
      simpa using listMin_add_replicate_of_pos (k + 1) p hh
    have hfold_head : ((p + h) :: List.replicate (k + 1) p).foldr min (p + h) = p := by
      rw [foldr_min_eq_listMin_of_mem List.mem_cons_self, hmin]
    have hmd_head : minDev (p + h) ((p + h) :: List.replicate (k + 1) p) = h / p := by
      rw [minDev, hfold_head, add_sub_cancel_left, div_eq_mul_inv]
    have hp_mem : p ∈ List.replicate (k + 1) p := List.mem_replicate.2 ⟨Nat.succ_ne_zero k, rfl⟩
    have hfold_p : ((p + h) :: List.replicate (k + 1) p).foldr min p = p := by
      rw [foldr_min_eq_listMin_of_mem (List.mem_cons_of_mem _ hp_mem), hmin]
    have hmd_p : minDev p ((p + h) :: List.replicate (k + 1) p) = 0 := by
      rw [minDev, hfold_p, sub_self, zero_mul]
    simp only [stlAndLt0, List.map_cons, List.sum_cons, hfold_head, hmd_head, List.map_replicate,
      hfold_p, hmd_p, mul_zero, Real.exp_zero, mul_one, List.sum_replicate, nsmul_eq_mul]

/-- Closed-form reduction of `stlAndGt0 ν ((p + h) :: replicate M p)` for `h < 0`. -/
theorem stlAndGt0_add_replicate_of_neg (ν : ℝ) (M : ℕ) (p : ℝ) {h : ℝ} (hh : h < 0) :
    stlAndGt0 ν ((p + h) :: List.replicate M p) =
      ((p + h) + (M : ℝ) * (p * Real.exp (-ν * (-h / (p + h))))) *
        (1 + (M : ℝ) * Real.exp (-ν * (-h / (p + h))))⁻¹ := by
  have hmin : listMin (p + h) (List.replicate M p) = p + h :=
    listMin_add_replicate_of_neg M p hh
  have hmd_head : minDev (p + h) ((p + h) :: List.replicate M p) = 0 := by
    simp [minDev, foldr_min_eq_listMin_of_mem List.mem_cons_self, hmin]
  have hmd_tail : ∀ x ∈ List.replicate M p,
      minDev x ((p + h) :: List.replicate M p) = -h / (p + h) := by
    intro x hx
    have hxp : x = p := (List.mem_replicate.1 hx).2
    rw [minDev, foldr_min_eq_listMin_of_mem (List.mem_cons_of_mem _ hx), hmin, hxp, div_eq_mul_inv]
    ring
  simp only [stlAndGt0, List.map_cons, List.sum_cons, hmd_head, mul_zero, Real.exp_zero, mul_one]
  have hnum_tail : (List.replicate M p).map
      (fun x ↦ x * Real.exp (-ν * minDev x ((p + h) :: List.replicate M p))) =
      List.replicate M (p * Real.exp (-ν * (-h / (p + h)))) := by
    rw [List.map_replicate]
    cases M with
    | zero => rfl
    | succ k =>
      have hp_mem : p ∈ List.replicate (k + 1) p := List.mem_replicate.2 ⟨Nat.succ_ne_zero k, rfl⟩
      rw [hmd_tail p hp_mem]
  have hden_tail : (List.replicate M p).map
      (fun x ↦ Real.exp (-ν * minDev x ((p + h) :: List.replicate M p))) =
      List.replicate M (Real.exp (-ν * (-h / (p + h)))) := by
    rw [List.map_replicate]
    cases M with
    | zero => rfl
    | succ k =>
      have hp_mem : p ∈ List.replicate (k + 1) p := List.mem_replicate.2 ⟨Nat.succ_ne_zero k, rfl⟩
      rw [hmd_tail p hp_mem]
  rw [hnum_tail, hden_tail, List.sum_replicate, List.sum_replicate, nsmul_eq_mul, nsmul_eq_mul]

/-- Closed-form reduction of `stlAndGt0 ν ((p + h) :: replicate M p)` for `h > 0`. -/
theorem stlAndGt0_add_replicate_of_pos (ν : ℝ) (M : ℕ) (p : ℝ) {h : ℝ} (hh : 0 < h) :
    stlAndGt0 ν ((p + h) :: List.replicate M p) =
      (if M = 0 then p + h else
        ((p + h) * Real.exp (-ν * (h / p)) + (M : ℝ) * p) *
          (Real.exp (-ν * (h / p)) + (M : ℝ))⁻¹) := by
  cases M with
  | zero =>
    simp only [List.replicate_zero, ↓reduceIte, stlAndGt0, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, minDev, List.foldr_cons, List.foldr_nil, min_self,
      sub_self, zero_mul, mul_zero, Real.exp_zero, mul_one, inv_one]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hmin : listMin (p + h) (List.replicate (k + 1) p) = p := by
      simpa using listMin_add_replicate_of_pos (k + 1) p hh
    have hmd_head : minDev (p + h) ((p + h) :: List.replicate (k + 1) p) = h / p := by
      rw [minDev, foldr_min_eq_listMin_of_mem List.mem_cons_self, hmin, add_sub_cancel_left,
        div_eq_mul_inv]
    have hp_mem : p ∈ List.replicate (k + 1) p := List.mem_replicate.2 ⟨Nat.succ_ne_zero k, rfl⟩
    have hmd_p : minDev p ((p + h) :: List.replicate (k + 1) p) = 0 := by
      rw [minDev, foldr_min_eq_listMin_of_mem (List.mem_cons_of_mem _ hp_mem), hmin, sub_self,
        zero_mul]
    simp only [stlAndGt0, List.map_cons, List.sum_cons, hmd_head, List.map_replicate, hmd_p,
      mul_zero, Real.exp_zero, mul_one, List.sum_replicate, nsmul_eq_mul]

end Papers.arxiv_2403_13700
