module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrei Beinarovich, Sergey Stepanov, Alexander Zaslavsky, "Optimization of Discrete Parameters
Using the Adaptive Gradient Method and Directed Evolution", arXiv:2401.06834 (v1, 2024-01-12),
https://arxiv.org/abs/2401.06834. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Penalized Loss Formulation for Constrained Discrete Optimization

Lean 4 formalization (under standard Lean axioms) of the constrained binary optimization problem,
the positive-part power penalty loss, exact finite-domain penalty equivalence, small-penalty
forbidden-region minimizers, boundary smoothness for exponent `ν > 1`, and the `ν = 1` boundary
gradient jump from Andrei Beinarovich, Sergey Stepanov, and Alexander Zaslavsky, *Optimization of
Discrete Parameters Using the Adaptive Gradient Method and Directed Evolution*
(`arXiv:2401.06834v1`, `main.tex`).

## Main declarations

- **Allowed/forbidden regions and positive-part penalty loss**:
  - `Papers.arxiv_2401_06834.IsAllowed` , `Papers.arxiv_2401_06834.allowedRegion` ,
    `Papers.arxiv_2401_06834.forbiddenRegion` ,
    `Papers.arxiv_2401_06834.compl_allowedRegion_eq_forbiddenRegion`,
    `Papers.arxiv_2401_06834.compl_forbiddenRegion_eq_allowedRegion`,
    `Papers.arxiv_2401_06834.disjoint_allowedRegion_forbiddenRegion`.
  - `Papers.arxiv_2401_06834.posPartPenalty`, `Papers.arxiv_2401_06834.penaltyLoss`,
    `Papers.arxiv_2401_06834.penaltyLoss_eq_neg_add_mul_posPartPenalty`,
    `Papers.arxiv_2401_06834.posPartPenalty_of_nonpos` ,
    `Papers.arxiv_2401_06834.posPartPenalty_of_pos` ,
    `Papers.arxiv_2401_06834.penaltyLoss_of_allowed` ,
    `Papers.arxiv_2401_06834.penaltyLoss_of_forbidden` ,
    `Papers.arxiv_2401_06834.posPartPenalty_nonneg` ,
    `Papers.arxiv_2401_06834.penaltyLoss_ge_neg_obj` ,
    `Papers.arxiv_2401_06834.penaltyLoss_gt_neg_obj_of_forbidden` ,
    `Papers.arxiv_2401_06834.penalty_term_eq_zero_iff` ,
    `Papers.arxiv_2401_06834.erratum_penalty_nonzero_on_pos`.
- **Binary hypercube `{0, 1}^ι` in `EuclideanSpace ℝ ι`**:
  - `Papers.arxiv_2401_06834.binarySet`, `Papers.arxiv_2401_06834.mem_binarySet_iff_forall`,
    `Papers.arxiv_2401_06834.boolToEuclidean`, `Papers.arxiv_2401_06834.boolEquivBinarySet`.
  - `Papers.arxiv_2401_06834.finite_binarySet`, `Papers.arxiv_2401_06834.isCompact_binarySet`,
    `Papers.arxiv_2401_06834.nonempty_binarySet`, `Papers.arxiv_2401_06834.ncard_binarySet`.
- **Exact penalty threshold and small-`γ` forbidden minimizers**:
  - `Papers.arxiv_2401_06834.isMaxOn_of_isMinOn_penaltyLoss_of_allowed`,
    `Papers.arxiv_2401_06834.exists_threshold_isMinOn_penaltyLoss_iff_isMaxOn_allowed`,
    `Papers.arxiv_2401_06834.exists_threshold_binarySet_penaltyLoss_iff`,
    `Papers.arxiv_2401_06834.penaltyLoss_min_in_forbidden_of_small_gamma`.
- **Boundary smoothness (`1 < ν`), forbidden-region gradient, and `ν = 1` cusp**:
  - `Papers.arxiv_2401_06834.hasDerivAt_posPartPenalty` ,
    `Papers.arxiv_2401_06834.deriv_posPartPenalty` ,
    `Papers.arxiv_2401_06834.continuous_deriv_posPartPenalty` ,
    `Papers.arxiv_2401_06834.contDiff_one_posPartPenalty` .
  - `Papers.arxiv_2401_06834.hasFDerivAt_penaltyLoss` ,
    `Papers.arxiv_2401_06834.hasGradientAt_penaltyLoss` ,
    `Papers.arxiv_2401_06834.hasFDerivAt_penaltyLoss_of_pos` ,
    `Papers.arxiv_2401_06834.hasGradientAt_penaltyLoss_of_pos` .
  - `Papers.arxiv_2401_06834.hasDerivWithinAt_penalty_one_Iic`,
    `Papers.arxiv_2401_06834.hasDerivWithinAt_penalty_one_Ici`,
    `Papers.arxiv_2401_06834.not_differentiableAt_penalty_one_zero`,
    `Papers.arxiv_2401_06834.not_differentiableAt_posPartPenalty_one_zero`.
- **Concrete 2-item binary knapsack witness in `EuclideanSpace ℝ (Fin 2)`**:
  - `Papers.arxiv_2401_06834.knapsackValFin2`, `Papers.arxiv_2401_06834.knapsackConstrFin2`,
    `Papers.arxiv_2401_06834.knapsackFin2_erratum_penalty_sign`,
    `Papers.arxiv_2401_06834.knapsackFin2_small_gamma_forbidden_min`,
    `Papers.arxiv_2401_06834.knapsackFin2_large_gamma_allowed_min`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2401.06834v1`):
- Section 3 (`\label{method}`, lines 212–230):
  - Constrained binary maximization (Eq. (1), lines 212–216): `Papers.arxiv_2401_06834.IsAllowed`,
    `Papers.arxiv_2401_06834.allowedRegion` , `Papers.arxiv_2401_06834.forbiddenRegion` ,
    `Papers.arxiv_2401_06834.IsBinaryVec` ,
    `Papers.arxiv_2401_06834.binarySet`, `Papers.arxiv_2401_06834.boolEquivBinarySet`.
  - Penalized loss (Eq. (2), lines 219–223) and exact finite-domain equivalence:
    `Papers.arxiv_2401_06834.posPartPenalty`, `Papers.arxiv_2401_06834.penaltyLoss`,
    `Papers.arxiv_2401_06834.penalty_term_eq_zero_iff`,
    `Papers.arxiv_2401_06834.isMaxOn_of_isMinOn_penaltyLoss_of_allowed`,
    `Papers.arxiv_2401_06834.exists_threshold_isMinOn_penaltyLoss_iff_isMaxOn_allowed`,
    `Papers.arxiv_2401_06834.exists_threshold_binarySet_penaltyLoss_iff`.
  - Smooth boundary transition for `ν > 1` (lines 224–228):
    `Papers.arxiv_2401_06834.hasDerivAt_posPartPenalty` ,
    `Papers.arxiv_2401_06834.continuous_deriv_posPartPenalty` ,
    `Papers.arxiv_2401_06834.contDiff_one_posPartPenalty` ,
    `Papers.arxiv_2401_06834.hasFDerivAt_penaltyLoss` ,
    `Papers.arxiv_2401_06834.hasGradientAt_penaltyLoss`.
- Section 3.3 (`lines 322–327`):
  - `ν = 1` cusp / gradient jump at `w(x) = 0` (lines 322–323):
    `Papers.arxiv_2401_06834.hasDerivWithinAt_penalty_one_Iic`,
    `Papers.arxiv_2401_06834.hasDerivWithinAt_penalty_one_Ici`,
    `Papers.arxiv_2401_06834.not_differentiableAt_penalty_one_zero`.
  - Small-`γ` minimizer escaping into the forbidden region `w(x) > 0` (lines 325–326):
    `Papers.arxiv_2401_06834.penaltyLoss_min_in_forbidden_of_small_gamma`,
    `Papers.arxiv_2401_06834.knapsackFin2_small_gamma_forbidden_min`,
    `Papers.arxiv_2401_06834.knapsackFin2_large_gamma_allowed_min`.
- Appendix B (`\label{AppCONGA}`, Eq. (8), lines 636–641):
  - Loss and gradient formula on the open forbidden region `w(x) > 0` for any `ν > 0`:
    `Papers.arxiv_2401_06834.penaltyLoss_of_forbidden` ,
    `Papers.arxiv_2401_06834.hasFDerivAt_penaltyLoss_of_pos` ,
    `Papers.arxiv_2401_06834.hasGradientAt_penaltyLoss_of_pos`.

## Formalization Notes

- **Allowed vs. forbidden inequality direction in prose (`arXiv:2401.06834v1`, Section 3 line 228
  and Section 3.3 line 323)**: Eq. (1) (line 215) states the constraint as `w(x) ≤ 0`, Eq. (2)
  (`\label{loss}`, line 220) penalizes `[\max(0, w(x))]^ν` for violating `w(x) ≤ 0` (line 223), and
  line 326 identifies the forbidden region as `w(x) > 0`. In two surrounding prose sentences,
  however, line 228 refers to *"the allowed region `w(x) ≥ 0` to the forbidden one `w(x) < 0`"* and
  line 323 states *"the penalty is zero when `w(x) ≥ 0`, and different from zero otherwise"*. Under
  Eq. (2) with `γ > 0` and `ν > 0`, the penalty term `(γ / ν) [\max(0, w(x))]^ν` vanishes if and
  only if `w(x) ≤ 0` (`Papers.arxiv_2401_06834.penalty_term_eq_zero_iff`), as witnessed concretely
  on scalars
  (`Papers.arxiv_2401_06834.erratum_penalty_nonzero_on_pos`) and on `binarySet (Fin 2)` with
  `v(x) > 0` at
  `x11 = (1, 1)` versus `x01 = (0, 1)`
  (`Papers.arxiv_2401_06834.knapsackFin2_erratum_penalty_sign`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2401_06834

open Optimization

/-! ### Allowed and forbidden regions and positive-part power penalty -/

section AllowedAndPenalty

variable {α : Type*}

/-- A point `x` lies in the allowed region of the inequality constraint `w` when `w x ≤ 0`. -/
def IsAllowed (w : α → ℝ) (x : α) : Prop :=
  w x ≤ 0

theorem isAllowed_def (w : α → ℝ) (x : α) : IsAllowed w x ↔ w x ≤ 0 :=
  Iff.rfl

@[simp, grind =]
theorem isAllowed_iff {w : α → ℝ} {x : α} : IsAllowed w x ↔ w x ≤ 0 :=
  Iff.rfl

/-- The allowed (feasible) region `{x | w x ≤ 0}` associated with constraint `w`. -/
def allowedRegion (w : α → ℝ) : Set α :=
  {x | w x ≤ 0}

theorem allowedRegion_def (w : α → ℝ) : allowedRegion w = {x | w x ≤ 0} :=
  rfl

/-- The forbidden (constraint-violating) region `{x | 0 < w x}` associated with constraint `w`. -/
def forbiddenRegion (w : α → ℝ) : Set α :=
  {x | 0 < w x}

theorem forbiddenRegion_def (w : α → ℝ) : forbiddenRegion w = {x | 0 < w x} :=
  rfl

@[simp, grind =]
theorem mem_allowedRegion_iff {w : α → ℝ} {x : α} : x ∈ allowedRegion w ↔ w x ≤ 0 :=
  Iff.rfl

@[simp, grind =]
theorem mem_forbiddenRegion_iff {w : α → ℝ} {x : α} : x ∈ forbiddenRegion w ↔ 0 < w x :=
  Iff.rfl

@[simp, grind =]
theorem compl_allowedRegion_eq_forbiddenRegion (w : α → ℝ) :
    (allowedRegion w)ᶜ = forbiddenRegion w := by
  ext x
  simp [not_le]

@[simp, grind =]
theorem compl_forbiddenRegion_eq_allowedRegion (w : α → ℝ) :
    (forbiddenRegion w)ᶜ = allowedRegion w := by
  ext x
  simp [not_lt]

/-- The allowed and forbidden regions of any constraint `w` are disjoint. -/
theorem disjoint_allowedRegion_forbiddenRegion (w : α → ℝ) :
    Disjoint (allowedRegion w) (forbiddenRegion w) := by
  rw [Set.disjoint_left]
  intro x hall hforb
  exact not_lt_of_ge (mem_allowedRegion_iff.mp hall) (mem_forbiddenRegion_iff.mp hforb)

/-- Scalar positive-part power penalty `(max 0 u) ^ ν / ν` for constraint residual `u : ℝ`
and positive exponent `ν : ℝ`. -/
noncomputable def posPartPenalty (ν u : ℝ) : ℝ :=
  (max 0 u) ^ ν / ν

theorem posPartPenalty_def (ν u : ℝ) : posPartPenalty ν u = (max 0 u) ^ ν / ν :=
  rfl

/-- Penalized minimization objective `-v x + (γ / ν) * (max 0 (w x)) ^ ν` associated with
maximizing `v` subject to `w x ≤ 0` under penalty weight `γ` and exponent `ν`. -/
noncomputable def penaltyLoss (v w : α → ℝ) (γ ν : ℝ) (x : α) : ℝ :=
  -v x + (γ / ν) * (max 0 (w x)) ^ ν

theorem penaltyLoss_def (v w : α → ℝ) (γ ν : ℝ) (x : α) :
    penaltyLoss v w γ ν x = -v x + (γ / ν) * (max 0 (w x)) ^ ν :=
  rfl

/-- Decomposition of `penaltyLoss` into `-v x` plus `γ` times `posPartPenalty ν (w x)`. -/
theorem penaltyLoss_eq_neg_add_mul_posPartPenalty (v w : α → ℝ) (γ ν : ℝ) (x : α) :
    penaltyLoss v w γ ν x = -v x + γ * posPartPenalty ν (w x) := by
  rw [penaltyLoss_def, posPartPenalty_def]
  ring

@[simp, grind =]
theorem posPartPenalty_of_nonpos {ν u : ℝ} (hν : 0 < ν) (hu : u ≤ 0) :
    posPartPenalty ν u = 0 := by
  rw [posPartPenalty_def, max_eq_left hu, Real.zero_rpow hν.ne', zero_div]

@[simp, grind =]
theorem posPartPenalty_of_pos {ν u : ℝ} (hu : 0 < u) :
    posPartPenalty ν u = u ^ ν / ν := by
  rw [posPartPenalty_def, max_eq_right hu.le]

@[simp, grind =]
theorem penaltyLoss_of_allowed {v w : α → ℝ} {γ ν : ℝ} {x : α} (hν : 0 < ν) (hw : w x ≤ 0) :
    penaltyLoss v w γ ν x = -v x := by
  rw [penaltyLoss_eq_neg_add_mul_posPartPenalty, posPartPenalty_of_nonpos hν hw, mul_zero, add_zero]

@[simp, grind =]
theorem penaltyLoss_of_forbidden {v w : α → ℝ} {γ ν : ℝ} {x : α} (hw : 0 < w x) :
    penaltyLoss v w γ ν x = -v x + (γ / ν) * (w x) ^ ν := by
  rw [penaltyLoss_def, max_eq_right hw.le]

/-- For `0 ≤ ν`, `posPartPenalty ν u` is nonnegative for every real `u`. -/
theorem posPartPenalty_nonneg {ν : ℝ} (hν : 0 ≤ ν) (u : ℝ) :
    0 ≤ posPartPenalty ν u := by
  rw [posPartPenalty_def]
  exact div_nonneg (Real.rpow_nonneg (le_max_left 0 u) ν) hν

/-- For `0 ≤ γ` and `0 < ν`, the penalized loss is bounded below by `-v x` everywhere. -/
theorem penaltyLoss_ge_neg_obj {v w : α → ℝ} {γ ν : ℝ} (hγ : 0 ≤ γ) (hν : 0 < ν) (x : α) :
    -v x ≤ penaltyLoss v w γ ν x := by
  rw [penaltyLoss_eq_neg_add_mul_posPartPenalty]
  exact le_add_of_nonneg_right (mul_nonneg hγ (posPartPenalty_nonneg hν.le (w x)))

/-- On the forbidden region `0 < w x` with `0 < γ` and `0 < ν`, the penalized loss strictly
exceeds `-v x`. -/
theorem penaltyLoss_gt_neg_obj_of_forbidden {v w : α → ℝ} {γ ν : ℝ} {x : α}
    (hγ : 0 < γ) (hν : 0 < ν) (hw : 0 < w x) :
    -v x < penaltyLoss v w γ ν x := by
  rw [penaltyLoss_of_forbidden hw, lt_add_iff_pos_right]
  exact mul_pos (div_pos hγ hν) (Real.rpow_pos_of_pos hw ν)

/-- For `0 < γ` and `0 < ν`, the penalty term `(γ / ν) * (max 0 (w x)) ^ ν` vanishes if and only if
`w x ≤ 0`. -/
theorem penalty_term_eq_zero_iff {w : α → ℝ} {γ ν : ℝ} {x : α} (hγ : 0 < γ) (hν : 0 < ν) :
    (γ / ν) * (max 0 (w x)) ^ ν = 0 ↔ w x ≤ 0 := by
  have hγν : γ / ν ≠ 0 := (div_pos hγ hν).ne'
  rw [mul_eq_zero, or_iff_right hγν, Real.rpow_eq_zero (le_max_left 0 (w x)) hν.ne']
  exact ⟨fun h ↦ (le_max_right 0 (w x)).trans_eq h, max_eq_left⟩

/-- Concrete witness with `γ = 1`, `ν = 2`, and `w = id` verifying that the penalty term evaluates
to `1 / 2 ≠ 0` at `x = 1 > 0` and to `0` at `x = -1 < 0`, so the zero-penalty allowed region is
`w x ≤ 0` rather than `w x ≥ 0`. -/
theorem erratum_penalty_nonzero_on_pos :
    (0 : ℝ) < 1 ∧
      ((1 : ℝ) / 2) * (max 0 ((id : ℝ → ℝ) 1)) ^ (2 : ℝ) = 1 / 2 ∧
      ((1 : ℝ) / 2) * (max 0 ((id : ℝ → ℝ) 1)) ^ (2 : ℝ) ≠ 0 ∧
      (-1 : ℝ) < 0 ∧
      ((1 : ℝ) / 2) * (max 0 ((id : ℝ → ℝ) (-1))) ^ (2 : ℝ) = 0 := by
  refine ⟨by norm_num, ?_, ?_, by norm_num, ?_⟩ <;> norm_num

end AllowedAndPenalty

/-! ### Binary hypercube `{0, 1}^ι` in `EuclideanSpace ℝ ι` -/

section BinaryVectors

/-- The binary hypercube `{0, 1}^ι` embedded in `EuclideanSpace ℝ ι`. -/
def binarySet (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  {x | IsBinaryVec x.ofLp}

theorem binarySet_def (ι : Type*) : binarySet ι = {x | IsBinaryVec x.ofLp} :=
  rfl

@[simp, grind =]
theorem mem_binarySet_iff {ι : Type*} {x : EuclideanSpace ℝ ι} :
    x ∈ binarySet ι ↔ IsBinaryVec x.ofLp :=
  Iff.rfl

/-- Membership in `binarySet ι` is equivalent to every coordinate equaling `0` or `1`. -/
theorem mem_binarySet_iff_forall {ι : Type*} {x : EuclideanSpace ℝ ι} :
    x ∈ binarySet ι ↔ ∀ i, x.ofLp i = 0 ∨ x.ofLp i = 1 := by
  simp only [mem_binarySet_iff, isBinaryVec_iff, isBinary_iff]

/-- Canonical embedding `(ι → Bool) → EuclideanSpace ℝ ι` sending `true` to `1` and `false` to
`0` coordinatewise. -/
def boolToEuclidean {ι : Type*} (b : ι → Bool) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ if b i then (1 : ℝ) else 0)

theorem boolToEuclidean_def {ι : Type*} (b : ι → Bool) :
    boolToEuclidean b = WithLp.toLp 2 (fun i ↦ if b i then (1 : ℝ) else 0) :=
  rfl

@[simp, grind =]
theorem boolToEuclidean_ofLp {ι : Type*} (b : ι → Bool) (i : ι) :
    (boolToEuclidean b).ofLp i = if b i then (1 : ℝ) else 0 :=
  rfl

/-- Every Boolean assignment mapped via `boolToEuclidean` has binary coordinates. -/
theorem isBinaryVec_boolToEuclidean {ι : Type*} (b : ι → Bool) :
    IsBinaryVec (boolToEuclidean b).ofLp := by
  rw [isBinaryVec_iff]
  intro i
  cases hb : b i <;> simp [hb]

/-- Every Boolean assignment mapped via `boolToEuclidean` belongs to `binarySet ι`. -/
theorem boolToEuclidean_mem_binarySet {ι : Type*} (b : ι → Bool) :
    boolToEuclidean b ∈ binarySet ι :=
  isBinaryVec_boolToEuclidean b

/-- Coordinatewise injectivity of `boolToEuclidean`. -/
theorem boolToEuclidean_injective {ι : Type*} :
    Function.Injective (boolToEuclidean (ι := ι)) := by
  intro b₁ b₂ h
  funext i
  have hi : (boolToEuclidean b₁).ofLp i = (boolToEuclidean b₂).ofLp i :=
    congr_fun (congr_arg WithLp.ofLp h) i
  cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp [hb₁, hb₂] at hi ⊢

/-- Bijection between Boolean assignments `ι → Bool` and the binary hypercube `binarySet ι`. -/
noncomputable def boolEquivBinarySet (ι : Type*) : (ι → Bool) ≃ binarySet ι where
  toFun b := ⟨boolToEuclidean b, boolToEuclidean_mem_binarySet b⟩
  invFun x i := @decide (x.1.ofLp i = 1) (Classical.propDecidable _)
  left_inv b := by
    funext i
    cases hb : b i <;> simp [hb]
  right_inv x := by
    ext1
    ext i
    rcases mem_binarySet_iff_forall.mp x.2 i with h | h <;> simp [h]

@[simp, grind =]
theorem boolEquivBinarySet_apply {ι : Type*} (b : ι → Bool) :
    boolEquivBinarySet ι b = ⟨boolToEuclidean b, boolToEuclidean_mem_binarySet b⟩ :=
  rfl

@[simp, grind =]
theorem boolEquivBinarySet_symm_apply {ι : Type*} (x : binarySet ι) (i : ι) :
    (boolEquivBinarySet ι).symm x i =
      @decide (x.1.ofLp i = 1) (Classical.propDecidable _) :=
  rfl

@[simp]
theorem range_boolToEuclidean (ι : Type*) :
    Set.range (boolToEuclidean (ι := ι)) = binarySet ι := by
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    exact boolToEuclidean_mem_binarySet b
  · intro hx
    refine ⟨(boolEquivBinarySet ι).symm ⟨x, hx⟩, ?_⟩
    exact congr_arg Subtype.val ((boolEquivBinarySet ι).apply_symm_apply ⟨x, hx⟩)

/-- For any index type `ι`, the binary hypercube `binarySet ι` is nonempty. -/
theorem nonempty_binarySet (ι : Type*) : (binarySet ι).Nonempty :=
  ⟨boolToEuclidean (fun _ ↦ false), boolToEuclidean_mem_binarySet _⟩

/-- For a finite index type `ι`, `binarySet ι` is a finite set. -/
theorem finite_binarySet {ι : Type*} [Finite ι] : (binarySet ι).Finite := by
  rw [← range_boolToEuclidean]
  exact Set.finite_range boolToEuclidean

/-- For a finite index type `ι`, `binarySet ι` is compact in `EuclideanSpace ℝ ι`. -/
theorem isCompact_binarySet {ι : Type*} [Finite ι] : IsCompact (binarySet ι) :=
  finite_binarySet.isCompact

/-- For a `Fintype` index type `ι`, `binarySet ι` has cardinality `2 ^ Fintype.card ι`. -/
theorem ncard_binarySet {ι : Type*} [Fintype ι] :
    (binarySet ι).ncard = 2 ^ Fintype.card ι := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_congr (boolEquivBinarySet ι).symm, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool]

end BinaryVectors

/-! ### Exact penalty equivalence and small-`γ` forbidden-region minimizers -/

section ExactPenalty

variable {α : Type*}

/-- Any minimizer of `penaltyLoss v w γ ν` on `S` that belongs to `S ∩ allowedRegion w` maximizes
the objective `v` over `S ∩ allowedRegion w` (provided `0 < ν`). -/
theorem isMaxOn_of_isMinOn_penaltyLoss_of_allowed {S : Set α} {v w : α → ℝ} {γ ν : ℝ} {x : α}
    (hν : 0 < ν) (hx : x ∈ S ∩ allowedRegion w) (hmin : IsMinOn (penaltyLoss v w γ ν) S x) :
    IsMaxOn v (S ∩ allowedRegion w) x := by
  intro y hy
  have hle : penaltyLoss v w γ ν x ≤ penaltyLoss v w γ ν y := hmin hy.1
  rw [penaltyLoss_of_allowed hν hx.2, penaltyLoss_of_allowed hν hy.2, neg_le_neg_iff] at hle
  exact hle

/-- Exact penalty theorem on finite domains: for any finite set `S` whose allowed subset
`S ∩ allowedRegion w` is nonempty and any `0 < ν`, there exists a threshold `γ₀ ≥ 0` such that for
every `γ > γ₀`, minimizing `penaltyLoss v w γ ν` over `S` is equivalent to constrained optimality
(maximizing `v` over `S ∩ allowedRegion w`). -/
theorem exists_threshold_isMinOn_penaltyLoss_iff_isMaxOn_allowed {S : Set α} {v w : α → ℝ}
    {ν : ℝ} (hS : S.Finite) (hall : (S ∩ allowedRegion w).Nonempty) (hν : 0 < ν) :
    ∃ γ₀ ≥ 0, ∀ γ > γ₀, ∀ x : α,
      (x ∈ S ∧ IsMinOn (penaltyLoss v w γ ν) S x) ↔
        (x ∈ S ∩ allowedRegion w ∧ IsMaxOn v (S ∩ allowedRegion w) x) := by
  obtain ⟨xStar, hxStar, hxStarMax⟩ :=
    Set.exists_max_image (S ∩ allowedRegion w) v (hS.inter_of_left (allowedRegion w)) hall
  let B : Set α := S ∩ forbiddenRegion w
  have hBfin : B.Finite := hS.inter_of_left (forbiddenRegion w)
  let thresh : α → ℝ := fun y ↦ max 0 (ν * (v y - v xStar) / (w y) ^ ν)
  have hexists : ∃ γ₀ ≥ 0, ∀ y ∈ B, thresh y ≤ γ₀ := by
    rcases B.eq_empty_or_nonempty with hBempty | hBne
    · exact ⟨0, le_rfl, fun y hy ↦ False.elim (by simp [B, hBempty] at hy)⟩
    · obtain ⟨y₀, hy₀, hy₀Max⟩ := Set.exists_max_image B thresh hBfin hBne
      exact ⟨thresh y₀, le_max_left 0 _, hy₀Max⟩
  obtain ⟨γ₀, hγ₀_nonneg, hγ₀_bound⟩ := hexists
  refine ⟨γ₀, hγ₀_nonneg, fun γ hγ x ↦ ?_⟩
  have hforb_gt : ∀ y ∈ B, -v xStar < penaltyLoss v w γ ν y := by
    intro y hy
    have hwy : 0 < w y := hy.2
    have hwpow : 0 < (w y) ^ ν := Real.rpow_pos_of_pos hwy ν
    have hlt_thresh : ν * (v y - v xStar) / (w y) ^ ν < γ :=
      (le_max_right 0 _).trans (hγ₀_bound y hy) |>.trans_lt hγ
    have hmul : ν * (v y - v xStar) < γ * (w y) ^ ν :=
      (div_lt_iff₀ hwpow).mp hlt_thresh
    have hdiv : v y - v xStar < (γ / ν) * (w y) ^ ν := by
      have h1 : (ν * (v y - v xStar)) / ν < (γ * (w y) ^ ν) / ν :=
        div_lt_div_of_pos_right hmul hν
      rwa [mul_div_cancel_left₀ _ hν.ne', mul_div_right_comm] at h1
    rw [penaltyLoss_of_forbidden hwy]
    linarith
  constructor
  · rintro ⟨hxS, hmin⟩
    have hx_all : x ∈ S ∩ allowedRegion w := by
      refine ⟨hxS, ?_⟩
      by_contra hnot
      have hxB : x ∈ B :=
        ⟨hxS, mem_forbiddenRegion_iff.mpr (lt_of_not_ge (mt mem_allowedRegion_iff.mpr hnot))⟩
      have hgt : -v xStar < penaltyLoss v w γ ν x := hforb_gt x hxB
      have hle : penaltyLoss v w γ ν x ≤ -v xStar := by
        simpa [penaltyLoss_of_allowed hν hxStar.2] using hmin hxStar.1
      exact lt_irrefl _ (hgt.trans_le hle)
    exact ⟨hx_all, isMaxOn_of_isMinOn_penaltyLoss_of_allowed hν hx_all hmin⟩
  · rintro ⟨hx_all, hmax⟩
    refine ⟨hx_all.1, isMinOn_iff.mpr fun y hyS ↦ ?_⟩
    have hv_eq : v x = v xStar := le_antisymm (hxStarMax x hx_all) (hmax hxStar)
    rw [penaltyLoss_of_allowed hν hx_all.2, hv_eq]
    rcases le_or_gt (w y) 0 with hwy | hwy
    · rw [penaltyLoss_of_allowed hν hwy, neg_le_neg_iff, ← hv_eq]
      exact hmax ⟨hyS, hwy⟩
    · exact (hforb_gt y ⟨hyS, hwy⟩).le

/-- Specialization of the exact penalty theorem to the binary hypercube `binarySet ι` for any
finite index type `ι`. -/
theorem exists_threshold_binarySet_penaltyLoss_iff {ι : Type*} [Finite ι]
    {v w : EuclideanSpace ℝ ι → ℝ} {ν : ℝ}
    (hall : (binarySet ι ∩ allowedRegion w).Nonempty) (hν : 0 < ν) :
    ∃ γ₀ ≥ 0, ∀ γ > γ₀, ∀ x : EuclideanSpace ℝ ι,
      (x ∈ binarySet ι ∧ IsMinOn (penaltyLoss v w γ ν) (binarySet ι) x) ↔
        (x ∈ binarySet ι ∩ allowedRegion w ∧ IsMaxOn v (binarySet ι ∩ allowedRegion w) x) :=
  exists_threshold_isMinOn_penaltyLoss_iff_isMaxOn_allowed finite_binarySet hall hν

/-- Small-penalty escape into the forbidden region: if `S ∩ allowedRegion w` is finite and
nonempty, `0 < ν`, and there exists a constraint-violating point `y ∈ S ∩ forbiddenRegion w`
strictly outperforming all allowed points of `S`, then there exists `γ₀ > 0` such that for every
`γ ∈ (0, γ₀)`, every global minimizer of `penaltyLoss v w γ ν` on `S` lies in
`forbiddenRegion w`. -/
theorem penaltyLoss_min_in_forbidden_of_small_gamma {S : Set α} {v w : α → ℝ} {ν : ℝ}
    (hall_fin : (S ∩ allowedRegion w).Finite) (hall_ne : (S ∩ allowedRegion w).Nonempty)
    (hν : 0 < ν) (hforb : ∃ y ∈ S ∩ forbiddenRegion w, ∀ z ∈ S ∩ allowedRegion w, v z < v y) :
    ∃ γ₀ > 0, ∀ γ ∈ Set.Ioo 0 γ₀, ∀ x ∈ S,
      IsMinOn (penaltyLoss v w γ ν) S x → x ∈ forbiddenRegion w := by
  obtain ⟨y, ⟨hyS, hy_forb⟩, hy_gt⟩ := hforb
  obtain ⟨zStar, hzStar, hzStarMax⟩ :=
    Set.exists_max_image (S ∩ allowedRegion w) v hall_fin hall_ne
  have hv_diff : 0 < v y - v zStar := sub_pos.mpr (hy_gt zStar hzStar)
  have hw_pos : 0 < w y := hy_forb
  have hwpow_pos : 0 < (w y) ^ ν := Real.rpow_pos_of_pos hw_pos ν
  let γ₀ : ℝ := ν * (v y - v zStar) / (w y) ^ ν
  have hγ₀_pos : 0 < γ₀ := div_pos (mul_pos hν hv_diff) hwpow_pos
  refine ⟨γ₀, hγ₀_pos, fun γ hγ x hxS hmin ↦ ?_⟩
  by_contra hx_not_forb
  have hx_all : w x ≤ 0 := le_of_not_gt hx_not_forb
  have hvx_le : v x ≤ v zStar := hzStarMax x ⟨hxS, hx_all⟩
  have hmul : γ * (w y) ^ ν < ν * (v y - v zStar) :=
    (lt_div_iff₀ hwpow_pos).mp hγ.2
  have hdiv : (γ / ν) * (w y) ^ ν < v y - v zStar := by
    have h1 : (γ * (w y) ^ ν) / ν < (ν * (v y - v zStar)) / ν :=
      div_lt_div_of_pos_right hmul hν
    rwa [mul_div_right_comm, mul_div_cancel_left₀ _ hν.ne'] at h1
  have hmin_y : penaltyLoss v w γ ν x ≤ penaltyLoss v w γ ν y := hmin hyS
  rw [penaltyLoss_of_allowed hν hx_all, penaltyLoss_of_forbidden hw_pos] at hmin_y
  linarith

end ExactPenalty

/-! ### Boundary smoothness (`1 < ν`), gradients, and the `ν = 1` cusp -/

section SmoothnessAndCusp

/-- For `1 < ν`, `posPartPenalty ν` is differentiable at every `u : ℝ` (including the boundary
`u = 0`) with derivative `(max 0 u) ^ (ν - 1)`. -/
theorem hasDerivAt_posPartPenalty {ν : ℝ} (hν : 1 < ν) (u : ℝ) :
    HasDerivAt (posPartPenalty ν) ((max 0 u) ^ (ν - 1)) u := by
  have hν₀ : 0 < ν := zero_lt_one.trans hν
  have hν1_ne : ν - 1 ≠ 0 := sub_ne_zero.mpr hν.ne'
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : posPartPenalty ν =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hu) fun y hy ↦
        posPartPenalty_of_nonpos hν₀ (le_of_lt hy)
    have hd : HasDerivAt (posPartPenalty ν) 0 u :=
      (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
    rwa [max_eq_left hu.le, Real.zero_rpow hν1_ne]
  · have h_left : HasDerivWithinAt (posPartPenalty ν) 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ)).congr
        (fun y hy ↦ posPartPenalty_of_nonpos hν₀ hy)
        (posPartPenalty_of_nonpos hν₀ le_rfl)
    have h_rpow : HasDerivAt (fun y : ℝ ↦ y ^ ν / ν) 0 0 := by
      convert (Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (p := ν) (Or.inr hν.le)).div_const ν
        using 1
      rw [Real.zero_rpow hν1_ne, mul_zero, zero_div]
    have h_right : HasDerivWithinAt (posPartPenalty ν) 0 (Set.Ici 0) 0 :=
      h_rpow.hasDerivWithinAt.congr
        (fun y (hy : 0 ≤ y) ↦ by rw [posPartPenalty_def, max_eq_right hy])
        (by rw [posPartPenalty_def, max_self])
    have h_univ : HasDerivWithinAt (posPartPenalty ν) 0 Set.univ 0 := by
      rw [← Set.Iic_union_Ici (a := (0 : ℝ))]
      exact h_left.union h_right
    rw [max_self, Real.zero_rpow hν1_ne]
    exact hasDerivWithinAt_univ.mp h_univ
  · have hev : posPartPenalty ν =ᶠ[𝓝 u] fun y ↦ y ^ ν / ν :=
      Filter.eventually_of_mem (Ioi_mem_nhds hu) fun y hy ↦ posPartPenalty_of_pos hy
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ ν / ν) (u ^ (ν - 1)) u := by
      convert (Real.hasDerivAt_rpow_const (x := u) (p := ν) (Or.inl hu.ne')).div_const ν using 1
      exact (mul_div_cancel_left₀ _ hν₀.ne').symm
    rw [max_eq_right hu.le]
    exact hd.congr_of_eventuallyEq hev

@[simp, grind =]
theorem deriv_posPartPenalty {ν : ℝ} (hν : 1 < ν) (u : ℝ) :
    deriv (posPartPenalty ν) u = (max 0 u) ^ (ν - 1) :=
  (hasDerivAt_posPartPenalty hν u).deriv

/-- For `1 < ν`, the derivative of `posPartPenalty ν` is continuous across the transition point
`u = 0` (no gradient jump). -/
theorem continuous_deriv_posPartPenalty {ν : ℝ} (hν : 1 < ν) :
    Continuous (deriv (posPartPenalty ν)) := by
  have hfun : deriv (posPartPenalty ν) = fun u ↦ (max 0 u) ^ (ν - 1) :=
    funext (deriv_posPartPenalty hν)
  rw [hfun]
  exact (continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hν.le)

/-- For `1 < ν`, `posPartPenalty ν` is continuously differentiable (`C^1`) on all of `ℝ`. -/
theorem contDiff_one_posPartPenalty {ν : ℝ} (hν : 1 < ν) :
    ContDiff ℝ 1 (posPartPenalty ν) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun u ↦ (hasDerivAt_posPartPenalty hν u).differentiableAt,
    continuous_deriv_posPartPenalty hν⟩

/-- Fréchet derivative of `penaltyLoss v w γ ν` on any real normed space when `1 < ν`: valid at
every point `x`, including boundary points `w x = 0`. -/
theorem hasFDerivAt_penaltyLoss {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v w : E → ℝ} {dv dw : StrongDual ℝ E} {γ ν : ℝ} {x : E}
    (hν : 1 < ν) (hv : HasFDerivAt v dv x) (hw : HasFDerivAt w dw x) :
    HasFDerivAt (penaltyLoss v w γ ν)
      (-dv + (γ * (max 0 (w x)) ^ (ν - 1)) • dw) x := by
  have heq : penaltyLoss v w γ ν = fun y ↦ -v y + γ * posPartPenalty ν (w y) :=
    funext (penaltyLoss_eq_neg_add_mul_posPartPenalty v w γ ν)
  rw [heq]
  have hcomp : HasFDerivAt (fun y ↦ posPartPenalty ν (w y))
      (((max 0 (w x)) ^ (ν - 1)) • dw) x :=
    (hasDerivAt_posPartPenalty hν (w x)).comp_hasFDerivAt x hw
  have hmul : HasFDerivAt (fun y ↦ γ * posPartPenalty ν (w y))
      ((γ * (max 0 (w x)) ^ (ν - 1)) • dw) x := by
    simpa [smul_smul] using hcomp.const_mul γ
  exact hv.neg.add hmul

/-- Gradient of `penaltyLoss v w γ ν` on any complete real inner product space when `1 < ν`:
valid everywhere, including on the boundary `w x = 0`. -/
theorem hasGradientAt_penaltyLoss {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {v w : E → ℝ} {gv gw : E} {γ ν : ℝ} {x : E}
    (hν : 1 < ν) (hv : HasGradientAt v gv x) (hw : HasGradientAt w gw x) :
    HasGradientAt (penaltyLoss v w γ ν)
      (-gv + (γ * (max 0 (w x)) ^ (ν - 1)) • gw) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hv hw ⊢
  simpa [map_add, map_neg, map_smul] using hasFDerivAt_penaltyLoss hν hv hw

/-- Fréchet derivative of `penaltyLoss v w γ ν` on the open forbidden region `0 < w x` for any
positive exponent `0 < ν` (including `ν = 1`). -/
theorem hasFDerivAt_penaltyLoss_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v w : E → ℝ} {dv dw : StrongDual ℝ E} {γ ν : ℝ} {x : E}
    (hν : 0 < ν) (hw_pos : 0 < w x) (hv : HasFDerivAt v dv x) (hw : HasFDerivAt w dw x) :
    HasFDerivAt (penaltyLoss v w γ ν)
      (-dv + (γ * (w x) ^ (ν - 1)) • dw) x := by
  have hev_pos : ∀ᶠ y in 𝓝 x, 0 < w y :=
    hw.continuousAt.eventually (Ioi_mem_nhds hw_pos)
  have hev_eq : penaltyLoss v w γ ν =ᶠ[𝓝 x] fun y ↦ -v y + (γ / ν) * (w y) ^ ν :=
    hev_pos.mono fun y hy ↦ penaltyLoss_of_forbidden hy
  have hrpow : HasFDerivAt (fun y ↦ (w y) ^ ν) ((ν * (w x) ^ (ν - 1)) • dw) x :=
    hw.rpow_const (Or.inl hw_pos.ne')
  have hpen : HasFDerivAt (fun y ↦ (γ / ν) * (w y) ^ ν)
      ((γ * (w x) ^ (ν - 1)) • dw) x := by
    convert hrpow.const_mul (γ / ν) using 1
    rw [smul_smul, div_mul_eq_mul_div, mul_left_comm γ ν, mul_div_cancel_left₀ _ hν.ne']
  exact (hv.neg.add hpen).congr_of_eventuallyEq hev_eq

/-- Gradient of `penaltyLoss v w γ ν` on the open forbidden region `0 < w x` for any `0 < ν`
(including `ν = 1`): `∇ L(x) = -∇ v(x) + γ w(x)^(ν - 1) ∇ w(x)`. -/
theorem hasGradientAt_penaltyLoss_of_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {v w : E → ℝ} {gv gw : E} {γ ν : ℝ} {x : E}
    (hν : 0 < ν) (hw_pos : 0 < w x)
    (hv : HasGradientAt v gv x) (hw : HasGradientAt w gw x) :
    HasGradientAt (penaltyLoss v w γ ν)
      (-gv + (γ * (w x) ^ (ν - 1)) • gw) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hv hw ⊢
  simpa [map_add, map_neg, map_smul] using hasFDerivAt_penaltyLoss_of_pos hν hw_pos hv hw

/-- At `ν = 1`, the penalty `u ↦ (γ / 1) * (max 0 u) ^ 1` has left derivative `0` on `(-∞, 0]`
at `u = 0`. -/
theorem hasDerivWithinAt_penalty_one_Iic (γ : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ (γ / (1 : ℝ)) * (max 0 u) ^ (1 : ℝ)) 0 (Set.Iic 0) 0 := by
  refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ)).congr ?_ ?_
  · intro u (hu : u ≤ 0)
    rw [max_eq_left hu, Real.zero_rpow one_ne_zero, mul_zero]
  · rw [max_self, Real.zero_rpow one_ne_zero, mul_zero]

/-- At `ν = 1`, the penalty `u ↦ (γ / 1) * (max 0 u) ^ 1` has right derivative `γ` on `[0, ∞)`
at `u = 0`. -/
theorem hasDerivWithinAt_penalty_one_Ici (γ : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ (γ / (1 : ℝ)) * (max 0 u) ^ (1 : ℝ)) γ (Set.Ici 0) 0 := by
  have hlin : HasDerivAt (fun u : ℝ ↦ γ * u) γ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul γ
  refine hlin.hasDerivWithinAt.congr ?_ ?_
  · intro u (hu : 0 ≤ u)
    rw [div_one, max_eq_right hu, Real.rpow_one]
  · simp

/-- Cusp and gradient jump at `ν = 1`: for any `0 < γ`, `u ↦ (γ / 1) * (max 0 u) ^ 1` is not
differentiable at `u = 0` because its left derivative (`0`) and right derivative (`γ`) disagree. -/
theorem not_differentiableAt_penalty_one_zero {γ : ℝ} (hγ : 0 < γ) :
    ¬ DifferentiableAt ℝ (fun u : ℝ ↦ (γ / (1 : ℝ)) * (max 0 u) ^ (1 : ℝ)) 0 := by
  intro hd
  have h0 : deriv (fun u : ℝ ↦ (γ / (1 : ℝ)) * (max 0 u) ^ (1 : ℝ)) 0 = 0 :=
    (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv (Set.Iic 0)
      hd.hasDerivAt.hasDerivWithinAt (hasDerivWithinAt_penalty_one_Iic γ)
  have hγ_eq : deriv (fun u : ℝ ↦ (γ / (1 : ℝ)) * (max 0 u) ^ (1 : ℝ)) 0 = γ :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Set.Ici 0)
      hd.hasDerivAt.hasDerivWithinAt (hasDerivWithinAt_penalty_one_Ici γ)
  exact hγ.ne (h0.symm.trans hγ_eq)

/-- Sharpness of `1 < ν` for `posPartPenalty`: at `ν = 1`, `posPartPenalty 1` is not differentiable
at `0`. -/
theorem not_differentiableAt_posPartPenalty_one_zero :
    ¬ DifferentiableAt ℝ (posPartPenalty 1) 0 := by
  have heq : posPartPenalty 1 = fun u : ℝ ↦ ((1 : ℝ) / (1 : ℝ)) * (max 0 u) ^ (1 : ℝ) := by
    funext u
    rw [posPartPenalty_def]
    ring
  rw [heq]
  exact not_differentiableAt_penalty_one_zero one_pos

end SmoothnessAndCusp

/-! ### Concrete 2-item binary knapsack witness in `EuclideanSpace ℝ (Fin 2)` -/

section KnapsackWitness

/-- Concrete 2-item knapsack objective `v(x) = 3 x₀ + 4 x₁` on `EuclideanSpace ℝ (Fin 2)`. -/
def knapsackValFin2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  3 * x.ofLp 0 + 4 * x.ofLp 1

theorem knapsackValFin2_def (x : EuclideanSpace ℝ (Fin 2)) :
    knapsackValFin2 x = 3 * x.ofLp 0 + 4 * x.ofLp 1 :=
  rfl

/-- Concrete 2-item knapsack capacity constraint `w(x) = 2 x₀ + 2 x₁ - 3 ≤ 0` on
`EuclideanSpace ℝ (Fin 2)`. -/
def knapsackConstrFin2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * x.ofLp 0 + 2 * x.ofLp 1 - 3

theorem knapsackConstrFin2_def (x : EuclideanSpace ℝ (Fin 2)) :
    knapsackConstrFin2 x = 2 * x.ofLp 0 + 2 * x.ofLp 1 - 3 :=
  rfl

/-- Binary knapsack witness (`γ = 1`, `ν = 2`) with strictly positive objective values
`knapsackValFin2` on `binarySet (Fin 2)`: at the overpacked vector `x11 = (1, 1)` where
`0 < knapsackConstrFin2 x11`, the penalty term evaluates to `1 / 2 ≠ 0`, whereas at the
allowed vector `x01 = (0, 1)` where `knapsackConstrFin2 x01 < 0`, the penalty term vanishes. -/
theorem knapsackFin2_erratum_penalty_sign :
    let x11 := boolToEuclidean ![true, true]
    let x01 := boolToEuclidean ![false, true]
    x11 ∈ binarySet (Fin 2) ∧
      x01 ∈ binarySet (Fin 2) ∧
      0 < knapsackValFin2 x11 ∧
      0 < knapsackValFin2 x01 ∧
      0 < knapsackConstrFin2 x11 ∧
      knapsackConstrFin2 x01 < 0 ∧
      ((1 : ℝ) / 2) * (max 0 (knapsackConstrFin2 x11)) ^ (2 : ℝ) = 1 / 2 ∧
      ((1 : ℝ) / 2) * (max 0 (knapsackConstrFin2 x11)) ^ (2 : ℝ) ≠ 0 ∧
      ((1 : ℝ) / 2) * (max 0 (knapsackConstrFin2 x01)) ^ (2 : ℝ) = 0 := by
  dsimp only
  refine ⟨boolToEuclidean_mem_binarySet _, boolToEuclidean_mem_binarySet _, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
    simp only [knapsackValFin2_def, knapsackConstrFin2_def, boolToEuclidean_ofLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    norm_num

/-- Small-`γ` witness on `binarySet (Fin 2)`: for quadratic penalty `ν = 2` and `γ = 2 > 0`, the
overpacked vector `(1, 1)` minimizes `penaltyLoss knapsackValFin2 knapsackConstrFin2 2 2` over
`binarySet (Fin 2)` and lies strictly in `forbiddenRegion knapsackConstrFin2`. -/
theorem knapsackFin2_small_gamma_forbidden_min :
    let x11 := boolToEuclidean ![true, true]
    x11 ∈ binarySet (Fin 2) ∧
      x11 ∈ forbiddenRegion knapsackConstrFin2 ∧
      IsMinOn (penaltyLoss knapsackValFin2 knapsackConstrFin2 2 2) (binarySet (Fin 2)) x11 := by
  dsimp only
  refine ⟨boolToEuclidean_mem_binarySet _, ?_, ?_⟩
  · simp [knapsackConstrFin2_def]
    norm_num
  · intro y hy
    have hy' := mem_binarySet_iff_forall.mp hy
    rcases hy' 0 with h0 | h0 <;> rcases hy' 1 with h1 | h1 <;>
      simp [penaltyLoss_def, knapsackValFin2_def, knapsackConstrFin2_def, h0, h1] <;>
      norm_num

/-- Large-`γ` witness on `binarySet (Fin 2)`: for quadratic penalty `ν = 2` and `γ = 8`, the
allowed binary vector `(0, 1)` minimizes `penaltyLoss knapsackValFin2 knapsackConstrFin2 8 2`
over `binarySet (Fin 2)` and maximizes `knapsackValFin2` over
`binarySet (Fin 2) ∩ allowedRegion knapsackConstrFin2`. -/
theorem knapsackFin2_large_gamma_allowed_min :
    let x01 := boolToEuclidean ![false, true]
    x01 ∈ binarySet (Fin 2) ∩ allowedRegion knapsackConstrFin2 ∧
      IsMinOn (penaltyLoss knapsackValFin2 knapsackConstrFin2 8 2) (binarySet (Fin 2)) x01 ∧
      IsMaxOn knapsackValFin2 (binarySet (Fin 2) ∩ allowedRegion knapsackConstrFin2) x01 := by
  dsimp only
  have hx01_mem : boolToEuclidean ![false, true] ∈
      binarySet (Fin 2) ∩ allowedRegion knapsackConstrFin2 := by
    refine ⟨boolToEuclidean_mem_binarySet _, ?_⟩
    simp [knapsackConstrFin2_def]
    norm_num
  have hx01_min : IsMinOn (penaltyLoss knapsackValFin2 knapsackConstrFin2 8 2)
      (binarySet (Fin 2)) (boolToEuclidean ![false, true]) := by
    intro y hy
    have hy' := mem_binarySet_iff_forall.mp hy
    rcases hy' 0 with h0 | h0 <;> rcases hy' 1 with h1 | h1 <;>
      simp [penaltyLoss_def, knapsackValFin2_def, knapsackConstrFin2_def, h0, h1] <;>
      norm_num
  exact ⟨hx01_mem, hx01_min,
    isMaxOn_of_isMinOn_penaltyLoss_of_allowed two_pos hx01_mem hx01_min⟩

end KnapsackWitness

end Papers.arxiv_2401_06834
