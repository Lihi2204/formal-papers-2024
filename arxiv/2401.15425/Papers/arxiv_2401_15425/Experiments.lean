module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muideen Adegoke, Lateef O. Jolaoso,
   Mardiyyah Oduwole, "A robust regularized extreme learning machine for regression problems
   based on self-adaptive accelerated extra-gradient algorithm", arXiv:2401.15425 (v1),
   https://arxiv.org/abs/2401.15425. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15425.ELM
public import Papers.arxiv_2401_15425.Algorithm
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt

/-!
# Numerical Experiments, Shrinkage Operators, and Regression Evaluation Metrics

Formalization of Section 4 of Adegoke, Jolaoso, and Oduwole (`arXiv:2401.15425v1`):

1. **Experiment 4.1 (`\label{ex1}`) linear-skew-diagonal variational inequality and Table 1
   parameter configurations (`\label{tab_para}`)**:
   - Matrix `exp1Matrix R S D = R * Rᵀ + S + D` and affine operator
     `exp1Operator R S D ξ x = WithLp.toLp 2 (exp1Matrix R S D *ᵥ x.ofLp) + ξ`, proving
     strong monotonicity `exp1Operator_isStronglyMonotone` with modulus `dMin` when `Sᵀ = -S`
     and `D` is diagonal with entries bounded below by `dMin`, monotonicity
     `exp1Operator_isMonotone` when `0 ≤ dMin`, and Lipschitz continuity
     `exp1Operator_lipschitz`.
   - Polyhedral feasible set `polyhedralSet A b = {x | ∀ i, (A *ᵥ x.ofLp) i ≤ b i}`, proving
     convexity `convex_polyhedralSet`, closedness `isClosed_polyhedralSet`, completeness
     `isComplete_polyhedralSet`, origin membership `zero_mem_polyhedralSet` when `0 ≤ b`, and
     unique variational inequality solution `0` when `ξ = 0` and `0 < dMin`.
   - Parameter schedule `exp1Zeta n = 1 / (10 * (n : ℝ) + 9)` (nonnegative and non-summable) and
     Table 1 configurations `diemExp1Input`, `iremExp1Input`, `remExp1Input`, `emExp1Input`, and
     `gameExp1Input`.
2. **Section 4.2 shrinkage and unit $\ell_1$-ball projection**:
   - Coordinatewise shrinkage operator `elmShrinkage θ s = EuclideanSpace.softThreshold θ s`,
     sign-magnitude formula `elmShrinkage_apply_eq_sign_mul_max`, proximal optimality
     `isMinOn_elmShrinkage`, and `1`-Lipschitz continuity `lipschitzWith_elmShrinkage`.
   - Unit $\ell_1$-ball projection `elmProjL1Ball x = Optimization.projL1Ball 1 x` and
     agreement with `GameTheory.hilbertProjection (elmConstraintSet m)`
     (`elmProjL1Ball_eq_hilbertProjection`).
3. **Table 3 (`\label{table_metrics}`) regression evaluation metrics**:
   - Definitions `elmRmse`, `elmMae`, `elmSseOverSst`, and `elmSsrOverSst`, squared-error
     identity `elmRmse_sq_eq_residualSumSquares`, Cauchy–Schwarz bound `elmMae_le_elmRmse`,
     sum-of-squares formulas `elmSseOverSst_eq_div` and `elmSsrOverSst_eq_div`, and ANOVA
     decomposition `elmSseOverSst_add_elmSsrOverSst_eq_one`.

## Main declarations

- **Experiment 4.1 operator, polyhedral domain & Table 1 parameters**:
  `Papers.«arxiv-2401.15425».exp1Matrix`, `Papers.«arxiv-2401.15425».exp1Matrix_def`,
  `Papers.«arxiv-2401.15425».exp1Matrix_apply`, `Papers.«arxiv-2401.15425».exp1Operator`,
  `Papers.«arxiv-2401.15425».exp1Operator_def`, `Papers.«arxiv-2401.15425».exp1Operator_apply`,
  `Papers.«arxiv-2401.15425».inner_exp1Matrix_mulVec_ge`,
  `Papers.«arxiv-2401.15425».exp1Operator_isStronglyMonotone`,
  `Papers.«arxiv-2401.15425».exp1Operator_isMonotone`,
  `Papers.«arxiv-2401.15425».exp1Operator_lipschitz`,
  `Papers.«arxiv-2401.15425».polyhedralSet`, `Papers.«arxiv-2401.15425».polyhedralSet_def`,
  `Papers.«arxiv-2401.15425».mem_polyhedralSet_iff`,
  `Papers.«arxiv-2401.15425».convex_polyhedralSet`,
  `Papers.«arxiv-2401.15425».isClosed_polyhedralSet`,
  `Papers.«arxiv-2401.15425».isComplete_polyhedralSet`,
  `Papers.«arxiv-2401.15425».zero_mem_polyhedralSet`,
  `Papers.«arxiv-2401.15425».zero_isVariationalInequalitySol_exp1Operator`,
  `Papers.«arxiv-2401.15425».eq_zero_of_isVariationalInequalitySol_exp1Operator`,
  `Papers.«arxiv-2401.15425».existsUnique_isVariationalInequalitySol_exp1Operator`,
  `Papers.«arxiv-2401.15425».exp1Zeta`, `Papers.«arxiv-2401.15425».exp1Zeta_def`,
  `Papers.«arxiv-2401.15425».exp1Zeta_apply`, `Papers.«arxiv-2401.15425».exp1Zeta_nonneg`,
  `Papers.«arxiv-2401.15425».not_summable_exp1Zeta`,
  `Papers.«arxiv-2401.15425».diemExp1Input`, `Papers.«arxiv-2401.15425».iremExp1Input`,
  `Papers.«arxiv-2401.15425».remExp1Input`, `Papers.«arxiv-2401.15425».emExp1Input`,
  `Papers.«arxiv-2401.15425».gameExp1Input`.
- **Section 4.2 shrinkage & $\ell_1$-ball projection**:
  `Papers.«arxiv-2401.15425».elmShrinkage`, `Papers.«arxiv-2401.15425».elmShrinkage_def`,
  `Papers.«arxiv-2401.15425».elmShrinkage_apply`,
  `Papers.«arxiv-2401.15425».elmShrinkage_apply_eq_sign_mul_max`,
  `Papers.«arxiv-2401.15425».isMinOn_elmShrinkage`,
  `Papers.«arxiv-2401.15425».lipschitzWith_elmShrinkage`,
  `Papers.«arxiv-2401.15425».elmProjL1Ball`, `Papers.«arxiv-2401.15425».elmProjL1Ball_def`,
  `Papers.«arxiv-2401.15425».elmProjL1Ball_eq_hilbertProjection`.
- **Table 3 regression evaluation metrics**:
  `Papers.«arxiv-2401.15425».elmRmse`, `Papers.«arxiv-2401.15425».elmRmse_def`,
  `Papers.«arxiv-2401.15425».elmRmse_sq_eq_residualSumSquares`,
  `Papers.«arxiv-2401.15425».elmMae`, `Papers.«arxiv-2401.15425».elmMae_def`,
  `Papers.«arxiv-2401.15425».elmMae_le_elmRmse`,
  `Papers.«arxiv-2401.15425».elmSseOverSst`, `Papers.«arxiv-2401.15425».elmSseOverSst_def`,
  `Papers.«arxiv-2401.15425».elmSseOverSst_eq_div`,
  `Papers.«arxiv-2401.15425».elmSsrOverSst`, `Papers.«arxiv-2401.15425».elmSsrOverSst_def`,
  `Papers.«arxiv-2401.15425».elmSsrOverSst_eq_div`,
  `Papers.«arxiv-2401.15425».elmSseOverSst_add_elmSsrOverSst_eq_one`.

## Source correspondence

Anchored to `New_article.tex` (`arXiv:2401.15425v1`):

- Section 4.1 (`\label{firstExp}`, Experiment 4.1 `\label{ex1}` & Table 1 `\label{tab_para}`,
  lines 545–604): `exp1Matrix`, `exp1Operator`, `inner_exp1Matrix_mulVec_ge`,
  `exp1Operator_isStronglyMonotone`, `exp1Operator_isMonotone`, `exp1Operator_lipschitz`,
  `polyhedralSet`, `zero_isVariationalInequalitySol_exp1Operator`,
  `existsUnique_isVariationalInequalitySol_exp1Operator`, `exp1Zeta`, `not_summable_exp1Zeta`,
  `diemExp1Input`, `iremExp1Input`, `remExp1Input`, `emExp1Input`, `gameExp1Input`.
- Section 4.2 (lines 612–616): `elmShrinkage`, `elmShrinkage_apply_eq_sign_mul_max`,
  `isMinOn_elmShrinkage`, `lipschitzWith_elmShrinkage`, `elmProjL1Ball`,
  `elmProjL1Ball_eq_hilbertProjection`.
- Section 4.2.2 & Table 3 (`\label{table_metrics}`, lines 667–690): `elmRmse`, `elmMae`,
  `elmSseOverSst`, `elmSsrOverSst`, `elmRmse_sq_eq_residualSumSquares`, `elmMae_le_elmRmse`,
  `elmSseOverSst_eq_div`, `elmSsrOverSst_eq_div`, `elmSseOverSst_add_elmSsrOverSst_eq_one`.
-/

public section

namespace Papers.arxiv_2401_15425

open scoped Matrix RealInnerProductSpace Topology

/-! ### Private Euclidean inner-product helpers -/

private lemma inner_toLp2_self_eq_sum {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (WithLp.toLp 2 (M *ᵥ v.ofLp)) v = ∑ i, (M *ᵥ v.ofLp) i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma sum_mulVec_self_eq_transpose {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) :
    ∑ i, (M *ᵥ u) i * u i = ∑ j, (Mᵀ *ᵥ u) j * u j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma inner_gram_mulVec_nonneg {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    0 ≤ inner ℝ (WithLp.toLp 2 ((R * Rᵀ) *ᵥ v.ofLp)) v := by
  rw [inner_toLp2_self_eq_sum, ← Matrix.mulVec_mulVec]
  have hsum : ∑ i, (R *ᵥ (Rᵀ *ᵥ v.ofLp)) i * v i = ∑ j, (Rᵀ *ᵥ v.ofLp) j ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

private lemma inner_skew_mulVec_eq_zero {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : Sᵀ = -S)
    (v : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (WithLp.toLp 2 (S *ᵥ v.ofLp)) v = 0 := by
  rw [inner_toLp2_self_eq_sum]
  have hneg : ∑ i, (S *ᵥ v.ofLp) i * v i = -(∑ i, (S *ᵥ v.ofLp) i * v i) := by
    conv_lhs => rw [sum_mulVec_self_eq_transpose, hS, Matrix.neg_mulVec]
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  linarith

private lemma inner_diag_mulVec_ge {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsDiag)
    {dMin : ℝ} (hdMin : ∀ i, dMin ≤ D i i) (v : EuclideanSpace ℝ (Fin N)) :
    dMin * ‖v‖ ^ 2 ≤ inner ℝ (WithLp.toLp 2 (D *ᵥ v.ofLp)) v := by
  rw [inner_toLp2_self_eq_sum, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : (D *ᵥ v.ofLp) i = D i i * v i := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      rw [hD (Ne.symm hji), zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hrow]
  have hsq : (D i i * v i) * v i = D i i * v i ^ 2 := by ring
  rw [hsq]
  exact mul_le_mul_of_nonneg_right (hdMin i) (sq_nonneg (v i))

/-! ### 1. Experiment 4.1: Linear-skew-diagonal VI, polyhedral domain, and Table 1 -/

section Experiment1

/-- Linear-skew-diagonal matrix `M̄ = R * Rᵀ + S + D` of Experiment 4.1 (`\label{ex1}`). -/
@[expose] def exp1Matrix {N : ℕ} (R S D : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  R * Rᵀ + S + D

/-- Definitional unfolding of `exp1Matrix`. -/
lemma exp1Matrix_def {N : ℕ} (R S D : Matrix (Fin N) (Fin N) ℝ) :
    exp1Matrix R S D = R * Rᵀ + S + D :=
  rfl

/-- Entrywise evaluation of `exp1Matrix`. -/
@[simp]
lemma exp1Matrix_apply {N : ℕ} (R S D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    exp1Matrix R S D i j = (R * Rᵀ) i j + S i j + D i j :=
  rfl

/-- Affine operator `F(x) = M̄ x + ξ` on `EuclideanSpace ℝ (Fin N)` for Experiment 4.1. -/
@[expose] noncomputable def exp1Operator {N : ℕ} (R S D : Matrix (Fin N) (Fin N) ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (exp1Matrix R S D *ᵥ x.ofLp) + ξ

/-- Definitional unfolding of `exp1Operator`. -/
lemma exp1Operator_def {N : ℕ} (R S D : Matrix (Fin N) (Fin N) ℝ)
    (ξ x : EuclideanSpace ℝ (Fin N)) :
    exp1Operator R S D ξ x = WithLp.toLp 2 (exp1Matrix R S D *ᵥ x.ofLp) + ξ :=
  rfl

/-- Coordinatewise evaluation of `exp1Operator`. -/
@[simp]
lemma exp1Operator_apply {N : ℕ} (R S D : Matrix (Fin N) (Fin N) ℝ)
    (ξ x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    exp1Operator R S D ξ x i = (exp1Matrix R S D *ᵥ x.ofLp) i + ξ i :=
  rfl

/-- Evaluation of `exp1Operator R S D 0` at `0`. -/
@[simp]
lemma exp1Operator_zero_zero {N : ℕ} (R S D : Matrix (Fin N) (Fin N) ℝ) :
    exp1Operator R S D 0 0 = 0 := by
  ext i
  simp [exp1Operator_apply]

/-- Difference identity for `exp1Operator`. -/
theorem exp1Operator_sub_eq {N : ℕ} (R S D : Matrix (Fin N) (Fin N) ℝ)
    (ξ x y : EuclideanSpace ℝ (Fin N)) :
    exp1Operator R S D ξ x - exp1Operator R S D ξ y =
      WithLp.toLp 2 (exp1Matrix R S D *ᵥ (x - y).ofLp) := by
  ext i
  simp [exp1Operator_apply, Matrix.mulVec_sub]

/-- Quadratic lower bound `⟪M̄ v, v⟫ ≥ dMin * ‖v‖ ^ 2` when `S` is skew-symmetric and `D` is
diagonal with entries bounded below by `dMin`. -/
theorem inner_exp1Matrix_mulVec_ge {N : ℕ} {R S D : Matrix (Fin N) (Fin N) ℝ}
    (hS : Sᵀ = -S) (hD : D.IsDiag) {dMin : ℝ} (hdMin : ∀ i, dMin ≤ D i i)
    (v : EuclideanSpace ℝ (Fin N)) :
    dMin * ‖v‖ ^ 2 ≤ inner ℝ (WithLp.toLp 2 (exp1Matrix R S D *ᵥ v.ofLp)) v := by
  have hsplit : WithLp.toLp 2 (exp1Matrix R S D *ᵥ v.ofLp) =
      WithLp.toLp 2 ((R * Rᵀ) *ᵥ v.ofLp) + WithLp.toLp 2 (S *ᵥ v.ofLp) +
        WithLp.toLp 2 (D *ᵥ v.ofLp) := by
    ext i
    simp [exp1Matrix_def, Matrix.add_mulVec]
  rw [hsplit, inner_add_left, inner_add_left, inner_skew_mulVec_eq_zero hS v]
  linarith [inner_gram_mulVec_nonneg R v, inner_diag_mulVec_ge hD hdMin v]

/-- `exp1Operator R S D ξ` is `dMin`-strongly monotone on `Set.univ` when `Sᵀ = -S` and `D` is
diagonal with `dMin ≤ D i i` for every `i`. -/
theorem exp1Operator_isStronglyMonotone {N : ℕ} {R S D : Matrix (Fin N) (Fin N) ℝ}
    (hS : Sᵀ = -S) (hD : D.IsDiag) {dMin : ℝ} (hdMin : ∀ i, dMin ≤ D i i)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ dMin (exp1Operator R S D ξ) := by
  intro x _ y _
  rw [exp1Operator_sub_eq]
  exact inner_exp1Matrix_mulVec_ge hS hD hdMin (x - y)

/-- `exp1Operator R S D ξ` is monotone on `Set.univ` when `0 ≤ dMin`. -/
theorem exp1Operator_isMonotone {N : ℕ} {R S D : Matrix (Fin N) (Fin N) ℝ}
    (hS : Sᵀ = -S) (hD : D.IsDiag) {dMin : ℝ} (hdMin0 : 0 ≤ dMin)
    (hdMin : ∀ i, dMin ≤ D i i) (ξ : EuclideanSpace ℝ (Fin N)) :
    GameTheory.IsMonotoneOperatorOn Set.univ (exp1Operator R S D ξ) :=
  (exp1Operator_isStronglyMonotone hS hD hdMin ξ).isMonotoneOperatorOn hdMin0

/-- Global Lipschitz bound for `exp1Operator R S D ξ` with Lipschitz constant
`‖(Matrix.toEuclideanLin (exp1Matrix R S D)).toContinuousLinearMap‖`. -/
theorem exp1Operator_lipschitz {N : ℕ} (R S D : Matrix (Fin N) (Fin N) ℝ)
    (ξ x y : EuclideanSpace ℝ (Fin N)) :
    ‖exp1Operator R S D ξ x - exp1Operator R S D ξ y‖ ≤
      ‖(Matrix.toEuclideanLin (exp1Matrix R S D)).toContinuousLinearMap‖ * ‖x - y‖ := by
  have hlin : exp1Operator R S D ξ x - exp1Operator R S D ξ y =
      Matrix.toEuclideanLin (exp1Matrix R S D) (x - y) := by
    ext i
    simp [exp1Operator_sub_eq, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hlin]
  exact ((Matrix.toEuclideanLin (exp1Matrix R S D)).toContinuousLinearMap).le_opNorm (x - y)

/-- Polyhedral feasible set `K = {x ∈ ℝ^N : A x ≤ b}` of Experiment 4.1 (`\label{ex1}`). -/
@[expose] def polyhedralSet {L N : ℕ} (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ∀ i, (A *ᵥ x.ofLp) i ≤ b i}

/-- Definitional unfolding of `polyhedralSet`. -/
lemma polyhedralSet_def {L N : ℕ} (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → ℝ) :
    polyhedralSet A b = {x | ∀ i, (A *ᵥ x.ofLp) i ≤ b i} :=
  rfl

/-- Membership criterion for `polyhedralSet`. -/
@[simp]
lemma mem_polyhedralSet_iff {L N : ℕ} {A : Matrix (Fin L) (Fin N) ℝ} {b : Fin L → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ polyhedralSet A b ↔ ∀ i, (A *ᵥ x.ofLp) i ≤ b i :=
  Iff.rfl

/-- `polyhedralSet A b` is convex over `ℝ`. -/
theorem convex_polyhedralSet {L N : ℕ} (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → ℝ) :
    Convex ℝ (polyhedralSet A b) := by
  intro x hx y hy u v hu hv huv i
  have hcomb : (A *ᵥ (u • x + v • y).ofLp) i = u * (A *ᵥ x.ofLp) i + v * (A *ᵥ y.ofLp) i := by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hcomb]
  calc u * (A *ᵥ x.ofLp) i + v * (A *ᵥ y.ofLp) i
      ≤ u * b i + v * b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) hu) (mul_le_mul_of_nonneg_left (hy i) hv)
    _ = (u + v) * b i := by ring
    _ = b i := by rw [huv, one_mul]

/-- `polyhedralSet A b` is closed in `EuclideanSpace ℝ (Fin N)`. -/
theorem isClosed_polyhedralSet {L N : ℕ} (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → ℝ) :
    IsClosed (polyhedralSet A b) := by
  have heq : polyhedralSet A b =
      ⋂ i : Fin L, {x : EuclideanSpace ℝ (Fin N) | (A *ᵥ x.ofLp) i ≤ b i} := by
    ext x
    simp [mem_polyhedralSet_iff]
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ (A *ᵥ x.ofLp) i) := by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j)
  exact isClosed_le hcont continuous_const

/-- `polyhedralSet A b` is complete in `EuclideanSpace ℝ (Fin N)`. -/
theorem isComplete_polyhedralSet {L N : ℕ} (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → ℝ) :
    IsComplete (polyhedralSet A b) :=
  (isClosed_polyhedralSet A b).isComplete

/-- When `∀ i, 0 ≤ b i`, the origin `0` belongs to `polyhedralSet A b`. -/
theorem zero_mem_polyhedralSet {L N : ℕ} (A : Matrix (Fin L) (Fin N) ℝ) {b : Fin L → ℝ}
    (hb : ∀ i, 0 ≤ b i) :
    (0 : EuclideanSpace ℝ (Fin N)) ∈ polyhedralSet A b := by
  intro i
  simpa using hb i

/-- When `ξ = 0` and `∀ i, 0 ≤ b i`, `0` solves `VI(polyhedralSet A b, exp1Operator R S D 0)`. -/
theorem zero_isVariationalInequalitySol_exp1Operator {L N : ℕ}
    (A : Matrix (Fin L) (Fin N) ℝ) {b : Fin L → ℝ} (hb : ∀ i, 0 ≤ b i)
    (R S D : Matrix (Fin N) (Fin N) ℝ) :
    GameTheory.IsVariationalInequalitySol (polyhedralSet A b) (exp1Operator R S D 0) 0 := by
  refine ⟨zero_mem_polyhedralSet A hb, fun y _ ↦ ?_⟩
  rw [exp1Operator_zero_zero, inner_zero_left]

/-- When `0 < dMin`, any solution of `VI(polyhedralSet A b, exp1Operator R S D 0)` equals `0`. -/
theorem eq_zero_of_isVariationalInequalitySol_exp1Operator {L N : ℕ}
    {A : Matrix (Fin L) (Fin N) ℝ} {b : Fin L → ℝ} (hb : ∀ i, 0 ≤ b i)
    {R S D : Matrix (Fin N) (Fin N) ℝ} (hS : Sᵀ = -S) (hD : D.IsDiag)
    {dMin : ℝ} (hdMin_pos : 0 < dMin) (hdMin : ∀ i, dMin ≤ D i i)
    {x : EuclideanSpace ℝ (Fin N)}
    (hx : GameTheory.IsVariationalInequalitySol (polyhedralSet A b) (exp1Operator R S D 0) x) :
    x = 0 := by
  have hstrict :
      GameTheory.IsStrictlyMonotoneOperatorOn (polyhedralSet A b) (exp1Operator R S D 0) :=
    fun u _ v _ huv ↦
      (exp1Operator_isStronglyMonotone hS hD hdMin 0).isStrictlyMonotoneOperatorOn
        hdMin_pos u trivial v trivial huv
  exact GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn hstrict hx
    (zero_isVariationalInequalitySol_exp1Operator A hb R S D)

/-- Unique existence of the variational inequality solution `x† = 0` in Experiment 4.1 when
`ξ = 0`, `∀ i, 0 ≤ b i`, `Sᵀ = -S`, and `D` is diagonal with `0 < dMin ≤ D i i`. -/
theorem existsUnique_isVariationalInequalitySol_exp1Operator {L N : ℕ}
    (A : Matrix (Fin L) (Fin N) ℝ) {b : Fin L → ℝ} (hb : ∀ i, 0 ≤ b i)
    {R S D : Matrix (Fin N) (Fin N) ℝ} (hS : Sᵀ = -S) (hD : D.IsDiag)
    {dMin : ℝ} (hdMin_pos : 0 < dMin) (hdMin : ∀ i, dMin ≤ D i i) :
    ∃! x : EuclideanSpace ℝ (Fin N),
      GameTheory.IsVariationalInequalitySol (polyhedralSet A b) (exp1Operator R S D 0) x :=
  ⟨0, zero_isVariationalInequalitySol_exp1Operator A hb R S D,
    fun _ hx ↦ eq_zero_of_isVariationalInequalitySol_exp1Operator hb hS hD hdMin_pos hdMin hx⟩

/-- Additive step-size perturbation `ζₙ = 1 / (10 n + 9)` used in Experiment 4.1. -/
@[expose] noncomputable def exp1Zeta (n : ℕ) : ℝ :=
  1 / (10 * (n : ℝ) + 9)

/-- Definitional unfolding of `exp1Zeta`. -/
lemma exp1Zeta_def : exp1Zeta = fun n : ℕ ↦ 1 / (10 * (n : ℝ) + 9) :=
  rfl

/-- Pointwise formula for `exp1Zeta`. -/
@[simp]
lemma exp1Zeta_apply (n : ℕ) : exp1Zeta n = 1 / (10 * (n : ℝ) + 9) :=
  rfl

/-- Nonnegativity of `exp1Zeta n`. -/
lemma exp1Zeta_nonneg (n : ℕ) : 0 ≤ exp1Zeta n := by
  rw [exp1Zeta_apply]
  positivity

/-- The harmonic-type schedule `exp1Zeta n = 1 / (10 n + 9)` is not summable. -/
theorem not_summable_exp1Zeta : ¬ Summable exp1Zeta := by
  intro hsum
  have hcomp : ∀ n : ℕ, (1 / 10 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) ≤ exp1Zeta n := by
    intro n
    rw [exp1Zeta_apply, one_div_mul_one_div, one_div_le_one_div (by positivity) (by positivity)]
    push_cast
    linarith
  have hshift_scaled : Summable (fun n : ℕ ↦ (1 / 10 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hcomp hsum
  have hshift : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) := by
    have hmul := hshift_scaled.mul_left 10
    simpa [mul_assoc] using hmul
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hshift)

/-- Table 1 (`\label{tab_para}`) parameter configuration for DIEM (`ρ = 1, αₙ = 0.5, βₙ = 0.2`). -/
@[expose] noncomputable def diemExp1Input {N : ℕ} (s₀ sNegOne : EuclideanSpace ℝ (Fin N)) :
    GameInput (EuclideanSpace ℝ (Fin N)) where
  s₀ := s₀
  sNegOne := sNegOne
  α := fun _ ↦ 0.5
  β := fun _ ↦ 0.2
  ρ := 1
  μ := 0.4
  lam₀ := 0.01
  ζ := exp1Zeta

/-- Table 1 (`\label{tab_para}`) parameter configuration for IREM (`ρ = 0.6, αₙ = 0, βₙ = 0.2`). -/
@[expose] noncomputable def iremExp1Input {N : ℕ} (s₀ sNegOne : EuclideanSpace ℝ (Fin N)) :
    GameInput (EuclideanSpace ℝ (Fin N)) where
  s₀ := s₀
  sNegOne := sNegOne
  α := fun _ ↦ 0
  β := fun _ ↦ 0.2
  ρ := 0.6
  μ := 0.4
  lam₀ := 0.01
  ζ := exp1Zeta

/-- Table 1 (`\label{tab_para}`) parameter configuration for REM (`ρ = 0.6, αₙ = 0, βₙ = 0`). -/
@[expose] noncomputable def remExp1Input {N : ℕ} (s₀ sNegOne : EuclideanSpace ℝ (Fin N)) :
    GameInput (EuclideanSpace ℝ (Fin N)) where
  s₀ := s₀
  sNegOne := sNegOne
  α := fun _ ↦ 0
  β := fun _ ↦ 0
  ρ := 0.6
  μ := 0.4
  lam₀ := 0.01
  ζ := exp1Zeta

/-- Table 1 (`\label{tab_para}`) parameter configuration for EM (`ρ = 1, αₙ = 0, βₙ = 0`). -/
@[expose] noncomputable def emExp1Input {N : ℕ} (s₀ sNegOne : EuclideanSpace ℝ (Fin N)) :
    GameInput (EuclideanSpace ℝ (Fin N)) where
  s₀ := s₀
  sNegOne := sNegOne
  α := fun _ ↦ 0
  β := fun _ ↦ 0
  ρ := 1
  μ := 0.4
  lam₀ := 0.01
  ζ := exp1Zeta

/-- Table 1 (`\label{tab_para}`) parameter configuration for GAME
(`ρ = 0.6, αₙ = 0.5, βₙ = 0.2`). -/
@[expose] noncomputable def gameExp1Input {N : ℕ} (s₀ sNegOne : EuclideanSpace ℝ (Fin N)) :
    GameInput (EuclideanSpace ℝ (Fin N)) where
  s₀ := s₀
  sNegOne := sNegOne
  α := fun _ ↦ 0.5
  β := fun _ ↦ 0.2
  ρ := 0.6
  μ := 0.4
  lam₀ := 0.01
  ζ := exp1Zeta

/-- Table 1 parameter values for `diemExp1Input`. -/
@[simp]
lemma diemExp1Input_params {N : ℕ} (s₀ sNegOne : EuclideanSpace ℝ (Fin N)) :
    (diemExp1Input s₀ sNegOne).ρ = 1 ∧
      (∀ n, (diemExp1Input s₀ sNegOne).α n = 0.5) ∧
      (∀ n, (diemExp1Input s₀ sNegOne).β n = 0.2) ∧
      (diemExp1Input s₀ sNegOne).μ = 0.4 ∧
      (diemExp1Input s₀ sNegOne).lam₀ = 0.01 ∧
      (diemExp1Input s₀ sNegOne).ζ = exp1Zeta :=
  ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl, rfl⟩

/-- Table 1 parameter values for `iremExp1Input`. -/
@[simp]
lemma iremExp1Input_params {N : ℕ} (s₀ sNegOne : EuclideanSpace ℝ (Fin N)) :
    (iremExp1Input s₀ sNegOne).ρ = 0.6 ∧
      (∀ n, (iremExp1Input s₀ sNegOne).α n = 0) ∧
      (∀ n, (iremExp1Input s₀ sNegOne).β n = 0.2) ∧
      (iremExp1Input s₀ sNegOne).μ = 0.4 ∧
      (iremExp1Input s₀ sNegOne).lam₀ = 0.01 ∧
      (iremExp1Input s₀ sNegOne).ζ = exp1Zeta :=
  ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl, rfl⟩

/-- Table 1 parameter values for `remExp1Input`. -/
@[simp]
lemma remExp1Input_params {N : ℕ} (s₀ sNegOne : EuclideanSpace ℝ (Fin N)) :
    (remExp1Input s₀ sNegOne).ρ = 0.6 ∧
      (∀ n, (remExp1Input s₀ sNegOne).α n = 0) ∧
      (∀ n, (remExp1Input s₀ sNegOne).β n = 0) ∧
      (remExp1Input s₀ sNegOne).μ = 0.4 ∧
      (remExp1Input s₀ sNegOne).lam₀ = 0.01 ∧
      (remExp1Input s₀ sNegOne).ζ = exp1Zeta :=
  ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl, rfl⟩

/-- Table 1 parameter values for `emExp1Input`. -/
@[simp]
lemma emExp1Input_params {N : ℕ} (s₀ sNegOne : EuclideanSpace ℝ (Fin N)) :
    (emExp1Input s₀ sNegOne).ρ = 1 ∧
      (∀ n, (emExp1Input s₀ sNegOne).α n = 0) ∧
      (∀ n, (emExp1Input s₀ sNegOne).β n = 0) ∧
      (emExp1Input s₀ sNegOne).μ = 0.4 ∧
      (emExp1Input s₀ sNegOne).lam₀ = 0.01 ∧
      (emExp1Input s₀ sNegOne).ζ = exp1Zeta :=
  ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl, rfl⟩

/-- Table 1 parameter values for `gameExp1Input`. -/
@[simp]
lemma gameExp1Input_params {N : ℕ} (s₀ sNegOne : EuclideanSpace ℝ (Fin N)) :
    (gameExp1Input s₀ sNegOne).ρ = 0.6 ∧
      (∀ n, (gameExp1Input s₀ sNegOne).α n = 0.5) ∧
      (∀ n, (gameExp1Input s₀ sNegOne).β n = 0.2) ∧
      (gameExp1Input s₀ sNegOne).μ = 0.4 ∧
      (gameExp1Input s₀ sNegOne).lam₀ = 0.01 ∧
      (gameExp1Input s₀ sNegOne).ζ = exp1Zeta :=
  ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl, rfl⟩

end Experiment1

/-! ### 2. Section 4.2: Shrinkage operator and unit $\ell_1$-ball projection -/

section ShrinkageAndProjection

/-- Componentwise soft-thresholding shrinkage operator `shrink(s, θ)` of Section 4.2. -/
@[expose] noncomputable def elmShrinkage {m : ℕ} (θ : ℝ) (s : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  EuclideanSpace.softThreshold θ s

/-- Definitional unfolding of `elmShrinkage`. -/
lemma elmShrinkage_def {m : ℕ} (θ : ℝ) (s : EuclideanSpace ℝ (Fin m)) :
    elmShrinkage θ s = EuclideanSpace.softThreshold θ s :=
  rfl

/-- Coordinatewise evaluation of `elmShrinkage`. -/
@[simp]
lemma elmShrinkage_apply {m : ℕ} (θ : ℝ) (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    elmShrinkage θ s i = Real.softThreshold θ (s i) :=
  rfl

/-- Sign-magnitude formula `shrink(s, θ)_i = sign(s_i) * max(|s_i| - θ, 0)` for `0 ≤ θ`
(Section 4.2, Eq. `(614)`). -/
theorem elmShrinkage_apply_eq_sign_mul_max {m : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    elmShrinkage θ s i = Real.sign (s i) * max (|s i| - θ) 0 := by
  rw [elmShrinkage_apply]
  rcases lt_trichotomy (s i) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
    rcases le_or_gt (s i) (-θ) with hle | hgt
    · rw [Real.softThreshold_of_le_neg hθ hle, max_eq_left (by linarith)]
      ring
    · have habs : |s i| ≤ θ := abs_le.mpr ⟨hgt.le, by linarith⟩
      rw [Real.softThreshold_of_abs_le habs, max_eq_right (by linarith), mul_zero]
  · rw [hzero, Real.sign_zero, zero_mul, Real.softThreshold_zero_right_of_nonneg hθ]
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]
    rcases le_or_gt θ (s i) with hle | hgt
    · rw [Real.softThreshold_of_ge hθ hle, max_eq_left (by linarith)]
    · have habs : |s i| ≤ θ := abs_le.mpr ⟨by linarith, hgt.le⟩
      rw [Real.softThreshold_of_abs_le habs, max_eq_right (by linarith)]

/-- Global proximal optimality of `elmShrinkage θ s` for the $\ell_1$-penalized quadratic
objective `β ↦ (1 / 2) * ‖s - β‖ ^ 2 + θ * ∑ i, |β i|` when `0 ≤ θ`. -/
theorem isMinOn_elmShrinkage {m : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) (s : EuclideanSpace ℝ (Fin m)) :
    IsMinOn
      (fun β : EuclideanSpace ℝ (Fin m) ↦ (1 / 2) * ‖s - β‖ ^ 2 + θ * ∑ i : Fin m, |β i|)
      Set.univ (elmShrinkage θ s) :=
  EuclideanSpace.isMinOn_proximal_softThreshold hθ s

/-- Non-expansiveness (`1`-Lipschitz continuity) of `elmShrinkage θ` for `0 ≤ θ`. -/
theorem lipschitzWith_elmShrinkage (m : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    LipschitzWith 1 (elmShrinkage (m := m) θ) :=
  EuclideanSpace.lipschitzWith_softThreshold hθ

/-- Euclidean projection onto the unit $\ell_1$-ball `elmConstraintSet m`. -/
@[expose] noncomputable def elmProjL1Ball {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  Optimization.projL1Ball 1 x

/-- Definitional unfolding of `elmProjL1Ball`. -/
lemma elmProjL1Ball_def {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    elmProjL1Ball x = Optimization.projL1Ball 1 x :=
  rfl

/-- Agreement between `elmProjL1Ball x` and `GameTheory.hilbertProjection (elmConstraintSet m)`. -/
theorem elmProjL1Ball_eq_hilbertProjection {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    elmProjL1Ball x =
      GameTheory.hilbertProjection (elmConstraintSet m) (elmConstraintSet_nonempty m)
        (isComplete_elmConstraintSet m) (convex_elmConstraintSet m) x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i
    exact Fin.elim0 i
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    symm
    rw [elmProjL1Ball_def, Optimization.eq_projL1Ball_iff zero_le_one]
    have hchar := (eq_hilbertProjection_iff_ge (elmConstraintSet_nonempty m)
      (isComplete_elmConstraintSet m) (convex_elmConstraintSet m) (x := x)).mp rfl
    refine ⟨hchar.1, fun y hy ↦ ?_⟩
    have hge := hchar.2 y hy
    have hneg : y - GameTheory.hilbertProjection (elmConstraintSet m)
        (elmConstraintSet_nonempty m) (isComplete_elmConstraintSet m)
        (convex_elmConstraintSet m) x =
      -(GameTheory.hilbertProjection (elmConstraintSet m)
        (elmConstraintSet_nonempty m) (isComplete_elmConstraintSet m)
        (convex_elmConstraintSet m) x - y) := by abel
    rw [hneg, inner_neg_right, neg_nonpos]
    exact hge

end ShrinkageAndProjection

/-! ### 3. Table 3: Regression evaluation metrics -/

section EvaluationMetrics

/-- Root mean square error `RMSE = √((∑ i, (y i - yHat i) ^ 2) / n)` from Table 3
(`\label{table_metrics}`). -/
@[expose] noncomputable def elmRmse {n : ℕ} (y yHat : Fin n → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin n, (y i - yHat i) ^ 2) / (n : ℝ))

/-- Definitional unfolding of `elmRmse`. -/
lemma elmRmse_def {n : ℕ} (y yHat : Fin n → ℝ) :
    elmRmse y yHat = Real.sqrt ((∑ i : Fin n, (y i - yHat i) ^ 2) / (n : ℝ)) :=
  rfl

/-- Nonnegativity of `elmRmse`. -/
lemma elmRmse_nonneg {n : ℕ} (y yHat : Fin n → ℝ) : 0 ≤ elmRmse y yHat :=
  Real.sqrt_nonneg _

/-- Squared RMSE equals `Statistics.residualSumSquares yHat y / n` for `0 < n`. -/
theorem elmRmse_sq_eq_residualSumSquares {n : ℕ} (_hn : 0 < n) (y yHat : Fin n → ℝ) :
    elmRmse y yHat ^ 2 = Statistics.residualSumSquares yHat y / (n : ℝ) := by
  rw [elmRmse_def, Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg _)), Statistics.residualSumSquares_symm, Statistics.residualSumSquares_def]

/-- Mean absolute error `MAE = ∑ i, |y i - yHat i| / n` from Table 3 (`\label{table_metrics}`). -/
@[expose] noncomputable def elmMae {n : ℕ} (y yHat : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |y i - yHat i| / (n : ℝ)

/-- Definitional unfolding of `elmMae`. -/
lemma elmMae_def {n : ℕ} (y yHat : Fin n → ℝ) :
    elmMae y yHat = ∑ i : Fin n, |y i - yHat i| / (n : ℝ) :=
  rfl

/-- Ratio form `(∑ i, |y i - yHat i|) / n` of `elmMae`. -/
lemma elmMae_eq_sum_div {n : ℕ} (y yHat : Fin n → ℝ) :
    elmMae y yHat = (∑ i : Fin n, |y i - yHat i|) / (n : ℝ) := by
  rw [elmMae_def, Finset.sum_div]

/-- Nonnegativity of `elmMae`. -/
lemma elmMae_nonneg {n : ℕ} (y yHat : Fin n → ℝ) : 0 ≤ elmMae y yHat :=
  Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

/-- Cauchy–Schwarz inequality between `elmMae` and `elmRmse`: `elmMae y yHat ≤ elmRmse y yHat`. -/
theorem elmMae_le_elmRmse {n : ℕ} (y yHat : Fin n → ℝ) :
    elmMae y yHat ≤ elmRmse y yHat := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [elmMae_def, elmRmse_def]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
      (fun i ↦ |y i - yHat i|) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hcs
    rw [elmMae_eq_sum_div, elmRmse_def]
    calc (∑ i : Fin n, |y i - yHat i|) / (n : ℝ)
        ≤ (Real.sqrt (∑ i : Fin n, (y i - yHat i) ^ 2) * Real.sqrt (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hcs hn_pos.le
      _ = (Real.sqrt (∑ i : Fin n, (y i - yHat i) ^ 2) * Real.sqrt (n : ℝ)) /
            (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [Real.mul_self_sqrt hn_pos.le]
      _ = Real.sqrt (∑ i : Fin n, (y i - yHat i) ^ 2) / Real.sqrt (n : ℝ) :=
          mul_div_mul_right _ _ (Real.sqrt_ne_zero'.mpr hn_pos)
      _ = Real.sqrt ((∑ i : Fin n, (y i - yHat i) ^ 2) / (n : ℝ)) :=
          (Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _).symm

/-- Ratio of sum of squared errors to total sum of squares `SSE / SST` from Table 3
(`\label{table_metrics}`). -/
@[expose] noncomputable def elmSseOverSst {n : ℕ} (y yHat : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (yHat i - y i) ^ 2) / (∑ i : Fin n, (y i - Statistics.sampleMean y) ^ 2)

/-- Definitional unfolding of `elmSseOverSst`. -/
lemma elmSseOverSst_def {n : ℕ} (y yHat : Fin n → ℝ) :
    elmSseOverSst y yHat =
      (∑ i : Fin n, (yHat i - y i) ^ 2) / (∑ i : Fin n, (y i - Statistics.sampleMean y) ^ 2) :=
  rfl

/-- Representation of `elmSseOverSst` via `Statistics.residualSumSquares` and
`Statistics.totalSumSquares`. -/
theorem elmSseOverSst_eq_div {n : ℕ} (y yHat : Fin n → ℝ) :
    elmSseOverSst y yHat =
      Statistics.residualSumSquares yHat y / Statistics.totalSumSquares y :=
  rfl

/-- Relation `1 - elmSseOverSst y yHat = Statistics.varianceAccountedFor yHat y`. -/
theorem one_sub_elmSseOverSst_eq_varianceAccountedFor {n : ℕ} (y yHat : Fin n → ℝ) :
    1 - elmSseOverSst y yHat = Statistics.varianceAccountedFor yHat y :=
  rfl

/-- Ratio of regression sum of squares to total sum of squares `SSR / SST` from Table 3
(`\label{table_metrics}`). -/
@[expose] noncomputable def elmSsrOverSst {n : ℕ} (y yHat : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (yHat i - Statistics.sampleMean y) ^ 2) /
    (∑ i : Fin n, (y i - Statistics.sampleMean y) ^ 2)

/-- Definitional unfolding of `elmSsrOverSst`. -/
lemma elmSsrOverSst_def {n : ℕ} (y yHat : Fin n → ℝ) :
    elmSsrOverSst y yHat =
      (∑ i : Fin n, (yHat i - Statistics.sampleMean y) ^ 2) /
        (∑ i : Fin n, (y i - Statistics.sampleMean y) ^ 2) :=
  rfl

/-- Representation of `elmSsrOverSst` via `Statistics.residualSumSquares` and
`Statistics.totalSumSquares`. -/
theorem elmSsrOverSst_eq_div {n : ℕ} (y yHat : Fin n → ℝ) :
    elmSsrOverSst y yHat =
      Statistics.residualSumSquares yHat (fun _ ↦ Statistics.sampleMean y) /
        Statistics.totalSumSquares y :=
  rfl

/-- Regression ANOVA identity `SSE / SST + SSR / SST = 1` whenever `0 < totalSumSquares y` and
the residual vector `y - yHat` is orthogonal to `yHat - sampleMean y`. -/
theorem elmSseOverSst_add_elmSsrOverSst_eq_one {n : ℕ} {y yHat : Fin n → ℝ}
    (htss : 0 < Statistics.totalSumSquares y)
    (horth : ∑ i : Fin n, (y i - yHat i) * (yHat i - Statistics.sampleMean y) = 0) :
    elmSseOverSst y yHat + elmSsrOverSst y yHat = 1 := by
  have hdecomp :
      (∑ i : Fin n, (yHat i - y i) ^ 2) +
          (∑ i : Fin n, (yHat i - Statistics.sampleMean y) ^ 2) =
        Statistics.totalSumSquares y := by
    rw [Statistics.totalSumSquares_def, ← Finset.sum_add_distrib]
    have hpt :
        ∑ i : Fin n, ((yHat i - y i) ^ 2 + (yHat i - Statistics.sampleMean y) ^ 2) =
          (∑ i : Fin n, (y i - Statistics.sampleMean y) ^ 2) -
            2 * ∑ i : Fin n, (y i - yHat i) * (yHat i - Statistics.sampleMean y) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hpt, horth, mul_zero, sub_zero]
  rw [elmSseOverSst_def, elmSsrOverSst_def, ← add_div, ← Statistics.totalSumSquares_def, hdecomp,
    div_self htss.ne']

end EvaluationMetrics

end Papers.arxiv_2401_15425
