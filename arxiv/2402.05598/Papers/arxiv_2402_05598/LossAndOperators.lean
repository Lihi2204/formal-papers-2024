module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rudikov, Vladimir Fanaskov,
   Ekaterina Muravleva, Yuri M. Laevsky, Ivan Oseledets, "Neural operators meet conjugate
   gradients: The FCG-NO method for efficient PDE solving", arXiv:2402.05598,
   https://arxiv.org/abs/2402.05598. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.FcgConvergence
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Loss Functions and Krylov Subspace Residual Sampling

Formalizes the energy-based Notay and Euclidean $L_2$ loss functions (`eq:unrealistic_loss`,
`eq:relaxed_loss`, `eq:final_loss`, `eq:L2_loss`, `eq:notay_loss_with_error`,
`eq:l2_loss_with_error`), FCG contraction under the unit-sphere minimax and uniform Notay
bounds, conditioning comparisons against 1D $P_1$ Poisson stiffness matrices (with an explicit
`Fin 2` separation witness), and Krylov subspace residual sampling (`eq:rk_distribution`) from
`main_parts/preconditioner.tex` (§2.4.1) and `main_parts/experiments.tex` (§3.1) of
`arXiv:2402.05598`, under standard Lean axioms.

## Main declarations

* `pointwiseL2LossWithError`, `pointwiseNotayLoss`, `pointwiseL2Loss`,
  `pointwiseNotayLossWithError`, `lossOpt`, `lossMean`, `lossNotay`, `lossL2`: pointwise,
  error-form, and population Notay energy and Euclidean $L_2$ loss functions.
* `lossMean_le_lossOpt_of_continuous`, `fcg_contraction_of_uniform_notayLoss`,
  `fcg_contraction_of_lossOpt_lt_one_of_continuous`: unit-sphere minimax bound and FCG energy
  contraction theorems.
* `pointwiseL2Loss_sandwich_pointwiseNotayLoss`, `lossL2_sandwich_lossNotay`,
  `exists_l2_notay_separation_fin_two`, `pointwiseL2Loss_sandwich_poissonP1Stiffness`:
  conditioning discrepancy bounds and `Fin 2` separation witness.
* `krylovResidualSample`, `krylovResidualSample_eq_fcgResidual`,
  `krylovResidualSample_mem_krylovSubspace`, `inner_krylovResidualSample_eq_zero`: Krylov subspace
  membership and Petrov--Galerkin orthogonality of CG residual samples.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05598

open MeasureTheory
open scoped Matrix InnerProductSpace

/-! ### 1. Pointwise and Population Losses -/

section LossFunctions

variable {I : Type*} [Fintype I]

/-- Error-form pointwise $L_2$ loss `‖P r - (uExact - u)‖ / ‖uExact - u‖`. -/
noncomputable def pointwiseL2LossWithError
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (uExact u r : EuclideanSpace ℝ I) : ℝ :=
  ‖P r - (uExact - u)‖ / ‖uExact - u‖

/-- Definitional expansion of `pointwiseL2LossWithError`. -/
theorem pointwiseL2LossWithError_def
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (uExact u r : EuclideanSpace ℝ I) :
    pointwiseL2LossWithError P uExact u r = ‖P r - (uExact - u)‖ / ‖uExact - u‖ := by
  rfl

variable [DecidableEq I]

private lemma toEuclideanLin_mul_apply (X Y : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (by
    change (X * Y) *ᵥ v.ofLp = X *ᵥ (Y *ᵥ v.ofLp)
    rw [Matrix.mulVec_mulVec])

private lemma inv_toEuclideanLin_cancel {A : Matrix I I ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ I) : A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)]
  exact WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)

private lemma toEuclideanLin_inv_cancel {A : Matrix I I ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ I) : A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)]
  exact WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)

private lemma inv_toEuclideanLin_ne_zero {A : Matrix I I ℝ} (hA : A.PosDef)
    {r : EuclideanSpace ℝ I} (hr : r ≠ 0) : A⁻¹.toEuclideanLin r ≠ 0 := by
  intro h0
  apply hr
  have := congr_arg A.toEuclideanLin h0
  rw [toEuclideanLin_inv_cancel hA.isUnit, map_zero] at this
  exact this

private lemma energyNorm_inv_toEuclideanLin_pos {A : Matrix I I ℝ} (hA : A.PosDef)
    {r : EuclideanSpace ℝ I} (hr : r ≠ 0) :
    0 < A.energyNorm (A⁻¹.toEuclideanLin r) :=
  lt_of_le_of_ne (A.energyNorm_nonneg _)
    (Ne.symm (mt (Matrix.energyNorm_eq_zero_iff hA).mp (inv_toEuclideanLin_ne_zero hA hr)))

/-- Pointwise Notay relative $A$-energy loss
`‖P r - A⁻¹ r‖_A / ‖A⁻¹ r‖_A`. -/
noncomputable def pointwiseNotayLoss (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (r : EuclideanSpace ℝ I) : ℝ :=
  A.energyNorm (P r - A⁻¹.toEuclideanLin r) / A.energyNorm (A⁻¹.toEuclideanLin r)

/-- Definitional expansion of `pointwiseNotayLoss`. -/
theorem pointwiseNotayLoss_def (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (r : EuclideanSpace ℝ I) :
    pointwiseNotayLoss A P r =
      A.energyNorm (P r - A⁻¹.toEuclideanLin r) / A.energyNorm (A⁻¹.toEuclideanLin r) := by
  rfl

/-- Nonnegativity of `pointwiseNotayLoss`. -/
theorem pointwiseNotayLoss_nonneg (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (r : EuclideanSpace ℝ I) :
    0 ≤ pointwiseNotayLoss A P r :=
  div_nonneg (A.energyNorm_nonneg _) (A.energyNorm_nonneg _)

/-- At `r = 0`, `pointwiseNotayLoss` vanishes by division totalization. -/
@[simp]
theorem pointwiseNotayLoss_zero (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) :
    pointwiseNotayLoss A P 0 = 0 := by
  simp [pointwiseNotayLoss_def]

/-- Positive homogeneity of `P` makes `pointwiseNotayLoss` invariant under positive ray
scaling. -/
theorem pointwiseNotayLoss_smul_pos {A : Matrix I I ℝ} (hA : A.PosDef)
    {P : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    (hP : ∀ t : ℝ, 0 < t → ∀ r : EuclideanSpace ℝ I, P (t • r) = t • P r)
    {t : ℝ} (ht : 0 < t) (r : EuclideanSpace ℝ I) :
    pointwiseNotayLoss A P (t • r) = pointwiseNotayLoss A P r := by
  simp only [pointwiseNotayLoss_def, hP t ht r, map_smul, ← smul_sub,
    Matrix.energyNorm_smul hA, Real.norm_of_nonneg ht.le]
  exact mul_div_mul_left _ _ ht.ne'

/-- Pointwise relative $L_2$ loss `‖P r - A⁻¹ r‖ / ‖A⁻¹ r‖`. -/
noncomputable def pointwiseL2Loss (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (r : EuclideanSpace ℝ I) : ℝ :=
  ‖P r - A⁻¹.toEuclideanLin r‖ / ‖A⁻¹.toEuclideanLin r‖

/-- Definitional expansion of `pointwiseL2Loss`. -/
theorem pointwiseL2Loss_def (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (r : EuclideanSpace ℝ I) :
    pointwiseL2Loss A P r = ‖P r - A⁻¹.toEuclideanLin r‖ / ‖A⁻¹.toEuclideanLin r‖ := by
  rfl

/-- Nonnegativity of `pointwiseL2Loss`. -/
theorem pointwiseL2Loss_nonneg (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (r : EuclideanSpace ℝ I) :
    0 ≤ pointwiseL2Loss A P r :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- At `r = 0`, `pointwiseL2Loss` vanishes by division totalization. -/
@[simp]
theorem pointwiseL2Loss_zero (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) :
    pointwiseL2Loss A P 0 = 0 := by
  simp [pointwiseL2Loss_def]

/-- Error-form pointwise Notay loss `‖P r - (uExact - u)‖_A / ‖uExact - u‖_A`. -/
noncomputable def pointwiseNotayLossWithError (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (uExact u r : EuclideanSpace ℝ I) : ℝ :=
  A.energyNorm (P r - (uExact - u)) / A.energyNorm (uExact - u)

/-- Definitional expansion of `pointwiseNotayLossWithError`. -/
theorem pointwiseNotayLossWithError_def (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (uExact u r : EuclideanSpace ℝ I) :
    pointwiseNotayLossWithError A P uExact u r =
      A.energyNorm (P r - (uExact - u)) / A.energyNorm (uExact - u) := by
  rfl

/-- Exact agreement between error-form Notay loss and `pointwiseNotayLoss` when
`uExact = A⁻¹ b` and `r = b - A u`. -/
theorem pointwiseNotayLossWithError_eq_pointwiseNotayLoss {A : Matrix I I ℝ}
    (hA : IsUnit A) (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (b u : EuclideanSpace ℝ I) :
    pointwiseNotayLossWithError A P (A⁻¹.toEuclideanLin b) u (b - A.toEuclideanLin u) =
      pointwiseNotayLoss A P (b - A.toEuclideanLin u) := by
  have herr : A⁻¹.toEuclideanLin (b - A.toEuclideanLin u) = A⁻¹.toEuclideanLin b - u := by
    rw [map_sub, inv_toEuclideanLin_cancel hA]
  simp only [pointwiseNotayLossWithError_def, pointwiseNotayLoss_def, herr]

/-- Exact agreement between error-form $L_2$ loss and `pointwiseL2Loss` when
`uExact = A⁻¹ b` and `r = b - A u`. -/
theorem pointwiseL2LossWithError_eq_pointwiseL2Loss {A : Matrix I I ℝ}
    (hA : IsUnit A) (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (b u : EuclideanSpace ℝ I) :
    pointwiseL2LossWithError P (A⁻¹.toEuclideanLin b) u (b - A.toEuclideanLin u) =
      pointwiseL2Loss A P (b - A.toEuclideanLin u) := by
  have herr : A⁻¹.toEuclideanLin (b - A.toEuclideanLin u) = A⁻¹.toEuclideanLin b - u := by
    rw [map_sub, inv_toEuclideanLin_cancel hA]
  simp only [pointwiseL2LossWithError_def, pointwiseL2Loss_def, herr]

/-- Worst-case unit-sphere Notay loss `sSup {pointwiseNotayLoss A P r | ‖r‖ = 1}`. -/
noncomputable def lossOpt (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) : ℝ :=
  sSup {y : ℝ | ∃ r : EuclideanSpace ℝ I, ‖r‖ = 1 ∧ pointwiseNotayLoss A P r = y}

/-- Definitional expansion of `lossOpt`. -/
theorem lossOpt_def (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) :
    lossOpt A P =
      sSup {y : ℝ | ∃ r : EuclideanSpace ℝ I, ‖r‖ = 1 ∧ pointwiseNotayLoss A P r = y} := by
  rfl

/-- Mean unit-sphere Notay loss `∫ r, pointwiseNotayLoss A P r ∂μ`. -/
noncomputable def lossMean (μ : Measure (EuclideanSpace ℝ I)) (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) : ℝ :=
  ∫ r, pointwiseNotayLoss A P r ∂μ

/-- Definitional expansion of `lossMean`. -/
theorem lossMean_def (μ : Measure (EuclideanSpace ℝ I)) (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) :
    lossMean μ A P = ∫ r, pointwiseNotayLoss A P r ∂μ := by
  rfl

/-- Population Notay loss `∫ ω, pointwiseNotayLoss (A ω) (P (A ω)) (r ω) ∂μ`. -/
noncomputable def lossNotay {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → Matrix I I ℝ)
    (P : Matrix I I ℝ → EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (r : Ω → EuclideanSpace ℝ I) : ℝ :=
  ∫ ω, pointwiseNotayLoss (A ω) (P (A ω)) (r ω) ∂μ

/-- Definitional expansion of `lossNotay`. -/
theorem lossNotay_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → Matrix I I ℝ)
    (P : Matrix I I ℝ → EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (r : Ω → EuclideanSpace ℝ I) :
    lossNotay μ A P r = ∫ ω, pointwiseNotayLoss (A ω) (P (A ω)) (r ω) ∂μ := by
  rfl

/-- Population relative $L_2$ loss `∫ ω, pointwiseL2Loss (A ω) (P (A ω)) (r ω) ∂μ`. -/
noncomputable def lossL2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → Matrix I I ℝ)
    (P : Matrix I I ℝ → EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (r : Ω → EuclideanSpace ℝ I) : ℝ :=
  ∫ ω, pointwiseL2Loss (A ω) (P (A ω)) (r ω) ∂μ

/-- Definitional expansion of `lossL2`. -/
theorem lossL2_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → Matrix I I ℝ)
    (P : Matrix I I ℝ → EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (r : Ω → EuclideanSpace ℝ I) :
    lossL2 μ A P r = ∫ ω, pointwiseL2Loss (A ω) (P (A ω)) (r ω) ∂μ := by
  rfl

/-- Boundedness above of `pointwiseNotayLoss A P` on the Euclidean unit sphere whenever `A > 0`
and `P` is continuous. -/
theorem bddAbove_pointwiseNotayLoss_sphere {A : Matrix I I ℝ} (hA : A.PosDef)
    {P : EuclideanSpace ℝ I → EuclideanSpace ℝ I} (hP : Continuous P) :
    BddAbove {y : ℝ | ∃ r : EuclideanSpace ℝ I, ‖r‖ = 1 ∧ pointwiseNotayLoss A P r = y} := by
  have hinv_cont : Continuous (A⁻¹.toEuclideanLin) :=
    LinearMap.continuous_of_finiteDimensional _
  have henorm_cont : Continuous (fun v : EuclideanSpace ℝ I ↦ A.energyNorm v) := by
    have hfun : (fun v : EuclideanSpace ℝ I ↦ A.energyNorm v) =
        fun v ↦ Real.sqrt ⟪v, A.toEuclideanLin v⟫_ℝ := by
      ext v
      rw [A.energyNorm_def, RCLike.re_to_real]
    rw [hfun]
    exact (continuous_id.inner (LinearMap.continuous_of_finiteDimensional _)).sqrt
  have hnum_cont : Continuous (fun r : EuclideanSpace ℝ I ↦
      A.energyNorm (P r - A⁻¹.toEuclideanLin r)) :=
    henorm_cont.comp (hP.sub hinv_cont)
  have hden_cont : Continuous (fun r : EuclideanSpace ℝ I ↦
      A.energyNorm (A⁻¹.toEuclideanLin r)) :=
    henorm_cont.comp hinv_cont
  have hcontOn :
      ContinuousOn (pointwiseNotayLoss A P) (Metric.sphere (0 : EuclideanSpace ℝ I) 1) :=
    fun r hr ↦ by
      have hr_ne : r ≠ 0 := by
        intro h0
        simp [h0] at hr
      exact (hnum_cont.continuousAt.div hden_cont.continuousAt
        (energyNorm_inv_toEuclideanLin_pos hA hr_ne).ne').continuousWithinAt
  have himg : {y : ℝ | ∃ r : EuclideanSpace ℝ I, ‖r‖ = 1 ∧ pointwiseNotayLoss A P r = y} =
      pointwiseNotayLoss A P '' Metric.sphere (0 : EuclideanSpace ℝ I) 1 := by
    ext y
    simp
  rw [himg]
  exact ((isCompact_sphere (0 : EuclideanSpace ℝ I) 1).image_of_continuousOn hcontOn).bddAbove

/-- When `μ` is a probability measure supported on the unit sphere and the unit-sphere Notay loss
is integrable and bounded above, `lossMean μ A P ≤ lossOpt A P`. -/
theorem lossMean_le_lossOpt (μ : Measure (EuclideanSpace ℝ I)) [IsProbabilityMeasure μ]
    (A : Matrix I I ℝ) (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (hint : Integrable (pointwiseNotayLoss A P) μ)
    (hsphere : ∀ᵐ r ∂μ, ‖r‖ = 1)
    (hbdd : BddAbove {y : ℝ | ∃ r : EuclideanSpace ℝ I, ‖r‖ = 1 ∧ pointwiseNotayLoss A P r = y}) :
    lossMean μ A P ≤ lossOpt A P := by
  rw [lossMean_def]
  have hle : pointwiseNotayLoss A P ≤ᵐ[μ] fun _ ↦ lossOpt A P := by
    filter_upwards [hsphere] with r hr
    exact le_csSup hbdd ⟨r, hr, rfl⟩
  calc
    ∫ r, pointwiseNotayLoss A P r ∂μ ≤ ∫ _, lossOpt A P ∂μ :=
      integral_mono_ae hint (integrable_const _) hle
    _ = lossOpt A P := by simp

/-- Specialization of `lossMean_le_lossOpt` when `A > 0` and `P` is continuous,
discharging boundedness above via compactness of the Euclidean unit sphere. -/
theorem lossMean_le_lossOpt_of_continuous
    (μ : Measure (EuclideanSpace ℝ I)) [IsProbabilityMeasure μ]
    {A : Matrix I I ℝ} (hA : A.PosDef)
    {P : EuclideanSpace ℝ I → EuclideanSpace ℝ I} (hP : Continuous P)
    (hint : Integrable (pointwiseNotayLoss A P) μ)
    (hsphere : ∀ᵐ r ∂μ, ‖r‖ = 1) :
    lossMean μ A P ≤ lossOpt A P :=
  lossMean_le_lossOpt μ A P hint hsphere (bddAbove_pointwiseNotayLoss_sphere hA hP)

/-- FCG contraction under a uniform pointwise Notay bound `∀ r ≠ 0, pointwiseNotayLoss A P r ≤ ε`
with `0 ≤ ε < 1`: for every step `i`, the $A$-energy error contracts by `(notayGamma ε - 1) /
(notayGamma ε + 1)`. -/
theorem fcg_contraction_of_uniform_notayLoss {A : Matrix I I ℝ} (hA : A.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I)
    {m : ℕ → ℕ} (hm0 : m 0 = 0) (hmsucc : ∀ k, m (k + 1) ≤ m k + 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hunif : ∀ r : EuclideanSpace ℝ I, r ≠ 0 → pointwiseNotayLoss A P r ≤ ε) (i : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    A.energyNorm (A.fcgIterate P b u₀ m (i + 1) - x_star) ≤
      ((Matrix.notayGamma ε - 1) / (Matrix.notayGamma ε + 1)) *
        A.energyNorm (A.fcgIterate P b u₀ m i - x_star) := by
  intro x_star
  rcases isEmpty_or_nonempty I with hI | hI
  · have hsub : A.fcgIterate P b u₀ m (i + 1) - x_star = 0 := Subsingleton.elim _ _
    have hsub0 : A.fcgIterate P b u₀ m i - x_star = 0 := Subsingleton.elim _ _
    rw [hsub, hsub0, Matrix.energyNorm_zero_right, mul_zero]
  · by_cases hri : A.fcgResidual P b u₀ m i = 0
    · have hAe : A.toEuclideanLin (x_star - A.fcgIterate P b u₀ m i) = 0 := by
        rw [← A.fcgResidual_eq_mulVec_sub hA P b u₀ m i, hri]
      have hei : A.fcgIterate P b u₀ m i = x_star := by
        have := congr_arg A⁻¹.toEuclideanLin hAe
        rw [inv_toEuclideanLin_cancel hA.isUnit, map_zero] at this
        exact (sub_eq_zero.mp this).symm
      have hsucc_le : A.energyNorm (A.fcgIterate P b u₀ m (i + 1) - x_star) ≤
          A.energyNorm (A.fcgIterate P b u₀ m i - x_star) :=
        Matrix.energyNorm_fcgIterate_sub_antitone hA P b u₀ m (Nat.le_succ i)
      rw [hei, sub_self, Matrix.energyNorm_zero_right] at hsucc_le ⊢
      rw [mul_zero]
      exact hsucc_le
    · have hbound : pointwiseNotayLoss A P (A.fcgResidual P b u₀ m i) ≤ ε :=
        hunif (A.fcgResidual P b u₀ m i) hri
      have hden_pos : 0 < A.energyNorm (A⁻¹.toEuclideanLin (A.fcgResidual P b u₀ m i)) :=
        energyNorm_inv_toEuclideanLin_pos hA hri
      have happrox : A.energyNorm (A.fcgPrecondDir P b u₀ m i -
          A⁻¹.toEuclideanLin (A.fcgResidual P b u₀ m i)) ≤
          ε * A.energyNorm (A⁻¹.toEuclideanLin (A.fcgResidual P b u₀ m i)) := by
        rw [Matrix.fcgPrecondDir_def]
        exact (div_le_iff₀ hden_pos).mp hbound
      have hnotay := Matrix.fcg_energyNorm_sub_le_notay hA hA P b u₀ hm0 hmsucc hε0 hε1 happrox
      rwa [Matrix.PosDef.l2CondNumber_precondSymm_self hA, one_mul] at hnotay

/-- FCG contraction from `lossOpt A P < 1` when `P` is positively 1-homogeneous on rays
(`P (t • r) = t • P r` for `t > 0`): every iteration contracts in the $A$-energy norm with rate
determined by `notayGamma (lossOpt A P)`. -/
theorem fcg_contraction_of_lossOpt_lt_one {A : Matrix I I ℝ} (hA : A.PosDef)
    {P : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    (hP_hom : ∀ t : ℝ, 0 < t → ∀ r : EuclideanSpace ℝ I, P (t • r) = t • P r)
    (hbdd : BddAbove {y : ℝ | ∃ r : EuclideanSpace ℝ I, ‖r‖ = 1 ∧ pointwiseNotayLoss A P r = y})
    (hopt_lt : lossOpt A P < 1)
    (b u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ} (hm0 : m 0 = 0)
    (hmsucc : ∀ k, m (k + 1) ≤ m k + 1) (i : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    A.energyNorm (A.fcgIterate P b u₀ m (i + 1) - x_star) ≤
      ((Matrix.notayGamma (lossOpt A P) - 1) / (Matrix.notayGamma (lossOpt A P) + 1)) *
        A.energyNorm (A.fcgIterate P b u₀ m i - x_star) := by
  have hopt_nn : 0 ≤ lossOpt A P := by
    rcases isEmpty_or_nonempty I with hI | hI
    · have hempty :
          {y : ℝ | ∃ r : EuclideanSpace ℝ I, ‖r‖ = 1 ∧ pointwiseNotayLoss A P r = y} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro r hr _
        have hr0 : r = 0 := Subsingleton.elim r 0
        simp [hr0] at hr
      rw [lossOpt_def, hempty, Real.sSup_empty]
    · obtain ⟨i₀⟩ := hI
      let e₀ : EuclideanSpace ℝ I := WithLp.toLp 2 (Pi.single i₀ 1)
      have he₀ : ‖e₀‖ = 1 := by
        have hsq : ‖e₀‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp [e₀, Pi.single_apply]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
      exact (pointwiseNotayLoss_nonneg A P e₀).trans (le_csSup hbdd ⟨e₀, he₀, rfl⟩)
  have hunif : ∀ r : EuclideanSpace ℝ I, r ≠ 0 → pointwiseNotayLoss A P r ≤ lossOpt A P := by
    intro r hr
    have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    let u : EuclideanSpace ℝ I := ‖r‖⁻¹ • r
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hr_pos.ne']
    have hru : r = ‖r‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hr_pos.ne']
    rw [hru, pointwiseNotayLoss_smul_pos hA hP_hom hr_pos u]
    exact le_csSup hbdd ⟨u, hu_norm, rfl⟩
  exact fcg_contraction_of_uniform_notayLoss hA P b u₀ hm0 hmsucc hopt_nn hopt_lt hunif i

/-- Continuous specialization of `fcg_contraction_of_lossOpt_lt_one`. -/
theorem fcg_contraction_of_lossOpt_lt_one_of_continuous {A : Matrix I I ℝ}
    (hA : A.PosDef) {P : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    (hP_cont : Continuous P)
    (hP_hom : ∀ t : ℝ, 0 < t → ∀ r : EuclideanSpace ℝ I, P (t • r) = t • P r)
    (hopt_lt : lossOpt A P < 1)
    (b u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ} (hm0 : m 0 = 0)
    (hmsucc : ∀ k, m (k + 1) ≤ m k + 1) (i : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    A.energyNorm (A.fcgIterate P b u₀ m (i + 1) - x_star) ≤
      ((Matrix.notayGamma (lossOpt A P) - 1) / (Matrix.notayGamma (lossOpt A P) + 1)) *
        A.energyNorm (A.fcgIterate P b u₀ m i - x_star) :=
  fcg_contraction_of_lossOpt_lt_one hA hP_hom (bddAbove_pointwiseNotayLoss_sphere hA hP_cont)
    hopt_lt b u₀ hm0 hmsucc i

/-- Two-sided conditioning sandwich comparing `pointwiseL2Loss` and `pointwiseNotayLoss` for
positive definite `A` on nonzero residuals `r ≠ 0`:
`(√κ₂(A))⁻¹ * pointwiseL2Loss A P r ≤ pointwiseNotayLoss A P r` and
`pointwiseNotayLoss A P r ≤ √κ₂(A) * pointwiseL2Loss A P r`. -/
theorem pointwiseL2Loss_sandwich_pointwiseNotayLoss [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.PosDef) (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    {r : EuclideanSpace ℝ I} (hr : r ≠ 0) :
    (Real.sqrt A.l2CondNumber)⁻¹ * pointwiseL2Loss A P r ≤ pointwiseNotayLoss A P r ∧
      pointwiseNotayLoss A P r ≤ Real.sqrt A.l2CondNumber * pointwiseL2Loss A P r := by
  set w : EuclideanSpace ℝ I := A⁻¹.toEuclideanLin r
  have hw_def : w = A⁻¹.toEuclideanLin r := rfl
  have hw : w ≠ 0 := inv_toEuclideanLin_ne_zero hA hr
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hmin_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  have hmax_pos : 0 < hA.isHermitian.maxEigenvalue :=
    hmin_pos.trans_le hA.isHermitian.minEigenvalue_le_maxEigenvalue
  have hsmin_pos : 0 < Real.sqrt hA.isHermitian.minEigenvalue := Real.sqrt_pos.mpr hmin_pos
  have hsmax_pos : 0 < Real.sqrt hA.isHermitian.maxEigenvalue := Real.sqrt_pos.mpr hmax_pos
  have hcond_pos : 0 < Real.sqrt A.l2CondNumber :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le hA.one_le_l2CondNumber)
  have hlower :
      (Real.sqrt A.l2CondNumber)⁻¹ * pointwiseL2Loss A P r ≤ pointwiseNotayLoss A P r := by
    have hdiv := hA.div_sqrt_l2CondNumber_mul_norm_le_div_energyNorm (P r - w) hw
    have hEq : (Real.sqrt A.l2CondNumber)⁻¹ * pointwiseL2Loss A P r =
        ‖P r - w‖ / (Real.sqrt A.l2CondNumber * ‖w‖) := by
      rw [pointwiseL2Loss_def, ← hw_def]
      field_simp [hcond_pos.ne', hw_pos.ne']
    rwa [hEq]
  have hupper : pointwiseNotayLoss A P r ≤ Real.sqrt A.l2CondNumber * pointwiseL2Loss A P r := by
    have hnum := hA.energyNorm_le_sqrt_maxEigenvalue_mul_norm (P r - w)
    have hden := hA.sqrt_minEigenvalue_mul_norm_le_energyNorm w
    have hsqrt_cond : Real.sqrt A.l2CondNumber =
        Real.sqrt hA.isHermitian.maxEigenvalue / Real.sqrt hA.isHermitian.minEigenvalue := by
      rw [hA.l2CondNumber_eq_div_eigenvalues, Real.sqrt_div hmax_pos.le]
    calc
      pointwiseNotayLoss A P r
          = A.energyNorm (P r - w) / A.energyNorm w := rfl
      _ ≤ (Real.sqrt hA.isHermitian.maxEigenvalue * ‖P r - w‖) / A.energyNorm w :=
            div_le_div_of_nonneg_right hnum (A.energyNorm_nonneg _)
      _ ≤ (Real.sqrt hA.isHermitian.maxEigenvalue * ‖P r - w‖) /
            (Real.sqrt hA.isHermitian.minEigenvalue * ‖w‖) :=
            div_le_div_of_nonneg_left (mul_nonneg hsmax_pos.le (norm_nonneg _))
              (mul_pos hsmin_pos hw_pos) hden
      _ = Real.sqrt A.l2CondNumber * pointwiseL2Loss A P r := by
            rw [pointwiseL2Loss_def, ← hw_def, hsqrt_cond]
            field_simp [hsmin_pos.ne', hw_pos.ne']
  exact ⟨hlower, hupper⟩

/-- Population conditioning sandwich comparing `lossL2` and `lossNotay` when the condition number
is bounded a.e. by `κ ≥ 1` (or `0 < κ`). -/
theorem lossL2_sandwich_lossNotay [Nonempty I] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → Matrix I I ℝ) (P : Matrix I I ℝ → EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (r : Ω → EuclideanSpace ℝ I) {κ : ℝ} (hκ : 0 < κ)
    (hpos : ∀ᵐ ω ∂μ, (A ω).PosDef ∧ r ω ≠ 0 ∧ (A ω).l2CondNumber ≤ κ)
    (hintL2 : Integrable (fun ω ↦ pointwiseL2Loss (A ω) (P (A ω)) (r ω)) μ)
    (hintNotay : Integrable (fun ω ↦ pointwiseNotayLoss (A ω) (P (A ω)) (r ω)) μ) :
    (Real.sqrt κ)⁻¹ * lossL2 μ A P r ≤ lossNotay μ A P r ∧
      lossNotay μ A P r ≤ Real.sqrt κ * lossL2 μ A P r := by
  have hsκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hlo_ae : (fun ω ↦ (Real.sqrt κ)⁻¹ * pointwiseL2Loss (A ω) (P (A ω)) (r ω)) ≤ᵐ[μ]
      fun ω ↦ pointwiseNotayLoss (A ω) (P (A ω)) (r ω) := by
    filter_upwards [hpos] with ω ⟨hAω, hrω, hκω⟩
    have hs_pos : 0 < Real.sqrt (A ω).l2CondNumber :=
      Real.sqrt_pos.mpr (zero_lt_one.trans_le hAω.one_le_l2CondNumber)
    have hinv_le : (Real.sqrt κ)⁻¹ ≤ (Real.sqrt (A ω).l2CondNumber)⁻¹ :=
      inv_anti₀ hs_pos (Real.sqrt_le_sqrt hκω)
    have hsand := (pointwiseL2Loss_sandwich_pointwiseNotayLoss hAω (P (A ω)) hrω).1
    exact (mul_le_mul_of_nonneg_right hinv_le (pointwiseL2Loss_nonneg _ _ _)).trans hsand
  have hhi_ae : (fun ω ↦ pointwiseNotayLoss (A ω) (P (A ω)) (r ω)) ≤ᵐ[μ]
      fun ω ↦ Real.sqrt κ * pointwiseL2Loss (A ω) (P (A ω)) (r ω) := by
    filter_upwards [hpos] with ω ⟨hAω, hrω, hκω⟩
    have hsand := (pointwiseL2Loss_sandwich_pointwiseNotayLoss hAω (P (A ω)) hrω).2
    exact hsand.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hκω)
      (pointwiseL2Loss_nonneg _ _ _))
  refine ⟨?_, ?_⟩
  · rw [lossL2_def, lossNotay_def, ← integral_const_mul]
    exact integral_mono_ae (hintL2.const_mul _) hintNotay hlo_ae
  · rw [lossL2_def, lossNotay_def, ← integral_const_mul]
    exact integral_mono_ae hintNotay (hintL2.const_mul _) hhi_ae

/-- Explicit `Fin 2` separation witness (`A = diagonal ![1, 100]`): on unit residual `r = (1, 0)`,
the $L_2$ loss equals `0.2 < 1` while the Notay energy loss equals `2 > 1`. -/
theorem exists_l2_notay_separation_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 100]
    let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun v ↦ A⁻¹.toEuclideanLin v + WithLp.toLp 2 ![0, v.ofLp 0 / 5]
    let r : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    A.PosDef ∧ ‖r‖ = 1 ∧
      pointwiseL2Loss A P r = 1 / 5 ∧ pointwiseL2Loss A P r < 1 ∧
      pointwiseNotayLoss A P r = 2 ∧ 1 < pointwiseNotayLoss A P r := by
  intro A P r
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hr_norm : ‖r‖ = 1 := by
    have hsq : ‖r‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [r, Fin.sum_univ_two]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
  have hAinv : A⁻¹ = Matrix.diagonal ![1, (100 : ℝ)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hinv_r : A⁻¹.toEuclideanLin r = r := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [hAinv, r, Matrix.mulVec_diagonal]
  have hdiff : P r - A⁻¹.toEuclideanLin r = WithLp.toLp 2 ![0, 1 / 5] := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [P, hinv_r, r]
  have hnorm_diff : ‖P r - A⁻¹.toEuclideanLin r‖ = 1 / 5 := by
    rw [hdiff]
    have hsq : ‖(WithLp.toLp 2 ![0, (1 / 5 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        (1 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_two]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by norm_num)]
  have henorm_r : A.energyNorm r = 1 := by
    rw [A.energyNorm_def, RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm]
    have hdot : dotProduct r.ofLp (A.toEuclideanLin r).ofLp = 1 := by
      simp [A, r, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
    rw [hdot, Real.sqrt_one]
  have henorm_diff : A.energyNorm (P r - A⁻¹.toEuclideanLin r) = 2 := by
    rw [hdiff, A.energyNorm_def, RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm]
    have hdot : dotProduct (WithLp.toLp 2 ![0, (1 / 5 : ℝ)] : EuclideanSpace ℝ (Fin 2)).ofLp
        (A.toEuclideanLin (WithLp.toLp 2 ![0, (1 / 5 : ℝ)])).ofLp = 4 := by
      simp [A, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
      norm_num
    rw [hdot, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hl2 : pointwiseL2Loss A P r = 1 / 5 := by
    rw [pointwiseL2Loss_def, hnorm_diff, hinv_r, hr_norm, div_one]
  have hnotay : pointwiseNotayLoss A P r = 2 := by
    rw [pointwiseNotayLoss_def, henorm_diff, hinv_r, henorm_r, div_one]
  exact ⟨hA, hr_norm, hl2, by rw [hl2]; norm_num, hnotay, by rw [hnotay]; norm_num⟩

/-- Equality between `Matrix.PosDef.spectralCond` (eigenvalue ratio from `StiffnessMatrix.Basic`)
and `Matrix.l2CondNumber` for any positive definite real matrix on a nonempty index type. -/
theorem PosDef.spectralCond_eq_l2CondNumber [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    hA.spectralCond = A.l2CondNumber := by
  have hmin_eq : hA.isHermitian.isSymm.minEigenvalue = hA.isHermitian.minEigenvalue := by
    refine le_antisymm ?_ ?_
    · refine hA.isHermitian.le_minEigenvalue_of_forall_le_re_inner fun x ↦ ?_
      rw [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm]
      have hsq : ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [dotProduct, sq]
      rw [hsq]
      exact hA.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le x.ofLp
    · refine hA.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
      have h := hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (WithLp.toLp 2 c)
      rw [RCLike.re_to_real, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm,
        EuclideanSpace.real_norm_sq_eq,
        show (A.toEuclideanLin (WithLp.toLp 2 c)).ofLp = A *ᵥ c from rfl] at h
      simpa only [WithLp.ofLp_toLp, dotProduct, ← sq] using h
  have hmax_eq : hA.isHermitian.isSymm.maxEigenvalue = hA.isHermitian.maxEigenvalue := by
    refine le_antisymm ?_ ?_
    · refine hA.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      have h := hA.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq (WithLp.toLp 2 c)
      rw [RCLike.re_to_real, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm,
        EuclideanSpace.real_norm_sq_eq,
        show (A.toEuclideanLin (WithLp.toLp 2 c)).ofLp = A *ᵥ c from rfl] at h
      simpa only [WithLp.ofLp_toLp, dotProduct, ← sq] using h
    · refine hA.isHermitian.maxEigenvalue_le_of_forall_re_inner_le fun x ↦ ?_
      rw [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm]
      have hsq : ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [dotProduct, sq]
      rw [hsq]
      exact hA.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul x.ofLp
  rw [Matrix.PosDef.spectralCond_def, hA.l2CondNumber_eq_div_eigenvalues, hmin_eq, hmax_eq]

/-- Conditioning comparison on the 1D $P_1$ Poisson stiffness matrix
`Matrix.poissonP1Stiffness m`: the `L₂` vs Notay discrepancy factor is bounded by
`h⁻¹ = m + 1`. -/
theorem pointwiseL2Loss_sandwich_poissonP1Stiffness (m : ℕ) [NeZero m]
    (P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    {r : EuclideanSpace ℝ (Fin m)} (hr : r ≠ 0) :
    let A := Matrix.poissonP1Stiffness m
    ((m : ℝ) + 1)⁻¹ * pointwiseL2Loss A P r ≤ pointwiseNotayLoss A P r ∧
      pointwiseNotayLoss A P r ≤ ((m : ℝ) + 1) * pointwiseL2Loss A P r := by
  intro A
  have hA : A.PosDef := Matrix.posDef_poissonP1Stiffness m
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcond : A.l2CondNumber ≤ ((m : ℝ) + 1) ^ 2 := by
    rw [← PosDef.spectralCond_eq_l2CondNumber hA]
    have hle := Matrix.spectralCond_poissonP1Stiffness_le_one_div_sq m
    dsimp only at hle
    have hinv_eq : 1 / (1 / ((m : ℝ) + 1)) ^ 2 = ((m : ℝ) + 1) ^ 2 := by field_simp
    rwa [hinv_eq] at hle
  have hsqrt : Real.sqrt A.l2CondNumber ≤ (m : ℝ) + 1 :=
    (Real.sqrt_le_sqrt hcond).trans_eq (Real.sqrt_sq hm_pos.le)
  have hs_pos : 0 < Real.sqrt A.l2CondNumber :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le hA.one_le_l2CondNumber)
  have hsand := pointwiseL2Loss_sandwich_pointwiseNotayLoss hA P hr
  have hl2_nn : 0 ≤ pointwiseL2Loss A P r := pointwiseL2Loss_nonneg A P r
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (inv_anti₀ hs_pos hsqrt) hl2_nn).trans hsand.1
  · exact hsand.2.trans (mul_le_mul_of_nonneg_right hsqrt hl2_nn)

end LossFunctions

/-! ### 2. Krylov Subspace Residual Sampling -/

section KrylovSampling

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Residual sample `f - A (cgIterate A f u₀ m)` obtained after `m` steps of CG. -/
noncomputable def krylovResidualSample (A : Matrix I I ℝ)
    (f u₀ : EuclideanSpace ℝ I) (m : ℕ) : EuclideanSpace ℝ I :=
  f - A.toEuclideanLin (A.cgIterate f u₀ m)

/-- Definitional expansion of `krylovResidualSample`. -/
theorem krylovResidualSample_def (A : Matrix I I ℝ)
    (f u₀ : EuclideanSpace ℝ I) (m : ℕ) :
    krylovResidualSample A f u₀ m = f - A.toEuclideanLin (A.cgIterate f u₀ m) := by
  rfl

/-- At `m = 0`, `krylovResidualSample` equals the initial residual `f - A u₀`. -/
@[simp]
theorem krylovResidualSample_zero (A : Matrix I I ℝ)
    (f u₀ : EuclideanSpace ℝ I) :
    krylovResidualSample A f u₀ 0 = f - A.toEuclideanLin u₀ := by
  simp [krylovResidualSample_def]

/-- Exact identification between `krylovResidualSample` and full-window FCG with identity
preconditioner `A.fcgResidual id f u₀ (fun k ↦ k) m`. -/
theorem krylovResidualSample_eq_fcgResidual {A : Matrix I I ℝ} (hA : A.PosDef)
    (f u₀ : EuclideanSpace ℝ I) (m : ℕ) :
    krylovResidualSample A f u₀ m = A.fcgResidual id f u₀ (fun k ↦ k) m := by
  rw [Matrix.fcgResidual_eq_sub, A.fcgIterate_id_eq_cgIterate hA f u₀ m,
    krylovResidualSample_def]

/-- Every `m`-step CG residual sample lies in the Krylov subspace `K_{m + 1}(A, f - A u₀)`. -/
theorem krylovResidualSample_mem_krylovSubspace {A : Matrix I I ℝ} (hA : A.PosDef)
    (f u₀ : EuclideanSpace ℝ I) (m : ℕ) :
    krylovResidualSample A f u₀ m ∈
      Module.End.krylovSubspace A.toEuclideanLin (f - A.toEuclideanLin u₀) (m + 1) := by
  let fA : Module.End ℝ (EuclideanSpace ℝ I) := A.toEuclideanLin
  let r₀ := f - fA u₀
  have hr_eq : krylovResidualSample A f u₀ m = r₀ - fA (A.cgIterate f u₀ m - u₀) := by
    rw [krylovResidualSample_def, map_sub]
    dsimp only [r₀, fA]
    abel
  rw [hr_eq]
  have hr₀_mem : r₀ ∈ Module.End.krylovSubspace fA r₀ (m + 1) :=
    Module.End.mem_krylovSubspace_self (Nat.succ_pos m)
  have hcg_mem : A.cgIterate f u₀ m - u₀ ∈ Module.End.krylovSubspace fA r₀ m :=
    Matrix.cgIterate_sub_mem_krylovSubspace hA f u₀ m
  have hmap : (Module.End.krylovSubspace fA r₀ m).map fA ≤
      Module.End.krylovSubspace fA r₀ (m + 1) := by
    rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    change fA ((fA ^ j) r₀) ∈ Module.End.krylovSubspace fA r₀ (m + 1)
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ']
    exact Module.End.pow_apply_mem_krylovSubspace fA r₀ (Nat.succ_lt_succ hj)
  exact Submodule.sub_mem _ hr₀_mem (hmap (Submodule.mem_map_of_mem hcg_mem))

/-- Petrov--Galerkin orthogonality of `krylovResidualSample` to `K_m(A, f - A u₀)`. -/
theorem inner_krylovResidualSample_eq_zero {A : Matrix I I ℝ} (hA : A.PosDef)
    (f u₀ : EuclideanSpace ℝ I) (m : ℕ) {w : EuclideanSpace ℝ I}
    (hw : w ∈ Module.End.krylovSubspace A.toEuclideanLin (f - A.toEuclideanLin u₀) m) :
    ⟪krylovResidualSample A f u₀ m, w⟫_ℝ = 0 :=
  Matrix.cgIterate_orthog hA f u₀ m hw

end KrylovSampling

end Papers.arxiv_2402_05598
