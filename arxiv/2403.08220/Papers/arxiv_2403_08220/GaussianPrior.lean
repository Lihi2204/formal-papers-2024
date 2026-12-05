module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianghao Cao, Thomas O'Leary-Roseberry,
   Omar Ghattas, "Derivative-informed neural operator acceleration of geometric MCMC for
   infinite-dimensional Bayesian inverse problems", arXiv:2403.08220v2,
   https://arxiv.org/abs/2403.08220. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.EnergyCompletion
public import PaperLib.Analysis.InnerProductSpace.WeightedNorm
public import PaperLib.Probability.Distributions.HilbertGaussian
public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Cameron–Martin Spaces, Gaussian Priors, and Bayesian Posteriors

Foundational Hilbert-space and measure-theoretic structures for Sections 2.1–2.3 and Appendix A of
Cao, O'Leary-Roseberry, and Ghattas (`arXiv:2403.08220v2`):
1. Observable Cameron–Martin inner product & norm (`obsWeightedInner`, `obsWeightedNormSq`,
   `obsWeightedNorm`).
2. Parameter Cameron–Martin space & embedding (`CMParamSpace`, `cmEmbedding`,
   `cmEmbedding_comp_adjoint`, `opNorm_cmEmbedding_le`, `cmEmbedding_injective`).
3. Gaussian prior, quadratic data misfit, & Gibbs posterior (`posteriorPartition`,
   `posteriorMeasure`, `dataMisfit`, `priorMeasure`, `l2StdBasis`, `l2DiagCov`,
   `range_cmEmbedding_l2Diag_eq`, `cameronMartin_set_measure_zero`).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal InnerProduct NNReal Real RealInnerProductSpace Topology lp

namespace Papers.arxiv_2403_08220

private lemma adjoint_eq_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (h : IsSelfAdjoint T) :
    ContinuousLinearMap.adjoint T = T := ContinuousLinearMap.star_eq_adjoint T ▸ h

/-! ### Section 1: Observable Cameron–Martin Space -/

section ObservableCM
variable {d_y : ℕ}
local notation "Y_obs" => EuclideanSpace ℝ (Fin d_y)

/-- The `C_n_inv`-weighted inner product on `EuclideanSpace ℝ (Fin d_y)`. -/
def obsWeightedInner (C_n_inv : Y_obs →L[ℝ] Y_obs) (y₁ y₂ : Y_obs) : ℝ :=
  C_n_inv.deformedInner y₁ y₂

/-- Definitional unfolding of `obsWeightedInner`. -/
theorem obsWeightedInner_def (C_n_inv : Y_obs →L[ℝ] Y_obs) (y₁ y₂ : Y_obs) :
    obsWeightedInner C_n_inv y₁ y₂ = C_n_inv.deformedInner y₁ y₂ := rfl

/-- Pointwise inner-product evaluation of `obsWeightedInner`. -/
@[simp, grind =] theorem obsWeightedInner_apply (C_n_inv : Y_obs →L[ℝ] Y_obs) (y₁ y₂ : Y_obs) :
    obsWeightedInner C_n_inv y₁ y₂ = ⟪y₁, C_n_inv y₂⟫_ℝ := rfl

/-- The `C_n_inv`-weighted squared norm on `EuclideanSpace ℝ (Fin d_y)`. -/
def obsWeightedNormSq (C_n_inv : Y_obs →L[ℝ] Y_obs) (y : Y_obs) : ℝ :=
  obsWeightedInner C_n_inv y y

/-- Definitional unfolding of `obsWeightedNormSq`. -/
theorem obsWeightedNormSq_def (C_n_inv : Y_obs →L[ℝ] Y_obs) (y : Y_obs) :
    obsWeightedNormSq C_n_inv y = obsWeightedInner C_n_inv y y := rfl

/-- Pointwise inner-product evaluation of `obsWeightedNormSq`. -/
@[simp, grind =] theorem obsWeightedNormSq_apply (C_n_inv : Y_obs →L[ℝ] Y_obs) (y : Y_obs) :
    obsWeightedNormSq C_n_inv y = ⟪y, C_n_inv y⟫_ℝ := rfl

/-- The `C_n_inv`-weighted norm on `EuclideanSpace ℝ (Fin d_y)`. -/
def obsWeightedNorm (C_n_inv : Y_obs →L[ℝ] Y_obs) (y : Y_obs) : ℝ :=
  Real.sqrt (obsWeightedNormSq C_n_inv y)

/-- Definitional unfolding of `obsWeightedNorm`. -/
theorem obsWeightedNorm_def (C_n_inv : Y_obs →L[ℝ] Y_obs) (y : Y_obs) :
    obsWeightedNorm C_n_inv y = Real.sqrt (obsWeightedNormSq C_n_inv y) := rfl

/-- Nonnegativity of `obsWeightedNorm`. -/
theorem obsWeightedNorm_nonneg (C_n_inv : Y_obs →L[ℝ] Y_obs) (y : Y_obs) :
    0 ≤ obsWeightedNorm C_n_inv y := Real.sqrt_nonneg _

/-- Symmetry of `obsWeightedInner` when `C_n_inv` is self-adjoint. -/
theorem obsWeightedInner_comm {C_n_inv : Y_obs →L[ℝ] Y_obs} (hSa : IsSelfAdjoint C_n_inv)
    (y₁ y₂ : Y_obs) : obsWeightedInner C_n_inv y₁ y₂ = obsWeightedInner C_n_inv y₂ y₁ := by
  rw [obsWeightedInner_apply, obsWeightedInner_apply, ← ContinuousLinearMap.adjoint_inner_left,
    adjoint_eq_of_isSelfAdjoint hSa, real_inner_comm]

/-- Additivity in the first argument of `obsWeightedInner`. -/
theorem obsWeightedInner_add_left (C_n_inv : Y_obs →L[ℝ] Y_obs) (y₁ y₂ y₃ : Y_obs) :
    obsWeightedInner C_n_inv (y₁ + y₂) y₃ =
      obsWeightedInner C_n_inv y₁ y₃ + obsWeightedInner C_n_inv y₂ y₃ := by simp [inner_add_left]

/-- Additivity in the second argument of `obsWeightedInner`. -/
theorem obsWeightedInner_add_right (C_n_inv : Y_obs →L[ℝ] Y_obs) (y₁ y₂ y₃ : Y_obs) :
    obsWeightedInner C_n_inv y₁ (y₂ + y₃) =
      obsWeightedInner C_n_inv y₁ y₂ + obsWeightedInner C_n_inv y₁ y₃ := by simp [inner_add_right]

/-- Scalar homogeneity in the first argument of `obsWeightedInner`. -/
theorem obsWeightedInner_smul_left (C_n_inv : Y_obs →L[ℝ] Y_obs) (c : ℝ) (y₁ y₂ : Y_obs) :
    obsWeightedInner C_n_inv (c • y₁) y₂ = c * obsWeightedInner C_n_inv y₁ y₂ := by
  simp [inner_smul_left]

/-- Scalar homogeneity in the second argument of `obsWeightedInner`. -/
theorem obsWeightedInner_smul_right (C_n_inv : Y_obs →L[ℝ] Y_obs) (c : ℝ) (y₁ y₂ : Y_obs) :
    obsWeightedInner C_n_inv y₁ (c • y₂) = c * obsWeightedInner C_n_inv y₁ y₂ := by
  simp [inner_smul_right]

/-- Nonnegativity of `obsWeightedNormSq` for a positive operator `C_n_inv`. -/
theorem obsWeightedNormSq_nonneg {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hPos : C_n_inv.IsPositive) (y : Y_obs) : 0 ≤ obsWeightedNormSq C_n_inv y := by
  simpa [obsWeightedNormSq_apply] using hPos.re_inner_nonneg_right y

/-- Squaring `obsWeightedNorm` recovers `obsWeightedNormSq` when `C_n_inv` is positive. -/
theorem sq_obsWeightedNorm {C_n_inv : Y_obs →L[ℝ] Y_obs} (hPos : C_n_inv.IsPositive) (y : Y_obs) :
    obsWeightedNorm C_n_inv y ^ 2 = obsWeightedNormSq C_n_inv y :=
  Real.sq_sqrt (obsWeightedNormSq_nonneg hPos y)

/-- Cauchy–Schwarz inequality for `obsWeightedInner` and `obsWeightedNorm`. -/
theorem abs_obsWeightedInner_le {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hPos : C_n_inv.IsPositive) (y₁ y₂ : Y_obs) :
    |obsWeightedInner C_n_inv y₁ y₂| ≤
      obsWeightedNorm C_n_inv y₁ * obsWeightedNorm C_n_inv y₂ := by
  have hcs := ContinuousLinearMap.sq_norm_deformedInner_le
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr hPos) y₁ y₂
  rw [RCLike.re_to_real, RCLike.re_to_real, Real.norm_eq_abs, ← obsWeightedInner_apply,
    ← obsWeightedNormSq_apply, ← obsWeightedNormSq_apply, ← sq_obsWeightedNorm hPos y₁,
    ← sq_obsWeightedNorm hPos y₂, ← mul_pow] at hcs
  exact (abs_le_of_sq_le_sq' hcs
    (mul_nonneg (obsWeightedNorm_nonneg C_n_inv y₁) (obsWeightedNorm_nonneg C_n_inv y₂))).2

/-- Identification of `obsWeightedNorm` with the Euclidean norm of `CFC.sqrt C_n_inv y`. -/
theorem obsWeightedNorm_eq_norm_sqrt {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hPos : C_n_inv.IsPositive) (y : Y_obs) :
    obsWeightedNorm C_n_inv y = ‖CFC.sqrt C_n_inv y‖ := by
  have hsqrt : (CFC.sqrt C_n_inv).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg C_n_inv)
  have hsq : ‖CFC.sqrt C_n_inv y‖ ^ 2 = obsWeightedNormSq C_n_inv y := by
    rw [← real_inner_self_eq_norm_sq, hsqrt.inner_left_eq_inner_right, ← mul_apply_eq_comp,
      CFC.sqrt_mul_sqrt_self C_n_inv (ContinuousLinearMap.nonneg_iff_isPositive.mpr hPos),
      obsWeightedNormSq_apply]
  rw [obsWeightedNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

end ObservableCM

/-! ### Section 2: Parameter Cameron–Martin Space and Continuous Embedding -/

section ParameterCM
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

/-- The parameter Cameron–Martin Hilbert space associated with `C_pr : M →L[ℝ] M`. -/
abbrev CMParamSpace (C_pr : M →L[ℝ] M) : Type _ := ContinuousLinearMap.EnergySpace C_pr

/-- The canonical Cameron–Martin embedding `(C_pr.energyEmbedding)†` from `CMParamSpace C_pr`
into `M`. -/
def cmEmbedding (C_pr : M →L[ℝ] M) : CMParamSpace C_pr →L[ℝ] M :=
  (C_pr.energyEmbedding)†

/-- Definitional unfolding of `cmEmbedding`. -/
theorem cmEmbedding_def (C_pr : M →L[ℝ] M) :
    cmEmbedding C_pr = (C_pr.energyEmbedding)† := rfl

/-- The Hilbert adjoint of `cmEmbedding C_pr` is `C_pr.energyEmbedding`. -/
@[simp, grind =] theorem adjoint_cmEmbedding (C_pr : M →L[ℝ] M) :
    (cmEmbedding C_pr)† = C_pr.energyEmbedding :=
  ContinuousLinearMap.adjoint_adjoint C_pr.energyEmbedding

/-- Composing `cmEmbedding C_pr` with `C_pr.energyEmbedding` recovers `C_pr` when `0 ≤ C_pr`. -/
theorem cmEmbedding_energyEmbedding {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr) (x : M) :
    cmEmbedding C_pr (C_pr.energyEmbedding x) = C_pr x := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [cmEmbedding_def, ContinuousLinearMap.adjoint_inner_left, C_pr.inner_energyEmbedding hC x y,
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hC).inner_left_eq_inner_right]

/-- Operator factorization `cmEmbedding C_pr ∘L (cmEmbedding C_pr)† = C_pr` for `0 ≤ C_pr`. -/
theorem cmEmbedding_comp_adjoint {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr) :
    cmEmbedding C_pr ∘L (cmEmbedding C_pr)† = C_pr := by
  ext x; rw [ContinuousLinearMap.comp_apply, adjoint_cmEmbedding, cmEmbedding_energyEmbedding hC]

/-- Operator-norm continuity bound `‖cmEmbedding C_pr‖ ≤ Real.sqrt ‖C_pr‖`. -/
theorem opNorm_cmEmbedding_le {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr) :
    ‖cmEmbedding C_pr‖ ≤ Real.sqrt ‖C_pr‖ := by
  rw [cmEmbedding_def, ContinuousLinearMap.adjoint.norm_map]
  exact C_pr.opNorm_energyEmbedding_le hC

/-- Adjoint pairing identity `⟪cmEmbedding C_pr h, x⟫_ℝ = ⟪h, C_pr.energyEmbedding x⟫_ℝ`. -/
theorem inner_cmEmbedding_energyEmbedding (C_pr : M →L[ℝ] M) (h : CMParamSpace C_pr) (x : M) :
    ⟪cmEmbedding C_pr h, x⟫_ℝ = ⟪h, C_pr.energyEmbedding x⟫_ℝ := by
  rw [cmEmbedding_def]
  exact ContinuousLinearMap.adjoint_inner_left C_pr.energyEmbedding x h

/-- Injectivity of `cmEmbedding C_pr`. -/
theorem cmEmbedding_injective (C_pr : M →L[ℝ] M) :
    Function.Injective (cmEmbedding C_pr) := by
  rw [injective_iff_map_eq_zero]; intro h hh
  have horth : ∀ x : M, ⟪h, C_pr.energyEmbedding x⟫_ℝ = 0 := fun x ↦ by
    rw [← inner_cmEmbedding_energyEmbedding C_pr h x, hh, inner_zero_left]
  exact inner_self_eq_zero.mp <|
    C_pr.denseRange_energyEmbedding.induction_on (p := fun z : CMParamSpace C_pr ↦ ⟪h, z⟫_ℝ = 0)
      h (isClosed_eq (continuous_const.inner continuous_id) continuous_const) horth

end ParameterCM

/-! ### Section 3: Gaussian Prior, Data Misfit, and Bayesian Posterior -/

section GeneralPosterior
variable {M : Type*} [MeasurableSpace M]

/-- The Bayesian posterior normalization constant `z(y) = \int \exp(-\Phi(m))\,d\mu(m)`. -/
def posteriorPartition (μ : Measure M) (Φ : M → ℝ) : ℝ := ∫ m, Real.exp (-Φ m) ∂μ

/-- Definitional unfolding of `posteriorPartition`. -/
theorem posteriorPartition_def (μ : Measure M) (Φ : M → ℝ) :
    posteriorPartition μ Φ = ∫ m, Real.exp (-Φ m) ∂μ := rfl

/-- Identification of `posteriorPartition` with `ProbabilityTheory.gibbsPartition`. -/
theorem posteriorPartition_eq_gibbsPartition (μ : Measure M) (Φ : M → ℝ) :
    posteriorPartition μ Φ = ProbabilityTheory.gibbsPartition μ Φ :=
  (ProbabilityTheory.gibbsPartition_eq_integral μ Φ).symm

/-- The Bayesian posterior measure `\mu^y` defined as the Gibbs posterior relative to `μ`. -/
def posteriorMeasure (μ : Measure M) (Φ : M → ℝ) : Measure M :=
  ProbabilityTheory.gibbsPosterior μ Φ

/-- Definitional unfolding of `posteriorMeasure`. -/
theorem posteriorMeasure_def (μ : Measure M) (Φ : M → ℝ) :
    posteriorMeasure μ Φ = ProbabilityTheory.gibbsPosterior μ Φ := rfl

private lemma integrable_exp_neg_of_nonneg (μ : Measure M) [IsProbabilityMeasure μ]
    {Φ : M → ℝ} (hΦ : Measurable Φ) (hNonneg : ∀ m, 0 ≤ Φ m) :
    Integrable (fun m ↦ Real.exp (-Φ m)) μ :=
  Integrable.of_bound (Real.measurable_exp.comp hΦ.neg).aestronglyMeasurable 1
    (ae_of_all μ fun m ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (hNonneg m))

/-- Strict positivity of `posteriorPartition` for a probability prior and nonnegative `Φ`. -/
theorem posteriorPartition_pos (μ : Measure M) [IsProbabilityMeasure μ]
    {Φ : M → ℝ} (hΦ : Measurable Φ) (hNonneg : ∀ m, 0 ≤ Φ m) : 0 < posteriorPartition μ Φ :=
  posteriorPartition_eq_gibbsPartition μ Φ ▸
    ProbabilityTheory.gibbsPartition_pos (integrable_exp_neg_of_nonneg μ hΦ hNonneg)

/-- Upper bound `posteriorPartition μ Φ ≤ 1` for a probability prior and nonnegative `Φ`. -/
theorem posteriorPartition_le_one (μ : Measure M) [IsProbabilityMeasure μ]
    {Φ : M → ℝ} (hΦ : Measurable Φ) (hNonneg : ∀ m, 0 ≤ Φ m) : posteriorPartition μ Φ ≤ 1 := by
  rw [posteriorPartition_def]
  calc ∫ m, Real.exp (-Φ m) ∂μ
      ≤ ∫ m, (1 : ℝ) ∂μ := integral_mono (integrable_exp_neg_of_nonneg μ hΦ hNonneg)
        (integrable_const 1) fun m ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hNonneg m))
    _ = 1 := by simp

/-- The Bayesian posterior `posteriorMeasure μ Φ` is a probability measure. -/
theorem isProbabilityMeasure_posteriorMeasure (μ : Measure M) [IsProbabilityMeasure μ]
    {Φ : M → ℝ} (hΦ : Measurable Φ) (hNonneg : ∀ m, 0 ≤ Φ m) :
    IsProbabilityMeasure (posteriorMeasure μ Φ) :=
  posteriorMeasure_def μ Φ ▸ ProbabilityTheory.isProbabilityMeasure_gibbsPosterior
    (integrable_exp_neg_of_nonneg μ hΦ hNonneg)

/-- Radon–Nikodym density representation of `posteriorMeasure μ Φ` with respect to `μ`. -/
theorem posteriorMeasure_eq_smul_withDensity (μ : Measure M) {Φ : M → ℝ} (hΦ : Measurable Φ) :
    posteriorMeasure μ Φ =
      ENNReal.ofReal (posteriorPartition μ Φ)⁻¹ •
        μ.withDensity (fun m ↦ ENNReal.ofReal (Real.exp (-Φ m))) := by
  rw [posteriorMeasure_def, posteriorPartition_eq_gibbsPartition,
    ProbabilityTheory.gibbsPosterior_def, ProbabilityTheory.weightedGibbsPosterior_def]
  have hfn : (fun m : M ↦ ENNReal.ofReal
      (ProbabilityTheory.weightedGibbsDensity μ (fun _ ↦ 1) Φ m)) =
      ENNReal.ofReal (ProbabilityTheory.gibbsPartition μ Φ)⁻¹ •
        fun m : M ↦ ENNReal.ofReal (Real.exp (-Φ m)) := funext fun m ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, ProbabilityTheory.weightedGibbsDensity_apply,
      ProbabilityTheory.weightedGibbsLikelihood_apply, one_mul,
      ProbabilityTheory.gibbsPartition_def]
    exact ENNReal.ofReal_mul' (Real.exp_pos (-Φ m)).le
  rw [hfn]
  exact withDensity_smul (ENNReal.ofReal (ProbabilityTheory.gibbsPartition μ Φ)⁻¹)
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hΦ.neg))

end GeneralPosterior

section DataMisfit
variable {d_y : ℕ} {M : Type*}

/-- The quadratic Gaussian data misfit `\Phi^y(m) = \frac{1}{2} ‖y - G(m)‖_{C_n^{-1}}^2`. -/
def dataMisfit (C_n_inv : EuclideanSpace ℝ (Fin d_y) →L[ℝ] EuclideanSpace ℝ (Fin d_y))
    (G : M → EuclideanSpace ℝ (Fin d_y)) (y : EuclideanSpace ℝ (Fin d_y)) (m : M) : ℝ :=
  (1 / 2 : ℝ) * obsWeightedNormSq C_n_inv (y - G m)

/-- Definitional unfolding of `dataMisfit`. -/
theorem dataMisfit_def (C_n_inv : EuclideanSpace ℝ (Fin d_y) →L[ℝ] EuclideanSpace ℝ (Fin d_y))
    (G : M → EuclideanSpace ℝ (Fin d_y)) (y : EuclideanSpace ℝ (Fin d_y)) :
    dataMisfit C_n_inv G y = fun m ↦ (1 / 2 : ℝ) * obsWeightedNormSq C_n_inv (y - G m) := rfl

/-- Pointwise evaluation of `dataMisfit`. -/
@[simp, grind =] theorem dataMisfit_apply
    (C_n_inv : EuclideanSpace ℝ (Fin d_y) →L[ℝ] EuclideanSpace ℝ (Fin d_y))
    (G : M → EuclideanSpace ℝ (Fin d_y)) (y : EuclideanSpace ℝ (Fin d_y)) (m : M) :
    dataMisfit C_n_inv G y m = (1 / 2 : ℝ) * obsWeightedNormSq C_n_inv (y - G m) := rfl

/-- Nonnegativity of `dataMisfit` when `0 ≤ C_n_inv`. -/
theorem dataMisfit_nonneg {C_n_inv : EuclideanSpace ℝ (Fin d_y) →L[ℝ] EuclideanSpace ℝ (Fin d_y)}
    (hCn : 0 ≤ C_n_inv) (G : M → EuclideanSpace ℝ (Fin d_y))
    (y : EuclideanSpace ℝ (Fin d_y)) (m : M) : 0 ≤ dataMisfit C_n_inv G y m :=
  mul_nonneg (by positivity)
    (obsWeightedNormSq_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mp hCn) (y - G m))

end DataMisfit

section BayesianPosterior
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

/-- The centered Gaussian prior measure `mathcal{N}(0, C_pr)` on `M`. -/
def priorMeasure [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (C_pr : M →L[ℝ] M) : Measure M := ProbabilityTheory.hilbertGaussian 0 C_pr

/-- Definitional unfolding of `priorMeasure`. -/
theorem priorMeasure_def [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (C_pr : M →L[ℝ] M) : priorMeasure C_pr = ProbabilityTheory.hilbertGaussian 0 C_pr := rfl

/-- `priorMeasure C_pr` is a Gaussian Borel probability measure. -/
instance instIsGaussianPriorMeasure [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (C_pr : M →L[ℝ] M) : IsGaussian (priorMeasure C_pr) :=
  ProbabilityTheory.instIsGaussianHilbertGaussian 0 C_pr

/-- Standard orthonormal Hilbert basis of `ℓ²(ℕ, ℝ)`. -/
def l2StdBasis : HilbertBasis ℕ ℝ ℓ^2(ℕ, ℝ) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ^2(ℕ, ℝ))

/-- Canonical trace-class diagonal covariance operator on `ℓ²(ℕ, ℝ)` with eigenvalues
`2 ^ (-(n + 1))`. -/
def l2DiagCov : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) :=
  ProbabilityTheory.hilbertBasisDiagCLM l2StdBasis (fun n ↦ ((2 : ℝ)⁻¹) ^ (n + 1))

/-- The eigenvalue sequence of `l2DiagCov` belongs to `ℓ^∞(ℕ, ℝ)`. -/
theorem l2DiagCov_memℓp : Memℓp (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1)) ∞ :=
  memℓp_infty_iff.mpr ⟨1, by
    rintro _ ⟨n, rfl⟩; dsimp only
    rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)⟩

/-- Positivity of `l2DiagCov` on `ℓ²(ℕ, ℝ)`. -/
theorem l2DiagCov_isPositive : l2DiagCov.IsPositive :=
  ProbabilityTheory.isPositive_hilbertBasisDiagCLM l2StdBasis fun n ↦ by positivity

/-- Trace-class membership of `l2DiagCov` on `ℓ²(ℕ, ℝ)`. -/
theorem l2DiagCov_mem_traceClass :
    l2DiagCov ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule :=
  ProbabilityTheory.hilbertBasisDiagCLM_mem_traceClass l2StdBasis <|
    ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
      (2 : ℝ)⁻¹).congr fun n ↦ by rw [abs_of_pos (by positivity)]; ring

/-- Inner product of `l2StdBasis n` with `x : ℓ²(ℕ, ℝ)` equals the `n`-th coordinate `x n`. -/
theorem l2StdBasis_inner (x : ℓ^2(ℕ, ℝ)) (n : ℕ) : ⟪l2StdBasis n, x⟫_ℝ = x n :=
  (l2StdBasis.repr_apply_apply x n).symm

/-- Exact characterization of `Set.range (cmEmbedding l2DiagCov)` on `ℓ²(ℕ, ℝ)` as
`{x | Summable fun n ↦ 2 ^ (n + 1) * (x n) ^ 2}`. -/
theorem range_cmEmbedding_l2Diag_eq :
    Set.range (cmEmbedding l2DiagCov) =
      {x : ℓ^2(ℕ, ℝ) | Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (x n) ^ 2} := by
  let lam : ℕ → ℝ := fun n ↦ ((2 : ℝ)⁻¹) ^ (n + 1)
  have hC : 0 ≤ l2DiagCov := ContinuousLinearMap.nonneg_iff_isPositive.mpr l2DiagCov_isPositive
  let φ : ℕ → CMParamSpace l2DiagCov := fun n ↦
    (√(lam n))⁻¹ • l2DiagCov.energyEmbedding (l2StdBasis n)
  have hφ_inner (i j : ℕ) : ⟪φ i, φ j⟫_ℝ = if i = j then 1 else 0 := by
    dsimp only [φ]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, l2DiagCov.inner_energyEmbedding hC,
      l2DiagCov, ProbabilityTheory.hilbertBasisDiagCLM_apply_basis l2StdBasis l2DiagCov_memℓp j,
      inner_smul_right]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr fun hne ↦ False.elim (hne rfl),
        real_inner_self_eq_norm_sq, l2StdBasis.orthonormal.1 i, one_pow, mul_one]
      have hs : √(lam i) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      calc (√(lam i))⁻¹ * ((√(lam i))⁻¹ * lam i)
          = (√(lam i))⁻¹ * ((√(lam i))⁻¹ * (√(lam i) * √(lam i))) := by
            rw [Real.mul_self_sqrt (by positivity)]
        _ = ((√(lam i))⁻¹ * √(lam i)) * ((√(lam i))⁻¹ * √(lam i)) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hs, mul_one]
    · rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (hij heq),
        l2StdBasis.orthonormal.2 hij, mul_zero, mul_zero, mul_zero]
  have hcoord (h : CMParamSpace l2DiagCov) (n : ℕ) :
      ⟪φ n, h⟫_ℝ = (√(lam n))⁻¹ * ((cmEmbedding l2DiagCov h : ℓ^2(ℕ, ℝ)) n) := by
    have h1 : ⟪l2DiagCov.energyEmbedding (l2StdBasis n), h⟫_ℝ =
        ((cmEmbedding l2DiagCov h : ℓ^2(ℕ, ℝ)) n) := by
      calc ⟪l2DiagCov.energyEmbedding (l2StdBasis n), h⟫_ℝ
          = ⟪h, l2DiagCov.energyEmbedding (l2StdBasis n)⟫_ℝ :=
              real_inner_comm h (l2DiagCov.energyEmbedding (l2StdBasis n))
        _ = ⟪cmEmbedding l2DiagCov h, l2StdBasis n⟫_ℝ :=
            (inner_cmEmbedding_energyEmbedding l2DiagCov h (l2StdBasis n)).symm
        _ = ⟪l2StdBasis n, cmEmbedding l2DiagCov h⟫_ℝ :=
            real_inner_comm (l2StdBasis n) (cmEmbedding l2DiagCov h)
        _ = ((cmEmbedding l2DiagCov h : ℓ^2(ℕ, ℝ)) n) :=
            l2StdBasis_inner (cmEmbedding l2DiagCov h) n
    dsimp only [φ]
    rw [inner_smul_left, RCLike.conj_to_real, h1]
  have hortho_finset : ∀ (s : Finset ℕ) (a : ℕ → ℝ),
      ‖∑ n ∈ s, a n • φ n‖ ^ 2 = ∑ n ∈ s, a n ^ 2 := by
    intro s a
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [inner_sum]
    have hterm (m : ℕ) : ⟪a k • φ k, a m • φ m⟫_ℝ = if k = m then a k ^ 2 else 0 := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hφ_inner k m]
      split_ifs with hkm
      · subst hkm; ring
      · ring
    simp_rw [hterm, Finset.sum_ite_eq]; exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hk)
  ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]; constructor
  · rintro ⟨h, rfl⟩
    have hsum_inner : Summable fun n : ℕ ↦ ⟪φ n, h⟫_ℝ ^ 2 := by
      refine summable_of_sum_le (c := ‖h‖ ^ 2) (fun n ↦ sq_nonneg _) fun s ↦ ?_
      let vs : CMParamSpace l2DiagCov := ∑ n ∈ s, ⟪φ n, h⟫_ℝ • φ n
      have hvh : ⟪vs, h⟫_ℝ = ∑ n ∈ s, ⟪φ n, h⟫_ℝ ^ 2 := by
        dsimp only [vs]; rw [sum_inner]
        refine Finset.sum_congr rfl fun n _hn ↦ ?_
        rw [inner_smul_left, RCLike.conj_to_real, sq]
      have hcs : (⟪vs, h⟫_ℝ) ^ 2 ≤ ‖vs‖ ^ 2 * ‖h‖ ^ 2 := by
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm vs h) 2
      rw [hvh, hortho_finset s (fun n ↦ ⟪φ n, h⟫_ℝ)] at hcs
      nlinarith [Finset.sum_nonneg fun n (_hn : n ∈ s) ↦ sq_nonneg ⟪φ n, h⟫_ℝ, sq_nonneg ‖h‖]
    refine hsum_inner.congr fun n ↦ ?_
    rw [hcoord h n]
    calc ((√(lam n))⁻¹ * ((cmEmbedding l2DiagCov h : ℓ^2(ℕ, ℝ)) n)) ^ 2
        = ((√(lam n)) ^ 2)⁻¹ * ((cmEmbedding l2DiagCov h : ℓ^2(ℕ, ℝ)) n) ^ 2 := by ring
      _ = (lam n)⁻¹ * ((cmEmbedding l2DiagCov h : ℓ^2(ℕ, ℝ)) n) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
      _ = (2 : ℝ) ^ (n + 1) * ((cmEmbedding l2DiagCov h : ℓ^2(ℕ, ℝ)) n) ^ 2 := by
          simp only [lam, inv_pow, inv_inv]
  · intro hx
    let c : ℕ → ℝ := fun n ↦ (√(lam n))⁻¹ * x n
    have hc_sq : Summable fun n : ℕ ↦ c n ^ 2 := hx.congr fun n ↦ by
      dsimp only [c]; rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
      simp only [lam, inv_pow, inv_inv]
    let S : ℕ → CMParamSpace l2DiagCov := fun N ↦ ∑ n ∈ Finset.range N, c n • φ n
    have hcauchy : CauchySeq S := by
      rw [Metric.cauchySeq_iff']; intro ε hε
      obtain ⟨N₀, hN₀⟩ :=
        (Metric.tendsto_atTop.mp hc_sq.tendsto_sum_tsum_nat) (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N₀, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, show S n - S N₀ = ∑ k ∈ Finset.Ico N₀ n, c k • φ k from
        (Finset.sum_Ico_eq_sub (fun k ↦ c k • φ k) hn).symm]
      have hsq : ‖∑ k ∈ Finset.Ico N₀ n, c k • φ k‖ ^ 2 = ∑ k ∈ Finset.Ico N₀ n, c k ^ 2 :=
        hortho_finset (Finset.Ico N₀ n) c
      have hsum_sub :
          (∑ k ∈ Finset.Ico N₀ n, c k ^ 2) =
            (∑ k ∈ Finset.range n, c k ^ 2) - ∑ k ∈ Finset.range N₀, c k ^ 2 :=
        Finset.sum_Ico_eq_sub _ hn
      have hle_tsum : ∑ k ∈ Finset.range n, c k ^ 2 ≤ ∑' i : ℕ, c i ^ 2 :=
        hc_sq.sum_le_tsum (Finset.range n) fun _ _ ↦ sq_nonneg _
      have hN0 : ∑' i : ℕ, c i ^ 2 - ∑ k ∈ Finset.range N₀, c k ^ 2 < ε ^ 2 := by
        have hdist := abs_lt.mp (by simpa only [Real.dist_eq] using hN₀ N₀ le_rfl)
        linarith
      have hbd : ∑ k ∈ Finset.Ico N₀ n, c k ^ 2 < ε ^ 2 := by
        rw [hsum_sub]; linarith
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (hsq ▸ hbd)
    obtain ⟨h, hh⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨h, lp.ext <| funext fun m ↦ ?_⟩
    have hm_inner : ⟪φ m, h⟫_ℝ = c m := by
      have hcont : Tendsto (fun N : ℕ ↦ ⟪φ m, S N⟫_ℝ) atTop (𝓝 ⟪φ m, h⟫_ℝ) :=
        ((continuous_const.inner continuous_id : Continuous fun z : CMParamSpace l2DiagCov ↦
          ⟪φ m, z⟫_ℝ).tendsto h).comp hh
      have hev : ∀ᶠ N : ℕ in atTop, ⟪φ m, S N⟫_ℝ = c m := by
        filter_upwards [eventually_ge_atTop (m + 1)] with N hN
        dsimp only [S]
        rw [inner_sum]
        have hterm (k : ℕ) : ⟪φ m, c k • φ k⟫_ℝ = if m = k then c m else 0 := by
          rw [inner_smul_right, hφ_inner m k]
          split_ifs with hmk
          · subst hmk; ring
          · ring
        simp_rw [hterm, Finset.sum_ite_eq]
        exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr hN))
      exact tendsto_nhds_unique hcont (tendsto_const_nhds.congr' (hev.mono fun _ hx ↦ hx.symm))
    rw [hcoord h m] at hm_inner
    have hs : √(lam m) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    exact mul_left_cancel₀ (inv_ne_zero hs) hm_inner

/-- On `ℓ²(ℕ, ℝ)` with diagonal covariance `2 ^ (-(n + 1))`, the Cameron–Martin subspace has
`priorMeasure`-measure zero. -/
theorem cameronMartin_set_measure_zero :
    let mL2 : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have hBorel : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have hSep : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    priorMeasure l2DiagCov (Set.range (cmEmbedding l2DiagCov)) = 0 := by
  intro mL2 hBorel hSep; rw [range_cmEmbedding_l2Diag_eq, priorMeasure_def]
  have hcov : ProbabilityTheory.centeredCovarianceOperator
      (ProbabilityTheory.hilbertGaussian 0 l2DiagCov) = l2DiagCov :=
    ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian 0
      l2DiagCov_isPositive l2DiagCov_mem_traceClass
  have heig (n : ℕ) : ProbabilityTheory.centeredCovarianceOperator
      (ProbabilityTheory.hilbertGaussian 0 l2DiagCov) (l2StdBasis n) =
      (((2 : ℝ)⁻¹) ^ (n + 1)) • l2StdBasis n := by
    rw [hcov]; exact ProbabilityTheory.hilbertBasisDiagCLM_apply_basis l2StdBasis l2DiagCov_memℓp n
  have hnull := ProbabilityTheory.IsGaussian.measure_summable_inv_mul_inner_sq_eq_zero
    (ProbabilityTheory.integral_id_hilbertGaussian 0 l2DiagCov)
    l2StdBasis.orthonormal (fun n ↦ by positivity) heig
  refine hnull.symm ▸ congrArg (ProbabilityTheory.hilbertGaussian 0 l2DiagCov)
    (Set.ext fun x ↦ summable_congr fun n ↦ ?_)
  rw [← l2StdBasis_inner x n, real_inner_comm (l2StdBasis n) x, inv_pow, inv_inv]

end BayesianPosterior

end Papers.arxiv_2403_08220

end
