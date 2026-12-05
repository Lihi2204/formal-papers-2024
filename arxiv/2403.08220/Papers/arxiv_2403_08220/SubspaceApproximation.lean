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

public import Papers.arxiv_2403_08220.GaussianSobolev
public import Papers.arxiv_2403_08220.ReducedBasis

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Reduced-Basis `H¹_μ` Loss, Surrogate Misfit Error, and Optimal Reduced Mapping

Formalization of the reduced-basis `H¹_μ` loss decomposition (`sec_04.tex:58-60`) and the first
part of Section 4.5 (`subsec:error`) and Appendix C (`app:proof_error`) of Cao,
O'Leary-Roseberry, and Ghattas (`arXiv:2403.08220v2`):
1. Exact Pythagorean decomposition of the `H¹_μ` operator learning objective for reduced-basis
   DINO surrogates (`obsHSNormSq_sub_rbDINOStochDeriv`,
   `h1OperatorLoss_rbDINO_eq_reduced_add_const`).
2. Surrogate data-misfit error, stage-2 delayed-acceptance log-ratio identity, and the repaired
   `L¹_{μ^y}` posterior misfit error bound (`misfitError`, `misfitError_eq_obsWeightedInner`,
   `abs_misfitError_le`, `log_daStageTwoRatio_eq_misfitError_sub`, `misfitError_L1_posterior_le`,
   `misfitError_L1_posterior_le_inv_partition`).
3. Optimal reduced mapping, `L²_μ`-contraction, exact `L²_μ`-optimality, and standard-normal
   change of variables (`optimalReducedMap`, `optimalReducedMap_comp_proj`,
   `optimalReducedMap_obsWeightedInner`, `optimalReducedMap_memLp`,
   `optimalReducedMap_l2_contraction`, `optimalReducedMap_l2_optimality`,
   `nn_error_change_of_variables`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProduct NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2403_08220

local notation:max "Eucl " r:max => EuclideanSpace ℝ (Fin r)
local notation:max "StdGauss " r:max => ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin r))

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma adjoint_eq_of_isSelfAdjoint {T : E →L[ℝ] E} (h : IsSelfAdjoint T) :
    ContinuousLinearMap.adjoint T = T := ContinuousLinearMap.star_eq_adjoint T ▸ h

private def cfcSqrtCLM (T : E →L[ℝ] E) : E →L[ℝ] E := CFC.sqrt T

private lemma isPositive_cfcSqrtCLM (T : E →L[ℝ] E) : (cfcSqrtCLM T).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)

private lemma cfcSqrtCLM_comp_self {T : E →L[ℝ] E} (hT : T.IsPositive) :
    cfcSqrtCLM T ∘L cfcSqrtCLM T = T := by
  rw [cfcSqrtCLM, ← ContinuousLinearMap.mul_def]
  exact CFC.sqrt_mul_sqrt_self T (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)

variable {d_y : ℕ}
local notation "Y_obs" => Eucl d_y

private lemma norm_cfcSqrtCLM_eq_obsWeightedNorm {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) (y : Y_obs) :
    ‖cfcSqrtCLM C_n_inv y‖ = obsWeightedNorm C_n_inv y := by
  have hsq : ‖cfcSqrtCLM C_n_inv y‖ ^ 2 = obsWeightedNormSq C_n_inv y := by
    rw [← real_inner_self_eq_norm_sq, (isPositive_cfcSqrtCLM C_n_inv).inner_left_eq_inner_right,
      ← ContinuousLinearMap.comp_apply, cfcSqrtCLM_comp_self hCn, obsWeightedNormSq_apply]
  rw [obsWeightedNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma memLp_obsWeightedNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive) {f : α → Y_obs} (hf : MemLp f 2 μ) :
    MemLp (fun x ↦ obsWeightedNorm C_n_inv (f x)) 2 μ :=
  ((cfcSqrtCLM C_n_inv).comp_memLp' hf).norm.ae_eq
    (ae_of_all μ fun x ↦ norm_cfcSqrtCLM_eq_obsWeightedNorm hCn (f x))

private lemma integrable_obsWeightedNormSq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive) {f : α → Y_obs} (hf : MemLp f 2 μ) :
    Integrable (fun x ↦ obsWeightedNormSq C_n_inv (f x)) μ :=
  (memLp_obsWeightedNorm hCn hf).integrable_sq.congr
    (ae_of_all μ fun x ↦ sq_obsWeightedNorm hCn (f x))

end Helpers

/-! ### Part 1: Reduced-Basis DINO `H¹_μ` Loss Reduction (`sec_04.tex:58-60`) -/

section ReducedBasisH1Loss

variable {d_y : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
local notation "Y_obs" => Eucl d_y

private lemma adjoint_obsBasisAdjoint_comp_single {C_pr : M →L[ℝ] M} {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hSa : IsSelfAdjoint C_n_inv) (v : Fin d_y → Y_obs) (L : CMParamSpace C_pr →L[ℝ] Y_obs)
    (j : Fin d_y) :
    ((obsBasisAdjoint C_n_inv v ∘L L)†) (EuclideanSpace.single j (1 : ℝ)) =
      stochasticAdjoint C_pr C_n_inv L (v j) := by
  rw [obsBasisAdjoint_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, adjoint_eq_of_isSelfAdjoint hSa]
  simp only [ContinuousLinearMap.comp_apply, obsBasisOp_single, one_smul, stochasticAdjoint_apply]

private lemma sum_norm_sq_adjoint_single_eq_hsNormSq {r : ℕ} (K : Eucl r →L[ℝ] Y_obs) :
    ∑ j : Fin d_y, ‖(K†) (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 = K.hilbertSchmidtNorm ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin d_y) ℝ
  have hK : (K†).IsHilbertSchmidt := ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _
  rw [← ContinuousLinearMap.hilbertSchmidtNorm_adjoint K,
    ← hK.tsum_norm_sq_apply e.toHilbertBasis, tsum_fintype]
  exact Finset.sum_congr rfl fun j _ ↦ by
    congr 2; ext i; simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

/-- Pointwise Pythagorean decomposition of the observable-weighted Hilbert–Schmidt derivative
error for a reduced-basis DINO surrogate (`sec_04.tex:58-60`), separating the reduced Jacobian
mismatch from the neural-network-independent complementary projection term. -/
theorem obsHSNormSq_sub_rbDINOStochDeriv {C_pr : M →L[ℝ] M} {r : ℕ}
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    {v : Fin d_y → Y_obs} (hv : IsObsONB C_n_inv v)
    {ψ : Fin r → CMParamSpace C_pr} (hψ : Orthonormal ℝ ψ)
    (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (JfNN : Eucl r → Eucl r →L[ℝ] Y_obs)
    (E_r : M →L[ℝ] Eucl r) (m : M) :
    obsHSNormSq C_pr C_n_inv (DG m - rbDINOStochDeriv v JfNN ψ E_r m) =
      (reducedJacobian C_n_inv v DG ψ m - JfNN (E_r m)).hilbertSchmidtNorm ^ 2 +
        obsHSNormSq C_pr C_n_inv (DG m ∘L (1 - paramProjCM ψ)) := by
  have hSa := hCn.isSelfAdjoint
  have hv' := (isObsONB_iff C_n_inv v).mp hv
  rw [obsHSNormSq_eq_sum_yONB C_pr hCn _ hv', obsHSNormSq_eq_sum_yONB C_pr hCn _ hv',
    ← sum_norm_sq_adjoint_single_eq_hsNormSq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← adjoint_obsBasisAdjoint_comp_single hSa v (DG m - rbDINOStochDeriv v JfNN ψ E_r m) j,
    rbDINOStochDeriv_def,
    norm_sq_adjoint_obsBasisAdjoint_comp_derivDiff hv hψ (DG m) (JfNN (E_r m)),
    reducedJacobian_def, adjoint_obsBasisAdjoint_comp_single hSa v (DG m) j]
  congr 2
  rw [stochasticAdjoint_apply, stochasticAdjoint_apply, ContinuousLinearMap.adjoint_comp,
    map_sub, ContinuousLinearMap.adjoint_one,
    adjoint_eq_of_isSelfAdjoint (isSelfAdjoint_paramProjCM ψ), ContinuousLinearMap.comp_apply]

/-- **Reduced-basis `H¹_μ` operator learning loss decomposition (`sec_04.tex:58-60`)**:
for any positive `C_n_inv`, observable ONB `v`, and Cameron–Martin orthonormal family `ψ`,
`h1OperatorLoss` splits exactly into the reduced finite-dimensional DINO loss plus a constant
complementary-derivative term independent of `fNN` and `JfNN`. -/
theorem h1OperatorLoss_rbDINO_eq_reduced_add_const [MeasurableSpace M]
    (μ : Measure M) {C_pr : M →L[ℝ] M} {r : ℕ}
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    {v : Fin d_y → Y_obs} (hv : IsObsONB C_n_inv v)
    {ψ : Fin r → CMParamSpace C_pr} (hψ : Orthonormal ℝ ψ)
    (G : M → Y_obs) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs)
    (fNN : Eucl r → Y_obs) (JfNN : Eucl r → Eucl r →L[ℝ] Y_obs) (E_r : M →L[ℝ] Eucl r)
    (hInt1 : Integrable (fun m ↦
      (reducedJacobian C_n_inv v DG ψ m - JfNN (E_r m)).hilbertSchmidtNorm ^ 2) μ)
    (hInt2 : Integrable (fun m ↦
      obsHSNormSq C_pr C_n_inv (DG m ∘L (1 - paramProjCM ψ))) μ) :
    h1OperatorLoss μ C_pr C_n_inv G (rbDINO v fNN E_r) DG (rbDINOStochDeriv v JfNN ψ E_r) =
      (1 / 2 : ℝ) *
        ((∫ m, ‖obsBasisAdjoint C_n_inv v (G m) - fNN (E_r m)‖ ^ 2 ∂μ) +
          ∫ m, (reducedJacobian C_n_inv v DG ψ m - JfNN (E_r m)).hilbertSchmidtNorm ^ 2 ∂μ) +
        (1 / 2 : ℝ) * h1DerivNormSq μ C_pr C_n_inv (fun m ↦ DG m ∘L (1 - paramProjCM ψ)) := by
  have hl2 : l2PriorNormSq μ C_n_inv (fun m ↦ G m - rbDINO v fNN E_r m) =
      ∫ m, ‖obsBasisAdjoint C_n_inv v (G m) - fNN (E_r m)‖ ^ 2 ∂μ := by
    rw [l2PriorNormSq_def]
    refine integral_congr_ae (ae_of_all μ fun m ↦ ?_)
    dsimp only
    rw [obsWeightedNormSq_eq_norm_obsBasisAdjoint hv, rbDINO_apply, map_sub,
      ← ContinuousLinearMap.comp_apply (obsBasisAdjoint C_n_inv v) (obsBasisOp v),
      obsBasisAdjoint_comp_obsBasisOp hv, one_apply_eq_self]
  have hd : h1DerivNormSq μ C_pr C_n_inv (fun m ↦ DG m - rbDINOStochDeriv v JfNN ψ E_r m) =
      (∫ m, (reducedJacobian C_n_inv v DG ψ m - JfNN (E_r m)).hilbertSchmidtNorm ^ 2 ∂μ) +
        h1DerivNormSq μ C_pr C_n_inv (fun m ↦ DG m ∘L (1 - paramProjCM ψ)) := by
    rw [h1DerivNormSq_def, h1DerivNormSq_def]
    simp_rw [obsHSNormSq_sub_rbDINOStochDeriv hCn hv hψ DG JfNN E_r]
    exact integral_add hInt1 hInt2
  rw [h1OperatorLoss_def, h1PriorNormSq_def, hl2, hd]; ring

end ReducedBasisH1Loss

/-! ### Part 2: Surrogate Misfit `L¹_{μ^y}` Error Bound (`eq:error_misfit`) -/

section MisfitError

variable {d_y : ℕ} {M : Type*}
local notation "Y_obs" => Eucl d_y

/-- Pointwise surrogate data-misfit error `E_misfit(m) = Φ^y(m) - Φ̃^y(m)` (`sec_04.tex:214`). -/
def misfitError (C_n_inv : Y_obs →L[ℝ] Y_obs) (G G_tilde : M → Y_obs) (y : Y_obs) (m : M) : ℝ :=
  dataMisfit C_n_inv G y m - dataMisfit C_n_inv G_tilde y m

/-- Definitional unfolding of `misfitError`. -/
theorem misfitError_def (C_n_inv : Y_obs →L[ℝ] Y_obs) (G G_tilde : M → Y_obs) (y : Y_obs) :
    misfitError C_n_inv G G_tilde y =
      fun m ↦ dataMisfit C_n_inv G y m - dataMisfit C_n_inv G_tilde y m := by rfl

/-- Pointwise evaluation of `misfitError`. -/
@[simp, grind =] theorem misfitError_apply (C_n_inv : Y_obs →L[ℝ] Y_obs) (G G_tilde : M → Y_obs)
    (y : Y_obs) (m : M) :
    misfitError C_n_inv G G_tilde y m =
      dataMisfit C_n_inv G y m - dataMisfit C_n_inv G_tilde y m := by rfl

/-- Polarization identity for the quadratic surrogate data-misfit error. -/
theorem misfitError_eq_obsWeightedInner {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hSa : IsSelfAdjoint C_n_inv) (G G_tilde : M → Y_obs) (y : Y_obs) (m : M) :
    misfitError C_n_inv G G_tilde y m =
      obsWeightedInner C_n_inv ((1 / 2 : ℝ) • (G m + G_tilde m) - y) (G m - G_tilde m) := by
  have h1 := obsWeightedInner_comm hSa (G m) (G_tilde m)
  have h2 := obsWeightedInner_comm hSa y (G m)
  have h3 := obsWeightedInner_comm hSa y (G_tilde m)
  rw [misfitError_apply, dataMisfit_apply, dataMisfit_apply, obsWeightedNormSq_def,
    obsWeightedNormSq_def]
  simp only [obsWeightedInner_apply, map_sub, inner_sub_left, inner_sub_right,
    inner_add_left, real_inner_smul_left] at h1 h2 h3 ⊢
  linarith

/-- Pointwise Cauchy–Schwarz upper bound on `|misfitError|`. -/
theorem abs_misfitError_le {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    (G G_tilde : M → Y_obs) (y : Y_obs) (m : M) :
    |misfitError C_n_inv G G_tilde y m| ≤
      obsWeightedNorm C_n_inv ((1 / 2 : ℝ) • (G m + G_tilde m) - y) *
        obsWeightedNorm C_n_inv (G m - G_tilde m) := by
  rw [misfitError_eq_obsWeightedInner hCn.isSelfAdjoint]; exact abs_obsWeightedInner_le hCn _ _

/-- Stage-2 delayed-acceptance log-ratio identity (`sec_04.tex:214`):
`log (exp(-Φ̃(m₁)) exp(-Φ(m₂)) / (exp(-Φ̃(m₂)) exp(-Φ(m₁)))) = E_misfit(m₁) - E_misfit(m₂)`. -/
theorem log_daStageTwoRatio_eq_misfitError_sub (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (G G_tilde : M → Y_obs) (y : Y_obs) (m₁ m₂ : M) :
    Real.log (Real.exp (-dataMisfit C_n_inv G_tilde y m₁) *
        Real.exp (-dataMisfit C_n_inv G y m₂) /
        (Real.exp (-dataMisfit C_n_inv G_tilde y m₂) *
          Real.exp (-dataMisfit C_n_inv G y m₁))) =
      misfitError C_n_inv G G_tilde y m₁ - misfitError C_n_inv G G_tilde y m₂ := by
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, Real.log_exp,
    misfitError_apply, misfitError_apply]; ring

private lemma measurable_dataMisfit [MeasurableSpace M] (C_n_inv : Y_obs →L[ℝ] Y_obs)
    {G : M → Y_obs} (hG : Measurable G) (y : Y_obs) : Measurable (dataMisfit C_n_inv G y) :=
  (continuous_const.mul ((continuous_const.sub continuous_id).inner
    (C_n_inv.continuous.comp (continuous_const.sub continuous_id)))).measurable.comp hG

private lemma eLpNorm_exp_neg_le_one [MeasurableSpace M] (μ : Measure M) {Φ : M → ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_nn : ∀ m, 0 ≤ Φ m) :
    eLpNorm (fun m ↦ Real.exp (-Φ m)) ∞ μ ≤ 1 := by
  have hmeas : AEStronglyMeasurable (fun m ↦ Real.exp (-Φ m)) μ :=
    (by fun_prop : Measurable fun m ↦ Real.exp (-Φ m)).aestronglyMeasurable
  simpa using eLpNorm_le_of_ae_bound (p := ∞) (C := 1) hmeas (ae_of_all μ fun m ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hΦ_nn m)))

/-- **Repaired posterior `L¹_{μ^y}` surrogate misfit error bound (`eq:error_misfit`,
`appendix.tex:50-54`)**: including the posterior partition factor `(posteriorPartition μ Φ)⁻¹` and
evaluating the `L^∞_μ` likelihood factor at the true misfit `Φ = dataMisfit C_n_inv G y`. -/
theorem misfitError_L1_posterior_le [MeasurableSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    {G G_tilde : M → Y_obs} (hG_meas : Measurable G) (hGt_meas : Measurable G_tilde)
    (hG : MemLp G 2 μ) (hGt : MemLp G_tilde 2 μ) (y : Y_obs) :
    let Φ := dataMisfit C_n_inv G y
    ∫ m, |misfitError C_n_inv G G_tilde y m| ∂(posteriorMeasure μ Φ) ≤
      (posteriorPartition μ Φ)⁻¹ *
        (eLpNorm (fun m ↦ Real.exp (-Φ m)) ∞ μ).toReal *
        l2PriorNorm μ C_n_inv (fun m ↦ (1 / 2 : ℝ) • (G m + G_tilde m) - y) *
        l2PriorNorm μ C_n_inv (fun m ↦ G m - G_tilde m) := by
  intro Φ
  have hΦ_meas : Measurable Φ := measurable_dataMisfit C_n_inv hG_meas y
  have hΦ_nn (m : M) : 0 ≤ Φ m :=
    dataMisfit_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr hCn) G y m
  have hZ_pos : 0 < posteriorPartition μ Φ := posteriorPartition_pos μ hΦ_meas hΦ_nn
  have hM_ne_top : eLpNorm (fun m ↦ Real.exp (-Φ m)) ∞ μ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (eLpNorm_exp_neg_le_one μ hΦ_meas hΦ_nn)
  have hae_exp : ∀ᵐ m ∂μ, Real.exp (-Φ m) ≤ (eLpNorm (fun m ↦ Real.exp (-Φ m)) ∞ μ).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun m ↦ Real.exp (-Φ m)) (μ := μ)] with m hm
    have hm1 : ‖Real.exp (-Φ m)‖ₑ ≤ eLpNorm (fun m ↦ Real.exp (-Φ m)) ∞ μ := by
      rwa [eLpNorm_exponent_top]
      exact (Real.measurable_exp.comp hΦ_meas.neg).aestronglyMeasurable
    exact (ENNReal.ofReal_le_iff_le_toReal hM_ne_top).mp
      (by simpa [Real.eNorm_eq_ofReal (Real.exp_pos _).le] using hm1)
  let u : M → ℝ := fun m ↦ obsWeightedNorm C_n_inv ((1 / 2 : ℝ) • (G m + G_tilde m) - y)
  let w : M → ℝ := fun m ↦ obsWeightedNorm C_n_inv (G m - G_tilde m)
  have hu_lp : MemLp u 2 μ :=
    memLp_obsWeightedNorm hCn (((hG.add hGt).const_smul (1 / 2 : ℝ)).sub (memLp_const y))
  have hw_lp : MemLp w 2 μ := memLp_obsWeightedNorm hCn (hG.sub hGt)
  have huw_int : Integrable (fun m ↦ u m * w m) μ := hu_lp.integrable_mul hw_lp
  have hlhs_int : Integrable (fun m ↦ Real.exp (-Φ m) * |misfitError C_n_inv G G_tilde y m|) μ := by
    refine huw_int.mono' ((Real.measurable_exp.comp hΦ_meas.neg).mul
      (continuous_abs.measurable.comp ((measurable_dataMisfit C_n_inv hG_meas y).sub
        (measurable_dataMisfit C_n_inv hGt_meas y)))).aestronglyMeasurable (ae_of_all μ fun m ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hΦ_nn m)))
      (abs_misfitError_le hCn G G_tilde y m) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hdens_meas : Measurable (fun m ↦ ENNReal.ofReal (Real.exp (-Φ m))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hΦ_meas.neg)
  have hrew : ∫ m, |misfitError C_n_inv G G_tilde y m| ∂(posteriorMeasure μ Φ) =
      (posteriorPartition μ Φ)⁻¹ *
        ∫ m, Real.exp (-Φ m) * |misfitError C_n_inv G G_tilde y m| ∂μ := by
    rw [posteriorMeasure_eq_smul_withDensity μ hΦ_meas, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_pos.mpr hZ_pos).le, smul_eq_mul,
      integral_withDensity_eq_integral_toReal_smul hdens_meas
        (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1; exact integral_congr_ae (ae_of_all μ fun m ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul])
  have hcs : ∫ m, u m * w m ∂μ ≤
      l2PriorNorm μ C_n_inv (fun m ↦ (1 / 2 : ℝ) • (G m + G_tilde m) - y) *
        l2PriorNorm μ C_n_inv (fun m ↦ G m - G_tilde m) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (l2PriorNorm_nonneg _ _ _) (l2PriorNorm_nonneg _ _ _))
    rw [mul_pow, sq_l2PriorNorm μ hCn, sq_l2PriorNorm μ hCn, l2PriorNormSq_def, l2PriorNormSq_def]
    simpa only [u, w, sq_obsWeightedNorm hCn] using
      TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu_lp hw_lp
  have hint_le : ∫ m, Real.exp (-Φ m) * |misfitError C_n_inv G G_tilde y m| ∂μ ≤
      (eLpNorm (fun m ↦ Real.exp (-Φ m)) ∞ μ).toReal * ∫ m, u m * w m ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae hlhs_int (huw_int.const_mul _) (hae_exp.mono fun m hm ↦
      mul_le_mul hm (abs_misfitError_le hCn G G_tilde y m) (abs_nonneg _) ENNReal.toReal_nonneg)
  calc ∫ m, |misfitError C_n_inv G G_tilde y m| ∂(posteriorMeasure μ Φ)
      = (posteriorPartition μ Φ)⁻¹ *
          ∫ m, Real.exp (-Φ m) * |misfitError C_n_inv G G_tilde y m| ∂μ := hrew
    _ ≤ (posteriorPartition μ Φ)⁻¹ *
          ((eLpNorm (fun m ↦ Real.exp (-Φ m)) ∞ μ).toReal *
            (l2PriorNorm μ C_n_inv (fun m ↦ (1 / 2 : ℝ) • (G m + G_tilde m) - y) *
              l2PriorNorm μ C_n_inv (fun m ↦ G m - G_tilde m))) :=
        mul_le_mul_of_nonneg_left
          (hint_le.trans (mul_le_mul_of_nonneg_left hcs ENNReal.toReal_nonneg))
          (inv_pos.mpr hZ_pos).le
    _ = _ := by ring

/-- Simplified corollary of `misfitError_L1_posterior_le` using `‖exp(-Φ)‖_{L^∞_μ} ≤ 1`. -/
theorem misfitError_L1_posterior_le_inv_partition [MeasurableSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ]
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    {G G_tilde : M → Y_obs} (hG_meas : Measurable G) (hGt_meas : Measurable G_tilde)
    (hG : MemLp G 2 μ) (hGt : MemLp G_tilde 2 μ) (y : Y_obs) :
    let Φ := dataMisfit C_n_inv G y
    ∫ m, |misfitError C_n_inv G G_tilde y m| ∂(posteriorMeasure μ Φ) ≤
      (posteriorPartition μ Φ)⁻¹ *
        l2PriorNorm μ C_n_inv (fun m ↦ (1 / 2 : ℝ) • (G m + G_tilde m) - y) *
        l2PriorNorm μ C_n_inv (fun m ↦ G m - G_tilde m) := by
  intro Φ
  have hΦ_meas := measurable_dataMisfit C_n_inv hG_meas y
  have hΦ_nn (m : M) : 0 ≤ Φ m :=
    dataMisfit_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr hCn) G y m
  have hM_le : (eLpNorm (fun m ↦ Real.exp (-Φ m)) ∞ μ).toReal ≤ 1 := by
    have hle := eLpNorm_exp_neg_le_one μ hΦ_meas hΦ_nn
    exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
      ENNReal.one_ne_top).mpr hle).trans_eq ENNReal.toReal_one
  have hstep : (posteriorPartition μ Φ)⁻¹ * (eLpNorm (fun m ↦ Real.exp (-Φ m)) ∞ μ).toReal ≤
      (posteriorPartition μ Φ)⁻¹ := by
    simpa using mul_le_mul_of_nonneg_left hM_le
      (inv_pos.mpr (posteriorPartition_pos μ hΦ_meas hΦ_nn)).le
  exact (misfitError_L1_posterior_le μ hCn hG_meas hGt_meas hG hGt y).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hstep (l2PriorNorm_nonneg μ C_n_inv _))
      (l2PriorNorm_nonneg μ C_n_inv _))

end MisfitError

/-! ### Part 3: Optimal Reduced Mapping (`eq:optimal_reduced_mapping`) -/

section OptimalReducedMapping

section BasicAPI

variable {M E : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The subspace `L²_μ` optimal reduced mapping
`G_r(m) = E_{X ~ μ}[G(P m + (1 - P) X)]` (`eq:optimal_reduced_mapping`, `sec_04.tex:225`). -/
def optimalReducedMap (μ : Measure M) (P : M →L[ℝ] M) (G : M → E) (m : M) : E :=
  ∫ x, G (P m + (1 - P) x) ∂μ

/-- Definitional unfolding of `optimalReducedMap`. -/
theorem optimalReducedMap_def (μ : Measure M) (P : M →L[ℝ] M) (G : M → E) :
    optimalReducedMap μ P G = fun m ↦ ∫ x, G (P m + (1 - P) x) ∂μ := by rfl

/-- Pointwise evaluation of `optimalReducedMap`. -/
@[simp, grind =] theorem optimalReducedMap_apply (μ : Measure M) (P : M →L[ℝ] M) (G : M → E)
    (m : M) : optimalReducedMap μ P G m = ∫ x, G (P m + (1 - P) x) ∂μ := by rfl

/-- Invariance of `optimalReducedMap` under precomposition with an idempotent projector `P`. -/
theorem optimalReducedMap_comp_proj (μ : Measure M) {P : M →L[ℝ] M} (hP : P ∘L P = P) (G : M → E)
    (m : M) : optimalReducedMap μ P G (P m) = optimalReducedMap μ P G m := by
  simp only [optimalReducedMap_apply, ← ContinuousLinearMap.comp_apply P P, hP]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Commutation of `optimalReducedMap` with observable-weighted inner products. -/
theorem optimalReducedMap_obsWeightedInner {d_y : ℕ} (μ : Measure M) (P : M →L[ℝ] M)
    (C_n_inv : Eucl d_y →L[ℝ] Eucl d_y) (G : M → Eucl d_y) (y_v : Eucl d_y) (m : M)
    (hInt : Integrable (fun x ↦ G (P m + (1 - P) x)) μ) :
    obsWeightedInner C_n_inv y_v (optimalReducedMap μ P G m) =
      optimalReducedMap μ P (fun x ↦ obsWeightedInner C_n_inv y_v (G x)) m := by
  simpa [optimalReducedMap_apply, obsWeightedInner_apply] using
    (((innerSL ℝ y_v).comp C_n_inv).integral_comp_comm hInt).symm

end BasicAPI

section GaussianOptimalMap

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

private lemma splitSum_memLp {E : Type*} [NormedAddCommGroup E] {C_pr : M →L[ℝ] M}
    (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {r : ℕ} {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] Eucl r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) {f : M → E}
    (hf : MemLp f 2 (priorMeasure C_pr)) :
    MemLp (fun p : M × M ↦ f (reducedProj C_pr ψ E_r p.1 + (1 - reducedProj C_pr ψ E_r) p.2))
      2 ((priorMeasure C_pr).prod (priorMeasure C_pr)) := by
  let μ := priorMeasure C_pr
  let φ : M × M → M := fun p ↦ reducedProj C_pr ψ E_r p.1 + (1 - reducedProj C_pr ψ E_r) p.2
  have hmap : (μ.prod μ).map φ = μ := by
    simpa [φ, complProj_def] using map_splitSum_prod_priorMeasure hPos htc hψ hExt
  have hf_map : MemLp f 2 ((μ.prod μ).map φ) := hmap.symm ▸ hf
  exact (memLp_map_measure_iff hf_map.aestronglyMeasurable (by fun_prop)).mp hf_map

/-- Almost-everywhere integrability of the slice `x ↦ f (P m + (1 - P) x)` defining
`optimalReducedMap` under `priorMeasure C_pr`. -/
theorem optimalReducedMap_ae_integrable {E : Type*} [NormedAddCommGroup E] {C_pr : M →L[ℝ] M}
    (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {r : ℕ} {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] Eucl r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) {f : M → E}
    (hf : MemLp f 2 (priorMeasure C_pr)) :
    ∀ᵐ m ∂(priorMeasure C_pr), Integrable
      (fun x ↦ f (reducedProj C_pr ψ E_r m + (1 - reducedProj C_pr ψ E_r) x))
      (priorMeasure C_pr) :=
  ((splitSum_memLp hPos htc hψ hExt hf).integrable one_le_two).prod_right_ae

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- Idempotence of `reducedProj` on the split sum `P x + (1 - P) y`. -/
theorem reducedProj_split {C_pr : M →L[ℝ] M} {r : ℕ} {ψ : Fin r → CMParamSpace C_pr}
    {E_r : M →L[ℝ] Eucl r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) (x y : M) :
    reducedProj C_pr ψ E_r (reducedProj C_pr ψ E_r x + (1 - reducedProj C_pr ψ E_r) y) =
      reducedProj C_pr ψ E_r x := by
  set P := reducedProj C_pr ψ E_r
  have hPc : P ∘L (1 - P) = 0 := by
    simpa [P, complProj_def] using reducedProj_comp_complProj hψ hExt
  rw [map_add, ← ContinuousLinearMap.comp_apply P P, reducedProj_comp_self hψ hExt,
    ← ContinuousLinearMap.comp_apply P (1 - P), hPc, zero_apply, add_zero]

private lemma optimalReducedMap_memLp_and_contraction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {r : ℕ} {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] Eucl r}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) {f : M → E}
    (hf : MemLp f 2 (priorMeasure C_pr)) :
    MemLp (optimalReducedMap (priorMeasure C_pr) (reducedProj C_pr ψ E_r) f) 2 (priorMeasure C_pr) ∧
      ∫ m, ‖optimalReducedMap (priorMeasure C_pr) (reducedProj C_pr ψ E_r) f m‖ ^ 2
        ∂(priorMeasure C_pr) ≤ ∫ m, ‖f m‖ ^ 2 ∂(priorMeasure C_pr) := by
  set μ := priorMeasure C_pr; let P := reducedProj C_pr ψ E_r
  let φ : M × M → M := fun p ↦ P p.1 + (1 - P) p.2
  have hmap : (μ.prod μ).map φ = μ := by
    simpa [φ, P, complProj_def] using map_splitSum_prod_priorMeasure hPos htc hψ hExt
  have hcomp := splitSum_memLp hPos htc hψ hExt hf
  have hsq_prod : Integrable (fun p : M × M ↦ ‖f (φ p)‖ ^ 2) (μ.prod μ) := hcomp.norm.integrable_sq
  have hasm := hcomp.aestronglyMeasurable.integral_prod_right'
  have hae_le : ∀ᵐ m ∂μ, ‖optimalReducedMap μ P f m‖ ^ 2 ≤ ∫ x, ‖f (φ (m, x))‖ ^ 2 ∂μ := by
    filter_upwards [hcomp.aestronglyMeasurable.prodMk_left, hsq_prod.prod_right_ae] with m hm1 hm2
    have hsq2 : (∫ x, ‖f (φ (m, x))‖ ∂μ) ^ 2 ≤ ∫ x, ‖f (φ (m, x))‖ ^ 2 ∂μ := by
      simpa only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] using
        TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
          ((memLp_two_iff_integrable_sq hm1.norm).mpr hm2) (memLp_const (1 : ℝ))
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans hsq2
  have hsq_opt : Integrable (fun m ↦ ‖optimalReducedMap μ P f m‖ ^ 2) μ :=
    hsq_prod.integral_prod_left.mono' (hasm.norm.pow 2)
      (hae_le.mono fun m hm ↦ by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hm)
  refine ⟨(memLp_two_iff_integrable_sq_norm hasm).mpr hsq_opt, ?_⟩
  calc ∫ m, ‖optimalReducedMap μ P f m‖ ^ 2 ∂μ
      ≤ ∫ m, (∫ x, ‖f (φ (m, x))‖ ^ 2 ∂μ) ∂μ :=
        integral_mono_ae hsq_opt hsq_prod.integral_prod_left hae_le
    _ = ∫ p, ‖f (φ p)‖ ^ 2 ∂(μ.prod μ) := (integral_prod _ hsq_prod).symm
    _ = ∫ m, ‖f m‖ ^ 2 ∂((μ.prod μ).map φ) := by
        rw [integral_map (by fun_prop) (by rw [hmap]; exact hf.norm.aestronglyMeasurable.pow 2)]
    _ = ∫ m, ‖f m‖ ^ 2 ∂μ := by rw [hmap]

/-- Square-integrability of `optimalReducedMap` under `priorMeasure C_pr`. -/
theorem optimalReducedMap_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {r : ℕ} {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] Eucl r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) {f : M → E}
    (hf : MemLp f 2 (priorMeasure C_pr)) :
    MemLp (optimalReducedMap (priorMeasure C_pr) (reducedProj C_pr ψ E_r) f)
      2 (priorMeasure C_pr) :=
  (optimalReducedMap_memLp_and_contraction hPos htc hψ hExt hf).1

/-- `L²_μ`-contraction of scalar `optimalReducedMap` under `priorMeasure C_pr`. -/
theorem optimalReducedMap_l2_contraction {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {r : ℕ} {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] Eucl r}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) {S : M → ℝ}
    (hS : MemLp S 2 (priorMeasure C_pr)) :
    ∫ m, (optimalReducedMap (priorMeasure C_pr) (reducedProj C_pr ψ E_r) S m) ^ 2
        ∂(priorMeasure C_pr) ≤ ∫ m, S m ^ 2 ∂(priorMeasure C_pr) := by
  simpa [Real.norm_eq_abs, sq_abs] using
    (optimalReducedMap_memLp_and_contraction hPos htc hψ hExt hS).2

/-- **`L²_μ`-optimality of `optimalReducedMap` (`eq:optimal_reduced_mapping` (b),
`sec_04.tex:226`)**: `G_r` minimizes `‖G - T ∘ P_r‖²_{L²_μ(M; Y)}` over all `T` with
`T ∘ P_r ∈ L²_μ(M; Y)`. -/
theorem optimalReducedMap_l2_optimality {d_y : ℕ} {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {C_n_inv : Eucl d_y →L[ℝ] Eucl d_y} (hCn : C_n_inv.IsPositive)
    {r : ℕ} {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] Eucl r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) {G T : M → Eucl d_y}
    (hG : MemLp G 2 (priorMeasure C_pr))
    (hTP : MemLp (T ∘ reducedProj C_pr ψ E_r) 2 (priorMeasure C_pr)) :
    l2PriorNormSq (priorMeasure C_pr) C_n_inv
        (fun m ↦ G m - optimalReducedMap (priorMeasure C_pr) (reducedProj C_pr ψ E_r) G m) ≤
      l2PriorNormSq (priorMeasure C_pr) C_n_inv (fun m ↦ G m - T (reducedProj C_pr ψ E_r m)) := by
  set μ := priorMeasure C_pr; set P := reducedProj C_pr ψ E_r; set G_r := optimalReducedMap μ P G
  let h : M → Eucl d_y := fun m ↦ G_r m - T (P m)
  have hP_idem := reducedProj_comp_self hψ hExt
  have hGr_lp := optimalReducedMap_memLp hPos htc hψ hExt hG
  have hdiff_lp := hG.sub hGr_lp; have hh_lp := hGr_lp.sub hTP
  let φ : M × M → M := fun p ↦ P p.1 + (1 - P) p.2
  have hmap : (μ.prod μ).map φ = μ := by
    simpa [φ, P, complProj_def] using map_splitSum_prod_priorMeasure hPos htc hψ hExt
  have hGr_phi (p : M × M) : G_r (φ p) = G_r p.1 := by
    dsimp only [G_r]
    rw [← optimalReducedMap_comp_proj μ hP_idem G (φ p), reducedProj_split hψ hExt,
      optimalReducedMap_comp_proj μ hP_idem G p.1]
  have hh_phi (p : M × M) : h (φ p) = h p.1 := by
    dsimp only [h]; rw [hGr_phi p, reducedProj_split hψ hExt]
  have hcross_int : Integrable (fun m ↦ obsWeightedInner C_n_inv (G m - G_r m) (h m)) μ :=
    (hdiff_lp.norm.integrable_mul (C_n_inv.comp_memLp' hh_lp).norm).mono'
      (hdiff_lp.aestronglyMeasurable.inner (C_n_inv.comp_memLp' hh_lp).aestronglyMeasurable)
      (ae_of_all μ fun m ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hcross_zero : ∫ m, obsWeightedInner C_n_inv (G m - G_r m) (h m) ∂μ = 0 := by
    have hcross_asm : AEStronglyMeasurable
        (fun m ↦ obsWeightedInner C_n_inv (G m - G_r m) (h m)) ((μ.prod μ).map φ) := by
      rw [hmap]; exact hcross_int.aestronglyMeasurable
    have hprod_int : Integrable
        (fun p : M × M ↦ obsWeightedInner C_n_inv (G (φ p) - G_r (φ p)) (h (φ p))) (μ.prod μ) :=
      (integrable_map_measure hcross_asm (by fun_prop)).mp (by rw [hmap]; exact hcross_int)
    rw [← hmap, integral_map (by fun_prop) hcross_asm,
      integral_prod (fun p : M × M ↦ obsWeightedInner C_n_inv (G (φ p) - G_r (φ p)) (h (φ p)))
        hprod_int]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [optimalReducedMap_ae_integrable hPos htc hψ hExt hG] with m hm
    have heq : (fun x : M ↦ obsWeightedInner C_n_inv (G (φ (m, x)) - G_r (φ (m, x)))
        (h (φ (m, x)))) = fun x ↦ (innerSL ℝ (C_n_inv (h m))) (G (φ (m, x)) - G_r m) := by
      ext x; rw [hGr_phi (m, x), hh_phi (m, x), obsWeightedInner_apply, innerSL_apply_apply,
        real_inner_comm]
    have hm0 : Integrable (fun x ↦ G (φ (m, x))) μ := hm
    have hm' : Integrable (fun x ↦ G (φ (m, x)) - G_r m) μ := hm0.sub (integrable_const (G_r m))
    rw [heq, (innerSL ℝ (C_n_inv (h m))).integral_comp_comm hm',
      integral_sub hm0 (integrable_const _), integral_const, probReal_univ, one_smul]
    change innerSL ℝ (C_n_inv (h m)) (G_r m - G_r m) = 0; rw [sub_self, map_zero]
  have hexpand (m : M) : obsWeightedNormSq C_n_inv (G m - T (P m)) =
      obsWeightedNormSq C_n_inv (G m - G_r m) +
        2 * obsWeightedInner C_n_inv (G m - G_r m) (h m) + obsWeightedNormSq C_n_inv (h m) := by
    have hsplit : G m - T (P m) = (G m - G_r m) + h m := by dsimp only [h]; abel
    rw [hsplit, obsWeightedNormSq_def, obsWeightedInner_add_left, obsWeightedInner_add_right,
      obsWeightedInner_add_right, obsWeightedInner_comm hCn.isSelfAdjoint (h m) (G m - G_r m)]
    simp only [obsWeightedNormSq_def]; ring
  have hint_diff : Integrable (fun m ↦ obsWeightedNormSq C_n_inv (G m - G_r m)) μ :=
    integrable_obsWeightedNormSq hCn hdiff_lp
  have hint_h : Integrable (fun m ↦ obsWeightedNormSq C_n_inv (h m)) μ :=
    integrable_obsWeightedNormSq hCn hh_lp
  rw [l2PriorNormSq_def, l2PriorNormSq_def]; simp_rw [hexpand]
  rw [integral_add (f := fun m ↦ obsWeightedNormSq C_n_inv (G m - G_r m) +
        2 * obsWeightedInner C_n_inv (G m - G_r m) (h m))
      (hint_diff.add (hcross_int.const_mul 2)) hint_h,
    integral_add (f := fun m ↦ obsWeightedNormSq C_n_inv (G m - G_r m))
      hint_diff (hcross_int.const_mul 2), integral_const_mul, hcross_zero, mul_zero, add_zero]
  have hnn : 0 ≤ ∫ m, obsWeightedNormSq C_n_inv (h m) ∂μ :=
    integral_nonneg fun m ↦ obsWeightedNormSq_nonneg hCn (h m)
  linarith

private lemma aestronglyMeasurable_of_comp_encoderM {E : Type*} [NormedAddCommGroup E]
    {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {r : ℕ} {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] Eucl r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) {f : Eucl r → E}
    (hf : AEStronglyMeasurable (f ∘ E_r) (priorMeasure C_pr)) :
    AEStronglyMeasurable f (StdGauss r) := by
  set μ := priorMeasure C_pr; let γ := StdGauss r
  let ψ_split : M × Eucl r → M := fun p ↦ complProj C_pr ψ E_r p.1 + paramDecoderM C_pr ψ p.2
  have hE_split (p : M × Eucl r) : E_r (ψ_split p) = p.2 := by
    dsimp only [ψ_split]; rw [map_add, complProj_apply, map_sub, reducedProj_apply]
    simp_rw [← ContinuousLinearMap.comp_apply E_r (paramDecoderM C_pr ψ),
      encoderM_comp_paramDecoderM hψ hExt, one_apply_eq_self]
    rw [sub_self, zero_add]
  have hae_prod : ∀ᵐ p ∂(μ.prod γ), f p.2 = hf.mk (f ∘ E_r) (ψ_split p) := by
    have h1 : ∀ᵐ m ∂((μ.prod γ).map ψ_split), (f ∘ E_r) m = hf.mk (f ∘ E_r) m :=
      (map_splitSum_encoder_priorMeasure hPos htc hψ hExt).symm ▸ hf.ae_eq_mk
    filter_upwards [ae_of_ae_map (by fun_prop) h1] with p hp
    simpa only [Function.comp_apply, hE_split p] using hp
  obtain ⟨x₀, hx₀⟩ := (Measure.ae_ae_of_ae_prod hae_prod).exists
  exact ⟨fun z ↦ hf.mk (f ∘ E_r) (ψ_split (x₀, z)),
    hf.stronglyMeasurable_mk.comp_measurable (by fun_prop), hx₀⟩

/-- **Neural network error change of variables (`appendix.tex:61-64`)**: expressing the
`L²_μ(M; Y)` discrepancy between a reduced-basis DINO surrogate `rbDINO v fNN E_r` and the
optimal reduced mapping `G_r` as an `L²_{N(0, I_r)}(ℝ^r; ℝ^{d_y})` integral. -/
theorem nn_error_change_of_variables {d_y : ℕ} {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {C_n_inv : Eucl d_y →L[ℝ] Eucl d_y} {v : Fin d_y → Eucl d_y} (hv : IsObsONB C_n_inv v) {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] Eucl r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) {G : M → Eucl d_y}
    (hG : MemLp G 2 (priorMeasure C_pr)) {fNN : Eucl r → Eucl d_y}
    (hfNN : AEStronglyMeasurable (fNN ∘ E_r) (priorMeasure C_pr)) :
    l2PriorNormSq (priorMeasure C_pr) C_n_inv
        (fun m ↦ rbDINO v fNN E_r m -
          optimalReducedMap (priorMeasure C_pr) (reducedProj C_pr ψ E_r) G m) =
      ∫ z, ‖fNN z - obsBasisAdjoint C_n_inv v
          (optimalReducedMap (priorMeasure C_pr) (reducedProj C_pr ψ E_r) G
            (paramDecoderM C_pr ψ z))‖ ^ 2 ∂(StdGauss r) := by
  set μ := priorMeasure C_pr; let γ := StdGauss r; set P := reducedProj C_pr ψ E_r
  let Ψ := paramDecoderM C_pr ψ; set G_r := optimalReducedMap μ P G
  have hP_idem := reducedProj_comp_self hψ hExt
  have hmap_E : μ.map E_r = γ := map_encoderM_priorMeasure hPos htc hψ hExt
  have hGr_γ : AEStronglyMeasurable (fun z ↦ G_r (Ψ z)) γ := by
    let ψ_split : M × Eucl r → M := fun p ↦ complProj C_pr ψ E_r p.1 + Ψ p.2
    have hG_asm : AEStronglyMeasurable G ((μ.prod γ).map ψ_split) :=
      (map_splitSum_encoder_priorMeasure hPos htc hψ hExt).symm ▸ hG.aestronglyMeasurable
    have hGr_eq : (fun z ↦ G_r (Ψ z)) = fun z ↦ ∫ x, G (ψ_split (x, z)) ∂μ := by
      funext z; refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
      have hPΨ : P (Ψ z) = Ψ z := by
        rw [reducedProj_apply, ← ContinuousLinearMap.comp_apply E_r,
          encoderM_comp_paramDecoderM hψ hExt, one_apply_eq_self]
      dsimp only [ψ_split]; rw [hPΨ, complProj_def, add_comm]
    rw [hGr_eq]; exact (hG_asm.comp_aemeasurable (by fun_prop)).prod_swap.integral_prod_right'
  let F : Eucl r → ℝ := fun z ↦ ‖fNN z - obsBasisAdjoint C_n_inv v (G_r (Ψ z))‖ ^ 2
  have hF_asm : AEStronglyMeasurable F γ :=
    (((aestronglyMeasurable_of_comp_encoderM hPos htc hψ hExt hfNN).sub
      ((obsBasisAdjoint C_n_inv v).continuous.comp_aestronglyMeasurable hGr_γ)).norm).pow 2
  have hpt (m : M) : obsWeightedNormSq C_n_inv (rbDINO v fNN E_r m - G_r m) = F (E_r m) := by
    rw [obsWeightedNormSq_eq_norm_obsBasisAdjoint hv, rbDINO_apply, map_sub,
      ← ContinuousLinearMap.comp_apply (obsBasisAdjoint C_n_inv v) (obsBasisOp v),
      obsBasisAdjoint_comp_obsBasisOp hv, one_apply_eq_self,
      show G_r m = G_r (Ψ (E_r m)) by
        simpa only [G_r, P, Ψ, reducedProj_apply] using
          (optimalReducedMap_comp_proj μ hP_idem G m).symm]
  rw [l2PriorNormSq_def]; simp_rw [hpt]
  rw [← integral_map E_r.continuous.measurable.aemeasurable (hmap_E.symm ▸ hF_asm), hmap_E]

end GaussianOptimalMap

end OptimalReducedMapping

end Papers.arxiv_2403_08220

end
