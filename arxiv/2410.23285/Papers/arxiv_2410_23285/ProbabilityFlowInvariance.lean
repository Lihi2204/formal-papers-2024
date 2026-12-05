module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.GaussianSmoothing
public import Papers.arxiv_2410_23285.ScoreDerivatives
public import Papers.arxiv_2410_23285.ProbabilityFlowODE

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Probability.Density

/-!
# Diffusion-Time Probability Flow ODE and Marginal Pushforward Invariance

Formalizes the diffusion-time probability flow ODE `probFlow` (`eq:ODE-star`), cocycle and
inversion laws, `C^∞` diffeomorphism regularity, and marginal pushforward invariance
`tildeLaw_map_probFlow` (`proof-lemma-disc.tex`) for arbitrary `IsProbabilityMeasure P₀` on
`EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `probFlow`, `probFlow_def`, `probFlow_init`, `probFlow_comp`, `probFlow_inv`,
  `contDiff_probFlow`, `hasDerivAt_probFlow_div_sqrt`, `hasDerivAt_probFlow`
* `heatMeasure_map_probFlowHeat`, `tildeLaw_map_probFlow`
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped BoundedContinuousFunction ContDiff Convolution ENNReal Gradient
open scoped InnerProductSpace NNReal RealInnerProductSpace Topology
open scoped Papers.arxiv_2410_23285
open MeasureTheory Real

/-! ### 1. Diffusion-Time Probability Flow ODE (`eq:ODE-star`) -/

section DiffusionFlow

/-- Probability flow ODE map `x ↦ x_τ^⋆` in diffusion-time parameterization `τ₀, τ ∈ (0, 1)`,
defined by rescaling `probFlowHeat` (`x_τ^⋆ / √(1 - τ) = y_{s(τ)}`). -/
def probFlow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ₀ τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  √(1 - τ) • probFlowHeat P₀ (heatTime τ₀) (heatTime τ) ((√(1 - τ₀))⁻¹ • x)

/-- Unfolding formula for `probFlow`. -/
theorem probFlow_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ₀ τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    probFlow P₀ τ₀ τ x =
      √(1 - τ) • probFlowHeat P₀ (heatTime τ₀) (heatTime τ) ((√(1 - τ₀))⁻¹ • x) := by
  rw [probFlow]

/-- Initial condition `probFlow P₀ τ₀ τ₀ x = x` for `τ₀ < 1`. -/
@[simp]
theorem probFlow_init {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) {τ₀ : ℝ}
    (hτ₀ : τ₀ < 1) (x : EuclideanSpace ℝ (Fin d)) : probFlow P₀ τ₀ τ₀ x = x := by
  rw [probFlow_def, probFlowHeat_init, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (sub_pos.mpr hτ₀)).ne', one_smul]

/-- Cocycle (groupoid) law for `probFlow` on `(0, 1)`. -/
theorem probFlow_comp {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ₀ τ₁ τ₂ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hτ₁ : τ₁ ∈ Set.Ioo 0 1) (hτ₂ : τ₂ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    probFlow P₀ τ₁ τ₂ (probFlow P₀ τ₀ τ₁ x) = probFlow P₀ τ₀ τ₂ x := by
  rw [probFlow_def, probFlow_def, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (sub_pos.mpr hτ₁.2)).ne', one_smul,
    probFlowHeat_comp P₀ (heatTime_pos hτ₀) (heatTime_pos hτ₁) (heatTime_pos hτ₂)]; rfl

/-- Inverse flow law for `probFlow` on `(0, 1)`. -/
theorem probFlow_inv {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ₀ τ₁ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hτ₁ : τ₁ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    probFlow P₀ τ₁ τ₀ (probFlow P₀ τ₀ τ₁ x) = x := by
  rw [probFlow_comp P₀ hτ₀ hτ₁ hτ₀ x, probFlow_init P₀ hτ₀.2 x]

/-- Smoothness (`C^∞`) of the flow map `x ↦ probFlow P₀ τ₀ τ x` for `τ₀, τ ∈ (0, 1)`. -/
theorem contDiff_probFlow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1) :
    ContDiff ℝ (∞ : ℕ∞ω) (probFlow P₀ τ₀ τ) := by
  rw [show probFlow P₀ τ₀ τ = fun x ↦ √(1 - τ) •
      probFlowHeat P₀ (heatTime τ₀) (heatTime τ) ((√(1 - τ₀))⁻¹ • x)
    from funext (probFlow_def P₀ τ₀ τ)]
  exact ((contDiff_probFlowHeat P₀ (heatTime_pos hτ₀) (heatTime_pos hτ)).comp
    (contDiff_const_smul _)).const_smul _

private lemma sqrt_mul_self_rpow {a : ℝ} (ha : 0 < a) : √a * a = a ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow]; conv_lhs => rhs; rw [← Real.rpow_one a]
  rw [← Real.rpow_add ha]; norm_num

/-- Rescaled probability flow ODE (`eq:ODE-star`):
`d/dτ (x_τ^⋆ / √(1 - τ)) = -(1 / (2 (1 - τ)^{3/2})) s̃⋆(x_τ^⋆, τ)`. -/
theorem hasDerivAt_probFlow_div_sqrt {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r ↦ (√(1 - r))⁻¹ • probFlow P₀ τ₀ r x)
      (-(1 / (2 * (1 - τ) ^ ((3 : ℝ) / 2))) • tildeScore P₀ τ (probFlow P₀ τ₀ τ x)) τ := by
  let y₀ := (√(1 - τ₀))⁻¹ • x; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hs1τ : 0 < √(1 - τ) := Real.sqrt_pos.mpr h1τ
  have hd_heat := (hasDerivAt_probFlowHeat P₀ (heatTime_pos hτ₀) (heatTime_pos hτ) y₀).scomp τ
    (hasDerivAt_heatTime hτ.2.ne)
  dsimp only [Function.comp_def] at hd_heat
  have hev : (fun r ↦ probFlowHeat P₀ (heatTime τ₀) (heatTime r) y₀) =ᶠ[𝓝 τ]
      fun r ↦ (√(1 - r))⁻¹ • probFlow P₀ τ₀ r x :=
    Filter.eventually_of_mem (Ioo_mem_nhds hτ.1 hτ.2) fun r hr ↦ by
      dsimp only
      rw [probFlow_def, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (sub_pos.mpr hr.2)).ne',
        one_smul]
  have hscore := tildeScore_eq_gradLogHeatConv P₀ hτ (probFlow P₀ τ₀ τ x)
  rw [show (√(1 - τ))⁻¹ • probFlow P₀ τ₀ τ x = probFlowHeat P₀ (heatTime τ₀) (heatTime τ) y₀ by
    rw [probFlow_def, smul_smul, inv_mul_cancel₀ hs1τ.ne', one_smul]] at hscore
  have hgrad_eq : gradLogHeatConv P₀ (heatTime τ) (probFlowHeat P₀ (heatTime τ₀) (heatTime τ) y₀) =
      √(1 - τ) • tildeScore P₀ τ (probFlow P₀ τ₀ τ x) := by
    rw [hscore, smul_smul, mul_inv_cancel₀ hs1τ.ne', one_smul]
  refine (hd_heat.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [hgrad_eq, smul_neg, smul_smul, neg_smul]; congr 2
  rw [← sqrt_mul_self_rpow h1τ]; field_simp [h1τ.ne', hs1τ.ne']
  linarith [Real.mul_self_sqrt h1τ.le]

/-- Unrescaled probability flow ODE:
`dx_τ^⋆/dτ = -(2(1 - τ))⁻¹ (x_τ^⋆ + s̃⋆(x_τ^⋆, τ))` for `τ ∈ (0, 1)`. -/
theorem hasDerivAt_probFlow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r ↦ probFlow P₀ τ₀ r x)
      (-(2 * (1 - τ))⁻¹ • (probFlow P₀ τ₀ τ x + tildeScore P₀ τ (probFlow P₀ τ₀ τ x))) τ := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hd_sqrt : HasDerivAt (fun r ↦ √(1 - r)) (-(2 * √(1 - τ))⁻¹) τ := by
    simpa [neg_div, one_div] using ((hasDerivAt_id τ).const_sub 1).sqrt h1τ.ne'
  have hev : (fun r ↦ √(1 - r) • ((√(1 - r))⁻¹ • probFlow P₀ τ₀ r x)) =ᶠ[𝓝 τ]
      fun r ↦ probFlow P₀ τ₀ r x :=
    Filter.eventually_of_mem (Ioo_mem_nhds hτ.1 hτ.2) fun r hr ↦ by
      dsimp only
      rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (sub_pos.mpr hr.2)).ne', one_smul]
  refine ((hd_sqrt.smul (hasDerivAt_probFlow_div_sqrt P₀ hτ₀ hτ x)).congr_of_eventuallyEq
    hev.symm).congr_deriv ?_
  rw [smul_smul, smul_smul,
    show -(2 * √(1 - τ))⁻¹ * (√(1 - τ))⁻¹ = -(2 * (1 - τ))⁻¹ by
      rw [neg_mul, ← mul_inv, mul_assoc, Real.mul_self_sqrt h1τ.le],
    show √(1 - τ) * -(1 / (2 * (1 - τ) ^ ((3 : ℝ) / 2))) = -(2 * (1 - τ))⁻¹ by
      rw [← sqrt_mul_self_rpow h1τ]; field_simp [h1τ.ne', (Real.sqrt_pos.mpr h1τ).ne'],
    smul_add]; abel

end DiffusionFlow

/-! ### 2. Marginal Pushforward Invariance (`tildeLaw_map_probFlow`) -/

section PushforwardInvariance

private def invBumpFn (d : ℕ) (R : ℝ) (hR : 0 < R) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨R, R + 1, hR, by linarith⟩

private lemma isProbabilityMeasure_heatConv {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (heatConv P₀ s y)) := by
  let E := EuclideanSpace ℝ (Fin d); refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hm : AEStronglyMeasurable (Function.uncurry fun y x₀ : E ↦
      ENNReal.ofReal (TauCeti.heatKernel s (y - x₀))) (volume.prod P₀) :=
    (((TauCeti.contDiff_heatKernel (k := 0) s).continuous.comp
      (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal).aestronglyMeasurable
  have h_eq (y : E) : ENNReal.ofReal (heatConv P₀ s y) =
      ∫⁻ x₀, ENNReal.ofReal (TauCeti.heatKernel s (y - x₀)) ∂P₀ := by
    rw [heatConv_def, ofReal_integral_eq_lintegral_ofReal _
      (ae_of_all _ fun _ ↦ (TauCeti.heatKernel_pos hs _).le)]
    exact Integrable.of_bound ((TauCeti.contDiff_heatKernel (k := 0) s).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      ((4 * π * s) ^ (-(Module.finrank ℝ E : ℝ) / 2)) (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos hs _).le]; exact TauCeti.heatKernel_le hs _)
  simp_rw [h_eq]; rw [lintegral_lintegral_swap hm.aemeasurable]
  have h_in (x₀ : E) : ∫⁻ y, ENNReal.ofReal (TauCeti.heatKernel s (y - x₀)) ∂volume = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (by simpa only [sub_eq_add_neg] using
          (TauCeti.integrable_heatKernel (E := E) hs).comp_add_right (-x₀))
        (ae_of_all _ fun _ ↦ (TauCeti.heatKernel_pos hs _).le),
      integral_sub_right_eq_self (TauCeti.heatKernel s), TauCeti.integral_heatKernel hs,
      ENNReal.ofReal_one]
  simp [h_in]

private lemma integrable_heatConv {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s : ℝ} (hs : 0 < s) : Integrable (heatConv P₀ s) volume :=
  have : IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (heatConv P₀ s y)) :=
    isProbabilityMeasure_heatConv P₀ hs
  TauCeti.Probability.integrable_of_eq_withDensity rfl
    (contDiff_heatConv P₀ hs).continuous.aemeasurable
    (ae_of_all _ fun _ ↦ (heatConv_pos P₀ hs _).le)

private lemma integral_heatConv_mul_eq_of_contDiff_compactSupport {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀] {s₀ s₁ : ℝ}
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : HasCompactSupport φ) :
    ∫ y, heatConv P₀ s₀ y * φ (probFlowHeat P₀ s₀ s₁ y) = ∫ y, heatConv P₀ s₁ y * φ y := by
  let E := EuclideanSpace ℝ (Fin d)
  set a := min s₀ s₁ / 2; set b := max s₀ s₁ + 1
  have hmin : 0 < min s₀ s₁ := lt_min hs₀ hs₁
  have ha : 0 < a := half_pos hmin
  have hab : a ≤ b := by
    dsimp only [a, b]; linarith [half_lt_self hmin, min_le_left s₀ s₁, le_max_left s₀ s₁]
  have hs₀_ioo : s₀ ∈ Set.Ioo a b := by
    dsimp only [a, b]
    exact ⟨by linarith [half_lt_self hmin, min_le_left s₀ s₁], by linarith [le_max_left s₀ s₁]⟩
  have hs₁_ioo : s₁ ∈ Set.Ioo a b := by
    dsimp only [a, b]
    exact ⟨by linarith [half_lt_self hmin, min_le_right s₀ s₁], by linarith [le_max_right s₀ s₁]⟩
  have hs₁_icc : s₁ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hs₁_ioo
  let K : Set E := (fun p : ℝ × E ↦ probFlowHeat P₀ s₁ p.1 p.2) '' (Set.Icc a b ×ˢ tsupport φ)
  have hK_cpt : IsCompact K := by
    simpa only [Function.comp_def] using (isCompact_Icc.prod hφ_supp).image_of_continuousOn
      ((continuousOn_probFlowHeat P₀).comp (continuousOn_const.prodMk
        (continuousOn_fst.prodMk continuousOn_snd))
        fun p hp ↦ ⟨hs₁, lt_of_lt_of_le ha hp.1.1, Set.mem_univ _⟩)
  have hvanish : ∀ r ∈ Set.Icc a b, ∀ y ∉ K, (fun z ↦ φ (probFlowHeat P₀ r s₁ z)) =ᶠ[𝓝 y] 0 :=
    fun r hr y hyK ↦ Filter.eventually_of_mem (((isClosed_tsupport φ).isOpen_compl.preimage
      (contDiff_probFlowHeat P₀ (lt_of_lt_of_le ha hr.1) hs₁).continuous).mem_nhds fun hm ↦ hyK
        ⟨(r, probFlowHeat P₀ r s₁ y), ⟨hr, hm⟩,
          probFlowHeat_inv P₀ (lt_of_lt_of_le ha hr.1) hs₁ y⟩)
      fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
  have hv_cpt : ∀ r ∈ Set.Icc a b, HasCompactSupport (fun z ↦ φ (probFlowHeat P₀ r s₁ z)) :=
    fun r hr ↦ HasCompactSupport.of_support_subset_isCompact hK_cpt fun y hy ↦ by
      by_contra hyK; exact hy (hvanish r hr y hyK).self_of_nhds
  obtain ⟨Cfd, hCfd_nn, hnorm_fd⟩ :=
    exists_norm_fderiv_probFlowHeat_le_of_isCompact P₀ ha hab hs₁_icc hK_cpt
  let F : ℝ → E → ℝ := fun r y ↦ heatConv P₀ r y * φ (probFlowHeat P₀ r s₁ y)
  let F' : ℝ → E → ℝ := fun r y ↦ Laplacian.laplacian (heatConv P₀ r) y *
    φ (probFlowHeat P₀ r s₁ y) + heatConv P₀ r y *
      fderiv ℝ (fun z ↦ φ (probFlowHeat P₀ r s₁ z)) y (gradLogHeatConv P₀ r y)
  let trL : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ →L[ℝ] ℝ :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
      ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
  let S : Set (ℝ × E) := Set.Icc a b ×ˢ K
  have hS : S ⊆ Set.Ioi 0 ×ˢ Set.univ := Set.prod_mono (fun _ h ↦ lt_of_lt_of_le ha h.1)
    (Set.subset_univ K)
  have hflow_cont : ContinuousOn (fun p : ℝ × E ↦ probFlowHeat P₀ p.1 s₁ p.2) S :=
    (continuousOn_probFlowHeat P₀).comp (continuousOn_fst.prodMk (continuousOn_const.prodMk
      continuousOn_snd)) fun p hp ↦ ⟨lt_of_lt_of_le ha hp.1.1, hs₁, Set.mem_univ _⟩
  have hG_cont : ContinuousOn (fun p : ℝ × E ↦
      ‖Laplacian.laplacian (heatConv P₀ p.1) p.2‖ * ‖φ (probFlowHeat P₀ p.1 s₁ p.2)‖ +
        ‖heatConv P₀ p.1 p.2‖ * ‖fderiv ℝ φ (probFlowHeat P₀ p.1 s₁ p.2)‖ *
          Cfd * ‖gradLogHeatConv P₀ p.1 p.2‖) S :=
    (((trL.continuous.comp_continuousOn ((continuousOn_iteratedFDeriv_heatConv P₀ 2).mono hS)
      ).congr fun p _ ↦ by simp [E, trL, TauCeti.laplacian_eq_traceL_iteratedFDeriv]).norm.mul
      (hφ.continuous.comp_continuousOn hflow_cont).norm).add
      ((((continuousOn_heatConv P₀).mono hS).norm.mul
        ((hφ.continuous_fderiv (by simp)).comp_continuousOn hflow_cont).norm |>.mul
          continuousOn_const).mul
        (((continuousMultilinearCurryFin0 ℝ E E).continuous.comp_continuousOn
          ((continuousOn_iteratedFDeriv_gradLogHeatConv P₀ 0).mono hS)).congr fun p _ ↦ by
            simp [iteratedFDeriv_zero_apply]).norm)
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod hK_cpt).exists_bound_of_continuousOn hG_cont
  set B : ℝ := max B₀ 0
  have hF_deriv : ∀ r ∈ Set.Ioo a b, ∀ y : E, HasDerivAt (fun u ↦ F u y) (F' r y) r := by
    intro r hr y; have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1.le
    have hφ_d := hφ.differentiable (by simp) (probFlowHeat P₀ r s₁ y)
    have hd3 := hφ_d.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_probFlowHeat_init P₀ hr_pos hs₁ y)
    rw [← ContinuousLinearMap.comp_apply,
      ← fderiv_comp y hφ_d ((contDiff_probFlowHeat P₀ hr_pos hs₁).differentiable (by simp) y)]
      at hd3
    exact (hasDerivAt_heatConv P₀ hr_pos y).mul hd3
  have hI_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun r ↦ ∫ y, F r y) 0 t := by
    intro t ht; have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1.le
    have hF_int : ∀ r ∈ Set.Ioo a b, Integrable (F r) volume := fun r hr ↦
      ((contDiff_heatConv P₀ (lt_of_lt_of_le ha hr.1.le)).continuous.mul
        (hφ.continuous.comp (contDiff_probFlowHeat P₀ (lt_of_lt_of_le ha hr.1.le) hs₁).continuous)
        ).integrable_of_hasCompactSupport ((hv_cpt r (Set.Ioo_subset_Icc_self hr)).mul_left)
    have hu : ContDiff ℝ 2 (heatConv P₀ t) := (contDiff_heatConv P₀ ht_pos).of_le (by simp)
    have hv : ContDiff ℝ 2 (fun z ↦ φ (probFlowHeat P₀ t s₁ z)) :=
      hφ.comp ((contDiff_probFlowHeat P₀ ht_pos hs₁).of_le (by simp))
    have hF'_cont : Continuous (F' t) := (hu.continuous_laplacian.mul hv.continuous).add
      (hu.continuous.mul ((hv.continuous_fderiv (by simp)).clm_apply
        (contDiff_gradLogHeatConv P₀ ht_pos).continuous))
    have h_bound : ∀ y : E, ∀ r ∈ Set.Ioo a b, ‖F' r y‖ ≤ K.indicator (fun _ ↦ B) y := by
      intro y r hr; have hr_icc := Set.Ioo_subset_Icc_self hr
      have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1.le
      by_cases hyK : y ∈ K
      · rw [Set.indicator_of_mem hyK]
        have hcomp_le : ‖fderiv ℝ (fun z ↦ φ (probFlowHeat P₀ r s₁ z)) y (gradLogHeatConv P₀ r y)‖ ≤
            ‖fderiv ℝ φ (probFlowHeat P₀ r s₁ y)‖ * Cfd * ‖gradLogHeatConv P₀ r y‖ := by
          rw [show (fun z ↦ φ (probFlowHeat P₀ r s₁ z)) = φ ∘ probFlowHeat P₀ r s₁ from rfl,
            fderiv_comp y (hφ.differentiable (by simp) _)
              ((contDiff_probFlowHeat P₀ hr_pos hs₁).differentiable (by simp) _),
            ContinuousLinearMap.comp_apply]
          refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))).trans ?_
          rw [← mul_assoc]; gcongr; exact hnorm_fd r hr_icc y hyK
        have htri : ‖F' r y‖ ≤ ‖Laplacian.laplacian (heatConv P₀ r) y‖ *
              ‖φ (probFlowHeat P₀ r s₁ y)‖ + ‖heatConv P₀ r y‖ * (‖fderiv ℝ φ
                (probFlowHeat P₀ r s₁ y)‖ * Cfd * ‖gradLogHeatConv P₀ r y‖) :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul]; gcongr)
        have hB_pt := hB₀ (r, y) ⟨hr_icc, hyK⟩; rw [Real.norm_of_nonneg (by positivity)] at hB_pt
        exact htri.trans (le_of_eq_of_le (by ring) (hB_pt.trans (le_max_left _ _)))
      · rw [Set.indicator_of_notMem hyK]; have hev0 := hvanish r hr_icc y hyK
        simp [F', hev0.self_of_nhds, show fderiv ℝ (fun z ↦ φ (probFlowHeat P₀ r s₁ z)) y = 0 by
          simpa using hev0.fderiv_eq]
    have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds ht)
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun r hr ↦
        (hF_int r hr).aestronglyMeasurable)
      (hF_int t ht) hF'_cont.aestronglyMeasurable (ae_of_all _ h_bound)
      ((integrableOn_const hK_cpt.measure_lt_top.ne).integrable_indicator hK_cpt.measurableSet)
      (ae_of_all _ fun y r hr ↦ hF_deriv r hr y)).2
    have hvc := hv_cpt t (Set.Ioo_subset_Icc_self ht)
    have hF'_eq : ∀ y, F' t y = φ (probFlowHeat P₀ t s₁ y) * Laplacian.laplacian (heatConv P₀ t) y +
        ⟪∇ (heatConv P₀ t) y, ∇ (fun z ↦ φ (probFlowHeat P₀ t s₁ z)) y⟫_ℝ := fun y ↦ by
      have hgrad_eq : gradLogHeatConv P₀ t y = (heatConv P₀ t y)⁻¹ • ∇ (heatConv P₀ t) y := by
        rw [gradLogHeatConv_def, show fderiv ℝ (fun z ↦ Real.log (heatConv P₀ t z)) y =
            (heatConv P₀ t y)⁻¹ • fderiv ℝ (heatConv P₀ t) y by
          simpa [Function.comp_def, smul_eq_mul] using
            ((Real.hasDerivAt_log (heatConv_pos P₀ ht_pos y).ne').comp_hasFDerivAt y
              (hu.differentiable (by simp) y).hasFDerivAt).fderiv, map_smul]; rfl
      dsimp only [F']; rw [mul_comm (Laplacian.laplacian (heatConv P₀ t) y), hgrad_eq, map_smul,
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (heatConv_pos P₀ ht_pos y).ne', one_mul,
        ← inner_gradient_left, real_inner_comm]
    have hint1 : Integrable (fun y ↦ φ (probFlowHeat P₀ t s₁ y) *
        Laplacian.laplacian (heatConv P₀ t) y) volume :=
      (hv.continuous.mul hu.continuous_laplacian).integrable_of_hasCompactSupport hvc.mul_right
    have hint2 : Integrable (fun y ↦
        ⟪∇ (heatConv P₀ t) y, ∇ (fun z ↦ φ (probFlowHeat P₀ t s₁ z)) y⟫_ℝ) volume :=
      (Continuous.inner ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (hu.continuous_fderiv (by simp))) ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (hv.continuous_fderiv (by simp)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hK_cpt fun y hy ↦ by
          by_contra hyK
          have hgv0 : ∇ (fun z ↦ φ (probFlowHeat P₀ t s₁ z)) y = 0 := by
            change (InnerProductSpace.toDual ℝ E).symm
              (fderiv ℝ (fun z ↦ φ (probFlowHeat P₀ t s₁ z)) y) = 0
            rw [(hvanish t (Set.Ioo_subset_Icc_self ht) y hyK).fderiv_eq]; simp
          exact hy (by simp [hgv0]))
    rwa [show ∫ y, F' t y = 0 by
      simp_rw [hF'_eq]
      rw [integral_add hint1 hint2, TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
        hu (hv.of_le (by simp)) hvc, add_neg_cancel]] at hderiv
  have huIcc : Set.uIcc s₀ s₁ ⊆ Set.Ioo a b := fun t ht ↦ by
    rcases Set.mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith [hs₀_ioo.1, hs₁_ioo.1], by linarith [hs₀_ioo.2, hs₁_ioo.2]⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hI_deriv t (huIcc ht)) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftc
  simpa only [F, probFlowHeat_init] using (sub_eq_zero.mp hftc.symm).symm

/-- Pushforward invariance of the heat-smoothed probability measure under `probFlowHeat`. -/
theorem heatMeasure_map_probFlowHeat {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    (volume.withDensity fun y ↦ ENNReal.ofReal (heatConv P₀ s₀ y)).map (probFlowHeat P₀ s₀ s₁) =
      volume.withDensity fun y ↦ ENNReal.ofReal (heatConv P₀ s₁ y) := by
  let E := EuclideanSpace ℝ (Fin d)
  have := isProbabilityMeasure_heatConv P₀ hs₀; have := isProbabilityMeasure_heatConv P₀ hs₁
  refine Measure.ext_of_integral_eq_on_compactlySupported fun ψ ↦ ?_
  rw [integral_map (contDiff_probFlowHeat P₀ hs₀ hs₁).continuous.measurable.aemeasurable
      (by fun_prop : Continuous fun x : E ↦ (ψ : E → ℝ) x).aestronglyMeasurable,
    TauCeti.Probability.integral_withDensity_ofReal
      (contDiff_heatConv P₀ hs₀).continuous.aemeasurable
      (ae_of_all _ fun _ ↦ (heatConv_pos P₀ hs₀ _).le),
    TauCeti.Probability.integral_withDensity_ofReal
      (contDiff_heatConv P₀ hs₁).continuous.aemeasurable
      (ae_of_all _ fun _ ↦ (heatConv_pos P₀ hs₁ _).le)]
  simp_rw [smul_eq_mul]
  obtain ⟨R₀, hR₀⟩ := ψ.hasCompactSupport.isBounded.subset_closedBall (0 : E)
  set R : ℝ := max R₀ 0 + 1
  have hR : 0 < R := by positivity
  let χ : E → ℝ := ⇑(invBumpFn d R hR)
  have hχ_mul : ∀ y, χ y * ψ y = ψ y := fun y ↦ by
    by_cases hy : y ∈ tsupport ψ
    · rw [show χ y = 1 from (invBumpFn d R hR).one_of_mem_closedBall
        (Metric.closedBall_subset_closedBall (by change R₀ ≤ R; linarith [le_max_left R₀ 0])
          (hR₀ hy)), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hdiff_le : ∀ ε : ℝ, 0 < ε → |(∫ y, heatConv P₀ s₀ y * ψ (probFlowHeat P₀ s₀ s₁ y)) -
      (∫ y, heatConv P₀ s₁ y * ψ y)| ≤ 2 * ε := fun ε hε ↦ by
    let ψb : E →ᵇ ℝ := ψ.toBoundedContinuousFunction
    obtain ⟨r, hr_unif, hr_pos⟩ := ((Metric.tendstoUniformly_iff.mp
      (TauCeti.tendstoUniformly_heatKernel_convolution ψb (by simpa [UniformContinuous,
        show (⇑ψb : E → ℝ) = ⇑ψ from rfl] using
        CompactlySupportedContinuousMapClass.uniformContinuous ψ)) ε hε).and
        self_mem_nhdsWithin).exists
    set φ : E → ℝ := fun y ↦ χ y * (TauCeti.heatKernel r ⋆ ⇑ψb) y
    have hφ_sm : ContDiff ℝ 2 φ := (invBumpFn d R hR).contDiff.mul
      ((TauCeti.contDiff_heatKernel_convolution hr_pos
        (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using ψb.norm_coe_le_norm z)).of_le
        (by simp))
    have hφ_supp : HasCompactSupport φ := (invBumpFn d R hR).hasCompactSupport.mul_right
    have hpt_err : ∀ z, |φ z - ψ z| ≤ ε := fun z ↦ by
      rw [← hχ_mul z, show ψ z = ψb z from rfl, ← mul_sub, abs_mul,
        abs_of_nonneg (invBumpFn d R hR).nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (invBumpFn d R hR).le_one).trans
        (by simpa [Real.dist_eq, abs_sub_comm] using (hr_unif z).le)
    have hint_err (s : ℝ) (hs : 0 < s) (f : E → E) (hf_c : Continuous f) :
        |(∫ y, heatConv P₀ s y * φ (f y)) - (∫ y, heatConv P₀ s y * ψ (f y))| ≤ ε := by
      obtain ⟨C, hC⟩ := hφ_sm.continuous.bounded_above_of_compact_support hφ_supp
      have h1 : Integrable (fun y ↦ heatConv P₀ s y * φ (f y)) volume := by
        simpa only [Function.comp_apply, mul_comm] using (integrable_heatConv P₀ hs).bdd_mul
          (hφ_sm.continuous.comp hf_c).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hC (f y))
      have h2 : Integrable (fun y ↦ heatConv P₀ s y * ψ (f y)) volume := by
        simpa only [Function.comp_apply, mul_comm] using (integrable_heatConv P₀ hs).bdd_mul
          ((by fun_prop : Continuous fun x : E ↦ (ψ : E → ℝ) x).comp hf_c).aestronglyMeasurable
          (ae_of_all _ fun y ↦ ψb.norm_coe_le_norm (f y))
      rw [← integral_sub h1 h2, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono (h1.sub h2).norm
        ((integrable_heatConv P₀ hs).mul_const ε) fun y ↦ ?_).trans_eq
          (by rw [integral_mul_const, integral_heatConv P₀ hs, one_mul]))
      rw [Pi.sub_apply, ← mul_sub, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (heatConv_pos P₀ hs y).le]
      exact mul_le_mul_of_nonneg_left (hpt_err (f y)) (heatConv_pos P₀ hs y).le
    have hE0 :=
      hint_err s₀ hs₀ (probFlowHeat P₀ s₀ s₁) (contDiff_probFlowHeat P₀ hs₀ hs₁).continuous
    have hE1 := hint_err s₁ hs₁ id continuous_id; dsimp only [id_eq] at hE1
    rw [integral_heatConv_mul_eq_of_contDiff_compactSupport P₀ hs₀ hs₁ hφ_sm hφ_supp,
      abs_sub_comm] at hE0
    exact (abs_sub_le _ (∫ y, heatConv P₀ s₁ y * φ y) _).trans (by linarith)
  by_contra hne
  exact absurd (hdiff_le (|(∫ y, heatConv P₀ s₀ y * ψ (probFlowHeat P₀ s₀ s₁ y)) -
    (∫ y, heatConv P₀ s₁ y * ψ y)| / 3) (by positivity))
    (by linarith [abs_pos.mpr (sub_ne_zero.mpr hne)])

private lemma tildeLaw_eq_map_heatMeasure {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    tildeLaw P₀ τ =
      (volume.withDensity fun y ↦ ENNReal.ofReal (heatConv P₀ (heatTime τ) y)).map
        (√(1 - τ) • ·) := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2; have hs1τ : 0 < √(1 - τ) := Real.sqrt_pos.mpr h1τ
  ext A hA
  rw [tildeLaw_eq_withDensity P₀ hτ, withDensity_apply _ hA, Measure.map_apply
      (measurable_const_smul _) hA, withDensity_apply _ ((measurable_const_smul _) hA),
    ← lintegral_indicator hA, ← lintegral_indicator ((measurable_const_smul _) hA)]
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    A.indicator fun x ↦ ENNReal.ofReal (heatConv P₀ (heatTime τ) ((√(1 - τ))⁻¹ • x))
  have hgm : Measurable g := Measurable.indicator (((contDiff_heatConv P₀ (heatTime_pos hτ)
    ).continuous.comp (continuous_const_smul _)).measurable.ennreal_ofReal) hA
  simp_rw [show ∀ y, ((√(1 - τ) • ·) ⁻¹' A).indicator
      (fun y ↦ ENNReal.ofReal (heatConv P₀ (heatTime τ) y)) y = g (√(1 - τ) • y) from fun y ↦ by
    by_cases hy : √(1 - τ) • y ∈ A <;>
      simp [g, Set.mem_preimage, hy, smul_smul, inv_mul_cancel₀ hs1τ.ne']]
  rw [← lintegral_map hgm (measurable_const_smul _), Measure.map_addHaar_smul volume hs1τ.ne',
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hgm]
  refine lintegral_congr fun x ↦ ?_
  rw [show |(√(1 - τ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹| = (1 - τ) ^ (-(d : ℝ) / 2)
    by rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hs1τ _)), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul h1τ.le, ← Real.rpow_neg h1τ.le]; congr 1; ring]
  by_cases hx : x ∈ A
  · dsimp only [g]; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, tildeDensity_def,
      ENNReal.ofReal_mul (Real.rpow_nonneg h1τ.le _)]
  · simp [g, hx]

/-- **Marginal pushforward invariance of the probability flow ODE** (`proof-lemma-disc.tex`):
for `τ₀, τ ∈ (0, 1)`, pushing forward `tildeLaw P₀ τ₀` by `probFlow P₀ τ₀ τ` recovers
`tildeLaw P₀ τ`, for any probability measure `P₀` without moment or support assumptions. -/
theorem tildeLaw_map_probFlow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1) :
    (tildeLaw P₀ τ₀).map (probFlow P₀ τ₀ τ) = tildeLaw P₀ τ := by
  have hsτ₀ : 0 < √(1 - τ₀) := Real.sqrt_pos.mpr (sub_pos.mpr hτ₀.2)
  rw [tildeLaw_eq_map_heatMeasure P₀ hτ₀, Measure.map_map
    (contDiff_probFlow P₀ hτ₀ hτ).continuous.measurable (measurable_const_smul _),
    show probFlow P₀ τ₀ τ ∘ (√(1 - τ₀) • ·) =
        (√(1 - τ) • ·) ∘ probFlowHeat P₀ (heatTime τ₀) (heatTime τ) from
      funext fun y ↦ by simp [probFlow_def, smul_smul, hsτ₀.ne'],
    ← Measure.map_map (measurable_const_smul _)
      (contDiff_probFlowHeat P₀ (heatTime_pos hτ₀) (heatTime_pos hτ)).continuous.measurable,
    heatMeasure_map_probFlowHeat P₀ (heatTime_pos hτ₀) (heatTime_pos hτ),
    ← tildeLaw_eq_map_heatMeasure P₀ hτ]

end PushforwardInvariance

end

end Papers.arxiv_2410_23285
