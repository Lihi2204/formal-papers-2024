module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Minimization of Dirichlet
   energy of j−degree mappings between annuli", arXiv:2405.08902,
   https://arxiv.org/abs/2405.08902v2, DOI: https://doi.org/10.1016/j.na.2024.113671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08902.FreeLagrangians

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Angular Derivative Free Lagrangian for Degree-$j$ Annular Mappings

This module formalizes the angular free-Lagrangian integral identity on the admissible degree-$j$
annular Sobolev class $\mathcal{H}_j(\mathbb{A}(r_1, r_2), \mathbb{A}(R_1, R_2))$ from David
Kalaj, *Minimization of Dirichlet energy of $j$-degree mappings between annuli*
(`arXiv:2405.08902v2`, Section 3, Equation `\eqref{easi1}`).

## Main declarations

* `Papers.arxiv_2405_08902.integral_angular_freeLagrangian_openAnnulus`:
  for $h \in \mathcal{H}_j(\mathbb{A}(r_1, r_2), \mathbb{A}(R_1, R_2))$ and $B$ continuous on
  $[r_1, r_2]$,
  $\int_{\mathbb{A}(r_1, r_2)} B(|z|) \mathrm{Im}(h_T(z) / h(z))\,dx\,dy =
  2\pi j \int_{r_1}^{r_2} B(t)\,dt$.

## Source correspondence

Corresponds to `arXiv:2405.08902v2` (`DegreeJEnergy.tex`), Section 3:

* Section 3:
  `Papers.arxiv_2405_08902.integral_angular_freeLagrangian_openAnnulus`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped ComplexConjugate ContDiff Convolution Distributions ENNReal Gradient
  RealInnerProductSpace Topology

namespace Papers.arxiv_2405_08902

open Complex

/-! ### 1. Exponential-Strip Measure Transport and Vertical Sobolev Slicing -/

section StripTransportAndSlicing

private lemma norm_exp_stripCoord (x τ : ℝ) :
    ‖Complex.exp ((x : ℂ) + (τ : ℂ) * I)‖ = Real.exp x := by
  simp [norm_exp]

private lemma fderiv_cexp_norm_le (w : ℂ) : ‖fderiv ℝ Complex.exp w‖ ≤ Real.exp w.re := by
  have hfd : fderiv ℝ Complex.exp w =
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (Complex.exp w)).restrictScalars ℝ :=
    ((hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ).fderiv
  rw [hfd]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v ↦ ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, norm_mul, norm_exp]
  exact (mul_comm _ _).le

private lemma setLIntegral_openAnnulus_strip {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (f : ℂ → ℝ≥0∞) :
    ∫⁻ z in openAnnulus r₁ r₂, f z =
      ∫⁻ p in Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi),
        ENNReal.ofReal (Real.exp (2 * p.1)) * f (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  rw [setLIntegral_openAnnulus_polar hr₁.le f]
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (Real.exp p.1, p.2)
  let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun p ↦
    (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hΦ_deriv : ∀ p : ℝ × ℝ, HasFDerivAt Φ (L p) p := fun p ↦
    ((Real.hasDerivAt_exp p.1).comp_hasFDerivAt p hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hL_det : ∀ p : ℝ × ℝ, (L p).det = Real.exp p.1 := fun p ↦ by
    change LinearMap.det (L p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = _
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [L, LinearMap.toMatrix_apply]
  have hinj : InjOn Φ (Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi)) :=
    fun _ _ _ _ heq ↦ Prod.ext (Real.exp_injective (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
  have himg : Φ '' (Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi)) =
      Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi) := by
    ext ⟨ρ, τ⟩
    simp only [Φ, mem_image, Prod.exists, mem_prod, mem_Ioo, Prod.mk.injEq]
    exact ⟨fun ⟨x, y, ⟨⟨hx1, hx2⟩, hy⟩, h1, h2⟩ ↦
        h1 ▸ h2 ▸ ⟨⟨(Real.log_lt_iff_lt_exp hr₁).mp hx1, (Real.lt_log_iff_exp_lt hr₂).mp hx2⟩, hy⟩,
      fun ⟨⟨hρ1, hρ2⟩, hτ⟩ ↦ ⟨Real.log ρ, τ,
        ⟨⟨Real.log_lt_log hr₁ hρ1, Real.log_lt_log (lt_trans hr₁ hρ1) hρ2⟩, hτ⟩,
        Real.exp_log (lt_trans hr₁ hρ1), rfl⟩⟩
  rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (ℝ × ℝ))
    (measurableSet_Ioo.prod measurableSet_Ioo) (fun p _ ↦ (hΦ_deriv p).hasFDerivWithinAt) hinj
    (fun p ↦ ENNReal.ofReal p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)))]
  refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ ?_
  dsimp only [Φ]
  rw [hL_det, abs_of_pos (Real.exp_pos p.1), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos p.1).le, ← Real.exp_add, ← two_mul, ofReal_exp,
    ← Complex.exp_add]

private lemma ae_strip_of_ae_openAnnulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {P : ℂ → Prop} (hP : ∀ᵐ z ∂(volume : Measure ℂ).restrict (openAnnulus r₁ r₂), P z) :
    ∀ᵐ p ∂((volume : Measure ℝ).restrict (Ioo (Real.log r₁) (Real.log r₂))).prod
      ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))),
      P (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  let S : Set ℂ := {z : ℂ | ¬ P z} ∩ openAnnulus r₁ r₂
  have hS0 : (volume : Measure ℂ) S = 0 := by
    rw [← Measure.restrict_apply' (isOpen_openAnnulus r₁ r₂).measurableSet]; exact ae_iff.mp hP
  let M : Set ℂ := toMeasurable (volume : Measure ℂ) S
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable (volume : Measure ℂ) S
  let Ψ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)
  have hΨ_meas : Measurable Ψ := by fun_prop
  have hlint : ∫⁻ p in Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi),
      ENNReal.ofReal (Real.exp (2 * p.1)) * M.indicator 1 (Ψ p) = 0 := by
    rw [← setLIntegral_openAnnulus_strip hr₁ hr (M.indicator 1)]
    exact le_antisymm ((setLIntegral_le_lintegral _ _).trans_eq
      ((lintegral_indicator_one hM_meas).trans
        (by rw [measure_toMeasurable, hS0]))) bot_le
  have hae_prod := (lintegral_eq_zero_iff
    ((measurable_const.mul measurable_fst).exp.ennreal_ofReal.mul
      ((measurable_one.indicator hM_meas).comp hΨ_meas))).mp hlint
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  filter_upwards [hae_prod, ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
    with ⟨x, τ⟩ h0 ⟨hx, _⟩
  have hind0 : M.indicator (1 : ℂ → ℝ≥0∞) (Ψ (x, τ)) = 0 :=
    (mul_eq_zero.mp h0).resolve_left (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hnotM : Ψ (x, τ) ∉ M := fun hm ↦ by simp [indicator_of_mem hm] at hind0
  have hmemA : Ψ (x, τ) ∈ openAnnulus r₁ r₂ := by
    rw [mem_openAnnulus, norm_exp_stripCoord]
    exact ⟨(Real.log_lt_iff_lt_exp hr₁).mp hx.1, (Real.lt_log_iff_exp_lt hr₂).mp hx.2⟩
  by_contra hnP
  exact hnotM (subset_toMeasurable (volume : Measure ℂ) S ⟨hnP, hmemA⟩)

private lemma ae_exp_of_ae_Ioo {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {P : ℝ → Prop} (hP : ∀ᵐ ρ ∂(volume : Measure ℝ).restrict (Ioo r₁ r₂), P ρ) :
    ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioo (Real.log r₁) (Real.log r₂)), P (Real.exp x) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  let S : Set ℝ := {ρ : ℝ | ¬ P ρ} ∩ Ioo r₁ r₂
  have hS0 : (volume : Measure ℝ) S = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Ioo]; exact ae_iff.mp hP
  let M : Set ℝ := toMeasurable (volume : Measure ℝ) S
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable (volume : Measure ℝ) S
  have hinj : InjOn Real.exp (Ioo (Real.log r₁) (Real.log r₂)) := Real.exp_injective.injOn
  have himg : Real.exp '' Ioo (Real.log r₁) (Real.log r₂) = Ioo r₁ r₂ := by
    ext ρ
    simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨x, ⟨hx1, hx2⟩, h1⟩ ↦
        h1 ▸ ⟨(Real.log_lt_iff_lt_exp hr₁).mp hx1, (Real.lt_log_iff_exp_lt hr₂).mp hx2⟩,
      fun ⟨hρ1, hρ2⟩ ↦ ⟨Real.log ρ,
        ⟨Real.log_lt_log hr₁ hρ1, Real.log_lt_log (lt_trans hr₁ hρ1) hρ2⟩,
        Real.exp_log (lt_trans hr₁ hρ1)⟩⟩
  have hlint : ∫⁻ x in Ioo (Real.log r₁) (Real.log r₂),
      ENNReal.ofReal (Real.exp x) * M.indicator 1 (Real.exp x) = 0 := by
    have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure ℝ)
      measurableSet_Ioo (f := Real.exp)
      (f' := fun x ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (Real.exp x))
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasFDerivAt.hasFDerivWithinAt)
      hinj (M.indicator 1)
    rw [himg] at h1
    have hdet : ∀ x : ℝ,
        ENNReal.ofReal |((ContinuousLinearMap.id ℝ ℝ).smulRight (Real.exp x)).det| =
          ENNReal.ofReal (Real.exp x) := fun x ↦ by
      simp [ContinuousLinearMap.det, abs_of_pos (Real.exp_pos x)]
    simp_rw [hdet] at h1
    rw [← h1]
    exact le_antisymm ((setLIntegral_le_lintegral _ _).trans_eq
      ((lintegral_indicator_one hM_meas).trans (by rw [measure_toMeasurable, hS0]))) bot_le
  have hae := (lintegral_eq_zero_iff
    (Real.measurable_exp.ennreal_ofReal.mul
      ((measurable_one.indicator hM_meas).comp Real.measurable_exp))).mp hlint
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x h0 hx
  have hind0 : M.indicator (1 : ℝ → ℝ≥0∞) (Real.exp x) = 0 :=
    (mul_eq_zero.mp h0).resolve_left (ENNReal.ofReal_pos.mpr (Real.exp_pos x)).ne'
  have hnotM : Real.exp x ∉ M := fun hm ↦ by simp [indicator_of_mem hm] at hind0
  by_contra hnP
  exact hnotM (subset_toMeasurable (volume : Measure ℝ) S
    ⟨hnP, ⟨(Real.log_lt_iff_lt_exp hr₁).mp hx.1, (Real.lt_log_iff_exp_lt hr₂).mp hx.2⟩⟩)

private lemma memLp_comp_exp_strip {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {E : Type*} [NormedAddCommGroup E]
    {g : ℂ → E} (hg : MemLp g 2 ((volume : Measure ℂ).restrict (openAnnulus r₁ r₂))) :
    MemLp (fun p : ℝ × ℝ ↦ g (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) 2
      (((volume : Measure ℝ).restrict (Ioo (Real.log r₁) (Real.log r₂))).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)))) := by
  let Ψ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)
  have hΨ_cont : Continuous Ψ := by fun_prop
  have hae_meas : AEStronglyMeasurable (g ∘ Ψ)
      (((volume : Measure ℝ).restrict (Ioo (Real.log r₁) (Real.log r₂))).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)))) := by
    obtain ⟨g', hg'_meas, hg'_ae⟩ := hg.aestronglyMeasurable
    exact ⟨g' ∘ Ψ, hg'_meas.comp_measurable hΨ_cont.measurable,
      ae_strip_of_ae_openAnnulus hr₁ hr hg'_ae⟩
  change eLpNorm (g ∘ Ψ) 2 _ < (∞ : ℝ≥0∞)
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hae_meas,
    Measure.prod_restrict, ← Measure.volume_eq_prod]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hle : ∫⁻ p in Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi),
      ‖g (Ψ p)‖ₑ ^ 2 ≤
      ENNReal.ofReal (r₁ ^ 2)⁻¹ *
        ∫⁻ p in Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi),
          ENNReal.ofReal (Real.exp (2 * p.1)) * ‖g (Ψ p)‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨x, τ⟩ ⟨hx, _⟩ ↦ ?_
    have hexp_ge : r₁ ^ 2 ≤ Real.exp (2 * x) := by
      have h1 : r₁ ≤ Real.exp x := ((Real.log_lt_iff_lt_exp hr₁).mp hx.1).le
      calc r₁ ^ 2 ≤ (Real.exp x) ^ 2 := sq_le_sq' (by linarith) h1
        _ = Real.exp (2 * x) := by rw [← Real.exp_nat_mul]; ring_nf
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    nth_rw 1 [← one_mul (‖g (Ψ (x, τ))‖ₑ ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le : (0 : ℝ≥0∞) ≤ _)
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    rw [le_inv_mul_iff₀ (pow_pos hr₁ 2), mul_one]
    exact hexp_ge
  refine hle.trans_lt ?_
  rw [← setLIntegral_openAnnulus_strip hr₁ hr (fun z ↦ ‖g z‖ₑ ^ 2)]
  have hg_lt := hg.eLpNorm_lt_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hg.aestronglyMeasurable] at hg_lt
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hg_lt
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_lt

private lemma memLp_deriv_comp_exp_strip {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {h : ℂ → ℂ} (hh : MemW12Planar (annulusOpens r₁ r₂) h) :
    MemLp (fun p : ℝ × ℝ ↦
        (weakFDerivPlanar (annulusOpens r₁ r₂) h
          (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))).comp
          (fderiv ℝ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) 2
      (((volume : Measure ℝ).restrict (Ioo (Real.log r₁) (Real.log r₂))).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)))) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  have hDh_Lp : MemLp (weakFDerivPlanar (annulusOpens r₁ r₂) h) 2
      ((volume : Measure ℂ).restrict (openAnnulus r₁ r₂)) :=
    hh.2.choose_spec.2.ae_eq (weakFDerivPlanar_ae_eq hh.2.choose_spec.1).symm
  have hcomp_Lp := memLp_comp_exp_strip hr₁ hr hDh_Lp
  let Ψ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)
  have hae_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (weakFDerivPlanar (annulusOpens r₁ r₂) h (Ψ p)).comp
        (fderiv ℝ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)))
      (((volume : Measure ℝ).restrict (Ioo (Real.log r₁) (Real.log r₂))).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)))) := by
    have hfd_cont : Continuous fun p : ℝ × ℝ ↦
        fderiv ℝ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I) :=
      ((Complex.contDiff_exp (n := 1)).continuous_fderiv one_ne_zero).comp (by fun_prop)
    exact (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).continuous₂.aestronglyMeasurable.comp_aemeasurable
      (hcomp_Lp.aestronglyMeasurable.aemeasurable.prodMk hfd_cont.aemeasurable)
  refine MemLp.of_le (hcomp_Lp.const_smul r₂) hae_meas ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ⟨x, τ⟩ ⟨hx, _⟩
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr₂.le]
  calc ‖(weakFDerivPlanar (annulusOpens r₁ r₂) h (Ψ (x, τ))).comp
          (fderiv ℝ Complex.exp ((x : ℂ) + (τ : ℂ) * I))‖
      ≤ ‖weakFDerivPlanar (annulusOpens r₁ r₂) h (Ψ (x, τ))‖ *
          ‖fderiv ℝ Complex.exp ((x : ℂ) + (τ : ℂ) * I)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖weakFDerivPlanar (annulusOpens r₁ r₂) h (Ψ (x, τ))‖ * Real.exp x := by
        gcongr
        simpa using fderiv_cexp_norm_le ((x : ℂ) + (τ : ℂ) * I)
    _ ≤ ‖weakFDerivPlanar (annulusOpens r₁ r₂) h (Ψ (x, τ))‖ * r₂ := by
        gcongr
        exact ((Real.lt_log_iff_exp_lt hr₂).mp hx.2).le
    _ = r₂ * ‖weakFDerivPlanar (annulusOpens r₁ r₂) h (Ψ (x, τ))‖ := mul_comm _ _

private lemma ae_memLp_two_prod_left {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : α × β → E} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y ↦ f (x, y)) 2 ν := by
  have hmeas := hf.aestronglyMeasurable.prodMk_left (μ := μ) (ν := ν)
  have hmeas2 : AEMeasurable (fun p ↦ ‖f p‖ₑ ^ 2) (μ.prod ν) :=
    hf.aestronglyMeasurable.eNorm.pow_const 2
  have hlint : ∫⁻ x, ∫⁻ y, ‖f (x, y)‖ₑ ^ 2 ∂ν ∂μ < ⊤ := by
    rw [← lintegral_prod (fun p ↦ ‖f p‖ₑ ^ 2) hmeas2]
    have hlt := hf.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hf.aestronglyMeasurable] at hlt
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hlt
  have hae_fin := ae_lt_top' hmeas2.lintegral_prod_right' hlint.ne
  filter_upwards [hmeas, hae_fin] with x hxm hxf
  dsimp only [MemLp]
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hxm]
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hxf

private lemma setIntegral_stripRect_eq_prod {a₁ a₂ b₁ b₂ : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    ∫ w in (stripSet a₁ a₂ ∩ {w : ℂ | b₁ < w.im ∧ w.im < b₂}), f w =
      ∫ p in Ioo a₁ a₂ ×ˢ Ioo b₁ b₂, f ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂) =
      stripSet a₁ a₂ ∩ {w : ℂ | b₁ < w.im ∧ w.im < b₂} := by
    ext w
    simp [mem_prod, mem_Ioo]
  rw [← hpre, ← Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (fun p ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * I))
    (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂)]
  refine setIntegral_congr_fun
    (Complex.measurableEquivRealProd.measurable (measurableSet_Ioo.prod measurableSet_Ioo))
    fun p _ ↦ ?_
  simp only [Complex.measurableEquivRealProd_apply, re_add_im]

private lemma bump_normed_symm_eq {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut)
    (t τ : ℝ) :
    (⟨rIn, rOut, hIn, hOut⟩ : ContDiffBump t).normed (volume : Measure ℝ) τ =
      (⟨rIn, rOut, hIn, hOut⟩ : ContDiffBump (0 : ℝ)).normed (volume : Measure ℝ) (τ - t) := by
  let βt : ContDiffBump t := ⟨rIn, rOut, hIn, hOut⟩
  let β0 : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, hIn, hOut⟩
  have hβ_eq : ∀ y : ℝ, βt y = β0 (y - t) := fun y ↦ by
    simp [βt, β0, ContDiffBump.toFun]
  have hint_eq : ∫ y : ℝ, βt y = ∫ y : ℝ, β0 y := by
    simp_rw [hβ_eq]
    exact integral_sub_right_eq_self β0 t
  dsimp only [ContDiffBump.normed_def]
  rw [hβ_eq, hint_eq]

private lemma hasWeakLineDerivOn_vertical_slice_of_strip {a₁ a₂ : ℝ}
    {u : ℂ → ℂ} {u' : ℂ → ℂ}
    (hu_line : TauCeti.HasWeakLineDerivOn (volume : Measure ℂ) (stripOpens a₁ a₂) u u' I)
    (hu_Lp : MemLp (fun p : ℝ × ℝ ↦ u ((p.1 : ℂ) + (p.2 : ℂ) * I)) 2
      (((volume : Measure ℝ).restrict (Ioo a₁ a₂)).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)))))
    (hu'_Lp : MemLp (fun p : ℝ × ℝ ↦ u' ((p.1 : ℂ) + (p.2 : ℂ) * I)) 2
      (((volume : Measure ℝ).restrict (Ioo a₁ a₂)).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))))) :
    ∀ᵐ (x : ℝ) ∂((volume : Measure ℝ).restrict (Ioo a₁ a₂)),
      TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⟨Ioo 0 (2 * Real.pi), isOpen_Ioo⟩
        (fun τ ↦ u ((x : ℂ) + (τ : ℂ) * I)) (fun τ ↦ u' ((x : ℂ) + (τ : ℂ) * I)) 1 := by
  let μa : Measure ℝ := (volume : Measure ℝ).restrict (Ioo a₁ a₂)
  let μτ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))
  have : IsFiniteMeasure μa :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μτ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hu_int : Integrable (fun p : ℝ × ℝ ↦ u ((p.1 : ℂ) + (p.2 : ℂ) * I)) (μa.prod μτ) :=
    hu_Lp.integrable one_le_two
  have hu'_int : Integrable (fun p : ℝ × ℝ ↦ u' ((p.1 : ℂ) + (p.2 : ℂ) * I)) (μa.prod μτ) :=
    hu'_Lp.integrable one_le_two
  have hsingle : ∀ (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo 0 (2 * Real.pi) →
      ∀ᵐ (x : ℝ) ∂μa,
        ∫ τ in Ioo 0 (2 * Real.pi), deriv ψ τ • u ((x : ℂ) + (τ : ℂ) * I) =
          -∫ τ in Ioo 0 (2 * Real.pi), ψ τ • u' ((x : ℂ) + (τ : ℂ) * I) := by
    intro ψ hψ hψs
    have hψc : HasCompactSupport ψ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self)
    obtain ⟨Cψ, hCψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
    have hdψ_cont : Continuous (deriv ψ) := (hψ.of_le (by simp)).continuous_deriv le_rfl
    obtain ⟨Cd, hCd⟩ := hdψ_cont.bounded_above_of_compact_support (hψc.deriv (𝕜 := ℝ))
    have hslice_u : Integrable (fun x : ℝ ↦ ∫ τ in Ioo 0 (2 * Real.pi),
        deriv ψ τ • u ((x : ℂ) + (τ : ℂ) * I)) μa := by
      have h1 : Integrable (fun p : ℝ × ℝ ↦ deriv ψ p.2 • u ((p.1 : ℂ) + (p.2 : ℂ) * I))
          (μa.prod μτ) :=
        Integrable.mono' (hu_int.norm.const_mul Cd)
          ((hdψ_cont.comp continuous_snd).aestronglyMeasurable.smul
            hu_int.aestronglyMeasurable) (Eventually.of_forall fun p ↦ by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (hCd p.2) (norm_nonneg _))
      exact h1.integral_prod_left
    have hslice_u' : Integrable (fun x : ℝ ↦ ∫ τ in Ioo 0 (2 * Real.pi),
        ψ τ • u' ((x : ℂ) + (τ : ℂ) * I)) μa := by
      have h1 : Integrable (fun p : ℝ × ℝ ↦ ψ p.2 • u' ((p.1 : ℂ) + (p.2 : ℂ) * I))
          (μa.prod μτ) :=
        Integrable.mono' (hu'_int.norm.const_mul Cψ)
          ((hψ.continuous.comp continuous_snd).aestronglyMeasurable.smul
            hu'_int.aestronglyMeasurable) (Eventually.of_forall fun p ↦ by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (hCψ p.2) (norm_nonneg _))
      exact h1.integral_prod_left
    have hae0 := (isOpen_Ioo (α := ℝ)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (IntegrableOn.locallyIntegrableOn (hslice_u.add hslice_u')) fun φ hφ hφc hφs ↦ ?_
    · filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mpr hae0] with x hx
      rw [Pi.add_apply, add_eq_zero_iff_eq_neg] at hx
      exact hx
    let Φ₁ : ℝ × ℝ → ℂ := fun p ↦
      (φ p.1 * deriv ψ p.2) • u ((p.1 : ℂ) + (p.2 : ℂ) * I)
    let Φ₂ : ℝ × ℝ → ℂ := fun p ↦
      (φ p.1 * ψ p.2) • u' ((p.1 : ℂ) + (p.2 : ℂ) * I)
    obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    have hΦ₁_int : Integrable Φ₁ (μa.prod μτ) := by
      refine Integrable.mono' (hu_int.norm.const_mul (Cφ * Cd))
        (((hφ.continuous.comp continuous_fst).mul
          (hdψ_cont.comp continuous_snd)).aestronglyMeasurable.smul hu_int.aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ ?_)
      change ‖(φ p.1 * deriv ψ p.2) • u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ≤
          (Cφ * Cd) * ‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖
      rw [norm_smul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hCφ p.1) (hCd p.2) (norm_nonneg _)
        (le_trans (norm_nonneg _) (hCφ p.1))) (norm_nonneg _)
    have hΦ₂_int : Integrable Φ₂ (μa.prod μτ) := by
      refine Integrable.mono' (hu'_int.norm.const_mul (Cφ * Cψ))
        (((hφ.continuous.comp continuous_fst).mul
          (hψ.continuous.comp continuous_snd)).aestronglyMeasurable.smul
          hu'_int.aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_)
      change ‖(φ p.1 * ψ p.2) • u' ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ≤
          (Cφ * Cψ) * ‖u' ((p.1 : ℂ) + (p.2 : ℂ) * I)‖
      rw [norm_smul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hCφ p.1) (hCψ p.2) (norm_nonneg _)
        (le_trans (norm_nonneg _) (hCφ p.1))) (norm_nonneg _)
    let G : ℂ → ℝ := fun w ↦ φ w.re * ψ w.im
    have hG_cd : ContDiff ℝ ∞ G := (hφ.comp reCLM.contDiff).mul (hψ.comp imCLM.contDiff)
    let K : Set ℂ := Complex.equivRealProdCLM ⁻¹' (tsupport φ ×ˢ tsupport ψ)
    have hK_cpt : IsCompact K :=
      Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
        (hφc.isCompact.prod hψc.isCompact)
    have hG_supp : tsupport G ⊆ K := by
      refine closure_minimal (fun w hw ↦ ?_) hK_cpt.isClosed
      by_contra hnot
      simp only [K, mem_preimage, Complex.equivRealProdCLM_apply, mem_prod, not_and_or] at hnot
      rcases hnot with h1 | h2
      · exact hw (by simp [G, image_eq_zero_of_notMem_tsupport h1])
      · exact hw (by simp [G, image_eq_zero_of_notMem_tsupport h2])
    have hG_cs : HasCompactSupport G := hK_cpt.of_isClosed_subset (isClosed_tsupport G) hG_supp
    have hG_strip : tsupport G ⊆ stripSet a₁ a₂ :=
      hG_supp.trans fun w hw ↦ hφs (mem_prod.mp hw).1
    have hG_line : ∀ w : ℂ, lineDeriv ℝ G w I = φ w.re * deriv ψ w.im := fun w ↦ by
      have him : HasDerivAt (fun t : ℝ ↦ w.im + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add w.im
      have hψd : HasDerivAt ψ (deriv ψ w.im) (w.im + 0) := by
        rw [add_zero]
        exact ((hψ.of_le (by simp)).differentiable one_ne_zero w.im).hasDerivAt
      have hcomp : HasDerivAt (fun t : ℝ ↦ ψ (w.im + t)) (deriv ψ w.im * 1) 0 := hψd.comp 0 him
      have hd : HasDerivAt (fun t : ℝ ↦ G (w + t • I)) (φ w.re * deriv ψ w.im) 0 := by
        have hre : (fun t : ℝ ↦ G (w + t • I)) = fun t : ℝ ↦ φ w.re * ψ (w.im + t) := by
          ext t; simp [G, real_smul]
        rw [hre]
        simpa using hcomp.const_mul (φ w.re)
      exact hd.deriv
    have hpair := (TauCeti.hasWeakLineDerivOn_iff_testFunction.mp hu_line).2.2.2
      ⟨G, hG_cd, hG_cs, hG_strip⟩
    rw [← sub_eq_zero, sub_neg_eq_add] at hpair
    have hrect_sub : K ⊆ stripSet a₁ a₂ ∩ {w : ℂ | 0 < w.im ∧ w.im < 2 * Real.pi} :=
      fun w hw ↦ ⟨hφs (mem_prod.mp hw).1, hψs (mem_prod.mp hw).2⟩
    have hG_zero_out : ∀ w ∉ stripSet a₁ a₂ ∩ {w : ℂ | 0 < w.im ∧ w.im < 2 * Real.pi},
        G w = 0 := fun w hw ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hw (hrect_sub (hG_supp hm))
    have hdG_zero_out : ∀ w ∉ stripSet a₁ a₂ ∩ {w : ℂ | 0 < w.im ∧ w.im < 2 * Real.pi},
        lineDeriv ℝ G w I = 0 := fun w hw ↦ by
      have hnotG : w ∉ tsupport G := fun hm ↦ hw (hrect_sub (hG_supp hm))
      have hev : G =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hnotG
      rw [((hG_cd.of_le (by simp)).differentiable one_ne_zero w).lineDeriv_eq_fderiv,
        hev.fderiv_eq, fderiv_zero]
      simp
    have hint_eq1 : ∫ x in Ioo a₁ a₂, φ x •
        ∫ τ in Ioo 0 (2 * Real.pi), deriv ψ τ • u ((x : ℂ) + (τ : ℂ) * I) =
        ∫ w : ℂ, lineDeriv ℝ G w I • u w := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
          (s := stripSet a₁ a₂ ∩ {w : ℂ | 0 < w.im ∧ w.im < 2 * Real.pi}) fun w hw ↦ by
          rw [hdG_zero_out w hw, zero_smul],
        setIntegral_stripRect_eq_prod]
      have hprod1 : (∫ p in Ioo a₁ a₂ ×ˢ Ioo 0 (2 * Real.pi),
          lineDeriv ℝ G ((p.1 : ℂ) + (p.2 : ℂ) * I) I • u ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
          ∫ p, Φ₁ p ∂(μa.prod μτ) := by
        dsimp only [μa, μτ]
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
        refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ ?_
        simp [Φ₁, G, hG_line, mul_smul]
      rw [hprod1, MeasureTheory.integral_prod _ hΦ₁_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      dsimp only [Φ₁]
      rw [← integral_smul (φ x)]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      rw [mul_smul]
    have hint_eq2 : ∫ x in Ioo a₁ a₂, φ x •
        ∫ τ in Ioo 0 (2 * Real.pi), ψ τ • u' ((x : ℂ) + (τ : ℂ) * I) =
        ∫ w : ℂ, G w • u' w := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
          (s := stripSet a₁ a₂ ∩ {w : ℂ | 0 < w.im ∧ w.im < 2 * Real.pi}) fun w hw ↦ by
          rw [hG_zero_out w hw, zero_smul],
        setIntegral_stripRect_eq_prod]
      have hprod2 : (∫ p in Ioo a₁ a₂ ×ˢ Ioo 0 (2 * Real.pi),
          G ((p.1 : ℂ) + (p.2 : ℂ) * I) • u' ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
          ∫ p, Φ₂ p ∂(μa.prod μτ) := by
        dsimp only [μa, μτ]
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
        refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ ?_
        simp [Φ₂, G, mul_smul]
      rw [hprod2, MeasureTheory.integral_prod _ hΦ₂_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      dsimp only [Φ₂]
      rw [← integral_smul (φ x)]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      rw [mul_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a₁ a₂) fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφs hm), zero_smul]]
    simp only [Pi.add_apply, smul_add]
    have h1_int : Integrable (fun x ↦ φ x •
        ∫ τ in Ioo 0 (2 * Real.pi), deriv ψ τ • u ((x : ℂ) + (τ : ℂ) * I)) μa := by
      refine hΦ₁_int.integral_prod_left.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Φ₁]; simp_rw [mul_smul]; exact integral_smul (φ x) _
    have h2_int : Integrable (fun x ↦ φ x •
        ∫ τ in Ioo 0 (2 * Real.pi), ψ τ • u' ((x : ℂ) + (τ : ℂ) * I)) μa := by
      refine hΦ₂_int.integral_prod_left.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Φ₂]; simp_rw [mul_smul]; exact integral_smul (φ x) _
    rw [integral_add h1_int h2_int, hint_eq1, hint_eq2]
    exact hpair
  let β₀ : ContDiffBump Real.pi :=
    ⟨Real.pi / 4, Real.pi / 2, by positivity, by linarith [Real.pi_pos]⟩
  let η : ℝ → ℝ := β₀.normed (volume : Measure ℝ)
  have hη_cd : ContDiff ℝ ∞ η := β₀.contDiff_normed
  have hη_cs : HasCompactSupport η := β₀.hasCompactSupport_normed
  have hη_supp : tsupport η ⊆ Ioo 0 (2 * Real.pi) := by
    rw [show tsupport η = Metric.closedBall Real.pi β₀.rOut from β₀.tsupport_normed_eq,
      Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by dsimp [β₀]; linarith [Real.pi_pos])
      (by dsimp [β₀]; linarith [Real.pi_pos])
  have hη_int : ∫ τ : ℝ, η τ = 1 := β₀.integral_normed
  let rSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hrSeq_pos : ∀ n : ℕ, 0 < rSeq n := fun n ↦ by dsimp [rSeq]; positivity
  let goodPair : ℚ × ℕ → Prop := fun p ↦
    rSeq p.2 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 2 * Real.pi - rSeq p.2
  let testOfPair : (p : ℚ × ℕ) → goodPair p →
      {ψ : ℝ → ℝ // ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Ioo 0 (2 * Real.pi) ∧
        deriv ψ = (⟨rSeq p.2 / 2, rSeq p.2, half_pos (hrSeq_pos p.2),
          half_lt_self (hrSeq_pos p.2)⟩ : ContDiffBump (p.1 : ℝ)).normed
            (volume : Measure ℝ) - η} :=
    fun p hp ↦ by
      let βp : ContDiffBump (p.1 : ℝ) :=
        ⟨rSeq p.2 / 2, rSeq p.2, half_pos (hrSeq_pos p.2), half_lt_self (hrSeq_pos p.2)⟩
      let ρp : ℝ → ℝ := βp.normed (volume : Measure ℝ)
      have hρp_supp : tsupport ρp ⊆ Ioo 0 (2 * Real.pi) := by
        rw [show tsupport ρp = Metric.closedBall (p.1 : ℝ) βp.rOut from βp.tsupport_normed_eq,
          Real.closedBall_eq_Icc]
        exact Icc_subset_Ioo (by dsimp [βp]; linarith [hp.1]) (by dsimp [βp]; linarith [hp.2])
      have hint0 : ∫ τ : ℝ, (ρp τ - η τ) = 0 := by
        rw [integral_sub ((βp.contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport
          βp.hasCompactSupport_normed)
          (hη_cd.continuous.integrable_of_hasCompactSupport hη_cs),
          βp.integral_normed, hη_int, sub_self]
      have hex : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Ioo 0 (2 * Real.pi) ∧
          deriv ψ = ρp - η :=
        ((βp.contDiff_normed (n := ⊤)).sub hη_cd).exists_contDiff_deriv_eq_of_integral_eq_zero
          ((tsupport_sub _ _).trans (union_subset hρp_supp hη_supp)) hint0
      exact ⟨hex.choose, hex.choose_spec⟩
  have hae_pairs : ∀ᵐ (x : ℝ) ∂μa,
      ∀ (p : ℚ × ℕ) (hp : goodPair p),
        ∫ τ in Ioo 0 (2 * Real.pi),
          deriv (testOfPair p hp).1 τ • u ((x : ℂ) + (τ : ℂ) * I) =
        -∫ τ in Ioo 0 (2 * Real.pi),
          (testOfPair p hp).1 τ • u' ((x : ℂ) + (τ : ℂ) * I) := by
    refine ae_all_iff.mpr fun p ↦ ?_
    by_cases hp : goodPair p
    · filter_upwards [hsingle (testOfPair p hp).1 (testOfPair p hp).2.1 (testOfPair p hp).2.2.1]
        with x hx _
      exact hx
    · exact Eventually.of_forall fun _ h ↦ (hp h).elim
  filter_upwards [hu_int.prod_right_ae, hu'_int.prod_right_ae, hae_pairs] with x hfu hfu' hpairs
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
    ⟨inferInstance, IntegrableOn.locallyIntegrableOn hfu,
      IntegrableOn.locallyIntegrableOn hfu', fun φ ↦ ?_⟩
  let f : ℝ → ℂ := fun τ ↦ u ((x : ℂ) + (τ : ℂ) * I)
  let g : ℝ → ℂ := fun τ ↦ u' ((x : ℂ) + (τ : ℂ) * I)
  have hφ_cd : ContDiff ℝ ∞ (φ : ℝ → ℝ) := φ.contDiff
  have hdφ_cont : Continuous (deriv (φ : ℝ → ℝ)) := (hφ_cd.of_le (by simp)).continuous_deriv le_rfl
  obtain ⟨Cd, hCd⟩ := hdφ_cont.bounded_above_of_compact_support (φ.hasCompactSupport.deriv (𝕜 := ℝ))
  have hdφ_zero_out : ∀ t ∉ Ioo 0 (2 * Real.pi), deriv (φ : ℝ → ℝ) t = 0 := fun t ht ↦
    Function.notMem_support.mp fun h ↦ ht (φ.tsupport_subset (support_deriv_subset h))
  have hφ_zero_out : ∀ t ∉ Ioo 0 (2 * Real.pi), (φ : ℝ → ℝ) t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ ht (φ.tsupport_subset h)
  have hdφ_int_zero : ∫ t in Ioo 0 (2 * Real.pi), deriv (φ : ℝ → ℝ) t = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_deriv_eq_sub
        (fun t _ ↦ (hφ_cd.of_le (by simp)).differentiable one_ne_zero t)
        (hdφ_cont.intervalIntegrable _ _),
      hφ_zero_out (2 * Real.pi) (by simp), hφ_zero_out 0 (by simp), sub_self]
  let κ : ℕ → ℝ → ℝ := fun n ↦
    (⟨rSeq n / 2, rSeq n, half_pos (hrSeq_pos n), half_lt_self (hrSeq_pos n)⟩ :
      ContDiffBump (0 : ℝ)).normed (volume : Measure ℝ)
  have hκ_cd : ∀ n, ContDiff ℝ ∞ (κ n) := fun n ↦ ContDiffBump.contDiff_normed _
  have hκ_cs : ∀ n, HasCompactSupport (κ n) := fun n ↦ ContDiffBump.hasCompactSupport_normed _
  have hκ_nonneg : ∀ n y, 0 ≤ κ n y := fun n y ↦ ContDiffBump.nonneg_normed _ y
  have hκ_int : ∀ n, ∫ y : ℝ, κ n y = 1 := fun n ↦ ContDiffBump.integral_normed _
  have hκ_supp : ∀ n y, rSeq n < |y| → κ n y = 0 := fun n y hy ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
    rw [ContDiffBump.tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
    exact hy.not_ge hm
  have hreal_t : ∀ (n : ℕ) (t : ℝ), t ∈ Ioo (rSeq n) (2 * Real.pi - rSeq n) →
      ∫ τ in Ioo 0 (2 * Real.pi), (κ n (τ - t) - η τ) • f τ =
        -∫ τ in Ioo 0 (2 * Real.pi), (∫ s in (0 : ℝ)..τ, (κ n (s - t) - η s)) • g τ := by
    intro n t ht
    obtain ⟨Mκ, hMκ⟩ := (hκ_cd n).continuous.bounded_above_of_compact_support (hκ_cs n)
    obtain ⟨Mη, hMη⟩ := hη_cd.continuous.bounded_above_of_compact_support hη_cs
    let LHS : ℝ → ℂ := fun s ↦ ∫ τ in Ioo 0 (2 * Real.pi), (κ n (τ - s) - η τ) • f τ
    let RHS : ℝ → ℂ := fun s ↦
      -∫ τ in Ioo 0 (2 * Real.pi), (∫ r in (0 : ℝ)..τ, (κ n (r - s) - η r)) • g τ
    have hLHS_cont : Continuous LHS := by
      refine continuous_of_dominated (bound := fun τ ↦ (Mκ + Mη) * ‖f τ‖)
        (fun s ↦ (((hκ_cd n).continuous.comp (continuous_id.sub continuous_const)).sub
          hη_cd.continuous).aestronglyMeasurable.smul hfu.aestronglyMeasurable)
        (fun s ↦ Eventually.of_forall fun τ ↦ ?_)
        (hfu.norm.const_mul (Mκ + Mη))
        (Eventually.of_forall fun τ ↦ (((hκ_cd n).continuous.comp
          (continuous_const.sub continuous_id)).sub continuous_const).smul continuous_const)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        ((abs_sub _ _).trans (add_le_add (hMκ _) (hMη _))) (norm_nonneg _)
    have hRHS_cont : Continuous RHS := by
      refine Continuous.neg (continuous_of_dominated
        (bound := fun τ ↦ ((Mκ + Mη) * (2 * Real.pi)) * ‖g τ‖)
        (fun s ↦ ?_) (fun s ↦ ?_) (hfu'.norm.const_mul ((Mκ + Mη) * (2 * Real.pi))) ?_)
      · have hint_cont : Continuous fun τ : ℝ ↦ ∫ r in (0 : ℝ)..τ, (κ n (r - s) - η r) :=
          intervalIntegral.continuous_primitive (fun a b ↦
            (((hκ_cd n).continuous.comp (continuous_id.sub continuous_const)).sub
              hη_cd.continuous).intervalIntegrable a b) 0
        exact hint_cont.aestronglyMeasurable.smul hfu'.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hlen : |τ - 0| ≤ 2 * Real.pi := by
          rw [sub_zero, abs_of_pos hτ.1]; exact hτ.2.le
        have hbnd : ∀ r ∈ uIoc 0 τ, ‖κ n (r - s) - η r‖ ≤ Mκ + Mη := fun r _ ↦
          (abs_sub _ _).trans (add_le_add (hMκ _) (hMη _))
        have hM_nn : 0 ≤ Mκ + Mη :=
          add_nonneg ((abs_nonneg _).trans (hMκ 0)) ((abs_nonneg _).trans (hMη 0))
        exact (intervalIntegral.norm_integral_le_of_norm_le_const hbnd).trans
          (mul_le_mul_of_nonneg_left hlen hM_nn)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have hprim_cont : Continuous fun s : ℝ ↦ ∫ r in (0 : ℝ)..τ, (κ n (r - s) - η r) := by
          simp_rw [intervalIntegral.integral_of_le hτ.1.le]
          refine continuous_of_dominated (bound := fun _ ↦ Mκ + Mη)
            (fun s ↦ (((hκ_cd n).continuous.comp (continuous_id.sub continuous_const)).sub
              hη_cd.continuous).aestronglyMeasurable)
            (fun s ↦ Eventually.of_forall fun r ↦
              (abs_sub _ _).trans (add_le_add (hMκ _) (hMη _)))
            (integrableOn_const (hs := by simp [Real.volume_Ioc]))
            (Eventually.of_forall fun r ↦ (((hκ_cd n).continuous.comp
              (continuous_const.sub continuous_id)).sub continuous_const))
        exact hprim_cont.smul continuous_const
    have hrat_eq : ∀ q : ℚ, (q : ℝ) ∈ Ioo (rSeq n) (2 * Real.pi - rSeq n) → LHS q = RHS q := by
      intro q hq
      have hqp : goodPair (q, n) := hq
      have hpair_q := hpairs (q, n) hqp
      let ψq := (testOfPair (q, n) hqp).1
      have hψq_cd := (testOfPair (q, n) hqp).2.1
      have hψq_supp := (testOfPair (q, n) hqp).2.2.1
      have hψq_deriv := (testOfPair (q, n) hqp).2.2.2
      have hψq_eq : ∀ τ : ℝ, ψq τ = ∫ r in (0 : ℝ)..τ, (κ n (r - q) - η r) := fun τ ↦ by
        have h0 : ψq 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
          have := hψq_supp hm; simp at this
        have hftc := intervalIntegral.integral_deriv_eq_sub
          (fun r _ ↦ (hψq_cd.of_le (by simp)).differentiable one_ne_zero r)
          (((hψq_cd.of_le (by simp)).continuous_deriv le_rfl).intervalIntegrable 0 τ)
        change ∫ y in (0 : ℝ)..τ, deriv ψq y = ψq τ - ψq 0 at hftc
        rw [h0, sub_zero, hψq_deriv] at hftc
        refine hftc.symm.trans (intervalIntegral.integral_congr fun r _ ↦ ?_)
        simp only [Pi.sub_apply]
        rw [bump_normed_symm_eq]
      have hLHS_q : LHS q =
          ∫ τ in Ioo 0 (2 * Real.pi), deriv ψq τ • f τ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
        rw [hψq_deriv]; simp only [Pi.sub_apply]
        rw [bump_normed_symm_eq]
      have hRHS_q : RHS q = -∫ τ in Ioo 0 (2 * Real.pi), ψq τ • g τ := by
        dsimp [RHS]; congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
        rw [hψq_eq]
      rw [hLHS_q, hRHS_q, hpair_q]
    have hdense : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
    have hmem_nhds : Ioo (rSeq n) (2 * Real.pi - rSeq n) ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    let S : Set ℝ := {s : ℝ | s ∈ Ioo (rSeq n) (2 * Real.pi - rSeq n) ∧ ∃ q : ℚ, (q : ℝ) = s}
    have hnet : Filter.NeBot (𝓝 t ⊓ Filter.principal S) := by
      rw [Filter.neBot_iff, Ne, Filter.inf_principal_eq_bot]
      intro hnot
      obtain ⟨U, hU_sub, hU_open, htU⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hmem_nhds hnot)
      obtain ⟨q, hq⟩ := hdense.exists_mem_open hU_open ⟨t, htU⟩
      exact (hU_sub hq).2 ⟨(hU_sub hq).1, q, rfl⟩
    refine tendsto_nhds_unique (f := LHS) (l := 𝓝 t ⊓ Filter.principal S) ?_ ?_
    · exact hLHS_cont.continuousAt.tendsto.mono_left inf_le_left
    · exact (hRHS_cont.continuousAt.tendsto.mono_left inf_le_left).congr'
        (Filter.mem_inf_of_right (Filter.mem_principal.mpr
          fun s (hs : s ∈ S) ↦ by obtain ⟨hs1, q, rfl⟩ := hs; exact (hrat_eq q hs1).symm))
  have hexists_N₀ : ∃ N₀ : ℕ, ∀ n ≥ N₀, tsupport (φ : ℝ → ℝ) ⊆
      Ioo (rSeq n) (2 * Real.pi - rSeq n) := by
    by_cases hne : (tsupport (φ : ℝ → ℝ)).Nonempty
    · obtain ⟨α, hα_mem, hα_min⟩ :=
        φ.hasCompactSupport.exists_isMinOn hne continuous_id.continuousOn
      obtain ⟨β, hβ_mem, hβ_max⟩ :=
        φ.hasCompactSupport.exists_isMaxOn hne continuous_id.continuousOn
      have hα_pos : 0 < α := (φ.tsupport_subset hα_mem).1
      have hβ_lt : β < 2 * Real.pi := (φ.tsupport_subset hβ_mem).2
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / min α (2 * Real.pi - β))
      refine ⟨N₀, fun n hn t ht ↦ ?_⟩
      have hmin_pos : 0 < min α (2 * Real.pi - β) := lt_min hα_pos (sub_pos.mpr hβ_lt)
      have hrn_lt : rSeq n < min α (2 * Real.pi - β) := by
        dsimp [rSeq]
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hmin_pos).mp hN₀
        have h2 : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        nlinarith
      have htb : t ≤ β := hβ_max ht
      exact ⟨lt_of_lt_of_le (lt_of_lt_of_le hrn_lt (min_le_left _ _)) (hα_min ht),
        lt_of_le_of_lt htb (by linarith [lt_of_lt_of_le hrn_lt (min_le_right _ _)])⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun _ _ ↦ hne ▸ empty_subset _⟩
  obtain ⟨N₀, hN₀⟩ := hexists_N₀
  have hconv_LHS : Tendsto (fun n ↦ ∫ t in Ioo 0 (2 * Real.pi),
      deriv (φ : ℝ → ℝ) t • ∫ τ in Ioo 0 (2 * Real.pi), (κ n (τ - t) - η τ) • f τ)
      atTop (𝓝 (∫ τ in Ioo 0 (2 * Real.pi), deriv (φ : ℝ → ℝ) τ • f τ)) := by
    let I_n : ℕ → ℝ → ℝ := fun n τ ↦ ∫ t in Ioo 0 (2 * Real.pi), deriv (φ : ℝ → ℝ) t * κ n (τ - t)
    have hstep_eq : ∀ n, (∫ t in Ioo 0 (2 * Real.pi),
        deriv (φ : ℝ → ℝ) t • ∫ τ in Ioo 0 (2 * Real.pi), (κ n (τ - t) - η τ) • f τ) =
        ∫ τ in Ioo 0 (2 * Real.pi), I_n n τ • f τ := by
      intro n
      obtain ⟨Mκ, hMκ⟩ := (hκ_cd n).continuous.bounded_above_of_compact_support (hκ_cs n)
      obtain ⟨Mη, hMη⟩ := hη_cd.continuous.bounded_above_of_compact_support hη_cs
      have hint_prod : Integrable (fun p : ℝ × ℝ ↦
          deriv (φ : ℝ → ℝ) p.1 • ((κ n (p.2 - p.1) - η p.2) • f p.2)) (μτ.prod μτ) := by
        refine Integrable.mono' ((hfu.norm.const_mul (Cd * (Mκ + Mη))).comp_snd (μ := μτ))
          (((hdφ_cont.comp continuous_fst).aestronglyMeasurable.smul
            ((((hκ_cd n).continuous.comp (continuous_snd.sub continuous_fst)).sub
              (hη_cd.continuous.comp continuous_snd)).aestronglyMeasurable.smul
              (hfu.aestronglyMeasurable.comp_snd (μ := μτ)))))
          (Eventually.of_forall fun p ↦ ?_)
        change ‖deriv (φ : ℝ → ℝ) p.1 • ((κ n (p.2 - p.1) - η p.2) • f p.2)‖ ≤
            (Cd * (Mκ + Mη)) * ‖f p.2‖
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hCd p.1)
          ((abs_sub _ _).trans (add_le_add (hMκ _) (hMη _))) (abs_nonneg _)
          (le_trans (abs_nonneg _) (hCd p.1))) (norm_nonneg _)
      simp_rw [← integral_smul]
      change ∫ t, ∫ τ, deriv (φ : ℝ → ℝ) t • ((κ n (τ - t) - η τ) • f τ) ∂μτ ∂μτ =
        ∫ τ, I_n n τ • f τ ∂μτ
      rw [← MeasureTheory.integral_prod _ hint_prod, MeasureTheory.integral_prod_symm _ hint_prod]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      have hinner : (∫ t in Ioo 0 (2 * Real.pi),
          deriv (φ : ℝ → ℝ) t • ((κ n (τ - t) - η τ) • f τ)) =
          (∫ t in Ioo 0 (2 * Real.pi), deriv (φ : ℝ → ℝ) t * (κ n (τ - t) - η τ)) • f τ := by
        simp_rw [← mul_smul]
        exact integral_smul_const _ (f τ)
      rw [hinner]
      congr 1
      have hint1 : IntegrableOn (fun t ↦ deriv (φ : ℝ → ℝ) t * κ n (τ - t))
          (Ioo 0 (2 * Real.pi)) volume :=
        (hdφ_cont.mul ((hκ_cd n).continuous.comp (continuous_const.sub continuous_id))).continuousOn
          |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hint2 : IntegrableOn (fun t ↦ deriv (φ : ℝ → ℝ) t * η τ)
          (Ioo 0 (2 * Real.pi)) volume :=
        (hdφ_cont.mul continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      simp_rw [mul_sub]
      rw [integral_sub hint1 hint2, integral_mul_const, hdφ_int_zero, zero_mul, sub_zero]
    simp_rw [hstep_eq]
    refine tendsto_integral_of_dominated_convergence (fun τ ↦ Cd * ‖f τ‖)
      (fun n ↦ ?_) (hfu.norm.const_mul Cd) (fun n ↦ Eventually.of_forall fun τ ↦ ?_) ?_
    · have hIn_cont : Continuous (I_n n) := by
        refine continuous_of_dominated (bound := fun t ↦ |deriv (φ : ℝ → ℝ) t| *
            (SupSet.sSup (range (κ n))))
          (fun τ ↦ (hdφ_cont.mul ((hκ_cd n).continuous.comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable)
          (fun τ ↦ Eventually.of_forall fun t ↦ ?_)
          ((hdφ_cont.norm.integrable_of_hasCompactSupport
            (φ.hasCompactSupport.deriv (𝕜 := ℝ)).norm).integrableOn.mul_const _)
          (Eventually.of_forall fun t ↦ continuous_const.mul ((hκ_cd n).continuous.comp
            (continuous_id.sub continuous_const)))
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_of_nonneg (hκ_nonneg n _)]
        exact le_csSup ((hκ_cd n).continuous.bddAbove_range_of_hasCompactSupport (hκ_cs n))
          (mem_range_self _)
      exact hIn_cont.aestronglyMeasurable.smul hfu.aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      dsimp only [I_n]
      rw [← Real.norm_eq_abs]
      calc ‖∫ t in Ioo 0 (2 * Real.pi), deriv (φ : ℝ → ℝ) t * κ n (τ - t)‖
          ≤ ∫ t in Ioo 0 (2 * Real.pi), ‖deriv (φ : ℝ → ℝ) t * κ n (τ - t)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioo 0 (2 * Real.pi), Cd * κ n (τ - t) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (((hκ_cd n).continuous.comp (continuous_const.sub continuous_id)).continuousOn
                |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self |>.const_mul Cd)
              (Eventually.of_forall fun t ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hκ_nonneg n _)]
            exact mul_le_mul_of_nonneg_right (hCd t) (hκ_nonneg n _)
        _ = Cd * ∫ t in Ioo 0 (2 * Real.pi), κ n (τ - t) := integral_const_mul Cd _
        _ ≤ Cd * ∫ t : ℝ, κ n (τ - t) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral (μ := volume)
                (((hκ_cd n).continuous.comp
                  (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
                  ((hκ_cs n).comp_homeomorph (Homeomorph.subLeft τ)))
                (Eventually.of_forall fun t ↦ hκ_nonneg n _))
              (le_trans (abs_nonneg _) (hCd 0))
        _ = Cd := by
            have hconv1 : ∫ t : ℝ, κ n (τ - t) = 1 := by
              rw [integral_sub_left_eq_self (κ n) volume τ, hκ_int n]
            rw [hconv1, mul_one]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hIn_lim : Tendsto (fun n ↦ I_n n τ) atTop (𝓝 (deriv (φ : ℝ → ℝ) τ)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ :=
          Metric.continuousAt_iff.mp hdφ_cont.continuousAt (ε / 2) (half_pos hε)
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / min δ (min τ (2 * Real.pi - τ)))
        refine ⟨N₁, fun n hn ↦ ?_⟩
        have hmin_pos : 0 < min δ (min τ (2 * Real.pi - τ)) :=
          lt_min hδ_pos (lt_min hτ.1 (sub_pos.mpr hτ.2))
        have hrn_lt : rSeq n < min δ (min τ (2 * Real.pi - τ)) := by
          dsimp [rSeq]
          rw [div_lt_iff₀ (by positivity)]
          have h1 := (div_lt_iff₀ hmin_pos).mp hN₁
          have h2 : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          nlinarith
        have h1_eq : ∫ t : ℝ, κ n (τ - t) = 1 := by
          rw [integral_sub_left_eq_self (κ n) volume τ, hκ_int n]
        have hκ_sub_int : Integrable (fun t : ℝ ↦ κ n (τ - t)) volume :=
          ((hκ_cd n).continuous.integrable_of_hasCompactSupport (hκ_cs n)).comp_sub_left τ
        have h_diff : I_n n τ - deriv (φ : ℝ → ℝ) τ =
            ∫ t : ℝ, (deriv (φ : ℝ → ℝ) t - deriv (φ : ℝ → ℝ) τ) * κ n (τ - t) := by
          have hint_all : I_n n τ = ∫ t : ℝ, deriv (φ : ℝ → ℝ) t * κ n (τ - t) := by
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
            rw [hdφ_zero_out t ht, zero_mul]
          have h2_eq : deriv (φ : ℝ → ℝ) τ = ∫ t : ℝ, deriv (φ : ℝ → ℝ) τ * κ n (τ - t) := by
            rw [integral_const_mul, h1_eq, mul_one]
          have hprod_int : Integrable (fun t : ℝ ↦ deriv (φ : ℝ → ℝ) t * κ n (τ - t)) volume := by
            refine Integrable.mono' (hκ_sub_int.const_mul Cd)
              ((hdφ_cont.mul ((hκ_cd n).continuous.comp
                (continuous_const.sub continuous_id))).aestronglyMeasurable)
              (Eventually.of_forall fun t ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hκ_nonneg n _)]
            exact mul_le_mul_of_nonneg_right (hCd t) (hκ_nonneg n _)
          rw [hint_all]
          nth_rw 1 [h2_eq]
          rw [← integral_sub hprod_int (hκ_sub_int.const_mul (deriv (φ : ℝ → ℝ) τ))]
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          change deriv (φ : ℝ → ℝ) t * κ n (τ - t) - deriv (φ : ℝ → ℝ) τ * κ n (τ - t) =
            (deriv (φ : ℝ → ℝ) t - deriv (φ : ℝ → ℝ) τ) * κ n (τ - t)
          ring
        rw [Real.dist_eq, h_diff]
        have hle : |∫ t : ℝ, (deriv (φ : ℝ → ℝ) t - deriv (φ : ℝ → ℝ) τ) * κ n (τ - t)| ≤
            ∫ t : ℝ, (ε / 2) * κ n (τ - t) := by
          refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
            (f := fun t ↦ ‖(deriv (φ : ℝ → ℝ) t - deriv (φ : ℝ → ℝ) τ) * κ n (τ - t)‖)
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hκ_sub_int.const_mul (ε / 2))
            (Eventually.of_forall fun t ↦ ?_))
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hκ_nonneg n _)]
          by_cases hnear : |τ - t| ≤ rSeq n
          · have hdist : dist t τ < δ := by
              rw [Real.dist_eq, abs_sub_comm]
              exact lt_of_le_of_lt hnear (lt_of_lt_of_le hrn_lt (min_le_left _ _))
            exact mul_le_mul_of_nonneg_right (hδ hdist).le (hκ_nonneg n _)
          · push Not at hnear
            rw [hκ_supp n _ hnear, mul_zero, mul_zero]
        rw [integral_const_mul, h1_eq, mul_one] at hle
        exact lt_of_le_of_lt hle (half_lt_self hε)
      exact hIn_lim.smul_const (f τ)
  have hconv_RHS : Tendsto (fun n ↦ -∫ t in Ioo 0 (2 * Real.pi),
      deriv (φ : ℝ → ℝ) t • ∫ τ in Ioo 0 (2 * Real.pi),
        (∫ r in (0 : ℝ)..τ, (κ n (r - t) - η r)) • g τ)
      atTop (𝓝 (-∫ τ in Ioo 0 (2 * Real.pi), (φ : ℝ → ℝ) τ • g τ)) := by
    obtain ⟨Mη, hMη⟩ := hη_cd.continuous.bounded_above_of_compact_support hη_cs
    have hMη0 : 0 ≤ Mη := (abs_nonneg _).trans (hMη 0)
    let J_n : ℕ → ℝ → ℝ := fun n τ ↦
      ∫ t in Ioo 0 (2 * Real.pi), deriv (φ : ℝ → ℝ) t * ∫ r in (0 : ℝ)..τ, (κ n (r - t) - η r)
    have hprim_bound : ∀ (n : ℕ) (t τ : ℝ), τ ∈ Ioo 0 (2 * Real.pi) →
        |∫ r in (0 : ℝ)..τ, (κ n (r - t) - η r)| ≤ 1 + 2 * Real.pi * Mη := by
      intro n t τ hτ
      have hκ_ii : IntervalIntegrable (fun r ↦ κ n (r - t)) volume 0 τ :=
        ((hκ_cd n).continuous.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 τ
      rw [intervalIntegral.integral_sub hκ_ii (hη_cd.continuous.intervalIntegrable 0 τ)]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hτ.1.le fun r _ ↦ hκ_nonneg n _),
          intervalIntegral.integral_of_le hτ.1.le]
        have hle1 : ∫ r in Ioc 0 τ, κ n (r - t) ≤ ∫ r : ℝ, κ n (r - t) :=
          setIntegral_le_integral (μ := volume)
            (((hκ_cd n).continuous.comp
              (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
              ((hκ_cs n).comp_homeomorph (Homeomorph.subRight t)))
            (Eventually.of_forall fun r ↦ hκ_nonneg n _)
        have heq1 : ∫ r : ℝ, κ n (r - t) = 1 := by
          rw [integral_sub_right_eq_self (fun r ↦ κ n r) t, hκ_int n]
        exact hle1.trans_eq heq1
      · refine (intervalIntegral.norm_integral_le_of_norm_le_const fun r _ ↦ hMη r).trans ?_
        rw [sub_zero, abs_of_pos hτ.1, mul_comm]
        exact mul_le_mul_of_nonneg_right hτ.2.le hMη0
    have hcont2 : ∀ n, Continuous fun p : ℝ × ℝ ↦
        ∫ r in (0 : ℝ)..p.2, (κ n (r - p.1) - η r) := by
      intro n
      have h1 : Continuous fun p : ℝ × ℝ ↦ ∫ r in (0 : ℝ)..p.2, κ n (r - p.1) := by
        have h_eq : ∀ p : ℝ × ℝ,
            (∫ r in (0 : ℝ)..p.2, κ n (r - p.1)) = ∫ u in (-p.1)..(p.2 - p.1), κ n u :=
          fun p ↦ by
            simp [intervalIntegral.integral_comp_sub_right (κ n) p.1 (a := 0) (b := p.2)]
        simp_rw [h_eq]
        have hP : Continuous fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, κ n u :=
          intervalIntegral.continuous_primitive
            (fun a b ↦ (hκ_cd n).continuous.intervalIntegrable a b) 0
        have hsplit : ∀ p : ℝ × ℝ,
            (∫ u in (-p.1)..(p.2 - p.1), κ n u) =
              (∫ u in (0 : ℝ)..(p.2 - p.1), κ n u) - ∫ u in (0 : ℝ)..(-p.1), κ n u :=
          fun p ↦ (intervalIntegral.integral_interval_sub_left
            ((hκ_cd n).continuous.intervalIntegrable 0 (p.2 - p.1))
            ((hκ_cd n).continuous.intervalIntegrable 0 (-p.1))).symm
        simp_rw [hsplit]
        exact (hP.comp (continuous_snd.sub continuous_fst)).sub
          (hP.comp continuous_fst.neg)
      have h2 : Continuous fun p : ℝ × ℝ ↦ ∫ r in (0 : ℝ)..p.2, η r :=
        (intervalIntegral.continuous_primitive
          (fun a b ↦ hη_cd.continuous.intervalIntegrable a b) 0).comp continuous_snd
      have hsub_int : ∀ p : ℝ × ℝ,
          (∫ r in (0 : ℝ)..p.2, (κ n (r - p.1) - η r)) =
            (∫ r in (0 : ℝ)..p.2, κ n (r - p.1)) - ∫ r in (0 : ℝ)..p.2, η r :=
        fun p ↦ intervalIntegral.integral_sub
          (((hκ_cd n).continuous.comp
            (continuous_id.sub continuous_const)).intervalIntegrable 0 p.2)
          (hη_cd.continuous.intervalIntegrable 0 p.2)
      simp_rw [hsub_int]
      exact h1.sub h2
    have hstep_eq : ∀ n, (∫ t in Ioo 0 (2 * Real.pi),
        deriv (φ : ℝ → ℝ) t • ∫ τ in Ioo 0 (2 * Real.pi),
          (∫ r in (0 : ℝ)..τ, (κ n (r - t) - η r)) • g τ) =
        ∫ τ in Ioo 0 (2 * Real.pi), J_n n τ • g τ := by
      intro n
      have hint_prod : Integrable (fun p : ℝ × ℝ ↦
          deriv (φ : ℝ → ℝ) p.1 • ((∫ r in (0 : ℝ)..p.2, (κ n (r - p.1) - η r)) • g p.2))
          (μτ.prod μτ) := by
        refine Integrable.mono'
          ((hfu'.norm.const_mul (Cd * (1 + 2 * Real.pi * Mη))).comp_snd (μ := μτ))
          (((hdφ_cont.comp continuous_fst).aestronglyMeasurable.smul
            ((hcont2 n).aestronglyMeasurable.smul
              (hfu'.aestronglyMeasurable.comp_snd (μ := μτ))))) ?_
        have hae_prod : ∀ᵐ p ∂(μτ.prod μτ), p ∈ Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi) := by
          dsimp only [μτ]
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
        filter_upwards [hae_prod] with p ⟨_, hτ⟩
        change ‖deriv (φ : ℝ → ℝ) p.1 • ((∫ r in (0 : ℝ)..p.2, (κ n (r - p.1) - η r)) • g p.2)‖ ≤
            (Cd * (1 + 2 * Real.pi * Mη)) * ‖g p.2‖
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hCd p.1) (hprim_bound n p.1 p.2 hτ) (abs_nonneg _)
            (le_trans (abs_nonneg _) (hCd p.1))) (norm_nonneg _)
      simp_rw [← integral_smul]
      change ∫ t, ∫ τ, deriv (φ : ℝ → ℝ) t •
          ((∫ r in (0 : ℝ)..τ, (κ n (r - t) - η r)) • g τ) ∂μτ ∂μτ =
        ∫ τ, J_n n τ • g τ ∂μτ
      rw [← MeasureTheory.integral_prod _ hint_prod, MeasureTheory.integral_prod_symm _ hint_prod]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      simp_rw [← mul_smul]
      exact integral_smul_const _ (g τ)
    simp_rw [hstep_eq]
    refine Filter.Tendsto.neg (tendsto_integral_of_dominated_convergence
      (fun τ ↦ (2 * Real.pi * (Cd * (1 + 2 * Real.pi * Mη))) * ‖g τ‖)
      (fun n ↦ ?_) (hfu'.norm.const_mul _) (fun n ↦ ?_) ?_)
    · have hJn_cont : ContinuousOn (J_n n) (Ioo 0 (2 * Real.pi)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_of_dominated
          (bound := fun t ↦ |deriv (φ : ℝ → ℝ) t| * (1 + 2 * Real.pi * Mη))
          (fun τ ↦ ((hdφ_cont.comp continuous_fst).mul (hcont2 n) |>.comp
            (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
          (fun τ ↦ Eventually.of_forall fun t ↦ ?_)
          ((hdφ_cont.norm.integrable_of_hasCompactSupport
            (φ.hasCompactSupport.deriv (𝕜 := ℝ)).norm).integrableOn.mul_const _)
          (Eventually.of_forall fun t ↦ continuous_const.mul
            ((hcont2 n).comp (continuous_const.prodMk continuous_subtype_val)))
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hprim_bound n t τ.1 τ.2) (abs_nonneg _)
      exact (hJn_cont.aestronglyMeasurable measurableSet_Ioo).smul hfu'.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      dsimp only [J_n]
      rw [← Real.norm_eq_abs]
      calc ‖∫ t in Ioo 0 (2 * Real.pi),
              deriv (φ : ℝ → ℝ) t * ∫ r in (0 : ℝ)..τ, (κ n (r - t) - η r)‖
          ≤ ∫ t in Ioo 0 (2 * Real.pi),
              ‖deriv (φ : ℝ → ℝ) t * ∫ r in (0 : ℝ)..τ, (κ n (r - t) - η r)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioo 0 (2 * Real.pi), Cd * (1 + 2 * Real.pi * Mη) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
              (Eventually.of_forall fun t ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hCd t) (hprim_bound n t τ hτ) (abs_nonneg _)
              (le_trans (abs_nonneg _) (hCd t))
        _ = 2 * Real.pi * (Cd * (1 + 2 * Real.pi * Mη)) := by
            rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
              sub_zero, ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul, mul_comm]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hJn_lim : Tendsto (fun n ↦ J_n n τ) atTop (𝓝 ((φ : ℝ → ℝ) τ)) := by
        have hdom_t : Tendsto (fun n ↦ J_n n τ) atTop
            (𝓝 (∫ t in Ioo 0 (2 * Real.pi),
              deriv (φ : ℝ → ℝ) t *
                ((if t < τ then (1 : ℝ) else 0) - ∫ r in (0 : ℝ)..τ, η r))) := by
          refine tendsto_integral_of_dominated_convergence
            (fun _ ↦ Cd * (1 + 2 * Real.pi * Mη))
            (fun n ↦ ((hdφ_cont.mul ((hcont2 n).comp
              (continuous_id.prodMk continuous_const))).aestronglyMeasurable))
            (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            (fun n ↦ Eventually.of_forall fun t ↦ ?_) ?_
          · rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hCd t) (hprim_bound n t τ hτ) (abs_nonneg _)
              (le_trans (abs_nonneg _) (hCd t))
          · have hae_ne : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ), t ≠ τ := by
              rw [ae_iff]
              simp
            filter_upwards [ae_restrict_mem measurableSet_Ioo,
              ae_restrict_of_ae hae_ne] with t ht ht_ne
            refine Tendsto.const_mul (deriv (φ : ℝ → ℝ) t) ?_
            have hsub_eq : ∀ n, (∫ r in (0 : ℝ)..τ, (κ n (r - t) - η r)) =
                (∫ r in (0 : ℝ)..τ, κ n (r - t)) - ∫ r in (0 : ℝ)..τ, η r := fun n ↦
              intervalIntegral.integral_sub
                (((hκ_cd n).continuous.comp
                  (continuous_id.sub continuous_const)).intervalIntegrable 0 τ)
                (hη_cd.continuous.intervalIntegrable 0 τ)
            simp_rw [hsub_eq]
            refine Tendsto.sub_const ?_ (∫ r in (0 : ℝ)..τ, η r)
            rcases lt_or_gt_of_ne ht_ne with hlt | hgt
            · simp only [hlt, ↓reduceIte]
              obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / min t (τ - t))
              refine tendsto_atTop_of_eventually_const (i₀ := N₁) fun n hn ↦ ?_
              have hmin_pos : 0 < min t (τ - t) := lt_min ht.1 (sub_pos.mpr hlt)
              have hrn_lt : rSeq n < min t (τ - t) := by
                dsimp [rSeq]; rw [div_lt_iff₀ (by positivity)]
                have h1 := (div_lt_iff₀ hmin_pos).mp hN₁
                have h2 : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
                nlinarith
              rw [intervalIntegral.integral_of_le hτ.1.le,
                setIntegral_eq_integral_of_forall_compl_eq_zero,
                integral_sub_right_eq_self (κ n) t, hκ_int n]
              intro r hr
              refine hκ_supp n (r - t) ?_
              rw [mem_Ioc, not_and_or, not_lt, not_le] at hr
              rcases hr with hr0 | hrτ
              · have ht0 : 0 < t := ht.1
                rw [abs_of_neg (by linarith [lt_of_lt_of_le hrn_lt (min_le_left _ _)])]
                linarith [lt_of_lt_of_le hrn_lt (min_le_left _ _)]
              · rw [abs_of_pos (by linarith)]
                linarith [lt_of_lt_of_le hrn_lt (min_le_right _ _)]
            · simp only [hgt.not_gt, ↓reduceIte]
              obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / (t - τ))
              refine tendsto_atTop_of_eventually_const (i₀ := N₁) fun n hn ↦ ?_
              have hrn_lt : rSeq n < t - τ := by
                dsimp [rSeq]; rw [div_lt_iff₀ (by positivity)]
                have h1 := (div_lt_iff₀ (sub_pos.mpr hgt)).mp hN₁
                have h2 : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
                nlinarith
              rw [intervalIntegral.integral_of_le hτ.1.le]
              refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
              refine hκ_supp n (r - t) ?_
              rw [abs_of_neg (by linarith [hr.2])]
              linarith [hr.2]
        have hlim_val : (∫ t in Ioo 0 (2 * Real.pi),
            deriv (φ : ℝ → ℝ) t * ((if t < τ then (1 : ℝ) else 0) - ∫ r in (0 : ℝ)..τ, η r)) =
            (φ : ℝ → ℝ) τ := by
          have h1 : (∫ t in Ioo 0 (2 * Real.pi),
              deriv (φ : ℝ → ℝ) t * (if t < τ then (1 : ℝ) else 0)) =
              ∫ t in Ioo 0 τ, deriv (φ : ℝ → ℝ) t := by
            rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
            refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
            by_cases ht1 : t ∈ Ioo 0 (2 * Real.pi)
            · by_cases ht2 : t < τ
              · have ht3 : t ∈ Ioo 0 τ := ⟨ht1.1, ht2⟩
                simp [indicator_of_mem ht1, indicator_of_mem ht3, ht2]
              · simp [indicator_of_mem ht1, ht2]
            · have ht3 : t ∉ Ioo 0 τ := fun h ↦ ht1 ⟨h.1, lt_trans h.2 hτ.2⟩
              simp [indicator_of_notMem ht1, indicator_of_notMem ht3]
          have h2 : ∫ t in Ioo 0 τ, deriv (φ : ℝ → ℝ) t = (φ : ℝ → ℝ) τ := by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.1.le,
              intervalIntegral.integral_deriv_eq_sub
                (fun t _ ↦ (hφ_cd.of_le (by simp)).differentiable one_ne_zero t)
                (hdφ_cont.intervalIntegrable _ _),
              hφ_zero_out 0 (by simp), sub_zero]
          have hint_a : IntegrableOn (fun t ↦ deriv (φ : ℝ → ℝ) t * (if t < τ then (1 : ℝ) else 0))
              (Ioo 0 (2 * Real.pi)) volume :=
            Integrable.mono'
              (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
                (C := Cd))
              (hdφ_cont.aestronglyMeasurable.mul
                (measurable_const.indicator measurableSet_Iio).aestronglyMeasurable)
              (Eventually.of_forall fun t ↦ by
                rw [Real.norm_eq_abs, abs_mul]
                split_ifs
                · simpa [Real.norm_eq_abs] using hCd t
                · simp only [abs_zero, mul_zero]; exact le_trans (abs_nonneg _) (hCd t))
          have hint_b : IntegrableOn (fun t ↦ deriv (φ : ℝ → ℝ) t * ∫ r in (0 : ℝ)..τ, η r)
              (Ioo 0 (2 * Real.pi)) volume :=
            (hdφ_cont.mul continuous_const).continuousOn.integrableOn_Icc.mono_set
              Ioo_subset_Icc_self
          simp_rw [mul_sub]
          rw [integral_sub hint_a hint_b, h1, h2, integral_mul_const, hdφ_int_zero, zero_mul,
            sub_zero]
        rwa [hlim_val] at hdom_t
      exact hJn_lim.smul_const (g τ)
  have hseq_eq : ∀ n ≥ N₀, (∫ t in Ioo 0 (2 * Real.pi),
      deriv (φ : ℝ → ℝ) t • ∫ τ in Ioo 0 (2 * Real.pi), (κ n (τ - t) - η τ) • f τ) =
      -∫ t in Ioo 0 (2 * Real.pi), deriv (φ : ℝ → ℝ) t •
        ∫ τ in Ioo 0 (2 * Real.pi), (∫ r in (0 : ℝ)..τ, (κ n (r - t) - η r)) • g τ := by
    intro n hn
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    by_cases ht_supp : t ∈ tsupport (φ : ℝ → ℝ)
    · rw [hreal_t n t (hN₀ n hn ht_supp), smul_neg]
    · have hd0 : deriv (φ : ℝ → ℝ) t = 0 :=
        Function.notMem_support.mp fun hm ↦ ht_supp (support_deriv_subset hm)
      simp [hd0]
  have heq_Ioo : ∫ τ in Ioo 0 (2 * Real.pi), deriv (φ : ℝ → ℝ) τ • f τ =
      -∫ τ in Ioo 0 (2 * Real.pi), (φ : ℝ → ℝ) τ • g τ :=
    tendsto_nhds_unique hconv_LHS (hconv_RHS.congr' (eventually_atTop.mpr ⟨N₀, fun n hn ↦
      (hseq_eq n hn).symm⟩))
  have hlhs_all : ∫ τ : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) τ 1 • f τ =
      ∫ τ in Ioo 0 (2 * Real.pi), deriv (φ : ℝ → ℝ) τ • f τ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦ ?_]
    · refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      rw [((hφ_cd.of_le (by simp)).differentiable one_ne_zero τ).lineDeriv_eq_fderiv,
        fderiv_apply_one_eq_deriv]
    · rw [((hφ_cd.of_le (by simp)).differentiable one_ne_zero τ).lineDeriv_eq_fderiv,
        fderiv_apply_one_eq_deriv, hdφ_zero_out τ hτ, zero_smul]
  have hrhs_all : ∫ τ : ℝ, (φ : ℝ → ℝ) τ • g τ =
      ∫ τ in Ioo 0 (2 * Real.pi), (φ : ℝ → ℝ) τ • g τ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦ by
      rw [hφ_zero_out τ hτ, zero_smul]).symm
  rw [hlhs_all, hrhs_all]
  exact heq_Ioo

private lemma exists_absCont_real_slice_ae_eq_of_weakLineDeriv {f f' : ℝ → ℝ}
    (hf_weak : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ)
      ⟨Ioo 0 (2 * Real.pi), isOpen_Ioo⟩ f f' 1)
    (hf_Lp : MemLp f 2 ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))))
    (hf'_Lp : MemLp f' 2 ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)))) :
    ∃ r : ℝ → ℝ, AbsolutelyContinuousOnInterval r 0 (2 * Real.pi) ∧
      r =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))] f ∧
      ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Ioo 0 (2 * Real.pi) → HasDerivAt r (f' τ) τ := by
  let Ωτ : Opens ℝ := ⟨Ioo 0 (2 * Real.pi), isOpen_Ioo⟩
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ωτ : Set ℝ)) :=
    ⟨by dsimp [Ωτ]; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let toLin1D : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have htoDual1D : ∀ c : ℝ, (InnerProductSpace.toDual ℝ ℝ).symm (toLin1D c) = c := fun c ↦
    (InnerProductSpace.toDual ℝ ℝ).symm_apply_apply c
  have hf_fderiv : TauCeti.HasWeakFDerivOn (volume : Measure ℝ) Ωτ f (fun τ ↦ toLin1D (f' τ)) :=
    TauCeti.hasWeakFDerivOn_iff.mpr fun v ↦ by
      have hdir : v • (1 : ℝ) = v := mul_one v
      have hfn : (v • f') = fun τ ↦ toLin1D (f' τ) (v • 1) := by ext τ; simp [toLin1D]
      exact hdir ▸ hfn ▸ hf_weak.smul_direction v
  obtain ⟨w, hw_val, hw_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      hf_Lp (toLin1D.comp_memLp' hf'_Lp) hf_fderiv
  refine ⟨fun τ ↦ TauCeti.W1p.intervalRepresentativeL Real.two_pi_pos w
      (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le τ),
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL Real.two_pi_pos w, ?_, ?_⟩
  · filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL Real.two_pi_pos w, hw_val]
      with τ h1 h2
    rw [← h1, h2]
  · filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL Real.two_pi_pos w,
      (ae_restrict_iff' measurableSet_Ioo).mp hw_grad] with τ hd hg hτ
    have hτ' : τ ∈ uIoc 0 (2 * Real.pi) := uIoc_of_le Real.two_pi_pos.le ▸ Ioo_subset_Ioc_self hτ
    have hgrad : TauCeti.W1p.gradient w τ = f' τ := by rw [hg hτ]; simp [htoDual1D]
    exact hgrad ▸ hd hτ'

private lemma exists_absCont_slice_ae_eq_of_weakLineDeriv {f f' : ℝ → ℂ}
    (hf_weak : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ)
      ⟨Ioo 0 (2 * Real.pi), isOpen_Ioo⟩ f f' 1)
    (hf_Lp : MemLp f 2 ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))))
    (hf'_Lp : MemLp f' 2 ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)))) :
    ∃ g : ℝ → ℂ, AbsolutelyContinuousOnInterval g 0 (2 * Real.pi) ∧
      g =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))] f ∧
      deriv g =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))] f' := by
  obtain ⟨rRe, hrRe_ac, hrRe_ae, hrRe_deriv⟩ :=
    exists_absCont_real_slice_ae_eq_of_weakLineDeriv
      (hf_weak.clm_comp reCLM) (reCLM.comp_memLp' hf_Lp) (reCLM.comp_memLp' hf'_Lp)
  obtain ⟨rIm, hrIm_ac, hrIm_ae, hrIm_deriv⟩ :=
    exists_absCont_real_slice_ae_eq_of_weakLineDeriv
      (hf_weak.clm_comp imCLM) (imCLM.comp_memLp' hf_Lp) (imCLM.comp_memLp' hf'_Lp)
  let g : ℝ → ℂ := fun τ ↦ (rRe τ : ℂ) + (rIm τ : ℂ) * I
  let iCLM : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight I
  have hg_ac : AbsolutelyContinuousOnInterval g 0 (2 * Real.pi) := by
    have h1 : AbsolutelyContinuousOnInterval (fun τ ↦ (rRe τ : ℂ)) 0 (2 * Real.pi) :=
      ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hrRe_ac
    have h2 : AbsolutelyContinuousOnInterval (fun τ ↦ (rIm τ : ℂ) * I) 0 (2 * Real.pi) := by
      have h := iCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hrIm_ac
      exact h.congr fun τ _ ↦ by simp [iCLM, real_smul, mul_comm]
    exact h1.add h2
  have hg_ae : g =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))] f := by
    filter_upwards [hrRe_ae, hrIm_ae] with τ h1 h2
    dsimp [g]
    rw [h1, h2]
    exact Complex.re_add_im (f τ)
  have hdg_ae : deriv g =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))] f' := by
    dsimp only [Filter.EventuallyEq]
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hrRe_deriv, hrIm_deriv] with τ hdRe hdIm hτ
    dsimp only [g]
    exact ((hdRe hτ).ofReal_comp.add ((hdIm hτ).ofReal_comp.mul_const I)).deriv.trans
      (Complex.re_add_im (f' τ))
  exact ⟨g, hg_ac, hg_ae, hdg_ae⟩

lemma ae_integral_im_deriv_div_strip_eq_two_pi_mul_deg {j : ℤ} {r₁ r₂ R₁ R₂ : ℝ}
    {h : ℂ → ℂ} (hh : h ∈ degreeJSobolevAnnulusClass j r₁ r₂ R₁ R₂) :
    ∀ᵐ (x : ℝ) ∂((volume : Measure ℝ).restrict (Ioo (Real.log r₁) (Real.log r₂))),
      ∫ τ in Ioo 0 (2 * Real.pi),
        (((weakFDerivPlanar (annulusOpens r₁ r₂) h
            (Complex.exp ((x : ℂ) + (τ : ℂ) * I))).comp
            (fderiv ℝ Complex.exp ((x : ℂ) + (τ : ℂ) * I))) I /
          h (Complex.exp ((x : ℂ) + (τ : ℂ) * I))).im =
      2 * Real.pi * (j : ℝ) := by
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with
    ⟨⟨hr₁, hr, _, _⟩, hW12, _, _, hslice⟩
  set a₁ := Real.log r₁
  set a₂ := Real.log r₂
  let u : ℂ → ℂ := h ∘ Complex.exp
  let Du : ℂ → ℂ →L[ℝ] ℂ := fun w ↦
    (weakFDerivPlanar (annulusOpens r₁ r₂) h (Complex.exp w)).comp (fderiv ℝ Complex.exp w)
  have hDu := hasWeakFDerivOn_comp_exp hr₁ hr hW12
  have hu_Lp := memLp_comp_exp_strip hr₁ hr hW12.1
  have hDu_Lp := memLp_deriv_comp_exp_strip hr₁ hr hW12
  have hDuI_Lp : MemLp (fun p : ℝ × ℝ ↦ Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I) 2
      (((volume : Measure ℝ).restrict (Ioo a₁ a₂)).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)))) :=
    (ContinuousLinearMap.apply ℝ ℂ I).comp_memLp' hDu_Lp
  have hslice_weak :=
    hasWeakLineDerivOn_vertical_slice_of_strip (hDu.hasWeakLineDerivOn I) hu_Lp hDuI_Lp
  have hslice_u_Lp := ae_memLp_two_prod_left hu_Lp
  have hslice_u'_Lp := ae_memLp_two_prod_left hDuI_Lp
  have hslice_deg := ae_exp_of_ae_Ioo hr₁ hr hslice
  filter_upwards [hslice_weak, hslice_u_Lp, hslice_u'_Lp, hslice_deg]
    with x hx_weak hx_u hx_u' ⟨γ, hγ, hγ_ae, hdeg⟩
  obtain ⟨gx, hgx_ac, hgx_ae_u, hgx_deriv_ae⟩ :=
    exists_absCont_slice_ae_eq_of_weakLineDeriv hx_weak hx_u hx_u'
  have hgx_eq_γ : ∀ τ ∈ Icc 0 (2 * Real.pi), gx τ = γ (Circle.exp τ) := by
    have hae_set : Ioo 0 (2 * Real.pi) =ᵐ[(volume : Measure ℝ)] Icc 0 (2 * Real.pi) := Ioo_ae_eq_Icc
    have hae_Icc : gx =ᵐ[(volume : Measure ℝ).restrict (Icc 0 (2 * Real.pi))]
        fun τ ↦ γ (Circle.exp τ) := by
      rw [← Measure.restrict_congr_set hae_set]
      filter_upwards [hgx_ae_u, (Measure.restrict_congr_set hae_set).symm ▸ hγ_ae]
        with τ h1 h2
      rw [h1, h2]
      simp [Complex.exp_add, ofReal_exp]
    have hcont1 : ContinuousOn gx (Icc 0 (2 * Real.pi)) :=
      uIcc_of_le Real.two_pi_pos.le ▸ hgx_ac.continuousOn
    have hcont2 : ContinuousOn (fun τ ↦ γ (Circle.exp τ)) (Icc 0 (2 * Real.pi)) :=
      (γ.continuous.comp Circle.exp.continuous).continuousOn
    exact Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) Real.two_pi_pos.ne hae_Icc hcont1 hcont2
  have hwind := integral_im_deriv_div_eq_two_pi_mul_circleDegree hγ hgx_ac hgx_eq_γ
  rw [hdeg, intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
    at hwind
  rw [← hwind]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hgx_ae_u,
    (ae_restrict_iff' measurableSet_Ioo).mp hgx_deriv_ae] with τ h1 h2 hτ
  rw [h1 hτ, h2 hτ]
  rfl

end StripTransportAndSlicing

/-! ### 2. Third Free Lagrangian: Angular Derivative Pullback -/

section FreeLagrangianAngularPullback

/-- **Third free Lagrangian**: for
$h \in \mathcal{H}_j(\mathbb{A}(r_1, r_2), \mathbb{A}(R_1, R_2))$ and $B$ continuous on
$[r_1, r_2]$,
$\int_{\mathbb{A}(r_1, r_2)} B(|z|) \mathrm{Im}(h_T(z) / h(z))\,dx\,dy =
2\pi j \int_{r_1}^{r_2} B(t)\,dt$. -/
theorem integral_angular_freeLagrangian_openAnnulus {j : ℤ} {r₁ r₂ R₁ R₂ : ℝ} {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass j r₁ r₂ R₁ R₂) {B : ℝ → ℝ}
    (hB : ContinuousOn B (Icc r₁ r₂)) :
    ∫ z in openAnnulus r₁ r₂,
        B ‖z‖ * (weakAngularDeriv (annulusOpens r₁ r₂) h z / h z).im =
      2 * Real.pi * (j : ℝ) * ∫ t in r₁..r₂, B t := by
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with
    ⟨⟨hr₁, hr, hR₁, _⟩, hW12, hmaps, -, -⟩
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  set a₁ := Real.log r₁
  set a₂ := Real.log r₂
  have ha : a₁ < a₂ := Real.log_lt_log hr₁ hr
  let Du : ℂ → ℂ →L[ℝ] ℂ := fun w ↦
    (weakFDerivPlanar (annulusOpens r₁ r₂) h (Complex.exp w)).comp (fderiv ℝ Complex.exp w)
  have hDu_Lp := memLp_deriv_comp_exp_strip hr₁ hr hW12
  have hDuI_Lp : MemLp (fun p : ℝ × ℝ ↦ Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I) 2
      (((volume : Measure ℝ).restrict (Ioo a₁ a₂)).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)))) :=
    (ContinuousLinearMap.apply ℝ ℂ I).comp_memLp' hDu_Lp
  let μa : Measure ℝ := (volume : Measure ℝ).restrict (Ioo a₁ a₂)
  let μτ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))
  have : IsFiniteMeasure μa :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μτ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hB_exp_cont : ContinuousOn (fun x : ℝ ↦ Real.exp x * B (Real.exp x)) (Icc a₁ a₂) := by
    refine Real.continuous_exp.continuousOn.mul
      (hB.comp Real.continuous_exp.continuousOn fun x hx ↦ ?_)
    exact ⟨(Real.log_le_iff_le_exp hr₁).mp hx.1, (Real.le_log_iff_exp_le hr₂).mp hx.2⟩
  obtain ⟨M_B, hM_B⟩ := isCompact_Icc.exists_bound_of_continuousOn hB_exp_cont
  have hM_B0 : 0 ≤ M_B := (norm_nonneg _).trans (hM_B a₁ ⟨le_rfl, ha.le⟩)
  let F : ℝ × ℝ → ℝ := fun p ↦
    Real.exp p.1 * B (Real.exp p.1) *
      (Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I / h (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))).im
  have hF_meas : AEStronglyMeasurable F (μa.prod μτ) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Real.exp p.1 * B (Real.exp p.1))
        (μa.prod μτ) := by
      dsimp only [μa, μτ]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      refine (hB_exp_cont.comp continuousOn_fst fun p hp ↦
        Ioo_subset_Icc_self (mem_prod.mp hp).1).aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_Ioo)
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ h (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)))
        (μa.prod μτ) :=
      (memLp_comp_exp_strip hr₁ hr hW12.1).aestronglyMeasurable
    have hdiv : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I * (h (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)))⁻¹)
        (μa.prod μτ) :=
      hDuI_Lp.aestronglyMeasurable.mul
        ((measurable_inv : Measurable (Inv.inv : ℂ → ℂ)).comp_aemeasurable
          h2.aemeasurable).aestronglyMeasurable
    simp_rw [F, div_eq_mul_inv]
    exact h1.mul (continuous_im.comp_aestronglyMeasurable hdiv)
  have hF_int : Integrable F (μa.prod μτ) := by
    refine Integrable.mono' ((hDuI_Lp.integrable one_le_two).norm.const_mul (M_B * R₁⁻¹)) hF_meas ?_
    have hae_mem : ∀ᵐ p ∂(μa.prod μτ), p ∈ Ioo a₁ a₂ ×ˢ Ioo 0 (2 * Real.pi) := by
      dsimp only [μa, μτ]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [ae_strip_of_ae_openAnnulus hr₁ hr hmaps, hae_mem] with p hzm ⟨hx, _⟩
    have hhn : R₁ ≤ ‖h (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ := (mem_closedAnnulus.mp hzm).1
    rw [Real.norm_eq_abs, abs_mul]
    calc |Real.exp p.1 * B (Real.exp p.1)| *
            |(Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I / h (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))).im|
        ≤ M_B * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I / h (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ :=
          mul_le_mul (hM_B p.1 (Ioo_subset_Icc_self hx)) (abs_im_le_norm _) (abs_nonneg _) hM_B0
      _ = M_B * (‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ /
            ‖h (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))‖) := by
          rw [norm_div]
      _ ≤ M_B * (‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ * R₁⁻¹) := by
          rw [div_eq_mul_inv]
          gcongr
      _ = (M_B * R₁⁻¹) * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ := by ring
  rw [setIntegral_openAnnulus_strip hr₁ hr]
  have hpull_eq : ∫ p in Ioo a₁ a₂ ×ˢ Ioo 0 (2 * Real.pi),
      Real.exp (2 * p.1) •
        (B ‖Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ *
          (weakAngularDeriv (annulusOpens r₁ r₂) h
            (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) /
            h (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))).im) =
      ∫ p in Ioo a₁ a₂ ×ˢ Ioo 0 (2 * Real.pi), F p := by
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨x, τ⟩ _ ↦ ?_
    dsimp only [F, Du]
    have hre_eq : ((x : ℂ) + (τ : ℂ) * I).re = x := by simp
    rw [smul_eq_mul, norm_exp_stripCoord, weakFDerivPlanar_comp_exp_apply_I, hre_eq,
      real_smul, mul_div_assoc]
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    rw [two_mul, Real.exp_add]
    ring
  rw [hpull_eq, Measure.volume_eq_prod (α := ℝ) (β := ℝ), ← Measure.prod_restrict]
  change ∫ p, F p ∂(μa.prod μτ) = _
  rw [MeasureTheory.integral_prod _ hF_int]
  have hslice_eval : ∀ᵐ (x : ℝ) ∂μa,
      (∫ τ in Ioo 0 (2 * Real.pi), F (x, τ)) =
        (Real.exp x * B (Real.exp x)) * (2 * Real.pi * (j : ℝ)) := by
    filter_upwards [ae_integral_im_deriv_div_strip_eq_two_pi_mul_deg hh] with x hx
    dsimp only [F, Du]
    rw [integral_const_mul, hx]
  rw [integral_congr_ae hslice_eval, integral_mul_const]
  change (∫ x in Ioo a₁ a₂, Real.exp x * B (Real.exp x)) * (2 * Real.pi * (j : ℝ)) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le]
  let B_ext : ℝ → ℝ := fun t ↦ B (projIcc r₁ r₂ hr.le t)
  have hB_ext_cont : Continuous B_ext :=
    hB.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t ↦ (projIcc r₁ r₂ hr.le t).2
  have hB_ext_eq : ∀ t ∈ Icc r₁ r₂, B_ext t = B t := fun t ht ↦ by
    simp [B_ext, projIcc_of_mem hr.le ht]
  have hcov : ∫ x in a₁..a₂, Real.exp x * B (Real.exp x) = ∫ t in r₁..r₂, B t := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := a₁) (b := a₂)
      (fun x _ ↦ Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn hB_ext_cont
    simp only [a₁, a₂, Real.exp_log hr₁, Real.exp_log hr₂, Function.comp_apply] at h
    have h1 : ∫ x in a₁..a₂, Real.exp x * B (Real.exp x) =
        ∫ x in a₁..a₂, B_ext (Real.exp x) * Real.exp x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le ha.le] at hx
      rw [hB_ext_eq _ ⟨(Real.log_le_iff_le_exp hr₁).mp hx.1,
        (Real.le_log_iff_exp_le hr₂).mp hx.2⟩, mul_comm]
    have h2 : ∫ t in r₁..r₂, B_ext t = ∫ t in r₁..r₂, B t :=
      intervalIntegral.integral_congr fun t ht ↦ hB_ext_eq t (uIcc_of_le hr.le ▸ ht)
    rw [h1, h, h2]
  rw [hcov]
  ring

end FreeLagrangianAngularPullback

end Papers.arxiv_2405_08902

end
