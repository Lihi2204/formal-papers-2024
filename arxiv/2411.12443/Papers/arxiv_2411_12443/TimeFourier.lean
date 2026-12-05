module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Yu, Tailong Jin, Yanfeng Shen, Lei
   Zhang, "Local interaction simulation approach for the acoustic wave equation with perfectly
   matched layer", arXiv:2411.12443, https://arxiv.org/abs/2411.12443. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2411_12443.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Inversion

/-!
# Angular-Frequency Time Fourier Transform and PML Coordinate Stretching (`arXiv:2411.12443`)

Foundational Fourier and complex-coordinate-stretching infrastructure for Section 3 of
`main.tex` (`arXiv:2411.12443`):

1. **Angular-frequency time Fourier transform** `timeFourier` (`u*(ω) = ∫ exp(iωt) u(t) dt`),
   linearity, time-differentiation laws (`timeFourier_deriv`, `timeFourier_iteratedDeriv_two`),
   uniqueness/injectivity (`eq_zero_of_timeFourier_eq_zero`, `eq_zero_of_timeFourier_ne_zero`,
   `eq_of_timeFourier_eq`), and Lebesgue dominated differentiation under the Fourier integral
   (`differentiableAt_timeFourier_of_dom`, `partialXC_timeFourier`, `partialYC_timeFourier`,
   `secondPartialXC_timeFourier`, `secondPartialYC_timeFourier`,
   `partialXC_ofReal_mul_timeFourier`, `partialYC_ofReal_mul_timeFourier`).
2. **Complex coordinate stretching** (`\label{eqn:complexcoordinatestretching}`, lines 219–225):
   `pmlStretchFactor` (`1 + i λ / ω`, everywhere nonzero for real `λ, ω`),
   `complexStretchedCoord` (`x + (i/ω) ∫₀ˣ λ(s) ds`), exact Fundamental Theorem of Calculus
   derivative `hasDerivAt_complexStretchedCoord`, and the stretched-coordinate chain rule
   `inv_pmlStretchFactor_mul_deriv_comp`.

## Main declarations

* `Papers.arxiv_2411_12443.timeFourier`,
  `Papers.arxiv_2411_12443.timeFourier_eq_integral`,
  `Papers.arxiv_2411_12443.timeFourier_deriv`,
  `Papers.arxiv_2411_12443.timeFourier_iteratedDeriv_two`,
  `Papers.arxiv_2411_12443.eq_zero_of_timeFourier_eq_zero`,
  `Papers.arxiv_2411_12443.eq_zero_of_timeFourier_ne_zero`,
  `Papers.arxiv_2411_12443.eq_of_timeFourier_eq`.
* `Papers.arxiv_2411_12443.differentiableAt_timeFourier_of_dom`,
  `Papers.arxiv_2411_12443.integrable_partialXC_of_dom`,
  `Papers.arxiv_2411_12443.integrable_partialYC_of_dom`,
  `Papers.arxiv_2411_12443.partialXC_timeFourier`,
  `Papers.arxiv_2411_12443.partialYC_timeFourier`,
  `Papers.arxiv_2411_12443.differentiableAt_partialXC_timeFourier`,
  `Papers.arxiv_2411_12443.differentiableAt_partialYC_timeFourier`,
  `Papers.arxiv_2411_12443.integrable_secondPartialXC_of_dom`,
  `Papers.arxiv_2411_12443.integrable_secondPartialYC_of_dom`,
  `Papers.arxiv_2411_12443.secondPartialXC_timeFourier`,
  `Papers.arxiv_2411_12443.secondPartialYC_timeFourier`,
  `Papers.arxiv_2411_12443.differentiableAt_ofReal_mul_timeFourier_x`,
  `Papers.arxiv_2411_12443.differentiableAt_ofReal_mul_timeFourier_y`,
  `Papers.arxiv_2411_12443.integrable_partialXC_ofReal_mul`,
  `Papers.arxiv_2411_12443.integrable_partialYC_ofReal_mul`,
  `Papers.arxiv_2411_12443.partialXC_ofReal_mul_timeFourier`,
  `Papers.arxiv_2411_12443.partialYC_ofReal_mul_timeFourier`.
* `Papers.arxiv_2411_12443.pmlStretchFactor`,
  `Papers.arxiv_2411_12443.pmlStretchFactor_ne_zero`,
  `Papers.arxiv_2411_12443.complexStretchedCoord`,
  `Papers.arxiv_2411_12443.hasDerivAt_complexStretchedCoord`,
  `Papers.arxiv_2411_12443.inv_pmlStretchFactor_mul_deriv_comp`.

## Source correspondence

* `main.tex` (`arXiv:2411.12443`):
  * Section 3.1 (lines 209–225): `timeFourier`,
    `timeFourier_deriv`, `pmlStretchFactor`, `complexStretchedCoord`,
    `hasDerivAt_complexStretchedCoord`, `inv_pmlStretchFactor_mul_deriv_comp`.
  * Section 3.2 (lines 311–327): `timeFourier_iteratedDeriv_two`.

## Formalization Notes

None. (Note: in eq. (219) on line 219, the integration dummy differential is printed as `dx`
instead of `ds`; the mathematical integral over `[0, x]` is formalized faithfully.)
-/

@[expose] public section

namespace Papers.arxiv_2411_12443

open Complex Filter InnerProductSpace MeasureTheory Real Set
open scoped FourierTransform Topology

noncomputable section

/-! ### 1. Angular-Frequency Time Fourier Transform and Spatial Commutation -/

section TimeFourier

/-- Angular-frequency time Fourier transform `u*(ω) = ∫ exp(i ω t) u(t) dt`, defined via
Mathlib's cyclic Fourier transform as `𝓕 f (-ω / (2π))` so that `∂_t u ↦ -i ω u*`. -/
def timeFourier (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  𝓕 f (-ω / (2 * Real.pi))

/-- Definitional unfolding of `timeFourier`. -/
theorem timeFourier_def (f : ℝ → ℂ) (ω : ℝ) :
    timeFourier f ω = 𝓕 f (-ω / (2 * Real.pi)) := rfl

/-- Explicit integral representation `timeFourier f ω = ∫ t, exp(i ω t) * f t`. -/
theorem timeFourier_eq_integral (f : ℝ → ℂ) (ω : ℝ) :
    timeFourier f ω = ∫ t : ℝ, Complex.exp (↑(t * ω) * Complex.I) * f t := by
  rw [timeFourier_def, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  field_simp [hpi]

/-- Constant complex scalar homogeneity of `timeFourier`. -/
@[simp]
theorem timeFourier_const_mul (c : ℂ) (f : ℝ → ℂ) (ω : ℝ) :
    timeFourier (fun t ↦ c * f t) ω = c * timeFourier f ω := by
  rw [timeFourier_def, timeFourier_def]
  change 𝓕 (c • f) (-ω / (2 * Real.pi)) = c * 𝓕 f (-ω / (2 * Real.pi))
  rw [Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul]

/-- Negation property of `timeFourier`. -/
@[simp]
theorem timeFourier_neg (f : ℝ → ℂ) (ω : ℝ) :
    timeFourier (fun t ↦ -f t) ω = -timeFourier f ω := by
  simpa only [neg_one_mul] using timeFourier_const_mul (-1) f ω

/-- Additivity of `timeFourier` on integrable functions. -/
theorem timeFourier_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ω : ℝ) :
    timeFourier (fun t ↦ f t + g t) ω = timeFourier f ω + timeFourier g ω := by
  change 𝓕 (f + g) (-ω / (2 * Real.pi)) = _
  rw [hf.fourier_add hg, Pi.add_apply, timeFourier_def, timeFourier_def]

/-- Subtractivity of `timeFourier` on integrable functions. -/
theorem timeFourier_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ω : ℝ) :
    timeFourier (fun t ↦ f t - g t) ω = timeFourier f ω - timeFourier g ω := by
  change 𝓕 (f - g) (-ω / (2 * Real.pi)) = _
  rw [hf.fourier_sub hg, Pi.sub_apply, timeFourier_def, timeFourier_def]

/-- Time-derivative rule for `timeFourier`: `timeFourier (deriv f) ω = -i ω * timeFourier f ω`. -/
theorem timeFourier_deriv {f : ℝ → ℂ} (hf : Integrable f) (h'f : Differentiable ℝ f)
    (hf' : Integrable (deriv f)) (ω : ℝ) :
    timeFourier (deriv f) ω = -(Complex.I * ω) * timeFourier f ω := by
  rw [timeFourier_def, Real.fourier_deriv hf h'f hf']
  dsimp only
  rw [smul_eq_mul, timeFourier_def]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  field_simp [hpi]

/-- Second time-derivative rule for `timeFourier`:
`timeFourier (iteratedDeriv 2 f) ω = -ω² * timeFourier f ω`. -/
theorem timeFourier_iteratedDeriv_two {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hf0 : Integrable f) (hf1 : Integrable (deriv f))
    (hf2 : Integrable (iteratedDeriv 2 f)) (ω : ℝ) :
    timeFourier (iteratedDeriv 2 f) ω = -((ω : ℂ) ^ 2) * timeFourier f ω := by
  have h1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h2 : Differentiable ℝ (deriv f) := by
    have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    have heq : deriv f = fun x ↦ fderiv ℝ f x 1 :=
      funext fun x ↦ (fderiv_apply_one_eq_deriv (f := f) (x := x)).symm
    rw [heq]
    exact (hd.clm_apply contDiff_const).differentiable one_ne_zero
  have hiter : iteratedDeriv 2 f = deriv (deriv f) := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hiter, timeFourier_deriv hf1 h2 (hiter ▸ hf2), timeFourier_deriv hf0 h1 hf1, ← mul_assoc]
  congr 1
  linear_combination ((ω : ℂ) ^ 2) * Complex.I_sq

/-- Uniqueness of `timeFourier`: a continuous integrable function with vanishing `timeFourier` is
identically zero. -/
theorem eq_zero_of_timeFourier_eq_zero {f : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (hF : ∀ ω, timeFourier f ω = 0) :
    f = 0 := by
  refine hc.eq_zero_of_fourier_eq_zero hf ?_
  ext ξ
  have hξ := hF (-(2 * Real.pi * ξ))
  rw [timeFourier_def] at hξ
  have heq : -(-(2 * Real.pi * ξ)) / (2 * Real.pi) = ξ := by
    field_simp [Real.pi_ne_zero]
  rwa [heq] at hξ

/-- Uniqueness of `timeFourier` when vanishing holds on all nonzero frequencies `ω ≠ 0`. -/
theorem eq_zero_of_timeFourier_ne_zero {r : ℝ → ℂ} (hrc : Continuous r) (hri : Integrable r)
    (hω : ∀ ω, ω ≠ 0 → timeFourier r ω = 0) : r = 0 := by
  refine eq_zero_of_timeFourier_eq_zero hrc hri fun ω ↦ ?_
  by_cases h0 : ω = 0
  · subst h0
    have htf_cont : Continuous (timeFourier r) := by
      change Continuous (fun ω ↦ 𝓕 r (-ω / (2 * Real.pi)))
      exact hri.continuous_fourier.comp (continuous_neg.div_const _)
    have hlim : Tendsto (timeFourier r) (𝓝[≠] 0) (𝓝 (timeFourier r 0)) :=
      htf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 : Tendsto (timeFourier r) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ω hne ↦ (hω ω hne).symm)
    exact tendsto_nhds_unique hlim hlim0
  · exact hω ω h0

/-- Injectivity of `timeFourier` on continuous integrable functions. -/
theorem eq_of_timeFourier_eq {f g : ℝ → ℂ} (hfc : Continuous f) (hgc : Continuous g)
    (hf : Integrable f) (hg : Integrable g) (hfg : ∀ ω, timeFourier f ω = timeFourier g ω) :
    f = g := by
  have hdiff : f - g = 0 := eq_zero_of_timeFourier_eq_zero (hfc.sub hgc) (hf.sub hg) fun ω ↦ by
    change timeFourier (fun t ↦ f t - g t) ω = 0
    rw [timeFourier_sub hf hg, hfg ω, sub_self]
  ext t
  exact sub_eq_zero.mp (congrFun hdiff t)

private theorem aestronglyMeasurable_fderiv_apply {u : ℝ → Space2D → ℂ} {p₀ v : Space2D}
    (hu_meas : ∀ q, AEStronglyMeasurable (fun t ↦ u t q))
    (hu_diff : ∀ t, Differentiable ℝ (u t)) :
    AEStronglyMeasurable (fun t ↦ fderiv ℝ (u t) p₀ v) := by
  let r : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
  have hr_ne : ∀ n : ℕ, r n ≠ 0 := fun n ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  have hr_lim : Tendsto r atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall hr_ne)
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ ((hu_meas (p₀ + r n • v)).sub (hu_meas p₀)).const_smul (r n)⁻¹)
    (ae_of_all _ fun t ↦ ?_)
  have hline : HasDerivAt (fun ξ : ℝ ↦ p₀ + ξ • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p₀
  have hfp : HasFDerivAt (u t) (fderiv ℝ (u t) p₀) (p₀ + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using (hu_diff t p₀).hasFDerivAt
  have hφ : HasDerivAt (fun ξ : ℝ ↦ u t (p₀ + ξ • v)) (fderiv ℝ (u t) p₀ v) 0 :=
    hfp.comp_hasDerivAt 0 hline
  exact (hφ.tendsto_slope_zero.comp hr_lim).congr fun n ↦ by simp

private theorem aestronglyMeasurable_fderiv {u : ℝ → Space2D → ℂ} {p₀ : Space2D}
    (hu_meas : ∀ q, AEStronglyMeasurable (fun t ↦ u t q))
    (hu_diff : ∀ t, Differentiable ℝ (u t)) :
    AEStronglyMeasurable (fun t ↦ fderiv ℝ (u t) p₀) := by
  let proj0 : Space2D →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let proj1 : Space2D →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hdecomp : ∀ t : ℝ, fderiv ℝ (u t) p₀ =
      proj0.smulRight (fderiv ℝ (u t) p₀ eX) + proj1.smulRight (fderiv ℝ (u t) p₀ eY) := by
    intro t
    ext w
    have hw : w = w 0 • eX + w 1 • eY := by
      ext i; fin_cases i <;> simp [eX_zero, eX_one, eY_zero, eY_one]
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  have hcont0 : Continuous (fun c : ℂ ↦ proj0.smulRight c) :=
    (ContinuousLinearMap.smulRightL ℝ Space2D ℂ proj0).continuous
  have hcont1 : Continuous (fun c : ℂ ↦ proj1.smulRight c) :=
    (ContinuousLinearMap.smulRightL ℝ Space2D ℂ proj1).continuous
  have heq : (fun t ↦ fderiv ℝ (u t) p₀) =
      fun t ↦ proj0.smulRight (fderiv ℝ (u t) p₀ eX) + proj1.smulRight (fderiv ℝ (u t) p₀ eY) :=
    funext hdecomp
  rw [heq]
  exact (hcont0.comp_aestronglyMeasurable (aestronglyMeasurable_fderiv_apply hu_meas hu_diff)).add
    (hcont1.comp_aestronglyMeasurable (aestronglyMeasurable_fderiv_apply hu_meas hu_diff))

private theorem hasFDerivAt_timeFourier_slice {u : ℝ → Space2D → ℂ} {p₀ : Space2D}
    {s : Set Space2D} {bound : ℝ → ℝ} (ω : ℝ) (hs : s ∈ 𝓝 p₀)
    (hu_meas : ∀ q, AEStronglyMeasurable (fun t ↦ u t q))
    (hu_int : Integrable (fun t ↦ u t p₀))
    (hu_diff : ∀ t, Differentiable ℝ (u t))
    (h_bound : ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (u t) p‖ ≤ bound t)
    (hbound_int : Integrable bound) :
    HasFDerivAt (fun p ↦ timeFourier (fun t ↦ u t p) ω)
      (∫ t : ℝ, (𝐞 (-(t * (-ω / (2 * Real.pi)))) : ℂ) • fderiv ℝ (u t) p₀) p₀ := by
  let e : ℝ → ℂ := fun t ↦ (𝐞 (-(t * (-ω / (2 * Real.pi)))) : ℂ)
  have he_cont : Continuous e := by fun_prop
  have he_norm : ∀ t, ‖e t‖ = 1 := fun t ↦ Circle.norm_coe _
  let F : Space2D → ℝ → ℂ := fun p t ↦ e t • u t p
  let F' : Space2D → ℝ → Space2D →L[ℝ] ℂ := fun p t ↦ e t • fderiv ℝ (u t) p
  have hF_meas : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (F p) :=
    Eventually.of_forall fun p ↦ he_cont.aestronglyMeasurable.smul (hu_meas p)
  have hF_int : Integrable (F p₀) := by
    refine hu_int.norm.mono' (he_cont.aestronglyMeasurable.smul hu_int.aestronglyMeasurable) ?_
    exact ae_of_all _ fun t ↦ by simp [F, he_norm t]
  have hF'_meas : AEStronglyMeasurable (F' p₀) :=
    he_cont.aestronglyMeasurable.smul (aestronglyMeasurable_fderiv hu_meas hu_diff)
  have hF'_bound : ∀ᵐ t, ∀ p ∈ s, ‖F' p t‖ ≤ bound t :=
    h_bound.mono fun t ht p hp ↦ by
      simpa only [F', norm_smul, he_norm t, one_mul] using ht p hp
  have hF_diff : ∀ᵐ t, ∀ p ∈ s, HasFDerivAt (F · t) (F' p t) p :=
    ae_of_all _ fun t p _ ↦ (hu_diff t p).hasFDerivAt.const_smul (e t)
  have hint := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int hF'_meas
    hF'_bound hbound_int hF_diff
  have heq : (fun p ↦ ∫ t : ℝ, F p t) = fun p ↦ timeFourier (fun t ↦ u t p) ω :=
    funext fun p ↦ by
      rw [timeFourier_def, Real.fourier_real_eq]
      exact integral_congr_ae (ae_of_all _ fun t ↦ rfl)
  rwa [heq] at hint

private theorem partialDir_timeFourier {u : ℝ → Space2D → ℂ} {p₀ : Space2D}
    {s : Set Space2D} {bound : ℝ → ℝ} (ω : ℝ) (v : Space2D) (hs : s ∈ 𝓝 p₀)
    (hu_meas : ∀ q, AEStronglyMeasurable (fun t ↦ u t q))
    (hu_int : Integrable (fun t ↦ u t p₀))
    (hu_diff : ∀ t, Differentiable ℝ (u t))
    (h_bound : ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (u t) p‖ ≤ bound t)
    (hbound_int : Integrable bound) :
    fderiv ℝ (fun p ↦ timeFourier (fun t ↦ u t p) ω) p₀ v =
      timeFourier (fun t ↦ fderiv ℝ (u t) p₀ v) ω := by
  have hfd := hasFDerivAt_timeFourier_slice ω hs hu_meas hu_int hu_diff h_bound hbound_int
  have hs0 : p₀ ∈ s := mem_of_mem_nhds hs
  have hint_deriv : Integrable
      (fun t : ℝ ↦ (𝐞 (-(t * (-ω / (2 * Real.pi)))) : ℂ) • fderiv ℝ (u t) p₀) := by
    have he_cont : Continuous (fun t : ℝ ↦ (𝐞 (-(t * (-ω / (2 * Real.pi)))) : ℂ)) := by fun_prop
    refine hbound_int.mono'
      (he_cont.aestronglyMeasurable.smul (aestronglyMeasurable_fderiv hu_meas hu_diff)) ?_
    filter_upwards [h_bound] with t ht
    simpa only [norm_smul, Circle.norm_coe, one_mul] using ht p₀ hs0
  rw [hfd.fderiv, ContinuousLinearMap.integral_apply hint_deriv, timeFourier_def,
    Real.fourier_real_eq]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  rfl

private theorem integrable_partialDir_of_dom {u : ℝ → Space2D → ℂ} (p₀ v : Space2D)
    (hu_meas : ∀ q, AEStronglyMeasurable (fun t ↦ u t q))
    (hu_diff : ∀ t, Differentiable ℝ (u t))
    (hu_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (u t) p‖ ≤ bound t) :
    Integrable (fun t ↦ fderiv ℝ (u t) p₀ v) := by
  obtain ⟨s, hs, bound, hbound_int, h_bound⟩ := hu_dom p₀
  have hs0 : p₀ ∈ s := mem_of_mem_nhds hs
  refine (hbound_int.mul_const ‖v‖).mono' (aestronglyMeasurable_fderiv_apply hu_meas hu_diff) ?_
  filter_upwards [h_bound] with t ht
  exact (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (ht p₀ hs0) (norm_nonneg v))

/-- Spatial differentiability of `p ↦ timeFourier (u · p) ω` under Lebesgue dominated spatial
differentiation. -/
theorem differentiableAt_timeFourier_of_dom {u : ℝ → Space2D → ℂ} (ω : ℝ) (p₀ : Space2D)
    (hu_meas : ∀ q, AEStronglyMeasurable (fun t ↦ u t q))
    (hu_int : Integrable (fun t ↦ u t p₀))
    (hu_diff : ∀ t, Differentiable ℝ (u t))
    (hu_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (u t) p‖ ≤ bound t) :
    DifferentiableAt ℝ (fun p ↦ timeFourier (fun t ↦ u t p) ω) p₀ := by
  obtain ⟨s, hs, bound, hbound_int, h_bound⟩ := hu_dom p₀
  exact (hasFDerivAt_timeFourier_slice
    ω hs hu_meas hu_int hu_diff h_bound hbound_int).differentiableAt

/-- Time-integrability of `partialXC (u ·) p₀` under Lebesgue dominated spatial differentiation. -/
theorem integrable_partialXC_of_dom {u : ℝ → Space2D → ℂ} (p₀ : Space2D)
    (hu_meas : ∀ q, AEStronglyMeasurable (fun t ↦ u t q))
    (hu_diff : ∀ t, Differentiable ℝ (u t))
    (hu_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (u t) p‖ ≤ bound t) :
    Integrable (fun t ↦ partialXC (u t) p₀) :=
  integrable_partialDir_of_dom p₀ eX hu_meas hu_diff hu_dom

/-- Time-integrability of `partialYC (u ·) p₀` under Lebesgue dominated spatial differentiation. -/
theorem integrable_partialYC_of_dom {u : ℝ → Space2D → ℂ} (p₀ : Space2D)
    (hu_meas : ∀ q, AEStronglyMeasurable (fun t ↦ u t q))
    (hu_diff : ∀ t, Differentiable ℝ (u t))
    (hu_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (u t) p‖ ≤ bound t) :
    Integrable (fun t ↦ partialYC (u t) p₀) :=
  integrable_partialDir_of_dom p₀ eY hu_meas hu_diff hu_dom

/-- Commutation of `partialXC` with `timeFourier` under Lebesgue dominated spatial
differentiation. -/
theorem partialXC_timeFourier {u : ℝ → Space2D → ℂ} (ω : ℝ) (p₀ : Space2D)
    (hu_meas : ∀ q, AEStronglyMeasurable (fun t ↦ u t q))
    (hu_int : Integrable (fun t ↦ u t p₀))
    (hu_diff : ∀ t, Differentiable ℝ (u t))
    (hu_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (u t) p‖ ≤ bound t) :
    partialXC (fun p ↦ timeFourier (fun t ↦ u t p) ω) p₀ =
      timeFourier (fun t ↦ partialXC (u t) p₀) ω := by
  obtain ⟨s, hs, bound, hbound_int, h_bound⟩ := hu_dom p₀
  exact partialDir_timeFourier ω eX hs hu_meas hu_int hu_diff h_bound hbound_int

/-- Commutation of `partialYC` with `timeFourier` under Lebesgue dominated spatial
differentiation. -/
theorem partialYC_timeFourier {u : ℝ → Space2D → ℂ} (ω : ℝ) (p₀ : Space2D)
    (hu_meas : ∀ q, AEStronglyMeasurable (fun t ↦ u t q))
    (hu_int : Integrable (fun t ↦ u t p₀))
    (hu_diff : ∀ t, Differentiable ℝ (u t))
    (hu_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (u t) p‖ ≤ bound t) :
    partialYC (fun p ↦ timeFourier (fun t ↦ u t p) ω) p₀ =
      timeFourier (fun t ↦ partialYC (u t) p₀) ω := by
  obtain ⟨s, hs, bound, hbound_int, h_bound⟩ := hu_dom p₀
  exact partialDir_timeFourier ω eY hs hu_meas hu_int hu_diff h_bound hbound_int

private theorem differentiable_partialDir_of_contDiff2 {f : Space2D → ℂ} (hf : ContDiff ℝ 2 f)
    (v : Space2D) : Differentiable ℝ (fun p ↦ fderiv ℝ f p v) := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℂ v).differentiable.comp hd

/-- Spatial differentiability of `partialXC (fun q ↦ timeFourier (u · q) ω)` under second-order
dominated spatial differentiation. -/
theorem differentiableAt_partialXC_timeFourier {u : ℝ → Space2D → ℂ} (ω : ℝ) (p₀ : Space2D)
    (hu_sp : ∀ t, ContDiff ℝ 2 (u t))
    (hu_meas : ∀ q, AEStronglyMeasurable (fun t ↦ u t q))
    (hu_int : ∀ q, Integrable (fun t ↦ u t q))
    (hu_dom1 : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (u t) p‖ ≤ bound t)
    (hu_dom2x : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (partialXC (u t)) p‖ ≤ bound t) :
    DifferentiableAt ℝ (partialXC (fun q ↦ timeFourier (fun t ↦ u t q) ω)) p₀ := by
  have hu_diff : ∀ t, Differentiable ℝ (u t) := fun t ↦ (hu_sp t).differentiable (by norm_num)
  have heq : partialXC (fun q ↦ timeFourier (fun t ↦ u t q) ω) =
      fun q ↦ timeFourier (fun t ↦ partialXC (u t) q) ω :=
    funext fun q ↦ partialXC_timeFourier ω q hu_meas (hu_int q) hu_diff hu_dom1
  rw [heq]
  exact differentiableAt_timeFourier_of_dom ω p₀
    (fun q ↦ aestronglyMeasurable_fderiv_apply hu_meas hu_diff)
    (integrable_partialXC_of_dom p₀ hu_meas hu_diff hu_dom1)
    (fun t ↦ differentiable_partialDir_of_contDiff2 (hu_sp t) eX) hu_dom2x

/-- Spatial differentiability of `partialYC (fun q ↦ timeFourier (u · q) ω)` under second-order
dominated spatial differentiation. -/
theorem differentiableAt_partialYC_timeFourier {u : ℝ → Space2D → ℂ} (ω : ℝ) (p₀ : Space2D)
    (hu_sp : ∀ t, ContDiff ℝ 2 (u t))
    (hu_meas : ∀ q, AEStronglyMeasurable (fun t ↦ u t q))
    (hu_int : ∀ q, Integrable (fun t ↦ u t q))
    (hu_dom1 : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (u t) p‖ ≤ bound t)
    (hu_dom2y : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (partialYC (u t)) p‖ ≤ bound t) :
    DifferentiableAt ℝ (partialYC (fun q ↦ timeFourier (fun t ↦ u t q) ω)) p₀ := by
  have hu_diff : ∀ t, Differentiable ℝ (u t) := fun t ↦ (hu_sp t).differentiable (by norm_num)
  have heq : partialYC (fun q ↦ timeFourier (fun t ↦ u t q) ω) =
      fun q ↦ timeFourier (fun t ↦ partialYC (u t) q) ω :=
    funext fun q ↦ partialYC_timeFourier ω q hu_meas (hu_int q) hu_diff hu_dom1
  rw [heq]
  exact differentiableAt_timeFourier_of_dom ω p₀
    (fun q ↦ aestronglyMeasurable_fderiv_apply hu_meas hu_diff)
    (integrable_partialYC_of_dom p₀ hu_meas hu_diff hu_dom1)
    (fun t ↦ differentiable_partialDir_of_contDiff2 (hu_sp t) eY) hu_dom2y

/-- Time-integrability of `secondPartialXC (u ·) p₀` under second-order dominated spatial
differentiation. -/
theorem integrable_secondPartialXC_of_dom {u : ℝ → Space2D → ℂ} (p₀ : Space2D)
    (hu_sp : ∀ t, ContDiff ℝ 2 (u t))
    (hu_meas : ∀ q, AEStronglyMeasurable (fun t ↦ u t q))
    (hu_dom2x : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (partialXC (u t)) p‖ ≤ bound t) :
    Integrable (fun t ↦ secondPartialXC (u t) p₀) := by
  have hu_diff : ∀ t, Differentiable ℝ (u t) := fun t ↦ (hu_sp t).differentiable (by norm_num)
  exact integrable_partialDir_of_dom p₀ eX
    (fun q ↦ aestronglyMeasurable_fderiv_apply hu_meas hu_diff)
    (fun t ↦ differentiable_partialDir_of_contDiff2 (hu_sp t) eX) hu_dom2x

/-- Time-integrability of `secondPartialYC (u ·) p₀` under second-order dominated spatial
differentiation. -/
theorem integrable_secondPartialYC_of_dom {u : ℝ → Space2D → ℂ} (p₀ : Space2D)
    (hu_sp : ∀ t, ContDiff ℝ 2 (u t))
    (hu_meas : ∀ q, AEStronglyMeasurable (fun t ↦ u t q))
    (hu_dom2y : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (partialYC (u t)) p‖ ≤ bound t) :
    Integrable (fun t ↦ secondPartialYC (u t) p₀) := by
  have hu_diff : ∀ t, Differentiable ℝ (u t) := fun t ↦ (hu_sp t).differentiable (by norm_num)
  exact integrable_partialDir_of_dom p₀ eY
    (fun q ↦ aestronglyMeasurable_fderiv_apply hu_meas hu_diff)
    (fun t ↦ differentiable_partialDir_of_contDiff2 (hu_sp t) eY) hu_dom2y

/-- Commutation of `secondPartialXC` with `timeFourier` under second-order Lebesgue dominated
spatial differentiation. -/
theorem secondPartialXC_timeFourier {u : ℝ → Space2D → ℂ} (ω : ℝ) (p₀ : Space2D)
    (hu_sp : ∀ t, ContDiff ℝ 2 (u t))
    (hu_meas : ∀ q, AEStronglyMeasurable (fun t ↦ u t q))
    (hu_int : ∀ q, Integrable (fun t ↦ u t q))
    (hu_dom1 : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (u t) p‖ ≤ bound t)
    (hu_dom2x : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (partialXC (u t)) p‖ ≤ bound t) :
    secondPartialXC (fun p ↦ timeFourier (fun t ↦ u t p) ω) p₀ =
      timeFourier (fun t ↦ secondPartialXC (u t) p₀) ω := by
  have hu_diff : ∀ t, Differentiable ℝ (u t) := fun t ↦ (hu_sp t).differentiable (by norm_num)
  have heq : partialXC (fun q ↦ timeFourier (fun t ↦ u t q) ω) =
      fun q ↦ timeFourier (fun t ↦ partialXC (u t) q) ω :=
    funext fun q ↦ partialXC_timeFourier ω q hu_meas (hu_int q) hu_diff hu_dom1
  rw [secondPartialXC_def, heq]
  obtain ⟨s, hs, bound, hbound_int, h_bound⟩ := hu_dom2x p₀
  exact partialDir_timeFourier ω eX hs
    (fun q ↦ aestronglyMeasurable_fderiv_apply hu_meas hu_diff)
    (integrable_partialXC_of_dom p₀ hu_meas hu_diff hu_dom1)
    (fun t ↦ differentiable_partialDir_of_contDiff2 (hu_sp t) eX) h_bound hbound_int

/-- Commutation of `secondPartialYC` with `timeFourier` under second-order Lebesgue dominated
spatial differentiation. -/
theorem secondPartialYC_timeFourier {u : ℝ → Space2D → ℂ} (ω : ℝ) (p₀ : Space2D)
    (hu_sp : ∀ t, ContDiff ℝ 2 (u t))
    (hu_meas : ∀ q, AEStronglyMeasurable (fun t ↦ u t q))
    (hu_int : ∀ q, Integrable (fun t ↦ u t q))
    (hu_dom1 : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (u t) p‖ ≤ bound t)
    (hu_dom2y : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (partialYC (u t)) p‖ ≤ bound t) :
    secondPartialYC (fun p ↦ timeFourier (fun t ↦ u t p) ω) p₀ =
      timeFourier (fun t ↦ secondPartialYC (u t) p₀) ω := by
  have hu_diff : ∀ t, Differentiable ℝ (u t) := fun t ↦ (hu_sp t).differentiable (by norm_num)
  have heq : partialYC (fun q ↦ timeFourier (fun t ↦ u t q) ω) =
      fun q ↦ timeFourier (fun t ↦ partialYC (u t) q) ω :=
    funext fun q ↦ partialYC_timeFourier ω q hu_meas (hu_int q) hu_diff hu_dom1
  rw [secondPartialYC_def, heq]
  obtain ⟨s, hs, bound, hbound_int, h_bound⟩ := hu_dom2y p₀
  exact partialDir_timeFourier ω eY hs
    (fun q ↦ aestronglyMeasurable_fderiv_apply hu_meas hu_diff)
    (integrable_partialYC_of_dom p₀ hu_meas hu_diff hu_dom1)
    (fun t ↦ differentiable_partialDir_of_contDiff2 (hu_sp t) eY) h_bound hbound_int

private theorem partialDir_mul_ofReal {c : Space2D → ℝ} {g : Space2D → ℂ} {p v : Space2D}
    (hc : DifferentiableAt ℝ c p) (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ (fun q ↦ (c q : ℂ) * g q) p v =
      ((fderiv ℝ c p v : ℝ) : ℂ) * g p + (c p : ℂ) * fderiv ℝ g p v := by
  have hcC : HasFDerivAt (fun q ↦ (c q : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ c p)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p hc.hasFDerivAt
  have hmul : HasFDerivAt (fun q ↦ (c q : ℂ) * g q)
      ((c p : ℂ) • fderiv ℝ g p + g p • (Complex.ofRealCLM.comp (fderiv ℝ c p))) p :=
    hcC.mul hg.hasFDerivAt
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  ring

/-- Spatial differentiability of `q ↦ (c (q 0) : ℂ) * timeFourier (v · q) ω` when `c` is `C¹` and
`v` admits dominated spatial differentiation. -/
theorem differentiableAt_ofReal_mul_timeFourier_x {c : ℝ → ℝ} {v : ℝ → Space2D → ℂ}
    (hc : ContDiff ℝ 1 c) (ω : ℝ) (p₀ : Space2D)
    (hv_meas : ∀ q, AEStronglyMeasurable (fun t ↦ v t q))
    (hv_int : Integrable (fun t ↦ v t p₀))
    (hv_diff : ∀ t, Differentiable ℝ (v t))
    (hv_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (v t) p‖ ≤ bound t) :
    DifferentiableAt ℝ (fun q ↦ (c (q 0) : ℂ) * timeFourier (fun t ↦ v t q) ω) p₀ := by
  have hc_sp : DifferentiableAt ℝ (fun q : Space2D ↦ c (q 0)) p₀ :=
    ((hc.differentiable one_ne_zero).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiable) p₀
  have hcC : DifferentiableAt ℝ (fun q : Space2D ↦ (c (q 0) : ℂ)) p₀ :=
    Complex.ofRealCLM.differentiableAt.comp p₀ hc_sp
  exact hcC.mul (differentiableAt_timeFourier_of_dom ω p₀ hv_meas hv_int hv_diff hv_dom)

/-- Spatial differentiability of `q ↦ (c (q 1) : ℂ) * timeFourier (v · q) ω` when `c` is `C¹` and
`v` admits dominated spatial differentiation. -/
theorem differentiableAt_ofReal_mul_timeFourier_y {c : ℝ → ℝ} {v : ℝ → Space2D → ℂ}
    (hc : ContDiff ℝ 1 c) (ω : ℝ) (p₀ : Space2D)
    (hv_meas : ∀ q, AEStronglyMeasurable (fun t ↦ v t q))
    (hv_int : Integrable (fun t ↦ v t p₀))
    (hv_diff : ∀ t, Differentiable ℝ (v t))
    (hv_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (v t) p‖ ≤ bound t) :
    DifferentiableAt ℝ (fun q ↦ (c (q 1) : ℂ) * timeFourier (fun t ↦ v t q) ω) p₀ := by
  have hc_sp : DifferentiableAt ℝ (fun q : Space2D ↦ c (q 1)) p₀ :=
    ((hc.differentiable one_ne_zero).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiable) p₀
  have hcC : DifferentiableAt ℝ (fun q : Space2D ↦ (c (q 1) : ℂ)) p₀ :=
    Complex.ofRealCLM.differentiableAt.comp p₀ hc_sp
  exact hcC.mul (differentiableAt_timeFourier_of_dom ω p₀ hv_meas hv_int hv_diff hv_dom)

/-- Time-integrability of `partialXC (fun q ↦ (c (q 0) : ℂ) * v t q) p₀`. -/
theorem integrable_partialXC_ofReal_mul {c : ℝ → ℝ} {v : ℝ → Space2D → ℂ}
    (hc : ContDiff ℝ 1 c) (p₀ : Space2D)
    (hv_meas : ∀ q, AEStronglyMeasurable (fun t ↦ v t q))
    (hv_int : Integrable (fun t ↦ v t p₀))
    (hv_diff : ∀ t, Differentiable ℝ (v t))
    (hv_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (v t) p‖ ≤ bound t) :
    Integrable (fun t ↦ partialXC (fun q ↦ (c (q 0) : ℂ) * v t q) p₀) := by
  have hc_sp : DifferentiableAt ℝ (fun q : Space2D ↦ c (q 0)) p₀ :=
    ((hc.differentiable one_ne_zero).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiable) p₀
  have heq : (fun t ↦ partialXC (fun q ↦ (c (q 0) : ℂ) * v t q) p₀) =
      fun t ↦ ((fderiv ℝ (fun q : Space2D ↦ c (q 0)) p₀ eX : ℝ) : ℂ) * v t p₀ +
        (c (p₀ 0) : ℂ) * partialXC (v t) p₀ :=
    funext fun t ↦ partialDir_mul_ofReal hc_sp (hv_diff t p₀)
  rw [heq]
  exact (hv_int.const_mul _).add
    ((integrable_partialXC_of_dom p₀ hv_meas hv_diff hv_dom).const_mul _)

/-- Time-integrability of `partialYC (fun q ↦ (c (q 1) : ℂ) * v t q) p₀`. -/
theorem integrable_partialYC_ofReal_mul {c : ℝ → ℝ} {v : ℝ → Space2D → ℂ}
    (hc : ContDiff ℝ 1 c) (p₀ : Space2D)
    (hv_meas : ∀ q, AEStronglyMeasurable (fun t ↦ v t q))
    (hv_int : Integrable (fun t ↦ v t p₀))
    (hv_diff : ∀ t, Differentiable ℝ (v t))
    (hv_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (v t) p‖ ≤ bound t) :
    Integrable (fun t ↦ partialYC (fun q ↦ (c (q 1) : ℂ) * v t q) p₀) := by
  have hc_sp : DifferentiableAt ℝ (fun q : Space2D ↦ c (q 1)) p₀ :=
    ((hc.differentiable one_ne_zero).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiable) p₀
  have heq : (fun t ↦ partialYC (fun q ↦ (c (q 1) : ℂ) * v t q) p₀) =
      fun t ↦ ((fderiv ℝ (fun q : Space2D ↦ c (q 1)) p₀ eY : ℝ) : ℂ) * v t p₀ +
        (c (p₀ 1) : ℂ) * partialYC (v t) p₀ :=
    funext fun t ↦ partialDir_mul_ofReal hc_sp (hv_diff t p₀)
  rw [heq]
  exact (hv_int.const_mul _).add
    ((integrable_partialYC_of_dom p₀ hv_meas hv_diff hv_dom).const_mul _)

/-- Commutation of `partialXC` with `timeFourier` on `(c (q 0) : ℂ) * v t q`. -/
theorem partialXC_ofReal_mul_timeFourier {c : ℝ → ℝ} {v : ℝ → Space2D → ℂ}
    (hc : ContDiff ℝ 1 c) (ω : ℝ) (p₀ : Space2D)
    (hv_meas : ∀ q, AEStronglyMeasurable (fun t ↦ v t q))
    (hv_int : Integrable (fun t ↦ v t p₀))
    (hv_diff : ∀ t, Differentiable ℝ (v t))
    (hv_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (v t) p‖ ≤ bound t) :
    partialXC (fun q ↦ (c (q 0) : ℂ) * timeFourier (fun t ↦ v t q) ω) p₀ =
      timeFourier (fun t ↦ partialXC (fun q ↦ (c (q 0) : ℂ) * v t q) p₀) ω := by
  have hc_sp : DifferentiableAt ℝ (fun q : Space2D ↦ c (q 0)) p₀ :=
    ((hc.differentiable one_ne_zero).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiable) p₀
  have htf_diff := differentiableAt_timeFourier_of_dom ω p₀ hv_meas hv_int hv_diff hv_dom
  have hpx_int := integrable_partialXC_of_dom p₀ hv_meas hv_diff hv_dom
  have heq : (fun t ↦ partialXC (fun q ↦ (c (q 0) : ℂ) * v t q) p₀) =
      fun t ↦ ((fderiv ℝ (fun q : Space2D ↦ c (q 0)) p₀ eX : ℝ) : ℂ) * v t p₀ +
        (c (p₀ 0) : ℂ) * partialXC (v t) p₀ :=
    funext fun t ↦ partialDir_mul_ofReal hc_sp (hv_diff t p₀)
  rw [partialXC_def, partialDir_mul_ofReal hc_sp htf_diff, ← partialXC_def,
    partialXC_timeFourier ω p₀ hv_meas hv_int hv_diff hv_dom, heq,
    timeFourier_add (hv_int.const_mul _) (hpx_int.const_mul _),
    timeFourier_const_mul, timeFourier_const_mul]

/-- Commutation of `partialYC` with `timeFourier` on `(c (q 1) : ℂ) * v t q`. -/
theorem partialYC_ofReal_mul_timeFourier {c : ℝ → ℝ} {v : ℝ → Space2D → ℂ}
    (hc : ContDiff ℝ 1 c) (ω : ℝ) (p₀ : Space2D)
    (hv_meas : ∀ q, AEStronglyMeasurable (fun t ↦ v t q))
    (hv_int : Integrable (fun t ↦ v t p₀))
    (hv_diff : ∀ t, Differentiable ℝ (v t))
    (hv_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (v t) p‖ ≤ bound t) :
    partialYC (fun q ↦ (c (q 1) : ℂ) * timeFourier (fun t ↦ v t q) ω) p₀ =
      timeFourier (fun t ↦ partialYC (fun q ↦ (c (q 1) : ℂ) * v t q) p₀) ω := by
  have hc_sp : DifferentiableAt ℝ (fun q : Space2D ↦ c (q 1)) p₀ :=
    ((hc.differentiable one_ne_zero).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiable) p₀
  have htf_diff := differentiableAt_timeFourier_of_dom ω p₀ hv_meas hv_int hv_diff hv_dom
  have hpy_int := integrable_partialYC_of_dom p₀ hv_meas hv_diff hv_dom
  have heq : (fun t ↦ partialYC (fun q ↦ (c (q 1) : ℂ) * v t q) p₀) =
      fun t ↦ ((fderiv ℝ (fun q : Space2D ↦ c (q 1)) p₀ eY : ℝ) : ℂ) * v t p₀ +
        (c (p₀ 1) : ℂ) * partialYC (v t) p₀ :=
    funext fun t ↦ partialDir_mul_ofReal hc_sp (hv_diff t p₀)
  rw [partialYC_def, partialDir_mul_ofReal hc_sp htf_diff, ← partialYC_def,
    partialYC_timeFourier ω p₀ hv_meas hv_int hv_diff hv_dom, heq,
    timeFourier_add (hv_int.const_mul _) (hpy_int.const_mul _),
    timeFourier_const_mul, timeFourier_const_mul]

end TimeFourier

/-! ### 2. Complex Coordinate Stretching -/

section ComplexStretching

/-- PML coordinate stretching factor `1 + i λ / ω` from Section 3.1 (line 224). -/
def pmlStretchFactor (lam ω : ℝ) : ℂ :=
  1 + Complex.I * (lam : ℂ) / (ω : ℂ)

/-- Definitional unfolding of `pmlStretchFactor`. -/
theorem pmlStretchFactor_def (lam ω : ℝ) :
    pmlStretchFactor lam ω = 1 + Complex.I * (lam : ℂ) / (ω : ℂ) := rfl

/-- When damping vanishes (`lam = 0`), the stretching factor is `1`. -/
@[simp]
theorem pmlStretchFactor_zero (ω : ℝ) : pmlStretchFactor 0 ω = 1 := by
  simp [pmlStretchFactor_def]

/-- For all real `lam` and `ω`, the stretching factor `1 + i λ / ω` has real part `1`, hence is
never zero. -/
theorem pmlStretchFactor_ne_zero (lam ω : ℝ) : pmlStretchFactor lam ω ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [pmlStretchFactor_def, add_re, one_re, Complex.div_ofReal_re, mul_re, I_re, zero_mul,
    ofReal_im, I_im, mul_zero, sub_self, zero_div, add_zero, zero_re] at hre
  exact one_ne_zero hre

/-- Complex stretched spatial coordinate `\tilde{x} = x + (i / ω) ∫₀ˣ λ(s) ds` from eq. (219). -/
def complexStretchedCoord (lam : ℝ → ℝ) (ω x : ℝ) : ℂ :=
  (x : ℂ) + (Complex.I / (ω : ℂ)) * ((∫ s in (0 : ℝ)..x, lam s : ℝ) : ℂ)

/-- Definitional unfolding of `complexStretchedCoord`. -/
theorem complexStretchedCoord_def (lam : ℝ → ℝ) (ω x : ℝ) :
    complexStretchedCoord lam ω x =
      (x : ℂ) + (Complex.I / (ω : ℂ)) * ((∫ s in (0 : ℝ)..x, lam s : ℝ) : ℂ) := rfl

/-- Derivative of the complex stretched coordinate: for continuous `lam` and `ω ≠ 0`,
`d\tilde{x}/dx = 1 + i λ(x) / ω = pmlStretchFactor (lam x) ω` (eq. (224)). -/
theorem hasDerivAt_complexStretchedCoord {lam : ℝ → ℝ} (hlam : Continuous lam)
    {ω : ℝ} (hω : ω ≠ 0) (x : ℝ) :
    HasDerivAt (complexStretchedCoord lam ω) (pmlStretchFactor (lam x) ω) x := by
  have hint : HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, lam s) (lam x) x :=
    intervalIntegral.integral_hasDerivAt_right (hlam.intervalIntegrable 0 x)
      (hlam.stronglyMeasurableAtFilter _ _) hlam.continuousAt
  have hcomplex : HasDerivAt (fun r : ℝ ↦ ((∫ s in (0 : ℝ)..r, lam s : ℝ) : ℂ))
      ((lam x : ℝ) : ℂ) x :=
    hint.ofReal_comp
  have hprod : HasDerivAt (fun r : ℝ ↦ (Complex.I / (ω : ℂ)) *
        ((∫ s in (0 : ℝ)..r, lam s : ℝ) : ℂ))
      ((Complex.I / (ω : ℂ)) * (lam x : ℂ)) x :=
    hcomplex.const_mul (Complex.I / (ω : ℂ))
  have hid : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) (1 : ℂ) x :=
    (hasDerivAt_id' x).ofReal_comp
  have hsum := hid.fun_add hprod
  have hfun : (fun r : ℝ ↦ (r : ℂ) + (Complex.I / (ω : ℂ)) *
      ((∫ s in (0 : ℝ)..r, lam s : ℝ) : ℂ)) = complexStretchedCoord lam ω :=
    funext fun r ↦ (complexStretchedCoord_def lam ω r).symm
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  rw [pmlStretchFactor_def]
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  field_simp [hωc]

/-- Stretched-coordinate chain rule (`\frac{\partial}{\partial \tilde{x}} =
(1 + i λ / ω)⁻¹ \frac{\partial}{\partial x}`, line 224): for a holomorphic function `F` along
the stretched path `complexStretchedCoord lam ω`,
`(1 + i λ(x) / ω)⁻¹ ∂_x(F ∘ \tilde{x}) = F'(\tilde{x})`. -/
theorem inv_pmlStretchFactor_mul_deriv_comp {lam : ℝ → ℝ} (hlam : Continuous lam)
    {ω : ℝ} (hω : ω ≠ 0) {F : ℂ → ℂ} {F' : ℂ} {x : ℝ}
    (hF : HasDerivAt F F' (complexStretchedCoord lam ω x)) :
    (pmlStretchFactor (lam x) ω)⁻¹ *
        deriv (fun s ↦ F (complexStretchedCoord lam ω s)) x = F' := by
  have htilde := hasDerivAt_complexStretchedCoord hlam hω x
  have hcomp : HasDerivAt (fun s ↦ F (complexStretchedCoord lam ω s))
      (F' * pmlStretchFactor (lam x) ω) x := by
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using hF.scomp x htilde
  rw [hcomp.deriv]
  have hne := pmlStretchFactor_ne_zero (lam x) ω
  field_simp [hne]

end ComplexStretching

end

end Papers.arxiv_2411_12443
