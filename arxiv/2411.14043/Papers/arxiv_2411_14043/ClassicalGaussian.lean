module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Lo Giudice, Lorenzo Leone, Fedele
   Lizzi, "From classical probability densities to quantum states: quantization of Gaussians for
   arbitrary orderings", arXiv:2411.14043 (v2), https://arxiv.org/abs/2411.14043. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Prod

import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Classical Phase-Space Densities, Gaussians, and Fourier Transforms

This module formalizes the classical phase-space foundations for `arXiv:2411.14043v2`:
1. Complex phase-space coordinates `phaseZ`, inverse `phaseZInv`, and Lebesgue Jacobian `2`.
2. Integrable normalized classical probability densities `IsClassicalDensity`, second moments
   `HasFiniteSecondMoments`, convex decompositions, variances, shifts, and centering.
3. Classical Gaussian densities `gaussianDensity` and `displacedGaussian`, their means, second
   moments, and variances `(2 * lam)⁻¹`.
4. Real and complex phase-space Fourier transforms `realFourier` and `cplxFourier`, reality
   conditions, symplectic conversion, bounds, continuity, and explicit Gaussian formulas.
-/

public section

namespace Papers.arxiv_2411_14043

open MeasureTheory Filter Set
open scoped Topology

/-! ### 1. Complex Phase-Space Coordinate and Jacobian -/

/-- Complex phase-space coordinate `z = (q + i p) / √2` on `ℝ × ℝ`. -/
noncomputable def phaseZ (qp : ℝ × ℝ) : ℂ :=
  ((qp.1 : ℂ) + Complex.I * (qp.2 : ℂ)) / Real.sqrt 2

/-- Definitional equation for `phaseZ`. -/
theorem phaseZ_def :
    phaseZ = fun qp : ℝ × ℝ ↦ ((qp.1 : ℂ) + Complex.I * (qp.2 : ℂ)) / Real.sqrt 2 := by rfl

/-- Pointwise evaluation of `phaseZ`. -/
theorem phaseZ_apply (qp : ℝ × ℝ) :
    phaseZ qp = ((qp.1 : ℂ) + Complex.I * (qp.2 : ℂ)) / Real.sqrt 2 := by rfl

/-- Inverse complex phase-space coordinate `(q, p) = (√2 Re z, √2 Im z)`. -/
noncomputable def phaseZInv (z : ℂ) : ℝ × ℝ :=
  (Real.sqrt 2 * z.re, Real.sqrt 2 * z.im)

/-- Definitional equation for `phaseZInv`. -/
theorem phaseZInv_def :
    phaseZInv = fun z : ℂ ↦ (Real.sqrt 2 * z.re, Real.sqrt 2 * z.im) := by rfl

/-- Pointwise evaluation of `phaseZInv`. -/
@[simp] theorem phaseZInv_apply (z : ℂ) :
    phaseZInv z = (Real.sqrt 2 * z.re, Real.sqrt 2 * z.im) := by rfl

/-- Real part of `phaseZ qp`. -/
@[simp] theorem phaseZ_re (qp : ℝ × ℝ) : (phaseZ qp).re = qp.1 / Real.sqrt 2 := by
  rw [phaseZ_apply, Complex.div_ofReal_re]
  simp [Complex.add_re, Complex.mul_re]

/-- Imaginary part of `phaseZ qp`. -/
@[simp] theorem phaseZ_im (qp : ℝ × ℝ) : (phaseZ qp).im = qp.2 / Real.sqrt 2 := by
  rw [phaseZ_apply, Complex.div_ofReal_im]
  simp [Complex.add_im, Complex.mul_im]

/-- Right inverse property `phaseZ (phaseZInv z) = z`. -/
theorem phaseZ_inv (z : ℂ) : phaseZ (phaseZInv z) = z := by
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  apply Complex.ext
  · simp [mul_div_cancel_left₀ _ hsq]
  · simp [mul_div_cancel_left₀ _ hsq]

/-- Left inverse property `phaseZInv (phaseZ qp) = qp`. -/
theorem inv_phaseZ (qp : ℝ × ℝ) : phaseZInv (phaseZ qp) = qp := by
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  ext <;> simp [mul_div_cancel₀ _ hsq]

/-- Bijectivity of `phaseZ : ℝ × ℝ → ℂ`. -/
theorem phaseZ_bijective : Function.Bijective phaseZ :=
  Function.bijective_iff_has_inverse.mpr ⟨phaseZInv, inv_phaseZ, phaseZ_inv⟩

/-- Squared modulus `‖phaseZ qp‖ ^ 2 = (q ^ 2 + p ^ 2) / 2`. -/
theorem phaseZ_norm_sq (qp : ℝ × ℝ) : ‖phaseZ qp‖ ^ 2 = (qp.1 ^ 2 + qp.2 ^ 2) / 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, phaseZ_re, phaseZ_im]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp
  rw [hsq]
  ring

/-- Continuity of `phaseZ`. -/
@[fun_prop] theorem continuous_phaseZ : Continuous phaseZ := by
  change Continuous (fun qp : ℝ × ℝ ↦ ((qp.1 : ℂ) + Complex.I * (qp.2 : ℂ)) / Real.sqrt 2)
  fun_prop

/-- Measurability of `phaseZ`. -/
@[fun_prop] theorem measurable_phaseZ : Measurable phaseZ := continuous_phaseZ.measurable

/-- Continuity of `phaseZInv`. -/
@[fun_prop] theorem continuous_phaseZInv : Continuous phaseZInv := by
  change Continuous (fun z : ℂ ↦ (Real.sqrt 2 * z.re, Real.sqrt 2 * z.im))
  fun_prop

/-- Measurability of `phaseZInv`. -/
@[fun_prop] theorem measurable_phaseZInv : Measurable phaseZInv := continuous_phaseZInv.measurable

private lemma phaseZ_eq_smul_equiv (qp : ℝ × ℝ) :
    phaseZ qp = (Real.sqrt 2)⁻¹ • Complex.measurableEquivRealProd.symm qp := by
  rw [phaseZ_apply]
  apply Complex.ext
  · simp [Complex.real_smul, div_eq_inv_mul]
  · simp [Complex.real_smul, div_eq_inv_mul]

/-- Integrability equivalence across the complex phase-space change of variables `phaseZ`. -/
theorem integrable_comp_phaseZ_iff {E : Type*} [NormedAddCommGroup E] {F : ℂ → E} :
    Integrable (fun qp : ℝ × ℝ ↦ F (phaseZ qp)) MeasureTheory.volume ↔
      Integrable F MeasureTheory.volume := by
  let g : ℂ → E := fun z ↦ F ((Real.sqrt 2)⁻¹ • z)
  have hfun : (fun qp : ℝ × ℝ ↦ F (phaseZ qp)) =
      g ∘ Complex.measurableEquivRealProd.symm := by
    ext qp; simp [g, phaseZ_eq_smul_equiv]
  rw [hfun,
    Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
  exact MeasureTheory.integrable_comp_smul_iff volume F
    (inv_ne_zero (Real.sqrt_ne_zero'.mpr two_pos))

/-- Jacobian identity `∫ qp : ℝ × ℝ, F (phaseZ qp) = 2 • ∫ z : ℂ, F z`. -/
theorem integral_comp_phaseZ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℂ → E) :
    (∫ qp : ℝ × ℝ, F (phaseZ qp)) = (2 : ℝ) • ∫ z : ℂ, F z := by
  have hfun : (fun qp : ℝ × ℝ ↦ F (phaseZ qp)) =
      fun qp ↦ F ((Real.sqrt 2)⁻¹ • Complex.measurableEquivRealProd.symm qp) := by
    ext qp; rw [phaseZ_eq_smul_equiv]
  rw [hfun,
    Complex.volume_preserving_equiv_real_prod.symm.integral_comp'
      (fun z : ℂ ↦ F ((Real.sqrt 2)⁻¹ • z))]
  rw [MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg volume F (Real.sqrt_nonneg 2),
    Complex.finrank_real_complex, Real.sq_sqrt zero_le_two]

/-! ### 2. Classical Probability Densities, Convex Sums, Moments, and Shifts -/

/-- A normalized, nonnegative, integrable phase-space probability density on `ℝ × ℝ`. -/
structure IsClassicalDensity (ρ : ℝ × ℝ → ℝ) : Prop where
  nonneg : ∀ qp, 0 ≤ ρ qp
  integrable : Integrable ρ MeasureTheory.volume
  integral_eq_one : (∫ qp : ℝ × ℝ, ρ qp) = 1

/-- Classical expectation `∫ qp, f qp * ρ qp` of an observable `f` with respect to `ρ`. -/
noncomputable def classicalExpectation (ρ f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ qp : ℝ × ℝ, f qp * ρ qp

/-- Definitional equation for `classicalExpectation`. -/
theorem classicalExpectation_def :
    classicalExpectation = fun ρ f : ℝ × ℝ → ℝ ↦ ∫ qp : ℝ × ℝ, f qp * ρ qp := by rfl

/-- Pointwise evaluation of `classicalExpectation`. -/
@[simp] theorem classicalExpectation_apply (ρ f : ℝ × ℝ → ℝ) :
    classicalExpectation ρ f = ∫ qp : ℝ × ℝ, f qp * ρ qp := by rfl

/-- First position moment `⟨q⟩_ρ = ∫ qp, q * ρ(q, p)`. -/
noncomputable def meanQ (ρ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ qp : ℝ × ℝ, qp.1 * ρ qp

/-- Definitional equation for `meanQ`. -/
theorem meanQ_def : meanQ = fun ρ : ℝ × ℝ → ℝ ↦ ∫ qp : ℝ × ℝ, qp.1 * ρ qp := by rfl

/-- Evaluation of `meanQ`. -/
@[simp] theorem meanQ_apply (ρ : ℝ × ℝ → ℝ) :
    meanQ ρ = ∫ qp : ℝ × ℝ, qp.1 * ρ qp := by rfl

/-- First momentum moment `⟨p⟩_ρ = ∫ qp, p * ρ(q, p)`. -/
noncomputable def meanP (ρ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ qp : ℝ × ℝ, qp.2 * ρ qp

/-- Definitional equation for `meanP`. -/
theorem meanP_def : meanP = fun ρ : ℝ × ℝ → ℝ ↦ ∫ qp : ℝ × ℝ, qp.2 * ρ qp := by rfl

/-- Evaluation of `meanP`. -/
@[simp] theorem meanP_apply (ρ : ℝ × ℝ → ℝ) :
    meanP ρ = ∫ qp : ℝ × ℝ, qp.2 * ρ qp := by rfl

/-- Position variance `Δ_q^2 = ∫ qp, (q - ⟨q⟩_ρ)^2 * ρ(q, p)`. -/
noncomputable def varQ (ρ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ qp : ℝ × ℝ, (qp.1 - meanQ ρ) ^ 2 * ρ qp

/-- Definitional equation for `varQ`. -/
theorem varQ_def :
    varQ = fun ρ : ℝ × ℝ → ℝ ↦ ∫ qp : ℝ × ℝ, (qp.1 - meanQ ρ) ^ 2 * ρ qp := by rfl

/-- Evaluation of `varQ`. -/
@[simp] theorem varQ_apply (ρ : ℝ × ℝ → ℝ) :
    varQ ρ = ∫ qp : ℝ × ℝ, (qp.1 - meanQ ρ) ^ 2 * ρ qp := by rfl

/-- Momentum variance `Δ_p^2 = ∫ qp, (p - ⟨p⟩_ρ)^2 * ρ(q, p)`. -/
noncomputable def varP (ρ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ qp : ℝ × ℝ, (qp.2 - meanP ρ) ^ 2 * ρ qp

/-- Definitional equation for `varP`. -/
theorem varP_def :
    varP = fun ρ : ℝ × ℝ → ℝ ↦ ∫ qp : ℝ × ℝ, (qp.2 - meanP ρ) ^ 2 * ρ qp := by rfl

/-- Evaluation of `varP`. -/
@[simp] theorem varP_apply (ρ : ℝ × ℝ → ℝ) :
    varP ρ = ∫ qp : ℝ × ℝ, (qp.2 - meanP ρ) ^ 2 * ρ qp := by rfl

/-- Finite second radial moment condition `∫ (q^2 + p^2) * ρ(q, p) < ∞`. -/
structure HasFiniteSecondMoments (ρ : ℝ × ℝ → ℝ) : Prop where
  integrable_radius_sq :
    Integrable (fun qp : ℝ × ℝ ↦ (qp.1 ^ 2 + qp.2 ^ 2) * ρ qp) MeasureTheory.volume

/-- Convex combinations of classical probability densities are classical probability densities. -/
theorem isClassicalDensity_convexCombo {ρ₁ ρ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsClassicalDensity ρ₁) (h₂ : IsClassicalDensity ρ₂)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsClassicalDensity (fun qp ↦ α * ρ₁ qp + (1 - α) * ρ₂ qp) where
  nonneg qp := add_nonneg (mul_nonneg hα.1 (h₁.nonneg qp))
    (mul_nonneg (sub_nonneg.mpr hα.2) (h₂.nonneg qp))
  integrable := (h₁.integrable.const_mul α).add (h₂.integrable.const_mul (1 - α))
  integral_eq_one := by
    rw [integral_add (h₁.integrable.const_mul α) (h₂.integrable.const_mul (1 - α)),
      integral_const_mul, integral_const_mul, h₁.integral_eq_one, h₂.integral_eq_one]
    ring

/-- Every integrable classical density admits a nontrivial convex decomposition (`ρ₁ ≠ ρ₂`),
showing that no integrable function on `ℝ × ℝ` is a pure state. -/
theorem exists_nontrivial_convex_decomposition {ρ : ℝ × ℝ → ℝ} (hρ : IsClassicalDensity ρ) :
    ∃ ρ₁ ρ₂ : ℝ × ℝ → ℝ, ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      IsClassicalDensity ρ₁ ∧ IsClassicalDensity ρ₂ ∧
        ρ = (fun qp ↦ α * ρ₁ qp + (1 - α) * ρ₂ qp) ∧ ρ₁ ≠ ρ₂ := by
  let S : ℝ → Set (ℝ × ℝ) := fun t ↦ {qp : ℝ × ℝ | qp.1 ≤ t}
  have hS_meas : ∀ t : ℝ, MeasurableSet (S t) := fun t ↦
    measurableSet_le measurable_fst measurable_const
  let F : ℝ → ℝ := fun t ↦ ∫ qp : ℝ × ℝ, (S t).indicator ρ qp
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable ((S t).indicator ρ) volume := fun t ↦
    hρ.integrable.aestronglyMeasurable.indicator (hS_meas t)
  have hF_bound : ∀ t : ℝ, ∀ᵐ qp : ℝ × ℝ, ‖(S t).indicator ρ qp‖ ≤ ρ qp := by
    intro t
    refine ae_of_all _ fun qp ↦ ?_
    by_cases h : qp ∈ S t
    · simp [h, abs_of_nonneg (hρ.nonneg qp)]
    · simp [h, hρ.nonneg qp]
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro t₀
    refine continuousAt_of_dominated (Eventually.of_forall hF_meas)
      (Eventually.of_forall hF_bound) hρ.integrable ?_
    have hnull : volume {qp : ℝ × ℝ | qp.1 = t₀} = 0 := by
      have heq : {qp : ℝ × ℝ | qp.1 = t₀} = ({t₀} : Set ℝ) ×ˢ Set.univ := by
        ext qp; simp
      rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hae : ∀ᵐ qp : ℝ × ℝ, qp.1 ≠ t₀ := by
      rw [ae_iff]; simpa [not_not] using hnull
    filter_upwards [hae] with qp hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hconst : (fun t ↦ (S t).indicator ρ qp) =ᶠ[𝓝 t₀] fun _ ↦ ρ qp := by
        filter_upwards [Ioi_mem_nhds hlt] with t ht
        simp [S, ht.le]
      exact continuousAt_const.congr hconst.symm
    · have hconst : (fun t ↦ (S t).indicator ρ qp) =ᶠ[𝓝 t₀] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds hgt] with t ht
        simp [S, not_le.mpr ht]
      exact continuousAt_const.congr hconst.symm
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    have h0 : (∫ _ : ℝ × ℝ, (0 : ℝ)) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence ρ
      (Eventually.of_forall hF_meas) (Eventually.of_forall hF_bound) hρ.integrable
      (ae_of_all _ fun qp ↦ ?_)
    have hev : (fun t ↦ (S t).indicator ρ qp) =ᶠ[atBot] fun _ ↦ 0 := by
      filter_upwards [eventually_lt_atBot qp.1] with t ht
      simp [S, not_le.mpr ht]
    exact tendsto_const_nhds.congr' hev.symm
  have hF_top : Tendsto F atTop (𝓝 1) := by
    rw [← hρ.integral_eq_one]
    refine tendsto_integral_filter_of_dominated_convergence ρ
      (Eventually.of_forall hF_meas) (Eventually.of_forall hF_bound) hρ.integrable
      (ae_of_all _ fun qp ↦ ?_)
    have hev : (fun t ↦ (S t).indicator ρ qp) =ᶠ[atTop] fun _ ↦ ρ qp := by
      filter_upwards [eventually_ge_atTop qp.1] with t ht
      simp [S, ht]
    exact tendsto_const_nhds.congr' hev.symm
  obtain ⟨b, hb⟩ := (hF_top.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  obtain ⟨a, ha, hab⟩ :=
    ((hF_bot.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (eventually_le_atBot b)).exists
  obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc hab hF_cont.continuousOn ⟨ha.le, hb.le⟩
  have h_ind_int : Integrable ((S t₀).indicator ρ) volume :=
    hρ.integrable.indicator (hS_meas t₀)
  have h_compl_int : Integrable ((S t₀)ᶜ.indicator ρ) volume :=
    hρ.integrable.indicator (hS_meas t₀).compl
  have h_sum_ind : ∀ qp : ℝ × ℝ, (S t₀).indicator ρ qp + (S t₀)ᶜ.indicator ρ qp = ρ qp :=
    fun qp ↦ by by_cases h : qp ∈ S t₀ <;> simp [h]
  have h_compl_val : (∫ qp : ℝ × ℝ, (S t₀)ᶜ.indicator ρ qp) = 1 / 2 := by
    have hadd := integral_add h_ind_int h_compl_int
    simp_rw [h_sum_ind] at hadd
    rw [hρ.integral_eq_one] at hadd
    change 1 = F t₀ + ∫ qp : ℝ × ℝ, (S t₀)ᶜ.indicator ρ qp at hadd
    linarith [ht₀]
  refine ⟨fun qp ↦ 2 * (S t₀).indicator ρ qp, fun qp ↦ 2 * (S t₀)ᶜ.indicator ρ qp, 1 / 2,
    by norm_num, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun qp ↦ mul_nonneg (by norm_num) (Set.indicator_nonneg (fun x _ ↦ hρ.nonneg x) qp),
      h_ind_int.const_mul 2, ?_⟩
    rw [integral_const_mul]
    change 2 * F t₀ = 1
    linarith [ht₀]
  · refine ⟨fun qp ↦ mul_nonneg (by norm_num) (Set.indicator_nonneg (fun x _ ↦ hρ.nonneg x) qp),
      h_compl_int.const_mul 2, ?_⟩
    rw [integral_const_mul, h_compl_val]
    norm_num
  · ext qp
    have hsum := h_sum_ind qp
    linarith
  · intro heq
    have hzero : ∀ qp : ℝ × ℝ, (S t₀).indicator ρ qp = 0 := by
      intro qp
      by_cases hmem : qp ∈ S t₀
      · have hq := congrFun heq qp
        have h1 : 2 * (S t₀).indicator ρ qp = 2 * ρ qp := by simp [hmem]
        have h2 : 2 * (S t₀)ᶜ.indicator ρ qp = 0 := by simp [hmem]
        have hρ0 : ρ qp = 0 := by linarith
        simp [hmem, hρ0]
      · simp [hmem]
    have hF0 : F t₀ = 0 := by simp [F, hzero]
    linarith [ht₀]

/-! ### 2b. Variances, Second-Moment Integrability, Uncertainty, Shifts, and Centering -/

private lemma measurePreserving_swap_vol :
    MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap

private lemma integrable_swap_iff {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E} :
    Integrable (fun qp : ℝ × ℝ ↦ f qp.swap) volume ↔ Integrable f volume :=
  measurePreserving_swap_vol.integrable_comp_emb
    (Homeomorph.prodComm ℝ ℝ).measurableEmbedding

private lemma integral_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) :
    (∫ qp : ℝ × ℝ, f qp.swap) = ∫ qp : ℝ × ℝ, f qp :=
  measurePreserving_swap_vol.integral_comp (Homeomorph.prodComm ℝ ℝ).measurableEmbedding f

private lemma measurePreserving_add_prod (q₀ p₀ : ℝ) :
    MeasurePreserving (MeasurableEquiv.addRight (q₀, p₀) : ℝ × ℝ ≃ᵐ ℝ × ℝ) volume volume := by
  have h : ⇑(MeasurableEquiv.addRight (q₀, p₀) : ℝ × ℝ ≃ᵐ ℝ × ℝ) =
      Prod.map (· + q₀) (· + p₀) := by
    ext qp <;> rfl
  rw [Measure.volume_eq_prod, h]
  exact (measurePreserving_add_right (volume : Measure ℝ) q₀).prod
    (measurePreserving_add_right (volume : Measure ℝ) p₀)

private lemma integrable_add_prod_iff {E : Type*} [NormedAddCommGroup E]
    (f : ℝ × ℝ → E) (q₀ p₀ : ℝ) :
    Integrable (fun qp : ℝ × ℝ ↦ f (qp.1 + q₀, qp.2 + p₀)) volume ↔ Integrable f volume := by
  have h : (fun qp : ℝ × ℝ ↦ f (qp.1 + q₀, qp.2 + p₀)) =
      f ∘ ⇑(MeasurableEquiv.addRight (q₀, p₀) : ℝ × ℝ ≃ᵐ ℝ × ℝ) := by
    ext qp; rfl
  rw [h]
  exact (measurePreserving_add_prod q₀ p₀).integrable_comp_emb
    (MeasurableEquiv.addRight (q₀, p₀) : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding

private lemma integral_add_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (q₀ p₀ : ℝ) :
    (∫ qp : ℝ × ℝ, f (qp.1 + q₀, qp.2 + p₀)) = ∫ qp : ℝ × ℝ, f qp :=
  (measurePreserving_add_prod q₀ p₀).integral_comp' f

private def swapDensity (ρ : ℝ × ℝ → ℝ) (qp : ℝ × ℝ) : ℝ := ρ qp.swap

private lemma isClassicalDensity_swap {ρ : ℝ × ℝ → ℝ} (hρ : IsClassicalDensity ρ) :
    IsClassicalDensity (swapDensity ρ) where
  nonneg qp := hρ.nonneg qp.swap
  integrable := integrable_swap_iff.mpr hρ.integrable
  integral_eq_one := by simpa [swapDensity] using (integral_swap ρ).trans hρ.integral_eq_one

private lemma hasFiniteSecondMoments_swap {ρ : ℝ × ℝ → ℝ} (h2 : HasFiniteSecondMoments ρ) :
    HasFiniteSecondMoments (swapDensity ρ) where
  integrable_radius_sq := by
    have h := integrable_swap_iff.mpr h2.integrable_radius_sq
    refine h.congr (ae_of_all _ fun qp ↦ ?_)
    simp [swapDensity, add_comm]

private lemma meanQ_swap (ρ : ℝ × ℝ → ℝ) : meanQ (swapDensity ρ) = meanP ρ := by
  simpa [meanQ_apply, meanP_apply, swapDensity] using integral_swap (fun qp : ℝ × ℝ ↦ qp.2 * ρ qp)

private lemma varQ_swap (ρ : ℝ × ℝ → ℝ) : varQ (swapDensity ρ) = varP ρ := by
  rw [varQ_apply, varP_apply, meanQ_swap]
  exact integral_swap (fun qp : ℝ × ℝ ↦ (qp.2 - meanP ρ) ^ 2 * ρ qp)

/-- Position variance `varQ ρ` is nonnegative for any classical probability density `ρ`. -/
theorem varQ_nonneg {ρ : ℝ × ℝ → ℝ} (hρ : IsClassicalDensity ρ) : 0 ≤ varQ ρ := by
  rw [varQ_apply]
  exact integral_nonneg fun qp ↦ mul_nonneg (sq_nonneg _) (hρ.nonneg qp)

/-- Momentum variance `varP ρ` is nonnegative for any classical probability density `ρ`. -/
theorem varP_nonneg {ρ : ℝ × ℝ → ℝ} (hρ : IsClassicalDensity ρ) : 0 ≤ varP ρ := by
  rw [← varQ_swap]
  exact varQ_nonneg (isClassicalDensity_swap hρ)

/-- Under finite second moments, `q * ρ(q, p)` is integrable on `ℝ × ℝ`. -/
theorem integrable_q_mul_of_hasFiniteSecondMoments {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (h2 : HasFiniteSecondMoments ρ) :
    Integrable (fun qp : ℝ × ℝ ↦ qp.1 * ρ qp) volume := by
  refine (hρ.integrable.add h2.integrable_radius_sq).mono' ?_ ?_
  · exact continuous_fst.aestronglyMeasurable.mul hρ.integrable.aestronglyMeasurable
  · refine ae_of_all _ fun qp ↦ ?_
    have hρ0 : 0 ≤ ρ qp := hρ.nonneg qp
    have hq : |qp.1| ≤ 1 + (qp.1 ^ 2 + qp.2 ^ 2) := by
      nlinarith [sq_abs qp.1, sq_nonneg (|qp.1| - 1), sq_nonneg qp.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ0]
    dsimp only [Pi.add_apply]
    nlinarith

/-- Under finite second moments, `p * ρ(q, p)` is integrable on `ℝ × ℝ`. -/
theorem integrable_p_mul_of_hasFiniteSecondMoments {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (h2 : HasFiniteSecondMoments ρ) :
    Integrable (fun qp : ℝ × ℝ ↦ qp.2 * ρ qp) volume := by
  have h := integrable_q_mul_of_hasFiniteSecondMoments
    (isClassicalDensity_swap hρ) (hasFiniteSecondMoments_swap h2)
  exact integrable_swap_iff.mp (by simpa [swapDensity] using h)

/-- Under finite second moments, `q ^ 2 * ρ(q, p)` is integrable on `ℝ × ℝ`. -/
theorem integrable_q_sq_mul_of_hasFiniteSecondMoments {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (h2 : HasFiniteSecondMoments ρ) :
    Integrable (fun qp : ℝ × ℝ ↦ qp.1 ^ 2 * ρ qp) volume := by
  refine h2.integrable_radius_sq.mono' ?_ ?_
  · exact (continuous_fst.pow 2).aestronglyMeasurable.mul hρ.integrable.aestronglyMeasurable
  · refine ae_of_all _ fun qp ↦ ?_
    have hρ0 : 0 ≤ ρ qp := hρ.nonneg qp
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hρ0)]
    nlinarith [sq_nonneg qp.2]

/-- Under finite second moments, `p ^ 2 * ρ(q, p)` is integrable on `ℝ × ℝ`. -/
theorem integrable_p_sq_mul_of_hasFiniteSecondMoments {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (h2 : HasFiniteSecondMoments ρ) :
    Integrable (fun qp : ℝ × ℝ ↦ qp.2 ^ 2 * ρ qp) volume := by
  have h := integrable_q_sq_mul_of_hasFiniteSecondMoments
    (isClassicalDensity_swap hρ) (hasFiniteSecondMoments_swap h2)
  exact integrable_swap_iff.mp (by simpa [swapDensity] using h)

/-- Variance identity `varQ ρ = ⟨q ^ 2⟩_ρ - ⟨q⟩_ρ ^ 2`. -/
theorem varQ_eq_secondMoment_sub_sq {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (h2 : HasFiniteSecondMoments ρ) :
    varQ ρ = (∫ qp : ℝ × ℝ, qp.1 ^ 2 * ρ qp) - meanQ ρ ^ 2 := by
  have hq2 := integrable_q_sq_mul_of_hasFiniteSecondMoments hρ h2
  have hq1 := (integrable_q_mul_of_hasFiniteSecondMoments hρ h2).const_mul (2 * meanQ ρ)
  have hq0 := hρ.integrable.const_mul (meanQ ρ ^ 2)
  have hexp : (fun qp : ℝ × ℝ ↦ (qp.1 - meanQ ρ) ^ 2 * ρ qp) =
      fun qp ↦ (qp.1 ^ 2 * ρ qp - (2 * meanQ ρ) * (qp.1 * ρ qp)) + meanQ ρ ^ 2 * ρ qp := by
    ext qp; ring
  have h1 : (∫ qp : ℝ × ℝ, (qp.1 ^ 2 * ρ qp - (2 * meanQ ρ) * (qp.1 * ρ qp)) +
      meanQ ρ ^ 2 * ρ qp) =
      (∫ qp : ℝ × ℝ, qp.1 ^ 2 * ρ qp - (2 * meanQ ρ) * (qp.1 * ρ qp)) +
        ∫ qp : ℝ × ℝ, meanQ ρ ^ 2 * ρ qp :=
    integral_add (hq2.sub hq1) hq0
  have h2' : (∫ qp : ℝ × ℝ, qp.1 ^ 2 * ρ qp - (2 * meanQ ρ) * (qp.1 * ρ qp)) =
      (∫ qp : ℝ × ℝ, qp.1 ^ 2 * ρ qp) - ∫ qp : ℝ × ℝ, (2 * meanQ ρ) * (qp.1 * ρ qp) :=
    integral_sub hq2 hq1
  rw [varQ_apply, hexp, h1, h2', integral_const_mul, integral_const_mul, hρ.integral_eq_one,
    ← meanQ_apply]
  ring

/-- Variance identity `varP ρ = ⟨p ^ 2⟩_ρ - ⟨p⟩_ρ ^ 2`. -/
theorem varP_eq_secondMoment_sub_sq {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (h2 : HasFiniteSecondMoments ρ) :
    varP ρ = (∫ qp : ℝ × ℝ, qp.2 ^ 2 * ρ qp) - meanP ρ ^ 2 := by
  have h := varQ_eq_secondMoment_sub_sq
    (isClassicalDensity_swap hρ) (hasFiniteSecondMoments_swap h2)
  rw [varQ_swap, meanQ_swap] at h
  have hswap : (∫ qp : ℝ × ℝ, qp.1 ^ 2 * swapDensity ρ qp) =
      ∫ qp : ℝ × ℝ, qp.2 ^ 2 * ρ qp := by
    simpa [swapDensity] using integral_swap (fun qp : ℝ × ℝ ↦ qp.2 ^ 2 * ρ qp)
  rwa [hswap] at h

/-- AM-GM uncertainty bound `2 * (Δ_q * Δ_p) ≤ Δ_q ^ 2 + Δ_p ^ 2`. -/
theorem two_mul_sqrt_varQ_mul_sqrt_varP_le {ρ : ℝ × ℝ → ℝ} (hρ : IsClassicalDensity ρ) :
    2 * (Real.sqrt (varQ ρ) * Real.sqrt (varP ρ)) ≤ varQ ρ + varP ρ := by
  have h := two_mul_le_add_sq (Real.sqrt (varQ ρ)) (Real.sqrt (varP ρ))
  rw [Real.sq_sqrt (varQ_nonneg hρ), Real.sq_sqrt (varP_nonneg hρ)] at h
  linarith

/-- Strict uncertainty product bound from a sum bound `Δ_q ^ 2 + Δ_p ^ 2 < c`. -/
theorem sqrt_varQ_mul_sqrt_varP_lt_of_sum_lt {ρ : ℝ × ℝ → ℝ} (hρ : IsClassicalDensity ρ)
    {c : ℝ} (h : varQ ρ + varP ρ < c) :
    Real.sqrt (varQ ρ) * Real.sqrt (varP ρ) < c / 2 := by
  linarith [two_mul_sqrt_varQ_mul_sqrt_varP_le hρ]

/-- Phase-space shift `(shiftDensity ρ q₀ p₀) (q, p) = ρ (q + q₀, p + p₀)`. -/
def shiftDensity (ρ : ℝ × ℝ → ℝ) (q₀ p₀ : ℝ) (qp : ℝ × ℝ) : ℝ :=
  ρ (qp.1 + q₀, qp.2 + p₀)

/-- Definitional equation for `shiftDensity`. -/
theorem shiftDensity_def :
    shiftDensity = fun ρ q₀ p₀ qp ↦ ρ (qp.1 + q₀, qp.2 + p₀) := by rfl

/-- Pointwise evaluation of `shiftDensity`. -/
@[simp] theorem shiftDensity_apply (ρ : ℝ × ℝ → ℝ) (q₀ p₀ : ℝ) (qp : ℝ × ℝ) :
    shiftDensity ρ q₀ p₀ qp = ρ (qp.1 + q₀, qp.2 + p₀) := by rfl

/-- Centered density `centerDensity ρ (q, p) = ρ (q + ⟨q⟩_ρ, p + ⟨p⟩_ρ)` with zero means. -/
noncomputable def centerDensity (ρ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  shiftDensity ρ (meanQ ρ) (meanP ρ)

/-- Definitional equation for `centerDensity`. -/
theorem centerDensity_def :
    centerDensity = fun ρ ↦ shiftDensity ρ (meanQ ρ) (meanP ρ) := by rfl

/-- Pointwise evaluation of `centerDensity`. -/
@[simp] theorem centerDensity_apply (ρ : ℝ × ℝ → ℝ) (qp : ℝ × ℝ) :
    centerDensity ρ qp = ρ (qp.1 + meanQ ρ, qp.2 + meanP ρ) := by rfl

/-- Phase-space translation preserves `IsClassicalDensity`. -/
theorem isClassicalDensity_shiftDensity {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (q₀ p₀ : ℝ) :
    IsClassicalDensity (shiftDensity ρ q₀ p₀) where
  nonneg qp := hρ.nonneg _
  integrable := (integrable_add_prod_iff ρ q₀ p₀).mpr hρ.integrable
  integral_eq_one := by
    simpa [shiftDensity_apply] using (integral_add_prod ρ q₀ p₀).trans hρ.integral_eq_one

/-- Phase-space translation preserves `HasFiniteSecondMoments` for classical densities. -/
theorem hasFiniteSecondMoments_shiftDensity {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (h2 : HasFiniteSecondMoments ρ) (q₀ p₀ : ℝ) :
    HasFiniteSecondMoments (shiftDensity ρ q₀ p₀) where
  integrable_radius_sq := by
    have hq := (integrable_q_mul_of_hasFiniteSecondMoments hρ h2).const_mul (2 * q₀)
    have hp := (integrable_p_mul_of_hasFiniteSecondMoments hρ h2).const_mul (2 * p₀)
    have h0 := hρ.integrable.const_mul (q₀ ^ 2 + p₀ ^ 2)
    have hint : Integrable
        (fun qp : ℝ × ℝ ↦ ((qp.1 - q₀) ^ 2 + (qp.2 - p₀) ^ 2) * ρ qp) volume := by
      have hexp : (fun qp : ℝ × ℝ ↦ ((qp.1 - q₀) ^ 2 + (qp.2 - p₀) ^ 2) * ρ qp) =
          fun qp ↦ (qp.1 ^ 2 + qp.2 ^ 2) * ρ qp - (2 * q₀) * (qp.1 * ρ qp) -
            (2 * p₀) * (qp.2 * ρ qp) + (q₀ ^ 2 + p₀ ^ 2) * ρ qp := by
        ext qp; ring
      rw [hexp]
      exact (((h2.integrable_radius_sq.sub hq).sub hp).add h0)
    have hshift := (integrable_add_prod_iff
      (fun qp : ℝ × ℝ ↦ ((qp.1 - q₀) ^ 2 + (qp.2 - p₀) ^ 2) * ρ qp) q₀ p₀).mpr hint
    simpa [shiftDensity_apply, add_sub_cancel_right] using hshift

/-- Position mean under phase-space shift: `⟨q⟩_{shift ρ q₀ p₀} = ⟨q⟩_ρ - q₀`. -/
theorem meanQ_shiftDensity {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (h2 : HasFiniteSecondMoments ρ) (q₀ p₀ : ℝ) :
    meanQ (shiftDensity ρ q₀ p₀) = meanQ ρ - q₀ := by
  have h1 := integral_add_prod (fun qp : ℝ × ℝ ↦ (qp.1 - q₀) * ρ qp) q₀ p₀
  have h2_int : (fun qp : ℝ × ℝ ↦ (qp.1 - q₀) * ρ qp) =
      fun qp ↦ qp.1 * ρ qp - q₀ * ρ qp := by ext qp; ring
  rw [meanQ_apply]
  have hlhs : (∫ qp : ℝ × ℝ, qp.1 * shiftDensity ρ q₀ p₀ qp) =
      ∫ qp : ℝ × ℝ, (qp.1 - q₀) * ρ qp := by
    simpa [shiftDensity_apply, add_sub_cancel_right] using h1
  rw [hlhs, h2_int,
    integral_sub (integrable_q_mul_of_hasFiniteSecondMoments hρ h2) (hρ.integrable.const_mul q₀),
    integral_const_mul, hρ.integral_eq_one, meanQ_apply, mul_one]

/-- Momentum mean under phase-space shift: `⟨p⟩_{shift ρ q₀ p₀} = ⟨p⟩_ρ - p₀`. -/
theorem meanP_shiftDensity {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (h2 : HasFiniteSecondMoments ρ) (q₀ p₀ : ℝ) :
    meanP (shiftDensity ρ q₀ p₀) = meanP ρ - p₀ := by
  have hswap : swapDensity (shiftDensity ρ q₀ p₀) = shiftDensity (swapDensity ρ) p₀ q₀ := by
    ext qp; simp [swapDensity, shiftDensity_apply]
  rw [← meanQ_swap, hswap,
    meanQ_shiftDensity (isClassicalDensity_swap hρ) (hasFiniteSecondMoments_swap h2) p₀ q₀,
    meanQ_swap]

/-- Position variance is invariant under phase-space translation. -/
theorem varQ_shiftDensity {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (h2 : HasFiniteSecondMoments ρ) (q₀ p₀ : ℝ) :
    varQ (shiftDensity ρ q₀ p₀) = varQ ρ := by
  rw [varQ_apply, meanQ_shiftDensity hρ h2 q₀ p₀]
  have hsub : ∀ qp : ℝ × ℝ, (qp.1 - (meanQ ρ - q₀)) ^ 2 = ((qp.1 + q₀) - meanQ ρ) ^ 2 := by
    intro qp; ring
  simp_rw [hsub, shiftDensity_apply]
  simpa [varQ_apply] using integral_add_prod (fun qp : ℝ × ℝ ↦ (qp.1 - meanQ ρ) ^ 2 * ρ qp) q₀ p₀

/-- Momentum variance is invariant under phase-space translation. -/
theorem varP_shiftDensity {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (h2 : HasFiniteSecondMoments ρ) (q₀ p₀ : ℝ) :
    varP (shiftDensity ρ q₀ p₀) = varP ρ := by
  have hswap : swapDensity (shiftDensity ρ q₀ p₀) = shiftDensity (swapDensity ρ) p₀ q₀ := by
    ext qp; simp [swapDensity, shiftDensity_apply]
  rw [← varQ_swap, hswap,
    varQ_shiftDensity (isClassicalDensity_swap hρ) (hasFiniteSecondMoments_swap h2) p₀ q₀,
    varQ_swap]

/-- Centering preserves `IsClassicalDensity`. -/
theorem isClassicalDensity_centerDensity {ρ : ℝ × ℝ → ℝ} (hρ : IsClassicalDensity ρ) :
    IsClassicalDensity (centerDensity ρ) :=
  isClassicalDensity_shiftDensity hρ (meanQ ρ) (meanP ρ)

/-- Centering preserves `HasFiniteSecondMoments`. -/
theorem hasFiniteSecondMoments_centerDensity {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (h2 : HasFiniteSecondMoments ρ) :
    HasFiniteSecondMoments (centerDensity ρ) :=
  hasFiniteSecondMoments_shiftDensity hρ h2 (meanQ ρ) (meanP ρ)

/-- Centered density has zero position mean. -/
theorem meanQ_centerDensity {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (h2 : HasFiniteSecondMoments ρ) :
    meanQ (centerDensity ρ) = 0 := by
  rw [centerDensity, meanQ_shiftDensity hρ h2, sub_self]

/-- Centered density has zero momentum mean. -/
theorem meanP_centerDensity {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (h2 : HasFiniteSecondMoments ρ) :
    meanP (centerDensity ρ) = 0 := by
  rw [centerDensity, meanP_shiftDensity hρ h2, sub_self]

/-- Centering preserves position variance. -/
theorem varQ_centerDensity {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (h2 : HasFiniteSecondMoments ρ) :
    varQ (centerDensity ρ) = varQ ρ :=
  varQ_shiftDensity hρ h2 (meanQ ρ) (meanP ρ)

/-- Centering preserves momentum variance. -/
theorem varP_centerDensity {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) (h2 : HasFiniteSecondMoments ρ) :
    varP (centerDensity ρ) = varP ρ :=
  varP_shiftDensity hρ h2 (meanQ ρ) (meanP ρ)

/-! ### 3. Classical Gaussian Densities -/

/-- Centered isotropic classical Gaussian probability density `(λ / π) exp (-λ (q^2 + p^2))`. -/
noncomputable def gaussianDensity (lam : ℝ) (qp : ℝ × ℝ) : ℝ :=
  (lam / Real.pi) * Real.exp (-lam * (qp.1 ^ 2 + qp.2 ^ 2))

/-- Definitional equation for `gaussianDensity`. -/
theorem gaussianDensity_def :
    gaussianDensity = fun lam (qp : ℝ × ℝ) ↦
      (lam / Real.pi) * Real.exp (-lam * (qp.1 ^ 2 + qp.2 ^ 2)) := by rfl

/-- Pointwise evaluation of `gaussianDensity`. -/
@[simp] theorem gaussianDensity_apply (lam : ℝ) (qp : ℝ × ℝ) :
    gaussianDensity lam qp = (lam / Real.pi) * Real.exp (-lam * (qp.1 ^ 2 + qp.2 ^ 2)) := by rfl

/-- Displaced classical Gaussian density centered at `(q₀, p₀)`. -/
noncomputable def displacedGaussian (lam q₀ p₀ : ℝ) (qp : ℝ × ℝ) : ℝ :=
  gaussianDensity lam (qp.1 - q₀, qp.2 - p₀)

/-- Definitional equation for `displacedGaussian`. -/
theorem displacedGaussian_def :
    displacedGaussian = fun lam q₀ p₀ (qp : ℝ × ℝ) ↦
      gaussianDensity lam (qp.1 - q₀, qp.2 - p₀) := by rfl

/-- Pointwise evaluation of `displacedGaussian`. -/
@[simp] theorem displacedGaussian_apply (lam q₀ p₀ : ℝ) (qp : ℝ × ℝ) :
    displacedGaussian lam q₀ p₀ qp = gaussianDensity lam (qp.1 - q₀, qp.2 - p₀) := by rfl

private lemma displacedGaussian_eq_shiftDensity (lam q₀ p₀ : ℝ) :
    displacedGaussian lam q₀ p₀ = shiftDensity (gaussianDensity lam) (-q₀) (-p₀) := by
  ext qp; simp [sub_eq_add_neg]

/-- Nonnegativity of `gaussianDensity` for `0 ≤ lam`. -/
theorem gaussianDensity_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (qp : ℝ × ℝ) :
    0 ≤ gaussianDensity lam qp :=
  mul_nonneg (div_nonneg hlam Real.pi_pos.le) (Real.exp_pos _).le

/-- Complex-coordinate form `gaussianDensity lam qp = (lam / π) * exp (-2 * lam * ‖z‖^2)`. -/
theorem gaussianDensity_eq_complex (lam : ℝ) (qp : ℝ × ℝ) :
    gaussianDensity lam qp = (lam / Real.pi) * Real.exp (-2 * lam * ‖phaseZ qp‖ ^ 2) := by
  rw [gaussianDensity_apply, phaseZ_norm_sq]
  ring_nf

/-- For `0 < lam`, `gaussianDensity lam` is a normalized classical probability density. -/
theorem isClassicalDensity_gaussianDensity {lam : ℝ} (hlam : 0 < lam) :
    IsClassicalDensity (gaussianDensity lam) where
  nonneg := gaussianDensity_nonneg hlam.le
  integrable := by
    have h2lam : 0 < 2 * lam := by positivity
    have hgp : Integrable (fun _ : ℂ ↦ (1 : ℝ)) (Complex.gaussianPlanarMeasure (2 * lam)) := by
      have : Fact (0 < 2 * lam) := ⟨h2lam⟩
      exact integrable_const 1
    have hvol := (Complex.integrable_gaussianPlanarMeasure_iff h2lam.le).mp hgp
    have hcomp := (integrable_comp_phaseZ_iff (E := ℝ)).mpr hvol
    have heq : (fun qp : ℝ × ℝ ↦ gaussianDensity lam qp) =
        fun qp ↦ (1 / 2 : ℝ) * (((2 * lam / Real.pi) *
          Real.exp (-(2 * lam) * ‖phaseZ qp‖ ^ 2)) • (1 : ℝ)) := by
      ext qp
      rw [gaussianDensity_eq_complex]
      simp [smul_eq_mul]
      ring
    change Integrable (fun qp : ℝ × ℝ ↦ gaussianDensity lam qp) volume
    rw [heq]
    exact hcomp.const_mul (1 / 2)
  integral_eq_one := by
    have h2lam : 0 < 2 * lam := by positivity
    have heq : (fun qp : ℝ × ℝ ↦ gaussianDensity lam qp) =
        fun qp ↦ (1 / 2 : ℝ) * (((2 * lam / Real.pi) *
          Real.exp (-(2 * lam) * ‖phaseZ qp‖ ^ 2)) • (1 : ℝ)) := by
      ext qp
      rw [gaussianDensity_eq_complex]
      simp [smul_eq_mul]
      ring
    rw [heq, integral_const_mul, integral_comp_phaseZ
      (fun z : ℂ ↦ ((2 * lam / Real.pi) * Real.exp (-(2 * lam) * ‖z‖ ^ 2)) • (1 : ℝ)),
      smul_eq_mul, ← Complex.integral_gaussianPlanarMeasure h2lam.le (fun _ : ℂ ↦ (1 : ℝ)),
      integral_const, smul_eq_mul, measureReal_def, Complex.gaussianPlanarMeasure_univ h2lam]
    norm_num

/-- For `0 < lam`, `displacedGaussian lam q₀ p₀` is a classical probability density. -/
theorem isClassicalDensity_displacedGaussian {lam : ℝ} (hlam : 0 < lam) (q₀ p₀ : ℝ) :
    IsClassicalDensity (displacedGaussian lam q₀ p₀) := by
  rw [displacedGaussian_eq_shiftDensity]
  exact isClassicalDensity_shiftDensity (isClassicalDensity_gaussianDensity hlam) (-q₀) (-p₀)

/-- For `0 < lam`, `gaussianDensity lam` has finite second moments. -/
theorem hasFiniteSecondMoments_gaussianDensity {lam : ℝ} (hlam : 0 < lam) :
    HasFiniteSecondMoments (gaussianDensity lam) where
  integrable_radius_sq := by
    have h2lam : 0 < 2 * lam := by positivity
    have hgp := Complex.integrable_norm_pow_gaussianPlanarMeasure h2lam 2
    have hvol := (Complex.integrable_gaussianPlanarMeasure_iff h2lam.le).mp hgp
    have hcomp := (integrable_comp_phaseZ_iff (E := ℝ)).mpr hvol
    refine hcomp.congr (ae_of_all _ fun qp ↦ ?_)
    dsimp only
    rw [smul_eq_mul, gaussianDensity_eq_complex, phaseZ_norm_sq]
    ring_nf

/-- For `0 < lam`, `displacedGaussian lam q₀ p₀` has finite second moments. -/
theorem hasFiniteSecondMoments_displacedGaussian {lam : ℝ} (hlam : 0 < lam) (q₀ p₀ : ℝ) :
    HasFiniteSecondMoments (displacedGaussian lam q₀ p₀) := by
  rw [displacedGaussian_eq_shiftDensity]
  exact hasFiniteSecondMoments_shiftDensity (isClassicalDensity_gaussianDensity hlam)
    (hasFiniteSecondMoments_gaussianDensity hlam) (-q₀) (-p₀)

/-- Mean position of centered `gaussianDensity lam` is zero. -/
theorem meanQ_gaussianDensity (lam : ℝ) : meanQ (gaussianDensity lam) = 0 := by
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
  have he : ⇑e = Prod.map Neg.neg id := by ext qp <;> rfl
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod, he]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
  have hid : (∫ qp : ℝ × ℝ, (e qp).1 * gaussianDensity lam (e qp)) =
      ∫ qp : ℝ × ℝ, qp.1 * gaussianDensity lam qp :=
    hmp.integral_comp' (fun qp : ℝ × ℝ ↦ qp.1 * gaussianDensity lam qp)
  have hneg : (∫ qp : ℝ × ℝ, (e qp).1 * gaussianDensity lam (e qp)) =
      -(∫ qp : ℝ × ℝ, qp.1 * gaussianDensity lam qp) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun qp ↦ ?_)
    have hep : e qp = (-qp.1, qp.2) := rfl
    dsimp only
    rw [hep, gaussianDensity_apply, gaussianDensity_apply]
    simp only [neg_sq]
    ring
  rw [meanQ_apply]
  linarith

/-- Mean momentum of centered `gaussianDensity lam` is zero. -/
theorem meanP_gaussianDensity (lam : ℝ) : meanP (gaussianDensity lam) = 0 := by
  have hswap : swapDensity (gaussianDensity lam) = gaussianDensity lam := by
    ext qp; simp [swapDensity, gaussianDensity_apply, add_comm]
  rw [← meanQ_swap, hswap, meanQ_gaussianDensity]

/-- Mean position of `displacedGaussian lam q₀ p₀` is `q₀`. -/
theorem meanQ_displacedGaussian {lam : ℝ} (hlam : 0 < lam) (q₀ p₀ : ℝ) :
    meanQ (displacedGaussian lam q₀ p₀) = q₀ := by
  rw [displacedGaussian_eq_shiftDensity,
    meanQ_shiftDensity (isClassicalDensity_gaussianDensity hlam)
      (hasFiniteSecondMoments_gaussianDensity hlam),
    meanQ_gaussianDensity]
  ring

/-- Mean momentum of `displacedGaussian lam q₀ p₀` is `p₀`. -/
theorem meanP_displacedGaussian {lam : ℝ} (hlam : 0 < lam) (q₀ p₀ : ℝ) :
    meanP (displacedGaussian lam q₀ p₀) = p₀ := by
  rw [displacedGaussian_eq_shiftDensity,
    meanP_shiftDensity (isClassicalDensity_gaussianDensity hlam)
      (hasFiniteSecondMoments_gaussianDensity hlam),
    meanP_gaussianDensity]
  ring

/-- Second position moment of `gaussianDensity lam` equals `(2 * lam)⁻¹`. -/
theorem secondMomentQ_gaussianDensity {lam : ℝ} (hlam : 0 < lam) :
    (∫ qp : ℝ × ℝ, qp.1 ^ 2 * gaussianDensity lam qp) = (2 * lam)⁻¹ := by
  have h2lam : 0 < 2 * lam := by positivity
  have hgp_norm := Complex.integrable_norm_pow_gaussianPlanarMeasure h2lam 2
  have hgp_c : Integrable (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ))
      (Complex.gaussianPlanarMeasure (2 * lam)) :=
    Complex.ofRealCLM.integrable_comp hgp_norm
  have hmoment_c := Complex.integral_conj_pow_mul_pow_gaussianPlanarMeasure h2lam 1 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_div, ite_true] at hmoment_c
  have hconj : (fun z : ℂ ↦ (starRingEnd ℂ) z * z) = fun z ↦ ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    ext z; exact (Complex.conj_mul' z).trans (by push_cast; rfl)
  rw [hconj] at hmoment_c
  have hre := congrArg Complex.re hmoment_c
  have hcomm := Complex.reCLM.integral_comp_comm hgp_c
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hcomm
  rw [← hcomm, ← Complex.ofReal_inv, Complex.ofReal_re] at hre
  rw [Complex.integral_gaussianPlanarMeasure h2lam.le] at hre
  have hrad : (∫ qp : ℝ × ℝ, (qp.1 ^ 2 + qp.2 ^ 2) * gaussianDensity lam qp) =
      2 * (2 * lam)⁻¹ := by
    have heq : (fun qp : ℝ × ℝ ↦ (qp.1 ^ 2 + qp.2 ^ 2) * gaussianDensity lam qp) =
        fun qp ↦ ((2 * lam / Real.pi) * Real.exp (-(2 * lam) * ‖phaseZ qp‖ ^ 2)) •
          ‖phaseZ qp‖ ^ 2 := by
      ext qp
      rw [smul_eq_mul, gaussianDensity_eq_complex, phaseZ_norm_sq]
      ring_nf
    rw [heq, integral_comp_phaseZ
      (fun z : ℂ ↦ ((2 * lam / Real.pi) * Real.exp (-(2 * lam) * ‖z‖ ^ 2)) • ‖z‖ ^ 2),
      smul_eq_mul, hre]
  have hρ := isClassicalDensity_gaussianDensity hlam
  have h2 := hasFiniteSecondMoments_gaussianDensity hlam
  have hq := integrable_q_sq_mul_of_hasFiniteSecondMoments hρ h2
  have hp := integrable_p_sq_mul_of_hasFiniteSecondMoments hρ h2
  have hswap : (∫ qp : ℝ × ℝ, qp.2 ^ 2 * gaussianDensity lam qp) =
      ∫ qp : ℝ × ℝ, qp.1 ^ 2 * gaussianDensity lam qp := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun qp ↦ ?_))
      (integral_swap (fun qp : ℝ × ℝ ↦ qp.1 ^ 2 * gaussianDensity lam qp))
    simp [gaussianDensity_apply, add_comm]
  have hadd : (∫ qp : ℝ × ℝ, (qp.1 ^ 2 + qp.2 ^ 2) * gaussianDensity lam qp) =
      (∫ qp : ℝ × ℝ, qp.1 ^ 2 * gaussianDensity lam qp) +
        (∫ qp : ℝ × ℝ, qp.2 ^ 2 * gaussianDensity lam qp) := by
    simp_rw [add_mul]
    exact integral_add hq hp
  linarith

/-- Second momentum moment of `gaussianDensity lam` equals `(2 * lam)⁻¹`. -/
theorem secondMomentP_gaussianDensity {lam : ℝ} (hlam : 0 < lam) :
    (∫ qp : ℝ × ℝ, qp.2 ^ 2 * gaussianDensity lam qp) = (2 * lam)⁻¹ := by
  have hswap : (∫ qp : ℝ × ℝ, qp.2 ^ 2 * gaussianDensity lam qp) =
      ∫ qp : ℝ × ℝ, qp.1 ^ 2 * gaussianDensity lam qp := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun qp ↦ ?_))
      (integral_swap (fun qp : ℝ × ℝ ↦ qp.1 ^ 2 * gaussianDensity lam qp))
    simp [gaussianDensity_apply, add_comm]
  rw [hswap, secondMomentQ_gaussianDensity hlam]

/-- Position variance of `gaussianDensity lam` equals `(2 * lam)⁻¹`. -/
theorem varQ_gaussianDensity {lam : ℝ} (hlam : 0 < lam) :
    varQ (gaussianDensity lam) = (2 * lam)⁻¹ := by
  rw [varQ_eq_secondMoment_sub_sq (isClassicalDensity_gaussianDensity hlam)
      (hasFiniteSecondMoments_gaussianDensity hlam),
    secondMomentQ_gaussianDensity hlam, meanQ_gaussianDensity]
  ring

/-- Momentum variance of `gaussianDensity lam` equals `(2 * lam)⁻¹`. -/
theorem varP_gaussianDensity {lam : ℝ} (hlam : 0 < lam) :
    varP (gaussianDensity lam) = (2 * lam)⁻¹ := by
  rw [varP_eq_secondMoment_sub_sq (isClassicalDensity_gaussianDensity hlam)
      (hasFiniteSecondMoments_gaussianDensity hlam),
    secondMomentP_gaussianDensity hlam, meanP_gaussianDensity]
  ring

/-- Position variance of `displacedGaussian lam q₀ p₀` equals `(2 * lam)⁻¹`. -/
theorem varQ_displacedGaussian {lam : ℝ} (hlam : 0 < lam) (q₀ p₀ : ℝ) :
    varQ (displacedGaussian lam q₀ p₀) = (2 * lam)⁻¹ := by
  rw [displacedGaussian_eq_shiftDensity,
    varQ_shiftDensity (isClassicalDensity_gaussianDensity hlam)
      (hasFiniteSecondMoments_gaussianDensity hlam),
    varQ_gaussianDensity hlam]

/-- Momentum variance of `displacedGaussian lam q₀ p₀` equals `(2 * lam)⁻¹`. -/
theorem varP_displacedGaussian {lam : ℝ} (hlam : 0 < lam) (q₀ p₀ : ℝ) :
    varP (displacedGaussian lam q₀ p₀) = (2 * lam)⁻¹ := by
  rw [displacedGaussian_eq_shiftDensity,
    varP_shiftDensity (isClassicalDensity_gaussianDensity hlam)
      (hasFiniteSecondMoments_gaussianDensity hlam),
    varP_gaussianDensity hlam]

/-! ### 4. Real and Complex Phase-Space Fourier Transforms -/

/-- Real-coordinate phase-space Fourier transform on `ℝ × ℝ`. -/
noncomputable def realFourier (f : ℝ × ℝ → ℂ) (x y : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ qp : ℝ × ℝ, f qp * Complex.exp (Complex.I * ((x * qp.1 + y * qp.2 : ℝ) : ℂ))

/-- Definitional equation for `realFourier`. -/
theorem realFourier_def :
    realFourier = fun f x y ↦ (2 * Real.pi : ℂ)⁻¹ *
      ∫ qp : ℝ × ℝ, f qp * Complex.exp (Complex.I * ((x * qp.1 + y * qp.2 : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `realFourier`. -/
@[simp] theorem realFourier_apply (f : ℝ × ℝ → ℂ) (x y : ℝ) :
    realFourier f x y = (2 * Real.pi : ℂ)⁻¹ *
      ∫ qp : ℝ × ℝ, f qp * Complex.exp (Complex.I * ((x * qp.1 + y * qp.2 : ℝ) : ℂ)) := by rfl

/-- Complex-coordinate symplectic Fourier transform on `ℝ × ℝ`. -/
noncomputable def cplxFourier (f : ℝ × ℝ → ℂ) (ξ : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ *
    ∫ qp : ℝ × ℝ, f qp * Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp))

/-- Definitional equation for `cplxFourier`. -/
theorem cplxFourier_def :
    cplxFourier = fun f ξ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ qp : ℝ × ℝ, f qp * Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp)) := by rfl

/-- Pointwise evaluation of `cplxFourier`. -/
@[simp] theorem cplxFourier_apply (f : ℝ × ℝ → ℂ) (ξ : ℂ) :
    cplxFourier f ξ = (Real.pi : ℂ)⁻¹ *
      ∫ qp : ℝ × ℝ, f qp * Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp)) := by rfl

private lemma imaginary_symplectic_re_eq_zero (ξ z : ℂ) :
    (star ξ * z - ξ * star z).re = 0 := by
  simp

private lemma norm_exp_symplectic (ξ z : ℂ) :
    ‖Complex.exp (star ξ * z - ξ * star z)‖ = 1 := by
  rw [Complex.norm_exp, imaginary_symplectic_re_eq_zero, Real.exp_zero]

/-- Reality symmetry `star (realFourier ρ (-x) (-y)) = realFourier ρ x y` for real `ρ`. -/
theorem realFourier_reality (ρ : ℝ × ℝ → ℝ) (x y : ℝ) :
    star (realFourier (fun qp ↦ (ρ qp : ℂ)) (-x) (-y)) =
      realFourier (fun qp ↦ (ρ qp : ℂ)) x y := by
  rw [realFourier_apply, realFourier_apply, Complex.star_def, map_mul, map_inv₀, map_mul,
    map_ofNat, Complex.conj_ofReal, ← integral_conj]
  refine congrArg ((2 * Real.pi : ℂ)⁻¹ * ·) (integral_congr_ae (ae_of_all _ fun qp ↦ ?_))
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  congr 2
  push_cast
  ring

/-- Reality symmetry `star (cplxFourier ρ (-ξ)) = cplxFourier ρ ξ` for real `ρ`. -/
theorem cplxFourier_reality (ρ : ℝ × ℝ → ℝ) (ξ : ℂ) :
    star (cplxFourier (fun qp ↦ (ρ qp : ℂ)) (-ξ)) = cplxFourier (fun qp ↦ (ρ qp : ℂ)) ξ := by
  rw [cplxFourier_apply, cplxFourier_apply, Complex.star_def, map_mul, map_inv₀,
    Complex.conj_ofReal, ← integral_conj]
  refine congrArg ((Real.pi : ℂ)⁻¹ * ·) (integral_congr_ae (ae_of_all _ fun qp ↦ ?_))
  have hconj : starRingEnd ℂ (starRingEnd ℂ (-ξ) * phaseZ qp -
      (-ξ) * starRingEnd ℂ (phaseZ qp)) =
      starRingEnd ℂ ξ * phaseZ qp - ξ * starRingEnd ℂ (phaseZ qp) := by
    simp only [map_sub, map_mul, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  dsimp only
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, hconj]

/-- Symplectic phase identity connecting `cplxFourier` and `realFourier`. -/
theorem phaseZ_symplectic_form_eq (x y : ℝ) (qp : ℝ × ℝ) :
    star (((y : ℂ) - Complex.I * (x : ℂ)) / Real.sqrt 2) * phaseZ qp -
      (((y : ℂ) - Complex.I * (x : ℂ)) / Real.sqrt 2) * star (phaseZ qp) =
      Complex.I * ((x * qp.1 + y * qp.2 : ℝ) : ℂ) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  apply Complex.ext
  · simp [phaseZ_apply, Complex.div_ofReal_re, Complex.div_ofReal_im]
    ring
  · simp only [phaseZ_apply, Complex.star_def, map_div₀, map_sub, map_mul, Complex.conj_ofReal,
      Complex.conj_I, map_add, Complex.div_ofReal_im, Complex.sub_im, Complex.mul_im,
      Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofReal_re, Complex.sub_re,
      Complex.mul_re, Complex.add_re]
    field_simp
    rw [hs2]
    ring

/-- Exact relation `cplxFourier f ((y - i x) / √2) = 2 * realFourier f x y`. -/
theorem cplxFourier_eq_two_mul_realFourier (f : ℝ × ℝ → ℂ) (x y : ℝ) :
    cplxFourier f (((y : ℂ) - Complex.I * (x : ℂ)) / Real.sqrt 2) = 2 * realFourier f x y := by
  rw [cplxFourier_apply, realFourier_apply]
  simp_rw [phaseZ_symplectic_form_eq]
  have hpi : (Real.pi : ℂ)⁻¹ = 2 * (2 * Real.pi : ℂ)⁻¹ := by
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi0]
  rw [hpi, mul_assoc]

private lemma phaseZ_sub_eq (qp qp₀ : ℝ × ℝ) :
    phaseZ (qp.1 - qp₀.1, qp.2 - qp₀.2) = phaseZ qp - phaseZ qp₀ := by
  simp only [phaseZ_apply, Complex.ofReal_sub]
  ring

/-- Complex Fourier transform of a translated density picks up a symplectic phase factor. -/
theorem cplxFourier_shiftDensity (ρ : ℝ × ℝ → ℝ) (q₀ p₀ : ℝ) (ξ : ℂ) :
    cplxFourier (fun qp ↦ (shiftDensity ρ q₀ p₀ qp : ℂ)) ξ =
      cplxFourier (fun qp ↦ (ρ qp : ℂ)) ξ *
        Complex.exp (-(star ξ * phaseZ (q₀, p₀) - ξ * star (phaseZ (q₀, p₀)))) := by
  let w : ℂ := star ξ * phaseZ (q₀, p₀) - ξ * star (phaseZ (q₀, p₀))
  have hint :
      (∫ qp : ℝ × ℝ, (shiftDensity ρ q₀ p₀ qp : ℂ) *
        Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp))) =
      (∫ qp : ℝ × ℝ, (ρ qp : ℂ) *
        Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp))) * Complex.exp (-w) := by
    rw [← integral_mul_const]
    have htr := integral_add_prod
      (fun qp : ℝ × ℝ ↦ (ρ qp : ℂ) *
        Complex.exp (star ξ * phaseZ (qp.1 - q₀, qp.2 - p₀) -
          ξ * star (phaseZ (qp.1 - q₀, qp.2 - p₀)))) q₀ p₀
    have h1 : (fun qp : ℝ × ℝ ↦ (shiftDensity ρ q₀ p₀ qp : ℂ) *
        Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp))) =
        fun qp ↦ (ρ (qp.1 + q₀, qp.2 + p₀) : ℂ) *
          Complex.exp (star ξ * phaseZ ((qp.1 + q₀) - q₀, (qp.2 + p₀) - p₀) -
            ξ * star (phaseZ ((qp.1 + q₀) - q₀, (qp.2 + p₀) - p₀))) := by
      ext qp; simp [shiftDensity_apply, add_sub_cancel_right]
    rw [h1, htr]
    refine integral_congr_ae (ae_of_all _ fun qp ↦ ?_)
    have hexp : star ξ * phaseZ (qp.1 - q₀, qp.2 - p₀) -
        ξ * star (phaseZ (qp.1 - q₀, qp.2 - p₀)) =
        (star ξ * phaseZ qp - ξ * star (phaseZ qp)) + (-w) := by
      rw [phaseZ_sub_eq qp (q₀, p₀), star_sub]
      simp only [w]
      ring
    dsimp only
    rw [hexp, Complex.exp_add, mul_assoc]
  rw [cplxFourier_apply, cplxFourier_apply, hint]
  ring

/-- Uniform upper bound `‖cplxFourier ρ ξ‖ ≤ π⁻¹` for a classical density `ρ`. -/
theorem norm_cplxFourier_le {ρ : ℝ × ℝ → ℝ} (hρ : IsClassicalDensity ρ) (ξ : ℂ) :
    ‖cplxFourier (fun qp ↦ (ρ qp : ℂ)) ξ‖ ≤ Real.pi⁻¹ := by
  rw [cplxFourier_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hint_norm : ‖∫ qp : ℝ × ℝ, (ρ qp : ℂ) *
      Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp))‖ ≤ 1 := by
    calc
      ‖∫ qp : ℝ × ℝ, (ρ qp : ℂ) *
          Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp))‖
          ≤ ∫ qp : ℝ × ℝ, ‖(ρ qp : ℂ) *
            Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp))‖ :=
        norm_integral_le_integral_norm _
      _ = ∫ qp : ℝ × ℝ, ρ qp := by
        refine integral_congr_ae (ae_of_all _ fun qp ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ.nonneg qp),
          norm_exp_symplectic, mul_one]
      _ = 1 := hρ.integral_eq_one
  calc
    Real.pi⁻¹ * ‖∫ qp : ℝ × ℝ, (ρ qp : ℂ) *
        Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp))‖
        ≤ Real.pi⁻¹ * 1 := mul_le_mul_of_nonneg_left hint_norm (inv_nonneg.mpr Real.pi_pos.le)
    _ = Real.pi⁻¹ := mul_one _

/-- Normalization at the origin: `cplxFourier ρ 0 = π⁻¹` for a classical density `ρ`. -/
theorem cplxFourier_zero {ρ : ℝ × ℝ → ℝ} (hρ : IsClassicalDensity ρ) :
    cplxFourier (fun qp ↦ (ρ qp : ℂ)) 0 = (Real.pi : ℂ)⁻¹ := by
  rw [cplxFourier_apply]
  have h1 : (∫ qp : ℝ × ℝ, (ρ qp : ℂ) *
      Complex.exp (star (0 : ℂ) * phaseZ qp - (0 : ℂ) * star (phaseZ qp))) = 1 := by
    simp only [star_zero, zero_mul, sub_zero, Complex.exp_zero, mul_one]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hρ.integrable
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [hcomm, hρ.integral_eq_one, Complex.ofReal_one]
  rw [h1, mul_one]

/-- Continuity of `cplxFourier (fun qp ↦ (ρ qp : ℂ))` for integrable `ρ`. -/
theorem continuous_cplxFourier {ρ : ℝ × ℝ → ℝ} (hρ : Integrable ρ volume) :
    Continuous (cplxFourier (fun qp ↦ (ρ qp : ℂ))) := by
  rw [continuous_iff_continuousAt]
  intro ξ₀
  have hcont : ContinuousAt
      (fun ξ : ℂ ↦ ∫ qp : ℝ × ℝ, (ρ qp : ℂ) *
        Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp))) ξ₀ := by
    refine continuousAt_of_dominated ?_ ?_ hρ.norm ?_
    · refine Eventually.of_forall fun ξ ↦ ?_
      have hρc : AEStronglyMeasurable (fun qp : ℝ × ℝ ↦ (ρ qp : ℂ)) volume :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable hρ.aestronglyMeasurable
      have hexp : Continuous (fun qp : ℝ × ℝ ↦
          Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp))) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul continuous_phaseZ).sub
            (continuous_const.mul continuous_phaseZ.star))
      exact hρc.mul hexp.aestronglyMeasurable
    · refine Eventually.of_forall fun ξ ↦ ae_of_all _ fun qp ↦ ?_
      rw [norm_mul, Complex.norm_real, norm_exp_symplectic, mul_one]
    · refine ae_of_all _ fun qp ↦ ?_
      refine (continuous_const.mul (Complex.continuous_exp.comp ?_)).continuousAt
      exact (continuous_star.mul continuous_const).sub (continuous_id.mul continuous_const)
  have hfn : cplxFourier (fun qp ↦ (ρ qp : ℂ)) = fun ξ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ qp : ℝ × ℝ, (ρ qp : ℂ) * Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp)) := by
    ext ξ; rfl
  rw [hfn]
  exact continuousAt_const.mul hcont

/-- Uniform upper bound `‖realFourier ρ x y‖ ≤ (2 * π)⁻¹` for a classical density `ρ`. -/
theorem norm_realFourier_le {ρ : ℝ × ℝ → ℝ} (hρ : IsClassicalDensity ρ) (x y : ℝ) :
    ‖realFourier (fun qp ↦ (ρ qp : ℂ)) x y‖ ≤ (2 * Real.pi)⁻¹ := by
  have h := norm_cplxFourier_le hρ (((y : ℂ) - Complex.I * (x : ℂ)) / Real.sqrt 2)
  rw [cplxFourier_eq_two_mul_realFourier, norm_mul, Complex.norm_ofNat] at h
  have hpi : Real.pi⁻¹ = 2 * (2 * Real.pi)⁻¹ := by
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi0]
  linarith

/-- Continuity of `(x, y) ↦ realFourier (fun qp ↦ (ρ qp : ℂ)) x y` for integrable `ρ`. -/
theorem continuous_realFourier {ρ : ℝ × ℝ → ℝ} (hρ : Integrable ρ volume) :
    Continuous (fun p : ℝ × ℝ ↦ realFourier (fun qp ↦ (ρ qp : ℂ)) p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ realFourier (fun qp ↦ (ρ qp : ℂ)) p.1 p.2) =
      fun p ↦ (2 : ℂ)⁻¹ * cplxFourier (fun qp ↦ (ρ qp : ℂ))
        (((p.2 : ℂ) - Complex.I * (p.1 : ℂ)) / Real.sqrt 2) := by
    ext p
    rw [cplxFourier_eq_two_mul_realFourier]
    ring
  rw [heq]
  refine continuous_const.mul ((continuous_cplxFourier hρ).comp ?_)
  fun_prop

/-- Explicit real Fourier transform of `gaussianDensity lam`. -/
theorem realFourier_gaussianDensity {lam : ℝ} (hlam : 0 < lam) (x y : ℝ) :
    realFourier (fun qp ↦ (gaussianDensity lam qp : ℂ)) x y =
      (2 * Real.pi : ℂ)⁻¹ * Complex.exp (-(((x ^ 2 + y ^ 2) / (4 * lam) : ℝ) : ℂ)) := by
  let f : ℝ → ℝ → ℂ := fun t u ↦
    Complex.exp (-(lam : ℂ) * (u : ℂ) ^ 2 + (Complex.I * (t : ℂ)) * (u : ℂ) + 0)
  have hfac : (fun qp : ℝ × ℝ ↦ (gaussianDensity lam qp : ℂ) *
      Complex.exp (Complex.I * ((x * qp.1 + y * qp.2 : ℝ) : ℂ))) =
      fun qp ↦ ((lam / Real.pi : ℝ) : ℂ) * (f x qp.1 * f y qp.2) := by
    ext qp
    simp only [f, gaussianDensity_apply, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_pow, add_zero]
    rw [mul_assoc ((lam / Real.pi : ℝ) : ℂ), ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    ring
  have h1d : ∀ t : ℝ, (∫ u : ℝ, f t u) =
      ((Real.pi : ℂ) / (lam : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(((t ^ 2 / (4 * lam) : ℝ) : ℂ))) := by
    intro t
    have hre : (-(lam : ℂ)).re < 0 := by simpa using hlam
    have hq := integral_cexp_quadratic hre (Complex.I * (t : ℂ)) 0
    convert hq using 2
    · simp
    · congr 1
      have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
      simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [mul_pow, Complex.I_sq]
      field_simp [hlam0]
      ring
  have hprod : (∫ qp : ℝ × ℝ, f x qp.1 * f y qp.2) =
      (∫ u : ℝ, f x u) * (∫ v : ℝ, f y v) := by
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.integral_prod_mul (f x) (f y)
  have hcpow : ((Real.pi : ℂ) / (lam : ℂ)) ^ (1 / 2 : ℂ) *
      ((Real.pi : ℂ) / (lam : ℂ)) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) / (lam : ℂ) := by
    have hne : (Real.pi : ℂ) / (lam : ℂ) ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        (Complex.ofReal_ne_zero.mpr hlam.ne')
    rw [← Complex.cpow_add _ _ hne]
    norm_num
  rw [realFourier_apply, hfac, integral_const_mul, hprod, h1d x, h1d y]
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc
    (2 * Real.pi : ℂ)⁻¹ * (((lam / Real.pi : ℝ) : ℂ) *
        ((((Real.pi : ℂ) / (lam : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-(((x ^ 2 / (4 * lam) : ℝ) : ℂ)))) *
         (((Real.pi : ℂ) / (lam : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-(((y ^ 2 / (4 * lam) : ℝ) : ℂ))))))
        = (2 * Real.pi : ℂ)⁻¹ * (((lam / Real.pi : ℝ) : ℂ) *
          ((((Real.pi : ℂ) / (lam : ℂ)) ^ (1 / 2 : ℂ) *
            ((Real.pi : ℂ) / (lam : ℂ)) ^ (1 / 2 : ℂ)) *
           (Complex.exp (-(((x ^ 2 / (4 * lam) : ℝ) : ℂ))) *
            Complex.exp (-(((y ^ 2 / (4 * lam) : ℝ) : ℂ)))))) := by ring
    _ = (2 * Real.pi : ℂ)⁻¹ * (((lam / Real.pi : ℝ) : ℂ) * ((Real.pi : ℂ) / (lam : ℂ) *
          Complex.exp (-(((x ^ 2 + y ^ 2) / (4 * lam) : ℝ) : ℂ)))) := by
      rw [hcpow, ← Complex.exp_add]
      congr 3
      push_cast
      ring_nf
    _ = (2 * Real.pi : ℂ)⁻¹ * Complex.exp (-(((x ^ 2 + y ^ 2) / (4 * lam) : ℝ) : ℂ)) := by
      simp only [Complex.ofReal_div]
      field_simp [hlam0, hpi0]

/-- Explicit complex Fourier transform of `gaussianDensity lam`. -/
theorem cplxFourier_gaussianDensity {lam : ℝ} (hlam : 0 < lam) (ξ : ℂ) :
    cplxFourier (fun qp ↦ (gaussianDensity lam qp : ℂ)) ξ =
      (Real.pi : ℂ)⁻¹ * Complex.exp (-((‖ξ‖ ^ 2 / (2 * lam) : ℝ) : ℂ)) := by
  let x : ℝ := -Real.sqrt 2 * ξ.im
  let y : ℝ := Real.sqrt 2 * ξ.re
  have hξ : (((y : ℂ) - Complex.I * (x : ℂ)) / Real.sqrt 2) = ξ := by
    apply Complex.ext
    · simp [x, y, Complex.div_ofReal_re, mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos)]
    · simp [x, y, Complex.div_ofReal_im, mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos)]
  have hnorm : x ^ 2 + y ^ 2 = 2 * ‖ξ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    simp only [x, y]
    nlinarith [hsq]
  conv_lhs => rw [← hξ]
  rw [cplxFourier_eq_two_mul_realFourier, realFourier_gaussianDensity hlam x y, hnorm]
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hexp : (2 * ‖ξ‖ ^ 2) / (4 * lam) = ‖ξ‖ ^ 2 / (2 * lam) := by
    field_simp [hlam0]
    ring
  rw [hexp]
  field_simp [hpi0]

end Papers.arxiv_2411_14043
