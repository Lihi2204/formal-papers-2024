module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Tristan Larson,
   "Asymptotics of bivariate algebraico-logarithmic generating functions", arXiv:2405.08133,
   https://arxiv.org/abs/2405.08133. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08133.Defs

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Univariate Fourier–Laplace Saddle Integral (`lem:vInt`)

Uniform Gaussian saddle-point asymptotics for univariate Fourier–Laplace integrals and their
specialization to the `v`-integral along the circular arc `v = q e^{iθ}` (`\label{lem:vInt}` of
`arXiv:2405.08133`), proved under standard Lean axioms.

## Main declarations

- `uniform_fourierLaplace_saddle_integral`: uniform `O(1 / r)` saddle-point estimate for
  `∫ θ in (-δ)..δ, A θ * exp (-s i θ + r ψ θ)` when `|r - λ s| ≤ B`.
- `uniform_vSaddle_of_curve`: specialization to `ψ(θ) = -log (g (q e^{iθ}))` for any complex
  analytic `g` matching the critical-point jet `(1, -χ₁ / p, -2 χ₂ / p)` at `q`.
- `lem_vInt`: uniform asymptotic evaluation of the `v`-integral from `\label{lem:vInt}` (see
  `MainTheorem.lean` for the `SmoothMinimalCritical.lem_vInt` specialization).

## Source correspondence

- `\label{lem:vInt}` (`FPSAC-Logarithmic-arXiv.tex`, lines 307–311): `lem_vInt` (and
  `SmoothMinimalCritical.lem_vInt` in `MainTheorem.lean`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_08133

open Complex Filter MeasureTheory Metric Set Topology
open scoped Nat Real

/-! ### Auxiliary exponential, Gaussian, and analytic Taylor remainder bounds -/

private lemma norm_cexp_sub_one_le (w : ℂ) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp (max w.re 0) := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * w)) (w * Complex.exp ((u : ℂ) * w)) u :=
    fun u _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * w) w u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const w
      simpa [mul_comm] using h1.cexp
  have hint : IntervalIntegrable (fun u : ℝ ↦ w * Complex.exp ((u : ℂ) * w)) volume 0 1 :=
    (continuous_const.mul
      ((Complex.continuous_ofReal.mul continuous_const).cexp)).intervalIntegrable 0 1
  have hftc : (∫ u in (0 : ℝ)..1, w * Complex.exp ((u : ℂ) * w)) = Complex.exp w - 1 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [← hftc]
  have hbd : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
      ‖w * Complex.exp ((u : ℂ) * w)‖ ≤ ‖w‖ * Real.exp (max w.re 0) := by
    intro u hu
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hre : u * w.re ≤ max w.re 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hu.1.le).trans
        (mul_le_of_le_one_left (le_max_right _ _) hu.2)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg w)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

private lemma integrable_abs_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ k * Real.exp (-b * t ^ 2)) := by
  have hs : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := (integrable_rpow_mul_exp_neg_mul_sq hb hs).norm
  refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [Real.rpow_natCast, abs_of_pos (Real.exp_pos _)]

private lemma integral_cexp_neg_mul_sq {a : ℝ} (_ha : 0 < a) :
    (∫ t : ℝ, Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2)) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
  have h : (fun t : ℝ ↦ Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2)) =
      fun t : ℝ ↦ ((Real.exp (-a * t ^ 2) : ℝ) : ℂ) := by
    ext t
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [h]
  change (∫ t : ℝ, RCLike.ofReal (Real.exp (-a * t ^ 2)) : ℂ) = _
  rw [integral_ofReal, integral_gaussian]
  rfl

private lemma integrable_cexp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2)) := by
  have h : (fun t : ℝ ↦ Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2)) =
      fun t : ℝ ↦ ((Real.exp (-a * t ^ 2) : ℝ) : ℂ) := by
    ext t
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [h]
  exact (integrable_exp_neg_mul_sq ha).ofReal

private lemma analyticAt_cubic_remainder {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ z ∈ Metric.closedBall (0 : ℂ) δ,
      ‖f z - (f 0 + deriv f 0 * z + (deriv (deriv f) 0 / 2) * z ^ 2)‖ ≤ C * ‖z‖ ^ 3 := by
  let f₁ : ℂ → ℂ := dslope f 0
  let f₂ : ℂ → ℂ := dslope f₁ 0
  let f₃ : ℂ → ℂ := dslope f₂ 0
  have hf₁ : AnalyticAt ℂ f₁ 0 := hf.dslope 0
  have hf₂ : AnalyticAt ℂ f₂ 0 := hf₁.dslope 0
  have hf₃ : AnalyticAt ℂ f₃ 0 := hf₂.dslope 0
  have hf₁0 : f₁ 0 = deriv f 0 := dslope_same f 0
  have hmul : ∀ z : ℂ, f z = f 0 + z * f₁ z := fun z ↦ by
    have h := sub_smul_dslope f 0 z
    rw [sub_zero, smul_eq_mul] at h
    exact eq_add_of_sub_eq' h.symm
  have hf₂0 : f₂ 0 = deriv (deriv f) 0 / 2 := by
    have hderiv1 : ∀ᶠ z in 𝓝 (0 : ℂ), deriv f z = f₁ z + z * deriv f₁ z := by
      filter_upwards [hf₁.eventually_analyticAt] with z hz
      have h1 : HasDerivAt (fun w ↦ f 0 + w * f₁ w) (0 + (1 * f₁ z + z * deriv f₁ z)) z :=
        (hasDerivAt_const z (f 0)).add ((hasDerivAt_id z).mul hz.differentiableAt.hasDerivAt)
      have h2 : HasDerivAt f (f₁ z + z * deriv f₁ z) z := by
        have hfun : (fun w ↦ f 0 + w * f₁ w) = f := funext fun w ↦ (hmul w).symm
        rw [hfun, zero_add, one_mul] at h1
        exact h1
      exact h2.deriv
    have hderiv2 : deriv (deriv f) 0 = 2 * deriv f₁ 0 := by
      have h1 : HasDerivAt (fun w ↦ f₁ w + w * deriv f₁ w)
          (deriv f₁ 0 + (1 * deriv f₁ 0 + 0 * deriv (deriv f₁) 0)) 0 :=
        hf₁.differentiableAt.hasDerivAt.add
          ((hasDerivAt_id 0).mul hf₁.deriv.differentiableAt.hasDerivAt)
      have h2 : HasDerivAt (deriv f) (2 * deriv f₁ 0) 0 := by
        refine (h1.congr_of_eventuallyEq hderiv1).congr_deriv ?_
        ring
      exact h2.deriv
    rw [show f₂ 0 = deriv f₁ 0 from dslope_same f₁ 0, hderiv2]
    ring
  have hcont₃ : ContinuousAt f₃ 0 := hf₃.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont₃ 1 zero_lt_one
  refine ⟨δ / 2, half_pos hδ, ‖f₃ 0‖ + 1, by positivity, fun z hz ↦ ?_⟩
  have h1 : f z = f 0 + z * f₁ z := hmul z
  have h2 : f₁ z = f₁ 0 + z * f₂ z := by
    have h := sub_smul_dslope f₁ 0 z
    rw [sub_zero, smul_eq_mul] at h
    exact eq_add_of_sub_eq' h.symm
  have h3 : f₂ z = f₂ 0 + z * f₃ z := by
    have h := sub_smul_dslope f₂ 0 z
    rw [sub_zero, smul_eq_mul] at h
    exact eq_add_of_sub_eq' h.symm
  have hdiff : f z - (f 0 + deriv f 0 * z + (deriv (deriv f) 0 / 2) * z ^ 2) = z ^ 3 * f₃ z := by
    rw [h1, h2, h3, hf₁0, hf₂0]
    ring
  have hdist : dist z 0 < δ := by
    rw [Metric.mem_closedBall] at hz
    linarith
  have hbd3 : ‖f₃ z‖ ≤ ‖f₃ 0‖ + 1 := by
    have hlt := hball hdist
    rw [dist_eq_norm] at hlt
    linarith [norm_sub_norm_le (f₃ z) (f₃ 0)]
  rw [hdiff, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hbd3 (by positivity)

/-! ### General uniform Fourier–Laplace saddle-point theorem -/

/-- **Uniform Fourier–Laplace saddle-point asymptotic.**
If `ψ(θ) = (i / λ) θ - a θ² + O(|θ|³)` with `a > 0`, `C₃ δ ≤ a / 2`, and `A` is continuous on
`[-δ, δ]` and Lipschitz at `0`, then uniformly over all `r ≥ 1` and `s` satisfying
`|r - λ s| ≤ B`, the integral `∫_{-δ}^{δ} A(θ) exp(-i s θ + r ψ(θ)) dθ` equals
`A(0) √(π / (a r))` up to `O(1 / r)`. -/
theorem uniform_fourierLaplace_saddle_integral
    {ψ A : ℝ → ℂ} {lam a δ B C₃ M_A L_A : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hδ : 0 < δ)
    (hB : 0 ≤ B) (hC₃ : 0 ≤ C₃) (hMA : 0 ≤ M_A) (hLA : 0 ≤ L_A)
    (hψ_cont : ContinuousOn ψ (Set.Icc (-δ) δ))
    (hψ_approx : ∀ θ ∈ Set.Icc (-δ) δ,
      ‖ψ θ - ((Complex.I / (lam : ℂ)) * (θ : ℂ) - (a : ℂ) * (θ : ℂ) ^ 2)‖ ≤ C₃ * |θ| ^ 3)
    (hδ_small : C₃ * δ ≤ a / 2)
    (hA_cont : ContinuousOn A (Set.Icc (-δ) δ))
    (hA_bdd : ∀ θ ∈ Set.Icc (-δ) δ, ‖A θ‖ ≤ M_A)
    (hA_lip : ∀ θ ∈ Set.Icc (-δ) δ, ‖A θ - A 0‖ ≤ L_A * |θ|) :
    ∃ C_err > 0, ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ (r s : ℕ), r₀ ≤ r → |(r : ℝ) - lam * (s : ℝ)| ≤ B →
      ‖(∫ θ in (-δ)..δ, A θ * Complex.exp (-(s : ℂ) * Complex.I * θ + (r : ℂ) * ψ θ)) -
        A 0 * ((Real.sqrt (Real.pi / (a * (r : ℝ))) : ℝ) : ℂ)‖ ≤ C_err / (r : ℝ) := by
  let a2 : ℝ := a / 2
  have ha2 : 0 < a2 := half_pos ha
  let g : ℝ → ℝ := fun t ↦
    ((M_A * (B / lam) + L_A) * |t| + M_A * C₃ * |t| ^ 3) * Real.exp (-a2 * t ^ 2)
  have hg_int : Integrable g := by
    have h10 : Integrable (fun t : ℝ ↦ |t| * Real.exp (-a2 * t ^ 2)) := by
      simpa [pow_one] using integrable_abs_pow_mul_exp_neg_mul_sq ha2 1
    have h1 : Integrable (fun t : ℝ ↦ (M_A * (B / lam) + L_A) * (|t| * Real.exp (-a2 * t ^ 2))) :=
      h10.const_mul _
    have h3 : Integrable (fun t : ℝ ↦ (M_A * C₃) * (|t| ^ 3 * Real.exp (-a2 * t ^ 2))) :=
      (integrable_abs_pow_mul_exp_neg_mul_sq ha2 3).const_mul _
    exact (h1.add h3).congr (Filter.Eventually.of_forall fun t ↦ by
      change (M_A * (B / lam) + L_A) * (|t| * Real.exp (-a2 * t ^ 2)) +
          M_A * C₃ * (|t| ^ 3 * Real.exp (-a2 * t ^ 2)) = g t
      dsimp only [g]; ring)
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t ↦ by dsimp only [g]; positivity
  let htail_fn : ℝ → ℝ := fun t ↦ |t| * Real.exp (-a * t ^ 2)
  have htail_int : Integrable htail_fn := by
    simpa [htail_fn, pow_one] using integrable_abs_pow_mul_exp_neg_mul_sq ha 1
  have htail_nn : ∀ t : ℝ, 0 ≤ htail_fn t := fun t ↦ by dsimp only [htail_fn]; positivity
  let I₁ : ℝ := ∫ t : ℝ, g t
  let I₂ : ℝ := ∫ t : ℝ, htail_fn t
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg hg_nn
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg htail_nn
  let C_err : ℝ := I₁ + (M_A / δ) * I₂ + 1
  refine ⟨C_err, by positivity, 1, le_rfl, fun r s hr hrs ↦ ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let sr : ℝ := Real.sqrt (r : ℝ)
  have hsr_pos : 0 < sr := Real.sqrt_pos.mpr hr_pos
  have hsr_sq : sr ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
  let F : ℝ → ℂ := fun θ ↦ A θ * Complex.exp (-(s : ℂ) * Complex.I * θ + (r : ℂ) * ψ θ)
  let G : ℝ → ℂ := fun t ↦ Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2)
  let S : Set ℝ := Set.Ioc (-δ * sr) (δ * sr)
  have hchvar : (∫ θ in (-δ)..δ, F θ) = ((sr : ℂ)⁻¹) * ∫ t in S, F (t / sr) := by
    have hcomp := intervalIntegral.inv_smul_integral_comp_div (f := F) (a := -δ * sr) (b := δ * sr)
      sr
    rw [mul_div_cancel_right₀ _ hsr_pos.ne', mul_div_cancel_right₀ _ hsr_pos.ne',
      Complex.real_smul, Complex.ofReal_inv] at hcomp
    rw [← hcomp, intervalIntegral.integral_of_le (by nlinarith)]
  have hgauss_split : A 0 * ((Real.sqrt (Real.pi / (a * (r : ℝ))) : ℝ) : ℂ) =
      ((sr : ℂ)⁻¹) * (A 0 * (∫ t in S, G t) + A 0 * (∫ t in Sᶜ, G t)) := by
    have hsqrt : Real.sqrt (Real.pi / (a * (r : ℝ))) = sr⁻¹ * Real.sqrt (Real.pi / a) := by
      rw [show Real.pi / (a * (r : ℝ)) = (r : ℝ)⁻¹ * (Real.pi / a) by field_simp,
        Real.sqrt_mul (by positivity), Real.sqrt_inv]
    have hadd := MeasureTheory.integral_add_compl (s := S) measurableSet_Ioc
      (integrable_cexp_neg_mul_sq ha)
    rw [integral_cexp_neg_mul_sq ha] at hadd
    rw [hsqrt, Complex.ofReal_mul, Complex.ofReal_inv, ← hadd]
    ring
  have hF_int : IntegrableOn (fun t : ℝ ↦ F (t / sr)) S := by
    have hcontF : ContinuousOn F (Set.Icc (-δ) δ) :=
      hA_cont.mul (((continuous_const.mul Complex.continuous_ofReal).continuousOn).add
        (continuousOn_const.mul hψ_cont)).cexp
    have hmaps : Set.MapsTo (fun t : ℝ ↦ t / sr) (Set.Icc (-δ * sr) (δ * sr)) (Set.Icc (-δ) δ) := by
      intro t ht
      constructor
      · rw [le_div_iff₀ hsr_pos]; exact ht.1
      · rw [div_le_iff₀ hsr_pos]; exact ht.2
    exact ((hcontF.comp (continuous_id.div_const sr).continuousOn hmaps).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hG_int : IntegrableOn (fun t : ℝ ↦ A 0 * G t) S :=
    ((integrable_cexp_neg_mul_sq ha).const_mul (A 0)).integrableOn
  have hdiff_eq : (∫ θ in (-δ)..δ, F θ) - A 0 * ((Real.sqrt (Real.pi / (a * (r : ℝ))) : ℝ) : ℂ) =
      ((sr : ℂ)⁻¹) * ((∫ t in S, (F (t / sr) - A 0 * G t)) - A 0 * (∫ t in Sᶜ, G t)) := by
    rw [hchvar, hgauss_split, integral_sub hF_int hG_int, integral_const_mul]
    ring
  have hmain_bd : ‖∫ t in S, (F (t / sr) - A 0 * G t)‖ ≤ sr⁻¹ * I₁ := by
    have hpt : ∀ t ∈ S, ‖F (t / sr) - A 0 * G t‖ ≤ sr⁻¹ * g t := by
      intro t ht
      have ht_abs : |t| ≤ δ * sr := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      let θ : ℝ := t / sr
      have hθ_abs : |θ| = |t| / sr := by
        dsimp only [θ]; rw [abs_div, abs_of_pos hsr_pos]
      have hθ_mem : θ ∈ Set.Icc (-δ) δ := abs_le.mp <| by
        rw [hθ_abs, div_le_iff₀ hsr_pos]; exact ht_abs
      let c : ℝ := (r : ℝ) / lam - (s : ℝ)
      have hc_bd : |c| ≤ B / lam := by
        have hce : c = ((r : ℝ) - lam * (s : ℝ)) / lam := by
          dsimp only [c]; field_simp [hlam.ne']
        rw [hce, abs_div, abs_of_pos hlam]
        exact div_le_div_of_nonneg_right hrs hlam.le
      let E : ℂ := ψ θ - ((Complex.I / (lam : ℂ)) * (θ : ℂ) - (a : ℂ) * (θ : ℂ) ^ 2)
      have hE_bd : ‖E‖ ≤ C₃ * |θ| ^ 3 := hψ_approx θ hθ_mem
      let w : ℂ := Complex.I * (c : ℂ) * (θ : ℂ) + (r : ℂ) * E
      have hexp_eq : -(s : ℂ) * Complex.I * (θ : ℂ) + (r : ℂ) * ψ θ =
          -(a : ℂ) * (t : ℂ) ^ 2 + w := by
        have hψe : ψ θ = (Complex.I / (lam : ℂ)) * (θ : ℂ) - (a : ℂ) * (θ : ℂ) ^ 2 + E := by
          dsimp only [E]; ring
        have hrt : (r : ℂ) * (θ : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
          have hsr_ne : (sr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsr_pos.ne'
          have hsqc : (sr : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast hsr_sq
          dsimp only [θ]; push_cast; rw [← hsqc]; field_simp [hsr_ne]
        rw [hψe]
        dsimp only [w, c]
        push_cast
        linear_combination -(a : ℂ) * hrt
      have hdecomp : F (t / sr) - A 0 * G t =
          A θ * G t * (Complex.exp w - 1) + (A θ - A 0) * G t := by
        dsimp only [F, G, θ]
        rw [hexp_eq, Complex.exp_add]
        ring
      have hG_norm : ‖G t‖ = Real.exp (-a * t ^ 2) := by
        dsimp only [G]
        rw [Complex.norm_exp]
        congr 1
        simp [Complex.mul_re, sq]
      have hr_div_sr3 : (r : ℝ) * (|t| / sr) ^ 3 = |t| ^ 3 / sr := by
        rw [div_pow, ← hsr_sq]; field_simp [hsr_pos.ne']
      have hw_norm : ‖w‖ ≤ ((B / lam) * |t| + C₃ * |t| ^ 3) / sr := by
        have h1 : ‖Complex.I * (c : ℂ) * (θ : ℂ)‖ ≤ (B / lam) * |t| / sr := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, hθ_abs, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc_bd (abs_nonneg t)) hsr_pos.le
        have h2 : ‖(r : ℂ) * E‖ ≤ C₃ * |t| ^ 3 / sr := by
          rw [norm_mul, Complex.norm_natCast]
          calc (r : ℝ) * ‖E‖ ≤ (r : ℝ) * (C₃ * |θ| ^ 3) :=
                mul_le_mul_of_nonneg_left hE_bd hr_pos.le
            _ = C₃ * ((r : ℝ) * (|t| / sr) ^ 3) := by rw [hθ_abs]; ring
            _ = C₃ * |t| ^ 3 / sr := by rw [hr_div_sr3]; ring
        calc ‖w‖ ≤ ‖Complex.I * (c : ℂ) * (θ : ℂ)‖ + ‖(r : ℂ) * E‖ := norm_add_le _ _
          _ ≤ (B / lam) * |t| / sr + C₃ * |t| ^ 3 / sr := add_le_add h1 h2
          _ = ((B / lam) * |t| + C₃ * |t| ^ 3) / sr := by ring
      have hw_re : max w.re 0 ≤ a2 * t ^ 2 := by
        have hre : w.re ≤ a2 * t ^ 2 := by
          have h1 : (Complex.I * (c : ℂ) * (θ : ℂ)).re = 0 := by
            simp [Complex.mul_re]
          have h2 : ((r : ℂ) * E).re ≤ (r : ℝ) * ‖E‖ := by
            rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
            exact mul_le_mul_of_nonneg_left (Complex.re_le_norm E) hr_pos.le
          have h3 : (r : ℝ) * ‖E‖ ≤ C₃ * |t| ^ 3 / sr := by
            calc (r : ℝ) * ‖E‖ ≤ (r : ℝ) * (C₃ * |θ| ^ 3) :=
                  mul_le_mul_of_nonneg_left hE_bd hr_pos.le
              _ = C₃ * ((r : ℝ) * (|t| / sr) ^ 3) := by rw [hθ_abs]; ring
              _ = C₃ * |t| ^ 3 / sr := by rw [hr_div_sr3]; ring
          have h4 : C₃ * |t| ^ 3 / sr ≤ a2 * t ^ 2 := by
            have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
            calc C₃ * |t| ^ 3 / sr = (C₃ * (|t| / sr)) * t ^ 2 := by
                  rw [show |t| ^ 3 = |t| * |t| ^ 2 by ring, hsq]; ring
              _ ≤ (C₃ * δ) * t ^ 2 := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ((div_le_iff₀ hsr_pos).mpr ht_abs) hC₃) (sq_nonneg t)
              _ ≤ a2 * t ^ 2 := mul_le_mul_of_nonneg_right hδ_small (sq_nonneg t)
          rw [Complex.add_re, h1, zero_add]
          exact h2.trans (h3.trans h4)
        exact max_le hre (by positivity)
      have hterm1 : ‖A θ * G t * (Complex.exp w - 1)‖ ≤
          M_A * (((B / lam) * |t| + C₃ * |t| ^ 3) / sr) * Real.exp (-a2 * t ^ 2) := by
        rw [norm_mul, norm_mul, hG_norm]
        have hexp_mul : Real.exp (-a * t ^ 2) * Real.exp (max w.re 0) ≤ Real.exp (-a2 * t ^ 2) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by
            have hre' : max w.re 0 ≤ (a / 2) * t ^ 2 := hw_re
            dsimp only [a2]; linarith)
        calc ‖A θ‖ * Real.exp (-a * t ^ 2) * ‖Complex.exp w - 1‖
            ≤ M_A * Real.exp (-a * t ^ 2) * (‖w‖ * Real.exp (max w.re 0)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hA_bdd θ hθ_mem) (Real.exp_pos _).le)
                (norm_cexp_sub_one_le w) (norm_nonneg _) (by positivity)
          _ = M_A * ‖w‖ * (Real.exp (-a * t ^ 2) * Real.exp (max w.re 0)) := by ring
          _ ≤ M_A * (((B / lam) * |t| + C₃ * |t| ^ 3) / sr) * Real.exp (-a2 * t ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hw_norm hMA) hexp_mul
                (by positivity) (by positivity)
      have hterm2 : ‖(A θ - A 0) * G t‖ ≤ L_A * (|t| / sr) * Real.exp (-a2 * t ^ 2) := by
        rw [norm_mul, hG_norm]
        have hexp_le : Real.exp (-a * t ^ 2) ≤ Real.exp (-a2 * t ^ 2) :=
          Real.exp_le_exp.mpr (by dsimp only [a2]; nlinarith [sq_nonneg t])
        have hlip : ‖A θ - A 0‖ ≤ L_A * (|t| / sr) := by
          rw [← hθ_abs]; exact hA_lip θ hθ_mem
        exact mul_le_mul hlip hexp_le (Real.exp_pos _).le (by positivity)
      rw [hdecomp]
      calc ‖A θ * G t * (Complex.exp w - 1) + (A θ - A 0) * G t‖
          ≤ ‖A θ * G t * (Complex.exp w - 1)‖ + ‖(A θ - A 0) * G t‖ := norm_add_le _ _
        _ ≤ M_A * (((B / lam) * |t| + C₃ * |t| ^ 3) / sr) * Real.exp (-a2 * t ^ 2) +
              L_A * (|t| / sr) * Real.exp (-a2 * t ^ 2) := add_le_add hterm1 hterm2
        _ = sr⁻¹ * g t := by dsimp only [g]; ring
    calc ‖∫ t in S, (F (t / sr) - A 0 * G t)‖
        ≤ ∫ t in S, ‖F (t / sr) - A 0 * G t‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in S, sr⁻¹ * g t :=
          MeasureTheory.setIntegral_mono_on (hF_int.sub hG_int).norm
            (hg_int.const_mul sr⁻¹).integrableOn measurableSet_Ioc hpt
      _ ≤ ∫ t : ℝ, sr⁻¹ * g t :=
          MeasureTheory.setIntegral_le_integral (hg_int.const_mul sr⁻¹)
            (Filter.Eventually.of_forall fun t ↦ mul_nonneg (inv_nonneg.mpr hsr_pos.le) (hg_nn t))
      _ = sr⁻¹ * I₁ := MeasureTheory.integral_const_mul _ _
  have htail_bd : ‖A 0 * (∫ t in Sᶜ, G t)‖ ≤ M_A * (δ * sr)⁻¹ * I₂ := by
    have hA0 : ‖A 0‖ ≤ M_A := hA_bdd 0 ⟨by linarith, by linarith⟩
    have hpt : ∀ t ∈ Sᶜ, ‖G t‖ ≤ (δ * sr)⁻¹ * htail_fn t := by
      intro t ht
      have hge : δ * sr ≤ |t| := by
        simp only [S, Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with hle | hgt
        · rw [abs_of_nonpos (by nlinarith)]; linarith
        · rw [abs_of_pos (by nlinarith)]; linarith
      have hG_norm : ‖G t‖ = Real.exp (-a * t ^ 2) := by
        dsimp only [G]
        rw [Complex.norm_exp]
        congr 1
        simp [Complex.mul_re, sq]
      rw [hG_norm]
      have h1 : (1 : ℝ) ≤ (δ * sr)⁻¹ * |t| := by
        rw [inv_mul_eq_div, one_le_div (by positivity)]; exact hge
      calc Real.exp (-a * t ^ 2) = 1 * Real.exp (-a * t ^ 2) := (one_mul _).symm
        _ ≤ ((δ * sr)⁻¹ * |t|) * Real.exp (-a * t ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (δ * sr)⁻¹ * htail_fn t := by dsimp only [htail_fn]; ring
    have hint_compl : ‖∫ t in Sᶜ, G t‖ ≤ (δ * sr)⁻¹ * I₂ := by
      calc ‖∫ t in Sᶜ, G t‖
          ≤ ∫ t in Sᶜ, ‖G t‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ t in Sᶜ, (δ * sr)⁻¹ * htail_fn t :=
            MeasureTheory.setIntegral_mono_on (integrable_cexp_neg_mul_sq ha).integrableOn.norm
              (htail_int.const_mul (δ * sr)⁻¹).integrableOn measurableSet_Ioc.compl hpt
        _ ≤ ∫ t : ℝ, (δ * sr)⁻¹ * htail_fn t :=
            MeasureTheory.setIntegral_le_integral (htail_int.const_mul (δ * sr)⁻¹)
              (Filter.Eventually.of_forall fun t ↦ by
                exact mul_nonneg (by positivity) (htail_nn t))
        _ = (δ * sr)⁻¹ * I₂ := MeasureTheory.integral_const_mul _ _
    rw [norm_mul]
    exact (mul_le_mul hA0 hint_compl (norm_nonneg _) hMA).trans_eq (by ring)
  rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsr_pos.le]
  calc sr⁻¹ * ‖(∫ t in S, (F (t / sr) - A 0 * G t)) - A 0 * (∫ t in Sᶜ, G t)‖
      ≤ sr⁻¹ * (‖∫ t in S, (F (t / sr) - A 0 * G t)‖ + ‖A 0 * (∫ t in Sᶜ, G t)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ sr⁻¹ * (sr⁻¹ * I₁ + M_A * (δ * sr)⁻¹ * I₂) :=
        mul_le_mul_of_nonneg_left (add_le_add hmain_bd htail_bd) (by positivity)
    _ = (I₁ + (M_A / δ) * I₂) / (r : ℝ) := by
        rw [← hsr_sq]; field_simp [hsr_pos.ne', hδ.ne']
    _ ≤ C_err / (r : ℝ) :=
        div_le_div_of_nonneg_right (by dsimp only [C_err]; linarith) hr_pos.le

/-! ### Complex-analytic specialization and `lem:vInt` -/

/-- **Complex-analytic Fourier–Laplace saddle integral.**
For any `g` analytic at `q` with `g(q) = 1`, `g'(q) = -χ₁ / p`, `g''(q) = -2 χ₂ / p`, and any
amplitude `A` analytic at `q`, the arc integral
`∫_{-δ}^{δ} A(q e^{iθ}) e^{-i s θ} g(q e^{iθ})^{-r} dθ` equals
`A(q) √(2 π / (-q² M r))` up to `O(1 / r)`, uniformly for `|r - λ s| ≤ B` and for every
sufficiently small `δ > 0`. -/
theorem uniform_vSaddle_of_curve
    {p q lam B : ℝ} {χ₁ χ₂ M : ℂ} {g A : ℂ → ℂ}
    (hp : 0 < p) (hq : 0 < q) (hlam : 0 < lam) (hB : 0 ≤ B)
    (hχ₁ : χ₁ = (p : ℂ) / ((lam : ℂ) * (q : ℂ)))
    (hM : M = -(2 * χ₂ / (p : ℂ)) - χ₁ ^ 2 / (p : ℂ) ^ 2 - 1 / ((lam : ℂ) * (q : ℂ) ^ 2))
    (hM_im : M.im = 0) (hM_re : M.re < 0)
    (hg : AnalyticAt ℂ g (q : ℂ)) (hg0 : g (q : ℂ) = 1)
    (hg1 : deriv g (q : ℂ) = -χ₁ / (p : ℂ))
    (hg2 : deriv (deriv g) (q : ℂ) = -2 * χ₂ / (p : ℂ))
    (hA : AnalyticAt ℂ A (q : ℂ)) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∃ C_err > 0, ∃ r₀ : ℕ, 1 ≤ r₀ ∧
      ∀ (r s : ℕ), r₀ ≤ r → |(r : ℝ) - lam * (s : ℝ)| ≤ B →
        ‖(∫ θ in (-δ)..δ,
            A ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
              Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) *
              (g ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ (-(r : ℤ))) -
          A (q : ℂ) * Complex.sqrt (2 * (Real.pi : ℂ) / (-(q : ℂ) ^ 2 * M * (r : ℂ)))‖ ≤
          C_err / (r : ℝ) := by
  let e : ℂ → ℂ := fun z ↦ (q : ℂ) * Complex.exp (Complex.I * z)
  let h : ℂ → ℂ := fun z ↦ g (e z)
  let f : ℂ → ℂ := fun z ↦ -Complex.log (h z)
  let A₀ : ℂ → ℂ := fun z ↦ A (e z)
  have he0 : e 0 = (q : ℂ) := by simp [e]
  have he_an : ∀ z : ℂ, AnalyticAt ℂ e z := fun z ↦
    analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp
  have hh_an : AnalyticAt ℂ h 0 := hg.comp_of_eq (he_an 0) he0
  have hh0 : h 0 = 1 := by simp [h, he0, hg0]
  have h1_slit : (1 : ℂ) ∈ Complex.slitPlane := Or.inl zero_lt_one
  have hf_an : AnalyticAt ℂ f 0 :=
    (hh_an.clog (by rw [hh0]; exact h1_slit)).neg
  have hA₀_an : AnalyticAt ℂ A₀ 0 := hA.comp_of_eq (he_an 0) he0
  have he_deriv : ∀ z : ℂ, HasDerivAt e (Complex.I * e z) z := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ Complex.I * w) Complex.I z := by
      simpa using (hasDerivAt_id z).const_mul Complex.I
    simpa [e, mul_comm, mul_left_comm, mul_assoc] using h1.cexp.const_mul (q : ℂ)
  have hh_deriv_ev : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasDerivAt h (deriv g (e z) * (Complex.I * e z)) z := by
    have hlim : Tendsto e (𝓝 0) (𝓝 (q : ℂ)) := by
      simpa [he0] using (he_an 0).continuousAt.tendsto
    filter_upwards [hlim.eventually hg.eventually_analyticAt] with z hz
    exact hz.differentiableAt.hasDerivAt.comp z (he_deriv z)
  have hh1 : deriv h 0 = -(Complex.I / (lam : ℂ)) := by
    have hd := hh_deriv_ev.self_of_nhds.deriv
    rw [he0, hg1, hχ₁] at hd
    have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    rw [hd]; field_simp [hp_ne, hq_ne, hlam_ne]
  have hh2 : deriv (deriv h) 0 =
      2 * χ₂ * (q : ℂ) ^ 2 / (p : ℂ) + χ₁ * (q : ℂ) / (p : ℂ) := by
    have hlim : Tendsto e (𝓝 0) (𝓝 (q : ℂ)) := by
      simpa [he0] using (he_an 0).continuousAt.tendsto
    have hdg_an : AnalyticAt ℂ (deriv g) (q : ℂ) := hg.deriv
    have h1 : HasDerivAt (fun z ↦ deriv g (e z))
        (deriv (deriv g) (q : ℂ) * (Complex.I * (q : ℂ))) 0 := by
      have hdg0 : HasDerivAt (deriv g) (deriv (deriv g) (q : ℂ)) (q : ℂ) :=
        hdg_an.differentiableAt.hasDerivAt
      rw [← he0] at hdg0
      have hc := hdg0.comp (0 : ℂ) (he_deriv 0)
      rw [he0] at hc
      exact hc
    have h2 : HasDerivAt (fun z ↦ Complex.I * e z) (Complex.I * (Complex.I * (q : ℂ))) 0 := by
      simpa [he0] using (he_deriv 0).const_mul Complex.I
    have hprod : HasDerivAt (fun z ↦ deriv g (e z) * (Complex.I * e z))
        (deriv (deriv g) (q : ℂ) * (Complex.I * (q : ℂ)) * (Complex.I * (q : ℂ)) +
          deriv g (q : ℂ) * (Complex.I * (Complex.I * (q : ℂ)))) 0 := by
      have hm := h1.mul h2
      have hm' : HasDerivAt (fun z ↦ deriv g (e z) * (Complex.I * e z))
          (deriv (deriv g) (q : ℂ) * (Complex.I * (q : ℂ)) * (Complex.I * (q : ℂ)) +
            deriv g (q : ℂ) * (Complex.I * (Complex.I * (q : ℂ)))) 0 := by
        convert hm.congr_deriv (by rw [he0]) using 1
      exact hm'
    have hd := (hprod.congr_of_eventuallyEq (hh_deriv_ev.mono fun _ hz ↦ hz.deriv)).deriv
    rw [hd, hg1, hg2]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-2 * χ₂ / (p : ℂ) * (q : ℂ) ^ 2 - χ₁ / (p : ℂ) * (q : ℂ)) * hI2
  have hf0 : f 0 = 0 := by simp [f, hh0]
  have hf_deriv_ev : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (-(deriv h z / h z)) z := by
    have hslit : ∀ᶠ z in 𝓝 (0 : ℂ), h z ∈ Complex.slitPlane :=
      hh_an.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by rw [hh0]; exact h1_slit))
    filter_upwards [hh_an.eventually_analyticAt, hslit] with z hhz hsz
    exact (hhz.differentiableAt.hasDerivAt.clog hsz).neg
  have hf1 : deriv f 0 = Complex.I / (lam : ℂ) := by
    rw [hf_deriv_ev.self_of_nhds.deriv, hh1, hh0, div_one, neg_neg]
  have hf2 : deriv (deriv f) 0 = (q : ℂ) ^ 2 * M := by
    have h1 : HasDerivAt (fun z ↦ -(deriv h z / h z))
        (-((deriv (deriv h) 0 * h 0 - deriv h 0 * deriv h 0) / (h 0) ^ 2)) 0 :=
      (hh_an.deriv.differentiableAt.hasDerivAt.div hh_an.differentiableAt.hasDerivAt
        (by rw [hh0]; exact one_ne_zero)).neg
    have hd := (h1.congr_of_eventuallyEq (hf_deriv_ev.mono fun _ hz ↦ hz.deriv)).deriv
    rw [hd, hh0, hh1, hh2, hM]
    have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    rw [hχ₁]
    field_simp [hp_ne, hq_ne, hlam_ne]
    simp only [Complex.I_sq]
    ring
  let a : ℝ := -(q ^ 2 * M.re) / 2
  have ha : 0 < a := by
    dsimp only [a]
    nlinarith [sq_pos_of_pos hq]
  have hM_eq : M = (M.re : ℂ) := Complex.ext rfl hM_im
  have hf2_half : deriv (deriv f) 0 / 2 = -(a : ℂ) := by
    rw [hf2, hM_eq]
    dsimp only [a]
    push_cast
    ring
  obtain ⟨δ₁, hδ₁, C₃, hC₃, hrem⟩ := analyticAt_cubic_remainder hf_an
  have hcont_f_ev : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt f z :=
    hf_an.eventually_analyticAt.mono fun _ hz ↦ hz.continuousAt
  have hslit_ev : ∀ᶠ z in 𝓝 (0 : ℂ), h z ∈ Complex.slitPlane :=
    hh_an.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by rw [hh0]; exact h1_slit))
  have hcont_A_ev : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt A₀ z :=
    hA₀_an.eventually_analyticAt.mono fun _ hz ↦ hz.continuousAt
  have hA₀_lip_ev : ∃ L_A ≥ 0, ∀ᶠ z in 𝓝 (0 : ℂ), ‖A₀ z - A₀ 0‖ ≤ L_A * ‖z‖ := by
    obtain ⟨L₀, hL₀⟩ := hA₀_an.differentiableAt.isBigO_sub.bound
    refine ⟨max L₀ 0, le_max_right _ _, hL₀.mono fun z hz ↦ ?_⟩
    rw [sub_zero] at hz
    exact hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))
  obtain ⟨L_A, hLA, hA_lip_ev⟩ := hA₀_lip_ev
  have hA_bdd_ev : ∀ᶠ z in 𝓝 (0 : ℂ), ‖A₀ z‖ ≤ ‖A₀ 0‖ + 1 := by
    have hballA : ∀ᶠ z in 𝓝 (0 : ℂ), dist (A₀ z) (A₀ 0) < 1 :=
      hA₀_an.continuousAt.eventually (Metric.ball_mem_nhds (A₀ 0) zero_lt_one)
    filter_upwards [hballA] with z hz
    rw [dist_eq_norm] at hz
    linarith [norm_sub_norm_le (A₀ z) (A₀ 0)]
  have hall_ev : ∀ᶠ z in 𝓝 (0 : ℂ),
      ContinuousAt f z ∧ h z ∈ Complex.slitPlane ∧ ContinuousAt A₀ z ∧
        ‖A₀ z‖ ≤ ‖A₀ 0‖ + 1 ∧ ‖A₀ z - A₀ 0‖ ≤ L_A * ‖z‖ :=
    hcont_f_ev.and (hslit_ev.and (hcont_A_ev.and (hA_bdd_ev.and hA_lip_ev)))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hall_ev
  let δ₀ : ℝ := min (min δ₁ (δ₂ / 2)) (a / (2 * (C₃ + 1)))
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ₁ (half_pos hδ₂)) (by positivity)
  refine ⟨δ₀, hδ₀, fun δ ⟨hδ_pos, hδ_lt⟩ ↦ ?_⟩
  have hδ_le1 : δ ≤ δ₁ := hδ_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_lt2 : δ < δ₂ :=
    lt_trans (hδ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))) (half_lt_self hδ₂)
  have hC₃δ : C₃ * δ ≤ a / 2 := by
    have h1 : δ ≤ a / (2 * (C₃ + 1)) := hδ_lt.le.trans (min_le_right _ _)
    calc C₃ * δ ≤ (C₃ + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      _ ≤ (C₃ + 1) * (a / (2 * (C₃ + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = a / 2 := by field_simp [show C₃ + 1 ≠ 0 by positivity]
  let ψ : ℝ → ℂ := fun θ ↦ f (θ : ℂ)
  let A_r : ℝ → ℂ := fun θ ↦ A₀ (θ : ℂ)
  have hmem_ball₂ : ∀ θ ∈ Set.Icc (-δ) δ, dist (θ : ℂ) 0 < δ₂ := fun θ hθ ↦ by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr hθ).trans_lt hδ_lt2
  have hψ_cont : ContinuousOn ψ (Set.Icc (-δ) δ) := fun θ hθ ↦
    ((hball₂ (hmem_ball₂ θ hθ)).1.comp_of_eq
      Complex.continuous_ofReal.continuousAt rfl).continuousWithinAt
  have hA_cont : ContinuousOn A_r (Set.Icc (-δ) δ) := fun θ hθ ↦
    ((hball₂ (hmem_ball₂ θ hθ)).2.2.1.comp_of_eq
      Complex.continuous_ofReal.continuousAt rfl).continuousWithinAt
  have hψ_approx : ∀ θ ∈ Set.Icc (-δ) δ,
      ‖ψ θ - ((Complex.I / (lam : ℂ)) * (θ : ℂ) - (a : ℂ) * (θ : ℂ) ^ 2)‖ ≤ C₃ * |θ| ^ 3 := by
    intro θ hθ
    have hmem1 : (θ : ℂ) ∈ Metric.closedBall (0 : ℂ) δ₁ := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_le.mpr hθ).trans hδ_le1
    have h := hrem (θ : ℂ) hmem1
    rw [hf0, zero_add, hf1, hf2_half, Complex.norm_real, Real.norm_eq_abs] at h
    simpa [ψ, sub_eq_add_neg] using h
  have hA_bdd : ∀ θ ∈ Set.Icc (-δ) δ, ‖A_r θ‖ ≤ ‖A₀ 0‖ + 1 := fun θ hθ ↦
    (hball₂ (hmem_ball₂ θ hθ)).2.2.2.1
  have hA_lip : ∀ θ ∈ Set.Icc (-δ) δ, ‖A_r θ - A_r 0‖ ≤ L_A * |θ| := fun θ hθ ↦ by
    simpa [A_r, Complex.norm_real, Real.norm_eq_abs] using (hball₂ (hmem_ball₂ θ hθ)).2.2.2.2
  obtain ⟨C_err, hC_err, r₀, hr₀, hbd⟩ := uniform_fourierLaplace_saddle_integral
    hlam ha hδ_pos hB hC₃ (by positivity) hLA hψ_cont hψ_approx hC₃δ hA_cont hA_bdd hA_lip
  refine ⟨C_err, hC_err, r₀, hr₀, fun r s hr hrs ↦ ?_⟩
  have hmain := hbd r s hr hrs
  have hint_eq : (∫ θ in (-δ)..δ,
        A ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) *
          (g ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ (-(r : ℤ))) =
      ∫ θ in (-δ)..δ, A_r θ * Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ) + (r : ℂ) * ψ θ) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hθ
    have hne : h (θ : ℂ) ≠ 0 := Complex.slitPlane_ne_zero (hball₂ (hmem_ball₂ θ hθ)).2.1
    have hpow : (h (θ : ℂ)) ^ (-(r : ℤ)) = Complex.exp ((r : ℂ) * ψ θ) := by
      rw [zpow_neg, zpow_natCast, show ψ θ = -Complex.log (h (θ : ℂ)) from rfl,
        mul_neg, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log hne]
    change A_r θ * Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) * (h (θ : ℂ)) ^ (-(r : ℤ)) = _
    rw [hpow, Complex.exp_add, mul_assoc]
  have hsqrt_eq : Complex.sqrt (2 * (Real.pi : ℂ) / (-(q : ℂ) ^ 2 * M * (r : ℂ))) =
      ((Real.sqrt (Real.pi / (a * (r : ℝ))) : ℝ) : ℂ) := by
    have hval : 2 * (Real.pi : ℂ) / (-(q : ℂ) ^ 2 * M * (r : ℂ)) =
        ((Real.pi / (a * (r : ℝ)) : ℝ) : ℂ) := by
      rw [hM_eq]
      dsimp only [a]
      push_cast
      have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
      have hMr_ne : (M.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_re.ne
      have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hq_ne, hMr_ne, hr_ne]
    rw [hval]
    have hnn : (0 : ℝ) ≤ Real.pi / (a * (r : ℝ)) := by positivity
    rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hnn)]
    rfl
  have hA0_eq : A_r 0 = A (q : ℂ) := by simp [A_r, A₀, e]
  rw [hint_eq, hsqrt_eq, ← hA0_eq]
  exact hmain

/-- **Lemma `lem:vInt` (`arXiv:2405.08133`, lines 307–311)**: uniform Gaussian saddle-point
asymptotic for the `v`-integral along the arc `v = q e^{iθ}`, `θ ∈ [-δ, δ]`, uniformly over all
`(r, s)` with `|r - λ s| ≤ B`. -/
theorem lem_vInt
    {p q lam B : ℝ} {χ₁ χ₂ M : ℂ}
    (hp : 0 < p) (hq : 0 < q) (hlam : 0 < lam) (hB : 0 ≤ B)
    (hχ₁ : χ₁ = (p : ℂ) / ((lam : ℂ) * (q : ℂ)))
    (hM : M = -(2 * χ₂ / (p : ℂ)) - χ₁ ^ 2 / (p : ℂ) ^ 2 - 1 / ((lam : ℂ) * (q : ℂ) ^ 2))
    (hM_im : M.im = 0) (hM_re : M.re < 0) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∃ C_err > 0, ∃ r₀ : ℕ, 1 ≤ r₀ ∧
      ∀ (r s : ℕ), r₀ ≤ r → |(r : ℝ) - lam * (s : ℝ)| ≤ B →
        ‖(∫ θ in (-δ)..δ,
            ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-((s : ℤ) + 1)) *
              (1 - (χ₁ * ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (q : ℂ)) +
                χ₂ * ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (q : ℂ)) ^ 2) /
                (p : ℂ)) ^ (-((r : ℤ) + 1)) *
              (Complex.I * (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) -
          Complex.I * (q : ℂ) ^ (-(s : ℤ)) *
            Complex.sqrt (2 * (Real.pi : ℂ) / (-(q : ℂ) ^ 2 * M * (r : ℂ)))‖ ≤
          C_err * (q : ℝ) ^ (-(s : ℤ)) / (r : ℝ) := by
  let g : ℂ → ℂ := fun v ↦ 1 - (χ₁ * (v - (q : ℂ)) + χ₂ * (v - (q : ℂ)) ^ 2) / (p : ℂ)
  let A : ℂ → ℂ := fun v ↦ Complex.I * (g v)⁻¹
  have hg_an : AnalyticAt ℂ g (q : ℂ) :=
    analyticAt_const.sub (((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).add
      (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow 2))).div_const)
  have hg0 : g (q : ℂ) = 1 := by simp [g]
  have hA_an : AnalyticAt ℂ A (q : ℂ) :=
    analyticAt_const.mul (hg_an.inv (by rw [hg0]; exact one_ne_zero))
  have hg_deriv : ∀ v : ℂ, HasDerivAt g (-(χ₁ + 2 * χ₂ * (v - (q : ℂ))) / (p : ℂ)) v := fun v ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ w - (q : ℂ)) 1 v := (hasDerivAt_id v).sub_const (q : ℂ)
    have h2 : HasDerivAt (fun w : ℂ ↦ χ₁ * (w - (q : ℂ))) (χ₁ * 1) v := h1.const_mul χ₁
    have h3 : HasDerivAt (fun w : ℂ ↦ χ₂ * (w - (q : ℂ)) ^ 2)
        (χ₂ * (2 * (v - (q : ℂ)) ^ 1 * 1)) v := by
      simpa using (h1.pow 2).const_mul χ₂
    have h4 : HasDerivAt g (0 - (χ₁ * 1 + χ₂ * (2 * (v - (q : ℂ)) ^ 1 * 1)) / (p : ℂ)) v :=
      (hasDerivAt_const v (1 : ℂ)).sub ((h2.add h3).div_const (p : ℂ))
    refine h4.congr_deriv ?_; ring
  have hg1 : deriv g (q : ℂ) = -χ₁ / (p : ℂ) := by
    simpa using (hg_deriv (q : ℂ)).deriv
  have hg2 : deriv (deriv g) (q : ℂ) = -2 * χ₂ / (p : ℂ) := by
    have heq : deriv g = fun v : ℂ ↦ -(χ₁ + 2 * χ₂ * (v - (q : ℂ))) / (p : ℂ) :=
      funext fun v ↦ (hg_deriv v).deriv
    rw [heq]
    have h1 : HasDerivAt (fun v : ℂ ↦ -(χ₁ + 2 * χ₂ * (v - (q : ℂ))) / (p : ℂ))
        (-(0 + 2 * χ₂ * 1) / (p : ℂ)) (q : ℂ) :=
      (((hasDerivAt_const (q : ℂ) χ₁).add
        (((hasDerivAt_id (q : ℂ)).sub_const (q : ℂ)).const_mul (2 * χ₂))).neg).div_const (p : ℂ)
    rw [h1.deriv]
    simp [neg_mul]
  obtain ⟨δ₁, hδ₁, hcurve⟩ := uniform_vSaddle_of_curve hp hq hlam hB hχ₁ hM hM_im hM_re
    hg_an hg0 hg1 hg2 hA_an
  have hne_ev : ∀ᶠ θ : ℝ in 𝓝 0, g ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ≠ 0 := by
    have hcont : ContinuousAt (fun θ : ℝ ↦ g ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) 0 :=
      hg_an.continuousAt.comp_of_eq
        ((continuous_const.mul
          ((continuous_const.mul Complex.continuous_ofReal).cexp)).continuousAt)
        (by simp)
    exact hcont.eventually_ne (by simp [hg0])
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hne_ev
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ ⟨hδ_pos, hδ_lt⟩ ↦ ?_⟩
  obtain ⟨C_err, hC_err, r₀, hr₀, hbd⟩ := hcurve δ ⟨hδ_pos, hδ_lt.trans_le (min_le_left _ _)⟩
  refine ⟨C_err, hC_err, r₀, hr₀, fun r s hr hrs ↦ ?_⟩
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hint_eq : (∫ θ in (-δ)..δ,
        ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-((s : ℤ) + 1)) *
          (g ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ (-((r : ℤ) + 1)) *
          (Complex.I * (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
      (q : ℂ) ^ (-(s : ℤ)) * ∫ θ in (-δ)..δ,
        A ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) *
          (g ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ (-(r : ℤ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hθ
    have hθ_lt : dist θ 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.mpr hθ).trans_lt (hδ_lt.trans_le (min_le_right _ _))
    have hg_ne : g ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ≠ 0 := hball₂ hθ_lt
    let v : ℂ := (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hv_ne : v ≠ 0 := mul_ne_zero hq_ne (Complex.exp_ne_zero _)
    have hv_pow : v ^ (-((s : ℤ) + 1)) * (Complex.I * v) =
        Complex.I * (q : ℂ) ^ (-(s : ℤ)) * Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) := by
      have h1 : v ^ (-((s : ℤ) + 1)) * v = v ^ (-(s : ℤ)) := by
        rw [neg_add, zpow_add₀ hv_ne, zpow_neg_one, mul_assoc, inv_mul_cancel₀ hv_ne, mul_one]
      have h2 : v ^ (-(s : ℤ)) =
          (q : ℂ) ^ (-(s : ℤ)) * Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) := by
        dsimp only [v]
        rw [mul_zpow, ← Complex.exp_int_mul]
        congr 2; push_cast; ring
      calc v ^ (-((s : ℤ) + 1)) * (Complex.I * v) = Complex.I * (v ^ (-((s : ℤ) + 1)) * v) := by
            ring
        _ = Complex.I * v ^ (-(s : ℤ)) := by rw [h1]
        _ = _ := by rw [h2]; ring
    have hg_pow : (g v) ^ (-((r : ℤ) + 1)) = (g v)⁻¹ * (g v) ^ (-(r : ℤ)) := by
      rw [neg_add, zpow_add₀ hg_ne, zpow_neg_one, mul_comm]
    have hmul_v : Complex.I * (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = Complex.I * v := by
      dsimp only [v]; ring
    rw [hmul_v]
    calc v ^ (-((s : ℤ) + 1)) * (g v) ^ (-((r : ℤ) + 1)) * (Complex.I * v)
        = (v ^ (-((s : ℤ) + 1)) * (Complex.I * v)) * (g v) ^ (-((r : ℤ) + 1)) := by ring
      _ = (Complex.I * (q : ℂ) ^ (-(s : ℤ)) * Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ))) *
            ((g v)⁻¹ * (g v) ^ (-(r : ℤ))) := by rw [hv_pow, hg_pow]
      _ = _ := by dsimp only [A]; ring
  have hAq : A (q : ℂ) = Complex.I := by simp [A, hg0]
  have hnorm_q : ‖(q : ℂ) ^ (-(s : ℤ))‖ = (q : ℝ) ^ (-(s : ℤ)) := by
    rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq.le]
  have hsub : (q : ℂ) ^ (-(s : ℤ)) * (∫ θ in (-δ)..δ,
        A ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) *
          (g ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ (-(r : ℤ))) -
      Complex.I * (q : ℂ) ^ (-(s : ℤ)) *
        Complex.sqrt (2 * (Real.pi : ℂ) / (-(q : ℂ) ^ 2 * M * (r : ℂ))) =
      (q : ℂ) ^ (-(s : ℤ)) * ((∫ θ in (-δ)..δ,
        A ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) *
          (g ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ (-(r : ℤ))) -
        A (q : ℂ) * Complex.sqrt (2 * (Real.pi : ℂ) / (-(q : ℂ) ^ 2 * M * (r : ℂ)))) := by
    rw [hAq]; ring
  change ‖(∫ θ in (-δ)..δ,
        ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-((s : ℤ) + 1)) *
          (g ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ (-((r : ℤ) + 1)) *
          (Complex.I * (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) -
      Complex.I * (q : ℂ) ^ (-(s : ℤ)) *
        Complex.sqrt (2 * (Real.pi : ℂ) / (-(q : ℂ) ^ 2 * M * (r : ℂ)))‖ ≤ _
  rw [hint_eq, hsub, norm_mul, hnorm_q]
  calc (q : ℝ) ^ (-(s : ℤ)) * _
      ≤ (q : ℝ) ^ (-(s : ℤ)) * (C_err / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbd r s hr hrs) (by positivity)
    _ = C_err * (q : ℝ) ^ (-(s : ℤ)) / (r : ℝ) := by ring

end Papers.arxiv_2405_08133
