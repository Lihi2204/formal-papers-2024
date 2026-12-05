module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Trong Dang, Van Ha Hoang, Phuc Hung
   Thai, "Nonparametric density estimation for stationary processes under multiplicative
   measurement errors", arXiv:2403.13410, https://arxiv.org/abs/2403.13410. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13410.MinimaxLower
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2403_13410.MinimaxBumpKernel
public import Papers.arxiv_2403_13410.MinimaxLowerPerturbation

import PaperLib.Analysis.Fourier.PaleyWienerHankel.BoundedSymbol
import PaperLib.Analysis.MellinTransform.Convolution
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Papers.arxiv_2403_13410.AlmostSure

/-!
# Pointwise Minimax MSE Lower Bound over Stationary $\alpha$-Mixing Processes

This module proves Theorem 4.3 (`\label{th:lower-bounds-estimators}`) of
`main.tex` (`arXiv:2403.13410`), establishing the non-asymptotic
minimax lower bound $n^{-2s / (1 + 2\kappa + 2s)}$ over all measurable estimators and all
admissible stationary $\alpha$-mixing multiplicative measurement-error processes $Y_j = X_j U_j$
with target density $f_X \in \mathcal{F}_{x,r}(A, s)$ and ordinary-smooth error density $g$
satisfying `AssumptionB1`.

The proof reduces the stationary $\alpha$-mixing minimax risk to the two-hypotheses i.i.d. witness
pair constructed in `Papers/arxiv-2403.13410/MinimaxLower.lean`, bounds the relative entropy
via Pearson $\chi^2$-divergence and a log-variable Plancherel and integration-by-parts estimate on
$\int_0^\infty y (1 + (\ln(y/x))^2) ((\psi * g)(y))^2\,dy$, and concludes via the
Bretagnolle–Huber two-hypotheses lower bound and Markov's inequality.

## Main declarations

- `Papers.«arxiv-2403.13410».minimax_mse_lower_bound`: unconditional $\mathbb{R}_{\ge 0}^\infty$-
  valued minimax MSE lower bound over all measurable estimators and admissible stationary
  $\alpha$-mixing processes (Theorem 4.3, `\label{th:lower-bounds-estimators}`).
- `Papers.«arxiv-2403.13410».two_hypotheses_pointwise_mse_lower_bound`: explicit two-hypotheses
  i.i.d. witness lower bound for integrable squared error.
- `Papers.«arxiv-2403.13410».minimax_mse_lower_bound_bdd`: $\mathbb{R}$-valued Bochner minimax MSE
  lower bound over uniformly bounded measurable estimators.

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Section 4.2 (Theorem 4.3,
  `\label{th:lower-bounds-estimators}`, lines 303–314) and Section 5.4 (lines 802–810).

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter ProbabilityTheory InformationTheory
open scoped Topology ENNReal FourierTransform Convolution Interval

/-! ### 1. Multiplicative Convolution Split and Pearson `χ²` Reduction -/

section ChiSqReduction

lemma measurable_multConv {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (multConv f g) := by
  have hm : Measurable (fun q : ℝ × ℝ ↦ f q.2 * g (q.1 / q.2) * q.2⁻¹) :=
    ((hf.comp measurable_snd).mul (hg.comp (measurable_fst.div measurable_snd))).mul
      measurable_snd.inv
  have heq : multConv f g = fun y ↦ ∫ t in Set.Ioi (0 : ℝ), f t * g (y / t) * t⁻¹ := by
    ext y; rw [multConv_apply]
  rw [heq]
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable

private lemma multConv_add_perturbation_eq {x r lam₀ ω c_amp s M₀ : ℝ}
    (h_mul : ∀ u > 0, u * baseDensity x r lam₀ u ≤ M₀)
    (hf₀_meas : Measurable (baseDensity x r lam₀)) (hf₀_nn : ∀ u, 0 ≤ baseDensity x r lam₀ u)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ u, 0 ≤ g u)
    (hg_one : (∫ u in Set.Ioi (0 : ℝ), g u) = 1)
    (h_half : ∀ u : ℝ, |perturbation x ω c_amp s u| ≤ (1 / 2) * baseDensity x r lam₀ u)
    {y : ℝ} (hy : 0 < y) :
    multConv (fun u ↦ baseDensity x r lam₀ u + perturbation x ω c_amp s u) g y =
      multConv (baseDensity x r lam₀) g y + multConv (perturbation x ω c_amp s) g y := by
  let f₀ := baseDensity x r lam₀
  let ψ := perturbation x ω c_amp s
  have hg_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hg_one
  have h_int_z : IntegrableOn (fun z : ℝ ↦ z⁻¹ • (f₀ (y / z) * g z)) (Set.Ioi 0) volume := by
    refine (hg_intOn.const_mul (y⁻¹ * M₀)).mono'
      (((measurable_id.inv).smul
        ((hf₀_meas.comp (measurable_const.div measurable_id)).mul hg_meas)).aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    rw [smul_eq_mul, Real.norm_of_nonneg
      (mul_nonneg (inv_nonneg.mpr hz.le) (mul_nonneg (hf₀_nn _) (hg_nn z)))]
    calc z⁻¹ * (f₀ (y / z) * g z) = (y⁻¹ * ((y / z) * f₀ (y / z))) * g z := by
          field_simp [hy.ne', hz.ne']
      _ ≤ (y⁻¹ * M₀) * g z := by gcongr; exacts [hg_nn z, h_mul (y / z) (div_pos hy hz)]
  have h_int_swap :
      IntegrableOn (fun t : ℝ ↦ t⁻¹ • (f₀ (y / (y / t)) * g (y / t))) (Set.Ioi 0) volume :=
    (integrableOn_Ioi_inv_smul_div_iff hy (fun z ↦ f₀ (y / z) * g z)).mpr h_int_z
  have hf₀_int_y : IntegrableOn (fun t : ℝ ↦ f₀ t * g (y / t) * t⁻¹) (Set.Ioi 0) volume := by
    refine h_int_swap.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [smul_eq_mul, div_div_cancel₀ hy.ne']; ring
  have hψ_int_y : IntegrableOn (fun t : ℝ ↦ ψ t * g (y / t) * t⁻¹) (Set.Ioi 0) volume := by
    refine (hf₀_int_y.const_mul (1 / 2)).mono'
      ((((measurable_perturbation x ω c_amp s).mul
        (hg_meas.comp (measurable_const.div measurable_id))).mul
          measurable_id.inv).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hgt : 0 ≤ g (y / t) := hg_nn _
    have hf₀t : 0 ≤ f₀ t := hf₀_nn t
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hgt,
      abs_of_pos (inv_pos.mpr ht)]
    calc |ψ t| * g (y / t) * t⁻¹ ≤ ((1 / 2) * f₀ t) * g (y / t) * t⁻¹ := by
          gcongr; exact h_half t
      _ = (1 / 2) * (f₀ t * g (y / t) * t⁻¹) := by ring
  rw [multConv_apply, multConv_apply, multConv_apply, ← integral_add hf₀_int_y hψ_int_y]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  dsimp only [f₀, ψ]; ring

private lemma chiSqDiv_multConv_perturbation_le {x r lam₀ ω c_amp s c_f0 M₀ : ℝ}
    (h_mul : ∀ u > 0, u * baseDensity x r lam₀ u ≤ M₀)
    (hf₀_meas : Measurable (baseDensity x r lam₀)) (hf₀_nn : ∀ u, 0 ≤ baseDensity x r lam₀ u)
    (hf₀_one : (∫ u in Set.Ioi (0 : ℝ), baseDensity x r lam₀ u) = 1)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ u, 0 ≤ g u)
    (hg_one : (∫ u in Set.Ioi (0 : ℝ), g u) = 1)
    (hcf0_pos : 0 < c_f0)
    (hconv_low : ∀ y > 0,
      c_f0 * (y * (1 + (Real.log (y / x)) ^ 2))⁻¹ ≤ multConv (baseDensity x r lam₀) g y)
    (h_half : ∀ u : ℝ, |perturbation x ω c_amp s u| ≤ (1 / 2) * baseDensity x r lam₀ u)
    (hf₁_one : (∫ u in Set.Ioi (0 : ℝ),
      baseDensity x r lam₀ u + perturbation x ω c_amp s u) = 1) :
    let f₀ := baseDensity x r lam₀
    let ψ := perturbation x ω c_amp s
    let f₁ : ℝ → ℝ := fun u ↦ f₀ u + ψ u
    let μY₀ := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
      fun y ↦ ENNReal.ofReal (multConv f₀ g y)
    let μY₁ := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
      fun y ↦ ENNReal.ofReal (multConv f₁ g y)
    IsProbabilityMeasure μY₀ ∧ IsProbabilityMeasure μY₁ ∧
      chiSqDiv μY₁ μY₀ ≤ ENNReal.ofReal c_f0⁻¹ *
        ∫⁻ y in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (y * (1 + (Real.log (y / x)) ^ 2) * (multConv ψ g y) ^ 2) := by
  intro f₀ ψ f₁ μY₀ μY₁
  have hf₀_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hf₀_one
  have hf₁_meas : Measurable f₁ := hf₀_meas.add (measurable_perturbation x ω c_amp s)
  have hf₁_nn : ∀ u, 0 ≤ f₁ u := fun u ↦ by
    dsimp only [f₁]; linarith [(abs_le.mp (h_half u)).1, hf₀_nn u]
  have hf₁_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hf₁_one
  have hg_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hg_one
  have hmc0_meas : Measurable (multConv f₀ g) := measurable_multConv hf₀_meas hg_meas
  have hmc1_meas : Measurable (multConv f₁ g) := measurable_multConv hf₁_meas hg_meas
  have hmc0_nn : ∀ y, 0 ≤ multConv f₀ g y := fun y ↦ by
    rw [multConv_apply]
    exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (mul_nonneg (hf₀_nn t) (hg_nn (y / t))) (inv_nonneg.mpr ht.le)
  have hmc1_nn : ∀ y, 0 ≤ multConv f₁ g y := fun y ↦ by
    rw [multConv_apply]
    exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (mul_nonneg (hf₁_nn t) (hg_nn (y / t))) (inv_nonneg.mpr ht.le)
  have hmc0_one : (∫ y in Set.Ioi (0 : ℝ), multConv f₀ g y) = 1 :=
    integral_multConv_eq_one hf₀_intOn hg_intOn hf₀_one hg_one
  have hmc1_one : (∫ y in Set.Ioi (0 : ℝ), multConv f₁ g y) = 1 :=
    integral_multConv_eq_one hf₁_intOn hg_intOn hf₁_one hg_one
  have hP0 : IsProbabilityMeasure μY₀ := isProbabilityMeasure_withDensity_Ioi hmc0_nn hmc0_one
  have hP1 : IsProbabilityMeasure μY₁ := isProbabilityMeasure_withDensity_Ioi hmc1_nn hmc1_one
  let r_dens : ℝ → ℝ≥0∞ := fun y ↦
    if 0 < multConv f₀ g y then ENNReal.ofReal (multConv f₁ g y / multConv f₀ g y) else 0
  have hr_meas : Measurable r_dens :=
    Measurable.ite (measurableSet_lt measurable_const hmc0_meas)
      (hmc1_meas.div hmc0_meas).ennreal_ofReal measurable_const
  have hmc0_pos_on : ∀ y : ℝ, 0 < y → 0 < multConv f₀ g y := fun y hy ↦
    lt_of_lt_of_le (mul_pos hcf0_pos (inv_pos.mpr (mul_pos hy (by positivity)))) (hconv_low y hy)
  have h_wd_eq : μY₁ = μY₀.withDensity r_dens := by
    rw [show μY₀.withDensity r_dens =
        (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          (fun y ↦ ENNReal.ofReal (multConv f₀ g y) * r_dens y) from
      (withDensity_mul (volume.restrict (Set.Ioi (0 : ℝ))) hmc0_meas.ennreal_ofReal hr_meas).symm]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hp := hmc0_pos_on y hy
    dsimp only [r_dens]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
      ← ENNReal.ofReal_mul (hmc0_nn y), mul_div_cancel₀ _ hp.ne']
  have h_ac : μY₁ ≪ μY₀ := h_wd_eq ▸ withDensity_absolutelyContinuous μY₀ r_dens
  have h_rn : μY₁.rnDeriv μY₀ =ᵐ[μY₀] r_dens := by
    rw [h_wd_eq]; exact Measure.rnDeriv_withDensity μY₀ hr_meas
  have h_chi_eq : chiSqDiv μY₁ μY₀ =
      ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal ((multConv ψ g y) ^ 2 / multConv f₀ g y) := by
    rw [chiSqDiv_of_ac h_ac]
    have h1 : (∫⁻ y, ENNReal.ofReal (((μY₁.rnDeriv μY₀ y).toReal - 1) ^ 2) ∂μY₀) =
        ∫⁻ y, ENNReal.ofReal (((r_dens y).toReal - 1) ^ 2) ∂μY₀ :=
      lintegral_congr_ae (h_rn.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [h1]
    dsimp only [μY₀]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hmc0_meas.ennreal_ofReal.aemeasurable
      (((hr_meas.ennreal_toReal.sub_const 1).pow_const 2).ennreal_ofReal).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hp := hmc0_pos_on y hy
    have hr_y : r_dens y = ENNReal.ofReal (multConv f₁ g y / multConv f₀ g y) := by
      dsimp only [r_dens]; exact ite_eq_left_iff.mpr (fun h ↦ absurd hp h)
    have hr_toReal : (r_dens y).toReal = multConv f₁ g y / multConv f₀ g y := by
      rw [hr_y, ENNReal.toReal_ofReal (div_nonneg (hmc1_nn y) hp.le)]
    have hsplit : multConv f₁ g y = multConv f₀ g y + multConv ψ g y :=
      multConv_add_perturbation_eq h_mul hf₀_meas hf₀_nn hg_meas hg_nn hg_one h_half hy
    have hsub : (r_dens y).toReal - 1 = multConv ψ g y / multConv f₀ g y := by
      rw [hr_toReal, hsplit]; field_simp [hp.ne']; ring
    simp only [Pi.mul_apply]
    rw [hsub, ← ENNReal.ofReal_mul (hmc0_nn y)]
    congr 1; field_simp [hp.ne']
  refine ⟨hP0, hP1, ?_⟩
  have hm_meas : Measurable (fun y : ℝ ↦
      ENNReal.ofReal (y * (1 + (Real.log (y / x)) ^ 2) * (multConv ψ g y) ^ 2)) := by
    simpa only [Pi.mul_apply, id_eq] using
      ((measurable_id.mul ((measurable_id.div_const x).log.pow_const 2 |>.const_add 1)).mul
        ((measurable_multConv (measurable_perturbation x ω c_amp s) hg_meas).pow_const
          2)).ennreal_ofReal
  rw [h_chi_eq]
  conv_rhs => rw [← lintegral_const_mul _ hm_meas]
  refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun y (hy : 0 < y) ↦ ?_)
  have hden_pos : 0 < c_f0 * (y * (1 + (Real.log (y / x)) ^ 2))⁻¹ :=
    mul_pos hcf0_pos (inv_pos.mpr (mul_pos hy (by positivity)))
  have hle : (multConv ψ g y) ^ 2 / multConv f₀ g y ≤
      c_f0⁻¹ * (y * (1 + (Real.log (y / x)) ^ 2) * (multConv ψ g y) ^ 2) := by
    calc (multConv ψ g y) ^ 2 / multConv f₀ g y
        ≤ (multConv ψ g y) ^ 2 / (c_f0 * (y * (1 + (Real.log (y / x)) ^ 2))⁻¹) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (hconv_low y hy)
      _ = c_f0⁻¹ * (y * (1 + (Real.log (y / x)) ^ 2) * (multConv ψ g y) ^ 2) := by
          field_simp [hcf0_pos.ne', hy.ne']
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hcf0_pos.le)]
  exact ENNReal.ofReal_le_ofReal hle

end ChiSqReduction

/-! ### 2. Log-Coordinate Parseval and Integration-by-Parts Estimate -/

section FourierParsevalIBP

lemma exists_deriv_bumpPhi_bound :
    ∃ M_b' : ℝ, 0 ≤ M_b' ∧ ∀ q : ℝ, |deriv bumpPhi q| ≤ M_b' := by
  have hcont : Continuous (deriv bumpPhi) := contDiff_bumpPhi.continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Set.Icc (-2 : ℝ) 2))
  refine ⟨max B 0, le_max_right _ _, fun q ↦ ?_⟩
  by_cases hq : q ∈ Set.Icc (-2 : ℝ) 2
  · exact (hB q hq).trans (le_max_left _ _)
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hq
    have hq2 : 2 < |q| := by
      rcases hq with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [deriv_bumpPhi_eq_zero_of_two_lt_abs hq2, abs_zero]
    exact le_max_right _ _

private lemma fourier_inv_two_pi_eq {M : ℝ → ℂ} (u : ℝ) :
    𝓕⁻ (fun ξ : ℝ ↦ M (2 * Real.pi * ξ)) u =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ p : ℝ, Complex.exp (-I * (p : ℂ) * ((-u : ℝ) : ℂ)) * M p := by
  let F : ℝ → ℂ := fun p ↦ Complex.exp (-I * (p : ℂ) * ((-u : ℝ) : ℂ)) * M p
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  have hcomp : (∫ ξ : ℝ, F (2 * Real.pi * ξ)) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, F p := by
    have h := Measure.integral_comp_mul_left F (2 * Real.pi)
    rw [abs_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi), Complex.real_smul,
      Complex.ofReal_inv] at h
    push_cast at h
    exact h
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq', ← hcomp]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only [F]
  rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  congr 2; push_cast; ring

private lemma integrable_log_pullback_weighted_sq_perturbation
    {g : ℝ → ℝ} {κ c C D x ω c_amp s M_b' : ℝ}
    (hB1 : AssumptionB1 g κ c C D) (hx : 0 < x) (hω : 1 ≤ ω) (hc_pos : 0 < c_amp)
    (hMb' : 0 ≤ M_b') (hMb'_le : ∀ q : ℝ, |deriv bumpPhi q| ≤ M_b') :
    let ψ := perturbation x ω c_amp s
    let H : ℝ → ℝ := fun u ↦ x * Real.exp (-u) * multConv ψ g (x * Real.exp (-u))
    let C_F : ℝ := 2 * C ^ 2 / Real.pi + 2 * (M_b' * C + D) ^ 2 / Real.pi
    Integrable (fun u : ℝ ↦ (1 + u ^ 2) * (H u) ^ 2) volume ∧
      (∫ u : ℝ, (1 + u ^ 2) * (H u) ^ 2) ≤
        C_F * c_amp ^ 2 * ω ^ (-(1 + 2 * κ + 2 * s)) := by
  intro ψ H C_F
  have hω_pos : 0 < ω := lt_of_lt_of_le zero_lt_one hω
  have hC_pos : 0 < C := lt_of_lt_of_le hB1.hc hB1.hcC
  have hg_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hB1.hg_int_one
  let H_ψ : ℝ → ℝ := fun w ↦ c_amp * ω ^ (-s) * phiZero (-ω * w)
  let F_g : ℝ → ℝ := fun v ↦ Real.exp (-v) * g (Real.exp (-v))
  have hHψ_int : Integrable H_ψ volume :=
    (phiZero_integrable.comp_mul_left' (neg_ne_zero.mpr hω_pos.ne')).const_mul _
  have hFg_int : Integrable F_g volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ t⁻¹ • (t * g t)) (Set.Ioi 0) volume :=
      hg_intOn.congr_fun (fun t (ht : 0 < t) ↦ by rw [smul_eq_mul, inv_mul_cancel_left₀ ht.ne'])
        measurableSet_Ioi
    exact (integrableOn_Ioi_inv_smul_iff_integrable_exp_neg (fun t ↦ t * g t)).mp h1
  have hH_conv : ∀ u : ℝ, H u = (H_ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F_g) u := by
    intro u
    let y : ℝ := x * Real.exp (-u)
    have hy_pos : 0 < y := mul_pos hx (Real.exp_pos (-u))
    have h_swap : multConv ψ g y = ∫ t in Set.Ioi (0 : ℝ), t⁻¹ • (ψ (y / t) * g t) := by
      rw [multConv_apply,
        show (fun t : ℝ ↦ ψ t * g (y / t) * t⁻¹) = fun t : ℝ ↦ t⁻¹ • (ψ t * g (y / t)) from
          funext fun t ↦ by rw [smul_eq_mul]; ring,
        show (∫ t in Set.Ioi (0 : ℝ), t⁻¹ • (ψ t * g (y / t))) =
          ∫ t in Set.Ioi (0 : ℝ), t⁻¹ • (ψ (y / (y / t)) * g (y / t)) from
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
            rw [div_div_cancel₀ hy_pos.ne'],
        integral_Ioi_inv_smul_div hy_pos (fun z ↦ ψ (y / z) * g z)]
    calc H u = y * ∫ t in Set.Ioi (0 : ℝ), t⁻¹ • (ψ (y / t) * g t) := by
            dsimp only [H, y]; rw [h_swap]
      _ = ∫ t in Set.Ioi (0 : ℝ), t⁻¹ • (y * ψ (y / t) * g t) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [smul_eq_mul, smul_eq_mul]; ring
      _ = ∫ v : ℝ, y * ψ (y / Real.exp (-v)) * g (Real.exp (-v)) :=
          integral_Ioi_inv_smul_eq_integral_exp_neg (fun t ↦ y * ψ (y / t) * g t)
      _ = ∫ v : ℝ, H_ψ (u - v) * F_g v := by
          refine integral_congr_ae (.of_forall fun v ↦ ?_)
          have hy_exp_pos : 0 < y / Real.exp (-v) := div_pos hy_pos (Real.exp_pos (-v))
          have hdiv_eq : y / Real.exp (-v) = x * Real.exp (-(u - v)) := by
            dsimp only [y]; rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
          have hlog_eq : Real.log ((y / Real.exp (-v)) / x) = -(u - v) := by
            rw [hdiv_eq, mul_div_cancel_left₀ _ hx.ne', Real.log_exp]
          have hmul_inv : y * (y / Real.exp (-v))⁻¹ = Real.exp (-v) := by
            field_simp [hy_pos.ne', (Real.exp_pos (-v)).ne']
          dsimp only [ψ, H_ψ, F_g]
          rw [perturbation_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hy_exp_pos h), hlog_eq]
          calc y * (c_amp * ω ^ (-s) * (y / Real.exp (-v))⁻¹ *
                phiZero (ω * -(u - v))) * g (Real.exp (-v))
              = c_amp * ω ^ (-s) * (y * (y / Real.exp (-v))⁻¹) *
                  phiZero (-ω * (u - v)) * g (Real.exp (-v)) := by ring_nf
            _ = (c_amp * ω ^ (-s) * phiZero (-ω * (u - v))) *
                  (Real.exp (-v) * g (Real.exp (-v))) := by rw [hmul_inv]; ring
      _ = (H_ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F_g) u := by
          rw [convolution_eq_swap]
          refine integral_congr_ae (.of_forall fun v ↦ ?_)
          simp
  have hH_int : Integrable H volume := by
    rw [show H = H_ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F_g from funext hH_conv]
    exact hHψ_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hFg_int
  let HC : ℝ → ℂ := fun u ↦ (H u : ℂ)
  let H_ψC : ℝ → ℂ := fun w ↦ (H_ψ w : ℂ)
  let F_gC : ℝ → ℂ := fun v ↦ (F_g v : ℂ)
  have hHC_int : Integrable HC volume := Complex.ofRealCLM.integrable_comp hH_int
  have hHψC_int : Integrable H_ψC volume := Complex.ofRealCLM.integrable_comp hHψ_int
  have hFgC_int : Integrable F_gC volume := Complex.ofRealCLM.integrable_comp hFg_int
  have hHC_conv : HC = H_ψC ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] F_gC := by
    ext u
    dsimp only [HC]
    rw [hH_conv u, convolution_eq_swap, convolution_eq_swap]
    simp only [ContinuousLinearMap.mul_apply', ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    simp [H_ψC, F_gC]
  have hF_Fg : ∀ p : ℝ, 𝓕 F_gC (p / (2 * Real.pi)) = mellinOne g p := fun p ↦ by
    rw [Real.fourier_eq', mellinOne_eq_integral]
    have h_ioi : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((p : ℂ) * I) * (g t : ℂ)) =
        ∫ t in Set.Ioi (0 : ℝ),
          t⁻¹ • ((t : ℂ) * (t : ℂ) ^ ((p : ℂ) * I) * (g t : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'), one_mul]
    rw [h_ioi, integral_Ioi_inv_smul_eq_integral_exp_neg]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    have hv_pos : 0 < Real.exp (-v) := Real.exp_pos (-v)
    have hcpow : ((Real.exp (-v) : ℝ) : ℂ) ^ ((p : ℂ) * I) =
        Complex.exp (-I * (p : ℂ) * (v : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv_pos.ne'),
        ← Complex.ofReal_log hv_pos.le, Real.log_exp]
      congr 1; push_cast; ring
    have hexp : Complex.exp (↑(-2 * Real.pi * inner ℝ v (p / (2 * Real.pi))) * I) =
        Complex.exp (-I * (p : ℂ) * (v : ℂ)) := by
      rw [RCLike.inner_apply, conj_trivial]
      congr 1; push_cast; field_simp [Real.pi_ne_zero]
    dsimp only [F_gC, F_g]
    rw [smul_eq_mul, hexp, hcpow]; push_cast; ring
  have hF_Hψ : ∀ p : ℝ,
      𝓕 H_ψC (p / (2 * Real.pi)) =
        ((c_amp * ω ^ (-s - 1) * bumpPhi (p / ω) : ℝ) : ℂ) := fun p ↦ by
    rw [Real.fourier_eq']
    have heq_w : (fun w : ℝ ↦
          Complex.exp (↑(-2 * Real.pi * inner ℝ w (p / (2 * Real.pi))) * I) • H_ψC w) =
        fun w : ℝ ↦ ((c_amp * ω ^ (-s) : ℝ) : ℂ) *
          (Complex.exp (I * ((p / ω : ℝ) : ℂ) * ((-ω * w : ℝ) : ℂ)) *
            (phiZero (-ω * w) : ℂ)) := by
      ext w
      rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      have hexp : Complex.exp (↑(-2 * Real.pi * (p / (2 * Real.pi) * w)) * I) =
          Complex.exp (I * ((p / ω : ℝ) : ℂ) * ((-ω * w : ℝ) : ℂ)) := by
        congr 1; push_cast; field_simp [Real.pi_ne_zero, hω_pos.ne']
      dsimp only [H_ψC, H_ψ]
      rw [hexp]; push_cast; ring
    rw [heq_w, integral_const_mul,
      Measure.integral_comp_mul_left
        (fun v : ℝ ↦ Complex.exp (I * ((p / ω : ℝ) : ℂ) * (v : ℂ)) * (phiZero v : ℂ)) (-ω),
      fourier_phiZero_eq_bumpPhi (p / ω),
      abs_inv, abs_of_neg (neg_lt_zero.mpr hω_pos), neg_neg, Complex.real_smul]
    have hpow : ω ^ (-s) * ω⁻¹ = ω ^ (-s - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hω_pos]; ring_nf
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc c_amp, hpow]
  let M : ℝ → ℂ := fun p ↦
    ((c_amp * ω ^ (-s - 1) * bumpPhi (p / ω) : ℝ) : ℂ) * mellinOne g p
  have hF_HC : ∀ ξ : ℝ, 𝓕 HC ξ = M (2 * Real.pi * ξ) := fun ξ ↦ by
    rw [hHC_conv, Real.fourier_mul_convolution_eq hHψC_int hFgC_int ξ]
    have h1 := hF_Hψ (2 * Real.pi * ξ)
    have h2 := hF_Fg (2 * Real.pi * ξ)
    have hpi_cancel : 2 * Real.pi * ξ / (2 * Real.pi) = ξ := by field_simp [Real.pi_ne_zero]
    rw [hpi_cancel] at h1 h2
    rw [h1, h2]
  have hM_zero_low : ∀ p : ℝ, |p| ≤ ω → M p = 0 := fun p hp ↦ by
    have hq : |p / ω| ≤ 1 := by
      rw [abs_div, abs_of_pos hω_pos]
      exact (div_le_one hω_pos).mpr hp
    simp only [M, bumpPhi_eq_zero_of_abs_le_one hq, mul_zero, Complex.ofReal_zero, zero_mul]
  have hM_zero_high : ∀ p : ℝ, 2 * ω ≤ |p| → M p = 0 := fun p hp ↦ by
    have hq : 2 ≤ |p / ω| := by
      rw [abs_div, abs_of_pos hω_pos]
      exact (le_div_iff₀ hω_pos).mpr hp
    simp only [M, bumpPhi_eq_zero_of_two_le_abs hq, mul_zero, Complex.ofReal_zero, zero_mul]
  have hM_cont : Continuous M :=
    (Complex.continuous_ofReal.comp (continuous_const.mul
      (contDiff_bumpPhi.continuous.comp (continuous_id.div_const ω)))).mul
      hB1.hg_diff.continuous
  have hM_bound : ∀ p : ℝ, ‖M p‖ ≤ C * c_amp * ω ^ (-s - κ - 1) := fun p ↦ by
    by_cases hp : |p| ≤ ω
    · rw [hM_zero_low p hp, norm_zero]; positivity
    · push Not at hp
      have h1p : ω ≤ 1 + |p| := by linarith
      have hg_le : ‖mellinOne g p‖ ≤ C * ω ^ (-κ) :=
        (hB1.hg_upper p).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hω_pos h1p (neg_nonpos.mpr hB1.hκ.le)) hC_pos.le)
      have hbp_le : |bumpPhi (p / ω)| ≤ 1 := by
        rw [abs_of_nonneg (bumpPhi_nonneg _)]; exact bumpPhi_le_one _
      dsimp only [M]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (mul_pos hc_pos (Real.rpow_pos_of_pos hω_pos _))]
      calc c_amp * ω ^ (-s - 1) * |bumpPhi (p / ω)| * ‖mellinOne g p‖
          ≤ c_amp * ω ^ (-s - 1) * 1 * (C * ω ^ (-κ)) := by gcongr
        _ = C * c_amp * (ω ^ (-s - 1) * ω ^ (-κ)) := by ring
        _ = C * c_amp * ω ^ (-s - κ - 1) := by
            rw [← Real.rpow_add hω_pos]; ring_nf
  have hM_supp : ∀ p : ℝ, p ∉ Set.Icc (-2 * ω) (2 * ω) → M p = 0 := fun p hp ↦ by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hp
    refine hM_zero_high p ?_
    rcases hp with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hM_ind : M = Set.indicator (Set.Icc (-2 * ω) (2 * ω)) M := by
    ext p; by_cases hp : p ∈ Set.Icc (-2 * ω) (2 * ω)
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp, hM_supp p hp]
  have hM_int : Integrable M volume := by
    rw [hM_ind]
    exact (hM_cont.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator
      measurableSet_Icc
  have hM_L2 : MemLp M 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hM_int.aestronglyMeasurable).mpr ?_
    have h_ind : (fun p : ℝ ↦ ‖M p‖ ^ 2) =
        Set.indicator (Set.Icc (-2 * ω) (2 * ω)) (fun p ↦ ‖M p‖ ^ 2) := by
      ext p; by_cases hp : p ∈ Set.Icc (-2 * ω) (2 * ω)
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp, hM_supp p hp, norm_zero, zero_pow two_ne_zero]
    rw [h_ind]
    exact ((hM_cont.norm.pow 2).continuousOn.integrableOn_compact
      isCompact_Icc).integrable_indicator measurableSet_Icc
  have hFHC_int : Integrable (𝓕 HC) volume := by
    rw [show 𝓕 HC = fun ξ : ℝ ↦ M (2 * Real.pi * ξ) from funext hF_HC]
    exact hM_int.comp_mul_left' (by positivity)
  let I_M : ℝ → ℂ := fun u ↦
    (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) * M p
  have hHC_ae : (fun u : ℝ ↦ (H u : ℂ)) =ᵐ[volume] fun u : ℝ ↦ I_M (-u) := by
    filter_upwards [hHC_int.ae_eq_fourierInv_fourier hFHC_int] with u hu
    dsimp only [HC] at hu
    rw [hu, show 𝓕 HC = fun ξ : ℝ ↦ M (2 * Real.pi * ξ) from funext hF_HC,
      fourier_inv_two_pi_eq]
  have hIM_planch := plancherel_inv_two_pi_integral_norm_sq hM_int hM_L2
  have hH_sq_int : Integrable (fun u : ℝ ↦ (H u) ^ 2) volume := by
    have h_ae : (fun u : ℝ ↦ ‖I_M (-u)‖ ^ 2) =ᵐ[volume] fun u : ℝ ↦ (H u) ^ 2 :=
      hHC_ae.symm.mono fun u hu ↦ by
        dsimp only at hu ⊢
        rw [hu, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (hIM_planch.1.comp_neg).congr h_ae
  have hH_sq_bound : (∫ u : ℝ, (H u) ^ 2) ≤
      (2 * C ^ 2 / Real.pi) * c_amp ^ 2 * ω ^ (-(1 + 2 * κ + 2 * s)) := by
    have h_eq1 : (∫ u : ℝ, (H u) ^ 2) = ∫ u : ℝ, ‖I_M (-u)‖ ^ 2 :=
      integral_congr_ae (hHC_ae.mono fun u hu ↦ by
        dsimp only at hu ⊢
        rw [← hu, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have h_eq2 : (∫ u : ℝ, ‖I_M (-u)‖ ^ 2) = (2 * Real.pi)⁻¹ * ∫ p : ℝ, ‖M p‖ ^ 2 := by
      rw [integral_neg_eq_self (fun u : ℝ ↦ ‖I_M u‖ ^ 2) volume]; exact hIM_planch.2
    have hM_sq_bnd : (∫ p : ℝ, ‖M p‖ ^ 2) ≤
        4 * ω * (C * c_amp * ω ^ (-s - κ - 1)) ^ 2 := by
      have h_ind : (fun p : ℝ ↦ ‖M p‖ ^ 2) =
          Set.indicator (Set.Ioc (-2 * ω) (2 * ω)) (fun p ↦ ‖M p‖ ^ 2) := by
        ext p; by_cases hp : p ∈ Set.Ioc (-2 * ω) (2 * ω)
        · rw [Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hp]
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hp
          have hp2 : 2 * ω ≤ |p| := by
            rcases hp with h | h
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          simp [hM_zero_high p hp2]
      rw [h_ind, integral_indicator measurableSet_Ioc]
      refine (setIntegral_mono_on
        ((hM_cont.norm.pow 2).integrableOn_Ioc)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
        fun p _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hM_bound p) 2).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
      ring
    have h_rpow : ω * (ω ^ (-s - κ - 1)) ^ 2 = ω ^ (-(1 + 2 * κ + 2 * s)) := by
      rw [← Real.rpow_natCast (ω ^ (-s - κ - 1)) 2, ← Real.rpow_mul hω_pos.le,
        Nat.cast_ofNat]
      nth_rw 1 [← Real.rpow_one ω]
      rw [← Real.rpow_add hω_pos]
      congr 1; ring
    rw [h_eq1, h_eq2]
    calc (2 * Real.pi)⁻¹ * ∫ p : ℝ, ‖M p‖ ^ 2
        ≤ (2 * Real.pi)⁻¹ * (4 * ω * (C * c_amp * ω ^ (-s - κ - 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left hM_sq_bnd (by positivity)
      _ = (2 * C ^ 2 / Real.pi) * c_amp ^ 2 * (ω * (ω ^ (-s - κ - 1)) ^ 2) := by
          field_simp [Real.pi_ne_zero]; ring
      _ = (2 * C ^ 2 / Real.pi) * c_amp ^ 2 * ω ^ (-(1 + 2 * κ + 2 * s)) := by rw [h_rpow]
  let M' : ℝ → ℂ := fun p ↦
    ((c_amp * ω ^ (-s - 1) : ℝ) : ℂ) *
      (((ω⁻¹ * deriv bumpPhi (p / ω) : ℝ) : ℂ) * mellinOne g p +
        (bumpPhi (p / ω) : ℂ) * deriv (mellinOne g) p)
  have hM_hasDeriv : ∀ p : ℝ, HasDerivAt M (M' p) p := fun p ↦ by
    have h_div : HasDerivAt (fun q : ℝ ↦ q / ω) ω⁻¹ p := by
      simpa [one_div] using (hasDerivAt_id p).div_const ω
    have h_b : HasDerivAt (fun q : ℝ ↦ (bumpPhi (q / ω) : ℂ))
        ((ω⁻¹ * deriv bumpPhi (p / ω) : ℝ) : ℂ) p :=
      (((contDiff_bumpPhi.differentiable (by simp) (p / ω)).hasDerivAt.comp p
        h_div).ofReal_comp).congr_deriv (by rw [mul_comm])
    have h_mg : HasDerivAt (mellinOne g) (deriv (mellinOne g) p) p := (hB1.hg_diff p).hasDerivAt
    have h_eq_M : M = fun q : ℝ ↦
        ((c_amp * ω ^ (-s - 1) : ℝ) : ℂ) * ((bumpPhi (q / ω) : ℂ) * mellinOne g q) := by
      ext q; dsimp only [M]; push_cast; ring
    rw [h_eq_M]
    exact (h_b.mul h_mg).const_mul _
  have hderivM_eq : deriv M = M' := funext fun p ↦ (hM_hasDeriv p).deriv
  have hderivM_meas : Measurable (deriv M) := by
    rw [hderivM_eq]
    have h1 : Measurable (fun p : ℝ ↦ deriv bumpPhi (p / ω)) :=
      (contDiff_bumpPhi.continuous_deriv (by simp)).measurable.comp (measurable_id.div_const ω)
    have h2 : Measurable (fun p : ℝ ↦ bumpPhi (p / ω)) :=
      contDiff_bumpPhi.continuous.measurable.comp (measurable_id.div_const ω)
    have h3 : Measurable (mellinOne g) := hB1.hg_diff.continuous.measurable
    have h4 : Measurable (deriv (mellinOne g)) := measurable_deriv (mellinOne g)
    exact measurable_const.mul
      (((Complex.continuous_ofReal.measurable.comp (measurable_const.mul h1)).mul h3).add
        ((Complex.continuous_ofReal.measurable.comp h2).mul h4))
  have hderivM_zero_low : ∀ p : ℝ, |p| < ω → deriv M p = 0 := fun p hp ↦ by
    have hq_lt : |p / ω| < 1 := by
      rw [abs_div, abs_of_pos hω_pos]; exact (div_lt_one hω_pos).mpr hp
    rw [hderivM_eq]
    simp only [M', bumpPhi_eq_zero_of_abs_le_one hq_lt.le,
      deriv_bumpPhi_eq_zero_of_abs_lt_one hq_lt, mul_zero, Complex.ofReal_zero,
      zero_mul, add_zero]
  have hderivM_zero_high : ∀ p : ℝ, 2 * ω < |p| → deriv M p = 0 := fun p hp ↦ by
    have hq_gt : 2 < |p / ω| := by
      rw [abs_div, abs_of_pos hω_pos]; exact (lt_div_iff₀ hω_pos).mpr hp
    rw [hderivM_eq]
    simp only [M', bumpPhi_eq_zero_of_two_le_abs hq_gt.le,
      deriv_bumpPhi_eq_zero_of_two_lt_abs hq_gt, mul_zero, Complex.ofReal_zero,
      zero_mul, add_zero]
  have hderivM_supp : ∀ p : ℝ, p ∉ Set.Icc (-2 * ω) (2 * ω) → deriv M p = 0 := fun p hp ↦ by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hp
    refine hderivM_zero_high p ?_
    rcases hp with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  let K_d : ℝ := (M_b' * C + D) * c_amp * ω ^ (-s - κ - 2)
  have hKd_nn : 0 ≤ K_d := by have := hB1.hD; positivity
  have hderivM_bound : ∀ p : ℝ, ‖deriv M p‖ ≤ K_d := fun p ↦ by
    by_cases hp : |p| < ω
    · rw [hderivM_zero_low p hp, norm_zero]; exact hKd_nn
    · push Not at hp
      have h1p : ω ≤ 1 + |p| := by linarith
      have hg_le : ‖mellinOne g p‖ ≤ C * ω ^ (-κ) :=
        (hB1.hg_upper p).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hω_pos h1p (neg_nonpos.mpr hB1.hκ.le)) hC_pos.le)
      have hdg_le : ‖deriv (mellinOne g) p‖ ≤ D * ω ^ (-κ - 1) :=
        (hB1.hg_deriv p).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hω_pos h1p (by linarith [hB1.hκ])) hB1.hD.le)
      have hbp_le : |bumpPhi (p / ω)| ≤ 1 := by
        rw [abs_of_nonneg (bumpPhi_nonneg _)]; exact bumpPhi_le_one _
      rw [hderivM_eq]
      dsimp only [M']
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos hc_pos (Real.rpow_pos_of_pos hω_pos _))]
      have h_tri : ‖((ω⁻¹ * deriv bumpPhi (p / ω) : ℝ) : ℂ) * mellinOne g p +
            (bumpPhi (p / ω) : ℂ) * deriv (mellinOne g) p‖ ≤
          (M_b' * C + D) * ω ^ (-κ - 1) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos (inv_pos.mpr hω_pos), Complex.norm_real, Real.norm_eq_abs]
        have h_pow1 : ω⁻¹ * ω ^ (-κ) = ω ^ (-κ - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hω_pos]; ring_nf
        calc ω⁻¹ * |deriv bumpPhi (p / ω)| * ‖mellinOne g p‖ +
              |bumpPhi (p / ω)| * ‖deriv (mellinOne g) p‖
            ≤ ω⁻¹ * M_b' * (C * ω ^ (-κ)) + 1 * (D * ω ^ (-κ - 1)) := by
                gcongr; exact hMb'_le _
          _ = M_b' * C * (ω⁻¹ * ω ^ (-κ)) + D * ω ^ (-κ - 1) := by ring
          _ = (M_b' * C + D) * ω ^ (-κ - 1) := by rw [h_pow1]; ring
      calc c_amp * ω ^ (-s - 1) *
            ‖((ω⁻¹ * deriv bumpPhi (p / ω) : ℝ) : ℂ) * mellinOne g p +
              (bumpPhi (p / ω) : ℂ) * deriv (mellinOne g) p‖
          ≤ c_amp * ω ^ (-s - 1) * ((M_b' * C + D) * ω ^ (-κ - 1)) :=
            mul_le_mul_of_nonneg_left h_tri (by positivity)
        _ = (M_b' * C + D) * c_amp * (ω ^ (-s - 1) * ω ^ (-κ - 1)) := by ring
        _ = K_d := by
            dsimp only [K_d]; rw [← Real.rpow_add hω_pos]; ring_nf
  have hderivM_int : Integrable (deriv M) volume := by
    refine (IntegrableOn.integrable_indicator
      (integrableOn_const (C := K_d) (hs := (measure_Icc_lt_top (a := -2 * ω) (b := 2 * ω)).ne))
      measurableSet_Icc).mono'
      hderivM_meas.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Set.Icc (-2 * ω) (2 * ω)
    · rw [Set.indicator_of_mem hp]; exact hderivM_bound p
    · rw [Set.indicator_of_notMem hp, hderivM_supp p hp, norm_zero]
  have hderivM_L2 : MemLp (deriv M) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hderivM_int.aestronglyMeasurable).mpr ?_
    refine (IntegrableOn.integrable_indicator
      (integrableOn_const (C := K_d ^ 2)
        (hs := (measure_Icc_lt_top (a := -2 * ω) (b := 2 * ω)).ne))
      measurableSet_Icc).mono'
      (hderivM_meas.norm.pow_const 2).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hp : p ∈ Set.Icc (-2 * ω) (2 * ω)
    · rw [Set.indicator_of_mem hp]
      exact pow_le_pow_left₀ (norm_nonneg _) (hderivM_bound p) 2
    · rw [Set.indicator_of_notMem hp, hderivM_supp p hp, norm_zero, sq, mul_zero]
  let I_dM : ℝ → ℂ := fun u ↦
    (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) * deriv M p
  have hIdM_eq : ∀ u : ℝ, I_dM (-u) = -(I * (u : ℂ)) * I_M (-u) := fun u ↦ by
    let E_u : ℝ → ℂ := fun p ↦ Complex.exp (-I * (p : ℂ) * ((-u : ℝ) : ℂ))
    have hEu_cont : Continuous E_u := by fun_prop
    have hEu_deriv : ∀ p : ℝ, HasDerivAt E_u ((I * (u : ℂ)) * E_u p) p := fun p ↦ by
      have hlin : HasDerivAt (fun q : ℝ ↦ (I * (u : ℂ)) * (q : ℂ)) (I * (u : ℂ)) p := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := p)).const_mul (I * (u : ℂ))
      have h_eq : E_u = fun q : ℝ ↦ Complex.exp ((I * (u : ℂ)) * (q : ℂ)) := by
        ext q; dsimp only [E_u]; congr 1; push_cast; ring
      rw [h_eq]; exact hlin.cexp.congr_deriv (by ring)
    have h_supp_3 : ∀ h : ℝ → ℂ, (∀ p : ℝ, 2 * ω < |p| → h p = 0) →
        (∫ p : ℝ, E_u p * h p) = ∫ p in (-3 * ω)..(3 * ω), E_u p * h p := fun h hh ↦ by
      have hind : (fun p : ℝ ↦ E_u p * h p) =
          Set.indicator (Set.Ioc (-3 * ω) (3 * ω)) (fun p ↦ E_u p * h p) := by
        ext p; by_cases hp : p ∈ Set.Ioc (-3 * ω) (3 * ω)
        · rw [Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hp]
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hp
          have hp2 : 2 * ω < |p| := by
            rcases hp with h1 | h1
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          rw [hh p hp2, mul_zero]
      conv_lhs => rw [hind]
      rw [integral_indicator measurableSet_Ioc,
        intervalIntegral.integral_of_le (by linarith : -3 * ω ≤ 3 * ω)]
    have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -3 * ω) (b := 3 * ω) (fun p _ ↦ hEu_deriv p) (fun p _ ↦ hM_hasDeriv p)
      ((continuous_const.mul hEu_cont).intervalIntegrable _ _)
      (hderivM_eq ▸ hderivM_int).intervalIntegrable
    rw [hM_zero_high (3 * ω) (by rw [abs_of_pos (by linarith)]; linarith),
      hM_zero_high (-3 * ω) (by rw [abs_of_neg (by linarith)]; linarith),
      mul_zero, mul_zero, sub_self, zero_sub] at h_ibp
    have hL : (∫ p in (-3 * ω)..(3 * ω), ((I * (u : ℂ)) * E_u p) * M p) =
        (I * (u : ℂ)) * ∫ p in (-3 * ω)..(3 * ω), E_u p * M p := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun p _ ↦ by ring
    rw [hL, ← hderivM_eq] at h_ibp
    dsimp only [I_dM, I_M]
    rw [h_supp_3 (deriv M) hderivM_zero_high, h_ibp,
      ← h_supp_3 M (fun p hp ↦ hM_zero_high p hp.le)]
    ring
  have hIdM_planch := plancherel_inv_two_pi_integral_norm_sq hderivM_int hderivM_L2
  have h_u_sq_H : (fun u : ℝ ↦ ‖I_dM (-u)‖ ^ 2) =ᵐ[volume] fun u : ℝ ↦ u ^ 2 * (H u) ^ 2 := by
    filter_upwards [hHC_ae] with u hu
    rw [hIdM_eq u, show I_M (-u) = (H u : ℂ) from hu.symm, norm_mul, norm_neg, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
  have hu2H_int : Integrable (fun u : ℝ ↦ u ^ 2 * (H u) ^ 2) volume :=
    (hIdM_planch.1.comp_neg).congr h_u_sq_H
  have hu2H_bound : (∫ u : ℝ, u ^ 2 * (H u) ^ 2) ≤
      (2 * (M_b' * C + D) ^ 2 / Real.pi) * c_amp ^ 2 * ω ^ (-(1 + 2 * κ + 2 * s)) := by
    have h_eq1 : (∫ u : ℝ, u ^ 2 * (H u) ^ 2) = ∫ u : ℝ, ‖I_dM (-u)‖ ^ 2 :=
      (integral_congr_ae h_u_sq_H).symm
    have h_eq2 : (∫ u : ℝ, ‖I_dM (-u)‖ ^ 2) = (2 * Real.pi)⁻¹ * ∫ p : ℝ, ‖deriv M p‖ ^ 2 := by
      rw [integral_neg_eq_self (fun u : ℝ ↦ ‖I_dM u‖ ^ 2) volume]; exact hIdM_planch.2
    have hdM_sq_bnd : (∫ p : ℝ, ‖deriv M p‖ ^ 2) ≤ 4 * ω * K_d ^ 2 := by
      have h_ae : (fun p : ℝ ↦ ‖deriv M p‖ ^ 2) =ᵐ[volume]
          Set.indicator (Set.Ioc (-2 * ω) (2 * ω)) (fun p ↦ ‖deriv M p‖ ^ 2) := by
        have hne : ∀ᵐ p : ℝ ∂volume, p ≠ -2 * ω :=
          ae_iff.mpr (by rw [show {p : ℝ | ¬ p ≠ -2 * ω} = {-2 * ω} by ext; simp]; simp)
        filter_upwards [hne] with p hp_ne
        by_cases hp : p ∈ Set.Ioc (-2 * ω) (2 * ω)
        · rw [Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hp]
          have hp_ncc : p ∉ Set.Icc (-2 * ω) (2 * ω) := fun hmem ↦
            hp ⟨lt_of_le_of_ne hmem.1 (Ne.symm hp_ne), hmem.2⟩
          rw [hderivM_supp p hp_ncc, norm_zero, sq, mul_zero]
      rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioc]
      have hint_d2 :
          IntegrableOn (fun p : ℝ ↦ ‖deriv M p‖ ^ 2) (Set.Ioc (-2 * ω) (2 * ω)) volume :=
        (memLp_two_iff_integrable_sq_norm hderivM_int.aestronglyMeasurable).mp hderivM_L2
          |>.integrableOn
      refine (setIntegral_mono_on hint_d2 (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun p _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hderivM_bound p) 2).trans_eq
        ?_
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]; ring
    have h_rpow : ω * (ω ^ (-s - κ - 2)) ^ 2 ≤ ω ^ (-(1 + 2 * κ + 2 * s)) := by
      rw [← Real.rpow_natCast (ω ^ (-s - κ - 2)) 2, ← Real.rpow_mul hω_pos.le,
        Nat.cast_ofNat]
      nth_rw 1 [← Real.rpow_one ω]
      rw [← Real.rpow_add hω_pos]
      exact Real.rpow_le_rpow_of_exponent_le hω (by linarith)
    rw [h_eq1, h_eq2]
    calc (2 * Real.pi)⁻¹ * ∫ p : ℝ, ‖deriv M p‖ ^ 2
        ≤ (2 * Real.pi)⁻¹ * (4 * ω * K_d ^ 2) :=
          mul_le_mul_of_nonneg_left hdM_sq_bnd (by positivity)
      _ = (2 * (M_b' * C + D) ^ 2 / Real.pi) * c_amp ^ 2 * (ω * (ω ^ (-s - κ - 2)) ^ 2) := by
          dsimp only [K_d]; field_simp [Real.pi_ne_zero]; ring
      _ ≤ (2 * (M_b' * C + D) ^ 2 / Real.pi) * c_amp ^ 2 * ω ^ (-(1 + 2 * κ + 2 * s)) :=
          mul_le_mul_of_nonneg_left h_rpow (by positivity)
  have h_sum_int : Integrable (fun u : ℝ ↦ (1 + u ^ 2) * (H u) ^ 2) volume :=
    (hH_sq_int.add hu2H_int).congr (.of_forall fun u ↦ by dsimp only [Pi.add_apply]; ring)
  refine ⟨h_sum_int, ?_⟩
  rw [show (fun u : ℝ ↦ (1 + u ^ 2) * (H u) ^ 2) = fun u : ℝ ↦ (H u) ^ 2 + u ^ 2 * (H u) ^ 2 from
      funext fun u ↦ by ring,
    integral_add hH_sq_int hu2H_int]
  calc (∫ u : ℝ, (H u) ^ 2) + ∫ u : ℝ, u ^ 2 * (H u) ^ 2
      ≤ (2 * C ^ 2 / Real.pi) * c_amp ^ 2 * ω ^ (-(1 + 2 * κ + 2 * s)) +
          (2 * (M_b' * C + D) ^ 2 / Real.pi) * c_amp ^ 2 * ω ^ (-(1 + 2 * κ + 2 * s)) :=
        add_le_add hH_sq_bound hu2H_bound
    _ = C_F * c_amp ^ 2 * ω ^ (-(1 + 2 * κ + 2 * s)) := by dsimp only [C_F]; ring

lemma chiSqDiv_perturbation_bound {g : ℝ → ℝ} {κ c C D x r lam₀ c_f0 M₀ M_b' : ℝ}
    (hB1 : AssumptionB1 g κ c C D) (hx : 0 < x)
    (h_mul : ∀ u > 0, u * baseDensity x r lam₀ u ≤ M₀)
    (hf₀_meas : Measurable (baseDensity x r lam₀)) (hf₀_nn : ∀ u, 0 ≤ baseDensity x r lam₀ u)
    (hf₀_one : (∫ u in Set.Ioi (0 : ℝ), baseDensity x r lam₀ u) = 1)
    (hcf0_pos : 0 < c_f0)
    (hconv_low : ∀ y > 0,
      c_f0 * (y * (1 + (Real.log (y / x)) ^ 2))⁻¹ ≤ multConv (baseDensity x r lam₀) g y)
    (hMb' : 0 ≤ M_b') (hMb'_le : ∀ q : ℝ, |deriv bumpPhi q| ≤ M_b')
    {ω c_amp s : ℝ} (hω : 1 ≤ ω) (hc_pos : 0 < c_amp)
    (h_half : ∀ u : ℝ, |perturbation x ω c_amp s u| ≤ (1 / 2) * baseDensity x r lam₀ u)
    (hf₁_one : (∫ u in Set.Ioi (0 : ℝ),
      baseDensity x r lam₀ u + perturbation x ω c_amp s u) = 1) :
    let f₀ := baseDensity x r lam₀
    let f₁ : ℝ → ℝ := fun u ↦ f₀ u + perturbation x ω c_amp s u
    let μY₀ := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
      fun y ↦ ENNReal.ofReal (multConv f₀ g y)
    let μY₁ := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
      fun y ↦ ENNReal.ofReal (multConv f₁ g y)
    let C_chi : ℝ := c_f0⁻¹ * (2 * C ^ 2 / Real.pi + 2 * (M_b' * C + D) ^ 2 / Real.pi)
    0 < C_chi ∧ IsProbabilityMeasure μY₀ ∧ IsProbabilityMeasure μY₁ ∧
      chiSqDiv μY₁ μY₀ ≤ ENNReal.ofReal (C_chi * c_amp ^ 2 * ω ^ (-(1 + 2 * κ + 2 * s))) := by
  intro f₀ f₁ μY₀ μY₁ C_chi
  have hC_pos : 0 < C := lt_of_lt_of_le hB1.hc hB1.hcC
  have hCchi_pos : 0 < C_chi := by dsimp only [C_chi]; have := hB1.hD; positivity
  obtain ⟨hP0, hP1, hchi_lint⟩ := chiSqDiv_multConv_perturbation_le h_mul hf₀_meas hf₀_nn hf₀_one
    hB1.hg_meas hB1.hg_nonneg hB1.hg_int_one hcf0_pos hconv_low h_half hf₁_one
  let ψ := perturbation x ω c_amp s
  let H : ℝ → ℝ := fun u ↦ x * Real.exp (-u) * multConv ψ g (x * Real.exp (-u))
  obtain ⟨h_sum_int, h_sum_bnd⟩ := integrable_log_pullback_weighted_sq_perturbation
    hB1 hx hω hc_pos hMb' hMb'_le
  let Q : ℝ → ℝ := fun y ↦ (1 + (Real.log (y / x)) ^ 2) * (y * multConv ψ g y) ^ 2
  have hQ_exp : (fun u : ℝ ↦ Q (x * Real.exp (-u))) = fun u : ℝ ↦ (1 + u ^ 2) * (H u) ^ 2 := by
    ext u; dsimp only [Q, H]
    rw [mul_div_cancel_left₀ _ hx.ne', Real.log_exp, neg_sq]
  have hQ_int : IntegrableOn (fun y : ℝ ↦ y⁻¹ • Q y) (Set.Ioi 0) volume :=
    (integrableOn_Ioi_inv_smul_comp_mul_left_iff hx Q).mp
      ((integrableOn_Ioi_inv_smul_iff_integrable_exp_neg (fun y ↦ Q (x * y))).mpr
        (hQ_exp ▸ h_sum_int))
  have hQ_lint : (∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (y * (1 + (Real.log (y / x)) ^ 2) * (multConv ψ g y) ^ 2)) =
      ENNReal.ofReal (∫ u : ℝ, (1 + u ^ 2) * (H u) ^ 2) := by
    have hcongr : Set.EqOn
        (fun y : ℝ ↦ ENNReal.ofReal (y * (1 + (Real.log (y / x)) ^ 2) * (multConv ψ g y) ^ 2))
        (fun y : ℝ ↦ ENNReal.ofReal (y⁻¹ • Q y)) (Set.Ioi 0) := fun y (hy : 0 < y) ↦ by
      refine congrArg ENNReal.ofReal ?_
      dsimp only [Q]; rw [smul_eq_mul]; field_simp [hy.ne']
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hQ_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 0 < y) ↦ by
          dsimp only [Q]; rw [smul_eq_mul]; positivity),
      ← integral_Ioi_inv_smul_comp_mul_left hx Q,
      integral_Ioi_inv_smul_eq_integral_exp_neg (fun y ↦ Q (x * y)), hQ_exp]
  refine ⟨hCchi_pos, hP0, hP1, hchi_lint.trans ?_⟩
  rw [hQ_lint, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcf0_pos.le)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h_sum_bnd
    (inv_nonneg.mpr hcf0_pos.le)).trans_eq (by dsimp only [C_chi]; ring))

end FourierParsevalIBP


end Papers.arxiv_2403_13410
