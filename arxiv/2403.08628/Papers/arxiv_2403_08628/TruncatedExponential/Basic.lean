module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Barreto, Olivier Marchal, Julyan
   Arbel, "Optimal sub-Gaussian variance proxy for truncated Gaussian and exponential random
   variables", arXiv:2403.08628, https://arxiv.org/abs/2403.08628. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.OptimalVarianceProxy
public import TauCeti.Probability.Distributions.Exponential.Basic
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Density

/-!
# Truncated Exponential Distribution: Foundations for Optimal Variance Proxy

This module establishes the measure-theoretic foundations and analytic auxiliary functions for
truncated exponential distributions in `arXiv:2403.08628`.

## Main declarations

- `Papers.arxiv_2403_08628.truncatedExpMeasure`, `truncatedExpMeasure_def`:
  conditional exponential law `ProbabilityTheory.cond (expMeasure r) s`.
- `expMeasure_real_Ioo`, `isProbabilityMeasure_truncatedExpMeasure_Ioo`,
  `truncatedExpMeasure_Ioo_eq_withDensity`, `integrable_exp_mul_truncatedExpMeasure`,
  `mgf_id_truncatedExpMeasure`, `integral_id_truncatedExpMeasure_Ioo`,
  `variance_id_truncatedExpMeasure_Ioo`: finite-interval normalization, Lebesgue density,
  moment-generating function, mean, and variance on `(a, b)` for `0 ≤ a < b` and `r > 0`.
- `isProbabilityMeasure_truncatedExpMeasure_Ioi`,
  `optimalVarianceProxy_id_truncatedExpMeasure_Ioi`,
  `not_hasSubgaussianMGF_truncatedExpMeasure_Ioi`: non-sub-Gaussianity on half-lines `(a, +∞)`.
- `map_div_truncatedExpMeasure_Ioo`, `map_mul_truncatedExpMeasure_Ioo`,
  `optimalVarianceProxy_id_truncatedExpMeasure_Ioo_scaling`,
  `isStrictlySubgaussian_id_truncatedExpMeasure_Ioo_iff_scaling`: scaling reduction to rate `1`.
- `expoMean`, `expoVar`, `expoSInf`, `expoOptVP`: closed-form mean, variance, lower bound, and
  candidate optimal variance proxy for standardized truncation `(α, β)`.
- `expo_g`, `expo_G`, `expo_h`, `expo_P`, `expo_A`, `expo_B`, `expo_C`, `expo_Delta`: analytic
  functions governing the sub-Gaussian inequality, smoothness/derivatives of `expo_G` and `expo_h`,
  asymptotics, discriminant identity `expo_Delta_eq`, and critical-point identities at
  `s_c = √(expoOptVP α β)` and `θ_c = 2`.

## Source correspondence

Corresponds to Section 3 of `arXiv:2403.08628` (`content_main.tex`):
- Density, mean, variance, and scaling reduction (`λ^2 ‖X_T‖_vp^2 = ‖Y_T‖_vp^2`) on `(a, b)` and
  non-sub-Gaussianity for `b = +∞`.
- Auxiliary functions `g`, `G`, `s_inf`, `h`, `P`, `A`, `B`, `C`, `Δ` and critical-point
  identities at `θ_c = 2` and `‖Y_T‖_vp^2 = expoOptVP α β`.

## Formalization Notes

In the proof of the standard truncated exponential variance-proxy formula (`content_main.tex`,
Section 3), the displayed formula for the third derivative of `h` prints the prefactor
`exp (-(\theta - 1)(\beta - \alpha)) / (\beta - \alpha)` in place of
`(\beta - \alpha) * exp ((\theta - 1)(\beta - \alpha))` (both prefactors are strictly positive for
`\alpha < \beta`, so the sign analysis is unaffected). We formalize the exact third-derivative
identity in `expo_h_deriv_three`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2403_08628

/-! ### 1. Truncated Exponential Measure, Moments, Half-Lines, and Scaling -/

section MeasureTheory

/-- The truncated exponential measure obtained by conditioning `expMeasure r` on a set `s`. -/
noncomputable def truncatedExpMeasure (r : ℝ) (s : Set ℝ) : Measure ℝ :=
  ProbabilityTheory.cond (expMeasure r) s

/-- Definitional unfolding of `truncatedExpMeasure`. -/
theorem truncatedExpMeasure_def (r : ℝ) (s : Set ℝ) :
    truncatedExpMeasure r s = ProbabilityTheory.cond (expMeasure r) s :=
  rfl

/-- Mass of a finite interval `(a, b)` with `0 ≤ a < b` under `expMeasure r` for `r > 0`. -/
theorem expMeasure_real_Ioo {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    (expMeasure r).real (Ioo a b) = exp (-(r * a)) - exp (-(r * b)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hsub : Ici b ⊆ Ioi a := fun x hx ↦ lt_of_lt_of_le hab hx
  have hdiff : Ioi a \ Ici b = Ioo a b := by
    ext x
    simp only [Set.mem_sdiff, mem_Ioi, mem_Ici, mem_Ioo, not_le]
  have hIci : (expMeasure r).real (Ici b) = (expMeasure r).real (Ioi b) := by
    have hsplit : Ici b = Ioi b ∪ {b} := by
      ext x
      simp only [mem_Ici, mem_union, mem_Ioi, mem_singleton_iff]
      exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
    have hdisj : Disjoint (Ioi b) {b} :=
      disjoint_singleton_right.mpr (fun h ↦ lt_irrefl b (mem_Ioi.mp h))
    have hsb : (expMeasure r).real {b} = 0 := by simp [measureReal_def]
    rw [hsplit, measureReal_union hdisj (measurableSet_singleton b), hsb, add_zero]
  rw [← hdiff, measureReal_sdiff hsub measurableSet_Ici, hIci,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr a,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr b,
    ite_eq_left ha, ite_eq_left (ha.trans hab.le)]

/-- Positivity of the `expMeasure r`-mass of `(a, b)` for `0 < r` and `0 ≤ a < b`. -/
theorem expMeasure_real_Ioo_pos {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    0 < (expMeasure r).real (Ioo a b) := by
  rw [expMeasure_real_Ioo hr ha hab, sub_pos, exp_lt_exp]
  nlinarith

/-- Nonzero extended mass of `(a, b)` under `expMeasure r` for `0 < r` and `0 ≤ a < b`. -/
theorem expMeasure_Ioo_ne_zero {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    expMeasure r (Ioo a b) ≠ 0 := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  exact (measureReal_ne_zero_iff (measure_ne_top _ _)).mp (expMeasure_real_Ioo_pos hr ha hab).ne'

/-- Extended mass of `(a, b)` under `expMeasure r` for `0 < r` and `0 ≤ a < b`. -/
theorem expMeasure_Ioo {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    expMeasure r (Ioo a b) = ENNReal.ofReal (exp (-(r * a)) - exp (-(r * b))) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [← expMeasure_real_Ioo hr ha hab, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Conditioning `expMeasure r` on `(a, b)` yields a probability measure for `r > 0`,
`0 ≤ a < b`. -/
theorem isProbabilityMeasure_truncatedExpMeasure_Ioo {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    IsProbabilityMeasure (truncatedExpMeasure r (Ioo a b)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [truncatedExpMeasure_def]
  exact cond_isProbabilityMeasure (expMeasure_Ioo_ne_zero hr ha hab)

/-- Lebesgue density representation of `truncatedExpMeasure r (Ioo a b)` for `r > 0`,
`0 ≤ a < b`. -/
theorem truncatedExpMeasure_Ioo_eq_withDensity {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    truncatedExpMeasure r (Ioo a b) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        ((Ioo a b).indicator
          (fun t ↦ r * exp (-(r * t)) / (exp (-(r * a)) - exp (-(r * b)))) x)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hc : 0 < (expMeasure r).real (Ioo a b) := expMeasure_real_Ioo_pos hr ha hab
  have hmass : exp (-(r * a)) - exp (-(r * b)) = (expMeasure r).real (Ioo a b) :=
    (expMeasure_real_Ioo hr ha hab).symm
  have hpdf : (fun x ↦ ENNReal.ofReal ((Ioo a b).indicator
      (fun t ↦ r * exp (-(r * t)) / (exp (-(r * a)) - exp (-(r * b)))) x)) =
      (Ioo a b).indicator (ENNReal.ofReal ((expMeasure r).real (Ioo a b))⁻¹ •
        exponentialPDF r) := by
    ext x
    by_cases hx : x ∈ Ioo a b
    · have hx0 : 0 ≤ x := ha.trans hx.1.le
      rw [indicator_of_mem hx, indicator_of_mem hx, Pi.smul_apply, smul_eq_mul,
        exponentialPDF_of_nonneg hx0, hmass, div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
    · simp [hx]
  have hinv : ENNReal.ofReal ((expMeasure r).real (Ioo a b))⁻¹ =
      (expMeasure r (Ioo a b))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hc, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hmeas : Measurable (exponentialPDF r) :=
    (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [hpdf, withDensity_indicator measurableSet_Ioo, withDensity_smul _ hmeas, hinv,
    ← restrict_withDensity measurableSet_Ioo, ← TauCeti.Probability.expMeasure_eq_withDensity,
    truncatedExpMeasure_def, ProbabilityTheory.cond]

private lemma setIntegral_Ioo_eq_sub {a b : ℝ} (hab : a ≤ b) {F f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hF : ∀ x ∈ uIcc a b, HasDerivAt F (f x) x) :
    ∫ x in Ioo a b, f x = F b - F a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (hf.intervalIntegrable_of_Icc hab)

private lemma integral_truncatedExpMeasure_Ioo {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) (g : ℝ → ℝ) :
    ∫ x, g x ∂(truncatedExpMeasure r (Ioo a b)) =
      (∫ x in Ioo a b, r * exp (-(r * x)) * g x) /
        (exp (-(r * a)) - exp (-(r * b))) := by
  let Z := exp (-(r * a)) - exp (-(r * b))
  have hZ : 0 < Z := by
    simpa [Z, expMeasure_real_Ioo hr ha hab] using expMeasure_real_Ioo_pos hr ha hab
  let ρ : ℝ → ℝ := (Ioo a b).indicator (fun t ↦ r * exp (-(r * t)) / Z)
  have hρm : AEMeasurable ρ volume :=
    (((measurable_const.mul ((measurable_const.mul measurable_id).neg.exp)).div_const Z).indicator
      measurableSet_Ioo).aemeasurable
  have hρnn : 0 ≤ᵐ[volume] ρ := by
    refine ae_of_all _ fun x ↦ ?_
    by_cases hx : x ∈ Ioo a b
    · simp only [ρ, indicator_of_mem hx]
      positivity
    · simp [ρ, hx]
  rw [truncatedExpMeasure_Ioo_eq_withDensity hr ha hab,
    TauCeti.Probability.integral_withDensity_ofReal hρm hρnn]
  simp only [smul_eq_mul]
  have hind : (fun x ↦ ρ x * g x) =
      (Ioo a b).indicator (fun t ↦ (r * exp (-(r * t)) * g t) / Z) := by
    ext x
    by_cases hx : x ∈ Ioo a b
    · simp only [ρ, indicator_of_mem hx]
      ring
    · simp [ρ, hx]
  rw [hind, integral_indicator measurableSet_Ioo, integral_div]

/-- Every exponential function `x ↦ exp (θ * x)` is integrable with respect to
`truncatedExpMeasure r (Ioo a b)` for `r > 0`, `0 ≤ a < b`. -/
theorem integrable_exp_mul_truncatedExpMeasure {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) (θ : ℝ) :
    Integrable (fun x ↦ exp (θ * x)) (truncatedExpMeasure r (Ioo a b)) := by
  have _ : IsProbabilityMeasure (truncatedExpMeasure r (Ioo a b)) :=
    isProbabilityMeasure_truncatedExpMeasure_Ioo hr ha hab
  have hae : ∀ᵐ x ∂(truncatedExpMeasure r (Ioo a b)), x ∈ Ioo a b := by
    rw [truncatedExpMeasure_def]
    exact ae_cond_mem measurableSet_Ioo
  let C : ℝ := max (exp (θ * a)) (exp (θ * b))
  have hmeas : AEStronglyMeasurable (fun x ↦ exp (θ * x)) (truncatedExpMeasure r (Ioo a b)) :=
    (by fun_prop : Continuous (fun x ↦ exp (θ * x))).aestronglyMeasurable
  refine Integrable.of_bound hmeas C ?_
  filter_upwards [hae] with x hx
  rw [Real.norm_of_nonneg (exp_pos _).le]
  rcases le_or_gt 0 θ with hθ | hθ
  · exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2.le hθ)).trans (le_max_right _ _)
  · exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.1.le hθ.le)).trans (le_max_left _ _)

/-- The identity belongs to `Lᵖ` under `truncatedExpMeasure r (Ioo a b)` for all `p : ℝ≥0`. -/
theorem memLp_id_truncatedExpMeasure {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) (p : ℝ≥0) :
    MemLp id p (truncatedExpMeasure r (Ioo a b)) := by
  have _ : IsProbabilityMeasure (truncatedExpMeasure r (Ioo a b)) :=
    isProbabilityMeasure_truncatedExpMeasure_Ioo hr ha hab
  have hae : ∀ᵐ x ∂(truncatedExpMeasure r (Ioo a b)), x ∈ Ioo a b := by
    rw [truncatedExpMeasure_def]
    exact ae_cond_mem measurableSet_Ioo
  refine MemLp.of_bound aestronglyMeasurable_id (max |a| |b|) ?_
  filter_upwards [hae] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_le]
  have h1 : -max |a| |b| ≤ a := by
    have := neg_abs_le a
    linarith [le_max_left |a| |b|]
  have h2 : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
  exact ⟨h1.trans hx.1.le, hx.2.le.trans h2⟩

/-- Moment-generating function of `id` under `truncatedExpMeasure r (Ioo a b)` at `θ = r`. -/
theorem mgf_id_truncatedExpMeasure_eq {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    mgf id (truncatedExpMeasure r (Ioo a b)) r =
      r * (b - a) / (exp (-(r * a)) - exp (-(r * b))) := by
  rw [mgf, integral_truncatedExpMeasure_Ioo hr ha hab]
  have hfun : (fun x : ℝ ↦ r * exp (-(r * x)) * exp (r * id x)) = fun _ ↦ r := by
    ext x
    rw [id_eq, mul_assoc, ← exp_add]
    simp
  have hint : ∫ _ in Ioo a b, r = r * b - r * a :=
    setIntegral_Ioo_eq_sub hab.le continuousOn_const
      (fun x _ ↦ by simpa using (hasDerivAt_id x).const_mul r)
  rw [hfun, hint]
  ring

/-- Moment-generating function of `id` under `truncatedExpMeasure r (Ioo a b)` for `θ ≠ r`. -/
theorem mgf_id_truncatedExpMeasure_ne {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) {θ : ℝ} (hθ : θ ≠ r) :
    mgf id (truncatedExpMeasure r (Ioo a b)) θ =
      r * (exp ((θ - r) * b) - exp ((θ - r) * a)) /
        ((θ - r) * (exp (-(r * a)) - exp (-(r * b)))) := by
  rw [mgf, integral_truncatedExpMeasure_Ioo hr ha hab]
  have hθr : θ - r ≠ 0 := sub_ne_zero.mpr hθ
  have hfun : (fun x : ℝ ↦ r * exp (-(r * x)) * exp (θ * id x)) =
      fun x ↦ r * exp ((θ - r) * x) := by
    ext x
    rw [id_eq, mul_assoc, ← exp_add]
    congr 2
    ring
  have hcont : ContinuousOn (fun x : ℝ ↦ r * exp ((θ - r) * x)) (Icc a b) :=
    (by fun_prop : Continuous (fun x ↦ r * exp ((θ - r) * x))).continuousOn
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun t ↦ r / (θ - r) * exp ((θ - r) * t))
      (r * exp ((θ - r) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ exp ((θ - r) * t)) ((θ - r) * exp ((θ - r) * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (θ - r)).exp
    convert h1.const_mul (r / (θ - r)) using 1
    field_simp [hθr]
  rw [hfun, setIntegral_Ioo_eq_sub hab.le hcont hderiv]
  field_simp [hθr]

/-- Moment-generating function of `id` under `truncatedExpMeasure r (Ioo a b)` for all `θ : ℝ`. -/
theorem mgf_id_truncatedExpMeasure {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) (θ : ℝ) :
    mgf id (truncatedExpMeasure r (Ioo a b)) θ =
      if θ = r then r * (b - a) / (exp (-(r * a)) - exp (-(r * b)))
      else r * (exp ((θ - r) * b) - exp ((θ - r) * a)) /
        ((θ - r) * (exp (-(r * a)) - exp (-(r * b)))) := by
  split_ifs with h
  · subst h
    exact mgf_id_truncatedExpMeasure_eq hr ha hab
  · exact mgf_id_truncatedExpMeasure_ne hr ha hab h

/-- Exact mean of `truncatedExpMeasure r (Ioo a b)` (negative-exponent form). -/
theorem integral_id_truncatedExpMeasure_Ioo {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    ∫ x, x ∂(truncatedExpMeasure r (Ioo a b)) =
      1 / r + (a * exp (-(r * a)) - b * exp (-(r * b))) /
        (exp (-(r * a)) - exp (-(r * b))) := by
  have hD : exp (-(r * a)) - exp (-(r * b)) ≠ 0 := by
    simpa [expMeasure_real_Ioo hr ha hab] using (expMeasure_real_Ioo_pos hr ha hab).ne'
  rw [integral_truncatedExpMeasure_Ioo hr ha hab]
  have hfun : (fun x : ℝ ↦ r * exp (-(r * x)) * x) = fun x ↦ x * r * exp (-(r * x)) := by
    ext x
    ring
  have hcont : ContinuousOn (fun x : ℝ ↦ x * r * exp (-(r * x))) (Icc a b) :=
    (by fun_prop : Continuous (fun x ↦ x * r * exp (-(r * x)))).continuousOn
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t ↦ -(t + 1 / r) * exp (-(r * t))) (x * r * exp (-(r * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t + 1 / r)) (-1) x :=
      ((hasDerivAt_id x).add_const (1 / r)).neg
    have h2 : HasDerivAt (fun t : ℝ ↦ exp (-(r * t))) (-r * exp (-(r * x))) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul r).neg.exp
    convert h1.mul h2 using 1
    field_simp [hr.ne']
    ring
  rw [hfun, setIntegral_Ioo_eq_sub hab.le hcont hderiv]
  generalize exp (-(r * a)) = Ea at hD ⊢
  generalize exp (-(r * b)) = Eb at hD ⊢
  field_simp [hr.ne', hD]
  ring

/-- Exact mean of `truncatedExpMeasure r (Ioo a b)` (positive-exponent form). -/
theorem integral_id_truncatedExpMeasure_Ioo_eq {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    ∫ x, x ∂(truncatedExpMeasure r (Ioo a b)) =
      1 / r + (b * exp (r * a) - a * exp (r * b)) / (exp (r * a) - exp (r * b)) := by
  rw [integral_id_truncatedExpMeasure_Ioo hr ha hab]
  have hD1 : exp (-(r * a)) - exp (-(r * b)) ≠ 0 := by
    simpa [expMeasure_real_Ioo hr ha hab] using (expMeasure_real_Ioo_pos hr ha hab).ne'
  have hD2 : exp (r * a) - exp (r * b) ≠ 0 :=
    sub_ne_zero.mpr (exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hr)).ne
  have hD2' : exp (r * b) - exp (r * a) ≠ 0 :=
    sub_ne_zero.mpr (exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hr)).ne'
  have hae : exp (-(r * a)) = (exp (r * a))⁻¹ := exp_neg _
  have hbe : exp (-(r * b)) = (exp (r * b))⁻¹ := exp_neg _
  have hA : exp (r * a) ≠ 0 := exp_ne_zero _
  have hB : exp (r * b) ≠ 0 := exp_ne_zero _
  rw [hae, hbe] at hD1 ⊢
  generalize exp (r * a) = A at hD1 hD2 hD2' hA ⊢
  generalize exp (r * b) = B at hD1 hD2 hD2' hB ⊢
  field_simp [hr.ne', hD1, hD2, hD2', hA, hB]
  ring

/-- Exact variance of `truncatedExpMeasure r (Ioo a b)`. -/
theorem variance_id_truncatedExpMeasure_Ioo {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    Var[id; truncatedExpMeasure r (Ioo a b)] =
      1 / r ^ 2 - (b - a) ^ 2 * exp (r * (a + b)) / (exp (r * b) - exp (r * a)) ^ 2 := by
  have _ : IsProbabilityMeasure (truncatedExpMeasure r (Ioo a b)) :=
    isProbabilityMeasure_truncatedExpMeasure_Ioo hr ha hab
  have hmem : MemLp id 2 (truncatedExpMeasure r (Ioo a b)) :=
    memLp_id_truncatedExpMeasure hr ha hab 2
  rw [variance_eq_sub hmem]
  simp only [id_eq, Pi.pow_apply]
  have hsq : ∫ x, x ^ 2 ∂(truncatedExpMeasure r (Ioo a b)) =
      ((a ^ 2 + 2 * a / r + 2 / r ^ 2) * exp (-(r * a)) -
        (b ^ 2 + 2 * b / r + 2 / r ^ 2) * exp (-(r * b))) /
        (exp (-(r * a)) - exp (-(r * b))) := by
    rw [integral_truncatedExpMeasure_Ioo hr ha hab]
    have hfun : (fun x : ℝ ↦ r * exp (-(r * x)) * x ^ 2) =
        fun x ↦ r * x ^ 2 * exp (-(r * x)) := by ext x; ring
    have hcont : ContinuousOn (fun x : ℝ ↦ r * x ^ 2 * exp (-(r * x))) (Icc a b) :=
      (by fun_prop : Continuous (fun x ↦ r * x ^ 2 * exp (-(r * x)))).continuousOn
    have hderiv : ∀ x ∈ uIcc a b,
        HasDerivAt (fun t ↦ -(t ^ 2 + 2 * t / r + 2 / r ^ 2) * exp (-(r * t)))
          (r * x ^ 2 * exp (-(r * x))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 + 2 * t / r + 2 / r ^ 2)) (-(2 * x + 2 / r)) x := by
        have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t / r) (2 / r) x := by
          simpa using ((hasDerivAt_id' x).const_mul 2).div_const r
        exact ((hp.fun_add hlin).add_const (2 / r ^ 2)).neg
      have h2 : HasDerivAt (fun t : ℝ ↦ exp (-(r * t))) (-r * exp (-(r * x))) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul r).neg.exp
      convert h1.mul h2 using 1
      field_simp [hr.ne']
      ring
    rw [hfun, setIntegral_Ioo_eq_sub hab.le hcont hderiv]
    congr 1
    ring
  rw [hsq, integral_id_truncatedExpMeasure_Ioo hr ha hab]
  have hD1 : exp (-(r * a)) - exp (-(r * b)) ≠ 0 := by
    simpa [expMeasure_real_Ioo hr ha hab] using (expMeasure_real_Ioo_pos hr ha hab).ne'
  have hD2 : exp (r * b) - exp (r * a) ≠ 0 :=
    sub_ne_zero.mpr (exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hr)).ne'
  have hexp_sum : exp (r * (a + b)) = exp (r * a) * exp (r * b) := by rw [mul_add, exp_add]
  have hae : exp (-(r * a)) = (exp (r * a))⁻¹ := exp_neg _
  have hbe : exp (-(r * b)) = (exp (r * b))⁻¹ := exp_neg _
  have hA : exp (r * a) ≠ 0 := exp_ne_zero _
  have hB : exp (r * b) ≠ 0 := exp_ne_zero _
  rw [hae, hbe] at hD1 ⊢
  rw [hexp_sum]
  generalize exp (r * a) = A at hD1 hD2 hA ⊢
  generalize exp (r * b) = B at hD1 hD2 hB ⊢
  field_simp [hr.ne', hD1, hD2, hA, hB]
  ring

/-- Conditioning `expMeasure r` on `(a, +∞)` yields a probability measure for `r > 0`, `0 ≤ a`. -/
theorem isProbabilityMeasure_truncatedExpMeasure_Ioi {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    IsProbabilityMeasure (truncatedExpMeasure r (Ioi a)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hne : expMeasure r (Ioi a) ≠ 0 := by
    rw [TauCeti.Probability.measure_Ioi_expMeasure hr a, ite_eq_left ha]
    exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  rw [truncatedExpMeasure_def]
  exact cond_isProbabilityMeasure hne

/-- The half-infinite truncated exponential distribution on `(a, +∞)` (`0 ≤ a`, `r > 0`) has
infinite optimal sub-Gaussian variance proxy (`⊤`). -/
theorem optimalVarianceProxy_id_truncatedExpMeasure_Ioi {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    optimalVarianceProxy id (truncatedExpMeasure r (Ioi a)) = ⊤ := by
  have _ : IsProbabilityMeasure (truncatedExpMeasure r (Ioi a)) :=
    isProbabilityMeasure_truncatedExpMeasure_Ioi hr ha
  have hmap : (truncatedExpMeasure r (Ioi a)).map (fun x ↦ x - a) = expMeasure r := by
    rw [truncatedExpMeasure_def]
    exact TauCeti.Probability.map_sub_cond_expMeasure hr ha
  calc optimalVarianceProxy id (truncatedExpMeasure r (Ioi a))
      = optimalVarianceProxy (fun x ↦ x - a) (truncatedExpMeasure r (Ioi a)) := by
        simpa [id_eq] using (optimalVarianceProxy_sub_const (X := id)
          (μ := truncatedExpMeasure r (Ioi a)) a).symm
    _ = optimalVarianceProxy id ((truncatedExpMeasure r (Ioi a)).map (fun x ↦ x - a)) :=
        optimalVarianceProxy_id_map (by fun_prop)
    _ = optimalVarianceProxy id (expMeasure r) := by rw [hmap]
    _ = ⊤ := optimalVarianceProxy_id_expMeasure hr

/-- No finite variance proxy exists for the centered identity under `truncatedExpMeasure r (Ioi a)`
for `r > 0` and `0 ≤ a`. -/
theorem not_hasSubgaussianMGF_truncatedExpMeasure_Ioi {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    ∀ c : ℝ≥0, ¬ HasSubgaussianMGF (fun x : ℝ ↦ id x - ∫ y, id y ∂truncatedExpMeasure r (Ioi a))
      c (truncatedExpMeasure r (Ioi a)) :=
  optimalVarianceProxy_eq_top_iff.mp (optimalVarianceProxy_id_truncatedExpMeasure_Ioi hr ha)

/-- No positive-rate half-infinite truncated exponential distribution is strictly sub-Gaussian. -/
theorem not_isStrictlySubgaussian_id_truncatedExpMeasure_Ioi {r a : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) :
    ¬ IsStrictlySubgaussian id (truncatedExpMeasure r (Ioi a)) := by
  intro h
  have hlt := h.lt_top
  rw [optimalVarianceProxy_id_truncatedExpMeasure_Ioi hr ha] at hlt
  exact lt_irrefl ⊤ hlt

private lemma cond_map_preimage {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) {f : Ω → Ω'} (hf : Measurable f) {s : Set Ω'} (hs : MeasurableSet s) :
    (cond μ (f ⁻¹' s)).map f = cond (μ.map f) s := by
  ext t ht
  rw [Measure.map_apply hf ht, cond_apply (hf hs), cond_apply hs,
    Measure.map_apply hf hs, Measure.map_apply hf (hs.inter ht), preimage_inter]

/-- Rescaling `truncatedExpMeasure 1 (Ioo (r * a) (r * b))` by `y ↦ y / r` yields
`truncatedExpMeasure r (Ioo a b)` for `r > 0`. -/
theorem map_div_truncatedExpMeasure_Ioo {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    (truncatedExpMeasure 1 (Ioo (r * a) (r * b))).map (fun y ↦ y / r) =
      truncatedExpMeasure r (Ioo a b) := by
  have hpre : (fun y : ℝ ↦ y / r) ⁻¹' Ioo a b = Ioo (r * a) (r * b) := by
    ext y
    simp only [mem_preimage, mem_Ioo, lt_div_iff₀ hr, div_lt_iff₀ hr]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hmap_exp : (expMeasure 1).map (fun y : ℝ ↦ y / r) = expMeasure r := by
    have hfun : (fun y : ℝ ↦ y / r) = fun y ↦ r⁻¹ * y := by ext y; ring
    rw [hfun, TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hr), div_inv_eq_mul,
      one_mul]
  rw [truncatedExpMeasure_def, truncatedExpMeasure_def, ← hpre,
    cond_map_preimage _ (by fun_prop) measurableSet_Ioo, hmap_exp]

/-- Scaling `truncatedExpMeasure r (Ioo a b)` by `x ↦ r * x` yields
`truncatedExpMeasure 1 (Ioo (r * a) (r * b))` for `r > 0`. -/
theorem map_mul_truncatedExpMeasure_Ioo {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    (truncatedExpMeasure r (Ioo a b)).map (fun x ↦ r * x) =
      truncatedExpMeasure 1 (Ioo (r * a) (r * b)) := by
  have hpre : (fun x : ℝ ↦ r * x) ⁻¹' Ioo (r * a) (r * b) = Ioo a b := by
    ext x
    simp only [mem_preimage, mem_Ioo, mul_lt_mul_iff_right₀ hr]
  have hmap_exp : (expMeasure r).map (fun x : ℝ ↦ r * x) = expMeasure 1 := by
    rw [TauCeti.Probability.expMeasure_map_const_mul hr, div_self hr.ne']
  rw [truncatedExpMeasure_def, truncatedExpMeasure_def, ← hpre,
    cond_map_preimage _ (by fun_prop) measurableSet_Ioo, hmap_exp]

/-- Optimal variance proxy scaling reduction:
`r² * optimalVarianceProxy id (truncatedExpMeasure r (Ioo a b)) =`
`optimalVarianceProxy id (truncatedExpMeasure 1 (Ioo (r * a) (r * b)))`. -/
theorem optimalVarianceProxy_id_truncatedExpMeasure_Ioo_scaling {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    ENNReal.ofReal (r ^ 2) * optimalVarianceProxy id (truncatedExpMeasure r (Ioo a b)) =
      optimalVarianceProxy id (truncatedExpMeasure 1 (Ioo (r * a) (r * b))) := by
  have _ : IsProbabilityMeasure (truncatedExpMeasure r (Ioo a b)) :=
    isProbabilityMeasure_truncatedExpMeasure_Ioo hr ha hab
  calc ENNReal.ofReal (r ^ 2) * optimalVarianceProxy id (truncatedExpMeasure r (Ioo a b))
      = optimalVarianceProxy (fun x ↦ r * x) (truncatedExpMeasure r (Ioo a b)) :=
        (optimalVarianceProxy_const_mul r).symm
    _ = optimalVarianceProxy id ((truncatedExpMeasure r (Ioo a b)).map (fun x ↦ r * x)) :=
        optimalVarianceProxy_id_map (by fun_prop)
    _ = optimalVarianceProxy id (truncatedExpMeasure 1 (Ioo (r * a) (r * b))) := by
        rw [map_mul_truncatedExpMeasure_Ioo hr a b]

/-- Strict sub-Gaussianity scaling invariance for truncated exponential laws on `(a, b)`. -/
theorem isStrictlySubgaussian_id_truncatedExpMeasure_Ioo_iff_scaling {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    IsStrictlySubgaussian id (truncatedExpMeasure r (Ioo a b)) ↔
      IsStrictlySubgaussian id (truncatedExpMeasure 1 (Ioo (r * a) (r * b))) := by
  have _ : IsProbabilityMeasure (truncatedExpMeasure r (Ioo a b)) :=
    isProbabilityMeasure_truncatedExpMeasure_Ioo hr ha hab
  rw [← map_mul_truncatedExpMeasure_Ioo hr a b,
    ← isStrictlySubgaussian_id_map_iff (X := fun x ↦ r * x) (by fun_prop)]
  simpa using (isStrictlySubgaussian_const_mul_add (X := id)
    (μ := truncatedExpMeasure r (Ioo a b)) hr.ne' 0).symm

end MeasureTheory

/-! ### 2. Standardized Mean, Variance, and Candidate Optimal Proxy -/

section AnalyticQuantities

/-- Mean of the standard exponential distribution truncated to `(α, β)`. -/
noncomputable def expoMean (α β : ℝ) : ℝ :=
  1 + (α * exp (-α) - β * exp (-β)) / (exp (-α) - exp (-β))

/-- Definitional unfolding of `expoMean`. -/
theorem expoMean_def (α β : ℝ) :
    expoMean α β = 1 + (α * exp (-α) - β * exp (-β)) / (exp (-α) - exp (-β)) :=
  rfl

/-- Positive-exponent form of `expoMean` for `α ≠ β`. -/
theorem expoMean_eq_pos {α β : ℝ} (hαβ : α ≠ β) :
    expoMean α β = 1 + (β * exp α - α * exp β) / (exp α - exp β) := by
  rw [expoMean_def]
  have h1 : exp (-α) - exp (-β) ≠ 0 :=
    sub_ne_zero.mpr (exp_injective.ne (neg_inj.ne.mpr hαβ))
  have h2 : exp α - exp β ≠ 0 := sub_ne_zero.mpr (exp_injective.ne hαβ)
  have h2' : exp β - exp α ≠ 0 := sub_ne_zero.mpr (exp_injective.ne hαβ.symm)
  have hA : exp α ≠ 0 := exp_ne_zero α
  have hB : exp β ≠ 0 := exp_ne_zero β
  rw [exp_neg, exp_neg] at h1 ⊢
  generalize exp α = A at h1 h2 h2' hA ⊢
  generalize exp β = B at h1 h2 h2' hB ⊢
  field_simp [h1, h2, h2', hA, hB]
  ring

/-- Translation equivariance of `expoMean` for `α ≠ β`: shifting both endpoints by `c`
adds `c`. -/
theorem expoMean_add {α β : ℝ} (hαβ : α ≠ β) (c : ℝ) :
    expoMean (α + c) (β + c) = expoMean α β + c := by
  rw [expoMean_def, expoMean_def]
  have h1 : exp (-α) - exp (-β) ≠ 0 :=
    sub_ne_zero.mpr (exp_injective.ne (neg_inj.ne.mpr hαβ))
  have h2 : exp (-(α + c)) - exp (-(β + c)) ≠ 0 :=
    sub_ne_zero.mpr (exp_injective.ne (neg_inj.ne.mpr (fun h ↦ hαβ (add_right_cancel h))))
  have ha : exp (-(α + c)) = exp (-α) * exp (-c) := by rw [neg_add, exp_add]
  have hb : exp (-(β + c)) = exp (-β) * exp (-c) := by rw [neg_add, exp_add]
  have hC : exp (-c) ≠ 0 := exp_ne_zero (-c)
  rw [ha, hb] at h2 ⊢
  generalize exp (-α) = Ea at h1 h2 ⊢
  generalize exp (-β) = Eb at h1 h2 ⊢
  generalize exp (-c) = Ec at h2 hC ⊢
  field_simp [h1, h2, hC]
  ring

/-- When `0 ≤ α < β`, `expoMean α β` equals the expectation of
`truncatedExpMeasure 1 (Ioo α β)`. -/
theorem expoMean_eq_integral {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) :
    expoMean α β = ∫ x, x ∂(truncatedExpMeasure 1 (Ioo α β)) := by
  rw [integral_id_truncatedExpMeasure_Ioo one_pos hα hαβ, expoMean_def]
  simp

/-- Variance of the standard exponential distribution truncated to `(α, β)`. -/
noncomputable def expoVar (α β : ℝ) : ℝ :=
  1 - (β - α) ^ 2 * exp (α + β) / (exp β - exp α) ^ 2

/-- Definitional unfolding of `expoVar`. -/
theorem expoVar_def (α β : ℝ) :
    expoVar α β = 1 - (β - α) ^ 2 * exp (α + β) / (exp β - exp α) ^ 2 :=
  rfl

/-- When `0 ≤ α < β`, `expoVar α β` equals `Var[id; truncatedExpMeasure 1 (Ioo α β)]`. -/
theorem expoVar_eq_variance {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) :
    expoVar α β = Var[id; truncatedExpMeasure 1 (Ioo α β)] := by
  rw [variance_id_truncatedExpMeasure_Ioo one_pos hα hαβ, expoVar_def]
  simp

private lemma two_mul_lt_exp_sub_exp_neg {u : ℝ} (hu : 0 < u) :
    2 * u < exp u - exp (-u) := by
  let f : ℝ → ℝ := fun t ↦ exp t - exp (-t) - 2 * t
  have hderiv : ∀ t : ℝ, HasDerivAt f (exp t + exp (-t) - 2) t := by
    intro t
    have h1 := hasDerivAt_exp t
    have h2 : HasDerivAt (fun s : ℝ ↦ exp (-s)) (-exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    convert (h1.sub h2).sub h3 using 1
    ring
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < deriv f t := by
    intro t ht
    rw [(hderiv t).deriv]
    have hsq : exp t + exp (-t) - 2 = (exp (t / 2) - exp (-(t / 2))) ^ 2 := by
      have he1 : exp t = exp (t / 2) * exp (t / 2) := by rw [← exp_add, add_halves]
      have he2 : exp (-t) = exp (-(t / 2)) * exp (-(t / 2)) := by
        rw [← exp_add]; ring_nf
      have he3 : exp (t / 2) * exp (-(t / 2)) = 1 := by rw [← exp_add]; simp
      nlinarith
    rw [hsq]
    have hne : exp (t / 2) - exp (-(t / 2)) ≠ 0 := by
      refine sub_ne_zero.mpr (exp_injective.ne ?_)
      linarith [mem_Ioi.mp ht]
    exact sq_pos_of_ne_zero hne
  have hmono : StrictMonoOn f (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (by simpa [interior_Ici] using hpos)
  have hlt := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hu.le hu
  have hf0 : f 0 = 0 := by simp [f]
  dsimp only [f] at hlt
  linarith

/-- For `α < β`, the truncated exponential variance `expoVar α β` is strictly positive. -/
theorem expoVar_pos {α β : ℝ} (hαβ : α < β) : 0 < expoVar α β := by
  have hden : 0 < (exp β - exp α) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (exp_lt_exp.mpr hαβ).ne')
  rw [expoVar_def, sub_pos, div_lt_one hden]
  let u : ℝ := (β - α) / 2
  have hu : 0 < u := half_pos (sub_pos.mpr hαβ)
  have hlt := two_mul_lt_exp_sub_exp_neg hu
  have hsq : (2 * u) ^ 2 < (exp u - exp (-u)) ^ 2 := sq_lt_sq' (by linarith) hlt
  have hid1 : (β - α) ^ 2 = (2 * u) ^ 2 := by dsimp [u]; ring
  have hid2 : (exp β - exp α) ^ 2 = exp (α + β) * (exp u - exp (-u)) ^ 2 := by
    have h1 : exp (α + β) * exp (2 * u) = exp (2 * β) := by rw [← exp_add]; congr 1; dsimp [u]; ring
    have h2 : exp (α + β) * exp (-(2 * u)) = exp (2 * α) := by
      rw [← exp_add]; congr 1; dsimp [u]; ring
    have h3 : (exp u - exp (-u)) ^ 2 = exp (2 * u) - 2 + exp (-(2 * u)) := by
      have he1 : exp u ^ 2 = exp (2 * u) := by rw [← exp_nat_mul]; ring_nf
      have he2 : exp (-u) ^ 2 = exp (-(2 * u)) := by rw [← exp_nat_mul]; ring_nf
      have he3 : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
      nlinarith
    have hb2 : exp β ^ 2 = exp (2 * β) := by rw [← exp_nat_mul]; ring_nf
    have ha2 : exp α ^ 2 = exp (2 * α) := by rw [← exp_nat_mul]; ring_nf
    have hexp_sq : (exp β - exp α) ^ 2 = exp (2 * β) - 2 * exp (α + β) + exp (2 * α) := by
      have hmid : 2 * exp β * exp α = 2 * exp (α + β) := by
        rw [mul_assoc, mul_comm (exp β) (exp α), ← exp_add]
      rw [sub_sq, hb2, ha2, hmid]
    rw [h3, mul_add, mul_sub, h1, h2, hexp_sq]
    ring
  rw [hid1, hid2, mul_comm ((2 * u) ^ 2)]
  exact mul_lt_mul_of_pos_left hsq (exp_pos _)

/-- Lower bound `s_inf(α, β) = √(expoVar α β)` on the square-root variance proxy. -/
noncomputable def expoSInf (α β : ℝ) : ℝ :=
  √(expoVar α β)

/-- Definitional unfolding of `expoSInf`. -/
theorem expoSInf_def (α β : ℝ) :
    expoSInf α β = √(expoVar α β) :=
  rfl

/-- Positivity of `expoSInf α β` for `α < β`. -/
theorem expoSInf_pos {α β : ℝ} (hαβ : α < β) : 0 < expoSInf α β :=
  Real.sqrt_pos.mpr (expoVar_pos hαβ)

/-- Square identity `expoSInf α β ^ 2 = expoVar α β` for `α < β`. -/
theorem expoSInf_sq {α β : ℝ} (hαβ : α < β) : expoSInf α β ^ 2 = expoVar α β :=
  Real.sq_sqrt (expoVar_pos hαβ).le

/-- Optimal sub-Gaussian variance proxy formula for the standard exponential distribution
truncated to `(α, β)`. -/
noncomputable def expoOptVP (α β : ℝ) : ℝ :=
  (β - α) * (exp α + exp β) / (2 * (exp β - exp α)) - 1

/-- Definitional unfolding of `expoOptVP`. -/
theorem expoOptVP_def (α β : ℝ) :
    expoOptVP α β = (β - α) * (exp α + exp β) / (2 * (exp β - exp α)) - 1 :=
  rfl

/-- Equivalent numerator-combined form of `expoOptVP α β` for `α < β`. -/
theorem expoOptVP_eq {α β : ℝ} (hαβ : α < β) :
    expoOptVP α β = ((β - α + 2) * exp α + (β - α - 2) * exp β) / (2 * (exp β - exp α)) := by
  rw [expoOptVP_def]
  have hne : exp β - exp α ≠ 0 := sub_ne_zero.mpr (exp_lt_exp.mpr hαβ).ne'
  field_simp [hne]
  ring

private lemma two_mul_exp_sub_one_lt {ε : ℝ} (hε : 0 < ε) :
    2 * (exp ε - 1) < ε * (exp ε + 1) := by
  let g1 : ℝ → ℝ := fun t ↦ (t - 1) * exp t + 1
  let g2 : ℝ → ℝ := fun t ↦ (t - 2) * exp t + t + 2
  have hg1_deriv : ∀ t : ℝ, HasDerivAt g1 (t * exp t) t := by
    intro t
    have h1 := ((hasDerivAt_id' t).sub_const 1).fun_mul (hasDerivAt_exp t)
    convert h1.add_const 1 using 1
    ring
  have hg1_pos : ∀ t : ℝ, 0 < t → 0 < g1 t := by
    intro t ht
    have hmono : StrictMonoOn g1 (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun x _ ↦ (hg1_deriv x).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Ici, mem_Ioi] at hx
          rw [(hg1_deriv x).deriv]
          exact mul_pos hx (exp_pos x))
    have h0 : g1 0 = 0 := by simp [g1]
    have hlt := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht.le ht
    linarith
  have hg2_deriv : ∀ t : ℝ, HasDerivAt g2 (g1 t) t := by
    intro t
    have h1 := ((hasDerivAt_id' t).sub_const 2).fun_mul (hasDerivAt_exp t)
    convert (h1.fun_add (hasDerivAt_id' t)).add_const 2 using 1
    dsimp [g1]
    ring
  have hg2_mono : StrictMonoOn g2 (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ ↦ (hg2_deriv x).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Ici, mem_Ioi] at hx
        rw [(hg2_deriv x).deriv]
        exact hg1_pos x hx)
  have h0 : g2 0 = 0 := by simp [g2]
  have hlt := hg2_mono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hε.le hε
  dsimp only [g2] at hlt
  linarith

/-- Positivity of `expoOptVP α β` for `α < β`. -/
theorem expoOptVP_pos {α β : ℝ} (hαβ : α < β) : 0 < expoOptVP α β := by
  rw [expoOptVP_def, sub_pos]
  have hden : 0 < 2 * (exp β - exp α) := by linarith [exp_lt_exp.mpr hαβ]
  rw [one_lt_div hden]
  have hε := two_mul_exp_sub_one_lt (sub_pos.mpr hαβ)
  have hexp : exp β = exp α * exp (β - α) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hexp]
  have hmul := mul_lt_mul_of_pos_left hε (exp_pos α)
  linarith

/-- Key identity connecting `expoOptVP` and `expoMean`:
`2 * expoOptVP α β = α + β - 2 * expoMean α β`. -/
theorem two_mul_expoOptVP {α β : ℝ} (hαβ : α < β) :
    2 * expoOptVP α β = α + β - 2 * expoMean α β := by
  rw [expoOptVP_def, expoMean_eq_pos hαβ.ne]
  have h1 : exp β - exp α ≠ 0 := sub_ne_zero.mpr (exp_lt_exp.mpr hαβ).ne'
  have h2 : exp α - exp β ≠ 0 := sub_ne_zero.mpr (exp_lt_exp.mpr hαβ).ne
  field_simp [h1, h2]
  ring

end AnalyticQuantities

/-! ### 3. Auxiliary Functions `g`, `G`, `h`, `P`, and Discriminant `Δ` -/

section AuxiliaryFunctions

/-- Centered MGF excess `g_{α,β,s}(θ) = E[exp(θ(Y_T - E[Y_T]))] - exp(s² θ² / 2)` for the
standard truncated exponential on `(α, β)`. -/
noncomputable def expo_g (α β s θ : ℝ) : ℝ :=
  mgf id (truncatedExpMeasure 1 (Ioo α β)) θ * exp (-θ * expoMean α β) - exp (s ^ 2 * θ ^ 2 / 2)

/-- Definitional unfolding of `expo_g`. -/
theorem expo_g_def (α β s θ : ℝ) :
    expo_g α β s θ =
      mgf id (truncatedExpMeasure 1 (Ioo α β)) θ * exp (-θ * expoMean α β) -
        exp (s ^ 2 * θ ^ 2 / 2) :=
  rfl

/-- Smooth sign-equivalent auxiliary function `G_{α,β,s}(θ)` with removable singularity filled
at `θ = 1`. -/
noncomputable def expo_G (α β s θ : ℝ) : ℝ :=
  if θ = 1 then
    exp α - exp β + (β - α) * exp (-s ^ 2 / 2 - expoMean α β + α + β)
  else
    exp α - exp β +
      (exp (-s ^ 2 * θ ^ 2 / 2 + (β - expoMean α β) * θ + α) -
        exp (-s ^ 2 * θ ^ 2 / 2 + (α - expoMean α β) * θ + β)) / (θ - 1)

/-- Definitional unfolding of `expo_G`. -/
theorem expo_G_def (α β s θ : ℝ) :
    expo_G α β s θ =
      if θ = 1 then
        exp α - exp β + (β - α) * exp (-s ^ 2 / 2 - expoMean α β + α + β)
      else
        exp α - exp β +
          (exp (-s ^ 2 * θ ^ 2 / 2 + (β - expoMean α β) * θ + α) -
            exp (-s ^ 2 * θ ^ 2 / 2 + (α - expoMean α β) * θ + β)) / (θ - 1) :=
  rfl

/-- Auxiliary function `h_{α,β,s}(θ)` controlling the sign of `G'_{α,β,s}(θ)`. -/
noncomputable def expo_h (α β s θ : ℝ) : ℝ :=
  (-s ^ 2 * θ ^ 2 + (s ^ 2 + β - expoMean α β) * θ + expoMean α β - β - 1) *
      exp ((θ - 1) * (β - α)) +
    s ^ 2 * θ ^ 2 - (s ^ 2 + α - expoMean α β) * θ - expoMean α β + α + 1

/-- Definitional unfolding of `expo_h`. -/
theorem expo_h_def (α β s θ : ℝ) :
    expo_h α β s θ =
      (-s ^ 2 * θ ^ 2 + (s ^ 2 + β - expoMean α β) * θ + expoMean α β - β - 1) *
          exp ((θ - 1) * (β - α)) +
        s ^ 2 * θ ^ 2 - (s ^ 2 + α - expoMean α β) * θ - expoMean α β + α + 1 :=
  rfl

/-- Leading quadratic coefficient `A_{α,β,s}` in `P_{α,β,s}`. -/
noncomputable def expo_A (α β s : ℝ) : ℝ :=
  -s ^ 2 * (β - α) ^ 2

/-- Definitional unfolding of `expo_A`. -/
theorem expo_A_def (α β s : ℝ) : expo_A α β s = -s ^ 2 * (β - α) ^ 2 := rfl

/-- Linear coefficient `B_{α,β,s}` in `P_{α,β,s}`. -/
noncomputable def expo_B (α β s : ℝ) : ℝ :=
  (α - β) * (α - β + 6) * s ^ 2 + (β - α) ^ 2 * (β - expoMean α β)

/-- Definitional unfolding of `expo_B`. -/
theorem expo_B_def (α β s : ℝ) :
    expo_B α β s = (α - β) * (α - β + 6) * s ^ 2 + (β - α) ^ 2 * (β - expoMean α β) :=
  rfl

/-- Constant coefficient `C_{α,β,s}` in `P_{α,β,s}`. -/
noncomputable def expo_C (α β s : ℝ) : ℝ :=
  3 * (β - α - 2) * s ^ 2 +
    (β - α) * ((β - α - 3) * expoMean α β + α * β - β ^ 2 + α + 2 * β)

/-- Definitional unfolding of `expo_C`. -/
theorem expo_C_def (α β s : ℝ) :
    expo_C α β s =
      3 * (β - α - 2) * s ^ 2 +
        (β - α) * ((β - α - 3) * expoMean α β + α * β - β ^ 2 + α + 2 * β) :=
  rfl

/-- Quadratic factor `P_{α,β,s}(θ)` in the third derivative of `expo_h`. -/
noncomputable def expo_P (α β s θ : ℝ) : ℝ :=
  expo_A α β s * θ ^ 2 + expo_B α β s * θ + expo_C α β s

/-- Definitional unfolding of `expo_P`. -/
theorem expo_P_def (α β s θ : ℝ) :
    expo_P α β s θ = expo_A α β s * θ ^ 2 + expo_B α β s * θ + expo_C α β s :=
  rfl

/-- Discriminant `Δ_{α,β,s} = B_{α,β,s}² - 4 A_{α,β,s} C_{α,β,s}` of `expo_P`. -/
noncomputable def expo_Delta (α β s : ℝ) : ℝ :=
  expo_B α β s ^ 2 - 4 * expo_A α β s * expo_C α β s

/-- Definitional unfolding of `expo_Delta`. -/
theorem expo_Delta_def (α β s : ℝ) :
    expo_Delta α β s = expo_B α β s ^ 2 - 4 * expo_A α β s * expo_C α β s :=
  rfl

/-- Factorization `g_{α,β,s}(θ) = exp(s² θ² / 2) / (exp β - exp α) * G_{α,β,s}(θ)` for
`0 ≤ α < β`. -/
theorem expo_g_eq {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (s θ : ℝ) :
    expo_g α β s θ = exp (s ^ 2 * θ ^ 2 / 2) / (exp β - exp α) * expo_G α β s θ := by
  rw [expo_g_def, expo_G_def, mgf_id_truncatedExpMeasure one_pos hα hαβ θ]
  have hD1 : exp (-(1 * α)) - exp (-(1 * β)) ≠ 0 := by
    simpa [expMeasure_real_Ioo one_pos hα hαβ] using
      (expMeasure_real_Ioo_pos one_pos hα hαβ).ne'
  have hD2 : exp β - exp α ≠ 0 := sub_ne_zero.mpr (exp_lt_exp.mpr hαβ).ne'
  split_ifs with hθ
  · subst hθ
    simp only [one_mul, one_pow, mul_one]
    have he1 : exp (s ^ 2 / 2) * exp (-s ^ 2 / 2 - expoMean α β + α + β) =
        exp (-expoMean α β) * exp α * exp β := by
      simp only [← exp_add]; congr 1; ring
    have he2 : exp (-α) = (exp α)⁻¹ := exp_neg _
    have he3 : exp (-β) = (exp β)⁻¹ := exp_neg _
    have hmul : exp (s ^ 2 / 2) *
        (exp α - exp β + (β - α) * exp (-s ^ 2 / 2 - expoMean α β + α + β)) =
        (β - α) * exp (-expoMean α β) * exp α * exp β +
          exp (s ^ 2 / 2) * (exp α - exp β) := by
      rw [mul_add, mul_left_comm (exp (s ^ 2 / 2)) (β - α), he1]; ring
    simp only [one_mul] at hD1
    rw [he2, he3] at hD1 ⊢
    conv_rhs => rw [div_mul_eq_mul_div, hmul]
    have hA : exp α ≠ 0 := exp_ne_zero α
    have hB : exp β ≠ 0 := exp_ne_zero β
    generalize exp α = A at hD1 hD2 hA ⊢
    generalize exp β = B at hD1 hD2 hB ⊢
    field_simp [hD1, hD2, hA, hB]
    ring
  · have hθ1 : θ - 1 ≠ 0 := sub_ne_zero.mpr hθ
    have hexp1 : exp (s ^ 2 * θ ^ 2 / 2) *
        exp (-s ^ 2 * θ ^ 2 / 2 + (β - expoMean α β) * θ + α) =
        exp ((θ - 1) * β) * exp (-θ * expoMean α β) * exp α * exp β := by
      simp only [← exp_add]; congr 1; ring
    have hexp2 : exp (s ^ 2 * θ ^ 2 / 2) *
        exp (-s ^ 2 * θ ^ 2 / 2 + (α - expoMean α β) * θ + β) =
        exp ((θ - 1) * α) * exp (-θ * expoMean α β) * exp α * exp β := by
      simp only [← exp_add]; congr 1; ring
    have he2 : exp (-α) = (exp α)⁻¹ := exp_neg _
    have he3 : exp (-β) = (exp β)⁻¹ := exp_neg _
    have hnum : exp (s ^ 2 * θ ^ 2 / 2) *
        (exp (-s ^ 2 * θ ^ 2 / 2 + (β - expoMean α β) * θ + α) -
          exp (-s ^ 2 * θ ^ 2 / 2 + (α - expoMean α β) * θ + β)) =
        (exp ((θ - 1) * β) - exp ((θ - 1) * α)) * exp (-θ * expoMean α β) * exp α * exp β := by
      rw [mul_sub, hexp1, hexp2]; ring
    have hmul : exp (s ^ 2 * θ ^ 2 / 2) *
        (exp α - exp β +
          (exp (-s ^ 2 * θ ^ 2 / 2 + (β - expoMean α β) * θ + α) -
            exp (-s ^ 2 * θ ^ 2 / 2 + (α - expoMean α β) * θ + β)) / (θ - 1)) =
        exp (s ^ 2 * θ ^ 2 / 2) * (exp α - exp β) +
          ((exp ((θ - 1) * β) - exp ((θ - 1) * α)) * exp (-θ * expoMean α β) * exp α * exp β) /
            (θ - 1) := by
      rw [mul_add, ← mul_div_assoc, hnum]
    simp only [one_mul] at hD1 ⊢
    rw [he2, he3] at hD1 ⊢
    conv_rhs => rw [div_mul_eq_mul_div, hmul]
    have hA : exp α ≠ 0 := exp_ne_zero α
    have hB : exp β ≠ 0 := exp_ne_zero β
    generalize exp α = A at hD1 hD2 hA ⊢
    generalize exp β = B at hD1 hD2 hB ⊢
    field_simp [hD1, hD2, hθ1, hA, hB]
    ring

/-- Equivalence between `HasSubgaussianMGF` with variance proxy `s²` and non-positivity of
`expo_g α β s` on `ℝ`, for `0 ≤ α < β`. -/
theorem expo_g_le_zero_iff_hasSubgaussianMGF {α β s : ℝ} (hα : 0 ≤ α) (hαβ : α < β) :
    (∀ θ : ℝ, expo_g α β s θ ≤ 0) ↔
      HasSubgaussianMGF (fun x : ℝ ↦ x - expoMean α β) ⟨s ^ 2, sq_nonneg s⟩
        (truncatedExpMeasure 1 (Ioo α β)) := by
  have hint : ∀ θ : ℝ,
      Integrable (fun x : ℝ ↦ exp (θ * (x - expoMean α β))) (truncatedExpMeasure 1 (Ioo α β)) := by
    intro θ
    have hfun : (fun x : ℝ ↦ exp (θ * (x - expoMean α β))) =
        fun x ↦ exp (-(θ * expoMean α β)) * exp (θ * x) := by
      ext x; rw [← exp_add]; congr 1; ring
    rw [hfun]
    exact (integrable_exp_mul_truncatedExpMeasure one_pos hα hαβ θ).const_mul _
  have hmgf : ∀ θ : ℝ,
      mgf (fun x : ℝ ↦ x - expoMean α β) (truncatedExpMeasure 1 (Ioo α β)) θ =
        mgf id (truncatedExpMeasure 1 (Ioo α β)) θ * exp (-θ * expoMean α β) := by
    intro θ
    simpa [sub_eq_add_neg, id_eq, mul_neg, neg_mul] using
      mgf_add_const (X := id) (μ := truncatedExpMeasure 1 (Ioo α β)) (t := θ) (-expoMean α β)
  constructor
  · intro hg
    refine ⟨hint, fun θ ↦ ?_⟩
    rw [hmgf θ]
    have h0 := hg θ
    rw [expo_g_def, sub_nonpos] at h0
    change _ ≤ exp (s ^ 2 * θ ^ 2 / 2)
    simpa [mul_div_assoc] using h0
  · intro hsg θ
    have hle : mgf (fun x : ℝ ↦ x - expoMean α β) (truncatedExpMeasure 1 (Ioo α β)) θ ≤
        exp (s ^ 2 * θ ^ 2 / 2) := hsg.mgf_le θ
    rw [hmgf θ] at hle
    rw [expo_g_def, sub_nonpos]
    simpa [mul_div_assoc] using hle

/-- Equivalence between `HasSubgaussianMGF` with variance proxy `s²` and non-positivity of
`expo_G α β s` on `ℝ`, for `0 ≤ α < β`. -/
theorem expo_G_le_zero_iff_hasSubgaussianMGF {α β s : ℝ} (hα : 0 ≤ α) (hαβ : α < β) :
    (∀ θ : ℝ, expo_G α β s θ ≤ 0) ↔
      HasSubgaussianMGF (fun x : ℝ ↦ x - expoMean α β) ⟨s ^ 2, sq_nonneg s⟩
        (truncatedExpMeasure 1 (Ioo α β)) := by
  rw [← expo_g_le_zero_iff_hasSubgaussianMGF hα hαβ]
  have hden : 0 < exp β - exp α := sub_pos.mpr (exp_lt_exp.mpr hαβ)
  refine forall_congr' fun θ ↦ ?_
  have hpos : 0 < exp (s ^ 2 * θ ^ 2 / 2) / (exp β - exp α) := div_pos (exp_pos _) hden
  constructor
  · intro h
    rw [expo_g_eq hα hαβ s θ]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le h
  · intro h
    rw [expo_g_eq hα hαβ s θ] at h
    exact nonpos_of_mul_nonpos_right h hpos

private noncomputable def expDiv (x : ℝ) : ℝ :=
  if x = 0 then 1 else (exp x - 1) / x

private lemma hasDerivAt_expDiv_zero : HasDerivAt expDiv (1 / 2) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hbd : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
      ‖slope expDiv 0 x - 1 / 2‖ ≤ (2 / 9 : ℝ) * ‖x‖ := by
    have hball : ∀ᶠ x in 𝓝[≠] (0 : ℝ), |x| ≤ 1 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with x hx
      simpa [Real.norm_eq_abs] using hx
    filter_upwards [hball, self_mem_nhdsWithin] with x hx hx0
    have hxne : x ≠ 0 := mem_compl_singleton_iff.mp hx0
    have hexp0 : expDiv 0 = 1 := by simp [expDiv]
    have hexpx : expDiv x = (exp x - 1) / x := by simp [expDiv, hxne]
    have hslope : slope expDiv 0 x - 1 / 2 = (exp x - (1 + x + x ^ 2 / 2)) / x ^ 2 := by
      rw [slope_def_field, hexp0, hexpx, sub_zero]
      field_simp [hxne]
      ring
    rw [hslope, Real.norm_eq_abs, abs_div, abs_pow, Real.norm_eq_abs]
    have heb := Real.exp_bound hx (n := 3) (by decide)
    have hsum : ∑ m ∈ Finset.range 3, x ^ m / m.factorial = 1 + x + x ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at heb
    have hnum : |exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 * (2 / 9) := by
      refine heb.trans_eq ?_
      norm_num [Nat.factorial]
    have hxpos : 0 < |x| ^ 2 := sq_pos_of_ne_zero (abs_ne_zero.mpr hxne)
    rw [div_le_iff₀ hxpos]
    calc |exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 * (2 / 9) := hnum
      _ = 2 / 9 * |x| * |x| ^ 2 := by ring
  have htend : Tendsto (fun x : ℝ ↦ (2 / 9 : ℝ) * ‖x‖) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ (2 / 9 : ℝ) * ‖x‖) (𝓝 0) (𝓝 ((2 / 9 : ℝ) * ‖(0 : ℝ)‖)) :=
      (continuous_const.mul continuous_norm).continuousAt.tendsto
    simpa using h0.mono_left nhdsWithin_le_nhds
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) hbd htend)

private lemma continuous_expDiv : Continuous expDiv := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    exact hasDerivAt_expDiv_zero.continuousAt
  · have hev : expDiv =ᶠ[𝓝 x] fun t ↦ (exp t - 1) / t := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with t ht
      have ht0 : t ≠ 0 := mem_compl_singleton_iff.mp ht
      simp [expDiv, ht0]
    refine ContinuousAt.congr ?_ hev.symm
    exact ((continuous_exp.continuousAt.sub continuousAt_const).div continuousAt_id hx)

private lemma expo_G_eq_expDiv (α β s θ : ℝ) :
    expo_G α β s θ = exp α - exp β + (β - α) *
      exp (-s ^ 2 * θ ^ 2 / 2 + (α - expoMean α β) * θ + β) *
      expDiv ((θ - 1) * (β - α)) := by
  rw [expo_G_def, expDiv]
  by_cases hθ : θ = 1
  · subst hθ
    simp only [ite_eq_left, sub_self, zero_mul, one_pow, mul_one]
    congr 3
    ring
  · rw [ite_eq_right hθ]
    by_cases hαβ : β - α = 0
    · have hba : β = α := sub_eq_zero.mp hαβ
      subst hba
      simp
    · have hne : (θ - 1) * (β - α) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hθ) hαβ
      rw [ite_eq_right hne]
      have hexp : exp (-s ^ 2 * θ ^ 2 / 2 + (α - expoMean α β) * θ + β) *
          exp ((θ - 1) * (β - α)) =
          exp (-s ^ 2 * θ ^ 2 / 2 + (β - expoMean α β) * θ + α) := by
        rw [← exp_add]
        congr 1
        ring
      have hsub : (β - α) * exp (-s ^ 2 * θ ^ 2 / 2 + (α - expoMean α β) * θ + β) *
          ((exp ((θ - 1) * (β - α)) - 1) / ((θ - 1) * (β - α))) =
          (exp (-s ^ 2 * θ ^ 2 / 2 + (β - expoMean α β) * θ + α) -
            exp (-s ^ 2 * θ ^ 2 / 2 + (α - expoMean α β) * θ + β)) / (θ - 1) := by
        rw [← mul_div_assoc, mul_sub, mul_one, mul_assoc (β - α), hexp]
        field_simp [sub_ne_zero.mpr hθ, hαβ]
      rw [hsub]

/-- Continuity of `expo_G α β s` on all of `ℝ`, including at `θ = 1`. -/
theorem continuous_expo_G (α β s : ℝ) : Continuous (expo_G α β s) := by
  rw [show expo_G α β s = fun θ ↦ exp α - exp β + (β - α) *
      exp (-s ^ 2 * θ ^ 2 / 2 + (α - expoMean α β) * θ + β) *
      expDiv ((θ - 1) * (β - α)) from funext (expo_G_eq_expDiv α β s)]
  have hc1 : Continuous (fun θ : ℝ ↦ exp (-s ^ 2 * θ ^ 2 / 2 + (α - expoMean α β) * θ + β)) :=
    by fun_prop
  have hc2 : Continuous (fun θ : ℝ ↦ expDiv ((θ - 1) * (β - α))) :=
    continuous_expDiv.comp (by fun_prop)
  exact continuous_const.add ((continuous_const.mul hc1).mul hc2)

/-- Derivative of `expo_G α β s` away from `θ = 1`, expressed in terms of `expo_h α β s`. -/
theorem hasDerivAt_expo_G (α β s : ℝ) {θ : ℝ} (hθ : θ ≠ 1) :
    HasDerivAt (expo_G α β s)
      (1 / (θ - 1) ^ 2 * exp (α * θ + β) * exp (-s ^ 2 * θ ^ 2 / 2 - expoMean α β * θ) *
        expo_h α β s θ) θ := by
  let u : ℝ → ℝ := fun t ↦ -s ^ 2 * t ^ 2 / 2 + (β - expoMean α β) * t + α
  let v : ℝ → ℝ := fun t ↦ -s ^ 2 * t ^ 2 / 2 + (α - expoMean α β) * t + β
  have hev : expo_G α β s =ᶠ[𝓝 θ] fun t ↦ exp α - exp β + (exp (u t) - exp (v t)) / (t - 1) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hθ] with t ht
    have ht1 : t ≠ 1 := mem_compl_singleton_iff.mp ht
    rw [expo_G_def, ite_eq_right ht1]
  have hu : HasDerivAt u (-s ^ 2 * θ + (β - expoMean α β)) θ := by
    have hq : HasDerivAt (fun t : ℝ ↦ -s ^ 2 * t ^ 2 / 2) (-s ^ 2 * θ) θ := by
      have hp := (hasDerivAt_pow 2 θ).const_mul (-s ^ 2)
      convert hp.div_const 2 using 1
      ring
    have hl : HasDerivAt (fun t : ℝ ↦ (β - expoMean α β) * t) (β - expoMean α β) θ := by
      simpa using (hasDerivAt_id' θ).const_mul (β - expoMean α β)
    exact (hq.fun_add hl).add_const α
  have hv : HasDerivAt v (-s ^ 2 * θ + (α - expoMean α β)) θ := by
    have hq : HasDerivAt (fun t : ℝ ↦ -s ^ 2 * t ^ 2 / 2) (-s ^ 2 * θ) θ := by
      have hp := (hasDerivAt_pow 2 θ).const_mul (-s ^ 2)
      convert hp.div_const 2 using 1
      ring
    have hl : HasDerivAt (fun t : ℝ ↦ (α - expoMean α β) * t) (α - expoMean α β) θ := by
      simpa using (hasDerivAt_id' θ).const_mul (α - expoMean α β)
    exact (hq.fun_add hl).add_const β
  have hdiv := (hu.exp.fun_sub hv.exp).fun_div ((hasDerivAt_id' θ).sub_const 1)
    (sub_ne_zero.mpr hθ)
  have hmain : HasDerivAt (fun t ↦ exp α - exp β + (exp (u t) - exp (v t)) / (t - 1)) _ θ :=
    hdiv.const_add (exp α - exp β)
  refine (hmain.congr_of_eventuallyEq hev).congr_deriv ?_
  have hexp_v : exp (v θ) = exp (α * θ + β) * exp (-s ^ 2 * θ ^ 2 / 2 - expoMean α β * θ) := by
    rw [← exp_add]
    congr 1
    dsimp [v]
    ring
  have hexp_u : exp (u θ) = exp (v θ) * exp ((θ - 1) * (β - α)) := by
    rw [← exp_add]
    congr 1
    dsimp [u, v]
    ring
  rw [expo_h_def, hexp_u, hexp_v]
  field_simp [sub_ne_zero.mpr hθ]
  ring

/-- Derivative of `expo_G α β s` at `θ = 1`. -/
theorem hasDerivAt_expo_G_one (α β s : ℝ) :
    HasDerivAt (expo_G α β s)
      ((β - α) * (-s ^ 2 + (α + β) / 2 - expoMean α β) *
        exp (-s ^ 2 / 2 - expoMean α β + α + β)) 1 := by
  have heq : expo_G α β s = fun θ ↦ exp α - exp β + (β - α) *
      exp (-s ^ 2 * θ ^ 2 / 2 + (α - expoMean α β) * θ + β) *
      expDiv ((θ - 1) * (β - α)) :=
    funext (expo_G_eq_expDiv α β s)
  rw [heq]
  have hv : HasDerivAt (fun θ : ℝ ↦ -s ^ 2 * θ ^ 2 / 2 + (α - expoMean α β) * θ + β)
      (-s ^ 2 + α - expoMean α β) 1 := by
    have hq : HasDerivAt (fun θ : ℝ ↦ -s ^ 2 * θ ^ 2 / 2) (-s ^ 2) 1 := by
      have hp := (hasDerivAt_pow 2 (1 : ℝ)).const_mul (-s ^ 2)
      convert hp.div_const 2 using 1
      ring
    have hl : HasDerivAt (fun θ : ℝ ↦ (α - expoMean α β) * θ) (α - expoMean α β) 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).const_mul (α - expoMean α β)
    convert (hq.fun_add hl).add_const β using 1
    ring
  have hlin : HasDerivAt (fun θ : ℝ ↦ (θ - 1) * (β - α)) (β - α) 1 := by
    simpa using ((hasDerivAt_id' (1 : ℝ)).sub_const 1).mul_const (β - α)
  have hed0 : HasDerivAt expDiv (1 / 2) ((1 - 1) * (β - α)) := by
    simpa using hasDerivAt_expDiv_zero
  have hed : HasDerivAt (fun θ : ℝ ↦ expDiv ((θ - 1) * (β - α))) ((1 / 2) * (β - α)) 1 := by
    change HasDerivAt (expDiv ∘ fun θ : ℝ ↦ (θ - 1) * (β - α)) ((1 / 2) * (β - α)) 1
    exact hed0.comp 1 hlin
  have hprod := (hv.exp.const_mul (β - α)).fun_mul hed
  have hexp0 : expDiv ((1 - 1) * (β - α)) = 1 := by simp [expDiv]
  have hv1 : -s ^ 2 * (1 : ℝ) ^ 2 / 2 + (α - expoMean α β) * 1 + β =
      -s ^ 2 / 2 - expoMean α β + α + β := by ring
  convert hprod.const_add (exp α - exp β) using 1
  rw [hexp0, hv1]
  ring

/-- Value of `expo_G` at `θ = 0`: `expo_G α β s 0 = 0`. -/
@[simp]
theorem expo_G_zero (α β s : ℝ) : expo_G α β s 0 = 0 := by
  rw [expo_G_def, ite_eq_right zero_ne_one]
  ring_nf

/-- Value of `expo_h` at `θ = 0` for `α ≠ β`: `expo_h α β s 0 = 0`. -/
theorem expo_h_zero {α β : ℝ} (hαβ : α ≠ β) (s : ℝ) : expo_h α β s 0 = 0 := by
  rw [expo_h_def, expoMean_eq_pos hαβ]
  have hD : exp α - exp β ≠ 0 := sub_ne_zero.mpr (exp_injective.ne hαβ)
  have hexp : exp ((0 - 1) * (β - α)) = exp α * (exp β)⁻¹ := by
    rw [← exp_neg, ← exp_add]
    congr 1
    ring
  have hB : exp β ≠ 0 := exp_ne_zero β
  rw [hexp]
  generalize exp α = A at hD ⊢
  generalize exp β = B at hD hB ⊢
  field_simp [hD, hB]
  ring

/-- `expo_G α β s` has derivative `0` at `θ = 0` for `α < β`. -/
theorem hasDerivAt_expo_G_zero {α β : ℝ} (hαβ : α < β) (s : ℝ) :
    HasDerivAt (expo_G α β s) 0 0 := by
  convert hasDerivAt_expo_G α β s zero_ne_one using 1
  rw [expo_h_zero hαβ.ne s, mul_zero]

/-- `deriv (expo_G α β s) 0 = 0` for `α < β`. -/
theorem expo_G_deriv_zero {α β : ℝ} (hαβ : α < β) (s : ℝ) :
    deriv (expo_G α β s) 0 = 0 :=
  (hasDerivAt_expo_G_zero hαβ s).deriv

private lemma tendsto_exp_quad_div_sub_one_atTop {a b c : ℝ} (ha : 0 < a) :
    Tendsto (fun θ : ℝ ↦ exp (-a * θ ^ 2 + b * θ + c) / (θ - 1)) atTop (𝓝 0) := by
  have hpoly : Tendsto (fun θ : ℝ ↦ -a * θ ^ 2 + b * θ + c) atTop atBot := by
    have hfun : (fun θ : ℝ ↦ -a * θ ^ 2 + b * θ + c) = fun θ ↦ θ * (-a * θ + b) + c := by
      ext θ; ring
    rw [hfun]
    have hl : Tendsto (fun θ : ℝ ↦ -a * θ + b) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)).atBot_add tendsto_const_nhds
    exact (tendsto_id.atTop_mul_atBot₀ hl).atBot_add tendsto_const_nhds
  have hexp : Tendsto (fun θ : ℝ ↦ exp (-a * θ ^ 2 + b * θ + c)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp hpoly
  have hinv : Tendsto (fun θ : ℝ ↦ (θ - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
  simpa [div_eq_mul_inv] using hexp.mul hinv

private lemma tendsto_exp_quad_div_sub_one_atBot {a b c : ℝ} (ha : 0 < a) :
    Tendsto (fun θ : ℝ ↦ exp (-a * θ ^ 2 + b * θ + c) / (θ - 1)) atBot (𝓝 0) := by
  have hpoly : Tendsto (fun θ : ℝ ↦ -a * θ ^ 2 + b * θ + c) atBot atBot := by
    have hfun : (fun θ : ℝ ↦ -a * θ ^ 2 + b * θ + c) =
        fun θ ↦ (-a * (-θ) ^ 2 + (-b) * (-θ) + c) := by ext θ; ring
    rw [hfun]
    have htop : Tendsto (fun t : ℝ ↦ -a * t ^ 2 + (-b) * t + c) atTop atBot := by
      have hf : (fun t : ℝ ↦ -a * t ^ 2 + (-b) * t + c) = fun t ↦ t * (-a * t + -b) + c := by
        ext t; ring
      rw [hf]
      have hl : Tendsto (fun t : ℝ ↦ -a * t + -b) atTop atBot :=
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)).atBot_add tendsto_const_nhds
      exact (tendsto_id.atTop_mul_atBot₀ hl).atBot_add tendsto_const_nhds
    exact htop.comp tendsto_neg_atBot_atTop
  have hexp : Tendsto (fun θ : ℝ ↦ exp (-a * θ ^ 2 + b * θ + c)) atBot (𝓝 0) :=
    tendsto_exp_atBot.comp hpoly
  have hinv : Tendsto (fun θ : ℝ ↦ (θ - 1)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atBot_zero.comp (tendsto_id.atBot_add tendsto_const_nhds)
  simpa [div_eq_mul_inv] using hexp.mul hinv

private lemma tendsto_expo_G_aux {α β s : ℝ} {f : Filter ℝ}
    (h1 : Tendsto (fun θ : ℝ ↦ exp (-(s ^ 2 / 2) * θ ^ 2 + (β - expoMean α β) * θ + α) / (θ - 1))
      f (𝓝 0))
    (h2 : Tendsto (fun θ : ℝ ↦ exp (-(s ^ 2 / 2) * θ ^ 2 + (α - expoMean α β) * θ + β) / (θ - 1))
      f (𝓝 0))
    (hf : ∀ᶠ θ in f, θ ≠ 1) :
    Tendsto (expo_G α β s) f (𝓝 (exp α - exp β)) := by
  have hev : (fun θ : ℝ ↦ exp α - exp β +
      (exp (-(s ^ 2 / 2) * θ ^ 2 + (β - expoMean α β) * θ + α) / (θ - 1) -
       exp (-(s ^ 2 / 2) * θ ^ 2 + (α - expoMean α β) * θ + β) / (θ - 1))) =ᶠ[f]
      expo_G α β s := by
    filter_upwards [hf] with θ hθ
    rw [expo_G_def, ite_eq_right hθ, sub_div]
    congr 2 <;> ring_nf
  have ht : Tendsto (fun θ : ℝ ↦ exp α - exp β +
      (exp (-(s ^ 2 / 2) * θ ^ 2 + (β - expoMean α β) * θ + α) / (θ - 1) -
       exp (-(s ^ 2 / 2) * θ ^ 2 + (α - expoMean α β) * θ + β) / (θ - 1))) f
      (𝓝 ((exp α - exp β) + (0 - 0))) :=
    (tendsto_const_nhds (x := exp α - exp β)).add (h1.sub h2)
  simpa using ht.congr' hev

/-- Limit of `expo_G α β s θ` as `θ → +∞` for `s ≠ 0`: `exp α - exp β`. -/
theorem tendsto_expo_G_atTop (α β : ℝ) {s : ℝ} (hs : s ≠ 0) :
    Tendsto (expo_G α β s) atTop (𝓝 (exp α - exp β)) := by
  have hs2 : 0 < s ^ 2 / 2 := half_pos (sq_pos_of_ne_zero hs)
  exact tendsto_expo_G_aux (tendsto_exp_quad_div_sub_one_atTop hs2)
    (tendsto_exp_quad_div_sub_one_atTop hs2)
    (eventually_atTop.2 ⟨(2 : ℝ), fun θ hθ ↦ by linarith⟩)

/-- Limit of `expo_G α β s θ` as `θ → -∞` for `s ≠ 0`: `exp α - exp β`. -/
theorem tendsto_expo_G_atBot (α β : ℝ) {s : ℝ} (hs : s ≠ 0) :
    Tendsto (expo_G α β s) atBot (𝓝 (exp α - exp β)) := by
  have hs2 : 0 < s ^ 2 / 2 := half_pos (sq_pos_of_ne_zero hs)
  exact tendsto_expo_G_aux (tendsto_exp_quad_div_sub_one_atBot hs2)
    (tendsto_exp_quad_div_sub_one_atBot hs2)
    (eventually_atBot.2 ⟨(0 : ℝ), fun θ hθ ↦ by linarith⟩)

/-- Value of `expo_h` at `θ = 1`: `expo_h α β s 1 = 0`. -/
@[simp]
theorem expo_h_one (α β s : ℝ) : expo_h α β s 1 = 0 := by
  rw [expo_h_def]
  simp only [one_pow, mul_one, sub_self, zero_mul, exp_zero]
  ring

private lemma hasDerivAt_quad_mul_exp (a b c ε θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (a * t ^ 2 + b * t + c) * exp ((t - 1) * ε))
      ((ε * a * θ ^ 2 + (2 * a + ε * b) * θ + (b + ε * c)) * exp ((θ - 1) * ε)) θ := by
  have hp : HasDerivAt (fun t : ℝ ↦ a * t ^ 2 + b * t + c) (2 * a * θ + b) θ := by
    have h1 := (hasDerivAt_pow 2 θ).const_mul a
    have h2 := (hasDerivAt_id' θ).const_mul b
    convert (h1.fun_add h2).add_const c using 1
    ring
  have he : HasDerivAt (fun t : ℝ ↦ exp ((t - 1) * ε)) (ε * exp ((θ - 1) * ε)) θ := by
    simpa [mul_comm] using (((hasDerivAt_id' θ).sub_const 1).mul_const ε).exp
  convert hp.fun_mul he using 1
  ring

/-- Explicit derivative of `expo_h α β s` at `θ`. -/
theorem hasDerivAt_expo_h (α β s θ : ℝ) :
    HasDerivAt (expo_h α β s)
      ((-(β - α) * s ^ 2 * θ ^ 2 +
          (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β)) * θ +
          (s ^ 2 + β - expoMean α β + (β - α) * (expoMean α β - β - 1))) *
          exp ((θ - 1) * (β - α)) +
        2 * s ^ 2 * θ - (s ^ 2 + α - expoMean α β)) θ := by
  have heq : expo_h α β s = fun t ↦
      (-s ^ 2 * t ^ 2 + (s ^ 2 + β - expoMean α β) * t + (expoMean α β - β - 1)) *
        exp ((t - 1) * (β - α)) +
      (s ^ 2 * t ^ 2 - (s ^ 2 + α - expoMean α β) * t - expoMean α β + α + 1) := by
    ext t; rw [expo_h_def]; ring
  rw [heq]
  have h1 := hasDerivAt_quad_mul_exp (-s ^ 2) (s ^ 2 + β - expoMean α β)
    (expoMean α β - β - 1) (β - α) θ
  have h2 : HasDerivAt (fun t : ℝ ↦ s ^ 2 * t ^ 2 - (s ^ 2 + α - expoMean α β) * t -
      expoMean α β + α + 1) (2 * s ^ 2 * θ - (s ^ 2 + α - expoMean α β)) θ := by
    have hp := (hasDerivAt_pow 2 θ).const_mul (s ^ 2)
    have hl := (hasDerivAt_id' θ).const_mul (s ^ 2 + α - expoMean α β)
    convert (((hp.fun_sub hl).sub_const (expoMean α β)).add_const α).add_const 1 using 1
    ring
  convert h1.fun_add h2 using 1
  ring

/-- Explicit second derivative of `expo_h α β s` at `θ`. -/
theorem hasDerivAt_deriv_expo_h (α β s θ : ℝ) :
    HasDerivAt (deriv (expo_h α β s))
      ((-(β - α) ^ 2 * s ^ 2 * θ ^ 2 +
          ((β - α) * (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β)) -
            2 * (β - α) * s ^ 2) * θ +
          (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β) +
            (β - α) * (s ^ 2 + β - expoMean α β + (β - α) * (expoMean α β - β - 1)))) *
          exp ((θ - 1) * (β - α)) +
        2 * s ^ 2) θ := by
  have hderiv_eq : deriv (expo_h α β s) = fun t ↦
      (-(β - α) * s ^ 2 * t ^ 2 +
          (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β)) * t +
          (s ^ 2 + β - expoMean α β + (β - α) * (expoMean α β - β - 1))) *
          exp ((t - 1) * (β - α)) +
        (2 * s ^ 2 * t - (s ^ 2 + α - expoMean α β)) := by
    ext t; rw [(hasDerivAt_expo_h α β s t).deriv]; ring
  rw [hderiv_eq]
  have h1 := hasDerivAt_quad_mul_exp (-(β - α) * s ^ 2)
    (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β))
    (s ^ 2 + β - expoMean α β + (β - α) * (expoMean α β - β - 1)) (β - α) θ
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * s ^ 2 * t - (s ^ 2 + α - expoMean α β)) (2 * s ^ 2) θ := by
    simpa using ((hasDerivAt_id' θ).const_mul (2 * s ^ 2)).sub_const (s ^ 2 + α - expoMean α β)
  convert h1.fun_add h2 using 1
  ring

/-- Vanishing of the first derivative of `expo_h α β s` at `θ = 1`. -/
@[simp]
theorem expo_h_deriv_one (α β s : ℝ) : deriv (expo_h α β s) 1 = 0 := by
  rw [(hasDerivAt_expo_h α β s 1).deriv]
  simp only [one_pow, mul_one, sub_self, zero_mul, exp_zero]
  ring

/-- Explicit formula for the second derivative of `expo_h α β s` at `θ = 1`. -/
theorem expo_h_deriv_two_one (α β s : ℝ) :
    deriv^[2] (expo_h α β s) 1 = (β - α) * (-2 * s ^ 2 + α + β - 2 * expoMean α β) := by
  change deriv (deriv (expo_h α β s)) 1 = _
  rw [(hasDerivAt_deriv_expo_h α β s 1).deriv]
  simp only [one_pow, mul_one, sub_self, zero_mul, exp_zero]
  ring

/-- Exact formula for the third derivative of `expo_h α β s`:
`deriv^[3] (expo_h α β s) θ = (β - α) * exp ((θ - 1) * (β - α)) * expo_P α β s θ`. -/
theorem expo_h_deriv_three (α β s θ : ℝ) :
    deriv^[3] (expo_h α β s) θ =
      (β - α) * exp ((θ - 1) * (β - α)) * expo_P α β s θ := by
  change deriv (deriv (deriv (expo_h α β s))) θ = _
  have hderiv2_eq : deriv (deriv (expo_h α β s)) = fun t ↦
      (-(β - α) ^ 2 * s ^ 2 * t ^ 2 +
          ((β - α) * (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β)) -
            2 * (β - α) * s ^ 2) * t +
          (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β) +
            (β - α) * (s ^ 2 + β - expoMean α β + (β - α) * (expoMean α β - β - 1)))) *
          exp ((t - 1) * (β - α)) +
        2 * s ^ 2 := by
    ext t; exact (hasDerivAt_deriv_expo_h α β s t).deriv
  rw [hderiv2_eq]
  have h1 := hasDerivAt_quad_mul_exp (-(β - α) ^ 2 * s ^ 2)
    ((β - α) * (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β)) - 2 * (β - α) * s ^ 2)
    (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β) +
      (β - α) * (s ^ 2 + β - expoMean α β + (β - α) * (expoMean α β - β - 1)))
    (β - α) θ
  rw [(h1.add_const (2 * s ^ 2)).deriv, expo_P_def, expo_A_def, expo_B_def, expo_C_def]
  ring

/-- Polynomial expansion of the discriminant `expo_Delta α β s`. -/
theorem expo_Delta_eq (α β s : ℝ) :
    expo_Delta α β s =
      (β - α) ^ 2 * (((β - α) ^ 2 + 12) * s ^ 4 -
        2 * (β - α) ^ 2 * (β - expoMean α β + 2) * s ^ 2 +
        (β - α) ^ 2 * (β - expoMean α β) ^ 2) := by
  rw [expo_Delta_def, expo_A_def, expo_B_def, expo_C_def]; ring

/-- Second derivative of `expo_G α β s` at `θ = 0`:
`deriv^[2] (expo_G α β s) 0 = (exp β - exp α) * (expoVar α β - s ^ 2)`. -/
theorem expo_G_deriv_two_zero {α β : ℝ} (hαβ : α < β) (s : ℝ) :
    deriv^[2] (expo_G α β s) 0 = (exp β - exp α) * (expoVar α β - s ^ 2) := by
  change deriv (deriv (expo_G α β s)) 0 = _
  let φ : ℝ → ℝ := fun t ↦
    1 / (t - 1) ^ 2 * exp (α * t + β) * exp (-s ^ 2 * t ^ 2 / 2 - expoMean α β * t)
  have hev : deriv (expo_G α β s) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ φ t * expo_h α β s t := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (zero_ne_one : (0 : ℝ) ≠ 1)] with t ht
    exact (hasDerivAt_expo_G α β s (mem_compl_singleton_iff.mp ht)).deriv
  have hφ_diff : DifferentiableAt ℝ φ 0 := by
    refine (((differentiableAt_const (1 : ℝ)).div
      (((differentiableAt_id.sub_const 1).pow 2)) (by norm_num)).mul ?_).mul ?_
    · exact ((differentiableAt_id.const_mul α).add_const β).exp
    · exact ((((differentiableAt_id.pow 2).const_mul (-s ^ 2)).div_const 2).sub
        (differentiableAt_id.const_mul (expoMean α β))).exp
  have hprod : HasDerivAt (fun t ↦ φ t * expo_h α β s t)
      (deriv φ 0 * expo_h α β s 0 + φ 0 * deriv (expo_h α β s) 0) 0 := by
    refine hφ_diff.hasDerivAt.fun_mul ?_
    exact (hasDerivAt_expo_h α β s 0).congr_deriv (hasDerivAt_expo_h α β s 0).deriv.symm
  rw [hev.deriv_eq, hprod.deriv, expo_h_zero hαβ.ne s, mul_zero, zero_add]
  have hφ0 : φ 0 = exp β := by simp [φ]
  rw [hφ0, (hasDerivAt_expo_h α β s 0).deriv, expoVar_def, expoMean_eq_pos hαβ.ne]
  have hD1 : exp α - exp β ≠ 0 := sub_ne_zero.mpr (exp_lt_exp.mpr hαβ).ne
  have hD2 : exp β - exp α ≠ 0 := sub_ne_zero.mpr (exp_lt_exp.mpr hαβ).ne'
  have hexp : exp ((0 - 1) * (β - α)) = exp α * (exp β)⁻¹ := by
    rw [← exp_neg, ← exp_add]; congr 1; ring
  have hsum : exp (α + β) = exp α * exp β := exp_add α β
  have hA : exp α ≠ 0 := exp_ne_zero α
  have hB : exp β ≠ 0 := exp_ne_zero β
  rw [hexp, hsum]
  generalize exp α = A at hD1 hD2 hA ⊢
  generalize exp β = B at hD1 hD2 hB ⊢
  field_simp [hD1, hD2, hA, hB]
  ring

end AuxiliaryFunctions

/-! ### 4. Critical-Point Identities at `s_c = √(expoOptVP α β)` and `θ_c = 2` -/

section CriticalPoint

/-- At `s_c = √(expoOptVP α β)`, `s_c² = expoOptVP α β`. -/
private lemma sq_sqrt_expoOptVP {α β : ℝ} (hαβ : α < β) :
    (√(expoOptVP α β)) ^ 2 = expoOptVP α β :=
  Real.sq_sqrt (expoOptVP_pos hαβ).le

/-- At `s_c = √(expoOptVP α β)`, the second derivative of `expo_h α β s_c` vanishes at `θ = 1`. -/
theorem expo_h_deriv_two_one_optVP {α β : ℝ} (hαβ : α < β) :
    deriv^[2] (expo_h α β √(expoOptVP α β)) 1 = 0 := by
  rw [expo_h_deriv_two_one, sq_sqrt_expoOptVP hαβ]
  have h2 := two_mul_expoOptVP hαβ
  calc (β - α) * (-2 * expoOptVP α β + α + β - 2 * expoMean α β)
      = (β - α) * (-(2 * expoOptVP α β) + (α + β - 2 * expoMean α β)) := by ring
    _ = 0 := by rw [h2]; ring

/-- At `s_c = √(expoOptVP α β)`, `expo_h α β s_c 2 = 0`. -/
theorem expo_h_two_optVP {α β : ℝ} (hαβ : α < β) :
    expo_h α β √(expoOptVP α β) 2 = 0 := by
  have h2s : 2 * expoOptVP α β = α + β - 2 * expoMean α β := two_mul_expoOptVP hαβ
  have h0 := expo_h_zero hαβ.ne √(expoOptVP α β)
  have hE1 : exp ((0 - 1) * (β - α)) = (exp (β - α))⁻¹ := by rw [← exp_neg]; congr 1; ring
  have hE2 : exp ((2 - 1) * (β - α)) = exp (β - α) := by congr 1; ring
  have hE : exp (β - α) ≠ 0 := exp_ne_zero _
  rw [expo_h_def, hE1] at h0
  rw [expo_h_def, sq_sqrt_expoOptVP hαβ, hE2]
  generalize exp (β - α) = E at h0 hE ⊢
  field_simp [hE] at h0
  linear_combination -h0 + (1 - E) * h2s

/-- At `s_c = √(expoOptVP α β)`, `expo_G α β s_c 2 = 0`. -/
theorem expo_G_two_optVP {α β : ℝ} (hαβ : α < β) :
    expo_G α β √(expoOptVP α β) 2 = 0 := by
  rw [expo_G_def, ite_eq_right (by norm_num : (2 : ℝ) ≠ 1), sq_sqrt_expoOptVP hαβ]
  have h2s : 2 * expoOptVP α β = α + β - 2 * expoMean α β := two_mul_expoOptVP hαβ
  have he1 : -expoOptVP α β * (2 : ℝ) ^ 2 / 2 + (β - expoMean α β) * 2 + α = β := by linarith
  have he2 : -expoOptVP α β * (2 : ℝ) ^ 2 / 2 + (α - expoMean α β) * 2 + β = α := by linarith
  rw [he1, he2]
  norm_num

/-- At `s_c = √(expoOptVP α β)`, `expo_G α β s_c` has derivative `0` at `θ_c = 2`. -/
theorem hasDerivAt_expo_G_two_optVP {α β : ℝ} (hαβ : α < β) :
    HasDerivAt (expo_G α β √(expoOptVP α β)) 0 2 := by
  convert hasDerivAt_expo_G α β √(expoOptVP α β) (by norm_num : (2 : ℝ) ≠ 1) using 1
  rw [expo_h_two_optVP hαβ, mul_zero]

/-- At `s_c = √(expoOptVP α β)`, `deriv (expo_G α β s_c) 2 = 0`. -/
theorem expo_G_deriv_two_optVP {α β : ℝ} (hαβ : α < β) :
    deriv (expo_G α β √(expoOptVP α β)) 2 = 0 :=
  (hasDerivAt_expo_G_two_optVP hαβ).deriv

/-- At `s_c = √(expoOptVP α β)` and `0 ≤ α < β`, `expo_g α β s_c 2 = 0`. -/
theorem expo_g_two_optVP {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) :
    expo_g α β √(expoOptVP α β) 2 = 0 := by
  rw [expo_g_eq hα hαβ, expo_G_two_optVP hαβ, mul_zero]

/-- At `s_c = √(expoOptVP α β)` and `0 ≤ α < β`, `deriv (expo_g α β s_c) 2 = 0`. -/
theorem expo_g_deriv_two_optVP {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) :
    deriv (expo_g α β √(expoOptVP α β)) 2 = 0 := by
  have heq : expo_g α β √(expoOptVP α β) =
      fun θ ↦ exp (√(expoOptVP α β) ^ 2 * θ ^ 2 / 2) / (exp β - exp α) *
        expo_G α β √(expoOptVP α β) θ :=
    funext (expo_g_eq hα hαβ √(expoOptVP α β))
  rw [heq]
  have hpre : DifferentiableAt ℝ
      (fun θ : ℝ ↦ exp (√(expoOptVP α β) ^ 2 * θ ^ 2 / 2) / (exp β - exp α)) 2 :=
    ((((differentiableAt_pow 2).const_mul _).div_const 2).exp).div_const _
  have hprod := hpre.hasDerivAt.fun_mul (hasDerivAt_expo_G_two_optVP hαβ)
  rw [expo_G_two_optVP hαβ, mul_zero, mul_zero, add_zero] at hprod
  exact hprod.deriv

end CriticalPoint

end Papers.arxiv_2403_08628
