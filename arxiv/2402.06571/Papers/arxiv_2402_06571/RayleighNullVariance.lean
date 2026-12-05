module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smitha S., Sudheesh K. Kattumannil,
   Sreedevi E. P, "Weighted cumulative residual Entropy Generating Function and its properties",
   arXiv:2402.06571, https://arxiv.org/abs/2402.06571. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.06571/README.md.
-/

public import Papers.arxiv_2402_06571.DepartureMeasure
public import Papers.arxiv_2402_06571.RayleighTest

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Null-Hypothesis Asymptotic Normality and Exact `s = 1` Null Variance

Formalization of Corollary 1 and the `s = 1` null benchmark evaluation in Sections 4–5 of Smitha S.,
Sudheesh K. Kattumannil, and Sreedevi E. P (`arXiv:2402.06571`), establishing null-hypothesis
convergence in distribution of `√n * rayleighTestStat s` under `rayleighMeasure θ` and the exact
nondegenerate `s = 1` null variance `θ ^ 4 / 12` (limiting variance `θ ^ 4 / 3`).

## Main declarations

- `tendstoInDistribution_rayleighTestStat_rayleighMeasure`: null-hypothesis CLT under
  `rayleighMeasure θ` (Corollary 1).
- `rayleighTestScore_rayleighMeasure_one_of_nonneg`: closed-form `s = 1` null score evaluation.
- `rayleighTestAsympVar_rayleighMeasure_one`, `rayleighTestAsympVar_rayleighMeasure_one_pos`,
  `limVar_rayleighTestStat_rayleighMeasure_one`: exact `s = 1` null variance `θ ^ 4 / 12` and
  limiting variance `θ ^ 4 / 3`.

## Source correspondence

Cited from `main.tex` (`arXiv:2402.06571`, Sections 4–5):
- Corollary 1 (`main.tex:393-395`): `tendstoInDistribution_rayleighTestStat_rayleighMeasure`.
- Section 5 (`s = 1` null benchmark, `main.tex:408`):
  `rayleighTestScore_rayleighMeasure_one_of_nonneg`, `rayleighTestAsympVar_rayleighMeasure_one`,
  `rayleighTestAsympVar_rayleighMeasure_one_pos`, `limVar_rayleighTestStat_rayleighMeasure_one`.

## Formalization notes

In `main.tex` (`arXiv:2402.06571`, Section 4, line 394):
- Corollary 1 writes the limiting null variance of `\sqrt{n}\widehat{\Delta}` as `\sigma_0^2`
  rather than `(s + 1)^2 \sigma_0^2` from Theorem 7.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_06571

/-! ### Null-hypothesis CLT and `s = 1` null variance -/

section NullAsymptotics

/-- Null-hypothesis asymptotic normality of `√n * rayleighTestStat s x` under `rayleighMeasure θ`
for `0 < θ` (Corollary 1). -/
theorem tendstoInDistribution_rayleighTestStat_rayleighMeasure {θ : ℝ} (hθ : 0 < θ)
    (s : ℕ) [NeZero s] :
    @TendstoInDistribution ℕ ℝ ℝ (fun n ↦ Fin n → ℝ) _ _ _ _ _
      (fun (n : ℕ) (x : Fin n → ℝ) ↦ √(n : ℝ) * rayleighTestStat s x)
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ rayleighMeasure θ)
      (fun _ ↦ @Measure.pi.instIsProbabilityMeasure _ _ _ _
        (fun _ ↦ rayleighMeasure θ) (fun _ ↦ isProbabilityMeasure_rayleighMeasure hθ))
      (gaussianReal 0 (NNReal.mk
        (((s + 1 : ℝ) ^ 2) * rayleighTestAsympVar (rayleighMeasure θ) s)
        (mul_nonneg (sq_nonneg _) (rayleighTestAsympVar_nonneg (rayleighMeasure θ) s))))
      inferInstance := by
  let _ : IsProbabilityMeasure (rayleighMeasure θ) := isProbabilityMeasure_rayleighMeasure hθ
  have h4 : MemLp id 4 (rayleighMeasure θ) := by
    refine (memLp_norm_rpow_iff (p := 4) (q := 4) measurable_id.aestronglyMeasurable
      (by norm_num) (by norm_num)).mp ?_
    rw [ENNReal.div_self (by norm_num) (by norm_num), memLp_one_iff_integrable]
    have hint4 := integrable_pow_rayleighMeasure θ 4
    refine hint4.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [id_eq, Real.norm_eq_abs, show ENNReal.toReal 4 = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, ← sq_abs x]
    ring
  have hclt := tendstoInDistribution_rayleighTestStat (rayleighMeasure_Iio_zero θ) h4 s
  have hdelta : deltaDeparture (rayleighMeasure θ) (s : ℝ) = 0 :=
    deltaDeparture_rayleighMeasure hθ (Nat.cast_pos.mpr (NeZero.pos s))
  simpa only [hdelta, sub_zero] using hclt

/-- Closed-form score evaluation at `s = 1` for `rayleighMeasure θ` on `[0, ∞)`. -/
theorem rayleighTestScore_rayleighMeasure_one_of_nonneg {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    rayleighTestScore (rayleighMeasure θ) 1 x =
      4 * θ ^ 2 - 4 * θ ^ 2 * Real.exp (-x ^ 2 / (2 * θ ^ 2)) - (1 / 2 : ℝ) * x ^ 2 := by
  let _ : IsProbabilityMeasure (rayleighMeasure θ) := isProbabilityMeasure_rayleighMeasure hθ
  have hpdf_meas : AEMeasurable (rayleighPDFReal θ) volume :=
    (measurable_rayleighPDFReal θ).aemeasurable
  have hpdf_nn : 0 ≤ᵐ[volume] rayleighPDFReal θ :=
    Filter.Eventually.of_forall (rayleighPDFReal_nonneg θ)
  have hint_Ioc : ∫ y in Set.Ioc 0 x, y ^ 2 ∂(rayleighMeasure θ) =
      2 * θ ^ 2 - (x ^ 2 + 2 * θ ^ 2) * Real.exp (-x ^ 2 / (2 * θ ^ 2)) := by
    let g : ℝ → ℝ := (Set.Ioc 0 x).indicator fun y ↦ y ^ 2
    rw [← integral_indicator measurableSet_Ioc, rayleighMeasure_eq_withDensity θ,
      TauCeti.Probability.integral_withDensity_ofReal hpdf_meas hpdf_nn]
    have hmul : (fun y : ℝ ↦ rayleighPDFReal θ y • g y) =
        (Set.Ioc 0 x).indicator fun y ↦ rayleighPDFReal θ y * y ^ 2 := by
      ext y
      simp [g, smul_eq_mul, Set.indicator_apply]
    rw [hmul, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hx]
    have hcongr : Set.EqOn (fun y : ℝ ↦ rayleighPDFReal θ y * y ^ 2)
        (fun y : ℝ ↦ (y ^ 3 / θ ^ 2) * Real.exp (-y ^ 2 / (2 * θ ^ 2))) (Set.uIcc 0 x) := by
      intro y hy
      rw [Set.uIcc_of_le hx] at hy
      dsimp only
      rcases hy.1.eq_or_lt with rfl | hypos
      · simp
      · rw [rayleighPDFReal_of_pos hθ hypos]
        ring
    have hcont : Continuous fun y : ℝ ↦ (y ^ 3 / θ ^ 2) * Real.exp (-y ^ 2 / (2 * θ ^ 2)) := by
      fun_prop
    have hderiv : ∀ y ∈ Set.uIcc 0 x,
        HasDerivAt (fun z : ℝ ↦ -(z ^ 2 + 2 * θ ^ 2) * Real.exp (-z ^ 2 / (2 * θ ^ 2)))
          ((y ^ 3 / θ ^ 2) * Real.exp (-y ^ 2 / (2 * θ ^ 2))) y := fun y _ ↦ by
      have hpoly : HasDerivAt (fun z : ℝ ↦ -(z ^ 2 + 2 * θ ^ 2)) (-(2 * y)) y :=
        (((hasDerivAt_pow 2 y).add_const (2 * θ ^ 2)).neg).congr_deriv (by ring)
      have hexp_arg : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / (2 * θ ^ 2)) (-y / θ ^ 2) y := by
        have hp := (hasDerivAt_pow 2 y).const_mul (-1 / (2 * θ ^ 2))
        have heq : (fun z : ℝ ↦ (-1 / (2 * θ ^ 2)) * z ^ 2) =
            fun z : ℝ ↦ -z ^ 2 / (2 * θ ^ 2) := by
          ext z; ring
        rw [heq] at hp
        refine hp.congr_deriv ?_
        have hθ_ne : θ ≠ 0 := hθ.ne'
        field_simp
        ring
      refine (hpoly.mul hexp_arg.exp).congr_deriv ?_
      have hθ_ne : θ ≠ 0 := hθ.ne'
      field_simp
      ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, neg_zero,
      zero_div, Real.exp_zero, mul_one, sub_neg_eq_add]
    ring
  rw [rayleighTestScore_def]
  simp only [Nat.cast_one, tsub_self, Nat.cast_zero, zero_mul, pow_zero, pow_one, mul_one]
  rw [survivalFun_rayleighMeasure_of_nonneg hθ hx, hint_Ioc]
  ring

private lemma integral_Ioi_cube_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ 3 * Real.exp (-a * x ^ 2) = 1 / (2 * a ^ 2) := by
  have hint1 : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-(a / 2) * x ^ 2)) (Set.Ioi 0) :=
    (integrable_mul_exp_neg_mul_sq (by positivity)).integrableOn
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ 3 * Real.exp (-a * x ^ 2)) (Set.Ioi 0) := by
    refine (hint1.const_mul (2 / a)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hadd : (a / 2) * x ^ 2 ≤ Real.exp ((a / 2) * x ^ 2) := by
      linarith [Real.add_one_le_exp ((a / 2) * x ^ 2)]
    have hexp_bound : x ^ 2 * Real.exp (-(a / 2) * x ^ 2) ≤ 2 / a := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      refine (div_le_div_iff₀ (Real.exp_pos _) ha).mpr ?_
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le 3) (Real.exp_pos _).le)]
    calc
      x ^ 3 * Real.exp (-a * x ^ 2)
          = (x ^ 2 * Real.exp (-(a / 2) * x ^ 2)) * (x * Real.exp (-(a / 2) * x ^ 2)) := by
            rw [mul_mul_mul_comm, ← Real.exp_add]
            have hexp : -(a / 2) * x ^ 2 + -(a / 2) * x ^ 2 = -a * x ^ 2 := by ring
            rw [hexp]
            ring
      _ ≤ (2 / a) * (x * Real.exp (-(a / 2) * x ^ 2)) :=
            mul_le_mul_of_nonneg_right hexp_bound (mul_nonneg hx.le (Real.exp_pos _).le)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun z : ℝ ↦ -(z ^ 2 / (2 * a) + 1 / (2 * a ^ 2)) * Real.exp (-a * z ^ 2))
        (x ^ 3 * Real.exp (-a * x ^ 2)) x := fun x _ ↦ by
    have hpoly : HasDerivAt (fun z : ℝ ↦ -(z ^ 2 / (2 * a) + 1 / (2 * a ^ 2)))
        (-(2 * x / (2 * a))) x :=
      ((((hasDerivAt_pow 2 x).div_const (2 * a)).add_const (1 / (2 * a ^ 2))).neg).congr_deriv
        (by ring)
    have harg : HasDerivAt (fun z : ℝ ↦ -a * z ^ 2) (-a * (2 * x)) x :=
      ((hasDerivAt_pow 2 x).const_mul (-a)).congr_deriv (by ring)
    refine (hpoly.mul harg.exp).congr_deriv ?_
    have ha_ne : a ≠ 0 := ha.ne'
    field_simp
    ring
  have hlim : Tendsto (fun z : ℝ ↦ -(z ^ 2 / (2 * a) + 1 / (2 * a ^ 2)) * Real.exp (-a * z ^ 2))
      atTop (𝓝 0) := by
    have hquad : Tendsto (fun z : ℝ ↦ a * z ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).const_mul_atTop ha
    have h1 : Tendsto (fun z : ℝ ↦ -(1 / (2 * a ^ 2)) *
        ((a * z ^ 2) ^ 1 * Real.exp (-(a * z ^ 2)))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hquad).const_mul
          (-(1 / (2 * a ^ 2)))
    have h2 : Tendsto (fun z : ℝ ↦ -(1 / (2 * a ^ 2)) * Real.exp (-(a * z ^ 2)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hquad).const_mul (-(1 / (2 * a ^ 2)))
    have hsum := h1.add h2
    rw [zero_add] at hsum
    refine hsum.congr fun z ↦ ?_
    have ha_ne : a ≠ 0 := ha.ne'
    field_simp
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add,
    mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg]

private lemma integral_Ioi_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-a * x ^ 2) = 1 / (2 * a) := by
  have hint : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-a * x ^ 2)) (Set.Ioi 0) :=
    (integrable_mul_exp_neg_mul_sq ha).integrableOn
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun z : ℝ ↦ -(1 / (2 * a)) * Real.exp (-a * z ^ 2))
        (x * Real.exp (-a * x ^ 2)) x := fun x _ ↦ by
    have harg : HasDerivAt (fun z : ℝ ↦ -a * z ^ 2) (-a * (2 * x)) x :=
      ((hasDerivAt_pow 2 x).const_mul (-a)).congr_deriv (by ring)
    refine (harg.exp.const_mul (-(1 / (2 * a)))).congr_deriv ?_
    have ha_ne : a ≠ 0 := ha.ne'
    field_simp
  have hlim : Tendsto (fun z : ℝ ↦ -(1 / (2 * a)) * Real.exp (-a * z ^ 2)) atTop (𝓝 0) := by
    have hquad : Tendsto (fun z : ℝ ↦ a * z ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).const_mul_atTop ha
    have hexp : Tendsto (fun z : ℝ ↦ Real.exp (-a * z ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hquad
    simpa only [mul_zero] using hexp.const_mul (-(1 / (2 * a)))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, mul_one, zero_sub, neg_neg]

private lemma integral_rayleighMeasure_mul_exp {θ : ℝ} (hθ : 0 < θ) {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, Real.exp (-a * x ^ 2) ∂(rayleighMeasure θ) =
      1 / (1 + 2 * a * θ ^ 2) := by
  have hpdf_meas : AEMeasurable (rayleighPDFReal θ) volume :=
    (measurable_rayleighPDFReal θ).aemeasurable
  have hpdf_nn : 0 ≤ᵐ[volume] rayleighPDFReal θ :=
    Filter.Eventually.of_forall (rayleighPDFReal_nonneg θ)
  rw [rayleighMeasure_eq_withDensity θ,
    TauCeti.Probability.integral_withDensity_ofReal hpdf_meas hpdf_nn]
  have hzero_Iic : ∫ x in Set.Iic (0 : ℝ),
      rayleighPDFReal θ x • Real.exp (-a * x ^ 2) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x (hx : x ≤ 0) ↦ ?_
    simp [rayleighPDFReal_of_nonpos hx]
  have hb : 0 < a + 1 / (2 * θ ^ 2) := by positivity
  have hint_pos : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-(a + 1 / (2 * θ ^ 2)) * x ^ 2))
      (Set.Ioi 0) := (integrable_mul_exp_neg_mul_sq hb).integrableOn
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), rayleighPDFReal θ x • Real.exp (-a * x ^ 2) =
      (1 / θ ^ 2) * ∫ x in Set.Ioi (0 : ℝ),
        x * Real.exp (-(a + 1 / (2 * θ ^ 2)) * x ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [smul_eq_mul, rayleighPDFReal_of_pos hθ hx]
    have hexp : -x ^ 2 / (2 * θ ^ 2) + -a * x ^ 2 = -(a + 1 / (2 * θ ^ 2)) * x ^ 2 := by ring
    calc
      x / θ ^ 2 * Real.exp (-x ^ 2 / (2 * θ ^ 2)) * Real.exp (-a * x ^ 2)
          = (1 / θ ^ 2) * (x * (Real.exp (-x ^ 2 / (2 * θ ^ 2)) * Real.exp (-a * x ^ 2))) := by
            ring
      _ = (1 / θ ^ 2) * (x * Real.exp (-(a + 1 / (2 * θ ^ 2)) * x ^ 2)) := by
            rw [← Real.exp_add, hexp]
  have hint_all : Integrable (fun x : ℝ ↦ rayleighPDFReal θ x • Real.exp (-a * x ^ 2)) volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    refine ⟨?_, ?_⟩
    · refine IntegrableOn.congr_fun (integrableOn_zero (μ := volume) (s := Set.Iic (0 : ℝ)))
        (fun x (hx : x ≤ 0) ↦ ?_) measurableSet_Iic
      simp [rayleighPDFReal_of_nonpos hx]
    · refine IntegrableOn.congr_fun (hint_pos.const_mul (1 / θ ^ 2))
        (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
      rw [smul_eq_mul, rayleighPDFReal_of_pos hθ hx]
      have hexp : -(a + 1 / (2 * θ ^ 2)) * x ^ 2 = -x ^ 2 / (2 * θ ^ 2) + -a * x ^ 2 := by ring
      rw [hexp, Real.exp_add]
      ring
  have hsplit := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint_all
  rw [Set.compl_Iic, hzero_Iic, zero_add] at hsplit
  rw [← hsplit, hcongr, integral_Ioi_mul_exp_neg_mul_sq hb]
  have hθ_ne : θ ≠ 0 := hθ.ne'
  have hb_ne : a + 1 / (2 * θ ^ 2) ≠ 0 := hb.ne'
  have hden_ne : 1 + 2 * a * θ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma integral_rayleighMeasure_sq_mul_exp {θ : ℝ} (hθ : 0 < θ) {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) ∂(rayleighMeasure θ) =
      2 * θ ^ 2 / (1 + 2 * a * θ ^ 2) ^ 2 := by
  have hpdf_meas : AEMeasurable (rayleighPDFReal θ) volume :=
    (measurable_rayleighPDFReal θ).aemeasurable
  have hpdf_nn : 0 ≤ᵐ[volume] rayleighPDFReal θ :=
    Filter.Eventually.of_forall (rayleighPDFReal_nonneg θ)
  rw [rayleighMeasure_eq_withDensity θ,
    TauCeti.Probability.integral_withDensity_ofReal hpdf_meas hpdf_nn]
  have hb : 0 < a + 1 / (2 * θ ^ 2) := by positivity
  have hint_pos : IntegrableOn (fun x : ℝ ↦ x ^ 3 * Real.exp (-(a + 1 / (2 * θ ^ 2)) * x ^ 2))
      (Set.Ioi 0) := by
    have hint1 : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-((a + 1 / (2 * θ ^ 2)) / 2) * x ^ 2))
        (Set.Ioi 0) := (integrable_mul_exp_neg_mul_sq (by positivity)).integrableOn
    refine (hint1.const_mul (2 / (a + 1 / (2 * θ ^ 2)))).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    let c := a + 1 / (2 * θ ^ 2)
    have hadd : (c / 2) * x ^ 2 ≤ Real.exp ((c / 2) * x ^ 2) := by
      linarith [Real.add_one_le_exp ((c / 2) * x ^ 2)]
    have hexp_bound : x ^ 2 * Real.exp (-(c / 2) * x ^ 2) ≤ 2 / c := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      refine (div_le_div_iff₀ (Real.exp_pos _) hb).mpr ?_
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le 3) (Real.exp_pos _).le)]
    calc
      x ^ 3 * Real.exp (-c * x ^ 2)
          = (x ^ 2 * Real.exp (-(c / 2) * x ^ 2)) * (x * Real.exp (-(c / 2) * x ^ 2)) := by
            rw [mul_mul_mul_comm, ← Real.exp_add]
            have hexp : -(c / 2) * x ^ 2 + -(c / 2) * x ^ 2 = -c * x ^ 2 := by ring
            rw [hexp]
            ring
      _ ≤ (2 / c) * (x * Real.exp (-(c / 2) * x ^ 2)) :=
            mul_le_mul_of_nonneg_right hexp_bound (mul_nonneg hx.le (Real.exp_pos _).le)
  have hint_all : Integrable
      (fun x : ℝ ↦ rayleighPDFReal θ x • (x ^ 2 * Real.exp (-a * x ^ 2))) volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    refine ⟨?_, ?_⟩
    · refine IntegrableOn.congr_fun (integrableOn_zero (μ := volume) (s := Set.Iic (0 : ℝ)))
        (fun x (hx : x ≤ 0) ↦ ?_) measurableSet_Iic
      simp [rayleighPDFReal_of_nonpos hx]
    · refine IntegrableOn.congr_fun (hint_pos.const_mul (1 / θ ^ 2))
        (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
      rw [smul_eq_mul, rayleighPDFReal_of_pos hθ hx]
      have hexp : -(a + 1 / (2 * θ ^ 2)) * x ^ 2 = -x ^ 2 / (2 * θ ^ 2) + -a * x ^ 2 := by ring
      rw [hexp, Real.exp_add]
      ring
  have hzero_Iic : ∫ x in Set.Iic (0 : ℝ),
      rayleighPDFReal θ x • (x ^ 2 * Real.exp (-a * x ^ 2)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x (hx : x ≤ 0) ↦ by
      simp [rayleighPDFReal_of_nonpos hx]
  have hsplit := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint_all
  rw [Set.compl_Iic, hzero_Iic, zero_add] at hsplit
  have hcongr : ∫ x in Set.Ioi (0 : ℝ),
      rayleighPDFReal θ x • (x ^ 2 * Real.exp (-a * x ^ 2)) =
      (1 / θ ^ 2) * ∫ x in Set.Ioi (0 : ℝ),
        x ^ 3 * Real.exp (-(a + 1 / (2 * θ ^ 2)) * x ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [smul_eq_mul, rayleighPDFReal_of_pos hθ hx]
    have hexp : -x ^ 2 / (2 * θ ^ 2) + -a * x ^ 2 = -(a + 1 / (2 * θ ^ 2)) * x ^ 2 := by ring
    calc
      x / θ ^ 2 * Real.exp (-x ^ 2 / (2 * θ ^ 2)) * (x ^ 2 * Real.exp (-a * x ^ 2))
          = (1 / θ ^ 2) * (x ^ 3 * (Real.exp (-x ^ 2 / (2 * θ ^ 2)) * Real.exp (-a * x ^ 2))) := by
            ring
      _ = (1 / θ ^ 2) * (x ^ 3 * Real.exp (-(a + 1 / (2 * θ ^ 2)) * x ^ 2)) := by
            rw [← Real.exp_add, hexp]
  rw [← hsplit, hcongr, integral_Ioi_cube_mul_exp_neg_mul_sq hb]
  have hθ_ne : θ ≠ 0 := hθ.ne'
  have hb_ne : a + 1 / (2 * θ ^ 2) ≠ 0 := hb.ne'
  have hden_ne : 1 + 2 * a * θ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma integral_pow_four_rayleighMeasure {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : ℝ, x ^ 4 ∂(rayleighMeasure θ) = 8 * θ ^ 4 := by
  have hlam : 0 < Real.sqrt 2 * θ := mul_pos (Real.sqrt_pos.mpr two_pos) hθ
  rw [rayleighMeasure_def, TauCeti.Probability.integral_pow_weibullMeasure two_pos hlam 4,
    Nat.cast_ofNat, show (1 : ℝ) + 4 / 2 = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_two, mul_one, mul_pow, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
    Real.sq_sqrt zero_le_two]
  ring

/-- Exact `s = 1` asymptotic null variance:
`rayleighTestAsympVar (rayleighMeasure θ) 1 = θ ^ 4 / 12` for `0 < θ`. -/
theorem rayleighTestAsympVar_rayleighMeasure_one {θ : ℝ} (hθ : 0 < θ) :
    rayleighTestAsympVar (rayleighMeasure θ) 1 = θ ^ 4 / 12 := by
  let _ : IsProbabilityMeasure (rayleighMeasure θ) := isProbabilityMeasure_rayleighMeasure hθ
  let μ := rayleighMeasure θ
  let f₁ : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2 / (2 * θ ^ 2))
  let f₂ : ℝ → ℝ := fun x ↦ x ^ 2
  let g : ℝ → ℝ := fun x ↦ 4 * θ ^ 2 * f₁ x + (1 / 2 : ℝ) * f₂ x
  have hae : rayleighTestScore μ 1 =ᵐ[μ] fun x ↦ 4 * θ ^ 2 - g x := by
    have hnonneg : ∀ᵐ x ∂μ, 0 ≤ x := by
      rw [ae_iff]
      convert rayleighMeasure_Iio_zero θ using 2
      ext x
      simp
    filter_upwards [hnonneg] with x hx
    rw [rayleighTestScore_rayleighMeasure_one_of_nonneg hθ hx]
    dsimp [g, f₁, f₂]
    ring
  have hf₁_mem : MemLp f₁ 2 μ := by
    refine MemLp.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
      (by positivity))
  have hf₂_mem : MemLp f₂ 2 μ := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    simpa only [f₂, ← pow_mul] using integrable_pow_rayleighMeasure θ 4
  have hg_mem : MemLp g 2 μ := (hf₁_mem.const_mul (4 * θ ^ 2)).add (hf₂_mem.const_mul (1 / 2))
  have hvar_eq : Var[rayleighTestScore μ 1; μ] = Var[g; μ] := by
    rw [variance_congr hae]
    have heq : (fun x : ℝ ↦ 4 * θ ^ 2 - g x) = fun x : ℝ ↦ (-g) x + 4 * θ ^ 2 := by
      ext x; simp only [Pi.neg_apply]; ring
    rw [heq, variance_add_const hg_mem.aestronglyMeasurable.neg (4 * θ ^ 2), variance_neg]
  have hf₁_int : Integrable f₁ μ := hf₁_mem.integrable one_le_two
  have hf₂_int : Integrable f₂ μ := hf₂_mem.integrable one_le_two
  have ha1 : 0 < 1 / (2 * θ ^ 2) := by positivity
  have ha2 : 0 < 1 / θ ^ 2 := by positivity
  have he₁ : ∫ x, f₁ x ∂μ = 1 / 2 := by
    have hcongr : (fun x ↦ f₁ x) = fun x ↦ Real.exp (-(1 / (2 * θ ^ 2)) * x ^ 2) := by
      ext x; dsimp [f₁]; congr 1; ring
    rw [hcongr, integral_rayleighMeasure_mul_exp hθ ha1]
    have hθ_ne : θ ≠ 0 := hθ.ne'
    field_simp
    ring
  have he₂ : ∫ x, f₂ x ∂μ = 2 * θ ^ 2 := integral_sq_rayleighMeasure hθ
  have he₁₁ : ∫ x, f₁ x ^ 2 ∂μ = 1 / 3 := by
    have hcongr : (fun x ↦ f₁ x ^ 2) = fun x ↦ Real.exp (-(1 / θ ^ 2) * x ^ 2) := by
      ext x
      dsimp [f₁]
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hcongr, integral_rayleighMeasure_mul_exp hθ ha2]
    have hθ_ne : θ ≠ 0 := hθ.ne'
    field_simp
    ring
  have he₁₂ : ∫ x, f₁ x * f₂ x ∂μ = θ ^ 2 / 2 := by
    have hcongr : (fun x ↦ f₁ x * f₂ x) =
        fun x ↦ x ^ 2 * Real.exp (-(1 / (2 * θ ^ 2)) * x ^ 2) := by
      ext x; dsimp [f₁, f₂]; rw [mul_comm]; congr 2; ring
    rw [hcongr, integral_rayleighMeasure_sq_mul_exp hθ ha1]
    have hθ_ne : θ ≠ 0 := hθ.ne'
    field_simp
    ring
  have he₂₂ : ∫ x, f₂ x ^ 2 ∂μ = 8 * θ ^ 4 := by
    simpa only [f₂, ← pow_mul] using integral_pow_four_rayleighMeasure hθ
  have hg1 : ∫ x, g x ∂μ = 3 * θ ^ 2 := by
    dsimp [g]
    rw [integral_add (hf₁_int.const_mul _) (hf₂_int.const_mul _), integral_const_mul,
      integral_const_mul, he₁, he₂]
    ring
  have hf₁₂_int : Integrable (fun x ↦ f₁ x * f₂ x) μ := by
    refine hf₂_int.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    have hb1 : f₁ x ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg x))]
    exact mul_le_of_le_one_left (sq_nonneg x) hb1
  have hg2 : ∫ x, g x ^ 2 ∂μ = (28 / 3 : ℝ) * θ ^ 4 := by
    have hsq_eq : (fun x ↦ g x ^ 2) = fun x ↦
        (16 * θ ^ 4) * f₁ x ^ 2 + (4 * θ ^ 2) * (f₁ x * f₂ x) + (1 / 4 : ℝ) * f₂ x ^ 2 := by
      ext x; dsimp [g]; ring
    have h1 : Integrable (fun x ↦ (16 * θ ^ 4) * f₁ x ^ 2) μ :=
      hf₁_mem.integrable_sq.const_mul _
    have h2 : Integrable (fun x ↦ (4 * θ ^ 2) * (f₁ x * f₂ x)) μ :=
      hf₁₂_int.const_mul _
    have h12 : Integrable (fun x ↦ (16 * θ ^ 4) * f₁ x ^ 2 + (4 * θ ^ 2) * (f₁ x * f₂ x)) μ :=
      h1.add h2
    have h3 : Integrable (fun x ↦ (1 / 4 : ℝ) * f₂ x ^ 2) μ :=
      hf₂_mem.integrable_sq.const_mul _
    rw [hsq_eq, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
      integral_const_mul, integral_const_mul, he₁₁, he₁₂, he₂₂]
    ring
  rw [rayleighTestAsympVar_def, hvar_eq, variance_eq_sub hg_mem]
  change (1 / 4 : ℝ) * ((∫ x, g x ^ 2 ∂μ) - (∫ x, g x ∂μ) ^ 2) = θ ^ 4 / 12
  rw [hg1, hg2]
  ring

/-- Strict positivity of `rayleighTestAsympVar (rayleighMeasure θ) 1` for `0 < θ`. -/
theorem rayleighTestAsympVar_rayleighMeasure_one_pos {θ : ℝ} (hθ : 0 < θ) :
    0 < rayleighTestAsympVar (rayleighMeasure θ) 1 := by
  rw [rayleighTestAsympVar_rayleighMeasure_one hθ]
  positivity

/-- Limiting variance `(1 + 1) ^ 2 * rayleighTestAsympVar (rayleighMeasure θ) 1 = θ ^ 4 / 3`
for the `s = 1` null distribution. -/
theorem limVar_rayleighTestStat_rayleighMeasure_one {θ : ℝ} (hθ : 0 < θ) :
    (1 + 1 : ℝ) ^ 2 * rayleighTestAsympVar (rayleighMeasure θ) 1 = θ ^ 4 / 3 := by
  rw [rayleighTestAsympVar_rayleighMeasure_one hθ]
  ring

end NullAsymptotics

end Papers.arxiv_2402_06571
