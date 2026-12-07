module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Makogin, Evgeny Spodarev, "A short
   memory condition for infinitely divisible random fields", arXiv:2407.09205 (v2),
   https://arxiv.org/abs/2407.09205. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09205.LevyExponent

/-!
# Short-Range Dependence Criterion for Infinitely Divisible Moving Average Fields

Proofs of the complex exponential difference estimate, characteristic-function covariance defect
bound, level-set indicator covariance threshold bound on the spectral correlation sublevel set,
and the main short-range dependence theorem for measurable stationary infinitely divisible moving
average random fields in Vitalii Makogin and Evgeny Spodarev, *A short memory condition for
infinitely divisible random fields* (`arXiv:2407.09205v2`).

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_09205.norm_exp_neg_sub_exp_neg_le`: Lipschitz-type estimate
  `‖exp(-z₁) - exp(-z₂)‖ ≤ exp(-min(Re z₁, Re z₂)) ‖z₁ - z₂‖` on `ℂ`.
* `Papers.arxiv_2407_09205.norm_charFunDiff_le`: bivariate characteristic-function covariance
  bound for infinitely divisible moving average fields in terms of `Re K`.
* `Papers.arxiv_2407_09205.lintegral_levelSetCovThresholdAvg_le`,
  `Papers.arxiv_2407_09205.levelSetCovThresholdAvg_le`: unconditional `ℝ≥0∞` and integrable-`ℝ`
  upper bounds on the integrated absolute level-set indicator covariance over `A_{ρ̃}`.
* `Papers.arxiv_2407_09205.isShortRangeDependent_of_idMovingAverage`: sufficient spectral
  integrability criterion for short-range dependence of infinitely divisible moving averages.

## Source correspondence

* `main.tex` (`arXiv:2407.09205v2`):
  * Section 4, Eq. (3) — `norm_exp_neg_sub_exp_neg_le`.
  * Section 4, Lemma 3 — `norm_charFunDiff_le`.
  * Section 4, Lemma 4 — `lintegral_levelSetCovThresholdAvg_le`, `levelSetCovThresholdAvg_le`.
  * Section 3, Theorem 1 — `isShortRangeDependent_of_idMovingAverage`.

## Formalization Notes

* In Section 4, Lemma 4 (`levelSetCovThresholdAvg_le`), the real-valued Bochner-integral
  specialization carries an explicit `Integrable` hypothesis `hint` on
  `s ↦ σ_f(s) / s * exp(-(1 - r) σ_f²(s))` over `(0, ∞)` (already assumed in Theorem 1) to guard
  Mathlib's real Bochner-integral totalization (`integral_undef = 0`); the unconditional `[0, ∞]`
  statement with no integrability hypothesis is provided by `lintegral_levelSetCovThresholdAvg_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2407_09205

/-! ### Complex exponential difference estimate -/

private lemma hasDerivAt_exp_neg_segment (z₁ z₂ : ℂ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (-(((1 - x : ℝ) : ℂ) * z₁ + (x : ℂ) * z₂)))
      ((z₁ - z₂) * Complex.exp (-(((1 - u : ℝ) : ℂ) * z₁ + (u : ℂ) * z₂))) u := by
  have hlin1 : HasDerivAt (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ)) (-1 : ℂ) u := by
    simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).ofReal_comp
  have hlin2 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) u := by
    simpa using (hasDerivAt_id u).ofReal_comp
  have hseg : HasDerivAt (fun x : ℝ ↦ -(((1 - x : ℝ) : ℂ) * z₁ + (x : ℂ) * z₂))
      (z₁ - z₂) u := by
    convert ((hlin1.mul_const z₁).add (hlin2.mul_const z₂)).neg using 1
    ring
  have hexp := hseg.cexp
  rw [mul_comm] at hexp
  exact hexp

/-- For any complex numbers `z₁, z₂ ∈ ℂ`,
`‖exp(-z₁) - exp(-z₂)‖ ≤ exp(-min(Re z₁, Re z₂)) * ‖z₁ - z₂‖`. -/
theorem norm_exp_neg_sub_exp_neg_le (z₁ z₂ : ℂ) :
    ‖Complex.exp (-z₁) - Complex.exp (-z₂)‖ ≤ Real.exp (-min z₁.re z₂.re) * ‖z₁ - z₂‖ := by
  let g : ℝ → ℂ := fun u ↦ Complex.exp (-(((1 - u : ℝ) : ℂ) * z₁ + (u : ℂ) * z₂))
  let g' : ℝ → ℂ := fun u ↦
    (z₁ - z₂) * Complex.exp (-(((1 - u : ℝ) : ℂ) * z₁ + (u : ℂ) * z₂))
  have hcont : Continuous g' := by fun_prop
  have hftc : (∫ u in (0 : ℝ)..1, g' u) = Complex.exp (-z₂) - Complex.exp (-z₁) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := g) (f' := g') (a := 0) (b := 1)
      (fun u _ ↦ hasDerivAt_exp_neg_segment z₁ z₂ u)
      (hcont.intervalIntegrable 0 1)
    have hg0 : g 0 = Complex.exp (-z₁) := by simp [g]
    have hg1 : g 1 = Complex.exp (-z₂) := by simp [g]
    rwa [hg1, hg0] at h
  rw [← norm_neg, neg_sub, ← hftc]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
      ‖g' u‖ ≤ Real.exp (-min z₁.re z₂.re) * ‖z₁ - z₂‖ := by
    intro u hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have hre : min z₁.re z₂.re ≤ (1 - u) * z₁.re + u * z₂.re := by
      have h1 : (1 - u) * min z₁.re z₂.re ≤ (1 - u) * z₁.re :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hu1
      have h2 : u * min z₁.re z₂.re ≤ u * z₂.re :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hu0
      linarith
    have hexp_le : ‖Complex.exp (-(((1 - u : ℝ) : ℂ) * z₁ + (u : ℂ) * z₂))‖ ≤
        Real.exp (-min z₁.re z₂.re) := by
      rw [Complex.norm_exp]
      simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    calc ‖g' u‖
        = ‖z₁ - z₂‖ * ‖Complex.exp (-(((1 - u : ℝ) : ℂ) * z₁ + (u : ℂ) * z₂))‖ :=
          norm_mul _ _
      _ ≤ ‖z₁ - z₂‖ * Real.exp (-min z₁.re z₂.re) :=
          mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
      _ = Real.exp (-min z₁.re z₂.re) * ‖z₁ - z₂‖ := mul_comm _ _
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using hint_le

/-! ### Characteristic-function covariance defect bound -/

private lemma integrable_sqrt_mul_sqrt_of_integrable {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Integrable u volume) (hv : Integrable v volume)
    (hu_nn : ∀ x, 0 ≤ u x) (hv_nn : ∀ x, 0 ≤ v x) :
    Integrable (fun x ↦ Real.sqrt (u x) * Real.sqrt (v x)) volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.sqrt (u x) * Real.sqrt (v x)) volume :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
      (Real.continuous_sqrt.comp_aestronglyMeasurable hv.aestronglyMeasurable)
  refine (hu.add hv).mono' hmeas (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply]
  have hx1 := Real.sqrt_nonneg (u x)
  have hx2 := Real.sqrt_nonneg (v x)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx1 hx2)]
  have hsq : 0 ≤ (Real.sqrt (u x) - Real.sqrt (v x)) ^ 2 := sq_nonneg _
  have hsu : Real.sqrt (u x) ^ 2 = u x := Real.sq_sqrt (hu_nn x)
  have hsv : Real.sqrt (v x) ^ 2 = v x := Real.sq_sqrt (hv_nn x)
  nlinarith

private lemma integrable_sq_sqrt_sub_of_integrable {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Integrable u volume) (hv : Integrable v volume)
    (hu_nn : ∀ x, 0 ≤ u x) (hv_nn : ∀ x, 0 ≤ v x) :
    Integrable (fun x ↦ (Real.sqrt (u x) - Real.sqrt (v x)) ^ 2) volume := by
  have hprod := integrable_sqrt_mul_sqrt_of_integrable hu hv hu_nn hv_nn
  have heq : (fun x ↦ (Real.sqrt (u x) - Real.sqrt (v x)) ^ 2) =
      fun x ↦ u x + v x - 2 * (Real.sqrt (u x) * Real.sqrt (v x)) := by
    ext x
    have hsu : Real.sqrt (u x) ^ 2 = u x := Real.sq_sqrt (hu_nn x)
    have hsv : Real.sqrt (v x) ^ 2 = v x := Real.sq_sqrt (hv_nn x)
    linarith [show (Real.sqrt (u x) - Real.sqrt (v x)) ^ 2 =
        Real.sqrt (u x) ^ 2 + Real.sqrt (v x) ^ 2 -
          2 * (Real.sqrt (u x) * Real.sqrt (v x)) by ring]
  rw [heq]
  exact (hu.add hv).sub (hprod.const_mul 2)

private lemma integrable_levyExponent_linear_comb {d : ℕ}
    {a₀ b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ} (hν : IsLevyMeasure ν₀)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLambdaIntegrable a₀ b₀ ν₀ f)
    (t : EuclideanSpace ℝ (Fin d)) (s₁ s₂ : ℝ) :
    Integrable (fun x ↦ levyExponent a₀ b₀ ν₀ (s₁ * f (t - x) + s₂ * f (-x))) volume := by
  have hnd := isNegativeDefiniteFun_levyExponent a₀ hb hν
  have hcont := continuous_levyExponent a₀ hb hν
  have hf_meas : Measurable f := (isLambdaIntegrable_def a₀ b₀ ν₀ f ▸ hf).1
  have hu_int := integrable_levyExponent_mul_shift hb hν hf t s₁
  have hv_int : Integrable (fun x ↦ levyExponent a₀ b₀ ν₀ (s₂ * f (-x))) volume := by
    simpa [zero_sub] using integrable_levyExponent_mul_shift hb hν hf 0 s₂
  have hu_re : Integrable (fun x ↦ (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re) volume :=
    Complex.reCLM.integrable_comp hu_int
  have hv_re : Integrable (fun x ↦ (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) volume :=
    Complex.reCLM.integrable_comp hv_int
  have hprod := integrable_sqrt_mul_sqrt_of_integrable hu_re hv_re
    (fun _ ↦ hnd.re_nonneg _) (fun _ ↦ hnd.re_nonneg _)
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      levyExponent a₀ b₀ ν₀ (s₁ * f (t - x) + s₂ * f (-x))) := by
    refine hcont.measurable.comp ?_
    exact ((measurable_const.mul (hf_meas.comp (measurable_const.sub measurable_id))).add
      (measurable_const.mul (hf_meas.comp measurable_id.neg)))
  refine ((hu_int.norm.add hv_int.norm).add (hprod.const_mul 2)).mono'
    hmeas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply]
  set u := s₁ * f (t - x)
  set v := s₂ * f (-x)
  have hsch : ‖levyExponent a₀ b₀ ν₀ u + levyExponent a₀ b₀ ν₀ v -
      levyExponent a₀ b₀ ν₀ (u + v)‖ ≤
      2 * (Real.sqrt (levyExponent a₀ b₀ ν₀ u).re *
        Real.sqrt (levyExponent a₀ b₀ ν₀ v).re) := by
    simpa [mul_assoc] using hnd.norm_add_sub_add_le u v
  have htri : ‖levyExponent a₀ b₀ ν₀ (u + v)‖ ≤
      ‖levyExponent a₀ b₀ ν₀ u‖ + ‖levyExponent a₀ b₀ ν₀ v‖ +
        ‖levyExponent a₀ b₀ ν₀ u + levyExponent a₀ b₀ ν₀ v -
          levyExponent a₀ b₀ ν₀ (u + v)‖ := by
    calc ‖levyExponent a₀ b₀ ν₀ (u + v)‖
        = ‖(levyExponent a₀ b₀ ν₀ u + levyExponent a₀ b₀ ν₀ v) -
            (levyExponent a₀ b₀ ν₀ u + levyExponent a₀ b₀ ν₀ v -
              levyExponent a₀ b₀ ν₀ (u + v))‖ := by ring_nf
      _ ≤ ‖levyExponent a₀ b₀ ν₀ u + levyExponent a₀ b₀ ν₀ v‖ +
            ‖levyExponent a₀ b₀ ν₀ u + levyExponent a₀ b₀ ν₀ v -
              levyExponent a₀ b₀ ν₀ (u + v)‖ := norm_sub_le _ _
      _ ≤ ‖levyExponent a₀ b₀ ν₀ u‖ + ‖levyExponent a₀ b₀ ν₀ v‖ +
            ‖levyExponent a₀ b₀ ν₀ u + levyExponent a₀ b₀ ν₀ v -
              levyExponent a₀ b₀ ν₀ (u + v)‖ := by
          linarith [norm_add_le (levyExponent a₀ b₀ ν₀ u) (levyExponent a₀ b₀ ν₀ v)]
  linarith

/-- Upper bound on the bivariate characteristic-function covariance defect
`‖charFunDiff P (X t) (X 0) s₁ s₂‖` for an infinitely divisible moving average field in terms of
square-root differences and products of `Re K`. -/
theorem norm_charFunDiff_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {a₀ b₀ : ℝ} {ν₀ : Measure ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hX : IsIDMovingAverage P X a₀ b₀ ν₀ f)
    (t : EuclideanSpace ℝ (Fin d)) (s₁ s₂ : ℝ) :
    ‖charFunDiff P (X t) (X 0) s₁ s₂‖ ≤
      Real.exp (-∫ x : EuclideanSpace ℝ (Fin d),
        (Real.sqrt (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re -
          Real.sqrt (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) ^ 2) *
        (2 * ∫ x : EuclideanSpace ℝ (Fin d),
          Real.sqrt (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re *
            Real.sqrt (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) := by
  rcases (isIDMovingAverage_def P X a₀ b₀ ν₀ f ▸ hX) with ⟨_, hν, hb, hf, _⟩
  have hnd := isNegativeDefiniteFun_levyExponent a₀ hb hν
  have hu_int := integrable_levyExponent_mul_shift hb hν hf t s₁
  have hv_int : Integrable (fun x ↦ levyExponent a₀ b₀ ν₀ (s₂ * f (-x))) volume := by
    simpa [zero_sub] using integrable_levyExponent_mul_shift hb hν hf 0 s₂
  have huv_int := integrable_levyExponent_linear_comb hb hν hf t s₁ s₂
  have hu_re : Integrable (fun x ↦ (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re) volume :=
    Complex.reCLM.integrable_comp hu_int
  have hv_re : Integrable (fun x ↦ (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) volume :=
    Complex.reCLM.integrable_comp hv_int
  have huv_re : Integrable
      (fun x ↦ (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x) + s₂ * f (-x))).re) volume :=
    Complex.reCLM.integrable_comp huv_int
  have hprod_int := integrable_sqrt_mul_sqrt_of_integrable hu_re hv_re
    (fun _ ↦ hnd.re_nonneg _) (fun _ ↦ hnd.re_nonneg _)
  have hsq_int := integrable_sq_sqrt_sub_of_integrable hu_re hv_re
    (fun _ ↦ hnd.re_nonneg _) (fun _ ↦ hnd.re_nonneg _)
  let z₁ : ℂ := ∫ x : EuclideanSpace ℝ (Fin d),
    levyExponent a₀ b₀ ν₀ (s₁ * f (t - x) + s₂ * f (-x))
  let z₂ : ℂ := (∫ x : EuclideanSpace ℝ (Fin d), levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))) +
    (∫ x : EuclideanSpace ℝ (Fin d), levyExponent a₀ b₀ ν₀ (s₂ * f (-x)))
  have hcfd : charFunDiff P (X t) (X 0) s₁ s₂ = Complex.exp (-z₁) - Complex.exp (-z₂) := by
    rw [hX.charFunDiff_eq t s₁ s₂]
    congr 2
    dsimp [z₂]
    ring
  have hz₂_eq : z₂ = ∫ x : EuclideanSpace ℝ (Fin d),
      (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x)) + levyExponent a₀ b₀ ν₀ (s₂ * f (-x))) :=
    (integral_add hu_int hv_int).symm
  have hz_diff : ‖z₁ - z₂‖ ≤ 2 * ∫ x : EuclideanSpace ℝ (Fin d),
      Real.sqrt (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re *
        Real.sqrt (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re := by
    have hsub : z₂ - z₁ = ∫ x : EuclideanSpace ℝ (Fin d),
        (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x)) + levyExponent a₀ b₀ ν₀ (s₂ * f (-x)) -
          levyExponent a₀ b₀ ν₀ (s₁ * f (t - x) + s₂ * f (-x))) := by
      rw [hz₂_eq]
      exact (integral_sub (hu_int.add hv_int) huv_int).symm
    rw [← norm_neg, neg_sub, hsub]
    calc ‖∫ x : EuclideanSpace ℝ (Fin d),
          (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x)) + levyExponent a₀ b₀ ν₀ (s₂ * f (-x)) -
            levyExponent a₀ b₀ ν₀ (s₁ * f (t - x) + s₂ * f (-x)))‖
        ≤ ∫ x : EuclideanSpace ℝ (Fin d),
          ‖levyExponent a₀ b₀ ν₀ (s₁ * f (t - x)) + levyExponent a₀ b₀ ν₀ (s₂ * f (-x)) -
            levyExponent a₀ b₀ ν₀ (s₁ * f (t - x) + s₂ * f (-x))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : EuclideanSpace ℝ (Fin d),
          2 * (Real.sqrt (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re *
            Real.sqrt (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) := by
          refine integral_mono ((hu_int.add hv_int).sub huv_int).norm (hprod_int.const_mul 2)
            fun x ↦ ?_
          simpa [mul_assoc] using hnd.norm_add_sub_add_le (s₁ * f (t - x)) (s₂ * f (-x))
      _ = 2 * ∫ x : EuclideanSpace ℝ (Fin d),
          Real.sqrt (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re *
            Real.sqrt (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re := integral_const_mul 2 _
  have hmin_re : (∫ x : EuclideanSpace ℝ (Fin d),
      (Real.sqrt (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re -
        Real.sqrt (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) ^ 2) ≤ min z₁.re z₂.re := by
    have hz₁_re : z₁.re = ∫ x : EuclideanSpace ℝ (Fin d),
        (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x) + s₂ * f (-x))).re :=
      (Complex.reCLM.integral_comp_comm huv_int).symm
    have hz₂_re : z₂.re = ∫ x : EuclideanSpace ℝ (Fin d),
        ((levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re +
          (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) := by
      rw [hz₂_eq]
      exact (Complex.reCLM.integral_comp_comm (hu_int.add hv_int)).symm
    have hmin_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        min (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x) + s₂ * f (-x))).re
          ((levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re +
            (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re)) volume := by
      have hm := huv_re.aestronglyMeasurable.inf (hu_re.add hv_re).aestronglyMeasurable
      refine huv_re.mono' hm (.of_forall fun x ↦ ?_)
      have hnn1 := hnd.re_nonneg (s₁ * f (t - x) + s₂ * f (-x))
      have hnn2 := add_nonneg (hnd.re_nonneg (s₁ * f (t - x))) (hnd.re_nonneg (s₂ * f (-x)))
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hnn1 hnn2)]
      exact min_le_left _ _
    have hle_min : (∫ x : EuclideanSpace ℝ (Fin d),
        (Real.sqrt (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re -
          Real.sqrt (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) ^ 2) ≤
        ∫ x : EuclideanSpace ℝ (Fin d),
          min (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x) + s₂ * f (-x))).re
            ((levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re +
              (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) := by
      refine integral_mono hsq_int hmin_int fun x ↦ ?_
      simpa [Complex.add_re] using hnd.sq_sqrt_re_sub_le_min_re (s₁ * f (t - x)) (s₂ * f (-x))
    refine hle_min.trans (le_min ?_ ?_)
    · rw [hz₁_re]
      exact integral_mono hmin_int huv_re fun _ ↦ min_le_left _ _
    · rw [hz₂_re]
      exact integral_mono hmin_int (hu_re.add hv_re) fun _ ↦ min_le_right _ _
  rw [hcfd]
  exact (norm_exp_neg_sub_exp_neg_le z₁ z₂).trans
    (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hmin_re)) hz_diff (norm_nonneg _)
      (Real.exp_pos _).le)

/-! ### Level-set indicator covariance bound on the sublevel set -/

private lemma integrable_and_integral_even_of_Ioi {g : ℝ → ℝ}
    (hg_even : ∀ s : ℝ, g (-s) = g s)
    (hint : Integrable g (volume.restrict (Set.Ioi (0 : ℝ)))) :
    Integrable g volume ∧ (∫ s : ℝ, g s) = 2 * ∫ s in Set.Ioi (0 : ℝ), g s := by
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext s; simp
  have hint_comp : IntegrableOn (g ∘ Neg.neg) (Set.Iio (0 : ℝ)) volume := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage hemb).mpr hint
  have hint_Iio : IntegrableOn g (Set.Iio (0 : ℝ)) volume :=
    hint_comp.congr_fun (fun s _ ↦ hg_even s) measurableSet_Iio
  have hint_Iic : IntegrableOn g (Set.Iic (0 : ℝ)) volume :=
    hint_Iio.congr_set_ae Iio_ae_eq_Iic.symm
  have huniv : Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = Set.univ := Iic_union_Ioi
  have hint_all : Integrable g volume := by
    rw [← integrableOn_univ, ← huniv]
    exact hint_Iic.union hint
  refine ⟨hint_all, ?_⟩
  have hint_eq_Iio : (∫ s in Set.Iio (0 : ℝ), g s) = ∫ s in Set.Ioi (0 : ℝ), g s := by
    calc (∫ s in Set.Iio (0 : ℝ), g s)
        = ∫ s in (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ), g (-s) := by
          rw [hpre]
          exact setIntegral_congr_fun measurableSet_Iio fun s _ ↦ (hg_even s).symm
      _ = ∫ s in Set.Ioi (0 : ℝ), g s := hmp.setIntegral_preimage_emb hemb g (Set.Ioi 0)
  have hint_eq_Iic : (∫ s in Set.Iic (0 : ℝ), g s) = ∫ s in Set.Ioi (0 : ℝ), g s :=
    (setIntegral_congr_set Iio_ae_eq_Iic.symm).trans hint_eq_Iio
  calc (∫ s : ℝ, g s)
      = ∫ s in Set.univ, g s := setIntegral_univ.symm
    _ = ∫ s in Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ), g s := by rw [huniv]
    _ = (∫ s in Set.Iic (0 : ℝ), g s) + ∫ s in Set.Ioi (0 : ℝ), g s :=
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Iic hint
    _ = 2 * ∫ s in Set.Ioi (0 : ℝ), g s := by rw [hint_eq_Iic]; ring

private lemma measurable_sigmaSq {d : ℕ} {a₀ b₀ : ℝ} (hb : 0 ≤ b₀) {ν₀ : Measure ℝ}
    (hν : IsLevyMeasure ν₀) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    Measurable (sigmaSq a₀ b₀ ν₀ f) := by
  have hjoint : StronglyMeasurable (Function.uncurry fun (s : ℝ)
      (x : EuclideanSpace ℝ (Fin d)) ↦ (levyExponent a₀ b₀ ν₀ (s * f (-x))).re) :=
    ((continuous_re_levyExponent a₀ hb hν).measurable.comp
      (measurable_fst.mul (hf.comp measurable_snd.neg))).stronglyMeasurable
  rw [show sigmaSq a₀ b₀ ν₀ f = fun s ↦ ∫ x : EuclideanSpace ℝ (Fin d),
      (levyExponent a₀ b₀ ν₀ (s * f (-x))).re from funext (sigmaSq_def a₀ b₀ ν₀ f)]
  exact (hjoint.integral_prod_right'
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).measurable

private lemma lintegral_even_of_Ioi {g : ℝ → ℝ≥0∞}
    (hg_even : ∀ s : ℝ, g (-s) = g s) :
    (∫⁻ s : ℝ, g s) = 2 * ∫⁻ s in Set.Ioi (0 : ℝ), g s := by
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext s; simp
  have h_eq_Iio : (∫⁻ s in Set.Iio (0 : ℝ), g s) = ∫⁻ s in Set.Ioi (0 : ℝ), g s := by
    calc (∫⁻ s in Set.Iio (0 : ℝ), g s)
        = ∫⁻ s in (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ), g (-s) := by
          rw [hpre]
          exact setLIntegral_congr_fun measurableSet_Iio (fun s _ ↦ (hg_even s).symm)
      _ = ∫⁻ s in Set.Ioi (0 : ℝ), g s := hmp.setLIntegral_comp_preimage_emb hemb g (Set.Ioi 0)
  have h_eq_Iic : (∫⁻ s in Set.Iic (0 : ℝ), g s) = ∫⁻ s in Set.Ioi (0 : ℝ), g s :=
    (setLIntegral_congr Iio_ae_eq_Iic.symm).trans h_eq_Iio
  calc (∫⁻ s : ℝ, g s)
      = ∫⁻ s in Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ), g s := by
        rw [Iic_union_Ioi, Measure.restrict_univ]
    _ = (∫⁻ s in Set.Iic (0 : ℝ), g s) + ∫⁻ s in Set.Ioi (0 : ℝ), g s :=
        lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)
    _ = 2 * ∫⁻ s in Set.Ioi (0 : ℝ), g s := by rw [h_eq_Iic, two_mul]

private lemma norm_charFunDiff_div_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {a₀ b₀ : ℝ} {ν₀ : Measure ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hX : IsIDMovingAverage P X a₀ b₀ ν₀ f)
    {r : ℝ} (hA : 0 < volume (sublevelSet a₀ b₀ ν₀ f r))
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ sublevelSet a₀ b₀ ν₀ f r) (s₁ s₂ : ℝ) :
    ‖charFunDiff P (X t) (X 0) s₁ s₂‖ / |s₁ * s₂| ≤
      2 * rhoTilde a₀ b₀ ν₀ f t *
        ((sigma a₀ b₀ ν₀ f s₁ / |s₁| * Real.exp (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s₁)) *
          (sigma a₀ b₀ ν₀ f s₂ / |s₂| * Real.exp (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s₂))) := by
  rcases (isIDMovingAverage_def P X a₀ b₀ ν₀ f ▸ hX) with ⟨_, hν, hb, hf, _⟩
  obtain ⟨t₀, ht₀⟩ := nonempty_of_measure_ne_zero hA.ne'
  rw [sublevelSet_def] at ht₀
  have hr_nn : 0 ≤ r := (rhoTilde_nonneg hb hν hf t₀).trans ht₀
  have ht_le : rhoTilde a₀ b₀ ν₀ f t ≤ r := by rwa [sublevelSet_def] at ht
  have hbdd : BddAbove (Set.range fun p : ℝ × ℝ ↦ rho a₀ b₀ ν₀ f t p.1 p.2) :=
    ⟨1, Set.forall_mem_range.mpr fun p ↦ rho_le_one hb hν hf t p.1 p.2⟩
  have hcfd_le := norm_charFunDiff_le hX t s₁ s₂
  have hI₂ : (∫ x : EuclideanSpace ℝ (Fin d),
      Real.sqrt (levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re *
        Real.sqrt (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) =
      sigma a₀ b₀ ν₀ f s₁ * sigma a₀ b₀ ν₀ f s₂ * rho a₀ b₀ ν₀ f t s₁ s₂ := by
    rw [← integral_sqrt_re_levyExponent_eq hb hν hf t s₁ s₂]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact (Real.sqrt_mul (re_levyExponent_nonneg a₀ hb hν _) _).symm
  have hI₁ := integral_sq_sqrt_re_levyExponent_sub_eq hb hν hf t s₁ s₂
  have hrho_le : rho a₀ b₀ ν₀ f t s₁ s₂ ≤ rhoTilde a₀ b₀ ν₀ f t := by
    rw [rhoTilde_def]
    exact le_ciSup (f := fun p : ℝ × ℝ ↦ rho a₀ b₀ ν₀ f t p.1 p.2) hbdd (s₁, s₂)
  have hsig_nn1 := sigma_nonneg a₀ b₀ ν₀ f s₁
  have hsig_nn2 := sigma_nonneg a₀ b₀ ν₀ f s₂
  have hexp_arg : -(sigmaSq a₀ b₀ ν₀ f s₁ + sigmaSq a₀ b₀ ν₀ f s₂ -
      2 * (sigma a₀ b₀ ν₀ f s₁ * sigma a₀ b₀ ν₀ f s₂ * rho a₀ b₀ ν₀ f t s₁ s₂)) ≤
      -(1 - r) * sigmaSq a₀ b₀ ν₀ f s₁ + (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s₂) := by
    have hmul_r : sigma a₀ b₀ ν₀ f s₁ * sigma a₀ b₀ ν₀ f s₂ * rho a₀ b₀ ν₀ f t s₁ s₂ ≤
        sigma a₀ b₀ ν₀ f s₁ * sigma a₀ b₀ ν₀ f s₂ * r :=
      mul_le_mul_of_nonneg_left (hrho_le.trans ht_le) (mul_nonneg hsig_nn1 hsig_nn2)
    have hsq_diff : 0 ≤ r * (sigma a₀ b₀ ν₀ f s₁ - sigma a₀ b₀ ν₀ f s₂) ^ 2 :=
      mul_nonneg hr_nn (sq_nonneg _)
    rw [← sigma_sq a₀ hb hν f s₁, ← sigma_sq a₀ hb hν f s₂]
    linarith [show r * (sigma a₀ b₀ ν₀ f s₁ - sigma a₀ b₀ ν₀ f s₂) ^ 2 =
      r * sigma a₀ b₀ ν₀ f s₁ ^ 2 + r * sigma a₀ b₀ ν₀ f s₂ ^ 2 -
        2 * (sigma a₀ b₀ ν₀ f s₁ * sigma a₀ b₀ ν₀ f s₂ * r) by ring]
  have hexp_le : Real.exp (-(sigmaSq a₀ b₀ ν₀ f s₁ + sigmaSq a₀ b₀ ν₀ f s₂ -
      2 * (sigma a₀ b₀ ν₀ f s₁ * sigma a₀ b₀ ν₀ f s₂ * rho a₀ b₀ ν₀ f t s₁ s₂))) ≤
      Real.exp (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s₁) *
        Real.exp (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s₂) :=
    (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_add _ _)
  have hfac_le : 2 * (sigma a₀ b₀ ν₀ f s₁ * sigma a₀ b₀ ν₀ f s₂ *
      rho a₀ b₀ ν₀ f t s₁ s₂) ≤
      2 * (sigma a₀ b₀ ν₀ f s₁ * sigma a₀ b₀ ν₀ f s₂ * rhoTilde a₀ b₀ ν₀ f t) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hrho_le (mul_nonneg hsig_nn1 hsig_nn2)) zero_le_two
  have hfac_nn : 0 ≤ 2 * (sigma a₀ b₀ ν₀ f s₁ * sigma a₀ b₀ ν₀ f s₂ *
      rho a₀ b₀ ν₀ f t s₁ s₂) :=
    mul_nonneg zero_le_two
      (mul_nonneg (mul_nonneg hsig_nn1 hsig_nn2) (rho_nonneg a₀ b₀ ν₀ f t s₁ s₂))
  have hnum_le : ‖charFunDiff P (X t) (X 0) s₁ s₂‖ ≤
      (Real.exp (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s₁) *
        Real.exp (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s₂)) *
        (2 * (sigma a₀ b₀ ν₀ f s₁ * sigma a₀ b₀ ν₀ f s₂ * rhoTilde a₀ b₀ ν₀ f t)) := by
    rw [hI₁, hI₂] at hcfd_le
    exact hcfd_le.trans (mul_le_mul hexp_le hfac_le hfac_nn
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  refine (div_le_div_of_nonneg_right hnum_le (abs_nonneg _)).trans_eq ?_
  rw [abs_mul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Unconditional extended-real (`ℝ≥0∞`) upper bound on the double threshold integral of absolute
level-set indicator covariances for lags `t ∈ sublevelSet a₀ b₀ ν₀ f r`, requiring no
integrability hypothesis on `(0, ∞)`. -/
theorem lintegral_levelSetCovThresholdAvg_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {a₀ b₀ : ℝ} {ν₀ : Measure ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hX : IsIDMovingAverage P X a₀ b₀ ν₀ f)
    {r : ℝ} (hA : 0 < volume (sublevelSet a₀ b₀ ν₀ f r))
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ sublevelSet a₀ b₀ ν₀ f r)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    ∫⁻ u, ∫⁻ v, ENNReal.ofReal |cov[Set.indicator {ω | u < X t ω} 1,
        Set.indicator {ω | v < X 0 ω} 1; P]| ∂μ ∂μ ≤
      ENNReal.ofReal (2 / Real.pi ^ 2) *
        (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (sigma a₀ b₀ ν₀ f s / s *
          Real.exp (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s))) ^ 2 *
        ENNReal.ofReal (rhoTilde a₀ b₀ ν₀ f t) := by
  rcases (isIDMovingAverage_def P X a₀ b₀ ν₀ f ▸ hX) with ⟨hstat, hν, hb, hf, _⟩
  have hP : IsProbabilityMeasure P := (isMeasurableStationaryField_def P X ▸ hstat).1
  have hXt : Measurable (X t) := hstat.measurable_eval t
  have hX0 : Measurable (X 0) := hstat.measurable_eval 0
  let g : ℝ → ℝ := fun s ↦
    sigma a₀ b₀ ν₀ f s / |s| * Real.exp (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s)
  have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun s ↦
    mul_nonneg (div_nonneg (sigma_nonneg a₀ b₀ ν₀ f s) (abs_nonneg s)) (Real.exp_pos _).le
  have hg_even : ∀ s : ℝ, ENNReal.ofReal (g (-s)) = ENNReal.ofReal (g s) := fun s ↦ by
    simp only [g, sigma_neg, abs_neg, sigmaSq_neg]
  have hf_meas : Measurable f := (isLambdaIntegrable_def a₀ b₀ ν₀ f ▸ hf).1
  have hsigSq_meas : Measurable (sigmaSq a₀ b₀ ν₀ f) := measurable_sigmaSq hb hν hf_meas
  have hsig_meas : Measurable (sigma a₀ b₀ ν₀ f) := by
    rw [show sigma a₀ b₀ ν₀ f = fun s ↦ Real.sqrt (sigmaSq a₀ b₀ ν₀ f s) from
      funext (sigma_def a₀ b₀ ν₀ f)]
    exact hsigSq_meas.sqrt
  have hg_meas : Measurable (fun s ↦ ENNReal.ofReal (g s)) :=
    ENNReal.measurable_ofReal.comp
      ((hsig_meas.div continuous_abs.measurable).mul
        ((measurable_const.mul hsigSq_meas).exp))
  have hg_eq : (∫⁻ s : ℝ, ENNReal.ofReal (g s)) =
      2 * ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (sigma a₀ b₀ ν₀ f s / s *
        Real.exp (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s)) := by
    rw [lintegral_even_of_Ioi hg_even]
    congr 1
    exact setLIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ by simp [g, abs_of_pos hs])
  have hrho_nn : 0 ≤ rhoTilde a₀ b₀ ν₀ f t := rhoTilde_nonneg hb hν hf t
  have hpw : ∀ p : ℝ × ℝ,
      ENNReal.ofReal (‖charFunDiff P (X t) (X 0) p.1 p.2‖ / |p.1 * p.2|) ≤
        ENNReal.ofReal (2 * rhoTilde a₀ b₀ ν₀ f t) *
          (ENNReal.ofReal (g p.1) * ENNReal.ofReal (g p.2)) := fun p ↦ by
    calc ENNReal.ofReal (‖charFunDiff P (X t) (X 0) p.1 p.2‖ / |p.1 * p.2|)
        ≤ ENNReal.ofReal (2 * rhoTilde a₀ b₀ ν₀ f t * (g p.1 * g p.2)) :=
          ENNReal.ofReal_le_ofReal (norm_charFunDiff_div_le hX hA ht p.1 p.2)
      _ = ENNReal.ofReal (2 * rhoTilde a₀ b₀ ν₀ f t) *
            (ENNReal.ofReal (g p.1) * ENNReal.ofReal (g p.2)) := by
          rw [ENNReal.ofReal_mul (mul_nonneg zero_le_two hrho_nn),
            ENNReal.ofReal_mul (hg_nn p.1)]
  calc ∫⁻ u, ∫⁻ v, ENNReal.ofReal |cov[Set.indicator {ω | u < X t ω} 1,
          Set.indicator {ω | v < X 0 ω} 1; P]| ∂μ ∂μ
      ≤ ENNReal.ofReal (4 * Real.pi ^ 2)⁻¹ *
          ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖charFunDiff P (X t) (X 0) p.1 p.2‖ / |p.1 * p.2|) :=
        lintegral_abs_cov_indicator_gt_le hXt hX0
    _ ≤ ENNReal.ofReal (4 * Real.pi ^ 2)⁻¹ *
          ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (2 * rhoTilde a₀ b₀ ν₀ f t) *
            (ENNReal.ofReal (g p.1) * ENNReal.ofReal (g p.2)) :=
        mul_le_mul_right (lintegral_mono hpw) _
    _ = ENNReal.ofReal (4 * Real.pi ^ 2)⁻¹ *
          (ENNReal.ofReal (2 * rhoTilde a₀ b₀ ν₀ f t) *
            ((∫⁻ s : ℝ, ENNReal.ofReal (g s)) * ∫⁻ s : ℝ, ENNReal.ofReal (g s))) := by
        rw [lintegral_const_mul _ (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (g p.1) *
          ENNReal.ofReal (g p.2)) ((hg_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd))]
        congr 2
        exact lintegral_prod_mul hg_meas.aemeasurable hg_meas.aemeasurable
    _ = ENNReal.ofReal (2 / Real.pi ^ 2) *
          (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (sigma a₀ b₀ ν₀ f s / s *
            Real.exp (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s))) ^ 2 *
          ENNReal.ofReal (rhoTilde a₀ b₀ ν₀ f t) := by
        rw [hg_eq, ENNReal.ofReal_mul zero_le_two]
        have hconst : ENNReal.ofReal (4 * Real.pi ^ 2)⁻¹ * ENNReal.ofReal 2 * 2 * 2 =
            ENNReal.ofReal (2 / Real.pi ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        rw [← hconst, sq]
        ring

/-- Pointwise upper bound on the double threshold integral `levelSetCovThresholdAvg P X μ t`
of absolute level-set indicator covariances for lags `t` in the spectral correlation sublevel set
`sublevelSet a₀ b₀ ν₀ f r`. -/
theorem levelSetCovThresholdAvg_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {a₀ b₀ : ℝ} {ν₀ : Measure ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hX : IsIDMovingAverage P X a₀ b₀ ν₀ f)
    {r : ℝ} (hr : r < 1) (hA : 0 < volume (sublevelSet a₀ b₀ ν₀ f r))
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ sublevelSet a₀ b₀ ν₀ f r)
    (hint : Integrable (fun s : ℝ ↦ sigma a₀ b₀ ν₀ f s / s *
      Real.exp (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s)) (volume.restrict (Set.Ioi 0)))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    levelSetCovThresholdAvg P X μ t ≤
      2 / Real.pi ^ 2 *
        (∫ s in Set.Ioi (0 : ℝ),
          sigma a₀ b₀ ν₀ f s / s * Real.exp (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s)) ^ 2 *
        rhoTilde a₀ b₀ ν₀ f t := by
  rcases (isIDMovingAverage_def P X a₀ b₀ ν₀ f ▸ hX) with ⟨hstat, hν, hb, hf, _⟩
  have hP : IsProbabilityMeasure P := (isMeasurableStationaryField_def P X ▸ hstat).1
  have hXt : Measurable (X t) := hstat.measurable_eval t
  have hX0 : Measurable (X 0) := hstat.measurable_eval 0
  have ht_le : rhoTilde a₀ b₀ ν₀ f t ≤ r := by rwa [sublevelSet_def] at ht
  let g : ℝ → ℝ := fun s ↦
    sigma a₀ b₀ ν₀ f s / |s| * Real.exp (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s)
  have hg_even : ∀ s : ℝ, g (-s) = g s := fun s ↦ by
    simp only [g, sigma_neg, abs_neg, sigmaSq_neg]
  have hg_Ioi : Integrable g (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine hint.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp [g, abs_of_pos hs]
  obtain ⟨hg_int, hg_eq⟩ := integrable_and_integral_even_of_Ioi hg_even hg_Ioi
  have hg_set_eq : (∫ s in Set.Ioi (0 : ℝ), g s) =
      ∫ s in Set.Ioi (0 : ℝ),
        sigma a₀ b₀ ν₀ f s / s * Real.exp (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s) :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by simp [g, abs_of_pos hs]
  have hpw : ∀ s₁ s₂ : ℝ, ‖charFunDiff P (X t) (X 0) s₁ s₂‖ / |s₁ * s₂| ≤
      2 * rhoTilde a₀ b₀ ν₀ f t * (g s₁ * g s₂) :=
    norm_charFunDiff_div_le hX hA ht
  have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun s ↦
    mul_nonneg (div_nonneg (sigma_nonneg a₀ b₀ ν₀ f s) (abs_nonneg s)) (Real.exp_pos _).le
  have hdom : Integrable (fun p : ℝ × ℝ ↦ 2 * rhoTilde a₀ b₀ ν₀ f t * (g p.1 * g p.2))
      volume := (hg_int.mul_prod hg_int).const_mul _
  have hdom_unif : Integrable (fun p : ℝ × ℝ ↦ 2 * (g p.1 * g p.2)) volume :=
    (hg_int.mul_prod hg_int).const_mul 2
  have hmeas_cfd : Measurable
      (fun p : ℝ × ℝ ↦ ‖charFunDiff P (X t) (X 0) p.1 p.2‖ / |p.1 * p.2|) :=
    (measurable_charFunDiff P hXt.aemeasurable hX0.aemeasurable).norm.div
      (continuous_abs.measurable.comp (measurable_fst.mul measurable_snd))
  have hint_cfd : Integrable
      (fun p : ℝ × ℝ ↦ ‖charFunDiff P (X t) (X 0) p.1 p.2‖ / |p.1 * p.2|) volume := by
    refine hdom_unif.mono' hmeas_cfd.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (abs_nonneg _))]
    exact (hpw p.1 p.2).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right zero_le_two (ht_le.trans_lt hr).le)
        (mul_nonneg (hg_nn p.1) (hg_nn p.2)))
  rw [levelSetCovThresholdAvg_def]
  calc (∫ u, ∫ v, |cov[Set.indicator {ω | u < X t ω} 1,
        Set.indicator {ω | v < X 0 ω} 1; P]| ∂μ ∂μ)
      ≤ (4 * Real.pi ^ 2)⁻¹ *
          ∫ p : ℝ × ℝ, ‖charFunDiff P (X t) (X 0) p.1 p.2‖ / |p.1 * p.2| :=
        integral_abs_cov_indicator_gt_le_of_integrable hXt hX0 hint_cfd
    _ ≤ (4 * Real.pi ^ 2)⁻¹ *
          ∫ p : ℝ × ℝ, 2 * rhoTilde a₀ b₀ ν₀ f t * (g p.1 * g p.2) :=
        mul_le_mul_of_nonneg_left (integral_mono hint_cfd hdom fun p ↦ hpw p.1 p.2)
          (by positivity)
    _ = (4 * Real.pi ^ 2)⁻¹ *
          (2 * rhoTilde a₀ b₀ ν₀ f t * ((∫ s : ℝ, g s) * ∫ s : ℝ, g s)) := by
        rw [integral_const_mul]
        congr 2
        exact integral_prod_mul g g
    _ = 2 / Real.pi ^ 2 *
          (∫ s in Set.Ioi (0 : ℝ),
            sigma a₀ b₀ ν₀ f s / s * Real.exp (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s)) ^ 2 *
          rhoTilde a₀ b₀ ν₀ f t := by
        rw [hg_eq, hg_set_eq]
        ring

/-! ### Main short-range dependence theorem -/

private lemma volume_univ_euclideanSpace_eq_top {d : ℕ} (hd : 0 < d) :
    volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = ∞ := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
    simp at h0
  have hsmul : (2 : ℝ≥0) • (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = Set.univ := by
    ext x
    simp only [Set.mem_smul_set, Set.mem_univ, true_and, iff_true]
    refine ⟨((2 : ℝ)⁻¹) • x, ?_⟩
    change (2 : ℝ) • ((2 : ℝ)⁻¹ • x) = x
    rw [smul_smul]
    norm_num
  have hvol_pos : 0 < volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).trans_le
      (measure_mono (Set.subset_univ _))
  by_contra hlt
  have hhaar := Measure.addHaar_nnreal_smul (μ := volume) (2 : ℝ≥0)
    (Set.univ : Set (EuclideanSpace ℝ (Fin d)))
  rw [hsmul, finrank_euclideanSpace_fin] at hhaar
  have hpow : (((2 : ℝ≥0) : ℝ≥0∞) ^ d) = 1 :=
    (ENNReal.mul_eq_right hvol_pos.ne' hlt).mp hhaar.symm
  have hgt : (1 : ℝ≥0∞) < ((2 : ℝ≥0) : ℝ≥0∞) ^ d := by
    have h2 : (1 : ℝ≥0∞) < ((2 : ℝ≥0) : ℝ≥0∞) := by norm_num
    exact one_lt_pow₀ h2 hd.ne'
  exact hgt.ne' hpow

/-- Sufficient spectral correlation criterion for short-range dependence of a measurable stationary
infinitely divisible moving average random field `X`: if `r < 1` has finite-volume superlevel set
`volume (superlevelSet a₀ b₀ ν₀ f r) < ∞`, the damped scale integral
`∫_{s > 0} (σ_f(s) / s) exp(-(1 - r) σ_f²(s)) ds` is finite, and `ρ̃` is integrable on `ℝ^d`,
then `X` is short-range dependent. -/
theorem isShortRangeDependent_of_idMovingAverage {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {a₀ b₀ : ℝ} {ν₀ : Measure ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hX : IsIDMovingAverage P X a₀ b₀ ν₀ f)
    {r : ℝ} (hr : r < 1) (hAc : volume (superlevelSet a₀ b₀ ν₀ f r) < ∞)
    (hint_s : Integrable (fun s : ℝ ↦ sigma a₀ b₀ ν₀ f s / s *
      Real.exp (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s)) (volume.restrict (Set.Ioi 0)))
    (hint_rho : Integrable (rhoTilde a₀ b₀ ν₀ f) volume) :
    IsShortRangeDependent P X := by
  rcases (isIDMovingAverage_def P X a₀ b₀ ν₀ f ▸ hX) with ⟨hstat, hν, hb, hf, _⟩
  rw [isShortRangeDependent_def]
  refine ⟨hstat, fun μ hμ ↦ ?_⟩
  have hP : IsProbabilityMeasure P := (isMeasurableStationaryField_def P X ▸ hstat).1
  have hmeas_X : Measurable (Function.uncurry X) := hstat.measurable_uncurry
  have hmeas_avg : Measurable (levelSetCovThresholdAvg P X μ) :=
    measurable_levelSetCovThresholdAvg hmeas_X
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine (integrable_const (1 : ℝ)).mono' hmeas_avg.aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (levelSetCovThresholdAvg_nonneg P X μ t)]
    exact levelSetCovThresholdAvg_le_one hmeas_X t
  · have hA : 0 < volume (sublevelSet a₀ b₀ ν₀ f r) := by
      by_contra hle
      have hzero : volume (sublevelSet a₀ b₀ ν₀ f r) = 0 :=
        nonpos_iff_eq_zero.mp (not_lt.mp hle)
      have huniv : volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ≤
          volume (sublevelSet a₀ b₀ ν₀ f r) + volume (superlevelSet a₀ b₀ ν₀ f r) := by
        rw [← Set.union_compl_self (sublevelSet a₀ b₀ ν₀ f r), compl_sublevelSet]
        exact measure_union_le _ _
      rw [volume_univ_euclideanSpace_eq_top hd, hzero, zero_add] at huniv
      exact hAc.not_ge huniv
    have hmeas_sub := measurableSet_sublevelSet hb hν hf r
    let C : ℝ := 2 / Real.pi ^ 2 *
      (∫ s in Set.Ioi (0 : ℝ),
        sigma a₀ b₀ ν₀ f s / s * Real.exp (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s)) ^ 2
    have hint_sub : IntegrableOn (levelSetCovThresholdAvg P X μ)
        (sublevelSet a₀ b₀ ν₀ f r) volume := by
      refine ((hint_rho.const_mul C).integrableOn).mono' hmeas_avg.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hmeas_sub] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (levelSetCovThresholdAvg_nonneg P X μ t)]
      exact levelSetCovThresholdAvg_le hX hr hA ht hint_s
    have hconst_sup : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
        (superlevelSet a₀ b₀ ν₀ f r) volume :=
      integrableOn_const (hs := hAc.ne)
    have hint_sup : IntegrableOn (levelSetCovThresholdAvg P X μ)
        (superlevelSet a₀ b₀ ν₀ f r) volume := by
      refine hconst_sup.mono' hmeas_avg.aestronglyMeasurable (.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (levelSetCovThresholdAvg_nonneg P X μ t)]
      exact levelSetCovThresholdAvg_le_one hmeas_X t
    rw [← integrableOn_univ, ← Set.union_compl_self (sublevelSet a₀ b₀ ν₀ f r),
      compl_sublevelSet]
    exact hint_sub.union hint_sup

end Papers.arxiv_2407_09205
