module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan L. Acosta Babb, "A partial converse to
   the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero", arXiv:2410.17681 (v1),
   https://arxiv.org/abs/2410.17681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17681.BesselCoefficients

import Papers.arxiv_2410_17681.BesselRiemannLebesgue

/-!
# Power-Law Example (`f^{(α)}(x) = x^{-α}`)

Formalization of Example 1.3 from Section 1 (`intro.tex`) of Acosta Babb,
*A partial converse to the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero*
(`arXiv:2410.17681v1`), proved under standard Lean axioms.

## Main declarations (`Papers.arxiv_2410_17681`)

* `integrableOn_mul_rpow_neg_iff`: `x ↦ x * x ^ (-α)` is integrable on `[0, 1]` iff `α < 2`.
* `integrableOn_mul_rpow_neg`: `x ↦ x * x ^ (-(2 - ε))` is integrable on `[0, 1]` for `0 < ε`.
* `integrableOn_mul_rpow_neg_three_halves`: `x ↦ x * x ^ (-3/2)` is integrable on `[0, 1]`.
* `not_integrableOn_sqrt_mul_rpow_neg_three_halves`: `x ↦ √x * x ^ (-3/2)` is not integrable on
  `[0, 1]`.
* `exists_abs_besselFourierCoeff_rpow_neg_le`: `|f_m| ≤ C * j_m^{1 - ε}` for `0 < ε < 1`.
* `exists_abs_besselFourierCoeff_rpow_neg_three_halves_le`: `|f_m| ≤ C * √j_m` at `ε = 1 / 2`.

## Source correspondence

From `intro.tex` (`arXiv:2410.17681v1`), `\label{ex:falpha}`:
* `Papers.arxiv_2410_17681.integrableOn_mul_rpow_neg_iff`,
  `Papers.arxiv_2410_17681.integrableOn_mul_rpow_neg`,
  `Papers.arxiv_2410_17681.integrableOn_mul_rpow_neg_three_halves`,
  `Papers.arxiv_2410_17681.not_integrableOn_sqrt_mul_rpow_neg_three_halves`,
  `Papers.arxiv_2410_17681.exists_abs_besselFourierCoeff_rpow_neg_le`,
  `Papers.arxiv_2410_17681.exists_abs_besselFourierCoeff_rpow_neg_three_halves_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_17681

open Filter MeasureTheory Set Real
open scoped ENNReal Topology Real

/-! ### Weighted integrability thresholds on `[0, 1]` -/

/-- Integrability threshold on `[0, 1]` for `x * x ^ (-α)`: `x ↦ x * x ^ (-α)` is integrable on
`[0, 1]` if and only if `α < 2`. -/
theorem integrableOn_mul_rpow_neg_iff (α : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x * x ^ (-α)) (Set.Icc 0 1) ↔ α < 2 := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hcongr : IntegrableOn (fun x : ℝ ↦ x * x ^ (-α)) (Set.Ioo 0 1) ↔
      IntegrableOn (fun x : ℝ ↦ x ^ (1 - α)) (Set.Ioo 0 1) := by
    refine integrableOn_congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    have hx0 : 0 < x := hx.1
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx0, sub_eq_add_neg]
  change IntegrableOn (fun x : ℝ ↦ x * x ^ (-α)) (Set.Ioo 0 1) ↔ α < 2
  rw [hcongr, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

/-- For `0 < ε`, `x ↦ x * x ^ (-(2 - ε))` is integrable on `[0, 1]`. -/
theorem integrableOn_mul_rpow_neg {ε : ℝ} (hε0 : 0 < ε) :
    IntegrableOn (fun x : ℝ ↦ x * x ^ (-(2 - ε))) (Set.Icc 0 1) := by
  rw [integrableOn_mul_rpow_neg_iff]
  linarith

/-- At `ε = 1 / 2`, `x ↦ x * x ^ (-(3 / 2 : ℝ))` is integrable on `[0, 1]`. -/
theorem integrableOn_mul_rpow_neg_three_halves :
    IntegrableOn (fun x : ℝ ↦ x * x ^ (-(3 / 2 : ℝ))) (Set.Icc 0 1) := by
  rw [integrableOn_mul_rpow_neg_iff]
  norm_num

/-- At `ε = 1 / 2`, `x ↦ √x * x ^ (-(3 / 2 : ℝ))` is not integrable on `[0, 1]`. -/
theorem not_integrableOn_sqrt_mul_rpow_neg_three_halves :
    ¬ IntegrableOn (fun x : ℝ ↦ Real.sqrt x * x ^ (-(3 / 2 : ℝ))) (Set.Icc 0 1) := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  intro h
  have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioo 0 1) := by
    refine IntegrableOn.congr_fun h (fun x hx ↦ ?_) measurableSet_Ioo
    have hx0 : 0 < x := hx.1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
    congr 1; norm_num
  have hgt := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp h1
  linarith

/-! ### Bessel--Fourier coefficient growth estimates -/

private lemma continuous_besselJ_zero : Continuous (besselJ 0) := by
  simpa using continuous_besselJ_natCast 0

private lemma abs_besselJ_zero_le_one (x : ℝ) : |besselJ 0 x| ≤ 1 := by
  simpa using abs_besselJ_natCast_le_one 0 x

private lemma abs_integral_rpow_cos_le {ε c : ℝ} (hε1 : ε < 1) (hc : 1 ≤ c) :
    |∫ y in (1 : ℝ)..c, y ^ (ε - 3 / 2) * cos (y - π / 4)| ≤ 3 := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  let u : ℝ → ℝ := fun y ↦ y ^ (ε - 3 / 2)
  let u' : ℝ → ℝ := fun y ↦ (ε - 3 / 2) * y ^ (ε - 5 / 2)
  let v : ℝ → ℝ := fun y ↦ sin (y - π / 4)
  let v' : ℝ → ℝ := fun y ↦ cos (y - π / 4)
  have hu_deriv : ∀ y ∈ Set.uIcc 1 c, HasDerivAt u (u' y) y := fun y hy ↦ by
    rw [Set.uIcc_of_le hc] at hy
    have hy0 : y ≠ 0 := (zero_lt_one.trans_le hy.1).ne'
    convert hasDerivAt_rpow_const (p := ε - 3 / 2) (Or.inl hy0) using 2
    congr 1; ring
  have hv_deriv : ∀ y ∈ Set.uIcc 1 c, HasDerivAt v (v' y) y := fun y _ ↦ by
    have h := (hasDerivAt_sin (y - π / 4)).comp y ((hasDerivAt_id' y).sub_const (π / 4))
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one _)
  have hu'_int : IntervalIntegrable u' volume 1 c := by
    have hcont : ContinuousOn u' (Set.Icc 1 c) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun y hy ↦
        Or.inl (zero_lt_one.trans_le hy.1).ne')
    exact hcont.intervalIntegrable_of_Icc hc
  have hv'_int : IntervalIntegrable v' volume 1 c :=
    (by fun_prop : Continuous v').intervalIntegrable 1 c
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
  have hsub_eq : ∫ y in (1 : ℝ)..c, u y * v' y =
      u c * v c - u 1 * v 1 - ∫ y in (1 : ℝ)..c, u' y * v y := by linarith
  have h1 : |u c * v c| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (rpow_nonneg hc0.le _)]
    have hp : c ^ (ε - 3 / 2) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hc (by linarith)
    exact (mul_le_mul hp (abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h2 : |u 1 * v 1| ≤ 1 := by
    dsimp [u]
    rw [one_rpow, one_mul]
    exact abs_sin_le_one _
  have h3 : |∫ y in (1 : ℝ)..c, u' y * v y| ≤ 1 := by
    have hmeas : IntervalIntegrable (fun y : ℝ ↦ (3 / 2 - ε) * y ^ (ε - 5 / 2)) volume 1 c := by
      have hcont : ContinuousOn (fun y : ℝ ↦ (3 / 2 - ε) * y ^ (ε - 5 / 2)) (Set.Icc 1 c) :=
        continuousOn_const.mul (continuousOn_id.rpow_const fun y hy ↦
          Or.inl (zero_lt_one.trans_le hy.1).ne')
      exact hcont.intervalIntegrable_of_Icc hc
    have hle_int : |∫ y in (1 : ℝ)..c, u' y * v y| ≤
        ∫ y in (1 : ℝ)..c, (3 / 2 - ε) * y ^ (ε - 5 / 2) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hc).trans ?_
      refine intervalIntegral.integral_mono_on hc ?_ hmeas fun y hy ↦ ?_
      · have hcont0 : ContinuousOn (fun t : ℝ ↦ u' t * v t) (Set.Icc 1 c) :=
          (continuousOn_const.mul (continuousOn_id.rpow_const (s := Set.Icc 1 c) fun t ht ↦
            Or.inl (zero_lt_one.trans_le ht.1).ne')).mul (by fun_prop)
        exact hcont0.abs.intervalIntegrable_of_Icc hc
      · have hy0 : 0 < y := zero_lt_one.trans_le hy.1
        dsimp only [u', v]
        rw [abs_mul, abs_mul, abs_of_nonneg (rpow_nonneg hy0.le _),
          show |ε - 3 / 2| = 3 / 2 - ε by rw [abs_of_neg (by linarith)]; ring]
        exact mul_le_of_le_one_right (mul_nonneg (by linarith) (rpow_nonneg hy0.le _))
          (abs_sin_le_one _)
    have hrpow_eval : ∫ y in (1 : ℝ)..c, (3 / 2 - ε) * y ^ (ε - 5 / 2) =
        1 - c ^ (ε - 3 / 2) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr
        ⟨by linarith, fun h0 ↦ by rw [Set.uIcc_of_le hc] at h0; linarith [h0.1]⟩)]
      have hexp : ε - 5 / 2 + 1 = ε - 3 / 2 := by ring
      have hne : ε - 3 / 2 ≠ 0 := by linarith
      rw [hexp, one_rpow, show (3 / 2 - ε : ℝ) = -(ε - 3 / 2) by ring, neg_mul,
        mul_div_cancel₀ _ hne, neg_sub]
    rw [hrpow_eval] at hle_int
    linarith [rpow_nonneg hc0.le (ε - 3 / 2)]
  rw [show (∫ y in (1 : ℝ)..c, y ^ (ε - 3 / 2) * cos (y - π / 4)) =
      ∫ y in (1 : ℝ)..c, u y * v' y from rfl, hsub_eq]
  exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) h3)).trans (by linarith)

private lemma exists_abs_integral_rpow_sub_one_mul_besselJ_zero_le {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ B > 0, ∀ c : ℝ, 1 ≤ c → |∫ y in (0 : ℝ)..c, y ^ (ε - 1) * besselJ 0 y| ≤ B := by
  obtain ⟨C₀, hC₀, hbd₀⟩ := besselJ_zero_asymptotic_error
  let B : ℝ := 1 / ε + √(2 / π) * 3 + C₀ / (3 / 2 - ε) + 1
  have hB_pos : 0 < B := by
    have h32 : 0 < 3 / 2 - ε := by linarith
    positivity
  refine ⟨B, hB_pos, fun c hc ↦ ?_⟩
  have h01_int : IntervalIntegrable (fun y : ℝ ↦ y ^ (ε - 1) * besselJ 0 y) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
      continuous_besselJ_zero.continuousOn
  have h1c_int : IntervalIntegrable (fun y : ℝ ↦ y ^ (ε - 1) * besselJ 0 y) volume 1 c := by
    have hcont : ContinuousOn (fun y : ℝ ↦ y ^ (ε - 1) * besselJ 0 y) (Set.Icc 1 c) :=
      (continuousOn_id.rpow_const (s := Set.Icc 1 c) fun y hy ↦
        Or.inl (zero_lt_one.trans_le hy.1).ne').mul continuous_besselJ_zero.continuousOn
    exact hcont.intervalIntegrable_of_Icc hc
  rw [← intervalIntegral.integral_add_adjacent_intervals h01_int h1c_int]
  have hpart1 : |∫ y in (0 : ℝ)..1, y ^ (ε - 1) * besselJ 0 y| ≤ 1 / ε := by
    have h01_rpow : IntervalIntegrable (fun y : ℝ ↦ y ^ (ε - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hle := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one h01_int.abs h01_rpow fun y hy ↦ ?_)
    · have heval : ∫ y in (0 : ℝ)..1, y ^ (ε - 1) = 1 / ε := by
        rw [integral_rpow (Or.inl (by linarith))]
        have hexp : ε - 1 + 1 = ε := by ring
        rw [hexp, zero_rpow hε0.ne', one_rpow, sub_zero, one_div]
      exact hle.trans_eq heval
    · rw [abs_mul, abs_of_nonneg (rpow_nonneg hy.1 _)]
      exact mul_le_of_le_one_right (rpow_nonneg hy.1 _) (abs_besselJ_zero_le_one y)
  have hpart2 : |∫ y in (1 : ℝ)..c, y ^ (ε - 1) * besselJ 0 y| ≤
      √(2 / π) * 3 + C₀ / (3 / 2 - ε) := by
    let g1 : ℝ → ℝ := fun y ↦ √(2 / π) * (y ^ (ε - 3 / 2) * cos (y - π / 4))
    let g2 : ℝ → ℝ := fun y ↦ y ^ (ε - 1) * (besselJ 0 y - √(2 / (π * y)) * cos (y - π / 4))
    have hg1_int : IntervalIntegrable g1 volume 1 c := by
      have hcont : ContinuousOn g1 (Set.Icc 1 c) :=
        continuousOn_const.mul ((continuousOn_id.rpow_const (s := Set.Icc 1 c) fun y hy ↦
          Or.inl (zero_lt_one.trans_le hy.1).ne').mul (by fun_prop))
      exact hcont.intervalIntegrable_of_Icc hc
    have hg2_int : IntervalIntegrable g2 volume 1 c := by
      have hdiv : ContinuousOn (fun y : ℝ ↦ 2 / (π * y)) (Set.Icc 1 c) :=
        continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun y hy ↦
          (mul_pos pi_pos (zero_lt_one.trans_le hy.1)).ne'
      have hcont : ContinuousOn g2 (Set.Icc 1 c) :=
        (continuousOn_id.rpow_const (s := Set.Icc 1 c) fun y hy ↦
          Or.inl (zero_lt_one.trans_le hy.1).ne').mul
          (continuous_besselJ_zero.continuousOn.sub
            ((continuous_sqrt.comp_continuousOn hdiv).mul (by fun_prop)))
      exact hcont.intervalIntegrable_of_Icc hc
    have hsplit : ∫ y in (1 : ℝ)..c, y ^ (ε - 1) * besselJ 0 y =
        (∫ y in (1 : ℝ)..c, g1 y) + ∫ y in (1 : ℝ)..c, g2 y := by
      rw [← intervalIntegral.integral_add hg1_int hg2_int]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hc] at hy
      have hy0 : 0 < y := zero_lt_one.trans_le hy.1
      have hsqrt : y ^ (ε - 1) * √(2 / (π * y)) = √(2 / π) * y ^ (ε - 3 / 2) := by
        rw [show 2 / (π * y) = (2 / π) * y⁻¹ by ring, sqrt_mul (by positivity), sqrt_inv,
          sqrt_eq_rpow y, ← rpow_neg hy0.le]
        calc y ^ (ε - 1) * (√(2 / π) * y ^ (-(1 / 2 : ℝ)))
            = √(2 / π) * (y ^ (ε - 1) * y ^ (-(1 / 2 : ℝ))) := by ring
          _ = √(2 / π) * y ^ (ε - 3 / 2) := by
            rw [← rpow_add hy0]; congr 2; ring
      dsimp only [g1, g2]
      linear_combination cos (y - π / 4) * hsqrt
    have hg1_bd : |∫ y in (1 : ℝ)..c, g1 y| ≤ √(2 / π) * 3 := by
      rw [show (∫ y in (1 : ℝ)..c, g1 y) =
          √(2 / π) * ∫ y in (1 : ℝ)..c, y ^ (ε - 3 / 2) * cos (y - π / 4) from
        intervalIntegral.integral_const_mul _ _, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (abs_integral_rpow_cos_le hε1 hc) (sqrt_nonneg _)
    have hg2_bd : |∫ y in (1 : ℝ)..c, g2 y| ≤ C₀ / (3 / 2 - ε) := by
      have hrpow_int : IntervalIntegrable (fun y : ℝ ↦ C₀ * y ^ (ε - 5 / 2)) volume 1 c := by
        have hcont : ContinuousOn (fun y : ℝ ↦ C₀ * y ^ (ε - 5 / 2)) (Set.Icc 1 c) :=
          continuousOn_const.mul (continuousOn_id.rpow_const fun y hy ↦
            Or.inl (zero_lt_one.trans_le hy.1).ne')
        exact hcont.intervalIntegrable_of_Icc hc
      have hle := (intervalIntegral.abs_integral_le_integral_abs hc).trans
        (intervalIntegral.integral_mono_on hc hg2_int.abs hrpow_int fun y hy ↦ ?_)
      · have heval : ∫ y in (1 : ℝ)..c, C₀ * y ^ (ε - 5 / 2) =
            C₀ * (1 - c ^ (ε - 3 / 2)) / (3 / 2 - ε) := by
          rw [intervalIntegral.integral_const_mul,
            integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
              rw [Set.uIcc_of_le hc] at h0; linarith [h0.1]⟩)]
          have hexp : ε - 5 / 2 + 1 = ε - 3 / 2 := by ring
          rw [hexp, one_rpow,
            show c ^ (ε - 3 / 2) - 1 = -(1 - c ^ (ε - 3 / 2)) by ring,
            show (ε - 3 / 2 : ℝ) = -(3 / 2 - ε) by ring, neg_div_neg_eq]
          ring
        rw [heval] at hle
        have hsub_le : 1 - c ^ (ε - 3 / 2) ≤ 1 := by
          linarith [rpow_nonneg (zero_lt_one.trans_le hc).le (ε - 3 / 2)]
        calc |∫ y in (1 : ℝ)..c, g2 y|
            ≤ C₀ * (1 - c ^ (ε - 3 / 2)) / (3 / 2 - ε) := hle
          _ ≤ C₀ * 1 / (3 / 2 - ε) := by gcongr; linarith
          _ = C₀ / (3 / 2 - ε) := by ring
      · have hy0 : 0 < y := zero_lt_one.trans_le hy.1
        dsimp only [g2]
        rw [abs_mul, abs_of_nonneg (rpow_nonneg hy0.le _)]
        calc y ^ (ε - 1) * |besselJ 0 y - √(2 / (π * y)) * cos (y - π / 4)|
            ≤ y ^ (ε - 1) * (C₀ * y ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (hbd₀ y hy.1) (rpow_nonneg hy0.le _)
          _ = C₀ * (y ^ (ε - 1) * y ^ (-(3 / 2 : ℝ))) := by ring
          _ = C₀ * y ^ (ε - 5 / 2) := by rw [← rpow_add hy0]; congr 2; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hg1_bd hg2_bd)
  exact (abs_add_le _ _).trans (by linarith)

/-- Coefficient growth bound for `f^{(2 - ε)}(x) = x ^ (-(2 - ε))` (`0 < ε < 1`): its
order-zero Bessel--Fourier coefficients satisfy `|f_m| ≤ C * j_m ^ (1 - ε)` for all `m ≥ 1`. -/
theorem exists_abs_besselFourierCoeff_rpow_neg_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      |besselFourierCoeff (fun x : ℝ ↦ x ^ (-(2 - ε))) m| ≤ C * (besselJZero m) ^ (1 - ε) := by
  obtain ⟨C₁, hC₁, hJ1⟩ := exists_two_div_besselJ_one_sq_le
  obtain ⟨B, hB, hint_bd⟩ := exists_abs_integral_rpow_sub_one_mul_besselJ_zero_le hε0 hε1
  obtain ⟨M, hM⟩ :=
    (tendsto_besselJZero_atTop.eventually (eventually_ge_atTop (1 : ℝ))).exists_forall_of_atTop
  -- Choose a constant absorbing finitely many small zeros with `besselJZero m < 1`.
  let K : ℝ := ∑ k ∈ Finset.Ico 1 M,
    |besselFourierCoeff (fun x : ℝ ↦ x ^ (-(2 - ε))) k| / (besselJZero k) ^ (1 - ε)
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun k hk ↦
    div_nonneg (abs_nonneg _) (rpow_nonneg (besselJZero_pos (Finset.mem_Ico.mp hk).1).le _)
  refine ⟨max (C₁ * B) (K + 1), lt_max_of_lt_left (mul_pos hC₁ hB), fun m hm ↦ ?_⟩
  have hj_pos : 0 < besselJZero m := besselJZero_pos hm
  by_cases hmM : M ≤ m
  · rw [besselFourierCoeff_def]
    have hjm : 1 ≤ besselJZero m := hM m hmM
    have hchg : ∫ x in (0 : ℝ)..1, x ^ (-(2 - ε)) * besselJ 0 (besselJZero m * x) * x =
        (besselJZero m) ^ (-ε) *
          ∫ y in (0 : ℝ)..besselJZero m, y ^ (ε - 1) * besselJ 0 y := by
      have hs := intervalIntegral.integral_comp_mul_left
        (fun y : ℝ ↦ y ^ (ε - 1) * besselJ 0 y) hj_pos.ne' (a := (0 : ℝ)) (b := 1)
      rw [mul_zero, mul_one, smul_eq_mul] at hs
      have heq : ∫ x in (0 : ℝ)..1, x ^ (-(2 - ε)) * besselJ 0 (besselJZero m * x) * x =
          (besselJZero m) ^ (1 - ε) *
            ∫ x in (0 : ℝ)..1, (besselJZero m * x) ^ (ε - 1) * besselJ 0 (besselJZero m * x) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with x hx
        rw [uIoc_of_le zero_le_one] at hx
        have hx0 : 0 < x := hx.1
        rw [mul_rpow hj_pos.le hx0.le]
        have hpow_j : (besselJZero m) ^ (1 - ε) * (besselJZero m) ^ (ε - 1) = 1 := by
          rw [← rpow_add hj_pos]; ring_nf; rw [rpow_zero]
        have hpow_x : x ^ (-(2 - ε)) * x = x ^ (ε - 1) := by
          nth_rw 2 [← rpow_one x]
          rw [← rpow_add hx0]; congr 1; ring
        calc x ^ (-(2 - ε)) * besselJ 0 (besselJZero m * x) * x
            = (x ^ (-(2 - ε)) * x) * besselJ 0 (besselJZero m * x) := by ring
          _ = x ^ (ε - 1) * besselJ 0 (besselJZero m * x) := by rw [hpow_x]
          _ = ((besselJZero m) ^ (1 - ε) * (besselJZero m) ^ (ε - 1)) *
                (x ^ (ε - 1) * besselJ 0 (besselJZero m * x)) := by rw [hpow_j, one_mul]
          _ = (besselJZero m) ^ (1 - ε) *
                ((besselJZero m) ^ (ε - 1) * x ^ (ε - 1) * besselJ 0 (besselJZero m * x)) := by
              ring
      rw [heq, hs, ← mul_assoc, ← rpow_neg_one, ← rpow_add hj_pos]
      congr 2; ring
    have hcoeff_nn : 0 ≤ 2 / besselJ 1 (besselJZero m) ^ 2 := by positivity
    rw [hchg, abs_mul, abs_mul, abs_of_nonneg hcoeff_nn,
      abs_of_nonneg (rpow_nonneg hj_pos.le (-ε))]
    have hpow_comb : besselJZero m * (besselJZero m) ^ (-ε) = (besselJZero m) ^ (1 - ε) := by
      nth_rw 1 [← rpow_one (besselJZero m)]
      rw [← rpow_add hj_pos, sub_eq_add_neg]
    calc (2 / besselJ 1 (besselJZero m) ^ 2) *
          ((besselJZero m) ^ (-ε) *
            |∫ y in (0 : ℝ)..besselJZero m, y ^ (ε - 1) * besselJ 0 y|)
        ≤ (C₁ * besselJZero m) * ((besselJZero m) ^ (-ε) * B) := by
          gcongr
          · exact hJ1 m hm
          · exact hint_bd (besselJZero m) hjm
      _ = (C₁ * B) * (besselJZero m * (besselJZero m) ^ (-ε)) := by ring
      _ = (C₁ * B) * (besselJZero m) ^ (1 - ε) := by rw [hpow_comb]
      _ ≤ max (C₁ * B) (K + 1) * (besselJZero m) ^ (1 - ε) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hj_pos.le _)
  · push Not at hmM
    have hmem : m ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨hm, hmM⟩
    have hle_K := Finset.single_le_sum (f := fun k ↦
      |besselFourierCoeff (fun x : ℝ ↦ x ^ (-(2 - ε))) k| / (besselJZero k) ^ (1 - ε))
      (fun k hk ↦ div_nonneg (abs_nonneg _)
        (rpow_nonneg (besselJZero_pos (Finset.mem_Ico.mp hk).1).le _)) hmem
    have hj_rpow : 0 < (besselJZero m) ^ (1 - ε) := rpow_pos_of_pos hj_pos _
    rw [← div_le_iff₀ hj_rpow]
    exact hle_K.trans ((by linarith : K ≤ K + 1).trans (le_max_right _ _))

/-- Specialization at `ε = 1 / 2`: the order-zero Bessel--Fourier coefficients of
`x ↦ x ^ (-3 / 2)` satisfy `|f_m| ≤ C * √j_m` for all `m ≥ 1`. -/
theorem exists_abs_besselFourierCoeff_rpow_neg_three_halves_le :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      |besselFourierCoeff (fun x : ℝ ↦ x ^ (-(3 / 2 : ℝ))) m| ≤ C * √(besselJZero m) := by
  obtain ⟨C, hC, hbd⟩ :=
    exists_abs_besselFourierCoeff_rpow_neg_le (ε := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun m hm ↦ ?_⟩
  have h := hbd m hm
  rw [show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← sqrt_eq_rpow] at h
  exact h

end Papers.arxiv_2410_17681

end
