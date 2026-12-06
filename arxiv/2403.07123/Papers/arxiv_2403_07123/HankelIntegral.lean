module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mümün Can, Levent Kargın, Mehmet Cenkci,
   Ayhan Dil, "On certain harmonic zeta functions", arXiv:2403.07123,
   https://arxiv.org/abs/2403.07123. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07123.Defs

import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Hankel Contour Integral and Regularized Mellin Term (`arXiv:2403.07123`)

Formalizes the analytic properties, power-series expansion, contour-radius invariance, special
values, and regularized Mellin splice of the Hankel contour integral $I(s, k)$ from
`C_H_Zeta.tex` (§2–§3).

## Main declarations

- `bernoulliLogCoeff_one`, `bernoulliLogCoeff_two`, `bernoulliLogCoeff_two_mul_add_one`,
  `bernoulliLogCoeff_two_mul`: closed-form evaluations of the generating coefficients $D_{n,k}$.
- `analyticOnNhd_hankelKernel`, `hasFPowerSeriesOnBall_hankelKernel`,
  `hasSum_hankelKernel_bernoulliLogCoeff`: analyticity and convergent power series of
  `hankelKernel k` on $\|z\| < 1 / k$.
- `integrableOn_hankelRay`, `integrableOn_hankelRay_Ioi_pos`, `hankelIntegralWith_eq_of_mem_Ioo`,
  `differentiable_hankelIntegral`, `analyticOnNhd_hankelIntegral`: integrability, contour-radius
  invariance, and entirety of `hankelIntegral k`.
- `hankelIntegral_eq_ray_of_re_pos`, `hankelIntegral_nat_succ`, `hankelIntegral_neg_nat`,
  `hankelMellinTerm_eq_Gamma_mul_hankelIntegral`, `differentiable_hankelMellinTerm`,
  `analyticOnNhd_hankelMellinTerm`, `integrableOn_zetaAI`, `iteratedDeriv_hankelMellinTerm_one`:
  Mellin representation for $\mathrm{Re}(s) > 0$, vanishing at positive integers, residue
  evaluations at nonpositive integers, entirety of `hankelMellinTerm k`, and Taylor derivatives at
  $s = 1$.

## Source correspondence (`C_H_Zeta.tex`)

- Eq. `Dnk` (L954–973) & odd/even coefficient formulas (L999–1002):
  `hasSum_hankelKernel_bernoulliLogCoeff`, `bernoulliLogCoeff_one`, `bernoulliLogCoeff_two`,
  `bernoulliLogCoeff_two_mul_add_one`, `bernoulliLogCoeff_two_mul`.
- Eq. `Isk` (L668–695), Eq. `10` (L697–703), & L778 (`I(n, k) = 0`):
  `hankelIntegralWith_eq_of_mem_Ioo`, `differentiable_hankelIntegral`,
  `hankelIntegral_eq_ray_of_re_pos`, `hankelIntegral_nat_succ`.
- Proof of Theorem `mteo1` (L880–894) & L996–1001:
  `hankelIntegral_neg_nat`, `hankelMellinTerm_eq_Gamma_mul_hankelIntegral`,
  `differentiable_hankelMellinTerm`, `iteratedDeriv_hankelMellinTerm_one`.

## Formalization notes

None.
-/

public section

open Complex Real Filter MeasureTheory Finset
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2403_07123

/-! ### Closed-Form Evaluations of `bernoulliLogCoeff` -/

/-- First generating coefficient $D_{1,k} = \frac{1}{2k}$ for $k \ge 1$. -/
lemma bernoulliLogCoeff_one {k : ℕ} (hk : 1 ≤ k) :
    bernoulliLogCoeff 1 k = (2 * (k : ℂ))⁻¹ := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [bernoulliLogCoeff_def]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, Finset.Icc_self,
    Finset.sum_singleton, Nat.choose_self, Nat.sub_self, bernoulli_zero, bernoulli_one,
    Rat.cast_one, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
  rw [show (1 : ℤ) - 1 - 1 = -1 by norm_num, zpow_neg_one]
  field_simp [hk0]

/-- Second generating coefficient $D_{2,k} = \frac{1}{4} + \frac{1}{24k}$ for $k \ge 1$. -/
lemma bernoulliLogCoeff_two {k : ℕ} (hk : 1 ≤ k) :
    bernoulliLogCoeff 2 k = 1 / 4 + (24 * (k : ℂ))⁻¹ := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [bernoulliLogCoeff_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self,
    Finset.sum_singleton]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, zpow_neg_one]
  field_simp [hk0]; ring

/-- Odd-index generating coefficient
$D_{2m+1,k} = \frac{B_{2m}}{2(2m)!}\left(k^{2m-1} + \frac{1}{2m}\right)$ for $k, m \ge 1$. -/
theorem bernoulliLogCoeff_two_mul_add_one {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    bernoulliLogCoeff (2 * m + 1) k =
      (1 / 2 : ℂ) * ((bernoulli (2 * m) : ℚ) : ℂ) / ((2 * m).factorial : ℂ) *
        ((k : ℂ) ^ (2 * m - 1) + (2 * (m : ℂ))⁻¹) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfact : ((2 * m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2m1 : (2 : ℂ) * (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * m + 1 ≠ 0)
  rw [bernoulliLogCoeff_def]
  let f : ℕ → ℂ := fun j ↦
    ((2 * m + 1).choose j : ℂ) * (k : ℂ) ^ (((2 * m + 1 : ℕ) : ℤ) - 1 - (j : ℤ)) / (j : ℂ) *
      ((bernoulli (2 * m + 1 - j) : ℚ) : ℂ) * ((bernoulli j : ℚ) : ℂ)
  have hsub : ({1, 2 * m} : Finset ℕ) ⊆ Finset.Icc 1 (2 * m + 1) := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hj ⊢
    rcases hj with rfl | rfl <;> omega
  have hsum : ∑ j ∈ Finset.Icc 1 (2 * m + 1), f j = f 1 + f (2 * m) := by
    rw [← Finset.sum_subset hsub ?_, Finset.sum_pair (by omega)]
    intro j hj hjn
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, not_or] at hj hjn
    dsimp only [f]
    rcases Nat.even_or_odd j with ⟨r, _⟩ | hodd
    · simp [bernoulli_eq_zero_of_odd ⟨m - r, by omega⟩ (by omega : 1 < 2 * m + 1 - j)]
    · simp [bernoulli_eq_zero_of_odd hodd (by omega : 1 < j)]
  change ((-1 : ℂ) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) *
      ∑ j ∈ Finset.Icc 1 (2 * m + 1), f j = _
  rw [hsum]
  have hch : (2 * m + 1).choose (2 * m) = 2 * m + 1 := by
    rw [← Nat.choose_symm (by omega : 2 * m ≤ 2 * m + 1), show 2 * m + 1 - 2 * m = 1 by omega,
      Nat.choose_one_right]
  have hf1 : f 1 = ((2 * m + 1 : ℕ) : ℂ) * (k : ℂ) ^ (2 * m - 1) *
      ((bernoulli (2 * m) : ℚ) : ℂ) * (-1 / 2 : ℂ) := by
    dsimp only [f]
    rw [Nat.choose_one_right, show 2 * m + 1 - 1 = 2 * m by omega,
      show ((2 * m + 1 : ℕ) : ℤ) - 1 - ((1 : ℕ) : ℤ) = ((2 * m - 1 : ℕ) : ℤ) by omega,
      zpow_natCast, bernoulli_one]
    push_cast; ring
  have hf2m : f (2 * m) = ((2 * m + 1 : ℕ) : ℂ) / (2 * (m : ℂ)) *
      (-1 / 2 : ℂ) * ((bernoulli (2 * m) : ℚ) : ℂ) := by
    dsimp only [f]
    rw [hch, show 2 * m + 1 - 2 * m = 1 by omega,
      show ((2 * m + 1 : ℕ) : ℤ) - 1 - ((2 * m : ℕ) : ℤ) = 0 by omega,
      zpow_zero, bernoulli_one]
    push_cast; ring
  rw [hf1, hf2m, show (-1 : ℂ) ^ (2 * m + 1) = -1 by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one], Nat.factorial_succ]
  push_cast; field_simp [hk0, hm0, hfact, h2m1]; ring

/-- Even-index generating coefficient $D_{2j,k}$ for $k \ge 1$ and $j \ge 2$. -/
theorem bernoulliLogCoeff_two_mul {k j : ℕ} (hk : 1 ≤ k) (hj : 2 ≤ j) :
    bernoulliLogCoeff (2 * j) k =
      (1 / ((2 * j).factorial : ℂ)) *
        ∑ v ∈ Finset.Icc 1 j,
          ((2 * j).choose (2 * v) : ℂ) *
            ((k : ℂ) ^ ((2 * j : ℤ) - 1 - 2 * v) / (2 * (v : ℂ))) *
            ((bernoulli (2 * j - 2 * v) : ℚ) : ℂ) * ((bernoulli (2 * v) : ℚ) : ℂ) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
  rw [bernoulliLogCoeff_def, show (-1 : ℂ) ^ (2 * j) = 1 by rw [pow_mul, neg_one_sq, one_pow]]
  congr 1
  let f : ℕ → ℂ := fun i ↦
    ((2 * j).choose i : ℂ) * (k : ℂ) ^ (((2 * j : ℕ) : ℤ) - 1 - (i : ℤ)) / (i : ℂ) *
      ((bernoulli (2 * j - i) : ℚ) : ℂ) * ((bernoulli i : ℚ) : ℂ)
  have hsub : (Finset.Icc 1 j).image (fun v ↦ 2 * v) ⊆ Finset.Icc 1 (2 * j) := fun i hi ↦ by
    rcases Finset.mem_image.mp hi with ⟨v, hv, rfl⟩
    rw [Finset.mem_Icc] at hv ⊢; omega
  have hsum : ∑ i ∈ Finset.Icc 1 (2 * j), f i = ∑ v ∈ Finset.Icc 1 j, f (2 * v) := by
    rw [← Finset.sum_subset hsub ?_, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    intro i hi hin
    rw [Finset.mem_Icc] at hi
    simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and] at hin
    dsimp only [f]
    rcases Nat.even_or_odd i with ⟨v, hv⟩ | hodd
    · exact absurd (by omega : 2 * v = i) (hin v (by omega))
    · rcases eq_or_lt_of_le hi.1 with rfl | hgt
      · simp [bernoulli_eq_zero_of_odd ⟨j - 1, by omega⟩ (by omega : 1 < 2 * j - 1)]
      · simp [bernoulli_eq_zero_of_odd hodd hgt]
  change ∑ i ∈ Finset.Icc 1 (2 * j), f i = _
  rw [hsum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only [f]; push_cast
  rw [show (2 : ℤ) * (j : ℤ) - 1 - 2 * (v : ℤ) = (2 * j : ℤ) - 2 * v - 1 by ring,
    zpow_sub₀ hk0, zpow_one]
  ring

/-! ### Analyticity and Taylor Series of `hankelKernel` -/

private noncomputable def expQuot (z : ℂ) : ℂ := dslope Complex.exp 0 z

private lemma expQuot_zero : expQuot 0 = 1 := by simp [expQuot, dslope_same, Complex.deriv_exp]

private lemma expQuot_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    expQuot z = (Complex.exp z - 1) / z := by
  simp [expQuot, dslope_of_ne _ hz, slope_def_field]

private lemma differentiable_expQuot : Differentiable ℂ expQuot := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    Complex.differentiable_exp.differentiableOn

private lemma norm_expQuot_sub_one_lt {z : ℂ} (hz : ‖z‖ < 1) : ‖expQuot z - 1‖ < 1 := by
  by_cases hz0 : z = 0
  · subst hz0; simp [expQuot_zero]
  · rw [expQuot_of_ne_zero hz0, div_sub_one hz0, norm_div]
    calc ‖Complex.exp z - 1 - z‖ / ‖z‖
        ≤ ‖z‖ ^ 2 / ‖z‖ := by gcongr; exact Complex.norm_exp_sub_one_sub_id_le hz.le
      _ = ‖z‖ := by rw [sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz0)]
      _ < 1 := hz

private lemma expQuot_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) :
    expQuot z ∈ Complex.slitPlane :=
  Complex.ball_one_subset_slitPlane
    (by simpa [Metric.mem_ball, dist_eq_norm] using norm_expQuot_sub_one_lt hz)

private noncomputable def logExpQuot (z : ℂ) : ℂ := Complex.log (expQuot z)

private lemma logExpQuot_zero : logExpQuot 0 = 0 := by simp [logExpQuot, expQuot_zero]

private lemma analyticOnNhd_logExpQuot : AnalyticOnNhd ℂ logExpQuot (Metric.ball 0 1) :=
  AnalyticOnNhd.clog
    ((differentiable_expQuot.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _))
    (fun _ hz ↦ expQuot_mem_slitPlane (by simpa using hz))

private noncomputable def logSlope (z : ℂ) : ℂ := dslope logExpQuot 0 z

private lemma analyticOnNhd_logSlope : AnalyticOnNhd ℂ logSlope (Metric.ball 0 1) :=
  analyticOnNhd_logExpQuot.dslope 0

private lemma deriv_logExpQuot_eq_dslope_bernoulli_of_ne {z : ℂ} (hz0 : z ≠ 0)
    (hz1 : ‖z‖ < 1) :
    deriv logExpQuot z = dslope (Bernoulli.bernoulliGenKernel 1) 0 z := by
  have hz2pi : ‖z‖ < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hexp_ne : Complex.exp z - 1 ≠ 0 :=
    Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi hz0 hz2pi
  have hd_eq : HasDerivAt expQuot ((z * Complex.exp z - (Complex.exp z - 1)) / z ^ 2) z := by
    refine (((((Complex.hasDerivAt_exp z).sub_const 1).div (hasDerivAt_id' z) hz0).congr_deriv
      (by ring))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    exact expQuot_of_ne_zero hw
  have hd_log : HasDerivAt logExpQuot
      (((z * Complex.exp z - (Complex.exp z - 1)) / z ^ 2) / expQuot z) z :=
    ((Complex.hasDerivAt_log (expQuot_mem_slitPlane hz1)).comp z hd_eq).congr_deriv (by ring)
  rw [hd_log.deriv, expQuot_of_ne_zero hz0, dslope_of_ne _ hz0, slope_def_field, sub_zero,
    Bernoulli.bernoulliGenKernel_zero, Bernoulli.bernoulliGenKernel_of_ne_zero 1 hz0, one_mul]
  field_simp [hz0, hexp_ne]

private lemma deriv_logExpQuot_eq_dslope_bernoulli {z : ℂ} (hz1 : ‖z‖ < 1) :
    deriv logExpQuot z = dslope (Bernoulli.bernoulliGenKernel 1) 0 z := by
  by_cases hz0 : z = 0
  · subst hz0
    have hc1 : ContinuousAt (deriv logExpQuot) 0 :=
      (analyticOnNhd_logExpQuot.deriv 0 (by simp)).continuousAt
    have hc2 : ContinuousAt (dslope (Bernoulli.bernoulliGenKernel 1) 0) 0 :=
      ((Bernoulli.analyticOnNhd_bernoulliGenKernel 1).dslope 0 0
        (by simp [Real.pi_pos])).continuousAt
    let u : ℕ → ℂ := fun n ↦ ((n + 2 : ℕ) : ℂ)⁻¹
    have hu_lim : Tendsto u atTop (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)))).congr
        fun n ↦ by simp [u]
    refine tendsto_nhds_unique (hc1.tendsto.comp hu_lim)
      ((hc2.tendsto.comp hu_lim).congr fun n ↦ ?_)
    have hn_ne : u n ≠ 0 := by simp only [u, ne_eq, inv_eq_zero, Nat.cast_eq_zero]; omega
    have hn_norm : ‖u n‖ < 1 := by
      simp only [u, norm_inv, Complex.norm_natCast, inv_lt_one_iff₀]
      exact Or.inr (by exact_mod_cast (by omega : 1 < n + 2))
    exact (deriv_logExpQuot_eq_dslope_bernoulli_of_ne hn_ne hn_norm).symm
  · exact deriv_logExpQuot_eq_dslope_bernoulli_of_ne hz0 hz1

private lemma logSlope_zero : logSlope 0 = (1 / 2 : ℂ) := by
  rw [logSlope, dslope_same, deriv_logExpQuot_eq_dslope_bernoulli (by simp), dslope_same,
    ← iteratedDeriv_one, Bernoulli.iteratedDeriv_bernoulliGenKernel_zero,
    Polynomial.bernoulli_one]
  simp only [map_sub, Polynomial.aeval_X]; norm_num

private lemma hankelKernel_eq_factor {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : ‖z‖ < 2 * Real.pi / k) :
    hankelKernel k z =
      (k : ℂ)⁻¹ * Bernoulli.bernoulliGenKernel 1 ((k : ℂ) * z) * logSlope z := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [hankelKernel_def]
  by_cases hz0 : z = 0
  · subst hz0
    simp only [↓reduceIte, mul_zero, Bernoulli.bernoulliGenKernel_zero, logSlope_zero, mul_one]
    ring
  · have hkz0 : (k : ℂ) * z ≠ 0 := mul_ne_zero hk0 hz0
    have hkz_norm : ‖(k : ℂ) * z‖ < 2 * Real.pi := by
      rw [norm_mul, Complex.norm_natCast]; exact (lt_div_iff₀' hk_pos).mp hz
    have hexp_ne : Complex.exp ((k : ℂ) * z) - 1 ≠ 0 :=
      Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi hkz0 hkz_norm
    rw [ite_eq_right hz0, Bernoulli.bernoulliGenKernel_of_ne_zero 1 hkz0, logSlope,
      dslope_of_ne _ hz0, slope_def_field, sub_zero, logExpQuot_zero, sub_zero]
    simp only [logExpQuot, expQuot_of_ne_zero hz0, one_mul]
    field_simp [hk0, hz0, hexp_ne]

/-- `hankelKernel k` is complex analytic on `Metric.ball 0 (min 1 (2 * π / k))` for $k \ge 1$. -/
theorem analyticOnNhd_hankelKernel_ball_min {k : ℕ} (hk : 1 ≤ k) :
    AnalyticOnNhd ℂ (hankelKernel k) (Metric.ball 0 (min 1 (2 * Real.pi / k))) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  let F : ℂ → ℂ := fun z ↦
    (k : ℂ)⁻¹ * Bernoulli.bernoulliGenKernel 1 ((k : ℂ) * z) * logSlope z
  have hF : AnalyticOnNhd ℂ F (Metric.ball 0 (min 1 (2 * Real.pi / k))) := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hz
    have h1 : AnalyticAt ℂ
        (fun w : ℂ ↦ (k : ℂ)⁻¹ * Bernoulli.bernoulliGenKernel 1 ((k : ℂ) * w)) z :=
      analyticAt_const.mul ((Bernoulli.analyticAt_bernoulliGenKernel 1 (by
        rw [norm_mul, Complex.norm_natCast]; exact (lt_div_iff₀' hk_pos).mp hz.2)).comp
        (analyticAt_const.mul analyticAt_id))
    exact h1.mul (analyticOnNhd_logSlope z
      (by simpa [Metric.mem_ball, dist_zero_right] using hz.1))
  refine hF.congr Metric.isOpen_ball fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hz
  exact (hankelKernel_eq_factor hk hz.2).symm

private lemma inv_le_min_one_two_pi_div {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ)⁻¹ ≤ min 1 (2 * Real.pi / k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine le_min (inv_le_one_of_one_le₀ hk1) ?_
  rw [inv_eq_one_div]; gcongr; linarith [Real.pi_gt_three]

/-- `hankelKernel k` is complex analytic on `Metric.ball 0 (k : ℝ)⁻¹` for $k \ge 1$. -/
theorem analyticOnNhd_hankelKernel {k : ℕ} (hk : 1 ≤ k) :
    AnalyticOnNhd ℂ (hankelKernel k) (Metric.ball 0 (k : ℝ)⁻¹) :=
  (analyticOnNhd_hankelKernel_ball_min hk).mono
    (Metric.ball_subset_ball (inv_le_min_one_two_pi_div hk))

private lemma iteratedDeriv_id_mul_zero {f : ℂ → ℂ} (m : ℕ)
    (hf : ContDiffAt ℂ (m + 1 : ℕ) f 0) :
    iteratedDeriv (m + 1) (fun z : ℂ ↦ z * f z) 0 = (m + 1 : ℂ) * iteratedDeriv m f 0 := by
  have hid : ContDiffAt ℂ (m + 1 : ℕ) (id : ℂ → ℂ) 0 := contDiff_id.contDiffAt
  have hmul := iteratedDeriv_mul (x := (0 : ℂ)) (n := m + 1) hid hf
  change iteratedDeriv (m + 1) (id * f) 0 = _
  rw [hmul, Finset.sum_range_succ']
  simp only [iteratedDeriv_zero, id_eq, mul_zero, zero_mul, add_zero]
  rw [Finset.sum_eq_single 0]
  · simp [iteratedDeriv_one]
  · intro i hi hne; rw [Finset.mem_range] at hi; simp [iteratedDeriv_id, hne]
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos m)) hmem

private lemma aeval_bernoulli_one_eq (n : ℕ) :
    Polynomial.aeval (1 : ℂ) (Polynomial.bernoulli n) =
      (-1 : ℂ) ^ n * ((bernoulli n : ℚ) : ℂ) := by
  have hev := congrArg (algebraMap ℚ ℂ) (Polynomial.bernoulli_eval_one_sub n 0)
  rw [sub_zero, Polynomial.bernoulli_eval_zero] at hev
  simpa [Polynomial.aeval_def, Polynomial.eval_map, Polynomial.eval₂_at_apply] using hev

private lemma iteratedDeriv_logSlope_zero (m : ℕ) :
    iteratedDeriv m logSlope 0 =
      (-1 : ℂ) ^ (m + 1) * ((bernoulli (m + 1) : ℚ) : ℂ) / ((m + 1 : ℂ) * (m + 1)) := by
  let g := Bernoulli.bernoulliGenKernel 1
  have hpi : (0 : ℂ) ∈ {w : ℂ | ‖w‖ < 2 * Real.pi} := by simp [Real.pi_pos]
  have hdg_cd : ContDiffAt ℂ ((m + 1 : ℕ) : WithTop ℕ∞) (dslope g 0) 0 :=
    ((Bernoulli.analyticOnNhd_bernoulliGenKernel 1).dslope 0 0 hpi).contDiffAt.of_le le_top
  have h_id_dg : (fun z : ℂ ↦ z * dslope g 0 z) = fun z : ℂ ↦ g z - 1 := by
    ext z; simpa [g, sub_zero, Bernoulli.bernoulliGenKernel_zero, smul_eq_mul] using
      sub_smul_dslope g 0 z
  have hstep1 : (m + 1 : ℂ) * iteratedDeriv m (dslope g 0) 0 = iteratedDeriv (m + 1) g 0 := by
    rw [← iteratedDeriv_id_mul_zero m hdg_cd, h_id_dg]
    have hsub : (fun z : ℂ ↦ g z - 1) = g - fun _ ↦ (1 : ℂ) := rfl
    have hg_cd : ContDiffAt ℂ ((m + 1 : ℕ) : WithTop ℕ∞) g 0 :=
      (Bernoulli.analyticAt_bernoulliGenKernel 1 (by simp [Real.pi_pos])).contDiffAt.of_le le_top
    rw [hsub, iteratedDeriv_sub hg_cd contDiffAt_const, iteratedDeriv_const,
      ite_eq_right (Nat.succ_ne_zero m), sub_zero]
  have hm1 : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hdg_val : iteratedDeriv m (dslope g 0) 0 =
      (-1 : ℂ) ^ (m + 1) * ((bernoulli (m + 1) : ℚ) : ℂ) / (m + 1 : ℂ) := by
    rw [eq_div_iff hm1, mul_comm, hstep1,
      Bernoulli.iteratedDeriv_bernoulliGenKernel_zero 1 (m + 1), aeval_bernoulli_one_eq]
  have hls_cd : ContDiffAt ℂ ((m + 1 : ℕ) : WithTop ℕ∞) logSlope 0 :=
    (analyticOnNhd_logSlope 0 (by simp)).contDiffAt.of_le le_top
  have h_id_ls : (fun z : ℂ ↦ z * logSlope z) = logExpQuot := by
    ext z; simpa [logSlope, logExpQuot_zero, sub_zero, smul_eq_mul] using
      sub_smul_dslope logExpQuot 0 z
  have hstep2 : (m + 1 : ℂ) * iteratedDeriv m logSlope 0 = iteratedDeriv m (dslope g 0) 0 := by
    rw [← iteratedDeriv_id_mul_zero m hls_cd, h_id_ls, iteratedDeriv_succ']
    refine Filter.EventuallyEq.iteratedDeriv_eq (n := m) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    exact deriv_logExpQuot_eq_dslope_bernoulli
      (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  rw [eq_div_iff (mul_ne_zero hm1 hm1)]
  calc iteratedDeriv m logSlope 0 * ((m + 1 : ℂ) * (m + 1 : ℂ))
      = ((m + 1 : ℂ) * iteratedDeriv m logSlope 0) * (m + 1 : ℂ) := by ring
    _ = iteratedDeriv m (dslope g 0) 0 * (m + 1 : ℂ) := by rw [hstep2]
    _ = (-1 : ℂ) ^ (m + 1) * ((bernoulli (m + 1) : ℚ) : ℂ) := by
        rw [hdg_val, div_mul_cancel₀ _ hm1]

private lemma hasSum_and_summable_norm_logSlope {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
        (fun m : ℕ ↦
          (-1 : ℂ) ^ (m + 1) * ((bernoulli (m + 1) : ℚ) : ℂ) /
            (((m + 1).factorial : ℂ) * (m + 1 : ℂ)) * z ^ m)
        (logSlope z) ∧
      Summable
        (fun m : ℕ ↦
          ‖(-1 : ℂ) ^ (m + 1) * ((bernoulli (m + 1) : ℚ) : ℂ) /
            (((m + 1).factorial : ℂ) * (m + 1 : ℂ)) * z ^ m‖) := by
  let R : ℝ := (‖z‖ + 1) / 2
  have hR0 : 0 < R := by dsimp [R]; linarith [norm_nonneg z]
  have hd : DifferentiableOn ℂ logSlope (Metric.closedBall 0 R) :=
    analyticOnNhd_logSlope.differentiableOn.mono
      (Metric.closedBall_subset_ball (by dsimp [R]; linarith))
  let Rnn : ℝ≥0 := ⟨R, hR0.le⟩
  have hfps := hd.hasFPowerSeriesOnBall (by exact_mod_cast hR0 : (0 : ℝ≥0) < Rnn)
  have hmem : z ∈ Metric.eball (0 : ℂ) Rnn := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm]
    exact show ‖z‖ < R by dsimp [R]; linarith
  have hcoeff : ∀ m : ℕ, cauchyPowerSeries logSlope 0 Rnn m (fun _ ↦ z) =
      (-1 : ℂ) ^ (m + 1) * ((bernoulli (m + 1) : ℚ) : ℂ) /
        (((m + 1).factorial : ℂ) * (m + 1 : ℂ)) * z ^ m := fun m ↦ by
    have hfac := hfps.factorial_smul 1 m
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
      iteratedDeriv_logSlope_zero, nsmul_eq_mul] at hfac
    have hfk : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hone : cauchyPowerSeries logSlope 0 Rnn m (fun _ ↦ (1 : ℂ)) =
        (-1 : ℂ) ^ (m + 1) * ((bernoulli (m + 1) : ℚ) : ℂ) /
          (((m + 1).factorial : ℂ) * (m + 1 : ℂ)) := by
      rw [Nat.factorial_succ]; push_cast; field_simp [hfk, hm1] at hfac ⊢; linear_combination hfac
    have hw : cauchyPowerSeries logSlope 0 Rnn m (fun _ ↦ z) =
        z ^ m * cauchyPowerSeries logSlope 0 Rnn m (fun _ ↦ (1 : ℂ)) := by
      have hfun : (fun _ : Fin m ↦ z) = fun _ : Fin m ↦ z • (1 : ℂ) := by ext; simp
      conv_lhs => rw [hfun]
      rw [(cauchyPowerSeries logSlope 0 Rnn m).map_smul_univ]; simp
    rw [hw, hone, mul_comm]
  refine ⟨by simpa [zero_add, hcoeff] using hfps.hasSum hmem, ?_⟩
  have hmem' : z ∈ Metric.eball (0 : ℂ) (cauchyPowerSeries logSlope 0 Rnn).radius :=
    mem_eball_zero_iff.mpr ((mem_eball_zero_iff.mp hmem).trans_le hfps.r_le)
  simpa [hcoeff] using (cauchyPowerSeries logSlope 0 Rnn).summable_norm_apply hmem'

private lemma hasSum_and_summable_norm_hankelKernel_aux {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : ‖z‖ < min 1 (2 * Real.pi / k)) :
    HasSum (fun m : ℕ ↦ bernoulliLogCoeff (m + 1) k * z ^ m) (hankelKernel k z) ∧
      Summable (fun m : ℕ ↦ ‖bernoulliLogCoeff (m + 1) k * z ^ m‖) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [lt_min_iff] at hz
  have hkz_norm : ‖(k : ℂ) * z‖ < 2 * Real.pi := by
    rw [norm_mul, Complex.norm_natCast]; exact (lt_div_iff₀' hk_pos).mp hz.2
  let a : ℕ → ℂ := fun i ↦
    (-1 : ℂ) ^ i * ((bernoulli i : ℚ) : ℂ) * (k : ℂ) ^ ((i : ℤ) - 1) / (i.factorial : ℂ)
  let b : ℕ → ℂ := fun r ↦
    (-1 : ℂ) ^ (r + 1) * ((bernoulli (r + 1) : ℚ) : ℂ) /
      (((r + 1).factorial : ℂ) * (r + 1 : ℂ))
  have ha_eq : ∀ i : ℕ,
      a i * z ^ i = (k : ℂ)⁻¹ * (Polynomial.aeval (1 : ℂ) (Polynomial.bernoulli i) *
        ((k : ℂ) * z) ^ i / (i.factorial : ℂ)) := fun i ↦ by
    have hkzpow : (k : ℂ)⁻¹ * ((k : ℂ) * z) ^ i = (k : ℂ) ^ ((i : ℤ) - 1) * z ^ i := by
      rw [mul_pow, ← mul_assoc, sub_eq_add_neg, zpow_add₀ hk0, zpow_natCast, zpow_neg_one,
        mul_comm ((k : ℂ) ^ i)]
    calc a i * z ^ i
        = (-1 : ℂ) ^ i * ((bernoulli i : ℚ) : ℂ) * ((k : ℂ) ^ ((i : ℤ) - 1) * z ^ i) /
            (i.factorial : ℂ) := by dsimp only [a]; ring
      _ = _ := by rw [← hkzpow, aeval_bernoulli_one_eq]; ring
  have ha_sum : HasSum (fun i : ℕ ↦ a i * z ^ i)
      ((k : ℂ)⁻¹ * Bernoulli.bernoulliGenKernel 1 ((k : ℂ) * z)) :=
    ((Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial 1 hkz_norm).mul_left
      (k : ℂ)⁻¹).congr_fun ha_eq
  have ha_norm : Summable (fun i : ℕ ↦ ‖a i * z ^ i‖) :=
    ((Bernoulli.summable_norm_aeval_bernoulli_mul_pow_div_factorial 1
      hkz_norm).mul_left ‖(k : ℂ)⁻¹‖).congr fun i ↦ by rw [← norm_mul, ha_eq i]
  obtain ⟨hb_sum, hb_norm⟩ := hasSum_and_summable_norm_logSlope hz.1
  have hmul_sum := hasSum_sum_range_mul_of_summable_norm ha_norm hb_norm
  have hmul_norm := summable_norm_sum_mul_range_of_summable_norm ha_norm hb_norm
  rw [ha_sum.tsum_eq, hb_sum.tsum_eq, ← hankelKernel_eq_factor hk hz.2] at hmul_sum
  have hterm : ∀ m : ℕ,
      (∑ i ∈ Finset.range (m + 1), (a i * z ^ i) * (b (m - i) * z ^ (m - i))) =
        bernoulliLogCoeff (m + 1) k * z ^ m := fun m ↦ by
    have hzpow : ∀ i ∈ Finset.range (m + 1),
        (a i * z ^ i) * (b (m - i) * z ^ (m - i)) = (a i * b (m - i)) * z ^ m := fun i hi ↦ by
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hi))]
    rw [Finset.sum_congr rfl hzpow, ← Finset.sum_mul, bernoulliLogCoeff_def]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ ↦ m + 1 - i) (fun _ hi ↦ by
        rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
      (fun _ hi₁ _ hi₂ heq ↦ by rw [Finset.mem_range] at hi₁ hi₂; omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact ⟨m + 1 - j, Finset.mem_range.mpr
        (by omega), by omega⟩) fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub1 : m + 1 - (m + 1 - i) = i := by omega
    have hsub2 : m - i + 1 = m + 1 - i := by omega
    have hne1 : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : ((m + 1 - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm1i : ((m + 1 - i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hchC : ((m + 1).choose (m + 1 - i) : ℂ) *
        (((m + 1 - i).factorial : ℂ) * (i.factorial : ℂ)) = ((m + 1).factorial : ℂ) := by
      have hch := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 - i ≤ m + 1)
      rw [hsub1] at hch; exact_mod_cast (by simpa [mul_assoc] using hch)
    have hneg : (-1 : ℂ) ^ i * (-1 : ℂ) ^ (m + 1 - i) = (-1 : ℂ) ^ (m + 1) := by
      rw [← pow_add, show i + (m + 1 - i) = m + 1 by omega]
    have hkexp : (i : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) - 1 - ((m + 1 - i : ℕ) : ℤ) := by omega
    dsimp only [a, b]; rw [hsub1, ← hkexp]; simp only [hsub2]
    rw [show ((m - i : ℕ) : ℂ) + 1 = ((m + 1 - i : ℕ) : ℂ) by exact_mod_cast hsub2]
    field_simp [hne1, hne2, hne3, hm1i]; rw [← hchC, ← hneg]; ring
  exact ⟨hmul_sum.congr_fun (fun m ↦ (hterm m).symm), hmul_norm.congr fun m ↦ by rw [hterm]⟩

/-- Convergent Taylor series of `hankelKernel k` on $\|z\| < 1 / k$ for $k \ge 1$. -/
theorem hasSum_hankelKernel_bernoulliLogCoeff {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : ‖z‖ < (k : ℝ)⁻¹) :
    HasSum (fun m : ℕ ↦ bernoulliLogCoeff (m + 1) k * z ^ m) (hankelKernel k z) :=
  (hasSum_and_summable_norm_hankelKernel_aux hk
    (hz.trans_le (inv_le_min_one_two_pi_div hk))).1

/-- Power-series expansion of `hankelKernel k` on the open ball of radius $1 / k$ around $0$ for
$k \ge 1$. -/
theorem hasFPowerSeriesOnBall_hankelKernel {k : ℕ} (hk : 1 ≤ k) :
    HasFPowerSeriesOnBall (hankelKernel k)
      (FormalMultilinearSeries.ofScalars ℂ fun m : ℕ ↦ bernoulliLogCoeff (m + 1) k)
      0 (k : ℝ≥0∞)⁻¹ := by
  have hk_pos : (0 : ℝ) < k := by positivity
  let p := FormalMultilinearSeries.ofScalars ℂ fun m : ℕ ↦ bernoulliLogCoeff (m + 1) k
  have hle : (k : ℝ≥0∞)⁻¹ ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_lt : (r : ℝ) < (k : ℝ)⁻¹ := by
      have hr' : (r : ℝ≥0∞) < ENNReal.ofReal (k : ℝ)⁻¹ := by
        simpa [ENNReal.ofReal_inv_of_pos hk_pos] using hr
      rw [← ENNReal.ofReal_coe_nnreal] at hr'
      exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hk_pos)).mp hr'
    have hnorm : ‖(r : ℂ)‖ < (k : ℝ)⁻¹ := by
      simpa [Complex.norm_real, Real.norm_of_nonneg r.2] using hr_lt
    have hs := (hasSum_and_summable_norm_hankelKernel_aux hk
      (hnorm.trans_le (inv_le_min_one_two_pi_div hk))).2
    refine p.le_radius_of_summable_norm (hs.congr fun m ↦ ?_)
    simp [p, norm_pow, Complex.norm_real]
  refine ⟨hle, by simp, fun {y} hy ↦ ?_⟩
  rw [Metric.mem_eball, edist_zero_right] at hy
  have hy_lt : ‖y‖ < (k : ℝ)⁻¹ := by
    have hy' : ENNReal.ofReal ‖y‖ < ENNReal.ofReal (k : ℝ)⁻¹ := by
      simpa [eNorm_eq_nnNorm, ENNReal.ofReal_inv_of_pos hk_pos] using hy
    exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hk_pos)).mp hy'
  rw [zero_add]
  refine (hasSum_hankelKernel_bernoulliLogCoeff hk hy_lt).congr_fun fun m ↦ ?_
  simp [mul_comm]

/-! ### Integrability, Contour-Radius Invariance, and Entirety of `hankelIntegral` -/

private noncomputable def rayKernel (k : ℕ) (x : ℝ) : ℂ :=
  (Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)) *
    Complex.log ((1 - Complex.exp (-(x : ℂ))) / x)

private lemma half_inv_lt_inv {k : ℕ} (hk : 1 ≤ k) : (2 * (k : ℝ))⁻¹ < (k : ℝ)⁻¹ := by
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [inv_lt_inv₀ (by positivity) hk_pos]; linarith

private lemma norm_ofReal_mul_exp_I {ε : ℝ} (hε : 0 ≤ ε) (θ : ℝ) :
    ‖(ε : ℂ) * Complex.exp (Complex.I * θ)‖ = ε := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma integrableOn_const_mul_rpow_exp_neg_half (C A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) :
    IntegrableOn (fun x : ℝ ↦ C * (x ^ A * Real.exp (-(1 / 2 : ℝ) * x))) (Set.Ioi M) := by
  have h0 := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := A) (b := 1 / 2)
    (by linarith) zero_lt_one one_half_pos).mono_set (Set.Ioi_subset_Ioi hM)
  have h1 : IntegrableOn (fun x : ℝ ↦ C * (x ^ A * Real.exp (-(1 / 2 : ℝ) * x ^ (1 : ℝ))))
      (Set.Ioi M) := h0.const_mul C
  exact h1.congr_fun (fun x _ ↦ by simp) measurableSet_Ioi

private lemma rayKernel_eq_hankelKernel {k : ℕ} {x : ℝ} (hx : 0 < x) :
    rayKernel k x = hankelKernel k (-(x : ℂ)) := by
  have hx0 : -(x : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hx.ne')
  rw [hankelKernel_def, ite_eq_right hx0]
  dsimp only [rayKernel]; congr 2 <;> ring_nf

private lemma hankelIntegralWith_eq_rayKernel {k : ℕ} (ε : ℝ) (s : ℂ) :
    hankelIntegralWith k ε s =
      (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
          (∫ x in Set.Ioi ε, (x : ℂ) ^ (s - 1) * rayKernel k x) +
        (2 * (Real.pi : ℂ))⁻¹ *
          ∫ θ in (-Real.pi)..Real.pi,
            (ε : ℂ) ^ s * Complex.exp (Complex.I * s * θ) *
              hankelKernel k ((ε : ℂ) * Complex.exp (Complex.I * θ)) := by
  rw [hankelIntegralWith_def]; congr 2
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by dsimp only [rayKernel]; ring

private lemma continuousOn_rayKernel {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (rayKernel k) (Set.Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun x hx ↦ ?_
  have hx_pos : 0 < x := hx
  have hk_pos : (0 : ℝ) < k := by positivity
  have hexp_ne : Complex.exp (-(k : ℂ) * x) - 1 ≠ 0 := by
    have hlt : Real.exp (-(k : ℝ) * x) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hne : ((Real.exp (-(k : ℝ) * x) - 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith)
    simpa [Complex.ofReal_exp] using hne
  have harg_mem : (1 - Complex.exp (-(x : ℂ))) / (x : ℂ) ∈ Complex.slitPlane := by
    have hpos : 0 < (1 - Real.exp (-x)) / x :=
      div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos))) hx_pos
    have hcast : (((1 - Real.exp (-x)) / x : ℝ) : ℂ) = (1 - Complex.exp (-(x : ℂ))) / x := by
      push_cast [Complex.ofReal_exp]; rfl
    rw [← hcast]; exact Complex.ofReal_mem_slitPlane.mpr hpos
  have hc1 : ContinuousAt (fun t : ℝ ↦
      Complex.exp (-(k : ℂ) * t) / (Complex.exp (-(k : ℂ) * t) - 1)) x :=
    ContinuousAt.div ((continuous_const.mul Complex.continuous_ofReal).cexp).continuousAt
      (((continuous_const.mul Complex.continuous_ofReal).cexp).sub continuous_const).continuousAt
      hexp_ne
  have hc2 : ContinuousAt (fun t : ℝ ↦ Complex.log ((1 - Complex.exp (-(t : ℂ))) / t)) x :=
    ContinuousAt.clog (ContinuousAt.div
      (continuous_const.sub (Complex.continuous_ofReal.neg.cexp)).continuousAt
      Complex.continuous_ofReal.continuousAt (Complex.ofReal_ne_zero.mpr hx_pos.ne')) harg_mem
  exact hc1.mul hc2

private lemma continuousOn_rayIntegrand {k : ℕ} (hk : 1 ≤ k) (s : ℂ) :
    ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * rayKernel k x) (Set.Ioi 0) :=
  (continuousOn_of_forall_continuousAt fun _ hx ↦
    Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (Set.mem_Ioi.mp hx).ne')).mul
    (continuousOn_rayKernel hk)

private lemma exists_norm_rayKernel_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 1 ≤ x → ‖rayKernel k x‖ ≤ C * Real.exp (-(1 / 2 : ℝ) * x) := by
  have h1m : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let A : ℝ := -Real.log (1 - Real.exp (-1))
  have hA_nonneg : 0 ≤ A :=
    (neg_pos.mpr (Real.log_neg h1m (by linarith [Real.exp_pos (-1 : ℝ)]))).le
  refine ⟨(2 + A) / (1 - Real.exp (-1)), div_pos (by linarith) h1m, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hexp_k : Real.exp (-(k : ℝ) * x) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by nlinarith)
  have hdenom : 1 - Real.exp (-1) ≤ 1 - Real.exp (-(k : ℝ) * x) := by
    linarith [Real.exp_le_exp.mpr (by nlinarith : -(k : ℝ) * x ≤ -1)]
  have hterm1 : ‖Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)‖ ≤
      Real.exp (-x) / (1 - Real.exp (-1)) := by
    have hcast : Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1) =
        ((Real.exp (-(k : ℝ) * x) / (Real.exp (-(k : ℝ) * x) - 1) : ℝ) : ℂ) := by
      push_cast [Complex.ofReal_exp]; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_neg (by linarith)]
    exact div_le_div₀ (Real.exp_pos _).le hexp_k h1m (by linarith)
  have harg_low : (1 - Real.exp (-1)) / x ≤ (1 - Real.exp (-x)) / x := by gcongr
  have harg_pos : 0 < (1 - Real.exp (-1)) / x := div_pos h1m hx_pos
  have harg_high : (1 - Real.exp (-x)) / x ≤ 1 := by
    rw [div_le_one hx_pos]; linarith [Real.exp_pos (-x)]
  have hterm2 : ‖Complex.log ((1 - Complex.exp (-(x : ℂ))) / x)‖ ≤ x + A := by
    have hcast : (1 - Complex.exp (-(x : ℂ))) / (x : ℂ) =
        (((1 - Real.exp (-x)) / x : ℝ) : ℂ) := by push_cast [Complex.ofReal_exp]; rfl
    have hpos_arg : 0 < (1 - Real.exp (-x)) / x := harg_pos.trans_le harg_low
    rw [hcast, ← Complex.ofReal_log hpos_arg.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (Real.log_nonpos hpos_arg.le harg_high)]
    have hlog_ge := Real.log_le_log harg_pos harg_low
    rw [Real.log_div h1m.ne' hx_pos.ne'] at hlog_ge
    have hlog_x : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
    dsimp only [A]; linarith
  have hexp_half : Real.exp (-x) * (x + A) ≤ (2 + A) * Real.exp (-(1 / 2 : ℝ) * x) := by
    have hx_half : x * Real.exp (-(1 / 2 : ℝ) * x) ≤ 2 := by
      rw [show -(1 / 2 : ℝ) * x = -(x / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (x / 2)]
    have h1_half : Real.exp (-(1 / 2 : ℝ) * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h_sq : Real.exp (-x) =
        Real.exp (-(1 / 2 : ℝ) * x) * Real.exp (-(1 / 2 : ℝ) * x) := by
      rw [← Real.exp_add]; ring_nf
    calc Real.exp (-x) * (x + A)
        = Real.exp (-(1 / 2 : ℝ) * x) *
            (x * Real.exp (-(1 / 2 : ℝ) * x) + A * Real.exp (-(1 / 2 : ℝ) * x)) := by
          rw [h_sq]; ring
      _ ≤ Real.exp (-(1 / 2 : ℝ) * x) * (2 + A * 1) := by gcongr
      _ = (2 + A) * Real.exp (-(1 / 2 : ℝ) * x) := by ring
  dsimp only [rayKernel]; rw [norm_mul]
  calc ‖Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)‖ *
        ‖Complex.log ((1 - Complex.exp (-(x : ℂ))) / x)‖
      ≤ (Real.exp (-x) / (1 - Real.exp (-1))) * (x + A) := by gcongr
    _ ≤ ((2 + A) * Real.exp (-(1 / 2 : ℝ) * x)) / (1 - Real.exp (-1)) := by
        rw [div_mul_eq_mul_div]; gcongr
    _ = (2 + A) / (1 - Real.exp (-1)) * Real.exp (-(1 / 2 : ℝ) * x) := by ring

private lemma rayKernel_isBigO_atTop {k : ℕ} (hk : 1 ≤ k) :
    rayKernel k =O[atTop] (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x)) := by
  obtain ⟨C, _, hC⟩ := exists_norm_rayKernel_le hk
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hC x hx

private lemma rayKernel_isBigO_nhdsGT_zero {k : ℕ} (hk : 1 ≤ k) :
    rayKernel k =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-(0 : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have ha : ContinuousAt (hankelKernel k) (-(0 : ℝ) : ℂ) := by
    simpa using (analyticOnNhd_hankelKernel hk 0 (by simpa using hk_pos)).continuousAt
  have hcont : ContinuousAt (fun x : ℝ ↦ hankelKernel k (-(x : ℂ))) 0 :=
    ha.comp (x := (0 : ℝ)) Complex.continuous_ofReal.neg.continuousAt
  have htend : Tendsto (rayKernel k) (𝓝[>] 0) (𝓝 (hankelKernel k 0)) := by
    refine ((hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_).trans (by simp)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (rayKernel_eq_hankelKernel hx).symm
  simpa using Asymptotics.isBigO_const_of_tendsto htend (one_ne_zero : (1 : ℝ) ≠ 0)

/-- The Hankel ray integrand is integrable on $(0, \infty)$ whenever $\mathrm{Re}(s) > 0$ and
$k \ge 1$. -/
theorem integrableOn_hankelRay {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) *
        (Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)) *
        Complex.log ((1 - Complex.exp (-x)) / x))
      (Set.Ioi 0) := by
  have hm := mellinConvergent_of_isBigO_rpow_exp (E := ℂ) (a := 1 / 2) (b := 0) one_half_pos
    ((continuousOn_rayKernel hk).locallyIntegrableOn measurableSet_Ioi)
    (rayKernel_isBigO_atTop hk) (rayKernel_isBigO_nhdsGT_zero hk) hs
  refine hm.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only [rayKernel, smul_eq_mul]; ring

private lemma integrableOn_hankelRay_tail {k : ℕ} (hk : 1 ≤ k) {M : ℝ} (hM : 1 ≤ M) (s : ℂ) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * rayKernel k x) (Set.Ioi M) := by
  obtain ⟨C, _, hC⟩ := exists_norm_rayKernel_le hk
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * rayKernel k x)
      (volume.restrict (Set.Ioi M)) :=
    ((continuousOn_rayIntegrand hk s).mono
      (Set.Ioi_subset_Ioi (by linarith))).aestronglyMeasurable measurableSet_Ioi
  let e : ℝ := max (s.re - 1) 0
  have hint : IntegrableOn (fun x : ℝ ↦ C * (x ^ e * Real.exp (-(1 / 2 : ℝ) * x)))
      (Set.Ioi M) :=
    integrableOn_const_mul_rpow_exp_neg_half C e M (le_max_right _ _) (by linarith)
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 ≤ x := hM.trans (Set.mem_Ioi.mp hx).le
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hpow : x ^ (s.re - 1) ≤ x ^ e :=
    Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.sub_re, Complex.one_re]
  calc x ^ (s.re - 1) * ‖rayKernel k x‖
      ≤ x ^ e * (C * Real.exp (-(1 / 2 : ℝ) * x)) := mul_le_mul hpow (hC x hx1) (norm_nonneg _)
        (Real.rpow_nonneg hx_pos.le _)
    _ = C * (x ^ e * Real.exp (-(1 / 2 : ℝ) * x)) := by ring

/-- For any $\varepsilon > 0$ and $s \in \mathbb{C}$, the Hankel ray integrand is integrable on
$(\varepsilon, \infty)$ ($k \ge 1$). -/
theorem integrableOn_hankelRay_Ioi_pos {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (s : ℂ) :
    IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) *
        (Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)) *
        Complex.log ((1 - Complex.exp (-x)) / x))
      (Set.Ioi ε) := by
  suffices h : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * rayKernel k x) (Set.Ioi ε) by
    refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi; dsimp only [rayKernel]; ring
  let M : ℝ := max ε 1
  have hsub : Set.Icc ε M ⊆ Set.Ioi 0 := fun _ hx ↦ hε.trans_le hx.1
  rw [← Set.Ioc_union_Ioi_eq_Ioi (le_max_left ε 1), integrableOn_union]
  refine ⟨((continuousOn_rayIntegrand hk s).mono hsub).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self, integrableOn_hankelRay_tail hk (le_max_right ε 1) s⟩

private lemma hasDerivAt_hankelRay_radius {k : ℕ} (hk : 1 ≤ k) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (s : ℂ) :
    HasDerivAt (fun ε : ℝ ↦ ∫ x in Set.Ioi ε, (x : ℂ) ^ (s - 1) * rayKernel k x)
      (-((ε₀ : ℂ) ^ (s - 1) * rayKernel k ε₀)) ε₀ := by
  let g : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (s - 1) * rayKernel k x
  let a : ℝ := ε₀ / 2
  have haε : a < ε₀ := half_lt_self hε₀
  have hg_int : IntegrableOn g (Set.Ioi a) :=
    (integrableOn_hankelRay_Ioi_pos hk (half_pos hε₀) s).congr_fun
      (fun x _ ↦ by dsimp only [g, rayKernel]; ring) measurableSet_Ioi
  have hd_int : HasDerivAt (fun ε : ℝ ↦ ∫ x in a..ε, g x) (g ε₀) ε₀ :=
    intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le haε.le).mpr
        (hg_int.mono_set Set.Ioc_subset_Ioi_self))
      ⟨Set.Ioi a, isOpen_Ioi.mem_nhds haε, hg_int.aestronglyMeasurable⟩
      ((continuousOn_rayIntegrand hk s).continuousAt (isOpen_Ioi.mem_nhds hε₀))
  refine (hd_int.const_sub (∫ x in Set.Ioi a, g x)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds haε] with ε hε
  have hsplit : (∫ x in a..ε, g x) + (∫ x in Set.Ioi ε, g x) = ∫ x in Set.Ioi a, g x := by
    rw [intervalIntegral.integral_of_le hε.le, ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hg_int.mono_set Set.Ioc_subset_Ioi_self)
      (hg_int.mono_set (Set.Ioi_subset_Ioi hε.le)), Set.Ioc_union_Ioi_eq_Ioi hε.le]
  exact eq_sub_iff_add_eq'.mpr hsplit

private lemma hasDerivAt_hankelCircle_radius {k : ℕ} (hk : 1 ≤ k) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₀' : ε₀ < (k : ℝ)⁻¹) (s : ℂ) :
    HasDerivAt
      (fun ε : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          (ε : ℂ) ^ s * Complex.exp (Complex.I * s * θ) *
            hankelKernel k ((ε : ℂ) * Complex.exp (Complex.I * θ)))
      ((Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
        ((ε₀ : ℂ) ^ (s - 1) * rayKernel k ε₀)) ε₀ := by
  let Φ : ℝ → ℝ → ℂ := fun ε θ ↦
    (ε : ℂ) ^ s * Complex.exp (Complex.I * s * θ) *
      hankelKernel k ((ε : ℂ) * Complex.exp (Complex.I * θ))
  let Φ' : ℝ → ℝ → ℂ := fun ε θ ↦
    s * (ε : ℂ) ^ (s - 1) * Complex.exp (Complex.I * s * θ) *
        hankelKernel k ((ε : ℂ) * Complex.exp (Complex.I * θ)) +
      (ε : ℂ) ^ s * Complex.exp (Complex.I * s * θ) *
        (deriv (hankelKernel k) ((ε : ℂ) * Complex.exp (Complex.I * θ)) *
          Complex.exp (Complex.I * θ))
  let a : ℝ := ε₀ / 2
  let b : ℝ := (ε₀ + (k : ℝ)⁻¹) / 2
  have ha0 : 0 < a := half_pos hε₀
  have haε : a < ε₀ := half_lt_self hε₀
  have hεb : ε₀ < b := by dsimp [b]; linarith
  have hbk : b < (k : ℝ)⁻¹ := by dsimp [b]; linarith
  let I : Set ℝ := Set.Icc a b
  have hw_mem : ∀ ε ∈ I, ∀ θ : ℝ,
      (ε : ℂ) * Complex.exp (Complex.I * θ) ∈ Metric.ball (0 : ℂ) (k : ℝ)⁻¹ := fun ε hε θ ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_ofReal_mul_exp_I (ha0.trans_le hε.1).le]
    exact hε.2.trans_lt hbk
  have hk_cont : ContinuousOn (hankelKernel k) (Metric.ball 0 (k : ℝ)⁻¹) :=
    (analyticOnNhd_hankelKernel hk).continuousOn
  have hdk_cont : ContinuousOn (deriv (hankelKernel k)) (Metric.ball 0 (k : ℝ)⁻¹) :=
    (analyticOnNhd_hankelKernel hk).deriv.continuousOn
  have hΦ_cont : ∀ ε ∈ I, Continuous (Φ ε) := fun ε hε ↦
    (continuous_const.mul (by fun_prop)).mul (hk_cont.comp_continuous (by fun_prop) (hw_mem ε hε))
  have hΦ'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ‖Φ' p.1 p.2‖)
      (I ×ˢ Set.uIcc (-Real.pi) Real.pi) := by
    let P := I ×ˢ Set.uIcc (-Real.pi) Real.pi
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp (Complex.I * p.2)) := by
      fun_prop
    have h_slit : ∀ p ∈ P, (p.1 : ℂ) ∈ Complex.slitPlane :=
      fun p hp ↦ Complex.ofReal_mem_slitPlane.mpr (ha0.trans_le hp.1.1)
    have hcp : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) P :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn
    have hk_comp := hk_cont.comp hmap.continuousOn (s := P)
      (fun p hp ↦ hw_mem p.1 (Set.mem_prod.mp hp).1 p.2)
    have hdk_comp := hdk_cont.comp hmap.continuousOn (s := P)
      (fun p hp ↦ hw_mem p.1 (Set.mem_prod.mp hp).1 p.2)
    exact ContinuousOn.norm
      (((continuousOn_const.mul (hcp.cpow_const h_slit)).mul (by fun_prop) |>.mul hk_comp).add
        (((hcp.cpow_const h_slit).mul (by fun_prop)).mul (hdk_comp.mul (by fun_prop))))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_uIcc).bddAbove_image hΦ'_cont
  have hΦ_meas : ∀ᶠ ε in 𝓝 ε₀, AEStronglyMeasurable (Φ ε)
      (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
    filter_upwards [Icc_mem_nhds haε hεb] with ε hε; exact (hΦ_cont ε hε).aestronglyMeasurable
  have hΦ'_cont_ε₀ : Continuous (Φ' ε₀) :=
    ((continuous_const.mul (by fun_prop)).mul
      (hk_cont.comp_continuous (by fun_prop) (hw_mem ε₀ ⟨haε.le, hεb.le⟩))).add
      ((continuous_const.mul (by fun_prop)).mul
        ((hdk_cont.comp_continuous (by fun_prop) (hw_mem ε₀ ⟨haε.le, hεb.le⟩)).mul
          (by fun_prop)))
  let Ψ : ℝ → ℂ := fun θ ↦ (-Complex.I / (ε₀ : ℂ)) * Φ ε₀ θ
  have hε₀_ne : (ε₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε₀.ne'
  have hpow_sub : (ε₀ : ℂ) ^ s / (ε₀ : ℂ) = (ε₀ : ℂ) ^ (s - 1) := by
    rw [Complex.cpow_sub _ _ hε₀_ne, Complex.cpow_one]
  have hdΨ : ∀ θ : ℝ, HasDerivAt Ψ (Φ' ε₀ θ) θ := fun θ ↦ by
    have hd_e1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * s * t))
        (Complex.exp (Complex.I * s * θ) * (Complex.I * s)) θ := by
      simpa [mul_one] using
        (((hasDerivAt_id' (θ : ℂ)).const_mul (Complex.I * s)).cexp).comp_ofReal
    have hd_hk : HasDerivAt (hankelKernel k)
        (deriv (hankelKernel k) ((ε₀ : ℂ) * Complex.exp (Complex.I * θ)))
        ((ε₀ : ℂ) * Complex.exp (Complex.I * θ)) :=
      ((analyticOnNhd_hankelKernel hk _
        (hw_mem ε₀ ⟨haε.le, hεb.le⟩ θ)).differentiableAt).hasDerivAt
    have hd_e2 : HasDerivAt (fun t : ℝ ↦ (ε₀ : ℂ) * Complex.exp (Complex.I * t))
        ((ε₀ : ℂ) * (Complex.exp (Complex.I * θ) * Complex.I)) θ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * t))
          (Complex.exp (Complex.I * θ) * Complex.I) θ := by
        simpa [mul_one] using (((hasDerivAt_id' (θ : ℂ)).const_mul Complex.I).cexp).comp_ofReal
      exact h1.const_mul (ε₀ : ℂ)
    refine (((hd_e1.const_mul ((ε₀ : ℂ) ^ s)).mul (hd_hk.comp θ hd_e2)).const_mul
      (-Complex.I / (ε₀ : ℂ))).congr_deriv ?_
    have hI1 : (-Complex.I / (ε₀ : ℂ)) * ((ε₀ : ℂ) * Complex.I) = 1 := by
      field_simp [hε₀_ne]; rw [Complex.I_sq]; ring
    have hI2 : (-Complex.I / (ε₀ : ℂ)) * (Complex.I * s) * (ε₀ : ℂ) ^ s =
        s * (ε₀ : ℂ) ^ (s - 1) := by
      rw [← hpow_sub]; field_simp [hε₀_ne]; rw [Complex.I_sq]; ring
    dsimp only [Φ', Function.comp_apply]; rw [mul_add]; congr 1
    · linear_combination (Complex.exp (Complex.I * s * θ) *
        hankelKernel k ((ε₀ : ℂ) * Complex.exp (Complex.I * θ))) * hI2
    · linear_combination ((ε₀ : ℂ) ^ s * Complex.exp (Complex.I * s * θ) *
        deriv (hankelKernel k) ((ε₀ : ℂ) * Complex.exp (Complex.I * θ)) *
        Complex.exp (Complex.I * θ)) * hI1
  have hFTC : (∫ θ in (-Real.pi)..Real.pi, Φ' ε₀ θ) = Ψ Real.pi - Ψ (-Real.pi) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hdΨ θ)
      (hΦ'_cont_ε₀.intervalIntegrable (-Real.pi) Real.pi)
  have hΨ_diff : (2 * (Real.pi : ℂ))⁻¹ * (Ψ Real.pi - Ψ (-Real.pi)) =
      (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
        ((ε₀ : ℂ) ^ (s - 1) * rayKernel k ε₀) := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp_pi : Complex.exp (Complex.I * Real.pi) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    have hexp_neg_pi : Complex.exp (Complex.I * (-Real.pi : ℝ)) = -1 := by
      rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, hexp_pi, inv_neg, inv_one]
    dsimp only [Ψ, Φ]
    rw [hexp_pi, hexp_neg_pi, mul_neg_one, ← rayKernel_eq_hankelKernel hε₀, Complex.sin,
      show -(Real.pi * s) * Complex.I = Complex.I * s * (-Real.pi : ℝ) by
        rw [Complex.ofReal_neg]; ring,
      show (Real.pi : ℂ) * s * Complex.I = Complex.I * s * Real.pi by ring, ← hpow_sub]
    field_simp [hpi_ne, hε₀_ne]; ring
  rw [← hΨ_diff, ← hFTC]
  refine HasDerivAt.const_mul (2 * (Real.pi : ℂ))⁻¹
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ B)
      (Icc_mem_nhds haε hεb) hΦ_meas
      ((hΦ_cont ε₀ ⟨haε.le, hεb.le⟩).intervalIntegrable (-Real.pi) Real.pi)
      hΦ'_cont_ε₀.aestronglyMeasurable
      (Eventually.of_forall fun θ hθ ε hε ↦ hB ⟨(ε, θ), ⟨hε, Set.uIoc_subset_uIcc hθ⟩, rfl⟩)
      intervalIntegrable_const ?_).2
  refine Eventually.of_forall fun θ _ ε hε ↦ ?_
  have hd1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ s) (s * (ε : ℂ) ^ (s - 1)) ε := by
    have ht := (hasDerivAt_id' (ε : ℂ)).cpow_const (c := s)
      (Complex.ofReal_mem_slitPlane.mpr (ha0.trans_le hε.1))
    rw [mul_one] at ht; exact ht.comp_ofReal
  have hd2 : HasDerivAt (fun u : ℝ ↦ hankelKernel k ((u : ℂ) * Complex.exp (Complex.I * θ)))
      (deriv (hankelKernel k) ((ε : ℂ) * Complex.exp (Complex.I * θ)) *
        Complex.exp (Complex.I * θ)) ε :=
    (((analyticOnNhd_hankelKernel hk _
      (hw_mem ε hε θ)).differentiableAt).hasDerivAt).comp ε (by
      simpa [one_mul] using
        ((hasDerivAt_id' (ε : ℂ)).mul_const (Complex.exp (Complex.I * θ))).comp_ofReal)
  exact ((hd1.mul_const _).mul hd2).congr_deriv (by dsimp only [Φ'])

/-- Contour-radius invariance: `hankelIntegralWith k ε s` is independent of
$\varepsilon \in (0, 1 / k)$ for all $k \ge 1$ and $s \in \mathbb{C}$. -/
theorem hankelIntegralWith_eq_of_mem_Ioo {k : ℕ} (hk : 1 ≤ k) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₁' : ε₁ < (k : ℝ)⁻¹) (hε₂ : 0 < ε₂) (hε₂' : ε₂ < (k : ℝ)⁻¹)
    (s : ℂ) :
    hankelIntegralWith k ε₁ s = hankelIntegralWith k ε₂ s := by
  have hd : ∀ ε ∈ Set.Ioo (0 : ℝ) (k : ℝ)⁻¹,
      HasDerivAt (fun u : ℝ ↦ hankelIntegralWith k u s) 0 ε := fun ε hε ↦ by
    have hd_sum :=
      ((hasDerivAt_hankelRay_radius hk hε.1 s).const_mul
        (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ))).add
      (hasDerivAt_hankelCircle_radius hk hε.1 hε.2 s)
    rw [mul_neg, neg_add_cancel] at hd_sum
    exact hd_sum.congr_of_eventuallyEq (Eventually.of_forall fun u ↦
      hankelIntegralWith_eq_rayKernel u s)
  refine (convex_Ioo (0 : ℝ) (k : ℝ)⁻¹).is_const_of_fderivWithin_eq_zero
    (fun ε hε ↦ (hd ε hε).differentiableAt.differentiableWithinAt) (fun ε hε ↦ ?_)
    ⟨hε₁, hε₁'⟩ ⟨hε₂, hε₂'⟩
  rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hε) (hd ε hε).differentiableAt,
    (hd ε hε).hasFDerivAt.fderiv]
  ext; simp

private lemma abs_re_sub_le_one_of_mem_ball {s s₀ : ℂ} (hs : s ∈ Metric.ball s₀ 1) :
    |s.re - s₀.re| ≤ 1 := by
  have h : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa [Complex.sub_re] using abs_re_le_norm (s - s₀)
  exact h.trans (dist_eq_norm s s₀ ▸ (Metric.mem_ball.mp hs).le)

private lemma rpow_le_rpow_pm_one {a r r₀ : ℝ} (ha : 0 < a) (hr : |r - r₀| ≤ 1) :
    a ^ r ≤ a ^ (r₀ - 1) + a ^ (r₀ + 1) := by
  rcases le_or_gt a 1 with ha1 | ha1
  · exact le_add_of_le_of_nonneg
      (Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith [abs_le.mp hr]))
      (Real.rpow_nonneg ha.le _)
  · exact le_add_of_nonneg_of_le (Real.rpow_nonneg ha.le _)
      (Real.rpow_le_rpow_of_exponent_le ha1.le (by linarith [abs_le.mp hr]))

private lemma differentiable_hankelRay_of_pos {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    Differentiable ℂ (fun s : ℂ ↦ ∫ x in Set.Ioi ε, (x : ℂ) ^ (s - 1) * rayKernel k x) := by
  intro s₀
  let F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (s - 1) * rayKernel k x
  let F' : ℂ → ℝ → ℂ := fun s x ↦ (Real.log x : ℂ) * F s x
  let bound : ℝ → ℝ := fun x ↦ (x ^ (s₀.re - 2) + x ^ s₀.re) * |Real.log x| * ‖rayKernel k x‖
  have hbound_cont : ContinuousOn bound (Set.Ioi 0) :=
    ((ContinuousOn.add
      (continuousOn_of_forall_continuousAt fun _ hx ↦
        Real.continuousAt_rpow_const _ _ (Or.inl (Set.mem_Ioi.mp hx).ne'))
      (continuousOn_of_forall_continuousAt fun _ hx ↦
        Real.continuousAt_rpow_const _ _ (Or.inl (Set.mem_Ioi.mp hx).ne'))).mul
      (continuous_abs.comp_continuousOn
        (Real.continuousOn_log.mono fun _ hx ↦ (Set.mem_Ioi.mp hx).ne'))).mul
      (continuousOn_rayKernel hk).norm
  have hb_int : IntegrableOn bound (Set.Ioi ε) := by
    let M : ℝ := max ε 1
    have h1M : 1 ≤ M := le_max_right _ _
    have hsub : Set.Icc ε M ⊆ Set.Ioi 0 := fun _ hx ↦ hε.trans_le hx.1
    rw [← Set.Ioc_union_Ioi_eq_Ioi (le_max_left ε 1), integrableOn_union]
    refine ⟨((hbound_cont.mono hsub).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self), ?_⟩
    obtain ⟨C, _, hC⟩ := exists_norm_rayKernel_le hk
    let A : ℝ := max s₀.re 0 + 1
    have hmeas : AEStronglyMeasurable bound (volume.restrict (Set.Ioi M)) :=
      (hbound_cont.mono (Set.Ioi_subset_Ioi (by linarith))).aestronglyMeasurable measurableSet_Ioi
    refine (integrableOn_const_mul_rpow_exp_neg_half (2 * C) A M
      (by dsimp [A]; linarith [le_max_right s₀.re 0]) (by linarith)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 ≤ x := h1M.trans (Set.mem_Ioi.mp hx).le
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    have hpow1 : x ^ (s₀.re - 2) ≤ x ^ max s₀.re 0 :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [le_max_left s₀.re 0])
    have hpow2 : x ^ s₀.re ≤ x ^ max s₀.re 0 :=
      Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
    have hlog : |Real.log x| ≤ x := by
      rw [abs_of_nonneg (Real.log_nonneg hx1)]; linarith [Real.log_le_sub_one_of_pos hx_pos]
    have hprod : x ^ max s₀.re 0 * x = x ^ A := by
      dsimp only [A]; rw [Real.rpow_add hx_pos, Real.rpow_one]
    rw [Real.norm_of_nonneg (by dsimp only [bound]; positivity)]
    dsimp only [bound]
    calc (x ^ (s₀.re - 2) + x ^ s₀.re) * |Real.log x| * ‖rayKernel k x‖
        ≤ (2 * x ^ max s₀.re 0) * x * (C * Real.exp (-(1 / 2 : ℝ) * x)) := by
          gcongr
          · linarith
          · exact hC x hx1
      _ = (2 * C) * (x ^ A * Real.exp (-(1 / 2 : ℝ) * x)) := by rw [← hprod]; ring
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi ε)) := fun s ↦
    ((continuousOn_rayIntegrand hk s).mono (Set.Ioi_subset_Ioi hε.le)).aestronglyMeasurable
      measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi ε)) :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun _ hx ↦ (hε.trans (Set.mem_Ioi.mp hx)).ne')).mul
      ((continuousOn_rayIntegrand hk s₀).mono
        (Set.Ioi_subset_Ioi hε.le))).aestronglyMeasurable measurableSet_Ioi
  have hF_int : IntegrableOn (F s₀) (Set.Ioi ε) :=
    (integrableOn_hankelRay_Ioi_pos hk hε s₀).congr_fun
      (fun x _ ↦ by dsimp only [F, rayKernel]; ring) measurableSet_Ioi
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall hF_meas) hF_int hF'_meas ?_ hb_int ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
    have hx_pos : 0 < x := hε.trans (Set.mem_Ioi.mp hx)
    have hrpow : x ^ (s.re - 1) ≤ x ^ (s₀.re - 2) + x ^ s₀.re := by
      have h := rpow_le_rpow_pm_one hx_pos
        (show |(s.re - 1) - (s₀.re - 1)| ≤ 1 by simpa using abs_re_sub_le_one_of_mem_ball hs)
      rwa [show s₀.re - 1 - 1 = s₀.re - 2 by ring, sub_add_cancel] at h
    dsimp only [F', F, bound]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.sub_re, Complex.one_re,
      show |Real.log x| * (x ^ (s.re - 1) * ‖rayKernel k x‖) =
        x ^ (s.re - 1) * |Real.log x| * ‖rayKernel k x‖ by ring]
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
    have hx_pos : 0 < x := hε.trans (Set.mem_Ioi.mp hx)
    have hd1 := (Complex.hasStrictDerivAt_const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))).hasDerivAt.comp s
      ((hasDerivAt_id' s).sub_const 1)
    rw [← Complex.ofReal_log hx_pos.le] at hd1
    exact (hd1.mul_const (rayKernel k x)).congr_deriv (by dsimp only [F', F]; ring)

private lemma differentiable_hankelCircle_of_lt {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < (k : ℝ)⁻¹) :
    Differentiable ℂ (fun s : ℂ ↦ ∫ θ in (-Real.pi)..Real.pi,
      (ε : ℂ) ^ s * Complex.exp (Complex.I * s * θ) *
        hankelKernel k ((ε : ℂ) * Complex.exp (Complex.I * θ))) := by
  intro s₀
  let F : ℂ → ℝ → ℂ := fun s θ ↦
    (ε : ℂ) ^ s * Complex.exp (Complex.I * s * θ) *
      hankelKernel k ((ε : ℂ) * Complex.exp (Complex.I * θ))
  let F' : ℂ → ℝ → ℂ := fun s θ ↦ ((Real.log ε : ℂ) + Complex.I * θ) * F s θ
  have hk_cont : Continuous (fun θ : ℝ ↦
      hankelKernel k ((ε : ℂ) * Complex.exp (Complex.I * θ))) :=
    (analyticOnNhd_hankelKernel hk).continuousOn.comp_continuous (by fun_prop) fun θ ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_ofReal_mul_exp_I hε.le]; exact hε'
  obtain ⟨M, hM⟩ := isCompact_uIcc.bddAbove_image hk_cont.norm.continuousOn
  let M₀ : ℝ := max M 0
  let B : ℝ := (|Real.log ε| + Real.pi) * (ε ^ (s₀.re - 1) + ε ^ (s₀.re + 1)) *
    Real.exp ((‖s₀‖ + 1) * Real.pi) * M₀
  have hF_cont : ∀ s : ℂ, Continuous (F s) :=
    fun s ↦ (continuous_const.mul (by fun_prop)).mul hk_cont
  have hF'_cont : Continuous (F' s₀) :=
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).mul (hF_cont s₀)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ B)
    (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun s ↦ (hF_cont s).aestronglyMeasurable)
    ((hF_cont s₀).intervalIntegrable (-Real.pi) Real.pi) hF'_cont.aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2.differentiableAt
  · refine Eventually.of_forall fun θ hθ s hs ↦ ?_
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hθ
    have hθ_abs : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
    have hs_norm : ‖s‖ ≤ ‖s₀‖ + 1 := by
      have h2 := Metric.mem_ball.mp hs; rw [dist_eq_norm] at h2
      linarith [norm_sub_norm_le s s₀]
    have hε_pow : ε ^ s.re ≤ ε ^ (s₀.re - 1) + ε ^ (s₀.re + 1) :=
      rpow_le_rpow_pm_one hε (abs_re_sub_le_one_of_mem_ball hs)
    have hexp_le : ‖Complex.exp (Complex.I * s * θ)‖ ≤ Real.exp ((‖s₀‖ + 1) * Real.pi) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hs_norm hθ_abs (abs_nonneg _) (by positivity)
    have hlin_le : ‖(Real.log ε : ℂ) + Complex.I * θ‖ ≤ |Real.log ε| + Real.pi := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      gcongr
    have hk_le : ‖hankelKernel k ((ε : ℂ) * Complex.exp (Complex.I * θ))‖ ≤ M₀ :=
      (hM ⟨θ, Set.uIoc_subset_uIcc (Set.uIoc_of_le
        (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi) ▸ hθ), rfl⟩).trans (le_max_left _ _)
    dsimp only [F', F, B]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hε, ← mul_assoc,
      ← mul_assoc]
    gcongr
  · refine Eventually.of_forall fun θ _ s _ ↦ ?_
    have hd1 : HasDerivAt (fun w : ℂ ↦ (ε : ℂ) ^ w) ((ε : ℂ) ^ s * (Real.log ε : ℂ)) s := by
      simpa [← Complex.ofReal_log hε.le] using
        (Complex.hasStrictDerivAt_const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hε.ne'))).hasDerivAt
    have hd2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (Complex.I * w * θ))
        (Complex.exp (Complex.I * s * θ) * (Complex.I * θ)) s := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (((hasDerivAt_id' s).const_mul Complex.I).mul_const (θ : ℂ)).cexp
    exact ((hd1.mul hd2).mul_const _).congr_deriv (by dsimp only [F', F]; ring)

/-- For $k \ge 1$, `hankelIntegral k` is entire (`Differentiable ℂ`). -/
theorem differentiable_hankelIntegral {k : ℕ} (hk : 1 ≤ k) :
    Differentiable ℂ (hankelIntegral k) := by
  let ε : ℝ := (2 * (k : ℝ))⁻¹
  have hε0 : 0 < ε := by positivity
  have heq : hankelIntegral k = fun s : ℂ ↦
      (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
          (∫ x in Set.Ioi ε, (x : ℂ) ^ (s - 1) * rayKernel k x) +
        (2 * (Real.pi : ℂ))⁻¹ *
          ∫ θ in (-Real.pi)..Real.pi,
            (ε : ℂ) ^ s * Complex.exp (Complex.I * s * θ) *
              hankelKernel k ((ε : ℂ) * Complex.exp (Complex.I * θ)) := by
    ext s; rw [hankelIntegral_def, hankelIntegralWith_eq_rayKernel]
  rw [heq]
  exact (((Complex.differentiable_sin.comp (differentiable_id.const_mul _)).div_const _).mul
    (differentiable_hankelRay_of_pos hk hε0)).add
    ((differentiable_hankelCircle_of_lt hk hε0 (half_inv_lt_inv hk)).const_mul _)

/-- For $k \ge 1$, `hankelIntegral k` is complex analytic on `Set.univ`. -/
theorem analyticOnNhd_hankelIntegral {k : ℕ} (hk : 1 ≤ k) :
    AnalyticOnNhd ℂ (hankelIntegral k) Set.univ :=
  analyticOnNhd_univ_iff_differentiable.mpr (differentiable_hankelIntegral hk)

/-! ### Special Values and Regularized Mellin Splice `hankelMellinTerm` -/

/-- For $\mathrm{Re}(s) > 0$ and $k \ge 1$, `hankelIntegral k s` collapses to the ray Mellin
integral $\frac{\sin(\pi s)}{\pi} \int_0^\infty x^{s-1} \frac{e^{-kx}}{e^{-kx}-1}
\log\left(\frac{1-e^{-x}}{x}\right)\,dx$. -/
theorem hankelIntegral_eq_ray_of_re_pos {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 0 < s.re) :
    hankelIntegral k s =
      (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
        ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (s - 1) *
            (Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)) *
            Complex.log ((1 - Complex.exp (-x)) / x) := by
  let ε₀ : ℝ := (2 * (k : ℝ))⁻¹
  have hε₀_pos : 0 < ε₀ := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hε₀_lt : ε₀ < (k : ℝ)⁻¹ := half_inv_lt_inv hk
  let g : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (s - 1) * rayKernel k x
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    (integrableOn_hankelRay hk hs).congr_fun
      (fun x _ ↦ by dsimp only [g, rayKernel]; ring) measurableSet_Ioi
  have hray_lim : Tendsto (fun ε : ℝ ↦ ∫ x in Set.Ioi ε, g x) (𝓝[>] 0)
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), g x)) := by
    have h_ind : (fun ε : ℝ ↦ ∫ x in Set.Ioi ε, g x) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), (Set.Ioi ε).indicator g x := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hε.le)]
    refine Tendsto.congr' h_ind.symm
      (tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖)
        (Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioi)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun x ↦
          norm_indicator_le_norm_self g x)
        hg_int.norm ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx)] with ε hε
    exact (Set.indicator_of_mem (show x ∈ Set.Ioi ε from hε) g).symm
  have hcirc_lim : Tendsto (fun ε : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        (ε : ℂ) ^ s * Complex.exp (Complex.I * s * θ) *
          hankelKernel k ((ε : ℂ) * Complex.exp (Complex.I * θ)))
      (𝓝[>] 0) (𝓝 0) := by
    have hcomp_cont : ContinuousOn (hankelKernel k) (Metric.closedBall 0 ε₀) :=
      (analyticOnNhd_hankelKernel hk).continuousOn.mono (Metric.closedBall_subset_ball hε₀_lt)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) ε₀).bddAbove_image hcomp_cont.norm
    let C₀ : ℝ := max C 0
    have hrpow_lim : Tendsto (fun ε : ℝ ↦ ε ^ s.re) (𝓝[>] 0) (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hs)).congr'
        (by filter_upwards [self_mem_nhdsWithin] with ε hε
            dsimp only [Function.comp_apply]; rw [Real.rpow_def_of_pos hε, mul_comm])
    refine squeeze_zero_norm' ?_
      (by simpa using Tendsto.mul_const (Real.exp (‖s‖ * Real.pi) * C₀) hrpow_lim)
    filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
    have hint_le : ‖∫ θ in (-Real.pi)..Real.pi,
        (ε : ℂ) ^ s * Complex.exp (Complex.I * s * θ) *
          hankelKernel k ((ε : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        (ε ^ s.re * Real.exp (‖s‖ * Real.pi) * C₀) * (2 * Real.pi) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ε ^ s.re * Real.exp (‖s‖ * Real.pi) * C₀) fun θ hθ ↦ ?_).trans_eq ?_
      · rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hθ
        have hθ_abs : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
        have hexp_le : ‖Complex.exp (Complex.I * s * θ)‖ ≤ Real.exp (‖s‖ * Real.pi) := by
          rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hθ_abs (norm_nonneg s)
        have hk_mem : (ε : ℂ) * Complex.exp (Complex.I * θ) ∈
            Metric.closedBall (0 : ℂ) ε₀ := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_ofReal_mul_exp_I hε.1.le]
          exact hε.2.le
        have hk_le : ‖hankelKernel k ((ε : ℂ) * Complex.exp (Complex.I * θ))‖ ≤ C₀ :=
          (hC ⟨_, hk_mem, rfl⟩).trans (le_max_left _ _)
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hε.1]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hε.1.le _))
          hk_le (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hε.1.le _) (Real.exp_pos _).le)
      · rw [abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi)]; ring
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    calc (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi, _‖
        ≤ (2 * Real.pi)⁻¹ * ((ε ^ s.re * Real.exp (‖s‖ * Real.pi) * C₀) * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ε ^ s.re * (Real.exp (‖s‖ * Real.pi) * C₀) := by field_simp [Real.pi_ne_zero]
  have hcomb := (hray_lim.const_mul (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ))).add
    hcirc_lim
  rw [add_zero] at hcomb
  have hlim_eq : Tendsto (fun ε : ℝ ↦ hankelIntegralWith k ε s) (𝓝[>] 0)
      (𝓝 (hankelIntegral k s)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hk_pos)] with ε hε
    rw [hankelIntegral_def]
    exact hankelIntegralWith_eq_of_mem_Ioo hk hε₀_pos hε₀_lt hε.1 hε.2 s
  have hcomb' : Tendsto (fun ε : ℝ ↦ hankelIntegralWith k ε s) (𝓝[>] 0)
      (𝓝 ((Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
        ∫ x in Set.Ioi (0 : ℝ), g x)) :=
    hcomb.congr' (Eventually.of_forall fun ε ↦ (hankelIntegralWith_eq_rayKernel ε s).symm)
  rw [tendsto_nhds_unique hlim_eq hcomb']
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by dsimp only [g, rayKernel]; ring

/-- Vanishing at positive integers: `hankelIntegral k (n + 1) = 0` for $k \ge 1$,
$n \in \mathbb{N}$. -/
theorem hankelIntegral_nat_succ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    hankelIntegral k ((n + 1 : ℕ) : ℂ) = 0 := by
  have hs : 0 < (((n + 1 : ℕ) : ℂ)).re := by simp only [Complex.natCast_re]; positivity
  rw [hankelIntegral_eq_ray_of_re_pos hk hs, mul_comm (Real.pi : ℂ), Complex.sin_nat_mul_pi,
    zero_div, zero_mul]

private lemma integral_exp_I_mul_int {n : ℤ} :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (n : ℂ) * θ)) =
      if n = 0 then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with hn
  · subst hn
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul]
    push_cast; ring
  · have hn_ne : Complex.I * (n : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    let F : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (n : ℂ) * θ) / (Complex.I * (n : ℂ))
    have hdF : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (n : ℂ) * θ)) θ := fun θ _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * t))
          (Complex.exp (Complex.I * (n : ℂ) * θ) * (Complex.I * (n : ℂ))) θ := by
        simpa [mul_one] using
          (((hasDerivAt_id' (θ : ℂ)).const_mul (Complex.I * n)).cexp).comp_ofReal
      exact (hd1.div_const (Complex.I * (n : ℂ))).congr_deriv (mul_div_cancel_right₀ _ hn_ne)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF
      ((by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (Complex.I * (n : ℂ) * θ)).intervalIntegrable (-Real.pi) Real.pi)]
    have hper : Complex.exp (Complex.I * (n : ℂ) * Real.pi) =
        Complex.exp (Complex.I * (n : ℂ) * (-Real.pi : ℝ)) := by
      rw [Complex.ofReal_neg, show Complex.I * (n : ℂ) * Real.pi =
          Complex.I * (n : ℂ) * -(Real.pi : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    dsimp only [F]; rw [hper, sub_self]

/-- Negative-integer evaluation: `hankelIntegral k (-m) = bernoulliLogCoeff (m + 1) k` for
$k \ge 1$ and $m \in \mathbb{N}$. -/
theorem hankelIntegral_neg_nat {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    hankelIntegral k (-(m : ℂ)) = bernoulliLogCoeff (m + 1) k := by
  let ε : ℝ := (2 * (k : ℝ))⁻¹
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < (k : ℝ)⁻¹ := half_inv_lt_inv hk
  have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
  rw [hankelIntegral_def, hankelIntegralWith_def]
  have hsin : Complex.sin ((Real.pi : ℂ) * -(m : ℂ)) = 0 := by
    rw [mul_neg, Complex.sin_neg, mul_comm (Real.pi : ℂ), Complex.sin_nat_mul_pi, neg_zero]
  rw [hsin, zero_div, zero_mul, zero_add]
  let F : ℕ → ℝ → ℂ := fun j θ ↦
    (ε : ℂ) ^ (-(m : ℂ)) * Complex.exp (Complex.I * (-(m : ℂ)) * θ) *
      (bernoulliLogCoeff (j + 1) k * ((ε : ℂ) * Complex.exp (Complex.I * θ)) ^ j)
  let bound : ℕ → ℝ := fun j ↦ ε ^ (-(m : ℤ)) * ‖bernoulliLogCoeff (j + 1) k * (ε : ℂ) ^ j‖
  have hnorm_mem : ‖(ε : ℂ)‖ < (k : ℝ)⁻¹ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hε_pos.le] using hε_lt
  have hsum_norm : Summable bound :=
    (hasSum_and_summable_norm_hankelKernel_aux hk
      (hnorm_mem.trans_le (inv_le_min_one_two_pi_div hk))).2.mul_left _
  have hF_sum : ∀ θ : ℝ, HasSum (fun j : ℕ ↦ F j θ)
      ((ε : ℂ) ^ (-(m : ℂ)) * Complex.exp (Complex.I * (-(m : ℂ)) * θ) *
        hankelKernel k ((ε : ℂ) * Complex.exp (Complex.I * θ))) := fun θ ↦ by
    have hz : ‖(ε : ℂ) * Complex.exp (Complex.I * θ)‖ < (k : ℝ)⁻¹ := by
      rwa [norm_ofReal_mul_exp_I hε_pos.le]
    exact (hasSum_hankelKernel_bernoulliLogCoeff hk hz).mul_left _
  have hint_sum : HasSum (fun j : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi, F j θ)
      (∫ θ in (-Real.pi)..Real.pi,
        (ε : ℂ) ^ (-(m : ℂ)) * Complex.exp (Complex.I * (-(m : ℂ)) * θ) *
          hankelKernel k ((ε : ℂ) * Complex.exp (Complex.I * θ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun j _ ↦ bound j)
      (fun j ↦ (by fun_prop : Continuous (F j)).aestronglyMeasurable) ?_
      (Eventually.of_forall fun _ _ ↦ hsum_norm) intervalIntegrable_const
      (Eventually.of_forall fun θ _ ↦ hF_sum θ)
    intro j; refine Eventually.of_forall fun θ _ ↦ ?_
    have hne1 : ‖Complex.exp (Complex.I * (-(m : ℂ)) * θ)‖ = 1 := by rw [Complex.norm_exp]; simp
    have hne2 : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    dsimp only [F, bound]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hε_pos, Complex.neg_re,
      Complex.natCast_re, ← Real.rpow_intCast ε (-(m : ℤ)), Int.cast_neg, Int.cast_natCast,
      hne1, mul_one, norm_mul, norm_pow, norm_mul, hne2, mul_one, ← norm_pow (ε : ℂ) j,
      ← norm_mul]
  have hint_eval : ∀ j : ℕ, (∫ θ in (-Real.pi)..Real.pi, F j θ) =
      if j = m then (2 * (Real.pi : ℂ)) * bernoulliLogCoeff (m + 1) k else 0 := fun j ↦ by
    have hpow_eps : (ε : ℂ) ^ (-(m : ℂ)) * (ε : ℂ) ^ j = (ε : ℂ) ^ ((j : ℤ) - (m : ℤ)) := by
      rw [show (ε : ℂ) ^ (-(m : ℂ)) = (ε : ℂ) ^ (-(m : ℤ)) by rw [← Complex.cpow_intCast]; simp,
        show (ε : ℂ) ^ j = (ε : ℂ) ^ (j : ℤ) from (zpow_natCast _ _).symm, sub_eq_add_neg,
        zpow_add₀ hε_ne, mul_comm]
    have hexp_th : ∀ θ : ℝ,
        Complex.exp (Complex.I * -(m : ℂ) * θ) * Complex.exp (Complex.I * θ) ^ j =
          Complex.exp (Complex.I * (((j : ℤ) - (m : ℤ) : ℤ) : ℂ) * θ) := fun θ ↦ by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have hF_eq : ∀ θ : ℝ, F j θ =
        (bernoulliLogCoeff (j + 1) k * (ε : ℂ) ^ ((j : ℤ) - (m : ℤ))) *
          Complex.exp (Complex.I * (((j : ℤ) - (m : ℤ) : ℤ) : ℂ) * θ) := fun θ ↦ by
      dsimp only [F]; rw [mul_pow, ← hpow_eps, ← hexp_th θ]; ring
    simp_rw [hF_eq, intervalIntegral.integral_const_mul, integral_exp_I_mul_int, sub_eq_zero,
      Int.ofNat_inj]
    split_ifs with hjm
    · subst hjm; simp [sub_self, mul_comm]
    · simp
  have htsum : (∫ θ in (-Real.pi)..Real.pi,
      (ε : ℂ) ^ (-(m : ℂ)) * Complex.exp (Complex.I * (-(m : ℂ)) * θ) *
        hankelKernel k ((ε : ℂ) * Complex.exp (Complex.I * θ))) =
      (2 * (Real.pi : ℂ)) * bernoulliLogCoeff (m + 1) k := by
    rw [← hint_sum.tsum_eq]
    simp_rw [hint_eval]
    rw [tsum_eq_single m (fun j hj ↦ ite_eq_right hj), ite_eq_left rfl]
  rw [htsum]
  have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [hpi_ne]

/-- For $k \ge 1$ and $s \notin \{1, 2, 3, \dots\}$, `hankelMellinTerm k s` equals
$\Gamma(1 - s) I(s, k)$. -/
theorem hankelMellinTerm_eq_Gamma_mul_hankelIntegral {k : ℕ} (hk : 1 ≤ k) {s : ℂ}
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    hankelMellinTerm k s = Complex.Gamma (1 - s) * hankelIntegral k s := by
  rw [hankelMellinTerm_def]
  by_cases hre : 0 < s.re
  · rw [ite_eq_left hre, hankelIntegral_eq_ray_of_re_pos hk hre, ← mul_assoc]
    congr 1
    have hGamma_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ by
      have h1 := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at h1
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
      intro hsin; rw [mul_comm] at hsin
      obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp hsin
      have hsm : s = (m : ℂ) := mul_right_cancel₀ hpi_ne hm
      have hm_pos : (0 : ℝ) < m := by simpa [hsm] using hre
      have hm_int : 1 ≤ m := Int.cast_pos.mp hm_pos
      exact hs m.toNat (by omega)
        (by rw [hsm]; exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm)
    have hrefl := Complex.Gamma_mul_Gamma_one_sub s
    rw [eq_div_iff hsin_ne] at hrefl
    calc (Complex.Gamma s)⁻¹
        = (Real.pi : ℂ) / (Complex.Gamma s * (Real.pi : ℂ)) := by field_simp [hpi_ne, hGamma_ne]
      _ = (Complex.Gamma s * Complex.Gamma (1 - s) * Complex.sin ((Real.pi : ℂ) * s)) /
            (Complex.Gamma s * (Real.pi : ℂ)) := by rw [hrefl]
      _ = Complex.Gamma (1 - s) * (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) := by
            field_simp [hGamma_ne]
  · rw [ite_eq_right hre]

private noncomputable def rayLogKernel (k m : ℕ) (x : ℝ) : ℂ :=
  (Real.log x : ℂ) ^ m * rayKernel k x

private lemma continuousOn_rayLogKernel {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ContinuousOn (rayLogKernel k m) (Set.Ioi 0) :=
  ((Complex.continuous_ofReal.comp_continuousOn
    (Real.continuousOn_log.mono fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')).pow m).mul
    (continuousOn_rayKernel hk)

private lemma rayLogKernel_asymptotics {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    LocallyIntegrableOn (rayLogKernel k m) (Set.Ioi 0) ∧
      (∀ a : ℝ, rayLogKernel k m =O[atTop] (fun x : ℝ ↦ x ^ (-a))) ∧
      (∀ b : ℝ, 0 < b → rayLogKernel k m =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-b))) := by
  have hloc_all : ∀ r : ℕ, LocallyIntegrableOn (rayLogKernel k r) (Set.Ioi 0) := fun r ↦
    (continuousOn_rayLogKernel hk r).locallyIntegrableOn (μ := volume) measurableSet_Ioi
  induction m with
  | zero =>
    have h0 : rayLogKernel k 0 = rayKernel k := by ext x; simp [rayLogKernel]
    have htop : ∀ a : ℝ, rayLogKernel k 0 =O[atTop] (fun x : ℝ ↦ x ^ (-a)) := fun a ↦ by
      rw [h0]
      exact (rayKernel_isBigO_atTop hk).trans
        (isLittleO_exp_neg_mul_rpow_atTop one_half_pos (-a)).isBigO
    have hbot : ∀ b : ℝ, 0 < b → rayLogKernel k 0 =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-b)) :=
      fun b hb ↦ by
        rw [h0]
        refine (rayKernel_isBigO_nhdsGT_zero hk).trans (Asymptotics.IsBigO.of_bound 1 ?_)
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
        rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _),
          Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
        exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith)
    exact ⟨hloc_all 0, htop, hbot⟩
  | succ m ih =>
    have hsmul : rayLogKernel k (m + 1) = fun x : ℝ ↦ Real.log x • rayLogKernel k m x := by
      ext x; dsimp only [rayLogKernel]; rw [Complex.real_smul, pow_succ', mul_assoc]
    have htop : ∀ a : ℝ, rayLogKernel k (m + 1) =O[atTop] (fun x : ℝ ↦ x ^ (-a)) := fun a ↦ by
      rw [hsmul]
      exact isBigO_rpow_top_log_smul (by linarith : a < a + 1) (ih.2.1 (a + 1))
    have hbot : ∀ b : ℝ, 0 < b →
        rayLogKernel k (m + 1) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-b)) := fun b hb ↦ by
      rw [hsmul]
      exact isBigO_rpow_zero_log_smul (by linarith : b / 2 < b) (ih.2.2 (b / 2) (half_pos hb))
    exact ⟨hloc_all (m + 1), htop, hbot⟩

/-- For $k \ge 1$ and $m \in \mathbb{N}$, the integrand defining `zetaAI m k` is integrable on
$(0, \infty)$. -/
theorem integrableOn_zetaAI {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦
        (Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)) *
          Complex.log ((1 - Complex.exp (-x)) / x) * (Complex.log x) ^ m)
      (Set.Ioi 0) := by
  obtain ⟨hloc, htop, hbot⟩ := rayLogKernel_asymptotics hk m
  have hm := mellinConvergent_of_isBigO_rpow hloc (htop 2) (by norm_num : (1 : ℂ).re < 2)
    (hbot (1 / 2) (by norm_num)) (by norm_num : (1 / 2 : ℝ) < (1 : ℂ).re)
  refine hm.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx_pos : 0 < x := Set.mem_Ioi.mp hx
  dsimp only [rayLogKernel, rayKernel]
  rw [sub_self, Complex.cpow_zero, smul_eq_mul, one_mul, ← Complex.ofReal_log hx_pos.le]; ring

private lemma differentiableAt_mellin_rayKernel {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (rayKernel k)) s :=
  mellin_differentiableAt_of_isBigO_rpow_exp one_half_pos
    ((continuousOn_rayKernel hk).locallyIntegrableOn measurableSet_Ioi)
    (rayKernel_isBigO_atTop hk) (rayKernel_isBigO_nhdsGT_zero hk) hs

private lemma hankelMellinTerm_eventuallyEq_mellin {k : ℕ} {s : ℂ} (hs : 0 < s.re) :
    hankelMellinTerm k =ᶠ[𝓝 s] fun z : ℂ ↦ (Complex.Gamma z)⁻¹ * mellin (rayKernel k) z := by
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
  rw [hankelMellinTerm_def, ite_eq_left hz, mellin]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioi
    fun x _ ↦ by dsimp only [rayKernel, smul_eq_mul]; ring

/-- For $k \ge 1$, `hankelMellinTerm k` is entire (`Differentiable ℂ`). -/
theorem differentiable_hankelMellinTerm {k : ℕ} (hk : 1 ≤ k) :
    Differentiable ℂ (hankelMellinTerm k) := by
  intro s
  by_cases hre : 0 < s.re
  · exact ((Complex.differentiable_one_div_Gamma s).mul
      (differentiableAt_mellin_rayKernel hk hre)).congr_of_eventuallyEq
      (hankelMellinTerm_eventuallyEq_mellin hre)
  · have hre_lt : s.re < 1 := by linarith
    have hev : (fun z : ℂ ↦ Complex.Gamma (1 - z) * hankelIntegral k z) =ᶠ[𝓝 s]
        hankelMellinTerm k := by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hre_lt]
        with z hz
      refine (hankelMellinTerm_eq_Gamma_mul_hankelIntegral hk fun n hn heq ↦ ?_).symm
      have h1 := congrArg Complex.re heq
      simp only [Complex.natCast_re] at h1
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hG : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 - z)) s := by
      have hne : ∀ m : ℕ, 1 - s ≠ -(m : ℂ) := fun m hm ↦ by
        have h1 := congrArg Complex.re hm
        simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at h1
        linarith [Nat.cast_nonneg (α := ℝ) m]
      exact (Complex.differentiableAt_Gamma (1 - s) hne).comp s
        ((differentiableAt_const 1).sub differentiableAt_id)
    exact (hG.mul (differentiable_hankelIntegral hk s)).congr_of_eventuallyEq hev.symm

/-- For $k \ge 1$, `hankelMellinTerm k` is complex analytic on `Set.univ`. -/
theorem analyticOnNhd_hankelMellinTerm {k : ℕ} (hk : 1 ≤ k) :
    AnalyticOnNhd ℂ (hankelMellinTerm k) Set.univ :=
  analyticOnNhd_univ_iff_differentiable.mpr (differentiable_hankelMellinTerm hk)

private lemma iteratedDeriv_mellin_rayKernel {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    iteratedDeriv m (mellin (rayKernel k)) s = mellin (rayLogKernel k m) s := by
  induction m generalizing s with
  | zero => simp only [iteratedDeriv_zero]; congr 1; ext x; simp [rayLogKernel]
  | succ m ih =>
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : iteratedDeriv m (mellin (rayKernel k)) =ᶠ[𝓝 s] mellin (rayLogKernel k m) := by
      filter_upwards [hopen.mem_nhds hs] with z hz; exact ih hz
    rw [iteratedDeriv_succ, hev.deriv_eq]
    obtain ⟨hloc, htop, hbot⟩ := rayLogKernel_asymptotics hk m
    have hd := (mellin_hasDerivAt_of_isBigO_rpow hloc (htop (s.re + 1)) (by linarith)
      (hbot (s.re / 2) (half_pos hs)) (by linarith)).2
    rw [hd.deriv]; congr 1; ext x; dsimp only [rayLogKernel]
    rw [Complex.real_smul, pow_succ', mul_assoc]

/-- Taylor derivatives of `hankelMellinTerm k` at $s = 1$:
$$\left.\frac{d^m}{ds^m} \mathrm{hankelMellinTerm}(k, s)\right|_{s=1}
  = \sum_{v=0}^m \binom{m}{v} g_{m-v} i_{v,k}.$$ -/
theorem iteratedDeriv_hankelMellinTerm_one {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    iteratedDeriv m (hankelMellinTerm k) 1 =
      ∑ v ∈ Finset.range (m + 1),
        (m.choose v : ℂ) * invGammaDerivAtOne (m - v) * zetaAI v k := by
  have hev := hankelMellinTerm_eventuallyEq_mellin (k := k) (by simp : (0 : ℂ).re < (1 : ℂ).re)
  have hf_cd : ContDiffAt ℂ (m : ℕ) (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) 1 :=
    (Complex.differentiable_one_div_Gamma.contDiff.contDiffAt).of_le le_top
  have hg_cd : ContDiffAt ℂ (m : ℕ) (mellin (rayKernel k)) 1 := by
    have hdiff : DifferentiableOn ℂ (mellin (rayKernel k)) {z : ℂ | 0 < z.re} :=
      fun _ hz ↦ (differentiableAt_mellin_rayKernel hk hz).differentiableWithinAt
    exact ((hdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) 1
      (by simp)).contDiffAt).of_le le_top
  have hmul := iteratedDeriv_mul (x := (1 : ℂ)) (n := m) hf_cd hg_cd
  have hpi_mul : ((fun z : ℂ ↦ (Complex.Gamma z)⁻¹) * mellin (rayKernel k)) =
      fun z : ℂ ↦ (Complex.Gamma z)⁻¹ * mellin (rayKernel k) z := rfl
  rw [hev.iteratedDeriv_eq, ← hpi_mul, hmul, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hvm : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self hvm, Nat.choose_symm hvm, ← invGammaDerivAtOne_def,
    iteratedDeriv_mellin_rayKernel hk v (by simp)]
  have hzeta : mellin (rayLogKernel k v) 1 = zetaAI v k := by
    rw [zetaAI_def, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    dsimp only [rayLogKernel, rayKernel]
    rw [sub_self, Complex.cpow_zero, smul_eq_mul, one_mul, ← Complex.ofReal_log hx_pos.le]; ring
  rw [hzeta]

end Papers.arxiv_2403_07123
