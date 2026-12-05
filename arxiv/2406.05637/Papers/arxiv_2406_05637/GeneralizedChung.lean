module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Jiang, Xiao Li, Andre Milzarek, Junwen
   Qiu, "A Generalized Version of Chung's Lemma and its Applications", arXiv:2406.05637,
   https://arxiv.org/abs/2406.05637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized Chung's Lemma and Preparatory Analytical Tools

This module formalizes the generalized non-asymptotic Chung's lemma, its polynomial specializations,
the horizon-splitting extension lemma, the initial-condition forgetting corollary, and the
preparatory integral-comparison and trigonometric-power inequalities in Lean 4 under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2406_05637.integral_test`, `Papers.arxiv_2406_05637.integral_test_range`:
  two-sided integral comparison bounds for continuous non-increasing functions on `[\iota, \infty)`.
* `Papers.arxiv_2406_05637.tech_log_one_add_le`,
  `Papers.arxiv_2406_05637.tech_prod_one_add_le_exp_sum`,
  `Papers.arxiv_2406_05637.tech_rpow_sub_rpow_ge`,
  `Papers.arxiv_2406_05637.tech_one_add_cos_bounds`,
  `Papers.arxiv_2406_05637.tech_one_add_cos_succ_ge`,
  `Papers.arxiv_2406_05637.tech_cos_succ_sub_cos_ge`,
  `Papers.arxiv_2406_05637.sum_one_add_cos_range`,
  `Papers.arxiv_2406_05637.sum_half_one_add_cos_range`,
  `Papers.arxiv_2406_05637.tech_sum_half_one_add_cos_rpow_ge`,
  `Papers.arxiv_2406_05637.cos_step_tight_ratio_ge`:
  logarithmic, exponential-product, real-power, and cosine step-size inequalities.
* `Papers.arxiv_2406_05637.HasSubgradientWithinOn`: scalar subgradient inequality restricted to a
  subset `I ⊆ ℝ`, bridged to convex derivatives (`hasSubgradientWithinOn_of_hasDerivWithinAt`) and
  `TauCeti.subdifferential` (`hasSubgradientWithinOn_univ_iff_mem_subdifferential`,
  `hasSubgradientWithinOn_iff_mem_subdifferential_ite`).
* `Papers.arxiv_2406_05637.generalized_chung_subgradient`,
  `Papers.arxiv_2406_05637.generalized_chung_deriv`,
  `Papers.arxiv_2406_05637.generalized_chung_derivWithin`,
  `Papers.arxiv_2406_05637.generalized_chung`:
  Generalized Chung's Lemma under subgradient or derivative conditions.
* `Papers.arxiv_2406_05637.chung_const_step`,
  `Papers.arxiv_2406_05637.cosine_reparam_convexOn`,
  `Papers.arxiv_2406_05637.not_convexOn_one_add_cos_Icc`:
  constant-step illustration and cosine reparameterization convexity analysis.
* `Papers.arxiv_2406_05637.non_asymptotic_chung_sublinear`,
  `Papers.arxiv_2406_05637.non_asymptotic_chung_linear`,
  `Papers.arxiv_2406_05637.non_asymptotic_chung_complement`:
  non-asymptotic polynomial Chung bounds for `0 < ν < 1` and `ν = 1`.
* `Papers.arxiv_2406_05637.extension_lemma`, `Papers.arxiv_2406_05637.extension_lemma_range`:
  extension of recursion upper bounds across the tail of a finite horizon `[0, K]`.
* `Papers.arxiv_2406_05637.forgetting_initial_conditions`,
  `Papers.arxiv_2406_05637.forgetting_initial_conditions_derivWithin`:
  faster decay of the initial-condition term relative to the noise-induced rate `r(b_{k+1})`.

## Source correspondence

* Appendix A, `\label{prop:int}`: `integral_test`, `integral_test_range`.
* Appendix A, `\label{lem:Tech-ineqs}` (a)–(f) and `\label{sum-pow-ineq}`:
  `tech_log_one_add_le` (with `-1 < x` guarding real-valued `Real.log` at `1 + x = 0`, where
  extended-real `\log 0 = -\infty \le -1` whereas `Real.log 0 = 0`),
  `tech_prod_one_add_le_exp_sum` (for all `-1 ≤ x_i`), `tech_rpow_sub_rpow_ge`,
  `tech_one_add_cos_bounds`, `tech_one_add_cos_succ_ge`, `tech_cos_succ_sub_cos_ge`,
  `sum_rpow_ge_min`, `sum_one_add_cos_range`, `sum_half_one_add_cos_range`,
  `tech_sum_half_one_add_cos_rpow_ge`, plus `cos_step_tight_ratio_ge`.
* Section 2, `\label{main-thm}`: `generalized_chung_subgradient`, `generalized_chung_deriv`,
  `generalized_chung_derivWithin`, `generalized_chung`.
* Section 2, `\label{ex:chung1}` and `\label{rem:convexity-r}`: `chung_const_step`,
  `cosine_reparam_convexOn`, `not_convexOn_one_add_cos_Icc`.
* Section 2, `\label{lem:non-asymptotic-Chung-main}` and Appendix D, `\label{lem:chung-complement}`:
  `non_asymptotic_chung_sublinear`, `non_asymptotic_chung_linear`,
  `non_asymptotic_chung_complement` (proved for arbitrary real sequences `a : ℕ → ℝ` without
  restricting to `a_k > 0`).
* Section 2, `\label{lem:extension}` and `\label{coro:chung-1}`: `extension_lemma`,
  `extension_lemma_range`, `forgetting_initial_conditions`,
  `forgetting_initial_conditions_derivWithin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_05637

/-! ### Preparatory Integral Test and Technical Inequalities -/

/-- Two-sided integral comparison test: for a continuous non-increasing function `f` on `[\iota, ∞)`
and natural numbers `a ≤ b` with `\iota ≤ a`, the finite sum `∑_{k=a}^b f(k)` is bounded below by
`∫_a^{b+1} f(x) dx` and bounded above by `f(a) + ∫_a^b f(x) dx`. -/
theorem integral_test {ι : ℝ} {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici ι))
    (hf_anti : AntitoneOn f (Set.Ici ι)) {a b : ℕ} (ha : ι ≤ (a : ℝ)) (hab : a ≤ b) :
    (∫ x in (a : ℝ)..(b + 1 : ℝ), f x) ≤ ∑ k ∈ Finset.Icc a b, f k ∧
      ∑ k ∈ Finset.Icc a b, f k ≤ f a + ∫ x in (a : ℝ)..(b : ℝ), f x := by
  constructor
  · have hsub : Set.Icc (a : ℝ) ((a : ℝ) + (b + 1 - a : ℕ)) ⊆ Set.Ici ι :=
      fun x hx ↦ ha.trans hx.1
    have hle := (hf_anti.mono (Set.Ico_subset_Icc_self.trans hsub)).integral_le_sum_of_integrableOn
      ((hf_cont.mono hsub).integrableOn_Icc)
    have h_end : (a : ℝ) + (b + 1 - a : ℕ) = (b + 1 : ℝ) := by
      rw [Nat.cast_sub (Nat.le_succ_of_le hab)]
      push_cast; ring
    have h_sum : ∑ i ∈ Finset.range (b + 1 - a), f ((a : ℝ) + i) =
        ∑ k ∈ Finset.Icc a b, f k := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl
    rwa [h_end, h_sum] at hle
  · have hsub : Set.Icc (a : ℝ) ((a : ℝ) + (b - a : ℕ)) ⊆ Set.Ici ι :=
      fun x hx ↦ ha.trans hx.1
    have hle := (hf_anti.mono (Set.Ioc_subset_Icc_self.trans hsub)).sum_le_integral_of_integrableOn
      ((hf_cont.mono hsub).integrableOn_Icc)
    have h_end : (a : ℝ) + (b - a : ℕ) = (b : ℝ) := by rw [Nat.cast_sub hab]; ring
    have h_sum : ∑ k ∈ Finset.Icc a b, f k =
        f a + ∑ i ∈ Finset.range (b - a), f ((a : ℝ) + (i + 1 : ℕ)) := by
      rw [← Finset.Ico_succ_right_eq_Icc, show Order.succ b = b + 1 from rfl,
        Finset.sum_Ico_eq_sum_range, show b + 1 - a = (b - a) + 1 by omega,
        Finset.sum_range_succ']
      have h0 : f ↑(a + 0) = f a := by simp
      have hrest : ∑ i ∈ Finset.range (b - a), f ↑(a + (i + 1)) =
          ∑ i ∈ Finset.range (b - a), f ((a : ℝ) + (i + 1 : ℕ)) :=
        Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl
      linarith
    rw [h_end] at hle
    linarith

/-- Specialization of `integral_test` to `[0, k]` written over `Finset.range (k + 1)`. -/
theorem integral_test_range {ι : ℝ} {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici ι))
    (hf_anti : AntitoneOn f (Set.Ici ι)) (hι : ι ≤ 0) (k : ℕ) :
    (∫ x in (0 : ℝ)..(k + 1 : ℝ), f x) ≤ ∑ i ∈ Finset.range (k + 1), f i ∧
      ∑ i ∈ Finset.range (k + 1), f i ≤ f 0 + ∫ x in (0 : ℝ)..(k : ℝ), f x := by
  have h := integral_test hf_cont hf_anti (a := 0) (b := k) (by simpa using hι) (Nat.zero_le k)
  simpa [Nat.range_succ_eq_Icc_zero] using h

/-- For `-1 < x`, the real logarithm satisfies `\log(1 + x) ≤ x`. -/
theorem tech_log_one_add_le {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x := by
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)]

/-- For any finite family with `-1 ≤ x_i`, the product `∏_i (1 + x_i)` is bounded above by
`\exp(∑_i x_i)`. -/
theorem tech_prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, -1 ≤ x i) :
    ∏ i ∈ s, (1 + x i) ≤ Real.exp (∑ i ∈ s, x i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i hi ↦ by linarith [hx i hi])
    (fun i _ ↦ by linarith [Real.add_one_le_exp (x i)])

/-- Real-power difference lower bound: for `x, y, r > 0`,
`r * y ^ r * x⁻¹ * (x - y) ≤ x ^ r - y ^ r`. -/
theorem tech_rpow_sub_rpow_ge {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    r * y ^ r * x⁻¹ * (x - y) ≤ x ^ r - y ^ r := by
  have hlog : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have hmul : r * (1 - y / x) ≤ -r * Real.log (y / x) := by nlinarith
  have hlog_inv : Real.log (y / x) = -Real.log (x / y) := by rw [← Real.log_inv, inv_div]
  have hexp : 1 + r * (1 - y / x) ≤ (x / y) ^ r := by
    calc
      1 + r * (1 - y / x) ≤ 1 + (-r * Real.log (y / x)) := by linarith
      _ ≤ Real.exp (-r * Real.log (y / x)) := by
        linarith [Real.add_one_le_exp (-r * Real.log (y / x))]
      _ = Real.exp (Real.log (x / y) * r) := by rw [hlog_inv]; ring_nf
      _ = (x / y) ^ r := (Real.rpow_def_of_pos (div_pos hx hy) r).symm
  rw [Real.div_rpow hx.le hy.le, le_div_iff₀ (Real.rpow_pos_of_pos hy r)] at hexp
  have hrew : (1 + r * (1 - y / x)) * y ^ r = y ^ r + r * y ^ r * x⁻¹ * (x - y) := by
    have hx0 : x ≠ 0 := hx.ne'
    field_simp
  linarith

private lemma one_add_cos_eq_two_sin_sq {K : ℕ} (hK : 1 ≤ K) (k : ℕ) :
    1 + Real.cos ((k : ℝ) * Real.pi / K) =
      2 * Real.sin (Real.pi / 2 * (1 - (k : ℝ) / K)) ^ 2 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let θ : ℝ := Real.pi / 2 * (1 - (k : ℝ) / K)
  have hangle : (k : ℝ) * Real.pi / K = Real.pi - 2 * θ := by
    dsimp [θ]; field_simp; ring
  rw [hangle, Real.cos_pi_sub]
  linarith [Real.sin_sq_eq_half_sub θ]

/-- Two-sided quadratic bounds on `1 + \cos(k\pi / K)` for `1 ≤ K` and `k ≤ K`. -/
theorem tech_one_add_cos_bounds {K k : ℕ} (hK : 1 ≤ K) (hk : k ≤ K) :
    2 * (1 - (k : ℝ) / K) ^ 2 ≤ 1 + Real.cos ((k : ℝ) * Real.pi / K) ∧
      1 + Real.cos ((k : ℝ) * Real.pi / K) ≤
        (Real.pi ^ 2 / 2) * (1 - (k : ℝ) / K) ^ 2 := by
  rw [one_add_cos_eq_two_sin_sq hK k]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hkK : (k : ℝ) / K ≤ 1 := (div_le_one hKpos).mpr (Nat.cast_le.mpr hk)
  have hu0 : 0 ≤ 1 - (k : ℝ) / K := sub_nonneg.mpr hkK
  have hu1 : 1 - (k : ℝ) / K ≤ 1 := by
    have : 0 ≤ (k : ℝ) / K := by positivity
    linarith
  let u : ℝ := 1 - (k : ℝ) / K
  let θ : ℝ := Real.pi / 2 * u
  have hθ0 : 0 ≤ θ := mul_nonneg Real.pi_div_two_pos.le hu0
  have hsin0 : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by dsimp [θ]; nlinarith [Real.pi_pos])
  constructor
  · linarith [pow_le_pow_left₀ hu0 (Real.le_sin_mul hu0 hu1) 2]
  · have hsq : Real.sin θ ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hsin0 (Real.sin_le hθ0) 2
    have hθsq : 2 * θ ^ 2 = (Real.pi ^ 2 / 2) * u ^ 2 := by dsimp [θ]; ring
    linarith

/-- Shifted cosine quadratic lower bound: for `2 ≤ K` and `k + 2 ≤ K`,
`(1 / 2) * (1 - k / K)^2 ≤ 1 + \cos((k + 1)\pi / K)`. -/
theorem tech_one_add_cos_succ_ge {K k : ℕ} (hK : 2 ≤ K) (hk : k + 2 ≤ K) :
    (1 / 2 : ℝ) * (1 - (k : ℝ) / K) ^ 2 ≤ 1 + Real.cos ((k + 1 : ℝ) * Real.pi / K) := by
  have hlow := (tech_one_add_cos_bounds (show 1 ≤ K by omega) (show k + 1 ≤ K by omega)).1
  push_cast at hlow
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  have hkK : (k : ℝ) + 2 ≤ K := by exact_mod_cast hk
  have hhalf : (1 / 2 : ℝ) * (1 - (k : ℝ) / K) ≤ 1 - ((k : ℝ) + 1) / K := by
    rw [show (1 / 2 : ℝ) * (1 - (k : ℝ) / K) = ((K : ℝ) - k) / (2 * K) by field_simp,
      show 1 - ((k : ℝ) + 1) / K = (2 * ((K : ℝ) - k - 1)) / (2 * K) by field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * (1 - (k : ℝ) / K) := by
    have : (k : ℝ) / K ≤ 1 := (div_le_one hKpos).mpr (by linarith)
    linarith
  have hsq := pow_le_pow_left₀ hnonneg hhalf 2
  nlinarith

/-- Cosine forward-difference lower bound: for `1 ≤ K` and `k < K`,
`-(\pi^2 / K) * (1 - k / K) ≤ \cos((k + 1)\pi / K) - \cos(k\pi / K)`. -/
theorem tech_cos_succ_sub_cos_ge {K k : ℕ} (hK : 1 ≤ K) (hk : k < K) :
    -(Real.pi ^ 2 / K) * (1 - (k : ℝ) / K) ≤
      Real.cos ((k + 1 : ℝ) * Real.pi / K) - Real.cos ((k : ℝ) * Real.pi / K) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  rw [Real.cos_sub_cos]
  have hdiff : (((k + 1 : ℝ) * Real.pi / K) - ((k : ℝ) * Real.pi / K)) / 2 =
      Real.pi / (2 * K) := by field_simp; ring
  let α : ℝ := (2 * (K : ℝ) - 2 * (k : ℝ) - 1) * Real.pi / (2 * K)
  have hsum : (((k + 1 : ℝ) * Real.pi / K) + ((k : ℝ) * Real.pi / K)) / 2 =
      Real.pi - α := by dsimp [α]; field_simp; ring
  rw [hdiff, hsum, Real.sin_pi_sub]
  have hk1 : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
  have hα0 : 0 ≤ α := div_nonneg (mul_nonneg (by linarith) Real.pi_pos.le) (by positivity)
  have hβ0 : 0 ≤ Real.pi / (2 * K) := by positivity
  have hβpi : Real.pi / (2 * K) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsinβ0 : 0 ≤ Real.sin (Real.pi / (2 * K)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hβ0 hβpi
  have hsinα : Real.sin α ≤ Real.pi * (1 - (k : ℝ) / K) := by
    refine (Real.sin_le hα0).trans ?_
    dsimp [α]
    rw [show Real.pi * (1 - (k : ℝ) / K) = (2 * (K : ℝ) - 2 * (k : ℝ)) * Real.pi / (2 * K) by
      field_simp]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le) (by positivity)
  have hprod : Real.sin α * Real.sin (Real.pi / (2 * K)) ≤
      (Real.pi * (1 - (k : ℝ) / K)) * (Real.pi / (2 * K)) :=
    mul_le_mul hsinα (Real.sin_le hβ0) hsinβ0
      (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ((div_le_one hKpos).mpr (by linarith))))
  have hrew : 2 * ((Real.pi * (1 - (k : ℝ) / K)) * (Real.pi / (2 * K))) =
      (Real.pi ^ 2 / K) * (1 - (k : ℝ) / K) := by field_simp
  linarith

/-- Lower bound on `∑_{k=0}^{K-1} x_k^r` for `x_k ∈ [0, 1]`, `1 ≤ K`, and `r : ℝ`. -/
theorem sum_rpow_ge_min {K : ℕ} {x : ℕ → ℝ} {r : ℝ} (hK : 1 ≤ K)
    (hx0 : ∀ k < K, 0 ≤ x k) (hx1 : ∀ k < K, x k ≤ 1) :
    min ((K : ℝ) ^ (1 - r) * (∑ k ∈ Finset.range K, x k) ^ r)
        (∑ k ∈ Finset.range K, x k) ≤
      ∑ k ∈ Finset.range K, (x k) ^ r := by
  rcases le_or_gt r 1 with hr1 | hr1
  · exact (min_le_right _ _).trans (Finset.sum_le_sum fun k hk ↦
      Real.self_le_rpow_of_le_one (hx0 k (Finset.mem_range.mp hk))
        (hx1 k (Finset.mem_range.mp hk)) hr1)
  · refine (min_le_left _ _).trans ?_
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hj := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.range K) (fun _ ↦ (K : ℝ)⁻¹) x
      (fun _ _ ↦ by positivity) (by simp [hKpos.ne'])
      (fun k hk ↦ hx0 k (Finset.mem_range.mp hk)) hr1.le
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      Real.mul_rpow (inv_nonneg.mpr hKpos.le)
        (Finset.sum_nonneg fun k hk ↦ hx0 k (Finset.mem_range.mp hk)),
      Real.inv_rpow hKpos.le, ← Real.rpow_neg hKpos.le] at hj
    calc
      (K : ℝ) ^ (1 - r) * (∑ k ∈ Finset.range K, x k) ^ r =
          (K : ℝ) * ((K : ℝ) ^ (-r) * (∑ k ∈ Finset.range K, x k) ^ r) := by
        rw [← mul_assoc, ← Real.rpow_one_add' hKpos.le (by linarith), show 1 + -r = 1 - r by ring]
      _ ≤ (K : ℝ) * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (x k) ^ r) :=
        mul_le_mul_of_nonneg_left hj hKpos.le
      _ = ∑ k ∈ Finset.range K, (x k) ^ r := by
        rw [← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul]

/-- Cosine sum identity: for `1 ≤ K`, `∑_{k=0}^{K-1} (1 + \cos(k\pi / K)) = K + 1`. -/
theorem sum_one_add_cos_range {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, (1 + Real.cos ((k : ℝ) * Real.pi / K)) = (K : ℝ) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hcos : ∑ k ∈ Finset.range (m + 1), Real.cos ((k : ℝ) * Real.pi / (m + 1 : ℕ)) = 1 := by
    rw [Finset.sum_range_succ']
    have h0 : Real.cos (((0 : ℕ) : ℝ) * Real.pi / (m + 1 : ℕ)) = 1 := by simp
    let f : ℕ → ℝ := fun k ↦ Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi / (m + 1 : ℕ))
    change ∑ k ∈ Finset.range m, f k +
      Real.cos (((0 : ℕ) : ℝ) * Real.pi / (m + 1 : ℕ)) = 1
    have hrefl : ∑ k ∈ Finset.range m, f k = -∑ k ∈ Finset.range m, f k := by
      conv_lhs => rw [← Finset.sum_range_reflect]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      dsimp [f]
      rw [show m - 1 - k + 1 = m - k by omega]
      have hcast : ((m - k : ℕ) : ℝ) = (m + 1 : ℝ) - ((k + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (show k ≤ m by omega)]; push_cast; ring
      have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hang : ((m - k : ℕ) : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ) =
          Real.pi - ((k + 1 : ℕ) : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ) := by
        rw [hcast]; push_cast; field_simp
      rw [hang, Real.cos_pi_sub]
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hcos]

/-- Normalized cosine sum identity: for `1 ≤ K`,
`∑_{k=0}^{K-1} (1 + \cos(k\pi / K)) / 2 = (K + 1) / 2`. -/
theorem sum_half_one_add_cos_range {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, (1 + Real.cos ((k : ℝ) * Real.pi / K)) / 2 = ((K : ℝ) + 1) / 2 := by
  rw [← Finset.sum_div, sum_one_add_cos_range hK]

/-- Lower bound on the `r`-th power sum of normalized cosine weights: for `1 ≤ K` and `0 < r`,
`K / 2^{\max(1, r)} ≤ ∑_{k=0}^{K-1} ((1 + \cos(k\pi / K)) / 2)^r`. -/
theorem tech_sum_half_one_add_cos_rpow_ge {K : ℕ} {r : ℝ} (hK : 1 ≤ K) (hr : 0 < r) :
    (K : ℝ) / (2 : ℝ) ^ max (1 : ℝ) r ≤
      ∑ k ∈ Finset.range K, ((1 + Real.cos ((k : ℝ) * Real.pi / K)) / 2) ^ r := by
  let x : ℕ → ℝ := fun k ↦ (1 + Real.cos ((k : ℝ) * Real.pi / K)) / 2
  have hx0 : ∀ k < K, 0 ≤ x k := fun k _ ↦ by
    dsimp [x]; linarith [Real.neg_one_le_cos ((k : ℝ) * Real.pi / K)]
  have hx1 : ∀ k < K, x k ≤ 1 := fun k _ ↦ by
    dsimp [x]; linarith [Real.cos_le_one ((k : ℝ) * Real.pi / K)]
  have hmin := sum_rpow_ge_min (r := r) hK hx0 hx1
  have hKhalf : (K : ℝ) / 2 ≤ ∑ k ∈ Finset.range K, x k := by
    linarith [sum_half_one_add_cos_range hK]
  refine le_trans ?_ hmin
  rw [le_min_iff]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  constructor
  · calc
      (K : ℝ) / (2 : ℝ) ^ max (1 : ℝ) r ≤ (K : ℝ) / (2 : ℝ) ^ r := by
        gcongr; · norm_num
        · exact le_max_right 1 r
      _ = (K : ℝ) ^ (1 - r) * ((K : ℝ) / 2) ^ r := by
        rw [Real.div_rpow hKpos.le zero_le_two, ← mul_div_assoc,
          ← Real.rpow_add hKpos, show 1 - r + r = (1 : ℝ) by ring, Real.rpow_one]
      _ ≤ (K : ℝ) ^ (1 - r) * (∑ k ∈ Finset.range K, x k) ^ r :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hKhalf hr.le)
          (Real.rpow_nonneg hKpos.le _)
  · calc
      (K : ℝ) / (2 : ℝ) ^ max (1 : ℝ) r ≤ (K : ℝ) / (2 : ℝ) ^ (1 : ℝ) := by
        gcongr; · norm_num
        · exact le_max_left 1 r
      _ = (K : ℝ) / 2 := by rw [Real.rpow_one]
      _ ≤ ∑ k ∈ Finset.range K, x k := hKhalf

/-- Tight relative-step upper bound for cosine step-size schedules: for `1 ≤ K`, `k < K`, and
`1 ≤ r`, with `c_j = (1 + \cos(j\pi / K)) / 2`,
`1 - (c_{k+1} / c_k)^{r/2} ≤ (\max(1, r\pi^2) / K) * c_k^{-1/2}`. -/
theorem cos_step_tight_ratio_ge {K k : ℕ} {r : ℝ} (hK : 1 ≤ K) (hk : k < K) (hr : 1 ≤ r) :
    1 - (((1 + Real.cos ((k + 1 : ℝ) * Real.pi / K)) / 2) /
        ((1 + Real.cos ((k : ℝ) * Real.pi / K)) / 2)) ^ (r / 2) ≤
      max 1 (r * Real.pi ^ 2) / (K : ℝ) *
        ((1 + Real.cos ((k : ℝ) * Real.pi / K)) / 2) ^ (-(1 / 2 : ℝ)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  let t : ℕ → ℝ := fun j ↦ Real.pi / 2 * (1 - (j : ℝ) / K)
  have hc_eq : ∀ j : ℕ, (1 + Real.cos ((j : ℝ) * Real.pi / K)) / 2 = Real.sin (t j) ^ 2 := by
    intro j
    rw [one_add_cos_eq_two_sin_sq hK j]
    ring
  have ht_rewrite : ∀ j ≤ K, t j = ((K - j : ℕ) : ℝ) * Real.pi / (2 * K) := by
    intro j hj
    dsimp [t]
    rw [Nat.cast_sub hj]
    field_simp
  have htk_pos : 0 < t k := by
    rw [ht_rewrite k hk.le]
    have : 0 < ((K - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have htk_le : t k ≤ Real.pi / 2 := by
    dsimp [t]
    have : 0 ≤ (k : ℝ) / K := by positivity
    nlinarith [Real.pi_pos]
  have hsink_pos : 0 < Real.sin (t k) :=
    Real.sin_pos_of_pos_of_lt_pi htk_pos (by linarith [Real.pi_pos])
  have hck_rpow : ((1 + Real.cos ((k : ℝ) * Real.pi / K)) / 2) ^ (-(1 / 2 : ℝ)) =
      (Real.sin (t k))⁻¹ := by
    rw [hc_eq k, ← Real.rpow_two, ← Real.rpow_mul hsink_pos.le,
      show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
  rw [hck_rpow]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hk_top | hk2
  · have hc_next : (1 + Real.cos ((k + 1 : ℝ) * Real.pi / K)) / 2 = 0 := by
      have hk_cast : (k + 1 : ℝ) = (K : ℝ) := by exact_mod_cast hk_top
      rw [hk_cast, mul_div_cancel_left₀ _ hK0, Real.cos_pi]; ring
    rw [hc_next, zero_div, Real.zero_rpow (by linarith), sub_zero]
    have htk_val : t k = Real.pi / (2 * K) := by
      rw [ht_rewrite k hk.le, show K - k = 1 by omega, Nat.cast_one, one_mul]
    have hinv : 2 * (K : ℝ) / Real.pi ≤ (Real.sin (t k))⁻¹ := by
      rw [← inv_div]
      exact inv_anti₀ hsink_pos (by simpa [htk_val] using Real.sin_le htk_pos.le)
    have hmax : Real.pi / 2 ≤ max 1 (r * Real.pi ^ 2) :=
      le_trans (by nlinarith [Real.two_le_pi]) (le_max_right 1 (r * Real.pi ^ 2))
    calc
      (1 : ℝ) = (Real.pi / 2) / (K : ℝ) * (2 * (K : ℝ) / Real.pi) := by
        have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp
      _ ≤ max 1 (r * Real.pi ^ 2) / (K : ℝ) * (Real.sin (t k))⁻¹ :=
        mul_le_mul (div_le_div_of_nonneg_right hmax hKpos.le) hinv (by positivity) (by positivity)
  · have hk1_le : k + 1 ≤ K := hk2.le
    rw [show ((k + 1 : ℝ) * Real.pi / K) = (((k + 1 : ℕ) : ℝ) * Real.pi / K) by push_cast; rfl,
      hc_eq (k + 1), hc_eq k]
    have htk1_pos : 0 < t (k + 1) := by
      rw [ht_rewrite (k + 1) hk1_le]
      have : 0 < ((K - (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have htk1_le_tk : t (k + 1) ≤ t k := by
      dsimp [t]
      have : (k : ℝ) / K ≤ ((k + 1 : ℕ) : ℝ) / K := by gcongr; norm_num
      nlinarith [Real.pi_pos]
    have hsink1_pos : 0 < Real.sin (t (k + 1)) :=
      Real.sin_pos_of_pos_of_lt_pi htk1_pos (by linarith [Real.pi_pos])
    rw [← div_pow, ← Real.rpow_two, ← Real.rpow_mul (div_nonneg hsink1_pos.le hsink_pos.le),
      show (2 : ℝ) * (r / 2) = r by ring]
    have hslope_anti := ConcaveOn.slope_anti strictConcaveOn_sin_Icc.concaveOn
      (x := 0) ⟨le_rfl, Real.pi_pos.le⟩
    have hsec : Real.sin (t k) / t k ≤ Real.sin (t (k + 1)) / t (k + 1) := by
      have hm1 : t (k + 1) ∈ Set.Icc 0 Real.pi \ {0} :=
        ⟨⟨htk1_pos.le, by linarith [Real.pi_pos]⟩, htk1_pos.ne'⟩
      have hm0 : t k ∈ Set.Icc 0 Real.pi \ {0} :=
        ⟨⟨htk_pos.le, by linarith [Real.pi_pos]⟩, htk_pos.ne'⟩
      simpa [slope_def_field] using hslope_anti hm1 hm0 htk1_le_tk
    have hsin_ratio : t (k + 1) / t k ≤ Real.sin (t (k + 1)) / Real.sin (t k) := by
      rw [div_le_div_iff₀ htk_pos hsink_pos]
      rw [div_le_div_iff₀ htk_pos htk1_pos] at hsec
      linarith
    let m : ℝ := ((K - k : ℕ) : ℝ)
    have hm_ge2 : 2 ≤ m := by
      change (2 : ℝ) ≤ ((K - k : ℕ) : ℝ)
      exact_mod_cast (show 2 ≤ K - k by omega)
    have hm_pos : 0 < m := by linarith
    have ht_ratio : t (k + 1) / t k = 1 - 1 / m := by
      rw [ht_rewrite (k + 1) hk1_le, ht_rewrite k hk.le]
      have hsub : ((K - (k + 1) : ℕ) : ℝ) = m - 1 := by
        dsimp [m]
        rw [show K - (k + 1) = (K - k) - 1 by omega, Nat.cast_sub (by omega)]; simp
      rw [hsub]
      change (m - 1) * Real.pi / (2 * K) / (m * Real.pi / (2 * K)) = 1 - 1 / m
      have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hm0 : m ≠ 0 := hm_pos.ne'
      field_simp
    rw [ht_ratio] at hsin_ratio
    have h1m_le : 1 / m ≤ 1 := (div_le_one hm_pos).mpr (by linarith)
    have hbern : 1 - r / m ≤ (1 - 1 / m) ^ r := by
      have hb := one_add_mul_self_le_rpow_one_add (s := -(1 / m)) (by linarith) hr
      have hrew1 : 1 + r * -(1 / m) = 1 - r / m := by ring
      have hrew2 : (1 + -(1 / m)) ^ r = (1 - 1 / m) ^ r := by ring_nf
      linarith
    have hrpow_le : (1 - 1 / m) ^ r ≤ (Real.sin (t (k + 1)) / Real.sin (t k)) ^ r :=
      Real.rpow_le_rpow (by linarith) hsin_ratio (by linarith)
    have hm_eq : r / m = (r * Real.pi / 2) / (K : ℝ) * (t k)⁻¹ := by
      rw [ht_rewrite k hk.le]
      change r / m = (r * Real.pi / 2) / (K : ℝ) * (m * Real.pi / (2 * K))⁻¹
      have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hm0 : m ≠ 0 := hm_pos.ne'
      field_simp
    have hcoeff : r * Real.pi / 2 ≤ max 1 (r * Real.pi ^ 2) := by
      have hpi_sq : Real.pi / 2 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
      refine le_trans ?_ (le_max_right 1 (r * Real.pi ^ 2))
      calc
        r * Real.pi / 2 = r * (Real.pi / 2) := by ring
        _ ≤ r * Real.pi ^ 2 := mul_le_mul_of_nonneg_left hpi_sq (by linarith)
    calc
      1 - (Real.sin (t (k + 1)) / Real.sin (t k)) ^ r ≤ r / m := by linarith
      _ = (r * Real.pi / 2) / (K : ℝ) * (t k)⁻¹ := hm_eq
      _ ≤ max 1 (r * Real.pi ^ 2) / (K : ℝ) * (Real.sin (t k))⁻¹ :=
        mul_le_mul (div_le_div_of_nonneg_right hcoeff hKpos.le)
          (inv_anti₀ hsink_pos (Real.sin_le htk_pos.le)) (inv_nonneg.mpr htk_pos.le) (by positivity)

/-! ### Subgradients on Real Subsets and Generalized Chung's Lemma -/

/-- A scalar `g : ℝ` is a subgradient of `r : ℝ → ℝ` within `I : Set ℝ` at `x : ℝ` if the affine
minorant `y ↦ r x + g * (y - x)` lies below `r` everywhere on `I`. -/
@[expose] def HasSubgradientWithinOn (r : ℝ → ℝ) (I : Set ℝ) (x g : ℝ) : Prop :=
  ∀ y ∈ I, r x + g * (y - x) ≤ r y

/-- Definitional unfolding of `HasSubgradientWithinOn`. -/
theorem hasSubgradientWithinOn_def (r : ℝ → ℝ) (I : Set ℝ) (x g : ℝ) :
    HasSubgradientWithinOn r I x g = (∀ y ∈ I, r x + g * (y - x) ≤ r y) :=
  rfl

/-- Equivalence characterization of `HasSubgradientWithinOn`. -/
@[simp, grind =]
theorem hasSubgradientWithinOn_iff {r : ℝ → ℝ} {I : Set ℝ} {x g : ℝ} :
    HasSubgradientWithinOn r I x g ↔ ∀ y ∈ I, r x + g * (y - x) ≤ r y :=
  Iff.rfl

/-- Any derivative within `I` of a function `r` that is convex on `I` is a subgradient of `r`
within `I`. -/
theorem hasSubgradientWithinOn_of_hasDerivWithinAt {r : ℝ → ℝ} {I : Set ℝ} {x g : ℝ}
    (hr : ConvexOn ℝ I r) (hx : x ∈ I) (hd : HasDerivWithinAt r g I x) :
    HasSubgradientWithinOn r I x g := by
  intro y hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have h := hr.le_slope_of_hasDerivWithinAt hx hy hxy hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at h
    linarith
  · linarith
  · have h := hr.slope_le_of_hasDerivWithinAt hy hx hyx hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyx)] at h
    linarith

/-- If `r` is convex and differentiable on `I`, then `derivWithin r I x` is a subgradient of `r`
within `I` at every `x ∈ I`. -/
theorem hasSubgradientWithinOn_derivWithin {r : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hr : ConvexOn ℝ I r) (hd : DifferentiableOn ℝ r I) (hx : x ∈ I) :
    HasSubgradientWithinOn r I x (derivWithin r I x) :=
  hasSubgradientWithinOn_of_hasDerivWithinAt hr hx (hd x hx).hasDerivWithinAt

/-- On `Set.univ`, `HasSubgradientWithinOn` coincides with membership in `TauCeti.subdifferential`
with respect to scalar multiplication `LinearMap.mul ℝ ℝ`. -/
theorem hasSubgradientWithinOn_univ_iff_mem_subdifferential {r : ℝ → ℝ} {x g : ℝ} :
    HasSubgradientWithinOn r Set.univ x g ↔
      g ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (fun z ↦ (r z : EReal)) x := by
  rw [hasSubgradientWithinOn_iff, TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h y
    have hy := h y (Set.mem_univ y)
    simp only [LinearMap.mul_apply']
    linarith
  · intro h y _
    have hy := h y
    simp only [LinearMap.mul_apply'] at hy
    linarith

/-- On any subset `I ⊆ ℝ` containing `x`, `HasSubgradientWithinOn r I x g` coincides with
membership in `TauCeti.subdifferential` of the indicator-extended function equal to `r` on `I` and
`⊤` outside `I`. -/
theorem hasSubgradientWithinOn_iff_mem_subdifferential_ite {r : ℝ → ℝ} {I : Set ℝ}
    [DecidablePred (· ∈ I)] {x g : ℝ} (hx : x ∈ I) :
    HasSubgradientWithinOn r I x g ↔
      g ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
        (fun z ↦ if z ∈ I then (r z : EReal) else ⊤) x := by
  rw [hasSubgradientWithinOn_iff, TauCeti.mem_subdifferential_ite_iff (LinearMap.mul ℝ ℝ) hx]
  constructor <;> intro h y hy <;> have h1 := h y hy <;>
    simp only [LinearMap.mul_apply'] at h1 ⊢ <;> linarith

/-- Generalized Chung's Lemma (subgradient form): if `a_{k+1} ≤ (1 - 1 / s(b_k)) a_k + 1 / t(b_k)`
for `k < K`, `b_k ∈ I` for `k ≤ K` with `1 ≤ s` and `0 < t` on `I`, `g_k` is a subgradient of
`r = s / t` within `I` at `b_k`, and `lam` is positive and non-decreasing on `[0, K]` satisfying
`-1 + 1 / lam(k + 1) ≤ (b_{k+1} - b_k) * g_k * t(b_k)`, then
`a_{k+1} ≤ lam(k + 1) * r(b_{k+1}) + (a_0 - lam(0) * r(b_0)) * ∏_{i=0}^k (1 - 1 / s(b_i))`
for all `k < K`. -/
theorem generalized_chung_subgradient {a b : ℕ → ℝ} {s t : ℝ → ℝ} {I : Set ℝ} {K : ℕ}
    {lam g : ℕ → ℝ}
    (hrec : ∀ k < K, a (k + 1) ≤ (1 - 1 / s (b k)) * a k + 1 / t (b k))
    (hb : ∀ k ≤ K, b k ∈ I)
    (hs : ∀ x ∈ I, 1 ≤ s x)
    (ht : ∀ x ∈ I, 0 < t x)
    (hsub : ∀ k < K, HasSubgradientWithinOn (fun x ↦ s x / t x) I (b k) (g k))
    (hlam_pos : ∀ k ≤ K, 0 < lam k)
    (hlam_mono : MonotoneOn lam (Set.Iic K))
    (hcond : ∀ k < K, -1 + 1 / lam (k + 1) ≤ (b (k + 1) - b k) * g k * t (b k)) :
    ∀ k < K,
      a (k + 1) ≤
        lam (k + 1) * (s (b (k + 1)) / t (b (k + 1))) +
          (a 0 - lam 0 * (s (b 0) / t (b 0))) *
            ∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i)) := by
  let r : ℝ → ℝ := fun x ↦ s x / t x
  have hind : ∀ n ≤ K,
      a n - lam n * r (b n) ≤
        (a 0 - lam 0 * r (b 0)) * ∏ i ∈ Finset.range n, (1 - 1 / s (b i)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hnK
      have hn : n < K := Nat.lt_of_succ_le hnK
      have hbn : b n ∈ I := hb n hn.le
      have hsn : 1 ≤ s (b n) := hs (b n) hbn
      have hsn_pos : 0 < s (b n) := by linarith
      have htn_pos : 0 < t (b n) := ht (b n) hbn
      have hrn_pos : 0 < r (b n) := div_pos hsn_pos htn_pos
      have hlam_succ_pos : 0 < lam (n + 1) := hlam_pos (n + 1) hnK
      have hlam_le : lam n ≤ lam (n + 1) := hlam_mono hn.le hnK (Nat.le_succ n)
      have hsg : r (b n) + g n * (b (n + 1) - b n) ≤ r (b (n + 1)) :=
        hsub n hn (b (n + 1)) (hb (n + 1) hnK)
      have hsg_eq : r (b n) + g n * (b (n + 1) - b n) =
          r (b n) * (1 + ((b (n + 1) - b n) * g n * t (b n)) / s (b n)) := by
        dsimp [r]
        have hs0 : s (b n) ≠ 0 := hsn_pos.ne'
        have ht0 : t (b n) ≠ 0 := htn_pos.ne'
        field_simp
      have hdiv_cond := div_le_div_of_nonneg_right (hcond n hn) hsn_pos.le
      have hr_succ_ge : r (b n) * (1 + (-1 + 1 / lam (n + 1)) / s (b n)) ≤ r (b (n + 1)) := by
        calc
          r (b n) * (1 + (-1 + 1 / lam (n + 1)) / s (b n)) ≤
              r (b n) * (1 + ((b (n + 1) - b n) * g n * t (b n)) / s (b n)) :=
            mul_le_mul_of_nonneg_left (by linarith) hrn_pos.le
          _ ≤ r (b (n + 1)) := by linarith
      have hlam_r : (1 - 1 / s (b n)) * (lam n * r (b n)) + 1 / t (b n) ≤
          lam (n + 1) * r (b (n + 1)) := by
        calc
          (1 - 1 / s (b n)) * (lam n * r (b n)) + 1 / t (b n) =
              r (b n) * ((lam n * (s (b n) - 1) + 1) / s (b n)) := by
            dsimp [r]
            have hs0 : s (b n) ≠ 0 := hsn_pos.ne'
            have ht0 : t (b n) ≠ 0 := htn_pos.ne'
            field_simp
          _ ≤ r (b n) * ((lam (n + 1) * (s (b n) - 1) + 1) / s (b n)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (by nlinarith) hsn_pos.le) hrn_pos.le
          _ = lam (n + 1) * (r (b n) * (1 + (-1 + 1 / lam (n + 1)) / s (b n))) := by
            have hs0 : s (b n) ≠ 0 := hsn_pos.ne'
            have hl0 : lam (n + 1) ≠ 0 := hlam_succ_pos.ne'
            field_simp; ring
          _ ≤ lam (n + 1) * r (b (n + 1)) :=
            mul_le_mul_of_nonneg_left hr_succ_ge hlam_succ_pos.le
      have h1s_nonneg : 0 ≤ 1 - 1 / s (b n) := by
        have : 1 / s (b n) ≤ 1 := (div_le_one hsn_pos).mpr hsn
        linarith
      calc
        a (n + 1) - lam (n + 1) * r (b (n + 1)) ≤
            ((1 - 1 / s (b n)) * a n + 1 / t (b n)) -
              ((1 - 1 / s (b n)) * (lam n * r (b n)) + 1 / t (b n)) :=
          sub_le_sub (hrec n hn) hlam_r
        _ = (1 - 1 / s (b n)) * (a n - lam n * r (b n)) := by ring
        _ ≤ (1 - 1 / s (b n)) *
            ((a 0 - lam 0 * r (b 0)) * ∏ i ∈ Finset.range n, (1 - 1 / s (b i))) :=
          mul_le_mul_of_nonneg_left (ih hn.le) h1s_nonneg
        _ = (a 0 - lam 0 * r (b 0)) * ∏ i ∈ Finset.range (n + 1), (1 - 1 / s (b i)) := by
          rw [Finset.prod_range_succ]; ring
  intro k hk
  linarith [hind (k + 1) (Nat.succ_le_of_lt hk)]

/-- Generalized Chung's Lemma (derivative form via `HasDerivWithinAt`): if `r = s / t` is convex on
`I` with derivative `r'` within `I`, and
`-1 + 1 / lam(k + 1) ≤ (b_{k+1} - b_k) * (r'(b_k) * t(b_k))` for all `k < K`, then the Generalized
Chung bound holds for all `k < K`. -/
theorem generalized_chung_deriv {a b : ℕ → ℝ} {s t r' : ℝ → ℝ} {I : Set ℝ} {K : ℕ}
    {lam : ℕ → ℝ}
    (hrec : ∀ k < K, a (k + 1) ≤ (1 - 1 / s (b k)) * a k + 1 / t (b k))
    (hb : ∀ k ≤ K, b k ∈ I)
    (hs : ∀ x ∈ I, 1 ≤ s x)
    (ht : ∀ x ∈ I, 0 < t x)
    (hr_conv : ConvexOn ℝ I (fun x ↦ s x / t x))
    (hr_deriv : ∀ x ∈ I, HasDerivWithinAt (fun z ↦ s z / t z) (r' x) I x)
    (hlam_pos : ∀ k ≤ K, 0 < lam k)
    (hlam_mono : MonotoneOn lam (Set.Iic K))
    (hcond : ∀ k < K, -1 + 1 / lam (k + 1) ≤ (b (k + 1) - b k) * (r' (b k) * t (b k))) :
    ∀ k < K,
      a (k + 1) ≤
        lam (k + 1) * (s (b (k + 1)) / t (b (k + 1))) +
          (a 0 - lam 0 * (s (b 0) / t (b 0))) *
            ∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i)) := by
  refine generalized_chung_subgradient hrec hb hs ht (g := fun k ↦ r' (b k)) ?_
    hlam_pos hlam_mono ?_
  · intro k hk
    exact hasSubgradientWithinOn_of_hasDerivWithinAt hr_conv (hb k hk.le)
      (hr_deriv (b k) (hb k hk.le))
  · intro k hk
    simpa [mul_assoc] using hcond k hk

/-- Generalized Chung's Lemma (derivative form via `DifferentiableOn` and `derivWithin`). -/
theorem generalized_chung_derivWithin {a b : ℕ → ℝ} {s t : ℝ → ℝ} {I : Set ℝ} {K : ℕ}
    {lam : ℕ → ℝ}
    (hrec : ∀ k < K, a (k + 1) ≤ (1 - 1 / s (b k)) * a k + 1 / t (b k))
    (hb : ∀ k ≤ K, b k ∈ I)
    (hs : ∀ x ∈ I, 1 ≤ s x)
    (ht : ∀ x ∈ I, 0 < t x)
    (hr_conv : ConvexOn ℝ I (fun x ↦ s x / t x))
    (hr_diff : DifferentiableOn ℝ (fun x ↦ s x / t x) I)
    (hlam_pos : ∀ k ≤ K, 0 < lam k)
    (hlam_mono : MonotoneOn lam (Set.Iic K))
    (hcond : ∀ k < K,
      -1 + 1 / lam (k + 1) ≤
        (b (k + 1) - b k) * (derivWithin (fun x ↦ s x / t x) I (b k) * t (b k))) :
    ∀ k < K,
      a (k + 1) ≤
        lam (k + 1) * (s (b (k + 1)) / t (b (k + 1))) +
          (a 0 - lam 0 * (s (b 0) / t (b 0))) *
            ∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i)) :=
  generalized_chung_deriv hrec hb hs ht hr_conv
    (fun x hx ↦ (hr_diff x hx).hasDerivWithinAt) hlam_pos hlam_mono hcond

/-- Generalized Chung's Lemma (combined disjunctive statement): under either the subgradient
condition or the differentiability condition on `I`, the non-asymptotic rate decomposition holds
for all `k < K`. -/
theorem generalized_chung {a b : ℕ → ℝ} {s t : ℝ → ℝ} {I : Set ℝ} {K : ℕ} {lam : ℕ → ℝ}
    (hrec : ∀ k < K, a (k + 1) ≤ (1 - 1 / s (b k)) * a k + 1 / t (b k))
    (hb : ∀ k ≤ K, b k ∈ I)
    (hs : ∀ x ∈ I, 1 ≤ s x)
    (ht : ∀ x ∈ I, 0 < t x)
    (hr_conv : ConvexOn ℝ I (fun x ↦ s x / t x))
    (hlam_pos : ∀ k ≤ K, 0 < lam k)
    (hlam_mono : MonotoneOn lam (Set.Iic K))
    (hcond :
      (∃ g : ℕ → ℝ,
        (∀ k < K, HasSubgradientWithinOn (fun x ↦ s x / t x) I (b k) (g k)) ∧
          ∀ k < K, -1 + 1 / lam (k + 1) ≤ (b (k + 1) - b k) * g k * t (b k)) ∨
      (DifferentiableOn ℝ (fun x ↦ s x / t x) I ∧
        ∀ k < K,
          -1 + 1 / lam (k + 1) ≤
            (b (k + 1) - b k) * (derivWithin (fun x ↦ s x / t x) I (b k) * t (b k)))) :
    ∀ k < K,
      a (k + 1) ≤
        lam (k + 1) * (s (b (k + 1)) / t (b (k + 1))) +
          (a 0 - lam 0 * (s (b 0) / t (b 0))) *
            ∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i)) := by
  rcases hcond with ⟨g, hsub, hg⟩ | ⟨hr_diff, hderiv⟩
  · exact generalized_chung_subgradient hrec hb hs ht hsub hlam_pos hlam_mono hg
  · exact generalized_chung_derivWithin hrec hb hs ht hr_conv hr_diff hlam_pos hlam_mono hderiv

/-! ### Constant-Step Example and Cosine Reparameterization Remark -/

/-- Constant-step recursion bound derived directly from `generalized_chung`: if `0 < α < 1`,
`0 < β`, and `a_{k+1} ≤ (1 - α) * a_k + β` for all `k`, then
`a_k ≤ β / α + (1 - α)^k * (a_0 - β / α)` for all `k`. -/
theorem chung_const_step {a : ℕ → ℝ} {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hrec : ∀ k, a (k + 1) ≤ (1 - α) * a k + β) :
    ∀ k, a k ≤ β / α + (1 - α) ^ k * (a 0 - β / α) := by
  intro k
  cases k with
  | zero => simp
  | succ k =>
    have hgc := generalized_chung
      (a := a) (b := fun j ↦ (j : ℝ)) (s := fun _ ↦ 1 / α) (t := fun _ ↦ 1 / β)
      (I := Set.univ) (K := k + 1) (lam := fun _ ↦ 1)
      (fun j _ ↦ by
        rw [show 1 - 1 / (1 / α) = 1 - α by field_simp, one_div_one_div]
        exact hrec j)
      (fun _ _ ↦ Set.mem_univ _)
      (fun _ _ ↦ (one_le_div hα0).mpr hα1.le)
      (fun _ _ ↦ one_div_pos.mpr hβ)
      (convexOn_const _ convex_univ)
      (fun _ _ ↦ zero_lt_one)
      monotoneOn_const
      (Or.inr ⟨differentiableOn_const _, fun _ _ ↦ by simp⟩)
      k (Nat.lt_succ_self k)
    rw [show (1 / α) / (1 / β) = β / α by field_simp,
      show 1 - 1 / (1 / α) = 1 - α by field_simp,
      Finset.prod_const, Finset.card_range] at hgc
    linarith

/-- Reparameterizing `1 + \cos(k\pi / K)` via `b_k = 1 + \cos(k\pi / K)` and the identity rate
function `r(x) = x` yields a convex rate mapping on `ℝ` evaluating to `1 + \cos(k\pi / K)`. -/
theorem cosine_reparam_convexOn (K : ℕ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ x) ∧
      ∀ k : ℕ, (fun x : ℝ ↦ x) (1 + Real.cos ((k : ℝ) * Real.pi / K)) =
        1 + Real.cos ((k : ℝ) * Real.pi / K) :=
  ⟨convexOn_id convex_univ, fun _ ↦ rfl⟩

/-- The direct parameterization `x ↦ 1 + \cos(x\pi / K)` fails to be convex on `[0, K]` for every
`1 ≤ K`. -/
theorem not_convexOn_one_add_cos_Icc {K : ℕ} (hK : 1 ≤ K) :
    ¬ ConvexOn ℝ (Set.Icc 0 (K : ℝ)) (fun x : ℝ ↦ 1 + Real.cos (x * Real.pi / K)) := by
  intro hconv
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  have hx : (0 : ℝ) ∈ Set.Icc 0 (K : ℝ) := ⟨le_rfl, hKpos.le⟩
  have hy : (K : ℝ) / 2 ∈ Set.Icc 0 (K : ℝ) := ⟨by positivity, by linarith⟩
  have hmid := @hconv.2 0 hx ((K : ℝ) / 2) hy (1 / 2) (1 / 2)
    (by positivity) (by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, zero_mul, zero_div] at hmid
  rw [show (1 / 2 : ℝ) * ((K : ℝ) / 2) * Real.pi / K = Real.pi / 4 by field_simp; ring,
    show ((K : ℝ) / 2) * Real.pi / K = Real.pi / 2 by field_simp,
    Real.cos_zero, Real.cos_pi_div_two, Real.cos_pi_div_four] at hmid
  have hsqrt : (1 : ℝ) < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  linarith

/-! ### Non-Asymptotic Polynomial Chung's Lemma and Complement -/

private lemma convexOn_rpow_neg_Ioi {q : ℝ} (hq : 0 ≤ q) :
    ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x ^ (-q)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcomb : 0 < a * x + b * y := convex_Ioi (0 : ℝ) hx hy ha hb hab
  rw [Real.rpow_def_of_pos hcomb, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy]
  calc
    Real.exp (Real.log (a * x + b * y) * -q) ≤
        Real.exp ((a * Real.log x + b * Real.log y) * -q) := by
      apply Real.exp_le_exp.mpr
      have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
      simp only [smul_eq_mul] at hlog
      nlinarith
    _ = Real.exp (a * (Real.log x * -q) + b * (Real.log y * -q)) := by ring_nf
    _ ≤ a * Real.exp (Real.log x * -q) + b * Real.exp (Real.log y * -q) :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma power_law_chung_exp_sum {a : ℕ → ℝ} {c d q ν γ lam : ℝ} {k : ℕ}
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hq : 0 < q) (hc : 0 < c) (hd : 0 < d)
    (hγ1 : c ^ (1 / ν) ≤ γ) (hlam_pos : 0 < lam)
    (hlam_cond : -1 + 1 / lam ≤ -(q / c) * γ ^ (ν - 1))
    (hrec : ∀ i ≤ k,
      a (i + 1) ≤ (1 - c / ((i : ℝ) + γ) ^ ν) * a i + d / ((i : ℝ) + γ) ^ (ν + q)) :
    a (k + 1) ≤
      lam * d / c * ((k : ℝ) + 1 + γ) ^ (-q) +
        max (a 0 - lam * d / (c * γ ^ q)) 0 *
          Real.exp (-c * ∑ i ∈ Finset.range (k + 1), ((i : ℝ) + γ) ^ (-ν)) := by
  have hc_rpow_pos : 0 < c ^ (1 / ν) := Real.rpow_pos_of_pos hc _
  have hγ_pos : 0 < γ := hc_rpow_pos.trans_le hγ1
  let I : Set ℝ := Set.Ici (c ^ (1 / ν))
  let s : ℝ → ℝ := fun x ↦ x ^ ν / c
  let t : ℝ → ℝ := fun x ↦ x ^ (ν + q) / d
  let b : ℕ → ℝ := fun j ↦ (j : ℝ) + γ
  have hI_pos : ∀ x ∈ I, 0 < x := fun x hx ↦ hc_rpow_pos.trans_le hx
  have hr_eq : Set.EqOn (fun x ↦ (d / c) * x ^ (-q)) (fun x ↦ s x / t x) I := by
    intro x hx
    have hx_pos : 0 < x := hI_pos x hx
    dsimp [s, t]
    have hxpow : x ^ ν / x ^ (ν + q) = x ^ (-q) := by
      rw [← Real.rpow_sub hx_pos]; congr 1; ring
    have hc0 : c ≠ 0 := hc.ne'
    have hd0 : d ≠ 0 := hd.ne'
    have hxp0 : x ^ (ν + q) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    rw [← hxpow]
    field_simp
  have hr_conv : ConvexOn ℝ I (fun x ↦ s x / t x) :=
    (((convexOn_rpow_neg_Ioi hq.le).smul (div_nonneg hd.le hc.le)).subset hI_pos
      (convex_Ici _)).congr hr_eq
  have hr_deriv : ∀ x ∈ I,
      HasDerivWithinAt (fun z ↦ s z / t z) ((d / c) * (-q * x ^ (-q - 1))) I x := by
    intro x hx
    have hx_pos : 0 < x := hI_pos x hx
    have hd1 : HasDerivAt (fun z : ℝ ↦ (d / c) * z ^ (-q))
        ((d / c) * (-q * x ^ (-q - 1))) x := by
      simpa using (Real.hasDerivAt_rpow_const (p := -q) (Or.inl hx_pos.ne')).const_mul (d / c)
    exact hd1.hasDerivWithinAt.congr (fun y hy ↦ (hr_eq hy).symm) (hr_eq hx).symm
  have hb_mem : ∀ j ≤ k + 1, b j ∈ I := fun j _ ↦ by
    change c ^ (1 / ν) ≤ (j : ℝ) + γ
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hs_ge1 : ∀ x ∈ I, 1 ≤ s x := by
    intro x hx
    dsimp [s]
    rw [one_le_div hc]
    have h := Real.rpow_le_rpow hc_rpow_pos.le hx hν0.le
    rwa [← Real.rpow_mul hc.le, one_div_mul_cancel hν0.ne', Real.rpow_one] at h
  have ht_pos : ∀ x ∈ I, 0 < t x := fun x hx ↦
    div_pos (Real.rpow_pos_of_pos (hI_pos x hx) _) hd
  have hgc := generalized_chung_deriv
    (a := a) (b := b) (s := s) (t := t)
    (r' := fun x ↦ (d / c) * (-q * x ^ (-q - 1))) (I := I) (K := k + 1) (lam := fun _ ↦ lam)
    (fun i hi ↦ by
      have hi' : i ≤ k := Nat.lt_succ_iff.mp hi
      rw [show 1 / s (b i) = c / ((i : ℝ) + γ) ^ ν by dsimp [s, b]; rw [one_div_div],
        show 1 / t (b i) = d / ((i : ℝ) + γ) ^ (ν + q) by dsimp [t, b]; rw [one_div_div]]
      exact hrec i hi')
    hb_mem hs_ge1 ht_pos hr_conv hr_deriv
    (fun _ _ ↦ hlam_pos) monotoneOn_const
    (fun i hi ↦ by
      have hbi_pos : 0 < b i := hI_pos (b i) (hb_mem i hi.le)
      have hstep : b (i + 1) - b i = 1 := by dsimp [b]; push_cast; ring
      have hu_eq : (d / c) * (-q * (b i) ^ (-q - 1)) * t (b i) =
          -(q / c) * (b i) ^ (ν - 1) := by
        dsimp [t]
        have hd0 : d ≠ 0 := hd.ne'
        calc
          (d / c) * (-q * (b i) ^ (-q - 1)) * ((b i) ^ (ν + q) / d) =
              -(q / c) * ((b i) ^ (-q - 1) * (b i) ^ (ν + q)) := by field_simp
          _ = -(q / c) * (b i) ^ (ν - 1) := by
            rw [← Real.rpow_add hbi_pos]; congr 2; ring
      rw [hstep, one_mul, hu_eq]
      have hbi_ge : γ ≤ b i := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) i]
      have hpow_le : (b i) ^ (ν - 1) ≤ γ ^ (ν - 1) :=
        Real.rpow_le_rpow_of_nonpos hγ_pos hbi_ge (by linarith)
      have hqc_nonneg : 0 ≤ q / c := div_nonneg hq.le hc.le
      nlinarith)
    k (Nat.lt_succ_self k)
  have hr_k1 : s (b (k + 1)) / t (b (k + 1)) = (d / c) * ((k : ℝ) + 1 + γ) ^ (-q) := by
    have heq : s (b (k + 1)) / t (b (k + 1)) = (d / c) * (b (k + 1)) ^ (-q) :=
      (hr_eq (hb_mem (k + 1) le_rfl)).symm
    rw [heq]; dsimp [b]; push_cast; ring_nf
  have hr_0 : lam * (s (b 0) / t (b 0)) = lam * d / (c * γ ^ q) := by
    have heq : s (b 0) / t (b 0) = (d / c) * (b 0) ^ (-q) :=
      (hr_eq (hb_mem 0 (Nat.zero_le _))).symm
    rw [heq, show b 0 = γ by simp [b], Real.rpow_neg hγ_pos.le]
    ring
  rw [hr_k1, hr_0] at hgc
  have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i)) := by
    refine Finset.prod_nonneg fun i hi ↦ ?_
    have h1 : 1 ≤ s (b i) := hs_ge1 (b i) (hb_mem i (Finset.mem_range.mp hi).le)
    have hpos : 0 < s (b i) := by linarith
    have : 1 / s (b i) ≤ 1 := (div_le_one hpos).mpr h1
    linarith
  have hexp1 : ∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i)) ≤
      Real.exp (-c * ∑ i ∈ Finset.range (k + 1), ((i : ℝ) + γ) ^ (-ν)) := by
    have hp := tech_prod_one_add_le_exp_sum (Finset.range (k + 1))
      (x := fun i ↦ -(1 / s (b i))) (fun i hi ↦ by
        have h1 : 1 ≤ s (b i) := hs_ge1 (b i) (hb_mem i (Finset.mem_range.mp hi).le)
        have hpos : 0 < s (b i) := by linarith
        have : 1 / s (b i) ≤ 1 := (div_le_one hpos).mpr h1
        linarith)
    have hsum_eq : ∑ i ∈ Finset.range (k + 1), -(1 / s (b i)) =
        -c * ∑ i ∈ Finset.range (k + 1), ((i : ℝ) + γ) ^ (-ν) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [s, b]
      rw [one_div_div, Real.rpow_neg (by positivity)]
      ring
    have hprod_eq : (∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i))) =
        ∏ i ∈ Finset.range (k + 1), (1 + -(1 / s (b i))) := by
      simp only [sub_eq_add_neg]
    rw [hprod_eq, ← hsum_eq]
    exact hp
  calc
    a (k + 1) ≤ lam * ((d / c) * ((k : ℝ) + 1 + γ) ^ (-q)) +
        (a 0 - lam * d / (c * γ ^ q)) * ∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i)) := hgc
    _ ≤ lam * d / c * ((k : ℝ) + 1 + γ) ^ (-q) +
        max (a 0 - lam * d / (c * γ ^ q)) 0 * ∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i)) := by
      have hmax := mul_le_mul_of_nonneg_right (le_max_left (a 0 - lam * d / (c * γ ^ q)) 0)
        hprod_nonneg
      linarith [show lam * ((d / c) * ((k : ℝ) + 1 + γ) ^ (-q)) =
        lam * d / c * ((k : ℝ) + 1 + γ) ^ (-q) by ring]
    _ ≤ lam * d / c * ((k : ℝ) + 1 + γ) ^ (-q) +
        max (a 0 - lam * d / (c * γ ^ q)) 0 *
          Real.exp (-c * ∑ i ∈ Finset.range (k + 1), ((i : ℝ) + γ) ^ (-ν)) := by
      gcongr

/-- Non-asymptotic Chung's Lemma in the sublinear step-size regime `0 < ν < 1`: for any sequence
`a : ℕ → ℝ` satisfying `a_{i+1} ≤ (1 - c / (i + γ)^ν) * a_i + d / (i + γ)^{ν + q}` up to index `k`,
with `q, c, d > 0`, `c^{1/ν} ≤ γ`, and `(q / c)^{1/(1-ν)} < γ`, we obtain an explicit `O(k^{-q})`
leading rate plus stretched-exponential initial-condition decay. -/
theorem non_asymptotic_chung_sublinear {a : ℕ → ℝ} {c d q ν γ : ℝ} {k : ℕ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (hq : 0 < q) (hc : 0 < c) (hd : 0 < d)
    (hγ1 : c ^ (1 / ν) ≤ γ) (hγ2 : (q / c) ^ (1 / (1 - ν)) < γ)
    (hrec : ∀ i ≤ k,
      a (i + 1) ≤ (1 - c / ((i : ℝ) + γ) ^ ν) * a i + d / ((i : ℝ) + γ) ^ (ν + q)) :
    let lam := c * γ ^ (1 - ν) / (c * γ ^ (1 - ν) - q)
    a (k + 1) ≤
      lam * d / c * ((k : ℝ) + 1 + γ) ^ (-q) +
        max (a 0 - lam * d / (c * γ ^ q)) 0 *
          Real.exp (c * γ ^ (1 - ν) / (1 - ν)) *
          Real.exp (-(c * ((k : ℝ) + 1 + γ) ^ (1 - ν) / (1 - ν))) := by
  intro lam
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν1
  have hγ_pos : 0 < γ := (Real.rpow_pos_of_pos hc _).trans_le hγ1
  have hqc_lt : q / c < γ ^ (1 - ν) := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg (div_nonneg hq.le hc.le) _) hγ2 h1ν
    rwa [← Real.rpow_mul (div_nonneg hq.le hc.le),
      one_div_mul_cancel h1ν.ne', Real.rpow_one] at h
  have hdenom_pos : 0 < c * γ ^ (1 - ν) - q := by
    linarith [(div_lt_iff₀ hc).mp hqc_lt]
  have hlam_pos : 0 < lam := div_pos (mul_pos hc (Real.rpow_pos_of_pos hγ_pos _)) hdenom_pos
  have hlam_id : -1 + 1 / lam ≤ -(q / c) * γ ^ (ν - 1) := by
    apply le_of_eq
    dsimp [lam]
    have hc0 : c ≠ 0 := hc.ne'
    have hg0 : γ ^ (1 - ν) ≠ 0 := (Real.rpow_pos_of_pos hγ_pos _).ne'
    rw [show ν - 1 = -(1 - ν) by ring, Real.rpow_neg hγ_pos.le]
    field_simp; ring
  have hstep := power_law_chung_exp_sum hν0 hν1.le hq hc hd hγ1 hlam_pos hlam_id hrec
  let f : ℝ → ℝ := fun x ↦ (x + γ) ^ (-ν)
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const) fun x hx ↦ Or.inl (by
      have : 0 ≤ x := hx; linarith)
  have hf_anti : AntitoneOn f (Set.Ici 0) := fun x hx y _ hxy ↦
    Real.rpow_le_rpow_of_nonpos (by have : 0 ≤ x := hx; linarith) (by linarith) (by linarith)
  have hint_le := (integral_test_range hf_cont hf_anti le_rfl k).1
  have hftc : ∫ x in (0 : ℝ)..(k + 1 : ℝ), f x =
      (((k : ℝ) + 1 + γ) ^ (1 - ν) - γ ^ (1 - ν)) / (1 - ν) := by
    have hdF : ∀ x ∈ Set.uIcc (0 : ℝ) (k + 1 : ℝ),
        HasDerivAt (fun z : ℝ ↦ (z + γ) ^ (1 - ν) / (1 - ν)) (f x) x := by
      intro x hx
      rw [Set.uIcc_of_le (by positivity)] at hx
      have hxpos : 0 < x + γ := by linarith [hx.1]
      refine (((hasDerivAt_id x).add_const γ).rpow_const
        (p := 1 - ν) (Or.inl hxpos.ne')).div_const (1 - ν) |>.congr_deriv ?_
      dsimp [f]
      rw [one_mul, mul_div_cancel_left₀ _ h1ν.ne']
      congr 1; ring
    have hintF : IntervalIntegrable f MeasureTheory.volume (0 : ℝ) (k + 1 : ℝ) :=
      (hf_cont.mono (by rw [Set.uIcc_of_le (by positivity)]; exact fun x hx ↦ hx.1)
        ).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF hintF]
    simp [sub_div]
  rw [hftc] at hint_le
  have hexp_le : Real.exp (-c * ∑ i ∈ Finset.range (k + 1), f i) ≤
      Real.exp (c * γ ^ (1 - ν) / (1 - ν)) *
        Real.exp (-(c * ((k : ℝ) + 1 + γ) ^ (1 - ν) / (1 - ν))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hrew : c * γ ^ (1 - ν) / (1 - ν) + -(c * ((k : ℝ) + 1 + γ) ^ (1 - ν) / (1 - ν)) =
        -c * ((((k : ℝ) + 1 + γ) ^ (1 - ν) - γ ^ (1 - ν)) / (1 - ν)) := by ring
    rw [hrew]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hexp_le (le_max_right (a 0 - lam * d / (c * γ ^ q)) 0)
  rw [← mul_assoc] at hmul
  linarith

/-- Non-asymptotic Chung's Lemma in the linear step-size regime `ν = 1` with `q < c`: for any
sequence `a : ℕ → ℝ` satisfying `a_{i+1} ≤ (1 - c / (i + γ)) * a_i + d / (i + γ)^{1 + q}` up to
index `k`, with `0 < q < c`, `0 < d`, and `c ≤ γ`, we have
`a_{k+1} ≤ (d / (c - q)) * (k + 1 + γ)^{-q}`
`  + γ^c * max(a_0 - d / ((c - q) * γ^q), 0) * (k + 1 + γ)^{-c}`. -/
theorem non_asymptotic_chung_linear {a : ℕ → ℝ} {c d q γ : ℝ} {k : ℕ}
    (hq : 0 < q) (hcq : q < c) (hd : 0 < d) (hγ : c ≤ γ)
    (hrec : ∀ i ≤ k, a (i + 1) ≤ (1 - c / ((i : ℝ) + γ)) * a i + d / ((i : ℝ) + γ) ^ (1 + q)) :
    a (k + 1) ≤
      d / (c - q) * ((k : ℝ) + 1 + γ) ^ (-q) +
        γ ^ c * max (a 0 - d / ((c - q) * γ ^ q)) 0 * ((k : ℝ) + 1 + γ) ^ (-c) := by
  have hc : 0 < c := hq.trans hcq
  have hsub_pos : 0 < c - q := sub_pos.mpr hcq
  have hγ_pos : 0 < γ := hc.trans_le hγ
  let lam : ℝ := c / (c - q)
  have hstep := power_law_chung_exp_sum (a := a) (c := c) (d := d) (q := q) (ν := 1)
    (γ := γ) (lam := lam) (k := k) zero_lt_one le_rfl hq hc hd
    (by simpa using hγ) (div_pos hc hsub_pos)
    (by
      apply le_of_eq
      dsimp [lam]
      have hc0 : c ≠ 0 := hc.ne'
      rw [sub_self, Real.rpow_zero, mul_one]
      field_simp; ring)
    (fun i hi ↦ by simpa [Real.rpow_one] using hrec i hi)
  have hlam_d : lam * d / c = d / (c - q) := by
    dsimp [lam]; have hc0 : c ≠ 0 := hc.ne'; field_simp
  have hlam_0 : lam * d / (c * γ ^ q) = d / ((c - q) * γ ^ q) := by
    dsimp [lam]; have hc0 : c ≠ 0 := hc.ne'; field_simp
  rw [hlam_d, hlam_0] at hstep
  let f : ℝ → ℝ := fun x ↦ (x + γ) ^ (-1 : ℝ)
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const) fun x hx ↦ Or.inl (by
      have : 0 ≤ x := hx; linarith)
  have hf_anti : AntitoneOn f (Set.Ici 0) := fun x hx y _ hxy ↦
    Real.rpow_le_rpow_of_nonpos (by have : 0 ≤ x := hx; linarith) (by linarith) (by norm_num)
  have hint_le := (integral_test_range hf_cont hf_anti le_rfl k).1
  have hftc : ∫ x in (0 : ℝ)..(k + 1 : ℝ), f x =
      Real.log ((k : ℝ) + 1 + γ) - Real.log γ := by
    have hdF : ∀ x ∈ Set.uIcc (0 : ℝ) (k + 1 : ℝ),
        HasDerivAt (fun z : ℝ ↦ Real.log (z + γ)) (f x) x := by
      intro x hx
      rw [Set.uIcc_of_le (by positivity)] at hx
      have hxpos : 0 < x + γ := by linarith [hx.1]
      simpa [f, Real.rpow_neg_one, one_div] using ((hasDerivAt_id x).add_const γ).log hxpos.ne'
    have hintF : IntervalIntegrable f MeasureTheory.volume (0 : ℝ) (k + 1 : ℝ) :=
      (hf_cont.mono (by rw [Set.uIcc_of_le (by positivity)]; exact fun x hx ↦ hx.1)
        ).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF hintF]
    simp
  rw [hftc] at hint_le
  have hk1γ_pos : 0 < (k : ℝ) + 1 + γ := by positivity
  have hexp_le : Real.exp (-c * ∑ i ∈ Finset.range (k + 1), f i) ≤
      γ ^ c * ((k : ℝ) + 1 + γ) ^ (-c) := by
    calc
      Real.exp (-c * ∑ i ∈ Finset.range (k + 1), f i) ≤
          Real.exp (-c * (Real.log ((k : ℝ) + 1 + γ) - Real.log γ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (Real.log γ * c) * Real.exp (Real.log ((k : ℝ) + 1 + γ) * (-c)) := by
        rw [← Real.exp_add]; congr 1; ring
      _ = γ ^ c * ((k : ℝ) + 1 + γ) ^ (-c) := by
        rw [← Real.rpow_def_of_pos hγ_pos, ← Real.rpow_def_of_pos hk1γ_pos]
  have hmul := mul_le_mul_of_nonneg_left hexp_le
    (le_max_right (a 0 - d / ((c - q) * γ ^ q)) 0)
  linarith

/-- Strengthened sublinear polynomial Chung bound: when `0 < ν < 1`, `c^{1/ν} ≤ γ`, and
`((1 + ς) * q / c)^{1/(1-ν)} ≤ γ` for some `ς > 0`, the prefactor is bounded by
`(1 + ς) * d / (ς * c)` and the initial-condition decay simplifies to
`\exp(-c * (k + 1) / (k + 1 + γ)^ν)`. -/
theorem non_asymptotic_chung_complement {a : ℕ → ℝ} {c d q ν γ ς : ℝ} {k : ℕ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (hq : 0 < q) (hc : 0 < c) (hd : 0 < d) (hς : 0 < ς)
    (hγ1 : c ^ (1 / ν) ≤ γ) (hγ2 : ((1 + ς) * q / c) ^ (1 / (1 - ν)) ≤ γ)
    (hrec : ∀ i ≤ k,
      a (i + 1) ≤ (1 - c / ((i : ℝ) + γ) ^ ν) * a i + d / ((i : ℝ) + γ) ^ (ν + q)) :
    let lam := c * γ ^ (1 - ν) / (c * γ ^ (1 - ν) - q)
    a (k + 1) ≤
      (1 + ς) * d / (ς * c) * ((k : ℝ) + 1 + γ) ^ (-q) +
        max (a 0 - lam * d / (c * γ ^ q)) 0 *
          Real.exp (-(c * ((k : ℝ) + 1) / ((k : ℝ) + 1 + γ) ^ ν)) := by
  intro lam
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν1
  have hγ_pos : 0 < γ := (Real.rpow_pos_of_pos hc _).trans_le hγ1
  have hγ_strict : (q / c) ^ (1 / (1 - ν)) < γ :=
    lt_of_lt_of_le (Real.rpow_lt_rpow (div_nonneg hq.le hc.le)
      (div_lt_div_of_pos_right (by nlinarith) hc) (one_div_pos.mpr h1ν)) hγ2
  have hbase := non_asymptotic_chung_sublinear hν0 hν1 hq hc hd hγ1 hγ_strict hrec
  dsimp only at hbase
  have hqc_le : (1 + ς) * q / c ≤ γ ^ (1 - ν) := by
    have h := Real.rpow_le_rpow
      (Real.rpow_nonneg (div_nonneg (by positivity) hc.le) _) hγ2 h1ν.le
    rwa [← Real.rpow_mul (div_nonneg (by positivity) hc.le),
      one_div_mul_cancel h1ν.ne', Real.rpow_one] at h
  have hcγ_ge : (1 + ς) * q ≤ c * γ ^ (1 - ν) := by linarith [(div_le_iff₀ hc).mp hqc_le]
  have hdenom_pos : 0 < c * γ ^ (1 - ν) - q := by nlinarith
  have hlam_le : lam ≤ (1 + ς) / ς := by
    dsimp [lam]; rw [div_le_div_iff₀ hdenom_pos hς]; nlinarith
  have hk1γ_pos : 0 < (k : ℝ) + 1 + γ := by positivity
  have hconc : ConcaveOn ℝ (Set.Ici 0) (fun z : ℝ ↦ z ^ (1 - ν)) :=
    Real.concaveOn_rpow h1ν.le (by linarith)
  have hderiv : HasDerivAt (fun z : ℝ ↦ z ^ (1 - ν))
      ((1 - ν) * ((k : ℝ) + 1 + γ) ^ (-ν)) ((k : ℝ) + 1 + γ) := by
    simpa [show 1 - ν - 1 = -ν by ring] using
      Real.hasDerivAt_rpow_const (x := (k : ℝ) + 1 + γ) (p := 1 - ν) (Or.inl hk1γ_pos.ne')
  have hsl := hconc.le_slope_of_hasDerivAt (x := γ) (y := (k : ℝ) + 1 + γ)
    hγ_pos.le hk1γ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hderiv
  rw [slope_def_field, show (k : ℝ) + 1 + γ - γ = (k : ℝ) + 1 by ring,
    le_div_iff₀ (by positivity)] at hsl
  have hpow_diff : ((k : ℝ) + 1) / ((k : ℝ) + 1 + γ) ^ ν ≤
      (((k : ℝ) + 1 + γ) ^ (1 - ν) - γ ^ (1 - ν)) / (1 - ν) := by
    rw [le_div_iff₀ h1ν]
    rw [Real.rpow_neg hk1γ_pos.le] at hsl
    linarith [show (1 - ν) * (((k : ℝ) + 1 + γ) ^ ν)⁻¹ * ((k : ℝ) + 1) =
      ((k : ℝ) + 1) / ((k : ℝ) + 1 + γ) ^ ν * (1 - ν) by ring]
  have hexp_le : Real.exp (c * γ ^ (1 - ν) / (1 - ν)) *
      Real.exp (-(c * ((k : ℝ) + 1 + γ) ^ (1 - ν) / (1 - ν))) ≤
      Real.exp (-(c * ((k : ℝ) + 1) / ((k : ℝ) + 1 + γ) ^ ν)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hrew : c * γ ^ (1 - ν) / (1 - ν) + -(c * ((k : ℝ) + 1 + γ) ^ (1 - ν) / (1 - ν)) =
        -c * ((((k : ℝ) + 1 + γ) ^ (1 - ν) - γ ^ (1 - ν)) / (1 - ν)) := by ring
    have hrew2 : -(c * ((k : ℝ) + 1) / ((k : ℝ) + 1 + γ) ^ ν) =
        -c * (((k : ℝ) + 1) / ((k : ℝ) + 1 + γ) ^ ν) := by ring
    rw [hrew, hrew2]
    nlinarith
  have hterm1 : lam * d / c * ((k : ℝ) + 1 + γ) ^ (-q) ≤
      (1 + ς) * d / (ς * c) * ((k : ℝ) + 1 + γ) ^ (-q) := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlam_le (div_nonneg hd.le hc.le))
      (Real.rpow_nonneg hk1γ_pos.le (-q))
    linarith [show lam * (d / c) * ((k : ℝ) + 1 + γ) ^ (-q) =
        lam * d / c * ((k : ℝ) + 1 + γ) ^ (-q) by ring,
      show ((1 + ς) / ς) * (d / c) * ((k : ℝ) + 1 + γ) ^ (-q) =
        (1 + ς) * d / (ς * c) * ((k : ℝ) + 1 + γ) ^ (-q) by ring]
  have hterm2 : max (a 0 - lam * d / (c * γ ^ q)) 0 *
      Real.exp (c * γ ^ (1 - ν) / (1 - ν)) *
      Real.exp (-(c * ((k : ℝ) + 1 + γ) ^ (1 - ν) / (1 - ν))) ≤
      max (a 0 - lam * d / (c * γ ^ q)) 0 *
        Real.exp (-(c * ((k : ℝ) + 1) / ((k : ℝ) + 1 + γ) ^ ν)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hexp_le (le_max_right _ _)
  linarith

/-! ### Horizon-Splitting Extension Lemma and Forgetting Initial Conditions -/

/-- Extension Lemma: if `a` satisfies the recursion `a_{k+1} ≤ (1 - 1 / s(b_k)) a_k + 1 / t(b_k)`
for `k < K` with `1 ≤ s(b_k)` and `0 < t(b_k)`, and at an intermediate index `Kbar < K` (with
`k₀ ≤ Kbar`) we have `a_{Kbar+1} ≤ B + C * ∏_{i=k₀}^{Kbar} (1 - 1 / s(b_i))` while
`s(b_k) / t(b_k) ≤ B` for all `Kbar + 1 ≤ k < K`, then
`a_K ≤ B + C * ∏_{i=k₀}^{K-1} (1 - 1 / s(b_i))`. -/
theorem extension_lemma {a b : ℕ → ℝ} {s t : ℝ → ℝ} {K k₀ Kbar : ℕ} {B C : ℝ}
    (hk₀ : k₀ ≤ Kbar) (hkbar : Kbar < K)
    (hrec : ∀ k < K, a (k + 1) ≤ (1 - 1 / s (b k)) * a k + 1 / t (b k))
    (hs : ∀ k < K, 1 ≤ s (b k)) (ht : ∀ k < K, 0 < t (b k))
    (hrB : ∀ k, Kbar + 1 ≤ k → k < K → s (b k) / t (b k) ≤ B)
    (hbase : a (Kbar + 1) ≤ B + C * ∏ i ∈ Finset.Icc k₀ Kbar, (1 - 1 / s (b i))) :
    a K ≤ B + C * ∏ i ∈ Finset.Icc k₀ (K - 1), (1 - 1 / s (b i)) := by
  have hind : ∀ d : ℕ, Kbar + d < K →
      a (Kbar + d + 1) ≤ B + C * ∏ i ∈ Finset.Icc k₀ (Kbar + d), (1 - 1 / s (b i)) := by
    intro d
    induction d with
    | zero => intro _; simpa using hbase
    | succ d ih =>
      intro hdK
      let m := Kbar + d + 1
      have hm_lt : m < K := hdK
      have hm_ge : Kbar + 1 ≤ m := by dsimp [m]; omega
      have hsm : 1 ≤ s (b m) := hs m hm_lt
      have hsm_pos : 0 < s (b m) := by linarith
      have htm_pos : 0 < t (b m) := ht m hm_lt
      have h1s_nonneg : 0 ≤ 1 - 1 / s (b m) := by
        have : 1 / s (b m) ≤ 1 := (div_le_one hsm_pos).mpr hsm
        linarith
      have hinv_t : 1 / t (b m) ≤ B / s (b m) := by
        have hrb := (div_le_iff₀ htm_pos).mp (hrB m hm_ge hm_lt)
        rw [div_le_div_iff₀ htm_pos hsm_pos]; linarith
      have hprod_split : ∏ i ∈ Finset.Icc k₀ (Kbar + (d + 1)), (1 - 1 / s (b i)) =
          (∏ i ∈ Finset.Icc k₀ (Kbar + d), (1 - 1 / s (b i))) * (1 - 1 / s (b m)) := by
        rw [show Kbar + (d + 1) = (Kbar + d) + 1 by omega, Finset.prod_Icc_succ_top (by omega)]
      calc
        a (Kbar + (d + 1) + 1) = a (m + 1) := by dsimp [m]; ring_nf
        _ ≤ (1 - 1 / s (b m)) * a m + 1 / t (b m) := hrec m hm_lt
        _ ≤ (1 - 1 / s (b m)) *
            (B + C * ∏ i ∈ Finset.Icc k₀ (Kbar + d), (1 - 1 / s (b i))) + B / s (b m) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) h1s_nonneg) hinv_t
        _ = B + C * ((∏ i ∈ Finset.Icc k₀ (Kbar + d), (1 - 1 / s (b i))) *
            (1 - 1 / s (b m))) := by
          have hs0 : s (b m) ≠ 0 := hsm_pos.ne'
          field_simp; ring
        _ = B + C * ∏ i ∈ Finset.Icc k₀ (Kbar + (d + 1)), (1 - 1 / s (b i)) := by
          rw [hprod_split]
  have h := hind (K - 1 - Kbar) (by omega)
  rwa [show Kbar + (K - 1 - Kbar) + 1 = K by omega,
    show Kbar + (K - 1 - Kbar) = K - 1 by omega] at h

/-- Specialization of `extension_lemma` with `k₀ = 0` written using `Finset.range`. -/
theorem extension_lemma_range {a b : ℕ → ℝ} {s t : ℝ → ℝ} {K Kbar : ℕ} {B C : ℝ}
    (hkbar : Kbar < K)
    (hrec : ∀ k < K, a (k + 1) ≤ (1 - 1 / s (b k)) * a k + 1 / t (b k))
    (hs : ∀ k < K, 1 ≤ s (b k)) (ht : ∀ k < K, 0 < t (b k))
    (hrB : ∀ k, Kbar + 1 ≤ k → k < K → s (b k) / t (b k) ≤ B)
    (hbase : a (Kbar + 1) ≤ B + C * ∏ i ∈ Finset.range (Kbar + 1), (1 - 1 / s (b i))) :
    a K ≤ B + C * ∏ i ∈ Finset.range K, (1 - 1 / s (b i)) := by
  have hbase' : a (Kbar + 1) ≤ B + C * ∏ i ∈ Finset.Icc 0 Kbar, (1 - 1 / s (b i)) := by
    simpa [Nat.range_succ_eq_Icc_zero] using hbase
  have hext := extension_lemma (Nat.zero_le Kbar) hkbar hrec hs ht hrB hbase'
  have hrange : Finset.Icc 0 (K - 1) = Finset.range K := by
    conv_rhs => rw [show K = (K - 1) + 1 by omega, Nat.range_succ_eq_Icc_zero]
  rwa [hrange] at hext

/-- Forgetting Initial Conditions: under the hypotheses of `generalized_chung_deriv` with a
constant positive multiplier `lam > 0`, the initial-condition error decays faster than the rate
`r(b_{k+1}) = s(b_{k+1}) / t(b_{k+1})` by the factor
`∏_{i=0}^k (1 - (1 / lam) / (s(b_i) - 1 + 1 / lam))`. -/
theorem forgetting_initial_conditions {a b : ℕ → ℝ} {s t r' : ℝ → ℝ} {I : Set ℝ} {K : ℕ}
    {lam : ℝ}
    (hrec : ∀ k < K, a (k + 1) ≤ (1 - 1 / s (b k)) * a k + 1 / t (b k))
    (hb : ∀ k ≤ K, b k ∈ I)
    (hs : ∀ x ∈ I, 1 ≤ s x)
    (ht : ∀ x ∈ I, 0 < t x)
    (hr_conv : ConvexOn ℝ I (fun x ↦ s x / t x))
    (hr_deriv : ∀ x ∈ I, HasDerivWithinAt (fun z ↦ s z / t z) (r' x) I x)
    (hlam : 0 < lam)
    (hcond : ∀ k < K, -1 + 1 / lam ≤ (b (k + 1) - b k) * (r' (b k) * t (b k))) :
    ∀ k < K,
      let r : ℝ → ℝ := fun x ↦ s x / t x
      a (k + 1) ≤
        lam * r (b (k + 1)) +
          max (a 0 / r (b 0) - lam) 0 *
            (∏ i ∈ Finset.range (k + 1), (1 - (1 / lam) / (s (b i) - 1 + 1 / lam))) *
            r (b (k + 1)) := by
  intro k hk
  let r : ℝ → ℝ := fun x ↦ s x / t x
  change a (k + 1) ≤
    lam * r (b (k + 1)) +
      max (a 0 / r (b 0) - lam) 0 *
        (∏ i ∈ Finset.range (k + 1), (1 - (1 / lam) / (s (b i) - 1 + 1 / lam))) *
        r (b (k + 1))
  have hr_pos : ∀ j ≤ K, 0 < r (b j) := fun j hj ↦
    div_pos (by linarith [hs (b j) (hb j hj)]) (ht (b j) (hb j hj))
  have hgc := generalized_chung_deriv hrec hb hs ht hr_conv hr_deriv
    (lam := fun _ ↦ lam) (fun _ _ ↦ hlam) monotoneOn_const hcond k hk
  change a (k + 1) ≤ lam * r (b (k + 1)) +
    (a 0 - lam * r (b 0)) * ∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i)) at hgc
  have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i)) := by
    refine Finset.prod_nonneg fun i hi ↦ ?_
    have hi_le : i ≤ K := ((Finset.mem_range.mp hi).le).trans hk
    have h1 : 1 ≤ s (b i) := hs (b i) (hb i hi_le)
    have hpos : 0 < s (b i) := by linarith
    have : 1 / s (b i) ≤ 1 := (div_le_one hpos).mpr h1
    linarith
  have htele : ∀ m ≤ K,
      (∏ i ∈ Finset.range m, (1 - 1 / s (b i))) * r (b 0) =
        (∏ i ∈ Finset.range m, ((1 - 1 / s (b i)) * (r (b i) / r (b (i + 1))))) * r (b m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hmK
      have hrm1_ne : r (b (m + 1)) ≠ 0 := (hr_pos (m + 1) hmK).ne'
      calc
        (∏ i ∈ Finset.range (m + 1), (1 - 1 / s (b i))) * r (b 0) =
            ((∏ i ∈ Finset.range m, (1 - 1 / s (b i))) * r (b 0)) * (1 - 1 / s (b m)) := by
          rw [Finset.prod_range_succ]; ring
        _ = (∏ i ∈ Finset.range m, ((1 - 1 / s (b i)) * (r (b i) / r (b (i + 1))))) *
              r (b m) * (1 - 1 / s (b m)) := by rw [ih (Nat.le_of_succ_le hmK)]
        _ = (∏ i ∈ Finset.range (m + 1), ((1 - 1 / s (b i)) * (r (b i) / r (b (i + 1))))) *
              r (b (m + 1)) := by rw [Finset.prod_range_succ]; field_simp
  have hfactor : ∀ i ∈ Finset.range (k + 1),
      (1 - 1 / s (b i)) * (r (b i) / r (b (i + 1))) ≤
        1 - (1 / lam) / (s (b i) - 1 + 1 / lam) := by
    intro i hi
    have hi_lt : i < K := (Finset.mem_range.mp hi).trans_le hk
    have hbi : b i ∈ I := hb i hi_lt.le
    have hsi : 1 ≤ s (b i) := hs (b i) hbi
    have hsi_pos : 0 < s (b i) := by linarith
    have hti_pos : 0 < t (b i) := ht (b i) hbi
    have hsg := hasSubgradientWithinOn_of_hasDerivWithinAt hr_conv hbi (hr_deriv (b i) hbi)
      (b (i + 1)) (hb (i + 1) hi_lt)
    change r (b i) + r' (b i) * (b (i + 1) - b i) ≤ r (b (i + 1)) at hsg
    have hcond_i := div_le_div_of_nonneg_right (hcond i hi_lt) hti_pos.le
    rw [show ((b (i + 1) - b i) * (r' (b i) * t (b i))) / t (b i) =
      r' (b i) * (b (i + 1) - b i) by have ht0 : t (b i) ≠ 0 := hti_pos.ne'; field_simp] at hcond_i
    have hden_pos : 0 < s (b i) - 1 + 1 / lam := by
      have : 0 < 1 / lam := one_div_pos.mpr hlam
      linarith
    have hr1_ge : (s (b i) - 1 + 1 / lam) / t (b i) ≤ r (b (i + 1)) := by
      have hri : r (b i) + (-1 + 1 / lam) / t (b i) = (s (b i) - 1 + 1 / lam) / t (b i) := by
        dsimp [r]; have ht0 : t (b i) ≠ 0 := hti_pos.ne'; field_simp; ring
      linarith
    have hrat : r (b i) / r (b (i + 1)) ≤ s (b i) / (s (b i) - 1 + 1 / lam) := by
      calc
        r (b i) / r (b (i + 1)) ≤ r (b i) / ((s (b i) - 1 + 1 / lam) / t (b i)) :=
          div_le_div_of_nonneg_left (hr_pos i hi_lt.le).le (div_pos hden_pos hti_pos) hr1_ge
        _ = s (b i) / (s (b i) - 1 + 1 / lam) := by
          dsimp [r]; have ht0 : t (b i) ≠ 0 := hti_pos.ne'; field_simp
    have h1s_nonneg : 0 ≤ 1 - 1 / s (b i) := by
      have : 1 / s (b i) ≤ 1 := (div_le_one hsi_pos).mpr hsi
      linarith
    calc
      (1 - 1 / s (b i)) * (r (b i) / r (b (i + 1))) ≤
          (1 - 1 / s (b i)) * (s (b i) / (s (b i) - 1 + 1 / lam)) :=
        mul_le_mul_of_nonneg_left hrat h1s_nonneg
      _ = 1 - (1 / lam) / (s (b i) - 1 + 1 / lam) := by
        have hs0 : s (b i) ≠ 0 := hsi_pos.ne'
        have hd0 : s (b i) - 1 + 1 / lam ≠ 0 := hden_pos.ne'
        have hl0 : lam ≠ 0 := hlam.ne'
        field_simp; ring
  have hprod_le : ∏ i ∈ Finset.range (k + 1), ((1 - 1 / s (b i)) * (r (b i) / r (b (i + 1)))) ≤
      ∏ i ∈ Finset.range (k + 1), (1 - (1 / lam) / (s (b i) - 1 + 1 / lam)) := by
    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) hfactor
    have hi_lt : i < K := (Finset.mem_range.mp hi).trans_le hk
    have hsi : 1 ≤ s (b i) := hs (b i) (hb i hi_lt.le)
    have hsi_pos : 0 < s (b i) := by linarith
    have h1s_nonneg : 0 ≤ 1 - 1 / s (b i) := by
      have : 1 / s (b i) ≤ 1 := (div_le_one hsi_pos).mpr hsi
      linarith
    exact mul_nonneg h1s_nonneg (div_nonneg (hr_pos i hi_lt.le).le (hr_pos (i + 1) hi_lt).le)
  have hr0_pos : 0 < r (b 0) := hr_pos 0 (Nat.zero_le K)
  have hrk1_pos : 0 < r (b (k + 1)) := hr_pos (k + 1) hk
  have hinit : (a 0 - lam * r (b 0)) * ∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i)) ≤
      max (a 0 / r (b 0) - lam) 0 *
        ((∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i))) * r (b 0)) := by
    have heq : (a 0 - lam * r (b 0)) * ∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i)) =
        (a 0 / r (b 0) - lam) *
          ((∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i))) * r (b 0)) := by
      have hr0_ne : r (b 0) ≠ 0 := hr0_pos.ne'
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hprod_nonneg hr0_pos.le)
  rw [htele (k + 1) hk] at hinit
  have hprod_mul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hprod_le hrk1_pos.le)
    (le_max_right (a 0 / r (b 0) - lam) 0)
  rw [← mul_assoc] at hprod_mul
  linarith

/-- `DifferentiableOn` / `derivWithin` variant of `forgetting_initial_conditions`. -/
theorem forgetting_initial_conditions_derivWithin {a b : ℕ → ℝ} {s t : ℝ → ℝ} {I : Set ℝ}
    {K : ℕ} {lam : ℝ}
    (hrec : ∀ k < K, a (k + 1) ≤ (1 - 1 / s (b k)) * a k + 1 / t (b k))
    (hb : ∀ k ≤ K, b k ∈ I)
    (hs : ∀ x ∈ I, 1 ≤ s x)
    (ht : ∀ x ∈ I, 0 < t x)
    (hr_conv : ConvexOn ℝ I (fun x ↦ s x / t x))
    (hr_diff : DifferentiableOn ℝ (fun x ↦ s x / t x) I)
    (hlam : 0 < lam)
    (hcond : ∀ k < K,
      -1 + 1 / lam ≤
        (b (k + 1) - b k) * (derivWithin (fun x ↦ s x / t x) I (b k) * t (b k))) :
    ∀ k < K,
      let r : ℝ → ℝ := fun x ↦ s x / t x
      a (k + 1) ≤
        lam * r (b (k + 1)) +
          max (a 0 / r (b 0) - lam) 0 *
            (∏ i ∈ Finset.range (k + 1), (1 - (1 / lam) / (s (b i) - 1 + 1 / lam))) *
            r (b (k + 1)) :=
  forgetting_initial_conditions hrec hb hs ht hr_conv
    (fun x hx ↦ (hr_diff x hx).hasDerivWithinAt) hlam hcond

end Papers.arxiv_2406_05637

end
