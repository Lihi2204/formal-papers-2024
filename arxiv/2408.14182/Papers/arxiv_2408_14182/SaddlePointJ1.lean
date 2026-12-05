module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Grunwald, Grzegorz Serafin, "Explicit
   bounds for Bell numbers and their ratios", arXiv:2408.14182,
   https://arxiv.org/abs/2408.14182, DOI: https://doi.org/10.1016/j.jmaa.2025.129527. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14182.CauchyContour
public import Papers.arxiv_2408_14182.SaddlePointJ1Taylor
public import Papers.arxiv_2408_14182.SpecialSequence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Saddle-Point Bound for the Main Vertical Contour Integral $J_1$

This module formalizes the saddle-point asymptotic expansion and explicit error bound for the
vertical contour integral $J_1$ (`bellContourJ1`) relative to $E_n$ (`bellAsympE`) and the
second-order correction sequence $q_n = Q(W_0(n + 1))$ (`bellSeqQ`) from Sections 3 and 4 of
`arXiv:2408.14182`:

* For $R = W_0(n + 1) \ge 5$ and $0 < \varepsilon < 1$ with $\varepsilon^2 e^R > 5$, the normalized
  error $|J_1 / E_n - q_n|$ is bounded by the sum of a Gaussian tail term, a fourth- and
  sixth-order multivariate Taylor remainder term, and an incomplete Gamma tail term
  (`abs_re_bellContourJ1_div_bellAsympE_sub_bellSeqQ_le` and
  `norm_bellContourJ1_div_bellAsympE_sub_le`).
* At the choice $\varepsilon = \frac{3}{2} e^{-R / 4}$ for $R = W_0(n + 1) \ge 5$, this error
  satisfies $|J_1 / E_n - q_n| \le 1.55 \, e^{-2 R}$
  (`abs_re_bellContourJ1_div_bellAsympE_sub_bellSeqQ_le_opt` and
  `norm_bellContourJ1_div_bellAsympE_sub_bellSeqQ_le_opt`).

## Main declarations

* `abs_re_bellContourJ1_div_bellAsympE_sub_bellSeqQ_le`: real-part error bound for
  $\mathrm{Re}(J_1) / E_n - q_n$.
* `norm_bellContourJ1_div_bellAsympE_sub_le`: complex-norm error bound for $J_1 / E_n$ matching the
  displayed rational-exponential expression for $Q(R)$.
* `abs_re_bellContourJ1_div_bellAsympE_sub_bellSeqQ_le_opt`: specialized $1.55 \, e^{-2 W_0(n + 1)}$
  error bound on $\mathrm{Re}(J_1) / E_n - q_n$ at $\varepsilon = \frac{3}{2} e^{-W_0(n + 1) / 4}$.
* `norm_bellContourJ1_div_bellAsympE_sub_bellSeqQ_le_opt`: complex-norm counterpart of the
  specialized $1.55 \, e^{-2 W_0(n + 1)}$ bound.

## Source correspondence

* `Bounds_for_Bell_numbers_-_final.tex` (`arXiv:2408.14182`):
  - `\label{prop:J_1}`, `\label{prop1}` (Section 3, lines 451--591):
    `abs_re_bellContourJ1_div_bellAsympE_sub_bellSeqQ_le`,
    `norm_bellContourJ1_div_bellAsympE_sub_le`.
  - Section 4, proof of `\label{thm:master}` (lines 716--726):
    `abs_re_bellContourJ1_div_bellAsympE_sub_bellSeqQ_le_opt`,
    `norm_bellContourJ1_div_bellAsympE_sub_bellSeqQ_le_opt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_14182

open MeasureTheory Real Set
open scoped Interval

/-! ### Gaussian moments, Gaussian tail, and incomplete Gamma polynomial tail -/

private lemma integrableOn_pow_mul_exp_neg_mul_sq (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * exp (-a * t ^ 2 / 2)) (Ioi 0) := by
  have hcomp : IntegrableOn (fun t : ℝ ↦ t ^ k * exp (-a * t ^ 2 / 2)) (Icc 0 1) :=
    Continuous.integrableOn_Icc (by fun_prop)
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ ((k : ℝ) + 1 - 1) * exp (-(a / 2 * t))) (Ioi 1) :=
    integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (k : ℝ) + 1) (by positivity)
      (half_pos ha) zero_le_one
  have htail : IntegrableOn (fun t : ℝ ↦ t ^ k * exp (-a * t ^ 2 / 2)) (Ioi 1) := by
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : (1 : ℝ) < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hexp_le : -(a * t ^ 2) / 2 ≤ -(a / 2 * t) := by
      linarith [mul_le_mul_of_nonneg_left (show t ≤ t ^ 2 by nlinarith) ha.le]
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0.le k) (exp_nonneg _)),
      add_sub_cancel_right, rpow_natCast, neg_mul]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp_le) (pow_nonneg ht0.le k)
  exact (hcomp.union htail).mono_set fun t (ht : 0 < t) ↦
    (le_or_gt t 1).elim (fun h ↦ Or.inl ⟨ht.le, h⟩) Or.inr

private lemma integral_Ioi_pow_mul_exp_neg_mul_sq (k : ℕ) {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) :
    ∫ t in Ioi ε, t ^ k * exp (-a * t ^ 2 / 2) =
      1 / 2 * (a / 2) ^ (-(((k : ℝ) + 1) / 2)) *
        upperIncompleteGamma (((k : ℝ) + 1) / 2) (a / 2 * ε ^ 2) := by
  let g : ℝ → ℝ := fun y ↦ 1 / 2 * (y ^ (((k : ℝ) + 1) / 2 - 1) * exp (-(a / 2 * y)))
  have hsub := MeasureTheory.integral_comp_rpow_Ioi_of_pos' (g := g) two_pos (sq_nonneg ε)
  have hlim : (ε ^ 2) ^ (2 : ℝ)⁻¹ = ε := by rw [← rpow_two, ← rpow_mul hε]; norm_num
  rw [hlim] at hsub
  have hcongr : ∫ t in Ioi ε, t ^ k * exp (-a * t ^ 2 / 2) =
      ∫ t in Ioi ε, ((2 : ℝ) * t ^ ((2 : ℝ) - 1)) • g (t ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : ε < t) ↦ ?_
    have ht0 : 0 < t := hε.trans_lt ht
    dsimp [g]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, ← rpow_mul ht0.le, rpow_two]
    have hk : t * t ^ (2 * (((k : ℝ) + 1) / 2 - 1)) = t ^ k := by
      calc t * t ^ (2 * (((k : ℝ) + 1) / 2 - 1))
          = t ^ (1 : ℝ) * t ^ ((k : ℝ) - 1) := by rw [rpow_one]; congr 2; ring
        _ = t ^ k := by
            rw [← rpow_add ht0, show 1 + ((k : ℝ) - 1) = (k : ℝ) by ring, rpow_natCast]
    calc t ^ k * exp (-a * t ^ 2 / 2)
        = (t * t ^ (2 * (((k : ℝ) + 1) / 2 - 1))) * exp (-(a / 2 * t ^ 2)) := by rw [hk]; ring_nf
      _ = 2 * t * (1 / 2 * (t ^ (2 * (((k : ℝ) + 1) / 2 - 1)) * exp (-(a / 2 * t ^ 2)))) := by
          ring
  rw [hcongr, hsub]
  dsimp [g]
  rw [integral_const_mul,
    integral_Ioi_rpow_mul_exp_neg_mul (((k : ℝ) + 1) / 2) (half_pos ha) (sq_nonneg ε), mul_assoc]

private lemma sqrt_two_mul_div_pi_mul_integral_even (m : ℕ) {a : ℝ} (ha : 0 < a) :
    sqrt (2 * a / Real.pi) * ∫ t in Ioi (0 : ℝ), t ^ (2 * m) * exp (-a * t ^ 2 / 2) =
      (2 / a) ^ m * (Gamma ((m : ℝ) + 1 / 2) / sqrt Real.pi) := by
  rw [integral_Ioi_pow_mul_exp_neg_mul_sq (2 * m) ha le_rfl]
  have hm : (((2 * m : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
  rw [hm, sq, mul_zero, mul_zero, upperIncompleteGamma_zero_right (by positivity)]
  have hsqrt4 : sqrt (4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  have hsqrt : sqrt (2 * a / Real.pi) = 2 * (a / 2) ^ (1 / 2 : ℝ) / sqrt Real.pi := by
    rw [sqrt_div (by positivity), show 2 * a = 4 * (a / 2) by ring, sqrt_mul (by norm_num),
      hsqrt4, sqrt_eq_rpow]
  have hrpow : (a / 2) ^ (1 / 2 : ℝ) * (a / 2) ^ (-((m : ℝ) + 1 / 2)) = (2 / a) ^ m := by
    rw [← rpow_add (half_pos ha), show (1 / 2 : ℝ) + -((m : ℝ) + 1 / 2) = -(m : ℝ) by ring,
      rpow_neg (half_pos ha).le, rpow_natCast, ← inv_pow, inv_div]
  rw [hsqrt]
  calc 2 * (a / 2) ^ (1 / 2 : ℝ) / sqrt Real.pi *
        (1 / 2 * (a / 2) ^ (-((m : ℝ) + 1 / 2)) * Gamma ((m : ℝ) + 1 / 2))
      = ((a / 2) ^ (1 / 2 : ℝ) * (a / 2) ^ (-((m : ℝ) + 1 / 2))) *
          (Gamma ((m : ℝ) + 1 / 2) / sqrt Real.pi) := by ring
    _ = (2 / a) ^ m * (Gamma ((m : ℝ) + 1 / 2) / sqrt Real.pi) := by rw [hrpow]

private lemma gamma_half_ratios :
    Gamma (1 / 2 : ℝ) / sqrt Real.pi = 1 ∧
    Gamma ((2 : ℝ) + 1 / 2) / sqrt Real.pi = 3 / 4 ∧
    Gamma ((3 : ℝ) + 1 / 2) / sqrt Real.pi = 15 / 8 ∧
    Gamma ((4 : ℝ) + 1 / 2) / sqrt Real.pi = 105 / 16 ∧
    Gamma ((5 : ℝ) + 1 / 2) / sqrt Real.pi = 945 / 32 ∧
    Gamma ((6 : ℝ) + 1 / 2) / sqrt Real.pi = 10395 / 64 := by
  have hpi : sqrt Real.pi ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have h0 : Gamma (1 / 2 : ℝ) / sqrt Real.pi = 1 := by rw [Gamma_one_half_eq, div_self hpi]
  have step : ∀ s : ℝ, s ≠ 0 → Gamma (s + 1) / sqrt Real.pi = s * (Gamma s / sqrt Real.pi) :=
    fun s hs ↦ by rw [Gamma_add_one hs, mul_div_assoc]
  have h1 : Gamma (3 / 2 : ℝ) / sqrt Real.pi = 1 / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, step _ (by norm_num), h0]; norm_num
  have h2 : Gamma (5 / 2 : ℝ) / sqrt Real.pi = 3 / 4 := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, step _ (by norm_num), h1]; norm_num
  have h3 : Gamma (7 / 2 : ℝ) / sqrt Real.pi = 15 / 8 := by
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, step _ (by norm_num), h2]; norm_num
  have h4 : Gamma (9 / 2 : ℝ) / sqrt Real.pi = 105 / 16 := by
    rw [show (9 / 2 : ℝ) = 7 / 2 + 1 by norm_num, step _ (by norm_num), h3]; norm_num
  have h5 : Gamma (11 / 2 : ℝ) / sqrt Real.pi = 945 / 32 := by
    rw [show (11 / 2 : ℝ) = 9 / 2 + 1 by norm_num, step _ (by norm_num), h4]; norm_num
  have h6 : Gamma (13 / 2 : ℝ) / sqrt Real.pi = 10395 / 64 := by
    rw [show (13 / 2 : ℝ) = 11 / 2 + 1 by norm_num, step _ (by norm_num), h5]; norm_num
  exact ⟨h0, by norm_num [h2], by norm_num [h3], by norm_num [h4], by norm_num [h5],
    by norm_num [h6]⟩

private lemma intervalIntegral_add_integral_Ioi {f : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hf : IntegrableOn f (Ioi 0)) :
    (∫ t in (0 : ℝ)..ε, f t) + (∫ t in Ioi ε, f t) = ∫ t in Ioi (0 : ℝ), f t := by
  rw [intervalIntegral.integral_of_le hε,
    ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hε)),
    Ioc_union_Ioi_eq_Ioi hε]

private lemma gaussian_tail_bound {R ε : ℝ} (hR : 5 ≤ R) (hε : 0 < ε) :
    sqrt (2 * saddleA R / Real.pi) * (∫ t in Ioi ε, exp (-saddleA R * t ^ 2 / 2)) ≤
      sqrt (2 / Real.pi) * (1 / ε) * exp (-1 / 2 * ε ^ 2 * exp R - 1 / 2 * R) := by
  set a : ℝ := saddleA R
  have hR0 : 0 < R := by linarith
  have hexp_le_a : exp R ≤ a := exp_le_saddleA hR0
  have ha : 0 < a := saddleA_pos hR0
  have hint0 : IntegrableOn (fun t : ℝ ↦ exp (-a * t ^ 2 / 2)) (Ioi ε) := by
    simpa using (integrableOn_pow_mul_exp_neg_mul_sq 0 ha).mono_set (Ioi_subset_Ioi hε.le)
  have hint1 : IntegrableOn (fun t : ℝ ↦ (1 / ε) * (t ^ 1 * exp (-a * t ^ 2 / 2))) (Ioi ε) :=
    ((integrableOn_pow_mul_exp_neg_mul_sq 1 ha).mono_set (Ioi_subset_Ioi hε.le)).const_mul (1 / ε)
  have hmono : (∫ t in Ioi ε, exp (-a * t ^ 2 / 2)) ≤
      ∫ t in Ioi ε, (1 / ε) * (t ^ 1 * exp (-a * t ^ 2 / 2)) := by
    refine setIntegral_mono_on hint0 hint1 measurableSet_Ioi fun t (ht : ε < t) ↦ ?_
    have h1 : 1 ≤ (1 / ε) * t ^ 1 := by rw [pow_one, one_div_mul_eq_div, one_le_div hε]; exact ht.le
    calc exp (-a * t ^ 2 / 2) = 1 * exp (-a * t ^ 2 / 2) := (one_mul _).symm
      _ ≤ ((1 / ε) * t ^ 1) * exp (-a * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 (exp_nonneg _)
      _ = (1 / ε) * (t ^ 1 * exp (-a * t ^ 2 / 2)) := mul_assoc _ _ _
  rw [integral_const_mul, integral_Ioi_pow_mul_exp_neg_mul_sq 1 ha hε.le,
    show (((1 : ℕ) : ℝ) + 1) / 2 = 1 by norm_num,
    upperIncompleteGamma_one_left (by positivity), rpow_neg_one, inv_div,
    show 1 / 2 * (2 / a) = 1 / a by ring] at hmono
  have hsqrt_split : sqrt (2 * a / Real.pi) = sqrt (2 / Real.pi) * sqrt a := by
    rw [show 2 * a / Real.pi = (2 / Real.pi) * a by ring, sqrt_mul (by positivity)]
  have hexp_num : exp (-(a / 2 * ε ^ 2)) ≤ exp (-1 / 2 * ε ^ 2 * exp R) :=
    exp_le_exp.mpr (by nlinarith [sq_nonneg ε])
  have hinv_a : 1 / sqrt a ≤ exp (-1 / 2 * R) := by
    have hsq : exp R = (exp (1 / 2 * R)) ^ 2 := by rw [sq, ← exp_add]; ring_nf
    have hden : exp (1 / 2 * R) ≤ sqrt a := by
      calc exp (1 / 2 * R) = sqrt (exp R) := by rw [hsq, sqrt_sq (exp_nonneg _)]
        _ ≤ sqrt a := sqrt_le_sqrt hexp_le_a
    calc 1 / sqrt a ≤ 1 / exp (1 / 2 * R) := one_div_le_one_div_of_le (exp_pos _) hden
      _ = exp (-1 / 2 * R) := by rw [one_div, ← exp_neg]; ring_nf
  calc sqrt (2 * a / Real.pi) * (∫ t in Ioi ε, exp (-a * t ^ 2 / 2))
      ≤ sqrt (2 * a / Real.pi) * ((1 / ε) * (1 / a * exp (-(a / 2 * ε ^ 2)))) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = sqrt (2 / Real.pi) * (1 / ε) * (exp (-(a / 2 * ε ^ 2)) * (1 / sqrt a)) := by
        rw [hsqrt_split]
        field_simp [hε.ne', ha.ne', (sqrt_pos.mpr ha).ne']
        rw [sq, mul_self_sqrt ha.le]
    _ ≤ sqrt (2 / Real.pi) * (1 / ε) *
          (exp (-1 / 2 * ε ^ 2 * exp R) * exp (-1 / 2 * R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hexp_num hinv_a (by positivity) (exp_nonneg _))
          (by positivity)
    _ = sqrt (2 / Real.pi) * (1 / ε) * exp (-1 / 2 * ε ^ 2 * exp R - 1 / 2 * R) := by
        rw [← exp_add]; ring_nf

private lemma saddleRem_integral_bound {R ε : ℝ} (hR : 5 ≤ R) (hε_pos : 0 < ε)
    (hε_lt : ε < 1) :
    sqrt (2 * saddleA R / Real.pi) *
        (∫ t in (0 : ℝ)..ε, exp (-saddleA R * t ^ 2 / 2) * |saddleRem R t|) ≤
      6 / 5 * exp (exp R * ε ^ 4 / 22 - 2 * R) := by
  set a : ℝ := saddleA R
  have hR0 : 0 < R := by linarith
  have hexp_le_a : exp R ≤ a := exp_le_saddleA hR0
  have ha : 0 < a := saddleA_pos hR0
  have hcont_rem : Continuous (fun t : ℝ ↦ exp (-a * t ^ 2 / 2) * |saddleRem R t|) :=
    Continuous.mul (by fun_prop) (continuous_saddleRem R).abs
  let rhsFn : ℝ → ℝ := fun t ↦ exp (exp R * ε ^ 4 / 22) *
    (exp (4 * R) / 31104 * (t ^ 12 * exp (-a * t ^ 2 / 2)) +
      exp (2 * R) / 416 * (t ^ 8 * exp (-a * t ^ 2 / 2)) +
      exp (3 * R) / 1620 * (t ^ 10 * exp (-a * t ^ 2 / 2)) +
      3 * exp R / 2080 * (t ^ 6 * exp (-a * t ^ 2 / 2)))
  have hcont_rhs : Continuous rhsFn := by dsimp [rhsFn]; fun_prop
  have hmono_int : (∫ t in (0 : ℝ)..ε, exp (-a * t ^ 2 / 2) * |saddleRem R t|) ≤
      ∫ t in (0 : ℝ)..ε, rhsFn t := by
    refine intervalIntegral.integral_mono_on hε_pos.le
      (hcont_rem.intervalIntegrable 0 ε) (hcont_rhs.intervalIntegrable 0 ε) fun t ht ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (abs_saddleRem_le hR hε_lt ht.1 ht.2)
      (exp_nonneg (-a * t ^ 2 / 2))
    dsimp [rhsFn]; linarith
  have hm_bound : ∀ m : ℕ,
      sqrt (2 * a / Real.pi) * (∫ t in (0 : ℝ)..ε, t ^ (2 * m) * exp (-a * t ^ 2 / 2)) ≤
        2 ^ m * exp (-(m : ℝ) * R) * (Gamma ((m : ℝ) + 1 / 2) / sqrt Real.pi) := fun m ↦ by
    have hint := integrableOn_pow_mul_exp_neg_mul_sq (2 * m) ha
    have htail_nonneg : 0 ≤ ∫ t in Ioi ε, t ^ (2 * m) * exp (-a * t ^ 2 / 2) :=
      setIntegral_nonneg measurableSet_Ioi fun t (ht : ε < t) ↦
        mul_nonneg (pow_nonneg (hε_pos.trans ht).le _) (exp_nonneg _)
    have hle_full : (∫ t in (0 : ℝ)..ε, t ^ (2 * m) * exp (-a * t ^ 2 / 2)) ≤
        ∫ t in Ioi (0 : ℝ), t ^ (2 * m) * exp (-a * t ^ 2 / 2) := by
      linarith [intervalIntegral_add_integral_Ioi hε_pos.le hint]
    have h2a : (2 / a) ^ m ≤ 2 ^ m * exp (-(m : ℝ) * R) := by
      have hdiv : 2 / a ≤ 2 * exp (-R) := by
        calc 2 / a ≤ 2 / exp R := div_le_div_of_nonneg_left (by norm_num) (exp_pos R) hexp_le_a
          _ = 2 * exp (-R) := by rw [exp_neg, div_eq_mul_inv]
      calc (2 / a) ^ m ≤ (2 * exp (-R)) ^ m := pow_le_pow_left₀ (by positivity) hdiv m
        _ = 2 ^ m * exp (-(m : ℝ) * R) := by rw [mul_pow, ← exp_nat_mul]; ring_nf
    calc sqrt (2 * a / Real.pi) * (∫ t in (0 : ℝ)..ε, t ^ (2 * m) * exp (-a * t ^ 2 / 2))
        ≤ sqrt (2 * a / Real.pi) * ∫ t in Ioi (0 : ℝ), t ^ (2 * m) * exp (-a * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hle_full (by positivity)
      _ = (2 / a) ^ m * (Gamma ((m : ℝ) + 1 / 2) / sqrt Real.pi) :=
          sqrt_two_mul_div_pi_mul_integral_even m ha
      _ ≤ 2 ^ m * exp (-(m : ℝ) * R) * (Gamma ((m : ℝ) + 1 / 2) / sqrt Real.pi) :=
          mul_le_mul_of_nonneg_right h2a
            (div_nonneg (Gamma_pos_of_pos (by positivity)).le (sqrt_nonneg _))
  obtain ⟨-, -, hg3, hg4, hg5, hg6⟩ := gamma_half_ratios
  have hb6 := hm_bound 6; have hb4 := hm_bound 4; have hb5 := hm_bound 5; have hb3 := hm_bound 3
  simp only [Nat.cast_ofNat] at hb6 hb4 hb5 hb3
  rw [hg6] at hb6; rw [hg4] at hb4; rw [hg5] at hb5; rw [hg3] at hb3
  have hi_eq : ∀ k : ℕ, IntervalIntegrable (fun t : ℝ ↦ t ^ k * exp (-a * t ^ 2 / 2)) volume 0 ε :=
    fun k ↦ Continuous.intervalIntegrable (by fun_prop) 0 ε
  have hrhs_split : (∫ t in (0 : ℝ)..ε, rhsFn t) =
      exp (exp R * ε ^ 4 / 22) *
        (exp (4 * R) / 31104 * (∫ t in (0 : ℝ)..ε, t ^ 12 * exp (-a * t ^ 2 / 2)) +
          exp (2 * R) / 416 * (∫ t in (0 : ℝ)..ε, t ^ 8 * exp (-a * t ^ 2 / 2)) +
          exp (3 * R) / 1620 * (∫ t in (0 : ℝ)..ε, t ^ 10 * exp (-a * t ^ 2 / 2)) +
          3 * exp R / 2080 * (∫ t in (0 : ℝ)..ε, t ^ 6 * exp (-a * t ^ 2 / 2))) := by
    dsimp [rhsFn]; rw [intervalIntegral.integral_const_mul]; congr 1
    rw [intervalIntegral.integral_add
      ((((hi_eq 12).const_mul _).add ((hi_eq 8).const_mul _)).add ((hi_eq 10).const_mul _))
      ((hi_eq 6).const_mul _),
      intervalIntegral.integral_add
        (((hi_eq 12).const_mul _).add ((hi_eq 8).const_mul _)) ((hi_eq 10).const_mul _),
      intervalIntegral.integral_add ((hi_eq 12).const_mul _) ((hi_eq 8).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h12 : exp (4 * R) / 31104 *
      (sqrt (2 * a / Real.pi) * ∫ t in (0 : ℝ)..ε, t ^ 12 * exp (-a * t ^ 2 / 2)) ≤
      385 / 1152 * exp (-2 * R) :=
    (mul_le_mul_of_nonneg_left hb6 (by positivity)).trans_eq <| by
      rw [show exp (4 * R) / 31104 * (2 ^ 6 * exp (-6 * R) * (10395 / 64)) =
        385 / 1152 * (exp (4 * R) * exp (-6 * R)) by ring, ← exp_add]; ring_nf
  have h8 : exp (2 * R) / 416 *
      (sqrt (2 * a / Real.pi) * ∫ t in (0 : ℝ)..ε, t ^ 8 * exp (-a * t ^ 2 / 2)) ≤
      105 / 416 * exp (-2 * R) :=
    (mul_le_mul_of_nonneg_left hb4 (by positivity)).trans_eq <| by
      rw [show exp (2 * R) / 416 * (2 ^ 4 * exp (-4 * R) * (105 / 16)) =
        105 / 416 * (exp (2 * R) * exp (-4 * R)) by ring, ← exp_add]; ring_nf
  have h10 : exp (3 * R) / 1620 *
      (sqrt (2 * a / Real.pi) * ∫ t in (0 : ℝ)..ε, t ^ 10 * exp (-a * t ^ 2 / 2)) ≤
      7 / 12 * exp (-2 * R) :=
    (mul_le_mul_of_nonneg_left hb5 (by positivity)).trans_eq <| by
      rw [show exp (3 * R) / 1620 * (2 ^ 5 * exp (-5 * R) * (945 / 32)) =
        7 / 12 * (exp (3 * R) * exp (-5 * R)) by ring, ← exp_add]; ring_nf
  have h6 : 3 * exp R / 2080 *
      (sqrt (2 * a / Real.pi) * ∫ t in (0 : ℝ)..ε, t ^ 6 * exp (-a * t ^ 2 / 2)) ≤
      9 / 416 * exp (-2 * R) :=
    (mul_le_mul_of_nonneg_left hb3 (by positivity)).trans_eq <| by
      rw [show 3 * exp R / 2080 * (2 ^ 3 * exp (-3 * R) * (15 / 8)) =
        9 / 416 * (exp R * exp (-3 * R)) by ring, ← exp_add]; ring_nf
  have hsum_le : sqrt (2 * a / Real.pi) * (∫ t in (0 : ℝ)..ε, rhsFn t) ≤
      6 / 5 * (exp (exp R * ε ^ 4 / 22) * exp (-2 * R)) := by
    rw [hrhs_split]
    have hlin : exp (4 * R) / 31104 *
          (sqrt (2 * a / Real.pi) * ∫ t in (0 : ℝ)..ε, t ^ 12 * exp (-a * t ^ 2 / 2)) +
        exp (2 * R) / 416 *
          (sqrt (2 * a / Real.pi) * ∫ t in (0 : ℝ)..ε, t ^ 8 * exp (-a * t ^ 2 / 2)) +
        exp (3 * R) / 1620 *
          (sqrt (2 * a / Real.pi) * ∫ t in (0 : ℝ)..ε, t ^ 10 * exp (-a * t ^ 2 / 2)) +
        3 * exp R / 2080 *
          (sqrt (2 * a / Real.pi) * ∫ t in (0 : ℝ)..ε, t ^ 6 * exp (-a * t ^ 2 / 2)) ≤
        6 / 5 * exp (-2 * R) := by linarith [exp_nonneg (-2 * R)]
    linarith [mul_le_mul_of_nonneg_left hlin (exp_nonneg (exp R * ε ^ 4 / 22))]
  calc sqrt (2 * a / Real.pi) * (∫ t in (0 : ℝ)..ε, exp (-a * t ^ 2 / 2) * |saddleRem R t|)
      ≤ sqrt (2 * a / Real.pi) * (∫ t in (0 : ℝ)..ε, rhsFn t) :=
        mul_le_mul_of_nonneg_left hmono_int (by positivity)
    _ ≤ 6 / 5 * (exp (exp R * ε ^ 4 / 22) * exp (-2 * R)) := hsum_le
    _ = 6 / 5 * exp (exp R * ε ^ 4 / 22 - 2 * R) := by rw [← exp_add]; ring_nf

private lemma saddlePoly_tail_eq {R ε : ℝ} (hR : 5 ≤ R) (hε_pos : 0 < ε) :
    sqrt (2 * saddleA R / Real.pi) *
        (∫ t in Ioi ε, exp (-saddleA R * t ^ 2 / 2) * saddlePoly R t) =
      1 / sqrt Real.pi *
        (saddleC4 R / (6 * saddleA R ^ 2) *
            upperIncompleteGamma (5 / 2) (saddleA R / 2 * ε ^ 2) -
          saddleC3 R ^ 2 / (9 * saddleA R ^ 3) *
            upperIncompleteGamma (7 / 2) (saddleA R / 2 * ε ^ 2)) := by
  set a : ℝ := saddleA R
  set x : ℝ := a / 2 * ε ^ 2
  have ha : 0 < a := saddleA_pos (by linarith)
  have hint4 : IntegrableOn (fun t : ℝ ↦ saddleC4 R / 24 * (t ^ 4 * exp (-a * t ^ 2 / 2)))
      (Ioi ε) :=
    ((integrableOn_pow_mul_exp_neg_mul_sq 4 ha).mono_set (Ioi_subset_Ioi hε_pos.le)).const_mul _
  have hint6 : IntegrableOn (fun t : ℝ ↦ saddleC3 R ^ 2 / 72 * (t ^ 6 * exp (-a * t ^ 2 / 2)))
      (Ioi ε) :=
    ((integrableOn_pow_mul_exp_neg_mul_sq 6 ha).mono_set (Ioi_subset_Ioi hε_pos.le)).const_mul _
  have hcongr : (∫ t in Ioi ε, exp (-a * t ^ 2 / 2) * saddlePoly R t) =
      ∫ t in Ioi ε, (saddleC4 R / 24 * (t ^ 4 * exp (-a * t ^ 2 / 2)) -
        saddleC3 R ^ 2 / 72 * (t ^ 6 * exp (-a * t ^ 2 / 2))) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [saddlePoly_def]; ring
  have hsqrt4 : sqrt (4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  have hsqrt : sqrt (2 * a / Real.pi) = 2 * (a / 2) ^ (1 / 2 : ℝ) / sqrt Real.pi := by
    rw [sqrt_div (by positivity), show 2 * a = 4 * (a / 2) by ring, sqrt_mul (by norm_num),
      hsqrt4, sqrt_eq_rpow]
  have hr4 : (a / 2) ^ (1 / 2 : ℝ) * (a / 2) ^ (-(5 / 2 : ℝ)) = 4 / a ^ 2 := by
    rw [← rpow_add (half_pos ha), show (1 / 2 : ℝ) + -(5 / 2 : ℝ) = -(2 : ℕ) by norm_num,
      rpow_neg (half_pos ha).le, rpow_natCast, ← inv_pow, inv_div]; ring
  have hr6 : (a / 2) ^ (1 / 2 : ℝ) * (a / 2) ^ (-(7 / 2 : ℝ)) = 8 / a ^ 3 := by
    rw [← rpow_add (half_pos ha), show (1 / 2 : ℝ) + -(7 / 2 : ℝ) = -(3 : ℕ) by norm_num,
      rpow_neg (half_pos ha).le, rpow_natCast, ← inv_pow, inv_div]; ring
  rw [hcongr, integral_sub hint4 hint6, integral_const_mul, integral_const_mul,
    integral_Ioi_pow_mul_exp_neg_mul_sq 4 ha hε_pos.le,
    integral_Ioi_pow_mul_exp_neg_mul_sq 6 ha hε_pos.le, hsqrt,
    show (((4 : ℕ) : ℝ) + 1) / 2 = 5 / 2 by norm_num,
    show (((6 : ℕ) : ℝ) + 1) / 2 = 7 / 2 by norm_num]
  calc 2 * (a / 2) ^ (1 / 2 : ℝ) / sqrt Real.pi *
        (saddleC4 R / 24 * (1 / 2 * (a / 2) ^ (-(5 / 2 : ℝ)) * upperIncompleteGamma (5 / 2) x) -
          saddleC3 R ^ 2 / 72 *
            (1 / 2 * (a / 2) ^ (-(7 / 2 : ℝ)) * upperIncompleteGamma (7 / 2) x))
      = 1 / sqrt Real.pi *
          (saddleC4 R / 24 * ((a / 2) ^ (1 / 2 : ℝ) * (a / 2) ^ (-(5 / 2 : ℝ))) *
              upperIncompleteGamma (5 / 2) x -
            saddleC3 R ^ 2 / 72 * ((a / 2) ^ (1 / 2 : ℝ) * (a / 2) ^ (-(7 / 2 : ℝ))) *
              upperIncompleteGamma (7 / 2) x) := by ring
    _ = 1 / sqrt Real.pi *
          (saddleC4 R / (6 * a ^ 2) * upperIncompleteGamma (5 / 2) x -
            saddleC3 R ^ 2 / (9 * a ^ 3) * upperIncompleteGamma (7 / 2) x) := by
        rw [hr4, hr6]; ring

private lemma saddlePoly_tail_bound {R ε : ℝ} (hR : 5 ≤ R) (hε_pos : 0 < ε)
    (hεR : 5 < ε ^ 2 * exp R) :
    |sqrt (2 * saddleA R / Real.pi) *
        (∫ t in Ioi ε, exp (-saddleA R * t ^ 2 / 2) * saddlePoly R t)| ≤
      ε ^ 7 * exp (-1 / 2 * ε ^ 2 * exp R + 5 / 2 * R) /
        (30 * (ε ^ 2 * exp R - 5)) := by
  rw [saddlePoly_tail_eq hR hε_pos]
  set a : ℝ := saddleA R
  set x : ℝ := a / 2 * ε ^ 2
  have hR0 : 0 < R := by linarith
  have hexp_le_a : exp R ≤ a := exp_le_saddleA hR0
  have ha_le : a ≤ 6 / 5 * exp R := saddleA_le hR
  have ha : 0 < a := saddleA_pos hR0
  have hx_gt : 5 / 2 < x := by dsimp [x]; nlinarith [sq_pos_of_pos hε_pos]
  have hx_pos : 0 < x := by linarith
  have hc4_le_a : saddleC4 R ≤ a := saddleC4_le_saddleA hR
  have hc3_sq_le : saddleC3 R ^ 2 ≤ a ^ 2 := saddleC3_sq_le_saddleA_sq hR
  have hg5_le : upperIncompleteGamma (5 / 2) x ≤ x ^ 2 * sqrt x * exp (-x) / (x - 5 / 2) := by
    have hx5 : x ^ (5 / 2 : ℝ) = x ^ 2 * sqrt x := by
      rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, rpow_add hx_pos, rpow_natCast,
        sqrt_eq_rpow]
    refine (upperIncompleteGamma_le_rpow_mul_exp_neg_div (by norm_num) (by linarith)).trans ?_
    rw [hx5]; exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hg7_le : upperIncompleteGamma (7 / 2) x ≤ x ^ 3 * sqrt x * exp (-x) / (x - 5 / 2) := by
    have hx7 : x ^ (7 / 2 : ℝ) = x ^ 3 * sqrt x := by
      rw [show (7 / 2 : ℝ) = (3 : ℕ) + 1 / 2 by norm_num, rpow_add hx_pos, rpow_natCast,
        sqrt_eq_rpow]
    simpa [hx7, show x - (7 / 2 : ℝ) + 1 = x - 5 / 2 by ring] using
      upperIncompleteGamma_le_rpow_mul_exp_neg_div (p := 7 / 2) (x := x) (by norm_num) (by linarith)
  have hc4_div : 0 ≤ saddleC4 R / (6 * a ^ 2) ∧ saddleC4 R / (6 * a ^ 2) ≤ 1 / (6 * a) :=
    ⟨div_nonneg (saddleC4_nonneg hR0) (by positivity),
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)⟩
  have hc3_div : 0 ≤ saddleC3 R ^ 2 / (9 * a ^ 3) ∧ saddleC3 R ^ 2 / (9 * a ^ 3) ≤ 1 / (9 * a) :=
    ⟨by positivity, (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)⟩
  have hmid : |saddleC4 R / (6 * a ^ 2) * upperIncompleteGamma (5 / 2) x -
        saddleC3 R ^ 2 / (9 * a ^ 3) * upperIncompleteGamma (7 / 2) x| ≤
      (1 / (6 * a) * x ^ 2 + 1 / (9 * a) * x ^ 3) * sqrt x * (exp (-x) / (x - 5 / 2)) := by
    have hu := mul_nonneg hc4_div.1 (upperIncompleteGamma_nonneg (5 / 2) x)
    have hv := mul_nonneg hc3_div.1 (upperIncompleteGamma_nonneg (7 / 2) x)
    have habs : |saddleC4 R / (6 * a ^ 2) * upperIncompleteGamma (5 / 2) x -
        saddleC3 R ^ 2 / (9 * a ^ 3) * upperIncompleteGamma (7 / 2) x| ≤
        saddleC4 R / (6 * a ^ 2) * upperIncompleteGamma (5 / 2) x +
          saddleC3 R ^ 2 / (9 * a ^ 3) * upperIncompleteGamma (7 / 2) x := by
      rw [abs_le]; constructor <;> linarith
    have ht1 := mul_le_mul hc4_div.2 hg5_le (upperIncompleteGamma_nonneg _ _) (by positivity)
    have ht2 := mul_le_mul hc3_div.2 hg7_le (upperIncompleteGamma_nonneg _ _) (by positivity)
    linarith [show 1 / (6 * a) * (x ^ 2 * sqrt x * exp (-x) / (x - 5 / 2)) +
        1 / (9 * a) * (x ^ 3 * sqrt x * exp (-x) / (x - 5 / 2)) =
        (1 / (6 * a) * x ^ 2 + 1 / (9 * a) * x ^ 3) * sqrt x * (exp (-x) / (x - 5 / 2)) by ring]
  have hpoly_x : (1 / (6 * a) * x ^ 2 + 1 / (9 * a) * x ^ 3) * sqrt x ≤
      3 / 100 * sqrt (3 / 5) * (ε ^ 7 * exp (5 / 2 * R)) := by
    have hsimp : 1 / (6 * a) * x ^ 2 + 1 / (9 * a) * x ^ 3 =
        1 / 24 * a * ε ^ 4 + 1 / 72 * a ^ 2 * ε ^ 6 := by dsimp [x]; field_simp [ha.ne']; ring
    have hsqrt_x : sqrt x ≤ sqrt (3 / 5) * (ε * exp (1 / 2 * R)) := by
      have hx_le : x ≤ (3 / 5 : ℝ) * (ε * exp (1 / 2 * R)) ^ 2 := by
        have he2 : (exp (1 / 2 * R)) ^ 2 = exp R := by rw [sq, ← exp_add]; ring_nf
        dsimp [x]; rw [mul_pow, he2]; nlinarith [sq_nonneg ε]
      calc sqrt x ≤ sqrt ((3 / 5 : ℝ) * (ε * exp (1 / 2 * R)) ^ 2) := sqrt_le_sqrt hx_le
        _ = sqrt (3 / 5) * (ε * exp (1 / 2 * R)) := by
            rw [sqrt_mul (by norm_num), sqrt_sq (by positivity)]
    have ha_sum : 1 / 24 * a * ε ^ 4 + 1 / 72 * a ^ 2 * ε ^ 6 ≤
        3 / 100 * (ε ^ 6 * exp (2 * R)) := by
      have he2 : exp R ^ 2 = exp (2 * R) := by simpa using (exp_nat_mul R 2).symm
      have hterm1 : 1 / 24 * a * ε ^ 4 ≤ 1 / 100 * (ε ^ 6 * exp (2 * R)) := by
        have h1 := mul_le_mul_of_nonneg_right ha_le (pow_nonneg hε_pos.le 4)
        have h2 : exp R * ε ^ 4 ≤ 1 / 5 * (ε ^ 6 * exp (2 * R)) := by
          rw [← he2]; nlinarith [mul_nonneg (exp_nonneg R) (pow_nonneg hε_pos.le 4)]
        linarith
      have hterm2 : 1 / 72 * a ^ 2 * ε ^ 6 ≤ 1 / 50 * (ε ^ 6 * exp (2 * R)) := by
        have hmul := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le ha_le 2)
          (pow_nonneg hε_pos.le 6)
        rw [mul_pow, he2] at hmul; linarith
      linarith
    rw [hsimp]
    refine (mul_le_mul ha_sum hsqrt_x (sqrt_nonneg _) (by positivity)).trans_eq ?_
    rw [show 3 / 100 * (ε ^ 6 * exp (2 * R)) * (sqrt (3 / 5) * (ε * exp (1 / 2 * R))) =
      3 / 100 * sqrt (3 / 5) * (ε ^ 7 * (exp (2 * R) * exp (1 / 2 * R))) by ring, ← exp_add]
    ring_nf
  have hconst_le : 1 / sqrt Real.pi * (3 / 100 * sqrt (3 / 5)) * 2 ≤ 1 / 30 := by
    have hlhs : 1 / sqrt Real.pi * (3 / 100 * sqrt (3 / 5)) * 2 =
        3 / 50 * sqrt (3 / (5 * Real.pi)) := by
      rw [sqrt_div (by norm_num) (5 * Real.pi), sqrt_mul (by norm_num : (0 : ℝ) ≤ 5),
        sqrt_div (by norm_num) 5]
      field_simp [(sqrt_pos.mpr pi_pos).ne']; ring
    rw [hlhs]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, sq_sqrt (by positivity),
      show (3 / 50 : ℝ) ^ 2 * (3 / (5 * Real.pi)) = 27 / (12500 * Real.pi) by ring,
      div_le_iff₀ (by positivity)]
    linarith [pi_gt_three]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / sqrt Real.pi)]
  have hden_pos : 0 < ε ^ 2 * exp R - 5 := by linarith
  have htail_fac :
      exp (-x) / (x - 5 / 2) ≤ 2 * exp (-1 / 2 * ε ^ 2 * exp R) / (ε ^ 2 * exp R - 5) := by
    have hexp_x : exp (-x) ≤ exp (-1 / 2 * ε ^ 2 * exp R) :=
      exp_le_exp.mpr (by dsimp [x]; nlinarith [sq_nonneg ε])
    have hx_den : 1 / (x - 5 / 2) ≤ 2 / (ε ^ 2 * exp R - 5) := by
      rw [div_le_div_iff₀ (by linarith) hden_pos]; dsimp [x]; nlinarith [sq_nonneg ε]
    exact (div_eq_mul_one_div _ _).trans_le
      ((mul_le_mul hexp_x hx_den (by positivity) (exp_nonneg _)).trans_eq (by ring))
  calc 1 / sqrt Real.pi *
        |saddleC4 R / (6 * a ^ 2) * upperIncompleteGamma (5 / 2) x -
          saddleC3 R ^ 2 / (9 * a ^ 3) * upperIncompleteGamma (7 / 2) x|
      ≤ 1 / sqrt Real.pi *
          ((3 / 100 * sqrt (3 / 5) * (ε ^ 7 * exp (5 / 2 * R))) *
            (2 * exp (-1 / 2 * ε ^ 2 * exp R) / (ε ^ 2 * exp R - 5))) :=
        mul_le_mul_of_nonneg_left
          (hmid.trans (mul_le_mul hpoly_x htail_fac (by positivity) (by positivity)))
          (by positivity)
    _ = (1 / sqrt Real.pi * (3 / 100 * sqrt (3 / 5)) * 2) *
          (ε ^ 7 * exp (-1 / 2 * ε ^ 2 * exp R + 5 / 2 * R) / (ε ^ 2 * exp R - 5)) := by
        rw [show 1 / sqrt Real.pi * ((3 / 100 * sqrt (3 / 5) * (ε ^ 7 * exp (5 / 2 * R))) *
            (2 * exp (-1 / 2 * ε ^ 2 * exp R) / (ε ^ 2 * exp R - 5))) =
          (1 / sqrt Real.pi * (3 / 100 * sqrt (3 / 5)) * 2) *
            (ε ^ 7 * (exp (5 / 2 * R) * exp (-1 / 2 * ε ^ 2 * exp R)) / (ε ^ 2 * exp R - 5)) by
          ring, ← exp_add]
        ring_nf
    _ ≤ 1 / 30 * (ε ^ 7 * exp (-1 / 2 * ε ^ 2 * exp R + 5 / 2 * R) / (ε ^ 2 * exp R - 5)) :=
        mul_le_mul_of_nonneg_right hconst_le (by positivity)
    _ = ε ^ 7 * exp (-1 / 2 * ε ^ 2 * exp R + 5 / 2 * R) / (30 * (ε ^ 2 * exp R - 5)) := by
        rw [div_mul_div_comm, one_mul]

/-! ### Saddle-point expansion of $J_1 / E_n$ and main error bounds -/

private lemma core_saddle_integral_bound {R ε : ℝ} (hR : 5 ≤ R) (hε_pos : 0 < ε)
    (hε_lt : ε < 1) (hεR : 5 < ε ^ 2 * exp R) :
    |sqrt (2 * saddleA R / Real.pi) *
        (∫ t in (0 : ℝ)..ε,
          exp (-saddleA R * t ^ 2 / 2) * (exp (saddleF2 R t) * cos (saddleF1 R t))) -
        bellAuxQ R| ≤
      sqrt (2 / Real.pi) * (1 / ε) * exp (-1 / 2 * ε ^ 2 * exp R - 1 / 2 * R) +
      6 / 5 * exp (exp R * ε ^ 4 / 22 - 2 * R) +
      ε ^ 7 * exp (-1 / 2 * ε ^ 2 * exp R + 5 / 2 * R) /
        (30 * (ε ^ 2 * exp R - 5)) := by
  set a : ℝ := saddleA R
  have hR0 : 0 < R := by linarith
  have ha : 0 < a := saddleA_pos hR0
  have hi0 : IntervalIntegrable (fun t : ℝ ↦ exp (-a * t ^ 2 / 2)) volume 0 ε :=
    Continuous.intervalIntegrable (by fun_prop) 0 ε
  have hiP : IntervalIntegrable (fun t : ℝ ↦ exp (-a * t ^ 2 / 2) * saddlePoly R t) volume 0 ε :=
    (Continuous.mul (by fun_prop) (continuous_saddlePoly R)).intervalIntegrable 0 ε
  have hiR : IntervalIntegrable (fun t : ℝ ↦ exp (-a * t ^ 2 / 2) * saddleRem R t) volume 0 ε :=
    (Continuous.mul (by fun_prop) (continuous_saddleRem R)).intervalIntegrable 0 ε
  have hsplit_int :
      (∫ t in (0 : ℝ)..ε, exp (-a * t ^ 2 / 2) * (exp (saddleF2 R t) * cos (saddleF1 R t))) =
        (∫ t in (0 : ℝ)..ε, exp (-a * t ^ 2 / 2)) +
        (∫ t in (0 : ℝ)..ε, exp (-a * t ^ 2 / 2) * saddlePoly R t) +
        (∫ t in (0 : ℝ)..ε, exp (-a * t ^ 2 / 2) * saddleRem R t) := by
    simp_rw [show ∀ t : ℝ, exp (-a * t ^ 2 / 2) * (exp (saddleF2 R t) * cos (saddleF1 R t)) =
      exp (-a * t ^ 2 / 2) + exp (-a * t ^ 2 / 2) * saddlePoly R t +
        exp (-a * t ^ 2 / 2) * saddleRem R t from fun t ↦ by rw [saddleRem_def]; ring]
    rw [intervalIntegral.integral_add (hi0.add hiP) hiR, intervalIntegral.integral_add hi0 hiP]
  obtain ⟨hg0, hg2, hg3, -, -, -⟩ := gamma_half_ratios
  have hfull0 : sqrt (2 * a / Real.pi) * (∫ t in Ioi (0 : ℝ), exp (-a * t ^ 2 / 2)) = 1 := by
    have hm0 := sqrt_two_mul_div_pi_mul_integral_even 0 ha
    rw [Nat.cast_zero, zero_add, hg0] at hm0; simpa using hm0
  have hfullP : sqrt (2 * a / Real.pi) *
      (∫ t in Ioi (0 : ℝ), exp (-a * t ^ 2 / 2) * saddlePoly R t) =
      saddleC4 R / (8 * a ^ 2) - 5 * saddleC3 R ^ 2 / (24 * a ^ 3) := by
    have hint4 := (integrableOn_pow_mul_exp_neg_mul_sq 4 ha).const_mul (saddleC4 R / 24)
    have hint6 := (integrableOn_pow_mul_exp_neg_mul_sq 6 ha).const_mul (saddleC3 R ^ 2 / 72)
    have hc : (∫ t in Ioi (0 : ℝ), exp (-a * t ^ 2 / 2) * saddlePoly R t) =
        ∫ t in Ioi (0 : ℝ), (saddleC4 R / 24 * (t ^ 4 * exp (-a * t ^ 2 / 2)) -
          saddleC3 R ^ 2 / 72 * (t ^ 6 * exp (-a * t ^ 2 / 2))) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [saddlePoly_def]; ring
    have hm2 := sqrt_two_mul_div_pi_mul_integral_even 2 ha
    have hm3 := sqrt_two_mul_div_pi_mul_integral_even 3 ha
    simp only [Nat.cast_ofNat] at hm2 hm3; rw [hg2] at hm2; rw [hg3] at hm3
    rw [hc, integral_sub hint4 hint6, integral_const_mul, integral_const_mul]
    calc sqrt (2 * a / Real.pi) *
          (saddleC4 R / 24 * (∫ t in Ioi (0 : ℝ), t ^ 4 * exp (-a * t ^ 2 / 2)) -
            saddleC3 R ^ 2 / 72 * (∫ t in Ioi (0 : ℝ), t ^ 6 * exp (-a * t ^ 2 / 2)))
        = saddleC4 R / 24 *
            (sqrt (2 * a / Real.pi) * ∫ t in Ioi (0 : ℝ), t ^ (2 * 2) * exp (-a * t ^ 2 / 2)) -
          saddleC3 R ^ 2 / 72 *
            (sqrt (2 * a / Real.pi) * ∫ t in Ioi (0 : ℝ), t ^ (2 * 3) * exp (-a * t ^ 2 / 2)) := by
          ring_nf
      _ = saddleC4 R / (8 * a ^ 2) - 5 * saddleC3 R ^ 2 / (24 * a ^ 3) := by
          rw [hm2, hm3]; field_simp [ha.ne']; ring
  have hint_g0 : IntegrableOn (fun t : ℝ ↦ exp (-a * t ^ 2 / 2)) (Ioi 0) := by
    simpa using integrableOn_pow_mul_exp_neg_mul_sq 0 ha
  have hint_P : IntegrableOn (fun t : ℝ ↦ exp (-a * t ^ 2 / 2) * saddlePoly R t) (Ioi 0) :=
    IntegrableOn.congr_fun
      (((integrableOn_pow_mul_exp_neg_mul_sq 4 ha).const_mul (saddleC4 R / 24)).sub
        ((integrableOn_pow_mul_exp_neg_mul_sq 6 ha).const_mul (saddleC3 R ^ 2 / 72)))
      (fun t _ ↦ by dsimp; rw [saddlePoly_def]; ring) measurableSet_Ioi
  have hdiff :
      sqrt (2 * a / Real.pi) *
          (∫ t in (0 : ℝ)..ε, exp (-a * t ^ 2 / 2) * (exp (saddleF2 R t) * cos (saddleF1 R t))) -
        bellAuxQ R =
      -(sqrt (2 * a / Real.pi) * ∫ t in Ioi ε, exp (-a * t ^ 2 / 2)) +
      sqrt (2 * a / Real.pi) * (∫ t in (0 : ℝ)..ε, exp (-a * t ^ 2 / 2) * saddleRem R t) -
      sqrt (2 * a / Real.pi) * (∫ t in Ioi ε, exp (-a * t ^ 2 / 2) * saddlePoly R t) := by
    rw [hsplit_int, bellAuxQ_eq_one_add_moments hR0, ← hfull0, ← hfullP,
      ← intervalIntegral_add_integral_Ioi hε_pos.le hint_g0,
      ← intervalIntegral_add_integral_Ioi hε_pos.le hint_P]
    dsimp [a]; ring
  have habs_rem :
      |sqrt (2 * a / Real.pi) * (∫ t in (0 : ℝ)..ε, exp (-a * t ^ 2 / 2) * saddleRem R t)| ≤
        sqrt (2 * a / Real.pi) * (∫ t in (0 : ℝ)..ε, exp (-a * t ^ 2 / 2) * |saddleRem R t|) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (intervalIntegral.abs_integral_le_integral_abs hε_pos.le).trans_eq <|
      intervalIntegral.integral_congr fun t _ ↦ by rw [abs_mul, abs_of_pos (exp_pos _)]
  have htail0_nonneg : 0 ≤ sqrt (2 * a / Real.pi) * ∫ t in Ioi ε, exp (-a * t ^ 2 / 2) :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ exp_nonneg _)
  have htri :
      |-(sqrt (2 * a / Real.pi) * ∫ t in Ioi ε, exp (-a * t ^ 2 / 2)) +
          sqrt (2 * a / Real.pi) * (∫ t in (0 : ℝ)..ε, exp (-a * t ^ 2 / 2) * saddleRem R t) -
          sqrt (2 * a / Real.pi) * (∫ t in Ioi ε, exp (-a * t ^ 2 / 2) * saddlePoly R t)| ≤
        sqrt (2 * a / Real.pi) * (∫ t in Ioi ε, exp (-a * t ^ 2 / 2)) +
        |sqrt (2 * a / Real.pi) * (∫ t in (0 : ℝ)..ε, exp (-a * t ^ 2 / 2) * saddleRem R t)| +
        |sqrt (2 * a / Real.pi) * (∫ t in Ioi ε, exp (-a * t ^ 2 / 2) * saddlePoly R t)| := by
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
    rw [abs_neg, abs_of_nonneg htail0_nonneg]
  rw [hdiff]
  linarith [htri, gaussian_tail_bound hR hε_pos,
    habs_rem.trans (saddleRem_integral_bound hR hε_pos hε_lt),
    saddlePoly_tail_bound hR hε_pos hεR]

/-- Saddle-point error bound for $\mathrm{Re}(J_1) / E_n - q_n$: for $R = W_0(n + 1) \ge 5$ and
$0 < \varepsilon < 1$ satisfying $\varepsilon^2 e^R > 5$, the difference between the normalized
vertical contour integral $\mathrm{Re}(J_1) / E_n$ and $q_n = Q(R)$ is bounded by the sum of the
Gaussian tail, Taylor remainder, and incomplete Gamma polynomial tail terms. -/
theorem abs_re_bellContourJ1_div_bellAsympE_sub_bellSeqQ_le {n : ℕ} {ε : ℝ}
    (hR : 5 ≤ Real.lambertW ((n : ℝ) + 1)) (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hεR : 5 < ε ^ 2 * Real.exp (Real.lambertW ((n : ℝ) + 1))) :
    |(bellContourJ1 n (Real.lambertW ((n : ℝ) + 1)) ε).re / bellAsympE n - bellSeqQ n| ≤
      Real.sqrt (2 / Real.pi) * (1 / ε) *
        Real.exp (-1 / 2 * ε ^ 2 * Real.exp (Real.lambertW ((n : ℝ) + 1)) -
          1 / 2 * Real.lambertW ((n : ℝ) + 1)) +
      6 / 5 * Real.exp (Real.exp (Real.lambertW ((n : ℝ) + 1)) * ε ^ 4 / 22 -
        2 * Real.lambertW ((n : ℝ) + 1)) +
      ε ^ 7 * Real.exp (-1 / 2 * ε ^ 2 * Real.exp (Real.lambertW ((n : ℝ) + 1)) +
        5 / 2 * Real.lambertW ((n : ℝ) + 1)) /
        (30 * (ε ^ 2 * Real.exp (Real.lambertW ((n : ℝ) + 1)) - 5)) := by
  rw [re_bellContourJ1_div_bellAsympE_eq hε_pos.le, bellSeqQ_def]
  exact core_saddle_integral_bound hR hε_pos hε_lt hεR

/-- Complex-norm saddle-point error bound for $J_1 / E_n$: for $R = W_0(n + 1) \ge 5$ and
$0 < \varepsilon < 1$ satisfying $\varepsilon^2 e^R > 5$,
$$\left\| \frac{J_1}{E_n} - \left(1 - \frac{e^{-R}}{12}
  \frac{1 - \frac{3}{2R} - \frac{10}{R^2} - \frac{9}{R^3} + \frac{1}{R^4}}
  {\left(1 + \frac{1}{R}\right)^3}\right) \right\|$$
is bounded by the explicit three-term saddle-point error estimate. -/
theorem norm_bellContourJ1_div_bellAsympE_sub_le {n : ℕ} {ε : ℝ}
    (hR : 5 ≤ Real.lambertW ((n : ℝ) + 1)) (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hεR : 5 < ε ^ 2 * Real.exp (Real.lambertW ((n : ℝ) + 1))) :
    ‖bellContourJ1 n (Real.lambertW ((n : ℝ) + 1)) ε / (bellAsympE n : ℂ) -
        ((1 - Real.exp (-Real.lambertW ((n : ℝ) + 1)) / 12 *
          ((1 - 3 / (2 * Real.lambertW ((n : ℝ) + 1)) -
            10 / Real.lambertW ((n : ℝ) + 1) ^ 2 -
            9 / Real.lambertW ((n : ℝ) + 1) ^ 3 +
            1 / Real.lambertW ((n : ℝ) + 1) ^ 4) /
            (1 + 1 / Real.lambertW ((n : ℝ) + 1)) ^ 3) : ℝ) : ℂ)‖ ≤
      Real.sqrt (2 / Real.pi) * (1 / ε) *
        Real.exp (-1 / 2 * ε ^ 2 * Real.exp (Real.lambertW ((n : ℝ) + 1)) -
          1 / 2 * Real.lambertW ((n : ℝ) + 1)) +
      6 / 5 * Real.exp (Real.exp (Real.lambertW ((n : ℝ) + 1)) * ε ^ 4 / 22 -
        2 * Real.lambertW ((n : ℝ) + 1)) +
      ε ^ 7 * Real.exp (-1 / 2 * ε ^ 2 * Real.exp (Real.lambertW ((n : ℝ) + 1)) +
        5 / 2 * Real.lambertW ((n : ℝ) + 1)) /
        (30 * (ε ^ 2 * Real.exp (Real.lambertW ((n : ℝ) + 1)) - 5)) := by
  set R : ℝ := Real.lambertW ((n : ℝ) + 1)
  have hR0 : 0 < R := by linarith
  have hJ1_real : bellContourJ1 n R ε = ((bellContourJ1 n R ε).re : ℂ) := by
    apply Complex.ext <;> simp [im_bellContourJ1_eq_zero hR0 hε_pos.le]
  have hq_eq : (1 - exp (-R) / 12 *
      ((1 - 3 / (2 * R) - 10 / R ^ 2 - 9 / R ^ 3 + 1 / R ^ 4) / (1 + 1 / R) ^ 3)) =
      bellSeqQ n := by
    rw [bellSeqQ_def, bellAuxQ_def]; dsimp [R]; field_simp [show 1 + 1 / R ≠ 0 by positivity]
  rw [hJ1_real, hq_eq, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact abs_re_bellContourJ1_div_bellAsympE_sub_bellSeqQ_le hR hε_pos hε_lt hεR

/-- Specialized saddle-point error bound at $\varepsilon = \frac{3}{2} e^{-W_0(n + 1) / 4}$:
whenever $5 \le W_0(n + 1)$,
$$\left| \frac{\mathrm{Re}(J_1)}{E_n} - q_n \right| \le 1.55 \, e^{-2 W_0(n + 1)}.$$ -/
theorem abs_re_bellContourJ1_div_bellAsympE_sub_bellSeqQ_le_opt {n : ℕ}
    (hR : 5 ≤ Real.lambertW ((n : ℝ) + 1)) :
    |(bellContourJ1 n (Real.lambertW ((n : ℝ) + 1))
        ((3 / 2 : ℝ) * Real.exp (-Real.lambertW ((n : ℝ) + 1) / 4))).re /
        bellAsympE n - bellSeqQ n| ≤
      1.55 * Real.exp (-2 * Real.lambertW ((n : ℝ) + 1)) := by
  set R : ℝ := Real.lambertW ((n : ℝ) + 1)
  set ε : ℝ := (3 / 2 : ℝ) * exp (-R / 4)
  have he1 : 2.71828 < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have he5 : 148.412 < exp 5 := by
    rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ he1 (by norm_num) (by norm_num))
  have he52 : 12.182 < exp (5 / 2) :=
    lt_of_pow_lt_pow_left₀ 2 (exp_nonneg _) <| by
      rw [sq (exp _), ← exp_add, show (5 / 2 : ℝ) + 5 / 2 = 5 by norm_num]
      linarith [show (12.182 : ℝ) ^ 2 < 148.412 by norm_num]
  have he54 : 3.49 < exp (5 / 4) :=
    lt_of_pow_lt_pow_left₀ 4 (exp_nonneg _) <| by
      rw [← exp_nat_mul, show (4 : ℕ) * (5 / 4 : ℝ) = 5 by norm_num]
      linarith [show (3.49 : ℝ) ^ 4 < 148.412 by norm_num]
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_lt : ε < 1 := by
    have hexp_le : exp (-R / 4) ≤ (3.49 : ℝ)⁻¹ :=
      (exp_le_exp.mpr (show -R / 4 ≤ -(5 / 4 : ℝ) by linarith)).trans <|
        (exp_neg _).le.trans (inv_anti₀ (by norm_num) he54.le)
    dsimp [ε]; linarith
  have hε2R : ε ^ 2 * exp R = 9 / 4 * exp (R / 2) := by
    dsimp [ε]; rw [mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]; ring_nf
  have hR2_ge : 12.182 * (1 + (R - 5) / 2) ≤ exp (R / 2) := by
    rw [show exp (R / 2) = exp (5 / 2) * exp ((R - 5) / 2) by rw [← exp_add]; ring_nf]
    exact mul_le_mul he52.le (by simpa [add_comm] using add_one_le_exp ((R - 5) / 2))
      (by linarith) (exp_nonneg _)
  have hεR : 5 < ε ^ 2 * exp R := by rw [hε2R]; linarith
  have hmain := abs_re_bellContourJ1_div_bellAsympE_sub_bellSeqQ_le hR hε_pos hε_lt hεR
  change |(bellContourJ1 n R ε).re / bellAsympE n - bellSeqQ n| ≤ _ at hmain
  have ht1 : sqrt (2 / Real.pi) * (1 / ε) * exp (-1 / 2 * ε ^ 2 * exp R - 1 / 2 * R) ≤
      1 / 90 * exp (-2 * R) := by
    have hrew : sqrt (2 / Real.pi) * (1 / ε) * exp (-1 / 2 * ε ^ 2 * exp R - 1 / 2 * R) =
        (sqrt (2 / Real.pi) * (2 / 3)) * exp (-9 / 8 * exp (R / 2) + 7 / 4 * R) * exp (-2 * R) := by
      rw [mul_assoc (-1 / 2 : ℝ), hε2R]; dsimp [ε]
      rw [show (1 : ℝ) / ((3 / 2) * exp (-R / 4)) =
          (2 / 3) * exp (R / 4) by rw [neg_div, exp_neg]; field_simp]
      calc sqrt (2 / Real.pi) * (2 / 3 * exp (R / 4)) *
            exp (-1 / 2 * (9 / 4 * exp (R / 2)) - 1 / 2 * R)
          = (sqrt (2 / Real.pi) * (2 / 3)) *
              (exp (R / 4) * exp (-1 / 2 * (9 / 4 * exp (R / 2)) - 1 / 2 * R)) := by ring
        _ = (sqrt (2 / Real.pi) * (2 / 3)) *
              (exp (-9 / 8 * exp (R / 2) + 7 / 4 * R) * exp (-2 * R)) := by
            rw [← exp_add, ← exp_add]; ring_nf
        _ = _ := by ring
    have hc1 : sqrt (2 / Real.pi) * (2 / 3) ≤ 3 / 5 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [mul_pow, sq_sqrt (by positivity),
        show 2 / Real.pi * (2 / 3) ^ 2 = 8 / (9 * Real.pi) by ring, div_le_iff₀ (by positivity)]
      linarith [pi_gt_three]
    have hexp1 : exp (-9 / 8 * exp (R / 2) + 7 / 4 * R) ≤ 1 / 54 := by
      calc exp (-9 / 8 * exp (R / 2) + 7 / 4 * R) ≤ exp (-(4 : ℝ)) := exp_le_exp.mpr (by linarith)
        _ = (exp 1 ^ 4)⁻¹ := by rw [exp_neg, show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, exp_nat_mul]
        _ ≤ ((2.71828 : ℝ) ^ 4)⁻¹ :=
            inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) he1.le 4)
        _ ≤ 1 / 54 := by norm_num
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hc1 hexp1 (exp_nonneg _) (by norm_num))
      (exp_nonneg _)).trans_eq (by ring)
  have ht2 : 6 / 5 * exp (exp R * ε ^ 4 / 22 - 2 * R) ≤ 1.511 * exp (-2 * R) := by
    have hε4 : exp R * ε ^ 4 / 22 - 2 * R = 81 / 352 + (-2 * R) := by
      dsimp [ε]
      have h4 : (exp (-R / 4)) ^ 4 = exp (-R) := by rw [← exp_nat_mul]; ring_nf
      rw [mul_pow, h4, show exp R * ((3 / 2 : ℝ) ^ 4 * exp (-R)) =
          (81 / 16 : ℝ) * (exp R * exp (-R)) by ring, ← exp_add, add_neg_cancel, exp_zero]; ring
    rw [hε4, exp_add, ← mul_assoc]
    have hb := Real.exp_bound' (x := (81 / 352 : ℝ)) (by norm_num) (by norm_num)
      (n := 4) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    exact mul_le_mul_of_nonneg_right (by linarith) (exp_nonneg _)
  have ht3 : ε ^ 7 * exp (-1 / 2 * ε ^ 2 * exp R + 5 / 2 * R) / (30 * (ε ^ 2 * exp R - 5)) ≤
      0.027 * exp (-2 * R) := by
    have hrew : ε ^ 7 * exp (-1 / 2 * ε ^ 2 * exp R + 5 / 2 * R) / (30 * (ε ^ 2 * exp R - 5)) =
        (729 / 1280 * (exp (-9 / 8 * exp (R / 2) + 11 / 4 * R) / (9 / 4 * exp (R / 2) - 5))) *
          exp (-2 * R) := by
      rw [mul_assoc (-1 / 2 : ℝ), hε2R]; dsimp [ε]; rw [mul_pow, ← exp_nat_mul]
      calc (3 / 2 : ℝ) ^ 7 * exp ((7 : ℕ) * (-R / 4)) *
            exp (-1 / 2 * (9 / 4 * exp (R / 2)) + 5 / 2 * R) / (30 * (9 / 4 * exp (R / 2) - 5))
          = 729 / 1280 *
              ((exp ((7 : ℕ) * (-R / 4)) * exp (-1 / 2 * (9 / 4 * exp (R / 2)) + 5 / 2 * R)) /
                (9 / 4 * exp (R / 2) - 5)) := by
            field_simp [show 9 / 4 * exp (R / 2) - 5 ≠ 0 by linarith]; ring
        _ = 729 / 1280 *
              ((exp (-9 / 8 * exp (R / 2) + 11 / 4 * R) * exp (-2 * R)) /
                (9 / 4 * exp (R / 2) - 5)) := by rw [← exp_add, ← exp_add]; push_cast; ring_nf
        _ = _ := by ring
    have hexp3 : exp (-9 / 8 * exp (R / 2) + 11 / 4 * R) ≤ 1.052 := by
      have hb := Real.exp_bound' (x := (1 / 20 : ℝ)) (by norm_num) (by norm_num)
        (n := 3) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
      exact (exp_le_exp.mpr (show -9 / 8 * exp (R / 2) + 11 / 4 * R ≤ 1 / 20 by linarith)).trans
        (by linarith)
    have hq3 : 729 / 1280 *
        (exp (-9 / 8 * exp (R / 2) + 11 / 4 * R) / (9 / 4 * exp (R / 2) - 5)) ≤ 0.027 := by
      have hdiv : exp (-9 / 8 * exp (R / 2) + 11 / 4 * R) / (9 / 4 * exp (R / 2) - 5) ≤
          1.052 / 22.4 := div_le_div₀ (by norm_num) hexp3 (by norm_num) (by linarith)
      linarith
    rw [hrew]; exact mul_le_mul_of_nonneg_right hq3 (exp_nonneg _)
  linarith [exp_nonneg (-2 * R)]

/-- Complex-norm counterpart of the specialized $1.55 \, e^{-2 W_0(n + 1)}$ saddle-point bound at
$\varepsilon = \frac{3}{2} e^{-W_0(n + 1) / 4}$ for $5 \le W_0(n + 1)$. -/
theorem norm_bellContourJ1_div_bellAsympE_sub_bellSeqQ_le_opt {n : ℕ}
    (hR : 5 ≤ Real.lambertW ((n : ℝ) + 1)) :
    ‖bellContourJ1 n (Real.lambertW ((n : ℝ) + 1))
        ((3 / 2 : ℝ) * Real.exp (-Real.lambertW ((n : ℝ) + 1) / 4)) /
        (bellAsympE n : ℂ) - (bellSeqQ n : ℂ)‖ ≤
      1.55 * Real.exp (-2 * Real.lambertW ((n : ℝ) + 1)) := by
  set R : ℝ := Real.lambertW ((n : ℝ) + 1)
  set ε : ℝ := (3 / 2 : ℝ) * exp (-R / 4)
  have hR0 : 0 < R := by linarith
  have hε0 : 0 ≤ ε := by dsimp [ε]; positivity
  have hJ1_real : bellContourJ1 n R ε = ((bellContourJ1 n R ε).re : ℂ) := by
    apply Complex.ext <;> simp [im_bellContourJ1_eq_zero hR0 hε0]
  rw [hJ1_real, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_re_bellContourJ1_div_bellAsympE_sub_bellSeqQ_le_opt hR

end Papers.arxiv_2408_14182
