module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. Dowker, "On a closed formula for a
   log-sine integral", arXiv:2403.14644 (arXiv:2403.14644v1), https://arxiv.org/abs/2403.14644.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MultipleSine.Basic
public import Papers.arxiv_2403_14644.NewmanCalculation

import PaperLib.Analysis.SpecialFunctions.Clausen
import PaperLib.Analysis.SpecialFunctions.LogSineGenerating
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ZetaValues

/-!
# Special Values, Kurokawa's Multiple Sine Function, and Cauchy's Repeated Integral

This module formalizes Section 3 of J. S. Dowker, *On a closed formula for a log-sine integral*
(`arXiv:2403.14644v1`), under standard Lean axioms. We evaluate Newman's repeated integrals
$\Upsilon^2(\pi/2), \dots, \Upsilon^5(\pi/2)$ and the log-sine moments
$I(0, \pi/2), I(1, \pi/2), I(2, \pi/2)$, disproving the printed expression for $I(1, \pi/2)$;
establish the cotangent integration-by-parts identity $\int_0^x t^{M+1}\cot t\,dt =
x^{M+1}\log(\sin x) - (M+1)I(M,x)$ on $[0, \pi)$ while refuting the printed `+(M+1)I(M,x)` sign;
define Kurokawa's logarithmic primitive multiple sine function $\log \mathcal{S}_r(z) =
\int_0^z y^{r-1} \pi \cot(\pi y)\,dy$ on $(-1, 1)$, prove non-integrability across $y = 1$ in
the printed $\int_0^r$ upper limit, bridge $r = 2$ to `Complex.normSineTwo`, and prove the
  Crandall–Buhler closed evaluations at $z = 1/2$; and establish Cauchy's repeated-integral formula
  for $\Upsilon^n(x)$ with $-\frac{1}{(n - 2)!}$, refuting both the literal printed $+\frac{1}{(n -
  1)!}$ display (at $n = 2, 3$) and the sign-restored $-\frac{1}{(n - 1)!}$ denominator (at $n = 3,
  4$), together with the two-sided binomial inversion between $\Upsilon^n(x)$ and $I(m, x)$.

## Main declarations

- `clausen_two_pi`, `clausen_three_pi`, `clausen_four_pi`, `clausen_five_pi`: Clausen values at
  $\pi$.
- `upsilon_two_pi_div_two`, `upsilon_three_pi_div_two`, `upsilon_four_pi_div_two`,
  `upsilon_five_pi_div_two`: Newman's evaluations $\Upsilon^2(\pi/2), \dots, \Upsilon^5(\pi/2)$.
- `logSineMoment_zero_pi_div_two`, `logSineMoment_one_pi_div_two`,
  `logSineMoment_two_pi_div_two`, `not_logSineMoment_one_pi_div_two_printed`: evaluations of
  $I(0, \pi/2), I(1, \pi/2), I(2, \pi/2)$ and counterexample to printed $I(1, \pi/2)$.
- `integral_pow_mul_cot_eq_of_Icc`, `integral_pow_mul_cot_eq_sub`,
  `not_integral_pow_mul_cot_printed_sign`: cotangent integration by parts on $[a, b] \subset
  (0, \pi)$ and $[0, x) \subset [0, \pi)$, and counterexample to the printed `+` sign.
- `logPrimitiveMultipleSine`, `not_intervalIntegrable_pow_mul_pi_cot_pi_of_two_le`,
  `logPrimitiveMultipleSine_eq_sub`, `exp_neg_logPrimitiveMultipleSine_two_eq_normSineTwo`,
  `logPrimitiveMultipleSine_half_eq_logSineMoment`, `logPrimitiveMultipleSine_even_half`,
  `logPrimitiveMultipleSine_odd_half`, `logPrimitiveMultipleSine_two_half`,
  `logPrimitiveMultipleSine_three_half`: Kurokawa's primitive multiple sine
  $\log \mathcal{S}_r(z)$, pole obstruction for $\int_0^r$, bridge to `Complex.normSineTwo`, and
  Crandall–Buhler closed evaluations at $z = 1/2$.
- `upsilon_eq_cauchy_integral`, `not_upsilon_two_printed_cauchy_at_pi_div_two`,
  `not_upsilon_three_printed_cauchy_at_pi_div_two`,
  `not_upsilon_three_neg_printed_cauchy_at_pi_div_two`,
  `not_upsilon_four_neg_printed_cauchy_at_pi_div_two`, `upsilon_eq_alt_sum_logSineMoment`,
  `logSineMoment_eq_sum_upsilon_of_cauchy`: repaired Cauchy repeated-integral formula for
  $\Upsilon^n(x)$ with $-\frac{1}{(n - 2)!}$, counterexamples to the printed $+\frac{1}{(n - 1)!}$
  and sign-restored $-\frac{1}{(n - 1)!}$ expressions, alternating moment expansion, and two-sided
  binomial inversion back to $I(M, x)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.14644v1`), Section 3:
- Lines 2489–2495: `upsilon_two_pi_div_two` through `upsilon_five_pi_div_two`.
- Line 2500 (repaired statement and counterexample): `logSineMoment_one_pi_div_two`,
  `logSineMoment_two_pi_div_two`, `not_logSineMoment_one_pi_div_two_printed`.
- Line 2506 (repaired sign and counterexample): `integral_pow_mul_cot_eq_of_Icc`,
  `integral_pow_mul_cot_eq_sub`, `not_integral_pow_mul_cot_printed_sign`.
- Lines 2510–2515 (repaired upper limit $z$, pole obstruction on $\int_0^r$, and $z = 1/2$):
  `logPrimitiveMultipleSine`, `not_intervalIntegrable_pow_mul_pi_cot_pi_of_two_le`,
  `logPrimitiveMultipleSine_eq_sub`, `exp_neg_logPrimitiveMultipleSine_two_eq_normSineTwo`,
  `logPrimitiveMultipleSine_half_eq_logSineMoment`, `logPrimitiveMultipleSine_even_half`,
  `logPrimitiveMultipleSine_odd_half`, `logPrimitiveMultipleSine_two_half`,
  `logPrimitiveMultipleSine_three_half`.
- Lines 2519–2523 (repaired $-\frac{1}{(n - 2)!}$ factor, counterexamples, alternating moment sum,
  and binomial inversion): `upsilon_eq_cauchy_integral`,
  `not_upsilon_two_printed_cauchy_at_pi_div_two`,
  `not_upsilon_three_printed_cauchy_at_pi_div_two`,
  `not_upsilon_three_neg_printed_cauchy_at_pi_div_two`,
  `not_upsilon_four_neg_printed_cauchy_at_pi_div_two`, `upsilon_eq_alt_sum_logSineMoment`,
  `logSineMoment_eq_sum_upsilon_of_cauchy`.

## Formalization notes

1. Section 3 (line 2500) prints
   $I(1, \pi/2) = -\frac{\pi^3}{24}\log 2 + \frac{3\pi}{16}\zeta(3)$ (which equals $I(2, \pi/2)$)
   instead of $-\frac{\pi^2}{8}\log 2 + \frac{7}{16}\mathrm{Re}\,\zeta(3)$;
   `logSineMoment_one_pi_div_two` and `logSineMoment_two_pi_div_two` prove both exact values and
   `not_logSineMoment_one_pi_div_two_printed` refutes the printed display.
2. Section 3 (line 2506) prints $\int_0^x t^{M+1}\cot t\,dt = x^{M+1}\log(\sin x) +
   (M+1)I(M,x)$, reversing the sign of $(M + 1)I(M, x)$ from the product rule;
   `integral_pow_mul_cot_eq_sub` proves the identity with $-(M + 1)I(M, x)$ on $[0, \pi)$ and
   `not_integral_pow_mul_cot_printed_sign` disproves the printed `+` sign at $M = 0, x = \pi/2$.
3. Section 3 (line 2510) prints upper integration limit $r$ in $\int_0^r y^{r-1}\pi\cot(\pi y)\,dy$
   instead of $z$; for every $r \ge 2$ the integrand has a simple pole at $y = 1$ and is not
   interval integrable on $[0, r]$ (`not_intervalIntegrable_pow_mul_pi_cot_pi_of_two_le`), whereas
   replacing the upper limit by $z \in (-1, 1)$ gives Kurokawa's primitive multiple sine
   (`exp_neg_logPrimitiveMultipleSine_two_eq_normSineTwo`).
4. Section 3 (line 2519) prints $\frac{1}{(n-1)!}\int_0^x (x-y)^{n-2}\log|\sin y|\,dy$, omitting
   the leading minus sign from $\Upsilon(x) = -\int_0^x \log|\sin y|\,dy$ and writing $(n - 1)!$
   instead of $(n - 2)!$; `upsilon_eq_cauchy_integral` proves Cauchy's repeated-integral identity
   with $-\frac{1}{(n-2)!}$, `not_upsilon_two_printed_cauchy_at_pi_div_two` and
   `not_upsilon_three_printed_cauchy_at_pi_div_two` refute the literal printed display at $n = 2, 3$
   and $x = \pi / 2$, and `not_upsilon_three_neg_printed_cauchy_at_pi_div_two` and
   `not_upsilon_four_neg_printed_cauchy_at_pi_div_two` show that even after restoring the leading
   minus sign, the $(n - 1)!$ denominator disagrees with $\Upsilon^n(\pi / 2)$ for $n = 3, 4$.
-/

@[expose] public section

namespace Papers.arxiv_2403_14644

open Filter Finset MeasureTheory Set
open scoped Topology

/-! ### Clausen values at $\pi$ and Newman's evaluations at $\pi / 2$ -/

/-- Exact value $\mathrm{Cl}_2(\pi) = 0$. -/
theorem clausen_two_pi : Real.multipleClausen [2] Real.pi = 0 :=
  multipleClausen_even_pi 1

/-- Exact value $\mathrm{Cl}_4(\pi) = 0$. -/
theorem clausen_four_pi : Real.multipleClausen [4] Real.pi = 0 :=
  multipleClausen_even_pi 2

/-- Exact value $\mathrm{Cl}_3(\pi) = -\frac{3}{4}\mathrm{Re}\,\zeta(3)$. -/
theorem clausen_three_pi :
    Real.multipleClausen [3] Real.pi = -(3 / 4 : ℝ) * (riemannZeta (3 : ℂ)).re := by
  have h := multipleClausen_odd_pi (by decide : 1 ≤ 1)
  norm_num at h ⊢; exact h

/-- Exact value $\mathrm{Cl}_5(\pi) = -\frac{15}{16}\mathrm{Re}\,\zeta(5)$. -/
theorem clausen_five_pi :
    Real.multipleClausen [5] Real.pi = -(15 / 16 : ℝ) * (riemannZeta (5 : ℂ)).re := by
  have h := multipleClausen_odd_pi (by decide : 1 ≤ 2)
  norm_num at h ⊢; exact h

private lemma re_riemannZeta_three_gt_one : 1 < (riemannZeta (3 : ℂ)).re := by
  have hsumm : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℝ) ^ 3)) := by
    have h := ((Real.summable_one_div_nat_pow (p := 3)).mpr (by decide)).comp_injective
      (add_left_injective 1)
    exact h.congr fun k ↦ by simp
  have hle := hsumm.sum_le_tsum (Finset.range 2) (fun _ _ ↦ by positivity)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hle
  have h98 : (9 / 8 : ℝ) ≤ ∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ 3) := by
    simpa only [one_div] using le_trans (by norm_num) hle
  have hzeta : MultipleZeta.multipleZeta [3] = ∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ 3) :=
    MultipleZeta.multipleZeta_singleton 3
  have heq := congrArg Complex.re
    (MultipleZeta.multipleZeta_singleton_eq_riemannZeta (by decide : 2 ≤ 3))
  simp only [Complex.ofReal_re, Nat.cast_ofNat] at heq
  linarith

/-- Newman's evaluation $\Upsilon^2(\pi / 2) = \frac{\pi}{2}\log 2$. -/
theorem upsilon_two_pi_div_two :
    upsilon 2 (Real.pi / 2) = Real.pi / 2 * Real.log 2 := by
  rw [upsilon_eq_newman (by decide : 2 ≤ 2) (Real.pi / 2)]
  have hempty : (Finset.Icc 3 2).filter Odd = ∅ := by decide
  rw [hempty, Finset.sum_empty, show 2 * (Real.pi / 2) = Real.pi by ring, clausen_two_pi]
  norm_num

/-- Newman's evaluation
$\Upsilon^3(\pi / 2) = \frac{\pi^2}{8}\log 2 + \frac{7}{16}\mathrm{Re}\,\zeta(3)$. -/
theorem upsilon_three_pi_div_two :
    upsilon 3 (Real.pi / 2) =
      Real.pi ^ 2 / 8 * Real.log 2 + 7 / 16 * (riemannZeta (3 : ℂ)).re := by
  rw [upsilon_eq_newman (by decide : 2 ≤ 3) (Real.pi / 2)]
  have hset : (Finset.Icc 3 3).filter Odd = {3} := by decide
  rw [hset, Finset.sum_singleton, show 2 * (Real.pi / 2) = Real.pi by ring, clausen_three_pi]
  norm_num; ring

/-- Newman's evaluation
$\Upsilon^4(\pi / 2) = \frac{\pi^3}{48}\log 2 + \frac{\pi}{8}\mathrm{Re}\,\zeta(3)$. -/
theorem upsilon_four_pi_div_two :
    upsilon 4 (Real.pi / 2) =
      Real.pi ^ 3 / 48 * Real.log 2 + Real.pi / 8 * (riemannZeta (3 : ℂ)).re := by
  rw [upsilon_eq_newman (by decide : 2 ≤ 4) (Real.pi / 2)]
  have hset : (Finset.Icc 3 4).filter Odd = {3} := by decide
  rw [hset, Finset.sum_singleton, show 2 * (Real.pi / 2) = Real.pi by ring, clausen_four_pi]
  norm_num; ring

/-- Newman's evaluation
$\Upsilon^5(\pi / 2) = -\frac{31}{256}\mathrm{Re}\,\zeta(5) + \frac{\pi^2}{32}\mathrm{Re}\,\zeta(3)
  + \frac{\pi^4}{384}\log 2$. -/
theorem upsilon_five_pi_div_two :
    upsilon 5 (Real.pi / 2) =
      -(31 / 256 : ℝ) * (riemannZeta (5 : ℂ)).re + Real.pi ^ 2 / 32 * (riemannZeta (3 : ℂ)).re +
        Real.pi ^ 4 / 384 * Real.log 2 := by
  rw [upsilon_eq_newman (by decide : 2 ≤ 5) (Real.pi / 2)]
  have hset : (Finset.Icc 3 5).filter Odd = {3, 5} := by decide
  rw [hset, Finset.sum_pair (by decide : (3 : ℕ) ≠ 5), show 2 * (Real.pi / 2) = Real.pi by ring,
    clausen_five_pi]
  norm_num; ring

/-! ### Moment evaluations at $\pi / 2$ and counterexample to printed $I(1, \pi / 2)$ -/

/-- Exact value $I(0, \pi / 2) = -\frac{\pi}{2}\log 2$. -/
theorem logSineMoment_zero_pi_div_two :
    logSineMoment 0 (Real.pi / 2) = -(Real.pi / 2 * Real.log 2) := by
  rw [← neg_neg (logSineMoment 0 (Real.pi / 2)), ← upsilonBase_eq_neg_logSineMoment_zero,
    ← upsilon_two, upsilon_two_pi_div_two]

/-- Exact value $I(1, \pi / 2) = -\frac{\pi^2}{8}\log 2 + \frac{7}{16}\mathrm{Re}\,\zeta(3)$. -/
theorem logSineMoment_one_pi_div_two :
    logSineMoment 1 (Real.pi / 2) =
      -(Real.pi ^ 2 / 8 * Real.log 2) + 7 / 16 * (riemannZeta (3 : ℂ)).re := by
  have h := logSineMoment_odd_eq (by decide : 1 ≤ 1) (Real.pi / 2)
  rw [show 2 * 1 - 1 = 1 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, show 2 * (Real.pi / 2) = Real.pi by ring,
    show (0 : ℕ) + 2 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl,
    clausen_two_pi, clausen_three_pi] at h
  norm_num at h
  linarith

/-- Exact value $I(2, \pi / 2) = -\frac{\pi^3}{24}\log 2 + \frac{3\pi}{16}\mathrm{Re}\,\zeta(3)$. -/
theorem logSineMoment_two_pi_div_two :
    logSineMoment 2 (Real.pi / 2) =
      -(Real.pi ^ 3 / 24 * Real.log 2) + 3 * Real.pi / 16 * (riemannZeta (3 : ℂ)).re := by
  have h := logSineMoment_even_eq 1 (Real.pi / 2)
  rw [show 2 * 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, show 2 * (Real.pi / 2) = Real.pi by ring,
    show (0 : ℕ) + 2 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl, show (2 : ℕ) + 2 = 4 by rfl,
    clausen_two_pi, clausen_three_pi, clausen_four_pi] at h
  norm_num at h
  linarith

/-- Counterexample to the printed display
$I(1, \pi/2) = -\frac{\pi^3}{24}\log 2 + \frac{3\pi}{16}\zeta(3)$ in Section 3 (line 2500) of
`arXiv:2403.14644v1`: the printed expression equals $I(2, \pi/2)$ rather than $I(1, \pi/2)$, and
differs strictly from $I(1, \pi/2) = -\frac{\pi^2}{8}\log 2 + \frac{7}{16}\mathrm{Re}\,\zeta(3)$. -/
theorem not_logSineMoment_one_pi_div_two_printed :
    logSineMoment 1 (Real.pi / 2) ≠
      -(Real.pi ^ 3 / 24 * Real.log 2) + 3 * Real.pi / 16 * (riemannZeta (3 : ℂ)).re := by
  rw [logSineMoment_one_pi_div_two]
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 0.7 := Real.log_two_lt_d9.trans (by norm_num)
  have hz3 := re_riemannZeta_three_gt_one
  intro heq
  have hdiff : Real.pi ^ 2 * (Real.pi - 3) / 24 * Real.log 2 =
      (3 * Real.pi - 7) / 16 * (riemannZeta (3 : ℂ)).re := by linarith
  have h1 : Real.pi ^ 2 * (Real.pi - 3) < 1.5 := by nlinarith
  have hlhs_lt : Real.pi ^ 2 * (Real.pi - 3) / 24 * Real.log 2 < 0.05 := by nlinarith
  have hrhs_gt : 0.15 < (3 * Real.pi - 7) / 16 * (riemannZeta (3 : ℂ)).re := by nlinarith
  linarith

/-! ### Cotangent integration by parts on $(0, \pi)$ and $[0, \pi)$ -/

/-- Cotangent integration by parts on every closed subinterval $[a, b] \subset (0, \pi)$:
$$\int_a^b t^{M+1} \cot t\,dt = b^{M+1}\log(\sin b) - a^{M+1}\log(\sin a)
  - (M + 1) \int_a^b t^M \log(\sin t)\,dt.$$ -/
theorem integral_pow_mul_cot_eq_of_Icc (M : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < Real.pi) :
    (∫ t in a..b, t ^ (M + 1) * Real.cot t) =
      b ^ (M + 1) * Real.log (Real.sin b) - a ^ (M + 1) * Real.log (Real.sin a) -
        ((M : ℝ) + 1) * ∫ t in a..b, t ^ M * Real.log (Real.sin t) := by
  have hsin_pos : ∀ t ∈ Set.uIcc a b, 0 < Real.sin t := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    exact Real.sin_pos_of_pos_of_lt_pi (ha.trans_le ht.1) (ht.2.trans_lt hb)
  have hsin_ne : ∀ t ∈ Set.uIcc a b, Real.sin t ≠ 0 := fun t ht ↦ (hsin_pos t ht).ne'
  have hu : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ ↦ x ^ (M + 1))
      (((M : ℝ) + 1) * t ^ M) t := fun t _ ↦ by
    simpa [Nat.add_sub_cancel] using hasDerivAt_pow (M + 1) t
  have hv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ ↦ Real.log (Real.sin x))
      (Real.cot t) t := fun t ht ↦ by
    refine ((Real.hasDerivAt_sin t).log (hsin_ne t ht)).congr_deriv ?_
    rw [Real.cot_eq_cos_div_sin]
  have hu' : IntervalIntegrable (fun t : ℝ ↦ ((M : ℝ) + 1) * t ^ M) volume a b :=
    (continuous_const.mul (continuous_pow M)).intervalIntegrable a b
  have hv' : IntervalIntegrable Real.cot volume a b := by
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.cos t / Real.sin t) (Set.uIcc a b) :=
      Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn hsin_ne
    refine hcont.intervalIntegrable.congr fun t _ ↦ ?_
    exact (Real.cot_eq_cos_div_sin t).symm
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  rw [hibp]
  have heq : (∫ t in a..b, ((M : ℝ) + 1) * t ^ M * Real.log (Real.sin t)) =
      ((M : ℝ) + 1) * ∫ t in a..b, t ^ M * Real.log (Real.sin t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [heq]

private lemma intervalIntegrable_pow_mul_cot (M : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x < Real.pi) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (M + 1) * Real.cot t) volume 0 x := by
  let g : ℝ → ℝ := fun t ↦ if t = 0 then (if M = 0 then 1 else 0) else t ^ (M + 1) * Real.cot t
  have hg_cont : ContinuousOn g (Set.Icc 0 x) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hnhds : 𝓝[Set.Icc 0 x] (0 : ℝ) ≤ 𝓝[>] (0 : ℝ) ⊔ pure 0 := by
        intro s hs
        rw [Filter.mem_sup] at hs
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hs.1
        refine ⟨U, hU, fun y ⟨hyU, hyIcc⟩ ↦ ?_⟩
        rcases eq_or_lt_of_le hyIcc.1 with rfl | hy_pos
        · exact hs.2
        · exact hUsub ⟨hyU, hy_pos⟩
      have hgt : Tendsto (fun t : ℝ ↦ t ^ (M + 1) * Real.cot t) (𝓝[>] (0 : ℝ))
          (𝓝 (if M = 0 then (1 : ℝ) else 0)) := by
        have hsin : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
          Real.tendsto_sin_div_nhdsNE_zero.mono_left
            (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
        have hdiv : Tendsto (fun t : ℝ ↦ t / Real.sin t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          simpa [inv_div] using hsin.inv₀ one_ne_zero
        have hcos : Tendsto Real.cos (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          simpa [Real.cos_zero] using
            Real.continuous_cos.tendsto 0 |>.mono_left nhdsWithin_le_nhds
        have hpow : Tendsto (fun t : ℝ ↦ t ^ M) (𝓝[>] (0 : ℝ))
            (𝓝 (if M = 0 then (1 : ℝ) else 0)) := by
          rcases M with _ | m
          · exact tendsto_const_nhds
          · simpa [Nat.succ_ne_zero] using
              ((continuous_pow (m + 1) : Continuous (fun t : ℝ ↦ t ^ (m + 1))).tendsto 0).mono_left
                nhdsWithin_le_nhds
        have hprod := (hpow.mul hdiv).mul hcos
        simp only [mul_one] at hprod
        refine hprod.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
        rw [Real.cot_eq_cos_div_sin, pow_succ']
        have ht_ne : t ≠ 0 := ht0.ne'
        field_simp [ht_ne]
      have hg0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) := by
        have h0 : g 0 = if M = 0 then (1 : ℝ) else 0 := by simp [g]
        rw [h0]
        refine hgt.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y (hy0 : 0 < y)
        simp [g, hy0.ne']
      exact (hg0.sup (tendsto_pure_nhds g 0)).mono_left hnhds
    · have ht_pi : t < Real.pi := ht.2.trans_lt hxpi
      have hsin_ne : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht_pos ht_pi).ne'
      have hcont_at : ContinuousAt (fun u : ℝ ↦ u ^ (M + 1) * Real.cot u) t := by
        have heq : (fun u : ℝ ↦ u ^ (M + 1) * Real.cot u) =
            fun u : ℝ ↦ u ^ (M + 1) * (Real.cos u / Real.sin u) :=
          funext fun u ↦ by rw [Real.cot_eq_cos_div_sin]
        rw [heq]
        exact (continuous_pow (M + 1)).continuousAt.mul
          (Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt hsin_ne)
      have hev : g =ᶠ[𝓝 t] fun u : ℝ ↦ u ^ (M + 1) * Real.cot u := by
        filter_upwards [Ioi_mem_nhds ht_pos] with u hu
        simp [g, hu.ne']
      exact (hcont_at.congr hev.symm).continuousWithinAt
  refine (hg_cont.intervalIntegrable_of_Icc hx0).congr_ae ?_
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := Measure.ae_ne (volume : Measure ℝ) 0
  filter_upwards [ae_restrict_of_ae hae] with t ht0
  simp [g, ht0]

/-- Exact integration-by-parts relation from $0$ for every $M \in \mathbb{N}$ and $x \in [0, \pi)$:
$$\int_0^x t^{M+1} \cot t\,dt = x^{M+1} \log(\sin x) - (M + 1) I(M, x).$$ -/
theorem integral_pow_mul_cot_eq_sub (M : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x < Real.pi) :
    (∫ t in (0 : ℝ)..x, t ^ (M + 1) * Real.cot t) =
      x ^ (M + 1) * Real.log (Real.sin x) - ((M : ℝ) + 1) * logSineMoment M x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  · have hcot_int := intervalIntegrable_pow_mul_cot M hx0 hxpi
    have hlog_int : IntervalIntegrable (fun t : ℝ ↦ t ^ M * Real.log |Real.sin t|) volume 0 x :=
      intervalIntegrable_pow_mul_log_abs_sin M 0 x
    let F : ℝ → ℝ := fun a ↦ ∫ t in a..x, t ^ (M + 1) * Real.cot t
    let G : ℝ → ℝ := fun a ↦
      x ^ (M + 1) * Real.log (Real.sin x) - a ^ (M + 1) * Real.log (Real.sin a) -
        ((M : ℝ) + 1) * ∫ t in a..x, t ^ M * Real.log |Real.sin t|
    have hFG : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), F a = G a := by
      filter_upwards [Ioo_mem_nhdsGT hx_pos] with a ha
      dsimp only [F, G]
      rw [integral_pow_mul_cot_eq_of_Icc M ha.1 ha.2.le hxpi]
      congr 2
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le ha.2.le] at ht
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (ha.1.le.trans ht.1) (ht.2.trans hxpi.le))]
    have hnhds_sub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.uIcc 0 x] (0 : ℝ) := by
      rw [Set.uIcc_of_le hx_pos.le, nhdsWithin_le_iff]
      filter_upwards [Ioo_mem_nhdsGT hx_pos] with a ha
      exact ⟨ha.1.le, ha.2.le⟩
    have hF_lim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) := by
      have hcont := intervalIntegral.continuousOn_primitive_interval' hcot_int Set.right_mem_uIcc
      have heq : F = fun a ↦ -(∫ t in x..a, t ^ (M + 1) * Real.cot t) :=
        funext fun a ↦ intervalIntegral.integral_symm x a
      rw [heq]
      exact (hcont.neg 0 Set.left_mem_uIcc).tendsto.mono_left hnhds_sub
    have h_mul_log : Tendsto (fun a : ℝ ↦ a ^ (M + 1) * Real.log (Real.sin a))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hsin : Tendsto (fun a : ℝ ↦ Real.sin a / a) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
        Real.tendsto_sin_div_nhdsNE_zero.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
      have hlog_div : Tendsto (fun a : ℝ ↦ Real.log (Real.sin a / a)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hsin
        simpa only [Function.comp_def, Real.log_one] using hcomp
      have hmul_log_div :
          Tendsto (fun a : ℝ ↦ a ^ (M + 1) * Real.log (Real.sin a / a)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hpow : Tendsto (fun a : ℝ ↦ a ^ (M + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using
            ((continuous_pow (M + 1) : Continuous (fun t : ℝ ↦ t ^ (M + 1))).tendsto 0).mono_left
              nhdsWithin_le_nhds
        simpa using hpow.mul hlog_div
      have hpow_log :
          Tendsto (fun a : ℝ ↦ a ^ (M + 1) * Real.log a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h := tendsto_log_mul_rpow_nhdsGT_zero (r := (M + 1 : ℝ)) (by positivity)
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
        rw [show ((M : ℝ) + 1) = ((M + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
          mul_comm]
      have hev : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
          a ^ (M + 1) * Real.log (Real.sin a) =
            a ^ (M + 1) * Real.log (Real.sin a / a) + a ^ (M + 1) * Real.log a := by
        filter_upwards [Ioo_mem_nhdsGT hx_pos] with a ha
        have hsin_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha.1 (ha.2.trans hxpi)
        rw [← mul_add, ← Real.log_mul (div_pos hsin_pos ha.1).ne' ha.1.ne',
          div_mul_cancel₀ _ ha.1.ne']
      simpa only [add_zero] using (hmul_log_div.add hpow_log).congr' (hev.mono fun _ h ↦ h.symm)
    have hlog_lim : Tendsto (fun a : ℝ ↦ ∫ t in a..x, t ^ M * Real.log |Real.sin t|)
        (𝓝[>] (0 : ℝ)) (𝓝 (logSineMoment M x)) := by
      have hcont := intervalIntegral.continuousOn_primitive_interval' hlog_int Set.right_mem_uIcc
      have heq : (fun a ↦ ∫ t in a..x, t ^ M * Real.log |Real.sin t|) =
          fun a ↦ -(∫ t in x..a, t ^ M * Real.log |Real.sin t|) :=
        funext fun a ↦ intervalIntegral.integral_symm x a
      rw [heq, logSineMoment_def, intervalIntegral.integral_symm x 0]
      exact (hcont.neg 0 Set.left_mem_uIcc).tendsto.mono_left hnhds_sub
    have hG_lim : Tendsto G (𝓝[>] (0 : ℝ))
        (𝓝 (x ^ (M + 1) * Real.log (Real.sin x) - ((M : ℝ) + 1) * logSineMoment M x)) := by
      have hc : Tendsto (fun _ : ℝ ↦ ((M : ℝ) + 1)) (𝓝[>] (0 : ℝ)) (𝓝 ((M : ℝ) + 1)) :=
        tendsto_const_nhds
      have h := ((tendsto_const_nhds (x := x ^ (M + 1) * Real.log (Real.sin x))).sub h_mul_log).sub
        (hc.mul hlog_lim)
      simpa [G, sub_zero] using h
    exact tendsto_nhds_unique (hF_lim.congr' hFG) hG_lim

/-- Counterexample to the printed `+` sign in Section 3 (line 2506) of `arXiv:2403.14644v1`:
at $M = 0$ and $x = \pi / 2$, $\int_0^{\pi/2} t \cot t\,dt > 0$, whereas
$(\pi/2)\log(\sin(\pi/2)) + I(0, \pi/2) = -\frac{\pi}{2}\log 2 < 0$. -/
theorem not_integral_pow_mul_cot_printed_sign :
    (∫ t in (0 : ℝ)..(Real.pi / 2), t ^ (0 + 1) * Real.cot t) ≠
      (Real.pi / 2) ^ (0 + 1) * Real.log (Real.sin (Real.pi / 2)) +
        ((0 : ℝ) + 1) * logSineMoment 0 (Real.pi / 2) := by
  rw [integral_pow_mul_cot_eq_sub 0 (by positivity) (by linarith [Real.pi_pos]),
    logSineMoment_zero_pi_div_two]
  simp only [pow_one, Real.sin_pi_div_two, Real.log_one, mul_zero, zero_add, one_mul, zero_sub]
  have hpos : 0 < Real.pi / 2 * Real.log 2 :=
    mul_pos (div_pos Real.pi_pos zero_lt_two) (Real.log_pos (by norm_num))
  linarith

/-! ### Kurokawa's multiple sine function $\log \mathcal{S}_r(z)$ -/

/-- Kurokawa's logarithmic primitive multiple sine function
$$\log \mathcal{S}_r(z) = \int_0^z y^{r-1} \pi \cot(\pi y)\,dy$$
defined for $r \ge 2$ and $z \in (-1, 1)$. -/
noncomputable def logPrimitiveMultipleSine (r : ℕ) (z : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..z, y ^ (r - 1) * (Real.pi * Real.cot (Real.pi * y))

/-- Definitional unfolding of `logPrimitiveMultipleSine`. -/
theorem logPrimitiveMultipleSine_def (r : ℕ) (z : ℝ) :
    logPrimitiveMultipleSine r z =
      ∫ y in (0 : ℝ)..z, y ^ (r - 1) * (Real.pi * Real.cot (Real.pi * y)) := rfl

/-- At $z = 0$, $\log \mathcal{S}_r(0) = 0$. -/
@[simp, grind =]
theorem logPrimitiveMultipleSine_zero (r : ℕ) : logPrimitiveMultipleSine r 0 = 0 := by
  simp [logPrimitiveMultipleSine_def]

/-- For every $r \ge 2$, the integrand $y \mapsto y^{r-1}\pi\cot(\pi y)$ has a simple pole at
$y = 1 \in [0, r]$ and is therefore not interval integrable on $[0, r]$ (refuting the printed upper
limit $\int_0^r$ in Section 3, line 2510 of `arXiv:2403.14644v1`). -/
theorem not_intervalIntegrable_pow_mul_pi_cot_pi_of_two_le {r : ℕ} (hr : 2 ≤ r) :
    ¬IntervalIntegrable (fun y : ℝ ↦ y ^ (r - 1) * (Real.pi * Real.cot (Real.pi * y)))
        volume 0 (r : ℝ) := by
  refine not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := 1) ?_
    (by positivity : (0 : ℝ) ≠ (r : ℝ))
    (Set.Icc_subset_uIcc ⟨zero_le_one, by exact_mod_cast (by omega : 1 ≤ r)⟩)
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 : ℝ) ^ (r - 1) * 2, ?_⟩
  have hmem : Set.Ioo (2 / 3 : ℝ) (4 / 3) ∈ 𝓝 (1 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with y hy hy1
  have hy_ge_half : (1 / 2 : ℝ) ≤ y := by linarith [hy.1]
  have hy_pos : 0 < y := by positivity
  set d : ℝ := y - 1
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hy1
  have hd_abs : |d| < 1 / 3 := by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have hsin_pi : Real.sin (Real.pi * y) = -Real.sin (Real.pi * d) := by
    rw [show Real.pi * y = Real.pi * d + Real.pi by dsimp only [d]; ring, Real.sin_add_pi]
  have hcos_pi : Real.cos (Real.pi * y) = -Real.cos (Real.pi * d) := by
    rw [show Real.pi * y = Real.pi * d + Real.pi by dsimp only [d]; ring, Real.cos_add_pi]
  have hpi_d_abs : |Real.pi * d| < Real.pi / 3 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hpi_d_le : |Real.pi * d| ≤ Real.pi / 2 := hpi_d_abs.le.trans (by linarith [Real.pi_pos])
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (Real.pi * d) := by
    rw [← Real.cos_abs (Real.pi * d), ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, hpi_d_abs.le.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hpi_d_abs.le
  have hsin_abs_le : |Real.sin (Real.pi * d)| ≤ Real.pi * |d| := by
    simpa [abs_mul, abs_of_pos Real.pi_pos] using Real.abs_sin_le_abs (x := Real.pi * d)
  have hsin_ne : Real.sin (Real.pi * d) ≠ 0 := by
    intro h0
    have hpos_sin : 0 < |Real.sin (Real.pi * d)| := by
      have := Real.mul_abs_le_abs_sin hpi_d_le
      have h1 : 0 < 2 / Real.pi * |Real.pi * d| :=
        mul_pos (div_pos zero_lt_two Real.pi_pos) (abs_pos.mpr (mul_ne_zero Real.pi_ne_zero hd_ne))
      linarith
    rw [h0, abs_zero] at hpos_sin
    exact lt_irrefl _ hpos_sin
  have hpow_ge : (1 / 2 : ℝ) ^ (r - 1) ≤ y ^ (r - 1) :=
    pow_le_pow_left₀ (by positivity) hy_ge_half (r - 1)
  have hcot_eq : Real.cot (Real.pi * y) = Real.cos (Real.pi * d) / Real.sin (Real.pi * d) := by
    rw [Real.cot_eq_cos_div_sin, hcos_pi, hsin_pi, neg_div_neg_eq]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, hcot_eq, abs_mul, abs_mul, abs_div,
    abs_of_pos Real.pi_pos, abs_of_nonneg (pow_nonneg hy_pos.le _),
    abs_of_nonneg (by linarith : 0 ≤ Real.cos (Real.pi * d))]
  have hsin_pos : 0 < |Real.sin (Real.pi * d)| := abs_pos.mpr hsin_ne
  have hcot_lb :
      (1 / 2 : ℝ) * |d|⁻¹ ≤ Real.pi * (Real.cos (Real.pi * d) / |Real.sin (Real.pi * d)|) := by
    rw [show (1 / 2 : ℝ) * |d|⁻¹ = 1 / (2 * |d|) by ring, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) hsin_pos]
    calc
      1 * |Real.sin (Real.pi * d)| = |Real.sin (Real.pi * d)| := one_mul _
      _ ≤ Real.pi * |d| := hsin_abs_le
      _ = Real.pi * (1 / 2) * (2 * |d|) := by ring
      _ ≤ Real.pi * Real.cos (Real.pi * d) * (2 * |d|) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcos_ge Real.pi_pos.le) (by positivity)
  have hcomb : (1 / 2 : ℝ) ^ (r - 1) * ((1 / 2 : ℝ) * |d|⁻¹) ≤
      y ^ (r - 1) * (Real.pi * (Real.cos (Real.pi * d) / |Real.sin (Real.pi * d)|)) :=
    mul_le_mul hpow_ge hcot_lb (by positivity) (pow_nonneg hy_pos.le _)
  have hinv_pow : ((2 : ℝ) ^ (r - 1) * 2) * ((1 / 2 : ℝ) ^ (r - 1) * (1 / 2 : ℝ)) = 1 := by
    rw [one_div, inv_pow]; field_simp [pow_ne_zero (r - 1) (two_ne_zero' ℝ)]
  calc
    |d|⁻¹ = ((2 : ℝ) ^ (r - 1) * 2) * ((1 / 2 : ℝ) ^ (r - 1) * ((1 / 2 : ℝ) * |d|⁻¹)) := by
      linear_combination |d|⁻¹ * hinv_pow.symm
    _ ≤ ((2 : ℝ) ^ (r - 1) * 2) *
        (y ^ (r - 1) * (Real.pi * (Real.cos (Real.pi * d) / |Real.sin (Real.pi * d)|))) :=
      mul_le_mul_of_nonneg_left hcomb (by positivity)

/-- Rescaling identity relating Kurokawa's primitive multiple sine $\log \mathcal{S}_r(z)$ on
$[0, 1)$ to $\int_0^{\pi z} t^{r-1}\cot t\,dt$ and the moment $I(r - 2, \pi z)$:
$$\log \mathcal{S}_r(z) = z^{r-1} \log(\sin(\pi z)) - \frac{r - 1}{\pi^{r - 1}} I(r - 2, \pi z)$$
for every $r \ge 2$ and $z \in [0, 1)$. -/
theorem logPrimitiveMultipleSine_eq_sub {r : ℕ} (hr : 2 ≤ r) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    logPrimitiveMultipleSine r z =
      z ^ (r - 1) * Real.log (Real.sin (Real.pi * z)) -
        ((r : ℝ) - 1) / Real.pi ^ (r - 1) * logSineMoment (r - 2) (Real.pi * z) := by
  rw [logPrimitiveMultipleSine_def]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ (t / Real.pi) ^ (r - 1) * (Real.pi * Real.cot t)) Real.pi_ne_zero (a := 0) (b := z)
  have heq : (∫ y in (0 : ℝ)..z, y ^ (r - 1) * (Real.pi * Real.cot (Real.pi * y))) =
      ∫ y in (0 : ℝ)..z, (Real.pi * y / Real.pi) ^ (r - 1) * (Real.pi * Real.cot (Real.pi * y)) :=
    intervalIntegral.integral_congr fun y _ ↦ by rw [mul_div_cancel_left₀ y Real.pi_ne_zero]
  rw [heq, hcomp, mul_zero, smul_eq_mul]
  have hpull : (∫ t in (0 : ℝ)..(Real.pi * z), (t / Real.pi) ^ (r - 1) * (Real.pi * Real.cot t)) =
      Real.pi * (Real.pi ^ (r - 1))⁻¹ *
        ∫ t in (0 : ℝ)..(Real.pi * z), t ^ (r - 1) * Real.cot t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [div_pow]; field_simp [pow_ne_zero (r - 1) Real.pi_ne_zero]
  rw [hpull]
  have hcot := integral_pow_mul_cot_eq_sub (r - 2)
    (mul_nonneg Real.pi_pos.le hz0) (by nlinarith [Real.pi_pos])
  rw [show r - 2 + 1 = r - 1 by omega] at hcot
  have hcast : (((r - 2 : ℕ) : ℝ) + 1) = (r : ℝ) - 1 := by
    have hnat : (r - 2) + 1 + 1 = r := by omega
    have hr' : (((r - 2 : ℕ) : ℝ) + 1) + 1 = (r : ℝ) := by exact_mod_cast hnat
    linarith
  rw [hcast] at hcot
  rw [hcot]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpir : Real.pi ^ (r - 1) ≠ 0 := pow_ne_zero (r - 1) hpi_ne
  rw [mul_pow]
  field_simp [hpi_ne, hpir]

private lemma intervalIntegrable_pow_mul_pi_cot_pi {r : ℕ} (hr : 2 ≤ r) {z : ℝ}
    (hz0 : -1 < z) (hz1 : z < 1) :
    IntervalIntegrable (fun y : ℝ ↦ y ^ (r - 1) * (Real.pi * Real.cot (Real.pi * y)))
      volume 0 z := by
  have hnonneg : ∀ w : ℝ, 0 ≤ w → w < 1 →
      IntervalIntegrable (fun y : ℝ ↦ y ^ (r - 1) * (Real.pi * Real.cot (Real.pi * y)))
        volume 0 w := by
    intro w hw0 hw1
    have hcot := intervalIntegrable_pow_mul_cot (r - 2)
      (mul_nonneg Real.pi_pos.le hw0) (by nlinarith [Real.pi_pos])
    rw [show r - 2 + 1 = r - 1 by omega] at hcot
    have hcomp : IntervalIntegrable
        (fun y : ℝ ↦ (Real.pi * y) ^ (r - 1) * Real.cot (Real.pi * y)) volume 0 w := by
      have h := hcot.comp_mul_left (c := Real.pi) (a := 0) (b := Real.pi * w)
      rwa [zero_div, mul_div_cancel_left₀ w Real.pi_ne_zero] at h
    have hconst := hcomp.const_mul (Real.pi / Real.pi ^ (r - 1))
    refine hconst.congr fun y _ ↦ ?_
    rw [mul_pow]; field_simp [pow_ne_zero (r - 1) Real.pi_ne_zero]
  rcases le_or_gt 0 z with hz_nn | hz_neg
  · exact hnonneg z hz_nn hz1
  · have hpos := hnonneg (-z) (by linarith) (by linarith)
    have hneg := (IntervalIntegrable.iff_comp_neg).mp hpos
    rw [neg_zero, neg_neg] at hneg
    have hsign := hneg.const_mul (-(-1 : ℝ) ^ (r - 1))
    rw [intervalIntegrable_iff] at hsign ⊢
    refine hsign.congr_fun (fun y _ ↦ ?_) measurableSet_uIoc
    dsimp only
    have hsq : (-1 : ℝ) ^ (r - 1) * (-1 : ℝ) ^ (r - 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hcot_neg : Real.cot (Real.pi * -y) = -Real.cot (Real.pi * y) := by
      rw [mul_neg, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg,
        div_neg]
    have hpow_neg : (-y) ^ (r - 1) = (-1 : ℝ) ^ (r - 1) * y ^ (r - 1) := by
      rw [← mul_pow, neg_one_mul]
    rw [hcot_neg, hpow_neg]
    calc
      -(-1 : ℝ) ^ (r - 1) *
          ((-1 : ℝ) ^ (r - 1) * y ^ (r - 1) * (Real.pi * -Real.cot (Real.pi * y))) =
          ((-1 : ℝ) ^ (r - 1) * (-1 : ℝ) ^ (r - 1)) *
            (y ^ (r - 1) * (Real.pi * Real.cot (Real.pi * y))) := by ring
      _ = y ^ (r - 1) * (Real.pi * Real.cot (Real.pi * y)) := by rw [hsq, one_mul]

/-- Differential equation of $\log \mathcal{S}_r(z)$ on $(-1, 1) \setminus \{0\}$ for $r \ge 2$:
$\frac{d}{dz} \log \mathcal{S}_r(z) = z^{r-1} \pi \cot(\pi z)$. -/
theorem hasDerivAt_logPrimitiveMultipleSine {r : ℕ} (hr : 2 ≤ r) {z : ℝ}
    (hz0 : -1 < z) (hz1 : z < 1) (hz_ne : z ≠ 0) :
    HasDerivAt (logPrimitiveMultipleSine r)
      (z ^ (r - 1) * (Real.pi * Real.cot (Real.pi * z))) z := by
  have hsin_ne : Real.sin (Real.pi * z) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    have hkz : (k : ℝ) = z := mul_right_cancel₀ Real.pi_ne_zero (by linear_combination hk)
    have hk0 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
    have hk1 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    have hk_eq : k = 0 := by omega
    subst hk_eq
    exact hz_ne (by simpa using hkz.symm)
  have hint := intervalIntegrable_pow_mul_pi_cot_pi hr hz0 hz1
  have hmeas : Measurable (fun y : ℝ ↦ y ^ (r - 1) * (Real.pi * Real.cot (Real.pi * y))) := by
    have heq : (fun y : ℝ ↦ y ^ (r - 1) * (Real.pi * Real.cot (Real.pi * y))) =
        fun y : ℝ ↦ y ^ (r - 1) * (Real.pi * (Real.cos (Real.pi * y) / Real.sin (Real.pi * y))) :=
      funext fun y ↦ by rw [Real.cot_eq_cos_div_sin]
    rw [heq]
    fun_prop
  have hcont : ContinuousAt (fun y : ℝ ↦ y ^ (r - 1) * (Real.pi * Real.cot (Real.pi * y))) z := by
    have heq : (fun y : ℝ ↦ y ^ (r - 1) * (Real.pi * Real.cot (Real.pi * y))) =
        fun y : ℝ ↦ y ^ (r - 1) * (Real.pi * (Real.cos (Real.pi * y) / Real.sin (Real.pi * y))) :=
      funext fun y ↦ by rw [Real.cot_eq_cos_div_sin]
    rw [heq]
    exact (continuous_pow (r - 1)).continuousAt.mul
      (continuousAt_const.mul
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.div
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt hsin_ne))
  exact intervalIntegral.integral_hasDerivAt_right hint
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcont

/-- Bridge between Kurokawa's primitive double sine $\log \mathcal{S}_2(z)$ and the normalized
double sine `Complex.normSineTwo` from `PaperLib.Analysis.SpecialFunctions.MultipleSine`:
for every $z \in (-1, 1)$,
$$\exp\bigl(-\log \mathcal{S}_2(z)\bigr) = S_2(1 + z),$$
and equivalently $S_2(1 + z) = \exp\bigl(-\int_0^z y \pi \cot(\pi y)\,dy\bigr)$. -/
theorem exp_neg_logPrimitiveMultipleSine_two_eq_normSineTwo {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) :
    Complex.exp (-(logPrimitiveMultipleSine 2 z : ℂ)) = Complex.normSineTwo (1 + (z : ℂ)) := by
  let g : ℝ → ℂ := fun y ↦ Complex.exp ((logPrimitiveMultipleSine 2 y : ℂ)) *
    Complex.normSineTwo (1 + (y : ℂ))
  have hnot_int {y : ℝ} (hy0 : -1 < y) (hy1 : y < 1) (hy_ne : y ≠ 0) :
      ∀ k : ℤ, (1 + (y : ℂ)) ≠ (k : ℂ) := by
    intro k hk
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.intCast_re] at hre
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
    have hk2 : k < (2 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 2)
    have hk1 : k = 1 := by omega
    subst hk1
    exact hy_ne (by simpa using hre)
  have hg_deriv {y : ℝ} (hy0 : -1 < y) (hy1 : y < 1) (hy_ne : y ≠ 0) :
      HasDerivAt g 0 y := by
    have hL : HasDerivAt (fun t : ℝ ↦ Complex.exp ((logPrimitiveMultipleSine 2 t : ℂ)))
        ((y * (Real.pi * Real.cot (Real.pi * y)) : ℂ) *
          Complex.exp ((logPrimitiveMultipleSine 2 y : ℂ))) y := by
      have hR := hasDerivAt_logPrimitiveMultipleSine (by decide : 2 ≤ 2) hy0 hy1 hy_ne
      rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one] at hR
      have hC := hR.ofReal_comp.cexp
      refine hC.congr_deriv ?_
      push_cast; ring
    have hS : HasDerivAt (fun t : ℝ ↦ Complex.normSineTwo (1 + (t : ℂ)))
        ((Real.pi : ℂ) * (1 - (1 + (y : ℂ))) * Complex.cot ((Real.pi : ℂ) * (1 + (y : ℂ))) *
          Complex.normSineTwo (1 + (y : ℂ))) y := by
      have h1 : HasDerivAt (fun w : ℂ ↦ Complex.normSineTwo (1 + w))
          ((Real.pi : ℂ) * (1 - (1 + (y : ℂ))) * Complex.cot ((Real.pi : ℂ) * (1 + (y : ℂ))) *
            Complex.normSineTwo (1 + (y : ℂ))) (y : ℂ) := by
        have hc := (Complex.hasDerivAt_normSineTwo (hnot_int hy0 hy1 hy_ne)).comp (y : ℂ)
          ((hasDerivAt_id (y : ℂ)).const_add 1)
        simpa only [Function.comp_def, mul_one] using hc
      exact h1.comp_ofReal
    have hcot_shift : Complex.cot ((Real.pi : ℂ) * (1 + (y : ℂ))) =
        Complex.cot ((Real.pi : ℂ) * (y : ℂ)) := by
      rw [Complex.cot, Complex.cot, show (Real.pi : ℂ) * (1 + (y : ℂ)) =
          (Real.pi : ℂ) * (y : ℂ) + Real.pi by ring,
        Complex.cos_add_pi, Complex.sin_add_pi, neg_div_neg_eq]
    have hcot_real : Complex.cot ((Real.pi : ℂ) * (y : ℂ)) = (Real.cot (Real.pi * y) : ℂ) := by
      rw [Complex.ofReal_cot, Complex.ofReal_mul]
    refine (hL.mul hS).congr_deriv ?_
    rw [hcot_shift, hcot_real]
    push_cast; ring
  have hconst_of_Icc : ∀ {a b : ℝ}, -1 < a → a ≤ b → b < 1 →
      (∀ y ∈ Set.Ioo a b, y ≠ 0) → ContinuousOn g (Set.Icc a b) → g b = g a := by
    intro a b ha0 hab hb1 hne hg_cont
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hg_cont
      (fun y hy ↦ hg_deriv (ha0.trans hy.1) (hy.2.trans hb1) (hne y hy))
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hint
    exact sub_eq_zero.mp hint.symm
  have hS_cont_on : ∀ {a b : ℝ}, -1 < a → b < 1 →
      ContinuousOn (fun y : ℝ ↦ Complex.normSineTwo (1 + (y : ℂ))) (Set.Icc a b) := by
    intro a b ha0 hb1 y hy
    have hd : DifferentiableAt ℂ Complex.normSineTwo (1 + (y : ℂ)) := by
      refine Complex.differentiableAt_normSineTwo fun k ↦ ?_
      by_cases hk1 : k = 1
      · exact Or.inr hk1
      · refine Or.inl fun hk ↦ ?_
        have hre := congrArg Complex.re hk
        simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.intCast_re] at hre
        have hk0 : (0 : ℤ) < k := by
          exact_mod_cast (by linarith [ha0, hy.1] : (0 : ℝ) < (k : ℝ))
        have hk2 : k < (2 : ℤ) := by
          exact_mod_cast (by linarith [hb1, hy.2] : (k : ℝ) < 2)
        omega
    have harg : ContinuousAt (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ)) y := by fun_prop
    have hc : ContinuousAt (fun t : ℝ ↦ Complex.normSineTwo (1 + (t : ℂ))) y :=
      hd.continuousAt.comp (f := fun t : ℝ ↦ (1 : ℂ) + (t : ℂ)) harg
    exact hc.continuousWithinAt
  have hg_one : g z = 1 := by
    have hg0 : g 0 = 1 := by simp [g, Complex.normSineTwo_one]
    rw [← hg0]
    rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
    · have hint : IntervalIntegrable (fun y : ℝ ↦ y ^ (2 - 1) * (Real.pi * Real.cot (Real.pi * y)))
          volume 0 z :=
        intervalIntegrable_pow_mul_pi_cot_pi (by decide : 2 ≤ 2) hz0 hz1
      have hL_cont : ContinuousOn (logPrimitiveMultipleSine 2) (Set.Icc z 0) := by
        rw [← Set.uIcc_of_ge hz_neg.le]
        exact intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
      have hg_cont : ContinuousOn g (Set.Icc z 0) :=
        ((Complex.continuous_exp.comp Complex.continuous_ofReal).continuousOn.comp hL_cont
          (mapsTo_univ _ _)).mul (hS_cont_on hz0 (by norm_num))
      exact (hconst_of_Icc hz0 hz_neg.le (by norm_num) (fun _ hy ↦ hy.2.ne) hg_cont).symm
    · rfl
    · have hint : IntervalIntegrable (fun y : ℝ ↦ y ^ (2 - 1) * (Real.pi * Real.cot (Real.pi * y)))
          volume 0 z :=
        intervalIntegrable_pow_mul_pi_cot_pi (by decide : 2 ≤ 2) hz0 hz1
      have hL_cont : ContinuousOn (logPrimitiveMultipleSine 2) (Set.Icc 0 z) := by
        rw [← Set.uIcc_of_le hz_pos.le]
        exact intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
      have hg_cont : ContinuousOn g (Set.Icc 0 z) :=
        ((Complex.continuous_exp.comp Complex.continuous_ofReal).continuousOn.comp hL_cont
          (mapsTo_univ _ _)).mul (hS_cont_on (by norm_num) hz1)
      exact hconst_of_Icc (by norm_num) hz_pos.le hz1 (fun _ hy ↦ hy.1.ne') hg_cont
  dsimp only [g] at hg_one
  rw [Complex.exp_neg]
  have hexp : Complex.exp ((logPrimitiveMultipleSine 2 z : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hexp]
  simpa [mul_comm] using hg_one.symm

/-- Reduction of $\log \mathcal{S}_r(1 / 2)$ to the log-sine moment $I(r - 2, \pi / 2)$ for every
$r \ge 2$:
$$\log \mathcal{S}_r(1 / 2) = -\frac{r - 1}{\pi^{r - 1}} I\left(r - 2, \frac{\pi}{2}\right).$$ -/
theorem logPrimitiveMultipleSine_half_eq_logSineMoment {r : ℕ} (hr : 2 ≤ r) :
    logPrimitiveMultipleSine r (1 / 2) =
      -(((r : ℝ) - 1) / Real.pi ^ (r - 1)) * logSineMoment (r - 2) (Real.pi / 2) := by
  have h := logPrimitiveMultipleSine_eq_sub hr (z := 1 / 2) (by norm_num) (by norm_num)
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, Real.log_one,
    mul_zero, zero_sub] at h
  rw [h]; ring

private lemma sum_range_two_mul_of_even_eq_zero (p : ℕ) (f : ℕ → ℝ)
    (heven : ∀ m < p, f (2 * m) = 0) :
    (∑ i ∈ Finset.range (2 * p), f i) = ∑ m ∈ Finset.range p, f (2 * m + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show 2 * (p + 1) = 2 * p + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ (fun m ↦ f (2 * m + 1)) p, ih (fun m hm ↦ heven m (by omega)),
      heven p (Nat.lt_succ_self p), add_zero]

private lemma odd_index_clausen_pi_sign (m : ℕ) :
    (-1 : ℝ) ^ ((2 * m + 1) + (2 * m + 1 + 1) / 2) * Real.multipleClausen [2 * m + 1 + 2] Real.pi =
      -((-1 : ℝ) ^ m * (1 - 1 / (2 : ℝ) ^ (2 * m + 2)) *
        (riemannZeta (2 * m + 3 : ℂ)).re) := by
  have hsign : (-1 : ℝ) ^ ((2 * m + 1) + (2 * m + 1 + 1) / 2) = (-1 : ℝ) ^ m := by
    have hexp : (2 * m + 1) + (2 * m + 1 + 1) / 2 = m + 2 * (m + 1) := by omega
    have hev : Even (2 * (m + 1)) := ⟨m + 1, by ring⟩
    rw [hexp, pow_add, hev.neg_one_pow, mul_one]
  have hcl : Real.multipleClausen [2 * m + 1 + 2] Real.pi =
      -(1 - 1 / (2 : ℝ) ^ (2 * m + 2)) * (riemannZeta (2 * m + 3 : ℂ)).re := by
    have h := multipleClausen_odd_pi (m := m + 1) (by omega)
    have harg : (2 * ((m + 1 : ℕ) : ℂ) + 1 : ℂ) = 2 * (m : ℂ) + 3 := by push_cast; ring
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega,
      show 2 * (m + 1) = 2 * m + 2 by omega, harg] at h
    exact h
  rw [hsign, hcl]; ring

/-- Closed Crandall–Buhler evaluation of $\log \mathcal{S}_{2p+2}(1 / 2)$ for all $p \in \mathbb{N}$
(verifying agreement with the even-power formula `\eql{choi2}`):
$$\log \mathcal{S}_{2p+2}(1 / 2) = \frac{\log 2}{2^{2p+1}}
  - \frac{(2p + 1)!}{2^{2p+1}} \sum_{m=0}^{p-1}
      \frac{(-1)^m}{(2p - 2m - 1)!} \frac{1 - 2^{-(2m+2)}}{\pi^{2m+2}}\,
      \mathrm{Re}\,\zeta(2m + 3).$$ -/
theorem logPrimitiveMultipleSine_even_half (p : ℕ) :
    logPrimitiveMultipleSine (2 * p + 2) (1 / 2) =
      Real.log 2 / (2 : ℝ) ^ (2 * p + 1) -
        ((2 * p + 1).factorial : ℝ) / (2 : ℝ) ^ (2 * p + 1) *
          ∑ m ∈ Finset.range p,
            (-1 : ℝ) ^ m / ((2 * p - 2 * m - 1).factorial : ℝ) *
              ((1 - 1 / (2 : ℝ) ^ (2 * m + 2)) / Real.pi ^ (2 * m + 2)) *
              (riemannZeta (2 * m + 3 : ℂ)).re := by
  rw [logPrimitiveMultipleSine_half_eq_logSineMoment (by omega : 2 ≤ 2 * p + 2),
    show 2 * p + 2 - 2 = 2 * p by omega, show 2 * p + 2 - 1 = 2 * p + 1 by omega,
    logSineMoment_even_eq p (Real.pi / 2), Finset.sum_range_succ,
    show 2 * (Real.pi / 2) = Real.pi by ring]
  have hlast : Real.multipleClausen [2 * p + 2] Real.pi = 0 := by
    simpa [Nat.mul_add] using multipleClausen_even_pi (p + 1)
  rw [hlast, zero_div, mul_zero, zero_mul, add_zero]
  have hsum_odd := sum_range_two_mul_of_even_eq_zero p
    (fun i ↦ (-1 : ℝ) ^ (i + (i + 1) / 2) / ((2 * p - i).factorial : ℝ) *
      (Real.multipleClausen [i + 2] Real.pi / (2 : ℝ) ^ (i + 1)) * (Real.pi / 2) ^ (2 * p - i))
    (fun m _ ↦ by
      have hev : Real.multipleClausen [2 * m + 2] Real.pi = 0 := by
        simpa [Nat.mul_add] using multipleClausen_even_pi (m + 1)
      rw [hev, zero_div, mul_zero, zero_mul])
  rw [hsum_odd]
  have hcast : ((2 * p + 2 : ℕ) : ℝ) - 1 = (2 * p : ℝ) + 1 := by push_cast; ring
  have hfac : ((2 * p + 1).factorial : ℝ) = ((2 * p : ℝ) + 1) * ((2 * p).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hcast, hfac]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi_pow : Real.pi ^ (2 * p + 1) ≠ 0 := pow_ne_zero _ hpi
  have h2_pow : (2 : ℝ) ^ (2 * p + 1) ≠ 0 := pow_ne_zero _ (two_ne_zero' ℝ)
  have hp1 : ((2 * p : ℝ) + 1) ≠ 0 := by positivity
  have hterm1 : -(((2 * p : ℝ) + 1) / Real.pi ^ (2 * p + 1)) *
      (-(Real.pi / 2) ^ (2 * p + 1) / ((2 * p : ℝ) + 1) * Real.log 2) =
      Real.log 2 / (2 : ℝ) ^ (2 * p + 1) := by
    rw [div_pow]; field_simp [hpi_pow, h2_pow, hp1]
  have hterm2 : (((2 * p : ℝ) + 1) / Real.pi ^ (2 * p + 1)) * (((2 * p).factorial : ℝ) *
      ∑ m ∈ Finset.range p,
        (-1 : ℝ) ^ ((2 * m + 1) + (2 * m + 1 + 1) / 2) /
          ((2 * p - (2 * m + 1)).factorial : ℝ) *
          (Real.multipleClausen [2 * m + 1 + 2] Real.pi / (2 : ℝ) ^ (2 * m + 1 + 1)) *
          (Real.pi / 2) ^ (2 * p - (2 * m + 1))) =
      -((((2 * p : ℝ) + 1) * ((2 * p).factorial : ℝ) / (2 : ℝ) ^ (2 * p + 1)) *
        ∑ m ∈ Finset.range p,
          (-1 : ℝ) ^ m / ((2 * p - 2 * m - 1).factorial : ℝ) *
            ((1 - 1 / (2 : ℝ) ^ (2 * m + 2)) / Real.pi ^ (2 * m + 2)) *
            (riemannZeta (2 * m + 3 : ℂ)).re) := by
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmp : m < p := Finset.mem_range.mp hm
    have hsub : 2 * p - (2 * m + 1) = 2 * p - 2 * m - 1 := by omega
    have h2split : (2 : ℝ) ^ (2 * p + 1) =
        (2 : ℝ) ^ (2 * m + 2) * (2 : ℝ) ^ (2 * p - 2 * m - 1) := by
      rw [← pow_add, show 2 * m + 2 + (2 * p - 2 * m - 1) = 2 * p + 1 by omega]
    have hpisplit : Real.pi ^ (2 * p + 1) =
        Real.pi ^ (2 * m + 2) * Real.pi ^ (2 * p - 2 * m - 1) := by
      rw [← pow_add, show 2 * m + 2 + (2 * p - 2 * m - 1) = 2 * p + 1 by omega]
    have hcl := odd_index_clausen_pi_sign m
    rw [hsub, show 2 * m + 1 + 1 = 2 * m + 2 by omega, div_pow]
    have h1 : (-1 : ℝ) ^ ((2 * m + 1) + (2 * m + 1 + 1) / 2) /
          ((2 * p - 2 * m - 1).factorial : ℝ) *
          (Real.multipleClausen [2 * m + 1 + 2] Real.pi / (2 : ℝ) ^ (2 * m + 2)) =
        ((-1 : ℝ) ^ ((2 * m + 1) + (2 * m + 1 + 1) / 2) *
          Real.multipleClausen [2 * m + 1 + 2] Real.pi) /
          (((2 * p - 2 * m - 1).factorial : ℝ) * (2 : ℝ) ^ (2 * m + 2)) := by ring
    rw [h1, hcl, h2split, hpisplit]
    have hfne : ((2 * p - 2 * m - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2a : (2 : ℝ) ^ (2 * m + 2) ≠ 0 := by positivity
    have h2b : (2 : ℝ) ^ (2 * p - 2 * m - 1) ≠ 0 := by positivity
    have hpia : Real.pi ^ (2 * m + 2) ≠ 0 := pow_ne_zero _ hpi
    have hpib : Real.pi ^ (2 * p - 2 * m - 1) ≠ 0 := pow_ne_zero _ hpi
    field_simp [hfne, h2a, h2b, hpia, hpib]
  linear_combination hterm1 + hterm2

/-- Closed Crandall–Buhler evaluation of $\log \mathcal{S}_{2p+1}(1 / 2)$ for all $p \ge 1$
(verifying agreement with the repaired odd-power formula `\eql{choi}`):
$$\log \mathcal{S}_{2p+1}(1 / 2) = \frac{\log 2}{2^{2p}}
  + (-1)^p \frac{(2p)!}{2^{2p}\pi^{2p}}\,\mathrm{Re}\,\zeta(2p + 1)
  - \frac{(2p)!}{2^{2p}} \sum_{m=0}^{p-1}
      \frac{(-1)^m}{(2p - 2 - 2m)!} \frac{1 - 2^{-(2m+2)}}{\pi^{2m+2}}\,
      \mathrm{Re}\,\zeta(2m + 3).$$ -/
theorem logPrimitiveMultipleSine_odd_half {p : ℕ} (hp : 1 ≤ p) :
    logPrimitiveMultipleSine (2 * p + 1) (1 / 2) =
      Real.log 2 / (2 : ℝ) ^ (2 * p) +
        (-1 : ℝ) ^ p * ((2 * p).factorial : ℝ) / ((2 : ℝ) ^ (2 * p) * Real.pi ^ (2 * p)) *
          (riemannZeta (2 * p + 1 : ℂ)).re -
        ((2 * p).factorial : ℝ) / (2 : ℝ) ^ (2 * p) *
          ∑ m ∈ Finset.range p,
            (-1 : ℝ) ^ m / ((2 * p - 2 - 2 * m).factorial : ℝ) *
              ((1 - 1 / (2 : ℝ) ^ (2 * m + 2)) / Real.pi ^ (2 * m + 2)) *
              (riemannZeta (2 * m + 3 : ℂ)).re := by
  rw [logPrimitiveMultipleSine_half_eq_logSineMoment (by omega : 2 ≤ 2 * p + 1),
    show 2 * p + 1 - 2 = 2 * p - 1 by omega, show 2 * p + 1 - 1 = 2 * p by omega,
    logSineMoment_odd_eq hp (Real.pi / 2), show 2 * (Real.pi / 2) = Real.pi by ring]
  have hsum_odd := sum_range_two_mul_of_even_eq_zero p
    (fun i ↦ (-1 : ℝ) ^ (i + (i + 1) / 2) / ((2 * p - 1 - i).factorial : ℝ) *
      (Real.multipleClausen [i + 2] Real.pi / (2 : ℝ) ^ (i + 1)) *
      (Real.pi / 2) ^ (2 * p - 1 - i))
    (fun m _ ↦ by
      have hev : Real.multipleClausen [2 * m + 2] Real.pi = 0 := by
        simpa [Nat.mul_add] using multipleClausen_even_pi (m + 1)
      rw [hev, zero_div, mul_zero, zero_mul])
  rw [hsum_odd]
  have hcast : ((2 * p + 1 : ℕ) : ℝ) - 1 = 2 * (p : ℝ) := by push_cast; ring
  have hfac : ((2 * p).factorial : ℝ) = (2 * (p : ℝ)) * ((2 * p - 1).factorial : ℝ) := by
    have hsucc : 2 * p = (2 * p - 1) + 1 := by omega
    conv_lhs => rw [hsucc, Nat.factorial_succ]
    have hc : (((2 * p - 1 : ℕ) + 1 : ℕ) : ℝ) = 2 * (p : ℝ) := by
      exact_mod_cast hsucc.symm
    push_cast at hc ⊢
    linear_combination ((2 * p - 1).factorial : ℝ) * hc
  rw [hcast, hfac]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi_pow : Real.pi ^ (2 * p) ≠ 0 := pow_ne_zero _ hpi
  have h2_pow : (2 : ℝ) ^ (2 * p) ≠ 0 := pow_ne_zero _ (two_ne_zero' ℝ)
  have hp_ne : 2 * (p : ℝ) ≠ 0 := by positivity
  have hterm1 : -(2 * (p : ℝ) / Real.pi ^ (2 * p)) *
      (-(Real.pi / 2) ^ (2 * p) / (2 * (p : ℝ)) * Real.log 2) =
      Real.log 2 / (2 : ℝ) ^ (2 * p) := by
    rw [div_pow]; field_simp [hpi_pow, h2_pow, hp_ne]
  have hterm2 : -(2 * (p : ℝ) / Real.pi ^ (2 * p)) *
      ((-1 : ℝ) ^ (p + 1) * ((2 * p - 1).factorial : ℝ) *
        (riemannZeta (2 * p + 1 : ℂ)).re / (2 : ℝ) ^ (2 * p)) =
      (-1 : ℝ) ^ p * (2 * (p : ℝ) * ((2 * p - 1).factorial : ℝ)) /
        ((2 : ℝ) ^ (2 * p) * Real.pi ^ (2 * p)) * (riemannZeta (2 * p + 1 : ℂ)).re := by
    rw [pow_succ (-1 : ℝ) p]
    field_simp [hpi_pow, h2_pow]
  have hterm3 : (2 * (p : ℝ) / Real.pi ^ (2 * p)) * (((2 * p - 1).factorial : ℝ) *
      ∑ m ∈ Finset.range p,
        (-1 : ℝ) ^ ((2 * m + 1) + (2 * m + 1 + 1) / 2) /
          ((2 * p - 1 - (2 * m + 1)).factorial : ℝ) *
          (Real.multipleClausen [2 * m + 1 + 2] Real.pi / (2 : ℝ) ^ (2 * m + 1 + 1)) *
          (Real.pi / 2) ^ (2 * p - 1 - (2 * m + 1))) =
      -((2 * (p : ℝ) * ((2 * p - 1).factorial : ℝ) / (2 : ℝ) ^ (2 * p)) *
        ∑ m ∈ Finset.range p,
          (-1 : ℝ) ^ m / ((2 * p - 2 - 2 * m).factorial : ℝ) *
            ((1 - 1 / (2 : ℝ) ^ (2 * m + 2)) / Real.pi ^ (2 * m + 2)) *
            (riemannZeta (2 * m + 3 : ℂ)).re) := by
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmp : m < p := Finset.mem_range.mp hm
    have hsub : 2 * p - 1 - (2 * m + 1) = 2 * p - 2 - 2 * m := by omega
    have h2split : (2 : ℝ) ^ (2 * p) =
        (2 : ℝ) ^ (2 * m + 2) * (2 : ℝ) ^ (2 * p - 2 - 2 * m) := by
      rw [← pow_add, show 2 * m + 2 + (2 * p - 2 - 2 * m) = 2 * p by omega]
    have hpisplit : Real.pi ^ (2 * p) =
        Real.pi ^ (2 * m + 2) * Real.pi ^ (2 * p - 2 - 2 * m) := by
      rw [← pow_add, show 2 * m + 2 + (2 * p - 2 - 2 * m) = 2 * p by omega]
    have hcl := odd_index_clausen_pi_sign m
    rw [hsub, show 2 * m + 1 + 1 = 2 * m + 2 by omega, div_pow]
    have h1 : (-1 : ℝ) ^ ((2 * m + 1) + (2 * m + 1 + 1) / 2) /
          ((2 * p - 2 - 2 * m).factorial : ℝ) *
          (Real.multipleClausen [2 * m + 1 + 2] Real.pi / (2 : ℝ) ^ (2 * m + 2)) =
        ((-1 : ℝ) ^ ((2 * m + 1) + (2 * m + 1 + 1) / 2) *
          Real.multipleClausen [2 * m + 1 + 2] Real.pi) /
          (((2 * p - 2 - 2 * m).factorial : ℝ) * (2 : ℝ) ^ (2 * m + 2)) := by ring
    rw [h1, hcl, h2split, hpisplit]
    have hfne : ((2 * p - 2 - 2 * m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2a : (2 : ℝ) ^ (2 * m + 2) ≠ 0 := by positivity
    have h2b : (2 : ℝ) ^ (2 * p - 2 - 2 * m) ≠ 0 := by positivity
    have hpia : Real.pi ^ (2 * m + 2) ≠ 0 := pow_ne_zero _ hpi
    have hpib : Real.pi ^ (2 * p - 2 - 2 * m) ≠ 0 := pow_ne_zero _ hpi
    field_simp [hfne, h2a, h2b, hpia, hpib]
  linear_combination hterm1 + hterm2 + hterm3

/-- Closed evaluation of Kurokawa's order-$2$ primitive at $z = 1 / 2$:
$\log \mathcal{S}_2(1 / 2) = \frac{1}{2}\log 2$, consistent with $S_2(3 / 2) = 1 / \sqrt{2}$. -/
theorem logPrimitiveMultipleSine_two_half :
    logPrimitiveMultipleSine 2 (1 / 2) = (1 / 2 : ℝ) * Real.log 2 := by
  have h := logPrimitiveMultipleSine_even_half 0
  simp only [mul_zero, zero_add, Finset.range_zero, Finset.sum_empty, sub_zero, pow_one] at h
  linarith

/-- Closed evaluation of Kurokawa's order-$3$ primitive at $z = 1 / 2$ (Crandall–Buhler):
$\log \mathcal{S}_3(1 / 2) = \frac{1}{4}\log 2 - \frac{7}{8\pi^2}\mathrm{Re}\,\zeta(3)$. -/
theorem logPrimitiveMultipleSine_three_half :
    logPrimitiveMultipleSine 3 (1 / 2) =
      (1 / 4 : ℝ) * Real.log 2 - 7 / (8 * Real.pi ^ 2) * (riemannZeta (3 : ℂ)).re := by
  have h := logPrimitiveMultipleSine_odd_half (by decide : 1 ≤ 1)
  rw [Finset.sum_range_one] at h
  norm_num at h
  rw [h]; ring

/-! ### Cauchy's repeated-integral formula for $\Upsilon^n(x)$ and two-sided binomial inversion -/

private lemma hasDerivAt_logSineMoment_compl_int_mul_pi (j : ℕ) {t : ℝ}
    (ht : ∀ k : ℤ, t ≠ k * Real.pi) :
    HasDerivAt (logSineMoment j) (t ^ j * Real.log |Real.sin t|) t := by
  have hsin_ne : Real.sin t ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
    exact ht k hk.symm
  have hmeas : Measurable (fun y : ℝ ↦ y ^ j * Real.log |Real.sin y|) := by fun_prop
  have hcont_log : ContinuousAt (fun y : ℝ ↦ Real.log |Real.sin y|) t :=
    (Real.continuousAt_log (abs_ne_zero.mpr hsin_ne)).comp (f := fun y : ℝ ↦ |Real.sin y|)
      Real.continuous_sin.abs.continuousAt
  have hcont : ContinuousAt (fun y : ℝ ↦ y ^ j * Real.log |Real.sin y|) t :=
    (continuous_pow j).continuousAt.mul hcont_log
  have hfun : logSineMoment j = fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, y ^ j * Real.log |Real.sin y| :=
    funext (logSineMoment_def j)
  rw [hfun]
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_pow_mul_log_abs_sin j 0 t)
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcont

private lemma continuous_logSineMoment (j : ℕ) : Continuous (logSineMoment j) := by
  have hfun : logSineMoment j = fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, y ^ j * Real.log |Real.sin y| :=
    funext (logSineMoment_def j)
  rw [hfun]
  exact intervalIntegral.continuous_primitive
    (fun a b ↦ intervalIntegrable_pow_mul_log_abs_sin j a b) 0

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hf' : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_add : (fun x : ℝ ↦ ∑ j ∈ insert i s, f j x) =
        fun x : ℝ ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    have hsum_int : IntervalIntegrable (fun x : ℝ ↦ ∑ j ∈ s, f j x) volume a b :=
      (IntervalIntegrable.sum s hf').congr (fun x _ ↦ Finset.sum_apply x s f)
    have hadd : (∫ x in a..b, f i x + ∑ j ∈ s, f j x) =
        (∫ x in a..b, f i x) + ∫ x in a..b, ∑ j ∈ s, f j x :=
      intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int
    rw [show (∫ x in a..b, ∑ j ∈ insert i s, f j x) =
        ∫ x in a..b, f i x + ∑ j ∈ s, f j x from by rw [hsum_add],
      Finset.sum_insert hi, hadd, ih hf']

private lemma integral_pow_mul_logSineMoment (k j : ℕ) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, t ^ k * logSineMoment j t) =
      x ^ (k + 1) / ((k : ℝ) + 1) * logSineMoment j x -
        1 / ((k : ℝ) + 1) * logSineMoment (k + 1 + j) x := by
  let G : ℝ → ℝ := fun t ↦
    t ^ (k + 1) / ((k : ℝ) + 1) * logSineMoment j t -
      1 / ((k : ℝ) + 1) * logSineMoment (k + 1 + j) t
  have hG_cont : Continuous G :=
    (((continuous_pow (k + 1)).div_const _).mul (continuous_logSineMoment j)).sub
      (continuous_const.mul (continuous_logSineMoment (k + 1 + j)))
  have hG_int : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ t ^ k * logSineMoment j t) volume a b :=
    fun a b ↦ ((continuous_pow k).mul (continuous_logSineMoment j)).intervalIntegrable a b
  have hG_deriv : ∀ t : ℝ, (∀ m : ℤ, t ≠ m * Real.pi) →
      HasDerivAt G (t ^ k * logSineMoment j t) t := fun t ht ↦ by
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (k + 1) / ((k : ℝ) + 1)) (t ^ k) t := by
      have h := (hasDerivAt_pow (k + 1) t).div_const ((k : ℝ) + 1)
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
      refine h.congr_deriv ?_
      field_simp [hk1]
    have hd1 := hpow.mul (hasDerivAt_logSineMoment_compl_int_mul_pi j ht)
    have hd2 := (hasDerivAt_logSineMoment_compl_int_mul_pi (k + 1 + j) ht).const_mul
      (1 / ((k : ℝ) + 1))
    refine (hd1.sub hd2).congr_deriv ?_
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [pow_add]
    field_simp [hk1]
    ring
  have hftc := integral_eq_sub_of_hasDerivAt_compl_int_mul_pi hG_cont hG_int hG_deriv 0 x
  dsimp only [G] at hftc
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    zero_div, logSineMoment_zero_right, mul_zero, sub_zero] at hftc
  exact hftc

private lemma integral_sub_pow_mul_log_abs_sin_eq_alt_sum (k : ℕ) (x : ℝ) :
    (∫ y in (0 : ℝ)..x, (x - y) ^ k * Real.log |Real.sin y|) =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) *
        x ^ (k - j) * logSineMoment j x := by
  have hpow : ∀ y : ℝ, (x - y) ^ k * Real.log |Real.sin y| =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) *
        x ^ (k - j) * (y ^ j * Real.log |Real.sin y|) := fun y ↦ by
    rw [sub_eq_add_neg, add_comm x (-y), add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_pow]; ring
  have hint : ∀ j ∈ Finset.range (k + 1),
      IntervalIntegrable (fun y : ℝ ↦ (-1 : ℝ) ^ j * (k.choose j : ℝ) *
        x ^ (k - j) * (y ^ j * Real.log |Real.sin y|)) volume 0 x := fun j _ ↦
    (intervalIntegrable_pow_mul_log_abs_sin j 0 x).const_mul _
  simp_rw [funext hpow]
  rw [intervalIntegral_finset_sum (Finset.range (k + 1)) _ hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, logSineMoment_def]

/-- Repaired Cauchy repeated-integral formula for Newman's $\Upsilon^n(x)$ (restoring the leading
minus sign and replacing the printed $(n - 1)!$ denominator in Section 3, line 2519 of
`arXiv:2403.14644v1` by $(n - 2)!$): for every $n \ge 2$ and $x \in \mathbb{R}$,
$$\Upsilon^n(x) = -\frac{1}{(n - 2)!} \int_0^x (x - y)^{n - 2} \log|\sin y|\,dy.$$ -/
theorem upsilon_eq_cauchy_integral {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    upsilon n x =
      -((n - 2).factorial : ℝ)⁻¹ *
        ∫ y in (0 : ℝ)..x, (x - y) ^ (n - 2) * Real.log |Real.sin y| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m generalizing x with
  | zero =>
    simp only [zero_add, tsub_self, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul,
      upsilon_two, upsilonBase_def]
    ring
  | succ m ih =>
    rw [show m + 1 + 2 = m + 3 by omega, upsilon_succ (by omega : 3 ≤ m + 3) x,
      show m + 3 - 1 = m + 2 by omega]
    have hfun : (fun t : ℝ ↦ upsilon (m + 2) t) =
        fun t : ℝ ↦ -(m.factorial : ℝ)⁻¹ *
          ∫ y in (0 : ℝ)..t, (t - y) ^ m * Real.log |Real.sin y| := by
      ext t
      have hih := ih t (by omega : 2 ≤ m + 2)
      simpa only [show m + 2 - 2 = m by omega] using hih
    rw [hfun, intervalIntegral.integral_const_mul]
    simp_rw [integral_sub_pow_mul_log_abs_sin_eq_alt_sum m]
    have hterm_int : ∀ j ∈ Finset.range (m + 1),
        IntervalIntegrable (fun t : ℝ ↦ (-1 : ℝ) ^ j * (m.choose j : ℝ) *
          t ^ (m - j) * logSineMoment j t) volume 0 x := fun j _ ↦ by
      have hcont : Continuous (fun t : ℝ ↦ (-1 : ℝ) ^ j * (m.choose j : ℝ) *
          t ^ (m - j) * logSineMoment j t) :=
        ((continuous_const.mul (continuous_pow (m - j))).mul (continuous_logSineMoment j))
      exact hcont.intervalIntegrable 0 x
    rw [intervalIntegral_finset_sum (Finset.range (m + 1)) _ hterm_int]
    have h_step : ∀ j ∈ Finset.range (m + 1),
        (∫ t in (0 : ℝ)..x, (-1 : ℝ) ^ j * (m.choose j : ℝ) *
          t ^ (m - j) * logSineMoment j t) =
          1 / ((m : ℝ) + 1) * ((-1 : ℝ) ^ j * ((m + 1).choose j : ℝ) *
            x ^ (m + 1 - j) * logSineMoment j x) -
          1 / ((m : ℝ) + 1) * ((-1 : ℝ) ^ j * ((m + 1).choose j : ℝ) *
            logSineMoment (m + 1) x) := by
      intro j hj
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show (fun t : ℝ ↦ (-1 : ℝ) ^ j * (m.choose j : ℝ) * t ^ (m - j) * logSineMoment j t) =
          fun t : ℝ ↦ ((-1 : ℝ) ^ j * (m.choose j : ℝ)) * (t ^ (m - j) * logSineMoment j t) by
        ext t; ring, intervalIntegral.integral_const_mul,
        integral_pow_mul_logSineMoment (m - j) j x,
        show m - j + 1 = m + 1 - j by omega, show m + 1 - j + j = m + 1 by omega]
      have hchoose_eq : ((m + 1).choose j : ℝ) * ((m - j : ℕ) + 1 : ℝ) =
          ((m : ℝ) + 1) * (m.choose j : ℝ) := by
        have hnat : (m + 1).choose j * (m + 1 - j) = (m + 1) * m.choose j := by
          have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ m + 1)
          have h2 := Nat.choose_mul_factorial_mul_factorial hj_le
          have hfac1 : (m + 1 - j).factorial = (m + 1 - j) * (m - j).factorial := by
            rw [show m + 1 - j = (m - j) + 1 by omega, Nat.factorial_succ]
          have hfac2 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
          have hpos_f : 0 < j.factorial * (m - j).factorial :=
            Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (m - j))
          have hmul : (m + 1).choose j * (m + 1 - j) * (j.factorial * (m - j).factorial) =
              (m + 1) * m.choose j * (j.factorial * (m - j).factorial) := by
            calc
              (m + 1).choose j * (m + 1 - j) * (j.factorial * (m - j).factorial) =
                  (m + 1).choose j * j.factorial * ((m + 1 - j) * (m - j).factorial) := by ring
              _ = (m + 1).factorial := by rw [← hfac1, h1]
              _ = (m + 1) * (m.choose j * j.factorial * (m - j).factorial) := by rw [hfac2, h2]
              _ = (m + 1) * m.choose j * (j.factorial * (m - j).factorial) := by ring
          exact Nat.eq_of_mul_eq_mul_right hpos_f hmul
        have hcast : ((m - j : ℕ) + 1 : ℝ) = ((m + 1 - j : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m - j + 1 = m + 1 - j)
        rw [hcast]
        exact_mod_cast hnat
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hmj1 : ((m - j : ℕ) + 1 : ℝ) ≠ 0 := by positivity
      have hchoose_div : (m.choose j : ℝ) / ((m - j : ℕ) + 1 : ℝ) =
          ((m + 1).choose j : ℝ) / ((m : ℝ) + 1) := by
        field_simp [hm1, hmj1]; linarith
      rw [mul_sub, show (-1 : ℝ) ^ j * (m.choose j : ℝ) *
          (x ^ (m + 1 - j) / ((m - j : ℕ) + 1 : ℝ) * logSineMoment j x) =
          ((m.choose j : ℝ) / ((m - j : ℕ) + 1 : ℝ)) *
            ((-1 : ℝ) ^ j * x ^ (m + 1 - j) * logSineMoment j x) by ring,
        show (-1 : ℝ) ^ j * (m.choose j : ℝ) *
          (1 / ((m - j : ℕ) + 1 : ℝ) * logSineMoment (m + 1) x) =
          ((m.choose j : ℝ) / ((m - j : ℕ) + 1 : ℝ)) *
            ((-1 : ℝ) ^ j * logSineMoment (m + 1) x) by ring,
        hchoose_div]
      ring
    rw [Finset.sum_congr rfl h_step, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hconst_sum :
        (∑ x_1 ∈ Finset.range (m + 1),
          1 / ((m : ℝ) + 1) * ((-1 : ℝ) ^ x_1 * ((m + 1).choose x_1 : ℝ) *
            logSineMoment (m + 1) x)) =
          1 / ((m : ℝ) + 1) *
            ((∑ x_1 ∈ Finset.range (m + 1), (-1 : ℝ) ^ x_1 * ((m + 1).choose x_1 : ℝ)) *
              logSineMoment (m + 1) x) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hconst_sum]
    have halt : (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * ((m + 1).choose j : ℝ)) =
        -((-1 : ℝ) ^ (m + 1) * ((m + 1).choose (m + 1) : ℝ)) := by
      have hZ := Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero m)
      have hR : (∑ j ∈ Finset.range (m + 2), (-1 : ℝ) ^ j * ((m + 1).choose j : ℝ)) = 0 := by
        exact_mod_cast hZ
      rw [Finset.sum_range_succ] at hR
      linarith
    rw [halt]
    have hsplit : (∑ j ∈ Finset.range (m + 1 + 1), (-1 : ℝ) ^ j * ((m + 1).choose j : ℝ) *
        x ^ (m + 1 - j) * logSineMoment j x) =
        (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * ((m + 1).choose j : ℝ) *
          x ^ (m + 1 - j) * logSineMoment j x) +
        (-1 : ℝ) ^ (m + 1) * ((m + 1).choose (m + 1) : ℝ) *
          x ^ (m + 1 - (m + 1)) * logSineMoment (m + 1) x := Finset.sum_range_succ _ _
    simp only [Nat.sub_self, pow_zero, mul_one] at hsplit
    rw [show m + 3 - 2 = m + 1 by omega, integral_sub_pow_mul_log_abs_sin_eq_alt_sum (m + 1) x,
      hsplit, Nat.factorial_succ]
    push_cast
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hm_ne, hm1_ne]
    ring

/-- Counterexample at $n = 2$ and $x = \pi / 2$ to the literal printed Cauchy display
$\frac{1}{(n - 1)!}\int_0^x (x - y)^{n - 2}\log|\sin y|\,dy$ in Section 3 (line 2519) of
`arXiv:2403.14644v1`: the printed expression equals $-\Upsilon^2(\pi / 2) < 0$, whereas
$\Upsilon^2(\pi / 2) = \frac{\pi}{2}\log 2 > 0$. -/
theorem not_upsilon_two_printed_cauchy_at_pi_div_two :
    upsilon 2 (Real.pi / 2) ≠
      ((2 - 1).factorial : ℝ)⁻¹ *
        ∫ y in (0 : ℝ)..(Real.pi / 2), (Real.pi / 2 - y) ^ (2 - 2) * Real.log |Real.sin y| := by
  have hc := upsilon_eq_cauchy_integral (by decide : 2 ≤ 2) (Real.pi / 2)
  rw [show (2 - 2 : ℕ) = 0 by rfl, Nat.factorial_zero, Nat.cast_one, inv_one] at hc
  have hpos : 0 < upsilon 2 (Real.pi / 2) := by
    rw [upsilon_two_pi_div_two]
    exact mul_pos (div_pos Real.pi_pos zero_lt_two) (Real.log_pos (by norm_num))
  intro hbad
  rw [show (2 - 1 : ℕ) = 1 by rfl, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
    show (2 - 2 : ℕ) = 0 by rfl] at hbad
  linarith

/-- Counterexample at $n = 3$ and $x = \pi / 2$ to the literal printed Cauchy display
$\frac{1}{(n - 1)!}\int_0^x (x - y)^{n - 2}\log|\sin y|\,dy$ in Section 3 (line 2519) of
`arXiv:2403.14644v1`: the printed expression equals $-\frac{1}{2}\Upsilon^3(\pi / 2) < 0$, whereas
$\Upsilon^3(\pi / 2) > 0$. -/
theorem not_upsilon_three_printed_cauchy_at_pi_div_two :
    upsilon 3 (Real.pi / 2) ≠
      ((3 - 1).factorial : ℝ)⁻¹ *
        ∫ y in (0 : ℝ)..(Real.pi / 2), (Real.pi / 2 - y) ^ (3 - 2) * Real.log |Real.sin y| := by
  have hc := upsilon_eq_cauchy_integral (by decide : 2 ≤ 3) (Real.pi / 2)
  rw [show (3 - 2 : ℕ) = 1 by rfl, Nat.factorial_one, Nat.cast_one, inv_one] at hc
  have hpos : 0 < upsilon 3 (Real.pi / 2) := by
    rw [upsilon_three_pi_div_two]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hz3 := re_riemannZeta_three_gt_one
    positivity
  intro hbad
  rw [show (3 - 1 : ℕ) = 2 by rfl, Nat.factorial_two, Nat.cast_ofNat,
    show (3 - 2 : ℕ) = 1 by rfl] at hbad
  linarith

/-- Counterexample at $n = 3$ and $x = \pi / 2$ showing that even after restoring the leading minus
sign in Section 3 (line 2519) of `arXiv:2403.14644v1`, the printed $(n - 1)!$ denominator gives
$\frac{1}{2}\Upsilon^3(\pi / 2) \ne \Upsilon^3(\pi / 2)$. -/
theorem not_upsilon_three_neg_printed_cauchy_at_pi_div_two :
    upsilon 3 (Real.pi / 2) ≠
      -((3 - 1).factorial : ℝ)⁻¹ *
        ∫ y in (0 : ℝ)..(Real.pi / 2), (Real.pi / 2 - y) ^ (3 - 2) * Real.log |Real.sin y| := by
  have hc := upsilon_eq_cauchy_integral (by decide : 2 ≤ 3) (Real.pi / 2)
  rw [show (3 - 2 : ℕ) = 1 by rfl, Nat.factorial_one, Nat.cast_one, inv_one] at hc
  have hpos : 0 < upsilon 3 (Real.pi / 2) := by
    rw [upsilon_three_pi_div_two]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hz3 := re_riemannZeta_three_gt_one
    positivity
  intro hbad
  rw [show (3 - 1 : ℕ) = 2 by rfl, Nat.factorial_two, Nat.cast_ofNat] at hbad
  have hneg_int :
      ∫ y in (0 : ℝ)..(Real.pi / 2), (Real.pi / 2 - y) ^ 1 * Real.log |Real.sin y| =
        -upsilon 3 (Real.pi / 2) := by linarith
  rw [show (3 - 2 : ℕ) = 1 by rfl, hneg_int] at hbad
  linarith

/-- Counterexample at $n = 4$ and $x = \pi / 2$ showing that even after restoring the leading minus
sign in Section 3 (line 2519) of `arXiv:2403.14644v1`, the printed $(n - 1)!$ denominator gives
$\frac{1}{3}\Upsilon^4(\pi / 2) \ne \Upsilon^4(\pi / 2)$. -/
theorem not_upsilon_four_neg_printed_cauchy_at_pi_div_two :
    upsilon 4 (Real.pi / 2) ≠
      -((4 - 1).factorial : ℝ)⁻¹ *
        ∫ y in (0 : ℝ)..(Real.pi / 2), (Real.pi / 2 - y) ^ (4 - 2) * Real.log |Real.sin y| := by
  have hc := upsilon_eq_cauchy_integral (by decide : 2 ≤ 4) (Real.pi / 2)
  rw [show (4 - 2 : ℕ) = 2 by rfl, Nat.factorial_two, Nat.cast_ofNat] at hc
  have hpos : 0 < upsilon 4 (Real.pi / 2) := by
    rw [upsilon_four_pi_div_two]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hz3 := re_riemannZeta_three_gt_one
    positivity
  intro hbad
  rw [show (4 - 1 : ℕ) = 3 by rfl, show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat] at hbad
  rw [show (4 - 2 : ℕ) = 2 by rfl] at hbad
  linarith

/-- Alternating binomial moment expansion of $\Upsilon^n(x)$ from Cauchy's repeated integral:
for every $n \ge 2$ and $x \in \mathbb{R}$,
$$\Upsilon^n(x) = -\sum_{j=0}^{n-2} \frac{(-1)^j}{j!\,(n - 2 - j)!} x^{n - 2 - j} I(j, x).$$ -/
theorem upsilon_eq_alt_sum_logSineMoment {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    upsilon n x =
      -∑ j ∈ Finset.range (n - 1),
        (-1 : ℝ) ^ j / ((j.factorial : ℝ) * ((n - 2 - j).factorial : ℝ)) *
          x ^ (n - 2 - j) * logSineMoment j x := by
  rw [upsilon_eq_cauchy_integral hn x,
    show n - 1 = (n - 2) + 1 by omega,
    integral_sub_pow_mul_log_abs_sin_eq_alt_sum (n - 2) x, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose : ((n - 2).choose j : ℝ) =
      ((n - 2).factorial : ℝ) / ((j.factorial : ℝ) * ((n - 2 - j).factorial : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hj_le
    have hcast : ((n - 2).choose j : ℝ) * (j.factorial : ℝ) * ((n - 2 - j).factorial : ℝ) =
        ((n - 2).factorial : ℝ) := by exact_mod_cast hnat
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnjf : ((n - 2 - j).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2 - j))
    field_simp [hjf, hnjf]; linarith
  rw [hchoose]
  have hf : ((n - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnjf : ((n - 2 - j).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2 - j))
  field_simp [hf, hjf, hnjf]

/-- Two-sided binomial inversion recovering the log-sine moment $I(M, x)$ directly from
`upsilon_eq_alt_sum_logSineMoment` (Section 3, line 2523 of `arXiv:2403.14644v1`):
for every $M \in \mathbb{N}$ and $x \in \mathbb{R}$,
$$\sum_{i=0}^M (-1)^{i+1} \frac{M!}{(M - i)!} x^{M - i} \Upsilon^{i+2}(x) = I(M, x).$$ -/
theorem logSineMoment_eq_sum_upsilon_of_cauchy (M : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ (i + 1) * ((M.factorial : ℝ) / ((M - i).factorial : ℝ)) *
          x ^ (M - i) * upsilon (i + 2) x) = logSineMoment M x := by
  let term : ℕ → ℕ → ℝ := fun i j ↦
    (-1 : ℝ) ^ (i + 1 + j + 1) *
      ((M.factorial : ℝ) / ((j.factorial : ℝ) * ((M - i).factorial : ℝ) *
        ((i - j).factorial : ℝ))) *
      x ^ (M - j) * logSineMoment j x
  have hrow : ∀ i ∈ Finset.range (M + 1),
      (-1 : ℝ) ^ (i + 1) * ((M.factorial : ℝ) / ((M - i).factorial : ℝ)) *
        x ^ (M - i) * upsilon (i + 2) x =
        ∑ j ∈ Finset.range (i + 1), term i j := by
    intro i hi
    have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [upsilon_eq_alt_sum_logSineMoment (by omega : 2 ≤ i + 2) x,
      show i + 2 - 1 = i + 1 by omega, show i + 2 - 2 = i by omega,
      mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : x ^ (M - i) * x ^ (i - j) = x ^ (M - j) := by
      rw [← pow_add, show (M - i) + (i - j) = M - j by omega]
    have hsign : -((-1 : ℝ) ^ (i + 1) * (-1 : ℝ) ^ j) = (-1 : ℝ) ^ (i + 1 + j + 1) := by
      rw [pow_add, pow_add, pow_one]; ring
    dsimp only [term]
    rw [← hpow, ← hsign]
    have hmf : ((M - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hijf : ((i - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hmf, hjf, hijf]
  rw [Finset.sum_congr rfl hrow]
  have hpad : ∀ i ∈ Finset.range (M + 1),
      (∑ j ∈ Finset.range (i + 1), term i j) =
        ∑ j ∈ Finset.range (M + 1), if j ≤ i then term i j else 0 := by
    intro i hi
    have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hj ↦ ⟨by omega, Nat.lt_succ_iff.mp hj⟩, fun ⟨_, hj⟩ ↦ Nat.lt_succ_of_le hj⟩
  rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
  have hcol : ∀ j ∈ Finset.range (M + 1),
      (∑ i ∈ Finset.range (M + 1), if j ≤ i then term i j else 0) =
        if j = M then logSineMoment M x else 0 := by
    intro j hj
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (M + 1)).filter (fun i ↦ j ≤ i) = Finset.Icc j M := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hfilt]
    have hshift :
        (∑ i ∈ Finset.Icc j M, term i j) =
          ∑ k ∈ Finset.range (M - j + 1), term (j + k) j :=
      Finset.sum_nbij (fun i ↦ i - j)
        (fun i hi ↦ Finset.mem_range.mpr (by
          have h1 := (Finset.mem_Icc.mp hi).1; have h2 := (Finset.mem_Icc.mp hi).2; omega))
        (fun i₁ hi₁ i₂ hi₂ h ↦ by
          dsimp only at h
          have h1 := (Finset.mem_Icc.mp hi₁).1; have h2 := (Finset.mem_Icc.mp hi₂).1; omega)
        (fun k hk ↦ ⟨j + k, Finset.mem_Icc.mpr ⟨by omega, by
            have hk' := Finset.mem_range.mp hk; omega⟩, by dsimp only; omega⟩)
        (fun i hi ↦ by
          have h1 := (Finset.mem_Icc.mp hi).1
          rw [show j + (i - j) = i by omega])
    rw [hshift]
    have hfact : ∀ k ∈ Finset.range (M - j + 1),
        term (j + k) j =
          (-1 : ℝ) ^ (2 * j + 2) *
            ((M.factorial : ℝ) / ((j.factorial : ℝ) * ((M - j).factorial : ℝ))) *
            x ^ (M - j) * logSineMoment j x *
            ((-1 : ℝ) ^ k * ((M - j).choose k : ℝ)) := by
      intro k hk
      have hk_le : k ≤ M - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hchoose : ((M - j).choose k : ℝ) =
          ((M - j).factorial : ℝ) / ((k.factorial : ℝ) * ((M - j - k).factorial : ℝ)) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial hk_le
        have hcast : ((M - j).choose k : ℝ) * (k.factorial : ℝ) *
            ((M - j - k).factorial : ℝ) = ((M - j).factorial : ℝ) := by exact_mod_cast hnat
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hmkf : ((M - j - k).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hkf, hmkf]; linarith
      dsimp only [term]
      rw [hchoose, show j + k - j = k by omega, show M - (j + k) = M - j - k by omega,
        show j + k + 1 + j + 1 = (2 * j + 2) + k by omega, pow_add]
      have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hmj : ((M - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmjk : ((M - j - k).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hjf, hkf, hmj, hmjk]
    rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum]
    have halt : (∑ k ∈ Finset.range (M - j + 1), (-1 : ℝ) ^ k * ((M - j).choose k : ℝ)) =
        if M - j = 0 then 1 else 0 := by
      exact_mod_cast Int.alternating_sum_range_choose (n := M - j)
    rw [halt]
    by_cases hjm : j = M
    · subst hjm
      simp only [Nat.sub_self, pow_zero, ite_true]
      have hsign : (-1 : ℝ) ^ (2 * j + 2) = 1 :=
        (show Even (2 * j + 2) from ⟨j + 1, by omega⟩).neg_one_pow
      rw [hsign, Nat.factorial_zero, Nat.cast_one]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]
    · have hne : M - j ≠ 0 := by omega
      simp [hjm, hne]
  rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq' (Finset.range (M + 1)) M]
  simp

end Papers.arxiv_2403_14644

