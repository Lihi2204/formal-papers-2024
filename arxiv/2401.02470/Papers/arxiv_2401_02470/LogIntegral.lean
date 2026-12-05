module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "Combinatorial sums, series and integrals involving odd harmonic numbers", arXiv:2401.02470,
   https://arxiv.org/abs/2401.02470v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kunle Adegoke, Robert Frontczak, and Taras Goy, "Combinatorial sums, series and integrals involving
odd harmonic numbers", arXiv:2401.02470 (arXiv:2401.02470v1), https://arxiv.org/abs/2401.02470v1.
Original paper copyright © 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2401_02470/README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2401_02470.SeriesTools

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fundamental Log-Integral and Chen's Odd-Harmonic Generating Functions

This module formalizes Section 2 (`Lemma 1`, `Lemma 2`, all seven displayed special series, and
`Theorem 1`) of Adegoke, Frontczak, and Goy (*Combinatorial sums, series and integrals involving
odd harmonic numbers*, `arXiv:2401.02470v1`), proved entirely under standard Lean axioms:
* the fundamental improper log-integral (`Lemma 1`, `\eqref{lem_eq}`):
  $\int_0^\infty \frac{\ln x}{(a^2 + x^2)^{n+1}}\,dx =
  \pi \binom{2n}{n} \frac{\ln a - O_n}{(2a)^{2n+1}}$ for $a > 0$ and $n \in \mathbb{N}$;
* the alternating and non-alternating series evaluations (`Lemma 2`, `\eqref{2.1}` for $a \ge 1$
  and `\eqref{2.2}` for $a > 1$), together with all seven specialized series at $a \in \{1, 2,
  \varphi, \sqrt{\varphi}, \sqrt{2\varphi}\}$;
* Chen's generating functions (`Theorem 1`, `\eqref{main_id1}` on $[-1/4, 1/4)$ and
  `\eqref{main_id2}` on $(-1/4, 1/4]$):
  $\sum_{n=0}^\infty \binom{2n}{n} O_n x^n = -\frac{\ln(1 - 4x)}{2\sqrt{1 - 4x}}$ and
  $\sum_{n=0}^\infty (-1)^n \binom{2n}{n} O_n x^n = -\frac{\ln(1 + 4x)}{2\sqrt{1 + 4x}}$.

## Main declarations

* `Papers.arxiv_2401_02470.integral_one_div_sq_add_sq_pow`,
  `Papers.arxiv_2401_02470.integral_log_div_sq_add_sq_pow`
* `Papers.arxiv_2401_02470.hasSum_neg_one_pow_mul_centralBinom_log_sub_oddHarmonic`,
  `Papers.arxiv_2401_02470.tendsto_sum_neg_one_pow_mul_centralBinom_log_sub_oddHarmonic`,
  `Papers.arxiv_2401_02470.hasSum_centralBinom_log_sub_oddHarmonic`
* `Papers.arxiv_2401_02470.tendsto_sum_neg_one_pow_mul_centralBinom_oddHarmonic_div_four_pow`,
  `Papers.arxiv_2401_02470.hasSum_neg_one_pow_mul_centralBinom_log_two_sub_oddHarmonic`,
  `Papers.arxiv_2401_02470.hasSum_neg_one_pow_mul_centralBinom_log_goldenRatio_sub_oddHarmonic`,
  `Papers.arxiv_2401_02470.hasSum_neg_one_pow_mul_centralBinom_log_goldenRatio_sub_two_mul`,
  `Papers.arxiv_2401_02470.hasSum_centralBinom_log_goldenRatio_sub_oddHarmonic`,
  `Papers.arxiv_2401_02470.hasSum_centralBinom_log_two_sub_oddHarmonic`,
  `Papers.arxiv_2401_02470.hasSum_centralBinom_log_two_mul_goldenRatio_sub_two_mul`
* `Papers.arxiv_2401_02470.hasSum_centralBinom_mul_oddHarmonic_mul_pow`,
  `Papers.arxiv_2401_02470.tendsto_sum_centralBinom_mul_oddHarmonic_mul_pow`,
  `Papers.arxiv_2401_02470.hasSum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_mul_pow`,
  `Papers.arxiv_2401_02470.tendsto_sum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_mul_pow`

## Source correspondence

* Section 2 of `arXiv:2401.02470v1`: `Lemma 1` (`\label{fund_lem}`, L160), `Lemma 2`
  (`\label{lem2}`, L175), seven special cases (`L193–203`), and `Theorem 1` (`\label{main_id1}`,
  L206).

## Formalization Notes

* Proof of `Theorem 1` (`L217`): the paper writes $\sum_{n=0}^\infty \binom{2n}{n} x^n =
  (1 - 4x)^{-1/2}$ on $(-1/4, 1/4]$; the true convergence domain is $[-1/4, 1/4)$, and Theorem 1
  itself holds on $[-1/4, 1/4)$ for `\eqref{main_id1}` and $(-1/4, 1/4]$ for `\eqref{main_id2}`.
-/

@[expose] public section

namespace Papers.arxiv_2401_02470

open Filter Finset MeasureTheory Real Set
open scoped BigOperators Topology

/-! ### Rational and Logarithmic Improper Integrals (Lemma 1) -/

private lemma integrableOn_one_div_sq_add_sq_pow {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ 1 / (a ^ 2 + x ^ 2) ^ (n + 1)) (Ioi 0) := by
  have hbase : IntegrableOn (fun x : ℝ ↦ 1 / (a ^ 2 + x ^ 2)) (Ioi 0) := by
    have h1 : Integrable (fun x : ℝ ↦ (1 + (a⁻¹ * x) ^ 2)⁻¹) :=
      integrable_inv_one_add_mul_sq (inv_ne_zero ha.ne')
    refine ((h1.const_mul (a ^ 2)⁻¹).integrableOn).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    have ha2 : a ^ 2 ≠ 0 := by positivity
    have hden : a ^ 2 + x ^ 2 ≠ 0 := by positivity
    simp only [one_div]
    field_simp [ha2, hden]
  have hcont_den : Continuous fun x : ℝ ↦ (a ^ 2 + x ^ 2) ^ (n + 1) :=
    (continuous_const.add (continuous_pow 2)).pow (n + 1)
  refine (hbase.const_mul (1 / a ^ (2 * n))).mono'
    (Continuous.div continuous_const hcont_den (fun x ↦ by positivity)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_succ, one_div_mul_one_div]
  have hpow : a ^ (2 * n) ≤ (a ^ 2 + x ^ 2) ^ n := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg x]) n
  have hden1 : 0 < a ^ (2 * n) * (a ^ 2 + x ^ 2) := by positivity
  have hden2 : 0 < (a ^ 2 + x ^ 2) ^ n * (a ^ 2 + x ^ 2) := by positivity
  rw [one_div_le_one_div hden2 hden1]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-- Rational half-line integral:
$\int_0^\infty \frac{dx}{(a^2 + x^2)^{n+1}} = \frac{\pi \binom{2n}{n}}{(2a)^{2n+1}}$
for all $a > 0$ and $n \in \mathbb{N}$. -/
theorem integral_one_div_sq_add_sq_pow {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), 1 / (a ^ 2 + x ^ 2) ^ (n + 1) =
      π * (Nat.centralBinom n : ℝ) / (2 * a) ^ (2 * n + 1) := by
  induction n with
  | zero =>
    let F : ℝ → ℝ := fun x ↦ (1 / a) * Real.arctan (x / a)
    have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (1 / (a ^ 2 + x ^ 2)) x := fun x _ ↦ by
      have hdiv : HasDerivAt (fun t : ℝ ↦ t / a) (1 / a) x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id x).div_const a
      refine ((Real.hasDerivAt_arctan (x / a) |>.comp x hdiv).const_mul (1 / a)).congr_deriv ?_
      have hden : a ^ 2 + x ^ 2 ≠ 0 := by positivity
      field_simp [ha.ne', hden]
    have hc0 : ContinuousWithinAt F (Ici 0) 0 := by
      have hc : ContinuousAt F 0 := by dsimp [F]; fun_prop
      exact hc.continuousWithinAt
    have hlimTop : Tendsto F atTop (𝓝 (π / (2 * a))) := by
      have ht : Tendsto (fun x : ℝ ↦ x / a) atTop atTop :=
        tendsto_id.atTop_div_const ha
      have ha1 := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp ht
      simpa [F, div_eq_mul_inv, mul_comm, mul_left_comm] using ha1.const_mul (1 / a)
    have hint := integral_Ioi_of_hasDerivAt_of_tendsto hc0 hderiv
      (by simpa using integrableOn_one_div_sq_add_sq_pow ha 0) hlimTop
    simpa [F] using hint
  | succ n ih =>
    let G : ℝ → ℝ := fun x ↦ x / (a ^ 2 + x ^ 2) ^ (n + 1)
    let g : ℝ → ℝ := fun x ↦
      -(2 * (n : ℝ) + 1) * (1 / (a ^ 2 + x ^ 2) ^ (n + 1)) +
        2 * ((n : ℝ) + 1) * a ^ 2 * (1 / (a ^ 2 + x ^ 2) ^ (n + 2))
    have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt G (g x) x := fun x _ ↦ by
      have hsq : HasDerivAt (fun t : ℝ ↦ a ^ 2 + t ^ 2) (2 * x) x := by
        simpa using ((hasDerivAt_pow 2 x).const_add (a ^ 2))
      have hpow := hsq.pow (n + 1)
      have hden : (a ^ 2 + x ^ 2) ^ (n + 1) ≠ 0 := by positivity
      have hden2 : a ^ 2 + x ^ 2 ≠ 0 := by positivity
      refine ((hasDerivAt_id x).div hpow hden).congr_deriv ?_
      dsimp [g]
      rw [show n + 1 + 1 = n + 2 by omega]
      field_simp [hden, hden2]
      push_cast; ring
    have hg_int : IntegrableOn g (Ioi 0) :=
      ((integrableOn_one_div_sq_add_sq_pow ha n).const_mul _).add
        ((integrableOn_one_div_sq_add_sq_pow ha (n + 1)).const_mul _)
    have hc0 : ContinuousWithinAt G (Ici 0) 0 := by
      have hc : ContinuousAt G 0 := by
        dsimp [G]; refine continuousAt_id.div (by fun_prop) (by positivity)
      exact hc.continuousWithinAt
    have hlimTop : Tendsto G atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
        ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        dsimp [G]; positivity
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        dsimp [G]
        have hxpos : 0 < x := by linarith
        have h1 : x ^ 2 ≤ (a ^ 2 + x ^ 2) ^ (n + 1) := by
          calc x ^ 2 = (x ^ 2) ^ 1 := (pow_one _).symm
            _ ≤ (x ^ 2) ^ (n + 1) := pow_le_pow_right₀ (by nlinarith) (by omega)
            _ ≤ (a ^ 2 + x ^ 2) ^ (n + 1) :=
                pow_le_pow_left₀ (sq_nonneg x) (by linarith [sq_nonneg a]) _
        rw [div_le_iff₀ (by positivity)]
        exact (le_inv_mul_iff₀ hxpos).mpr (by nlinarith)
    have hint := integral_Ioi_of_hasDerivAt_of_tendsto hc0 hderiv hg_int hlimTop
    simp only [G, zero_div, sub_zero] at hint
    dsimp [g] at hint
    rw [integral_add ((integrableOn_one_div_sq_add_sq_pow ha n).const_mul _)
        ((integrableOn_one_div_sq_add_sq_pow ha (n + 1)).const_mul _),
      integral_const_mul, integral_const_mul, ih] at hint
    have hcb : ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have ha2 : a ^ 2 ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2a : (2 * a) ^ (2 * n + 1) ≠ 0 := by positivity
    have hJ : ∫ x in Ioi (0 : ℝ), 1 / (a ^ 2 + x ^ 2) ^ (n + 2) =
        (2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1) * a ^ 2) *
          (π * (Nat.centralBinom n : ℝ) / (2 * a) ^ (2 * n + 1)) := by
      field_simp [ha2, hn1] at hint ⊢
      linarith
    have hcb_eq : (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) / ((n : ℝ) + 1) := by
      push_cast at hcb
      rw [eq_div_iff hn1]
      linarith [hcb]
    rw [hJ, hcb_eq,
      show (2 * a) ^ (2 * (n + 1) + 1) = (2 * a) ^ (2 * n + 1) * (4 * a ^ 2) by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]; ring]
    field_simp [ha2, hn1, h2a]
    ring

private lemma integrableOn_log_div_sq_add_sq_pow {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1)) (Ioi 0) := by
  have hcont_den : Continuous fun x : ℝ ↦ (a ^ 2 + x ^ 2) ^ (n + 1) :=
    (continuous_const.add (continuous_pow 2)).pow (n + 1)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1))
      (volume.restrict (Ioi 0)) :=
    (Real.measurable_log.div hcont_den.measurable).aestronglyMeasurable
  have hIoc : IntegrableOn (fun x : ℝ ↦ Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1)) (Ioc 0 1) := by
    have hlog_ioc : IntegrableOn Real.log (Ioc (0 : ℝ) 1) :=
      (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).1
    refine (Integrable.const_mul hlog_ioc.norm (1 / a ^ (2 * (n + 1)))).mono'
      (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
    have hden_pos : 0 ≤ (a ^ 2 + x ^ 2) ^ (n + 1) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hden_pos, Real.norm_eq_abs]
    have hden : a ^ (2 * (n + 1)) ≤ (a ^ 2 + x ^ 2) ^ (n + 1) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg x]) _
    rw [div_eq_mul_inv, mul_comm, one_div]
    gcongr
  have hIoi : IntegrableOn (fun x : ℝ ↦ Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1)) (Ioi 1) := by
    have hr : IntegrableOn (fun x : ℝ ↦ 2 * x ^ (-3 / 2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul 2
    refine hr.mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg hx.le) (by positivity))]
    have hlog_le : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
      have h1 : Real.log (x ^ (1 / 2 : ℝ)) ≤ x ^ (1 / 2 : ℝ) :=
        Real.log_le_self (Real.rpow_nonneg hx0.le _)
      rw [Real.log_rpow hx0] at h1
      linarith
    have hden : x ^ 2 ≤ (a ^ 2 + x ^ 2) ^ (n + 1) := by
      calc x ^ 2 = (x ^ 2) ^ 1 := (pow_one _).symm
        _ ≤ (x ^ 2) ^ (n + 1) := pow_le_pow_right₀ (by nlinarith) (by omega)
        _ ≤ (a ^ 2 + x ^ 2) ^ (n + 1) :=
            pow_le_pow_left₀ (sq_nonneg x) (by linarith [sq_nonneg a]) _
    calc Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1)
        ≤ (2 * x ^ (1 / 2 : ℝ)) / x ^ 2 :=
          div_le_div₀ (by positivity) hlog_le (by positivity) hden
      _ = 2 * x ^ (-3 / 2 : ℝ) := by
          rw [show x ^ (2 : ℕ) = x ^ (2 : ℝ) by norm_cast, div_eq_mul_inv,
            ← Real.rpow_neg hx0.le, mul_assoc, ← Real.rpow_add hx0]
          ring_nf
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hunion]
  exact hIoc.union hIoi

private lemma integral_log_div_one_add_sq :
    ∫ t in Ioi (0 : ℝ), Real.log t / (1 + t ^ 2) = 0 := by
  have hcomp := MeasureTheory.integral_comp_rpow_Ioi
    (fun t : ℝ ↦ Real.log t / (1 + t ^ 2)) (p := -1) (by norm_num)
  have heq :
      ∫ t in Ioi (0 : ℝ),
          (|(-1 : ℝ)| * t ^ (-1 - 1 : ℝ)) • (Real.log (t ^ (-1 : ℝ)) / (1 + (t ^ (-1 : ℝ)) ^ 2)) =
        -(∫ t in Ioi (0 : ℝ), Real.log t / (1 + t ^ 2)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [abs_neg, abs_one, one_mul, smul_eq_mul, Real.rpow_neg_one]
    rw [Real.log_inv, show (-1 - 1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg ht.le, Real.rpow_natCast]
    have ht2 : t ^ 2 ≠ 0 := by positivity
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [ht2, hden]
    ring
  rw [heq] at hcomp
  linarith

/-- **Lemma 1** (`Section 2`, `\eqref{lem_eq}`):
$\int_0^\infty \frac{\ln x}{(a^2 + x^2)^{n+1}}\,dx =
\pi \binom{2n}{n} \frac{\ln a - O_n}{(2a)^{2n+1}}$
for all $a > 0$ and $n \in \mathbb{N}$. -/
theorem integral_log_div_sq_add_sq_pow {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1) =
      π * (Nat.centralBinom n : ℝ) * (Real.log a - Harmonic.oddHarmonic n 1) /
        (2 * a) ^ (2 * n + 1) := by
  induction n with
  | zero =>
    have hscale := MeasureTheory.integral_comp_mul_left_Ioi
      (fun x : ℝ ↦ Real.log x / (a ^ 2 + x ^ 2)) 0 ha
    rw [mul_zero] at hscale
    have hsplit :
        ∫ t in Ioi (0 : ℝ), a • (Real.log (a * t) / (a ^ 2 + (a * t) ^ 2)) =
          (Real.log a / a) * (∫ t in Ioi (0 : ℝ), 1 / (1 + t ^ 2)) +
            (1 / a) * (∫ t in Ioi (0 : ℝ), Real.log t / (1 + t ^ 2)) := by
      have hi1 : IntegrableOn (fun t : ℝ ↦ (Real.log a / a) * (1 / (1 + t ^ 2))) (Ioi 0) :=
        IntegrableOn.congr_fun
          ((integrableOn_one_div_sq_add_sq_pow zero_lt_one 0).const_mul (Real.log a / a))
          (fun t _ ↦ by norm_num) measurableSet_Ioi
      have hi2 : IntegrableOn (fun t : ℝ ↦ (1 / a) * (Real.log t / (1 + t ^ 2))) (Ioi 0) :=
        IntegrableOn.congr_fun
          ((integrableOn_log_div_sq_add_sq_pow zero_lt_one 0).const_mul (1 / a))
          (fun t _ ↦ by norm_num) measurableSet_Ioi
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      simp only [smul_eq_mul]
      rw [Real.log_mul ha.ne' ht.ne']
      have ha2 : a ^ 2 ≠ 0 := by positivity
      have hden : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp [ha.ne', ha2, hden]
    have hJ0 : ∫ t in Ioi (0 : ℝ), 1 / (1 + t ^ 2) = π / 2 := by
      have h := integral_one_div_sq_add_sq_pow zero_lt_one 0
      simpa only [one_pow, mul_zero, zero_add, pow_one, Nat.centralBinom_zero, Nat.cast_one,
        mul_one] using h
    rw [integral_smul, smul_eq_mul, hscale, smul_eq_mul, mul_inv_cancel_left₀ ha.ne',
      hJ0, integral_log_div_one_add_sq] at hsplit
    simp only [zero_add, pow_one, Nat.centralBinom_zero, Nat.cast_one,
      Harmonic.oddHarmonic_zero_left, sub_zero]
    rw [hsplit]
    field_simp [ha.ne']
    ring
  | succ n ih =>
    let H : ℝ → ℝ := fun x ↦ x * Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1)
    let h : ℝ → ℝ := fun x ↦
      1 / (a ^ 2 + x ^ 2) ^ (n + 1) -
        (2 * (n : ℝ) + 1) * (Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1)) +
        2 * ((n : ℝ) + 1) * a ^ 2 * (Real.log x / (a ^ 2 + x ^ 2) ^ (n + 2))
    have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (h x) x := fun x (hx : 0 < x) ↦ by
      have hnum : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log x + 1) x := by
        have h1 := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')
        refine h1.congr_deriv ?_
        simp [mul_inv_cancel₀ hx.ne', add_comm]
      have hsq : HasDerivAt (fun t : ℝ ↦ a ^ 2 + t ^ 2) (2 * x) x := by
        simpa using ((hasDerivAt_pow 2 x).const_add (a ^ 2))
      have hpow := hsq.pow (n + 1)
      have hden : (a ^ 2 + x ^ 2) ^ (n + 1) ≠ 0 := by positivity
      have hden2 : a ^ 2 + x ^ 2 ≠ 0 := by positivity
      refine (hnum.div hpow hden).congr_deriv ?_
      dsimp [h]
      rw [show n + 1 + 1 = n + 2 by omega]
      field_simp [hden, hden2]
      push_cast; ring
    have hh_int : IntegrableOn h (Ioi 0) :=
      ((integrableOn_one_div_sq_add_sq_pow ha n).sub
          ((integrableOn_log_div_sq_add_sq_pow ha n).const_mul _)).add
        ((integrableOn_log_div_sq_add_sq_pow ha (n + 1)).const_mul _)
    have hc0 : ContinuousWithinAt H (Ici 0) 0 := by
      have hcont_den : Continuous fun x : ℝ ↦ (a ^ 2 + x ^ 2) ^ (n + 1) :=
        (continuous_const.add (continuous_pow 2)).pow (n + 1)
      have hc : Continuous H :=
        Continuous.div Real.continuous_mul_log hcont_den (fun x ↦ by positivity)
      exact hc.continuousAt.continuousWithinAt
    have hlimTop : Tendsto H atTop (𝓝 0) := by
      have hcomp : Tendsto (fun x : ℝ ↦ 2 * x ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
        simpa [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num] using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        dsimp [H]
        exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hx)) (by positivity)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        dsimp [H]
        have hx0 : 0 < x := by linarith
        have hlog_le : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
          have h1 : Real.log (x ^ (1 / 2 : ℝ)) ≤ x ^ (1 / 2 : ℝ) :=
            Real.log_le_self (Real.rpow_nonneg hx0.le _)
          rw [Real.log_rpow hx0] at h1
          linarith
        have hden : x ^ 2 ≤ (a ^ 2 + x ^ 2) ^ (n + 1) := by
          calc x ^ 2 = (x ^ 2) ^ 1 := (pow_one _).symm
            _ ≤ (x ^ 2) ^ (n + 1) := pow_le_pow_right₀ (by nlinarith) (by omega)
            _ ≤ (a ^ 2 + x ^ 2) ^ (n + 1) :=
                pow_le_pow_left₀ (sq_nonneg x) (by linarith [sq_nonneg a]) _
        calc x * Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1)
            ≤ (x * (2 * x ^ (1 / 2 : ℝ))) / x ^ 2 :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog_le hx0.le)
                (by positivity) hden
          _ = 2 * x ^ (-1 / 2 : ℝ) := by
              rw [show x ^ (2 : ℕ) = x ^ (2 : ℝ) by norm_cast,
                show x * (2 * x ^ (1 / 2 : ℝ)) = 2 * (x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ)) by
                  rw [Real.rpow_one]; ring,
                ← Real.rpow_add hx0, div_eq_mul_inv, ← Real.rpow_neg hx0.le, mul_assoc,
                ← Real.rpow_add hx0]
              ring_nf
    have hint := integral_Ioi_of_hasDerivAt_of_tendsto hc0 hderiv hh_int hlimTop
    simp only [H, zero_mul, zero_div, sub_zero] at hint
    dsimp [h] at hint
    have hiA : IntegrableOn (fun x : ℝ ↦ 1 / (a ^ 2 + x ^ 2) ^ (n + 1)) (Ioi 0) :=
      integrableOn_one_div_sq_add_sq_pow ha n
    have hiB : IntegrableOn
        (fun x : ℝ ↦ (2 * (n : ℝ) + 1) * (Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1))) (Ioi 0) :=
      (integrableOn_log_div_sq_add_sq_pow ha n).const_mul _
    have hiC : IntegrableOn
        (fun x : ℝ ↦ 2 * ((n : ℝ) + 1) * a ^ 2 * (Real.log x / (a ^ 2 + x ^ 2) ^ (n + 2)))
        (Ioi 0) :=
      (integrableOn_log_div_sq_add_sq_pow ha (n + 1)).const_mul _
    have hiAB : IntegrableOn (fun x : ℝ ↦
        1 / (a ^ 2 + x ^ 2) ^ (n + 1) -
          (2 * (n : ℝ) + 1) * (Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1))) (Ioi 0) :=
      IntegrableOn.congr_fun (hiA.sub hiB) (fun _ _ ↦ rfl) measurableSet_Ioi
    rw [integral_add hiAB hiC,
        integral_sub (f := fun x : ℝ ↦ 1 / (a ^ 2 + x ^ 2) ^ (n + 1)) hiA hiB,
        integral_const_mul, integral_const_mul, integral_one_div_sq_add_sq_pow ha n, ih] at hint
    have hcb : ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have ha2 : a ^ 2 ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have h2a : (2 * a) ^ (2 * n + 1) ≠ 0 := by positivity
    have hI : ∫ x in Ioi (0 : ℝ), Real.log x / (a ^ 2 + x ^ 2) ^ (n + 2) =
        ((2 * (n : ℝ) + 1) *
            (π * (Nat.centralBinom n : ℝ) * (Real.log a - Harmonic.oddHarmonic n 1) /
              (2 * a) ^ (2 * n + 1)) -
          π * (Nat.centralBinom n : ℝ) / (2 * a) ^ (2 * n + 1)) /
          (2 * ((n : ℝ) + 1) * a ^ 2) := by
      field_simp [ha2, hn1] at hint ⊢
      linarith
    have hcb_eq : (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) / ((n : ℝ) + 1) := by
      push_cast at hcb
      rw [eq_div_iff hn1]
      linarith [hcb]
    rw [hI, oddHarmonic_one_succ, hcb_eq,
      show (2 * a) ^ (2 * (n + 1) + 1) = (2 * a) ^ (2 * n + 1) * (4 * a ^ 2) by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]; ring]
    field_simp [ha2, hn1, h2n1, h2a]
    ring

/-! ### Geometric Series Evaluations (Lemma 2 and Special Cases) -/

private lemma hasSum_eps_mul_centralBinom_log_sub_oddHarmonic {a ε : ℝ} (ha : 1 < a)
    (hε : |ε| = 1) :
    HasSum (fun n : ℕ ↦ ε ^ n * (Nat.centralBinom n : ℝ) *
        (Real.log a - Harmonic.oddHarmonic n 1) / (2 * a) ^ (2 * n))
      (a * Real.log (a ^ 2 - ε) / (2 * Real.sqrt (a ^ 2 - ε))) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 < a ^ 2 := by nlinarith
  have hsub_pos : 0 < a ^ 2 - ε := by
    have hle : ε ≤ 1 := (le_abs_self ε).trans hε.le
    linarith
  let F : ℕ → ℝ → ℝ := fun n x ↦ ε ^ n * (Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1))
  let bound : ℕ → ℝ → ℝ := fun n x ↦
    (|Real.log x| / (a ^ 2 + x ^ 2)) * (1 / a ^ 2) ^ n
  have hbound_int : IntegrableOn (fun x : ℝ ↦ ∑' n : ℕ, bound n x) (Ioi 0) := by
    have hgeom : ∑' n : ℕ, (1 / a ^ 2) ^ n = a ^ 2 / (a ^ 2 - 1) := by
      rw [tsum_geometric_of_lt_one (by positivity) (by rw [div_lt_one (by positivity)]; exact ha1)]
      have ha2 : a ^ 2 ≠ 0 := by positivity
      have ha21 : a ^ 2 - 1 ≠ 0 := by linarith
      field_simp [ha2, ha21]
    have heq : (fun x : ℝ ↦ ∑' n : ℕ, bound n x) =
        fun x : ℝ ↦ (a ^ 2 / (a ^ 2 - 1)) * |Real.log x / (a ^ 2 + x ^ 2)| := by
      ext x
      dsimp [bound]
      rw [tsum_mul_left, hgeom, abs_div, abs_of_nonneg (by positivity : 0 ≤ a ^ 2 + x ^ 2),
        mul_comm]
    rw [heq]
    exact IntegrableOn.congr_fun
      ((integrableOn_log_div_sq_add_sq_pow ha0 0).norm.const_mul (a ^ 2 / (a ^ 2 - 1)))
      (fun x _ ↦ by simp only [zero_add, pow_one, Real.norm_eq_abs]) measurableSet_Ioi
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi 0))
    (f := fun x : ℝ ↦ Real.log x / (a ^ 2 + x ^ 2 - ε)) bound
    (fun n ↦ ((integrableOn_log_div_sq_add_sq_pow ha0 n).const_mul (ε ^ n)).aestronglyMeasurable)
    (fun n ↦ ?_) ?_ hbound_int ?_
  · have hlim_val : ∫ x in Ioi (0 : ℝ), Real.log x / (a ^ 2 + x ^ 2 - ε) =
        π * Real.log (a ^ 2 - ε) / (4 * Real.sqrt (a ^ 2 - ε)) := by
      set b : ℝ := Real.sqrt (a ^ 2 - ε)
      have hb0 : 0 < b := Real.sqrt_pos.mpr hsub_pos
      have hb2 : b ^ 2 = a ^ 2 - ε := Real.sq_sqrt hsub_pos.le
      have h0 := integral_log_div_sq_add_sq_pow hb0 0
      simp only [pow_one, Nat.centralBinom_zero, Nat.cast_one, mul_one,
        Harmonic.oddHarmonic_zero_left, sub_zero, zero_add] at h0
      have heq_fn : (fun x : ℝ ↦ Real.log x / (a ^ 2 + x ^ 2 - ε)) =
          fun x : ℝ ↦ Real.log x / (b ^ 2 + x ^ 2) := by
        ext x; rw [hb2]; ring_nf
      rw [heq_fn, h0, Real.log_sqrt hsub_pos.le]
      ring
    rw [hlim_val] at hdom
    have hscaled := hdom.mul_left (2 * a / π)
    have hrhs_eq : (2 * a / π) * (π * Real.log (a ^ 2 - ε) / (4 * Real.sqrt (a ^ 2 - ε))) =
        a * Real.log (a ^ 2 - ε) / (2 * Real.sqrt (a ^ 2 - ε)) := by
      have hpi : π ≠ 0 := Real.pi_ne_zero
      have hrt : Real.sqrt (a ^ 2 - ε) ≠ 0 := by positivity
      field_simp [hpi, hrt]
      ring
    rw [hrhs_eq] at hscaled
    refine hscaled.congr_fun fun n ↦ ?_
    rw [integral_const_mul, integral_log_div_sq_add_sq_pow ha0 n]
    have h2a : (2 * a) ^ (2 * n + 1) = (2 * a) ^ (2 * n) * (2 * a) := by rw [pow_succ]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have ha_ne : a ≠ 0 := ha0.ne'
    have h2an : (2 * a) ^ (2 * n) ≠ 0 := by positivity
    rw [h2a]
    field_simp [hpi, ha_ne, h2an]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    dsimp [bound]
    rw [abs_mul, abs_pow, hε, one_pow, one_mul, abs_div,
      abs_of_nonneg (by positivity : 0 ≤ (a ^ 2 + x ^ 2) ^ (n + 1)), pow_succ,
      div_eq_mul_inv (|Real.log x|), mul_inv, mul_comm (((a ^ 2 + x ^ 2) ^ n)⁻¹), ← mul_assoc,
      ← div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [one_div_pow, one_div]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg x]) n)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    dsimp [bound]
    exact (summable_geometric_of_lt_one (by positivity)
      (by rw [div_lt_one (by positivity)]; exact ha1)).mul_left _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    have hden_pos : 0 < a ^ 2 + x ^ 2 := by positivity
    have hratio : ‖ε / (a ^ 2 + x ^ 2)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_div, hε, abs_of_pos hden_pos, div_lt_one hden_pos]
      nlinarith [sq_nonneg x]
    have hgeom := (hasSum_geometric_of_norm_lt_one hratio).mul_left
      (Real.log x / (a ^ 2 + x ^ 2))
    have hrhs_eq : (Real.log x / (a ^ 2 + x ^ 2)) * (1 - ε / (a ^ 2 + x ^ 2))⁻¹ =
        Real.log x / (a ^ 2 + x ^ 2 - ε) := by
      have hsub_ne : a ^ 2 + x ^ 2 - ε ≠ 0 := by nlinarith [sq_nonneg x]
      field_simp [hden_pos.ne', hsub_ne]
    rw [hrhs_eq] at hgeom
    refine hgeom.congr_fun fun n ↦ ?_
    have hp : (a ^ 2 + x ^ 2) ^ (n + 1) = (a ^ 2 + x ^ 2) ^ n * (a ^ 2 + x ^ 2) := pow_succ _ _
    rw [hp, div_pow]
    field_simp [hden_pos.ne']

/-- **Lemma 2** (`Section 2`, `\eqref{2.1}`, interior $a > 1$):
$\sum_{n=0}^\infty (-1)^n \binom{2n}{n} \frac{\ln a - O_n}{(2a)^{2n}} =
\frac{a \ln(a^2 + 1)}{2\sqrt{a^2 + 1}}$. -/
theorem hasSum_neg_one_pow_mul_centralBinom_log_sub_oddHarmonic {a : ℝ} (ha : 1 < a) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) *
        (Real.log a - Harmonic.oddHarmonic n 1) / (2 * a) ^ (2 * n))
      (a * Real.log (a ^ 2 + 1) / (2 * Real.sqrt (a ^ 2 + 1))) := by
  simpa [sub_neg_eq_add] using
    hasSum_eps_mul_centralBinom_log_sub_oddHarmonic ha (ε := -1) (by norm_num)

/-- **Lemma 2** (`Section 2`, `\eqref{2.1}`, full $a \ge 1$ including conditional
convergence at $a = 1$). -/
theorem tendsto_sum_neg_one_pow_mul_centralBinom_log_sub_oddHarmonic {a : ℝ} (ha : 1 ≤ a) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) *
        (Real.log a - Harmonic.oddHarmonic n 1) / (2 * a) ^ (2 * n))
      atTop (𝓝 (a * Real.log (a ^ 2 + 1) / (2 * Real.sqrt (a ^ 2 + 1)))) := by
  rcases eq_or_lt_of_le ha with rfl | hgt
  · have hlim :
        Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, (-1 : ℝ) ^ n *
            (Real.centralBinomHalf n * Harmonic.oddHarmonic n 1))
          atTop (𝓝 (-Real.log 2 / (2 * Real.sqrt 2))) := by
      refine tendsto_sum_alternating_mul_pow_one (N₀ := 1)
        antitoneOn_centralBinomHalf_mul_oddHarmonic
        (fun k _ ↦ mul_nonneg (Real.centralBinomHalf_pos k).le (Harmonic.oddHarmonic_nonneg k 1))
        tendsto_centralBinomHalf_mul_oddHarmonic_atTop
        (g := fun r ↦ -Real.log (1 + r) / (2 * Real.sqrt (1 + r)))
        (fun r hr ↦ ?_) ?_
      · rcases eq_or_lt_of_le hr.1 with rfl | hr0
        · simp only [add_zero, Real.log_one, neg_zero, Real.sqrt_one, mul_one, zero_div]
          refine hasSum_zero.congr_fun fun k ↦ ?_
          rcases k with _ | m <;> simp
        · set b : ℝ := 1 / Real.sqrt r
          have hb : 1 < b := by
            rw [one_lt_div (Real.sqrt_pos.mpr hr0), Real.sqrt_lt' zero_lt_one]
            linarith [hr.2]
          have hb_pos : 0 < b := by linarith
          have hb2 : b ^ 2 = 1 / r := by
            dsimp [b]; rw [div_pow, one_pow, Real.sq_sqrt hr0.le]
          have h1 := hasSum_neg_one_pow_mul_centralBinom_log_sub_oddHarmonic hb
          have h2 := hasSum_centralBinom_mul_pow (x := -(r / 4)) (by
            rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hr0]
            linarith [hr.2])
          have hcomb := (h2.mul_left (Real.log b)).sub h1
          have hrhs : Real.log b * (1 / Real.sqrt (1 - 4 * -(r / 4))) -
              b * Real.log (b ^ 2 + 1) / (2 * Real.sqrt (b ^ 2 + 1)) =
              -Real.log (1 + r) / (2 * Real.sqrt (1 + r)) := by
            have hlogb : Real.log b = -(1 / 2 : ℝ) * Real.log r := by
              dsimp [b]
              rw [one_div, Real.log_inv, Real.log_sqrt hr0.le]
              ring
            have h1r : 0 < 1 + r := by linarith
            have hb21 : b ^ 2 + 1 = (1 + r) / r := by
              rw [hb2]; field_simp [hr0.ne']
            have hrt_b : Real.sqrt (b ^ 2 + 1) = Real.sqrt (1 + r) / Real.sqrt r := by
              rw [hb21, Real.sqrt_div h1r.le]
            rw [show 1 - 4 * -(r / 4) = 1 + r by ring, hrt_b, hb21, hlogb,
              Real.log_div h1r.ne' hr0.ne']
            dsimp [b]
            have hrt_r : Real.sqrt r ≠ 0 := by positivity
            have hrt_1r : Real.sqrt (1 + r) ≠ 0 := by positivity
            field_simp [hrt_r, hrt_1r]
            ring
          rw [hrhs] at hcomb
          refine hcomb.congr_fun fun k ↦ ?_
          rw [Real.centralBinomHalf_def]
          have h2b : (2 * b) ^ (2 * k) = 4 ^ k / r ^ k := by
            rw [show (2 * b) ^ (2 * k) = ((2 * b) ^ 2) ^ k by rw [pow_mul],
              mul_pow, hb2, one_div, mul_pow, inv_pow, ← div_eq_mul_inv]
            norm_num
          rw [h2b]
          have hrk : r ^ k ≠ 0 := pow_ne_zero k hr0.ne'
          have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
          have hpow : (-(r / 4)) ^ k = (-1 : ℝ) ^ k * r ^ k / 4 ^ k := by
            rw [show -(r / 4) = (-1 : ℝ) * r / 4 by ring, div_pow, mul_pow]
          rw [hpow]
          field_simp [hrk, h4k]
          ring
      · have hcont : ContinuousAt (fun r : ℝ ↦ -Real.log (1 + r) / (2 * Real.sqrt (1 + r))) 1 := by
          refine ((Real.continuousAt_log (by norm_num) |>.comp
              (continuous_const.add continuous_id).continuousAt).neg).div ?_ (by positivity)
          exact continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
            (continuous_const.add continuous_id).continuousAt)
        have hev := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hev
    have hneg := hlim.neg
    have hrhs_eq : -(-Real.log 2 / (2 * Real.sqrt 2)) =
        (1 : ℝ) * Real.log ((1 : ℝ) ^ 2 + 1) / (2 * Real.sqrt ((1 : ℝ) ^ 2 + 1)) := by
      norm_num; ring
    rw [hrhs_eq] at hneg
    refine hneg.congr fun N ↦ ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [Real.centralBinomHalf_def, Real.log_one, zero_sub,
      show (2 * (1 : ℝ)) ^ (2 * n) = 4 ^ n by
        rw [mul_one, show (2 : ℝ) ^ (2 * n) = (2 ^ 2) ^ n by rw [pow_mul]]; norm_num]
    ring
  · exact (hasSum_neg_one_pow_mul_centralBinom_log_sub_oddHarmonic hgt).tendsto_sum_nat

/-- **Lemma 2** (`Section 2`, `\eqref{2.2}`, $a > 1$):
$\sum_{n=0}^\infty \binom{2n}{n} \frac{\ln a - O_n}{(2a)^{2n}} =
\frac{a \ln(a^2 - 1)}{2\sqrt{a^2 - 1}}$. -/
theorem hasSum_centralBinom_log_sub_oddHarmonic {a : ℝ} (ha : 1 < a) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) *
        (Real.log a - Harmonic.oddHarmonic n 1) / (2 * a) ^ (2 * n))
      (a * Real.log (a ^ 2 - 1) / (2 * Real.sqrt (a ^ 2 - 1))) := by
  simpa using hasSum_eps_mul_centralBinom_log_sub_oddHarmonic ha (ε := 1) (by norm_num)

/-! ### Seven Special Cases of Lemma 2 (Section 2, L193–203) -/

/-- Special case 1 (`Section 2`, L193):
$\sum_{n=0}^\infty (-1)^n \binom{2n}{n} \frac{O_n}{4^n} = -\frac{\ln 2}{2\sqrt{2}}$. -/
theorem tendsto_sum_neg_one_pow_mul_centralBinom_oddHarmonic_div_four_pow :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ range N, (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) *
          (Harmonic.oddHarmonic n 1 / 4 ^ n))
      atTop (𝓝 (-Real.log 2 / (2 * Real.sqrt 2))) := by
  have h := (tendsto_sum_neg_one_pow_mul_centralBinom_log_sub_oddHarmonic le_rfl).neg
  have hrhs_eq : -((1 : ℝ) * Real.log ((1 : ℝ) ^ 2 + 1) / (2 * Real.sqrt ((1 : ℝ) ^ 2 + 1))) =
      -Real.log 2 / (2 * Real.sqrt 2) := by norm_num; ring
  rw [hrhs_eq] at h
  refine h.congr fun N ↦ ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Real.log_one, zero_sub,
    show (2 * (1 : ℝ)) ^ (2 * n) = 4 ^ n by
      rw [mul_one, show (2 : ℝ) ^ (2 * n) = (2 ^ 2) ^ n by rw [pow_mul]]; norm_num]
  ring

/-- Special case 2 (`Section 2`, L194):
$\sum_{n=0}^\infty (-1)^n \binom{2n}{n} \frac{\ln 2 - O_n}{16^n} = \frac{\ln 5}{\sqrt{5}}$. -/
theorem hasSum_neg_one_pow_mul_centralBinom_log_two_sub_oddHarmonic :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) *
        ((Real.log 2 - Harmonic.oddHarmonic n 1) / 16 ^ n))
      (Real.log 5 / Real.sqrt 5) := by
  have h := hasSum_neg_one_pow_mul_centralBinom_log_sub_oddHarmonic (a := 2) (by norm_num)
  have hrhs_eq : (2 : ℝ) * Real.log ((2 : ℝ) ^ 2 + 1) / (2 * Real.sqrt ((2 : ℝ) ^ 2 + 1)) =
      Real.log 5 / Real.sqrt 5 := by norm_num; ring
  rw [hrhs_eq] at h
  refine h.congr_fun fun n ↦ ?_
  rw [show (2 * (2 : ℝ)) ^ (2 * n) = 16 ^ n by
    rw [show (2 * (2 : ℝ)) ^ (2 * n) = ((2 * (2 : ℝ)) ^ 2) ^ n by rw [pow_mul]]; norm_num]
  ring

/-- Special case 3 (`Section 2`, L195):
$\sum_{n=0}^\infty (-1)^n \binom{2n}{n} \frac{\ln\varphi - O_n}{(2\varphi)^{2n}} =
\frac{\varphi \ln(\sqrt{5}\,\varphi)}{2\sqrt{2 + \varphi}}$. -/
theorem hasSum_neg_one_pow_mul_centralBinom_log_goldenRatio_sub_oddHarmonic :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) *
        ((Real.log Real.goldenRatio - Harmonic.oddHarmonic n 1) /
          (2 * Real.goldenRatio) ^ (2 * n)))
      (Real.goldenRatio * Real.log (Real.sqrt 5 * Real.goldenRatio) /
        (2 * Real.sqrt (2 + Real.goldenRatio))) := by
  have h := hasSum_neg_one_pow_mul_centralBinom_log_sub_oddHarmonic Real.one_lt_goldenRatio
  have hsq : Real.goldenRatio ^ 2 + 1 = Real.sqrt 5 * Real.goldenRatio := by
    rw [Real.goldenRatio_sq]; linarith [goldenRatio_add_two]
  have hcomm : Real.goldenRatio ^ 2 + 1 = 2 + Real.goldenRatio := by
    rw [Real.goldenRatio_sq]; ring
  have hrhs_eq :
      Real.goldenRatio * Real.log (Real.goldenRatio ^ 2 + 1) /
          (2 * Real.sqrt (Real.goldenRatio ^ 2 + 1)) =
        Real.goldenRatio * Real.log (Real.sqrt 5 * Real.goldenRatio) /
          (2 * Real.sqrt (2 + Real.goldenRatio)) := by
    rw [hsq] at hcomm ⊢
    rw [← hcomm]
  rw [hrhs_eq] at h
  refine h.congr_fun fun _ ↦ by ring

/-- Special case 4 (`Section 2`, L196):
$\sum_{n=0}^\infty (-1)^n \binom{2n}{n} \frac{\ln\varphi - 2 O_n}{(4\varphi)^n} =
\frac{2\ln\varphi}{\sqrt{\varphi}}$. -/
theorem hasSum_neg_one_pow_mul_centralBinom_log_goldenRatio_sub_two_mul :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) *
        ((Real.log Real.goldenRatio - 2 * Harmonic.oddHarmonic n 1) /
          (4 * Real.goldenRatio) ^ n))
      (2 * Real.log Real.goldenRatio / Real.sqrt Real.goldenRatio) := by
  have hphi1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hphi0 : 0 < Real.goldenRatio := by linarith
  have ha : 1 < Real.sqrt Real.goldenRatio := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  have h := (hasSum_neg_one_pow_mul_centralBinom_log_sub_oddHarmonic ha).mul_left 2
  have hsq : Real.sqrt Real.goldenRatio ^ 2 = Real.goldenRatio := Real.sq_sqrt hphi0.le
  have hphi1_eq : Real.goldenRatio + 1 = Real.goldenRatio ^ 2 := by
    rw [Real.goldenRatio_sq]
  have hrhs_eq :
      2 * (Real.sqrt Real.goldenRatio * Real.log (Real.sqrt Real.goldenRatio ^ 2 + 1) /
          (2 * Real.sqrt (Real.sqrt Real.goldenRatio ^ 2 + 1))) =
        2 * Real.log Real.goldenRatio / Real.sqrt Real.goldenRatio := by
    rw [hsq, hphi1_eq, Real.sqrt_sq hphi0.le, Real.log_pow]
    push_cast
    have hrt : Real.sqrt Real.goldenRatio ≠ 0 := by positivity
    have hphi_ne : Real.goldenRatio ≠ 0 := hphi0.ne'
    have h2phi : 2 * Real.goldenRatio = 1 + Real.sqrt 5 := by
      simp only [Real.goldenRatio]; ring
    field_simp [hrt, hphi_ne]
    rw [hsq, h2phi]
    ring
  rw [hrhs_eq] at h
  refine h.congr_fun fun n ↦ ?_
  rw [Real.log_sqrt hphi0.le,
    show (2 * Real.sqrt Real.goldenRatio) ^ (2 * n) = (4 * Real.goldenRatio) ^ n by
      rw [show (2 * Real.sqrt Real.goldenRatio) ^ (2 * n) =
            ((2 * Real.sqrt Real.goldenRatio) ^ 2) ^ n by rw [pow_mul],
        mul_pow, hsq]; norm_num]
  have hden : (4 * Real.goldenRatio) ^ n ≠ 0 := by positivity
  field_simp [hden]

/-- Special case 5 (`Section 2`, L201):
$\sum_{n=0}^\infty \binom{2n}{n} \frac{\ln\varphi - O_n}{(2\varphi)^{2n}} =
\frac{\sqrt{\varphi}}{2} \ln\varphi$. -/
theorem hasSum_centralBinom_log_goldenRatio_sub_oddHarmonic :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) *
        ((Real.log Real.goldenRatio - Harmonic.oddHarmonic n 1) /
          (2 * Real.goldenRatio) ^ (2 * n)))
      (Real.sqrt Real.goldenRatio / 2 * Real.log Real.goldenRatio) := by
  have hphi1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hphi0 : 0 < Real.goldenRatio := by linarith
  have h := hasSum_centralBinom_log_sub_oddHarmonic hphi1
  have hsub : Real.goldenRatio ^ 2 - 1 = Real.goldenRatio := by
    rw [Real.goldenRatio_sq]; ring
  have hrhs_eq :
      Real.goldenRatio * Real.log (Real.goldenRatio ^ 2 - 1) /
          (2 * Real.sqrt (Real.goldenRatio ^ 2 - 1)) =
        Real.sqrt Real.goldenRatio / 2 * Real.log Real.goldenRatio := by
    rw [hsub]
    have hrt : Real.sqrt Real.goldenRatio ≠ 0 := by positivity
    have hsq : Real.sqrt Real.goldenRatio ^ 2 = Real.goldenRatio := Real.sq_sqrt hphi0.le
    have h2phi : 2 * Real.goldenRatio = 1 + Real.sqrt 5 := by
      simp only [Real.goldenRatio]; ring
    field_simp [hrt]
    rw [hsq, ← h2phi]
    ring
  rw [hrhs_eq] at h
  refine h.congr_fun fun _ ↦ by ring

/-- Special case 6 (`Section 2`, L201):
$\sum_{n=0}^\infty \binom{2n}{n} \frac{\ln 2 - O_n}{16^n} = \frac{\ln 3}{\sqrt{3}}$. -/
theorem hasSum_centralBinom_log_two_sub_oddHarmonic :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) *
        ((Real.log 2 - Harmonic.oddHarmonic n 1) / 16 ^ n))
      (Real.log 3 / Real.sqrt 3) := by
  have h := hasSum_centralBinom_log_sub_oddHarmonic (a := 2) (by norm_num)
  have hrhs_eq : (2 : ℝ) * Real.log ((2 : ℝ) ^ 2 - 1) / (2 * Real.sqrt ((2 : ℝ) ^ 2 - 1)) =
      Real.log 3 / Real.sqrt 3 := by norm_num; ring
  rw [hrhs_eq] at h
  refine h.congr_fun fun n ↦ ?_
  rw [show (2 * (2 : ℝ)) ^ (2 * n) = 16 ^ n by
    rw [show (2 * (2 : ℝ)) ^ (2 * n) = ((2 * (2 : ℝ)) ^ 2) ^ n by rw [pow_mul]]; norm_num]
  ring

/-- Special case 7 (`Section 2`, L202):
$\sum_{n=0}^\infty \binom{2n}{n} \frac{\ln(2\varphi) - 2 O_n}{(8\varphi)^n} =
\frac{\sqrt{2\varphi} \ln 5}{2\sqrt[4]{5}}$. -/
theorem hasSum_centralBinom_log_two_mul_goldenRatio_sub_two_mul :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) *
        ((Real.log (2 * Real.goldenRatio) - 2 * Harmonic.oddHarmonic n 1) /
          (8 * Real.goldenRatio) ^ n))
      (Real.sqrt (2 * Real.goldenRatio) * Real.log 5 / (2 * (5 : ℝ) ^ (1 / 4 : ℝ))) := by
  have hphi1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hphi0 : 0 < Real.goldenRatio := by linarith
  have ha : 1 < Real.sqrt (2 * Real.goldenRatio) := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  have h := (hasSum_centralBinom_log_sub_oddHarmonic ha).mul_left 2
  have hsq : Real.sqrt (2 * Real.goldenRatio) ^ 2 = 2 * Real.goldenRatio :=
    Real.sq_sqrt (by positivity)
  have hsub : Real.sqrt (2 * Real.goldenRatio) ^ 2 - 1 = Real.sqrt 5 := by
    rw [hsq, Real.goldenRatio]
    ring
  have hrhs_eq :
      2 * (Real.sqrt (2 * Real.goldenRatio) *
          Real.log (Real.sqrt (2 * Real.goldenRatio) ^ 2 - 1) /
          (2 * Real.sqrt (Real.sqrt (2 * Real.goldenRatio) ^ 2 - 1))) =
        Real.sqrt (2 * Real.goldenRatio) * Real.log 5 / (2 * (5 : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [hsub]
    have hrt5 : Real.sqrt (Real.sqrt 5) = (5 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hrt5, Real.log_sqrt (by positivity)]
    have h54 : (5 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
    field_simp [h54]
  rw [hrhs_eq] at h
  refine h.congr_fun fun n ↦ ?_
  rw [Real.log_sqrt (by positivity),
    show (2 * Real.sqrt (2 * Real.goldenRatio)) ^ (2 * n) = (8 * Real.goldenRatio) ^ n by
      rw [show (2 * Real.sqrt (2 * Real.goldenRatio)) ^ (2 * n) =
            ((2 * Real.sqrt (2 * Real.goldenRatio)) ^ 2) ^ n by rw [pow_mul],
        mul_pow, hsq]; norm_num; ring_nf]
  have hden : (8 * Real.goldenRatio) ^ n ≠ 0 := by positivity
  field_simp [hden]

/-! ### Chen's Odd-Harmonic Generating Functions (Theorem 1) -/

/-- **Theorem 1** (`Section 2`, `\eqref{main_id1}`, interior $|x| < 1/4$):
$\sum_{n=0}^\infty \binom{2n}{n} O_n x^n = -\frac{\ln(1 - 4x)}{2\sqrt{1 - 4x}}$. -/
theorem hasSum_centralBinom_mul_oddHarmonic_mul_pow {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 * x ^ n)
      (-Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x))) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [mul_zero, sub_zero, Real.log_one, neg_zero, zero_div]
    refine hasSum_zero.congr_fun fun n ↦ ?_
    rcases n with _ | m <;> simp
  · have hx_pos : 0 < |x| := abs_pos.mpr hx0
    set a : ℝ := 1 / (2 * Real.sqrt |x|)
    have ha : 1 < a := by
      rw [one_lt_div (by positivity)]
      have hsq : (2 * Real.sqrt |x|) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hx_pos.le]; linarith
      nlinarith
    have ha0 : 0 < a := by linarith
    have ha2 : a ^ 2 = 1 / (4 * |x|) := by
      dsimp [a]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hx_pos.le]; ring
    have h14x : 0 < 1 - 4 * x := by linarith [abs_lt.mp hx]
    have hcb := (hasSum_centralBinom_mul_pow hx).mul_left (Real.log a)
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos'
    · have habs : |x| = -x := abs_of_neg hx_neg
      have h2 := hasSum_neg_one_pow_mul_centralBinom_log_sub_oddHarmonic ha
      have hcomb := hcb.sub h2
      have hrhs : Real.log a * (1 / Real.sqrt (1 - 4 * x)) -
          a * Real.log (a ^ 2 + 1) / (2 * Real.sqrt (a ^ 2 + 1)) =
          -Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x)) := by
        have hx_neg' : 0 < -x := neg_pos.mpr hx_neg
        have hloga : Real.log a = -(1 / 2 : ℝ) * Real.log (4 * (-x)) := by
          dsimp [a]
          rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity),
            Real.log_sqrt hx_pos.le, habs, Real.log_mul (by norm_num) hx_neg'.ne',
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          push_cast; ring
        have ha21 : a ^ 2 + 1 = (1 - 4 * x) / (4 * (-x)) := by
          rw [ha2, habs]; field_simp [hx_neg.ne']; ring
        have hrt_a : Real.sqrt (a ^ 2 + 1) =
            Real.sqrt (1 - 4 * x) / (2 * Real.sqrt (-x)) := by
          have hrt4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [ha21, Real.sqrt_div h14x.le, Real.sqrt_mul (by norm_num), hrt4]
        rw [hrt_a, ha21, hloga, Real.log_div h14x.ne' (by positivity)]
        dsimp [a]
        rw [habs]
        have hrt_x : Real.sqrt (-x) ≠ 0 := by positivity
        have hrt_14 : Real.sqrt (1 - 4 * x) ≠ 0 := by positivity
        field_simp [hrt_x, hrt_14]
        ring
      rw [hrhs] at hcomb
      refine hcomb.congr_fun fun n ↦ ?_
      have h2a : (2 * a) ^ (2 * n) = 1 / (-x) ^ n := by
        rw [show (2 * a) ^ (2 * n) = ((2 * a) ^ 2) ^ n by rw [pow_mul],
          mul_pow, ha2, habs,
          show (2 : ℝ) ^ 2 * (1 / (4 * -x)) = 1 / (-x) by field_simp [hx_neg.ne']; norm_num,
          div_pow, one_pow]
      rw [h2a]
      have hxk : (-x) ^ n ≠ 0 := pow_ne_zero n (by linarith)
      have hpow : x ^ n = (-1 : ℝ) ^ n * (-x) ^ n := by
        rw [← mul_pow]; ring_nf
      rw [hpow, one_div]
      field_simp [hxk]
      ring
    · have habs : |x| = x := abs_of_pos hx_pos'
      have h2 := hasSum_centralBinom_log_sub_oddHarmonic ha
      have hcomb := hcb.sub h2
      have hrhs : Real.log a * (1 / Real.sqrt (1 - 4 * x)) -
          a * Real.log (a ^ 2 - 1) / (2 * Real.sqrt (a ^ 2 - 1)) =
          -Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x)) := by
        have hloga : Real.log a = -(1 / 2 : ℝ) * Real.log (4 * x) := by
          dsimp [a]
          rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity),
            Real.log_sqrt hx_pos.le, habs, Real.log_mul (by norm_num) hx_pos'.ne',
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          push_cast; ring
        have ha21 : a ^ 2 - 1 = (1 - 4 * x) / (4 * x) := by
          rw [ha2, habs]; field_simp [hx_pos'.ne']
        have hrt_a : Real.sqrt (a ^ 2 - 1) =
            Real.sqrt (1 - 4 * x) / (2 * Real.sqrt x) := by
          have hrt4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [ha21, Real.sqrt_div h14x.le, Real.sqrt_mul (by norm_num), hrt4]
        rw [hrt_a, ha21, hloga, Real.log_div h14x.ne' (by positivity)]
        dsimp [a]
        rw [habs]
        have hrt_x : Real.sqrt x ≠ 0 := by positivity
        have hrt_14 : Real.sqrt (1 - 4 * x) ≠ 0 := by positivity
        field_simp [hrt_x, hrt_14]
        ring
      rw [hrhs] at hcomb
      refine hcomb.congr_fun fun n ↦ ?_
      have h2a : (2 * a) ^ (2 * n) = 1 / x ^ n := by
        rw [show (2 * a) ^ (2 * n) = ((2 * a) ^ 2) ^ n by rw [pow_mul],
          mul_pow, ha2, habs,
          show (2 : ℝ) ^ 2 * (1 / (4 * x)) = 1 / x by field_simp [hx_pos'.ne']; norm_num,
          div_pow, one_pow]
      rw [h2a, one_div]
      have hxk : x ^ n ≠ 0 := pow_ne_zero n hx_pos'.ne'
      field_simp [hxk]
      ring

/-- **Theorem 1** (`Section 2`, `\eqref{main_id1}`, full interval $x \in [-1/4, 1/4)$):
$\sum_{n=0}^\infty \binom{2n}{n} O_n x^n = -\frac{\ln(1 - 4x)}{2\sqrt{1 - 4x}}$. -/
theorem tendsto_sum_centralBinom_mul_oddHarmonic_mul_pow {x : ℝ}
    (hx : x ∈ Set.Ico (-1 / 4 : ℝ) (1 / 4)) :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ range N, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 * x ^ n)
      atTop (𝓝 (-Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x)))) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · have h := tendsto_sum_neg_one_pow_mul_centralBinom_oddHarmonic_div_four_pow
    have hrhs_eq : -Real.log 2 / (2 * Real.sqrt 2) =
        -Real.log (1 - 4 * (-1 / 4 : ℝ)) / (2 * Real.sqrt (1 - 4 * (-1 / 4 : ℝ))) := by
      norm_num
    rw [hrhs_eq] at h
    refine h.congr fun N ↦ sum_congr rfl fun n _ ↦ ?_
    rw [show (-1 / 4 : ℝ) = (-1 : ℝ) / 4 by norm_num, div_pow]; ring
  · exact (hasSum_centralBinom_mul_oddHarmonic_mul_pow
      (abs_lt.mpr ⟨by linarith, hx.2⟩)).tendsto_sum_nat

/-- **Theorem 1** (`Section 2`, `\eqref{main_id2}`, interior $|x| < 1/4$):
$\sum_{n=0}^\infty (-1)^n \binom{2n}{n} O_n x^n = -\frac{\ln(1 + 4x)}{2\sqrt{1 + 4x}}$. -/
theorem hasSum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_mul_pow {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 * x ^ n)
      (-Real.log (1 + 4 * x) / (2 * Real.sqrt (1 + 4 * x))) := by
  have hx' : |-x| < 1 / 4 := by rwa [abs_neg]
  have h := hasSum_centralBinom_mul_oddHarmonic_mul_pow hx'
  rw [show 1 - 4 * -x = 1 + 4 * x by ring] at h
  refine h.congr_fun fun n ↦ ?_
  rw [neg_eq_neg_one_mul x, mul_pow]; ring

/-- **Theorem 1** (`Section 2`, `\eqref{main_id2}`, full interval $x \in (-1/4, 1/4]$):
$\sum_{n=0}^\infty (-1)^n \binom{2n}{n} O_n x^n = -\frac{\ln(1 + 4x)}{2\sqrt{1 + 4x}}$. -/
theorem tendsto_sum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_mul_pow {x : ℝ}
    (hx : x ∈ Set.Ioc (-1 / 4 : ℝ) (1 / 4)) :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ range N, (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 * x ^ n)
      atTop (𝓝 (-Real.log (1 + 4 * x) / (2 * Real.sqrt (1 + 4 * x)))) := by
  have hx' : -x ∈ Set.Ico (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := tendsto_sum_centralBinom_mul_oddHarmonic_mul_pow hx'
  rw [show 1 - 4 * -x = 1 + 4 * x by ring] at h
  refine h.congr fun N ↦ sum_congr rfl fun n _ ↦ ?_
  rw [neg_eq_neg_one_mul x, mul_pow]; ring

end Papers.arxiv_2401_02470
