module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Ducharme, "Unifying trigonometric
   and hyperbolic function derivatives via negative integer order polylogarithms",
   arXiv:2405.19371 (v1), https://arxiv.org/abs/2405.19371. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Negative-Integer-Order Polylogarithms, Stirling Numbers, and Cotangent Derivatives

This module formalizes Section 1 of Andrew Ducharme's paper on negative-integer-order
polylogarithms, establishing:
1. The Euler differential operator `eulerOp f w = w * deriv f w`, its scaling invariance, and
   the exponential substitution formula `(eulerOp^[n]) f (exp (c * x)) = c⁻¹ ^ n *
   iteratedDeriv n (fun t ↦ f (exp (c * t))) x`.
2. The open-unit-disk power series expansion `Li_{-n}(z) = ∑_{k ≥ 0} (k + 1)^n z^{k + 1}` for
   `‖z‖ < 1`.
3. The finite Stirling-number-of-the-second-kind formula for `Li_{-n}(z)` at `z ≠ 1`.
4. The cotangent substitution `z = exp (I * x)` relating `Li_{-n}(exp (I * x))` to
   `iteratedDeriv n (fun t ↦ cot (t / 2)) x` and to a polynomial in `I * cot (x / 2) - 1`.
5. The real `artanh` mirror identity `Li_{-n}(x) - Li_{-n}(-x) = 2 ((t d/dt)^{n+1} artanh)(x)`
   for `|x| < 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2405_19371

public section

/-! ### 1. Euler differential operator and exponential substitution -/

/-- The Euler differential operator `f ↦ (w ↦ w * deriv f w)` on complex functions. -/
noncomputable def eulerOp (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  w * deriv f w

/-- Unapplied definitional equation for `eulerOp`. -/
theorem eulerOp_def : eulerOp = fun (f : ℂ → ℂ) (w : ℂ) ↦ w * deriv f w := by
  ext f w
  simp [eulerOp]

/-- Pointwise evaluation of the Euler differential operator. -/
@[simp]
theorem eulerOp_apply (f : ℂ → ℂ) (w : ℂ) : eulerOp f w = w * deriv f w := by
  rw [eulerOp_def]

/-- Negative-integer-order polylogarithms are iterates of `eulerOp` applied to `w / (1 - w)`. -/
theorem polylog_neg_nat_eq_iterate_eulerOp (n : ℕ) :
    TauCeti.Polylog.polylog (-(n : ℤ)) = (eulerOp^[n]) (fun w ↦ w / (1 - w)) := by
  rw [TauCeti.Polylog.polylog_neg_nat n, eulerOp_def]

private lemma analyticAt_eulerOp {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (eulerOp f) z := by
  rw [eulerOp_def]
  exact analyticAt_id.mul hf.deriv

private lemma analyticAt_iterate_eulerOp (n : ℕ) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ ((eulerOp^[n]) f) z := by
  induction n generalizing z with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact analyticAt_eulerOp (ih hf)

/-- Scaling invariance of iterates of `eulerOp` for functions analytic at `c * z`. -/
theorem iterate_eulerOp_mul (n : ℕ) (c : ℂ) {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f (c * z)) :
    (eulerOp^[n]) f (c * z) = (eulerOp^[n]) (fun w ↦ f (c * w)) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', eulerOp_apply, eulerOp_apply]
    have hev_an : ∀ᶠ w in nhds z, AnalyticAt ℂ f (c * w) :=
      (continuous_const.mul continuous_id).continuousAt.eventually hf.eventually_analyticAt
    have hev_eq : (fun w ↦ (eulerOp^[n]) (fun u ↦ f (c * u)) w) =ᶠ[nhds z]
        (fun w ↦ (eulerOp^[n]) f (c * w)) :=
      hev_an.mono fun w hw ↦ (ih hw).symm
    have hdiff_fn : DifferentiableAt ℂ ((eulerOp^[n]) f) (c * z) :=
      (analyticAt_iterate_eulerOp n hf).differentiableAt
    have hchain : HasDerivAt (fun w ↦ (eulerOp^[n]) f (c * w))
        (deriv ((eulerOp^[n]) f) (c * z) * c) z := by
      have hmul : HasDerivAt (fun w : ℂ ↦ c * w) c z := by
        simpa using (hasDerivAt_id z).const_mul c
      exact hdiff_fn.hasDerivAt.comp z hmul
    rw [hev_eq.deriv_eq, hchain.deriv]
    ring

private lemma differentiableAt_iteratedDeriv_of_analyticAt (k : ℕ) {g : ℂ → ℂ} {x : ℂ}
    (hg : AnalyticAt ℂ g x) :
    DifferentiableAt ℂ (iteratedDeriv k g) x := by
  have hcd : ContDiffAt ℂ ⊤ g x := hg.contDiffAt
  have hlt : ((k : ℕ) : WithTop ℕ∞) < ⊤ := WithTop.coe_lt_top (k : ℕ∞)
  have hfderiv : DifferentiableAt ℂ (iteratedFDeriv ℂ k g) x :=
    hcd.differentiableAt_iteratedFDeriv hlt
  rw [iteratedDeriv_eq_equiv_comp]
  let L : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ ℂ) ℂ →L[ℂ] ℂ :=
    ((ContinuousMultilinearMap.piFieldEquiv ℂ (Fin k) ℂ).symm.toContinuousLinearEquiv : _)
  exact L.differentiableAt.comp x hfderiv

/-- Exponential substitution formula relating `(eulerOp^[n]) f (exp (c * x))` to `iteratedDeriv`. -/
theorem iterate_eulerOp_comp_exp (n : ℕ) {c : ℂ} (hc : c ≠ 0) {f : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f (Complex.exp (c * x))) :
    (eulerOp^[n]) f (Complex.exp (c * x)) =
      c⁻¹ ^ n * iteratedDeriv n (fun t ↦ f (Complex.exp (c * t))) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', eulerOp_apply, iteratedDeriv_succ]
    have hcont : Continuous (fun t : ℂ ↦ Complex.exp (c * t)) :=
      Complex.continuous_exp.comp (continuous_const.mul continuous_id)
    have hev_an : ∀ᶠ t in nhds x, AnalyticAt ℂ f (Complex.exp (c * t)) :=
      hcont.continuousAt.eventually hf.eventually_analyticAt
    have hev_eq : (fun t ↦ (eulerOp^[n]) f (Complex.exp (c * t))) =ᶠ[nhds x]
        (fun t ↦ c⁻¹ ^ n * iteratedDeriv n (fun s ↦ f (Complex.exp (c * s))) t) :=
      hev_an.mono fun t ht ↦ ih ht
    have hdiff_fn : DifferentiableAt ℂ ((eulerOp^[n]) f) (Complex.exp (c * x)) :=
      (analyticAt_iterate_eulerOp n hf).differentiableAt
    have hchain : HasDerivAt (fun t ↦ (eulerOp^[n]) f (Complex.exp (c * t)))
        (deriv ((eulerOp^[n]) f) (Complex.exp (c * x)) * (Complex.exp (c * x) * c)) x := by
      have hmul : HasDerivAt (fun t : ℂ ↦ c * t) c x := by
        simpa using (hasDerivAt_id x).const_mul c
      have hexp : HasDerivAt (fun t ↦ Complex.exp (c * t)) (Complex.exp (c * x) * c) x :=
        (Complex.hasDerivAt_exp (c * x)).comp x hmul
      exact hdiff_fn.hasDerivAt.comp x hexp
    have hderiv_lhs : deriv (fun t ↦ (eulerOp^[n]) f (Complex.exp (c * t))) x =
        c * (Complex.exp (c * x) * deriv ((eulerOp^[n]) f) (Complex.exp (c * x))) := by
      rw [hchain.deriv]
      ring
    have hderiv_rhs : deriv (fun t ↦ c⁻¹ ^ n * iteratedDeriv n (fun s ↦ f (Complex.exp (c * s))) t)
        x = c⁻¹ ^ n * deriv (iteratedDeriv n (fun s ↦ f (Complex.exp (c * s)))) x := by
      have hlin : AnalyticAt ℂ (fun s : ℂ ↦ c * s) x :=
        (analyticAt_const (v := c)).mul analyticAt_id
      have hexp_an : AnalyticAt ℂ (fun s : ℂ ↦ Complex.exp (c * s)) x :=
        AnalyticAt.cexp' hlin
      have hcomp_an : AnalyticAt ℂ (fun s ↦ f (Complex.exp (c * s))) x :=
        AnalyticAt.comp (g := f) (f := fun s : ℂ ↦ Complex.exp (c * s)) hf hexp_an
      exact deriv_const_mul (c⁻¹ ^ n) (differentiableAt_iteratedDeriv_of_analyticAt n hcomp_an)
    have hmul : c * (Complex.exp (c * x) * deriv ((eulerOp^[n]) f) (Complex.exp (c * x))) =
        c⁻¹ ^ n * deriv (iteratedDeriv n (fun s ↦ f (Complex.exp (c * s)))) x := by
      rw [← hderiv_lhs, ← hderiv_rhs, hev_eq.deriv_eq]
    calc
      Complex.exp (c * x) * deriv ((eulerOp^[n]) f) (Complex.exp (c * x))
        = c⁻¹ * (c * (Complex.exp (c * x) * deriv ((eulerOp^[n]) f) (Complex.exp (c * x)))) := by
          rw [inv_mul_cancel_left₀ hc]
      _ = c⁻¹ * (c⁻¹ ^ n * deriv (iteratedDeriv n (fun s ↦ f (Complex.exp (c * s)))) x) := by
          rw [hmul]
      _ = c⁻¹ ^ (n + 1) * deriv (iteratedDeriv n (fun s ↦ f (Complex.exp (c * s)))) x := by
          rw [pow_succ', mul_assoc]

/-! ### 2. Open-unit-disk power series at negative integer orders -/

private lemma summable_nat_pow_mul_rpow (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ (k + 1 : ℝ) ^ m * r ^ k) := by
  by_cases hr : r = 0
  · subst hr
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk
    simp [hk]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    refine summable_of_ratio_test_tendsto_lt_one hr1 ?_ ?_
    · filter_upwards with k
      positivity
    · have hratio : (fun k : ℕ ↦ ‖((k + 1 : ℕ) + 1 : ℝ) ^ m * r ^ (k + 1)‖ /
          ‖(k + 1 : ℝ) ^ m * r ^ k‖) =
          fun k : ℕ ↦ ((1 + 1 / (k + 1 : ℝ)) ^ m) * r := by
        ext k
        have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
          pow_succ, ← mul_assoc]
        have hdiv : ((k + 1 : ℕ) + 1 : ℝ) ^ m / (k + 1 : ℝ) ^ m =
            (1 + 1 / (k + 1 : ℝ)) ^ m := by
          rw [← div_pow]
          congr 1
          push_cast
          field_simp
        calc
          (((k + 1 : ℕ) + 1 : ℝ) ^ m * r ^ k * r) / ((k + 1 : ℝ) ^ m * r ^ k)
            = (((k + 1 : ℕ) + 1 : ℝ) ^ m / (k + 1 : ℝ) ^ m) * r := by
              have hrk : r ^ k ≠ 0 := pow_ne_zero k hr_pos.ne'
              field_simp
          _ = (1 + 1 / (k + 1 : ℝ)) ^ m * r := by rw [hdiv]
      rw [hratio]
      have hlim : Filter.Tendsto (fun k : ℕ ↦ (1 + 1 / (k + 1 : ℝ)) ^ m * r)
          Filter.atTop (nhds ((1 + 0) ^ m * r)) := by
        refine ((tendsto_const_nhds.add ?_).pow m).mul_const r
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using hlim

/-- Power series expansion of `polylog (-n) z` on the open unit disk `‖z‖ < 1`. -/
theorem hasSum_polylog_neg_nat (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ (k + 1 : ℂ) ^ n * z ^ (k + 1))
      (TauCeti.Polylog.polylog (-(n : ℤ)) z) := by
  induction n generalizing z with
  | zero =>
    simp only [Nat.cast_zero, neg_zero]
    rw [TauCeti.Polylog.polylog_zero_weight, div_eq_mul_inv]
    simpa [pow_succ'] using (hasSum_geometric_of_norm_lt_one hz).mul_left z
  | succ n ih =>
    set r : ℝ := (‖z‖ + 1) / 2 with hr_def
    have hr0 : 0 ≤ r := by
      have : 0 ≤ ‖z‖ := norm_nonneg z
      linarith
    have hzr : ‖z‖ < r := by linarith
    have hr1 : r < 1 := by linarith
    have hu : Summable (fun k : ℕ ↦ (k + 1 : ℝ) ^ (n + 1) * r ^ k) :=
      summable_nat_pow_mul_rpow (n + 1) hr0 hr1
    have hg : ∀ (k : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
        HasDerivAt (fun w : ℂ ↦ (k + 1 : ℂ) ^ n * w ^ (k + 1))
          ((k + 1 : ℂ) ^ (n + 1) * y ^ k) y := by
      intro k y _
      have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * y ^ k) y := by
        simpa using hasDerivAt_pow (k + 1) y
      convert hpow.const_mul ((k + 1 : ℂ) ^ n) using 1
      push_cast
      ring
    have hg' : ∀ (k : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
        ‖(k + 1 : ℂ) ^ (n + 1) * y ^ k‖ ≤ (k + 1 : ℝ) ^ (n + 1) * r ^ k := by
      intro k y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      rw [norm_mul, norm_pow, norm_pow, ← Nat.cast_add_one, Complex.norm_natCast]
      push_cast
      gcongr
    have hy₀ : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_self]
      linarith [norm_nonneg z]
    have hg0 : Summable (fun k : ℕ ↦ (k + 1 : ℂ) ^ n * (0 : ℂ) ^ (k + 1)) := by
      simp [summable_zero]
    have hz_mem : z ∈ Metric.ball (0 : ℂ) r := by
      rwa [Metric.mem_ball, dist_zero_right]
    have htsum_deriv : HasDerivAt
        (fun w : ℂ ↦ ∑' k : ℕ, (k + 1 : ℂ) ^ n * w ^ (k + 1))
        (∑' k : ℕ, (k + 1 : ℂ) ^ (n + 1) * z ^ k) z :=
      hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
        (convex_ball (0 : ℂ) r).isPreconnected hg hg' hy₀ hg0 hz_mem
    have hz_ball1 : z ∈ Metric.ball (0 : ℂ) 1 := by
      rwa [Metric.mem_ball, dist_zero_right]
    have hev_eq : (fun w : ℂ ↦ ∑' k : ℕ, (k + 1 : ℂ) ^ n * w ^ (k + 1)) =ᶠ[nhds z]
        TauCeti.Polylog.polylog (-(n : ℤ)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball1] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact (ih hw).tsum_eq
    have hderiv_eq : deriv (TauCeti.Polylog.polylog (-(n : ℤ))) z =
        ∑' k : ℕ, (k + 1 : ℂ) ^ (n + 1) * z ^ k := by
      rw [← hev_eq.deriv_eq, htsum_deriv.deriv]
    have hsum_term : HasSum (fun k : ℕ ↦ (k + 1 : ℂ) ^ (n + 1) * z ^ k)
        (deriv (TauCeti.Polylog.polylog (-(n : ℤ))) z) := by
      rw [hderiv_eq]
      exact (Summable.of_norm_bounded hu fun k ↦ hg' k z hz_mem).hasSum
    rw [TauCeti.Polylog.polylog_neg_nat_succ]
    refine (hsum_term.mul_left z).congr_fun fun k ↦ ?_
    rw [pow_succ]
    ring

/-! ### 3. Stirling number of the second kind closed form -/

private lemma eulerOp_div_one_sub_pow (k : ℕ) {z : ℂ} (hz : z ≠ 1) :
    eulerOp (fun w : ℂ ↦ (w / (1 - w)) ^ (k + 1)) z =
      (k + 1 : ℂ) * ((z / (1 - z)) ^ (k + 1) + (z / (1 - z)) ^ (k + 2)) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hquot : HasDerivAt (fun w : ℂ ↦ w / (1 - w)) (1 / (1 - z) ^ 2) z := by
    have hnum : HasDerivAt (fun w : ℂ ↦ w) 1 z := hasDerivAt_id z
    have hden : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := (hasDerivAt_id z).const_sub 1
    convert hnum.div hden h1z using 1
    ring
  have hpow : HasDerivAt (fun w : ℂ ↦ (w / (1 - w)) ^ (k + 1))
      (((k + 1 : ℕ) : ℂ) * (z / (1 - z)) ^ k * (1 / (1 - z) ^ 2)) z :=
    hquot.pow (k + 1)
  rw [eulerOp_apply, hpow.deriv]
  push_cast
  have hrel : 1 + z / (1 - z) = 1 / (1 - z) := by
    field_simp
    ring
  calc
    z * ((k + 1 : ℂ) * (z / (1 - z)) ^ k * (1 / (1 - z) ^ 2))
      = (k + 1 : ℂ) * ((z / (1 - z)) ^ (k + 1) * (1 / (1 - z))) := by
        simp only [div_pow]
        field_simp
        ring
    _ = (k + 1 : ℂ) * ((z / (1 - z)) ^ (k + 1) * (1 + z / (1 - z))) := by rw [hrel]
    _ = (k + 1 : ℂ) * ((z / (1 - z)) ^ (k + 1) + (z / (1 - z)) ^ (k + 2)) := by
        rw [pow_succ]
        ring

/-- Closed-form polynomial in `z / (1 - z)` with Stirling numbers of the second kind. -/
theorem polylog_neg_nat_eq_sum_stirlingSecond (n : ℕ) {z : ℂ} (hz : z ≠ 1) :
    TauCeti.Polylog.polylog (-(n : ℤ)) z =
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) * (z / (1 - z)) ^ (k + 1) := by
  induction n generalizing z with
  | zero =>
    simp [TauCeti.Polylog.polylog_zero_weight, Nat.stirlingSecond_self]
  | succ n ih =>
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
    have hev : TauCeti.Polylog.polylog (-(n : ℤ)) =ᶠ[nhds z]
        fun w : ℂ ↦ ∑ k ∈ Finset.range (n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
            (w / (1 - w)) ^ (k + 1) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact ih hw
    have hsum_deriv : HasDerivAt
        (fun w : ℂ ↦ ∑ k ∈ Finset.range (n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
            (w / (1 - w)) ^ (k + 1))
        (∑ k ∈ Finset.range (n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
            deriv (fun w : ℂ ↦ (w / (1 - w)) ^ (k + 1)) z) z := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hpow_diff : DifferentiableAt ℂ (fun w : ℂ ↦ (w / (1 - w)) ^ (k + 1)) z :=
        (differentiableAt_id.div (differentiableAt_id.const_sub 1) h1z).pow (k + 1)
      exact hpow_diff.hasDerivAt.const_mul
        ((k.factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ))
    rw [TauCeti.Polylog.polylog_neg_nat_succ, ← eulerOp_apply, eulerOp_apply, hev.deriv_eq,
      hsum_deriv.deriv, Finset.mul_sum]
    have hstep : ∑ k ∈ Finset.range (n + 1),
        z * ((k.factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
          deriv (fun w : ℂ ↦ (w / (1 - w)) ^ (k + 1)) z) =
        ∑ k ∈ Finset.range (n + 1),
          ((k + 1).factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
            ((z / (1 - z)) ^ (k + 1) + (z / (1 - z)) ^ (k + 2)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmul : z * ((k.factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
          deriv (fun w : ℂ ↦ (w / (1 - w)) ^ (k + 1)) z) =
          (k.factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
            eulerOp (fun w : ℂ ↦ (w / (1 - w)) ^ (k + 1)) z := by
        rw [eulerOp_apply]
        ring
      rw [hmul, eulerOp_div_one_sub_pow k hz, Nat.factorial_succ]
      push_cast
      ring
    rw [hstep]
    set u : ℂ := z / (1 - z)
    have hsplit : ∑ k ∈ Finset.range (n + 1),
        ((k + 1).factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
          (u ^ (k + 1) + u ^ (k + 2)) =
        (∑ k ∈ Finset.range (n + 1),
          ((k + 1).factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) * u ^ (k + 1)) +
        (∑ k ∈ Finset.range (n + 1),
          ((k + 1).factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) * u ^ (k + 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit]
    have hsum1 : ∑ k ∈ Finset.range (n + 2),
        ((k + 1).factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) * u ^ (k + 1) =
        ∑ k ∈ Finset.range (n + 1),
          ((k + 1).factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) * u ^ (k + 1) := by
      rw [Finset.sum_range_succ, Nat.stirlingSecond_eq_zero_of_lt (by omega)]
      simp
    have hsum2 : ∑ k ∈ Finset.range (n + 2),
        (k.factorial : ℂ) * (Nat.stirlingSecond (n + 1) k : ℂ) * u ^ (k + 1) =
        ∑ k ∈ Finset.range (n + 1),
          ((k + 1).factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) * u ^ (k + 2) := by
      rw [Finset.sum_range_succ', Nat.stirlingSecond_succ_zero]
      simp
    rw [← hsum1, ← hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrec : (Nat.stirlingSecond (n + 2) (k + 1) : ℂ) =
        ((k + 1 : ℕ) : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) +
          (Nat.stirlingSecond (n + 1) k : ℂ) := by
      have hnat := Nat.stirlingSecond_succ_succ (n + 1) k
      exact_mod_cast hnat
    have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ k
    rw [hrec, hfac]
    ring

/-! ### 4. Cotangent substitution and `n`-th derivative of `cot (x / 2)` -/

private lemma one_sub_exp_mul_I_ne_zero {x : ℂ} (hx : Complex.sin (x / 2) ≠ 0) :
    1 - Complex.exp (Complex.I * x) ≠ 0 := by
  intro h
  have hexp1 : Complex.exp (Complex.I * x) = 1 := (sub_eq_zero.mp h).symm
  have hsq : Complex.exp (x / 2 * Complex.I) ^ 2 = 1 := by
    rw [← Complex.exp_nat_mul]
    convert hexp1 using 2
    ring
  have hinv : Complex.exp (-(x / 2) * Complex.I) = Complex.exp (x / 2 * Complex.I) := by
    have hneg : -(x / 2) * Complex.I = -(x / 2 * Complex.I) := by ring
    rw [hneg, Complex.exp_neg]
    exact inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq)
  apply hx
  rw [Complex.sin, hinv, sub_self]
  simp

/-- Rational-exponential substitution
`exp (I * x) / (1 - exp (I * x)) = (I * cot (x / 2) - 1) / 2`. -/
theorem exp_mul_I_div_one_sub_eq_cot (x : ℂ) (hx : Complex.sin (x / 2) ≠ 0) :
    Complex.exp (Complex.I * x) / (1 - Complex.exp (Complex.I * x)) =
      (1 / 2 : ℂ) * (Complex.I * Complex.cot (x / 2) - 1) := by
  have h1w : 1 - Complex.exp (Complex.I * x) ≠ 0 := one_sub_exp_mul_I_ne_zero hx
  have hcot : Complex.cot (x / 2) =
      (Complex.exp (Complex.I * x) + 1) / (Complex.I * (1 - Complex.exp (Complex.I * x))) := by
    have h := Complex.cot_eq_exp_ratio (x / 2)
    have harg : 2 * Complex.I * (x / 2) = Complex.I * x := by ring
    rwa [harg] at h
  rw [hcot]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hnum : Complex.I * ((Complex.exp (Complex.I * x) + 1) /
      (Complex.I * (1 - Complex.exp (Complex.I * x)))) - 1 =
      (2 * Complex.exp (Complex.I * x)) / (1 - Complex.exp (Complex.I * x)) := by
    field_simp
    ring
  rw [hnum]
  ring

/-- Relation between `polylog (-n) (exp (I * x))` and the `n`-th derivative of `cot (x / 2)`. -/
theorem polylog_neg_nat_exp_mul_I_eq_iteratedDeriv_cot {n : ℕ} (hn : 1 ≤ n) {x : ℂ}
    (hx : Complex.sin (x / 2) ≠ 0) :
    TauCeti.Polylog.polylog (-(n : ℤ)) (Complex.exp (Complex.I * x)) =
      Complex.I ^ (1 - (n : ℤ)) / 2 * iteratedDeriv n (fun t ↦ Complex.cot (t / 2)) x := by
  have h1w : 1 - Complex.exp (Complex.I * x) ≠ 0 := one_sub_exp_mul_I_ne_zero hx
  have han_rat : AnalyticAt ℂ (fun w : ℂ ↦ w / (1 - w)) (Complex.exp (Complex.I * x)) :=
    analyticAt_id.div (analyticAt_const.sub analyticAt_id) h1w
  rw [polylog_neg_nat_eq_iterate_eulerOp,
    iterate_eulerOp_comp_exp n Complex.I_ne_zero han_rat]
  have hopen : IsOpen {t : ℂ | Complex.sin (t / 2) ≠ 0} :=
    isOpen_ne.preimage (Complex.continuous_sin.comp (continuous_id.div_const 2))
  have hev :
      (fun t : ℂ ↦ Complex.exp (Complex.I * t) / (1 - Complex.exp (Complex.I * t))) =ᶠ[nhds x]
        (fun t : ℂ ↦ (1 / 2 : ℂ) * (Complex.I * Complex.cot (t / 2) - 1)) := by
    filter_upwards [hopen.mem_nhds hx] with t ht
    exact exp_mul_I_div_one_sub_eq_cot t ht
  rw [hev.iteratedDeriv_eq n]
  have hrewrite : (fun t : ℂ ↦ (1 / 2 : ℂ) * (Complex.I * Complex.cot (t / 2) - 1)) =
      fun t : ℂ ↦ (-(1 / 2 : ℂ)) + ((1 / 2 : ℂ) * Complex.I) * Complex.cot (t / 2) := by
    ext t
    ring
  rw [hrewrite, iteratedDeriv_const_add (Nat.pos_of_ne_zero (by omega))]
  have hmul_it : iteratedDeriv n
      (fun t : ℂ ↦ ((1 / 2 : ℂ) * Complex.I) * Complex.cot (t / 2)) x =
      ((1 / 2 : ℂ) * Complex.I) * iteratedDeriv n (fun t ↦ Complex.cot (t / 2)) x := by
    exact iteratedDeriv_const_mul_field ((1 / 2 : ℂ) * Complex.I) (fun t ↦ Complex.cot (t / 2))
  rw [hmul_it]
  have hIpow : Complex.I ^ (1 - (n : ℤ)) = Complex.I * Complex.I⁻¹ ^ n := by
    rw [zpow_sub₀ Complex.I_ne_zero, zpow_one, zpow_natCast, div_eq_mul_inv, inv_pow]
  rw [hIpow]
  ring

/-- Stirling polynomial representation of `polylog (-n) (exp (I * x))` in
`I * cot (x / 2) - 1`. -/
theorem polylog_neg_nat_exp_mul_I_eq_sum_cot (n : ℕ) {x : ℂ} (hx : Complex.sin (x / 2) ≠ 0) :
    TauCeti.Polylog.polylog (-(n : ℤ)) (Complex.exp (Complex.I * x)) =
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℂ) / (2 : ℂ) ^ (k + 1) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
          (Complex.I * Complex.cot (x / 2) - 1) ^ (k + 1) := by
  have hne1 : Complex.exp (Complex.I * x) ≠ 1 :=
    (sub_ne_zero.mp (one_sub_exp_mul_I_ne_zero hx)).symm
  rw [polylog_neg_nat_eq_sum_stirlingSecond n hne1, exp_mul_I_div_one_sub_eq_cot x hx]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, one_div, inv_pow]
  ring

/-! ### 5. Mirror `artanh` derivative identity -/

private noncomputable def realEulerOp (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * deriv g t

private lemma realEulerOp_artanh_eq_on_Ioo :
    Set.EqOn (realEulerOp Real.artanh) (fun t : ℝ ↦ t / (1 - t ^ 2)) (Set.Ioo (-1) 1) := by
  intro t ht
  simp only [realEulerOp, Real.deriv_artanh ht, div_eq_mul_inv]

private lemma contDiffOn_iterate_realEulerOp_rat (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      ((realEulerOp^[k]) (fun t : ℝ ↦ t / (1 - t ^ 2))) (Set.Ioo (-1) 1) := by
  induction k with
  | zero =>
    refine contDiffOn_id.div (contDiffOn_const.sub (contDiffOn_id.pow 2)) ?_
    intro t ht
    have ht1 : -1 < t := ht.1
    have ht2 : t < 1 := ht.2
    nlinarith
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_id.mul (ih.deriv_of_isOpen isOpen_Ioo (by simp))

private lemma eqOn_iterate_realEulerOp_artanh (k : ℕ) :
    Set.EqOn ((realEulerOp^[k + 1]) Real.artanh)
      ((realEulerOp^[k]) (fun t : ℝ ↦ t / (1 - t ^ 2))) (Set.Ioo (-1) 1) := by
  induction k with
  | zero => exact realEulerOp_artanh_eq_on_Ioo
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply' realEulerOp (k + 1) Real.artanh,
      Function.iterate_succ_apply' realEulerOp k (fun t : ℝ ↦ t / (1 - t ^ 2))]
    simp only [realEulerOp]
    have hev : ((realEulerOp^[k + 1]) Real.artanh) =ᶠ[nhds x]
        ((realEulerOp^[k]) (fun t : ℝ ↦ t / (1 - t ^ 2))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact ih ht
    rw [hev.deriv_eq]

private lemma differentiableAt_iterate_realEulerOp_artanh (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ ((realEulerOp^[k + 1]) Real.artanh) x := by
  have hdiff_rat : DifferentiableAt ℝ ((realEulerOp^[k]) (fun t : ℝ ↦ t / (1 - t ^ 2))) x :=
    ((contDiffOn_iterate_realEulerOp_rat k).contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
      (by simp)
  have hev : ((realEulerOp^[k + 1]) Real.artanh) =ᶠ[nhds x]
      ((realEulerOp^[k]) (fun t : ℝ ↦ t / (1 - t ^ 2))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact eqOn_iterate_realEulerOp_artanh k ht
  exact hdiff_rat.congr_of_eventuallyEq hev

/-- Mirror difference identity `Li_{-n}(x) - Li_{-n}(-x) = 2 ((t d/dt)^{n+1} artanh)(x)`
for `|x| < 1`. -/
theorem polylog_neg_nat_sub_neg_eq_artanh (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    TauCeti.Polylog.polylog (-(n : ℤ)) (x : ℂ) -
      TauCeti.Polylog.polylog (-(n : ℤ)) (-(x : ℂ)) =
      2 * (((fun (g : ℝ → ℝ) (t : ℝ) ↦ t * deriv g t)^[n + 1]) Real.artanh x : ℂ) := by
  change TauCeti.Polylog.polylog (-(n : ℤ)) (x : ℂ) -
      TauCeti.Polylog.polylog (-(n : ℤ)) (-(x : ℂ)) =
      2 * ((realEulerOp^[n + 1]) Real.artanh x : ℂ)
  have hx_ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hx
  induction n generalizing x with
  | zero =>
    rw [Function.iterate_one, realEulerOp_artanh_eq_on_Ioo hx_ioo]
    simp only [Nat.cast_zero, neg_zero, TauCeti.Polylog.polylog_zero_weight, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    have hx1 : (x : ℂ) ≠ 1 := by
      intro h
      have : x = 1 := Complex.ofReal_injective h
      linarith [hx_ioo.2]
    have hxm1 : (x : ℂ) ≠ -1 := by
      intro h
      have : x = -1 := Complex.ofReal_injective (by simpa using h)
      linarith [hx_ioo.1]
    have h1 : 1 - (x : ℂ) ≠ 0 := sub_ne_zero.mpr hx1.symm
    have h2 : 1 - -(x : ℂ) ≠ 0 := by
      intro h
      apply hxm1
      exact eq_neg_of_add_eq_zero_left (by linear_combination h)
    have h3 : 1 - (x : ℂ) ^ 2 ≠ 0 := by
      intro h
      have : ((x : ℂ) - 1) * ((x : ℂ) + 1) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp this with h0 | h0
      · exact hx1 (sub_eq_zero.mp h0)
      · exact hxm1 (eq_neg_of_add_eq_zero_left h0)
    field_simp
    ring
  | succ n ih =>
    have hx1 : (x : ℂ) ≠ 1 := by
      intro h
      have : x = 1 := Complex.ofReal_injective h
      linarith [hx_ioo.2]
    have hnx1 : -(x : ℂ) ≠ 1 := by
      intro h
      have : -x = 1 := Complex.ofReal_injective (by simpa using h)
      linarith [hx_ioo.1]
    have hdiff_pos : HasDerivAt (fun t : ℝ ↦ TauCeti.Polylog.polylog (-(n : ℤ)) (t : ℂ))
        (deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (x : ℂ)) x :=
      (TauCeti.Polylog.analyticAt_polylog_neg_nat n hx1).differentiableAt.hasDerivAt.comp_ofReal
    have hdiff_neg : HasDerivAt (fun t : ℝ ↦ TauCeti.Polylog.polylog (-(n : ℤ)) (-(t : ℂ)))
        (-deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (-(x : ℂ))) x := by
      have hneg_real : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
      have hneg_ofReal : HasDerivAt (fun t : ℝ ↦ ((-t : ℝ) : ℂ)) ((-1 : ℝ) : ℂ) x :=
        hneg_real.ofReal_comp
      have hpl : HasDerivAt (TauCeti.Polylog.polylog (-(n : ℤ)))
          (deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (-(x : ℂ))) ((-x : ℝ) : ℂ) := by
        simpa [Complex.ofReal_neg] using
          (TauCeti.Polylog.analyticAt_polylog_neg_nat n hnx1).differentiableAt.hasDerivAt
      simpa [Function.comp_def, Complex.ofReal_neg] using hpl.comp x hneg_ofReal
    have hdiff_lhs : HasDerivAt
        (fun t : ℝ ↦ TauCeti.Polylog.polylog (-(n : ℤ)) (t : ℂ) -
          TauCeti.Polylog.polylog (-(n : ℤ)) (-(t : ℂ)))
        (deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (x : ℂ) +
          deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (-(x : ℂ))) x := by
      convert hdiff_pos.sub hdiff_neg using 1
      ring
    have hdiff_rhs_it : DifferentiableAt ℝ ((realEulerOp^[n + 1]) Real.artanh) x :=
      differentiableAt_iterate_realEulerOp_artanh n hx_ioo
    have hdiff_rhs : HasDerivAt
        (fun t : ℝ ↦ (2 : ℂ) * ((realEulerOp^[n + 1]) Real.artanh t : ℂ))
        ((2 : ℂ) * ((deriv ((realEulerOp^[n + 1]) Real.artanh) x : ℝ) : ℂ)) x := by
      have hcomp : HasDerivAt (fun t : ℝ ↦ ((realEulerOp^[n + 1]) Real.artanh t : ℂ))
          ((deriv ((realEulerOp^[n + 1]) Real.artanh) x : ℝ) : ℂ) x :=
        hdiff_rhs_it.hasDerivAt.ofReal_comp
      simpa using hcomp.const_mul (2 : ℂ)
    have hev : (fun t : ℝ ↦ TauCeti.Polylog.polylog (-(n : ℤ)) (t : ℂ) -
          TauCeti.Polylog.polylog (-(n : ℤ)) (-(t : ℂ))) =ᶠ[nhds x]
        (fun t : ℝ ↦ (2 : ℂ) * ((realEulerOp^[n + 1]) Real.artanh t : ℂ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx_ioo] with t ht
      exact ih (abs_lt.mpr ht) ht
    have hderiv_eq : deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (x : ℂ) +
        deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (-(x : ℂ)) =
        (2 : ℂ) * ((deriv ((realEulerOp^[n + 1]) Real.artanh) x : ℝ) : ℂ) := by
      have hl : deriv (fun t : ℝ ↦ TauCeti.Polylog.polylog (-(n : ℤ)) (t : ℂ) -
          TauCeti.Polylog.polylog (-(n : ℤ)) (-(t : ℂ))) x =
          deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (x : ℂ) +
            deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (-(x : ℂ)) := hdiff_lhs.deriv
      have hr : deriv (fun t : ℝ ↦ (2 : ℂ) * ((realEulerOp^[n + 1]) Real.artanh t : ℂ)) x =
          (2 : ℂ) * ((deriv ((realEulerOp^[n + 1]) Real.artanh) x : ℝ) : ℂ) := hdiff_rhs.deriv
      rw [← hl, ← hr, hev.deriv_eq]
    rw [TauCeti.Polylog.polylog_neg_nat_succ, TauCeti.Polylog.polylog_neg_nat_succ,
      Function.iterate_succ_apply']
    change (x : ℂ) * deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (x : ℂ) -
        -(x : ℂ) * deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (-(x : ℂ)) =
        2 * (realEulerOp ((realEulerOp^[n + 1]) Real.artanh) x : ℂ)
    simp only [realEulerOp, Complex.ofReal_mul]
    calc
      (x : ℂ) * deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (x : ℂ) -
          -(x : ℂ) * deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (-(x : ℂ))
        = (x : ℂ) * (deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (x : ℂ) +
            deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (-(x : ℂ))) := by ring
      _ = (x : ℂ) * ((2 : ℂ) * ((deriv ((realEulerOp^[n + 1]) Real.artanh) x : ℝ) : ℂ)) := by
          rw [hderiv_eq]
      _ = 2 * ((x : ℂ) * ((deriv ((realEulerOp^[n + 1]) Real.artanh) x : ℝ) : ℂ)) := by ring

end

end Papers.arxiv_2405_19371
