module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver O'Brien, Christoph Sünderhauf,
   "Quantum state preparation via piecewise QSVT", arXiv:2409.07332,
   https://arxiv.org/abs/2409.07332, DOI: https://doi.org/10.22331/q-2025-07-03-1786. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2409_07332.BSplineWindow

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B-Spline Boosted Quantum Phase Estimation (Section 3.2 Theorem 1 & Appendix A)

Formalization of Appendix A (`section:appendix_a`, Eqs. 22–28, Lemmas 1.1–1.2, lines 768–838)
and Theorem 1 (`theroem:b_spline`, lines 669–672 & 830–838) of O'Brien and Sünderhauf,
"Quantum state preparation via piecewise QSVT" (`arXiv:2409.07332`).

## Main definitions

* `Papers.arxiv_2409_07332.bsplineQPEGrid`:
  the `l`-ancilla signed frequency grid `{-2^{l-1} + 1, ..., 2^{l-1}}` (Eqs. 22–24).
* `Papers.arxiv_2409_07332.bsplineQPENorm`, `bsplineQPEState`, `bsplineTailProb`:
  normalization `𝒩` (Eq. 24), post-QFT state (Eq. 23), and tail probability `δ` (Eq. 26).

## Main results

* `Papers.arxiv_2409_07332.bspline_gaussian_integral`,
  `Papers.arxiv_2409_07332.bsplineQPENorm_sq_ge_one_sixth`,
  `Papers.arxiv_2409_07332.bsplineQPENorm_asymptotic`:
  **Lemma 1.1** (`lemma:bspline_norm`, lines 784–803): Gaussian integral, uniform lower bound
  `𝒩² ≥ 1/6`, and rigorous asymptotic `𝒩 / (3m / π)^{1/4} → 1`.
* `Papers.arxiv_2409_07332.bsplineTailProb_le`,
  `Papers.arxiv_2409_07332.bsplineTailProb_isBigO`:
  **Lemma 1.2** (`lemma:bspline_prob`, lines 805–828): explicit bound
  `δ ≤ 24 π^{-2m} ≤ 24 exp(-m)` and `δ = O(exp(-m))`.
* `Papers.arxiv_2409_07332.bspline_qpe_ancilla_bound`:
  **Theorem 1** (`theroem:b_spline`, lines 669–672 & 830–838): power-of-2 `m = O(log(1/δ))` and
  `l = O(log(1/ε) + log log(1/δ))` ancilla qubits achieve tail probability `≤ δ` outside `±ε/2`.
-/

public section

namespace Papers.arxiv_2409_07332

open MeasureTheory
open scoped Real

/-! ### QPE Frequency Grid, Normalization & Post-QFT State (Eqs. 22–24) -/

/-- The `l`-ancilla-qubit signed QPE frequency grid `{-2^{l-1} + 1, ..., 2^{l-1}}`
(Appendix A, Eqs. 22–24, lines 774–787). -/
public def bsplineQPEGrid (l : ℕ) : Finset ℤ :=
  Finset.Ioc (-((2 ^ (l - 1) : ℕ) : ℤ)) ((2 ^ (l - 1) : ℕ) : ℤ)

/-- For `l ≥ 1`, `bsplineQPEGrid l` has exact cardinality `2 ^ l`. -/
public theorem card_bsplineQPEGrid {l : ℕ} (hl : 1 ≤ l) :
    (bsplineQPEGrid l).card = 2 ^ l := by
  unfold bsplineQPEGrid
  rw [Int.card_Ioc]
  have h1 : ((2 ^ (l - 1) : ℕ) : ℤ) - -((2 ^ (l - 1) : ℕ) : ℤ) =
      ((2 * 2 ^ (l - 1) : ℕ) : ℤ) := by push_cast; ring
  rw [h1, Int.toNat_natCast]
  cases l with
  | zero => omega
  | succ k => simp [pow_succ']

/-- Normalization factor `𝒩` of the post-QFT B-spline QPE state (Appendix A Lemma 1.1, Eq. 24,
line 787):
`𝒩 = √(∑_{k = -2^{l-1} + 1}^{2^{l-1}} |sinc((k - E) π / m)|^{2m})`. -/
public noncomputable def bsplineQPENorm (l m : ℕ) (E : ℝ) : ℝ :=
  Real.sqrt (∑ k ∈ bsplineQPEGrid l, (Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))) ^ (2 * m))

/-- Post-QFT B-spline QPE ancilla state amplitudes (Appendix A, Eq. 23, line 779). -/
public noncomputable def bsplineQPEState (l m : ℕ) (E : ℝ) (k : ℤ) : ℂ :=
  ((1 / bsplineQPENorm l m E * (Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))) ^ m : ℝ) : ℂ)

/-- Whenever `0 < bsplineQPENorm l m E`, `bsplineQPEState l m E` is a unit vector on
`bsplineQPEGrid l`. -/
public theorem bsplineQPEState_norm_sq_eq_one {l m : ℕ} {E : ℝ} (hN : 0 < bsplineQPENorm l m E) :
    ∑ k ∈ bsplineQPEGrid l, ‖bsplineQPEState l m E k‖ ^ 2 = 1 := by
  have hterm : ∀ k : ℤ, ‖bsplineQPEState l m E k‖ ^ 2 =
      (Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))) ^ (2 * m) / (bsplineQPENorm l m E) ^ 2 := by
    intro k
    simp only [bsplineQPEState, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, one_div,
      inv_pow, ← pow_mul, mul_comm m 2]
    ring
  simp_rw [hterm, ← Finset.sum_div]
  have hsq : (bsplineQPENorm l m E) ^ 2 =
      ∑ k ∈ bsplineQPEGrid l, (Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))) ^ (2 * m) := by
    unfold bsplineQPENorm
    exact Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m)
  rw [← hsq, div_self (pow_ne_zero 2 hN.ne')]

/-- Exact Gaussian integral used in Lemma 1.1 (Appendix A, line 801):
`∫ x : ℝ, (exp(-x^2 π^2 / (6 m)))^2 = √(3 m / π)` for all `1 ≤ m`. -/
public theorem bspline_gaussian_integral {m : ℕ} (hm : 1 ≤ m) :
    ∫ x : ℝ, (Real.exp (-(x ^ 2 * Real.pi ^ 2 / (6 * (m : ℝ))))) ^ 2 =
      Real.sqrt (3 * (m : ℝ) / Real.pi) := by
  have hrew : (fun x : ℝ ↦ (Real.exp (-(x ^ 2 * Real.pi ^ 2 / (6 * (m : ℝ))))) ^ 2) =
      fun x : ℝ ↦ Real.exp (-(Real.pi ^ 2 / (3 * (m : ℝ))) * x ^ 2) := by
    funext x
    rw [sq, ← Real.exp_add]
    congr 1
    have hmpos : (m : ℝ) ≠ 0 := by positivity
    field_simp [hmpos]; ring
  rw [hrew, integral_gaussian]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hmpos : (m : ℝ) ≠ 0 := by positivity
  field_simp [hpi, hmpos]

/-! ### Sharp `Real.sinc` Inequalities & Uniform Normalization Bound -/

/-- Helper 1: `u * cos u - sin u ≤ 0` on `[0, π]`. -/
private theorem mul_cos_sub_sin_nonpos {u : ℝ} (hu0 : 0 ≤ u) (huπ : u ≤ Real.pi) :
    u * Real.cos u - Real.sin u ≤ 0 := by
  let f : ℝ → ℝ := fun t ↦ t * Real.cos t - Real.sin t
  have hd : ∀ t : ℝ, HasDerivAt f (-t * Real.sin t) t := fun t ↦
    (((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cos t)).fun_sub
      (Real.hasDerivAt_sin t)).congr_deriv (by simp only [id_eq]; ring)
  have hanti : AntitoneOn f (Set.Icc 0 Real.pi) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le
    nlinarith [ht.1]
  have hf0 : f 0 = 0 := by simp [f]
  rw [← hf0]
  exact hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu0, huπ⟩ hu0

/-- Helper 2: `u * cos u - sin u + (u^2 / 3) * sin u ≤ 0` on `[0, π]`. -/
private theorem sinc_log_deriv_num_nonpos {u : ℝ} (hu0 : 0 ≤ u) (huπ : u ≤ Real.pi) :
    u * Real.cos u - Real.sin u + (u ^ 2 / 3) * Real.sin u ≤ 0 := by
  let f : ℝ → ℝ := fun t ↦ t * Real.cos t - Real.sin t + (t ^ 2 / 3) * Real.sin t
  have hd : ∀ t : ℝ, HasDerivAt f ((t / 3) * (t * Real.cos t - Real.sin t)) t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cos t)).fun_sub (Real.hasDerivAt_sin t)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 3) (2 * t / 3) t := by
      simpa using (hasDerivAt_pow 2 t).div_const 3
    exact (h1.fun_add (h2.fun_mul (Real.hasDerivAt_sin t))).congr_deriv (by simp only [id_eq]; ring)
  have hanti : AntitoneOn f (Set.Icc 0 Real.pi) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1])
      (mul_cos_sub_sin_nonpos ht.1.le ht.2.le)
  have hf0 : f 0 = 0 := by simp [f]
  rw [← hf0]
  exact hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu0, huπ⟩ hu0

/-- `Real.sinc` is antitone on `[0, π]`. -/
public theorem sinc_antitoneOn_Icc_zero_pi : AntitoneOn Real.sinc (Set.Icc 0 Real.pi) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi)
    Real.continuous_sinc.continuousOn
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Icc] at ht
    have heq : Real.sinc =ᶠ[nhds t] fun s ↦ Real.sin s / s := by
      filter_upwards [lt_mem_nhds ht.1] with s hs
      exact Real.sinc_of_ne_zero hs.ne'
    have hd := ((Real.hasDerivAt_sin t).fun_div (hasDerivAt_id t) ht.1.ne').congr_of_eventuallyEq
      heq
    exact hd.differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at ht
    have heq : Real.sinc =ᶠ[nhds t] fun s ↦ Real.sin s / s := by
      filter_upwards [lt_mem_nhds ht.1] with s hs
      exact Real.sinc_of_ne_zero hs.ne'
    have hd := ((Real.hasDerivAt_sin t).fun_div (hasDerivAt_id t) ht.1.ne').congr_of_eventuallyEq
      heq
    rw [hd.deriv]
    have hnum : Real.cos t * t - Real.sin t * 1 ≤ 0 := by
      have h := mul_cos_sub_sin_nonpos ht.1.le ht.2.le; linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg t)

/-- Sharp Gaussian upper bound `Real.sinc u ≤ exp(-u^2 / 6)` for all `|u| ≤ π`. -/
public theorem sinc_le_exp_neg_sq_div_six {u : ℝ} (hu : |u| ≤ Real.pi) :
    Real.sinc u ≤ Real.exp (-(u ^ 2 / 6)) := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi → Real.sinc t ≤ Real.exp (-(t ^ 2 / 6)) := by
    intro t ht0 htπ
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · rcases eq_or_lt_of_le htπ with rfl | ht_lt
      · rw [Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi, zero_div]
        exact (Real.exp_pos _).le
      · let g : ℝ → ℝ := fun s ↦ Real.log (Real.sinc s) + s ^ 2 / 6
        have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
          refine ContinuousOn.add ?_ ((continuous_pow 2).div_const 6).continuousOn
          refine ContinuousOn.log Real.continuous_sinc.continuousOn fun s hs ↦ ?_
          have habs : |s| < Real.pi := by rw [abs_of_nonneg hs.1]; linarith [hs.2]
          exact (Real.sinc_pos habs).ne'
        have hg_deriv : ∀ s ∈ Set.Ioo 0 t,
            HasDerivAt g ((s * Real.cos s - Real.sin s + (s ^ 2 / 3) * Real.sin s) /
              (s * Real.sin s)) s := by
          intro s hs
          have hs_pos : 0 < s := hs.1
          have hsin_pos : 0 < Real.sin s :=
            Real.sin_pos_of_pos_of_lt_pi hs_pos (lt_trans hs.2 ht_lt)
          have heq : Real.sinc =ᶠ[nhds s] fun r ↦ Real.sin r / r := by
            filter_upwards [lt_mem_nhds hs_pos] with r hr
            exact Real.sinc_of_ne_zero hr.ne'
          have hdsinc :=
            ((Real.hasDerivAt_sin s).fun_div (hasDerivAt_id s) hs_pos.ne').congr_of_eventuallyEq heq
          have hdlog := hdsinc.log (by
            rw [Real.sinc_of_ne_zero hs_pos.ne']; exact (div_pos hsin_pos hs_pos).ne')
          have hdquad : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 6) (2 * s / 6) s := by
            simpa using (hasDerivAt_pow 2 s).div_const 6
          have hadd := hdlog.fun_add hdquad
          convert hadd using 1
          simp only [id_eq]
          rw [Real.sinc_of_ne_zero hs_pos.ne']
          field_simp [hs_pos.ne', hsin_pos.ne']; ring
        have hanti : AntitoneOn g (Set.Icc 0 t) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont
            (fun s hs ↦ by
              rw [interior_Icc] at hs
              exact (hg_deriv s hs).differentiableAt.differentiableWithinAt)
            (fun s hs ↦ ?_)
          rw [interior_Icc] at hs
          rw [(hg_deriv s hs).deriv]
          have hsin_pos : 0 < Real.sin s :=
            Real.sin_pos_of_pos_of_lt_pi hs.1 (lt_trans hs.2 ht_lt)
          exact div_nonpos_of_nonpos_of_nonneg
            (sinc_log_deriv_num_nonpos hs.1.le (lt_trans hs.2 ht_lt).le)
            (mul_pos hs.1 hsin_pos).le
        have hle0 : g t ≤ 0 := by
          have hg0 : g 0 = 0 := by simp [g]
          rw [← hg0]
          exact hanti ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
        have hsinc_pos : 0 < Real.sinc t := Real.sinc_pos (by rwa [abs_of_pos ht_pos])
        have hlog_le : Real.log (Real.sinc t) ≤ -(t ^ 2 / 6) := by
          simp only [g] at hle0; linarith
        rwa [← Real.log_exp (-(t ^ 2 / 6)),
          Real.log_le_log_iff hsinc_pos (Real.exp_pos _)] at hlog_le
  have h := hnonneg |u| (abs_nonneg u) hu
  have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
  have hsinc_abs : Real.sinc |u| = Real.sinc u := by
    rcases le_total 0 u with h1 | h1
    · rw [abs_of_nonneg h1]
    · rw [abs_of_nonpos h1, Real.sinc_neg]
  rwa [hsq, hsinc_abs] at h

/-- Elementary quadratic lower bound `1 - u^2 / 6 ≤ Real.sinc u` for all `u : ℝ`. -/
public theorem one_sub_sq_div_six_le_sinc (u : ℝ) : 1 - u ^ 2 / 6 ≤ Real.sinc u := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 6 ≤ Real.sinc t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · have h1 : ∀ s : ℝ, 0 ≤ s → 1 - s ^ 2 / 2 ≤ Real.cos s := by
        intro s hs
        let f : ℝ → ℝ := fun r ↦ Real.cos r - (1 - r ^ 2 / 2)
        have hd : ∀ r : ℝ, HasDerivAt f (r - Real.sin r) r := fun r ↦ by
          have hq : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2 / 2) (-r) r := by
            have h := ((hasDerivAt_pow 2 r).div_const 2).const_sub 1
            convert h using 1; ring
          have h := (Real.hasDerivAt_cos r).fun_sub hq
          convert h using 1; ring
        have hmono : MonotoneOn f (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun r _ ↦ (hd r).continuousAt.continuousWithinAt)
            (fun r _ ↦ (hd r).differentiableAt.differentiableWithinAt) fun r hr ↦ by
              rw [interior_Ici] at hr
              rw [(hd r).deriv]
              linarith [Real.sin_le hr.le]
        have hf0 : f 0 = 0 := by simp [f]
        have := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hs hs
        simp only [f, hf0] at this; linarith
      have h2 : t - t ^ 3 / 6 ≤ Real.sin t := by
        let g : ℝ → ℝ := fun r ↦ Real.sin r - (r - r ^ 3 / 6)
        have hd : ∀ r : ℝ, HasDerivAt g (Real.cos r - (1 - r ^ 2 / 2)) r := fun r ↦ by
          have hq : HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 6) (1 - r ^ 2 / 2) r :=
            ((hasDerivAt_id r).fun_sub ((hasDerivAt_pow 3 r).div_const 6)).congr_deriv
              (by norm_num; ring)
          exact (Real.hasDerivAt_sin r).fun_sub hq
        have hmono : MonotoneOn g (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun r _ ↦ (hd r).continuousAt.continuousWithinAt)
            (fun r _ ↦ (hd r).differentiableAt.differentiableWithinAt) fun r hr ↦ by
              rw [interior_Ici] at hr
              rw [(hd r).deriv]
              linarith [h1 r hr.le]
        have hg0 : g 0 = 0 := by simp [g]
        have := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
        simp only [g, hg0] at this; linarith
      rw [Real.sinc_of_ne_zero ht_pos.ne', le_div_iff₀ ht_pos]
      linarith
  have h := hnonneg |u| (abs_nonneg u)
  have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
  have hsinc_abs : Real.sinc |u| = Real.sinc u := by
    rcases le_total 0 u with h1 | h1
    · rw [abs_of_nonneg h1]
    · rw [abs_of_nonpos h1, Real.sinc_neg]
  rwa [hsq, hsinc_abs] at h

/-- Gaussian lower bound `exp(-u^2 / 6 - u^4 / 36) ≤ Real.sinc u` for all `|u| ≤ 1`. -/
private theorem exp_neg_sq_div_six_sub_le_sinc {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp (-(u ^ 2 / 6) - u ^ 4 / 36) ≤ Real.sinc u := by
  set t : ℝ := u ^ 2 / 6
  have ht0 : 0 ≤ t := by positivity
  have ht_le : t ≤ 1 / 2 := by
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [abs_le.mp hu]
    simp only [t]; linarith
  have hexp_le : Real.exp (-t - t ^ 2) ≤ 1 - t := by
    let h : ℝ → ℝ := fun s ↦ -s - s ^ 2 - Real.log (1 - s)
    have hd : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt h (s * (2 * s - 1) / (1 - s)) s := by
      intro s hs
      have h1s : 0 < 1 - s := by linarith [hs.2]
      have hd1 : HasDerivAt (fun r : ℝ ↦ -r - r ^ 2) (-1 - 2 * s) s :=
        ((hasDerivAt_id s).fun_neg.fun_sub (hasDerivAt_pow 2 s)).congr_deriv
          (by simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one])
      have hd2 : HasDerivAt (fun r : ℝ ↦ Real.log (1 - r)) ((-1) / (1 - s)) s :=
        ((hasDerivAt_id s).const_sub 1).log h1s.ne'
      have hsub := hd1.fun_sub hd2
      convert hsub using 1
      field_simp [h1s.ne']; ring
    have hanti : AntitoneOn h (Set.Icc 0 (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
        (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hd s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_)
      rw [interior_Icc] at hs
      rw [(hd s (Set.Ioo_subset_Icc_self hs)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hs.1, hs.2]) (by linarith [hs.2])
    have hh0 : h 0 = 0 := by simp [h]
    have hle0 : h t ≤ 0 := by
      rw [← hh0]
      exact hanti ⟨le_rfl, by norm_num⟩ ⟨ht0, ht_le⟩ ht0
    have hlog_le : -t - t ^ 2 ≤ Real.log (1 - t) := by simp only [h] at hle0; linarith
    rwa [← Real.log_exp (-t - t ^ 2), Real.log_le_log_iff (Real.exp_pos _) (by linarith)] at hlog_le
  have hteq : -t - t ^ 2 = -(u ^ 2 / 6) - u ^ 4 / 36 := by simp only [t]; ring
  rw [← hteq]
  exact le_trans hexp_le (one_sub_sq_div_six_le_sinc u)

/-- Uniform non-asymptotic lower bound on `bsplineQPENorm`:
for ALL `l`, `m ≥ 1`, and `E ∈ [-2^{l-1} + 1, 2^{l-1}]`, `(bsplineQPENorm l m E)^2 ≥ 1/6`. -/
public theorem bsplineQPENorm_sq_ge_one_sixth {l m : ℕ} (hm : 1 ≤ m) {E : ℝ}
    (hE : E ∈ Set.Icc (-((2 ^ (l - 1) : ℕ) : ℝ) + 1) ((2 ^ (l - 1) : ℕ) : ℝ)) :
    (1 / 6 : ℝ) ≤ (bsplineQPENorm l m E) ^ 2 := by
  have hsum_nn : 0 ≤ ∑ k ∈ bsplineQPEGrid l,
      (Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))) ^ (2 * m) :=
    Finset.sum_nonneg fun k _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  unfold bsplineQPENorm
  rw [Real.sq_sqrt hsum_nn]
  set k₀ : ℤ := round E
  have hdist : |(k₀ : ℝ) - E| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round E
  have hk₀_mem : k₀ ∈ bsplineQPEGrid l := by
    unfold bsplineQPEGrid
    rw [Finset.mem_Ioc]
    have hlo : (-((2 ^ (l - 1) : ℕ) : ℝ) : ℝ) < (k₀ : ℝ) := by
      linarith [(abs_le.mp hdist).1, hE.1]
    have hhi : (k₀ : ℝ) ≤ ((2 ^ (l - 1) : ℕ) : ℝ) := by
      have hlt : (k₀ : ℝ) < ((2 ^ (l - 1) : ℕ) : ℝ) + 1 := by
        linarith [(abs_le.mp hdist).2, hE.2]
      have hint : k₀ < ((2 ^ (l - 1) : ℕ) : ℤ) + 1 := by exact_mod_cast hlt
      exact_mod_cast (by omega : k₀ ≤ ((2 ^ (l - 1) : ℕ) : ℤ))
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hsingle := Finset.single_le_sum
    (f := fun k : ℤ ↦ (Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))) ^ (2 * m))
    (fun k _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m) hk₀_mem
  refine le_trans ?_ hsingle
  set u : ℝ := ((k₀ : ℝ) - E) * Real.pi / (m : ℝ)
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hu_abs : |u| ≤ Real.pi / (2 * (m : ℝ)) := by
    simp only [u, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hmpos]
    rw [div_le_div_iff₀ hmpos (by positivity)]
    have h1 : |(k₀ : ℝ) - E| * 2 ≤ 1 := by linarith [hdist]
    have h2 : (|(k₀ : ℝ) - E| * 2) * (Real.pi * (m : ℝ)) ≤ 1 * (Real.pi * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have hu_sq : u ^ 2 ≤ Real.pi ^ 2 / (4 * (m : ℝ) ^ 2) := by
    rw [← sq_abs u]
    calc |u| ^ 2 ≤ (Real.pi / (2 * (m : ℝ))) ^ 2 := by gcongr
      _ = Real.pi ^ 2 / (4 * (m : ℝ) ^ 2) := by ring
  have hpi_sq : Real.pi ^ 2 < 10 := by
    have hlt := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hbase_ge : 1 - Real.pi ^ 2 / (24 * (m : ℝ) ^ 2) ≤ Real.sinc u := by
    have h1 := one_sub_sq_div_six_le_sinc u
    linarith [show u ^ 2 / 6 ≤ Real.pi ^ 2 / (24 * (m : ℝ) ^ 2) by
      have : Real.pi ^ 2 / (4 * (m : ℝ) ^ 2) / 6 = Real.pi ^ 2 / (24 * (m : ℝ) ^ 2) := by ring
      linarith]
  have hbase_nn : 0 ≤ 1 - Real.pi ^ 2 / (24 * (m : ℝ) ^ 2) := by
    have h1 : Real.pi ^ 2 / (24 * (m : ℝ) ^ 2) ≤ 10 / 24 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hbern : 1 - ((2 * m : ℕ) : ℝ) * (Real.pi ^ 2 / (24 * (m : ℝ) ^ 2)) ≤
      (1 - Real.pi ^ 2 / (24 * (m : ℝ) ^ 2)) ^ (2 * m) := by
    have hneg : -2 ≤ -(Real.pi ^ 2 / (24 * (m : ℝ) ^ 2)) := by linarith
    have hb := one_add_mul_le_pow hneg (2 * m)
    simpa only [sub_eq_add_neg, mul_neg] using hb
  have hbern_ge : (1 / 6 : ℝ) ≤ 1 - ((2 * m : ℕ) : ℝ) * (Real.pi ^ 2 / (24 * (m : ℝ) ^ 2)) := by
    have hsimp : ((2 * m : ℕ) : ℝ) * (Real.pi ^ 2 / (24 * (m : ℝ) ^ 2)) =
        Real.pi ^ 2 / (12 * (m : ℝ)) := by
      push_cast; field_simp [hmpos.ne']; ring
    rw [hsimp]
    have hle : Real.pi ^ 2 / (12 * (m : ℝ)) ≤ 5 / 6 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  exact le_trans hbern_ge (le_trans hbern (pow_le_pow_left₀ hbase_nn hbase_ge (2 * m)))

/-- Strict positivity `0 < bsplineQPENorm l m E` for all `l`, `m ≥ 1`, and
`E ∈ [-2^{l-1} + 1, 2^{l-1}]`. -/
public theorem bsplineQPENorm_pos {l m : ℕ} (hm : 1 ≤ m) {E : ℝ}
    (hE : E ∈ Set.Icc (-((2 ^ (l - 1) : ℕ) : ℝ) + 1) ((2 ^ (l - 1) : ℕ) : ℝ)) :
    0 < bsplineQPENorm l m E := by
  have hsq := bsplineQPENorm_sq_ge_one_sixth hm hE
  have hnn : 0 ≤ bsplineQPENorm l m E := Real.sqrt_nonneg _
  nlinarith

/-! ### Appendix A Lemma 1.2 (`lemma:bspline_prob`) -/

/-- Tail probability `δ` of measuring an energy `k` outside `E ± m` in `m`-th B-spline boosted
QPE (Appendix A Lemma 1.2, Eq. 26, line 815). -/
public noncomputable def bsplineTailProb (l m : ℕ) (E : ℝ) : ℝ :=
  (∑ k ∈ (bsplineQPEGrid l).filter (fun k : ℤ ↦ (m : ℝ) < |(k : ℝ) - E|),
    (Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))) ^ (2 * m)) /
  (bsplineQPENorm l m E) ^ 2

/-- `bsplineTailProb l m E` equals the exact sum of Born-rule squared amplitudes of
`bsplineQPEState l m E` over `|k - E| > m`. -/
public theorem bsplineTailProb_eq_sum_state_norm_sq (l m : ℕ) (E : ℝ) :
    bsplineTailProb l m E =
      ∑ k ∈ (bsplineQPEGrid l).filter (fun k : ℤ ↦ (m : ℝ) < |(k : ℝ) - E|),
        ‖bsplineQPEState l m E k‖ ^ 2 := by
  unfold bsplineTailProb
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [bsplineQPEState, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, one_div,
    inv_pow, ← pow_mul, mul_comm m 2]
  ring

/-- One-sided finite tail sum bound: for any `m ≥ 1`, `E : ℝ`, and finite set `S : Finset ℤ` of
integers satisfying `(m : ℝ) < (k : ℝ) - E`,
`∑ k ∈ S, sinc((k - E) π / m)^{2m} ≤ 2 * π^{-2m}`. -/
private theorem bspline_right_tail_sum_le {m : ℕ} (hm : 1 ≤ m) (E : ℝ) {S : Finset ℤ}
    (hS : ∀ k ∈ S, (m : ℝ) < (k : ℝ) - E) :
    ∑ k ∈ S, (Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))) ^ (2 * m) ≤
      2 * Real.pi ^ (-(2 * m : ℤ)) := by
  have hpi_zpow_pos : (0 : ℝ) < Real.pi ^ (-(2 * m : ℤ)) := zpow_pos Real.pi_pos _
  by_cases hEmpty : S = ∅
  · subst hEmpty
    rw [Finset.sum_empty]
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ k ∈ S, k ≤ M := by
    obtain ⟨k₁, hk₁⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    exact ⟨S.max' ⟨k₁, hk₁⟩, fun k hk ↦ Finset.le_max' S k hk⟩
  set k₀ : ℤ := ⌊E + (m : ℝ)⌋ + 1
  have hk₀_gt : E + (m : ℝ) < (k₀ : ℝ) := by
    simp only [k₀, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one (E + (m : ℝ))
  have hS_sub : S ⊆ Finset.Icc k₀ M := by
    intro k hk
    rw [Finset.mem_Icc]
    refine ⟨?_, hM k hk⟩
    have hgt : E + (m : ℝ) < (k : ℝ) := by linarith [hS k hk]
    have hfl : ⌊E + (m : ℝ)⌋ < k := Int.floor_lt.mpr hgt
    omega
  have hle_Icc :
      (∑ k ∈ S, (Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))) ^ (2 * m)) ≤
      ∑ k ∈ Finset.Icc k₀ M, (Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))) ^ (2 * m) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k _ _ ↦ by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  refine le_trans hle_Icc ?_
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hterm_bnd : ∀ k ∈ Finset.Icc k₀ M,
      (Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))) ^ (2 * m) ≤
        ((m : ℝ) / (((k : ℝ) - E) * Real.pi)) ^ (2 * m) := by
    intro k hk
    have hk_ge : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hdiff_pos : 0 < (k : ℝ) - E := by linarith
    have hu_pos : 0 < ((k : ℝ) - E) * Real.pi / (m : ℝ) := by positivity
    have habs_le : |Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))| ≤
        (m : ℝ) / (((k : ℝ) - E) * Real.pi) := by
      rw [Real.sinc_of_ne_zero hu_pos.ne', abs_div, abs_of_pos hu_pos]
      calc |Real.sin (((k : ℝ) - E) * Real.pi / (m : ℝ))| / (((k : ℝ) - E) * Real.pi / (m : ℝ))
          ≤ 1 / (((k : ℝ) - E) * Real.pi / (m : ℝ)) := by
            gcongr; exact Real.abs_sin_le_one _
        _ = (m : ℝ) / (((k : ℝ) - E) * Real.pi) := by field_simp [hmpos.ne', hdiff_pos.ne']
    have heven : (Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))) ^ (2 * m) =
        |Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))| ^ (2 * m) := by
      rw [pow_mul, pow_mul, sq_abs]
    rw [heven]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le (2 * m)
  refine le_trans (Finset.sum_le_sum hterm_bnd) ?_
  by_cases hk₀M : M < k₀
  · have : Finset.Icc k₀ M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; linarith
  push Not at hk₀M
  have hsplit : Finset.Icc k₀ M = insert k₀ (Finset.Icc (k₀ + 1) M) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hfirst : ((m : ℝ) / (((k₀ : ℝ) - E) * Real.pi)) ^ (2 * m) ≤
      Real.pi ^ (-(2 * m : ℤ)) := by
    have hk₀E_pos : 0 < (k₀ : ℝ) - E := by linarith
    rw [zpow_neg, show ((2 * m : ℤ) : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      ← inv_pow]
    refine pow_le_pow_left₀ (div_nonneg hmpos.le (mul_pos hk₀E_pos Real.pi_pos).le) ?_ (2 * m)
    rw [div_le_iff₀ (mul_pos hk₀E_pos Real.pi_pos)]
    have : ((k₀ : ℝ) - E) * Real.pi * Real.pi⁻¹ = (k₀ : ℝ) - E := by
      field_simp [Real.pi_pos.ne']
    linarith
  have hrest :
      (∑ k ∈ Finset.Icc (k₀ + 1) M, ((m : ℝ) / (((k : ℝ) - E) * Real.pi)) ^ (2 * m)) ≤
      Real.pi ^ (-(2 * m : ℤ)) := by
    by_cases hM1 : M < k₀ + 1
    · have : Finset.Icc (k₀ + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty]; exact hpi_zpow_pos.le
    push Not at hM1
    set K : ℕ := (M - k₀).toNat
    have hK_eq : (k₀ : ℝ) + (K : ℝ) = (M : ℝ) := by
      have : k₀ + (K : ℤ) = M := by omega
      exact_mod_cast this
    have hstep : ∀ k ∈ Finset.Icc (k₀ + 1) M,
        ((m : ℝ) / (((k : ℝ) - E) * Real.pi)) ^ (2 * m) ≤
          ∫ t in ((k : ℝ) - 1)..(k : ℝ), ((m : ℝ) / ((t - E) * Real.pi)) ^ (2 * m) := by
      intro k hk
      have hk_ge : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hconst : ((m : ℝ) / (((k : ℝ) - E) * Real.pi)) ^ (2 * m) =
          ∫ _t in ((k : ℝ) - 1)..(k : ℝ), ((m : ℝ) / (((k : ℝ) - E) * Real.pi)) ^ (2 * m) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ?_
        fun t ht ↦ ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by linarith)]
        have hcont : ContinuousOn (fun t : ℝ ↦ (m : ℝ) / ((t - E) * Real.pi))
            (Set.Icc ((k : ℝ) - 1) (k : ℝ)) :=
          continuousOn_const.div
            ((continuousOn_id.sub continuousOn_const).mul continuousOn_const) fun t ht ↦
            mul_ne_zero (by linarith [ht.1]) Real.pi_pos.ne'
        exact hcont.pow (2 * m)
      · have hdenom_k : 0 < ((k : ℝ) - E) * Real.pi := mul_pos (by linarith) Real.pi_pos
        have hdenom_t : 0 < (t - E) * Real.pi := mul_pos (by linarith [ht.1]) Real.pi_pos
        refine pow_le_pow_left₀ (div_nonneg hmpos.le hdenom_k.le) ?_ (2 * m)
        exact div_le_div_of_nonneg_left hmpos.le hdenom_t
          (mul_le_mul_of_nonneg_right (by linarith [ht.2]) Real.pi_pos.le)
    have hsum_le := Finset.sum_le_sum hstep
    have htele :
        (∑ k ∈ Finset.Icc (k₀ + 1) M,
          ∫ t in ((k : ℝ) - 1)..(k : ℝ), ((m : ℝ) / ((t - E) * Real.pi)) ^ (2 * m)) =
        ∫ t in (k₀ : ℝ)..(M : ℝ), ((m : ℝ) / ((t - E) * Real.pi)) ^ (2 * m) := by
      have hbij :
          (∑ k ∈ Finset.Icc (k₀ + 1) M,
            ∫ t in ((k : ℝ) - 1)..(k : ℝ), ((m : ℝ) / ((t - E) * Real.pi)) ^ (2 * m)) =
          ∑ j ∈ Finset.range K,
            ∫ t in ((k₀ : ℝ) + (j : ℝ))..((k₀ : ℝ) + ((j + 1 : ℕ) : ℝ)),
              ((m : ℝ) / ((t - E) * Real.pi)) ^ (2 * m) := by
        refine Finset.sum_bij (fun k _ ↦ (k - (k₀ + 1)).toNat) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          refine ⟨k₀ + 1 + (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; rw [Finset.mem_Icc] at hk
          have h1 : (k₀ : ℝ) + (((k - (k₀ + 1)).toNat : ℕ) : ℝ) = (k : ℝ) - 1 := by
            have : k₀ + ((k - (k₀ + 1)).toNat : ℤ) = k - 1 := by omega
            exact_mod_cast this
          have h2 : (k₀ : ℝ) + ((((k - (k₀ + 1)).toNat + 1 : ℕ) : ℝ)) = (k : ℝ) := by
            have : k₀ + (((k - (k₀ + 1)).toNat + 1 : ℕ) : ℤ) = k := by omega
            exact_mod_cast this
          rw [h1, h2]
      rw [hbij]
      have hcomb := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (a := fun j : ℕ ↦ (k₀ : ℝ) + (j : ℝ))
        (f := fun t : ℝ ↦ ((m : ℝ) / ((t - E) * Real.pi)) ^ (2 * m)) (n := K)
        (fun j _ ↦ by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (by push_cast; linarith)]
          have hcont : ContinuousOn (fun t : ℝ ↦ (m : ℝ) / ((t - E) * Real.pi))
              (Set.Icc ((k₀ : ℝ) + (j : ℝ)) ((k₀ : ℝ) + ((j + 1 : ℕ) : ℝ))) :=
            continuousOn_const.div
              ((continuousOn_id.sub continuousOn_const).mul continuousOn_const) fun t ht ↦
              mul_ne_zero (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) j]) Real.pi_pos.ne'
          exact hcont.pow (2 * m))
      simpa [hK_eq] using hcomb
    rw [htele] at hsum_le
    let F : ℝ → ℝ := fun t ↦
      -(((m : ℝ) / Real.pi) ^ (2 * m) / ((2 * m - 1 : ℕ) : ℝ)) *
        (t - E) ^ (-((2 * m - 1 : ℕ) : ℤ))
    have hderiv : ∀ t ∈ Set.uIcc (k₀ : ℝ) (M : ℝ),
        HasDerivAt F (((m : ℝ) / ((t - E) * Real.pi)) ^ (2 * m)) t := by
      intro t ht
      rw [Set.uIcc_of_le (by exact_mod_cast hk₀M)] at ht
      have htE : 0 < t - E := by linarith [ht.1]
      have hd1 := (hasDerivAt_zpow (-((2 * m - 1 : ℕ) : ℤ)) (t - E) (Or.inl htE.ne')).comp t
        ((hasDerivAt_id t).sub_const E)
      have hd2 := hd1.const_mul (-(((m : ℝ) / Real.pi) ^ (2 * m) / ((2 * m - 1 : ℕ) : ℝ)))
      have h2m1_ne : ((2 * m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp : -((2 * m - 1 : ℕ) : ℤ) - 1 = -((2 * m : ℕ) : ℤ) := by omega
      exact hd2.congr_deriv (by
        rw [hexp, zpow_neg, zpow_natCast, div_pow, div_pow, mul_pow]
        push_cast
        field_simp [h2m1_ne, htE.ne', Real.pi_pos.ne'])
    have hint : IntervalIntegrable (fun t : ℝ ↦ ((m : ℝ) / ((t - E) * Real.pi)) ^ (2 * m))
        volume (k₀ : ℝ) (M : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by exact_mod_cast hk₀M)]
      have hcont : ContinuousOn (fun t : ℝ ↦ (m : ℝ) / ((t - E) * Real.pi))
          (Set.Icc (k₀ : ℝ) (M : ℝ)) :=
        continuousOn_const.div
          ((continuousOn_id.sub continuousOn_const).mul continuousOn_const) fun t ht ↦
          mul_ne_zero (by linarith [ht.1]) Real.pi_pos.ne'
      exact hcont.pow (2 * m)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint] at hsum_le
    refine le_trans hsum_le ?_
    have hFM_nonpos : F (M : ℝ) ≤ 0 := by
      have hME : 0 < (M : ℝ) - E := by
        have : (k₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk₀M
        linarith
      simp only [F]
      have hpos : 0 ≤ (((m : ℝ) / Real.pi) ^ (2 * m) / ((2 * m - 1 : ℕ) : ℝ)) *
          ((M : ℝ) - E) ^ (-((2 * m - 1 : ℕ) : ℤ)) :=
        mul_nonneg (by positivity) (zpow_nonneg hME.le _)
      linarith
    have hFk₀_bound : -F (k₀ : ℝ) ≤ Real.pi ^ (-(2 * m : ℤ)) := by
      simp only [F, neg_mul, neg_neg]
      have hk₀E_gt : (m : ℝ) < (k₀ : ℝ) - E := by linarith
      have hzpow_le : ((k₀ : ℝ) - E) ^ (-((2 * m - 1 : ℕ) : ℤ)) ≤
          (m : ℝ) ^ (-((2 * m - 1 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        gcongr
      have h1 : (((m : ℝ) / Real.pi) ^ (2 * m) / ((2 * m - 1 : ℕ) : ℝ)) *
            ((k₀ : ℝ) - E) ^ (-((2 * m - 1 : ℕ) : ℤ)) ≤
          (((m : ℝ) / Real.pi) ^ (2 * m) / ((2 * m - 1 : ℕ) : ℝ)) *
            (m : ℝ) ^ (-((2 * m - 1 : ℕ) : ℤ)) := by gcongr
      have h2 : (((m : ℝ) / Real.pi) ^ (2 * m) / ((2 * m - 1 : ℕ) : ℝ)) *
            (m : ℝ) ^ (-((2 * m - 1 : ℕ) : ℤ)) =
          ((m : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) * Real.pi ^ (-(2 * m : ℤ)) := by
        rw [zpow_neg, zpow_natCast, zpow_neg,
          show ((2 * m : ℤ) : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, div_pow]
        have hpow_m : (m : ℝ) ^ (2 * m) = (m : ℝ) * (m : ℝ) ^ (2 * m - 1) := by
          have h1 : 2 * m = (2 * m - 1) + 1 := by omega
          conv_lhs => rw [h1, pow_succ']
        have h2m1_ne : ((2 * m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hpow_m]
        field_simp [h2m1_ne, hmpos.ne', Real.pi_pos.ne']
      have hfrac_le : (m : ℝ) / ((2 * m - 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < 2 * m - 1))]
        exact_mod_cast (by omega : m ≤ 2 * m - 1)
      calc (((m : ℝ) / Real.pi) ^ (2 * m) / ((2 * m - 1 : ℕ) : ℝ)) *
              ((k₀ : ℝ) - E) ^ (-((2 * m - 1 : ℕ) : ℤ))
          ≤ ((m : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) * Real.pi ^ (-(2 * m : ℤ)) := by linarith
        _ ≤ 1 * Real.pi ^ (-(2 * m : ℤ)) := by gcongr
        _ = Real.pi ^ (-(2 * m : ℤ)) := one_mul _
    linarith
  linarith

/-- Two-sided tail sum bound: for all `l`, `m ≥ 1`, `E : ℝ`,
`∑_{k ∈ grid, |k - E| > m} sinc((k - E) π / m)^{2m} ≤ 4 * π^{-2m}`. -/
public theorem bsplineTailSum_le (l : ℕ) {m : ℕ} (hm : 1 ≤ m) (E : ℝ) :
    (∑ k ∈ (bsplineQPEGrid l).filter (fun k : ℤ ↦ (m : ℝ) < |(k : ℝ) - E|),
      (Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))) ^ (2 * m)) ≤
    4 * Real.pi ^ (-(2 * m : ℤ)) := by
  let Spos : Finset ℤ := (bsplineQPEGrid l).filter (fun k : ℤ ↦ (m : ℝ) < (k : ℝ) - E)
  let Sneg : Finset ℤ := (bsplineQPEGrid l).filter (fun k : ℤ ↦ (m : ℝ) < E - (k : ℝ))
  have hunion : (bsplineQPEGrid l).filter (fun k : ℤ ↦ (m : ℝ) < |(k : ℝ) - E|) = Spos ∪ Sneg := by
    ext k
    simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_union, lt_abs]
    constructor
    · intro ⟨hk, hlt⟩
      rcases hlt with h1 | h2
      · left; exact ⟨hk, h1⟩
      · right; exact ⟨hk, by linarith⟩
    · intro h
      rcases h with ⟨hk, h1⟩ | ⟨hk, h2⟩
      · exact ⟨hk, Or.inl h1⟩
      · exact ⟨hk, Or.inr (by linarith)⟩
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    linarith
  rw [hunion, Finset.sum_union hdisj]
  have hpos_bnd : (∑ k ∈ Spos, (Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))) ^ (2 * m)) ≤
      2 * Real.pi ^ (-(2 * m : ℤ)) :=
    bspline_right_tail_sum_le hm E fun k hk ↦ (Finset.mem_filter.mp hk).2
  have hneg_bnd : (∑ k ∈ Sneg, (Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))) ^ (2 * m)) ≤
      2 * Real.pi ^ (-(2 * m : ℤ)) := by
    have hmap :
        (∑ k ∈ Sneg, (Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))) ^ (2 * m)) =
        ∑ k ∈ Sneg.image Neg.neg, (Real.sinc (((k : ℝ) - (-E)) * Real.pi / (m : ℝ))) ^ (2 * m) := by
      rw [Finset.sum_image (fun a _ b _ h ↦ neg_inj.mp h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hneg_arg : (((-k : ℤ) : ℝ) - -E) * Real.pi / (m : ℝ) =
          -(((k : ℝ) - E) * Real.pi / (m : ℝ)) := by push_cast; ring
      rw [hneg_arg, Real.sinc_neg]
    rw [hmap]
    refine bspline_right_tail_sum_le hm (-E) fun k hk ↦ ?_
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    have hj_lt := (Finset.mem_filter.mp hj).2
    push_cast; linarith
  linarith

/-- **Appendix A Lemma 1.2** (`lemma:bspline_prob`, Eqs. 25–28, lines 805–828):
for ALL `l`, `m ≥ 1`, and `E ∈ [-2^{l-1} + 1, 2^{l-1}]`, the tail probability satisfies
`bsplineTailProb l m E ≤ 24 * π^{-2m}` and `bsplineTailProb l m E ≤ 24 * exp(-m)`. -/
public theorem bsplineTailProb_le {l m : ℕ} (hm : 1 ≤ m) {E : ℝ}
    (hE : E ∈ Set.Icc (-((2 ^ (l - 1) : ℕ) : ℝ) + 1) ((2 ^ (l - 1) : ℕ) : ℝ)) :
    bsplineTailProb l m E ≤ 24 * Real.pi ^ (-(2 * m : ℤ)) ∧
      bsplineTailProb l m E ≤ 24 * Real.exp (-(m : ℝ)) := by
  have hnum := bsplineTailSum_le l hm E
  have hden := bsplineQPENorm_sq_ge_one_sixth hm hE
  have hden_pos : 0 < (bsplineQPENorm l m E) ^ 2 := by linarith
  have hpi_bnd : bsplineTailProb l m E ≤ 24 * Real.pi ^ (-(2 * m : ℤ)) := by
    unfold bsplineTailProb
    calc (∑ k ∈ (bsplineQPEGrid l).filter (fun k : ℤ ↦ (m : ℝ) < |(k : ℝ) - E|),
            (Real.sinc (((k : ℝ) - E) * Real.pi / (m : ℝ))) ^ (2 * m)) /
          (bsplineQPENorm l m E) ^ 2
        ≤ (4 * Real.pi ^ (-(2 * m : ℤ))) / (1 / 6 : ℝ) := by gcongr
      _ = 24 * Real.pi ^ (-(2 * m : ℤ)) := by ring
  refine ⟨hpi_bnd, le_trans hpi_bnd ?_⟩
  have hpi2_gt_e : Real.exp 1 < Real.pi ^ 2 := by
    have h1 := Real.exp_one_lt_d9
    have h2 := Real.pi_gt_three
    nlinarith
  have hpow_le : Real.pi ^ (-(2 * m : ℤ)) ≤ Real.exp (-(m : ℝ)) := by
    rw [zpow_neg, show ((2 * m : ℤ) : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      pow_mul, Real.exp_neg, ← mul_one (m : ℝ), Real.exp_nat_mul]
    exact inv_anti₀ (pow_pos (Real.exp_pos 1) m)
      (pow_le_pow_left₀ (Real.exp_pos 1).le hpi2_gt_e.le m)
  nlinarith

/-- **Appendix A Lemma 1.2 (asymptotic `IsBigO` form)** (`lemma:bspline_prob`, Eq. 25, line 808):
for any ancilla schedule `l : ℕ → ℕ` and energies
`E m ∈ [-2^{l m - 1} + 1, 2^{l m - 1}]`,
`bsplineTailProb (l m) m (E m) = O(exp(-m))` as `m → ∞`. -/
public theorem bsplineTailProb_isBigO {l : ℕ → ℕ} {E : ℕ → ℝ}
    (hE : ∀ m, 1 ≤ m →
      E m ∈ Set.Icc (-((2 ^ (l m - 1) : ℕ) : ℝ) + 1) ((2 ^ (l m - 1) : ℕ) : ℝ)) :
    Asymptotics.IsBigO Filter.atTop
      (fun m : ℕ ↦ bsplineTailProb (l m) m (E m))
      (fun m : ℕ ↦ Real.exp (-(m : ℝ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨24, Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩⟩
  have hnn : 0 ≤ bsplineTailProb (l m) m (E m) := by
    unfold bsplineTailProb
    refine div_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) (sq_nonneg _)
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (bsplineTailProb_le hm (hE m hm)).2

/-! ### Appendix A Lemma 1.1 Rigorous Asymptotic (`lemma:bspline_norm`) -/

/-- Unimodal Riemann-sum comparison: for any continuous `φ : ℝ → ℝ` with `0 ≤ φ ≤ 1`,
monotone on `(-∞, 0]`, antitone on `[0, ∞)`, and vanishing for `|t| ≥ m` (`m ≥ 1`),
for any `E : ℝ` and integers `A ≤ E - m`, `E + m ≤ B`,
`|∑_{k ∈ Icc A B} φ(k - E) - ∫_{-m}^m φ(t) dt| ≤ 2`. -/
private theorem unimodal_riemann_sum_sub_integral_le {φ : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hcont : Continuous φ) (hnn : ∀ t, 0 ≤ φ t) (hle1 : ∀ t, φ t ≤ 1)
    (hmono : MonotoneOn φ (Set.Iic 0)) (hanti : AntitoneOn φ (Set.Ici 0))
    (hsupp : ∀ t, (m : ℝ) ≤ |t| → φ t = 0)
    (E : ℝ) {A B : ℤ} (hA : (A : ℝ) ≤ E - (m : ℝ)) (hB : E + (m : ℝ) ≤ (B : ℝ)) :
    |(∑ k ∈ Finset.Icc A B, φ ((k : ℝ) - E)) - ∫ t in (-(m : ℝ))..(m : ℝ), φ t| ≤ 2 := by
  set k₀ : ℤ := ⌊E⌋
  have hk₀_le : (k₀ : ℝ) ≤ E := Int.floor_le E
  have hk₀_lt : E < (k₀ : ℝ) + 1 := Int.lt_floor_add_one E
  have hA_lt_k₀ : A < k₀ := by
    have : (A : ℝ) < (k₀ : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    exact_mod_cast this
  have hk₀_lt_B : k₀ + 1 ≤ B := by
    have : (k₀ : ℝ) < (B : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have : k₀ < B := by exact_mod_cast this
    omega
  have hint_eq : (∫ t in (-(m : ℝ))..(m : ℝ), φ t) = ∫ x in (A : ℝ)..(B : ℝ), φ (x - E) := by
    rw [intervalIntegral.integral_comp_sub_right (f := φ) E]
    have h1 : ∫ x in ((A : ℝ) - E)..(-(m : ℝ)), φ x = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      exact hsupp x (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2])
    have h2 : ∫ x in (m : ℝ)..((B : ℝ) - E), φ x = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      exact hsupp x (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1])
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) ((A : ℝ) - E) (-(m : ℝ)))
      (hcont.intervalIntegrable (μ := volume) (-(m : ℝ)) (m : ℝ))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) ((A : ℝ) - E) (m : ℝ))
      (hcont.intervalIntegrable (μ := volume) (m : ℝ) ((B : ℝ) - E))
    linarith
  have htele : ∀ P Q : ℤ, P ≤ Q →
      (∑ k ∈ Finset.Ico P Q, ∫ x in (k : ℝ)..((k : ℝ) + 1), φ (x - E)) =
      ∫ x in (P : ℝ)..(Q : ℝ), φ (x - E) := by
    intro P Q hPQ
    set K : ℕ := (Q - P).toNat
    have hKQ : (P : ℝ) + (K : ℝ) = (Q : ℝ) := by
      have : P + (K : ℤ) = Q := by omega
      exact_mod_cast this
    have hbij :
        (∑ k ∈ Finset.Ico P Q, ∫ x in (k : ℝ)..((k : ℝ) + 1), φ (x - E)) =
        ∑ j ∈ Finset.range K,
          ∫ x in ((P : ℝ) + (j : ℝ))..((P : ℝ) + ((j + 1 : ℕ) : ℝ)), φ (x - E) := by
      refine Finset.sum_bij (fun k _ ↦ (k - P).toNat) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        refine ⟨P + (j : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk
        have h1 : (P : ℝ) + (((k - P).toNat : ℕ) : ℝ) = (k : ℝ) := by
          have : P + ((k - P).toNat : ℤ) = k := by omega
          exact_mod_cast this
        have h2 : (P : ℝ) + ((((k - P).toNat + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by
          have : P + (((k - P).toNat + 1 : ℕ) : ℤ) = k + 1 := by omega
          exact_mod_cast this
        rw [h1, h2]
    rw [hbij]
    have hcomb := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun j : ℕ ↦ (P : ℝ) + (j : ℝ))
      (f := fun x : ℝ ↦ φ (x - E)) (n := K)
      (fun j _ ↦ (hcont.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
    simpa [hKQ] using hcomb
  have hcont_shift : Continuous (fun x : ℝ ↦ φ (x - E)) :=
    hcont.comp (continuous_id.sub continuous_const)
  have hleft_step : ∀ k ∈ Finset.Ico A k₀,
      φ ((k : ℝ) - E) ≤ ∫ x in (k : ℝ)..((k : ℝ) + 1), φ (x - E) ∧
      ∫ x in (k : ℝ)..((k : ℝ) + 1), φ (x - E) ≤ φ ((k : ℝ) + 1 - E) := by
    intro k hk
    have hk1_le : (k : ℝ) + 1 ≤ E := by
      have : k + 1 ≤ k₀ := by have := (Finset.mem_Ico.mp hk).2; omega
      have : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast this
      linarith
    have hcont_sub := hcont_shift.intervalIntegrable (μ := volume) (k : ℝ) ((k : ℝ) + 1)
    constructor
    · rw [show φ ((k : ℝ) - E) = ∫ _x in (k : ℝ)..((k : ℝ) + 1), φ ((k : ℝ) - E) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
      exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hcont_sub
        fun x hx ↦ hmono (Set.mem_Iic.mpr (by linarith))
          (Set.mem_Iic.mpr (by linarith [hx.2])) (by linarith [hx.1])
    · rw [show φ ((k : ℝ) + 1 - E) = ∫ _x in (k : ℝ)..((k : ℝ) + 1), φ ((k : ℝ) + 1 - E) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
      exact intervalIntegral.integral_mono_on (by linarith) hcont_sub intervalIntegrable_const
        fun x hx ↦ hmono (Set.mem_Iic.mpr (by linarith [hx.2]))
          (Set.mem_Iic.mpr (by linarith)) (by linarith [hx.2])
  have hright_step : ∀ k ∈ Finset.Ico (k₀ + 1) B,
      φ ((k : ℝ) + 1 - E) ≤ ∫ x in (k : ℝ)..((k : ℝ) + 1), φ (x - E) ∧
      ∫ x in (k : ℝ)..((k : ℝ) + 1), φ (x - E) ≤ φ ((k : ℝ) - E) := by
    intro k hk
    have hk_ge : E ≤ (k : ℝ) := by
      have : k₀ + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hcont_sub := hcont_shift.intervalIntegrable (μ := volume) (k : ℝ) ((k : ℝ) + 1)
    constructor
    · rw [show φ ((k : ℝ) + 1 - E) = ∫ _x in (k : ℝ)..((k : ℝ) + 1), φ ((k : ℝ) + 1 - E) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
      exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hcont_sub
        fun x hx ↦ hanti (Set.mem_Ici.mpr (by linarith [hx.1]))
          (Set.mem_Ici.mpr (by linarith)) (by linarith [hx.2])
    · rw [show φ ((k : ℝ) - E) = ∫ _x in (k : ℝ)..((k : ℝ) + 1), φ ((k : ℝ) - E) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
      exact intervalIntegral.integral_mono_on (by linarith) hcont_sub intervalIntegrable_const
        fun x hx ↦ hanti (Set.mem_Ici.mpr (by linarith))
          (Set.mem_Ici.mpr (by linarith [hx.1])) (by linarith [hx.1])
  have hmid_int_le : ∫ x in (k₀ : ℝ)..((k₀ : ℝ) + 1), φ (x - E) ≤ 1 := by
    have h1 : (1 : ℝ) = ∫ _x in (k₀ : ℝ)..((k₀ : ℝ) + 1), (1 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    conv_rhs => rw [h1]
    exact intervalIntegral.integral_mono_on (by linarith)
      (hcont_shift.intervalIntegrable (μ := volume) _ _)
      intervalIntegrable_const fun x _ ↦ hle1 (x - E)
  have hmid_int_nn : 0 ≤ ∫ x in (k₀ : ℝ)..((k₀ : ℝ) + 1), φ (x - E) :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ hnn (x - E)
  have hint_split : (∫ x in (A : ℝ)..(B : ℝ), φ (x - E)) =
      (∫ x in (A : ℝ)..(k₀ : ℝ), φ (x - E)) +
      (∫ x in (k₀ : ℝ)..((k₀ : ℝ) + 1), φ (x - E)) +
      (∫ x in ((k₀ : ℝ) + 1)..(B : ℝ), φ (x - E)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_shift.intervalIntegrable (μ := volume) (A : ℝ) (k₀ : ℝ))
      (hcont_shift.intervalIntegrable (μ := volume) (k₀ : ℝ) ((k₀ : ℝ) + 1))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_shift.intervalIntegrable (μ := volume) (A : ℝ) ((k₀ : ℝ) + 1))
      (hcont_shift.intervalIntegrable (μ := volume) ((k₀ : ℝ) + 1) (B : ℝ))
    linarith
  have hsum_split : (∑ k ∈ Finset.Icc A B, φ ((k : ℝ) - E)) =
      (∑ k ∈ Finset.Ico A k₀, φ ((k : ℝ) - E)) + φ ((k₀ : ℝ) - E) +
      (∑ k ∈ Finset.Ico (k₀ + 1) B, φ ((k : ℝ) - E)) + φ ((B : ℝ) - E) := by
    have h1 : Finset.Icc A B = Finset.Ico A k₀ ∪ {k₀} ∪ Finset.Ico (k₀ + 1) B ∪ {B} := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [h1, Finset.sum_union, Finset.sum_union, Finset.sum_union, Finset.sum_singleton,
      Finset.sum_singleton]
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Ico, Finset.mem_singleton] at hk1 hk2; omega
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hk1 hk2; omega
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hk1 hk2; omega
  have hshift_left :
      (∑ k ∈ Finset.Ico A k₀, φ ((k : ℝ) + 1 - E)) =
      (∑ k ∈ Finset.Ico A k₀, φ ((k : ℝ) - E)) - φ ((A : ℝ) - E) + φ ((k₀ : ℝ) - E) := by
    have hbij : (∑ k ∈ Finset.Ico A k₀, φ ((k : ℝ) + 1 - E)) =
        ∑ k ∈ Finset.Ico (A + 1) (k₀ + 1), φ ((k : ℝ) - E) := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro k₁ _ k₂ _ h; omega
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _; push_cast; rfl
    rw [hbij]
    have h1 : Finset.Ico A k₀ = insert A (Finset.Ico (A + 1) k₀) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h2 : Finset.Ico (A + 1) (k₀ + 1) = insert k₀ (Finset.Ico (A + 1) k₀) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    ring
  have hshift_right :
      (∑ k ∈ Finset.Ico (k₀ + 1) B, φ ((k : ℝ) + 1 - E)) =
      (∑ k ∈ Finset.Ico (k₀ + 1) B, φ ((k : ℝ) - E)) - φ ((k₀ : ℝ) + 1 - E) + φ ((B : ℝ) - E) := by
    by_cases hEq : k₀ + 1 = B
    · subst hEq; simp
    have hlt : k₀ + 1 < B := by omega
    have hbij : (∑ k ∈ Finset.Ico (k₀ + 1) B, φ ((k : ℝ) + 1 - E)) =
        ∑ k ∈ Finset.Ico (k₀ + 2) (B + 1), φ ((k : ℝ) - E) := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro k₁ _ k₂ _ h; omega
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _; push_cast; rfl
    rw [hbij]
    have h1 : Finset.Ico (k₀ + 1) B = insert (k₀ + 1) (Finset.Ico (k₀ + 2) B) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h2 : Finset.Ico (k₀ + 2) (B + 1) = insert B (Finset.Ico (k₀ + 2) B) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    push_cast; ring
  have hL1 := Finset.sum_le_sum fun k hk ↦ (hleft_step k hk).1
  have hL2 := Finset.sum_le_sum fun k hk ↦ (hleft_step k hk).2
  have hR1 := Finset.sum_le_sum fun k hk ↦ (hright_step k hk).1
  have hR2 := Finset.sum_le_sum fun k hk ↦ (hright_step k hk).2
  rw [htele A k₀ hA_lt_k₀.le] at hL1 hL2
  rw [htele (k₀ + 1) B hk₀_lt_B] at hR1 hR2
  simp only [Int.cast_add, Int.cast_one] at hR1 hR2
  rw [hshift_left] at hL2
  rw [hshift_right] at hR1
  have hφA : φ ((A : ℝ) - E) = 0 :=
    hsupp _ (by rw [abs_of_nonpos (by linarith)]; linarith)
  have hφB : φ ((B : ℝ) - E) = 0 :=
    hsupp _ (by rw [abs_of_nonneg (by linarith)]; linarith)
  rw [hint_eq, hint_split, hsum_split, abs_le]
  constructor <;> linarith [hnn ((k₀ : ℝ) - E), hle1 ((k₀ : ℝ) - E),
    hnn ((k₀ : ℝ) + 1 - E), hle1 ((k₀ : ℝ) + 1 - E)]

/-- **Appendix A Lemma 1.1 (rigorous asymptotic)** (`lemma:bspline_norm`, lines 784–803):
whenever the window `[E m - m, E m + m]` lies inside the QPE grid `[-2^{l m - 1} + 1, 2^{l m - 1}]`
for all sufficiently large `m`, we have
`bsplineQPENorm (l m) m (E m) / (3 * m / π)^{1/4} → 1` as `m → ∞`. -/
public theorem bsplineQPENorm_asymptotic {l : ℕ → ℕ} {E : ℕ → ℝ}
    (hwin : ∀ᶠ m in Filter.atTop,
      1 ≤ l m ∧
      -((2 ^ (l m - 1) : ℕ) : ℝ) + 1 ≤ E m - (m : ℝ) ∧
      E m + (m : ℝ) ≤ ((2 ^ (l m - 1) : ℕ) : ℝ)) :
    Filter.Tendsto
      (fun m : ℕ ↦ bsplineQPENorm (l m) m (E m) / (3 * (m : ℝ) / Real.pi) ^ (1 / 4 : ℝ))
      Filter.atTop (nhds 1) := by
  let F : ℕ → ℝ → ℝ := fun m y ↦
    if 1 ≤ m ∧ |y| ≤ Real.sqrt (m : ℝ) then
      (Real.sinc (y * Real.pi / Real.sqrt (m : ℝ))) ^ (2 * m)
    else 0
  have hI_lim : Filter.Tendsto (fun m : ℕ ↦ ∫ y : ℝ, F m y)
      Filter.atTop (nhds (Real.sqrt (3 / Real.pi))) := by
    have hgauss : ∫ y : ℝ, Real.exp (-(Real.pi ^ 2 / 3) * y ^ 2) = Real.sqrt (3 / Real.pi) := by
      rw [integral_gaussian]
      congr 1; field_simp [Real.pi_pos.ne']
    rw [← hgauss]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun y : ℝ ↦ Real.exp (-(Real.pi ^ 2 / 3) * y ^ 2)) ?_ ?_ ?_ ?_
    · intro m
      have hset : MeasurableSet {y : ℝ | 1 ≤ m ∧ |y| ≤ Real.sqrt (m : ℝ)} :=
        MeasurableSet.inter (MeasurableSet.const _)
          (measurableSet_le continuous_abs.measurable measurable_const)
      have hmeas : Measurable (F m) :=
        Measurable.ite hset
          ((Real.continuous_sinc.measurable.comp
            ((measurable_id.mul measurable_const).div_const _)).pow_const (2 * m))
          measurable_const
      exact hmeas.aestronglyMeasurable
    · exact integrable_exp_neg_mul_sq (by positivity)
    · intro m
      refine Filter.Eventually.of_forall fun y ↦ ?_
      simp only [F]
      split_ifs with h
      · have hm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast h.1)
        have hu : |y * Real.pi / Real.sqrt (m : ℝ)| ≤ Real.pi := by
          rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
          nlinarith [h.2, Real.pi_pos]
        have hsinc_nn : 0 ≤ Real.sinc (y * Real.pi / Real.sqrt (m : ℝ)) := by
          rcases eq_or_lt_of_le hu with heq | hlt
          · rcases (abs_eq Real.pi_pos.le).mp heq with h1 | h1
            · rw [h1, Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi, zero_div]
            · rw [h1, Real.sinc_neg, Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi, zero_div]
          · exact (Real.sinc_pos hlt).le
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hsinc_nn _)]
        calc (Real.sinc (y * Real.pi / Real.sqrt (m : ℝ))) ^ (2 * m)
            ≤ (Real.exp (-((y * Real.pi / Real.sqrt (m : ℝ)) ^ 2 / 6))) ^ (2 * m) :=
              pow_le_pow_left₀ hsinc_nn (sinc_le_exp_neg_sq_div_six hu) (2 * m)
          _ = Real.exp (-(Real.pi ^ 2 / 3) * y ^ 2) := by
              rw [← Real.exp_nat_mul]
              congr 1
              rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
              have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              push_cast; field_simp [hm_ne]; ring
      · rw [norm_zero]; exact (Real.exp_pos _).le
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      have hlow : Filter.Tendsto
          (fun m : ℕ ↦ Real.exp (-(Real.pi ^ 2 / 3) * y ^ 2 -
            Real.pi ^ 4 * y ^ 4 / (18 * (m : ℝ))))
          Filter.atTop (nhds (Real.exp (-(Real.pi ^ 2 / 3) * y ^ 2))) := by
        have h0 : Filter.Tendsto (fun m : ℕ ↦ Real.pi ^ 4 * y ^ 4 / (18 * (m : ℝ)))
            Filter.atTop (nhds 0) := by
          have hinv : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹) Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
          have hmul := hinv.const_mul (Real.pi ^ 4 * y ^ 4 / 18)
          simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hmul
        have hsub : Filter.Tendsto
            (fun m : ℕ ↦ -(Real.pi ^ 2 / 3) * y ^ 2 - Real.pi ^ 4 * y ^ 4 / (18 * (m : ℝ)))
            Filter.atTop (nhds (-(Real.pi ^ 2 / 3) * y ^ 2 - 0)) :=
          tendsto_const_nhds.sub h0
        simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hsub
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max 1 ((y * Real.pi) ^ 2))
        refine Filter.eventually_atTop.mpr ⟨M₀, fun m hm ↦ ?_⟩
        have hm1 : 1 ≤ m := by
          have : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _)
            (lt_of_lt_of_le hM₀ (by exact_mod_cast hm))
          exact_mod_cast this.le
        have hsq_lt : (y * Real.pi) ^ 2 < (m : ℝ) :=
          lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hM₀ (by exact_mod_cast hm))
        have hm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hu1 : |y * Real.pi / Real.sqrt (m : ℝ)| ≤ 1 := by
          rw [abs_div, abs_of_pos hm_pos, div_le_one hm_pos]
          rw [Real.le_sqrt (abs_nonneg _) (Nat.cast_nonneg m), sq_abs]
          exact hsq_lt.le
        have hy_le : |y| ≤ Real.sqrt (m : ℝ) := by
          rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm_pos,
            div_le_one hm_pos] at hu1
          nlinarith [Real.pi_gt_three, abs_nonneg y]
        have hF_eq : F m y = (Real.sinc (y * Real.pi / Real.sqrt (m : ℝ))) ^ (2 * m) := by
          simp only [F, hm1, hy_le, and_self, ↓reduceIte]
        rw [hF_eq]
        calc Real.exp (-(Real.pi ^ 2 / 3) * y ^ 2 - Real.pi ^ 4 * y ^ 4 / (18 * (m : ℝ)))
            = (Real.exp (-((y * Real.pi / Real.sqrt (m : ℝ)) ^ 2 / 6) -
                (y * Real.pi / Real.sqrt (m : ℝ)) ^ 4 / 36)) ^ (2 * m) := by
              rw [← Real.exp_nat_mul]
              congr 1
              have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
              have h4 : Real.sqrt (m : ℝ) ^ 4 = (m : ℝ) ^ 2 := by
                calc Real.sqrt (m : ℝ) ^ 4 = (Real.sqrt (m : ℝ) ^ 2) ^ 2 := by ring
                  _ = (m : ℝ) ^ 2 := by rw [hsq]
              rw [div_pow, div_pow, hsq, h4]
              have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              push_cast; field_simp [hm_ne]; ring
          _ ≤ (Real.sinc (y * Real.pi / Real.sqrt (m : ℝ))) ^ (2 * m) :=
              pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_sq_div_six_sub_le_sinc hu1) (2 * m)
      · refine Filter.Eventually.of_forall fun m ↦ ?_
        simp only [F]
        split_ifs with h
        · have hm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast h.1)
          have hu : |y * Real.pi / Real.sqrt (m : ℝ)| ≤ Real.pi := by
            rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
            nlinarith [h.2, Real.pi_pos]
          have hsinc_nn : 0 ≤ Real.sinc (y * Real.pi / Real.sqrt (m : ℝ)) := by
            rcases eq_or_lt_of_le hu with heq | hlt
            · rcases (abs_eq Real.pi_pos.le).mp heq with h1 | h1
              · rw [h1, Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi, zero_div]
              · rw [h1, Real.sinc_neg, Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi, zero_div]
            · exact (Real.sinc_pos hlt).le
          calc (Real.sinc (y * Real.pi / Real.sqrt (m : ℝ))) ^ (2 * m)
              ≤ (Real.exp (-((y * Real.pi / Real.sqrt (m : ℝ)) ^ 2 / 6))) ^ (2 * m) :=
                pow_le_pow_left₀ hsinc_nn (sinc_le_exp_neg_sq_div_six hu) (2 * m)
            _ = Real.exp (-(Real.pi ^ 2 / 3) * y ^ 2) := by
                rw [← Real.exp_nat_mul]
                congr 1
                rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
                have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                push_cast; field_simp [hm_ne]; ring
        · exact (Real.exp_pos _).le
  have hsq_lim : Filter.Tendsto
      (fun m : ℕ ↦ (bsplineQPENorm (l m) m (E m)) ^ 2 / Real.sqrt (3 * (m : ℝ) / Real.pi))
      Filter.atTop (nhds 1) := by
    have hdiff_bound : ∀ᶠ m in Filter.atTop,
        |(bsplineQPENorm (l m) m (E m)) ^ 2 / Real.sqrt (m : ℝ) - ∫ y : ℝ, F m y| ≤
          6 / Real.sqrt (m : ℝ) := by
      filter_upwards [hwin, Filter.eventually_ge_atTop 1] with m ⟨hlm, hElo, hEhi⟩ hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hsum_nn : 0 ≤ ∑ k ∈ bsplineQPEGrid (l m),
          (Real.sinc (((k : ℝ) - E m) * Real.pi / (m : ℝ))) ^ (2 * m) :=
        Finset.sum_nonneg fun k _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
      have hNsq : (bsplineQPENorm (l m) m (E m)) ^ 2 =
          (∑ k ∈ (bsplineQPEGrid (l m)).filter (fun k : ℤ ↦ |(k : ℝ) - E m| ≤ (m : ℝ)),
            (Real.sinc (((k : ℝ) - E m) * Real.pi / (m : ℝ))) ^ (2 * m)) +
          (∑ k ∈ (bsplineQPEGrid (l m)).filter (fun k : ℤ ↦ (m : ℝ) < |(k : ℝ) - E m|),
            (Real.sinc (((k : ℝ) - E m) * Real.pi / (m : ℝ))) ^ (2 * m)) := by
        unfold bsplineQPENorm
        rw [Real.sq_sqrt hsum_nn]
        have hpart := (Finset.sum_filter_add_sum_filter_not (bsplineQPEGrid (l m))
          (fun k : ℤ ↦ |(k : ℝ) - E m| ≤ (m : ℝ))
          (fun k : ℤ ↦ (Real.sinc (((k : ℝ) - E m) * Real.pi / (m : ℝ))) ^ (2 * m))).symm
        simpa only [not_le] using hpart
      let φ : ℝ → ℝ := fun t ↦
        if |t| ≤ (m : ℝ) then (Real.sinc (t * Real.pi / (m : ℝ))) ^ (2 * m) else 0
      have hI_eq : ∫ y : ℝ, F m y = (∫ t in (-(m : ℝ))..(m : ℝ), φ t) / Real.sqrt (m : ℝ) := by
        have hF_ind : F m = Set.indicator (Set.Ioc (-Real.sqrt (m : ℝ)) (Real.sqrt (m : ℝ)))
            (fun y : ℝ ↦ (Real.sinc (y * Real.pi / Real.sqrt (m : ℝ))) ^ (2 * m)) := by
          funext y
          simp only [F, Set.indicator, Set.mem_Ioc]
          by_cases hy : y = -Real.sqrt (m : ℝ)
          · subst hy
            have hlt_f : ¬(-Real.sqrt (m : ℝ) < -Real.sqrt (m : ℝ) ∧
                -Real.sqrt (m : ℝ) ≤ Real.sqrt (m : ℝ)) := fun h ↦ lt_irrefl _ h.1
            simp only [hlt_f, ↓reduceIte]
            split_ifs
            · have harg : -Real.sqrt (m : ℝ) * Real.pi / Real.sqrt (m : ℝ) = -Real.pi := by
                field_simp [hsqrt_pos.ne']
              rw [harg, Real.sinc_neg, Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi,
                zero_div, zero_pow (by omega)]
            · rfl
          · have hiff : (1 ≤ m ∧ |y| ≤ Real.sqrt (m : ℝ)) ↔
                (-Real.sqrt (m : ℝ) < y ∧ y ≤ Real.sqrt (m : ℝ)) := by
              rw [abs_le]
              constructor
              · intro ⟨_, h1, h2⟩
                exact ⟨lt_of_le_of_ne h1 (Ne.symm hy), h2⟩
              · intro ⟨h1, h2⟩; exact ⟨hm1, h1.le, h2⟩
            by_cases hc : -Real.sqrt (m : ℝ) < y ∧ y ≤ Real.sqrt (m : ℝ)
            · have hc' := hiff.mpr hc
              simp [hc, hc']
            · have hc' : ¬(1 ≤ m ∧ |y| ≤ Real.sqrt (m : ℝ)) := mt hiff.mp hc
              simp [hc, hc']
        rw [hF_ind, MeasureTheory.integral_indicator measurableSet_Ioc,
          ← intervalIntegral.integral_of_le (by linarith)]
        have hscale :
            (∫ y in (-Real.sqrt (m : ℝ))..(Real.sqrt (m : ℝ)),
              (Real.sinc (y * Real.pi / Real.sqrt (m : ℝ))) ^ (2 * m)) =
            (Real.sqrt (m : ℝ))⁻¹ *
              ∫ t in (-(m : ℝ))..(m : ℝ), (Real.sinc (t * Real.pi / (m : ℝ))) ^ (2 * m) := by
          have hrew : (fun y : ℝ ↦ (Real.sinc (y * Real.pi / Real.sqrt (m : ℝ))) ^ (2 * m)) =
              fun y : ℝ ↦ (Real.sinc ((Real.sqrt (m : ℝ) * y) * Real.pi / (m : ℝ))) ^ (2 * m) := by
            funext y; congr 2
            have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
            field_simp [hsqrt_pos.ne', hm_pos.ne']
            rw [hsq]
          rw [hrew, intervalIntegral.integral_comp_mul_left
            (f := fun t : ℝ ↦ (Real.sinc (t * Real.pi / (m : ℝ))) ^ (2 * m)) hsqrt_pos.ne']
          have hlo : Real.sqrt (m : ℝ) * -Real.sqrt (m : ℝ) = -(m : ℝ) := by
            rw [mul_neg, Real.mul_self_sqrt (Nat.cast_nonneg m)]
          have hhi : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg m)
          rw [hlo, hhi, smul_eq_mul]
        rw [hscale, div_eq_inv_mul]
        congr 1
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at ht
        have habs : |t| ≤ (m : ℝ) := abs_le.mpr ht
        simp only [φ, habs, ↓reduceIte]
      set A : ℤ := -((2 ^ (l m - 1) : ℕ) : ℤ) + 1
      set B : ℤ := ((2 ^ (l m - 1) : ℕ) : ℤ)
      have hcenter_eq :
          (∑ k ∈ (bsplineQPEGrid (l m)).filter (fun k : ℤ ↦ |(k : ℝ) - E m| ≤ (m : ℝ)),
            (Real.sinc (((k : ℝ) - E m) * Real.pi / (m : ℝ))) ^ (2 * m)) =
          ∑ k ∈ Finset.Icc A B, φ ((k : ℝ) - E m) := by
        have hgrid : bsplineQPEGrid (l m) = Finset.Icc A B := by
          ext k; simp only [bsplineQPEGrid, Finset.mem_Ioc, Finset.mem_Icc, A, B]; omega
        rw [hgrid, Finset.sum_filter]
      have hφ_cont : Continuous φ := by
        have hrew : φ = fun t : ℝ ↦
            (Real.sinc (min (max t (-(m : ℝ))) (m : ℝ) * Real.pi / (m : ℝ))) ^ (2 * m) := by
          funext t
          simp only [φ]
          by_cases ht : |t| ≤ (m : ℝ)
          · simp only [ht, ↓reduceIte]
            rw [max_eq_left (abs_le.mp ht).1, min_eq_left (abs_le.mp ht).2]
          · simp only [ht, ↓reduceIte]
            rcases lt_or_gt_of_ne (show t ≠ 0 by
              intro h0; subst h0; exact ht (by simp)) with hneg | hpos
            · have hlt : t < -(m : ℝ) := by
                rw [abs_of_neg hneg] at ht; linarith
              rw [max_eq_right hlt.le, min_eq_left (by linarith)]
              have : -(m : ℝ) * Real.pi / (m : ℝ) = -Real.pi := by field_simp [hm_pos.ne']
              rw [this, Real.sinc_neg, Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi,
                zero_div, zero_pow (by omega)]
            · have hgt : (m : ℝ) < t := by
                rw [abs_of_pos hpos] at ht; linarith
              rw [max_eq_left (by linarith), min_eq_right hgt.le]
              have : (m : ℝ) * Real.pi / (m : ℝ) = Real.pi := by field_simp [hm_pos.ne']
              rw [this, Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi,
                zero_div, zero_pow (by omega)]
        rw [hrew]
        exact (Real.continuous_sinc.comp
          ((((continuous_id.max continuous_const).min continuous_const).mul
            continuous_const).div_const _)).pow (2 * m)
      have hφ_nn : ∀ t, 0 ≤ φ t := fun t ↦ by
        simp only [φ]; split_ifs
        · rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
        · exact le_rfl
      have hφ_le1 : ∀ t, φ t ≤ 1 := fun t ↦ by
        simp only [φ]; split_ifs with h
        · have habs : |t * Real.pi / (m : ℝ)| ≤ Real.pi := by
            rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
            nlinarith [h, Real.pi_pos]
          have hnn_s : 0 ≤ Real.sinc (t * Real.pi / (m : ℝ)) := by
            rcases eq_or_lt_of_le habs with heq | hlt
            · rcases (abs_eq Real.pi_pos.le).mp heq with h1 | h1
              · rw [h1, Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi, zero_div]
              · rw [h1, Real.sinc_neg, Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi, zero_div]
            · exact (Real.sinc_pos hlt).le
          exact pow_le_one₀ hnn_s (Real.sinc_le_one _)
        · norm_num
      have hφ_anti : AntitoneOn φ (Set.Ici 0) := by
        intro x hx y hy hxy
        simp only [φ]
        have hx0 : 0 ≤ x := hx
        have hy0 : 0 ≤ y := hy
        by_cases hy_le : |y| ≤ (m : ℝ)
        · have hx_le : |x| ≤ (m : ℝ) := by
            rw [abs_of_nonneg hx0]; rw [abs_of_nonneg hy0] at hy_le; linarith
          simp only [hx_le, hy_le, ↓reduceIte]
          have hy_arg : y * Real.pi / (m : ℝ) ∈ Set.Icc 0 Real.pi := by
            rw [abs_of_nonneg hy0] at hy_le
            exact ⟨by positivity, by rw [div_le_iff₀ hm_pos]; nlinarith [Real.pi_pos]⟩
          have hx_arg : x * Real.pi / (m : ℝ) ∈ Set.Icc 0 Real.pi := by
            rw [abs_of_nonneg hx0] at hx_le
            exact ⟨by positivity, by rw [div_le_iff₀ hm_pos]; nlinarith [Real.pi_pos]⟩
          have hsinc_le : Real.sinc (y * Real.pi / (m : ℝ)) ≤
              Real.sinc (x * Real.pi / (m : ℝ)) :=
            sinc_antitoneOn_Icc_zero_pi hx_arg hy_arg (by gcongr)
          have hnn_y : 0 ≤ Real.sinc (y * Real.pi / (m : ℝ)) := by
            rcases eq_or_lt_of_le hy_arg.2 with heq | hlt
            · rw [heq, Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi, zero_div]
            · exact (Real.sinc_pos (by rwa [abs_of_nonneg hy_arg.1])).le
          exact pow_le_pow_left₀ hnn_y hsinc_le (2 * m)
        · simp only [hy_le, ↓reduceIte]
          split_ifs
          · rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
          · exact le_rfl
      have hφ_mono : MonotoneOn φ (Set.Iic 0) := by
        intro x hx y hy hxy
        have heven : ∀ t, φ (-t) = φ t := fun t ↦ by
          simp only [φ, abs_neg, neg_mul, neg_div, Real.sinc_neg]
        rw [← heven x, ← heven y]
        exact hφ_anti (by change 0 ≤ -y; linarith [Set.mem_Iic.mp hy])
          (by change 0 ≤ -x; linarith [Set.mem_Iic.mp hx]) (by linarith)
      have hφ_supp : ∀ t, (m : ℝ) ≤ |t| → φ t = 0 := fun t ht ↦ by
        simp only [φ]; split_ifs with h
        · have heq : |t| = (m : ℝ) := le_antisymm h ht
          rcases (abs_eq hm_pos.le).mp heq with rfl | hneg
          · have : (m : ℝ) * Real.pi / (m : ℝ) = Real.pi := by field_simp [hm_pos.ne']
            rw [this, Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi, zero_div,
              zero_pow (by omega)]
          · have : t * Real.pi / (m : ℝ) = -Real.pi := by rw [hneg]; field_simp [hm_pos.ne']
            rw [this, Real.sinc_neg, Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi,
              zero_div, zero_pow (by omega)]
        · rfl
      have hA_le : (A : ℝ) ≤ E m - (m : ℝ) := by
        simp only [A, Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_one]; linarith
      have hB_ge : E m + (m : ℝ) ≤ (B : ℝ) := by
        simpa only [B, Int.cast_natCast] using hEhi
      have hriem := unimodal_riemann_sum_sub_integral_le hm1 hφ_cont hφ_nn hφ_le1
        hφ_mono hφ_anti hφ_supp (E m) hA_le hB_ge
      have htail_bnd :
          (∑ k ∈ (bsplineQPEGrid (l m)).filter (fun k : ℤ ↦ (m : ℝ) < |(k : ℝ) - E m|),
            (Real.sinc (((k : ℝ) - E m) * Real.pi / (m : ℝ))) ^ (2 * m)) ≤ 4 := by
        refine le_trans (bsplineTailSum_le (l m) hm1 (E m)) ?_
        have hpi_ge : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.pi_gt_three.le
        have hpow_le1 : Real.pi ^ (-(2 * m : ℤ)) ≤ 1 := by
          rw [zpow_neg, show ((2 * m : ℤ) : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; rfl,
            zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ hpi_ge)
        linarith
      have htail_nn :
          0 ≤ ∑ k ∈ (bsplineQPEGrid (l m)).filter (fun k : ℤ ↦ (m : ℝ) < |(k : ℝ) - E m|),
            (Real.sinc (((k : ℝ) - E m) * Real.pi / (m : ℝ))) ^ (2 * m) :=
        Finset.sum_nonneg fun k _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
      rw [hNsq, hcenter_eq, hI_eq, ← sub_div, abs_div, abs_of_pos hsqrt_pos]
      have hnum_abs :
          |(∑ k ∈ Finset.Icc A B, φ ((k : ℝ) - E m)) +
            (∑ k ∈ (bsplineQPEGrid (l m)).filter (fun k : ℤ ↦ (m : ℝ) < |(k : ℝ) - E m|),
              (Real.sinc (((k : ℝ) - E m) * Real.pi / (m : ℝ))) ^ (2 * m)) -
            ∫ t in (-(m : ℝ))..(m : ℝ), φ t| ≤ 6 := by
        rw [show (∑ k ∈ Finset.Icc A B, φ ((k : ℝ) - E m)) +
            (∑ k ∈ (bsplineQPEGrid (l m)).filter (fun k : ℤ ↦ (m : ℝ) < |(k : ℝ) - E m|),
              (Real.sinc (((k : ℝ) - E m) * Real.pi / (m : ℝ))) ^ (2 * m)) -
            ∫ t in (-(m : ℝ))..(m : ℝ), φ t =
            ((∑ k ∈ Finset.Icc A B, φ ((k : ℝ) - E m)) - ∫ t in (-(m : ℝ))..(m : ℝ), φ t) +
            (∑ k ∈ (bsplineQPEGrid (l m)).filter (fun k : ℤ ↦ (m : ℝ) < |(k : ℝ) - E m|),
              (Real.sinc (((k : ℝ) - E m) * Real.pi / (m : ℝ))) ^ (2 * m)) by ring]
        calc _ ≤ |(∑ k ∈ Finset.Icc A B, φ ((k : ℝ) - E m)) -
                  ∫ t in (-(m : ℝ))..(m : ℝ), φ t| +
                |∑ k ∈ (bsplineQPEGrid (l m)).filter (fun k : ℤ ↦ (m : ℝ) < |(k : ℝ) - E m|),
                  (Real.sinc (((k : ℝ) - E m) * Real.pi / (m : ℝ))) ^ (2 * m)| :=
              abs_add_le _ _
          _ ≤ 2 + 4 := by rw [abs_of_nonneg htail_nn]; linarith
          _ = 6 := by norm_num
      gcongr
    have h6_zero : Filter.Tendsto (fun m : ℕ ↦ (6 : ℝ) / Real.sqrt (m : ℝ))
        Filter.atTop (nhds 0) := by
      have hsqrt_top : Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ))
          Filter.atTop Filter.atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have hinv := tendsto_inv_atTop_zero.comp hsqrt_top
      simpa [div_eq_mul_inv] using hinv.const_mul (6 : ℝ)
    have hdiff_zero : Filter.Tendsto
        (fun m : ℕ ↦ (bsplineQPENorm (l m) m (E m)) ^ 2 / Real.sqrt (m : ℝ) - ∫ y : ℝ, F m y)
        Filter.atTop (nhds 0) :=
      squeeze_zero_norm' (by
        filter_upwards [hdiff_bound] with m hm
        simpa [Real.norm_eq_abs] using hm) h6_zero
    have hNsq_sqrt : Filter.Tendsto
        (fun m : ℕ ↦ (bsplineQPENorm (l m) m (E m)) ^ 2 / Real.sqrt (m : ℝ))
        Filter.atTop (nhds (Real.sqrt (3 / Real.pi))) := by
      have h := hdiff_zero.add hI_lim
      simpa [sub_add_cancel, zero_add] using h
    have hdiv := hNsq_sqrt.div_const (Real.sqrt (3 / Real.pi))
    have hpos_c : Real.sqrt (3 / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [div_self hpos_c] at hdiv
    refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨1, fun m _ ↦ ?_⟩)
    rw [div_div, ← Real.sqrt_mul (Nat.cast_nonneg m),
      show (m : ℝ) * (3 / Real.pi) = 3 * (m : ℝ) / Real.pi by ring]
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  dsimp only [Function.comp_apply]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (show 0 ≤ bsplineQPENorm (l m) m (E m) from Real.sqrt_nonneg _)]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  norm_num

/-! ### Theorem 1 (`theroem:b_spline`) -/

/-- **Theorem 1** (`theroem:b_spline`, Section 3.2 lines 669–672 & Appendix A lines 830–838):
for every target confidence-interval width `ε ∈ (0, 1]` and tail-probability bound `δ ∈ (0, 1]`,
there exist a power-of-2 B-spline order `m = 2 ^ r` (per line 678) and ancilla count `l ≥ 1`
such that:
1. `m = O(log(1/δ))` (`(m : ℝ) ≤ 2 * Real.log (24 / δ) + 4`),
2. normalized confidence interval width `2 * m / 2 ^ l ≤ ε`,
3. for EVERY eigenphase `E ∈ [-2^{l-1} + 1, 2^{l-1}]`, `bsplineTailProb l m E ≤ δ`, and
4. `l = O(log(1/ε) + log log(1/δ))`
   (`(l : ℝ) ≤ Real.logb 2 (1 / ε) + Real.logb 2 (2 * Real.log (24 / δ) + 4) + 3`). -/
public theorem bspline_qpe_ancilla_bound {ε δ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ (r l : ℕ),
      let m : ℕ := 2 ^ r
      1 ≤ l ∧
      (m : ℝ) ≤ 2 * Real.log (24 / δ) + 4 ∧
      2 * (m : ℝ) / (2 : ℝ) ^ l ≤ ε ∧
      (∀ E ∈ Set.Icc (-((2 ^ (l - 1) : ℕ) : ℝ) + 1) ((2 ^ (l - 1) : ℕ) : ℝ),
        bsplineTailProb l m E ≤ δ) ∧
      (l : ℝ) ≤ Real.logb 2 (1 / ε) + Real.logb 2 (2 * Real.log (24 / δ) + 4) + 3 := by
  have h24δ_gt : (1 : ℝ) < 24 / δ := by rw [one_lt_div hδ.1]; linarith [hδ.2]
  have hlog_pos : 0 < Real.log (24 / δ) := Real.log_pos h24δ_gt
  set m₀ : ℕ := Nat.ceil (Real.log (24 / δ)) + 1
  have hm₀_pos : 1 ≤ m₀ := by omega
  have hm₀_ge : Real.log (24 / δ) ≤ (m₀ : ℝ) := by
    have h1 := Nat.le_ceil (Real.log (24 / δ))
    simp only [m₀, Nat.cast_add, Nat.cast_one]; linarith
  have hm₀_le : (m₀ : ℝ) ≤ Real.log (24 / δ) + 2 := by
    have h1 := (Nat.ceil_lt_add_one hlog_pos.le).le
    simp only [m₀, Nat.cast_add, Nat.cast_one]; linarith
  set r : ℕ := Nat.clog 2 m₀
  set m : ℕ := 2 ^ r
  have hm_ge_m₀ : m₀ ≤ m := Nat.le_pow_clog (by norm_num) m₀
  have hm_le_2m₀ : m ≤ 2 * m₀ := by
    rcases eq_or_ne r 0 with hr0 | hr0
    · simp only [m, hr0, pow_zero]; omega
    · have hlt : 2 ^ (r - 1) < m₀ :=
        (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
      have hpow : m = 2 * 2 ^ (r - 1) := by
        simp only [m]
        have hr1 : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr1, pow_succ']
      omega
  have hm_pos : 1 ≤ m := Nat.one_le_two_pow
  have hm_le_bound : (m : ℝ) ≤ 2 * Real.log (24 / δ) + 4 := by
    have h1 : (m : ℝ) ≤ 2 * (m₀ : ℝ) := by exact_mod_cast hm_le_2m₀
    linarith
  have h2mε_gt : (1 : ℝ) < 2 * (m : ℝ) / ε := by
    rw [one_lt_div hε.1]
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    linarith [hε.2]
  have hlogb_pos : 0 < Real.logb 2 (2 * (m : ℝ) / ε) :=
    Real.logb_pos (by norm_num) h2mε_gt
  set l : ℕ := Nat.ceil (Real.logb 2 (2 * (m : ℝ) / ε)) + 1
  refine ⟨r, l, by omega, hm_le_bound, ?_, ?_, ?_⟩
  · have hlogb_le : Real.logb 2 (2 * (m : ℝ) / ε) ≤ (l : ℝ) := by
      have h1 := Nat.le_ceil (Real.logb 2 (2 * (m : ℝ) / ε))
      simp only [l, Nat.cast_add, Nat.cast_one]; linarith
    have hpow_ge : 2 * (m : ℝ) / ε ≤ (2 : ℝ) ^ l := by
      rw [← Real.rpow_natCast]
      exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp hlogb_le
    rw [div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ hε.1).mp hpow_ge
    linarith
  · intro E hE
    have htail := (bsplineTailProb_le hm_pos hE).2
    refine le_trans htail ?_
    have hm_ge_log : Real.log (24 / δ) ≤ (m : ℝ) :=
      le_trans hm₀_ge (by exact_mod_cast hm_ge_m₀)
    have hexp_le : Real.exp (-(m : ℝ)) ≤ δ / 24 := by
      rw [Real.exp_neg, ← inv_div (24 : ℝ) δ]
      have h1 : 24 / δ ≤ Real.exp (m : ℝ) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 24 / δ)]
        exact Real.exp_le_exp.mpr hm_ge_log
      exact inv_anti₀ (by positivity) h1
    linarith
  · have hl_le : (l : ℝ) ≤ Real.logb 2 (2 * (m : ℝ) / ε) + 2 := by
      have h1 := (Nat.ceil_lt_add_one hlogb_pos.le).le
      simp only [l, Nat.cast_add, Nat.cast_one]; linarith
    have hε_pos : 0 < ε := hε.1
    have hlog_split : Real.logb 2 (2 * (m : ℝ) / ε) =
        1 + Real.logb 2 (m : ℝ) + Real.logb 2 (1 / ε) := by
      rw [show 2 * (m : ℝ) / ε = 2 * ((m : ℝ) * (1 / ε)) by ring,
        Real.logb_mul (by norm_num) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_self_eq_one (by norm_num)]
      ring
    have hlogm_le : Real.logb 2 (m : ℝ) ≤ Real.logb 2 (2 * Real.log (24 / δ) + 4) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hm_le_bound
    linarith

end Papers.arxiv_2409_07332
