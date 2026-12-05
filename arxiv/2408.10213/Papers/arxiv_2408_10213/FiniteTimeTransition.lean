module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Seung-Yeal Ha, Franca Hoffmann, Dohyeon Kim, and Wook Yoon, "Mono-cluster flocking and
uniform-in-time stability of the discrete Motsch-Tadmor model", arXiv:2408.10213,
https://arxiv.org/abs/2408.10213. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_10213/README.md. -/

public import Papers.arxiv_2408_10213.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.Compact
import Papers.arxiv_2408_10213.ContinuousWellPosedness

/-!
# Finite-Time Discrete-to-Continuous Transition for the Motsch–Tadmor Model

This module formalizes Section 3.3 (Part 1) of `arXiv:2408.10213`: forward-Euler local truncation
and global discretization errors on normed spaces, ball invariance under local Lipschitz bounds,
uniform vanishing of maximum truncation error, discrete Grönwall global error bounds, a continuous
piecewise-linear (globally Lipschitz) scalar ODE counterexample (with `C¹` trajectory `y`) when
the continuous trajectory exits the Lipschitz ball while discrete iterates stay inside, and
finite-time convergence of the discrete Motsch–Tadmor model for all initial data.

## Main declarations

- `eulerTruncationError`, `eulerGlobalError`: forward-Euler truncation and global errors.
- `euler_ball_invariant_of_lipschitz`, `euler_closedBall_invariant_of_lipschitz`: ball invariance
  of forward-Euler iterates from a local Lipschitz bound on `Metric.ball`.
- `euler_truncation_max_tendsto_zero`, `euler_truncation_max_tendsto_zero_of_lipschitz`: uniform
  vanishing of `max_{0 ≤ m ≤ ⌊T / h⌋₊} ℰ₁^h(m)` as `h → 0+`.
- `euler_global_error_le`, `euler_global_error_le_of_ball`: exponential discrete Grönwall bound on
  `ℰ₂^h(n)` when both discrete iterates and continuous grid values lie in the Lipschitz ball.
- `not_finite_transition_without_cont_in_ball`: continuous piecewise-linear (globally Lipschitz)
  scalar ODE counterexample when only discrete iterates lie in the Lipschitz ball.
- `norm_mtVectorField_sub_le`, `discreteMT_finite_time_transition`,
  `discreteMT_finite_time_transition_eps`, `discreteMT_finite_time_transition_discreteMTSol`:
  phase-space Lipschitz bound and finite-time Motsch–Tadmor convergence for arbitrary initial data.

## Source correspondence

- `main.tex` (`arXiv:2408.10213`), Section 3.3:
  `\label{eq: discrete_general}`, `\label{cor:finitetime-limit}`.

## Formalization Notes

- `\label{prop: finite_transition}` Part (2) omits continuous-trajectory
  membership `y(n h) ∈ Ω` (`not_finite_transition_without_cont_in_ball`), repaired in
  `euler_global_error_le`; `\label{cor:finitetime-limit}` holds without small `‖y₀‖`
  (`discreteMT_finite_time_transition`).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2408_10213

section GeneralEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward-Euler local truncation error `ℰ₁^h(n) = ‖f(y(n h)) - h⁻¹ • (y((n + 1) h) - y(n h))‖`. -/
noncomputable def eulerTruncationError (y : ℝ → E) (f : E → E) (h : ℝ) (n : ℕ) : ℝ :=
  ‖f (y ((n : ℝ) * h)) - h⁻¹ • (y (((n : ℝ) + 1) * h) - y ((n : ℝ) * h))‖

lemma eulerTruncationError_def (y : ℝ → E) (f : E → E) : eulerTruncationError y f = fun (h : ℝ)
    (n : ℕ) ↦ ‖f (y ((n : ℝ) * h)) - h⁻¹ • (y (((n : ℝ) + 1) * h) - y ((n : ℝ) * h))‖ := by rfl

@[simp, grind =] lemma eulerTruncationError_apply (y : ℝ → E) (f : E → E) (h : ℝ) (n : ℕ) :
    eulerTruncationError y f h n =
      ‖f (y ((n : ℝ) * h)) - h⁻¹ • (y (((n : ℝ) + 1) * h) - y ((n : ℝ) * h))‖ := by rfl

/-- Non-negativity of the forward-Euler local truncation error. -/
theorem eulerTruncationError_nonneg (y : ℝ → E) (f : E → E) (h : ℝ) (n : ℕ) :
    0 ≤ eulerTruncationError y f h n := by rw [eulerTruncationError_apply]; exact norm_nonneg _

/-- Single-step forward-Euler defect norm in terms of `eulerTruncationError` for `0 < h`. -/
theorem norm_sub_forwardEulerStep_eq_mul_eulerTruncationError (y : ℝ → E) (f : E → E)
    {h : ℝ} (hh : 0 < h) (n : ℕ) :
    ‖y (((n : ℝ) + 1) * h) - forwardEulerStep f h (y ((n : ℝ) * h))‖ =
      h * eulerTruncationError y f h n := by
  have hid : forwardEulerStep f h (y ((n : ℝ) * h)) - y (((n : ℝ) + 1) * h) =
      h • (f (y ((n : ℝ) * h)) - h⁻¹ • (y (((n : ℝ) + 1) * h) - y ((n : ℝ) * h))) := by
    rw [forwardEulerStep_apply, smul_sub, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]; abel
  rw [eulerTruncationError_apply, norm_sub_rev, hid, norm_smul, Real.norm_of_nonneg hh.le]

/-- Forward-Euler global error `ℰ₂^h(n) = ‖y(n h) - (forwardEulerStep f h)^[n] y₀‖`. -/
noncomputable def eulerGlobalError (y : ℝ → E) (f : E → E) (y₀ : E) (h : ℝ) (n : ℕ) : ℝ :=
  ‖y ((n : ℝ) * h) - (forwardEulerStep f h)^[n] y₀‖

lemma eulerGlobalError_def (y : ℝ → E) (f : E → E) (y₀ : E) : eulerGlobalError y f y₀ =
    fun (h : ℝ) (n : ℕ) ↦ ‖y ((n : ℝ) * h) - (forwardEulerStep f h)^[n] y₀‖ := by rfl

@[simp, grind =] lemma eulerGlobalError_apply (y : ℝ → E) (f : E → E) (y₀ : E) (h : ℝ) (n : ℕ) :
    eulerGlobalError y f y₀ h n = ‖y ((n : ℝ) * h) - (forwardEulerStep f h)^[n] y₀‖ := by rfl

/-- Initial value formula `ℰ₂^h(0) = ‖y(0) - y₀‖` for the forward-Euler global error. -/
theorem eulerGlobalError_zero (y : ℝ → E) (f : E → E) (y₀ : E) (h : ℝ) :
    eulerGlobalError y f y₀ h 0 = ‖y 0 - y₀‖ := by simp

/-- Non-negativity of the forward-Euler global discretization error. -/
theorem eulerGlobalError_nonneg (y : ℝ → E) (f : E → E) (y₀ : E) (h : ℝ) (n : ℕ) :
    0 ≤ eulerGlobalError y f y₀ h n := by rw [eulerGlobalError_apply]; exact norm_nonneg _

private lemma geom_sum_euler_eq {L_f h : ℝ} (hL : L_f ≠ 0) (c : ℝ) (n : ℕ) :
    h * c * ∑ l ∈ Finset.range n, (1 + L_f * h) ^ l = ((1 + L_f * h) ^ n - 1) / L_f * c := by
  have hgeom := add_sub_cancel_left 1 (L_f * h) ▸ geom_sum_mul (1 + L_f * h) n
  rw [show h * c * ∑ l ∈ Finset.range n, (1 + L_f * h) ^ l =
    (((∑ l ∈ Finset.range n, (1 + L_f * h) ^ l) * (L_f * h)) / L_f) * c by field_simp [hL], hgeom]

private lemma geom_step_eq (q c : ℝ) (k : ℕ) :
    c + (1 + q) * (c * ∑ l ∈ Finset.range k, (1 + q) ^ l) =
      c * ∑ l ∈ Finset.range (k + 1), (1 + q) ^ l := by
  have hmul : (1 + q) * ∑ l ∈ Finset.range k, (1 + q) ^ l =
      ∑ l ∈ Finset.range k, (1 + q) ^ (l + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ (pow_succ' (1 + q) l).symm
  rw [Finset.sum_range_succ', pow_zero, ← hmul]; ring

private lemma nat_mul_le_of_le_floor {m : ℕ} {T h : ℝ} (hT : 0 ≤ T) (hh : 0 < h)
    (hm : m ≤ ⌊T / h⌋₊) : (m : ℝ) * h ≤ T :=
  (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hm).trans (Nat.floor_le (div_nonneg hT hh.le)))
    hh.le).trans (div_mul_cancel₀ T hh.ne').le

/-- Open-ball invariance `(forwardEulerStep f h)^[n] y₀ ∈ Metric.ball y₀ R` for `n ≤ ⌊T / h⌋₊`
when `f` is `L_f`-Lipschitz on `Metric.ball y₀ R` and the geometric growth envelope is `< R`. -/
theorem euler_ball_invariant_of_lipschitz {f : E → E} {y₀ : E} {R L_f h T : ℝ}
    (hL : 0 < L_f) (hh : 0 < h)
    (hf : ∀ y₁ ∈ Metric.ball y₀ R, ∀ y₂ ∈ Metric.ball y₀ R, ‖f y₂ - f y₁‖ ≤ L_f * ‖y₂ - y₁‖)
    (hR : ((1 + L_f * h) ^ ⌊T / h⌋₊ - 1) / L_f * ‖f y₀‖ < R) :
    ∀ n ≤ ⌊T / h⌋₊, ‖(forwardEulerStep f h)^[n] y₀ - y₀‖ < R := by
  have hq_ge : 1 ≤ 1 + L_f * h := by nlinarith [mul_pos hL hh]
  have hR_pos : 0 < R := (mul_nonneg (div_nonneg (sub_nonneg.mpr (one_le_pow₀ hq_ge)) hL.le)
    (norm_nonneg _)).trans_lt hR
  have henv_lt : ∀ k ≤ ⌊T / h⌋₊, h * ‖f y₀‖ * (∑ l ∈ Finset.range k, (1 + L_f * h) ^ l) < R :=
    fun k hk ↦ (geom_sum_euler_eq hL.ne' ‖f y₀‖ k).symm ▸ (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_right (pow_le_pow_right₀ hq_ge hk) 1) hL.le)
      (norm_nonneg _)).trans_lt hR
  have hind : ∀ n ≤ ⌊T / h⌋₊, ‖(forwardEulerStep f h)^[n] y₀ - y₀‖ ≤
      h * ‖f y₀‖ * ∑ l ∈ Finset.range n, (1 + L_f * h) ^ l := by
    intro n; induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hk_succ; have hk := Nat.le_of_succ_le hk_succ
      set y_k : E := (forwardEulerStep f h)^[k] y₀
      have hyk_mem : y_k ∈ Metric.ball y₀ R :=
        Metric.mem_ball.mpr ((dist_eq_norm y_k y₀).trans_lt ((ih hk).trans_lt (henv_lt k hk)))
      have hfk : ‖f y_k‖ ≤ L_f * ‖y_k - y₀‖ + ‖f y₀‖ := by
        simpa only [sub_add_cancel] using (norm_add_le (f y_k - f y₀) (f y₀)).trans
          (add_le_add (hf y₀ (Metric.mem_ball_self hR_pos) y_k hyk_mem) le_rfl)
      rw [Function.iterate_succ_apply', forwardEulerStep_apply,
        show y_k + h • f y_k - y₀ = (y_k - y₀) + h • f y_k by abel]
      have hsmul : ‖h • f y_k‖ = h * ‖f y_k‖ := by rw [norm_smul, Real.norm_of_nonneg hh.le]
      have h1 : ‖(y_k - y₀) + h • f y_k‖ ≤ h * ‖f y₀‖ + (1 + L_f * h) * ‖y_k - y₀‖ := by
        nlinarith [norm_add_le (y_k - y₀) (h • f y_k)]
      exact h1.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih hk) (by linarith))).trans_eq
        (geom_step_eq (L_f * h) (h * ‖f y₀‖) k))
  exact fun n hn ↦ (hind n hn).trans_lt (henv_lt n hn)

/-- Closed-ball corollary `‖(forwardEulerStep f h)^[n] y₀ - y₀‖ ≤ R` for `n ≤ ⌊T / h⌋₊`. -/
theorem euler_closedBall_invariant_of_lipschitz {f : E → E} {y₀ : E} {R L_f h T : ℝ}
    (hL : 0 < L_f) (hh : 0 < h)
    (hf : ∀ y₁ ∈ Metric.ball y₀ R, ∀ y₂ ∈ Metric.ball y₀ R, ‖f y₂ - f y₁‖ ≤ L_f * ‖y₂ - y₁‖)
    (hR : ((1 + L_f * h) ^ ⌊T / h⌋₊ - 1) / L_f * ‖f y₀‖ < R) :
    ∀ n ≤ ⌊T / h⌋₊, ‖(forwardEulerStep f h)^[n] y₀ - y₀‖ ≤ R :=
  fun n hn ↦ (euler_ball_invariant_of_lipschitz hL hh hf hR n hn).le

/-- Uniform vanishing `max_{0 ≤ m ≤ ⌊T / h⌋₊} ℰ₁^h(m) → 0` as `h → 0+` along any solution `y` of
`y' = f(y)` on `[0, T + δ]` (`0 ≤ T`, `0 < δ`) with `t ↦ f(y(t))` continuous on `[0, T + δ]`. -/
theorem euler_truncation_max_tendsto_zero [CompleteSpace E] {y : ℝ → E} {f : E → E} {T δ : ℝ}
    (hT : 0 ≤ T) (hδ : 0 < δ)
    (hy : ∀ t ∈ Set.Icc 0 (T + δ), HasDerivWithinAt y (f (y t)) (Set.Ici 0) t)
    (hfy : ContinuousOn (fun t ↦ f (y t)) (Set.Icc 0 (T + δ))) :
    Tendsto (fun h : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
      fun m : Fin (⌊T / h⌋₊ + 1) ↦ eulerTruncationError y f h m.1) (𝓝[>] 0) (𝓝 0) := by
  have hy_cont : ContinuousOn y (Set.Icc 0 (T + δ)) :=
    fun t ht ↦ (hy t ht).continuousWithinAt.mono Icc_subset_Ici_self
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hfy) (ε / 2) (half_pos hε)
  refine ⟨min δ η, lt_min hδ hη, fun h hh_pos hh_dist ↦ ?_⟩
  rw [Set.mem_Ioi] at hh_pos; rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hh_dist
  have hS_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      fun m : Fin (⌊T / h⌋₊ + 1) ↦ eulerTruncationError y f h m.1 :=
    (eulerTruncationError_nonneg y f h 0).trans (Finset.le_sup'
      (fun m : Fin (⌊T / h⌋₊ + 1) ↦ eulerTruncationError y f h m.1) (Finset.mem_univ 0))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hS_nn]
  refine (Finset.sup'_le _ _ fun m _ ↦ ?_).trans_lt (half_lt_self hε)
  set a : ℝ := (m.1 : ℝ) * h; set b : ℝ := ((m.1 : ℝ) + 1) * h
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hba : b - a = h := by dsimp [a, b]; ring
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg m.1) hh_pos.le
  have haT : a ≤ T := nat_mul_le_of_le_floor hT hh_pos (Nat.lt_succ_iff.mp m.2)
  have hsub : Set.Icc a b ⊆ Set.Icc 0 (T + δ) := fun τ hτ ↦ ⟨ha0.trans hτ.1,
    hτ.2.trans (by dsimp [b, a] at *; linarith [hh_dist.trans_le (min_le_left δ η)])⟩
  have hint_fy : IntervalIntegrable (fun τ ↦ f (y τ)) volume a b :=
    (Set.uIcc_of_le hab ▸ hfy.mono hsub).intervalIntegrable
  have hftc : ∫ τ in a..b, f (y τ) = y b - y a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hy_cont.mono hsub)
      (fun τ hτ ↦ (hy τ (hsub ⟨hτ.1.le, hτ.2.le⟩)).hasDerivAt (Ici_mem_nhds (ha0.trans_lt hτ.1)))
      hint_fy
  have hrep : f (y a) - h⁻¹ • (y b - y a) = h⁻¹ • ∫ τ in a..b, (f (y a) - f (y τ)) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_fy,
      intervalIntegral.integral_const, hba, hftc]
    nth_rw 2 [smul_sub]; rw [smul_smul, inv_mul_cancel₀ hh_pos.ne', one_smul]
  have hint_le : ‖∫ τ in a..b, (f (y a) - f (y τ))‖ ≤ (ε / 2) * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le hab] at hτ
    have hlt := hη_uc a (hsub ⟨le_rfl, hab⟩) τ (hsub ⟨hτ.1.le, hτ.2⟩) (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.1.le)]
      linarith [hτ.2, hba, hh_dist.trans_le (min_le_right δ η)])
    rw [dist_eq_norm] at hlt; exact hlt.le
  rw [eulerTruncationError_apply]; change ‖f (y a) - h⁻¹ • (y b - y a)‖ ≤ ε / 2
  rw [hrep, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hh_pos).le]
  exact (mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hh_pos).le).trans_eq
    (by rw [hba, abs_of_pos hh_pos]; field_simp [hh_pos.ne'])

/-- Specialization of `euler_truncation_max_tendsto_zero` when `f` is `L_f`-Lipschitz on
`Metric.ball y₀ R` and `y(t) ∈ Metric.ball y₀ R` on `[0, T + δ]`. -/
theorem euler_truncation_max_tendsto_zero_of_lipschitz [CompleteSpace E]
    {y : ℝ → E} {f : E → E} {y₀ : E} {R L_f T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ)
    (hf : ∀ y₁ ∈ Metric.ball y₀ R, ∀ y₂ ∈ Metric.ball y₀ R, ‖f y₂ - f y₁‖ ≤ L_f * ‖y₂ - y₁‖)
    (hy : ∀ t ∈ Set.Icc 0 (T + δ), HasDerivWithinAt y (f (y t)) (Set.Ici 0) t)
    (hy_ball : ∀ t ∈ Set.Icc 0 (T + δ), y t ∈ Metric.ball y₀ R) :
    Tendsto (fun h : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
      fun m : Fin (⌊T / h⌋₊ + 1) ↦ eulerTruncationError y f h m.1) (𝓝[>] 0) (𝓝 0) := by
  refine euler_truncation_max_tendsto_zero hT hδ hy fun t ht ↦ Metric.continuousWithinAt_iff.mpr ?_
  intro ε hε; set K : ℝ := max L_f 0 + 1
  have hK_pos : 0 < K := by dsimp [K]; linarith [le_max_right L_f 0]
  obtain ⟨η, hη, hη_y⟩ := Metric.continuousWithinAt_iff.mp
    ((hy t ht).continuousWithinAt.mono Icc_subset_Ici_self) (ε / K) (div_pos hε hK_pos)
  refine ⟨η, hη, fun s hs hdist ↦ ?_⟩
  have hys := hη_y hs hdist; rw [dist_eq_norm] at hys ⊢
  exact ((hf (y t) (hy_ball t ht) (y s) (hy_ball s hs)).trans (mul_le_mul_of_nonneg_right
    ((le_max_left L_f 0).trans (by dsimp [K]; linarith)) (norm_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_left hys hK_pos).trans_eq (mul_div_cancel₀ ε hK_pos.ne'))

private lemma euler_global_error_le_of_mem {y : ℝ → E} {f : E → E} {y₀ : E} {S : Set E}
    {L_f h T : ℝ} (hL : 0 < L_f) (hh : 0 < h) (hy₀ : y 0 = y₀)
    (hf : ∀ y₁ ∈ S, ∀ y₂ ∈ S, ‖f y₂ - f y₁‖ ≤ L_f * ‖y₂ - y₁‖)
    (hdisc : ∀ m ≤ ⌊T / h⌋₊, (forwardEulerStep f h)^[m] y₀ ∈ S)
    (hcont : ∀ m ≤ ⌊T / h⌋₊, y ((m : ℝ) * h) ∈ S) :
    ∀ n ≤ ⌊T / h⌋₊, eulerGlobalError y f y₀ h n ≤
      ((Finset.univ.sup' Finset.univ_nonempty
        fun m : Fin (⌊T / h⌋₊ + 1) ↦ eulerTruncationError y f h m.1) / L_f) *
        (Real.exp (L_f * (n : ℝ) * h) - 1) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun m : Fin (⌊T / h⌋₊ + 1) ↦ eulerTruncationError y f h m.1
  have hM_nn : 0 ≤ M := (eulerTruncationError_nonneg y f h 0).trans (Finset.le_sup'
    (fun m : Fin (⌊T / h⌋₊ + 1) ↦ eulerTruncationError y f h m.1) (Finset.mem_univ 0))
  have hq_nn : 0 ≤ 1 + L_f * h := by nlinarith [mul_pos hL hh]
  have hind : ∀ n ≤ ⌊T / h⌋₊,
      eulerGlobalError y f y₀ h n ≤ h * M * ∑ l ∈ Finset.range n, (1 + L_f * h) ^ l := by
    intro n; induction n with
    | zero => intro _; simp [hy₀]
    | succ k ih =>
      intro hk_succ; have hk := Nat.le_of_succ_le hk_succ
      set u_k : E := y ((k : ℝ) * h); set v_k : E := (forwardEulerStep f h)^[k] y₀
      have htrunc : ‖y (((k : ℝ) + 1) * h) - forwardEulerStep f h u_k‖ ≤ h * M :=
        (norm_sub_forwardEulerStep_eq_mul_eulerTruncationError y f hh k).trans_le
          (mul_le_mul_of_nonneg_left (Finset.le_sup'
            (fun m : Fin (⌊T / h⌋₊ + 1) ↦ eulerTruncationError y f h m.1)
            (Finset.mem_univ ⟨k, Nat.lt_succ_of_le hk⟩)) hh.le)
      have hstab : ‖forwardEulerStep f h u_k - forwardEulerStep f h v_k‖ ≤
          (1 + L_f * h) * eulerGlobalError y f y₀ h k := by
        rw [show forwardEulerStep f h u_k - forwardEulerStep f h v_k =
            (u_k - v_k) + h • (f u_k - f v_k) by simp only [forwardEulerStep_apply, smul_sub]; abel,
          eulerGlobalError_apply]
        have hsmul : ‖h • (f u_k - f v_k)‖ = h * ‖f u_k - f v_k‖ := by
          rw [norm_smul, Real.norm_of_nonneg hh.le]
        nlinarith [norm_add_le (u_k - v_k) (h • (f u_k - f v_k)),
          mul_le_mul_of_nonneg_left (hf v_k (hdisc k hk) u_k (hcont k hk)) hh.le]
      rw [eulerGlobalError_apply, Nat.cast_add, Nat.cast_one,
        show y (((k : ℝ) + 1) * h) - (forwardEulerStep f h)^[k + 1] y₀ =
          (y (((k : ℝ) + 1) * h) - forwardEulerStep f h u_k) +
            (forwardEulerStep f h u_k - forwardEulerStep f h v_k) by
          rw [Function.iterate_succ_apply']; abel]
      exact (norm_add_le _ _).trans ((add_le_add htrunc hstab).trans
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih hk) hq_nn)).trans_eq
          (geom_step_eq (L_f * h) (h * M) k)))
  intro n hn
  have h1 := (geom_sum_euler_eq hL.ne' M n) ▸ hind n hn
  have hbase : 1 + L_f * h ≤ Real.exp (L_f * h) := by linarith [Real.add_one_le_exp (L_f * h)]
  have hpow_exp : (1 + L_f * h) ^ n ≤ Real.exp (L_f * (n : ℝ) * h) :=
    (pow_le_pow_left₀ hq_nn hbase n).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
  exact (h1.trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hpow_exp 1) (div_nonneg hM_nn hL.le))

/-- Exponential discrete Grönwall bound on `eulerGlobalError` on `Metric.closedBall y₀ R`. -/
theorem euler_global_error_le {y : ℝ → E} {f : E → E} {y₀ : E} {R L_f h T : ℝ}
    (hL : 0 < L_f) (hh : 0 < h) (hy₀ : y 0 = y₀)
    (hf : ∀ y₁ ∈ Metric.closedBall y₀ R, ∀ y₂ ∈ Metric.closedBall y₀ R,
      ‖f y₂ - f y₁‖ ≤ L_f * ‖y₂ - y₁‖)
    (hdisc : ∀ m ≤ ⌊T / h⌋₊, (forwardEulerStep f h)^[m] y₀ ∈ Metric.closedBall y₀ R)
    (hcont : ∀ m ≤ ⌊T / h⌋₊, y ((m : ℝ) * h) ∈ Metric.closedBall y₀ R) :
    ∀ n ≤ ⌊T / h⌋₊, eulerGlobalError y f y₀ h n ≤
      ((Finset.univ.sup' Finset.univ_nonempty
        fun m : Fin (⌊T / h⌋₊ + 1) ↦ eulerTruncationError y f h m.1) / L_f) *
        (Real.exp (L_f * (n : ℝ) * h) - 1) :=
  euler_global_error_le_of_mem hL hh hy₀ hf hdisc hcont

/-- Open-ball companion to `euler_global_error_le` on `Metric.ball y₀ R`. -/
theorem euler_global_error_le_of_ball {y : ℝ → E} {f : E → E} {y₀ : E} {R L_f h T : ℝ}
    (hL : 0 < L_f) (hh : 0 < h) (hy₀ : y 0 = y₀)
    (hf : ∀ y₁ ∈ Metric.ball y₀ R, ∀ y₂ ∈ Metric.ball y₀ R, ‖f y₂ - f y₁‖ ≤ L_f * ‖y₂ - y₁‖)
    (hdisc : ∀ m ≤ ⌊T / h⌋₊, (forwardEulerStep f h)^[m] y₀ ∈ Metric.ball y₀ R)
    (hcont : ∀ m ≤ ⌊T / h⌋₊, y ((m : ℝ) * h) ∈ Metric.ball y₀ R) :
    ∀ n ≤ ⌊T / h⌋₊, eulerGlobalError y f y₀ h n ≤
      ((Finset.univ.sup' Finset.univ_nonempty
        fun m : Fin (⌊T / h⌋₊ + 1) ↦ eulerTruncationError y f h m.1) / L_f) *
        (Real.exp (L_f * (n : ℝ) * h) - 1) :=
  euler_global_error_le_of_mem hL hh hy₀ hf hdisc hcont

end GeneralEuler

private noncomputable def ceT1 : ℝ := 999 / 1000
private noncomputable def ceF1 : ℝ := Real.exp (4 * ceT1)
private noncomputable def ceY1 : ℝ := (ceF1 - 1) / 4
private def ceB : ℝ := 10000
private noncomputable def ceY2 : ℝ := ceY1 + (ceF1 / ceB) * (Real.exp (ceB * (1 - ceT1)) - 1)
private noncomputable def ceSlope : ℝ := ceF1 * Real.exp (ceB * (1 - ceT1))
private noncomputable def ceVecField (u : ℝ) : ℝ :=
  if u ≤ ceY1 then 1 + 4 * u else if u ≤ ceY2 then ceF1 + ceB * (u - ceY1) else ceSlope
private noncomputable def ceTraj (t : ℝ) : ℝ :=
  if t ≤ ceT1 then (Real.exp (4 * t) - 1) / 4
  else if t ≤ 1 then ceY1 + (ceF1 / ceB) * (Real.exp (ceB * (t - ceT1)) - 1)
  else ceY2 + ceSlope * (t - 1)

private lemma ce_bounds :
    (39 : ℝ) < ceF1 ∧ (13 / 2 : ℝ) < ceY1 ∧ ceY1 < ceY2 ∧ 0 < ceSlope := by
  have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hf1 : (39 : ℝ) < ceF1 := by
    dsimp [ceF1]; rw [show 4 * ceT1 = 1 + 1 + 1 + 996 / 1000 by norm_num [ceT1],
      Real.exp_add, Real.exp_add, Real.exp_add]
    have h2 : (27 / 10 : ℝ) ^ 2 < Real.exp 1 * Real.exp 1 := by nlinarith
    have h3 : (27 / 10 : ℝ) ^ 3 < Real.exp 1 * Real.exp 1 * Real.exp 1 := by nlinarith
    nlinarith [Real.add_one_le_exp (996 / 1000 : ℝ)]
  have hexp10 : 1 < Real.exp (ceB * (1 - ceT1)) := Real.one_lt_exp_iff.mpr (by norm_num [ceB, ceT1])
  have hf1_pos : 0 < ceF1 := by linarith
  refine ⟨hf1, by dsimp [ceY1]; linarith, ?_, mul_pos hf1_pos (Real.exp_pos _)⟩
  dsimp [ceY2]
  linarith [mul_pos (div_pos hf1_pos (show (0 : ℝ) < ceB by norm_num [ceB])) (sub_pos.mpr hexp10)]

private lemma hasDerivAt_ite_of_mem (g₁ g₂ d : ℝ → ℝ) {a c t : ℝ} (hac : a ≤ c) (ht : a ≤ t)
    (heq : g₁ c = g₂ c) (hd₁ : ∀ s, a ≤ s → s ≤ c → HasDerivAt g₁ (d s) s)
    (hd₂ : ∀ s, c ≤ s → HasDerivAt g₂ (d s) s) :
    HasDerivAt (fun s ↦ if s ≤ c then g₁ s else g₂ s) (d t) t := by
  rcases lt_trichotomy t c with hlt | rfl | hgt
  · refine (hd₁ t ht hlt.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs
      using ite_eq_left_iff.mpr fun hns ↦ absurd (Set.mem_Iio.mp hs).le hns
  · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
    refine HasDerivWithinAt.union ((hd₁ t hac le_rfl).hasDerivWithinAt.congr
      (fun s hs ↦ ite_eq_left_iff.mpr fun hns ↦ absurd (Set.mem_Iic.mp hs) hns)
      (ite_eq_left_iff.mpr fun hns ↦ absurd le_rfl hns))
      ((hd₂ t le_rfl).hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [heq]))
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hlt
    · simp [heq]
    · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle hlt.not_ge
  · refine (hd₂ t hgt.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
      using ite_eq_right_iff.mpr fun hle ↦ absurd hle (Set.mem_Ioi.mp hs).not_ge

private lemma ceVecField_of_Icc {u : ℝ} (hu₁ : ceY1 ≤ u) (hu₂ : u ≤ ceY2) :
    ceVecField u = ceF1 + ceB * (u - ceY1) := by
  rcases eq_or_lt_of_le hu₁ with rfl | hgt
  · rw [ceVecField, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; dsimp [ceY1]; ring
  · rw [ceVecField, ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge,
      ite_eq_left_iff.mpr fun h ↦ absurd hu₂ h]

private lemma ceVecField_of_ge {u : ℝ} (hu : ceY2 ≤ u) : ceVecField u = ceSlope := by
  have hy12 := ce_bounds.2.2.1
  rcases eq_or_lt_of_le hu with rfl | hgt
  · rw [ceVecField_of_Icc hy12.le le_rfl]; dsimp [ceY2, ceSlope]
    field_simp [show ceB ≠ 0 by norm_num [ceB]]; ring
  · rw [ceVecField, ite_eq_right_iff.mpr fun h ↦ absurd h (hy12.trans hgt).not_ge,
      ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge]

private lemma ceTraj_of_Icc {r : ℝ} (hr₁ : ceT1 ≤ r) (hr₂ : r ≤ 1) :
    ceTraj r = ceY1 + (ceF1 / ceB) * (Real.exp (ceB * (r - ceT1)) - 1) := by
  rcases eq_or_lt_of_le hr₁ with rfl | hgt
  · rw [ceTraj, ceY1, ceF1]; norm_num [ceT1]
  · simp [ceTraj, hgt.not_ge, hr₂]

private lemma ceTraj_of_ge_one {r : ℝ} (hr : 1 ≤ r) : ceTraj r = ceY2 + ceSlope * (r - 1) := by
  rcases eq_or_lt_of_le hr with rfl | hgt
  · rw [ceTraj_of_Icc (by norm_num [ceT1]) le_rfl, ceY2]; ring
  · simp [ceTraj, show ¬ r ≤ ceT1 by linarith [show ceT1 < 1 by norm_num [ceT1]], hgt.not_ge]

private lemma ceTraj_hasDerivAt (t : ℝ) : HasDerivAt ceTraj (ceVecField (ceTraj t)) t := by
  have hslope_pos := ce_bounds.2.2.2; have hf1_pos : 0 < ceF1 := Real.exp_pos _
  let d : ℝ → ℝ := fun s ↦ ceVecField (ceTraj s)
  let e₁ : ℝ → ℝ := fun s ↦ (Real.exp (4 * s) - 1) / 4
  let e₂ : ℝ → ℝ := fun s ↦ ceY1 + (ceF1 / ceB) * (Real.exp (ceB * (s - ceT1)) - 1)
  let g₃ : ℝ → ℝ := fun s ↦ ceY2 + ceSlope * (s - 1)
  let g₂ : ℝ → ℝ := fun s ↦ if s ≤ 1 then e₂ s else g₃ s
  have hd_exp1 : ∀ s, HasDerivAt e₁ (Real.exp (4 * s)) s := fun s ↦
    (((((hasDerivAt_id' s).const_mul 4).exp).sub_const 1).div_const 4).congr_deriv (by ring)
  have hd_exp2 : ∀ s, HasDerivAt e₂ (ceF1 * Real.exp (ceB * (s - ceT1))) s := fun s ↦
    ((((hasDerivAt_id' s).sub_const ceT1).const_mul ceB).congr_deriv (by ring)
      |>.exp.sub_const 1 |>.const_mul (ceF1 / ceB) |>.const_add ceY1).congr_deriv
        (by field_simp [show ceB ≠ 0 by norm_num [ceB]])
  have hd_lin3 : ∀ s, HasDerivAt g₃ ceSlope s := fun s ↦
    (((hasDerivAt_id' s).sub_const 1).const_mul ceSlope).const_add ceY2 |>.congr_deriv (by ring)
  have hg₂_deriv : ∀ s, ceT1 ≤ s → HasDerivAt g₂ (d s) s := fun s hs ↦ by
    refine hasDerivAt_ite_of_mem e₂ g₃ d (by norm_num [ceT1]) hs (by dsimp [e₂, g₃, ceY2]; ring)
      (fun r hr₁ hr₂ ↦ ?_) (fun r hr₁ ↦ ?_)
    · have hval := ceTraj_of_Icc hr₁ hr₂
      have hB_nn : (0 : ℝ) ≤ ceB := by norm_num [ceB]
      have hy_ge : ceY1 ≤ ceTraj r := by
        rw [hval]; nlinarith [Real.one_le_exp (mul_nonneg hB_nn (sub_nonneg.mpr hr₁)),
          div_nonneg hf1_pos.le hB_nn]
      have hy_le : ceTraj r ≤ ceY2 := by
        rw [hval]; dsimp [ceY2]
        nlinarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by linarith : r - ceT1 ≤ 1 - ceT1) hB_nn), div_nonneg hf1_pos.le hB_nn]
      rw [show d r = ceF1 * Real.exp (ceB * (r - ceT1)) by
        dsimp [d]; rw [ceVecField_of_Icc hy_ge hy_le, hval]
        field_simp [show ceB ≠ 0 by norm_num [ceB]]; ring]
      exact hd_exp2 r
    · rw [show d r = ceSlope from ceVecField_of_ge (by rw [ceTraj_of_ge_one hr₁]; nlinarith)]
      exact hd_lin3 r
  refine hasDerivAt_ite_of_mem e₁ g₂ d (min_le_right t ceT1) (min_le_left t ceT1)
    (by simp [e₁, g₂, e₂, show ceT1 ≤ 1 by norm_num [ceT1], ceY1, ceF1])
    (fun r _ hr₂ ↦ ?_) hg₂_deriv
  have hval : ceTraj r = e₁ r := by simp [ceTraj, e₁, hr₂]
  have hy_le : ceTraj r ≤ ceY1 := by
    rw [hval]; dsimp [e₁, ceY1, ceF1]
    linarith [Real.exp_le_exp.mpr (by linarith : 4 * r ≤ 4 * ceT1)]
  rw [show d r = Real.exp (4 * r) by
    dsimp [d]; rw [ceVecField, ite_eq_left_iff.mpr fun h ↦ absurd hy_le h, hval]; dsimp [e₁]; ring]
  exact hd_exp1 r

/-- Counterexample showing that the global forward-Euler error bound fails when `f` is
`L_f`-Lipschitz on `Metric.closedBall y₀ R` and every discrete iterate for `n ≤ ⌊T / h⌋₊` lies in
`Metric.ball y₀ R`, if the continuous trajectory `y(n h)` leaves the Lipschitz ball. -/
theorem not_finite_transition_without_cont_in_ball :
    ∃ (f : ℝ → ℝ) (y : ℝ → ℝ) (y₀ R L_f T h : ℝ),
      0 < R ∧ 0 < L_f ∧ 0 < h ∧ 0 < T ∧ y 0 = y₀ ∧ (∀ t, HasDerivAt y (f (y t)) t) ∧
      (∀ y₁ ∈ Metric.closedBall y₀ R, ∀ y₂ ∈ Metric.closedBall y₀ R,
        ‖f y₂ - f y₁‖ ≤ L_f * ‖y₂ - y₁‖) ∧
      (∀ n ≤ ⌊T / h⌋₊, ‖(forwardEulerStep f h)^[n] y₀ - y₀‖ < R) ∧
      ∃ n ≤ ⌊T / h⌋₊, ((Finset.univ.sup' Finset.univ_nonempty fun m : Fin (⌊T / h⌋₊ + 1) ↦
        eulerTruncationError y f h m.1) / L_f) *
        (Real.exp (L_f * (n : ℝ) * h) - 1) < eulerGlobalError y f y₀ h n := by
  obtain ⟨_, hy1_gt, _, hslope_pos⟩ := ce_bounds
  have hfloor : ⌊(2 : ℝ) / (1 : ℝ)⌋₊ = 2 := by norm_num
  have hf0 : ceVecField 0 = 1 := by
    rw [ceVecField, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : (0 : ℝ) ≤ ceY1) h]; ring
  have hf1 : ceVecField 1 = 5 := by
    rw [ceVecField, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : (1 : ℝ) ≤ ceY1) h]; ring
  have hy0 : ceTraj 0 = 0 := by simp [ceTraj, show (0 : ℝ) ≤ ceT1 by norm_num [ceT1]]
  refine ⟨ceVecField, ceTraj, 0, 13 / 2, 4, 2, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, hy0, ceTraj_hasDerivAt, ?_, ?_, ?_⟩
  · intro u₁ hu₁ u₂ hu₂
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hu₁ hu₂
    rw [ceVecField, ite_eq_left_iff.mpr fun h ↦
        absurd ((le_abs_self u₂).trans (hu₂.trans hy1_gt.le)) h,
      ceVecField, ite_eq_left_iff.mpr fun h ↦
        absurd ((le_abs_self u₁).trans (hu₁.trans hy1_gt.le)) h,
      show (1 + 4 * u₂) - (1 + 4 * u₁) = 4 * (u₂ - u₁) by ring, norm_mul,
      Real.norm_of_nonneg (by norm_num)]
  · rw [hfloor]; intro n hn; interval_cases n
    · norm_num
    · simp [forwardEulerStep_apply, hf0]; norm_num
    · simp [Function.iterate_succ_apply', forwardEulerStep_apply, hf0, hf1]; norm_num
  · refine ⟨2, by rw [hfloor], ?_⟩
    have hz2 : (forwardEulerStep ceVecField 1)^[2] (0 : ℝ) = 6 := by
      simp [Function.iterate_succ_apply', forwardEulerStep_apply, hf0, hf1]; norm_num
    have hy1 : ceTraj 1 = ceY2 := by rw [ceTraj_of_ge_one le_rfl]; ring
    have hy2 : ceTraj 2 = ceY2 + ceSlope := by
      rw [ceTraj_of_ge_one (by norm_num : (1 : ℝ) ≤ 2)]; ring
    have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun m : Fin (⌊(2 : ℝ) / 1⌋₊ + 1) ↦
        eulerTruncationError ceTraj ceVecField 1 m.1) ≤ ceY2 - 1 := by
      refine Finset.sup'_le _ _ fun m _ ↦ ?_
      rcases eq_or_lt_of_le (Nat.zero_le m.1) with hm0 | hm_pos
      · rw [← hm0, eulerTruncationError_apply]
        simp only [Nat.cast_zero, zero_mul, zero_add, one_mul, inv_one, one_smul, hy0, hy1, hf0,
          sub_zero, Real.norm_eq_abs, abs_sub_comm, abs_of_pos (by linarith : 0 < ceY2 - 1), le_rfl]
      · have hm1 : (1 : ℝ) ≤ (m.1 : ℝ) := Nat.one_le_cast.mpr hm_pos
        rw [eulerTruncationError_apply, mul_one, mul_one, inv_one, one_smul,
          ceTraj_of_ge_one hm1, ceTraj_of_ge_one (by linarith : (1 : ℝ) ≤ (m.1 : ℝ) + 1),
          ceVecField_of_ge (by nlinarith),
          show ceSlope - (ceY2 + ceSlope * ((m.1 : ℝ) + 1 - 1) -
            (ceY2 + ceSlope * ((m.1 : ℝ) - 1))) = 0 by ring, norm_zero]; linarith
    have hglob : eulerGlobalError ceTraj ceVecField 0 1 2 = ceY2 + ceSlope - 6 := by
      rw [eulerGlobalError_apply, Nat.cast_ofNat, mul_one, hy2, hz2, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    have hexp8_pos : 0 < Real.exp (4 * (2 : ℝ) * 1) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
    have hrhs_le : ((Finset.univ.sup' Finset.univ_nonempty fun m : Fin (⌊(2 : ℝ) / 1⌋₊ + 1) ↦
        eulerTruncationError ceTraj ceVecField 1 m.1) / 4) *
        (Real.exp (4 * (2 : ℝ) * 1) - 1) ≤ ((ceY2 - 1) / 4) * Real.exp 8 :=
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsup_le (by norm_num))
        hexp8_pos.le).trans (by
          rw [show (4 : ℝ) * 2 * 1 = 8 by norm_num]
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have hexp8_lt : Real.exp 8 < 6561 := by
      have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      rw [show Real.exp 8 = (Real.exp 1) ^ 8 by simp [← Real.exp_nat_mul]]
      linarith [pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num : 8 ≠ 0),
        show ((3 : ℝ) ^ 8) = 6561 by norm_num]
    have hceY2_lt : ceY2 - 1 < ceF1 / 4 + (ceF1 / 10000) * Real.exp (ceB * (1 - ceT1)) := by
      dsimp [ceY2, ceY1, ceB]; linarith [Real.exp_pos (4 * ceT1)]
    have hf1_pos : 0 < ceF1 := Real.exp_pos _
    have h1 := mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right hceY2_lt (by norm_num : (0 : ℝ) < 4)) (Real.exp_pos 8)
    have h2 : (ceF1 / 16) * Real.exp 8 ≤ (ceF1 / 16) * Real.exp (ceB * (1 - ceT1)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num [ceB, ceT1])) (by positivity)
    have h3 := mul_lt_mul_of_pos_left hexp8_lt
      (show 0 < ceF1 * Real.exp (ceB * (1 - ceT1)) / 40000 by positivity)
    rw [hglob]; dsimp [ceSlope] at *; linarith

private lemma mtPhase_proj_norm_le {N d : ℕ} (u : MTPhaseSpace N d) :
    ‖u.fst‖ ≤ ‖u‖ ∧ ‖u.snd‖ ≤ ‖u‖ :=
  ⟨le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _))
    (norm_nonneg u),
   le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _))
    (norm_nonneg u)⟩

private lemma mtPhase_toLp_norm_le {N d : ℕ} (A B : ParticleEnsemble N d) :
    ‖(WithLp.toLp 2 (A, B) : MTPhaseSpace N d)‖ ≤ ‖A‖ + ‖B‖ :=
  le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖A‖ ^ 2 + ‖B‖ ^ 2 ≤ _
                     nlinarith [norm_nonneg A, norm_nonneg B])
    (add_nonneg (norm_nonneg A) (norm_nonneg B))

private lemma norm_particleEnsemble_le {N d : ℕ} (Z : ParticleEnsemble N d) {B : ℝ}
    (hB : 0 ≤ B) (hZ : ∀ i : Fin N, ‖Z i‖ ≤ B) : ‖Z‖ ≤ √(N : ℝ) * B := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hB)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hZ i) 2).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

private lemma mtPhase_sub_norm_lt {N d : ℕ} {X₀ V₀ X' V' : ParticleEnsemble N d} {M₀ T : ℝ}
    (hM₀ : 0 ≤ M₀) (hT : 0 ≤ T) (hV₀ : ∀ i, ‖V₀ i‖ ≤ M₀) (hV' : ∀ i, ‖V' i‖ ≤ M₀)
    (hX' : ∀ i, ‖X' i - X₀ i‖ ≤ M₀ * (T + 1)) :
    ‖(WithLp.toLp 2 (X' - X₀, V' - V₀) : MTPhaseSpace N d)‖ < √(N : ℝ) * M₀ * (T + 3) + 1 := by
  linarith [norm_particleEnsemble_le (X' - X₀) (by positivity) hX',
    norm_particleEnsemble_le V' hM₀ hV', norm_particleEnsemble_le V₀ hM₀ hV₀,
    mtPhase_toLp_norm_le (X' - X₀) (V' - V₀), norm_sub_le V' V₀]

/-- Local Lipschitz estimate for `mtVectorField a κ` on `Metric.closedBall y₀ R` (`0 ≤ R`). -/
theorem norm_mtVectorField_sub_le {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ κ R : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) {y₀ z₁ z₂ : MTPhaseSpace N d} (hR : 0 ≤ R)
    (hz₂ : z₂ ∈ Metric.closedBall y₀ R) :
    ‖mtVectorField a κ z₁ - mtVectorField a κ z₂‖ ≤
      (1 + √(N : ℝ) * (2 * |κ| + 4 * |κ| * (N : ℝ) * phiLip c₁ c₂ Lₐ N * (R + ‖y₀‖))) *
        ‖z₁ - z₂‖ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz₂
  have hz₂_snd : ‖z₂.snd‖ ≤ R + ‖y₀‖ := by
    simpa only [WithLp.sub_snd, sub_add_cancel] using (norm_add_le (z₂ - y₀).snd y₀.snd).trans
      ((add_le_add (mtPhase_proj_norm_le (z₂ - y₀)).2 (mtPhase_proj_norm_le y₀).2).trans
        (add_le_add hz₂ le_rfl))
  have hrhs := norm_mtVelRHS_sub_le (κ := κ) ha (add_nonneg hR (norm_nonneg y₀)) hz₂_snd
    (X₁ := z₁.fst) (X₂ := z₂.fst) (V₁ := z₁.snd)
  have hphi_nn : 0 ≤ phiLip c₁ c₂ Lₐ N := (phiLip_pos ha.c₁_pos ha.c₂_pos ha.Lₐ_pos).le
  change ‖(WithLp.toLp 2 (z₁.snd - z₂.snd,
    mtVelRHS a κ z₁.fst z₁.snd - mtVelRHS a κ z₂.fst z₂.snd) : MTPhaseSpace N d)‖ ≤ _
  refine (mtPhase_toLp_norm_le _ _).trans ((add_le_add (mtPhase_proj_norm_le (z₁ - z₂)).2
    (hrhs.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (mtPhase_proj_norm_le (z₁ - z₂)).2 (by positivity))
      (mul_le_mul_of_nonneg_left (mtPhase_proj_norm_le (z₁ - z₂)).1 (by positivity)))
      (Real.sqrt_nonneg _)))).trans_eq (by ring))

/-- Finite-time discrete-to-continuous transition for the Motsch–Tadmor model: for any continuous
solution `(X, V)` and family of discrete solutions `(X_h h, V_h h)` sharing `(X(0), V(0))` for small
`h > 0`, `max_{0 ≤ n ≤ ⌊T / h⌋₊} (‖X_h h n - X(n h)‖ + ‖V_h h n - V(n h)‖) → 0` as `h → 0+`. -/
theorem discreteMT_finite_time_transition {N d : ℕ} {a : ℝ → ℝ} {c₁ c₂ Lₐ κ T : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 ≤ κ) (hT : 0 ≤ T)
    {X V : ℝ → ParticleEnsemble N d} (hcont : IsContinuousMTSol a κ X V)
    {X_h V_h : ℝ → ℕ → ParticleEnsemble N d}
    (hdisc : ∀ᶠ h in 𝓝[>] 0,
      IsDiscreteMTSol a κ h (X_h h) (V_h h) ∧ X_h h 0 = X 0 ∧ V_h h 0 = V 0) :
    Tendsto (fun h : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun n : Fin (⌊T / h⌋₊ + 1) ↦
      ‖X_h h n.1 - X ((n.1 : ℝ) * h)‖ + ‖V_h h n.1 - V ((n.1 : ℝ) * h)‖) (𝓝[>] 0) (𝓝 0) := by
  by_cases hN0 : N = 0
  · subst hN0
    convert (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (0 : ℝ))) with h
    have h0 : ∀ n : Fin (⌊T / h⌋₊ + 1),
        ‖X_h h n.1 - X ((n.1 : ℝ) * h)‖ + ‖V_h h n.1 - V ((n.1 : ℝ) * h)‖ = 0 := fun n ↦ by
      simp [Subsingleton.elim (X_h h n.1) (X ((n.1 : ℝ) * h)),
        Subsingleton.elim (V_h h n.1) (V ((n.1 : ℝ) * h))]
    simp [h0]
  · have : NeZero N := ⟨hN0⟩
    have ha_pos : ∀ r, 0 ≤ r → 0 < a r := fun r hr ↦ ha.c₁_pos.trans_le (ha.bounds r hr).1
    let y₀ : MTPhaseSpace N d := WithLp.toLp 2 (X 0, V 0)
    let y : ℝ → MTPhaseSpace N d := fun t ↦ WithLp.toLp 2 (X t, V t)
    let f : MTPhaseSpace N d → MTPhaseSpace N d := mtVectorField a κ
    set M₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖V 0 j‖)
    have hM₀_nn : 0 ≤ M₀ :=
      (norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖V 0 j‖) (Finset.mem_univ (0 : Fin N)))
    have hV0_hull := continuousMT_norm_vel_le hcont ha_pos hκ 0 le_rfl
    set R : ℝ := √(N : ℝ) * M₀ * (T + 3) + 1; have hR_pos : 0 < R := by positivity
    set L_f : ℝ :=
      1 + √(N : ℝ) * (2 * |κ| + 4 * |κ| * (N : ℝ) * phiLip c₁ c₂ Lₐ N * (R + ‖y₀‖))
    have hphi_nn : 0 ≤ phiLip c₁ c₂ Lₐ N := (phiLip_pos ha.c₁_pos ha.c₂_pos ha.Lₐ_pos).le
    have hL_pos : 0 < L_f := by dsimp [L_f]; positivity
    have hlip_closed : ∀ z₁ ∈ Metric.closedBall y₀ R, ∀ z₂ ∈ Metric.closedBall y₀ R,
        ‖f z₂ - f z₁‖ ≤ L_f * ‖z₂ - z₁‖ :=
      fun z₁ hz₁ _ _ ↦ norm_mtVectorField_sub_le ha hR_pos.le hz₁
    have hy_ball : ∀ t ∈ Set.Icc 0 (T + 1), y t ∈ Metric.ball y₀ R := fun t ht ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      refine mtPhase_sub_norm_lt hM₀_nn hT hV0_hull
        (continuousMT_norm_vel_le hcont ha_pos hκ t ht.1) fun i ↦ ?_
      change ‖X t i - X 0 i‖ ≤ M₀ * (T + 1)
      rw [← intervalIntegral_vel_eq_sub hcont le_rfl ht.1 i]
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := M₀)
        fun τ hτ ↦ continuousMT_norm_vel_le hcont ha_pos hκ τ (Set.uIoc_of_le ht.1 ▸ hτ).1.le i
      rw [sub_zero, abs_of_nonneg ht.1] at hint
      exact hint.trans (mul_le_mul_of_nonneg_left ht.2 hM₀_nn)
    have htend_e1 := euler_truncation_max_tendsto_zero_of_lipschitz hT zero_lt_one
      (fun z₁ hz₁ z₂ hz₂ ↦ hlip_closed z₁ (Metric.ball_subset_closedBall hz₁)
        z₂ (Metric.ball_subset_closedBall hz₂))
      (fun t ht ↦ (isContinuousMTSol_iff_phaseSpace.mp hcont) t ht.1) hy_ball
    let E₁ : ℝ → ℝ := fun h ↦ Finset.univ.sup' Finset.univ_nonempty
      fun m : Fin (⌊T / h⌋₊ + 1) ↦ eulerTruncationError y f h m.1
    have htend_upper :
        Tendsto (fun h : ℝ ↦ 2 * ((E₁ h / L_f) * (Real.exp (L_f * T) - 1))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_div, zero_mul, mul_zero] using
        ((htend_e1.div_const L_f).mul_const (Real.exp (L_f * T) - 1)).const_mul 2
    have hev_small : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h * κ ≤ 1 := by
      rcases hκ.eq_or_lt with rfl | hκ_pos
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with h hh using ⟨hh.1, by simp⟩
      · filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hκ_pos)] with h hh using
          ⟨hh.1, (mul_le_mul_of_nonneg_right hh.2.le hκ_pos.le).trans
            (by rw [one_div_mul_cancel hκ_pos.ne'])⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper
      (eventually_nhdsWithin_of_forall fun h _ ↦ (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans
        (Finset.le_sup' (fun n : Fin (⌊T / h⌋₊ + 1) ↦
          ‖X_h h n.1 - X ((n.1 : ℝ) * h)‖ + ‖V_h h n.1 - V ((n.1 : ℝ) * h)‖) (Finset.mem_univ 0)))
      ?_
    filter_upwards [hdisc, hev_small] with h ⟨hsol_h, hX0_h, hV0_h⟩ ⟨hh_pos, hhκ_le1⟩
    have hdisc_eq : ∀ m : ℕ,
        (forwardEulerStep f h)^[m] y₀ = WithLp.toLp 2 (X_h h m, V_h h m) := fun m ↦ by
      have heq := (hsol_h.eq_discreteMTSol m).symm; rwa [hX0_h, hV0_h, discreteMTSol_def] at heq
    have hdisc_ball : ∀ m ≤ ⌊T / h⌋₊,
        (forwardEulerStep f h)^[m] y₀ ∈ Metric.closedBall y₀ R := fun m hm ↦ by
      rw [hdisc_eq m, Metric.mem_closedBall, dist_eq_norm]
      have hVm_hull : ∀ k : ℕ, ∀ i : Fin N, ‖V_h h k i‖ ≤ M₀ := fun k i ↦ by
        simpa only [hV0_h] using hsol_h.norm_vel_le ha_pos (mul_nonneg hh_pos.le hκ) hhκ_le1 k i
      have hmh_le := nat_mul_le_of_le_floor hT hh_pos hm
      refine (mtPhase_sub_norm_lt hM₀_nn hT hV0_hull (hVm_hull m) fun i ↦ ?_).le
      change ‖X_h h m i - X 0 i‖ ≤ M₀ * (T + 1)
      rw [hsol_h.pos_eq_add_sum m i, hX0_h, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hh_pos.le]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun k _ ↦ hVm_hull k i)) hh_pos.le).trans ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; nlinarith
    have hcont_ball : ∀ m ≤ ⌊T / h⌋₊, y ((m : ℝ) * h) ∈ Metric.closedBall y₀ R := fun m hm ↦
      Metric.ball_subset_closedBall (hy_ball ((m : ℝ) * h)
        ⟨mul_nonneg (Nat.cast_nonneg m) hh_pos.le,
          (nat_mul_le_of_le_floor hT hh_pos hm).trans (by linarith)⟩)
    have hglob := euler_global_error_le hL_pos hh_pos (by simp [y, y₀]) hlip_closed
      hdisc_ball hcont_ball
    refine Finset.sup'_le _ _ fun n _ ↦ ?_
    have hn : n.1 ≤ ⌊T / h⌋₊ := Nat.lt_succ_iff.mp n.2
    have hnh_le := nat_mul_le_of_le_floor hT hh_pos hn
    have hE1_nn : 0 ≤ E₁ h := (eulerTruncationError_nonneg y f h 0).trans (Finset.le_sup'
      (fun m : Fin (⌊T / h⌋₊ + 1) ↦ eulerTruncationError y f h m.1) (Finset.mem_univ 0))
    have hglob_n : eulerGlobalError y f y₀ h n.1 ≤ (E₁ h / L_f) * (Real.exp (L_f * T) - 1) :=
      (hglob n.1 hn).trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith)) 1) (div_nonneg hE1_nn hL_pos.le))
    let diff_n : MTPhaseSpace N d := y ((n.1 : ℝ) * h) - WithLp.toLp 2 (X_h h n.1, V_h h n.1)
    have hglob_eq : eulerGlobalError y f y₀ h n.1 = ‖diff_n‖ := by
      rw [eulerGlobalError_apply, hdisc_eq n.1]
    have hfst :=
      (norm_sub_rev (X_h h n.1) (X ((n.1 : ℝ) * h))).trans_le (mtPhase_proj_norm_le diff_n).1
    have hsnd :=
      (norm_sub_rev (V_h h n.1) (V ((n.1 : ℝ) * h))).trans_le (mtPhase_proj_norm_le diff_n).2
    linarith

/-- Quantitative `ε`-`h₀` formulation of `discreteMT_finite_time_transition`. -/
theorem discreteMT_finite_time_transition_eps {N d : ℕ} {a : ℝ → ℝ} {c₁ c₂ Lₐ κ T : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 ≤ κ) (hT : 0 ≤ T)
    {X V : ℝ → ParticleEnsemble N d} (hcont : IsContinuousMTSol a κ X V)
    {X_h V_h : ℝ → ℕ → ParticleEnsemble N d}
    (hdisc : ∀ᶠ h in 𝓝[>] 0,
      IsDiscreteMTSol a κ h (X_h h) (V_h h) ∧ X_h h 0 = X 0 ∧ V_h h 0 = V 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ > 0, ∀ h ∈ Set.Ioo 0 h₀, ∀ n ≤ ⌊T / h⌋₊,
      ‖X_h h n - X ((n : ℝ) * h)‖ + ‖V_h h n - V ((n : ℝ) * h)‖ < ε := by
  have htend := (tendsto_order.mp (discreteMT_finite_time_transition ha hκ hT hcont hdisc)).2 ε hε
  obtain ⟨h₀, hh₀_pos, hh₀⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp htend)
  refine ⟨h₀, hh₀_pos, fun h hh n hn ↦ ?_⟩
  have hsup := hh₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hh.1]; exact hh.2)
    (Set.mem_Ioi.mpr hh.1)
  rw [Finset.sup'_lt_iff] at hsup
  exact hsup ⟨n, Nat.lt_succ_of_le hn⟩ (Finset.mem_univ _)

/-- Specialization of `discreteMT_finite_time_transition` to `discreteMTSol a κ h (X 0) (V 0)`. -/
theorem discreteMT_finite_time_transition_discreteMTSol {N d : ℕ} {a : ℝ → ℝ} {c₁ c₂ Lₐ κ T : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 ≤ κ) (hT : 0 ≤ T)
    {X V : ℝ → ParticleEnsemble N d} (hcont : IsContinuousMTSol a κ X V) :
    Tendsto (fun h : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun n : Fin (⌊T / h⌋₊ + 1) ↦
      ‖(discreteMTSol a κ h (X 0) (V 0) n.1).fst - X ((n.1 : ℝ) * h)‖ +
        ‖(discreteMTSol a κ h (X 0) (V 0) n.1).snd - V ((n.1 : ℝ) * h)‖) (𝓝[>] 0) (𝓝 0) :=
  discreteMT_finite_time_transition ha hκ hT hcont
    (X_h := fun h n ↦ (discreteMTSol a κ h (X 0) (V 0) n).fst)
    (V_h := fun h n ↦ (discreteMTSol a κ h (X 0) (V 0) n).snd)
    (eventually_nhdsWithin_of_forall fun h _ ↦
      ⟨isDiscreteMTSol_discreteMTSol a κ h (X 0) (V 0), rfl, rfl⟩)

end Papers.arxiv_2408_10213
