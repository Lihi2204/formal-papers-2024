module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenia Franco, Juan J. L. Velázquez, "A
   stochastic version of the Hopfield-Ninio kinetic proofreading model", arXiv:2405.10580,
   https://arxiv.org/abs/2405.10580v1, DOI: https://doi.org/10.1137/24m1664861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Inhomogeneous Kinetic Proofreading Model (`arXiv:2405.10580`, Section 9)

Formalization of the ODE, explicit Volterra solution, response probability bounds, empirical
measure, and critical unbinding time from Section 9 (`\label{sec:different rates}`,
`main.tex` lines 1490–1541) of Eugenia Franco and Juan J. L.
Velázquez, *A stochastic version of the Hopfield-Ninio kinetic proofreading model*: the
state-dependent KPR ODE system, Lemma 9.1 together
with its integrability erratum counterexample, monotonicity and boundary limits of `G_N` (Lemma
9.2), the empirical measure `inhomogEmpiricalMeasure`, and existence, uniqueness, and homogeneous
specialization of the critical time `inhomogCriticalTime`.

## Main declarations

- **Inhomogeneous KPR ODE and Lemma 9.1**:
  `Papers.arxiv_2405_10580.IsInhomogKprOdeSol`, `Papers.arxiv_2405_10580.inhomogKprState`,
  `Papers.arxiv_2405_10580.inhomogKprResponse`,
  `Papers.arxiv_2405_10580.isInhomogKprOdeSol_inhomogKpr`,
  `Papers.arxiv_2405_10580.eq_inhomogKprState_of_isInhomogKprOdeSol`,
  `Papers.arxiv_2405_10580.eq_inhomogKprResponse_of_isInhomogKprOdeSol`,
  `Papers.arxiv_2405_10580.inhomogProbRaw`,
  `Papers.arxiv_2405_10580.tendsto_response_and_integral_of_isInhomogKprOdeSol`,
  `Papers.arxiv_2405_10580.not_integrableOn_inhomogKprResponse_and_integral_ne`.
- **Response probabilities and Lemma 9.2**:
  `Papers.arxiv_2405_10580.inhomogProb`, `Papers.arxiv_2405_10580.inhomogMultiProb`,
  `Papers.arxiv_2405_10580.inhomogProb_eq_inhomogProbRaw`,
  `Papers.arxiv_2405_10580.inhomogProb_nonneg`, `Papers.arxiv_2405_10580.inhomogProb_pos`,
  `Papers.arxiv_2405_10580.inhomogProb_le_one`,
  `Papers.arxiv_2405_10580.inhomogProb_lt_one`,
  `Papers.arxiv_2405_10580.continuousOn_inhomogProb`,
  `Papers.arxiv_2405_10580.strictMonoOn_inhomogProb`,
  `Papers.arxiv_2405_10580.monotoneOn_inhomogProb`,
  `Papers.arxiv_2405_10580.inhomogProb_zero`,
  `Papers.arxiv_2405_10580.tendsto_inhomogProb_atTop`.
- **Empirical measures and inhomogeneous critical time**:
  `Papers.arxiv_2405_10580.inhomogEmpiricalMeasure`,
  `Papers.arxiv_2405_10580.inhomogEmpiricalMeasure_apply`,
  `Papers.arxiv_2405_10580.inhomogEmpiricalMeasure_Iio_eq_zero`,
  `Papers.arxiv_2405_10580.isProbabilityMeasure_inhomogEmpiricalMeasure`,
  `Papers.arxiv_2405_10580.integral_inhomogEmpiricalMeasure`,
  `Papers.arxiv_2405_10580.existsUnique_inhomogProb_eq_inv_of_one_lt`,
  `Papers.arxiv_2405_10580.inhomogCriticalTime`,
  `Papers.arxiv_2405_10580.inhomogCriticalTime_pos`,
  `Papers.arxiv_2405_10580.mul_inhomogProb_inhomogCriticalTime_eq_one`,
  `Papers.arxiv_2405_10580.inhomogCriticalTime_unique`,
  `Papers.arxiv_2405_10580.inhomogCriticalTime_const`.

## Source correspondence

- `main.tex`, Section 9 (`\label{sec:different rates}`,
  lines 1490–1541), covering `\label{ODE kpr overline t different coefficients}`, Lemma 9.2, and
  `\label{critical tau different rates}`.

## Formalization Notes

- In Lemma 9.1 (`\label{lem:solution ODE different rates}`, line 1511), the displayed formula writes
  `\int_0^\infty R(t) dt` instead of `\lim_{t \to \infty} R(t) = \int_0^\infty R'(t) dt`; since
  `R(t)` converges to a positive limit, `R` is not integrable on `(0, \infty)`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace Papers.arxiv_2405_10580

/-! ### Section 1: Inhomogeneous KPR ODE and Response Probability -/

/-- Solution predicate for the inhomogeneous kinetic proofreading ODE system with `N ≥ 1`
phosphorylation states, phosphorylation rates `φ`, and unbinding times `τ`. -/
def IsInhomogKprOdeSol (N : ℕ) (hN : 1 ≤ N) (φ τ : ℕ → ℝ)
    (n : ℝ → Fin N → ℝ) (R : ℝ → ℝ) : Prop :=
  n 0 = Pi.single ⟨0, hN⟩ 1 ∧
  R 0 = 0 ∧
  (∀ t : ℝ, HasDerivAt (fun s ↦ n s ⟨0, hN⟩) (-(φ 0 + (τ 0)⁻¹) * n t ⟨0, hN⟩) t) ∧
  (∀ t : ℝ, ∀ k : Fin N, ∀ hk : 0 < k.1,
    HasDerivAt (fun s ↦ n s k)
      (φ (k.1 - 1) * n t ⟨k.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk Nat.one_pos) k.2.le⟩ -
        (φ k.1 + (τ k.1)⁻¹) * n t k) t) ∧
  (∀ t : ℝ, HasDerivAt R (φ (N - 1) * n t ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) t)

/-- Definitional unfolding of `IsInhomogKprOdeSol`. -/
theorem isInhomogKprOdeSol_def (N : ℕ) (hN : 1 ≤ N) (φ τ : ℕ → ℝ)
    (n : ℝ → Fin N → ℝ) (R : ℝ → ℝ) :
    IsInhomogKprOdeSol N hN φ τ n R =
      (n 0 = Pi.single ⟨0, hN⟩ 1 ∧
      R 0 = 0 ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ n s ⟨0, hN⟩) (-(φ 0 + (τ 0)⁻¹) * n t ⟨0, hN⟩) t) ∧
      (∀ t : ℝ, ∀ k : Fin N, ∀ hk : 0 < k.1,
        HasDerivAt (fun s ↦ n s k)
          (φ (k.1 - 1) *
              n t ⟨k.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk Nat.one_pos) k.2.le⟩ -
            (φ k.1 + (τ k.1)⁻¹) * n t k) t) ∧
      (∀ t : ℝ, HasDerivAt R (φ (N - 1) * n t ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) t)) :=
  rfl

/-- Explicit Volterra state occupancy function `n_k(t)` for the inhomogeneous KPR ODE. -/
noncomputable def inhomogKprState (φ τ : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => Real.exp (-(φ 0 + (τ 0)⁻¹) * t)
  | k + 1, t =>
      φ k * ∫ s in (0 : ℝ)..t,
        Real.exp (-(φ (k + 1) + (τ (k + 1))⁻¹) * (t - s)) * inhomogKprState φ τ k s

/-- Evaluation of `inhomogKprState` at index `0`. -/
theorem inhomogKprState_zero (φ τ : ℕ → ℝ) (t : ℝ) :
    inhomogKprState φ τ 0 t = Real.exp (-(φ 0 + (τ 0)⁻¹) * t) :=
  rfl

/-- Recursive Volterra representation of `inhomogKprState` at `k + 1`. -/
theorem inhomogKprState_succ (φ τ : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    inhomogKprState φ τ (k + 1) t =
      φ k * ∫ s in (0 : ℝ)..t,
        Real.exp (-(φ (k + 1) + (τ (k + 1))⁻¹) * (t - s)) * inhomogKprState φ τ k s :=
  rfl

@[simp, grind =]
theorem inhomogKprState_eval_zero_zero (φ τ : ℕ → ℝ) :
    inhomogKprState φ τ 0 0 = 1 := by
  simp [inhomogKprState_zero]

@[simp, grind =]
theorem inhomogKprState_eval_succ_zero (φ τ : ℕ → ℝ) (k : ℕ) :
    inhomogKprState φ τ (k + 1) 0 = 0 := by
  simp [inhomogKprState_succ]

/-- Explicit response probability function `R(t)` for the inhomogeneous KPR ODE with `N`
phosphorylation states. -/
noncomputable def inhomogKprResponse (N : ℕ) (φ τ : ℕ → ℝ) (t : ℝ) : ℝ :=
  φ (N - 1) * ∫ s in (0 : ℝ)..t, inhomogKprState φ τ (N - 1) s

/-- Definitional unfolding of `inhomogKprResponse`. -/
theorem inhomogKprResponse_def (N : ℕ) (φ τ : ℕ → ℝ) (t : ℝ) :
    inhomogKprResponse N φ τ t =
      φ (N - 1) * ∫ s in (0 : ℝ)..t, inhomogKprState φ τ (N - 1) s :=
  rfl

@[simp, grind =]
theorem inhomogKprResponse_zero (N : ℕ) (φ τ : ℕ → ℝ) :
    inhomogKprResponse N φ τ 0 = 0 := by
  simp [inhomogKprResponse_def]

private lemma inhomogKprState_succ_eq_mul_integral (φ τ : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    inhomogKprState φ τ (k + 1) t =
      φ k * Real.exp (-(φ (k + 1) + (τ (k + 1))⁻¹) * t) *
        ∫ s in (0 : ℝ)..t,
          Real.exp ((φ (k + 1) + (τ (k + 1))⁻¹) * s) * inhomogKprState φ τ k s := by
  rw [inhomogKprState_succ]
  have hfac : ∀ s : ℝ,
      Real.exp (-(φ (k + 1) + (τ (k + 1))⁻¹) * (t - s)) * inhomogKprState φ τ k s =
        Real.exp (-(φ (k + 1) + (τ (k + 1))⁻¹) * t) *
          (Real.exp ((φ (k + 1) + (τ (k + 1))⁻¹) * s) * inhomogKprState φ τ k s) := by
    intro s
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hfac, intervalIntegral.integral_const_mul]
  ring

private lemma continuous_and_hasDerivAt_inhomogKprState (φ τ : ℕ → ℝ) :
    ∀ k : ℕ, Continuous (inhomogKprState φ τ k) ∧
      (k = 0 → ∀ t : ℝ, HasDerivAt (inhomogKprState φ τ 0)
        (-(φ 0 + (τ 0)⁻¹) * inhomogKprState φ τ 0 t) t) ∧
      (∀ m : ℕ, k = m + 1 → ∀ t : ℝ, HasDerivAt (inhomogKprState φ τ (m + 1))
        (φ m * inhomogKprState φ τ m t -
          (φ (m + 1) + (τ (m + 1))⁻¹) * inhomogKprState φ τ (m + 1) t) t)
  | 0 => by
    refine ⟨?_, ?_, fun _ h ↦ (Nat.succ_ne_zero _ h.symm).elim⟩
    · rw [show inhomogKprState φ τ 0 = fun t ↦ Real.exp (-(φ 0 + (τ 0)⁻¹) * t) from rfl]
      fun_prop
    · intro _ t
      have hlin : HasDerivAt (fun s ↦ -(φ 0 + (τ 0)⁻¹) * s) (-(φ 0 + (τ 0)⁻¹)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(φ 0 + (τ 0)⁻¹))
      rw [show inhomogKprState φ τ 0 = fun s ↦ Real.exp (-(φ 0 + (τ 0)⁻¹) * s) from rfl]
      refine hlin.exp.congr_deriv ?_
      dsimp only
      ring
  | k + 1 => by
    obtain ⟨hk_cont, _, _⟩ := continuous_and_hasDerivAt_inhomogKprState φ τ k
    set a : ℝ := φ (k + 1) + (τ (k + 1))⁻¹
    let g : ℝ → ℝ := fun s ↦ Real.exp (a * s) * inhomogKprState φ τ k s
    have hg_cont : Continuous g := by fun_prop
    let I : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
    have hI_deriv : ∀ t : ℝ, HasDerivAt I (g t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 t)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t))
        hg_cont.continuousAt
    have h_eq : inhomogKprState φ τ (k + 1) = fun t ↦ φ k * Real.exp (-a * t) * I t := by
      ext t
      exact inhomogKprState_succ_eq_mul_integral φ τ k t
    have h_deriv : ∀ t : ℝ, HasDerivAt (inhomogKprState φ τ (k + 1))
        (φ k * inhomogKprState φ τ k t - a * inhomogKprState φ τ (k + 1) t) t := by
      intro t
      rw [h_eq]
      have hexp : HasDerivAt (fun s ↦ φ k * Real.exp (-a * s))
          (φ k * (-a * Real.exp (-a * t))) t := by
        have h1 : HasDerivAt (fun s ↦ -a * s) (-a) t := by
          simpa using (hasDerivAt_id t).const_mul (-a)
        simpa [mul_comm] using h1.exp.const_mul (φ k)
      have hprod := hexp.mul (hI_deriv t)
      refine hprod.congr_deriv ?_
      have hcancel : Real.exp (-a * t) * Real.exp (a * t) = 1 := by
        rw [← Real.exp_add]
        simp
      dsimp only [g]
      calc
        φ k * (-a * Real.exp (-a * t)) * I t +
            φ k * Real.exp (-a * t) * (Real.exp (a * t) * inhomogKprState φ τ k t)
          = φ k * (Real.exp (-a * t) * Real.exp (a * t)) * inhomogKprState φ τ k t -
              a * (φ k * Real.exp (-a * t) * I t) := by ring
        _ = φ k * inhomogKprState φ τ k t - a * (φ k * Real.exp (-a * t) * I t) := by
              rw [hcancel, mul_one]
    have hcont : Continuous (inhomogKprState φ τ (k + 1)) :=
      continuous_iff_continuousAt.mpr fun t ↦ (h_deriv t).continuousAt
    refine ⟨hcont, fun h ↦ (Nat.succ_ne_zero k h).elim, fun m hm t ↦ ?_⟩
    cases Nat.succ.inj hm
    exact h_deriv t

/-- Continuity of `inhomogKprState φ τ k` on `ℝ`. -/
theorem continuous_inhomogKprState (φ τ : ℕ → ℝ) (k : ℕ) :
    Continuous (inhomogKprState φ τ k) :=
  (continuous_and_hasDerivAt_inhomogKprState φ τ k).1

/-- Derivative of `inhomogKprState φ τ 0`. -/
theorem hasDerivAt_inhomogKprState_zero (φ τ : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (inhomogKprState φ τ 0)
      (-(φ 0 + (τ 0)⁻¹) * inhomogKprState φ τ 0 t) t :=
  (continuous_and_hasDerivAt_inhomogKprState φ τ 0).2.1 rfl t

/-- Derivative of `inhomogKprState φ τ (k + 1)`. -/
theorem hasDerivAt_inhomogKprState_succ (φ τ : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (inhomogKprState φ τ (k + 1))
      (φ k * inhomogKprState φ τ k t -
        (φ (k + 1) + (τ (k + 1))⁻¹) * inhomogKprState φ τ (k + 1) t) t :=
  (continuous_and_hasDerivAt_inhomogKprState φ τ (k + 1)).2.2 k rfl t

/-- Derivative of `inhomogKprResponse N φ τ`. -/
theorem hasDerivAt_inhomogKprResponse (N : ℕ) (φ τ : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (inhomogKprResponse N φ τ)
      (φ (N - 1) * inhomogKprState φ τ (N - 1) t) t := by
  have hc := continuous_inhomogKprState φ τ (N - 1)
  have hI : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, inhomogKprState φ τ (N - 1) s)
      (inhomogKprState φ τ (N - 1) t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter volume (𝓝 t))
      hc.continuousAt
  rw [show inhomogKprResponse N φ τ =
      fun u ↦ φ (N - 1) * ∫ s in (0 : ℝ)..u, inhomogKprState φ τ (N - 1) s from rfl]
  exact hI.const_mul (φ (N - 1))

/-- The explicit Volterra functions `(inhomogKprState, inhomogKprResponse)` solve the
inhomogeneous KPR ODE system. -/
theorem isInhomogKprOdeSol_inhomogKpr (N : ℕ) (hN : 1 ≤ N) (φ τ : ℕ → ℝ) :
    IsInhomogKprOdeSol N hN φ τ
      (fun t k ↦ inhomogKprState φ τ k.1 t) (inhomogKprResponse N φ τ) := by
  refine ⟨?_, inhomogKprResponse_zero N φ τ, ?_, ?_, ?_⟩
  · ext ⟨k, hk⟩
    cases k with
    | zero =>
      rw [Pi.single_apply]
      simp
    | succ m =>
      rw [Pi.single_apply]
      simp [inhomogKprState_eval_succ_zero]
  · intro t
    exact hasDerivAt_inhomogKprState_zero φ τ t
  · intro t k hk
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hderiv := hasDerivAt_inhomogKprState_succ φ τ m t
    have hfun : (fun s ↦ inhomogKprState φ τ k.1 s) = inhomogKprState φ τ (m + 1) := by
      ext s
      rw [hm]
    rw [hfun]
    refine hderiv.congr_deriv ?_
    simp [hm]
  · intro t
    exact hasDerivAt_inhomogKprResponse N φ τ t

private lemma eq_inhomogKprState_of_isInhomogKprOdeSol_aux {N : ℕ} {hN : 1 ≤ N} {φ τ : ℕ → ℝ}
    {n : ℝ → Fin N → ℝ} {R : ℝ → ℝ} (hsol : IsInhomogKprOdeSol N hN φ τ n R) :
    ∀ k : ℕ, ∀ hk : k < N, ∀ t : ℝ, n t ⟨k, hk⟩ = inhomogKprState φ τ k t
  | 0, hk, t => by
    set a0 : ℝ := φ 0 + (τ 0)⁻¹
    let u : ℝ → ℝ := fun s ↦ Real.exp (a0 * s) * n s ⟨0, hk⟩
    have hu : ∀ s : ℝ, HasDerivAt u 0 s := by
      intro s
      have hexp : HasDerivAt (fun x ↦ Real.exp (a0 * x)) (a0 * Real.exp (a0 * s)) s := by
        have h1 : HasDerivAt (fun x ↦ a0 * x) a0 s := by
          simpa using (hasDerivAt_id s).const_mul a0
        simpa [mul_comm] using h1.exp
      have hn0 : HasDerivAt (fun x ↦ n x ⟨0, hk⟩) (-a0 * n s ⟨0, hk⟩) s :=
        hsol.2.2.1 s
      refine (hexp.mul hn0).congr_deriv ?_
      ring
    have hu0 : u 0 = 1 := by
      dsimp [u]
      rw [mul_zero, Real.exp_zero, one_mul, hsol.1, Pi.single_apply]
      simp
    have hconst : ∀ s : ℝ, u s = 1 :=
      fun s ↦ is_const_of_deriv_eq_zero (fun x ↦ (hu x).differentiableAt)
        (fun x ↦ (hu x).deriv) s 0 |>.trans hu0
    have h1 := hconst t
    dsimp [u] at h1
    rw [inhomogKprState_zero]
    calc
      n t ⟨0, hk⟩ = Real.exp (-a0 * t) * (Real.exp (a0 * t) * n t ⟨0, hk⟩) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      _ = Real.exp (-a0 * t) * 1 := by rw [h1]
      _ = Real.exp (-a0 * t) := mul_one _
  | k + 1, hk, t => by
    have hk_lt : k < N := Nat.lt_trans (Nat.lt_succ_self k) hk
    have ih := eq_inhomogKprState_of_isInhomogKprOdeSol_aux hsol k hk_lt
    set a : ℝ := φ (k + 1) + (τ (k + 1))⁻¹
    let u : ℝ → ℝ := fun s ↦ Real.exp (a * s) * n s ⟨k + 1, hk⟩
    let v : ℝ → ℝ := fun s ↦ Real.exp (a * s) * inhomogKprState φ τ (k + 1) s
    have hderiv_diff : ∀ s : ℝ, HasDerivAt (fun x ↦ u x - v x) 0 s := by
      intro s
      have hexp : HasDerivAt (fun x ↦ Real.exp (a * x)) (a * Real.exp (a * s)) s := by
        have h1 : HasDerivAt (fun x ↦ a * x) a s := by
          simpa using (hasDerivAt_id s).const_mul a
        simpa [mul_comm] using h1.exp
      have hns := hsol.2.2.2.1 s ⟨k + 1, hk⟩ (Nat.succ_pos k)
      have hstate := hasDerivAt_inhomogKprState_succ φ τ k s
      refine ((hexp.mul hns).sub (hexp.mul hstate)).congr_deriv ?_
      have hkeq : n s ⟨k, hk_lt⟩ = inhomogKprState φ τ k s := ih s
      simp only [Nat.succ_sub_one]
      rw [hkeq]
      ring
    have huv0 : u 0 - v 0 = 0 := by
      dsimp [u, v]
      rw [mul_zero, Real.exp_zero, one_mul, one_mul, hsol.1, Pi.single_apply,
        inhomogKprState_eval_succ_zero]
      simp
    have huv := is_const_of_deriv_eq_zero (fun x ↦ (hderiv_diff x).differentiableAt)
      (fun x ↦ (hderiv_diff x).deriv) t 0 |>.trans huv0
    have hut : u t = v t := sub_eq_zero.mp huv
    dsimp [u, v] at hut
    exact mul_left_cancel₀ (Real.exp_ne_zero (a * t)) hut

/-- Any solution `n` of `IsInhomogKprOdeSol` agrees everywhere on `ℝ` with `inhomogKprState`. -/
theorem eq_inhomogKprState_of_isInhomogKprOdeSol {N : ℕ} {hN : 1 ≤ N} {φ τ : ℕ → ℝ}
    {n : ℝ → Fin N → ℝ} {R : ℝ → ℝ} (hsol : IsInhomogKprOdeSol N hN φ τ n R)
    (t : ℝ) (k : Fin N) : n t k = inhomogKprState φ τ k.1 t :=
  eq_inhomogKprState_of_isInhomogKprOdeSol_aux hsol k.1 k.2 t

/-- Any solution `R` of `IsInhomogKprOdeSol` agrees everywhere on `ℝ` with `inhomogKprResponse`. -/
theorem eq_inhomogKprResponse_of_isInhomogKprOdeSol {N : ℕ} {hN : 1 ≤ N} {φ τ : ℕ → ℝ}
    {n : ℝ → Fin N → ℝ} {R : ℝ → ℝ} (hsol : IsInhomogKprOdeSol N hN φ τ n R) (t : ℝ) :
    R t = inhomogKprResponse N φ τ t := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun x ↦ R x - inhomogKprResponse N φ τ x) 0 s := by
    intro s
    have hR := hsol.2.2.2.2 s
    have hResp := hasDerivAt_inhomogKprResponse N φ τ s
    have heq : n s ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = inhomogKprState φ τ (N - 1) s :=
      eq_inhomogKprState_of_isInhomogKprOdeSol hsol s ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    refine (hR.sub hResp).congr_deriv ?_
    rw [heq, sub_self]
  have h0 : R 0 - inhomogKprResponse N φ τ 0 = 0 := by
    rw [hsol.2.1, inhomogKprResponse_zero, sub_self]
  exact sub_eq_zero.mp <|
    (is_const_of_deriv_eq_zero (fun x ↦ (hderiv x).differentiableAt)
      (fun x ↦ (hderiv x).deriv) t 0).trans h0

/-- Raw inhomogeneous single-trial response probability `∏_{k < N} φ_k / (φ_k + τ_k⁻¹)`. -/
noncomputable def inhomogProbRaw (N : ℕ) (φ τ : ℕ → ℝ) : ℝ :=
  ∏ k ∈ Finset.range N, φ k / (φ k + (τ k)⁻¹)

/-- Definitional unfolding of `inhomogProbRaw`. -/
theorem inhomogProbRaw_def (N : ℕ) (φ τ : ℕ → ℝ) :
    inhomogProbRaw N φ τ = ∏ k ∈ Finset.range N, φ k / (φ k + (τ k)⁻¹) :=
  rfl

@[simp, grind =]
theorem inhomogProbRaw_zero (φ τ : ℕ → ℝ) : inhomogProbRaw 0 φ τ = 1 := by
  simp [inhomogProbRaw_def]

/-- Inductive step for `inhomogProbRaw` at `N + 1`. -/
theorem inhomogProbRaw_succ (N : ℕ) (φ τ : ℕ → ℝ) :
    inhomogProbRaw (N + 1) φ τ = inhomogProbRaw N φ τ * (φ N / (φ N + (τ N)⁻¹)) := by
  rw [inhomogProbRaw_def, inhomogProbRaw_def, Finset.prod_range_succ]

private lemma inhomogKprState_nonneg {φ τ : ℕ → ℝ} :
    ∀ k : ℕ, (∀ j ≤ k, 0 < φ j) → ∀ t : ℝ, 0 ≤ t → 0 ≤ inhomogKprState φ τ k t
  | 0, _, t, _ => by
    rw [inhomogKprState_zero]
    exact (Real.exp_pos _).le
  | k + 1, hφ, t, ht => by
    rw [inhomogKprState_succ]
    have hφk : 0 ≤ φ k := (hφ k (Nat.le_succ k)).le
    refine mul_nonneg hφk ?_
    refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
    refine mul_nonneg (Real.exp_pos _).le ?_
    exact inhomogKprState_nonneg k (fun j hj ↦ hφ j (Nat.le_trans hj (Nat.le_succ k))) s hs.1

private lemma inhomogKprState_integrableOn_and_integral (φ τ : ℕ → ℝ) :
    ∀ k : ℕ, (∀ j ≤ k, 0 < φ j ∧ 0 < τ j) →
      IntegrableOn (inhomogKprState φ τ k) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), inhomogKprState φ τ k t =
        inhomogProbRaw k φ τ / (φ k + (τ k)⁻¹)
  | 0, h => by
    have ha_pos : 0 < φ 0 + (τ 0)⁻¹ :=
      add_pos (h 0 le_rfl).1 (inv_pos.mpr (h 0 le_rfl).2)
    have hint : IntegrableOn (inhomogKprState φ τ 0) (Set.Ioi 0) := by
      rw [show inhomogKprState φ τ 0 = fun t ↦ Real.exp (-(φ 0 + (τ 0)⁻¹) * t) from rfl]
      exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha_pos) 0
    refine ⟨hint, ?_⟩
    have heval := integral_exp_mul_Ioi (a := -(φ 0 + (τ 0)⁻¹)) (neg_lt_zero.mpr ha_pos) 0
    rw [show inhomogKprState φ τ 0 = fun t ↦ Real.exp (-(φ 0 + (τ 0)⁻¹) * t) from rfl,
      heval, inhomogProbRaw_zero]
    simp only [mul_zero, Real.exp_zero]
    field_simp [ha_pos.ne']
  | k + 1, h => by
    have hprev := inhomogKprState_integrableOn_and_integral φ τ k
      (fun j hj ↦ h j (Nat.le_trans hj (Nat.le_succ k)))
    have hk_int : IntegrableOn (inhomogKprState φ τ k) (Set.Ioi 0) := hprev.1
    have hk_val : ∫ t in Set.Ioi (0 : ℝ), inhomogKprState φ τ k t =
        inhomogProbRaw k φ τ / (φ k + (τ k)⁻¹) := hprev.2
    have hφk : 0 < φ k := (h k (Nat.le_succ k)).1
    have ha_pos : 0 < φ (k + 1) + (τ (k + 1))⁻¹ :=
      add_pos (h (k + 1) le_rfl).1 (inv_pos.mpr (h (k + 1) le_rfl).2)
    set a : ℝ := φ (k + 1) + (τ (k + 1))⁻¹
    have hnonneg_k : ∀ t : ℝ, 0 ≤ t → 0 ≤ inhomogKprState φ τ k t :=
      inhomogKprState_nonneg k (fun j hj ↦ (h j (Nat.le_trans hj (Nat.le_succ k))).1)
    have hnonneg_succ : ∀ t : ℝ, 0 ≤ t → 0 ≤ inhomogKprState φ τ (k + 1) t :=
      inhomogKprState_nonneg (k + 1) (fun j hj ↦ (h j hj).1)
    have h_ftc : ∀ T : ℝ, 0 ≤ T →
        inhomogKprState φ τ (k + 1) T =
          φ k * (∫ t in (0 : ℝ)..T, inhomogKprState φ τ k t) -
            a * (∫ t in (0 : ℝ)..T, inhomogKprState φ τ (k + 1) t) := by
      intro T _hT
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (inhomogKprState φ τ (k + 1))
          (φ k * inhomogKprState φ τ k t - a * inhomogKprState φ τ (k + 1) t) t :=
        fun t _ ↦ hasDerivAt_inhomogKprState_succ φ τ k t
      have hint_rhs : IntervalIntegrable
          (fun t ↦ φ k * inhomogKprState φ τ k t - a * inhomogKprState φ τ (k + 1) t) volume 0 T :=
        ((continuous_inhomogKprState φ τ k).const_mul (φ k) |>.sub
          ((continuous_inhomogKprState φ τ (k + 1)).const_mul a)).intervalIntegrable 0 T
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs
      rw [inhomogKprState_eval_succ_zero, sub_zero] at hsub
      have hint_k := (continuous_inhomogKprState φ τ k).intervalIntegrable (μ := volume) 0 T
      have hint_succ :=
        (continuous_inhomogKprState φ τ (k + 1)).intervalIntegrable (μ := volume) 0 T
      rw [intervalIntegral.integral_sub (hint_k.const_mul _) (hint_succ.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hsub
      exact hsub.symm
    have hbound : ∀ T : ℝ, 0 ≤ T →
        ∫ t in (0 : ℝ)..T, ‖inhomogKprState φ τ (k + 1) t‖ ≤
          (φ k * ∫ t in Set.Ioi (0 : ℝ), inhomogKprState φ τ k t) / a := by
      intro T hT
      have hnorm_eq : ∫ t in (0 : ℝ)..T, ‖inhomogKprState φ τ (k + 1) t‖ =
          ∫ t in (0 : ℝ)..T, inhomogKprState φ τ (k + 1) t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hT] at ht
        exact Real.norm_of_nonneg (hnonneg_succ t ht.1)
      rw [hnorm_eq, le_div_iff₀ ha_pos, mul_comm]
      have hT_nonneg : 0 ≤ inhomogKprState φ τ (k + 1) T := hnonneg_succ T hT
      have hle_Ioi : ∫ t in (0 : ℝ)..T, inhomogKprState φ τ k t ≤
          ∫ t in Set.Ioi (0 : ℝ), inhomogKprState φ τ k t := by
        rw [intervalIntegral.integral_of_le hT]
        exact setIntegral_mono_set hk_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hnonneg_k t ht.le)
          (Eventually.of_forall fun t ht ↦ ht.1)
      have hftcT := h_ftc T hT
      nlinarith
    have hint_succ : IntegrableOn (inhomogKprState φ τ (k + 1)) (Set.Ioi 0) := by
      refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
        ((φ k * ∫ t in Set.Ioi (0 : ℝ), inhomogKprState φ τ k t) / a) 0
        (fun T ↦ (continuous_inhomogKprState φ τ (k + 1)).integrableOn_Ioc)
        tendsto_id ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      exact hbound T hT
    refine ⟨hint_succ, ?_⟩
    have h_int_tendsto_k :
        Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, inhomogKprState φ τ k t) atTop
          (𝓝 (∫ t in Set.Ioi (0 : ℝ), inhomogKprState φ τ k t)) :=
      intervalIntegral_tendsto_integral_Ioi 0 hk_int tendsto_id
    have h_int_tendsto_succ :
        Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, inhomogKprState φ τ (k + 1) t) atTop
          (𝓝 (∫ t in Set.Ioi (0 : ℝ), inhomogKprState φ τ (k + 1) t)) :=
      intervalIntegral_tendsto_integral_Ioi 0 hint_succ tendsto_id
    have h_state_tendsto :
        Tendsto (inhomogKprState φ τ (k + 1)) atTop
          (𝓝 (φ k * (∫ t in Set.Ioi (0 : ℝ), inhomogKprState φ τ k t) -
            a * (∫ t in Set.Ioi (0 : ℝ), inhomogKprState φ τ (k + 1) t))) := by
      have hlim := ((h_int_tendsto_k.const_mul (φ k)).sub (h_int_tendsto_succ.const_mul a))
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      exact (h_ftc T hT).symm
    have hderiv_int : IntegrableOn
        (fun t ↦ φ k * inhomogKprState φ τ k t - a * inhomogKprState φ τ (k + 1) t)
        (Set.Ioi 0) :=
      (hk_int.const_mul (φ k)).sub (hint_succ.const_mul a)
    have h_zero : Tendsto (inhomogKprState φ τ (k + 1)) atTop (𝓝 0) :=
      tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
        (fun t _ ↦ hasDerivAt_inhomogKprState_succ φ τ k t) hderiv_int hint_succ
    have heq0 : φ k * (∫ t in Set.Ioi (0 : ℝ), inhomogKprState φ τ k t) -
        a * (∫ t in Set.Ioi (0 : ℝ), inhomogKprState φ τ (k + 1) t) = 0 :=
      tendsto_nhds_unique h_state_tendsto h_zero
    have hsolve : ∫ t in Set.Ioi (0 : ℝ), inhomogKprState φ τ (k + 1) t =
        (φ k * (∫ t in Set.Ioi (0 : ℝ), inhomogKprState φ τ k t)) / a := by
      rw [eq_div_iff ha_pos.ne']
      linarith
    rw [hsolve, hk_val, inhomogProbRaw_succ]
    ring

/-- Repaired Lemma 9.1: for any solution `(n, R)`
of the inhomogeneous KPR ODE with positive rates and unbinding times, `R(t)` converges to
`inhomogProbRaw N φ τ` as `t → ∞`, the response flux `R'(t) = φ_{N-1} n_{N-1}(t)` is integrable
on `(0, ∞)`, and its improper integral equals `inhomogProbRaw N φ τ`. -/
theorem tendsto_response_and_integral_of_isInhomogKprOdeSol
    {N : ℕ} {hN : 1 ≤ N} {φ τ : ℕ → ℝ} {n : ℝ → Fin N → ℝ} {R : ℝ → ℝ}
    (hsol : IsInhomogKprOdeSol N hN φ τ n R)
    (hpos : ∀ k < N, 0 < φ k ∧ 0 < τ k) :
    Tendsto R atTop (𝓝 (inhomogProbRaw N φ τ)) ∧
    IntegrableOn (fun t ↦ φ (N - 1) * n t ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), φ (N - 1) * n t ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ =
      inhomogProbRaw N φ τ := by
  have hle : ∀ j ≤ N - 1, 0 < φ j ∧ 0 < τ j :=
    fun j hj ↦ hpos j (Nat.lt_of_le_of_lt hj (Nat.sub_lt hN Nat.one_pos))
  obtain ⟨hint_state, hval_state⟩ := inhomogKprState_integrableOn_and_integral φ τ (N - 1) hle
  have hflux_eq : (fun t ↦ φ (N - 1) * n t ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) =
      fun t ↦ φ (N - 1) * inhomogKprState φ τ (N - 1) t := by
    ext t
    rw [eq_inhomogKprState_of_isInhomogKprOdeSol hsol t ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩]
  have hint_flux : IntegrableOn
      (fun t ↦ φ (N - 1) * n t ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) (Set.Ioi 0) := by
    rw [hflux_eq]
    exact hint_state.const_mul (φ (N - 1))
  have hval_flux : ∫ t in Set.Ioi (0 : ℝ),
      φ (N - 1) * n t ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = inhomogProbRaw N φ τ := by
    rw [hflux_eq, integral_const_mul, hval_state]
    have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
    conv_rhs => rw [hN_eq, inhomogProbRaw_succ]
    ring
  have hR_eq : R = inhomogKprResponse N φ τ :=
    funext (eq_inhomogKprResponse_of_isInhomogKprOdeSol hsol)
  have h_tendsto : Tendsto R atTop (𝓝 (inhomogProbRaw N φ τ)) := by
    rw [hR_eq]
    have htend := (intervalIntegral_tendsto_integral_Ioi 0 hint_state tendsto_id).const_mul
      (φ (N - 1))
    have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
    have hlim_eq : φ (N - 1) * ∫ t in Set.Ioi (0 : ℝ), inhomogKprState φ τ (N - 1) t =
        inhomogProbRaw N φ τ := by
      rw [hval_state]
      conv_rhs => rw [hN_eq, inhomogProbRaw_succ]
      ring
    rw [hlim_eq] at htend
    rw [show inhomogKprResponse N φ τ =
      fun u ↦ φ (N - 1) * ∫ s in (0 : ℝ)..u, inhomogKprState φ τ (N - 1) s from rfl]
    exact htend
  exact ⟨h_tendsto, hint_flux, hval_flux⟩

/-- Counterexample showing that the literal integrand `R(t)` in Lemma 9.1
(`\label{lem:solution ODE different rates}`, line 1511) is not integrable on `(0, ∞)`:
for `N = 1`, `φ ≡ 1`, `τ ≡ 1`, `R(t) = (1 - exp (-2 t)) / 2 → 1 / 2`, so `R` fails to be
integrable on `Set.Ioi 0`, the Lebesgue integral defaults to `0 ≠ 1 / 2`, and `∫_0^T R → ∞`. -/
theorem not_integrableOn_inhomogKprResponse_and_integral_ne :
    let R := inhomogKprResponse 1 (fun _ ↦ 1) (fun _ ↦ 1)
    ¬ IntegrableOn R (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), R t ≠ inhomogProbRaw 1 (fun _ ↦ 1) (fun _ ↦ 1) ∧
    Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, R t) atTop atTop := by
  intro R
  have hsol : IsInhomogKprOdeSol 1 le_rfl (fun _ ↦ 1) (fun _ ↦ 1)
      (fun t k ↦ inhomogKprState (fun _ ↦ 1) (fun _ ↦ 1) k.1 t) R :=
    isInhomogKprOdeSol_inhomogKpr 1 le_rfl (fun _ ↦ 1) (fun _ ↦ 1)
  have hlim_prob := tendsto_response_and_integral_of_isInhomogKprOdeSol hsol
    (fun _ _ ↦ ⟨zero_lt_one, zero_lt_one⟩)
  have hprob_val : inhomogProbRaw 1 (fun _ ↦ 1) (fun _ ↦ 1) = 1 / 2 := by
    rw [inhomogProbRaw_succ, inhomogProbRaw_zero]
    norm_num
  have hR_tendsto : Tendsto R atTop (𝓝 (1 / 2)) := hprob_val ▸ hlim_prob.1
  have hnot_int : ¬ IntegrableOn R (Set.Ioi 0) := by
    intro hR_int
    have hderiv_int : IntegrableOn (fun t ↦ 1 * inhomogKprState (fun _ ↦ 1) (fun _ ↦ 1) 0 t)
        (Set.Ioi 0) := by
      simpa using hlim_prob.2.1
    have h0 := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (fun t _ ↦ hasDerivAt_inhomogKprResponse 1 (fun _ ↦ 1) (fun _ ↦ 1) t)
      hderiv_int hR_int
    have heq := tendsto_nhds_unique hR_tendsto h0
    norm_num at heq
  have hne : ∫ t in Set.Ioi (0 : ℝ), R t ≠ inhomogProbRaw 1 (fun _ ↦ 1) (fun _ ↦ 1) := by
    rw [integral_undef hnot_int, hprob_val]
    norm_num
  have hR_cont : Continuous R :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_inhomogKprResponse 1 _ _ t).continuousAt
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (hR_tendsto.eventually (Ici_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)))
  set T₁ : ℝ := max T₀ 0
  have hR_ge : ∀ t, T₁ ≤ t → (1 / 4 : ℝ) ≤ R t := fun t ht ↦ hT₀ t (le_trans (le_max_left _ _) ht)
  have hsub : Tendsto (fun T : ℝ ↦ T - T₁) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -T₁))
  have hlin : Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T₁, R t) + (1 / 4 : ℝ) * (T - T₁))
      atTop atTop :=
    tendsto_const_nhds.add_atTop (hsub.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
  have hdiv : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, R t) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop T₁] with T hT
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hR_cont.intervalIntegrable (μ := volume) 0 T₁)
      (hR_cont.intervalIntegrable (μ := volume) T₁ T)).symm
    have hlow : (1 / 4 : ℝ) * (T - T₁) ≤ ∫ t in T₁..T, R t := by
      calc
        (1 / 4 : ℝ) * (T - T₁) = ∫ _ in T₁..T, (1 / 4 : ℝ) := by
          simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ t in T₁..T, R t := by
          refine intervalIntegral.integral_mono_on hT
            intervalIntegrable_const (hR_cont.intervalIntegrable T₁ T) fun t ht ↦ hR_ge t ht.1
    linarith [hsplit, hlow]
  exact ⟨hnot_int, hne, hdiv⟩

/-! ### Section 2: Monotonicity and Boundary Limits of `G_N` -/

/-- Single-trial response probability `G_N(τ) = ∏_{k < N} (b_k τ) / (1 + b_k τ)`. -/
noncomputable def inhomogProb (N : ℕ) (b : ℕ → ℝ) (τ : ℝ) : ℝ :=
  ∏ k ∈ Finset.range N, (b k * τ) / (1 + b k * τ)

/-- Definitional unfolding of `inhomogProb`. -/
theorem inhomogProb_def (N : ℕ) (b : ℕ → ℝ) (τ : ℝ) :
    inhomogProb N b τ = ∏ k ∈ Finset.range N, (b k * τ) / (1 + b k * τ) :=
  rfl

@[simp, grind =]
theorem inhomogProb_zero_steps (b : ℕ → ℝ) (τ : ℝ) : inhomogProb 0 b τ = 1 := by
  simp [inhomogProb_def]

/-- Inductive step for `inhomogProb` at `N + 1`. -/
theorem inhomogProb_succ (N : ℕ) (b : ℕ → ℝ) (τ : ℝ) :
    inhomogProb (N + 1) b τ = inhomogProb N b τ * ((b N * τ) / (1 + b N * τ)) := by
  rw [inhomogProb_def, inhomogProb_def, Finset.prod_range_succ]

@[simp, grind =]
theorem inhomogProb_zero {N : ℕ} (hN : 1 ≤ N) (b : ℕ → ℝ) : inhomogProb N b 0 = 0 := by
  rw [inhomogProb_def, Finset.prod_eq_zero (Finset.mem_range.mpr hN)]
  simp

/-- Multi-trial response probability `P_M(τ) = 1 - (1 - G_N(τ))^M`. -/
noncomputable def inhomogMultiProb (N M : ℕ) (b : ℕ → ℝ) (τ : ℝ) : ℝ :=
  1 - (1 - inhomogProb N b τ) ^ M

/-- Definitional unfolding of `inhomogMultiProb`. -/
theorem inhomogMultiProb_def (N M : ℕ) (b : ℕ → ℝ) (τ : ℝ) :
    inhomogMultiProb N M b τ = 1 - (1 - inhomogProb N b τ) ^ M :=
  rfl

@[simp, grind =]
theorem inhomogMultiProb_zero {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (b : ℕ → ℝ) :
    inhomogMultiProb N M b 0 = 0 := by
  simp [inhomogMultiProb_def, inhomogProb_zero hN]

/-- Equivalence between `inhomogProb` and `inhomogProbRaw` under `φ k * τ_step k = b k * τ`. -/
theorem inhomogProb_eq_inhomogProbRaw (N : ℕ) (φ τ_step b : ℕ → ℝ) (τ : ℝ)
    (h : ∀ k < N, 0 < φ k ∧ 0 < τ_step k ∧ φ k * τ_step k = b k * τ) :
    inhomogProb N b τ = inhomogProbRaw N φ τ_step := by
  rw [inhomogProb_def, inhomogProbRaw_def]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  obtain ⟨hφ, hτk, hmul⟩ := h k (Finset.mem_range.mp hk)
  rw [← hmul]
  have hden1 : 1 + φ k * τ_step k ≠ 0 := by positivity
  have hden2 : φ k + (τ_step k)⁻¹ ≠ 0 := by positivity
  field_simp [hτk.ne', hden1, hden2]
  ring

/-- Nonnegativity of `inhomogProb N b τ` for `0 ≤ τ` and `0 ≤ b k`. -/
theorem inhomogProb_nonneg {N : ℕ} {b : ℕ → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hb : ∀ k < N, 0 ≤ b k) : 0 ≤ inhomogProb N b τ := by
  rw [inhomogProb_def]
  refine Finset.prod_nonneg fun k hk ↦ ?_
  have hbk := hb k (Finset.mem_range.mp hk)
  positivity

/-- Positivity of `inhomogProb N b τ` for `0 < τ` and `0 < b k`. -/
theorem inhomogProb_pos {N : ℕ} {b : ℕ → ℝ} {τ : ℝ}
    (hτ : 0 < τ) (hb : ∀ k < N, 0 < b k) : 0 < inhomogProb N b τ := by
  rw [inhomogProb_def]
  refine Finset.prod_pos fun k hk ↦ ?_
  have hbk := hb k (Finset.mem_range.mp hk)
  positivity

/-- Upper bound `inhomogProb N b τ ≤ 1` for `0 ≤ τ` and `0 ≤ b k`. -/
theorem inhomogProb_le_one {N : ℕ} {b : ℕ → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hb : ∀ k < N, 0 ≤ b k) : inhomogProb N b τ ≤ 1 := by
  rw [inhomogProb_def]
  refine Finset.prod_le_one₀ (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · have hbk := hb k (Finset.mem_range.mp hk)
    positivity
  · have hbk := hb k (Finset.mem_range.mp hk)
    rw [div_le_one (by positivity)]
    linarith

/-- Strict upper bound `inhomogProb N b τ < 1` for `1 ≤ N`, `0 ≤ τ`, and `0 ≤ b k`. -/
theorem inhomogProb_lt_one {N : ℕ} (hN : 1 ≤ N) {b : ℕ → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hb : ∀ k < N, 0 ≤ b k) : inhomogProb N b τ < 1 := by
  rw [inhomogProb_def]
  have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
  rw [← Finset.mul_prod_erase (Finset.range N) _ h0_mem]
  have h0_nonneg : 0 ≤ (b 0 * τ) / (1 + b 0 * τ) := by
    have hb0 := hb 0 hN
    positivity
  have h0_lt : (b 0 * τ) / (1 + b 0 * τ) < 1 := by
    have hb0 := hb 0 hN
    rw [div_lt_one (by positivity)]
    linarith
  have hrest_nonneg : 0 ≤ ∏ k ∈ (Finset.range N).erase 0, (b k * τ) / (1 + b k * τ) :=
    Finset.prod_nonneg fun k hk ↦ by
      have hbk := hb k (Finset.mem_range.mp (Finset.mem_of_mem_erase hk))
      positivity
  have hrest_le : ∏ k ∈ (Finset.range N).erase 0, (b k * τ) / (1 + b k * τ) ≤ 1 :=
    Finset.prod_le_one₀
      (fun k hk ↦ by
        have hbk := hb k (Finset.mem_range.mp (Finset.mem_of_mem_erase hk))
        positivity)
      (fun k hk ↦ by
        have hbk := hb k (Finset.mem_range.mp (Finset.mem_of_mem_erase hk))
        rw [div_le_one (by positivity)]
        linarith)
  nlinarith

/-- Continuity of `inhomogProb N b` on `[0, ∞)` when `0 ≤ b k` for `k < N`. -/
theorem continuousOn_inhomogProb {N : ℕ} {b : ℕ → ℝ} (hb : ∀ k < N, 0 ≤ b k) :
    ContinuousOn (inhomogProb N b) (Set.Ici 0) := by
  rw [show inhomogProb N b = fun τ ↦ ∏ k ∈ Finset.range N, (b k * τ) / (1 + b k * τ) from rfl]
  refine continuousOn_finsetProd _ fun k hk ↦ ?_
  have hbk := hb k (Finset.mem_range.mp hk)
  refine (ContinuousOn.mul continuousOn_const continuousOn_id).div
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun τ hτ ↦ ?_
  have hτ' : 0 ≤ τ := hτ
  have hmul : 0 ≤ b k * τ := mul_nonneg hbk hτ'
  linarith

private lemma factor_lt_factor {c τ₁ τ₂ : ℝ} (hc : 0 < c) (hτ₁ : 0 ≤ τ₁) (h₁₂ : τ₁ < τ₂) :
    (c * τ₁) / (1 + c * τ₁) < (c * τ₂) / (1 + c * τ₂) := by
  have hτ₂ : 0 ≤ τ₂ := hτ₁.trans h₁₂.le
  have h1 : 0 < 1 + c * τ₁ := by positivity
  have h2 : 0 < 1 + c * τ₂ := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

/-- Strict monotonicity of `inhomogProb N b` on `[0, ∞)` for `1 ≤ N` and `0 < b k`. -/
theorem strictMonoOn_inhomogProb {N : ℕ} (hN : 1 ≤ N) {b : ℕ → ℝ}
    (hb : ∀ k < N, 0 < b k) : StrictMonoOn (inhomogProb N b) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ _hτ₂ hlt
  have hτ₁' : 0 ≤ τ₁ := hτ₁
  rcases hτ₁'.eq_or_lt with rfl | hτ₁_pos
  · rw [inhomogProb_zero hN]
    exact inhomogProb_pos hlt hb
  · simp only [inhomogProb_def]
    have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr hN⟩
    refine Finset.prod_lt_prod_of_nonempty₀ (fun k hk ↦ ?_) (fun k hk ↦ ?_) hne
    · have hbk := hb k (Finset.mem_range.mp hk)
      positivity
    · exact factor_lt_factor (hb k (Finset.mem_range.mp hk)) hτ₁' hlt

/-- Monotonicity of `inhomogProb N b` on `[0, ∞)` when `0 ≤ b k` for `k < N`. -/
theorem monotoneOn_inhomogProb {N : ℕ} {b : ℕ → ℝ} (hb : ∀ k < N, 0 ≤ b k) :
    MonotoneOn (inhomogProb N b) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hle
  simp only [inhomogProb_def]
  refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · have hbk := hb k (Finset.mem_range.mp hk)
    have hτ₁' : 0 ≤ τ₁ := hτ₁
    positivity
  · have hbk := hb k (Finset.mem_range.mp hk)
    have hτ₁' : 0 ≤ τ₁ := hτ₁
    have hτ₂' : 0 ≤ τ₂ := hτ₂
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- Boundary limit `G_N(τ) → 1` as `τ → ∞` when `0 < b k` for `k < N`. -/
theorem tendsto_inhomogProb_atTop {N : ℕ} {b : ℕ → ℝ} (hb : ∀ k < N, 0 < b k) :
    Tendsto (inhomogProb N b) atTop (𝓝 1) := by
  have h_prod : Tendsto (fun τ ↦ ∏ k ∈ Finset.range N, (b k * τ) / (1 + b k * τ))
      atTop (𝓝 (∏ _ ∈ Finset.range N, (1 : ℝ))) := by
    refine tendsto_finsetProd (Finset.range N) fun k hk ↦ ?_
    have hbk := hb k (Finset.mem_range.mp hk)
    have hlim : Tendsto (fun τ : ℝ ↦ b k / (τ⁻¹ + b k)) atTop (𝓝 (b k / (0 + b k))) :=
      tendsto_const_nhds.div (tendsto_inv_atTop_zero.add tendsto_const_nhds) (by linarith)
    rw [zero_add, div_self hbk.ne'] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    field_simp [hτ.ne']
  rw [Finset.prod_const_one] at h_prod
  exact h_prod

/-! ### Section 3: Empirical Measures and Inhomogeneous Critical Time -/

/-- Empirical probability measure `(1 / N) ∑_{k < N} δ_{b_k}` on `ℝ`. -/
noncomputable def inhomogEmpiricalMeasure (N : ℕ) (b : ℕ → ℝ) : Measure ℝ :=
  (N : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range N, Measure.dirac (b k)

/-- Definitional unfolding of `inhomogEmpiricalMeasure`. -/
theorem inhomogEmpiricalMeasure_def (N : ℕ) (b : ℕ → ℝ) :
    inhomogEmpiricalMeasure N b =
      (N : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range N, Measure.dirac (b k) :=
  rfl

/-- Evaluation of `inhomogEmpiricalMeasure N b` on a set `s`. -/
theorem inhomogEmpiricalMeasure_apply (N : ℕ) (b : ℕ → ℝ) (s : Set ℝ) :
    inhomogEmpiricalMeasure N b s =
      (N : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range N, Measure.dirac (b k) s := by
  rw [inhomogEmpiricalMeasure_def, smul_apply, smul_eq_mul]
  congr 1
  induction Finset.range N using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- If `c ≤ b k` for all `k < N`, then `inhomogEmpiricalMeasure N b` assigns zero mass to
`(-∞, c)`. -/
theorem inhomogEmpiricalMeasure_Iio_eq_zero {N : ℕ} {b : ℕ → ℝ} {c : ℝ}
    (hb : ∀ k < N, c ≤ b k) : inhomogEmpiricalMeasure N b (Set.Iio c) = 0 := by
  rw [inhomogEmpiricalMeasure_apply]
  have hsum : ∑ k ∈ Finset.range N, Measure.dirac (b k) (Set.Iio c) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem]
    simp [hb k (Finset.mem_range.mp hk)]
  rw [hsum, mul_zero]

/-- For `N ≥ 1`, `inhomogEmpiricalMeasure N b` is a probability measure. -/
theorem isProbabilityMeasure_inhomogEmpiricalMeasure {N : ℕ} (hN : 1 ≤ N) (b : ℕ → ℝ) :
    IsProbabilityMeasure (inhomogEmpiricalMeasure N b) := by
  refine ⟨?_⟩
  rw [inhomogEmpiricalMeasure_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  have h0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  exact ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top N)

/-- Probability measure instance for `inhomogEmpiricalMeasure N b` when `N` is nonzero. -/
instance instIsProbabilityMeasureInhomogEmpiricalMeasure (N : ℕ) [NeZero N] (b : ℕ → ℝ) :
    IsProbabilityMeasure (inhomogEmpiricalMeasure N b) :=
  isProbabilityMeasure_inhomogEmpiricalMeasure (Nat.pos_of_ne_zero (NeZero.ne N)) b

@[simp, grind =]
theorem integral_inhomogEmpiricalMeasure (N : ℕ) (b : ℕ → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(inhomogEmpiricalMeasure N b) =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (b k) := by
  rw [inhomogEmpiricalMeasure_def, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
  simp only [integral_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Existence and uniqueness of the positive critical time solving `M * G_N(τ) = 1` when
`1 ≤ N`, `1 < M`, and `0 < b k` for `k < N`. -/
theorem existsUnique_inhomogProb_eq_inv_of_one_lt {N M : ℕ} (hN : 1 ≤ N) (hM : 1 < M)
    {b : ℕ → ℝ} (hb : ∀ k < N, 0 < b k) :
    ∃! τ : ℝ, 0 < τ ∧ (M : ℝ) * inhomogProb N b τ = 1 := by
  have hM_gt : (1 : ℝ) < (M : ℝ) := Nat.one_lt_cast.mpr hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := zero_lt_one.trans hM_gt
  have hinv_lt : (M : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM_gt
  have hinv_pos : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr hM_pos
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_order.1 (tendsto_inhomogProb_atTop hb)).1 (M : ℝ)⁻¹ hinv_lt)
  set T₀ : ℝ := max T 1
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hG_T₀ : (M : ℝ)⁻¹ < inhomogProb N b T₀ := hT T₀ (le_max_left _ _)
  have hmem : (M : ℝ)⁻¹ ∈ Set.Icc (inhomogProb N b 0) (inhomogProb N b T₀) := by
    rw [inhomogProb_zero hN]
    exact ⟨hinv_pos.le, hG_T₀.le⟩
  have hcont : ContinuousOn (inhomogProb N b) (Set.Icc 0 T₀) :=
    (continuousOn_inhomogProb fun k hk ↦ (hb k hk).le).mono Set.Icc_subset_Ici_self
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_Icc hT₀_pos.le hcont hmem
  have hτ_pos : 0 < τ := by
    refine lt_of_le_of_ne hτ_mem.1 ?_
    intro h0
    rw [← h0, inhomogProb_zero hN] at hτ_eq
    exact hinv_pos.ne hτ_eq
  have hmul : (M : ℝ) * inhomogProb N b τ = 1 := by
    rw [hτ_eq, mul_inv_cancel₀ hM_pos.ne']
  refine ⟨τ, ⟨hτ_pos, hmul⟩, ?_⟩
  intro τ' ⟨hτ'_pos, hmul'⟩
  have hG_eq : inhomogProb N b τ' = inhomogProb N b τ := by
    have h1 : inhomogProb N b τ' = (M : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hmul'
    rw [h1, hτ_eq]
  exact (strictMonoOn_inhomogProb hN hb).injOn hτ'_pos.le hτ_pos.le hG_eq

/-- Critical unbinding time `τ̃_c` solving `M * G_N(τ) = 1`. -/
noncomputable def inhomogCriticalTime (N M : ℕ) (b : ℕ → ℝ) : ℝ :=
  sSup {τ : ℝ | 0 < τ ∧ (M : ℝ) * inhomogProb N b τ ≤ 1}

/-- Definitional unfolding of `inhomogCriticalTime`. -/
theorem inhomogCriticalTime_def (N M : ℕ) (b : ℕ → ℝ) :
    inhomogCriticalTime N M b =
      sSup {τ : ℝ | 0 < τ ∧ (M : ℝ) * inhomogProb N b τ ≤ 1} :=
  rfl

private lemma inhomogCriticalTime_eq_of_unique_root {N M : ℕ} (hN : 1 ≤ N) (hM : 1 < M)
    {b : ℕ → ℝ} (hb : ∀ k < N, 0 < b k) {τ₀ : ℝ}
    (hτ₀_pos : 0 < τ₀) (hmul : (M : ℝ) * inhomogProb N b τ₀ = 1) :
    inhomogCriticalTime N M b = τ₀ := by
  rw [inhomogCriticalTime_def]
  set S : Set ℝ := {τ : ℝ | 0 < τ ∧ (M : ℝ) * inhomogProb N b τ ≤ 1}
  have hmem : τ₀ ∈ S := ⟨hτ₀_pos, hmul.le⟩
  have hbdd : ∀ τ ∈ S, τ ≤ τ₀ := by
    intro τ hτ
    by_contra hgt
    push Not at hgt
    have hlt := strictMonoOn_inhomogProb hN hb hτ₀_pos.le hτ.1.le hgt
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have h1 : 1 < (M : ℝ) * inhomogProb N b τ := by
      calc
        1 = (M : ℝ) * inhomogProb N b τ₀ := hmul.symm
        _ < (M : ℝ) * inhomogProb N b τ := mul_lt_mul_of_pos_left hlt hM_pos
    linarith [hτ.2]
  exact le_antisymm (csSup_le ⟨τ₀, hmem⟩ hbdd) (le_csSup ⟨τ₀, hbdd⟩ hmem)

/-- Positivity of `inhomogCriticalTime N M b` for `1 ≤ N`, `1 < M`, and `0 < b k`. -/
theorem inhomogCriticalTime_pos {N M : ℕ} (hN : 1 ≤ N) (hM : 1 < M)
    {b : ℕ → ℝ} (hb : ∀ k < N, 0 < b k) : 0 < inhomogCriticalTime N M b := by
  obtain ⟨τ₀, ⟨hτ₀_pos, hmul⟩, _⟩ := existsUnique_inhomogProb_eq_inv_of_one_lt hN hM hb
  rwa [inhomogCriticalTime_eq_of_unique_root hN hM hb hτ₀_pos hmul]

/-- The defining equation `(M : ℝ) * inhomogProb N b (inhomogCriticalTime N M b) = 1`. -/
theorem mul_inhomogProb_inhomogCriticalTime_eq_one {N M : ℕ} (hN : 1 ≤ N) (hM : 1 < M)
    {b : ℕ → ℝ} (hb : ∀ k < N, 0 < b k) :
    (M : ℝ) * inhomogProb N b (inhomogCriticalTime N M b) = 1 := by
  obtain ⟨τ₀, ⟨hτ₀_pos, hmul⟩, _⟩ := existsUnique_inhomogProb_eq_inv_of_one_lt hN hM hb
  rwa [inhomogCriticalTime_eq_of_unique_root hN hM hb hτ₀_pos hmul]

/-- Uniqueness characterization of `inhomogCriticalTime`. -/
theorem inhomogCriticalTime_unique {N M : ℕ} (hN : 1 ≤ N) (hM : 1 < M)
    {b : ℕ → ℝ} (hb : ∀ k < N, 0 < b k) {τ : ℝ}
    (hτ : 0 < τ) (hmul : (M : ℝ) * inhomogProb N b τ = 1) :
    inhomogCriticalTime N M b = τ :=
  inhomogCriticalTime_eq_of_unique_root hN hM hb hτ hmul

/-- Closed-form critical time for homogeneous weights `b ≡ 1`. -/
theorem inhomogCriticalTime_const {N M : ℕ} (hN : 1 ≤ N) (hM : 1 < M) :
    inhomogCriticalTime N M (fun _ ↦ 1) = ((M : ℝ) ^ ((N : ℝ)⁻¹) - 1)⁻¹ := by
  have hM_gt : (1 : ℝ) < (M : ℝ) := Nat.one_lt_cast.mpr hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpow_gt : (1 : ℝ) < (M : ℝ) ^ ((N : ℝ)⁻¹) :=
    Real.one_lt_rpow hM_gt (inv_pos.mpr hN_pos)
  set τ₀ : ℝ := ((M : ℝ) ^ ((N : ℝ)⁻¹) - 1)⁻¹
  have hτ₀_pos : 0 < τ₀ := inv_pos.mpr (sub_pos.mpr hpow_gt)
  have hfac : τ₀ / (1 + τ₀) = ((M : ℝ) ^ ((N : ℝ)⁻¹))⁻¹ := by
    have hsub_ne : (M : ℝ) ^ ((N : ℝ)⁻¹) - 1 ≠ 0 := (sub_pos.mpr hpow_gt).ne'
    have hpow_ne : (M : ℝ) ^ ((N : ℝ)⁻¹) ≠ 0 := (zero_lt_one.trans hpow_gt).ne'
    dsimp [τ₀]
    field_simp [hsub_ne, hpow_ne]
    ring
  have hG : inhomogProb N (fun _ ↦ 1) τ₀ = (M : ℝ)⁻¹ := by
    rw [inhomogProb_def]
    simp only [one_mul, Finset.prod_const, Finset.card_range, hfac]
    rw [inv_pow, ← Real.rpow_natCast ((M : ℝ) ^ ((N : ℝ)⁻¹)) N,
      ← Real.rpow_mul (zero_lt_one.trans hM_gt).le,
      inv_mul_cancel₀ hN_pos.ne', Real.rpow_one]
  have hmul : (M : ℝ) * inhomogProb N (fun _ ↦ 1) τ₀ = 1 := by
    rw [hG, mul_inv_cancel₀ (zero_lt_one.trans hM_gt).ne']
  exact inhomogCriticalTime_unique hN hM (fun _ _ ↦ zero_lt_one) hτ₀_pos hmul

end Papers.arxiv_2405_10580
