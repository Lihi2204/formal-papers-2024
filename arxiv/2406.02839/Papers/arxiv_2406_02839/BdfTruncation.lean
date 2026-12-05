

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Beom Kwon, Arun Prakash, "Scalar
   auxiliary variable (SAV) stabilization of implicit-explicit (IMEX) time integration schemes
   for nonlinear structural dynamics", arXiv:2406.02839, https://arxiv.org/abs/2406.02839, DOI:
   https://doi.org/10.1002/nme.7660. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2406_02839.Scheme

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Taylor

/-!
# Conventional BDF$k$ Backward-Difference Moments and Local Truncation Error

Backward-difference polynomial moment identities, `k`-th order Taylor defect bounds, and
conventional BDF$k$ displacement and velocity local truncation error expansions in linear
structural dynamics for Kwon and Prakash (2024), *Scalar auxiliary variable (SAV) stabilization of
implicit-explicit (IMEX) time integration schemes for nonlinear structural dynamics*
(`ch-4thObjective-2SAV.tex`, Subsection 2.5).

## Main declarations

* **Exact history and conventional BDF$k$ local truncation error definitions**:
  `Papers.arxiv_2406_02839.exactHistory`, `Papers.arxiv_2406_02839.bdfDispLTE`,
  `Papers.arxiv_2406_02839.bdfVelLTE`.
* **BDF$k$ backward-difference moments and defect**:
  `Papers.arxiv_2406_02839.sum_bdfHistoryWeight`,
  `Papers.arxiv_2406_02839.sum_bdfHistoryWeight_mul_neg_lag`,
  `Papers.arxiv_2406_02839.sum_bdfHistoryWeight_mul_neg_lag_pow_eq_zero`,
  `Papers.arxiv_2406_02839.sum_bdfHistoryWeight_mul_neg_lag_pow_succ`,
  `Papers.arxiv_2406_02839.isBigO_bdfDiff_sub_deriv`.
* **Conventional BDF$k$ local truncation error**:
  `Papers.arxiv_2406_02839.isBigO_bdfDispLTE_sub_lead`,
  `Papers.arxiv_2406_02839.isBigO_bdfDispLTE`,
  `Papers.arxiv_2406_02839.isBigO_bdfVelLTE_sub_lead`,
  `Papers.arxiv_2406_02839.isBigO_bdfVelLTE`.

## Source correspondence

* `ch-4thObjective-2SAV.tex`:
  - `\label{subsec:4th23}` and `\label{eqn:4thEOMLinHomo}`:
    `exactHistory`, `exactHistory_def`, `exactHistory_apply`, `bdfDispLTE`, `bdfDispLTE_def`,
    `bdfVelLTE`, `bdfVelLTE_def`.
  - `\label{eqn:4thTaylor}` and `\label{eqn:4thTaylorForce}`:
    `sum_bdfHistoryWeight`, `sum_bdfHistoryWeight_mul_neg_lag`,
    `sum_bdfHistoryWeight_mul_neg_lag_pow_eq_zero`, `sum_bdfHistoryWeight_mul_neg_lag_pow_succ`,
    `isBigO_bdfDiff_sub_deriv`.
  - `\label{eqn:4thBDFLTE}`:
    `isBigO_bdfDispLTE_sub_lead`, `isBigO_bdfDispLTE`, `isBigO_bdfVelLTE_sub_lead`,
    `isBigO_bdfVelLTE`.
-/

@[expose] public section

namespace Papers.arxiv_2406_02839

/-! ### 1. Exact History Buffer and Conventional BDF$k$ LTE Definitions -/

/-- Exact `k`-step backward history buffer `j ↦ w (t - j * Δt)` at reference time `t` and step size
`Δt`. -/
noncomputable def exactHistory {d : ℕ} (w : ℝ → EuclideanSpace ℝ (Fin d))
    (t Δt : ℝ) (k : ℕ) : Fin k → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ w (t - (j : ℝ) * Δt)

/-- Definitional unfolding of `exactHistory`. -/
lemma exactHistory_def {d : ℕ} (w : ℝ → EuclideanSpace ℝ (Fin d)) (t Δt : ℝ) (k : ℕ) :
    exactHistory w t Δt k = fun j : Fin k ↦ w (t - (j : ℝ) * Δt) := rfl

/-- Evaluation of `exactHistory` at lag index `j : Fin k`. -/
@[simp, grind =]
lemma exactHistory_apply {d : ℕ} (w : ℝ → EuclideanSpace ℝ (Fin d))
    (t Δt : ℝ) (k : ℕ) (j : Fin k) :
    exactHistory w t Δt k j = w (t - (j : ℝ) * Δt) := rfl

/-- Conventional BDF`k` displacement local truncation error `u_{n+1}^{IM} - u(t + Δt)` in linear
structural dynamics (`fNL = 0`) starting from exact history at time `t`. -/
noncomputable def bdfDispLTE {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fExt u v : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (t Δt : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  imexImplicitDisp M C K 0 (fExt (t + Δt)) k Δt
    (exactHistory u t Δt k) (exactHistory v t Δt k) - u (t + Δt)

/-- Definitional unfolding of `bdfDispLTE`. -/
lemma bdfDispLTE_def {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fExt u v : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (t Δt : ℝ) :
    bdfDispLTE M C K fExt u v k t Δt =
      imexImplicitDisp M C K 0 (fExt (t + Δt)) k Δt
        (exactHistory u t Δt k) (exactHistory v t Δt k) - u (t + Δt) := rfl

/-- Conventional BDF`k` velocity local truncation error `v_{n+1}^{IM} - v(t + Δt)` in linear
structural dynamics (`fNL = 0`) starting from exact history at time `t`. -/
noncomputable def bdfVelLTE {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fExt u v : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (t Δt : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  imexImplicitVel M C K 0 (fExt (t + Δt)) k Δt
    (exactHistory u t Δt k) (exactHistory v t Δt k) - v (t + Δt)

/-- Definitional unfolding of `bdfVelLTE`. -/
lemma bdfVelLTE_def {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fExt u v : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (t Δt : ℝ) :
    bdfVelLTE M C K fExt u v k t Δt =
      imexImplicitVel M C K 0 (fExt (t + Δt)) k Δt
        (exactHistory u t Δt k) (exactHistory v t Δt k) - v (t + Δt) := rfl

/-! ### 2. BDF$k$ Polynomial Moments and Backward-Difference Defect -/

/-- Exact identity `∑ j : Fin k, bdfHistoryWeight k j = harmonic k` ensuring zero-order consistency
of the BDF`k` backward-difference operator. -/
theorem sum_bdfHistoryWeight (k : ℕ) :
    ∑ j : Fin k, bdfHistoryWeight k j = (harmonic k : ℝ) := by
  have hrange : ∀ n : ℕ,
      ∑ j ∈ Finset.range n,
          (-1 : ℝ) ^ j * (1 / ((j : ℝ) + 1)) * (Nat.choose n (j + 1) : ℝ) =
        (harmonic n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have split_term : ∀ j : ℕ,
          (-1 : ℝ) ^ j * (1 / ((j : ℝ) + 1)) * (Nat.choose (m + 1) (j + 1) : ℝ) =
            (-1 : ℝ) ^ j * (1 / ((j : ℝ) + 1)) * (Nat.choose m j : ℝ) +
              (-1 : ℝ) ^ j * (1 / ((j : ℝ) + 1)) * (Nat.choose m (j + 1) : ℝ) := fun j ↦ by
        rw [Nat.choose_succ_succ' m j, Nat.cast_add]; ring
      simp_rw [split_term, Finset.sum_add_distrib]
      have hsecond :
          ∑ j ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ j * (1 / ((j : ℝ) + 1)) * (Nat.choose m (j + 1) : ℝ) =
            (harmonic m : ℝ) := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero,
          mul_zero, add_zero, ih]
      have hbinom :
          ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (Nat.choose (m + 1) (j + 1) : ℝ) = 1 := by
        have hzero : ((-1 : ℝ) + (1 : ℝ)) ^ (m + 1) = 0 := by simp
        rw [add_pow, Finset.sum_range_succ'] at hzero
        simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at hzero
        have hsum :
            (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (j + 1) * (Nat.choose (m + 1) (j + 1) : ℝ)) =
              -(∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (Nat.choose (m + 1) (j + 1) : ℝ)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
        linarith
      have hfirst :
          ∑ j ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ j * (1 / ((j : ℝ) + 1)) * (Nat.choose m j : ℝ) =
            ((m : ℝ) + 1)⁻¹ := by
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        apply mul_left_cancel₀ hm1
        rw [Finset.mul_sum, mul_inv_cancel₀ hm1]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hbinom
        have hnat : (m + 1) * Nat.choose m j = Nat.choose (m + 1) (j + 1) * (j + 1) := by
          have hcm := Nat.choose_mul (n := m + 1) (k := j + 1) (s := 1)
            (Nat.succ_le_succ (Nat.zero_le j))
          simpa [Nat.choose_one_right] using hcm.symm
        have hchoose : ((m : ℝ) + 1) * (Nat.choose m j : ℝ) =
            (Nat.choose (m + 1) (j + 1) : ℝ) * ((j : ℝ) + 1) := by
          exact_mod_cast hnat
        have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
        calc
          ((m : ℝ) + 1) * ((-1 : ℝ) ^ j * (1 / ((j : ℝ) + 1)) * (Nat.choose m j : ℝ)) =
              (-1 : ℝ) ^ j * (1 / ((j : ℝ) + 1)) * (((m : ℝ) + 1) * (Nat.choose m j : ℝ)) := by
            ring
          _ = (-1 : ℝ) ^ j * (1 / ((j : ℝ) + 1)) *
              ((Nat.choose (m + 1) (j + 1) : ℝ) * ((j : ℝ) + 1)) := by rw [hchoose]
          _ = (-1 : ℝ) ^ j * (Nat.choose (m + 1) (j + 1) : ℝ) := by field_simp [hj1]
      rw [hfirst, hsecond, harmonic_succ, Rat.cast_add]
      push_cast
      ring
  have hfin : ∑ j : Fin k, bdfHistoryWeight k j =
      ∑ j : Fin k, (-1 : ℝ) ^ (j : ℕ) * (1 / (((j : ℕ) : ℝ) + 1)) *
        (Nat.choose k ((j : ℕ) + 1) : ℝ) :=
    Finset.sum_congr rfl fun j _ ↦ bdfHistoryWeight_def k j
  rw [hfin, Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ (-1 : ℝ) ^ j * (1 / ((j : ℝ) + 1)) * (Nat.choose k (j + 1) : ℝ)) k, hrange k]

private noncomputable def bdfPoly (k : ℕ) : Polynomial ℝ :=
  Polynomial.C (harmonic k : ℝ) -
    ∑ j : Fin k, Polynomial.C (bdfHistoryWeight k j) * Polynomial.X ^ ((j : ℕ) + 1)

private noncomputable def thetaOp (P : Polynomial ℝ) : Polynomial ℝ :=
  -Polynomial.X * Polynomial.derivative P

private lemma thetaOp_add (P Q : Polynomial ℝ) :
    thetaOp (P + Q) = thetaOp P + thetaOp Q := by
  simp only [thetaOp, Polynomial.derivative_add, mul_add]

private lemma thetaOp_sub (P Q : Polynomial ℝ) :
    thetaOp (P - Q) = thetaOp P - thetaOp Q := by
  simp only [thetaOp, Polynomial.derivative_sub, mul_sub]

private lemma thetaOp_C_mul (c : ℝ) (P : Polynomial ℝ) :
    thetaOp (Polynomial.C c * P) = Polynomial.C c * thetaOp P := by
  simp only [thetaOp, Polynomial.derivative_C_mul]; ring

private lemma thetaOp_C (c : ℝ) : thetaOp (Polynomial.C c) = 0 := by simp [thetaOp]

private lemma thetaOp_mul (P Q : Polynomial ℝ) :
    thetaOp (P * Q) = thetaOp P * Q + P * thetaOp Q := by
  simp only [thetaOp, Polynomial.derivative_mul]; ring

private lemma thetaOp_X_pow (r : ℕ) :
    thetaOp (Polynomial.X ^ r) = Polynomial.C (-(r : ℝ)) * Polynomial.X ^ r := by
  rcases r with _ | n
  · simp [thetaOp]
  · simp only [thetaOp, Polynomial.derivative_X_pow, Nat.add_sub_cancel, map_neg, map_natCast]
    ring

private lemma thetaOp_iterate_C_succ (c : ℝ) (m : ℕ) :
    thetaOp^[m + 1] (Polynomial.C c) = 0 := by
  induction m with
  | zero => exact thetaOp_C c
  | succ n ih => rw [Function.iterate_succ_apply' thetaOp (n + 1), ih]; simp [thetaOp]

private lemma thetaOp_iterate_sub (m : ℕ) (P Q : Polynomial ℝ) :
    thetaOp^[m] (P - Q) = thetaOp^[m] P - thetaOp^[m] Q := by
  induction m with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, thetaOp_sub]

private lemma thetaOp_iterate_monomial_sum (k m : ℕ) :
    thetaOp^[m]
        (∑ j : Fin k, Polynomial.C (bdfHistoryWeight k j) * Polynomial.X ^ ((j : ℕ) + 1)) =
      ∑ j : Fin k,
        Polynomial.C (bdfHistoryWeight k j * (-((j : ℝ) + 1)) ^ m) *
          Polynomial.X ^ ((j : ℕ) + 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hsum : ∀ (s : Finset (Fin k)) (f : Fin k → Polynomial ℝ),
        thetaOp (∑ j ∈ s, f j) = ∑ j ∈ s, thetaOp (f j) := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simpa using thetaOp_C 0
      | cons a s _ ihs => rw [Finset.sum_cons, Finset.sum_cons, thetaOp_add, ihs]
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [thetaOp_C_mul, thetaOp_X_pow, ← mul_assoc, ← Polynomial.C_mul, pow_succ]
    congr 2
    push_cast
    ring

private lemma eval_one_thetaOp_iterate_bdfPoly (k m : ℕ) :
    (thetaOp^[m + 1] (bdfPoly k)).eval 1 =
      -∑ j : Fin k, bdfHistoryWeight k j * (-((j : ℝ) + 1)) ^ (m + 1) := by
  rw [bdfPoly, thetaOp_iterate_sub, thetaOp_iterate_C_succ, zero_sub,
    thetaOp_iterate_monomial_sum, Polynomial.eval_neg, ← Polynomial.coe_evalRingHom, map_sum]
  simp

private lemma thetaOp_bdfPoly (k : ℕ) :
    thetaOp (bdfPoly k) = 1 - (1 - Polynomial.X) ^ k := by
  let S : Polynomial ℝ :=
    ∑ j : Fin k, Polynomial.C (bdfHistoryWeight k j) * Polynomial.X ^ ((j : ℕ) + 1)
  have h1 : thetaOp (bdfPoly k) =
      ∑ j ∈ Finset.range k,
        Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose k (j + 1) : ℝ)) * Polynomial.X ^ (j + 1) := by
    have hstep := thetaOp_iterate_sub 1 (Polynomial.C (harmonic k : ℝ)) S
    simp only [Function.iterate_one] at hstep
    rw [bdfPoly, show _ - _ = Polynomial.C (harmonic k : ℝ) - S from rfl, hstep, thetaOp_C,
      zero_sub, show thetaOp S = thetaOp^[1] S from rfl, thetaOp_iterate_monomial_sum,
      ← Finset.sum_neg_distrib]
    have hfin :
        ∑ j : Fin k,
            -(Polynomial.C (bdfHistoryWeight k j * (-((j : ℝ) + 1)) ^ 1) *
              Polynomial.X ^ ((j : ℕ) + 1)) =
          ∑ j : Fin k,
            Polynomial.C ((-1 : ℝ) ^ (j : ℕ) * (Nat.choose k ((j : ℕ) + 1) : ℝ)) *
              Polynomial.X ^ ((j : ℕ) + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hcoef : -(bdfHistoryWeight k j * (-((j : ℝ) + 1)) ^ 1) =
          (-1 : ℝ) ^ (j : ℕ) * (Nat.choose k ((j : ℕ) + 1) : ℝ) := by
        rw [bdfHistoryWeight_def]; field_simp [hj1]
      rw [← neg_mul, ← Polynomial.C_neg, hcoef]
    rw [hfin, Fin.sum_univ_eq_sum_range
      (fun j : ℕ ↦ Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose k (j + 1) : ℝ)) *
        Polynomial.X ^ (j + 1)) k]
  have h2 : (1 - Polynomial.X : Polynomial ℝ) ^ k =
      1 - ∑ j ∈ Finset.range k,
        Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose k (j + 1) : ℝ)) * Polynomial.X ^ (j + 1) := by
    rw [show (1 - Polynomial.X : Polynomial ℝ) = -Polynomial.X + 1 by ring, add_pow,
      Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
    rw [sub_eq_add_neg, add_comm 1, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_eq_neg_one_mul (Polynomial.X : Polynomial ℝ), mul_pow, pow_succ (-1 : Polynomial ℝ)]
    simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1,
      Polynomial.C_eq_natCast]
    ring
  rw [h1, h2]
  ring

private lemma thetaOp_one_sub_X_pow (s : ℕ) :
    thetaOp ((1 - Polynomial.X) ^ (s + 1)) =
      (1 - Polynomial.X) ^ s * (Polynomial.C ((s : ℝ) + 1) * Polynomial.X) := by
  have hbase : thetaOp (1 - Polynomial.X) = Polynomial.X := by
    simp [thetaOp]
  induction s with
  | zero => simp [hbase]
  | succ r ih =>
    rw [pow_succ (1 - Polynomial.X) (r + 1), thetaOp_mul, ih, hbase]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

private lemma exists_thetaOp_iterate_one_sub_X_pow {k n : ℕ} (hn : n ≤ k) :
    ∃ P : Polynomial ℝ,
      thetaOp^[n] ((1 - Polynomial.X) ^ k) = (1 - Polynomial.X) ^ (k - n) * P ∧
        P.eval 1 = (Nat.descFactorial k n : ℝ) := by
  induction n with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨P, hP, heval⟩ := ih (Nat.le_of_succ_le hn)
    have hsub : k - m = (k - (m + 1)) + 1 := by omega
    refine ⟨Polynomial.C (((k - (m + 1) : ℕ) : ℝ) + 1) * Polynomial.X * P +
      (1 - Polynomial.X) * thetaOp P, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hP, hsub, thetaOp_mul, thetaOp_one_sub_X_pow]; ring
    · have hcast : (((k - (m + 1) : ℕ) : ℝ) + 1) = ((k - m : ℕ) : ℝ) := by
        exact_mod_cast hsub.symm
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_sub, Polynomial.eval_one, sub_self, zero_mul, add_zero, mul_one]
      rw [hcast, heval, Nat.descFactorial_succ, Nat.cast_mul]

/-- First moment identity `∑ j : Fin k, bdfHistoryWeight k j * (-(j + 1)) = -1` for `1 ≤ k`. -/
theorem sum_bdfHistoryWeight_mul_neg_lag {k : ℕ} (hk : 1 ≤ k) :
    ∑ j : Fin k, bdfHistoryWeight k j * (-((j : ℝ) + 1)) = -1 := by
  have heval := eval_one_thetaOp_iterate_bdfPoly k 0
  simp only [zero_add, Function.iterate_one, pow_one] at heval
  have h1 : (thetaOp (bdfPoly k)).eval 1 = 1 := by
    rw [thetaOp_bdfPoly, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self,
      zero_pow (Nat.pos_iff_ne_zero.mp hk), sub_zero]
  linarith

/-- Vanishing intermediate moment identities
`∑ j : Fin k, bdfHistoryWeight k j * (-(j + 1))^m = 0` for `2 ≤ m ≤ k`. -/
theorem sum_bdfHistoryWeight_mul_neg_lag_pow_eq_zero {k m : ℕ} (hm2 : 2 ≤ m) (hmk : m ≤ k) :
    ∑ j : Fin k, bdfHistoryWeight k j * (-((j : ℝ) + 1)) ^ m = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hn_lt : n + 1 < k := by omega
  have heval := eval_one_thetaOp_iterate_bdfPoly k (n + 1)
  have hstep : thetaOp^[n + 2] (bdfPoly k) = -thetaOp^[n + 1] ((1 - Polynomial.X) ^ k) := by
    rw [show n + 2 = (n + 1) + 1 from rfl, Function.iterate_succ_apply, thetaOp_bdfPoly,
      ← Polynomial.C_1, thetaOp_iterate_sub, thetaOp_iterate_C_succ, zero_sub]
  obtain ⟨P, hP, _⟩ := exists_thetaOp_iterate_one_sub_X_pow hn_lt.le
  have hpos : k - (n + 1) ≠ 0 := by omega
  have h0 : (thetaOp^[n + 2] (bdfPoly k)).eval 1 = 0 := by
    rw [hstep, hP, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_pow hpos,
      zero_mul, neg_zero]
  linarith

/-- Leading truncation moment identity
`∑ j : Fin k, bdfHistoryWeight k j * (-(j + 1))^(k + 1) = k!` for `1 ≤ k`. -/
theorem sum_bdfHistoryWeight_mul_neg_lag_pow_succ {k : ℕ} (hk : 1 ≤ k) :
    ∑ j : Fin k, bdfHistoryWeight k j * (-((j : ℝ) + 1)) ^ (k + 1) = (Nat.factorial k : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have heval := eval_one_thetaOp_iterate_bdfPoly (n + 1) (n + 1)
  have hstep :
      thetaOp^[n + 2] (bdfPoly (n + 1)) = -thetaOp^[n + 1] ((1 - Polynomial.X) ^ (n + 1)) := by
    rw [show n + 2 = (n + 1) + 1 from rfl, Function.iterate_succ_apply, thetaOp_bdfPoly,
      ← Polynomial.C_1, thetaOp_iterate_sub, thetaOp_iterate_C_succ, zero_sub]
  obtain ⟨P, hP, hPeval⟩ := exists_thetaOp_iterate_one_sub_X_pow (le_rfl : n + 1 ≤ n + 1)
  rw [Nat.sub_self, pow_zero, one_mul] at hP
  rw [Nat.descFactorial_self] at hPeval
  have hval : (thetaOp^[n + 2] (bdfPoly (n + 1))).eval 1 = -(Nat.factorial (n + 1) : ℝ) := by
    rw [hstep, hP, Polynomial.eval_neg, hPeval]
  linarith

private lemma exists_norm_sub_taylorWithinEval_univ_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (a b : ℝ) :
    ∃ C ≥ 0, ∀ x₀ ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b,
      ‖f x - taylorWithinEval f n Set.univ x₀ x‖ ≤ C * |x - x₀| ^ (n + 1) := by
  rcases lt_or_ge b a with hba | hab
  · refine ⟨0, le_rfl, fun x₀ hx₀ _ _ ↦ ?_⟩
    exfalso; linarith [hx₀.1, hx₀.2]
  · have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
    have hcont : Continuous fun y ↦ ‖iteratedDeriv (n + 1) f y‖ :=
      (hf.continuous_iteratedDeriv' (n + 1)).norm
    obtain ⟨ym, _, hym⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
    let M := ‖iteratedDeriv (n + 1) f ym‖
    refine ⟨M / (Nat.factorial n : ℝ), by positivity, fun x₀ hx₀ x hx ↦ ?_⟩
    let s := Set.Icc (min x₀ x) (max x₀ x)
    have hs_sub : s ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (le_min hx₀.1 hx.1) (max_le hx₀.2 hx.2)
    have hderiv_univ : ∀ y : ℝ,
        HasDerivAt (fun z ↦ taylorWithinEval f n Set.univ z x)
          (((Nat.factorial n : ℝ)⁻¹ * (x - y) ^ n) • iteratedDeriv (n + 1) f y) y := by
      intro y
      have hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin n f Set.univ) Set.univ y := by
        rw [iteratedDerivWithin_univ]
        exact (hf.differentiable_iteratedDeriv' n y).differentiableWithinAt
      have hd := hasDerivWithinAt_taylorWithinEval (x := x) uniqueDiffOn_univ Filter.univ_mem
        (Set.mem_univ y) Set.Subset.rfl hf.of_succ.contDiffOn hdiff
      rw [iteratedDerivWithin_univ, hasDerivWithinAt_univ] at hd
      exact hd
    have hbound : ∀ z ∈ s,
        ‖((Nat.factorial n : ℝ)⁻¹ * (x - z) ^ n) • iteratedDeriv (n + 1) f z‖ ≤
          (Nat.factorial n : ℝ)⁻¹ * |x - x₀| ^ n * M := by
      intro z hz
      have hxz : |x - z| ≤ |x - x₀| := by
        rcases hz with ⟨hz1, hz2⟩
        rcases le_total x₀ x with hle | hle
        · rw [min_eq_left hle] at hz1; rw [max_eq_right hle] at hz2
          rw [abs_of_nonneg (sub_nonneg.mpr hz2), abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
        · rw [min_eq_right hle] at hz1; rw [max_eq_left hle] at hz2
          rw [abs_of_nonpos (sub_nonpos.mpr hz1), abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
      have hc_nonneg : 0 ≤ (Nat.factorial n : ℝ)⁻¹ :=
        inv_nonneg.mpr (Nat.cast_nonneg n.factorial)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg n.factorial)]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg (x - z)) hxz n) hc_nonneg)
        (hym (hs_sub hz)) (norm_nonneg (iteratedDeriv (n + 1) f z))
        (mul_nonneg hc_nonneg (pow_nonneg (abs_nonneg (x - x₀)) n))
    have hconv : Convex ℝ (Set.Icc (min x₀ x) (max x₀ x)) := convex_Icc (min x₀ x) (max x₀ x)
    have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z ↦ taylorWithinEval f n Set.univ z x)
      (fun z _ ↦ (hderiv_univ z).hasDerivWithinAt) hbound
      ⟨min_le_left x₀ x, le_max_left x₀ x⟩ ⟨min_le_right x₀ x, le_max_right x₀ x⟩
    rw [taylorWithinEval_self, Real.norm_eq_abs] at hmvt
    refine hmvt.trans_eq ?_
    rw [pow_succ]; ring

private lemma bdf_taylor_combination_eq {d : ℕ} (w : ℝ → EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : 1 ≤ k) (t Δt : ℝ) :
    (harmonic k : ℝ) • w (t + Δt) -
        ∑ j : Fin k, bdfHistoryWeight k j •
          taylorWithinEval w (k + 1) Set.univ (t + Δt) (t - (j : ℝ) * Δt) =
      Δt • deriv w (t + Δt) -
        (((k + 1 : ℝ))⁻¹ * Δt ^ (k + 1)) • iteratedDeriv (k + 1) w (t + Δt) := by
  have hlag : ∀ j : Fin k, (t - (j : ℝ) * Δt) - (t + Δt) = (-((j : ℝ) + 1)) * Δt := fun j ↦ by
    ring
  simp_rw [taylor_within_apply, iteratedDerivWithin_univ, hlag, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, iteratedDeriv_zero,
    ← Finset.sum_smul]
  have hm0 : (∑ j : Fin k, bdfHistoryWeight k j) • w (t + Δt) =
      (harmonic k : ℝ) • w (t + Δt) := by rw [sum_bdfHistoryWeight]
  have hmid :
      ∑ m ∈ Finset.range k,
        (∑ j : Fin k, bdfHistoryWeight k j *
            ((Nat.factorial (m + 1) : ℝ)⁻¹ * ((-((j : ℝ) + 1)) * Δt) ^ (m + 1))) •
          iteratedDeriv (m + 1) w (t + Δt) =
        (-Δt) • deriv w (t + Δt) := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have hzero :
        ∑ i ∈ Finset.range n,
          (∑ j : Fin (n + 1), bdfHistoryWeight (n + 1) j *
              ((Nat.factorial (i + 2) : ℝ)⁻¹ * ((-((j : ℝ) + 1)) * Δt) ^ (i + 2))) •
            iteratedDeriv (i + 2) w (t + Δt) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hfactor :
          ∑ j : Fin (n + 1), bdfHistoryWeight (n + 1) j *
              ((Nat.factorial (i + 2) : ℝ)⁻¹ * ((-((j : ℝ) + 1)) * Δt) ^ (i + 2)) =
            ((Nat.factorial (i + 2) : ℝ)⁻¹ * Δt ^ (i + 2)) *
              ∑ j : Fin (n + 1), bdfHistoryWeight (n + 1) j * (-((j : ℝ) + 1)) ^ (i + 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
      rw [hfactor, sum_bdfHistoryWeight_mul_neg_lag_pow_eq_zero (by omega) (by omega),
        mul_zero, zero_smul]
    rw [hzero, zero_add]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_one,
      iteratedDeriv_one]
    have hm1 :
        ∑ j : Fin (n + 1), bdfHistoryWeight (n + 1) j * ((-((j : ℝ) + 1)) * Δt) = -Δt := by
      have hfac :
          ∑ j : Fin (n + 1), bdfHistoryWeight (n + 1) j * ((-((j : ℝ) + 1)) * Δt) =
            (∑ j : Fin (n + 1), bdfHistoryWeight (n + 1) j * (-((j : ℝ) + 1))) * Δt := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfac, sum_bdfHistoryWeight_mul_neg_lag hk, neg_one_mul]
    rw [hm1]
  have htop :
      ∑ j : Fin k, bdfHistoryWeight k j *
          ((Nat.factorial (k + 1) : ℝ)⁻¹ * ((-((j : ℝ) + 1)) * Δt) ^ (k + 1)) =
        ((k + 1 : ℝ))⁻¹ * Δt ^ (k + 1) := by
    have hfac :
        ∑ j : Fin k, bdfHistoryWeight k j *
            ((Nat.factorial (k + 1) : ℝ)⁻¹ * ((-((j : ℝ) + 1)) * Δt) ^ (k + 1)) =
          ((Nat.factorial (k + 1) : ℝ)⁻¹ * Δt ^ (k + 1)) *
            ∑ j : Fin k, bdfHistoryWeight k j * (-((j : ℝ) + 1)) ^ (k + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [hfac, sum_bdfHistoryWeight_mul_neg_lag_pow_succ hk, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp [hfk, hk1]
  rw [hm0, hmid, htop, neg_smul]
  abel

private lemma eventually_Ioc_mem_nhdsWithin_Ioi :
    ∀ᶠ Δt : ℝ in nhdsWithin 0 (Set.Ioi 0), Δt ∈ Set.Ioc (0 : ℝ) 1 := by
  have h1 : Set.Iio (1 : ℝ) ∈ nhds (0 : ℝ) := Iio_mem_nhds zero_lt_one
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with Δt hpos hlt
  exact ⟨hpos, le_of_lt hlt⟩

private lemma isBigO_pow_le_Ioi {m n : ℕ} (hmn : m ≤ n) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt : ℝ ↦ Δt ^ n) (fun Δt : ℝ ↦ Δt ^ m) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_Ioc_mem_nhdsWithin_Ioi] with Δt hΔt
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hΔt.1 n),
    abs_of_pos (pow_pos hΔt.1 m)]
  exact pow_le_pow_of_le_one hΔt.1.le hΔt.2 hmn

/-- `k`-th order backward-difference defect expansion: for any `C^{k+2}` trajectory `w`,
`bdfDiff k Δt (w (t + Δt)) (exactHistory w t Δt k) - deriv w (t + Δt)` equals
`-((1 / (k + 1)) * Δt^k) • iteratedDeriv (k + 1) w t` up to `O(Δt^{k+1})` as `Δt → 0+`. -/
theorem isBigO_bdfDiff_sub_deriv {d : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin d)}
    {k : ℕ} (hk : 1 ≤ k) (hw : ContDiff ℝ (k + 2 : ℕ) w) (t : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ bdfDiff k Δt (w (t + Δt)) (exactHistory w t Δt k) - deriv w (t + Δt) +
        ((1 / ((k + 1 : ℝ))) * Δt ^ k) • iteratedDeriv (k + 1) w t)
      (fun Δt ↦ Δt ^ (k + 1)) := by
  obtain ⟨Cw, _, hCw⟩ := exists_norm_sub_taylorWithinEval_univ_le (n := k + 1) hw
    (t - (k : ℝ)) (t + 1)
  have hw_k1 : ContDiff ℝ (0 + 1 : ℕ) (iteratedDeriv (k + 1) w) :=
    (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hw).2
  obtain ⟨Cd, _, hCd⟩ := exists_norm_sub_taylorWithinEval_univ_le (n := 0) hw_k1
    (t - (k : ℝ)) (t + 1)
  let B : ℝ :=
    (∑ j : Fin k, |bdfHistoryWeight k j| * (Cw * ((j : ℝ) + 1) ^ (k + 2))) +
      ((k + 1 : ℝ))⁻¹ * Cd
  refine Asymptotics.IsBigO.of_bound B ?_
  filter_upwards [eventually_Ioc_mem_nhdsWithin_Ioi] with Δt ⟨hΔt0, hΔt1⟩
  have hne : Δt ≠ 0 := hΔt0.ne'
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have ht_mem : t ∈ Set.Icc (t - (k : ℝ)) (t + 1) := ⟨by linarith, by linarith⟩
  have ht1_mem : t + Δt ∈ Set.Icc (t - (k : ℝ)) (t + 1) := ⟨by linarith, by linarith⟩
  have hrem_eq :
      bdfDiff k Δt (w (t + Δt)) (exactHistory w t Δt k) - deriv w (t + Δt) +
          ((1 / ((k + 1 : ℝ))) * Δt ^ k) • iteratedDeriv (k + 1) w t =
        -(1 / Δt) • (∑ j : Fin k, bdfHistoryWeight k j •
            (w (t - (j : ℝ) * Δt) -
              taylorWithinEval w (k + 1) Set.univ (t + Δt) (t - (j : ℝ) * Δt))) -
          (((k + 1 : ℝ))⁻¹ * Δt ^ k) •
            (iteratedDeriv (k + 1) w (t + Δt) - iteratedDeriv (k + 1) w t) := by
    rw [bdfDiff_def, bdfHistorySum_def]
    simp only [exactHistory_apply]
    have hsplit :
        ∑ j : Fin k, bdfHistoryWeight k j • w (t - (j : ℝ) * Δt) =
          (∑ j : Fin k, bdfHistoryWeight k j •
              taylorWithinEval w (k + 1) Set.univ (t + Δt) (t - (j : ℝ) * Δt)) +
            ∑ j : Fin k, bdfHistoryWeight k j •
              (w (t - (j : ℝ) * Δt) -
                taylorWithinEval w (k + 1) Set.univ (t + Δt) (t - (j : ℝ) * Δt)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_add, add_sub_cancel]
    rw [hsplit, sub_add_eq_sub_sub, bdf_taylor_combination_eq w hk t Δt, smul_sub, smul_sub,
      smul_smul, smul_smul]
    have hc1 : (1 / Δt) * Δt = 1 := one_div_mul_cancel hne
    have hc2 : (1 / Δt) * (((k + 1 : ℝ))⁻¹ * Δt ^ (k + 1)) = ((k + 1 : ℝ))⁻¹ * Δt ^ k := by
      rw [pow_succ]; field_simp [hne]
    rw [hc1, one_smul, hc2, one_div ((k + 1 : ℝ)), smul_sub, neg_smul]
    abel
  rw [hrem_eq]
  have hsum_bound :
      ‖-(1 / Δt) • ∑ j : Fin k, bdfHistoryWeight k j •
          (w (t - (j : ℝ) * Δt) -
            taylorWithinEval w (k + 1) Set.univ (t + Δt) (t - (j : ℝ) * Δt))‖ ≤
        (∑ j : Fin k, |bdfHistoryWeight k j| * (Cw * ((j : ℝ) + 1) ^ (k + 2))) *
          Δt ^ (k + 1) := by
    rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hΔt0)]
    have hinner :
        ‖∑ j : Fin k, bdfHistoryWeight k j •
            (w (t - (j : ℝ) * Δt) -
              taylorWithinEval w (k + 1) Set.univ (t + Δt) (t - (j : ℝ) * Δt))‖ ≤
          (∑ j : Fin k, |bdfHistoryWeight k j| * (Cw * ((j : ℝ) + 1) ^ (k + 2))) *
            Δt ^ (k + 2) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj_le : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr j.isLt.le
      have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hj_mem : t - (j : ℝ) * Δt ∈ Set.Icc (t - (k : ℝ)) (t + 1) := by
        refine ⟨?_, by nlinarith⟩
        have hmul : (j : ℝ) * Δt ≤ (k : ℝ) * 1 := mul_le_mul hj_le hΔt1 hΔt0.le hk0
        linarith
      have hpt := hCw (t + Δt) ht1_mem (t - (j : ℝ) * Δt) hj_mem
      have habs : |(t - (j : ℝ) * Δt) - (t + Δt)| = ((j : ℝ) + 1) * Δt := by
        rw [show (t - (j : ℝ) * Δt) - (t + Δt) = -(((j : ℝ) + 1) * Δt) by ring, abs_neg,
          abs_of_pos (by positivity)]
      rw [habs, mul_pow] at hpt
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |bdfHistoryWeight k j| *
            ‖w (t - (j : ℝ) * Δt) -
              taylorWithinEval w (k + 1) Set.univ (t + Δt) (t - (j : ℝ) * Δt)‖ ≤
            |bdfHistoryWeight k j| * (Cw * (((j : ℝ) + 1) ^ (k + 2) * Δt ^ (k + 2))) :=
          mul_le_mul_of_nonneg_left hpt (abs_nonneg _)
        _ = |bdfHistoryWeight k j| * (Cw * ((j : ℝ) + 1) ^ (k + 2)) * Δt ^ (k + 2) := by ring
    calc
      (1 / Δt) * ‖∑ j : Fin k, bdfHistoryWeight k j •
          (w (t - (j : ℝ) * Δt) -
            taylorWithinEval w (k + 1) Set.univ (t + Δt) (t - (j : ℝ) * Δt))‖ ≤
          (1 / Δt) *
            ((∑ j : Fin k, |bdfHistoryWeight k j| * (Cw * ((j : ℝ) + 1) ^ (k + 2))) *
              Δt ^ (k + 2)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (∑ j : Fin k, |bdfHistoryWeight k j| * (Cw * ((j : ℝ) + 1) ^ (k + 2))) *
          Δt ^ (k + 1) := by
        set S := ∑ j : Fin k, |bdfHistoryWeight k j| * (Cw * ((j : ℝ) + 1) ^ (k + 2))
        rw [pow_succ Δt (k + 1)]
        field_simp [hne]
  have hshift_bound :
      ‖(((k + 1 : ℝ))⁻¹ * Δt ^ k) •
          (iteratedDeriv (k + 1) w (t + Δt) - iteratedDeriv (k + 1) w t)‖ ≤
        (((k + 1 : ℝ))⁻¹ * Cd) * Δt ^ (k + 1) := by
    have hpt := hCd t ht_mem (t + Δt) ht1_mem
    simp only [zero_add, taylor_within_zero_eval, pow_one, add_sub_cancel_left,
      abs_of_pos hΔt0] at hpt
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc
      (((k + 1 : ℝ))⁻¹ * Δt ^ k) *
          ‖iteratedDeriv (k + 1) w (t + Δt) - iteratedDeriv (k + 1) w t‖ ≤
          (((k + 1 : ℝ))⁻¹ * Δt ^ k) * (Cd * Δt) :=
        mul_le_mul_of_nonneg_left hpt (by positivity)
      _ = (((k + 1 : ℝ))⁻¹ * Cd) * Δt ^ (k + 1) := by rw [pow_succ]; ring
  rw [Real.norm_eq_abs, abs_of_pos (pow_pos hΔt0 (k + 1))]
  calc
    ‖-(1 / Δt) • (∑ j : Fin k, bdfHistoryWeight k j •
          (w (t - (j : ℝ) * Δt) -
            taylorWithinEval w (k + 1) Set.univ (t + Δt) (t - (j : ℝ) * Δt))) -
        (((k + 1 : ℝ))⁻¹ * Δt ^ k) •
          (iteratedDeriv (k + 1) w (t + Δt) - iteratedDeriv (k + 1) w t)‖ ≤
        (∑ j : Fin k, |bdfHistoryWeight k j| * (Cw * ((j : ℝ) + 1) ^ (k + 2))) * Δt ^ (k + 1) +
          (((k + 1 : ℝ))⁻¹ * Cd) * Δt ^ (k + 1) :=
      (norm_sub_le _ _).trans (add_le_add hsum_bound hshift_bound)
    _ = B * Δt ^ (k + 1) := (add_mul _ _ _).symm

/-! ### 3. Conventional BDF$k$ Local Truncation Error -/

private lemma deriv_eq_of_isStructuralSolution {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)}
    (hODE : IsStructuralSolution M C K 0 fExt u v a) :
    v = deriv u ∧ a = deriv v := by
  rw [isStructuralSolution_iff] at hODE
  exact ⟨funext fun s ↦ ((satisfiesStructuralODEAt_iff ..).mp (hODE s)).1.deriv.symm,
    funext fun s ↦ ((satisfiesStructuralODEAt_iff ..).mp (hODE s)).2.1.deriv.symm⟩

private lemma norm_le_of_posDef_combo {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.PosSemidef) (hK : K.PosSemidef) {cM : ℝ} (hcM : 0 < cM)
    (hcoer : ∀ x : EuclideanSpace ℝ (Fin d), cM * ‖x‖ ^ 2 ≤ inner ℝ x (Matrix.toEuclideanLin M x))
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ (1 / (cM * α)) *
      ‖α • Matrix.toEuclideanLin M x + β • Matrix.toEuclideanLin C x +
        γ • Matrix.toEuclideanLin K x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hlow : (cM * α) * ‖x‖ ^ 2 ≤
        inner ℝ x (α • Matrix.toEuclideanLin M x + β • Matrix.toEuclideanLin C x +
          γ • Matrix.toEuclideanLin K x) := by
      simp only [inner_add_right, real_inner_smul_right]
      linarith [mul_le_mul_of_nonneg_left (hcoer x) hα.le,
        mul_nonneg hβ (inner_toEuclideanLin_nonneg hC x),
        mul_nonneg hγ (inner_toEuclideanLin_nonneg hK x)]
    have hcs := real_inner_le_norm x
      (α • Matrix.toEuclideanLin M x + β • Matrix.toEuclideanLin C x +
        γ • Matrix.toEuclideanLin K x)
    have hcomb : (cM * α * ‖x‖) * ‖x‖ ≤
        ‖α • Matrix.toEuclideanLin M x + β • Matrix.toEuclideanLin C x +
          γ • Matrix.toEuclideanLin K x‖ * ‖x‖ := by
      linarith [hlow, hcs, show (cM * α * ‖x‖) * ‖x‖ = (cM * α) * ‖x‖ ^ 2 by ring,
        mul_comm ‖x‖ ‖α • Matrix.toEuclideanLin M x + β • Matrix.toEuclideanLin C x +
          γ • Matrix.toEuclideanLin K x‖]
    have hdiv := le_of_mul_le_mul_right hcomb hx_pos
    have hcα : 0 < cM * α := mul_pos hcM hα
    calc
      ‖x‖ = (1 / (cM * α)) * (cM * α * ‖x‖) := by field_simp [hcα.ne']
      _ ≤ (1 / (cM * α)) *
          ‖α • Matrix.toEuclideanLin M x + β • Matrix.toEuclideanLin C x +
            γ • Matrix.toEuclideanLin K x‖ :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)

private lemma bdf_error_equilibrium {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk : 1 ≤ k)
    (hODE : IsStructuralSolution M C K 0 fExt u v a)
    (t : ℝ) {Δt : ℝ} (hΔt : 0 < Δt) :
    let uHist := exactHistory u t Δt k
    let vHist := exactHistory v t Δt k
    let eu := bdfDispLTE M C K fExt u v k t Δt
    let ev := bdfVelLTE M C K fExt u v k t Δt
    let δu := bdfDiff k Δt (u (t + Δt)) uHist - v (t + Δt)
    let δv := bdfDiff k Δt (v (t + Δt)) vHist - a (t + Δt)
    let H := (harmonic k : ℝ)
    (H ^ 2 • Matrix.toEuclideanLin M eu + (Δt * H) • Matrix.toEuclideanLin C eu +
        Δt ^ 2 • Matrix.toEuclideanLin K eu =
      -Δt • (H • Matrix.toEuclideanLin M δu + Δt • Matrix.toEuclideanLin M δv +
        Δt • Matrix.toEuclideanLin C δu)) ∧
      (H • Matrix.toEuclideanLin M ev + Δt • Matrix.toEuclideanLin C ev =
        -Δt • Matrix.toEuclideanLin M δv - Δt • Matrix.toEuclideanLin K eu) := by
  intro uHist vHist eu ev δu δv H
  have hne : Δt ≠ 0 := hΔt.ne'
  have him := imexImplicit_eq_fExtNext hM hC hK 0 (fExt (t + Δt)) hk hΔt uHist vHist
  simp only [Pi.zero_apply, add_zero] at him
  have hex := ((satisfiesStructuralODEAt_iff ..).mp
    ((isStructuralSolution_iff ..).mp hODE (t + Δt))).2.2
  simp only [Pi.zero_apply, add_zero] at hex
  let aIM := imexImplicitAcc M C K 0 (fExt (t + Δt)) k Δt uHist vHist
  have hdiff_eq :
      Matrix.toEuclideanLin M (aIM - a (t + Δt)) + Matrix.toEuclideanLin C ev +
        Matrix.toEuclideanLin K eu = 0 := by
    have hsub :
        (Matrix.toEuclideanLin M aIM +
          Matrix.toEuclideanLin C (imexImplicitVel M C K 0 (fExt (t + Δt)) k Δt uHist vHist) +
          Matrix.toEuclideanLin K (imexImplicitDisp M C K 0 (fExt (t + Δt)) k Δt uHist vHist)) -
        (Matrix.toEuclideanLin M (a (t + Δt)) + Matrix.toEuclideanLin C (v (t + Δt)) +
          Matrix.toEuclideanLin K (u (t + Δt))) = 0 :=
      sub_eq_zero.mpr (him.trans hex.symm)
    dsimp only [eu, ev]
    rw [bdfDispLTE_def, bdfVelLTE_def]
    change Matrix.toEuclideanLin M (aIM - a (t + Δt)) +
      Matrix.toEuclideanLin C (imexImplicitVel M C K 0 (fExt (t + Δt)) k Δt uHist vHist -
        v (t + Δt)) +
      Matrix.toEuclideanLin K (imexImplicitDisp M C K 0 (fExt (t + Δt)) k Δt uHist vHist -
        u (t + Δt)) = 0
    simp only [map_sub]
    rw [← hsub]
    abel
  have hev_rel : ev = (H / Δt) • eu + δu := by
    dsimp [ev, eu, δu, H]
    rw [bdfVelLTE_def, imexImplicitVel_def, bdfDispLTE_def]
    have hsub := bdfDiff_sub_same_hist k Δt
      (imexImplicitDisp M C K 0 (fExt (t + Δt)) k Δt uHist vHist) (u (t + Δt)) uHist
    calc
      bdfDiff k Δt (imexImplicitDisp M C K 0 (fExt (t + Δt)) k Δt uHist vHist) uHist -
          v (t + Δt) =
        (bdfDiff k Δt (imexImplicitDisp M C K 0 (fExt (t + Δt)) k Δt uHist vHist) uHist -
            bdfDiff k Δt (u (t + Δt)) uHist) +
          (bdfDiff k Δt (u (t + Δt)) uHist - v (t + Δt)) := by abel
      _ = ((harmonic k : ℝ) / Δt) •
            (imexImplicitDisp M C K 0 (fExt (t + Δt)) k Δt uHist vHist - u (t + Δt)) +
          (bdfDiff k Δt (u (t + Δt)) uHist - v (t + Δt)) := by rw [hsub]
  have hea_rel : aIM - a (t + Δt) = (H / Δt) • ev + δv := by
    dsimp [aIM, ev, δv, H]
    rw [imexImplicitAcc_def, bdfVelLTE_def]
    have hsub := bdfDiff_sub_same_hist k Δt
      (imexImplicitVel M C K 0 (fExt (t + Δt)) k Δt uHist vHist) (v (t + Δt)) vHist
    calc
      bdfDiff k Δt (imexImplicitVel M C K 0 (fExt (t + Δt)) k Δt uHist vHist) vHist -
          a (t + Δt) =
        (bdfDiff k Δt (imexImplicitVel M C K 0 (fExt (t + Δt)) k Δt uHist vHist) vHist -
            bdfDiff k Δt (v (t + Δt)) vHist) +
          (bdfDiff k Δt (v (t + Δt)) vHist - a (t + Δt)) := by abel
      _ = ((harmonic k : ℝ) / Δt) •
            (imexImplicitVel M C K 0 (fExt (t + Δt)) k Δt uHist vHist - v (t + Δt)) +
          (bdfDiff k Δt (v (t + Δt)) vHist - a (t + Δt)) := by rw [hsub]
  have hv_sys :
      H • Matrix.toEuclideanLin M ev + Δt • Matrix.toEuclideanLin C ev =
        -Δt • Matrix.toEuclideanLin M δv - Δt • Matrix.toEuclideanLin K eu := by
    have hmul : Δt • (Matrix.toEuclideanLin M (aIM - a (t + Δt)) + Matrix.toEuclideanLin C ev +
        Matrix.toEuclideanLin K eu) = 0 := by rw [hdiff_eq, smul_zero]
    rw [hea_rel, map_add, map_smul, smul_add, smul_add, smul_add, smul_smul,
      mul_div_cancel₀ H hne] at hmul
    rw [neg_smul]
    calc
      H • Matrix.toEuclideanLin M ev + Δt • Matrix.toEuclideanLin C ev =
          (H • Matrix.toEuclideanLin M ev + Δt • Matrix.toEuclideanLin M δv +
            Δt • Matrix.toEuclideanLin C ev + Δt • Matrix.toEuclideanLin K eu) -
          Δt • Matrix.toEuclideanLin M δv - Δt • Matrix.toEuclideanLin K eu := by abel
      _ = -(Δt • Matrix.toEuclideanLin M δv) - Δt • Matrix.toEuclideanLin K eu := by
        rw [hmul]; abel
  refine ⟨?_, hv_sys⟩
  have hu_sys : Δt • (H • Matrix.toEuclideanLin M ev + Δt • Matrix.toEuclideanLin C ev) =
      Δt • (-Δt • Matrix.toEuclideanLin M δv - Δt • Matrix.toEuclideanLin K eu) := by
    rw [hv_sys]
  rw [hev_rel, map_add, map_smul, map_add, map_smul, neg_smul] at hu_sys
  simp only [smul_add, smul_sub, smul_neg, smul_smul] at hu_sys
  have hc1 : Δt * (H * (H / Δt)) = H ^ 2 := by field_simp [hne]
  have hc2 : Δt * (Δt * (H / Δt)) = Δt * H := by field_simp [hne]
  have hc3 : Δt * Δt = Δt ^ 2 := (sq Δt).symm
  rw [hc1, hc2, hc3] at hu_sys
  rw [neg_smul]
  simp only [smul_add, smul_smul, hc3]
  calc
    H ^ 2 • Matrix.toEuclideanLin M eu + (Δt * H) • Matrix.toEuclideanLin C eu +
        Δt ^ 2 • Matrix.toEuclideanLin K eu =
      ((H ^ 2 • Matrix.toEuclideanLin M eu + (Δt * H) • Matrix.toEuclideanLin M δu) +
          ((Δt * H) • Matrix.toEuclideanLin C eu + Δt ^ 2 • Matrix.toEuclideanLin C δu)) +
        Δt ^ 2 • Matrix.toEuclideanLin K eu -
        ((Δt * H) • Matrix.toEuclideanLin M δu + Δt ^ 2 • Matrix.toEuclideanLin C δu) := by abel
    _ = (-(Δt ^ 2 • Matrix.toEuclideanLin M δv) - Δt ^ 2 • Matrix.toEuclideanLin K eu) +
        Δt ^ 2 • Matrix.toEuclideanLin K eu -
        ((Δt * H) • Matrix.toEuclideanLin M δu + Δt ^ 2 • Matrix.toEuclideanLin C δu) := by
      rw [hu_sys]
    _ = -((Δt * H) • Matrix.toEuclideanLin M δu + Δt ^ 2 • Matrix.toEuclideanLin M δv +
        Δt ^ 2 • Matrix.toEuclideanLin C δu) := by abel

private lemma isBigO_clm_comp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {l : Filter ℝ} {f : ℝ → EuclideanSpace ℝ (Fin d)} {g : ℝ → ℝ}
    (hf : Asymptotics.IsBigO l f g) :
    Asymptotics.IsBigO l (fun Δt ↦ Matrix.toEuclideanLin A (f Δt)) g :=
  ((Matrix.toEuclideanLin A).toContinuousLinearMap.isBigO_comp f l).trans hf

private lemma isBigO_smul_const {d : ℕ} {l : Filter ℝ} {f g : ℝ → ℝ}
    (hf : Asymptotics.IsBigO l f g) (x : EuclideanSpace ℝ (Fin d)) :
    Asymptotics.IsBigO l (fun Δt ↦ f Δt • x) g := by
  have hx : Asymptotics.IsBigO l (fun _ : ℝ ↦ x) (fun _ ↦ (1 : ℝ)) :=
    Asymptotics.IsBigO.of_bound ‖x‖ (Filter.Eventually.of_forall fun _ ↦ by simp)
  simpa only [smul_eq_mul, mul_one] using hf.smul hx

private lemma isBigO_div_smul_pow {d : ℕ} (c : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt : ℝ ↦ (Δt ^ n / c) • x) (fun Δt ↦ Δt ^ n) := by
  rw [show (fun Δt : ℝ ↦ (Δt ^ n / c) • x) = fun Δt ↦ (c⁻¹ * Δt ^ n) • x by
    ext Δt; rw [div_eq_inv_mul]]
  exact isBigO_smul_const ((Asymptotics.isBigO_refl (fun Δt : ℝ ↦ Δt ^ n) _).const_mul_left _) x

/-- Leading-order displacement local truncation error of the conventional BDF`k` scheme in linear
structural dynamics: `bdfDispLTE` equals `(Δt^{k+1} / ((k + 1) H^{(k)})) • u^{(k+1)}(t)` up to
`O(Δt^{k+2})` as `Δt → 0+`. -/
theorem isBigO_bdfDispLTE_sub_lead {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk : 1 ≤ k)
    (hODE : IsStructuralSolution M C K 0 fExt u v a)
    (hu : ContDiff ℝ (k + 3 : ℕ) u) (t : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ bdfDispLTE M C K fExt u v k t Δt -
        (Δt ^ (k + 1) / (((k + 1 : ℝ)) * (harmonic k : ℝ))) • iteratedDeriv (k + 1) u t)
      (fun Δt ↦ Δt ^ (k + 2)) := by
  obtain ⟨hv_eq, ha_eq⟩ := deriv_eq_of_isStructuralSolution hODE
  have hu_k2 : ContDiff ℝ (k + 2 : ℕ) u := hu.of_le (by norm_cast; omega)
  have hv_k2 : ContDiff ℝ (k + 2 : ℕ) v := by rw [hv_eq]; exact hu.deriv'
  let H := (harmonic k : ℝ)
  have hH_pos : 0 < H := harmonic_pos_real hk
  have hH_ne : H ≠ 0 := hH_pos.ne'
  have hk1_ne : ((k + 1 : ℝ)) ≠ 0 := by positivity
  let δu : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun Δt ↦ bdfDiff k Δt (u (t + Δt)) (exactHistory u t Δt k) - v (t + Δt)
  let δv : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun Δt ↦ bdfDiff k Δt (v (t + Δt)) (exactHistory v t Δt k) - a (t + Δt)
  let uLead : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun Δt ↦ (Δt ^ (k + 1) / (((k + 1 : ℝ)) * H)) • iteratedDeriv (k + 1) u t
  let ru : ℝ → EuclideanSpace ℝ (Fin d) := fun Δt ↦ bdfDispLTE M C K fExt u v k t Δt - uLead Δt
  have hδu_rem : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ δu Δt + ((1 / ((k + 1 : ℝ))) * Δt ^ k) • iteratedDeriv (k + 1) u t)
      (fun Δt ↦ Δt ^ (k + 1)) := by
    simpa [δu, hv_eq] using isBigO_bdfDiff_sub_deriv hk hu_k2 t
  have hδv_rem : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ δv Δt + ((1 / ((k + 1 : ℝ))) * Δt ^ k) • iteratedDeriv (k + 1) v t)
      (fun Δt ↦ Δt ^ (k + 1)) := by
    simpa [δv, ha_eq] using isBigO_bdfDiff_sub_deriv hk hv_k2 t
  have hδu_O : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) δu (fun Δt ↦ Δt ^ k) := by
    have hlead := isBigO_smul_const
      ((Asymptotics.isBigO_refl (fun Δt : ℝ ↦ Δt ^ k)
        (nhdsWithin 0 (Set.Ioi 0))).const_mul_left (1 / ((k + 1 : ℝ))))
      (iteratedDeriv (k + 1) u t)
    simpa using (hδu_rem.trans (isBigO_pow_le_Ioi (Nat.le_succ k))).sub hlead
  have hδv_O : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) δv (fun Δt ↦ Δt ^ k) := by
    have hlead := isBigO_smul_const
      ((Asymptotics.isBigO_refl (fun Δt : ℝ ↦ Δt ^ k)
        (nhdsWithin 0 (Set.Ioi 0))).const_mul_left (1 / ((k + 1 : ℝ))))
      (iteratedDeriv (k + 1) v t)
    simpa using (hδv_rem.trans (isBigO_pow_le_Ioi (Nat.le_succ k))).sub hlead
  have huLead_O : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) uLead
      (fun Δt ↦ Δt ^ (k + 1)) := isBigO_div_smul_pow _ _ _
  let rhs : ℝ → EuclideanSpace ℝ (Fin d) := fun Δt ↦
    -(Δt * H) • Matrix.toEuclideanLin M
        (δu Δt + ((1 / ((k + 1 : ℝ))) * Δt ^ k) • iteratedDeriv (k + 1) u t) -
      Δt ^ 2 • (Matrix.toEuclideanLin M (δv Δt) + Matrix.toEuclideanLin C (δu Δt)) -
      (Δt * H) • Matrix.toEuclideanLin C (uLead Δt) -
      Δt ^ 2 • Matrix.toEuclideanLin K (uLead Δt)
  have hrhs_O : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) rhs (fun Δt ↦ Δt ^ (k + 2)) := by
    have hdtH : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt : ℝ ↦ Δt * H) (fun Δt ↦ Δt) :=
      ((Asymptotics.isBigO_refl (fun Δt : ℝ ↦ Δt) _).const_mul_left H).congr'
        (Filter.Eventually.of_forall fun Δt ↦ mul_comm H Δt) Filter.EventuallyEq.rfl
    have ht1 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt ↦ -(Δt * H) • Matrix.toEuclideanLin M
          (δu Δt + ((1 / ((k + 1 : ℝ))) * Δt ^ k) • iteratedDeriv (k + 1) u t))
        (fun Δt ↦ Δt ^ (k + 2)) :=
      ((hdtH.neg_left).smul (isBigO_clm_comp M hδu_rem)).congr' Filter.EventuallyEq.rfl
        (Filter.Eventually.of_forall fun Δt ↦ by simp only [smul_eq_mul, ← pow_succ'])
    have ht2 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt ↦ Δt ^ 2 • (Matrix.toEuclideanLin M (δv Δt) + Matrix.toEuclideanLin C (δu Δt)))
        (fun Δt ↦ Δt ^ (k + 2)) := by
      have hsum := (isBigO_clm_comp M hδv_O).add (isBigO_clm_comp C hδu_O)
      exact ((Asymptotics.isBigO_refl (fun Δt : ℝ ↦ Δt ^ 2) _).smul hsum).congr'
        Filter.EventuallyEq.rfl
        (Filter.Eventually.of_forall fun Δt ↦ by
          simp only [smul_eq_mul, ← pow_add, Nat.add_comm 2 k])
    have ht3 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt ↦ (Δt * H) • Matrix.toEuclideanLin C (uLead Δt))
        (fun Δt ↦ Δt ^ (k + 2)) :=
      (hdtH.smul (isBigO_clm_comp C huLead_O)).congr' Filter.EventuallyEq.rfl
        (Filter.Eventually.of_forall fun Δt ↦ by simp only [smul_eq_mul, ← pow_succ'])
    have ht4 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt ↦ Δt ^ 2 • Matrix.toEuclideanLin K (uLead Δt))
        (fun Δt ↦ Δt ^ (k + 2)) := by
      have h3 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
          (fun Δt ↦ Δt ^ 2 • Matrix.toEuclideanLin K (uLead Δt))
          (fun Δt ↦ Δt ^ (k + 3)) :=
        ((Asymptotics.isBigO_refl (fun Δt : ℝ ↦ Δt ^ 2) _).smul
          (isBigO_clm_comp K huLead_O)).congr' Filter.EventuallyEq.rfl
          (Filter.Eventually.of_forall fun Δt ↦ by
            simp only [smul_eq_mul, ← pow_add, show 2 + (k + 1) = k + 3 by omega])
      exact h3.trans (isBigO_pow_le_Ioi (by omega))
    exact ((ht1.sub ht2).sub ht3).sub ht4
  obtain ⟨cM, hcM, hcoer⟩ := exists_pos_forall_norm_sq_le_inner_toEuclideanLin hM
  have hdom : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) ru rhs := by
    refine Asymptotics.IsBigO.of_bound (1 / (cM * H ^ 2)) ?_
    filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : 0 < Δt)
    have heq := (bdf_error_equilibrium hM hC hK hk hODE t hΔt).1
    have hLu_eq :
        H ^ 2 • Matrix.toEuclideanLin M (ru Δt) + (Δt * H) • Matrix.toEuclideanLin C (ru Δt) +
            Δt ^ 2 • Matrix.toEuclideanLin K (ru Δt) = rhs Δt := by
      have hsc : H ^ 2 * (Δt ^ (k + 1) / (((k + 1 : ℝ)) * H)) =
          (Δt * H) * ((1 / ((k + 1 : ℝ))) * Δt ^ k) := by
        rw [pow_succ' Δt k]; field_simp [hH_ne, hk1_ne]
      have hcomb :
          H ^ 2 • Matrix.toEuclideanLin M (ru Δt) + (Δt * H) • Matrix.toEuclideanLin C (ru Δt) +
              Δt ^ 2 • Matrix.toEuclideanLin K (ru Δt) =
            (H ^ 2 • Matrix.toEuclideanLin M (bdfDispLTE M C K fExt u v k t Δt) +
                (Δt * H) • Matrix.toEuclideanLin C (bdfDispLTE M C K fExt u v k t Δt) +
                Δt ^ 2 • Matrix.toEuclideanLin K (bdfDispLTE M C K fExt u v k t Δt)) -
              (H ^ 2 * (Δt ^ (k + 1) / (((k + 1 : ℝ)) * H))) •
                Matrix.toEuclideanLin M (iteratedDeriv (k + 1) u t) -
              (Δt * H) • Matrix.toEuclideanLin C (uLead Δt) -
              Δt ^ 2 • Matrix.toEuclideanLin K (uLead Δt) := by
        dsimp only [ru]
        simp only [map_sub, smul_sub]
        dsimp only [uLead]
        rw [map_smul (Matrix.toEuclideanLin M), smul_smul]
        abel
      rw [hcomb, heq, hsc]
      dsimp only [rhs, δu, δv, H]
      simp only [map_add, map_smul, smul_add, smul_smul, neg_mul, neg_smul, ← sq]
      abel
    rw [← hLu_eq]
    exact norm_le_of_posDef_combo hC hK hcM hcoer (sq_pos_of_pos hH_pos)
      (mul_nonneg hΔt.le hH_pos.le) (sq_nonneg Δt) (ru Δt)
  exact hdom.trans hrhs_O

/-- Conventional BDF`k` displacement local truncation error bound `bdfDispLTE = O(Δt^{k+1})` as
`Δt → 0+`. -/
theorem isBigO_bdfDispLTE {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk : 1 ≤ k)
    (hODE : IsStructuralSolution M C K 0 fExt u v a)
    (hu : ContDiff ℝ (k + 3 : ℕ) u) (t : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ bdfDispLTE M C K fExt u v k t Δt)
      (fun Δt ↦ Δt ^ (k + 1)) := by
  have hsub := (isBigO_bdfDispLTE_sub_lead hM hC hK hk hODE hu t).trans
    (isBigO_pow_le_Ioi (Nat.le_succ (k + 1)))
  simpa using hsub.add
    (isBigO_div_smul_pow (((k + 1 : ℝ)) * (harmonic k : ℝ)) (k + 1) (iteratedDeriv (k + 1) u t))

/-- Leading-order velocity local truncation error of the conventional BDF`k` scheme in linear
structural dynamics: `bdfVelLTE` equals `(Δt^{k+1} / ((k + 1) H^{(k)})) • u^{(k+2)}(t)` up to
`O(Δt^{k+2})` as `Δt → 0+`. -/
theorem isBigO_bdfVelLTE_sub_lead {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk : 1 ≤ k)
    (hODE : IsStructuralSolution M C K 0 fExt u v a)
    (hu : ContDiff ℝ (k + 3 : ℕ) u) (t : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ bdfVelLTE M C K fExt u v k t Δt -
        (Δt ^ (k + 1) / (((k + 1 : ℝ)) * (harmonic k : ℝ))) • iteratedDeriv (k + 2) u t)
      (fun Δt ↦ Δt ^ (k + 2)) := by
  obtain ⟨hv_eq, ha_eq⟩ := deriv_eq_of_isStructuralSolution hODE
  have hv_k2 : ContDiff ℝ (k + 2 : ℕ) v := by rw [hv_eq]; exact hu.deriv'
  have hiter_eq : iteratedDeriv (k + 2) u t = iteratedDeriv (k + 1) v t := by
    rw [hv_eq, ← iteratedDeriv_succ']
  let H := (harmonic k : ℝ)
  have hH_pos : 0 < H := harmonic_pos_real hk
  have hH_ne : H ≠ 0 := hH_pos.ne'
  have hk1_ne : ((k + 1 : ℝ)) ≠ 0 := by positivity
  let δv : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun Δt ↦ bdfDiff k Δt (v (t + Δt)) (exactHistory v t Δt k) - a (t + Δt)
  let vLead : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun Δt ↦ (Δt ^ (k + 1) / (((k + 1 : ℝ)) * H)) • iteratedDeriv (k + 2) u t
  let rv : ℝ → EuclideanSpace ℝ (Fin d) := fun Δt ↦ bdfVelLTE M C K fExt u v k t Δt - vLead Δt
  have hδv_rem : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ δv Δt + ((1 / ((k + 1 : ℝ))) * Δt ^ k) • iteratedDeriv (k + 1) v t)
      (fun Δt ↦ Δt ^ (k + 1)) := by
    simpa [δv, ha_eq] using isBigO_bdfDiff_sub_deriv hk hv_k2 t
  have heu_O := isBigO_bdfDispLTE hM hC hK hk hODE hu t
  have hvLead_O : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) vLead
      (fun Δt ↦ Δt ^ (k + 1)) := isBigO_div_smul_pow _ _ _
  let rhs : ℝ → EuclideanSpace ℝ (Fin d) := fun Δt ↦
    -Δt • Matrix.toEuclideanLin M
        (δv Δt + ((1 / ((k + 1 : ℝ))) * Δt ^ k) • iteratedDeriv (k + 1) v t) -
      Δt • Matrix.toEuclideanLin K (bdfDispLTE M C K fExt u v k t Δt) -
      Δt • Matrix.toEuclideanLin C (vLead Δt)
  have hrhs_O : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) rhs (fun Δt ↦ Δt ^ (k + 2)) := by
    have hdt := Asymptotics.isBigO_refl (fun Δt : ℝ ↦ Δt) (nhdsWithin 0 (Set.Ioi 0))
    have ht1 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt ↦ -Δt • Matrix.toEuclideanLin M
          (δv Δt + ((1 / ((k + 1 : ℝ))) * Δt ^ k) • iteratedDeriv (k + 1) v t))
        (fun Δt ↦ Δt ^ (k + 2)) :=
      ((hdt.neg_left).smul (isBigO_clm_comp M hδv_rem)).congr' Filter.EventuallyEq.rfl
        (Filter.Eventually.of_forall fun Δt ↦ by simp only [smul_eq_mul, ← pow_succ'])
    have ht2 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt ↦ Δt • Matrix.toEuclideanLin K (bdfDispLTE M C K fExt u v k t Δt))
        (fun Δt ↦ Δt ^ (k + 2)) :=
      (hdt.smul (isBigO_clm_comp K heu_O)).congr' Filter.EventuallyEq.rfl
        (Filter.Eventually.of_forall fun Δt ↦ by simp only [smul_eq_mul, ← pow_succ'])
    have ht3 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt ↦ Δt • Matrix.toEuclideanLin C (vLead Δt))
        (fun Δt ↦ Δt ^ (k + 2)) :=
      (hdt.smul (isBigO_clm_comp C hvLead_O)).congr' Filter.EventuallyEq.rfl
        (Filter.Eventually.of_forall fun Δt ↦ by simp only [smul_eq_mul, ← pow_succ'])
    exact (ht1.sub ht2).sub ht3
  obtain ⟨cM, hcM, hcoer⟩ := exists_pos_forall_norm_sq_le_inner_toEuclideanLin hM
  have hdom : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) rv rhs := by
    refine Asymptotics.IsBigO.of_bound (1 / (cM * H)) ?_
    filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : 0 < Δt)
    have heq := (bdf_error_equilibrium hM hC hK hk hODE t hΔt).2
    have hLv_eq :
        H • Matrix.toEuclideanLin M (rv Δt) + Δt • Matrix.toEuclideanLin C (rv Δt) +
            (0 : ℝ) • Matrix.toEuclideanLin K (rv Δt) = rhs Δt := by
      rw [zero_smul, add_zero]
      have hsc : H * (Δt ^ (k + 1) / (((k + 1 : ℝ)) * H)) =
          Δt * ((1 / ((k + 1 : ℝ))) * Δt ^ k) := by
        rw [pow_succ' Δt k]; field_simp [hH_ne, hk1_ne]
      have hcomb :
          H • Matrix.toEuclideanLin M (rv Δt) + Δt • Matrix.toEuclideanLin C (rv Δt) =
            (H • Matrix.toEuclideanLin M (bdfVelLTE M C K fExt u v k t Δt) +
                Δt • Matrix.toEuclideanLin C (bdfVelLTE M C K fExt u v k t Δt)) -
              (H * (Δt ^ (k + 1) / (((k + 1 : ℝ)) * H))) •
                Matrix.toEuclideanLin M (iteratedDeriv (k + 1) v t) -
              Δt • Matrix.toEuclideanLin C (vLead Δt) := by
        dsimp only [rv]
        simp only [map_sub, smul_sub]
        dsimp only [vLead]
        rw [hiter_eq, map_smul (Matrix.toEuclideanLin M), smul_smul]
        abel
      rw [hcomb, heq, hsc]
      dsimp only [rhs, δv, H]
      simp only [map_add, map_smul, smul_add, smul_smul, neg_mul, neg_smul]
      abel
    rw [← hLv_eq]
    exact norm_le_of_posDef_combo hC hK hcM hcoer hH_pos hΔt.le le_rfl (rv Δt)
  exact hdom.trans hrhs_O

/-- Conventional BDF`k` velocity local truncation error bound `bdfVelLTE = O(Δt^{k+1})` as
`Δt → 0+`. -/
theorem isBigO_bdfVelLTE {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk : 1 ≤ k)
    (hODE : IsStructuralSolution M C K 0 fExt u v a)
    (hu : ContDiff ℝ (k + 3 : ℕ) u) (t : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ bdfVelLTE M C K fExt u v k t Δt)
      (fun Δt ↦ Δt ^ (k + 1)) := by
  have hsub := (isBigO_bdfVelLTE_sub_lead hM hC hK hk hODE hu t).trans
    (isBigO_pow_le_Ioi (Nat.le_succ (k + 1)))
  simpa using hsub.add
    (isBigO_div_smul_pow (((k + 1 : ℝ)) * (harmonic k : ℝ)) (k + 1) (iteratedDeriv (k + 2) u t))

end Papers.arxiv_2406_02839
