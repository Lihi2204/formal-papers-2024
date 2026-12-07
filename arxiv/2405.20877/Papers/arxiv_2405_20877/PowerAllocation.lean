module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos G. Evgenidis, Nikos A. Mitsiou,
   Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Panagiotis Sarigiannidis, Ioannis T. Rekanos,
   George K. Karagiannidis, "Waveform Design for Over-the-Air Computing", arXiv:2405.20877 (v2),
   https://arxiv.org/abs/2405.20877v2, DOI: https://doi.org/10.1109/TWC.2025.3613838. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20877.SystemModelAndMSE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Power Allocation Without ISI (Problem P1)

This module formalizes the Lagrangian, Karush-Kuhn-Tucker (KKT) optimality conditions, reduced
threshold subproblems, admissible receiver-gain set, and global optimality of the joint
transmitter-receiver power allocation policy without intersymbol interference (Section III-A,
Problem P1) under standard Lean axioms. For Section III-B Problem (P2) under intersymbol
interference, see `Papers.arxiv_2405_20877.PowerAllocationISI`.

## Main declarations

- `lagrangianP1`, `IsKKTP1`, `hasDerivAt_lagrangianP1_a`, `hasDerivAt_lagrangianP1_b`:
  Lagrangian, KKT conditions, and exact derivatives for Problem (P1).
- `optPowerPolicy`, `otaMSENoISI_optPowerPolicy_le`, `isKKTP1_iff_optPowerPolicy`:
  closed-form optimal transmit policy, MSE dominance over all feasible transmit allocations, and
  KKT characterization for fixed receiver gain `a`.
- `subProblemMSE`, `candReceiverGain`, `IsAdmissibleIndex`, `thresholdPolicy`,
  `otaMSENoISI_thresholdPolicy_eq_subProblemMSE`, `thresholdPolicy_feasible_of_isAdmissible`,
  `subProblemMSE_candReceiverGain_mono`, `exists_globalMin_p1`:
  reduced subproblem quadratic analysis, monotonicity across device thresholds, and global
  optimality of the critical threshold index for Problem (P1).
- `p1_witness_interior`, `p1_witness_boundary`:
  non-vacuity witnesses for interior (`i* < K`) and boundary (`i* = K`) optima.

## Source correspondence

Formalized from `arXiv:2405.20877v2` (`Final.tex`):
- Section III-A (Problem P1): Eqs. (16)–(25)
  (`\label{eq:optWithoutISI}`–`\label{eq:criticalNoISI}`).

## Formalization Notes

None for Section III-A Problem (P1). (See `PowerAllocationISI.lean` and
`README.md#formalization-notes` for Eq. (32), in Section III-B.)
-/

public section

noncomputable section

namespace Papers.arxiv_2405_20877

/-! ### Problem (P1): Lagrangian, KKT Conditions, and Optimal Transmit Policy -/

/-- Lagrangian for the no-ISI OTA MSE minimization problem (P1) with per-device multipliers
`lam : Fin K → ℝ` attached to the peak amplitude constraints `b k ≤ √P`. -/
def lagrangianP1 {K : ℕ} (P ε₁ ε₂ σSq : ℝ) (h : Fin K → ℝ) (a : ℝ)
    (b lam : Fin K → ℝ) : ℝ :=
  otaMSENoISI ε₁ ε₂ σSq h a b + ∑ k : Fin K, lam k * (b k - Real.sqrt P)

/-- Unfolding identity for `lagrangianP1`. -/
theorem lagrangianP1_def {K : ℕ} (P ε₁ ε₂ σSq : ℝ) (h : Fin K → ℝ) (a : ℝ)
    (b lam : Fin K → ℝ) :
    lagrangianP1 P ε₁ ε₂ σSq h a b lam =
      otaMSENoISI ε₁ ε₂ σSq h a b + ∑ k : Fin K, lam k * (b k - Real.sqrt P) := by rfl

/-- Exact derivative of the Problem (P1) Lagrangian with respect to the receiver gain `a`. -/
theorem hasDerivAt_lagrangianP1_a {K : ℕ} (P ε₁ ε₂ σSq : ℝ) (h : Fin K → ℝ) (a : ℝ)
    (b lam : Fin K → ℝ) :
    HasDerivAt (fun a' ↦ lagrangianP1 P ε₁ ε₂ σSq h a' b lam)
      (2 * (a * ((∑ k : Fin K, (b k * h k) ^ 2 * ε₂) + σSq) -
        ∑ k : Fin K, b k * h k * ε₁)) a := by
  have hL : (fun a' ↦ lagrangianP1 P ε₁ ε₂ σSq h a' b lam) =
      fun a' ↦ (∑ k : Fin K, ((b k * h k) ^ 2 * ε₂ * a' ^ 2 + 1)) -
        (2 * ∑ k : Fin K, (b k * h k * ε₁) * a') +
        (σSq * a' ^ 2 + ∑ k : Fin K, lam k * (b k - Real.sqrt P)) := by
    ext a'; rw [lagrangianP1_def, otaMSENoISI_def]
    have h1 : (∑ k : Fin K, ((a' * b k * h k) ^ 2 * ε₂ + 1)) =
        ∑ k : Fin K, ((b k * h k) ^ 2 * ε₂ * a' ^ 2 + 1) := Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ k : Fin K, a' * b k * h k * ε₁) =
        ∑ k : Fin K, (b k * h k * ε₁) * a' := Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2]; ring
  rw [hL]
  have hd1 := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin K))) fun k _ ↦
    (((hasDerivAt_pow 2 a).const_mul ((b k * h k) ^ 2 * ε₂)).add_const 1)
  have hd2 := HasDerivAt.const_mul 2
    (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin K))) fun k _ ↦
      (hasDerivAt_id a).const_mul (b k * h k * ε₁))
  have hd3 := (((hasDerivAt_pow 2 a).const_mul σSq).add_const
    (∑ k : Fin K, lam k * (b k - Real.sqrt P)))
  refine ((hd1.sub hd2).add hd3).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  have hS : (∑ k : Fin K, (b k * h k) ^ 2 * ε₂ * (2 * a)) =
      2 * a * ∑ k : Fin K, (b k * h k) ^ 2 * ε₂ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hS]; ring

/-- Closed-form derivative of the Problem (P1) Lagrangian with respect to `a`. -/
theorem deriv_lagrangianP1_a {K : ℕ} (P ε₁ ε₂ σSq : ℝ) (h : Fin K → ℝ) (a : ℝ)
    (b lam : Fin K → ℝ) :
    deriv (fun a' ↦ lagrangianP1 P ε₁ ε₂ σSq h a' b lam) a =
      2 * (a * ((∑ k : Fin K, (b k * h k) ^ 2 * ε₂) + σSq) -
        ∑ k : Fin K, b k * h k * ε₁) :=
  (hasDerivAt_lagrangianP1_a P ε₁ ε₂ σSq h a b lam).deriv

/-- Exact derivative of the Problem (P1) Lagrangian with respect to coordinate `b k`. -/
theorem hasDerivAt_lagrangianP1_b {K : ℕ} (P ε₁ ε₂ σSq : ℝ) (h : Fin K → ℝ) (a : ℝ)
    (b lam : Fin K → ℝ) (k : Fin K) :
    HasDerivAt
      (fun bk ↦ lagrangianP1 P ε₁ ε₂ σSq h a (Function.update b k bk) lam)
      (2 * a ^ 2 * (h k) ^ 2 * ε₂ * b k - 2 * a * h k * ε₁ + lam k) (b k) := by
  let rest : ℝ :=
    (∑ j ∈ Finset.univ.erase k, ((a * b j * h j) ^ 2 * ε₂ + 1)) -
      2 * (∑ j ∈ Finset.univ.erase k, a * b j * h j * ε₁) + σSq * a ^ 2 +
      ∑ j ∈ Finset.univ.erase k, lam j * (b j - Real.sqrt P)
  have hEq : (fun bk ↦ lagrangianP1 P ε₁ ε₂ σSq h a (Function.update b k bk) lam) =
      fun bk ↦ (a ^ 2 * (h k) ^ 2 * ε₂ * bk ^ 2 + (lam k - 2 * a * h k * ε₁) * bk +
        (1 - lam k * Real.sqrt P)) + rest := by
    ext bk; rw [lagrangianP1_def, otaMSENoISI_def]
    have hMem : k ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ k
    have hS1 : (∑ j : Fin K, ((a * Function.update b k bk j * h j) ^ 2 * ε₂ + 1)) =
        ((a * bk * h k) ^ 2 * ε₂ + 1) +
          ∑ j ∈ Finset.univ.erase k, ((a * b j * h j) ^ 2 * ε₂ + 1) := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ (a * Function.update b k bk j * h j) ^ 2 * ε₂ + 1) hMem, Function.update_self]
      exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    have hS2 : (∑ j : Fin K, a * Function.update b k bk j * h j * ε₁) =
        a * bk * h k * ε₁ + ∑ j ∈ Finset.univ.erase k, a * b j * h j * ε₁ := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ a * Function.update b k bk j * h j * ε₁) hMem, Function.update_self]
      exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    have hS3 : (∑ j : Fin K, lam j * (Function.update b k bk j - Real.sqrt P)) =
        lam k * (bk - Real.sqrt P) +
          ∑ j ∈ Finset.univ.erase k, lam j * (b j - Real.sqrt P) := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ lam j * (Function.update b k bk j - Real.sqrt P)) hMem, Function.update_self]
      exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    rw [hS1, hS2, hS3]; dsimp [rest]; ring
  rw [hEq]
  have hd1 := (hasDerivAt_pow 2 (b k)).const_mul (a ^ 2 * (h k) ^ 2 * ε₂)
  have hd2 := (hasDerivAt_id (b k)).const_mul (lam k - 2 * a * h k * ε₁)
  refine (((hd1.add hd2).add_const (1 - lam k * Real.sqrt P)).add_const rest).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring

/-- Closed-form derivative of the Problem (P1) Lagrangian with respect to coordinate `b k`. -/
theorem deriv_lagrangianP1_b {K : ℕ} (P ε₁ ε₂ σSq : ℝ) (h : Fin K → ℝ) (a : ℝ)
    (b lam : Fin K → ℝ) (k : Fin K) :
    deriv (fun bk ↦ lagrangianP1 P ε₁ ε₂ σSq h a (Function.update b k bk) lam) (b k) =
      2 * a ^ 2 * (h k) ^ 2 * ε₂ * b k - 2 * a * h k * ε₁ + lam k :=
  (hasDerivAt_lagrangianP1_b P ε₁ ε₂ σSq h a b lam k).deriv

/-- Karush-Kuhn-Tucker (KKT) optimality conditions for Problem (P1): primal feasibility, dual
multiplier nonnegativity, complementary slackness, and stationarity in `a` and each `b k`. -/
def IsKKTP1 {K : ℕ} (P ε₁ ε₂ σSq : ℝ) (h : Fin K → ℝ) (a : ℝ)
    (b lam : Fin K → ℝ) : Prop :=
  (∀ k, b k ≤ Real.sqrt P) ∧ (∀ k, 0 ≤ lam k) ∧ (∀ k, lam k * (b k - Real.sqrt P) = 0) ∧
  deriv (fun a' ↦ lagrangianP1 P ε₁ ε₂ σSq h a' b lam) a = 0 ∧
  ∀ k, deriv (fun bk ↦ lagrangianP1 P ε₁ ε₂ σSq h a (Function.update b k bk) lam) (b k) = 0

/-- Unfolding equivalence for `IsKKTP1`. -/
theorem isKKTP1_def {K : ℕ} (P ε₁ ε₂ σSq : ℝ) (h : Fin K → ℝ) (a : ℝ)
    (b lam : Fin K → ℝ) :
    IsKKTP1 P ε₁ ε₂ σSq h a b lam ↔
      (∀ k, b k ≤ Real.sqrt P) ∧ (∀ k, 0 ≤ lam k) ∧ (∀ k, lam k * (b k - Real.sqrt P) = 0) ∧
      deriv (fun a' ↦ lagrangianP1 P ε₁ ε₂ σSq h a' b lam) a = 0 ∧
      ∀ k, deriv
        (fun bk ↦ lagrangianP1 P ε₁ ε₂ σSq h a (Function.update b k bk) lam) (b k) = 0 := by
  rfl

/-- Closed-form optimal transmit equalization policy `b_k = min(√P, ε₁ / (a h_k ε₂))` for fixed
receiver gain `a`. -/
def optPowerPolicy {K : ℕ} (P ε₁ ε₂ a : ℝ) (h : Fin K → ℝ) (k : Fin K) : ℝ :=
  min (Real.sqrt P) (ε₁ / (a * h k * ε₂))

/-- Unfolding identity for `optPowerPolicy`. -/
theorem optPowerPolicy_def {K : ℕ} (P ε₁ ε₂ a : ℝ) (h : Fin K → ℝ) :
    optPowerPolicy P ε₁ ε₂ a h = fun k ↦ min (Real.sqrt P) (ε₁ / (a * h k * ε₂)) := by rfl

/-- Evaluation of `optPowerPolicy` at device `k`. -/
@[simp]
theorem optPowerPolicy_apply {K : ℕ} (P ε₁ ε₂ a : ℝ) (h : Fin K → ℝ) (k : Fin K) :
    optPowerPolicy P ε₁ ε₂ a h k = min (Real.sqrt P) (ε₁ / (a * h k * ε₂)) := by rfl

/-- For any positive receiver gain `a > 0`, `optPowerPolicy P ε₁ ε₂ a h` achieves no larger no-ISI
OTA MSE than any transmit vector `b` satisfying `∀ k, |b k| ≤ √P`. -/
theorem otaMSENoISI_optPowerPolicy_le {K : ℕ} {P ε₁ ε₂ σSq a : ℝ} {h b : Fin K → ℝ}
    (ha : 0 < a) (hε₂ : 0 < ε₂) (hh : ∀ k, 0 < h k) (hb : ∀ k, |b k| ≤ Real.sqrt P) :
    otaMSENoISI ε₁ ε₂ σSq h a (optPowerPolicy P ε₁ ε₂ a h) ≤
      otaMSENoISI ε₁ ε₂ σSq h a b := by
  rw [otaMSENoISI_def, otaMSENoISI_def]
  have hTerm : ∀ k : Fin K,
      ((a * optPowerPolicy P ε₁ ε₂ a h k * h k) ^ 2 * ε₂ + 1 -
          2 * (a * optPowerPolicy P ε₁ ε₂ a h k * h k * ε₁)) ≤
        ((a * b k * h k) ^ 2 * ε₂ + 1 - 2 * (a * b k * h k * ε₁)) := by
    intro k
    have hkPos : 0 < h k := hh k
    have hcPos : 0 < a ^ 2 * (h k) ^ 2 * ε₂ := by positivity
    let target : ℝ := ε₁ / (a * h k * ε₂)
    have hId : ∀ x : ℝ, (a * x * h k) ^ 2 * ε₂ + 1 - 2 * (a * x * h k * ε₁) =
        a ^ 2 * (h k) ^ 2 * ε₂ * (x - target) ^ 2 + (1 - ε₁ ^ 2 / ε₂) := fun x ↦ by
      dsimp [target]; field_simp [ha.ne', hkPos.ne', hε₂.ne']; ring
    rw [hId, hId]
    have hSqLe : (optPowerPolicy P ε₁ ε₂ a h k - target) ^ 2 ≤ (b k - target) ^ 2 := by
      rw [optPowerPolicy_apply]
      change (min (Real.sqrt P) target - target) ^ 2 ≤ (b k - target) ^ 2
      rcases le_or_gt target (Real.sqrt P) with hLe | hGt
      · rw [min_eq_right hLe, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [min_eq_left hGt.le]
        have hDiff : (target - Real.sqrt P) ^ 2 ≤ (target - b k) ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.mpr hGt.le) (sub_le_sub_left (abs_le.mp (hb k)).2 target) 2
        linarith [show (Real.sqrt P - target) ^ 2 = (target - Real.sqrt P) ^ 2 by ring,
          show (b k - target) ^ 2 = (target - b k) ^ 2 by ring]
    gcongr
  have hDiff : ∀ v : Fin K → ℝ,
      (∑ k : Fin K, ((a * v k * h k) ^ 2 * ε₂ + 1)) - 2 * (∑ k : Fin K, a * v k * h k * ε₁) =
        ∑ k : Fin K, ((a * v k * h k) ^ 2 * ε₂ + 1 - 2 * (a * v k * h k * ε₁)) := fun v ↦ by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  linarith [hDiff (optPowerPolicy P ε₁ ε₂ a h), hDiff b,
    Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hTerm k]

/-- Characterization of Problem (P1) KKT points for `a > 0`: there exists a dual multiplier vector
`lam` satisfying `IsKKTP1` if and only if `b = optPowerPolicy P ε₁ ε₂ a h` and the receiver gain
stationarity equation holds. -/
theorem isKKTP1_iff_optPowerPolicy {K : ℕ} {P ε₁ ε₂ σSq a : ℝ} {h b : Fin K → ℝ}
    (ha : 0 < a) (hε₂ : 0 < ε₂) (hh : ∀ k, 0 < h k) :
    (∃ lam, IsKKTP1 P ε₁ ε₂ σSq h a b lam) ↔
      b = optPowerPolicy P ε₁ ε₂ a h ∧
        a * ((∑ k : Fin K, (b k * h k) ^ 2 * ε₂) + σSq) = ∑ k : Fin K, b k * h k * ε₁ := by
  constructor
  · rintro ⟨lam, hKKT⟩
    rw [isKKTP1_def] at hKKT
    rcases hKKT with ⟨hPrim, hDual, hSlack, hStatA, hStatB⟩
    rw [deriv_lagrangianP1_a] at hStatA
    refine ⟨?_, by linarith⟩
    ext k
    rw [optPowerPolicy_apply]
    have hkPos : 0 < h k := hh k
    have h2ahPos : 0 < 2 * a * h k := by positivity
    have hBkStat := hStatB k
    rw [deriv_lagrangianP1_b] at hBkStat
    have hLamEq : lam k = 2 * a * h k * ε₁ - 2 * a ^ 2 * (h k) ^ 2 * ε₂ * b k := by linarith
    have hLeTarget : b k ≤ ε₁ / (a * h k * ε₂) := by
      have hMul : 2 * a ^ 2 * (h k) ^ 2 * ε₂ * b k ≤ 2 * a * h k * ε₁ := by linarith [hDual k]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    rcases lt_or_eq_of_le (hPrim k) with hLt | hEq
    · have hZero : lam k = 0 := by
        rcases mul_eq_zero.mp (hSlack k) with hL | hR
        · exact hL
        · exact absurd (sub_eq_zero.mp hR) hLt.ne
      have hMulEq : b k * (a * h k * ε₂) = ε₁ := by nlinarith [hZero, hLamEq]
      have hBkEq : b k = ε₁ / (a * h k * ε₂) := (eq_div_iff (by positivity)).mpr hMulEq
      rw [hBkEq, min_eq_right (hBkEq ▸ hLt.le)]
    · rw [hEq, min_eq_left (hEq ▸ hLeTarget)]
  · rintro ⟨hb, hAeq⟩
    let lam : Fin K → ℝ := fun k ↦ 2 * a * h k * ε₁ - 2 * a ^ 2 * (h k) ^ 2 * ε₂ * b k
    refine ⟨lam, ?_⟩
    rw [isKKTP1_def]
    refine ⟨fun k ↦ by rw [hb, optPowerPolicy_apply]; exact min_le_left _ _, fun k ↦ ?_,
      fun k ↦ ?_, by rw [deriv_lagrangianP1_a, hAeq, sub_self, mul_zero],
      fun k ↦ by rw [deriv_lagrangianP1_b]; dsimp [lam]; ring⟩
    · have hkPos : 0 < h k := hh k
      have h2ahPos : 0 < 2 * a * h k := by positivity
      have hLe : b k ≤ ε₁ / (a * h k * ε₂) := by
        rw [hb, optPowerPolicy_apply]; exact min_le_right _ _
      have hMul : b k * (a * h k * ε₂) ≤ ε₁ := (le_div_iff₀ (by positivity)).mp hLe
      dsimp [lam]; nlinarith
    · have hkPos : 0 < h k := hh k
      have hBk : b k = min (Real.sqrt P) (ε₁ / (a * h k * ε₂)) := by rw [hb, optPowerPolicy_apply]
      rcases le_or_gt (Real.sqrt P) (ε₁ / (a * h k * ε₂)) with hLe | hGt
      · rw [hBk.trans (min_eq_left hLe), sub_self, mul_zero]
      · have hEq : b k = ε₁ / (a * h k * ε₂) := hBk.trans (min_eq_right hGt.le)
        have hLamZero : lam k = 0 := by
          dsimp [lam]; rw [hEq]; field_simp [ha.ne', hkPos.ne', hε₂.ne']; ring
        rw [hLamZero, zero_mul]

/-- Direct projection showing any KKT point of (P1) with `a > 0` uses `optPowerPolicy`. -/
theorem optPowerPolicy_eq_of_isKKTP1 {K : ℕ} {P ε₁ ε₂ σSq a : ℝ} {h b lam : Fin K → ℝ}
    (ha : 0 < a) (hε₂ : 0 < ε₂) (hh : ∀ k, 0 < h k)
    (hKKT : IsKKTP1 P ε₁ ε₂ σSq h a b lam) :
    b = optPowerPolicy P ε₁ ε₂ a h :=
  ((isKKTP1_iff_optPowerPolicy ha hε₂ hh).mp ⟨lam, hKKT⟩).1

/-! ### Reduced Subproblems, Admissible Receiver Gains, and Global Optimality for (P1) -/

/-- Reduced subproblem MSE objective `MSE_i(a)` when the first `i` devices transmit at maximum
amplitude `√P` and the remaining devices use inverse-channel equalization `ε₁ / (a h_k ε₂)`. -/
def subProblemMSE {K : ℕ} (P ε₁ ε₂ σSq : ℝ) (h : Fin K → ℝ) (i : ℕ) (a : ℝ) : ℝ :=
  a ^ 2 * ((∑ k : Fin K with k.1 < i, P * (h k) ^ 2 * ε₂) + σSq) -
    2 * a * (∑ k : Fin K with k.1 < i, Real.sqrt P * h k * ε₁) +
    (∑ k : Fin K with i ≤ k.1, (1 - ε₁ ^ 2 / ε₂)) + (i : ℝ)

/-- Unfolding identity for `subProblemMSE`. -/
theorem subProblemMSE_def {K : ℕ} (P ε₁ ε₂ σSq : ℝ) (h : Fin K → ℝ) (i : ℕ) (a : ℝ) :
    subProblemMSE P ε₁ ε₂ σSq h i a =
      a ^ 2 * ((∑ k : Fin K with k.1 < i, P * (h k) ^ 2 * ε₂) + σSq) -
        2 * a * (∑ k : Fin K with k.1 < i, Real.sqrt P * h k * ε₁) +
        (∑ k : Fin K with i ≤ k.1, (1 - ε₁ ^ 2 / ε₂)) + (i : ℝ) := by rfl

/-- Candidate optimal receiver gain `a_i` minimizing the `i`-th reduced subproblem `MSE_i(a)`. -/
def candReceiverGain {K : ℕ} (P ε₁ ε₂ σSq : ℝ) (h : Fin K → ℝ) (i : ℕ) : ℝ :=
  (Real.sqrt P * ε₁ * ∑ k : Fin K with k.1 < i, h k) /
    (P * ε₂ * (∑ k : Fin K with k.1 < i, (h k) ^ 2) + σSq)

/-- Unfolding identity for `candReceiverGain`. -/
theorem candReceiverGain_def {K : ℕ} (P ε₁ ε₂ σSq : ℝ) (h : Fin K → ℝ) (i : ℕ) :
    candReceiverGain P ε₁ ε₂ σSq h i =
      (Real.sqrt P * ε₁ * ∑ k : Fin K with k.1 < i, h k) /
        (P * ε₂ * (∑ k : Fin K with k.1 < i, (h k) ^ 2) + σSq) := by rfl

/-- Admissibility predicate for threshold index `i`: `1 ≤ i ≤ K`, and when `i < K`, the
candidate gain `a_i` satisfies the feasibility threshold `ε₁ / (√P * h_i * ε₂) ≤ a_i`. -/
def IsAdmissibleIndex {K : ℕ} (P ε₁ ε₂ σSq : ℝ) (h : Fin K → ℝ) (i : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ K ∧
    ∀ hi : i < K, ε₁ / (Real.sqrt P * h ⟨i, hi⟩ * ε₂) ≤ candReceiverGain P ε₁ ε₂ σSq h i

/-- Unfolding equivalence for `IsAdmissibleIndex`. -/
theorem isAdmissibleIndex_def {K : ℕ} (P ε₁ ε₂ σSq : ℝ) (h : Fin K → ℝ) (i : ℕ) :
    IsAdmissibleIndex P ε₁ ε₂ σSq h i ↔
      1 ≤ i ∧ i ≤ K ∧
        ∀ hi : i < K,
          ε₁ / (Real.sqrt P * h ⟨i, hi⟩ * ε₂) ≤ candReceiverGain P ε₁ ε₂ σSq h i := by
  exact Iff.rfl

/-- Threshold transmit policy assigning maximum amplitude `√P` to devices `k < i` and
inverse-channel equalization `ε₁ / (a h_k ε₂)` to devices `k ≥ i`. -/
def thresholdPolicy {K : ℕ} (P ε₁ ε₂ a : ℝ) (h : Fin K → ℝ) (i : ℕ) (k : Fin K) : ℝ :=
  if k.1 < i then Real.sqrt P else ε₁ / (a * h k * ε₂)

/-- Unfolding identity for `thresholdPolicy`. -/
theorem thresholdPolicy_def {K : ℕ} (P ε₁ ε₂ a : ℝ) (h : Fin K → ℝ) (i : ℕ) :
    thresholdPolicy P ε₁ ε₂ a h i =
      fun k ↦ if k.1 < i then Real.sqrt P else ε₁ / (a * h k * ε₂) := by rfl

/-- Evaluation of `thresholdPolicy` at device `k`. -/
@[simp]
theorem thresholdPolicy_apply {K : ℕ} (P ε₁ ε₂ a : ℝ) (h : Fin K → ℝ) (i : ℕ) (k : Fin K) :
    thresholdPolicy P ε₁ ε₂ a h i k =
      if k.1 < i then Real.sqrt P else ε₁ / (a * h k * ε₂) := by rfl

private lemma card_filter_lt_eq {K i : ℕ} (hi : i ≤ K) :
    (Finset.univ.filter (fun k : Fin K ↦ k.1 < i)).card = i := by
  have hBij :
      (Finset.univ.filter (fun k : Fin K ↦ k.1 < i)).card =
        (Finset.univ : Finset (Fin i)).card :=
    Finset.card_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hEq ↦ Fin.ext (Fin.mk.inj hEq))
      fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hi⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
  rw [hBij, Finset.card_fin]

/-- Exact evaluation of `otaMSENoISI` at `thresholdPolicy P ε₁ ε₂ a h i` as `subProblemMSE`. -/
theorem otaMSENoISI_thresholdPolicy_eq_subProblemMSE {K : ℕ} {P ε₁ ε₂ σSq a : ℝ}
    {h : Fin K → ℝ} {i : ℕ} (hP : 0 ≤ P) (ha : a ≠ 0) (hε₂ : ε₂ ≠ 0)
    (hh : ∀ k, h k ≠ 0) (hi : i ≤ K) :
    otaMSENoISI ε₁ ε₂ σSq h a (thresholdPolicy P ε₁ ε₂ a h i) =
      subProblemMSE P ε₁ ε₂ σSq h i a := by
  rw [otaMSENoISI_def, subProblemMSE_def]
  let f : Fin K → ℝ := fun k ↦
    (a * thresholdPolicy P ε₁ ε₂ a h i k * h k) ^ 2 * ε₂ + 1 -
      2 * (a * thresholdPolicy P ε₁ ε₂ a h i k * h k * ε₁)
  have hCombine :
      (∑ k : Fin K, ((a * thresholdPolicy P ε₁ ε₂ a h i k * h k) ^ 2 * ε₂ + 1)) -
          2 * (∑ k : Fin K, a * thresholdPolicy P ε₁ ε₂ a h i k * h k * ε₁) =
        ∑ k : Fin K, f k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hCombine, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin K))
    (fun k : Fin K ↦ k.1 < i) f]
  have hLt : (∑ k : Fin K with k.1 < i, f k) =
      a ^ 2 * (∑ k : Fin K with k.1 < i, P * (h k) ^ 2 * ε₂) -
        2 * a * (∑ k : Fin K with k.1 < i, Real.sqrt P * h k * ε₁) + (i : ℝ) := by
    have hTerm : ∀ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 < i),
        f k = a ^ 2 * (P * (h k) ^ 2 * ε₂) - 2 * a * (Real.sqrt P * h k * ε₁) + 1 := by
      intro k hk
      have hki : k.1 < i := (Finset.mem_filter.mp hk).2
      dsimp [f]; rw [thresholdPolicy_apply]; simp only [hki, ↓reduceIte]
      have hSqP : (Real.sqrt P) ^ 2 = P := Real.sq_sqrt hP
      calc (a * Real.sqrt P * h k) ^ 2 * ε₂ + 1 - 2 * (a * Real.sqrt P * h k * ε₁)
          = a ^ 2 * ((Real.sqrt P) ^ 2 * (h k) ^ 2 * ε₂) -
              2 * a * (Real.sqrt P * h k * ε₁) + 1 := by ring
        _ = a ^ 2 * (P * (h k) ^ 2 * ε₂) - 2 * a * (Real.sqrt P * h k * ε₁) + 1 := by rw [hSqP]
    rw [Finset.sum_congr rfl hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_lt_eq hi,
      ← Finset.mul_sum, ← Finset.mul_sum]
  have hGe : (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ ¬ k.1 < i), f k) =
      ∑ k : Fin K with i ≤ k.1, (1 - ε₁ ^ 2 / ε₂) := by
    have hFilt : Finset.univ.filter (fun k : Fin K ↦ ¬ k.1 < i) =
        Finset.univ.filter (fun k : Fin K ↦ i ≤ k.1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [hFilt]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hnot : ¬ k.1 < i := not_lt.mpr (Finset.mem_filter.mp hk).2
    dsimp [f]; rw [thresholdPolicy_apply]; simp only [hnot, ↓reduceIte]
    have hne : h k ≠ 0 := hh k
    field_simp [ha, hε₂, hne]; ring
  rw [hLt, hGe]; ring

private lemma sum_filter_lt_pos {K i : ℕ} {g : Fin K → ℝ} (hK : 0 < K) (hi : 1 ≤ i)
    (hg : ∀ k, 0 < g k) : 0 < ∑ k : Fin K with k.1 < i, g k :=
  Finset.sum_pos' (fun k _ ↦ (hg k).le)
    ⟨⟨0, hK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hg _⟩

/-- Positivity of the candidate receiver gain `candReceiverGain` for `1 ≤ i` and `0 < K`. -/
theorem candReceiverGain_pos {K : ℕ} {P ε₁ ε₂ σSq : ℝ} {h : Fin K → ℝ} {i : ℕ}
    (hK : 0 < K) (hi : 1 ≤ i) (hP : 0 < P) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hσ : 0 ≤ σSq)
    (hh : ∀ k, 0 < h k) :
    0 < candReceiverGain P ε₁ ε₂ σSq h i := by
  rw [candReceiverGain_def]
  have hSum1 : 0 < ∑ k : Fin K with k.1 < i, h k := sum_filter_lt_pos hK hi hh
  have hSum2 : 0 < ∑ k : Fin K with k.1 < i, (h k) ^ 2 :=
    sum_filter_lt_pos hK hi fun k ↦ sq_pos_of_pos (hh k)
  exact div_pos (by positivity) (by positivity)

/-- Any admissible index `i` induces a positive candidate gain `a_i > 0` and a feasible threshold
power policy satisfying `∀ k, |b k| ≤ √P`. -/
theorem thresholdPolicy_feasible_of_isAdmissible {K : ℕ} {P ε₁ ε₂ σSq : ℝ} {h : Fin K → ℝ}
    {i : ℕ} (hAdm : IsAdmissibleIndex P ε₁ ε₂ σSq h i) (hP : 0 < P) (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hσ : 0 ≤ σSq) (hMono : Monotone h) (hh : ∀ k, 0 < h k) :
    0 < candReceiverGain P ε₁ ε₂ σSq h i ∧
      ∀ k, |thresholdPolicy P ε₁ ε₂ (candReceiverGain P ε₁ ε₂ σSq h i) h i k| ≤
        Real.sqrt P := by
  rw [isAdmissibleIndex_def] at hAdm
  rcases hAdm with ⟨hi1, hiK, hThr⟩
  have hK : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_trans hi1 hiK)
  have haPos : 0 < candReceiverGain P ε₁ ε₂ σSq h i :=
    candReceiverGain_pos hK hi1 hP hε₁ hε₂ hσ hh
  refine ⟨haPos, fun k ↦ ?_⟩
  rw [thresholdPolicy_apply]
  split_ifs with hlt
  · exact abs_le.mpr ⟨by linarith [Real.sqrt_nonneg P], le_rfl⟩
  · have hiLt : i < K := lt_of_le_of_lt (not_lt.mp hlt) k.2
    have hhi : h ⟨i, hiLt⟩ ≤ h k := hMono (Fin.mk_le_mk.mpr (not_lt.mp hlt))
    have hBound := hThr hiLt
    have hSqrt : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
    have hkPos : 0 < h k := hh k
    have hiPos : 0 < h ⟨i, hiLt⟩ := hh ⟨i, hiLt⟩
    have hPos : 0 < ε₁ / (candReceiverGain P ε₁ ε₂ σSq h i * h k * ε₂) := by positivity
    rw [abs_of_pos hPos, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hBound
    calc
      ε₁ ≤ candReceiverGain P ε₁ ε₂ σSq h i * (Real.sqrt P * h ⟨i, hiLt⟩ * ε₂) := hBound
      _ ≤ candReceiverGain P ε₁ ε₂ σSq h i * (Real.sqrt P * h k * ε₂) := by gcongr
      _ = Real.sqrt P * (candReceiverGain P ε₁ ε₂ σSq h i * h k * ε₂) := by ring

private lemma sum_filter_lt_succ {K i : ℕ} (hi : i < K) (g : Fin K → ℝ) :
    (∑ k : Fin K with k.1 < i + 1, g k) = (∑ k : Fin K with k.1 < i, g k) + g ⟨i, hi⟩ := by
  let S : Finset (Fin K) := Finset.univ.filter (fun k : Fin K ↦ k.1 < i + 1)
  have hMem : (⟨i, hi⟩ : Fin K) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self i⟩
  rw [show (∑ k : Fin K with k.1 < i + 1, g k) = ∑ k ∈ S, g k from rfl,
    ← Finset.add_sum_erase S g hMem]
  have hErase : S.erase ⟨i, hi⟩ = Finset.univ.filter (fun k : Fin K ↦ k.1 < i) := by
    ext k; simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff]; omega
  rw [hErase, add_comm]

private lemma sum_filter_le_eq_add_succ {K i : ℕ} (hi : i < K) (g : Fin K → ℝ) :
    (∑ k : Fin K with i ≤ k.1, g k) = g ⟨i, hi⟩ + ∑ k : Fin K with i + 1 ≤ k.1, g k := by
  let S : Finset (Fin K) := Finset.univ.filter (fun k : Fin K ↦ i ≤ k.1)
  have hMem : (⟨i, hi⟩ : Fin K) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  rw [show (∑ k : Fin K with i ≤ k.1, g k) = ∑ k ∈ S, g k from rfl,
    ← Finset.add_sum_erase S g hMem]
  have hErase : S.erase ⟨i, hi⟩ = Finset.univ.filter (fun k : Fin K ↦ i + 1 ≤ k.1) := by
    ext k; simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff]; omega
  rw [hErase]

private lemma subProblemMSE_eq_vertex_add {K : ℕ} {P ε₁ ε₂ σSq : ℝ} {h : Fin K → ℝ}
    {i : ℕ} (hK : 0 < K) (hi : 1 ≤ i) (hP : 0 < P) (hε₂ : 0 < ε₂) (hσ : 0 ≤ σSq)
    (hh : ∀ k, 0 < h k) (a : ℝ) :
    subProblemMSE P ε₁ ε₂ σSq h i a =
      subProblemMSE P ε₁ ε₂ σSq h i (candReceiverGain P ε₁ ε₂ σSq h i) +
        (P * ε₂ * (∑ k : Fin K with k.1 < i, (h k) ^ 2) + σSq) *
          (a - candReceiverGain P ε₁ ε₂ σSq h i) ^ 2 := by
  let A : ℝ := P * ε₂ * (∑ k : Fin K with k.1 < i, (h k) ^ 2) + σSq
  let B : ℝ := Real.sqrt P * ε₁ * ∑ k : Fin K with k.1 < i, h k
  have hSum2 : 0 < ∑ k : Fin K with k.1 < i, (h k) ^ 2 :=
    sum_filter_lt_pos hK hi fun k ↦ sq_pos_of_pos (hh k)
  have hAPos : 0 < A := by dsimp [A]; positivity
  have hA_eq : (∑ k : Fin K with k.1 < i, P * (h k) ^ 2 * ε₂) + σSq = A := by
    dsimp [A]; rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hB_eq : (∑ k : Fin K with k.1 < i, Real.sqrt P * h k * ε₁) = B := by
    dsimp [B]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [subProblemMSE_def, subProblemMSE_def, hA_eq, hB_eq, candReceiverGain_def]
  change a ^ 2 * A - 2 * a * B + _ + _ =
    (B / A) ^ 2 * A - 2 * (B / A) * B + _ + _ + A * (a - B / A) ^ 2
  field_simp [hAPos.ne']; ring

private lemma subProblemMSE_le_of_gain_le {K : ℕ} {P ε₁ ε₂ σSq : ℝ} {h : Fin K → ℝ}
    {i : ℕ} (hK : 0 < K) (hi : 1 ≤ i) (hP : 0 < P) (hε₂ : 0 < ε₂) (hσ : 0 ≤ σSq)
    (hh : ∀ k, 0 < h k) {x y : ℝ}
    (h1 : candReceiverGain P ε₁ ε₂ σSq h i ≤ x) (h2 : x ≤ y) :
    subProblemMSE P ε₁ ε₂ σSq h i x ≤ subProblemMSE P ε₁ ε₂ σSq h i y := by
  rw [subProblemMSE_eq_vertex_add hK hi hP hε₂ hσ hh x,
    subProblemMSE_eq_vertex_add hK hi hP hε₂ hσ hh y]
  have hSum2 : 0 < ∑ k : Fin K with k.1 < i, (h k) ^ 2 :=
    sum_filter_lt_pos hK hi fun k ↦ sq_pos_of_pos (hh k)
  have hSq := pow_le_pow_left₀ (sub_nonneg.mpr h1) (sub_le_sub_right h2 _) 2
  gcongr

private lemma subProblemMSE_le_of_le_gain {K : ℕ} {P ε₁ ε₂ σSq : ℝ} {h : Fin K → ℝ}
    {i : ℕ} (hK : 0 < K) (hi : 1 ≤ i) (hP : 0 < P) (hε₂ : 0 < ε₂) (hσ : 0 ≤ σSq)
    (hh : ∀ k, 0 < h k) {x y : ℝ}
    (h1 : y ≤ x) (h2 : x ≤ candReceiverGain P ε₁ ε₂ σSq h i) :
    subProblemMSE P ε₁ ε₂ σSq h i x ≤ subProblemMSE P ε₁ ε₂ σSq h i y := by
  rw [subProblemMSE_eq_vertex_add hK hi hP hε₂ hσ hh x,
    subProblemMSE_eq_vertex_add hK hi hP hε₂ hσ hh y]
  have hSum2 : 0 < ∑ k : Fin K with k.1 < i, (h k) ^ 2 :=
    sum_filter_lt_pos hK hi fun k ↦ sq_pos_of_pos (hh k)
  have hSq := pow_le_pow_left₀ (sub_nonneg.mpr h2) (sub_le_sub_left h1 _) 2
  have hEq : ∀ u v : ℝ, (u - v) ^ 2 = (v - u) ^ 2 := fun u v ↦ by ring
  rw [hEq x, hEq y]; gcongr

private lemma subProblemMSE_step {K : ℕ} {P ε₁ ε₂ σSq : ℝ} {h : Fin K → ℝ} {i : ℕ}
    (hi : i < K) (hP : 0 < P) (hε₂ : ε₂ ≠ 0) (hhi : h ⟨i, hi⟩ ≠ 0) (a : ℝ) :
    subProblemMSE P ε₁ ε₂ σSq h i a - subProblemMSE P ε₁ ε₂ σSq h (i + 1) a =
      -(P * (h ⟨i, hi⟩) ^ 2 * ε₂ * (a - ε₁ / (Real.sqrt P * h ⟨i, hi⟩ * ε₂)) ^ 2) := by
  have hCast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
  have hSqP : (Real.sqrt P) ^ 2 = P := Real.sq_sqrt hP.le
  have hSqrtNe : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  have hCore :
      -(a ^ 2 * (Real.sqrt P) ^ 2 * (h ⟨i, hi⟩) ^ 2 * ε₂ -
          2 * a * Real.sqrt P * h ⟨i, hi⟩ * ε₁ + ε₁ ^ 2 / ε₂) =
        -((Real.sqrt P) ^ 2 * (h ⟨i, hi⟩) ^ 2 * ε₂ *
          (a - ε₁ / (Real.sqrt P * h ⟨i, hi⟩ * ε₂)) ^ 2) := by
    field_simp [hSqrtNe, hhi, hε₂]; ring
  rw [hSqP] at hCore
  linarith [show
    subProblemMSE P ε₁ ε₂ σSq h i a - subProblemMSE P ε₁ ε₂ σSq h (i + 1) a =
      -(a ^ 2 * P * (h ⟨i, hi⟩) ^ 2 * ε₂ - 2 * a * Real.sqrt P * h ⟨i, hi⟩ * ε₁ +
        ε₁ ^ 2 / ε₂) by
      rw [subProblemMSE_def, subProblemMSE_def,
        sum_filter_lt_succ hi (fun k ↦ P * (h k) ^ 2 * ε₂),
        sum_filter_lt_succ hi (fun k ↦ Real.sqrt P * h k * ε₁),
        sum_filter_le_eq_add_succ hi (fun _ ↦ (1 - ε₁ ^ 2 / ε₂)), hCast]; ring]

private lemma subProblemMSE_step_threshold {K : ℕ} {P ε₁ ε₂ σSq : ℝ} {h : Fin K → ℝ} {i : ℕ}
    (hi : i < K) (hP : 0 < P) (hε₂ : ε₂ ≠ 0) (hhi : h ⟨i, hi⟩ ≠ 0) :
    subProblemMSE P ε₁ ε₂ σSq h i (ε₁ / (Real.sqrt P * h ⟨i, hi⟩ * ε₂)) =
      subProblemMSE P ε₁ ε₂ σSq h (i + 1) (ε₁ / (Real.sqrt P * h ⟨i, hi⟩ * ε₂)) := by
  have hDiff := subProblemMSE_step (σSq := σSq) (ε₁ := ε₁) hi hP hε₂ hhi
    (ε₁ / (Real.sqrt P * h ⟨i, hi⟩ * ε₂))
  rw [sub_self, zero_pow two_ne_zero, mul_zero, neg_zero] at hDiff; linarith

private lemma candReceiverGain_step_balance {K : ℕ} {P ε₁ ε₂ σSq : ℝ} {h : Fin K → ℝ}
    {i : ℕ} (hi : i < K) (hP : 0 < P) (hε₂ : 0 < ε₂) (hh : ∀ k, 0 < h k) :
    let t := ε₁ / (Real.sqrt P * h ⟨i, hi⟩ * ε₂)
    (P * ε₂ * (∑ k : Fin K with k.1 < i + 1, (h k) ^ 2) + σSq) * t -
        (Real.sqrt P * ε₁ * ∑ k : Fin K with k.1 < i + 1, h k) =
      (P * ε₂ * (∑ k : Fin K with k.1 < i, (h k) ^ 2) + σSq) * t -
        (Real.sqrt P * ε₁ * ∑ k : Fin K with k.1 < i, h k) := by
  intro t
  rw [sum_filter_lt_succ hi (fun k ↦ (h k) ^ 2), sum_filter_lt_succ hi h]
  have hSqrt : (Real.sqrt P) ^ 2 = P := Real.sq_sqrt hP.le
  have hSqrtNe : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  have hhi : h ⟨i, hi⟩ ≠ 0 := (hh ⟨i, hi⟩).ne'
  have hTerm : P * ε₂ * (h ⟨i, hi⟩) ^ 2 * t = Real.sqrt P * ε₁ * h ⟨i, hi⟩ := by
    dsimp [t]; field_simp [hSqrtNe, hhi, hε₂.ne']; rw [hSqrt]; ring
  linarith

private lemma candReceiverGain_lt_threshold_succ {K : ℕ} {P ε₁ ε₂ σSq : ℝ} {h : Fin K → ℝ}
    {i : ℕ} (hK : 0 < K) (hi1 : 1 ≤ i) (hi : i < K) (hP : 0 < P) (hε₂ : 0 < ε₂)
    (hσ : 0 ≤ σSq) (hh : ∀ k, 0 < h k)
    (hLt : candReceiverGain P ε₁ ε₂ σSq h i < ε₁ / (Real.sqrt P * h ⟨i, hi⟩ * ε₂)) :
    candReceiverGain P ε₁ ε₂ σSq h (i + 1) < ε₁ / (Real.sqrt P * h ⟨i, hi⟩ * ε₂) := by
  have hSum1 : 0 < ∑ k : Fin K with k.1 < i, (h k) ^ 2 :=
    sum_filter_lt_pos hK hi1 fun k ↦ sq_pos_of_pos (hh k)
  have hSum2 : 0 < ∑ k : Fin K with k.1 < i + 1, (h k) ^ 2 :=
    sum_filter_lt_pos hK (by omega) fun k ↦ sq_pos_of_pos (hh k)
  rw [candReceiverGain_def, div_lt_iff₀ (by positivity)] at hLt
  rw [candReceiverGain_def, div_lt_iff₀ (by positivity)]
  linarith [candReceiverGain_step_balance (σSq := σSq) (ε₁ := ε₁) hi hP hε₂ hh]

private lemma threshold_le_candReceiverGain_succ {K : ℕ} {P ε₁ ε₂ σSq : ℝ} {h : Fin K → ℝ}
    {i : ℕ} (hK : 0 < K) (hi1 : 1 ≤ i) (hi : i < K) (hP : 0 < P) (hε₂ : 0 < ε₂)
    (hσ : 0 ≤ σSq) (hh : ∀ k, 0 < h k)
    (hLe : ε₁ / (Real.sqrt P * h ⟨i, hi⟩ * ε₂) ≤ candReceiverGain P ε₁ ε₂ σSq h i) :
    ε₁ / (Real.sqrt P * h ⟨i, hi⟩ * ε₂) ≤ candReceiverGain P ε₁ ε₂ σSq h (i + 1) := by
  have hSum1 : 0 < ∑ k : Fin K with k.1 < i, (h k) ^ 2 :=
    sum_filter_lt_pos hK hi1 fun k ↦ sq_pos_of_pos (hh k)
  have hSum2 : 0 < ∑ k : Fin K with k.1 < i + 1, (h k) ^ 2 :=
    sum_filter_lt_pos hK (by omega) fun k ↦ sq_pos_of_pos (hh k)
  rw [candReceiverGain_def, le_div_iff₀ (by positivity)] at hLe
  rw [candReceiverGain_def, le_div_iff₀ (by positivity)]
  linarith [candReceiverGain_step_balance (σSq := σSq) (ε₁ := ε₁) hi hP hε₂ hh]

private lemma isAdmissibleIndex_succ {K : ℕ} {P ε₁ ε₂ σSq : ℝ} {h : Fin K → ℝ} {i : ℕ}
    (hAdm : IsAdmissibleIndex P ε₁ ε₂ σSq h i) (hi1 : i + 1 ≤ K) (hP : 0 < P)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hσ : 0 ≤ σSq) (hMono : Monotone h) (hh : ∀ k, 0 < h k) :
    IsAdmissibleIndex P ε₁ ε₂ σSq h (i + 1) := by
  rw [isAdmissibleIndex_def] at hAdm ⊢
  rcases hAdm with ⟨hiGe1, _, hThr⟩
  refine ⟨by omega, hi1, fun hi1K ↦ ?_⟩
  have hiK : i < K := by omega
  have hK : 0 < K := by omega
  have hLeSucc := threshold_le_candReceiverGain_succ hK hiGe1 hiK hP hε₂ hσ hh (hThr hiK)
  have hSqrt : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  have hi0 : 0 < h ⟨i, hiK⟩ := hh ⟨i, hiK⟩
  have hi1Pos : 0 < h ⟨i + 1, hi1K⟩ := hh ⟨i + 1, hi1K⟩
  have hMonoStep : h ⟨i, hiK⟩ ≤ h ⟨i + 1, hi1K⟩ := hMono (Fin.mk_le_mk.mpr (Nat.le_succ i))
  exact le_trans (by gcongr) hLeSucc

/-- Monotonicity of reduced subproblem minima: `i ↦ subProblemMSE ... i (candReceiverGain ... i)`
is nondecreasing for `1 ≤ i ≤ K`. -/
theorem subProblemMSE_candReceiverGain_mono {K : ℕ} {P ε₁ ε₂ σSq : ℝ} {h : Fin K → ℝ}
    {i : ℕ} (hK : 0 < K) (hi1 : 1 ≤ i) (hiK : i + 1 ≤ K) (hP : 0 < P) (hε₂ : 0 < ε₂)
    (hσ : 0 ≤ σSq) (hh : ∀ k, 0 < h k) :
    subProblemMSE P ε₁ ε₂ σSq h i (candReceiverGain P ε₁ ε₂ σSq h i) ≤
      subProblemMSE P ε₁ ε₂ σSq h (i + 1) (candReceiverGain P ε₁ ε₂ σSq h (i + 1)) := by
  have hVertex :
      subProblemMSE P ε₁ ε₂ σSq h i (candReceiverGain P ε₁ ε₂ σSq h i) ≤
        subProblemMSE P ε₁ ε₂ σSq h i (candReceiverGain P ε₁ ε₂ σSq h (i + 1)) := by
    rw [subProblemMSE_eq_vertex_add hK hi1 hP hε₂ hσ hh
      (candReceiverGain P ε₁ ε₂ σSq h (i + 1))]
    have hSum2 : 0 < ∑ k : Fin K with k.1 < i, (h k) ^ 2 :=
      sum_filter_lt_pos hK hi1 fun k ↦ sq_pos_of_pos (hh k)
    have hNonneg : 0 ≤ (P * ε₂ * (∑ k : Fin K with k.1 < i, (h k) ^ 2) + σSq) *
        (candReceiverGain P ε₁ ε₂ σSq h (i + 1) - candReceiverGain P ε₁ ε₂ σSq h i) ^ 2 := by
      positivity
    linarith
  have hiLt : i < K := by omega
  have hStep := subProblemMSE_step (σSq := σSq) (ε₁ := ε₁) hiLt hP hε₂.ne' (hh ⟨i, hiLt⟩).ne'
    (candReceiverGain P ε₁ ε₂ σSq h (i + 1))
  have hNeg : 0 ≤ P * (h ⟨i, hiLt⟩) ^ 2 * ε₂ *
      (candReceiverGain P ε₁ ε₂ σSq h (i + 1) -
        ε₁ / (Real.sqrt P * h ⟨i, hiLt⟩ * ε₂)) ^ 2 := by positivity
  linarith

private lemma threshold_antitone {K : ℕ} {P ε₁ ε₂ : ℝ} {h : Fin K → ℝ} (hP : 0 < P)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hMono : Monotone h) (hh : ∀ k, 0 < h k)
    {k₁ k₂ : Fin K} (hk : k₁ ≤ k₂) :
    ε₁ / (Real.sqrt P * h k₂ * ε₂) ≤ ε₁ / (Real.sqrt P * h k₁ * ε₂) := by
  have hSqrt : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  have h1 : 0 < h k₁ := hh k₁
  have h2 : 0 < h k₂ := hh k₂
  have hhLe : h k₁ ≤ h k₂ := hMono hk
  gcongr

private lemma candReceiverGain_one_le_threshold_zero {K : ℕ} {P ε₁ ε₂ σSq : ℝ}
    {h : Fin K → ℝ} (hK : 0 < K) (hP : 0 < P) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hσ : 0 ≤ σSq)
    (hh : ∀ k, 0 < h k) :
    candReceiverGain P ε₁ ε₂ σSq h 1 ≤ ε₁ / (Real.sqrt P * h ⟨0, hK⟩ * ε₂) := by
  rw [candReceiverGain_def]
  have hFilt : Finset.univ.filter (fun k : Fin K ↦ k.1 < 1) = {⟨0, hK⟩} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hS1 : (∑ k : Fin K with k.1 < 1, h k) = h ⟨0, hK⟩ := by
    rw [show (∑ k : Fin K with k.1 < 1, h k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 < 1), h k from rfl, hFilt,
      Finset.sum_singleton]
  have hS2 : (∑ k : Fin K with k.1 < 1, (h k) ^ 2) = (h ⟨0, hK⟩) ^ 2 := by
    rw [show (∑ k : Fin K with k.1 < 1, (h k) ^ 2) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 < 1), (h k) ^ 2 from rfl, hFilt,
      Finset.sum_singleton]
  rw [hS1, hS2]
  have hSqrt : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  have h0 : 0 < h ⟨0, hK⟩ := hh ⟨0, hK⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hSqP : (Real.sqrt P) ^ 2 = P := Real.sq_sqrt hP.le
  calc
    Real.sqrt P * ε₁ * h ⟨0, hK⟩ * (Real.sqrt P * h ⟨0, hK⟩ * ε₂) =
        ε₁ * (P * ε₂ * (h ⟨0, hK⟩) ^ 2) := by
      calc
        _ = (Real.sqrt P) ^ 2 * ε₁ * ε₂ * (h ⟨0, hK⟩) ^ 2 := by ring
        _ = ε₁ * (P * ε₂ * (h ⟨0, hK⟩) ^ 2) := by rw [hSqP]; ring
    _ ≤ ε₁ * (P * ε₂ * (h ⟨0, hK⟩) ^ 2 + σSq) := by gcongr; linarith

private lemma finset_downward_eq_filter_lt {K : ℕ} (F : Finset (Fin K))
    (hDown : ∀ k₁ k₂ : Fin K, k₁ ≤ k₂ → k₂ ∈ F → k₁ ∈ F) :
    F = Finset.univ.filter (fun k : Fin K ↦ k.1 < F.card) := by
  have hSub : F ⊆ Finset.univ.filter (fun k : Fin K ↦ k.1 < F.card) := by
    intro k hk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ k, ?_⟩
    have hCard := Finset.card_le_card (show Finset.univ.filter (fun k' : Fin K ↦ k'.1 < k.1 + 1) ⊆ F
      from fun k' hk' ↦ hDown k' k (Fin.mk_le_mk.mpr (by
        have := (Finset.mem_filter.mp hk').2; omega)) hk)
    rw [card_filter_lt_eq (by omega)] at hCard
    omega
  exact Finset.eq_of_subset_of_card_le hSub
    (by rw [card_filter_lt_eq ((Finset.card_le_univ F).trans_eq (Finset.card_fin K))])

/-- Global optimality theorem for Problem (P1): there exists an admissible index `iStar`
minimizing the reduced subproblem MSE across all admissible indices, whose associated receiver
gain `aStar` and transmit allocation `bStar` satisfy primal feasibility, KKT conditions, and
achieve the global minimum of `otaMSENoISI` over all feasible `(a, b)`. -/
theorem exists_globalMin_p1 {K : ℕ} {P ε₁ ε₂ σSq : ℝ} {h : Fin K → ℝ}
    (hK : 0 < K) (hP : 0 < P) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hσ : 0 ≤ σSq)
    (hMono : Monotone h) (hPos : ∀ k, 0 < h k) :
    ∃ iStar : ℕ, IsAdmissibleIndex P ε₁ ε₂ σSq h iStar ∧
      (∀ i, IsAdmissibleIndex P ε₁ ε₂ σSq h i →
        subProblemMSE P ε₁ ε₂ σSq h iStar (candReceiverGain P ε₁ ε₂ σSq h iStar) ≤
          subProblemMSE P ε₁ ε₂ σSq h i (candReceiverGain P ε₁ ε₂ σSq h i)) ∧
      let aStar := candReceiverGain P ε₁ ε₂ σSq h iStar
      let bStar := optPowerPolicy P ε₁ ε₂ aStar h
      0 < aStar ∧
      (∀ k, |bStar k| ≤ Real.sqrt P) ∧
      (∃ lam, IsKKTP1 P ε₁ ε₂ σSq h aStar bStar lam) ∧
      (∀ (a : ℝ) (b : Fin K → ℝ), (∀ k, |b k| ≤ Real.sqrt P) →
        otaMSENoISI ε₁ ε₂ σSq h aStar bStar ≤ otaMSENoISI ε₁ ε₂ σSq h a b) ∧
      otaMSENoISI ε₁ ε₂ σSq h aStar bStar =
        subProblemMSE P ε₁ ε₂ σSq h iStar aStar := by
  classical
  let t : Fin K → ℝ := fun k ↦ ε₁ / (Real.sqrt P * h k * ε₂)
  let S : Finset ℕ := (Finset.Icc 1 K).filter (IsAdmissibleIndex P ε₁ ε₂ σSq h)
  have hKMem : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hK, le_rfl⟩,
    (isAdmissibleIndex_def P ε₁ ε₂ σSq h K).mpr ⟨hK, le_rfl, fun hi ↦ absurd hi (lt_irrefl K)⟩⟩
  let iStar : ℕ := S.min' ⟨K, hKMem⟩
  have hiStarMem : iStar ∈ S := Finset.min'_mem S ⟨K, hKMem⟩
  have hiStar1 : 1 ≤ iStar := (Finset.mem_Icc.mp (Finset.mem_filter.mp hiStarMem).1).1
  have hiStarK : iStar ≤ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hiStarMem).1).2
  have hiStarAdm : IsAdmissibleIndex P ε₁ ε₂ σSq h iStar := (Finset.mem_filter.mp hiStarMem).2
  have hMin : ∀ i, IsAdmissibleIndex P ε₁ ε₂ σSq h i → iStar ≤ i := fun i hiAdm ↦
    Finset.min'_le S i (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨((isAdmissibleIndex_def P ε₁ ε₂ σSq h i).mp hiAdm).1,
        ((isAdmissibleIndex_def P ε₁ ε₂ σSq h i).mp hiAdm).2.1⟩, hiAdm⟩)
  have hNotAdm : ∀ m, 1 ≤ m → m < iStar →
      ∃ hm : m < K, candReceiverGain P ε₁ ε₂ σSq h m < t ⟨m, hm⟩ := by
    intro m hm1 hmLt
    have hmNotMem : m ∉ S := fun hMem ↦ not_lt_of_ge (Finset.min'_le S m hMem) hmLt
    have hNot : ¬ IsAdmissibleIndex P ε₁ ε₂ σSq h m := fun hAdm ↦
      hmNotMem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, le_trans hmLt.le hiStarK⟩, hAdm⟩)
    rw [isAdmissibleIndex_def] at hNot
    push Not at hNot
    exact hNot hm1 (le_trans hmLt.le hiStarK)
  let aStar : ℝ := candReceiverGain P ε₁ ε₂ σSq h iStar
  let bStar : Fin K → ℝ := optPowerPolicy P ε₁ ε₂ aStar h
  have haStarPos : 0 < aStar := candReceiverGain_pos hK hiStar1 hP hε₁ hε₂ hσ hPos
  have hbStarEq : bStar = thresholdPolicy P ε₁ ε₂ aStar h iStar := by
    ext k
    dsimp [bStar]
    rw [optPowerPolicy_apply, thresholdPolicy_apply]
    have hSqrt : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
    have hkPos : 0 < h k := hPos k
    split_ifs with hlt
    · have hLeA : aStar ≤ t ⟨iStar - 1, lt_of_lt_of_le (by omega) hiStarK⟩ := by
        rcases eq_or_lt_of_le hiStar1 with hi1 | hiGt1
        · have hEq0 : (⟨iStar - 1, lt_of_lt_of_le (by omega) hiStarK⟩ : Fin K) = ⟨0, hK⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hEq0]; dsimp [aStar, t]; rw [← hi1]
          exact candReceiverGain_one_le_threshold_zero hK hP hε₁ hε₂ hσ hPos
        · obtain ⟨hmK, hLt⟩ := hNotAdm (iStar - 1) (by omega) (by omega)
          have hSucc := candReceiverGain_lt_threshold_succ hK (by omega) hmK hP hε₂ hσ hPos hLt
          rw [show (iStar - 1) + 1 = iStar by omega] at hSucc; exact hSucc.le
      have hLeTk : aStar ≤ t k := hLeA.trans
        (threshold_antitone hP hε₁ hε₂ hMono hPos (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hlt)))
      dsimp [t] at hLeTk; rw [le_div_iff₀ (by positivity)] at hLeTk
      exact min_eq_left (by rw [le_div_iff₀ (by positivity)]; linarith)
    · have hiLt : iStar < K := lt_of_le_of_lt (not_lt.mp hlt) k.2
      have hAdmStep := ((isAdmissibleIndex_def P ε₁ ε₂ σSq h iStar).mp hiStarAdm).2.2 hiLt
      have hTkLeA : t k ≤ aStar := (threshold_antitone hP hε₁ hε₂ hMono hPos
        (Fin.mk_le_mk.mpr (not_lt.mp hlt))).trans hAdmStep
      dsimp [t] at hTkLeA; rw [div_le_iff₀ (by positivity)] at hTkLeA
      exact min_eq_right (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hbStarFeas : ∀ k, |bStar k| ≤ Real.sqrt P := by
    rw [hbStarEq]
    exact (thresholdPolicy_feasible_of_isAdmissible hiStarAdm hP hε₁ hε₂ hσ hMono hPos).2
  have hMseEq :
      otaMSENoISI ε₁ ε₂ σSq h aStar bStar = subProblemMSE P ε₁ ε₂ σSq h iStar aStar := by
    rw [hbStarEq]
    exact otaMSENoISI_thresholdPolicy_eq_subProblemMSE hP.le haStarPos.ne' hε₂.ne'
      (fun k ↦ (hPos k).ne') hiStarK
  have hKKT : ∃ lam, IsKKTP1 P ε₁ ε₂ σSq h aStar bStar lam := by
    rw [isKKTP1_iff_optPowerPolicy haStarPos hε₂ hPos]
    refine ⟨rfl, ?_⟩
    have hTerms : (∑ k : Fin K, ((bStar k * h k) ^ 2 * ε₂ * aStar - bStar k * h k * ε₁)) =
        -(aStar * σSq) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin K))
        (fun k : Fin K ↦ k.1 < iStar)]
      have hLt : (∑ k : Fin K with k.1 < iStar,
          ((bStar k * h k) ^ 2 * ε₂ * aStar - bStar k * h k * ε₁)) =
          aStar * (P * ε₂ * ∑ k : Fin K with k.1 < iStar, (h k) ^ 2) -
            Real.sqrt P * ε₁ * ∑ k : Fin K with k.1 < iStar, h k := by
        have hEach : ∀ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 < iStar),
            (bStar k * h k) ^ 2 * ε₂ * aStar - bStar k * h k * ε₁ =
              aStar * (P * ε₂ * (h k) ^ 2) - Real.sqrt P * ε₁ * h k := fun k hk ↦ by
          have hki : k.1 < iStar := (Finset.mem_filter.mp hk).2
          have hbk : bStar k = Real.sqrt P := by
            rw [hbStarEq, thresholdPolicy_apply]; simp only [hki, ↓reduceIte]
          have hSqP : (Real.sqrt P) ^ 2 = P := Real.sq_sqrt hP.le
          rw [hbk]
          calc (Real.sqrt P * h k) ^ 2 * ε₂ * aStar - Real.sqrt P * h k * ε₁
              = aStar * ((Real.sqrt P) ^ 2 * ε₂ * (h k) ^ 2) - Real.sqrt P * ε₁ * h k := by ring
            _ = aStar * (P * ε₂ * (h k) ^ 2) - Real.sqrt P * ε₁ * h k := by rw [hSqP]
        rw [Finset.sum_congr rfl hEach, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have hGe : (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ ¬ k.1 < iStar),
          ((bStar k * h k) ^ 2 * ε₂ * aStar - bStar k * h k * ε₁)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hnot : ¬ k.1 < iStar := (Finset.mem_filter.mp hk).2
        have hbk : bStar k = ε₁ / (aStar * h k * ε₂) := by
          rw [hbStarEq, thresholdPolicy_apply]; simp only [hnot, ↓reduceIte]
        rw [hbk]; field_simp [haStarPos.ne', (hPos k).ne', hε₂.ne']; ring
      have hDenPos : 0 < P * ε₂ * (∑ k : Fin K with k.1 < iStar, (h k) ^ 2) + σSq := by
        have hSum2 : 0 < ∑ k : Fin K with k.1 < iStar, (h k) ^ 2 :=
          sum_filter_lt_pos hK hiStar1 fun k ↦ sq_pos_of_pos (hPos k)
        positivity
      have hAStarDef : aStar * (P * ε₂ * (∑ k : Fin K with k.1 < iStar, (h k) ^ 2) + σSq) =
          Real.sqrt P * ε₁ * ∑ k : Fin K with k.1 < iStar, h k := by
        dsimp [aStar]; rw [candReceiverGain_def, div_mul_cancel₀ _ hDenPos.ne']
      rw [hLt, hGe, add_zero]; linarith
    have hSame : (∑ k : Fin K, aStar * ((bStar k * h k) ^ 2 * ε₂)) =
        ∑ k : Fin K, (bStar k * h k) ^ 2 * ε₂ * aStar :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    have hExpand : aStar * ((∑ k : Fin K, (bStar k * h k) ^ 2 * ε₂) + σSq) -
        (∑ k : Fin K, bStar k * h k * ε₁) =
        (∑ k : Fin K, ((bStar k * h k) ^ 2 * ε₂ * aStar - bStar k * h k * ε₁)) + aStar * σSq := by
      rw [mul_add, Finset.mul_sum, hSame, add_sub_right_comm, ← Finset.sum_sub_distrib]
    linarith
  have hSubMin : ∀ i, IsAdmissibleIndex P ε₁ ε₂ σSq h i →
      subProblemMSE P ε₁ ε₂ σSq h iStar aStar ≤
        subProblemMSE P ε₁ ε₂ σSq h i (candReceiverGain P ε₁ ε₂ σSq h i) := by
    intro i hiAdm
    have hiLe : iStar ≤ i := hMin i hiAdm
    have hiK : i ≤ K := ((isAdmissibleIndex_def P ε₁ ε₂ σSq h i).mp hiAdm).2.1
    have hChain : ∀ n : ℕ, iStar + n ≤ K →
        subProblemMSE P ε₁ ε₂ σSq h iStar aStar ≤
          subProblemMSE P ε₁ ε₂ σSq h (iStar + n)
            (candReceiverGain P ε₁ ε₂ σSq h (iStar + n)) := by
      intro n; induction n with
      | zero => intro _; simpa using le_rfl
      | succ n ih =>
        intro hLeK; exact (ih (by omega)).trans (subProblemMSE_candReceiverGain_mono
          (P := P) (ε₁ := ε₁) (σSq := σSq) hK (by omega) hLeK hP hε₂ hσ hPos)
    simpa [show iStar + (i - iStar) = i by omega] using hChain (i - iStar) (by omega)
  have hVertexIStar : ∀ x : ℝ,
      subProblemMSE P ε₁ ε₂ σSq h iStar aStar ≤ subProblemMSE P ε₁ ε₂ σSq h iStar x := fun x ↦ by
    rw [subProblemMSE_eq_vertex_add hK hiStar1 hP hε₂ hσ hPos x]
    have hSum2 : 0 < ∑ k : Fin K with k.1 < iStar, (h k) ^ 2 :=
      sum_filter_lt_pos hK hiStar1 fun k ↦ sq_pos_of_pos (hPos k)
    have hNonneg : 0 ≤ (P * ε₂ * (∑ k : Fin K with k.1 < iStar, (h k) ^ 2) + σSq) *
        (x - aStar) ^ 2 := by positivity
    linarith
  have hLeftChain : ∀ d m : ℕ, 1 ≤ m → (hmLt : m < iStar) → iStar - m = d + 1 →
      subProblemMSE P ε₁ ε₂ σSq h iStar aStar ≤
        subProblemMSE P ε₁ ε₂ σSq h m (t ⟨m, lt_of_lt_of_le hmLt hiStarK⟩) := by
    intro d; induction d with
    | zero =>
      intro m hm1 hmLt hd
      have hmK : m < K := lt_of_lt_of_le hmLt hiStarK
      rw [subProblemMSE_step_threshold hmK hP hε₂.ne' (hPos ⟨m, hmK⟩).ne',
        show m + 1 = iStar by omega]
      exact hVertexIStar _
    | succ d ih =>
      intro m hm1 hmLt hd
      have hmK : m < K := lt_of_lt_of_le hmLt hiStarK
      have hm1Lt : m + 1 < iStar := by omega
      have hm1K : m + 1 < K := lt_of_lt_of_le hm1Lt hiStarK
      obtain ⟨_, haLt⟩ := hNotAdm (m + 1) (by omega) hm1Lt
      have htLe : t ⟨m + 1, hm1K⟩ ≤ t ⟨m, hmK⟩ :=
        threshold_antitone hP hε₁ hε₂ hMono hPos (Fin.mk_le_mk.mpr (Nat.le_succ m))
      have hMid := subProblemMSE_le_of_gain_le hK (by omega) hP hε₂ hσ hPos haLt.le htLe
      rw [subProblemMSE_step_threshold hmK hP hε₂.ne' (hPos ⟨m, hmK⟩).ne']
      exact (ih (m + 1) (by omega) hm1Lt (by omega)).trans hMid
  have hAdmUp : ∀ m : ℕ, iStar ≤ m → m ≤ K → IsAdmissibleIndex P ε₁ ε₂ σSq h m := by
    intro m hmGe hmK
    have hInd : ∀ n : ℕ, iStar + n ≤ K → IsAdmissibleIndex P ε₁ ε₂ σSq h (iStar + n) := by
      intro n; induction n with
      | zero => intro _; simpa using hiStarAdm
      | succ n ih =>
        intro hLeK; exact isAdmissibleIndex_succ (ih (by omega)) hLeK hP hε₁ hε₂ hσ hMono hPos
    simpa [show iStar + (m - iStar) = m by omega] using hInd (m - iStar) (by omega)
  have hRightChain : ∀ n : ℕ, (hLeK : iStar + n + 1 ≤ K) →
      subProblemMSE P ε₁ ε₂ σSq h iStar aStar ≤
        subProblemMSE P ε₁ ε₂ σSq h (iStar + n + 1)
          (t ⟨iStar + n, Nat.lt_of_succ_le hLeK⟩) := by
    intro n; induction n with
    | zero =>
      intro hLeK
      have hiLtK : iStar < K := Nat.lt_of_succ_le hLeK
      have hFin0 : (⟨iStar + 0, Nat.lt_of_succ_le hLeK⟩ : Fin K) = ⟨iStar, hiLtK⟩ := rfl
      rw [hFin0, Nat.add_zero]; dsimp only [t]
      rw [← subProblemMSE_step_threshold hiLtK hP hε₂.ne' (hPos ⟨iStar, hiLtK⟩).ne']
      exact hVertexIStar _
    | succ n ih =>
      intro hLeK
      have hmK : iStar + n + 1 < K := by omega
      have hmPrevK : iStar + n < K := by omega
      have hPrevThr := ((isAdmissibleIndex_def P ε₁ ε₂ σSq h (iStar + n)).mp
        (hAdmUp (iStar + n) (by omega) (by omega))).2.2 hmPrevK
      have hLePrev :=
        threshold_le_candReceiverGain_succ hK (by omega) hmPrevK hP hε₂ hσ hPos hPrevThr
      have htLe : t ⟨iStar + n + 1, hmK⟩ ≤ t ⟨iStar + n, hmPrevK⟩ :=
        threshold_antitone hP hε₁ hε₂ hMono hPos (Fin.mk_le_mk.mpr (by omega))
      have hMid := subProblemMSE_le_of_le_gain hK (by omega) hP hε₂ hσ hPos htLe hLePrev
      have hFinS : (⟨iStar + (n + 1), Nat.lt_of_succ_le hLeK⟩ : Fin K) = ⟨iStar + n + 1, hmK⟩ := rfl
      rw [show iStar + (n + 1) + 1 = (iStar + n + 1) + 1 by omega, hFinS]; dsimp only [t]
      rw [← subProblemMSE_step_threshold hmK hP hε₂.ne' (hPos ⟨iStar + n + 1, hmK⟩).ne']
      exact (ih (by omega)).trans hMid
  have hGlobalPos : ∀ a : ℝ, 0 < a →
      otaMSENoISI ε₁ ε₂ σSq h aStar bStar ≤
        otaMSENoISI ε₁ ε₂ σSq h a (optPowerPolicy P ε₁ ε₂ a h) := by
    intro a haPos
    let F : Finset (Fin K) := Finset.univ.filter (fun k : Fin K ↦ a ≤ t k)
    let j : ℕ := F.card
    have hjK : j ≤ K := (Finset.card_le_univ F).trans_eq (Finset.card_fin K)
    have hFEq : F = Finset.univ.filter (fun k : Fin K ↦ k.1 < j) :=
      finset_downward_eq_filter_lt F fun k₁ k₂ hk hk₂ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk₂).2.trans
          (threshold_antitone hP hε₁ hε₂ hMono hPos hk)⟩
    have hPolEq : optPowerPolicy P ε₁ ε₂ a h = thresholdPolicy P ε₁ ε₂ a h j := by
      ext k; rw [optPowerPolicy_apply, thresholdPolicy_apply]
      have hMemIff : k.1 < j ↔ a ≤ t k := by
        have h1 : k ∈ Finset.univ.filter (fun k' : Fin K ↦ k'.1 < j) ↔ k ∈ F := by rw [← hFEq]
        simpa [F] using h1
      have hSqrt : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
      have hkPos : 0 < h k := hPos k
      split_ifs with hlt
      · have haLe := hMemIff.mp hlt
        dsimp [t] at haLe; rw [le_div_iff₀ (by positivity)] at haLe
        exact min_eq_left (by rw [le_div_iff₀ (by positivity)]; linarith)
      · have haGt : t k < a := lt_of_not_ge (fun hLe ↦ hlt (hMemIff.mpr hLe))
        dsimp [t] at haGt; rw [div_lt_iff₀ (by positivity)] at haGt
        exact min_eq_right (by rw [div_le_iff₀ (by positivity)]; linarith)
    rw [hMseEq, hPolEq, otaMSENoISI_thresholdPolicy_eq_subProblemMSE hP.le haPos.ne' hε₂.ne'
      (fun k ↦ (hPos k).ne') hjK]
    rcases lt_trichotomy j iStar with hjLt | hjEq | hjGt
    · rcases Nat.eq_zero_or_pos j with hj0 | hjPos
      · have h0NotMem : (⟨0, hK⟩ : Fin K) ∉ F := by rw [hFEq, Finset.mem_filter]; simp [hj0]
        have ht0Lt : t ⟨0, hK⟩ < a := by
          by_contra hLe; push Not at hLe
          exact h0NotMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLe⟩)
        have hZeroGe : subProblemMSE P ε₁ ε₂ σSq h 0 (t ⟨0, hK⟩) ≤
            subProblemMSE P ε₁ ε₂ σSq h 0 a := by
          rw [subProblemMSE_def, subProblemMSE_def]
          have hEmpty : Finset.univ.filter (fun k : Fin K ↦ k.1 < 0) = ∅ := by ext k; simp
          have hS0 : (∑ k : Fin K with k.1 < 0, P * (h k) ^ 2 * ε₂) = 0 := by
            rw [show (∑ k : Fin K with k.1 < 0, P * (h k) ^ 2 * ε₂) =
                ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 < 0), P * (h k) ^ 2 * ε₂ from rfl,
              hEmpty, Finset.sum_empty]
          have hS0' : (∑ k : Fin K with k.1 < 0, Real.sqrt P * h k * ε₁) = 0 := by
            rw [show (∑ k : Fin K with k.1 < 0, Real.sqrt P * h k * ε₁) =
                ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 < 0),
                  Real.sqrt P * h k * ε₁ from rfl, hEmpty, Finset.sum_empty]
          have hSqrt : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
          have h0Pos : 0 < h ⟨0, hK⟩ := hPos ⟨0, hK⟩
          have ht0Pos : 0 ≤ t ⟨0, hK⟩ := by dsimp [t]; positivity
          have hSq : (t ⟨0, hK⟩) ^ 2 * σSq ≤ a ^ 2 * σSq :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0Pos ht0Lt.le 2) hσ
          rw [hS0, hS0']; linarith
        have hEqStep := subProblemMSE_step_threshold (σSq := σSq) (ε₁ := ε₁) hK hP hε₂.ne'
          (hPos ⟨0, hK⟩).ne'
        rw [hj0]
        rcases eq_or_lt_of_le hiStar1 with hi1 | hiGt1
        · have hV1 : subProblemMSE P ε₁ ε₂ σSq h iStar aStar ≤
              subProblemMSE P ε₁ ε₂ σSq h 1 (t ⟨0, hK⟩) := by
            simpa [hi1] using hVertexIStar (t ⟨0, hK⟩)
          exact hV1.trans (hEqStep.symm.le.trans hZeroGe)
        · have h1K : 1 < K := lt_of_lt_of_le hiGt1 hiStarK
          obtain ⟨_, ha1Lt⟩ := hNotAdm 1 le_rfl hiGt1
          have ht1Le0 : t ⟨1, h1K⟩ ≤ t ⟨0, hK⟩ :=
            threshold_antitone hP hε₁ hε₂ hMono hPos (Fin.mk_le_mk.mpr (by omega))
          have hMid1 := subProblemMSE_le_of_gain_le hK le_rfl hP hε₂ hσ hPos ha1Lt.le ht1Le0
          exact ((hLeftChain (iStar - 2) 1 le_rfl hiGt1 (by omega)).trans hMid1).trans
            (hEqStep.symm.le.trans hZeroGe)
      · have hjLtK : j < K := lt_of_lt_of_le hjLt hiStarK
        have hjNotMem : (⟨j, hjLtK⟩ : Fin K) ∉ F := by rw [hFEq, Finset.mem_filter]; simp
        have htjLt : t ⟨j, hjLtK⟩ < a := by
          by_contra hLe; push Not at hLe
          exact hjNotMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLe⟩)
        obtain ⟨_, hajLt⟩ := hNotAdm j hjPos hjLt
        exact (hLeftChain (iStar - j - 1) j hjPos hjLt (by omega)).trans
          (subProblemMSE_le_of_gain_le hK hjPos hP hε₂ hσ hPos hajLt.le htjLt.le)
    · rw [hjEq]; exact hVertexIStar a
    · have hjPos : 1 ≤ j := by omega
      have hjPrevK : j - 1 < K := by omega
      have hjMemF : (⟨j - 1, hjPrevK⟩ : Fin K) ∈ F := by
        rw [hFEq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      have haLePrev : a ≤ t ⟨j - 1, hjPrevK⟩ := (Finset.mem_filter.mp hjMemF).2
      have hPrevThr := ((isAdmissibleIndex_def P ε₁ ε₂ σSq h (j - 1)).mp
        (hAdmUp (j - 1) (by omega) (by omega))).2.2 hjPrevK
      have hPrevLeGain := threshold_le_candReceiverGain_succ hK (by omega) hjPrevK hP hε₂ hσ hPos
        hPrevThr
      rw [show j - 1 + 1 = j by omega] at hPrevLeGain
      have hRightJ := hRightChain (j - iStar - 1) (by omega)
      have hRightJ' : subProblemMSE P ε₁ ε₂ σSq h iStar aStar ≤
          subProblemMSE P ε₁ ε₂ σSq h j (t ⟨j - 1, hjPrevK⟩) := by
        have hFinEq : (⟨iStar + (j - iStar - 1), by omega⟩ : Fin K) = ⟨j - 1, hjPrevK⟩ :=
          Fin.ext (by dsimp; omega)
        simpa [show iStar + (j - iStar - 1) + 1 = j by omega, hFinEq] using hRightJ
      exact hRightJ'.trans
        (subProblemMSE_le_of_le_gain hK hjPos hP hε₂ hσ hPos haLePrev hPrevLeGain)
  refine ⟨iStar, hiStarAdm, hSubMin, haStarPos, hbStarFeas, hKKT, ?_, hMseEq⟩
  intro a b hb
  rcases lt_trichotomy a 0 with haNeg | rfl | haPos
  · have hSym : otaMSENoISI ε₁ ε₂ σSq h (-a) (-b) = otaMSENoISI ε₁ ε₂ σSq h a b := by
      rw [otaMSENoISI_def, otaMSENoISI_def]
      have h1 : (∑ k : Fin K, ((-a * (-b) k * h k) ^ 2 * ε₂ + 1)) =
          ∑ k : Fin K, ((a * b k * h k) ^ 2 * ε₂ + 1) :=
        Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.neg_apply]; ring
      have h2 : (∑ k : Fin K, -a * (-b) k * h k * ε₁) = ∑ k : Fin K, a * b k * h k * ε₁ :=
        Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.neg_apply]; ring
      rw [h1, h2]; ring
    have haNegPos : 0 < -a := neg_pos.mpr haNeg
    exact (hGlobalPos (-a) haNegPos).trans ((otaMSENoISI_optPowerPolicy_le (σSq := σSq)
      haNegPos hε₂ hPos fun k ↦ by simpa [abs_neg] using hb k).trans hSym.le)
  · have hZero : otaMSENoISI ε₁ ε₂ σSq h 0 b = (K : ℝ) := by rw [otaMSENoISI_def]; simp
    let AK : ℝ := P * ε₂ * (∑ k : Fin K, (h k) ^ 2) + σSq
    let BK : ℝ := Real.sqrt P * ε₁ * ∑ k : Fin K, h k
    have hSum1Pos : 0 < ∑ k : Fin K, h k :=
      Finset.sum_pos' (fun k _ ↦ (hPos k).le) ⟨⟨0, hK⟩, Finset.mem_univ _, hPos _⟩
    have hSum2Pos : 0 < ∑ k : Fin K, (h k) ^ 2 :=
      Finset.sum_pos' (fun k _ ↦ sq_nonneg (h k))
        ⟨⟨0, hK⟩, Finset.mem_univ _, sq_pos_of_pos (hPos _)⟩
    have hAKPos : 0 < AK := by dsimp [AK]; positivity
    have hBKPos : 0 < BK := by dsimp [BK]; positivity
    have hSqrt : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
    let δ : ℝ := min (t ⟨K - 1, by omega⟩) (BK / AK)
    have hKm1Pos : 0 < h ⟨K - 1, by omega⟩ := hPos ⟨K - 1, by omega⟩
    have hδPos : 0 < δ := lt_min (by dsimp [t]; positivity) (div_pos hBKPos hAKPos)
    have hPolK : optPowerPolicy P ε₁ ε₂ δ h = thresholdPolicy P ε₁ ε₂ δ h K := by
      ext k; rw [optPowerPolicy_apply, thresholdPolicy_apply]; simp only [k.2, ↓reduceIte]
      have hδLeTk : δ ≤ t k := (min_le_left _ _).trans
        (threshold_antitone hP hε₁ hε₂ hMono hPos (Fin.mk_le_mk.mpr (by omega)))
      have hkPos : 0 < h k := hPos k
      dsimp [t] at hδLeTk; rw [le_div_iff₀ (by positivity)] at hδLeTk
      exact min_eq_left (by rw [le_div_iff₀ (by positivity)]; linarith)
    have hFiltAll : Finset.univ.filter (fun k : Fin K ↦ k.1 < K) = Finset.univ := by ext k; simp
    have hFiltNone : Finset.univ.filter (fun k : Fin K ↦ K ≤ k.1) = ∅ := by ext k; simp
    have hSubKForm : subProblemMSE P ε₁ ε₂ σSq h K δ = (K : ℝ) - δ * (2 * BK - δ * AK) := by
      rw [subProblemMSE_def]
      have hS1 : (∑ k : Fin K with k.1 < K, P * (h k) ^ 2 * ε₂) =
          P * ε₂ * ∑ k : Fin K, (h k) ^ 2 := by
        rw [show (∑ k : Fin K with k.1 < K, P * (h k) ^ 2 * ε₂) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 < K), P * (h k) ^ 2 * ε₂ from rfl,
          hFiltAll, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hS2 : (∑ k : Fin K with k.1 < K, Real.sqrt P * h k * ε₁) = BK := by
        rw [show (∑ k : Fin K with k.1 < K, Real.sqrt P * h k * ε₁) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 < K), Real.sqrt P * h k * ε₁ from rfl,
          hFiltAll]; dsimp [BK]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hS3 : (∑ k : Fin K with K ≤ k.1, (1 - ε₁ ^ 2 / ε₂)) = 0 := by
        rw [show (∑ k : Fin K with K ≤ k.1, (1 - ε₁ ^ 2 / ε₂)) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ K ≤ k.1), (1 - ε₁ ^ 2 / ε₂) from rfl,
          hFiltNone, Finset.sum_empty]
      rw [hS1, hS2, hS3]; dsimp [AK]; ring
    have hδLeGain : δ ≤ BK / AK := min_le_right _ _
    have hStrict : 0 < δ * (2 * BK - δ * AK) :=
      mul_pos hδPos (by linarith [(le_div_iff₀ hAKPos).mp hδLeGain])
    have h1 := hGlobalPos δ hδPos
    rw [hPolK, otaMSENoISI_thresholdPolicy_eq_subProblemMSE hP.le hδPos.ne' hε₂.ne'
      (fun k ↦ (hPos k).ne') le_rfl, hSubKForm] at h1
    linarith
  · exact (hGlobalPos a haPos).trans (otaMSENoISI_optPowerPolicy_le haPos hε₂ hPos hb)

/-! ### Concrete Non-Vacuity Witnesses -/

private lemma sum_fin2_lt_one (g : Fin 2 → ℝ) : (∑ k : Fin 2 with k.1 < 1, g k) = g 0 := by
  have hF : Finset.univ.filter (fun k : Fin 2 ↦ k.1 < 1) = {0} := by decide
  rw [show (∑ k : Fin 2 with k.1 < 1, g k) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ k.1 < 1), g k from rfl, hF, Finset.sum_singleton]

private lemma sum_fin2_ge_one (g : Fin 2 → ℝ) : (∑ k : Fin 2 with 1 ≤ k.1, g k) = g 1 := by
  have hF : Finset.univ.filter (fun k : Fin 2 ↦ 1 ≤ k.1) = {1} := by decide
  rw [show (∑ k : Fin 2 with 1 ≤ k.1, g k) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ 1 ≤ k.1), g k from rfl, hF, Finset.sum_singleton]

private lemma sum_fin2_lt_two (g : Fin 2 → ℝ) : (∑ k : Fin 2 with k.1 < 2, g k) = g 0 + g 1 := by
  have hF : Finset.univ.filter (fun k : Fin 2 ↦ k.1 < 2) = Finset.univ := by decide
  rw [show (∑ k : Fin 2 with k.1 < 2, g k) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ k.1 < 2), g k from rfl, hF, Fin.sum_univ_two]

private lemma sum_fin2_ge_two (g : Fin 2 → ℝ) : (∑ k : Fin 2 with 2 ≤ k.1, g k) = 0 := by
  have hF : Finset.univ.filter (fun k : Fin 2 ↦ 2 ≤ k.1) = ∅ := by decide
  rw [show (∑ k : Fin 2 with 2 ≤ k.1, g k) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ 2 ≤ k.1), g k from rfl, hF, Finset.sum_empty]

/-- Non-vacuity witness for Problem (P1) in the interior regime `i* = 1 < K`, with
`K = 2`, `h = ![1, 10]`, `P = 1`, `σSq = 1 / 100`, `ε₁ = 1`, `ε₂ = 1`, giving `a* = 100 / 101`,
`b* = ![1, 101 / 1000]`, and global minimum MSE `1 / 101`. -/
theorem p1_witness_interior :
    let h : Fin 2 → ℝ := ![1, 10]
    let aStar : ℝ := candReceiverGain 1 1 1 (1 / 100) h 1
    let bStar : Fin 2 → ℝ := optPowerPolicy 1 1 1 aStar h
    IsAdmissibleIndex 1 1 1 (1 / 100) h 1 ∧ aStar = 100 / 101 ∧ bStar = ![1, 101 / 1000] ∧
      otaMSENoISI 1 1 (1 / 100) h aStar bStar = 1 / 101 ∧
      (∀ i, IsAdmissibleIndex 1 1 1 (1 / 100) h i →
        subProblemMSE 1 1 1 (1 / 100) h 1 aStar ≤
          subProblemMSE 1 1 1 (1 / 100) h i (candReceiverGain 1 1 1 (1 / 100) h i)) ∧
      (∃ lam, IsKKTP1 1 1 1 (1 / 100) h aStar bStar lam) ∧
      (∀ (a : ℝ) (b : Fin 2 → ℝ), (∀ k, |b k| ≤ Real.sqrt 1) →
        otaMSENoISI 1 1 (1 / 100) h aStar bStar ≤ otaMSENoISI 1 1 (1 / 100) h a b) := by
  dsimp only
  have hMono : Monotone (![1, 10] : Fin 2 → ℝ) := fun k₁ k₂ hk ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> simp at hk ⊢
  have hPos : ∀ k : Fin 2, 0 < (![1, 10] : Fin 2 → ℝ) k := fun k ↦ by fin_cases k <;> simp
  have hGain1 : candReceiverGain 1 1 1 (1 / 100) ![1, 10] 1 = 100 / 101 := by
    rw [candReceiverGain_def, sum_fin2_lt_one, sum_fin2_lt_one]; simp; norm_num
  have hGain2 : candReceiverGain 1 1 1 (1 / 100) ![1, 10] 2 = 1100 / 10101 := by
    rw [candReceiverGain_def, sum_fin2_lt_two, sum_fin2_lt_two]; simp; norm_num
  have hAdm1 : IsAdmissibleIndex 1 1 1 (1 / 100) ![1, 10] 1 := by
    rw [isAdmissibleIndex_def]; refine ⟨le_rfl, by omega, fun hi ↦ ?_⟩
    rw [hGain1]; simp [show (⟨1, hi⟩ : Fin 2) = 1 from rfl]; norm_num
  have hbStar : optPowerPolicy 1 1 1 (100 / 101) ![1, 10] = ![1, 101 / 1000] := by
    ext k; rw [optPowerPolicy_apply]; fin_cases k <;> simp <;> norm_num
  have hMse1 : otaMSENoISI 1 1 (1 / 100) ![1, 10] (100 / 101) ![1, 101 / 1000] = 1 / 101 := by
    rw [otaMSENoISI_def, Fin.sum_univ_two, Fin.sum_univ_two]; simp; norm_num
  obtain ⟨iStar, hiAdm, _, _, _, _, hGlob, hMseEq⟩ :=
    exists_globalMin_p1 (K := 2) (P := 1) (ε₁ := 1) (ε₂ := 1) (σSq := 1 / 100) (h := ![1, 10])
      (by omega) one_pos one_pos one_pos (by norm_num) hMono hPos
  have hiStar1 : iStar = 1 := by
    have hB := (isAdmissibleIndex_def 1 1 1 (1 / 100) ![1, 10] iStar).mp hiAdm
    rcases (show iStar = 1 ∨ iStar = 2 by omega) with rfl | rfl
    · rfl
    · exfalso
      have hSub2 : subProblemMSE 1 1 1 (1 / 100) ![1, 10] 2 (1100 / 10101) = 8102 / 10101 := by
        rw [subProblemMSE_def, sum_fin2_lt_two, sum_fin2_lt_two, sum_fin2_ge_two]; simp; norm_num
      have hLe := hGlob (100 / 101) ![1, 101 / 1000] fun k ↦ by
        fin_cases k <;> simp [Real.sqrt_one]; norm_num
      rw [hMseEq, hGain2, hSub2, hMse1] at hLe; norm_num at hLe
  have hKKT1 : ∃ lam, IsKKTP1 1 1 1 (1 / 100) ![1, 10] (100 / 101) ![1, 101 / 1000] lam := by
    rw [isKKTP1_iff_optPowerPolicy (by norm_num) one_pos hPos]
    exact ⟨hbStar.symm, by rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp; norm_num⟩
  refine ⟨hAdm1, hGain1, by rw [hGain1, hbStar], by rw [hGain1, hbStar, hMse1], fun i hi ↦ ?_,
    by simpa only [hGain1, hbStar] using hKKT1,
    fun a b hb ↦ by simpa only [hiStar1, hGain1, hbStar] using hGlob a b hb⟩
  have hB := (isAdmissibleIndex_def 1 1 1 (1 / 100) ![1, 10] i).mp hi
  rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
  · exact le_rfl
  · rw [hGain1, hGain2, subProblemMSE_def, subProblemMSE_def, sum_fin2_lt_one, sum_fin2_lt_one,
      sum_fin2_ge_one, sum_fin2_lt_two, sum_fin2_lt_two, sum_fin2_ge_two]
    simp; norm_num

/-- Non-vacuity witness for Problem (P1) in the boundary regime `i* = 2 = K`, with
`K = 2`, `h = ![1, 1]`, `P = 1`, `σSq = 1`, `ε₁ = 1`, `ε₂ = 1`, where `i = 1` is inadmissible and
the global optimum occurs at `i* = 2`, `a* = 2 / 3`, `b* = ![1, 1]`, with MSE `2 / 3`. -/
theorem p1_witness_boundary :
    let h : Fin 2 → ℝ := ![1, 1]
    let aStar : ℝ := candReceiverGain 1 1 1 1 h 2
    let bStar : Fin 2 → ℝ := optPowerPolicy 1 1 1 aStar h
    ¬ IsAdmissibleIndex 1 1 1 1 h 1 ∧ IsAdmissibleIndex 1 1 1 1 h 2 ∧
      aStar = 2 / 3 ∧ bStar = ![1, 1] ∧ otaMSENoISI 1 1 1 h aStar bStar = 2 / 3 ∧
      (∃ lam, IsKKTP1 1 1 1 1 h aStar bStar lam) ∧
      (∀ (a : ℝ) (b : Fin 2 → ℝ), (∀ k, |b k| ≤ Real.sqrt 1) →
        otaMSENoISI 1 1 1 h aStar bStar ≤ otaMSENoISI 1 1 1 h a b) := by
  dsimp only
  have hMono : Monotone (![1, 1] : Fin 2 → ℝ) := fun k₁ k₂ _ ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> simp
  have hPos : ∀ k : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) k := fun k ↦ by fin_cases k <;> simp
  have hNotAdm1 : ¬ IsAdmissibleIndex 1 1 1 1 ![1, 1] 1 := by
    rw [isAdmissibleIndex_def]; intro ⟨_, _, hThr⟩
    have hB := hThr (by omega)
    rw [candReceiverGain_def, sum_fin2_lt_one, sum_fin2_lt_one] at hB
    simp at hB; norm_num at hB
  have hAdm2 : IsAdmissibleIndex 1 1 1 1 ![1, 1] 2 :=
    (isAdmissibleIndex_def 1 1 1 1 ![1, 1] 2).mpr
      ⟨by omega, le_rfl, fun hi ↦ absurd hi (lt_irrefl 2)⟩
  have hGain2 : candReceiverGain 1 1 1 1 ![1, 1] 2 = 2 / 3 := by
    rw [candReceiverGain_def, sum_fin2_lt_two, sum_fin2_lt_two]; simp; norm_num
  have hbStar : optPowerPolicy 1 1 1 (2 / 3) ![1, 1] = ![1, 1] := by
    ext k; rw [optPowerPolicy_apply]; fin_cases k <;> simp <;> norm_num
  have hMse2 : otaMSENoISI 1 1 1 ![1, 1] (2 / 3) ![1, 1] = 2 / 3 := by
    rw [otaMSENoISI_def, Fin.sum_univ_two, Fin.sum_univ_two]; simp; norm_num
  obtain ⟨iStar, hiAdm, _, _, _, _, hGlob, _⟩ :=
    exists_globalMin_p1 (K := 2) (P := 1) (ε₁ := 1) (ε₂ := 1) (σSq := 1) (h := ![1, 1])
      (by omega) one_pos one_pos one_pos zero_le_one hMono hPos
  have hiStar2 : iStar = 2 := by
    have := (isAdmissibleIndex_def 1 1 1 1 ![1, 1] iStar).mp hiAdm
    rcases (show iStar = 1 ∨ iStar = 2 by omega) with rfl | rfl
    · exact absurd hiAdm hNotAdm1
    · rfl
  have hKKT2 : ∃ lam, IsKKTP1 1 1 1 1 ![1, 1] (2 / 3) ![1, 1] lam := by
    rw [isKKTP1_iff_optPowerPolicy (by norm_num) one_pos hPos]
    exact ⟨hbStar.symm, by rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp; norm_num⟩
  refine ⟨hNotAdm1, hAdm2, hGain2, by rw [hGain2, hbStar], by rw [hGain2, hbStar, hMse2],
    by simpa only [hGain2, hbStar] using hKKT2,
    fun a b hb ↦ by simpa only [hiStar2, hGain2, hbStar] using hGlob a b hb⟩

end Papers.arxiv_2405_20877

end

end
