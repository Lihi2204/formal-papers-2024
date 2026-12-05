module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Baradaran, L. M. Nieto, S. Zarrinkamar,
   "Dirac Equation with Space Contributions Embedded in a Quantum-Corrected Gravitational
   Field", arXiv:2408.10598 (v1), https://arxiv.org/abs/2408.10598v1, DOI:
   https://doi.org/10.1016/j.aop.2025.170033. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2408_10598.BetheAnsatz

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Polynomial Bethe-Ansatz Theorem for Zhang's Differential Equation

This module formalizes the polynomial Bethe-ansatz theorem in Section 3 of Baradaran, Nieto,
and Zarrinkamar (`arXiv:2408.10598v1`, Ann. Phys. 478, 170033 (2025)): the differential operator
`zhangPolyOp` acting on $\mathbb{R}[X]$ for Eq. (3.7), the monic product polynomial `bethePoly`
from Eq. (3.9), and the exact equivalence between `zhangPolyOp ... (bethePoly roots) = 0` and
the system of Bethe equations (`IsCorrectedBetheEquations`, `IsBetheRootSystem`).

## Main declarations

* `zhangPolyOp`, `bethePoly`: Zhang's differential operator on $\mathbb{R}[X]$ (Eq. 3.7) and
  the monic root-product polynomial $\mathcal{R}_{1,n}(r) = \prod_{i=1}^n (r - r_i)$ (Eq. 3.9).
* `IsCorrectedBetheEquations`, `IsBetheRootSystem`: Eqs. (3.10a), corrected (3.10b)–(3.10c)
  with $\xi_1 / S^2$ and $\xi_0 / S^2$, and the Bethe-ansatz root equations (3.11).
* `zhangPolyOp_bethePoly_eq_zero_iff`, `isZhangPolynomialEq_of_zhangPolyOp_eq_zero`,
  `isZhangPolynomialEq_bethePoly_of_bethe`, `isZhangPolynomialEq_one_of_bethe_zero`: necessary
  and sufficient conditions for polynomial solutions of Eq. (3.7).

## Source correspondence

* `main.tex` (`arXiv:2408.10598v1`):
  - Section `\label{sect:BAEZhang}`: Eqs. `\label{eq332}` (3.7), `\label{ansatZhang}` (3.9),
    `\label{BAEgeneqs}` (3.10), and `\label{BAroots}` (3.11).

## Formalization Notes

* Eqs. (3.10b)–(3.10c) omit the $1 / S^2$ factor multiplying $\xi_1$ and
  $\xi_0$ that is present in Eq. (3.7). `IsCorrectedBetheEquations` carries
  the exact $\xi_1 / S^2$ and $\xi_0 / S^2$ terms; `Papers/arxiv_2408_10598/Errata.lean` shows
  that the printed forms fail on the explicit $n = 1$ solution when $S^2 \neq 1$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2408_10598

open Polynomial Set

/-- Differential operator in Zhang's Eq. (3.7) acting on polynomials
$\mathbb{R}[X]$. -/
def zhangPolyOp (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ) (P : ℝ[X]) : ℝ[X] :=
  Polynomial.X ^ 3 * P.derivative.derivative +
    (Polynomial.C (2 * lam) * Polynomial.X ^ 3 + Polynomial.C (2 * δ) * Polynomial.X ^ 2 -
      Polynomial.C (2 * β) * Polynomial.X - Polynomial.C (4 * γ)) * P.derivative +
    (Polynomial.C ξ₂ * Polynomial.X ^ 2 + Polynomial.C (ξ₁ / S ^ 2) * Polynomial.X +
      Polynomial.C (ξ₀ / S ^ 2)) * P

theorem zhangPolyOp_def (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ) (P : ℝ[X]) :
    zhangPolyOp S ξ₀ ξ₁ ξ₂ δ lam γ β P =
      Polynomial.X ^ 3 * P.derivative.derivative +
        (Polynomial.C (2 * lam) * Polynomial.X ^ 3 + Polynomial.C (2 * δ) * Polynomial.X ^ 2 -
          Polynomial.C (2 * β) * Polynomial.X - Polynomial.C (4 * γ)) * P.derivative +
        (Polynomial.C ξ₂ * Polynomial.X ^ 2 + Polynomial.C (ξ₁ / S ^ 2) * Polynomial.X +
          Polynomial.C (ξ₀ / S ^ 2)) * P := rfl

/-- Monic Bethe-ansatz polynomial $\mathcal{R}_{1,n}(r) = \prod_{i=1}^n (r - r_i)$ in Eq. (3.9).
For $n = 0$ the empty product equals $1$. -/
def bethePoly {n : ℕ} (roots : Fin n → ℝ) : ℝ[X] :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (roots i))

theorem bethePoly_def {n : ℕ} (roots : Fin n → ℝ) :
    bethePoly roots = ∏ i : Fin n, (Polynomial.X - Polynomial.C (roots i)) := rfl

@[simp]
theorem bethePoly_zero (roots : Fin 0 → ℝ) : bethePoly roots = 1 := by
  simp [bethePoly]

/-- Every Bethe-ansatz root `roots i` vanishes on `bethePoly roots`. -/
theorem bethePoly_eval_root {n : ℕ} (roots : Fin n → ℝ) (i : Fin n) :
    (bethePoly roots).eval (roots i) = 0 := by
  rw [bethePoly_def, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Corrected Bethe-ansatz algebraic constraints (Eq. 3.10a and corrected Eqs. 3.10b–c with
$\xi_1 / S^2$ and $\xi_0 / S^2$ matching Eq. 3.7). -/
def IsCorrectedBetheEquations (S ξ₀ ξ₁ ξ₂ δ lam β : ℝ) {n : ℕ} (roots : Fin n → ℝ) : Prop :=
  ξ₂ + 2 * (n : ℝ) * lam = 0 ∧
    ξ₁ / S ^ 2 + 2 * lam * (∑ i : Fin n, roots i) +
      (n : ℝ) * ((n : ℝ) - 1) + 2 * (n : ℝ) * δ = 0 ∧
    ξ₀ / S ^ 2 + 2 * lam * (∑ i : Fin n, roots i ^ 2) +
      2 * (δ + (n : ℝ) - 1) * (∑ i : Fin n, roots i) - 2 * (n : ℝ) * β = 0

theorem isCorrectedBetheEquations_def (S ξ₀ ξ₁ ξ₂ δ lam β : ℝ) {n : ℕ}
    (roots : Fin n → ℝ) :
    IsCorrectedBetheEquations S ξ₀ ξ₁ ξ₂ δ lam β roots =
      (ξ₂ + 2 * (n : ℝ) * lam = 0 ∧
        ξ₁ / S ^ 2 + 2 * lam * (∑ i : Fin n, roots i) +
          (n : ℝ) * ((n : ℝ) - 1) + 2 * (n : ℝ) * δ = 0 ∧
        ξ₀ / S ^ 2 + 2 * lam * (∑ i : Fin n, roots i ^ 2) +
          2 * (δ + (n : ℝ) - 1) * (∑ i : Fin n, roots i) - 2 * (n : ℝ) * β = 0) := rfl

theorem isCorrectedBetheEquations_iff {S ξ₀ ξ₁ ξ₂ δ lam β : ℝ} {n : ℕ}
    {roots : Fin n → ℝ} :
    IsCorrectedBetheEquations S ξ₀ ξ₁ ξ₂ δ lam β roots ↔
      ξ₂ + 2 * (n : ℝ) * lam = 0 ∧
        ξ₁ / S ^ 2 + 2 * lam * (∑ i : Fin n, roots i) +
          (n : ℝ) * ((n : ℝ) - 1) + 2 * (n : ℝ) * δ = 0 ∧
        ξ₀ / S ^ 2 + 2 * lam * (∑ i : Fin n, roots i ^ 2) +
          2 * (δ + (n : ℝ) - 1) * (∑ i : Fin n, roots i) - 2 * (n : ℝ) * β = 0 := Iff.rfl

/-- Bethe-ansatz root equations (Eq. 3.11). -/
def IsBetheRootSystem (δ lam γ β : ℝ) {n : ℕ} (roots : Fin n → ℝ) : Prop :=
  ∀ i : Fin n,
    (∑ j ∈ Finset.univ.erase i, 1 / (roots i - roots j)) +
      (lam * roots i ^ 3 + δ * roots i ^ 2 - β * roots i - 2 * γ) / roots i ^ 3 = 0

theorem isBetheRootSystem_def (δ lam γ β : ℝ) {n : ℕ} (roots : Fin n → ℝ) :
    IsBetheRootSystem δ lam γ β roots =
      (∀ i : Fin n,
        (∑ j ∈ Finset.univ.erase i, 1 / (roots i - roots j)) +
          (lam * roots i ^ 3 + δ * roots i ^ 2 - β * roots i - 2 * γ) / roots i ^ 3 = 0) := rfl

theorem isBetheRootSystem_iff {δ lam γ β : ℝ} {n : ℕ} {roots : Fin n → ℝ} :
    IsBetheRootSystem δ lam γ β roots ↔
      ∀ i : Fin n,
        (∑ j ∈ Finset.univ.erase i, 1 / (roots i - roots j)) +
          (lam * roots i ^ 3 + δ * roots i ^ 2 - β * roots i - 2 * γ) / roots i ^ 3 = 0 := Iff.rfl

private lemma bethePoly_props : ∀ (n : ℕ) (roots : Fin n → ℝ),
    let P := bethePoly roots
    let s₁ := ∑ i : Fin n, roots i
    let s₂ := ∑ i : Fin n, roots i ^ 2
    P.Monic ∧ P.natDegree = n ∧ P.coeff n = 1 ∧ (∀ k, n < k → P.coeff k = 0) ∧
      (1 ≤ n → P.coeff (n - 1) = -s₁) ∧
      (2 ≤ n → P.coeff (n - 2) = (s₁ ^ 2 - s₂) / 2) := by
  intro n
  induction n with
  | zero =>
    intro roots
    simp only [bethePoly_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    refine ⟨monic_one, natDegree_one, by simp, fun k hk ↦ coeff_one.trans (ite_eq_right_iff.mpr
      fun h ↦ absurd h hk.ne'), fun h ↦ by omega, fun h ↦ by omega⟩
  | succ n ih =>
    intro roots
    let r' : Fin n → ℝ := fun i ↦ roots i.succ
    let c : ℝ := roots 0
    let Q := bethePoly r'
    let P := bethePoly roots
    have hPQ : P = (X - C c) * Q := by
      dsimp only [P, Q, bethePoly, c, r']
      exact Fin.prod_univ_succ fun i ↦ X - C (roots i)
    rcases ih r' with ⟨hQ_monic, hQ_deg, hQ_top, hQ_gt, hQ_1, hQ_2⟩
    let s₁' := ∑ i : Fin n, r' i
    let s₂' := ∑ i : Fin n, r' i ^ 2
    have hs₁ : ∑ i : Fin (n + 1), roots i = c + s₁' := Fin.sum_univ_succ roots
    have hs₂ : ∑ i : Fin (n + 1), roots i ^ 2 = c ^ 2 + s₂' :=
      Fin.sum_univ_succ fun i ↦ roots i ^ 2
    have hP_monic : P.Monic := hPQ ▸ (monic_X_sub_C c).mul hQ_monic
    have hP_deg : P.natDegree = n + 1 := by
      rw [hPQ, (monic_X_sub_C c).natDegree_mul hQ_monic, natDegree_X_sub_C, hQ_deg, add_comm]
    have hP_top : P.coeff (n + 1) = 1 := by
      rw [hPQ, coeff_X_sub_C_mul, hQ_top, hQ_gt (n + 1) (Nat.lt_succ_self n), mul_zero, sub_zero]
    have hP_gt : ∀ k, n + 1 < k → P.coeff k = 0 := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hPQ, coeff_X_sub_C_mul, hQ_gt m (by omega), hQ_gt (m + 1) (by omega), mul_zero,
        sub_zero]
    have hP_1 : 1 ≤ n + 1 → P.coeff n = -(∑ i : Fin (n + 1), roots i) := by
      intro _
      rw [hs₁]
      cases n with
      | zero =>
        have hQ1 : Q = 1 := bethePoly_zero r'
        have hs1'0 : s₁' = 0 := by simp [s₁']
        rw [hPQ, hQ1, mul_one, hs1'0, add_zero]
        simp
      | succ m =>
        have h1' : Q.coeff m = -s₁' := by simpa using hQ_1 (by omega)
        rw [hPQ, coeff_X_sub_C_mul, h1', hQ_top]
        ring
    have hP_2 : 2 ≤ n + 1 →
        P.coeff (n - 1) =
          ((∑ i : Fin (n + 1), roots i) ^ 2 - ∑ i : Fin (n + 1), roots i ^ 2) / 2 := by
      intro h2
      rw [hs₁, hs₂]
      cases n with
      | zero => omega
      | succ m =>
        cases m with
        | zero =>
          have hQ0 : Q = X - C (r' 0) := by
            dsimp only [Q, bethePoly]
            simp
          have hs1'_val : s₁' = r' 0 := by simp [s₁']
          have hs2'_val : s₂' = r' 0 ^ 2 := by simp [s₂']
          rw [Nat.add_sub_cancel, hPQ, hQ0, hs1'_val, hs2'_val]
          simp only [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
          ring
        | succ k =>
          have hsub : k + 1 + 1 - 1 = k + 1 := rfl
          have h2' : Q.coeff k = (s₁' ^ 2 - s₂') / 2 := by simpa using hQ_2 (by omega)
          have h1' : Q.coeff (k + 1) = -s₁' := by simpa using hQ_1 (by omega)
          rw [hsub, hPQ, coeff_X_sub_C_mul, h2', h1']
          ring
    exact ⟨hP_monic, hP_deg, hP_top, hP_gt, hP_1, hP_2⟩

/-- Degree and monic properties of `bethePoly roots`. -/
theorem bethePoly_monic {n : ℕ} (roots : Fin n → ℝ) : (bethePoly roots).Monic :=
  (bethePoly_props n roots).1

/-- Degree of `bethePoly roots` equals `n`. -/
theorem bethePoly_natDegree {n : ℕ} (roots : Fin n → ℝ) : (bethePoly roots).natDegree = n :=
  (bethePoly_props n roots).2.1

private lemma zhangPolyOp_coeff_high (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ) {n : ℕ} (roots : Fin n → ℝ) :
    let P := bethePoly roots
    let Q := zhangPolyOp S ξ₀ ξ₁ ξ₂ δ lam γ β P
    let s₁ := ∑ i : Fin n, roots i
    let s₂ := ∑ i : Fin n, roots i ^ 2
    (∀ k, n + 2 < k → Q.coeff k = 0) ∧
      Q.coeff (n + 2) = ξ₂ + 2 * (n : ℝ) * lam ∧
      Q.coeff (n + 1) =
        ξ₁ / S ^ 2 + 2 * lam * s₁ + (n : ℝ) * ((n : ℝ) - 1) + 2 * (n : ℝ) * δ +
          (ξ₂ + 2 * (n : ℝ) * lam) * (-s₁) ∧
      Q.coeff n =
        ξ₀ / S ^ 2 + 2 * lam * s₂ + 2 * (δ + (n : ℝ) - 1) * s₁ - 2 * (n : ℝ) * β +
          (ξ₂ + 2 * (n : ℝ) * lam) * ((s₁ ^ 2 - s₂) / 2) +
          (ξ₁ / S ^ 2 + 2 * lam * s₁ + (n : ℝ) * ((n : ℝ) - 1) + 2 * (n : ℝ) * δ) * (-s₁) := by
  intro P Q s₁ s₂
  rcases bethePoly_props n roots with ⟨_, _, hP_n, hP_gt, hP_1, hP_2⟩
  have hP'_gt : ∀ k, n ≤ k → P.derivative.coeff k = 0 := by
    intro k hk
    rw [coeff_derivative, hP_gt (k + 1) (by omega), zero_mul]
  have hP''_gt : ∀ k, n - 1 ≤ k → n = 0 ∨ n ≤ k + 1 → P.derivative.derivative.coeff k = 0 := by
    intro k hk _
    rw [coeff_derivative, coeff_derivative, hP_gt (k + 2) (by omega), zero_mul, zero_mul]
  have hP'_top : 1 ≤ n → P.derivative.coeff (n - 1) = (n : ℝ) := by
    intro hn
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [coeff_derivative, hsub, hP_n, one_mul, Nat.cast_sub hn]
    norm_num
  have hP'_1 : 2 ≤ n → P.derivative.coeff (n - 2) = ((n : ℝ) - 1) * (-s₁) := by
    intro hn
    have hsub : n - 2 + 1 = n - 1 := by omega
    rw [coeff_derivative, hsub, hP_1 (by omega), Nat.cast_sub (by omega)]
    norm_num
    ring
  have hP'_2 : 3 ≤ n → P.derivative.coeff (n - 3) = ((n : ℝ) - 2) * ((s₁ ^ 2 - s₂) / 2) := by
    intro hn
    have hsub : n - 3 + 1 = n - 2 := by omega
    rw [coeff_derivative, hsub, hP_2 (by omega), Nat.cast_sub (by omega)]
    norm_num
    ring
  have hP''_top : 2 ≤ n → P.derivative.derivative.coeff (n - 2) = (n : ℝ) * ((n : ℝ) - 1) := by
    intro hn
    have hsub1 : n - 2 + 1 = n - 1 := by omega
    have hsub2 : n - 2 + 1 + 1 = n := by omega
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [coeff_derivative, coeff_derivative, hsub2, hP_n, one_mul, hsub1, hn1, hn2]
    ring
  have hP''_1 : 3 ≤ n →
      P.derivative.derivative.coeff (n - 3) = ((n : ℝ) - 1) * ((n : ℝ) - 2) * (-s₁) := by
    intro hn
    have hsub1 : n - 3 + 1 = n - 2 := by omega
    have hsub2 : n - 3 + 1 + 1 = n - 1 := by omega
    rw [coeff_derivative, coeff_derivative, hsub2, hP_1 (by omega), hsub1,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
    ring
  have hQ_expand : ∀ k : ℕ, Q.coeff k =
      (X ^ 3 * P.derivative.derivative).coeff k +
      2 * lam * (X ^ 3 * P.derivative).coeff k +
      2 * δ * (X ^ 2 * P.derivative).coeff k -
      2 * β * (X * P.derivative).coeff k -
      4 * γ * P.derivative.coeff k +
      ξ₂ * (X ^ 2 * P).coeff k +
      (ξ₁ / S ^ 2) * (X * P).coeff k +
      (ξ₀ / S ^ 2) * P.coeff k := by
    intro k
    dsimp only [Q, zhangPolyOp]
    simp only [coeff_add, coeff_sub, add_mul, sub_mul, mul_assoc, coeff_C_mul]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [hQ_expand]
    have h1 : (X ^ 3 * P.derivative.derivative).coeff k = 0 := by
      rw [coeff_X_pow_mul']
      split_ifs with h
      · exact hP''_gt (k - 3) (by omega) (Or.inr (by omega))
      · rfl
    have h2 : (X ^ 3 * P.derivative).coeff k = 0 := by
      rw [coeff_X_pow_mul']
      split_ifs with h
      · exact hP'_gt (k - 3) (by omega)
      · rfl
    have h3 : (X ^ 2 * P.derivative).coeff k = 0 := by
      rw [coeff_X_pow_mul']
      split_ifs with h
      · exact hP'_gt (k - 2) (by omega)
      · rfl
    have h4 : (X * P.derivative).coeff k = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [coeff_X_mul]
      exact hP'_gt m (by omega)
    have h5 : P.derivative.coeff k = 0 := hP'_gt k (by omega)
    have h6 : (X ^ 2 * P).coeff k = 0 := by
      rw [coeff_X_pow_mul']
      split_ifs with h
      · exact hP_gt (k - 2) (by omega)
      · rfl
    have h7 : (X * P).coeff k = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [coeff_X_mul]
      exact hP_gt m (by omega)
    have h8 : P.coeff k = 0 := hP_gt k (by omega)
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    ring
  · rw [hQ_expand]
    have h1 : (X ^ 3 * P.derivative.derivative).coeff (n + 2) = 0 := by
      rw [coeff_X_pow_mul']
      split_ifs with h
      · exact hP''_gt (n + 2 - 3) (by omega) (Or.inr (by omega))
      · rfl
    have h2 : (X ^ 3 * P.derivative).coeff (n + 2) = (n : ℝ) := by
      rw [coeff_X_pow_mul']
      split_ifs with h
      · rw [show n + 2 - 3 = n - 1 by omega]
        exact hP'_top (by omega)
      · have hn0 : n = 0 := by omega
        subst hn0
        simp
    have h3 : (X ^ 2 * P.derivative).coeff (n + 2) = 0 := by
      rw [coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 ≤ n + 2) h)]
      exact hP'_gt n (le_refl n)
    have h4 : (X * P.derivative).coeff (n + 2) = 0 := by
      rw [coeff_X_mul]
      exact hP'_gt (n + 1) (by omega)
    have h5 : P.derivative.coeff (n + 2) = 0 := hP'_gt (n + 2) (by omega)
    have h6 : (X ^ 2 * P).coeff (n + 2) = 1 := by
      rw [coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 ≤ n + 2) h)]
      simpa using hP_n
    have h7 : (X * P).coeff (n + 2) = 0 := by
      rw [coeff_X_mul]
      exact hP_gt (n + 1) (Nat.lt_succ_self n)
    have h8 : P.coeff (n + 2) = 0 := hP_gt (n + 2) (by omega)
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    ring
  · rw [hQ_expand]
    have h1 : (X ^ 3 * P.derivative.derivative).coeff (n + 1) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [coeff_X_pow_mul']
      split_ifs with h
      · rw [show n + 1 - 3 = n - 2 by omega]
        exact hP''_top (by omega)
      · rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simp
    have h2 : (X ^ 3 * P.derivative).coeff (n + 1) = ((n : ℝ) - 1) * (-s₁) := by
      rw [coeff_X_pow_mul']
      split_ifs with h
      · rw [show n + 1 - 3 = n - 2 by omega]
        exact hP'_1 (by omega)
      · rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
        · have hs : s₁ = 0 := by simp [s₁]
          rw [hs]; ring
        · ring
    have h3 : (X ^ 2 * P.derivative).coeff (n + 1) = (n : ℝ) := by
      rw [coeff_X_pow_mul']
      split_ifs with h
      · rw [show n + 1 - 2 = n - 1 by omega]
        exact hP'_top (by omega)
      · have hn0 : n = 0 := by omega
        subst hn0
        simp
    have h4 : (X * P.derivative).coeff (n + 1) = 0 := by
      rw [coeff_X_mul]
      exact hP'_gt n (le_refl n)
    have h5 : P.derivative.coeff (n + 1) = 0 := hP'_gt (n + 1) (by omega)
    have h6 : (X ^ 2 * P).coeff (n + 1) = -s₁ := by
      rw [coeff_X_pow_mul']
      split_ifs with h
      · rw [show n + 1 - 2 = n - 1 by omega]
        exact hP_1 (by omega)
      · have hn0 : n = 0 := by omega
        subst hn0
        simp [s₁]
    have h7 : (X * P).coeff (n + 1) = 1 := by
      rw [coeff_X_mul]
      exact hP_n
    have h8 : P.coeff (n + 1) = 0 := hP_gt (n + 1) (Nat.lt_succ_self n)
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    ring
  · rw [hQ_expand]
    have hs_n0 : n = 0 → s₁ = 0 ∧ s₂ = 0 := by
      rintro rfl
      simp [s₁, s₂]
    have hs_n1 : n = 1 → s₁ ^ 2 - s₂ = 0 := by
      rintro rfl
      simp [s₁, s₂]
    have h1 : (X ^ 3 * P.derivative.derivative).coeff n =
        ((n : ℝ) - 1) * ((n : ℝ) - 2) * (-s₁) := by
      rw [coeff_X_pow_mul']
      split_ifs with h
      · exact hP''_1 h
      · rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl | rfl | rfl
        · rw [(hs_n0 rfl).1]; ring
        · ring
        · ring
    have h2 : (X ^ 3 * P.derivative).coeff n = ((n : ℝ) - 2) * ((s₁ ^ 2 - s₂) / 2) := by
      rw [coeff_X_pow_mul']
      split_ifs with h
      · exact hP'_2 h
      · rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl | rfl | rfl
        · rcases hs_n0 rfl with ⟨h01, h02⟩; rw [h01, h02]; ring
        · rw [show (s₁ ^ 2 - s₂) / 2 = 0 by rw [hs_n1 rfl]; ring]; ring
        · ring
    have h3 : (X ^ 2 * P.derivative).coeff n = ((n : ℝ) - 1) * (-s₁) := by
      rw [coeff_X_pow_mul']
      split_ifs with h
      · exact hP'_1 h
      · rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
        · rw [(hs_n0 rfl).1]; ring
        · ring
    have h4 : (X * P.derivative).coeff n = (n : ℝ) := by
      cases n with
      | zero => simp
      | succ m =>
        rw [coeff_X_mul]
        simpa using hP'_top (Nat.succ_pos m)
    have h5 : P.derivative.coeff n = 0 := hP'_gt n (le_refl n)
    have h6 : (X ^ 2 * P).coeff n = (s₁ ^ 2 - s₂) / 2 := by
      rw [coeff_X_pow_mul']
      split_ifs with h
      · exact hP_2 h
      · rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
        · rcases hs_n0 rfl with ⟨h01, h02⟩; rw [h01, h02]; ring
        · rw [hs_n1 rfl]; ring
    have h7 : (X * P).coeff n = -s₁ := by
      cases n with
      | zero => simp [s₁]
      | succ m =>
        rw [coeff_X_mul]
        simpa using hP_1 (Nat.succ_pos m)
    have h8 : P.coeff n = 1 := hP_n
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    ring

private lemma zhangPolyOp_bethePoly_eval_root (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ) {n : ℕ}
    (roots : Fin n → ℝ) (h_inj : Function.Injective roots)
    (h_nz : ∀ i : Fin n, roots i ≠ 0) (i : Fin n) :
    let P := bethePoly roots
    let r := roots i
    P.derivative.eval r ≠ 0 ∧
      (zhangPolyOp S ξ₀ ξ₁ ξ₂ δ lam γ β P).eval r =
        2 * r ^ 3 * P.derivative.eval r *
          ((∑ j ∈ Finset.univ.erase i, 1 / (r - roots j)) +
            (lam * r ^ 3 + δ * r ^ 2 - β * r - 2 * γ) / r ^ 3) := by
  intro P r
  let s : Finset (Fin n) := Finset.univ.erase i
  let Q : ℝ[X] := ∏ j ∈ s, (X - C (roots j))
  have hP_fac : P = (X - C r) * Q := by
    dsimp only [P, Q, bethePoly, r, s]
    exact (Finset.mul_prod_erase Finset.univ (fun j ↦ X - C (roots j)) (Finset.mem_univ i)).symm
  have hd1 : P.derivative = Q + (X - C r) * Q.derivative := by
    rw [hP_fac, derivative_mul, derivative_X_sub_C, one_mul, add_comm]
  have hd2 : P.derivative.derivative = 2 * Q.derivative + (X - C r) * Q.derivative.derivative := by
    rw [hd1, derivative_add, derivative_mul, derivative_X_sub_C, one_mul]
    ring
  have hP'_eval : P.derivative.eval r = ∏ j ∈ s, (r - roots j) := by
    rw [hd1, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
    dsimp only [Q]
    rw [eval_prod]
    simp
  have hP'_ne : P.derivative.eval r ≠ 0 := by
    rw [hP'_eval, Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (fun heq ↦ (Finset.mem_erase.mp hj).1 (h_inj heq.symm))
  have hQ'_eval : Q.derivative.eval r = P.derivative.eval r * ∑ j ∈ s, 1 / (r - roots j) := by
    have hprod_deriv : Q.derivative = ∑ j ∈ s, ∏ k ∈ s.erase j, (X - C (roots k)) := by
      dsimp only [Q]
      rw [derivative_prod_finset]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [derivative_X_sub_C, mul_one]
    have heval_sum : ∀ f : Fin n → ℝ[X],
        eval r (∑ j ∈ s, f j) = ∑ j ∈ s, eval r (f j) := fun f ↦
      map_sum (evalRingHom r) f s
    rw [hprod_deriv, heval_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hfac : (r - roots j) * ∏ k ∈ s.erase j, (r - roots k) = P.derivative.eval r := by
      rw [hP'_eval]
      exact Finset.mul_prod_erase s (fun k ↦ r - roots k) hj
    have hsub_ne : r - roots j ≠ 0 :=
      sub_ne_zero.mpr (fun heq ↦ (Finset.mem_erase.mp hj).1 (h_inj heq.symm))
    rw [eval_prod]
    have hprod_eq : (∏ k ∈ s.erase j, eval r (X - C (roots k))) =
        ∏ k ∈ s.erase j, (r - roots k) := by
      refine Finset.prod_congr rfl fun k _ ↦ by simp
    rw [hprod_eq, ← hfac]
    field_simp [hsub_ne]
  have hP''_eval : P.derivative.derivative.eval r =
      2 * P.derivative.eval r * ∑ j ∈ s, 1 / (r - roots j) := by
    rw [hd2]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_ofNat, sub_self, zero_mul,
      add_zero, hQ'_eval]
    ring
  refine ⟨hP'_ne, ?_⟩
  have hP_eval : P.eval r = 0 := bethePoly_eval_root roots i
  have hr0 : r ≠ 0 := h_nz i
  rw [zhangPolyOp_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, hP_eval, mul_zero,
    add_zero]
  rw [hP''_eval]
  field_simp [hr0]
  ring

/-- Complete polynomial equivalence for the Bethe-ansatz reduction in $\mathbb{R}[X]$: for
distinct nonzero roots `roots : Fin n → ℝ`, $\mathcal{R}_{1,n}(X) = \prod_{i=1}^n (X - r_i)$
annihilates Zhang's differential operator (Eq. 3.7) if and only if Eqs. (3.10a), corrected
(3.10b)–(3.10c), and (3.11) hold. -/
theorem zhangPolyOp_bethePoly_eq_zero_iff (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ) {n : ℕ}
    (roots : Fin n → ℝ) (h_inj : Function.Injective roots)
    (h_nz : ∀ i : Fin n, roots i ≠ 0) :
    zhangPolyOp S ξ₀ ξ₁ ξ₂ δ lam γ β (bethePoly roots) = 0 ↔
      IsCorrectedBetheEquations S ξ₀ ξ₁ ξ₂ δ lam β roots ∧
        IsBetheRootSystem δ lam γ β roots := by
  set Q := zhangPolyOp S ξ₀ ξ₁ ξ₂ δ lam γ β (bethePoly roots)
  rcases zhangPolyOp_coeff_high S ξ₀ ξ₁ ξ₂ δ lam γ β roots with ⟨hQ_gt, hQ_2, hQ_1, hQ_0⟩
  constructor
  · intro hQ
    have hc2 : Q.coeff (n + 2) = 0 := by rw [hQ, coeff_zero]
    have hc1 : Q.coeff (n + 1) = 0 := by rw [hQ, coeff_zero]
    have hc0 : Q.coeff n = 0 := by rw [hQ, coeff_zero]
    rw [hQ_2] at hc2
    rw [hQ_1, hc2, zero_mul, add_zero] at hc1
    rw [hQ_0, hc2, hc1, zero_mul, zero_mul, add_zero, add_zero] at hc0
    refine ⟨⟨hc2, hc1, hc0⟩, fun i ↦ ?_⟩
    rcases zhangPolyOp_bethePoly_eval_root S ξ₀ ξ₁ ξ₂ δ lam γ β roots h_inj h_nz i with
      ⟨hP'_ne, heval⟩
    have hq0 : Q.eval (roots i) = 0 := by rw [hQ, eval_zero]
    rw [heval] at hq0
    have hpre_ne : 2 * roots i ^ 3 * (bethePoly roots).derivative.eval (roots i) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 (h_nz i))) hP'_ne
    exact (mul_eq_zero.mp hq0).resolve_left hpre_ne
  · rintro ⟨⟨hc2, hc1, hc0⟩, hroots⟩
    have hcoeff_ge : ∀ k, n ≤ k → Q.coeff k = 0 := by
      intro k hk
      by_cases hgt : n + 2 < k
      · exact hQ_gt k hgt
      · have hle : k ≤ n + 2 := not_lt.mp hgt
        rcases show k = n ∨ k = n + 1 ∨ k = n + 2 by omega with rfl | rfl | rfl
        · rw [hQ_0, hc2, hc1, hc0]; ring
        · rw [hQ_1, hc2, hc1]; ring
        · rw [hQ_2, hc2]
    by_contra hQne
    have hdeg_lt : Q.natDegree < n := by
      by_contra hge
      have hlead : Q.coeff Q.natDegree = 0 := hcoeff_ge Q.natDegree (not_lt.mp hge)
      exact (leadingCoeff_ne_zero.mpr hQne) hlead
    let Z : Finset ℝ := Finset.univ.image roots
    have hZ_sub : Z.val ⊆ Q.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      rw [mem_roots hQne, IsRoot]
      have hev := (zhangPolyOp_bethePoly_eval_root S ξ₀ ξ₁ ξ₂ δ lam γ β roots h_inj h_nz i).2
      rw [hev, hroots i, mul_zero]
    have hcard : Z.card ≤ Q.natDegree := card_le_degree_of_subset_roots hZ_sub
    have hZcard : Z.card = n := by
      rw [Finset.card_image_of_injective _ h_inj, Finset.card_univ, Fintype.card_fin]
    omega

/-- Any polynomial solution of `zhangPolyOp ... P = 0` gives an analytic solution `fun r ↦ P.eval r`
of Eq. (3.7) (`IsZhangPolynomialEq`) on any set `I : Set ℝ`. -/
theorem isZhangPolynomialEq_of_zhangPolyOp_eq_zero (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ) (P : ℝ[X])
    (hP : zhangPolyOp S ξ₀ ξ₁ ξ₂ δ lam γ β P = 0) (I : Set ℝ) :
    IsZhangPolynomialEq S ξ₀ ξ₁ ξ₂ δ lam γ β (fun r ↦ P.eval r) I := by
  intro r _
  refine ⟨P.differentiableAt, ?_, ?_⟩
  · have hd : (deriv fun x : ℝ ↦ P.eval x) = fun x : ℝ ↦ P.derivative.eval x := by
      funext x
      exact Polynomial.deriv P
    rw [hd]
    exact P.derivative.differentiableAt
  · have hev : (zhangPolyOp S ξ₀ ξ₁ ξ₂ δ lam γ β P).eval r = 0 := by rw [hP, eval_zero]
    have h1 : deriv (fun x : ℝ ↦ P.eval x) r = P.derivative.eval r := Polynomial.deriv P
    have h2 : deriv (deriv fun x : ℝ ↦ P.eval x) r = P.derivative.derivative.eval r := by
      have hd : (deriv fun x : ℝ ↦ P.eval x) = fun x : ℝ ↦ P.derivative.eval x := by
        funext x; exact Polynomial.deriv P
      rw [hd]
      exact Polynomial.deriv P.derivative
    rw [h1, h2]
    rw [zhangPolyOp_def] at hev
    simpa [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] using hev

/-- Analytic Bethe-ansatz theorem: if distinct nonzero roots `roots : Fin n → ℝ` satisfy
Eqs. (3.10a), corrected (3.10b)–(3.10c), and Eq. (3.11), then $\prod_{i=1}^n (r - r_i)$ solves
Zhang's polynomial differential equation (Eq. 3.7) on any domain $I \subseteq \mathbb{R}$. -/
theorem isZhangPolynomialEq_bethePoly_of_bethe (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ) {n : ℕ}
    (roots : Fin n → ℝ) (h_inj : Function.Injective roots)
    (h_nz : ∀ i : Fin n, roots i ≠ 0)
    (hcbe : IsCorrectedBetheEquations S ξ₀ ξ₁ ξ₂ δ lam β roots)
    (hroots : IsBetheRootSystem δ lam γ β roots) (I : Set ℝ) :
    IsZhangPolynomialEq S ξ₀ ξ₁ ξ₂ δ lam γ β (fun r ↦ (bethePoly roots).eval r) I :=
  isZhangPolynomialEq_of_zhangPolyOp_eq_zero S ξ₀ ξ₁ ξ₂ δ lam γ β (bethePoly roots)
    ((zhangPolyOp_bethePoly_eq_zero_iff S ξ₀ ξ₁ ξ₂ δ lam γ β roots h_inj h_nz).mpr
      ⟨hcbe, hroots⟩)
    I

/-- Ground-state ($n = 0$) specialization of `isZhangPolynomialEq_bethePoly_of_bethe`: the constant
polynomial $R(r) = 1$ solves Eq. (3.7) whenever $\xi_2 = 0$, $\xi_1 / S^2 = 0$, and
$\xi_0 / S^2 = 0$. -/
theorem isZhangPolynomialEq_one_of_bethe_zero (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ)
    (h2 : ξ₂ = 0) (h1 : ξ₁ / S ^ 2 = 0) (h0 : ξ₀ / S ^ 2 = 0) (I : Set ℝ) :
    IsZhangPolynomialEq S ξ₀ ξ₁ ξ₂ δ lam γ β (fun _ ↦ 1) I := by
  have hcbe : IsCorrectedBetheEquations S ξ₀ ξ₁ ξ₂ δ lam β (Fin.elim0 : Fin 0 → ℝ) := by
    simp [IsCorrectedBetheEquations, h2, h1, h0]
  have hroots : IsBetheRootSystem δ lam γ β (Fin.elim0 : Fin 0 → ℝ) := fun i ↦ Fin.elim0 i
  have h := isZhangPolynomialEq_bethePoly_of_bethe S ξ₀ ξ₁ ξ₂ δ lam γ β Fin.elim0
    (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) hcbe hroots I
  simpa [bethePoly_zero] using h

end Papers.arxiv_2408_10598
