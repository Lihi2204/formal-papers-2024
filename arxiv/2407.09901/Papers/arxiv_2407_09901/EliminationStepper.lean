module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoquan Zhou, Hao Wang, Tianxu Wang, Daqing
   Jiang, "Stochastic generalized Kolmogorov systems with small diffusion: II. Explicit
   approximations for periodic solutions in distribution", arXiv:2407.09901,
   https://arxiv.org/abs/2407.09901. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2407_09901.EliminationMatrices

import Mathlib.Basic.Real.Basic

/-!
# Iterative Gaussian-Like Elimination Stepper and Admissible Pivot Chains

This module formalizes the iterative Gaussian-like elimination procedure of Algorithms 1--4 and
Section 3.1 of `arXiv:2407.09901`:

- Column-elimination multiplier vector `elimMultiplier`, single-step factors `elimStepP` and
  `elimStepQ`, single similarity step `elimStep`, and iterated sequence `elimIter`.
- Pivot entries `elimPivot`, left-accumulated transformation product `elimPrefixProd`, and
  history-vector inverse-transpose product `elimInvTransProd`.
- Admissible pivot-chain predicate `IsElimPivotChain` together with deterministic canonical
  pivot/rank selectors `canonicalElimNext`, `canonicalElimNu`, `canonicalElimEta`, and
  `canonicalElim_isElimPivotChain`.
- Prefix upper-Hessenberg invariants `elimIter_prefix_invariants`, block-splitting equivalence
  `finSplitEquiv`, block-upper-triangular stopping structure `elimIter_lowerLeft_eq_zero`, and
  descent to `IsUpperCMHessenberg` on the principal block
  (`isUpperCMHessenberg_upperLeftBlock_elimIter`).

## Source correspondence

- `SPSD_approximation_II.tex`:
  - Algorithm 1, Algorithm 2, Algorithm 3, Algorithm 4.
  - Section 3.1, Eqs. `(3.5)` and `(3.13)`--`(3.23)`: `elimStep`, `elimIter`, `elimPrefixProd`,
    `elimInvTransProd`, `IsElimPivotChain`, `elimIter_prefix_invariants`,
    `elimIter_lowerLeft_eq_zero`, `isUpperCMHessenberg_upperLeftBlock_elimIter`.

## Formalization Notes

- Eqs. `(3.14)` `(i-2)`, `(2-ii)`, and `(4-ii)` write `\mathbb{S}_n^{\eta_k + 1}` instead of
  `\mathbb{S}_n^{\eta_k}`: the stopping condition of Algorithm 1 requires column `\eta_k` (`0`-based
  column `η - 1`) to vanish in rows `\eta_k + 1 .. n` (`0`-based rows `r ≥ η`) so that the
  block-upper-triangular decomposition `(3.23)` holds (`IsElimPivotChain.stop_col`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2407_09901

/-! ### 1. Single-Step and Iterated Elimination Operators (`(3.5)`, `(3.15)`) -/

section EliminationStepper

/-- Column-elimination multiplier vector `\boldsymbol{\ell}` for `0`-based column `k - 1`
(`1 ≤ k < n`), zeroing entries in rows `r > k` via pivot `(k, k - 1)`. -/
noncomputable def elimMultiplier (n k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  fun r ↦
    if hk : 1 ≤ k ∧ k < n then
      if k < r.val then -(B r ⟨k - 1, by omega⟩ / B ⟨k, hk.2⟩ ⟨k - 1, by omega⟩) else 0
    else 0

theorem elimMultiplier_def (n k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    elimMultiplier n k B = fun r : Fin n ↦
      if hk : 1 ≤ k ∧ k < n then
        if k < r.val then -(B r ⟨k - 1, by omega⟩ / B ⟨k, hk.2⟩ ⟨k - 1, by omega⟩) else 0
      else 0 := by rfl

@[simp, grind =]
theorem elimMultiplier_apply (n k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (r : Fin n) :
    elimMultiplier n k B r =
      if hk : 1 ≤ k ∧ k < n then
        if k < r.val then -(B r ⟨k - 1, by omega⟩ / B ⟨k, hk.2⟩ ⟨k - 1, by omega⟩) else 0
      else 0 := by rfl

/-- Rotation matrix `P_{[1], k}` at elimination step `k`, equal to `1` at `k = 0` and
`pivotShiftPerm n k ν` for `1 ≤ k`. -/
noncomputable def elimStepP (n k : ℕ) (ν : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  if k = 0 then 1 else pivotShiftPerm n k ν

theorem elimStepP_def (n k : ℕ) (ν : Fin n) :
    elimStepP n k ν = if k = 0 then 1 else pivotShiftPerm n k ν := by rfl

@[simp, grind =]
theorem elimStepP_zero (n : ℕ) (ν : Fin n) : elimStepP n 0 ν = 1 := by simp [elimStepP]

/-- For `k ≠ 0`, `elimStepP n k ν` coincides with `pivotShiftPerm n k ν`. -/
theorem elimStepP_of_ne_zero {n k : ℕ} (hk : k ≠ 0) (ν : Fin n) :
    elimStepP n k ν = pivotShiftPerm n k ν := by simp [elimStepP, hk]

@[simp, grind =]
theorem elimStepP_succ (n k : ℕ) (ν : Fin n) :
    elimStepP n (k + 1) ν = pivotShiftPerm n (k + 1) ν := by simp [elimStepP]

/-- Elimination matrix `Q_{[1], k}` at step `k`, equal to `1` at `k = 0` and
`gaussElimMatrix n k (elimMultiplier n k B)` for `1 ≤ k`. -/
noncomputable def elimStepQ (n k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if k = 0 then 1 else gaussElimMatrix n k (elimMultiplier n k B)

theorem elimStepQ_def (n k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    elimStepQ n k B = if k = 0 then 1 else gaussElimMatrix n k (elimMultiplier n k B) := by rfl

@[simp, grind =]
theorem elimStepQ_zero (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) : elimStepQ n 0 B = 1 := by
  simp [elimStepQ]

/-- For `k ≠ 0`, `elimStepQ n k B` coincides with `gaussElimMatrix n k (elimMultiplier n k B)`. -/
theorem elimStepQ_of_ne_zero {n k : ℕ} (hk : k ≠ 0) (B : Matrix (Fin n) (Fin n) ℝ) :
    elimStepQ n k B = gaussElimMatrix n k (elimMultiplier n k B) := by simp [elimStepQ, hk]

@[simp, grind =]
theorem elimStepQ_succ (n k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    elimStepQ n (k + 1) B = gaussElimMatrix n (k + 1) (elimMultiplier n (k + 1) B) := by
  simp [elimStepQ]

/-- Single rotation-and-elimination similarity step `(Q_k P_k) A (Q_k P_k)⁻¹`, reducing to the
identity map on `A` at `k = 0`. -/
noncomputable def elimStep (n k : ℕ) (ν : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if k = 0 then A
  else
    let B := pivotShiftPerm n k ν * A * (pivotShiftPerm n k ν)⁻¹
    let Q := gaussElimMatrix n k (elimMultiplier n k B)
    Q * B * Q⁻¹

theorem elimStep_def (n k : ℕ) (ν : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) :
    elimStep n k ν A =
      if k = 0 then A
      else
        let B := pivotShiftPerm n k ν * A * (pivotShiftPerm n k ν)⁻¹
        let Q := gaussElimMatrix n k (elimMultiplier n k B)
        Q * B * Q⁻¹ := by rfl

@[simp, grind =]
theorem elimStep_zero (n : ℕ) (ν : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) :
    elimStep n 0 ν A = A := by simp [elimStep]

/-- Invertibility of `elimStepP n k ν`. -/
theorem isUnit_elimStepP (n k : ℕ) (ν : Fin n) : IsUnit (elimStepP n k ν) := by
  unfold elimStepP
  split_ifs
  · exact isUnit_one
  · exact isUnit_pivotShiftPerm n k ν

/-- Orthogonality `elimStepP n k ν * (elimStepP n k ν)ᵀ = 1`. -/
theorem elimStepP_mul_transpose (n k : ℕ) (ν : Fin n) :
    elimStepP n k ν * (elimStepP n k ν)ᵀ = 1 := by
  unfold elimStepP
  split_ifs
  · simp
  · exact pivotShiftPerm_mul_transpose n k ν

/-- The inverse of `elimStepP n k ν` equals its transpose. -/
theorem elimStepP_inv (n k : ℕ) (ν : Fin n) : (elimStepP n k ν)⁻¹ = (elimStepP n k ν)ᵀ :=
  Matrix.inv_eq_right_inv (elimStepP_mul_transpose n k ν)

/-- Invertibility of `elimStepQ n k B`. -/
theorem isUnit_elimStepQ (n k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (elimStepQ n k B) := by
  unfold elimStepQ
  split_ifs
  · exact isUnit_one
  · exact isUnit_gaussElimMatrix n k _

/-- Congruence by `elimStepP n k ν` fixes `diagUnit n 0`. -/
theorem elimStepP_conj_diagUnit {n k : ℕ} (ν : Fin n) (h : 0 < n := Nat.zero_lt_of_lt ν.isLt) :
    elimStepP n k ν * diagUnit n ⟨0, h⟩ * (elimStepP n k ν)ᵀ = diagUnit n ⟨0, h⟩ := by
  unfold elimStepP
  split_ifs with hk0
  · simp
  · exact pivotShiftPerm_conj_diagUnit ν (Nat.pos_of_ne_zero hk0) h

/-- Congruence by `elimStepQ n k B` fixes `diagUnit n 0`. -/
theorem elimStepQ_conj_diagUnit {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (h : 0 < n) :
    elimStepQ n k B * diagUnit n ⟨0, h⟩ * (elimStepQ n k B)ᵀ = diagUnit n ⟨0, h⟩ := by
  unfold elimStepQ
  split_ifs with hk0
  · simp
  · exact gaussElimMatrix_conj_diagUnit _ (Nat.pos_of_ne_zero hk0) h

/-- Iterated elimination matrix sequence starting from `J_{[1], φ} A J_{[1], φ}⁻¹` at `k = 0` and
applying `elimStep n k (ν k)` at step `k + 1`. -/
noncomputable def elimIter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n) (ν : ℕ → Fin n) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => coordToFirstPerm n φ * A * (coordToFirstPerm n φ)⁻¹
  | k + 1 => elimStep n k (ν k) (elimIter A φ ν k)

@[simp, grind =]
theorem elimIter_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n) (ν : ℕ → Fin n) :
    elimIter A φ ν 0 = coordToFirstPerm n φ * A * (coordToFirstPerm n φ)⁻¹ := by rfl

@[simp, grind =]
theorem elimIter_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n) (ν : ℕ → Fin n)
    (k : ℕ) :
    elimIter A φ ν (k + 1) = elimStep n k (ν k) (elimIter A φ ν k) := by rfl

/-- Pivot entry `(ν k, k - 1)` of `elimIter A φ ν k` for `1 ≤ k < n`, normalized to `1` outside
that range (including `k = 0`). -/
noncomputable def elimPivot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n) (ν : ℕ → Fin n)
    (k : ℕ) : ℝ :=
  if hk : 1 ≤ k ∧ k < n then elimIter A φ ν k (ν k) ⟨k - 1, by omega⟩ else 1

theorem elimPivot_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n) (ν : ℕ → Fin n)
    (k : ℕ) :
    elimPivot A φ ν k =
      if hk : 1 ≤ k ∧ k < n then elimIter A φ ν k (ν k) ⟨k - 1, by omega⟩ else 1 := by rfl

@[simp, grind =]
theorem elimPivot_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n) (ν : ℕ → Fin n) :
    elimPivot A φ ν 0 = 1 := by simp [elimPivot]

/-- For `1 ≤ k < n`, `elimPivot A φ ν k` evaluates entry `(ν k, k - 1)` of `elimIter A φ ν k`. -/
theorem elimPivot_of_pos_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n) (ν : ℕ → Fin n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    elimPivot A φ ν k = elimIter A φ ν k (ν k) ⟨k - 1, by omega⟩ := by
  simp [elimPivot, hk1, hkn]

/-- Left-accumulated product `\prod_{i=0}^{k-1} Q_i P_i` of single-step elimination factors. -/
noncomputable def elimPrefixProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (ν : ℕ → Fin n) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 =>
    let Ak := elimIter A φ ν k
    let Pk := elimStepP n k (ν k)
    let Qk := elimStepQ n k (Pk * Ak * Pk⁻¹)
    (Qk * Pk) * elimPrefixProd A φ ν k

@[simp, grind =]
theorem elimPrefixProd_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n) (ν : ℕ → Fin n) :
    elimPrefixProd A φ ν 0 = 1 := by rfl

@[simp, grind =]
theorem elimPrefixProd_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n) (ν : ℕ → Fin n)
    (k : ℕ) :
    elimPrefixProd A φ ν (k + 1) =
      (elimStepQ n k (elimStepP n k (ν k) * elimIter A φ ν k * (elimStepP n k (ν k))⁻¹) *
        elimStepP n k (ν k)) * elimPrefixProd A φ ν k := by rfl

/-- Left-accumulated inverse-transpose product `\prod_{i=0}^{k-1} (Q_i⁻¹)ᵀ P_i` governing history
vectors. -/
noncomputable def elimInvTransProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (ν : ℕ → Fin n) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 =>
    let Ak := elimIter A φ ν k
    let Pk := elimStepP n k (ν k)
    let Qk := elimStepQ n k (Pk * Ak * Pk⁻¹)
    ((Qk⁻¹)ᵀ * Pk) * elimInvTransProd A φ ν k

@[simp, grind =]
theorem elimInvTransProd_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (ν : ℕ → Fin n) :
    elimInvTransProd A φ ν 0 = 1 := by rfl

@[simp, grind =]
theorem elimInvTransProd_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (ν : ℕ → Fin n) (k : ℕ) :
    elimInvTransProd A φ ν (k + 1) =
      (((elimStepQ n k (elimStepP n k (ν k) * elimIter A φ ν k * (elimStepP n k (ν k))⁻¹))⁻¹)ᵀ *
        elimStepP n k (ν k)) * elimInvTransProd A φ ν k := by rfl

/-- `elimStep n k ν A` equals conjugation of `A` by `elimStepQ * elimStepP`. -/
theorem elimStep_eq_conj (n k : ℕ) (ν : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) :
    let P := elimStepP n k ν
    let Q := elimStepQ n k (P * A * P⁻¹)
    elimStep n k ν A = (Q * P) * A * (Q * P)⁻¹ := by
  dsimp only [elimStep, elimStepP, elimStepQ]
  split_ifs with hk0
  · simp
  · set P := pivotShiftPerm n k ν
    set B := P * A * P⁻¹
    set Q := gaussElimMatrix n k (elimMultiplier n k B)
    rw [Matrix.mul_inv_rev]
    dsimp only [B]
    simp only [Matrix.mul_assoc]

/-- At every step `k`, `elimIter A φ ν k` is conjugate to `A` via
`elimPrefixProd A φ ν k * coordToFirstPerm n φ`. -/
theorem elimIter_eq_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n) (ν : ℕ → Fin n)
    (k : ℕ) :
    let U := elimPrefixProd A φ ν k * coordToFirstPerm n φ
    elimIter A φ ν k = U * A * U⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    dsimp only at ih ⊢
    rw [elimIter_succ, elimStep_eq_conj, ih]
    set U := elimPrefixProd A φ ν k * coordToFirstPerm n φ
    set Pk := elimStepP n k (ν k)
    set Qk := elimStepQ n k (Pk * (U * A * U⁻¹) * Pk⁻¹)
    have hstep : elimPrefixProd A φ ν (k + 1) = (Qk * Pk) * elimPrefixProd A φ ν k := by
      rw [elimPrefixProd_succ, ih]
    rw [hstep, Matrix.mul_assoc (Qk * Pk) (elimPrefixProd A φ ν k) (coordToFirstPerm n φ)]
    change (Qk * Pk) * (U * A * U⁻¹) * (Qk * Pk)⁻¹ =
      ((Qk * Pk) * U) * A * ((Qk * Pk) * U)⁻¹
    dsimp only [U]
    simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
where
  isUnit_elimPrefixProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n) (ν : ℕ → Fin n) :
      ∀ k : ℕ, IsUnit (elimPrefixProd A φ ν k)
    | 0 => isUnit_one
    | k + 1 =>
      ((isUnit_elimStepQ n k _).mul (isUnit_elimStepP n k (ν k))).mul
        (isUnit_elimPrefixProd A φ ν k)

/-- Invertibility of `elimPrefixProd A φ ν k` for every step `k`. -/
theorem isUnit_elimPrefixProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n) (ν : ℕ → Fin n)
    (k : ℕ) : IsUnit (elimPrefixProd A φ ν k) :=
  elimIter_eq_conj.isUnit_elimPrefixProd A φ ν k

/-- Congruence by `elimPrefixProd A φ ν k` fixes `diagUnit n 0` for every `k`. -/
theorem elimPrefixProd_conj_diagUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (ν : ℕ → Fin n) (h : 0 < n := Nat.zero_lt_of_lt φ.isLt) :
    ∀ k : ℕ, elimPrefixProd A φ ν k * diagUnit n ⟨0, h⟩ * (elimPrefixProd A φ ν k)ᵀ =
      diagUnit n ⟨0, h⟩
  | 0 => by simp
  | k + 1 => by
    rw [elimPrefixProd_succ]
    set Ak := elimIter A φ ν k
    set Pk := elimStepP n k (ν k)
    set Qk := elimStepQ n k (Pk * Ak * Pk⁻¹)
    have hstep : Qk * Pk * diagUnit n ⟨0, h⟩ * (Qk * Pk)ᵀ = diagUnit n ⟨0, h⟩ := by
      rw [Matrix.transpose_mul]
      calc
        Qk * Pk * diagUnit n ⟨0, h⟩ * (Pkᵀ * Qkᵀ)
          = Qk * (Pk * diagUnit n ⟨0, h⟩ * Pkᵀ) * Qkᵀ := by simp only [Matrix.mul_assoc]
        _ = Qk * diagUnit n ⟨0, h⟩ * Qkᵀ := by rw [elimStepP_conj_diagUnit (ν k) h]
        _ = diagUnit n ⟨0, h⟩ := elimStepQ_conj_diagUnit _ h
    calc
      (Qk * Pk) * elimPrefixProd A φ ν k * diagUnit n ⟨0, h⟩ *
          ((Qk * Pk) * elimPrefixProd A φ ν k)ᵀ
        = (Qk * Pk) * (elimPrefixProd A φ ν k * diagUnit n ⟨0, h⟩ *
            (elimPrefixProd A φ ν k)ᵀ) * (Qk * Pk)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (Qk * Pk) * diagUnit n ⟨0, h⟩ * (Qk * Pk)ᵀ := by
          rw [elimPrefixProd_conj_diagUnit A φ ν h k]
      _ = diagUnit n ⟨0, h⟩ := hstep

/-! ### 2. Admissible Pivot Chains and Canonical Deterministic Construction (Algorithms 1--4) -/

/-- Admissible Gaussian-like elimination pivot chain `(η, ν)` of stopping rank `η` from starting
coordinate `φ` on matrix `A`: steps `1 .. η - 1` choose suffix pivots `ν i ≥ i` with non-zero pivot
entries, and at step `η` all entries below the principal `η × η` block in column `η - 1` vanish. -/
structure IsElimPivotChain {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (η : ℕ) (ν : ℕ → Fin n) : Prop where
  /-- Stopping rank `η` is at least `1`. -/
  one_le : 1 ≤ η
  /-- Stopping rank `η` does not exceed the ambient dimension `n`. -/
  le_n : η ≤ n
  /-- Every intermediate step `1 ≤ i < η` selects a suffix row `ν i ≥ i` with non-zero pivot. -/
  pivot_ok : ∀ i : ℕ, 1 ≤ i → i < η → i ≤ (ν i).val ∧ elimPivot A φ ν i ≠ 0
  /-- At stopping step `η`, column `η - 1` vanishes in all rows `j ≥ η`. -/
  stop_col : ∀ (j : Fin n) (hj : η ≤ j.val),
    elimIter A φ ν η j
      ⟨η - 1, Nat.lt_of_le_of_lt (Nat.sub_le η 1) (Nat.lt_of_le_of_lt hj j.isLt)⟩ = 0

/-- Characterization of `IsElimPivotChain` as a conjunction of its four conditions. -/
theorem isElimPivotChain_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (η : ℕ) (ν : ℕ → Fin n) :
    IsElimPivotChain A φ η ν ↔
      1 ≤ η ∧ η ≤ n ∧
        (∀ i : ℕ, 1 ≤ i → i < η → i ≤ (ν i).val ∧ elimPivot A φ ν i ≠ 0) ∧
        (∀ (j : Fin n) (hj : η ≤ j.val),
          elimIter A φ ν η j
            ⟨η - 1, Nat.lt_of_le_of_lt (Nat.sub_le η 1) (Nat.lt_of_le_of_lt hj j.isLt)⟩ = 0) :=
  ⟨fun h ↦ ⟨h.one_le, h.le_n, h.pivot_ok, h.stop_col⟩,
   fun ⟨h1, hn, hp, hs⟩ ↦ ⟨h1, hn, hp, hs⟩⟩

@[grind =]
theorem isElimPivotChain_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {φ : Fin n}
    {η : ℕ} {ν : ℕ → Fin n} :
    IsElimPivotChain A φ η ν ↔
      1 ≤ η ∧ η ≤ n ∧
        (∀ i : ℕ, 1 ≤ i → i < η → i ≤ (ν i).val ∧ elimPivot A φ ν i ≠ 0) ∧
        (∀ (j : Fin n) (hj : η ≤ j.val),
          elimIter A φ ν η j
            ⟨η - 1, Nat.lt_of_le_of_lt (Nat.sub_le η 1) (Nat.lt_of_le_of_lt hj j.isLt)⟩ = 0) :=
  isElimPivotChain_def A φ η ν

/-- Canonical next-pivot selector at step `k`: picks the first index `r ≥ k` with non-zero entry
in column `k - 1` of `elimIter A φ ν_prev k`, defaulting to `⟨k, hk.2⟩` if none exists. -/
noncomputable def canonicalElimNext {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (ν_prev : ℕ → Fin n) (k : ℕ) : Fin n := by
  classical
  exact if hk : 1 ≤ k ∧ k < n then
    if hex : ∃ r : Fin n, k ≤ r.val ∧ elimIter A φ ν_prev k r ⟨k - 1, by omega⟩ ≠ 0 then
      Fin.find (fun r : Fin n ↦ k ≤ r.val ∧ elimIter A φ ν_prev k r ⟨k - 1, by omega⟩ ≠ 0) hex
    else ⟨k, hk.2⟩
  else φ

private noncomputable def canonicalElimNuPrefix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n) :
    ℕ → (ℕ → Fin n)
  | 0 => fun _ ↦ φ
  | k + 1 =>
    let f := canonicalElimNuPrefix A φ k
    Function.update f (k + 1) (canonicalElimNext A φ f (k + 1))

/-- Canonical deterministic pivot sequence `ν : ℕ → Fin n` constructed recursively via
`canonicalElimNext`. -/
noncomputable def canonicalElimNu {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n) (k : ℕ) :
    Fin n :=
  canonicalElimNuPrefix A φ k k

private lemma canonicalElimNuPrefix_agree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n) :
    ∀ (m k : ℕ), k ≤ m → canonicalElimNuPrefix A φ m k = canonicalElimNu A φ k
  | 0, k, hkm => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk0; rfl
  | m + 1, k, hkm => by
    dsimp only [canonicalElimNuPrefix]
    by_cases hkeq : k = m + 1
    · subst hkeq; rfl
    · rw [Function.update_of_ne hkeq]
      exact canonicalElimNuPrefix_agree A φ m k (by omega)

private lemma elimIter_congr_nu {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (ν₁ ν₂ : ℕ → Fin n) :
    ∀ k : ℕ, (∀ i < k, ν₁ i = ν₂ i) → elimIter A φ ν₁ k = elimIter A φ ν₂ k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [elimIter]
    rw [elimIter_congr_nu A φ ν₁ ν₂ k (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)),
      h k (Nat.lt_succ_self k)]

private lemma canonicalElimNu_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hex : ∃ r : Fin n, k ≤ r.val ∧
      elimIter A φ (canonicalElimNu A φ) k r ⟨k - 1, by omega⟩ ≠ 0) :
    k ≤ (canonicalElimNu A φ k).val ∧ elimPivot A φ (canonicalElimNu A φ) k ≠ 0 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hiter_eq : elimIter A φ (canonicalElimNuPrefix A φ m) (m + 1) =
      elimIter A φ (canonicalElimNu A φ) (m + 1) :=
    elimIter_congr_nu A φ _ _ (m + 1) fun i hi ↦
      canonicalElimNuPrefix_agree A φ m i (by omega)
  have hex' : ∃ r : Fin n, m + 1 ≤ r.val ∧
      elimIter A φ (canonicalElimNuPrefix A φ m) (m + 1) r ⟨m, by omega⟩ ≠ 0 := by
    rwa [hiter_eq]
  have hspec := Fin.find_spec hex'
  have hν : canonicalElimNu A φ (m + 1) =
      Fin.find (fun r : Fin n ↦ m + 1 ≤ r.val ∧
        elimIter A φ (canonicalElimNuPrefix A φ m) (m + 1) r ⟨m, by omega⟩ ≠ 0) hex' := by
    dsimp only [canonicalElimNu, canonicalElimNuPrefix]
    rw [Function.update_self]
    simp only [canonicalElimNext, hk1, hkn, and_self, ↓reduceDIte, Nat.add_sub_cancel, hex']
  refine ⟨hν ▸ hspec.1, ?_⟩
  rw [elimPivot_of_pos_lt A φ _ hk1 hkn]
  simpa only [Nat.add_sub_cancel, hν, ← hiter_eq] using hspec.2

/-- Canonical stopping rank `η` (`1 ≤ η ≤ n`): the least `m ≥ 1` with `m ≤ n` at which rows
`m .. n - 1` of column `m - 1` vanish along `canonicalElimNu A φ`. -/
noncomputable def canonicalElimEta {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n) : ℕ := by
  classical
  exact Nat.find (p := fun m ↦ 1 ≤ m ∧ m ≤ n ∧
      ∀ (j : Fin n) (hj : m ≤ j.val),
        elimIter A φ (canonicalElimNu A φ) m j
          ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) (Nat.lt_of_le_of_lt hj j.isLt)⟩ = 0)
    ⟨n, Nat.one_le_of_lt φ.isLt, le_refl n, fun j hj ↦ absurd hj (Nat.not_le.mpr j.isLt)⟩

/-- Every matrix `A` and starting coordinate `φ` admits the canonical deterministic pivot chain
`(canonicalElimEta A φ, canonicalElimNu A φ)`. -/
theorem canonicalElim_isElimPivotChain {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n) :
    IsElimPivotChain A φ (canonicalElimEta A φ) (canonicalElimNu A φ) := by
  classical
  let P : ℕ → Prop := fun m ↦ 1 ≤ m ∧ m ≤ n ∧
    ∀ (j : Fin n) (hj : m ≤ j.val),
      elimIter A φ (canonicalElimNu A φ) m j
        ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) (Nat.lt_of_le_of_lt hj j.isLt)⟩ = 0
  have hex : ∃ m, P m :=
    ⟨n, Nat.one_le_of_lt φ.isLt, le_refl n, fun j hj ↦ absurd hj (Nat.not_le.mpr j.isLt)⟩
  obtain ⟨h1, hn, hstop⟩ := Nat.find_spec hex
  refine ⟨h1, hn, fun i hi1 hiη ↦ ?_, hstop⟩
  refine canonicalElimNu_spec A φ hi1 (lt_of_lt_of_le hiη hn) ?_
  by_contra hno
  push Not at hno
  have hPi : P i := ⟨hi1, le_of_lt (lt_of_lt_of_le hiη hn), hno⟩
  exact Nat.not_lt.mpr (Nat.find_min' hex hPi) hiη

/-! ### 3. Prefix Hessenberg Invariants and Block Termination (`(3.16)`--`(3.23)`) -/

private lemma elimStep_column_invariant {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {ν : Fin n}
    (hkν : k ≤ ν.val) {A : Matrix (Fin n) (Fin n) ℝ}
    (hpiv : A ν ⟨k - 1, by omega⟩ ≠ 0)
    (hprev : ∀ c : Fin n, c.val < k - 1 →
      (∀ r : Fin n, c.val + 1 < r.val → A r c = 0)) :
    let A' := elimStep n k ν A
    (∀ c : Fin n, c.val < k - 1 → ∀ r : Fin n, r.val ≤ k → A' r c = A r c) ∧
    (∀ c : Fin n, c.val < k → ∀ r : Fin n, c.val + 1 < r.val → A' r c = 0) ∧
    A' ⟨k, hkn⟩ ⟨k - 1, by omega⟩ = A ν ⟨k - 1, by omega⟩ := by
  dsimp only [elimStep]
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte]
  set P := pivotShiftPerm n k ν
  set B := P * A * P⁻¹
  set ℓ := elimMultiplier n k B
  set Q := gaussElimMatrix n k ℓ
  have hB_top : ∀ r c : Fin n, r.val < k → c.val < k → B r c = A r c := fun r c hr hc ↦ by
    dsimp only [B, P]
    rw [pivotShiftPerm_conj_apply, pivotShiftEquiv_of_lt ν hr, pivotShiftEquiv_of_lt ν hc]
  have hB_low : ∀ c : Fin n, c.val < k - 1 → ∀ r : Fin n, k ≤ r.val → B r c = 0 := by
    intro c hc r hr
    dsimp only [B, P]
    rw [pivotShiftPerm_conj_apply,
      pivotShiftEquiv_of_lt ν (Nat.lt_of_lt_of_le hc (Nat.sub_le k 1))]
    have hge := pivotShiftEquiv_ge_cutoff ν hk1 hkν hr
    exact hprev c hc _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hc 1)
      (Nat.le_trans (Nat.sub_add_cancel hk1).le hge))
  have hB_piv : B ⟨k, hkn⟩ ⟨k - 1, by omega⟩ = A ν ⟨k - 1, by omega⟩ :=
    pivotShiftPerm_conj_pivot hk1 hkν A
  have hQB_col : ∀ c : Fin n, c.val < k → ∀ r : Fin n, (Q * B * Q⁻¹) r c = (Q * B) r c := by
    intro c hc r
    rw [mul_gaussElimMatrix_inv_apply]
    have hne : c.val ≠ k := by omega
    simp [hne]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc r hr
    rw [hQB_col c (by omega) r, gaussElimMatrix_mul_apply hkn]
    have hnot : ¬ k < r.val := by omega
    simp only [hnot, ↓reduceIte, add_zero]
    by_cases hrk : r.val < k
    · exact hB_top r c hrk (by omega)
    · have h1 : B r c = 0 := hB_low c hc r (by omega)
      have h2 : A r c = 0 := hprev c hc r (by omega)
      rw [h1, h2]
  · intro c hc r hr
    rw [hQB_col c hc r, gaussElimMatrix_mul_apply hkn]
    by_cases hck : c.val = k - 1
    · have hrgt : k < r.val := by omega
      have hceq : c = ⟨k - 1, by omega⟩ := Fin.ext hck
      rw [hceq]
      simp only [hrgt, ↓reduceIte]
      have hℓ : ℓ r = -(B r ⟨k - 1, by omega⟩ / B ⟨k, hkn⟩ ⟨k - 1, by omega⟩) := by
        simp [ℓ, elimMultiplier_apply, hk1, hkn, hrgt]
      rw [hℓ, hB_piv]
      field_simp [hpiv]
      ring
    · have hc_lt : c.val < k - 1 := by omega
      by_cases hrk : r.val < k
      · have hnot : ¬ k < r.val := by omega
        simp only [hnot, ↓reduceIte, add_zero, hB_top r c hrk (by omega)]
        exact hprev c hc_lt r hr
      · have hBrc : B r c = 0 := hB_low c hc_lt r (by omega)
        have hBkc : B ⟨k, hkn⟩ c = 0 := hB_low c hc_lt ⟨k, hkn⟩ (le_refl k)
        rw [hBrc, hBkc]
        split_ifs <;> ring
  · rw [hQB_col ⟨k - 1, by omega⟩ (by dsimp only; omega) ⟨k, hkn⟩,
      gaussElimMatrix_mul_apply hkn]
    simp [hB_piv]

/-- Inductive prefix invariant: for any admissible pivot chain `(η, ν)` and any `1 ≤ k ≤ η`, the
first `k - 1` columns of `elimIter A φ ν k` are upper Hessenberg with subdiagonal entries equal to
`elimPivot A φ ν (c + 1)`. -/
theorem elimIter_prefix_invariants {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    {η : ℕ} {ν : ℕ → Fin n} (hval : IsElimPivotChain A φ η ν)
    (k : ℕ) (hk1 : 1 ≤ k) (hkη : k ≤ η) :
    (∀ c : Fin n, c.val < k - 1 → ∀ r : Fin n, c.val + 1 < r.val →
      elimIter A φ ν k r c = 0) ∧
    (∀ (c : Fin n) (hc : c.val < k - 1),
      elimIter A φ ν k
          ⟨c.val + 1, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hc)
            (Nat.sub_lt hk1 Nat.one_pos)) (Nat.le_trans hkη hval.le_n)⟩ c =
        elimPivot A φ ν (c.val + 1)) := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    refine ⟨fun c hc ↦ by simp at hc, fun c hc ↦ by simp at hc⟩
  | succ m hm ih =>
    have hmη : m ≤ η := Nat.le_of_succ_le hkη
    obtain ⟨ih_zero, ih_sub⟩ := ih hmη
    have hηn := hval.le_n
    obtain ⟨hmν, hm_piv⟩ := hval.pivot_ok m hm hkη
    have hmn : m < n := lt_of_lt_of_le hkη hηn
    have hpiv_val : elimIter A φ ν m (ν m) ⟨m - 1, by omega⟩ ≠ 0 := by
      simpa [elimPivot, hm, hmn] using hm_piv
    have hstep := elimStep_column_invariant hm hmn hmν hpiv_val ih_zero
    obtain ⟨h_pres, h_zero, h_diag⟩ := hstep
    have hm1_pos : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    change (∀ c : Fin n, c.val < m → ∀ r : Fin n, c.val + 1 < r.val →
        elimStep n m (ν m) (elimIter A φ ν m) r c = 0) ∧
      (∀ (c : Fin n) (hc : c.val < m),
        elimStep n m (ν m) (elimIter A φ ν m)
            ⟨c.val + 1, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hc)
              (Nat.sub_lt hm1_pos Nat.one_pos)) (Nat.le_trans hkη hηn)⟩ c =
          elimPivot A φ ν (c.val + 1))
    refine ⟨h_zero, fun c hc ↦ ?_⟩
    by_cases hcm : c.val < m - 1
    · rw [h_pres c hcm _ (by change c.val + 1 ≤ m; omega)]
      exact ih_sub c hcm
    · have hceq : c = ⟨m - 1, by omega⟩ := Fin.ext (by change c.val = m - 1; omega)
      have hidx : (⟨c.val + 1,
            Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hc)
              (Nat.sub_lt hm1_pos Nat.one_pos)) (Nat.le_trans hkη hηn)⟩ : Fin n) =
          ⟨m, hmn⟩ := Fin.ext (by change c.val + 1 = m; omega)
      rw [hidx, hceq, h_diag]
      simp [elimPivot, hm, hmn, Nat.sub_add_cancel hm]

/-- Equivalence splitting `Fin n` into its prefix `Fin η` and suffix `Fin (n - η)` for `η ≤ n`. -/
def finSplitEquiv {n η : ℕ} (hη : η ≤ n) : Fin η ⊕ Fin (n - η) ≃ Fin n where
  toFun := Sum.elim (Fin.castLE hη) (fun j ↦ ⟨η + j.val, by have := j.isLt; omega⟩)
  invFun i :=
    if hi : i.val < η then Sum.inl ⟨i.val, hi⟩
    else Sum.inr ⟨i.val - η, by have := i.isLt; omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr j =>
      have hnot : ¬ (η + j.val < η) := by omega
      simp [hnot]
  right_inv i := by
    by_cases hi : i.val < η
    · simp [hi]
    · simp [hi, Fin.ext_iff]; omega

@[simp, grind =]
theorem finSplitEquiv_inl {n η : ℕ} (hη : η ≤ n) (i : Fin η) :
    finSplitEquiv hη (Sum.inl i) = Fin.castLE hη i := by rfl

@[simp, grind =]
theorem finSplitEquiv_inr {n η : ℕ} (hη : η ≤ n) (j : Fin (n - η)) :
    finSplitEquiv hη (Sum.inr j) = ⟨η + j.val, by have := j.isLt; omega⟩ := by rfl

/-- Upper-right `η × (n - η)` block of an `n × n` matrix for `η ≤ n`. -/
def upperRightBlock (n η : ℕ) (hη : η ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin η) (Fin (n - η)) ℝ :=
  A.submatrix (Fin.castLE hη) (fun j ↦ ⟨η + j.val, by have := j.isLt; omega⟩)

theorem upperRightBlock_def (n η : ℕ) (hη : η ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    upperRightBlock n η hη A =
      A.submatrix (Fin.castLE hη) (fun j ↦ ⟨η + j.val, by have := j.isLt; omega⟩) := by rfl

@[simp, grind =]
theorem upperRightBlock_apply (n η : ℕ) (hη : η ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin η) (j : Fin (n - η)) :
    upperRightBlock n η hη A i j =
      A (Fin.castLE hη i) ⟨η + j.val, by have := j.isLt; omega⟩ := by rfl

/-- Lower-right `(n - η) × (n - η)` principal submatrix of an `n × n` matrix for `η ≤ n`. -/
def lowerRightBlock (n η : ℕ) (hη : η ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n - η)) (Fin (n - η)) ℝ :=
  A.submatrix (fun i ↦ ⟨η + i.val, by have := i.isLt; omega⟩)
    (fun j ↦ ⟨η + j.val, by have := j.isLt; omega⟩)

theorem lowerRightBlock_def (n η : ℕ) (hη : η ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    lowerRightBlock n η hη A =
      A.submatrix (fun i ↦ ⟨η + i.val, by have := i.isLt; omega⟩)
        (fun j ↦ ⟨η + j.val, by have := j.isLt; omega⟩) := by rfl

@[simp, grind =]
theorem lowerRightBlock_apply (n η : ℕ) (hη : η ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin (n - η)) :
    lowerRightBlock n η hη A i j =
      A ⟨η + i.val, by have := i.isLt; omega⟩ ⟨η + j.val, by have := j.isLt; omega⟩ := by rfl

/-- Reindexing a matrix with vanishing lower-left `(n - η) × η` block along `finSplitEquiv`
produces an upper-block-triangular `Matrix.fromBlocks` representation. -/
theorem reindex_eq_fromBlocks_of_lowerLeft_zero {n η : ℕ} (hη : η ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hlow : ∀ r c : Fin n, η ≤ r.val → c.val < η → M r c = 0) :
    Matrix.reindex (finSplitEquiv hη).symm (finSplitEquiv hη).symm M =
      Matrix.fromBlocks (upperLeftBlock n η hη M) (upperRightBlock n η hη M)
        0 (lowerRightBlock n η hη M) := by
  ext a b
  rw [Matrix.reindex_apply, Equiv.symm_symm]
  cases a with
  | inl i =>
    cases b with
    | inl j => simp [upperLeftBlock_apply]
    | inr j => simp [upperRightBlock_apply]
  | inr i =>
    cases b with
    | inl j =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact hlow _ _ (by change η ≤ η + i.val; omega) j.isLt
    | inr j => simp [lowerRightBlock_apply]

/-- Reindexing `blockDiagPadId n η X` along `finSplitEquiv` yields `Matrix.fromBlocks X 0 0 1`. -/
theorem reindex_blockDiagPadId {n η : ℕ} (hη : η ≤ n) (X : Matrix (Fin η) (Fin η) ℝ) :
    Matrix.reindex (finSplitEquiv hη).symm (finSplitEquiv hη).symm (blockDiagPadId n η X) =
      Matrix.fromBlocks X 0 0 1 := by
  ext a b
  rw [Matrix.reindex_apply, Equiv.symm_symm]
  cases a with
  | inl i =>
    cases b with
    | inl j => simp [blockDiagPadId_apply, i.isLt, j.isLt]
    | inr j =>
      have hnot : ¬ (η + j.val < η) := by omega
      simp [blockDiagPadId_apply, i.isLt, hnot]
  | inr i =>
    cases b with
    | inl j =>
      have hnot : ¬ (η + i.val < η) := by omega
      have hne : (⟨η + i.val, by have := i.isLt; omega⟩ : Fin n) ≠ Fin.castLE hη j :=
        fun h ↦ by
          have hv := congrArg Fin.val h
          change η + i.val = j.val at hv
          have := j.isLt
          omega
      simp [blockDiagPadId_apply, hnot, hne]
    | inr j =>
      have hnot_i : ¬ (η + i.val < η) := by omega
      simp [blockDiagPadId_apply, hnot_i, Matrix.one_apply, Fin.ext_iff]

/-- Reindexing `blockDiagPadZero n η X` along `finSplitEquiv` yields `Matrix.fromBlocks X 0 0 0`. -/
theorem reindex_blockDiagPadZero {n η : ℕ} (hη : η ≤ n) (X : Matrix (Fin η) (Fin η) ℝ) :
    Matrix.reindex (finSplitEquiv hη).symm (finSplitEquiv hη).symm (blockDiagPadZero n η X) =
      Matrix.fromBlocks X 0 0 0 := by
  ext a b
  rw [Matrix.reindex_apply, Equiv.symm_symm]
  cases a with
  | inl i =>
    cases b with
    | inl j => simp [blockDiagPadZero_apply, i.isLt, j.isLt]
    | inr j =>
      have hnot : ¬ (η + j.val < η) := by omega
      simp [blockDiagPadZero_apply, i.isLt, hnot]
  | inr i =>
    cases b with
    | inl j =>
      have hnot : ¬ (η + i.val < η) := by omega
      simp [blockDiagPadZero_apply, hnot]
    | inr j =>
      have hnot : ¬ (η + i.val < η) := by omega
      simp [blockDiagPadZero_apply, hnot]

/-- Block-upper-triangular structure at stopping rank `η`: every entry of `elimIter A φ ν η` in
row `r ≥ η` and column `c < η` vanishes. -/
theorem elimIter_lowerLeft_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    {η : ℕ} {ν : ℕ → Fin n} (hval : IsElimPivotChain A φ η ν)
    {r c : Fin n} (hr : η ≤ r.val) (hc : c.val < η) :
    elimIter A φ ν η r c = 0 := by
  obtain ⟨h_zero, _⟩ := elimIter_prefix_invariants A φ hval η hval.one_le (le_refl η)
  by_cases hclast : c.val < η - 1
  · exact h_zero c hclast r (by omega)
  · have hceq : c = ⟨η - 1, Nat.lt_of_le_of_lt (Nat.sub_le η 1)
        (Nat.lt_of_le_of_lt hr r.isLt)⟩ :=
      Fin.ext (by change c.val = η - 1; omega)
    rw [hceq]
    exact hval.stop_col r hr

/-- At stopping rank `η`, the top-left `η × η` principal submatrix of `elimIter A φ ν η` satisfies
`IsUpperCMHessenberg` whenever `IsContractingInvertible A`. -/
theorem isUpperCMHessenberg_upperLeftBlock_elimIter {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsContractingInvertible A) (φ : Fin n) {η : ℕ} {ν : ℕ → Fin n}
    (hval : IsElimPivotChain A φ η ν) :
    IsUpperCMHessenberg (upperLeftBlock n η hval.le_n (elimIter A φ ν η)) := by
  have hηn := hval.le_n
  obtain ⟨h_zero, h_sub⟩ := elimIter_prefix_invariants A φ hval η hval.one_le (le_refl η)
  have hconj : IsContractingInvertible (elimIter A φ ν η) := by
    rw [elimIter_eq_conj]
    exact hA.conj ((isUnit_elimPrefixProd A φ ν η).mul (isUnit_coordToFirstPerm n φ))
  have hreidx : IsContractingInvertible
      (Matrix.fromBlocks (upperLeftBlock n η hηn (elimIter A φ ν η))
        (upperRightBlock n η hηn (elimIter A φ ν η))
        0 (lowerRightBlock n η hηn (elimIter A φ ν η))) := by
    rw [← reindex_eq_fromBlocks_of_lowerLeft_zero hηn _
      (fun r c hr hc ↦ elimIter_lowerLeft_eq_zero A φ hval hr hc)]
    exact hconj.reindex (finSplitEquiv hηn).symm
  rw [isUpperCMHessenberg_iff]
  refine ⟨hreidx.blockUpper.1, Matrix.isUpperHessenberg_fin_iff.mpr fun r c hrc ↦ ?_,
    fun c hc ↦ ?_⟩
  · simp only [upperLeftBlock_apply]
    have hrc_nat : c.val + 1 < r.val := hrc
    exact h_zero (Fin.castLE hηn c) (by change c.val < η - 1; omega) (Fin.castLE hηn r)
      (by change c.val + 1 < r.val; omega)
  · simp only [upperLeftBlock_apply]
    have hc_lt : c.val < η - 1 := by omega
    have hsub_c := h_sub (Fin.castLE hηn c) (by change c.val < η - 1; exact hc_lt)
    have hidx : (⟨(Fin.castLE hηn c).val + 1,
          Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt
            (show (Fin.castLE hηn c).val < η - 1 from hc_lt))
            (Nat.sub_lt hval.one_le Nat.one_pos)) (Nat.le_trans (le_refl η) hηn)⟩ : Fin n) =
        Fin.castLE hηn ⟨c.val + 1, hc⟩ := Fin.ext rfl
    rw [hidx] at hsub_c
    rw [hsub_c]
    exact (hval.pivot_ok (c.val + 1) (by omega) (by omega)).2

end EliminationStepper

end Papers.arxiv_2407_09901
