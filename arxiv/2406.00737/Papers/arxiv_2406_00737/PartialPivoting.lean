module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, John Urschel, Bowen Zhu, "On
   a perturbation analysis of Higham squared maximum Gaussian elimination growth matrices",
   arXiv:2406.00737, https://arxiv.org/abs/2406.00737. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, John Urschel, and Bowen Zhu,
"On a perturbation analysis of Higham squared maximum Gaussian elimination growth matrices",
arXiv:2406.00737 (2025-04-15 e-print), https://arxiv.org/abs/2406.00737.
Original paper copyright (c) 2025 Alan Edelman, John Urschel, and Bowen Zhu, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2406_00737/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2406_00737.Defs

/-!
# Gaussian Elimination with Partial Pivoting and Higham Squared Growth Characterization

Partial-pivoting LU factorization (`P * A = L * U` with sub-diagonal multiplier bound
`|L i j| ≤ 1`), step-by-step Gaussian elimination active stages and pivot-dominance equivalence,
unconditional existence of partial-pivoting LU factorizations, Wilkinson's `2 ^ (n - 1)` growth
factor bound and attainment, and the Higham–Higham characterization of real nonsingular matrices of
unit elementwise max-norm achieving maximum partial-pivoting growth `2 ^ (n - 1)`.

## Main declarations

* `Papers.arxiv_2406_00737.IsPartialPivotingLU`,
  `Papers.arxiv_2406_00737.exists_isPartialPivotingLU`: partial-pivoting LU factorization
  `P * A = L * U` with permutation matrix `P` and sub-diagonal multipliers bounded by `1` in
  absolute value, together with unconditional existence for all `n × n` real matrices.
* `Papers.arxiv_2406_00737.luElimStage`, `Papers.arxiv_2406_00737.luElimStage_zero`,
  `Papers.arxiv_2406_00737.luElimStage_self`,
  `Papers.arxiv_2406_00737.IsUnitLowerTriangular.luElimStage_pred`,
  `Papers.arxiv_2406_00737.luElimStage_pivot_row`,
  `Papers.arxiv_2406_00737.luElimStage_pivot_col`,
  `Papers.arxiv_2406_00737.luElimStage_succ_of_le`,
  `Papers.arxiv_2406_00737.luElimStage_succ_of_lt`,
  `Papers.arxiv_2406_00737.IsPartialPivotingLU.abs_luElimStage_le_pivot`,
  `Papers.arxiv_2406_00737.isPartialPivotingLU_iff_luElimStage_pivot_max`: step-by-step Gaussian
  elimination stage matrices, Schur-complement elimination recurrence, and equivalence between
  `|L i j| ≤ 1` and columnwise pivot-magnitude dominance at every elimination step.
* `Papers.arxiv_2406_00737.luElimMaxNorm`, `Papers.arxiv_2406_00737.geppGrowthFactor`,
  `Papers.arxiv_2406_00737.IsPartialPivotingLU.abs_luElimStage_apply_le`,
  `Papers.arxiv_2406_00737.IsPartialPivotingLU.abs_upper_apply_le`,
  `Papers.arxiv_2406_00737.IsPartialPivotingLU.luElimMaxNorm_le_two_pow_mul`,
  `Papers.arxiv_2406_00737.IsPartialPivotingLU.geppGrowthFactor_le_two_pow`,
  `Papers.arxiv_2406_00737.IsPartialPivotingLU.geppGrowthFactor_eq_two_pow_iff_last`,
  `Papers.arxiv_2406_00737.IsPartialPivotingLU.geppGrowthFactor_eq_two_pow_iff_norm_upper`:
  partial-pivoting growth factor, Wilkinson's `2 ^ (n - 1)` upper bound across all elimination
  stages, and equivalence between attaining `2 ^ (n - 1)` and attaining `2 ^ (n - 1) * ‖A‖` at the
  final pivot.
* `Papers.arxiv_2406_00737.IsHighamSqMatrix`,
  `Papers.arxiv_2406_00737.IsPartialPivotingLU.exists_highamSqMatrix_of_growth_eq`,
  `Papers.arxiv_2406_00737.IsSignDiagonal.isPartialPivotingLU_of_highamSqMatrix`,
  `Papers.arxiv_2406_00737.isHighamSqMatrix_iff_exists_signDiagonal_perm`,
  `Papers.arxiv_2406_00737.IsUnpermutedHighamSqMatrix.isHighamSqMatrix`,
  `Papers.arxiv_2406_00737.isUnpermutedHighamSqMatrix_iff_isHighamSqMatrix`,
  `Papers.arxiv_2406_00737.isUnpermutedHighamSqMatrix_iff_isPartialPivotingLU_one`: the Higham
  squared (`Higham²`) maximum-growth matrix class and both directions of the Higham–Higham block-LU
  characterization (`D * P * A = highamSqMatrix U_hat`), together with the `P = D = 1`
  specialization.
* `Papers.arxiv_2406_00737.isUnit_wilkinsonGrowthMatrix`,
  `Papers.arxiv_2406_00737.maxNorm_wilkinsonGrowthMatrix_succ`,
  `Papers.arxiv_2406_00737.isPartialPivotingLU_wilkinsonGrowthMatrix`,
  `Papers.arxiv_2406_00737.geppGrowthFactor_wilkinsonGrowthMatrix`,
  `Papers.arxiv_2406_00737.isHighamSqMatrix_wilkinsonGrowthMatrix`: attainment of the
  `2 ^ (n - 1)` partial-pivoting growth bound by Wilkinson's matrix.

## Source correspondence

Corresponds to `main.tex`:
* Section 1 and `\label{eqn:wilk}` (Gaussian elimination with partial pivoting, growth factor bound
  `2 ^ (n - 1)`, Wilkinson's matrix attaining `2 ^ (n - 1)`, and definition of `Higham²` matrices):
  `IsPartialPivotingLU`, `exists_isPartialPivotingLU`, `luElimStage`,
  `isPartialPivotingLU_iff_luElimStage_pivot_max`, `geppGrowthFactor`,
  `IsPartialPivotingLU.geppGrowthFactor_le_two_pow`, `isPartialPivotingLU_wilkinsonGrowthMatrix`,
  `geppGrowthFactor_wilkinsonGrowthMatrix`, `isHighamSqMatrix_wilkinsonGrowthMatrix`,
  `IsHighamSqMatrix`.
* `\label{prop}` and `\label{eq:higham_desc}` (characterization of `Higham²` matrices achieving
  growth factor `2 ^ (n - 1)` under partial pivoting, and the `P = D = I` specialization used in
  `\label{theorem}`, and `\label{cor:topright}`):
  `IsPartialPivotingLU.exists_highamSqMatrix_of_growth_eq`,
  `IsSignDiagonal.isPartialPivotingLU_of_highamSqMatrix`,
  `isHighamSqMatrix_iff_exists_signDiagonal_perm`, `IsUnpermutedHighamSqMatrix.isHighamSqMatrix`,
  `isUnpermutedHighamSqMatrix_iff_isHighamSqMatrix`,
  `isUnpermutedHighamSqMatrix_iff_isPartialPivotingLU_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_00737

open Matrix

open scoped Matrix.Norms.Elementwise

/-! ### 1. Permutation matrices and partial-pivoting LU factorization -/

section PartialPivotingLU

private theorem permMatrix_mul_apply {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) (j : Fin k) :
    (σ.permMatrix ℝ * A) i j = A (σ i) j := by
  have h := PEquiv.toMatrix_toPEquiv_mul σ A
  exact congrFun (congrFun h i) j

private theorem permMatrix_inv_mul_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ⁻¹.permMatrix ℝ * σ.permMatrix ℝ = 1 := by
  rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]

private theorem permMatrix_mul_inv_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℝ * σ⁻¹.permMatrix ℝ = 1 := by
  rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]

private theorem isUnit_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsUnit (σ.permMatrix ℝ) :=
  IsUnit.of_mul_eq_one (σ⁻¹.permMatrix ℝ) (permMatrix_mul_inv_self σ)

private theorem norm_permMatrix_mul_le {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin k) ℝ) : ‖σ.permMatrix ℝ * A‖ ≤ ‖A‖ := by
  rw [Matrix.norm_le_iff (norm_nonneg A)]
  intro i j
  rw [permMatrix_mul_apply]
  exact Matrix.norm_apply_le_norm A

private theorem norm_permMatrix_mul {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin k) ℝ) : ‖σ.permMatrix ℝ * A‖ = ‖A‖ := by
  refine le_antisymm (norm_permMatrix_mul_le σ A) ?_
  calc
    ‖A‖ = ‖σ⁻¹.permMatrix ℝ * (σ.permMatrix ℝ * A)‖ := by
      rw [← Matrix.mul_assoc, permMatrix_inv_mul_self, Matrix.one_mul]
    _ ≤ ‖σ.permMatrix ℝ * A‖ := norm_permMatrix_mul_le σ⁻¹ (σ.permMatrix ℝ * A)

/-- A square real matrix `A` has partial-pivoting LU factorization `(P, L, U)` if `P` is a
permutation matrix, `(L, U)` is an LU factorization of `P * A` without pivoting, and every
strictly sub-diagonal multiplier satisfies `|L i j| ≤ 1` (`j < i`). -/
def IsPartialPivotingLU {n : ℕ} (A P L U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∃ σ : Equiv.Perm (Fin n), P = σ.permMatrix ℝ) ∧
    (IsLUFactorization (P * A)) L U ∧
    ∀ i j : Fin n, j < i → |L i j| ≤ 1

theorem isPartialPivotingLU_def {n : ℕ} (A P L U : Matrix (Fin n) (Fin n) ℝ) :
    IsPartialPivotingLU A P L U ↔
      (∃ σ : Equiv.Perm (Fin n), P = σ.permMatrix ℝ) ∧
        (IsLUFactorization (P * A)) L U ∧
        ∀ i j : Fin n, j < i → |L i j| ≤ 1 :=
  Iff.rfl

section Projections

variable {n : ℕ} {A P L U : Matrix (Fin n) (Fin n) ℝ}

theorem IsPartialPivotingLU.exists_perm (h : IsPartialPivotingLU A P L U) :
    ∃ σ : Equiv.Perm (Fin n), P = σ.permMatrix ℝ := h.1

theorem IsPartialPivotingLU.isLUFactorization (h : IsPartialPivotingLU A P L U) :
    (IsLUFactorization (P * A)) L U := h.2.1

theorem IsPartialPivotingLU.isUnitLowerTriangular (h : IsPartialPivotingLU A P L U) :
    L.IsUnitLowerTriangular := h.2.1.isUnitLowerTriangular

theorem IsPartialPivotingLU.isUpperTriangular (h : IsPartialPivotingLU A P L U) :
    U.IsUpperTriangular := h.2.1.isUpperTriangular

theorem IsPartialPivotingLU.eq_mul (h : IsPartialPivotingLU A P L U) :
    P * A = L * U := h.2.1.eq_mul

theorem IsPartialPivotingLU.abs_subdiag_le_one (h : IsPartialPivotingLU A P L U)
    {i j : Fin n} (hji : j < i) : |L i j| ≤ 1 := h.2.2 i j hji

/-- Every entry of the unit-lower-triangular factor `L` in a partial-pivoting LU factorization
satisfies `|L i j| ≤ 1`. -/
theorem IsPartialPivotingLU.abs_apply_le_one (h : IsPartialPivotingLU A P L U)
    (i j : Fin n) : |L i j| ≤ 1 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [h.isUnitLowerTriangular.apply_of_lt hij, abs_zero]
    exact zero_le_one
  · rw [h.isUnitLowerTriangular.apply_diag i, abs_one]
  · exact h.abs_subdiag_le_one hji

/-- The permutation factor `P` in `IsPartialPivotingLU A P L U` is invertible. -/
theorem IsPartialPivotingLU.isUnit_perm (h : IsPartialPivotingLU A P L U) : IsUnit P := by
  obtain ⟨σ, rfl⟩ := h.exists_perm
  exact isUnit_permMatrix σ

/-- Left-multiplying `A` by the partial-pivoting permutation factor `P` preserves `‖A‖`. -/
theorem IsPartialPivotingLU.norm_perm_mul (h : IsPartialPivotingLU A P L U) :
    ‖P * A‖ = ‖A‖ := by
  obtain ⟨σ, rfl⟩ := h.exists_perm
  exact norm_permMatrix_mul σ A

/-- Under `IsPartialPivotingLU A P L U`, `A` is invertible if and only if `U` is invertible. -/
theorem IsPartialPivotingLU.isUnit_iff (h : IsPartialPivotingLU A P L U) :
    IsUnit A ↔ IsUnit U := by
  rw [← h.isLUFactorization.isUnit_iff]
  obtain ⟨σ, rfl⟩ := h.exists_perm
  constructor
  · exact fun hA ↦ (isUnit_permMatrix σ).mul hA
  · intro hPA
    have hinv : IsUnit (σ⁻¹.permMatrix ℝ * (σ.permMatrix ℝ * A)) :=
      (isUnit_permMatrix σ⁻¹).mul hPA
    rwa [← Matrix.mul_assoc, permMatrix_inv_mul_self, Matrix.one_mul] at hinv

/-- If `A` is invertible and `IsPartialPivotingLU A P L U`, then `(IsGENPLU (P * A)) L U`. -/
theorem IsPartialPivotingLU.isGENPLU_of_isUnit (h : IsPartialPivotingLU A P L U)
    (hA : IsUnit A) : (IsGENPLU (P * A)) L U :=
  h.isLUFactorization.isGENPLU_of_isUnit (h.isUnit_perm.mul hA)

end Projections

private def liftPermSucc {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (τ i).succ)
  invFun := Fin.cases 0 (fun i ↦ (τ.symm i).succ)
  left_inv x := Fin.cases rfl (fun i ↦ by simp) x
  right_inv x := Fin.cases rfl (fun i ↦ by simp) x

@[simp]
private theorem liftPermSucc_zero {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    liftPermSucc τ 0 = 0 := rfl

@[simp]
private theorem liftPermSucc_succ {m : ℕ} (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    liftPermSucc τ i.succ = (τ i).succ := rfl

/-- Every `n × n` real matrix (singular or nonsingular) admits a partial-pivoting LU factorization
`P * A = L * U` with `|L i j| ≤ 1` for all `j < i`. -/
theorem exists_isPartialPivotingLU {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ P L U, IsPartialPivotingLU A P L U := by
  induction n with
  | zero =>
    refine ⟨1, 1, 1, ⟨1, permMatrix_one.symm⟩, ?_, fun i ↦ i.elim0⟩
    rw [isLUFactorization_def]
    exact ⟨isUnitLowerTriangular_one, blockTriangular_one, Matrix.ext fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨p₀, _, hp₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun i : Fin (m + 1) ↦ |A i 0|) Finset.univ_nonempty
    let σ₁ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 p₀
    let A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := σ₁.permMatrix ℝ * A
    have hA₁_max : ∀ i : Fin (m + 1), |A₁ i 0| ≤ |A₁ 0 0| := by
      intro i
      change |(σ₁.permMatrix ℝ * A) i 0| ≤ |(σ₁.permMatrix ℝ * A) 0 0|
      rw [permMatrix_mul_apply, permMatrix_mul_apply]
      have hswap : σ₁ 0 = p₀ := Equiv.swap_apply_left 0 p₀
      rw [hswap]
      exact hp₀_max (σ₁ i) (Finset.mem_univ _)
    let μ : Fin m → ℝ := fun i ↦ if A₁ 0 0 = 0 then 0 else A₁ i.succ 0 / A₁ 0 0
    have hμ_abs : ∀ i : Fin m, |μ i| ≤ 1 := by
      intro i
      by_cases h0 : A₁ 0 0 = 0
      · simp [μ, h0]
      · simp only [μ, h0, ↓reduceIte, abs_div]
        exact div_le_one_of_le₀ (hA₁_max i.succ) (abs_nonneg _)
    have hμ_mul : ∀ i : Fin m, μ i * A₁ 0 0 = A₁ i.succ 0 := by
      intro i
      by_cases h0 : A₁ 0 0 = 0
      · have hi0 : A₁ i.succ 0 = 0 := by
          have hle := hA₁_max i.succ
          rw [h0, abs_zero] at hle
          exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
        simp [μ, h0, hi0]
      · simp [μ, h0, div_mul_cancel₀ _ h0]
    let S : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j ↦ A₁ i.succ j.succ - μ i * A₁ 0 j.succ
    obtain ⟨P', L', U', ⟨σ', rfl⟩, hLU', hL'_abs⟩ := ih S
    let σ₂ : Equiv.Perm (Fin (m + 1)) := liftPermSucc σ'
    let σ : Equiv.Perm (Fin (m + 1)) := σ₁ * σ₂
    let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j ↦
        Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
          (fun i' ↦ Fin.cases (μ (σ' i')) (fun j' ↦ L' i' j') j) i
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j ↦
        Fin.cases (A₁ 0 j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U' i' j') j) i
    refine ⟨σ.permMatrix ℝ, L, U, ⟨σ, rfl⟩, ?_, ?_⟩
    · rw [isLUFactorization_def]
      refine ⟨?_, ?_, ?_⟩
      · rw [isUnitLowerTriangular_def]
        refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
        · revert hij
          refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
          · exact fun hlt ↦ False.elim (lt_irrefl _ hlt)
          · exact fun _ ↦ rfl
          · exact fun hlt ↦ False.elim (Fin.not_lt_zero _ hlt)
          · intro hlt
            exact hLU'.isUnitLowerTriangular.apply_of_lt (Fin.succ_lt_succ_iff.mp hlt)
        · refine Fin.cases rfl (fun i' ↦ ?_) i
          exact hLU'.isUnitLowerTriangular.apply_diag i'
      · intro i j hji
        revert hji
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · exact fun hlt ↦ False.elim (lt_irrefl _ hlt)
        · exact fun hlt ↦ False.elim (Fin.not_lt_zero _ hlt)
        · exact fun _ ↦ rfl
        · intro hlt
          exact hLU'.isUpperTriangular (Fin.succ_lt_succ_iff.mp hlt)
      · have hPA : σ.permMatrix ℝ * A = σ₂.permMatrix ℝ * A₁ := by
          simp only [σ, A₁, permMatrix_mul, Matrix.mul_assoc]
        rw [hPA]
        ext i j
        rw [permMatrix_mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp [σ₂, L, U]
        · simp [σ₂, L, U]
        · simp only [σ₂, liftPermSucc_succ, L, U, of_apply, Fin.cases_succ, Fin.cases_zero,
            mul_zero, Finset.sum_const_zero, add_zero]
          exact (hμ_mul (σ' i')).symm
        · simp only [σ₂, liftPermSucc_succ, L, U, of_apply, Fin.cases_succ, Fin.cases_zero]
          have hS : (σ'.permMatrix ℝ * S) i' j' = (L' * U') i' j' :=
            congrFun (congrFun hLU'.eq_mul i') j'
          rw [permMatrix_mul_apply, Matrix.mul_apply] at hS
          have hS_def : S (σ' i') j' = A₁ (σ' i').succ j'.succ - μ (σ' i') * A₁ 0 j'.succ := rfl
          rw [hS_def] at hS
          linarith
    · intro i j hji
      revert hji
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · exact fun hlt ↦ False.elim (lt_irrefl _ hlt)
      · exact fun hlt ↦ False.elim (Fin.not_lt_zero _ hlt)
      · intro _
        exact hμ_abs (σ' i')
      · intro hlt
        exact hL'_abs i' j' (Fin.succ_lt_succ_iff.mp hlt)

end PartialPivotingLU

/-! ### 2. Gaussian elimination stages and step-by-step partial-pivoting characterization -/

section EliminationStages

variable {n : ℕ}

/-- The `t`-th Gaussian elimination stage matrix induced by factors `(L, U)`: rows `i < t` retain
the completed rows of `U`, while active rows `i ≥ t` hold the residual submatrix entries
`∑ r ≥ t, L i r * U r j`. -/
def luElimStage (L U : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.val < t then U i j
    else ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ t ≤ r.val), L i r * U r j

theorem luElimStage_def (L U : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    luElimStage L U t = Matrix.of fun i j ↦
      if i.val < t then U i j
      else ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ t ≤ r.val), L i r * U r j :=
  rfl

theorem luElimStage_apply_of_lt (L U : Matrix (Fin n) (Fin n) ℝ) {t : ℕ} {i : Fin n}
    (hi : i.val < t) (j : Fin n) :
    luElimStage L U t i j = U i j := by
  simp [luElimStage, hi]

theorem luElimStage_apply_of_le (L U : Matrix (Fin n) (Fin n) ℝ) {t : ℕ} {i : Fin n}
    (hi : t ≤ i.val) (j : Fin n) :
    luElimStage L U t i j =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ t ≤ r.val), L i r * U r j := by
  simp [luElimStage, not_lt.mpr hi]

/-- At stage `t = 0`, `luElimStage L U 0` equals the initial product `L * U`. -/
@[simp]
theorem luElimStage_zero (L U : Matrix (Fin n) (Fin n) ℝ) :
    luElimStage L U 0 = L * U := by
  ext i j
  simp [luElimStage, Matrix.mul_apply]

/-- For `t ≥ n`, `luElimStage L U t` equals `U`. -/
theorem luElimStage_of_ge (L U : Matrix (Fin n) (Fin n) ℝ) {t : ℕ} (ht : n ≤ t) :
    luElimStage L U t = U := by
  ext i j
  exact luElimStage_apply_of_lt L U (lt_of_lt_of_le i.isLt ht) j

/-- At stage `t = n`, `luElimStage L U n` equals the final upper-triangular factor `U`. -/
@[simp]
theorem luElimStage_self (L U : Matrix (Fin n) (Fin n) ℝ) :
    luElimStage L U n = U :=
  luElimStage_of_ge L U le_rfl

/-- For an `(m + 1) × (m + 1)` matrix with unit-lower-triangular `L`, Gaussian elimination finishes
at stage `m = (m + 1) - 1`: `luElimStage L U m = U`. -/
theorem IsUnitLowerTriangular.luElimStage_pred {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hL : L.IsUnitLowerTriangular) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    luElimStage L U m = U := by
  ext i j
  by_cases hi : i.val < m
  · exact luElimStage_apply_of_lt L U hi j
  · have hi_eq : i = Fin.last m := by
      ext
      have := i.isLt
      rw [Fin.val_last]
      omega
    rw [hi_eq, luElimStage_apply_of_le L U (by rw [Fin.val_last]),
      Finset.sum_eq_single (Fin.last m)]
    · rw [hL.apply_diag (Fin.last m), one_mul]
    · intro r hr hne
      have hr_ge : m ≤ r.val := (Finset.mem_filter.mp hr).2
      exact False.elim (hne (by ext; have := r.isLt; rw [Fin.val_last]; omega))
    · intro hmem
      exact False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.val_last]⟩))

/-- At step `t < n`, row `⟨t, ht⟩` of `luElimStage L U t` already equals the pivot row of `U`. -/
theorem luElimStage_pivot_row {L U : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsUnitLowerTriangular)
    {t : ℕ} (ht : t < n) (j : Fin n) :
    luElimStage L U t ⟨t, ht⟩ j = U ⟨t, ht⟩ j := by
  let k : Fin n := ⟨t, ht⟩
  rw [luElimStage_apply_of_le L U (le_refl t), Finset.sum_eq_single k]
  · rw [hL.apply_diag k, one_mul]
  · intro r hr hrk
    have hkr : k < r := by
      have hr_ge : k ≤ r := (Finset.mem_filter.mp hr).2
      exact lt_of_le_of_ne hr_ge hrk.symm
    rw [hL.apply_of_lt hkr, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩))

/-- Columns `j < t` are already zeroed in all active rows `i ≥ t` of `luElimStage L U t`. -/
theorem luElimStage_eq_zero_of_lt_of_le {L U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsUpperTriangular) {t : ℕ} {i j : Fin n} (hj : j.val < t) (hi : t ≤ i.val) :
    luElimStage L U t i j = 0 := by
  rw [luElimStage_apply_of_le L U hi]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hr_ge : t ≤ r.val := (Finset.mem_filter.mp hr).2
  have hjr : j < r := Fin.lt_def.mpr (lt_of_lt_of_le hj hr_ge)
  rw [hU hjr, mul_zero]

/-- In active column `k = ⟨t, ht⟩`, every active row `i ≥ k` of `luElimStage L U t` equals
`L i k * U k k`. -/
theorem luElimStage_pivot_col {L U : Matrix (Fin n) (Fin n) ℝ} (hU : U.IsUpperTriangular)
    {t : ℕ} (ht : t < n) {i : Fin n} (hi : ⟨t, ht⟩ ≤ i) :
    luElimStage L U t i ⟨t, ht⟩ = L i ⟨t, ht⟩ * U ⟨t, ht⟩ ⟨t, ht⟩ := by
  let k : Fin n := ⟨t, ht⟩
  rw [luElimStage_apply_of_le L U (Fin.le_iff_val_le_val.mp hi), Finset.sum_eq_single k]
  · intro r hr hrk
    have hkr : k < r := by
      have hr_ge : k ≤ r := (Finset.mem_filter.mp hr).2
      exact lt_of_le_of_ne hr_ge hrk.symm
    rw [hU hkr, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩))

/-- Rows `i ≤ ⟨t, ht⟩` are unchanged by elimination step `t → t + 1`. -/
theorem luElimStage_succ_of_le {L U : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsUnitLowerTriangular)
    {t : ℕ} (ht : t < n) {i : Fin n} (hi : i ≤ ⟨t, ht⟩) (j : Fin n) :
    luElimStage L U (t + 1) i j = luElimStage L U t i j := by
  have hi_lt : i.val < t + 1 := Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hi)
  rw [luElimStage_apply_of_lt L U hi_lt]
  rcases lt_or_eq_of_le hi with hlt | rfl
  · exact (luElimStage_apply_of_lt L U hlt j).symm
  · exact (luElimStage_pivot_row hL ht j).symm

/-- Gaussian elimination Schur-complement recurrence: for active rows `i > ⟨t, ht⟩`, step `t + 1`
subtracts `L i ⟨t, ht⟩` times pivot row `⟨t, ht⟩` from row `i` of stage `t`. -/
theorem luElimStage_succ_of_lt {L U : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsUnitLowerTriangular)
    {t : ℕ} (ht : t < n) {i : Fin n} (hi : ⟨t, ht⟩ < i) (j : Fin n) :
    luElimStage L U (t + 1) i j =
      luElimStage L U t i j - L i ⟨t, ht⟩ * luElimStage L U t ⟨t, ht⟩ j := by
  let k : Fin n := ⟨t, ht⟩
  have hi_succ : t + 1 ≤ i.val := Nat.succ_le_of_lt (Fin.lt_def.mp hi)
  have hi_t : t ≤ i.val := Nat.le_of_succ_le hi_succ
  rw [luElimStage_apply_of_le L U hi_succ, luElimStage_apply_of_le L U hi_t,
    luElimStage_pivot_row hL ht]
  have hfilter : Finset.univ.filter (fun r : Fin n ↦ t ≤ r.val) =
      insert k (Finset.univ.filter (fun r : Fin n ↦ t + 1 ≤ r.val)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro htr
      rcases eq_or_lt_of_le htr with heq | hlt
      · exact Or.inl (Fin.ext heq.symm)
      · exact Or.inr (Nat.succ_le_of_lt hlt)
    · rintro (rfl | hsucc)
      · exact le_rfl
      · exact Nat.le_of_succ_le hsucc
  have hk_not_mem : k ∉ Finset.univ.filter (fun r : Fin n ↦ t + 1 ≤ r.val) := by
    simp [k]
  rw [hfilter, Finset.sum_insert hk_not_mem]
  ring

/-- In any partial-pivoting LU factorization, at every step `t < n`, the pivot entry
`luElimStage L U t ⟨t, ht⟩ ⟨t, ht⟩` dominates all active entries in column `⟨t, ht⟩` in absolute
value. -/
theorem IsPartialPivotingLU.abs_luElimStage_le_pivot {A P L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsPartialPivotingLU A P L U) {t : ℕ} (ht : t < n) {i : Fin n} (hi : ⟨t, ht⟩ ≤ i) :
    |luElimStage L U t i ⟨t, ht⟩| ≤ |luElimStage L U t ⟨t, ht⟩ ⟨t, ht⟩| := by
  let k : Fin n := ⟨t, ht⟩
  rw [luElimStage_pivot_col h.isUpperTriangular ht hi,
    luElimStage_pivot_row h.isUnitLowerTriangular ht k, abs_mul]
  calc
    |L i k| * |U k k| ≤ 1 * |U k k| :=
      mul_le_mul_of_nonneg_right (h.abs_apply_le_one i k) (abs_nonneg _)
    _ = |U k k| := one_mul _

/-- For any matrix `A` whose permuted factorization `(IsGENPLU (P * A)) L U` has non-degenerate
leading pivots (in particular, whenever `IsUnit A`), `(P, L, U)` is a partial-pivoting LU
factorization if and only if at every step `t < n` the pivot entry has maximum magnitude among all
active entries in column `t`. -/
theorem isPartialPivotingLU_iff_luElimStage_pivot_max {A P L U : Matrix (Fin n) (Fin n) ℝ}
    (hP : ∃ σ : Equiv.Perm (Fin n), P = σ.permMatrix ℝ) (hGENP : (IsGENPLU (P * A)) L U) :
    IsPartialPivotingLU A P L U ↔
      ∀ (t : ℕ) (ht : t < n) (i : Fin n), ⟨t, ht⟩ ≤ i →
        |luElimStage L U t i ⟨t, ht⟩| ≤ |luElimStage L U t ⟨t, ht⟩ ⟨t, ht⟩| := by
  constructor
  · exact fun h t ht i hi ↦ h.abs_luElimStage_le_pivot ht hi
  · intro hpiv
    refine ⟨hP, hGENP.isLUFactorization, fun i j hji ↦ ?_⟩
    have hj_succ : j.val + 1 < n := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hji) i.isLt
    have hUjj_ne : U j j ≠ 0 := hGENP.pivot_ne_zero hj_succ
    have hUjj_pos : 0 < |U j j| := abs_pos.mpr hUjj_ne
    have hstep := hpiv j.val j.isLt i hji.le
    have hj_eq : (⟨j.val, j.isLt⟩ : Fin n) = j := Fin.eta j j.isLt
    rw [luElimStage_pivot_col hGENP.isUpperTriangular j.isLt hji.le,
      luElimStage_pivot_row hGENP.isUnitLowerTriangular j.isLt, hj_eq, abs_mul] at hstep
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hstep) hUjj_pos

end EliminationStages

/-! ### 3. Growth factor and Wilkinson's `2 ^ (n - 1)` upper bound -/

section GrowthFactor

/-- Maximum elementwise matrix norm encountered across all Gaussian elimination stages
`luElimStage L U t` (`0 ≤ t ≤ n`). -/
noncomputable def luElimMaxNorm {n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.sup' (Finset.range (n + 1))
    (show (Finset.range (n + 1)).Nonempty from ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩)
    (fun t ↦ ‖luElimStage L U t‖)

theorem luElimMaxNorm_def {n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ) :
    luElimMaxNorm L U =
      Finset.sup' (Finset.range (n + 1))
        (show (Finset.range (n + 1)).Nonempty from ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩)
        (fun t ↦ ‖luElimStage L U t‖) :=
  rfl

/-- Every elimination stage `luElimStage L U t` has max-norm at most `luElimMaxNorm L U`. -/
theorem norm_luElimStage_le_luElimMaxNorm {n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    ‖luElimStage L U t‖ ≤ luElimMaxNorm L U := by
  by_cases ht : t ≤ n
  · exact Finset.le_sup' (f := fun s ↦ ‖luElimStage L U s‖)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  · calc
      ‖luElimStage L U t‖ = ‖U‖ := by rw [luElimStage_of_ge L U (le_of_not_ge ht)]
      _ = ‖luElimStage L U n‖ := by rw [luElimStage_self]
      _ ≤ luElimMaxNorm L U :=
        Finset.le_sup' (f := fun s ↦ ‖luElimStage L U s‖)
          (Finset.mem_range.mpr (Nat.lt_succ_self n))

/-- `luElimMaxNorm L U` is nonnegative. -/
theorem luElimMaxNorm_nonneg {n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ luElimMaxNorm L U :=
  (norm_nonneg (luElimStage L U 0)).trans (norm_luElimStage_le_luElimMaxNorm L U 0)

/-- The upper-triangular factor `U` satisfies `‖U‖ ≤ luElimMaxNorm L U`. -/
theorem norm_upper_le_luElimMaxNorm {n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ) :
    ‖U‖ ≤ luElimMaxNorm L U := by
  simpa only [luElimStage_self] using norm_luElimStage_le_luElimMaxNorm L U n

/-- For an `(m + 1) × (m + 1)` matrix with unit-lower-triangular `L`, `luElimMaxNorm L U` coincides
with the maximum over the `m + 1` stages `0, …, m`. -/
theorem IsUnitLowerTriangular.luElimMaxNorm_eq_sup_succ {m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hL : L.IsUnitLowerTriangular)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    luElimMaxNorm L U =
      Finset.sup' (Finset.range (m + 1))
        (show (Finset.range (m + 1)).Nonempty from ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩)
        (fun t ↦ ‖luElimStage L U t‖) := by
  refine le_antisymm ?_ ?_
  · rw [luElimMaxNorm_def, Finset.sup'_le_iff]
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp ht) with hlt | rfl
    · exact Finset.le_sup' (f := fun s ↦ ‖luElimStage L U s‖) (Finset.mem_range.mpr hlt)
    · calc
        ‖luElimStage L U (m + 1)‖ = ‖U‖ := by rw [luElimStage_self]
        _ = ‖luElimStage L U m‖ := by rw [IsUnitLowerTriangular.luElimStage_pred hL U]
        _ ≤ Finset.sup' (Finset.range (m + 1))
              (show (Finset.range (m + 1)).Nonempty from ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩)
              (fun t ↦ ‖luElimStage L U t‖) :=
          Finset.le_sup' (f := fun s ↦ ‖luElimStage L U s‖)
            (Finset.mem_range.mpr (Nat.lt_succ_self m))
  · rw [Finset.sup'_le_iff]
    intro t _
    exact norm_luElimStage_le_luElimMaxNorm L U t

/-- In a partial-pivoting LU factorization of `A`, `‖A‖ ≤ luElimMaxNorm L U`. -/
theorem IsPartialPivotingLU.norm_le_luElimMaxNorm {n : ℕ} {A P L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsPartialPivotingLU A P L U) : ‖A‖ ≤ luElimMaxNorm L U := by
  calc
    ‖A‖ = ‖P * A‖ := h.norm_perm_mul.symm
    _ = ‖luElimStage L U 0‖ := by rw [luElimStage_zero, h.eq_mul]
    _ ≤ luElimMaxNorm L U := norm_luElimStage_le_luElimMaxNorm L U 0

/-- Growth factor of Gaussian elimination associated with factors `(L, U)` of `A`, defined as the
largest entry magnitude encountered across all elimination stages divided by `‖A‖`. -/
noncomputable def geppGrowthFactor {n : ℕ} (A L U : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  luElimMaxNorm L U / ‖A‖

theorem geppGrowthFactor_def {n : ℕ} (A L U : Matrix (Fin n) (Fin n) ℝ) :
    geppGrowthFactor A L U = luElimMaxNorm L U / ‖A‖ :=
  rfl

/-- The final factor ratio `‖U‖ / ‖A‖` is bounded above by `geppGrowthFactor A L U`. -/
theorem norm_upper_div_le_geppGrowthFactor {n : ℕ} (A L U : Matrix (Fin n) (Fin n) ℝ) :
    ‖U‖ / ‖A‖ ≤ geppGrowthFactor A L U :=
  div_le_div_of_nonneg_right (norm_upper_le_luElimMaxNorm L U) (norm_nonneg A)

/-- For any nonzero matrix `A` with `IsPartialPivotingLU A P L U`, `1 ≤ geppGrowthFactor A L U`. -/
theorem IsPartialPivotingLU.one_le_geppGrowthFactor {n : ℕ} {A P L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsPartialPivotingLU A P L U) (hA : A ≠ 0) : 1 ≤ geppGrowthFactor A L U := by
  have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  rw [geppGrowthFactor_def, one_le_div hpos]
  exact h.norm_le_luElimMaxNorm

/-- Stagewise Wilkinson bound: in any partial-pivoting LU factorization of `A`, every entry `(i, j)`
at elimination stage `t` satisfies `|luElimStage L U t i j| ≤ 2 ^ (min t i) * ‖A‖`. -/
theorem IsPartialPivotingLU.abs_luElimStage_apply_le {n : ℕ} {A P L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsPartialPivotingLU A P L U) (t : ℕ) (i j : Fin n) :
    |luElimStage L U t i j| ≤ (2 : ℝ) ^ (min t i.val) * ‖A‖ := by
  induction t generalizing i j with
  | zero =>
    rw [Nat.zero_min, pow_zero, one_mul, luElimStage_zero, ← h.eq_mul, ← Real.norm_eq_abs,
      ← h.norm_perm_mul]
    exact Matrix.norm_apply_le_norm (P * A)
  | succ t ih =>
    by_cases ht : t < n
    · let k : Fin n := ⟨t, ht⟩
      rcases le_or_gt i k with hik | hki
      · have hmin : min (t + 1) i.val = min t i.val := by
          have hi_le : i.val ≤ t := Fin.le_iff_val_le_val.mp hik
          omega
        rw [luElimStage_succ_of_le h.isUnitLowerTriangular ht hik, hmin]
        exact ih i j
      · have hi_succ : t + 1 ≤ i.val := Nat.succ_le_of_lt (Fin.lt_def.mp hki)
        have hmin_succ : min (t + 1) i.val = t + 1 := Nat.min_eq_left hi_succ
        have hmin_i : min t i.val = t := Nat.min_eq_left (Nat.le_of_succ_le hi_succ)
        have hmin_k : min t k.val = t := Nat.min_eq_left le_rfl
        rw [luElimStage_succ_of_lt h.isUnitLowerTriangular ht hki, hmin_succ]
        have hi_bd : |luElimStage L U t i j| ≤ (2 : ℝ) ^ t * ‖A‖ := by
          simpa only [hmin_i] using ih i j
        have hk_bd : |luElimStage L U t k j| ≤ (2 : ℝ) ^ t * ‖A‖ := by
          simpa only [hmin_k] using ih k j
        have hL_bd : |L i k| ≤ 1 := h.abs_subdiag_le_one hki
        calc
          |luElimStage L U t i j - L i k * luElimStage L U t k j|
            ≤ |luElimStage L U t i j| + |L i k * luElimStage L U t k j| := abs_sub _ _
          _ = |luElimStage L U t i j| + |L i k| * |luElimStage L U t k j| := by rw [abs_mul]
          _ ≤ (2 : ℝ) ^ t * ‖A‖ + 1 * ((2 : ℝ) ^ t * ‖A‖) :=
            add_le_add hi_bd (mul_le_mul hL_bd hk_bd (abs_nonneg _) zero_le_one)
          _ = (2 : ℝ) ^ (t + 1) * ‖A‖ := by rw [pow_succ]; ring
    · have hnt : n ≤ t := le_of_not_gt ht
      have hmin : min (t + 1) i.val = min t i.val := by
        have := i.isLt
        omega
      have ih_ij := ih i j
      rw [luElimStage_of_ge L U hnt] at ih_ij
      rw [luElimStage_of_ge L U (Nat.le_succ_of_le hnt), hmin]
      exact ih_ij

/-- Rowwise Wilkinson bound on `U`: in any partial-pivoting LU factorization of `A`, every entry in
row `i` of `U` satisfies `|U i j| ≤ 2 ^ i * ‖A‖`. -/
theorem IsPartialPivotingLU.abs_upper_apply_le {n : ℕ} {A P L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsPartialPivotingLU A P L U) (i j : Fin n) :
    |U i j| ≤ (2 : ℝ) ^ i.val * ‖A‖ := by
  have hmin : min n i.val = i.val := Nat.min_eq_right i.isLt.le
  simpa only [luElimStage_self, hmin] using h.abs_luElimStage_apply_le n i j

/-- Division-free Wilkinson bound across all elimination stages on `Fin (m + 1)`:
`luElimMaxNorm L U ≤ 2 ^ m * ‖A‖`. -/
theorem IsPartialPivotingLU.luElimMaxNorm_le_two_pow_mul {m : ℕ}
    {A P L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (h : IsPartialPivotingLU A P L U) :
    luElimMaxNorm L U ≤ (2 : ℝ) ^ m * ‖A‖ := by
  rw [luElimMaxNorm_def, Finset.sup'_le_iff]
  intro t _
  rw [Matrix.norm_le_iff (mul_nonneg (by positivity) (norm_nonneg A))]
  intro i j
  rw [Real.norm_eq_abs]
  have hpow : (2 : ℝ) ^ (min t i.val) ≤ (2 : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_num) ((Nat.min_le_right t i.val).trans (Nat.le_of_lt_succ i.isLt))
  exact (h.abs_luElimStage_apply_le t i j).trans
    (mul_le_mul_of_nonneg_right hpow (norm_nonneg A))

/-- Division-free Wilkinson bound on the upper-triangular factor `U`: `‖U‖ ≤ 2 ^ m * ‖A‖`. -/
theorem IsPartialPivotingLU.norm_upper_le_two_pow_mul {m : ℕ}
    {A P L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (h : IsPartialPivotingLU A P L U) :
    ‖U‖ ≤ (2 : ℝ) ^ m * ‖A‖ :=
  (norm_upper_le_luElimMaxNorm L U).trans h.luElimMaxNorm_le_two_pow_mul

/-- Wilkinson's partial-pivoting growth factor bound: for every `(m + 1) × (m + 1)` real matrix `A`
with partial-pivoting LU factorization `(P, L, U)`, `geppGrowthFactor A L U ≤ 2 ^ m`. -/
theorem IsPartialPivotingLU.geppGrowthFactor_le_two_pow {m : ℕ}
    {A P L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (h : IsPartialPivotingLU A P L U) :
    geppGrowthFactor A L U ≤ (2 : ℝ) ^ m := by
  by_cases hA : A = 0
  · rw [geppGrowthFactor_def, hA, norm_zero, div_zero]
    positivity
  · have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA
    rw [geppGrowthFactor_def, div_le_iff₀ hpos]
    exact h.luElimMaxNorm_le_two_pow_mul


/-- For any nonzero `(m + 1) × (m + 1)` real matrix `A` with `IsPartialPivotingLU A P L U`, the
growth factor `geppGrowthFactor A L U` attains `2 ^ m` if and only if the final pivot entry attains
`|U (Fin.last m) (Fin.last m)| = 2 ^ m * ‖A‖`. -/
theorem IsPartialPivotingLU.geppGrowthFactor_eq_two_pow_iff_last {m : ℕ}
    {A P L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (h : IsPartialPivotingLU A P L U)
    (hA : A ≠ 0) :
    geppGrowthFactor A L U = (2 : ℝ) ^ m ↔
      |U (Fin.last m) (Fin.last m)| = (2 : ℝ) ^ m * ‖A‖ := by
  have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  constructor
  · intro hg
    have hmax : luElimMaxNorm L U = (2 : ℝ) ^ m * ‖A‖ := by
      rw [geppGrowthFactor_def, div_eq_iff hpos.ne'] at hg
      exact hg
    refine le_antisymm ?_ ?_
    · simpa only [Fin.val_last] using h.abs_upper_apply_le (Fin.last m) (Fin.last m)
    · rcases m with _ | k
      · have hPA00 : (P * A) 0 0 = U 0 0 := by
          rw [h.eq_mul, Matrix.mul_apply, Fin.sum_univ_one, h.isUnitLowerTriangular.apply_diag 0,
            one_mul]
        have hnormPA : ‖P * A‖ ≤ |U (Fin.last 0) (Fin.last 0)| := by
          rw [Matrix.norm_le_iff (abs_nonneg _)]
          intro i j
          have hi : i = 0 := Fin.ext (by omega)
          have hj : j = 0 := Fin.ext (by omega)
          rw [hi, hj, hPA00, Real.norm_eq_abs]
          rfl
        simpa only [pow_zero, one_mul, h.norm_perm_mul] using hnormPA
      · let B : ℝ := max ((2 : ℝ) ^ k * ‖A‖) |U (Fin.last (k + 1)) (Fin.last (k + 1))|
        have hB_nonneg : 0 ≤ B := le_max_of_le_right (abs_nonneg _)
        have hsup_le : luElimMaxNorm L U ≤ B := by
          rw [luElimMaxNorm_def, Finset.sup'_le_iff]
          intro t _
          rw [Matrix.norm_le_iff hB_nonneg]
          intro i j
          rw [Real.norm_eq_abs]
          by_cases hmin : min t i.val ≤ k
          · have hpow : (2 : ℝ) ^ (min t i.val) ≤ (2 : ℝ) ^ k :=
              pow_le_pow_right₀ (by norm_num) hmin
            exact (h.abs_luElimStage_apply_le t i j).trans
              ((mul_le_mul_of_nonneg_right hpow hpos.le).trans (le_max_left _ _))
          · have hti : k + 1 ≤ min t i.val := Nat.succ_le_of_lt (lt_of_not_ge hmin)
            have ht_ge : k + 1 ≤ t := hti.trans (Nat.min_le_left t i.val)
            have hi_eq : i = Fin.last (k + 1) := by
              ext
              have hi_ge : k + 1 ≤ i.val := hti.trans (Nat.min_le_right t i.val)
              have := i.isLt
              rw [Fin.val_last]
              omega
            have hstage_eq : luElimStage L U t = U := by
              rcases eq_or_lt_of_le ht_ge with rfl | hlt
              · exact IsUnitLowerTriangular.luElimStage_pred h.isUnitLowerTriangular U
              · exact luElimStage_of_ge L U (Nat.succ_le_of_lt hlt)
            rw [hstage_eq, hi_eq]
            rcases lt_or_eq_of_le (Fin.le_last j) with hj_lt | rfl
            · have hU0 : U (Fin.last (k + 1)) j = 0 := h.isUpperTriangular hj_lt
              rw [hU0, abs_zero]
              exact hB_nonneg
            · exact le_max_right _ _
        rw [hmax] at hsup_le
        rcases le_max_iff.mp hsup_le with hbad | hgood
        · exfalso
          have hpow_lt : (2 : ℝ) ^ k < (2 : ℝ) ^ (k + 1) := by
            rw [pow_succ]
            linarith [pow_pos ( zero_lt_two : (0 : ℝ) < 2 ) k]
          linarith [mul_lt_mul_of_pos_right hpow_lt hpos]
        · exact hgood
  · intro hlast
    refine le_antisymm h.geppGrowthFactor_le_two_pow ?_
    rw [geppGrowthFactor_def, le_div_iff₀ hpos, ← hlast, ← Real.norm_eq_abs]
    exact (Matrix.norm_apply_le_norm U).trans (norm_upper_le_luElimMaxNorm L U)

/-- For any nonzero `(m + 1) × (m + 1)` real matrix `A` with `IsPartialPivotingLU A P L U`,
`geppGrowthFactor A L U = 2 ^ m` if and only if `‖U‖ / ‖A‖ = 2 ^ m`. -/
theorem IsPartialPivotingLU.geppGrowthFactor_eq_two_pow_iff_norm_upper {m : ℕ}
    {A P L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (h : IsPartialPivotingLU A P L U)
    (hA : A ≠ 0) :
    geppGrowthFactor A L U = (2 : ℝ) ^ m ↔ ‖U‖ / ‖A‖ = (2 : ℝ) ^ m := by
  have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  rw [h.geppGrowthFactor_eq_two_pow_iff_last hA]
  constructor
  · intro hlast
    rw [div_eq_iff hpos.ne']
    refine le_antisymm h.norm_upper_le_two_pow_mul ?_
    rw [← hlast, ← Real.norm_eq_abs]
    exact Matrix.norm_apply_le_norm U
  · intro hU
    rw [← h.geppGrowthFactor_eq_two_pow_iff_last hA]
    refine le_antisymm h.geppGrowthFactor_le_two_pow ?_
    rw [← hU]
    exact norm_upper_div_le_geppGrowthFactor A L U

end GrowthFactor

/-! ### 4. Higham squared (`Higham²`) matrices and the Higham–Higham characterization -/

section HighamCharacterization

/-- A square `(m + 1) × (m + 1)` real matrix `A` is a Higham squared (`Higham²`) matrix if `A` is
invertible, has elementwise maximum norm `1`, and achieves the maximal partial-pivoting growth
factor `2 ^ m`. -/
def IsHighamSqMatrix {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Prop :=
  IsUnit A ∧ ‖A‖ = 1 ∧ ∃ P L U, IsPartialPivotingLU A P L U ∧ geppGrowthFactor A L U = (2 : ℝ) ^ m

theorem isHighamSqMatrix_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    IsHighamSqMatrix A ↔
      IsUnit A ∧ ‖A‖ = 1 ∧
        ∃ P L U, IsPartialPivotingLU A P L U ∧ geppGrowthFactor A L U = (2 : ℝ) ^ m :=
  Iff.rfl

theorem IsHighamSqMatrix.isUnit {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (h : IsHighamSqMatrix A) : IsUnit A := h.1

theorem IsHighamSqMatrix.maxNorm_eq_one {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (h : IsHighamSqMatrix A) : ‖A‖ = 1 := h.2.1

theorem IsHighamSqMatrix.exists_isPartialPivotingLU {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (h : IsHighamSqMatrix A) :
    ∃ P L U, IsPartialPivotingLU A P L U ∧ geppGrowthFactor A L U = (2 : ℝ) ^ m := h.2.2

private theorem one_add_sum_two_pow_fin (k : ℕ) :
    1 + (∑ r : Fin k, (2 : ℝ) ^ r.val) = (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k' ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [← add_assoc, ih, pow_succ]
    ring

private theorem sum_filter_lt_two_pow {m : ℕ} (i : Fin (m + 1)) :
    1 + (∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r < i), (2 : ℝ) ^ r.val) =
      (2 : ℝ) ^ i.val := by
  have hsum :
      (∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r < i), (2 : ℝ) ^ r.val) =
        ∑ t : Fin i.val, (2 : ℝ) ^ t.val := by
    symm
    refine Finset.sum_bij (fun (t : Fin i.val) _ ↦ (⟨t.val, lt_trans t.isLt i.isLt⟩ : Fin (m + 1)))
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
      (fun t₁ _ t₂ _ h ↦ Fin.ext (Fin.mk.injEq _ _ _ _ |>.mp h))
      (fun r hr ↦ ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.eta r r.isLt⟩)
      (fun _ _ ↦ rfl)
  rw [hsum, one_add_sum_two_pow_fin]

private theorem eq_of_add_sum_eq_of_le {ι : Type*} {s : Finset ι} {a b : ℝ} {f g : ι → ℝ}
    (ha : a ≤ b) (hf : ∀ x ∈ s, f x ≤ g x) (heq : a + ∑ x ∈ s, f x = b + ∑ x ∈ s, g x) :
    a = b ∧ ∀ x ∈ s, f x = g x := by
  have hsum_le : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := Finset.sum_le_sum hf
  have hab : a = b := by linarith
  have hsum_eq : ∑ x ∈ s, f x = ∑ x ∈ s, g x := by linarith
  exact ⟨hab, (Finset.sum_eq_sum_iff_of_le hf).mp hsum_eq⟩

private theorem last_col_row_tight {m : ℕ} {B L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hLU : IsLUFactorization B L U) (hL_abs : ∀ i j : Fin (m + 1), j < i → |L i j| ≤ 1)
    (hB_norm : ‖B‖ ≤ 1) (hU_bd : ∀ r : Fin (m + 1), |U r (Fin.last m)| ≤ (2 : ℝ) ^ r.val)
    {i : Fin (m + 1)} (hUi : |U i (Fin.last m)| = (2 : ℝ) ^ i.val) :
    let s : ℝ := U i (Fin.last m) / (2 : ℝ) ^ i.val
    (s = 1 ∨ s = -1) ∧
      U i (Fin.last m) = s * (2 : ℝ) ^ i.val ∧
      B i (Fin.last m) = s ∧
      ∀ r : Fin (m + 1), r < i → -s * L i r * U r (Fin.last m) = (2 : ℝ) ^ r.val := by
  intro s
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ i.val := by positivity
  have hs_abs : |s| = 1 := by
    simp only [s, abs_div, hUi, abs_of_pos hpow_pos, div_self hpow_pos.ne']
  have hs_pm : s = 1 ∨ s = -1 := (abs_eq zero_le_one).mp hs_abs
  have hs_sq : s * s = 1 := by rcases hs_pm with h | h <;> simp [h]
  have hU_eq : U i (Fin.last m) = s * (2 : ℝ) ^ i.val := by
    simp only [s, div_mul_cancel₀ _ hpow_pos.ne']
  have hB_exp : B i (Fin.last m) = U i (Fin.last m) +
      ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r < i), L i r * U r (Fin.last m) := by
    rw [hLU.eq_mul, Matrix.mul_apply,
      ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun r : Fin (m + 1) ↦ r < i)]
    have hge : (∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ ¬r < i),
        L i r * U r (Fin.last m)) = U i (Fin.last m) := by
      rw [Finset.sum_eq_single i]
      · rw [hLU.isUnitLowerTriangular.apply_diag i, one_mul]
      · intro r hr hri
        have hir : i < r := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hr).2) hri.symm
        rw [hLU.isUnitLowerTriangular.apply_of_lt hir, zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩))
    rw [hge, add_comm]
  have hlin : s * B i (Fin.last m) +
      ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r < i), (-s * L i r * U r (Fin.last m)) =
      (2 : ℝ) ^ i.val := by
    have hsum_mul :
        (∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r < i),
          (-s * L i r * U r (Fin.last m))) =
        -s * ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r < i),
          L i r * U r (Fin.last m) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsU : s * U i (Fin.last m) = (2 : ℝ) ^ i.val := by
      rw [hU_eq, ← mul_assoc, hs_sq, one_mul]
    rw [hsum_mul, hB_exp]
    linear_combination hsU
  have ha_le : s * B i (Fin.last m) ≤ 1 := by
    have hB_abs : |B i (Fin.last m)| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (Matrix.norm_apply_le_norm B).trans hB_norm
    calc
      s * B i (Fin.last m) ≤ |s * B i (Fin.last m)| := le_abs_self _
      _ = |s| * |B i (Fin.last m)| := abs_mul _ _
      _ = |B i (Fin.last m)| := by rw [hs_abs, one_mul]
      _ ≤ 1 := hB_abs
  have hf_le : ∀ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r < i),
      -s * L i r * U r (Fin.last m) ≤ (2 : ℝ) ^ r.val := by
    intro r hr
    have hri : r < i := (Finset.mem_filter.mp hr).2
    calc
      -s * L i r * U r (Fin.last m) ≤ |-s * L i r * U r (Fin.last m)| := le_abs_self _
      _ = |s| * |L i r| * |U r (Fin.last m)| := by rw [abs_mul, abs_mul, abs_neg]
      _ = |L i r| * |U r (Fin.last m)| := by rw [hs_abs, one_mul]
      _ ≤ 1 * (2 : ℝ) ^ r.val :=
        mul_le_mul (hL_abs i r hri) (hU_bd r) (abs_nonneg _) zero_le_one
      _ = (2 : ℝ) ^ r.val := one_mul _
  rw [← sum_filter_lt_two_pow i] at hlin
  obtain ⟨hsB, hterms⟩ := eq_of_add_sum_eq_of_le ha_le hf_le hlin
  have hBi : B i (Fin.last m) = s := by
    calc
      B i (Fin.last m) = (s * s) * B i (Fin.last m) := by rw [hs_sq, one_mul]
      _ = s * (s * B i (Fin.last m)) := by ring
      _ = s := by rw [hsB, mul_one]
  exact ⟨hs_pm, hU_eq, hBi,
    fun r hri ↦ hterms r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hri⟩)⟩

/-- Higham–Higham characterization of maximum partial-pivoting growth (forward direction): if
`A ∈ GL_{m + 1}(ℝ)` with `‖A‖ = 1` has partial-pivoting LU factorization `(P, L, U)` achieving
growth factor `2 ^ m`, then there exist a `±1` sign-diagonal matrix `D` and an invertible
upper-triangular `m × m` matrix `U_hat` with `‖highamLower m * U_hat‖ ≤ 1`,
`‖1ᵀ * U_hat‖ ≤ 1`, and `D * P * A = highamSqMatrix U_hat`. -/
theorem IsPartialPivotingLU.exists_highamSqMatrix_of_growth_eq {m : ℕ}
    {A P L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hGEPP : IsPartialPivotingLU A P L U) (hA_unit : IsUnit A) (hA_norm : ‖A‖ = 1)
    (hg : geppGrowthFactor A L U = (2 : ℝ) ^ m) :
    ∃ (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (U_hat : Matrix (Fin m) (Fin m) ℝ),
      IsSignDiagonal D ∧ U_hat.IsUpperTriangular ∧ IsUnit U_hat ∧
        ‖highamLower m * U_hat‖ ≤ 1 ∧
        ‖(fun _ : Fin m ↦ (1 : ℝ)) ᵥ* U_hat‖ ≤ 1 ∧
        D * P * A = highamSqMatrix U_hat := by
  have hA_ne : A ≠ 0 := norm_pos_iff.mp (by rw [hA_norm]; exact zero_lt_one)
  have hB_norm : ‖P * A‖ ≤ 1 := by rw [hGEPP.norm_perm_mul, hA_norm]
  have hU_bd : ∀ r : Fin (m + 1), |U r (Fin.last m)| ≤ (2 : ℝ) ^ r.val := by
    intro r
    simpa only [hA_norm, mul_one] using hGEPP.abs_upper_apply_le r (Fin.last m)
  have hU_last : |U (Fin.last m) (Fin.last m)| = (2 : ℝ) ^ (Fin.last m).val := by
    have h := (hGEPP.geppGrowthFactor_eq_two_pow_iff_last hA_ne).mp hg
    simpa only [hA_norm, mul_one, Fin.val_last] using h
  obtain ⟨hs_last, _, _, hlast_terms⟩ :=
    last_col_row_tight hGEPP.isLUFactorization (fun _ _ ↦ hGEPP.abs_subdiag_le_one) hB_norm hU_bd
      hU_last
  have hU_all : ∀ i : Fin (m + 1), |U i (Fin.last m)| = (2 : ℝ) ^ i.val := by
    intro i
    rcases lt_or_eq_of_le (Fin.le_last i) with hi_lt | rfl
    · refine le_antisymm (hU_bd i) ?_
      have hterm := hlast_terms i hi_lt
      have hs_abs : |U (Fin.last m) (Fin.last m) / (2 : ℝ) ^ (Fin.last m).val| = 1 := by
        rcases hs_last with h | h <;> rw [h] <;> simp
      calc
        (2 : ℝ) ^ i.val = |-(U (Fin.last m) (Fin.last m) / (2 : ℝ) ^ (Fin.last m).val) *
            L (Fin.last m) i * U i (Fin.last m)| := by rw [hterm, abs_of_pos (by positivity)]
        _ = |L (Fin.last m) i| * |U i (Fin.last m)| := by
          rw [abs_mul, abs_mul, abs_neg, hs_abs, one_mul]
        _ ≤ 1 * |U i (Fin.last m)| :=
          mul_le_mul_of_nonneg_right (hGEPP.abs_subdiag_le_one hi_lt) (abs_nonneg _)
        _ = |U i (Fin.last m)| := one_mul _
    · exact hU_last
  let d : Fin (m + 1) → ℝ := fun i ↦ U i (Fin.last m) / (2 : ℝ) ^ i.val
  have hd_row := fun i : Fin (m + 1) ↦
    last_col_row_tight hGEPP.isLUFactorization (fun _ _ ↦ hGEPP.abs_subdiag_le_one) hB_norm hU_bd
      (hU_all i)
  have hd_pm : ∀ i : Fin (m + 1), d i = 1 ∨ d i = -1 := fun i ↦ (hd_row i).1
  have hd_sq : ∀ i : Fin (m + 1), d i * d i = 1 := by
    intro i
    rcases hd_pm i with h | h <;> simp [h]
  have hU_col : ∀ i : Fin (m + 1), U i (Fin.last m) = d i * (2 : ℝ) ^ i.val :=
    fun i ↦ (hd_row i).2.1
  have hL_entry : ∀ i j : Fin (m + 1), j < i → L i j = -d i * d j := by
    intro i j hji
    have hterm : -d i * L i j * U j (Fin.last m) = (2 : ℝ) ^ j.val := (hd_row i).2.2.2 j hji
    rw [hU_col j] at hterm
    have hpow_ne : ((2 : ℝ) ^ j.val) ≠ 0 := by positivity
    have hprod : -d i * L i j * d j = 1 :=
      mul_right_cancel₀ hpow_ne (by linear_combination hterm)
    calc
      L i j = (d i * d i) * L i j * (d j * d j) := by rw [hd_sq i, hd_sq j]; ring
      _ = (-d i * L i j * d j) * (-d i * d j) := by ring
      _ = -d i * d j := by rw [hprod, one_mul]
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal d
  have hD : IsSignDiagonal D := (isSignDiagonal_def D).mpr ⟨d, hd_pm, rfl⟩
  have hDLD : D * L * D = borderLower (highamLower m) (-1) := by
    rw [borderLower_highamLower_neg_one]
    ext i j
    simp only [D, diagonal_mul, mul_diagonal]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hGEPP.isUnitLowerTriangular.apply_of_lt hij, highamLower_apply_of_gt hij]
      ring
    · rw [hGEPP.isUnitLowerTriangular.apply_diag i, highamLower_apply_diag, mul_one, hd_sq i]
    · rw [hL_entry i j hji, highamLower_apply_of_lt hji]
      linear_combination -(hd_sq i * d j * d j) - hd_sq j
  let U_hat : Matrix (Fin m) (Fin m) ℝ := (D * U).submatrix Fin.castSucc Fin.castSucc
  have hDU : D * U = borderUpper U_hat (highamUpperCol m) ((2 : ℝ) ^ m) := by
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [D, diagonal_mul, borderUpper_last_last, hU_col (Fin.last m), Fin.val_last,
        ← mul_assoc, hd_sq (Fin.last m), one_mul]
    · have hU0 : U (Fin.last m) j'.castSucc = 0 :=
        hGEPP.isUpperTriangular (Fin.castSucc_lt_last j')
      simp only [D, diagonal_mul, borderUpper_last_castSucc, hU0, mul_zero]
    · simp only [D, diagonal_mul, borderUpper_castSucc_last, hU_col i'.castSucc,
        Fin.val_castSucc, highamUpperCol_apply, ← mul_assoc, hd_sq i'.castSucc, one_mul]
    · simp [U_hat]
  have hDPA : D * P * A = highamSqMatrix U_hat := by
    calc
      D * P * A = D * (P * A) := Matrix.mul_assoc D P A
      _ = D * (L * U) := by rw [hGEPP.eq_mul]
      _ = D * L * (D * D) * U := by rw [hD.mul_self_eq_one, Matrix.mul_one, Matrix.mul_assoc]
      _ = (D * L * D) * (D * U) := by simp only [Matrix.mul_assoc]
      _ = highamSqMatrix U_hat := by rw [hDLD, hDU, ← highamSqMatrix_def]
  have hU_hat_upper : U_hat.IsUpperTriangular := by
    intro i' j' hji
    simp only [U_hat, submatrix_apply, D, diagonal_mul]
    have hU0 : U i'.castSucc j'.castSucc = 0 :=
      hGEPP.isUpperTriangular (Fin.castSucc_lt_castSucc_iff.mpr hji)
    rw [hU0, mul_zero]
  have hU_hat_unit : IsUnit U_hat := by
    rw [← isUnit_highamSqMatrix_iff, ← hDPA]
    exact (hD.isUnit.mul hGEPP.isUnit_perm).mul hA_unit
  have hnorm_H : ‖highamSqMatrix U_hat‖ = 1 := by
    rw [← hDPA, Matrix.mul_assoc, hD.norm_mul, hGEPP.norm_perm_mul, hA_norm]
  have hLU_norm : ‖highamLower m * U_hat‖ ≤ 1 := by
    rw [Matrix.norm_le_iff zero_le_one]
    intro i' j'
    rw [← highamSqMatrix_castSucc_castSucc, ← hnorm_H]
    exact Matrix.norm_apply_le_norm (highamSqMatrix U_hat)
  have h1U_norm : ‖(fun _ : Fin m ↦ (1 : ℝ)) ᵥ* U_hat‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j'
    rw [← norm_neg, ← highamSqMatrix_last_castSucc, ← hnorm_H]
    exact Matrix.norm_apply_le_norm (highamSqMatrix U_hat)
  exact ⟨D, U_hat, hD, hU_hat_upper, hU_hat_unit, hLU_norm, h1U_norm, hDPA⟩

/-- Converse of the Higham–Higham characterization: if `D` is a `±1` sign-diagonal matrix, `σ` is a
permutation, `U_hat` is an invertible upper-triangular `m × m` matrix satisfying
`‖highamLower m * U_hat‖ ≤ 1` and `‖1ᵀ * U_hat‖ ≤ 1`, and `D * σ.permMatrix ℝ * A =
highamSqMatrix U_hat`, then `A` is invertible with `‖A‖ = 1` and admits a partial-pivoting LU
factorization `(σ.permMatrix ℝ, L, U)` achieving growth factor `2 ^ m`. -/
theorem IsSignDiagonal.isPartialPivotingLU_of_highamSqMatrix {m : ℕ}
    {D A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hD : IsSignDiagonal D)
    (σ : Equiv.Perm (Fin (m + 1))) {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hU_upper : U_hat.IsUpperTriangular) (hU_unit : IsUnit U_hat)
    (hLU_norm : ‖highamLower m * U_hat‖ ≤ 1)
    (h1U_norm : ‖(fun _ : Fin m ↦ (1 : ℝ)) ᵥ* U_hat‖ ≤ 1)
    (hEq : D * σ.permMatrix ℝ * A = highamSqMatrix U_hat) :
    IsUnit A ∧ ‖A‖ = 1 ∧
      IsPartialPivotingLU A (σ.permMatrix ℝ) (D * highamLower (m + 1) * D)
        (D * borderUpper U_hat (highamUpperCol m) ((2 : ℝ) ^ m)) ∧
      geppGrowthFactor A (D * highamLower (m + 1) * D)
        (D * borderUpper U_hat (highamUpperCol m) ((2 : ℝ) ^ m)) = (2 : ℝ) ^ m := by
  have hUnperm : (IsUnpermutedHighamSqMatrix (highamSqMatrix U_hat)) :=
    (highamSqMatrix_isUnpermutedHighamSqMatrix_iff U_hat).mpr
      ⟨hU_upper, hU_unit, hLU_norm, h1U_norm⟩
  have hPA : σ.permMatrix ℝ * A = D * highamSqMatrix U_hat := by
    calc
      σ.permMatrix ℝ * A = (D * D) * (σ.permMatrix ℝ * A) := by
        rw [hD.mul_self_eq_one, Matrix.one_mul]
      _ = D * (D * σ.permMatrix ℝ * A) := by simp only [Matrix.mul_assoc]
      _ = D * highamSqMatrix U_hat := by rw [hEq]
  have hA_eq : A = σ⁻¹.permMatrix ℝ * (D * highamSqMatrix U_hat) := by
    rw [← hPA, ← Matrix.mul_assoc, permMatrix_inv_mul_self, Matrix.one_mul]
  have hA_unit : IsUnit A := by
    rw [hA_eq]
    exact (isUnit_permMatrix σ⁻¹).mul (hD.isUnit.mul hUnperm.isUnit)
  have hA_norm : ‖A‖ = 1 := by
    rw [← norm_permMatrix_mul σ A, hPA, hD.norm_mul, hUnperm.maxNorm_eq_one]
  obtain ⟨d, hd_pm, rfl⟩ := (isSignDiagonal_def D).mp hD
  have hd_sq : ∀ i : Fin (m + 1), d i * d i = 1 := by
    intro i
    rcases hd_pm i with h | h <;> simp [h]
  have hd_abs : ∀ i : Fin (m + 1), |d i| = 1 := by
    intro i
    rcases hd_pm i with h | h <;> simp [h]
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := diagonal d * highamLower (m + 1) * diagonal d
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    diagonal d * borderUpper U_hat (highamUpperCol m) ((2 : ℝ) ^ m)
  have hGEPP : IsPartialPivotingLU A (σ.permMatrix ℝ) L U := by
    refine ⟨⟨σ, rfl⟩, ?_, ?_⟩
    · rw [isLUFactorization_def]
      refine ⟨?_, ?_, ?_⟩
      · rw [isUnitLowerTriangular_def]
        refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
        · change (diagonal d * highamLower (m + 1) * diagonal d) i j = 0
          rw [mul_diagonal, diagonal_mul, highamLower_apply_of_gt (show i < j from hij),
            mul_zero, zero_mul]
        · change (diagonal d * highamLower (m + 1) * diagonal d) i i = 1
          rw [mul_diagonal, diagonal_mul, highamLower_apply_diag, mul_one, hd_sq i]
      · intro i j hji
        simp only [U, diagonal_mul,
          (IsUpperTriangular.borderUpper hU_upper (highamUpperCol m) ((2 : ℝ) ^ m)) hji, mul_zero]
      · calc
          σ.permMatrix ℝ * A = diagonal d * highamSqMatrix U_hat := hPA
          _ = diagonal d * (highamLower (m + 1) *
              borderUpper U_hat (highamUpperCol m) ((2 : ℝ) ^ m)) := by
            rw [highamSqMatrix_def, borderLower_highamLower_neg_one]
          _ = diagonal d * highamLower (m + 1) * (diagonal d * diagonal d) *
              borderUpper U_hat (highamUpperCol m) ((2 : ℝ) ^ m) := by
            rw [hD.mul_self_eq_one, Matrix.mul_one, Matrix.mul_assoc]
          _ = L * U := by simp only [L, U, Matrix.mul_assoc]
    · intro i j hji
      simp only [L, diagonal_mul, mul_diagonal, highamLower_apply_of_lt hji, abs_mul, abs_neg,
        abs_one, hd_abs i, hd_abs j, mul_one, le_rfl]
  have hA_ne : A ≠ 0 := norm_pos_iff.mp (by rw [hA_norm]; exact zero_lt_one)
  have hg : geppGrowthFactor A L U = (2 : ℝ) ^ m := by
    rw [hGEPP.geppGrowthFactor_eq_two_pow_iff_last hA_ne, hA_norm, mul_one]
    simp only [U, diagonal_mul, borderUpper_last_last, abs_mul, hd_abs (Fin.last m), one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  exact ⟨hA_unit, hA_norm, hGEPP, hg⟩

/-- Complete equivalence characterization of Higham squared (`Higham²`) matrices: `A` is a Higham
squared matrix if and only if `D * σ.permMatrix ℝ * A` is an unpermuted Higham squared matrix for
some `±1` sign-diagonal matrix `D` and permutation `σ`. -/
theorem isHighamSqMatrix_iff_exists_signDiagonal_perm {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    IsHighamSqMatrix A ↔
      ∃ (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (σ : Equiv.Perm (Fin (m + 1))),
        IsSignDiagonal D ∧ (IsUnpermutedHighamSqMatrix (D * σ.permMatrix ℝ * A)) := by
  constructor
  · rintro ⟨hA_unit, hA_norm, P, L, U, hGEPP, hg⟩
    obtain ⟨σ, rfl⟩ := hGEPP.exists_perm
    obtain ⟨D, U_hat, hD, hU_upper, hU_unit, hLU_norm, h1U_norm, hDPA⟩ :=
      hGEPP.exists_highamSqMatrix_of_growth_eq hA_unit hA_norm hg
    refine ⟨D, σ, hD, ?_⟩
    rw [hDPA, highamSqMatrix_isUnpermutedHighamSqMatrix_iff]
    exact ⟨hU_upper, hU_unit, hLU_norm, h1U_norm⟩
  · rintro ⟨D, σ, hD, hUnperm⟩
    obtain ⟨U_hat, hU_upper, hU_unit, hLU_norm, h1U_norm, hEq⟩ :=
      (isUnpermutedHighamSqMatrix_def _).mp hUnperm
    obtain ⟨hA_unit, hA_norm, hGEPP, hg⟩ :=
      hD.isPartialPivotingLU_of_highamSqMatrix σ hU_upper hU_unit hLU_norm h1U_norm hEq
    exact ⟨hA_unit, hA_norm, _, _, _, hGEPP, hg⟩

/-! ### 5. Unpermuted Higham squared matrices (`P = D = 1`) and Wilkinson's matrix -/

private theorem isSignDiagonal_one (n : ℕ) : (IsSignDiagonal (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  (isSignDiagonal_def _).mpr ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, diagonal_one.symm⟩

/-- For an unpermuted Higham squared matrix `highamSqMatrix U_hat`, Gaussian elimination with
partial pivoting requires no row swaps (`P = 1`), producing factors `(highamLower (m + 1),
borderUpper U_hat (highamUpperCol m) (2 ^ m))`. -/
theorem IsUnpermutedHighamSqMatrix.isPartialPivotingLU_one {m : ℕ}
    {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hA : (IsUnpermutedHighamSqMatrix (highamSqMatrix U_hat))) :
    (IsPartialPivotingLU (highamSqMatrix U_hat)) 1 (highamLower (m + 1))
      (borderUpper U_hat (highamUpperCol m) ((2 : ℝ) ^ m)) := by
  obtain ⟨hU_upper, hU_unit, hLU_norm, h1U_norm⟩ :=
    (highamSqMatrix_isUnpermutedHighamSqMatrix_iff U_hat).mp hA
  have hconv := (isSignDiagonal_one (m + 1)).isPartialPivotingLU_of_highamSqMatrix
    (A := highamSqMatrix U_hat) 1 hU_upper hU_unit hLU_norm h1U_norm
    (by simp only [permMatrix_one, Matrix.one_mul])
  simpa only [permMatrix_one, Matrix.one_mul, Matrix.mul_one] using hconv.2.2.1

/-- Every unpermuted Higham squared matrix `highamSqMatrix U_hat` achieves partial-pivoting growth
factor `2 ^ m` with `P = 1`. -/
theorem IsUnpermutedHighamSqMatrix.geppGrowthFactor_eq_two_pow {m : ℕ}
    {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hA : (IsUnpermutedHighamSqMatrix (highamSqMatrix U_hat))) :
    geppGrowthFactor (highamSqMatrix U_hat) (highamLower (m + 1))
      (borderUpper U_hat (highamUpperCol m) ((2 : ℝ) ^ m)) = (2 : ℝ) ^ m := by
  obtain ⟨hU_upper, hU_unit, hLU_norm, h1U_norm⟩ :=
    (highamSqMatrix_isUnpermutedHighamSqMatrix_iff U_hat).mp hA
  have hconv := (isSignDiagonal_one (m + 1)).isPartialPivotingLU_of_highamSqMatrix
    (A := highamSqMatrix U_hat) 1 hU_upper hU_unit hLU_norm h1U_norm
    (by simp only [permMatrix_one, Matrix.one_mul])
  simpa only [Matrix.one_mul, Matrix.mul_one] using hconv.2.2.2

/-- Every unpermuted Higham squared matrix is a Higham squared (`Higham²`) matrix. -/
theorem IsUnpermutedHighamSqMatrix.isHighamSqMatrix {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsUnpermutedHighamSqMatrix A) :
    IsHighamSqMatrix A := by
  rw [isHighamSqMatrix_iff_exists_signDiagonal_perm]
  refine ⟨1, 1, isSignDiagonal_one (m + 1), ?_⟩
  simpa only [permMatrix_one, Matrix.one_mul] using hA

/-- An `(m + 1) × (m + 1)` matrix `A` is an unpermuted Higham squared matrix if and only if `A` is
a Higham squared matrix of the block form `highamSqMatrix U_hat` with `U_hat` invertible and upper
triangular. -/
theorem isUnpermutedHighamSqMatrix_iff_isHighamSqMatrix {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    IsUnpermutedHighamSqMatrix A ↔
      IsHighamSqMatrix A ∧
        ∃ U_hat : Matrix (Fin m) (Fin m) ℝ,
          U_hat.IsUpperTriangular ∧ IsUnit U_hat ∧ A = highamSqMatrix U_hat := by
  constructor
  · intro hA
    obtain ⟨U_hat, hU_upper, hU_unit, _, _, rfl⟩ := (isUnpermutedHighamSqMatrix_def A).mp hA
    exact ⟨hA.isHighamSqMatrix, U_hat, hU_upper, hU_unit, rfl⟩
  · rintro ⟨hH, U_hat, hU_upper, hU_unit, rfl⟩
    have hnorm : ‖highamSqMatrix U_hat‖ = 1 := hH.maxNorm_eq_one
    rw [highamSqMatrix_isUnpermutedHighamSqMatrix_iff]
    refine ⟨hU_upper, hU_unit, ?_, ?_⟩
    · rw [Matrix.norm_le_iff zero_le_one]
      intro i' j'
      rw [← highamSqMatrix_castSucc_castSucc, ← hnorm]
      exact Matrix.norm_apply_le_norm (highamSqMatrix U_hat)
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j'
      rw [← norm_neg, ← highamSqMatrix_last_castSucc, ← hnorm]
      exact Matrix.norm_apply_le_norm (highamSqMatrix U_hat)

/-- Intrinsic GEPP characterization of the `P = D = 1` Higham squared class: `A` is an unpermuted
Higham squared matrix if and only if `A` is invertible with `‖A‖ = 1`, has all-ones last column
(`D = 1`), and achieves partial-pivoting growth factor `2 ^ m` with trivial permutation `P = 1`. -/
theorem isUnpermutedHighamSqMatrix_iff_isPartialPivotingLU_one {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    IsUnpermutedHighamSqMatrix A ↔
      IsUnit A ∧ ‖A‖ = 1 ∧ (∀ i : Fin (m + 1), A i (Fin.last m) = 1) ∧
        ∃ L U, IsPartialPivotingLU A 1 L U ∧ geppGrowthFactor A L U = (2 : ℝ) ^ m := by
  constructor
  · intro hA
    have hA' := hA
    obtain ⟨U_hat, _, _, _, _, rfl⟩ := (isUnpermutedHighamSqMatrix_def A).mp hA
    exact ⟨hA'.isUnit, hA'.maxNorm_eq_one, highamSqMatrix_apply_last U_hat, _, _,
      hA'.isPartialPivotingLU_one, hA'.geppGrowthFactor_eq_two_pow⟩
  · rintro ⟨hA_unit, hA_norm, hlast_one, L, U, hGEPP, hg⟩
    obtain ⟨D, U_hat, hD, hU_upper, hU_unit, hLU_norm, h1U_norm, hD1A⟩ :=
      hGEPP.exists_highamSqMatrix_of_growth_eq hA_unit hA_norm hg
    rw [Matrix.mul_one] at hD1A
    obtain ⟨d, _, rfl⟩ := (isSignDiagonal_def D).mp hD
    have hd_one : d = fun _ ↦ 1 := by
      ext i
      have hentry := congrFun (congrFun hD1A i) (Fin.last m)
      rw [diagonal_mul, hlast_one i, mul_one, highamSqMatrix_apply_last] at hentry
      exact hentry
    rw [hd_one, diagonal_one, Matrix.one_mul] at hD1A
    rw [hD1A, highamSqMatrix_isUnpermutedHighamSqMatrix_iff]
    exact ⟨hU_upper, hU_unit, hLU_norm, h1U_norm⟩

/-- Wilkinson's `n × n` growth matrix is invertible for every `n`. -/
theorem isUnit_wilkinsonGrowthMatrix (n : ℕ) : IsUnit (wilkinsonGrowthMatrix n) := by
  rcases n with _ | m
  · rw [isUnit_iff_isUnit_det, det_fin_zero]
    exact isUnit_one
  · exact (isUnpermutedHighamSqMatrix_wilkinsonGrowthMatrix m).isUnit

/-- Wilkinson's `(m + 1) × (m + 1)` growth matrix has elementwise maximum norm `1`. -/
theorem maxNorm_wilkinsonGrowthMatrix_succ (m : ℕ) :
    ‖wilkinsonGrowthMatrix (m + 1)‖ = 1 :=
  (isUnpermutedHighamSqMatrix_wilkinsonGrowthMatrix m).maxNorm_eq_one

/-- Wilkinson's `(m + 1) × (m + 1)` growth matrix has partial-pivoting LU factorization
`(1, highamLower (m + 1), borderUpper 1 (highamUpperCol m) (2 ^ m))`. -/
theorem isPartialPivotingLU_wilkinsonGrowthMatrix (m : ℕ) :
    (IsPartialPivotingLU (wilkinsonGrowthMatrix (m + 1))) 1 (highamLower (m + 1))
      (borderUpper 1 (highamUpperCol m) ((2 : ℝ) ^ m)) := by
  have h := isUnpermutedHighamSqMatrix_wilkinsonGrowthMatrix m
  rw [wilkinsonGrowthMatrix_succ_eq_highamSqMatrix_one] at h ⊢
  exact h.isPartialPivotingLU_one

/-- Wilkinson's `(m + 1) × (m + 1)` growth matrix attains the maximal partial-pivoting growth
factor `2 ^ m`. -/
theorem geppGrowthFactor_wilkinsonGrowthMatrix (m : ℕ) :
    geppGrowthFactor (wilkinsonGrowthMatrix (m + 1)) (highamLower (m + 1))
      (borderUpper 1 (highamUpperCol m) ((2 : ℝ) ^ m)) = (2 : ℝ) ^ m := by
  have h := isUnpermutedHighamSqMatrix_wilkinsonGrowthMatrix m
  rw [wilkinsonGrowthMatrix_succ_eq_highamSqMatrix_one] at h ⊢
  exact h.geppGrowthFactor_eq_two_pow

/-- Wilkinson's `(m + 1) × (m + 1)` growth matrix is a Higham squared (`Higham²`) matrix. -/
theorem isHighamSqMatrix_wilkinsonGrowthMatrix (m : ℕ) :
    (IsHighamSqMatrix (wilkinsonGrowthMatrix (m + 1))) :=
  (isUnpermutedHighamSqMatrix_wilkinsonGrowthMatrix m).isHighamSqMatrix

end HighamCharacterization

end Papers.arxiv_2406_00737
