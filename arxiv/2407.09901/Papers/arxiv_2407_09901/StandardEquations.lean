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

public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.LinearAlgebra.Matrix.CompanionRegular
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs

import PaperLib.Analysis.Matrix.ContinuousLyapunov
import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import PaperLib.Optimization.Control.DiscreteLyapunov.SpectralSolvability
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Preliminaries: Standard Matrix Classes and Discrete Lyapunov Equations

This module formalizes Section 2 (`Preliminaries`, Table 1, Definitions 2.1--2.4, Lemma 2.1, and
Propositions 2.1--2.2) and Appendix A of `arXiv:2407.09901`:

- Standard basis vectors `stdBasisCol` (`\mathbf{e}_l`), `stdLastRow` (`\boldsymbol{\beta}_l`),
  and elementary diagonal projections `diagUnit` (`\amalg_{l, j}`).
- Discrete and continuous Lyapunov operators `discreteLyapunovOp` (`\Im_d`) and
  `continuousLyapunovOp` (`\Im_c`), bridged to `Matrix.steinLinearMap` and `Matrix.lyapunovMap`.
- Contracting invertible matrix class `IsContractingInvertible` (`\overline{\mathbf{CM}}(l)`),
  proven equivalent to `IsUnit A ∧ A.IsSchurStable`.
- Standard `CM` matrices `standardCM` / `IsStandardCM` (`\mathscr{T}(l)`), standard
  `\mathbb{L}_0`-algebraic equations `IsStandardL0Eq`, upper `CM`-Hessenberg matrices
  `IsUpperCMHessenberg` (`\mathcal{U}_{cm}(l)`), and the contraction-related matrix
  `contractionRelatedMatrix` (`\mathscr{G}_{c, A}`, `(2.1)`).
- Barraud's spectral solvability lemma (`lemma2_1_barraud_general`, `lemma2_1_barraud_symm`),
  unique positive-definite Toeplitz solution of the standard `\mathbb{L}_0` equation
  (`prop2_1_standardL0`), and similarity reduction of upper `CM`-Hessenberg matrices to standard
  `CM` form (`prop2_2_upperCMHessenberg`).

## Source correspondence

- `SPSD_approximation_II.tex`:
  - Table 1: `stdBasisCol`, `stdLastRow`, `diagUnit`, `discreteLyapunovOp`,
    `continuousLyapunovOp`, `IsContractingInvertible`.
  - Definition 2.1: `IsStandardL0Eq`.
  - Definition 2.2: `standardCM`, `IsStandardCM`.
  - Definition 2.3: `IsUpperCMHessenberg`.
  - Definition 2.4 (, Eq. `(2.1)`): `contractionRelatedMatrix`.
  - Lemma 2.1: `lemma2_1_barraud_general`, `lemma2_1_barraud_symm`.
  - Proposition 2.1 (, Eqs. `(2.2)`--`(2.3)`): `prop2_1_standardL0`.
  - Proposition 2.2 (, Appendix A `(a.8)`--`(a.11)`): `upperCMTransform`,
    `prop2_2_upperCMHessenberg`.

## Formalization Notes

- Lemma 2.1 omits the hypothesis `C.IsSymm`, which is necessary and sufficient for
  symmetry of the unique solution `B` (`lemma2_1_barraud_general` and `lemma2_1_barraud_symm`).
- Definition 2.4 illustrative display omits `+ a_l` in the `(l, 2)` entry; Eq.
  `(2.1)` itself is exact and formalized in `contractionRelatedMatrix`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2407_09901

/-! ### 1. Basis Vectors, Projections, and Lyapunov Operators -/

section BasisAndLyapunov

/-- First standard column basis vector `(1, 0, ..., 0)ᵀ : Fin l → ℝ` (`\mathbf{e}_l`). -/
def stdBasisCol (l : ℕ) : Fin l → ℝ :=
  fun i ↦ if i.val = 0 then 1 else 0

theorem stdBasisCol_def (l : ℕ) :
    stdBasisCol l = fun i : Fin l ↦ if i.val = 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem stdBasisCol_apply (l : ℕ) (i : Fin l) :
    stdBasisCol l i = if i.val = 0 then 1 else 0 := by rfl

/-- Last standard row basis vector `(0, ..., 0, 1) : Fin l → ℝ` (`\boldsymbol{\beta}_l`). -/
def stdLastRow (l : ℕ) : Fin l → ℝ :=
  fun i ↦ if i.val + 1 = l then 1 else 0

theorem stdLastRow_def (l : ℕ) :
    stdLastRow l = fun i : Fin l ↦ if i.val + 1 = l then 1 else 0 := by rfl

@[simp, grind =]
theorem stdLastRow_apply (l : ℕ) (i : Fin l) :
    stdLastRow l i = if i.val + 1 = l then 1 else 0 := by rfl

/-- Elementary diagonal unit projection matrix `\amalg_{l, j}` with `1` at `(j, j)` and `0`
elsewhere. -/
def diagUnit (l : ℕ) (j : Fin l) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun r c ↦ if r = j ∧ c = j then 1 else 0

theorem diagUnit_def (l : ℕ) (j : Fin l) :
    diagUnit l j = Matrix.of fun r c : Fin l ↦ if r = j ∧ c = j then 1 else 0 := by rfl

@[simp, grind =]
theorem diagUnit_apply (l : ℕ) (j r c : Fin l) :
    diagUnit l j r c = if r = j ∧ c = j then 1 else 0 := by rfl

theorem isSymm_diagUnit (l : ℕ) (j : Fin l) : (diagUnit l j).IsSymm := by
  ext r c
  simp only [Matrix.transpose_apply, diagUnit_apply, and_comm]

theorem posSemidef_diagUnit (l : ℕ) (j : Fin l) : (diagUnit l j).PosSemidef := by
  have hH : (diagUnit l j).IsHermitian :=
    (Matrix.conjTranspose_eq_transpose_of_trivial _).trans (isSymm_diagUnit l j)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH ?_
  intro x
  simp only [star_trivial, dotProduct, Matrix.mulVec, diagUnit_apply]
  have hsum :
      (∑ r : Fin l, x r * ∑ c : Fin l, (if r = j ∧ c = j then (1 : ℝ) else 0) * x c) =
        x j * x j := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j] <;> simp +contextual
    · intro r _ hr
      have h0 : (∑ c : Fin l, (if r = j ∧ c = j then (1 : ℝ) else 0) * x c) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by simp [hr]
      rw [h0, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hsum]
  exact mul_self_nonneg (x j)

theorem sum_diagUnit_eq_one (l : ℕ) : (∑ j : Fin l, diagUnit l j) = 1 := by
  ext r c
  simp only [Matrix.sum_apply, diagUnit_apply, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp only [hrc, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : r = j ∧ c = j
      · exact absurd (hj.1.trans hj.2.symm) hrc
      · simp [hj]

/-- Discrete-time Lyapunov operator `\Im_d(B, A, C) = A * B * Aᵀ - B + C`. -/
def discreteLyapunovOp {n : Type*} [Fintype n] (B A C : Matrix n n ℝ) : Matrix n n ℝ :=
  A * B * Aᵀ - B + C

theorem discreteLyapunovOp_def {n : Type*} [Fintype n] (B A C : Matrix n n ℝ) :
    discreteLyapunovOp B A C = A * B * Aᵀ - B + C := by rfl

@[simp, grind =]
theorem discreteLyapunovOp_apply {n : Type*} [Fintype n] (B A C : Matrix n n ℝ) (i j : n) :
    discreteLyapunovOp B A C i j = (A * B * Aᵀ - B + C) i j := by rfl

theorem discreteLyapunovOp_eq_zero_iff {n : Type*} [Fintype n]
    (B A C : Matrix n n ℝ) :
    discreteLyapunovOp B A C = 0 ↔ Matrix.steinLinearMap Aᵀ B = C := by
  rw [discreteLyapunovOp_def, Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
  constructor
  · intro h
    rw [← sub_eq_zero]
    calc B - A * B * Aᵀ - C = -(A * B * Aᵀ - B + C) := by abel
      _ = 0 := by rw [h, neg_zero]
  · intro h
    rw [← h]; abel

theorem discreteLyapunovOp_add {n : Type*} [Fintype n] (B₁ B₂ A C₁ C₂ : Matrix n n ℝ) :
    discreteLyapunovOp (B₁ + B₂) A (C₁ + C₂) =
      discreteLyapunovOp B₁ A C₁ + discreteLyapunovOp B₂ A C₂ := by
  simp only [discreteLyapunovOp_def, Matrix.mul_add, Matrix.add_mul]
  abel

theorem discreteLyapunovOp_smul {n : Type*} [Fintype n] (r : ℝ) (B A C : Matrix n n ℝ) :
    discreteLyapunovOp (r • B) A (r • C) = r • discreteLyapunovOp B A C := by
  simp only [discreteLyapunovOp_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add]

/-- Congruence identity for `discreteLyapunovOp` under invertible similarity `M`. -/
theorem discreteLyapunovOp_conj {n : Type*} [Fintype n] [DecidableEq n]
    {M B A C : Matrix n n ℝ} (hM : IsUnit M) :
    M * discreteLyapunovOp B A C * Mᵀ =
      discreteLyapunovOp (M * B * Mᵀ) (M * A * M⁻¹) (M * C * Mᵀ) := by
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMinv_l : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hMdet
  have hMtdet : IsUnit Mᵀ.det := by simpa using hMdet
  have hMt_r : Mᵀ * Mᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Mᵀ hMtdet
  simp only [discreteLyapunovOp_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  have hterm : M * (A * B * Aᵀ) * Mᵀ =
      M * A * M⁻¹ * (M * B * Mᵀ) * (Mᵀ⁻¹ * (Aᵀ * Mᵀ)) := by
    calc M * (A * B * Aᵀ) * Mᵀ
        = (M * A) * (1 * (B * 1)) * (Aᵀ * Mᵀ) := by simp [Matrix.mul_assoc]
      _ = (M * A) * ((M⁻¹ * M) * (B * (Mᵀ * Mᵀ⁻¹))) * (Aᵀ * Mᵀ) := by rw [hMinv_l, hMt_r]
      _ = M * A * M⁻¹ * (M * B * Mᵀ) * (Mᵀ⁻¹ * (Aᵀ * Mᵀ)) := by simp only [Matrix.mul_assoc]
  rw [hterm]

/-- Continuous-time Lyapunov operator `\Im_c(S, A, Q) = S * Aᵀ + A * S + Q`. -/
def continuousLyapunovOp {n : Type*} [Fintype n] (S A Q : Matrix n n ℝ) : Matrix n n ℝ :=
  S * Aᵀ + A * S + Q

theorem continuousLyapunovOp_def {n : Type*} [Fintype n] (S A Q : Matrix n n ℝ) :
    continuousLyapunovOp S A Q = S * Aᵀ + A * S + Q := by rfl

@[simp, grind =]
theorem continuousLyapunovOp_apply {n : Type*} [Fintype n] (S A Q : Matrix n n ℝ) (i j : n) :
    continuousLyapunovOp S A Q i j = (S * Aᵀ + A * S + Q) i j := by rfl

end BasisAndLyapunov

/-! ### 2. Matrix Classes (`\overline{CM}(l)`, `\mathscr{T}(l)`, `\mathcal{U}_{cm}(l)`) -/

section MatrixClasses

private lemma aeval_charpoly_eq_zero_iff_mem_spectrum
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (μ : ℂ) :
    Polynomial.aeval μ A.charpoly = 0 ↔ μ ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
  have hchar : (A.map Complex.ofRealHom).charpoly = A.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map A Complex.ofRealHom
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  change Polynomial.eval μ (A.charpoly.map Complex.ofRealHom) = 0 ↔
    μ ∈ spectrum ℂ (A.map Complex.ofRealHom)
  rw [← hchar, Matrix.eval_charpoly, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hsc : Matrix.scalar n μ = μ • (1 : Matrix n n ℂ) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
  rw [hsc]

private lemma isUnit_iff_zero_not_mem_spectrum
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    IsUnit A ↔ (0 : ℂ) ∉ spectrum ℂ (A.map Complex.ofRealHom) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, IsUnit.neg_iff,
    Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, not_not]
  have hdet : (A.map Complex.ofRealHom).det = (A.det : ℂ) :=
    (Complex.ofRealHom.map_det A).symm
  rw [hdet, isUnit_iff_ne_zero, isUnit_iff_ne_zero, Complex.ofReal_ne_zero]

/-- Contracting invertible matrix class `\overline{\mathbf{CM}}(n)`: every complex eigenvalue
`μ` of `A` satisfies `0 < ‖μ‖ < 1`. -/
def IsContractingInvertible {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : Prop :=
  ∀ μ : ℂ, Polynomial.aeval μ A.charpoly = 0 → 0 < ‖μ‖ ∧ ‖μ‖ < 1

theorem isContractingInvertible_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    IsContractingInvertible A =
      (∀ μ : ℂ, Polynomial.aeval μ A.charpoly = 0 → 0 < ‖μ‖ ∧ ‖μ‖ < 1) := by rfl

@[grind =]
theorem isContractingInvertible_iff {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} :
    IsContractingInvertible A ↔
      ∀ μ : ℂ, Polynomial.aeval μ A.charpoly = 0 → 0 < ‖μ‖ ∧ ‖μ‖ < 1 := by exact Iff.rfl

theorem isContractingInvertible_iff_isUnit_and_isSchurStable
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} :
    IsContractingInvertible A ↔ IsUnit A ∧ A.IsSchurStable := by
  simp only [isContractingInvertible_iff, aeval_charpoly_eq_zero_iff_mem_spectrum,
    isUnit_iff_zero_not_mem_spectrum, Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  constructor
  · intro h
    refine ⟨fun h0 ↦ lt_irrefl (0 : ℝ) (by simpa using (h 0 h0).1), fun μ hμ ↦ (h μ hμ).2⟩
  · intro ⟨h0, hschur⟩ μ hμ
    refine ⟨norm_pos_iff.mpr fun hμ0 ↦ h0 (hμ0 ▸ hμ), hschur μ hμ⟩

theorem IsContractingInvertible.isUnit
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsContractingInvertible A) : IsUnit A :=
  (isContractingInvertible_iff_isUnit_and_isSchurStable.mp hA).1

theorem IsContractingInvertible.isSchurStable
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsContractingInvertible A) : A.IsSchurStable :=
  (isContractingInvertible_iff_isUnit_and_isSchurStable.mp hA).2

theorem IsContractingInvertible.conj
    {n : Type*} [Fintype n] [DecidableEq n] {M A : Matrix n n ℝ}
    (hM : IsUnit M) (hA : IsContractingInvertible A) :
    IsContractingInvertible (M * A * M⁻¹) := by
  rw [isContractingInvertible_iff] at hA ⊢
  intro μ hμ
  have hsim : (M * A * M⁻¹).charpoly = A.charpoly := by
    have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
    refine Matrix.charpoly_eq_of_mul_eq_mul (isUnit_iff_ne_zero.mp hMdet) ?_
    calc (M * A * M⁻¹) * M = M * A * (M⁻¹ * M) := by simp only [Matrix.mul_assoc]
      _ = M * A * 1 := by rw [Matrix.nonsing_inv_mul M hMdet]
      _ = M * A := Matrix.mul_one _
  rw [hsim] at hμ
  exact hA μ hμ

theorem IsContractingInvertible.reindex
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) {A : Matrix m m ℝ} (hA : IsContractingInvertible A) :
    IsContractingInvertible (Matrix.reindex e e A) := by
  rw [isContractingInvertible_iff] at hA ⊢
  intro μ hμ
  rw [Matrix.charpoly_reindex] at hμ
  exact hA μ hμ

/-- Block-upper-triangular descent of `\overline{\mathbf{CM}}(n)` to both diagonal blocks. -/
theorem IsContractingInvertible.blockUpper
    {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {A₁₁ : Matrix n₁ n₁ ℝ} {A₁₂ : Matrix n₁ n₂ ℝ} {A₂₂ : Matrix n₂ n₂ ℝ}
    (hA : IsContractingInvertible (Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂)) :
    IsContractingInvertible A₁₁ ∧ IsContractingInvertible A₂₂ := by
  rw [isContractingInvertible_iff] at hA
  have hchar : (Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂).charpoly =
      A₁₁.charpoly * A₂₂.charpoly := Matrix.charpoly_fromBlocks_zero₂₁ A₁₁ A₁₂ A₂₂
  constructor
  · rw [isContractingInvertible_iff]
    intro μ hμ
    apply hA μ
    rw [hchar, map_mul, hμ, zero_mul]
  · rw [isContractingInvertible_iff]
    intro μ hμ
    apply hA μ
    rw [hchar, map_mul, hμ, mul_zero]

/-- Companion matrix in Definition 2.2 with top row `-c` and `1` on the subdiagonal. -/
def standardCM {l : ℕ} (c : Fin l → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i j ↦ if i.val = 0 then -c j else if i.val = j.val + 1 then 1 else 0

theorem standardCM_def {l : ℕ} (c : Fin l → ℝ) :
    standardCM c = Matrix.of
      (fun i j : Fin l ↦ if i.val = 0 then -c j else if i.val = j.val + 1 then 1 else 0) := by rfl

@[simp, grind =]
theorem standardCM_apply {l : ℕ} (c : Fin l → ℝ) (i j : Fin l) :
    standardCM c i j = if i.val = 0 then -c j else if i.val = j.val + 1 then 1 else 0 := by rfl

theorem standardCM_eq_reindex_kostantCompanion {l : ℕ} (c : Fin l → ℝ) :
    standardCM c = Matrix.reindex Fin.revPerm Fin.revPerm (Matrix.kostantCompanion c) := by
  ext i j
  rw [standardCM_apply, Matrix.reindex_apply]
  change (if i.val = 0 then -c j else if i.val = j.val + 1 then 1 else 0) =
    Matrix.kostantCompanion c i.rev j.rev
  simp only [Matrix.kostantCompanion_apply, Fin.val_rev, Fin.rev_rev]
  split_ifs <;> first | rfl | (exfalso; have := i.isLt; have := j.isLt; omega)

theorem charpoly_standardCM {l : ℕ} (c : Fin l → ℝ) :
    (standardCM c).charpoly =
      Polynomial.X ^ l + ∑ j : Fin l, Polynomial.C (c j) * Polynomial.X ^ (l - 1 - j.val) := by
  rw [standardCM_eq_reindex_kostantCompanion, Matrix.charpoly_reindex,
    Matrix.charpoly_kostantCompanion]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm
    (fun j : Fin l ↦ Polynomial.C (c (Fin.rev j)) * Polynomial.X ^ j.val)
    (fun j : Fin l ↦ Polynomial.C (c j) * Polynomial.X ^ (l - 1 - j.val))
    fun j ↦ by
      change Polynomial.C (c (Fin.rev j)) * Polynomial.X ^ j.val =
        Polynomial.C (c (Fin.rev j)) * Polynomial.X ^ (l - 1 - (Fin.rev j).val)
      rw [Fin.val_rev, show l - 1 - (l - (j.val + 1)) = j.val by have := j.isLt; omega]

/-- Standard `CM` matrix predicate (`\mathscr{T}(l)`, Definition 2.2). -/
def IsStandardCM {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) : Prop :=
  IsContractingInvertible A ∧ ∃ c : Fin l → ℝ, A = standardCM c

theorem isStandardCM_def {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) :
    IsStandardCM A = (IsContractingInvertible A ∧ ∃ c : Fin l → ℝ, A = standardCM c) := by rfl

@[grind =]
theorem isStandardCM_iff {l : ℕ} {A : Matrix (Fin l) (Fin l) ℝ} :
    IsStandardCM A ↔ IsContractingInvertible A ∧ ∃ c : Fin l → ℝ, A = standardCM c := by
  exact Iff.rfl

/-- Standard `\mathbb{L}_0`-algebraic equation predicate (Definition 2.1). -/
def IsStandardL0Eq {l : ℕ} (hl : 0 < l) (B A C : Matrix (Fin l) (Fin l) ℝ) : Prop :=
  IsStandardCM A ∧ C = diagUnit l ⟨0, hl⟩ ∧ discreteLyapunovOp B A C = 0

theorem isStandardL0Eq_def {l : ℕ} (hl : 0 < l) (B A C : Matrix (Fin l) (Fin l) ℝ) :
    IsStandardL0Eq hl B A C =
      (IsStandardCM A ∧ C = diagUnit l ⟨0, hl⟩ ∧ discreteLyapunovOp B A C = 0) := by rfl

@[grind =]
theorem isStandardL0Eq_iff {l : ℕ} (hl : 0 < l) {B A C : Matrix (Fin l) (Fin l) ℝ} :
    IsStandardL0Eq hl B A C ↔
      IsStandardCM A ∧ C = diagUnit l ⟨0, hl⟩ ∧ discreteLyapunovOp B A C = 0 := by
  exact Iff.rfl

/-- Upper `CM`-Hessenberg matrix class `\mathcal{U}_{cm}(l)` (Definition 2.3). -/
def IsUpperCMHessenberg {l : ℕ} (C : Matrix (Fin l) (Fin l) ℝ) : Prop :=
  IsContractingInvertible C ∧ C.IsUpperHessenberg ∧
    ∀ j : Fin l, (hj : j.val + 1 < l) → C ⟨j.val + 1, hj⟩ j ≠ 0

theorem isUpperCMHessenberg_def {l : ℕ} (C : Matrix (Fin l) (Fin l) ℝ) :
    IsUpperCMHessenberg C = (IsContractingInvertible C ∧ C.IsUpperHessenberg ∧
      ∀ j : Fin l, (hj : j.val + 1 < l) → C ⟨j.val + 1, hj⟩ j ≠ 0) := by rfl

@[grind =]
theorem isUpperCMHessenberg_iff {l : ℕ} {C : Matrix (Fin l) (Fin l) ℝ} :
    IsUpperCMHessenberg C ↔ IsContractingInvertible C ∧ C.IsUpperHessenberg ∧
      ∀ j : Fin l, (hj : j.val + 1 < l) → C ⟨j.val + 1, hj⟩ j ≠ 0 := by exact Iff.rfl

end MatrixClasses

/-! ### 3. Contraction-Related Matrix `\mathscr{G}_{c, A}` and Toeplitz Solver -/

section ContractionRelatedAndToeplitz

/-- Coefficient `a_i` (`1 ≤ i ≤ l`, extended by `0` outside `{1, ..., l}`) in
`\psi_A(\lambda) = \lambda^l + \sum_{i=1}^l a_i \lambda^{l-i}`. -/
noncomputable def charpolySubCoeff {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) (i : ℤ) : ℝ :=
  if 1 ≤ i ∧ i ≤ l then A.charpoly.coeff (l - i.toNat) else 0

theorem charpolySubCoeff_def {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) (i : ℤ) :
    charpolySubCoeff A i =
      if 1 ≤ i ∧ i ≤ l then A.charpoly.coeff (l - i.toNat) else 0 := by rfl

@[simp, grind =]
theorem charpolySubCoeff_standardCM {l : ℕ} (c : Fin l → ℝ) (j : Fin l) :
    charpolySubCoeff (standardCM c) ((j.val : ℤ) + 1) = c j := by
  have h1 : (1 : ℤ) ≤ (j.val : ℤ) + 1 := by omega
  have h2 : (j.val : ℤ) + 1 ≤ l := by omega
  rw [charpolySubCoeff_def]
  split_ifs with h
  · have htoNat : ((j.val : ℤ) + 1).toNat = j.val + 1 := by omega
    rw [charpoly_standardCM, htoNat, Polynomial.coeff_add, Polynomial.coeff_X_pow]
    have hne : l ≠ l - (j.val + 1) := by have := j.isLt; omega
    split_ifs with hl
    · exact absurd hl.symm hne
    · rw [zero_add]
      change (Polynomial.lcoeff ℝ (l - (j.val + 1)))
          (∑ k : Fin l, Polynomial.C (c k) * Polynomial.X ^ (l - 1 - k.val)) = c j
      rw [map_sum]
      have hsingle : ∀ k ∈ (Finset.univ : Finset (Fin l)),
          Polynomial.lcoeff ℝ (l - (j.val + 1))
            (Polynomial.C (c k) * Polynomial.X ^ (l - 1 - k.val)) =
            if k = j then c j else 0 := by
        intro k _
        change (Polynomial.C (c k) * Polynomial.X ^ (l - 1 - k.val)).coeff (l - (j.val + 1)) =
          if k = j then c j else 0
        by_cases hkj : k = j
        · subst hkj
          rw [Polynomial.coeff_C_mul_X_pow, Nat.sub_add_eq, Nat.sub_right_comm]
          simp
        · simp only [hkj, ↓reduceIte]
          rw [Polynomial.coeff_C_mul_X_pow]
          split_ifs with hk
          · have : k = j := Fin.ext (by have := k.isLt; have := j.isLt; omega)
            exact absurd this hkj
          · rfl
      rw [Finset.sum_congr rfl hsingle]
      simp
  · exact absurd ⟨h1, h2⟩ h

theorem charpolySubCoeff_of_lt_one {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) {i : ℤ}
    (hi : i < 1) : charpolySubCoeff A i = 0 := by
  rw [charpolySubCoeff_def]
  split_ifs with h
  · exact absurd h.1 (not_le.mpr hi)
  · rfl

theorem charpolySubCoeff_of_gt {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) {i : ℤ}
    (hi : (l : ℤ) < i) : charpolySubCoeff A i = 0 := by
  rw [charpolySubCoeff_def]
  split_ifs with h
  · exact absurd h.2 (not_le.mpr hi)
  · rfl

/-- Contraction-related matrix `\mathscr{G}_{c, A}` from Definition 2.4 (`(2.1)`), indexed by
`Fin l` (`0`-based row `r = i - 1` and column `c = j - 1`). -/
noncomputable def contractionRelatedMatrix {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) :
    Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun r c ↦
    let a := charpolySubCoeff A
    if r.val = 0 then
      if c.val = 0 then 1 - ∑ k ∈ Finset.Icc (1 : ℕ) l, a k ^ 2
      else -∑ k ∈ Finset.Icc (1 : ℕ) l, a k * (a ((k : ℤ) - c.val) + a ((k : ℤ) + c.val))
    else
      if c.val = 0 then a r.val
      else (if r = c then 1 else 0) + (a ((r.val : ℤ) - c.val) + a ((r.val : ℤ) + c.val))

theorem contractionRelatedMatrix_def {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) :
    contractionRelatedMatrix A = Matrix.of fun r c : Fin l ↦
      let a := charpolySubCoeff A
      if r.val = 0 then
        if c.val = 0 then 1 - ∑ k ∈ Finset.Icc (1 : ℕ) l, a k ^ 2
        else -∑ k ∈ Finset.Icc (1 : ℕ) l, a k * (a ((k : ℤ) - c.val) + a ((k : ℤ) + c.val))
      else
        if c.val = 0 then a r.val
        else (if r = c then 1 else 0) +
          (a ((r.val : ℤ) - c.val) + a ((r.val : ℤ) + c.val)) := by rfl

@[simp, grind =]
theorem contractionRelatedMatrix_apply {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) (r c : Fin l) :
    contractionRelatedMatrix A r c =
      let a := charpolySubCoeff A
      if r.val = 0 then
        if c.val = 0 then 1 - ∑ k ∈ Finset.Icc (1 : ℕ) l, a k ^ 2
        else -∑ k ∈ Finset.Icc (1 : ℕ) l, a k * (a ((k : ℤ) - c.val) + a ((k : ℤ) + c.val))
      else
        if c.val = 0 then a r.val
        else (if r = c then 1 else 0) +
          (a ((r.val : ℤ) - c.val) + a ((r.val : ℤ) + c.val)) := by rfl

/-- Symmetric Toeplitz matrix `(2.3)` built from its first row `ζ : Fin l → ℝ` via
`Matrix.toeplitz`. -/
def symmToeplitz {l : ℕ} (ζ : Fin l → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.toeplitz l fun d ↦ if h : d.natAbs < l then ζ ⟨d.natAbs, h⟩ else 0

theorem symmToeplitz_def {l : ℕ} (ζ : Fin l → ℝ) :
    symmToeplitz ζ = Matrix.toeplitz l
      (fun d ↦ if h : d.natAbs < l then ζ ⟨d.natAbs, h⟩ else 0) := by rfl

@[simp, grind =]
theorem symmToeplitz_apply {l : ℕ} (ζ : Fin l → ℝ) (i j : Fin l) :
    symmToeplitz ζ i j =
      ζ ⟨((i : ℤ) - j).natAbs, by
        have hi := i.isLt; have hj := j.isLt; omega⟩ := by
  have hlt : ((i : ℤ) - j).natAbs < l := by have := i.isLt; have := j.isLt; omega
  rw [symmToeplitz_def, Matrix.toeplitz_apply]
  split_ifs
  rfl

theorem isSymm_symmToeplitz {l : ℕ} (ζ : Fin l → ℝ) : (symmToeplitz ζ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmToeplitz_apply]
  congr 1
  apply Fin.ext
  dsimp only
  rw [← neg_sub (i : ℤ) j, Int.natAbs_neg]

private lemma symmToeplitz_mul_row0_eq {l : ℕ} (c ζ : Fin l → ℝ) (i : Fin l) :
    (∑ k : Fin l, (-c k) * symmToeplitz ζ k i) =
      -(charpolySubCoeff (standardCM c) ((i.val : ℤ) + 1) * ζ ⟨0, Nat.zero_lt_of_lt i.isLt⟩ +
        ∑ m ∈ Finset.univ.filter (fun m : Fin l ↦ 0 < m.val),
          (charpolySubCoeff (standardCM c) ((i.val : ℤ) + 1 - m.val) +
            charpolySubCoeff (standardCM c) ((i.val : ℤ) + 1 + m.val)) * ζ m) := by
  classical
  let e₀ : Fin l := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  let d : Fin l → Fin l := fun k ↦
    ⟨((k : ℤ) - i).natAbs, by have := k.isLt; have := i.isLt; omega⟩
  have hfib : (∑ k : Fin l, (-c k) * symmToeplitz ζ k i) =
      ∑ m : Fin l, ∑ k ∈ Finset.univ.filter (fun k : Fin l ↦ d k = m),
        (-c k) * ζ m := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := d)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hdk : d k = m := (Finset.mem_filter.mp hk).2
    rw [symmToeplitz_apply]
    change (-c k) * ζ (d k) = (-c k) * ζ m
    rw [hdk]
  rw [hfib, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
  have hm0 : Finset.univ.filter (fun k : Fin l ↦ d k = e₀) = {i} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      d, e₀]
    omega
  have herase : Finset.univ.erase e₀ = Finset.univ.filter (fun m : Fin l ↦ 0 < m.val) := by
    ext m
    simp [e₀, Finset.mem_erase, Fin.ext_iff, Nat.pos_iff_ne_zero]
  rw [hm0, Finset.sum_singleton, herase]
  have ha_i : c i = charpolySubCoeff (standardCM c) ((i.val : ℤ) + 1) :=
    (charpolySubCoeff_standardCM c i).symm
  rw [ha_i, neg_mul, neg_add_rev, add_comm]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_pos : 0 < m.val := (Finset.mem_filter.mp hm).2
  by_cases hle : m.val ≤ i.val <;> by_cases hlt : i.val + m.val < l
  · let k₁ : Fin l := ⟨i.val - m.val, by omega⟩
    let k₂ : Fin l := ⟨i.val + m.val, hlt⟩
    have hk_set : Finset.univ.filter (fun k : Fin l ↦ d k = m) = {k₁, k₂} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, d, k₁, k₂]
      omega
    have hk_ne : k₁ ≠ k₂ := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp only [k₁, k₂] at hv
      omega
    rw [hk_set, Finset.sum_pair hk_ne]
    have ha1 : c k₁ = charpolySubCoeff (standardCM c) ((i.val : ℤ) + 1 - m.val) := by
      have hk1 : ((k₁.val : ℤ) + 1) = (i.val : ℤ) + 1 - m.val := by dsimp [k₁]; omega
      rw [← hk1]
      exact (charpolySubCoeff_standardCM c k₁).symm
    have ha2 : c k₂ = charpolySubCoeff (standardCM c) ((i.val : ℤ) + 1 + m.val) := by
      have hk2 : ((k₂.val : ℤ) + 1) = (i.val : ℤ) + 1 + m.val := by dsimp [k₂]; omega
      rw [← hk2]
      exact (charpolySubCoeff_standardCM c k₂).symm
    rw [ha1, ha2]; ring
  · let k₁ : Fin l := ⟨i.val - m.val, by omega⟩
    have hk_set : Finset.univ.filter (fun k : Fin l ↦ d k = m) = {k₁} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, d, k₁]
      omega
    rw [hk_set, Finset.sum_singleton]
    have ha1 : c k₁ = charpolySubCoeff (standardCM c) ((i.val : ℤ) + 1 - m.val) := by
      have hk1 : ((k₁.val : ℤ) + 1) = (i.val : ℤ) + 1 - m.val := by dsimp [k₁]; omega
      rw [← hk1]
      exact (charpolySubCoeff_standardCM c k₁).symm
    have ha2 : charpolySubCoeff (standardCM c) ((i.val : ℤ) + 1 + m.val) = 0 :=
      charpolySubCoeff_of_gt (standardCM c) (by omega)
    rw [ha1, ha2]; ring
  · let k₂ : Fin l := ⟨i.val + m.val, hlt⟩
    have hk_set : Finset.univ.filter (fun k : Fin l ↦ d k = m) = {k₂} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, d, k₂]
      omega
    rw [hk_set, Finset.sum_singleton]
    have ha1 : charpolySubCoeff (standardCM c) ((i.val : ℤ) + 1 - m.val) = 0 :=
      charpolySubCoeff_of_lt_one (standardCM c) (by omega)
    have ha2 : c k₂ = charpolySubCoeff (standardCM c) ((i.val : ℤ) + 1 + m.val) := by
      have hk2 : ((k₂.val : ℤ) + 1) = (i.val : ℤ) + 1 + m.val := by dsimp [k₂]; omega
      rw [← hk2]
      exact (charpolySubCoeff_standardCM c k₂).symm
    rw [ha1, ha2]; ring
  · have hk_set : Finset.univ.filter (fun k : Fin l ↦ d k = m) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, Fin.ext_iff, d]
      omega
    rw [hk_set, Finset.sum_empty]
    have ha1 : charpolySubCoeff (standardCM c) ((i.val : ℤ) + 1 - m.val) = 0 :=
      charpolySubCoeff_of_lt_one (standardCM c) (by omega)
    have ha2 : charpolySubCoeff (standardCM c) ((i.val : ℤ) + 1 + m.val) = 0 :=
      charpolySubCoeff_of_gt (standardCM c) (by omega)
    rw [ha1, ha2]; ring

private lemma symmToeplitz_stein_formula {l : ℕ} (c ζ : Fin l → ℝ) (r s : Fin l) :
    (symmToeplitz ζ - standardCM c * symmToeplitz ζ * (standardCM c)ᵀ) r s =
      if r.val = 0 ∧ s.val = 0 then (contractionRelatedMatrix (standardCM c) *ᵥ ζ) r
      else if r.val = 0 then (contractionRelatedMatrix (standardCM c) *ᵥ ζ) s
      else if s.val = 0 then (contractionRelatedMatrix (standardCM c) *ᵥ ζ) r
      else 0 := by
  let A := standardCM c
  let T := symmToeplitz ζ
  let γ : Fin l → ℝ := fun i ↦ ∑ k : Fin l, (-c k) * T k i
  have hAT (u v : Fin l) : (A * T) u v = if u.val = 0 then γ v
      else T ⟨u.val - 1, by have := u.isLt; omega⟩ v := by
    rw [Matrix.mul_apply]
    by_cases hu : u.val = 0
    · simp [hu, A, standardCM_apply, γ]
    · simp only [hu, ↓reduceIte, A, standardCM_apply]
      rw [Finset.sum_eq_single ⟨u.val - 1, by have := u.isLt; omega⟩]
      · simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hu)]
      · intro k _ hk
        have hk' : k.val ≠ u.val - 1 := fun h ↦ hk (Fin.ext h)
        have hne : u.val ≠ k.val + 1 := by omega
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  have hATAt (u v : Fin l) : (A * T * Aᵀ) u v =
      if u.val = 0 then
        if v.val = 0 then ∑ i : Fin l, (-c i) * γ i
        else γ ⟨v.val - 1, by have := v.isLt; omega⟩
      else
        if v.val = 0 then γ ⟨u.val - 1, by have := u.isLt; omega⟩
        else T ⟨u.val - 1, by have := u.isLt; omega⟩ ⟨v.val - 1, by have := v.isLt; omega⟩ := by
    rw [Matrix.mul_apply]
    by_cases hv : v.val = 0
    · simp only [hv, ↓reduceIte, Matrix.transpose_apply, A, standardCM_apply]
      by_cases hu : u.val = 0
      · simp only [hu, ↓reduceIte]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hAT u i]
        simp only [hu, ↓reduceIte, mul_comm]
      · simp only [hu, ↓reduceIte]
        have hsymm_u : T ⟨u.val - 1, by have := u.isLt; omega⟩ =
            fun i ↦ T i ⟨u.val - 1, by have := u.isLt; omega⟩ := by
          ext i; exact (isSymm_symmToeplitz ζ).apply _ _
        calc (∑ i : Fin l, (A * T) u i * (-c i))
            = ∑ i : Fin l, T ⟨u.val - 1, by have := u.isLt; omega⟩ i * (-c i) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [hAT u i]
                simp only [hu, ↓reduceIte]
          _ = ∑ i : Fin l, (-c i) * T i ⟨u.val - 1, by have := u.isLt; omega⟩ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [congrFun hsymm_u i, mul_comm]
    · simp only [hv, ↓reduceIte, Matrix.transpose_apply, A, standardCM_apply]
      rw [Finset.sum_eq_single ⟨v.val - 1, by have := v.isLt; omega⟩]
      · simp only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hv), ↓reduceIte, mul_one]
        exact hAT u ⟨v.val - 1, by have := v.isLt; omega⟩
      · intro k _ hk
        have hk' : k.val ≠ v.val - 1 := fun h ↦ hk (Fin.ext h)
        have hne : v.val ≠ k.val + 1 := by omega
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  have hmulVec_zero (h0 : 0 < l) :
      (contractionRelatedMatrix A *ᵥ ζ) ⟨0, h0⟩ =
        T ⟨0, h0⟩ ⟨0, h0⟩ - ∑ i : Fin l, (-c i) * γ i := by
    classical
    let e₀ : Fin l := ⟨0, h0⟩
    have hγ : ∀ i : Fin l, γ i =
        -(charpolySubCoeff A ((i.val : ℤ) + 1) * ζ e₀ +
          ∑ m ∈ Finset.univ.filter (fun m : Fin l ↦ 0 < m.val),
            (charpolySubCoeff A ((i.val : ℤ) + 1 - m.val) +
              charpolySubCoeff A ((i.val : ℤ) + 1 + m.val)) * ζ m) :=
      symmToeplitz_mul_row0_eq c ζ
    have herase : Finset.univ.erase e₀ = Finset.univ.filter (fun m : Fin l ↦ 0 < m.val) := by
      ext m; simp [e₀, Finset.mem_erase, Fin.ext_iff, Nat.pos_iff_ne_zero]
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), herase]
    have hIcc : ∑ k ∈ Finset.Icc (1 : ℕ) l, (charpolySubCoeff A k) ^ 2 =
        ∑ i : Fin l, (c i) ^ 2 := by
      let f : Fin l → ℕ := fun i ↦ i.val + 1
      have hbij : Finset.Icc (1 : ℕ) l = Finset.univ.image f := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and, f]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨k - 1, by omega⟩, by dsimp; omega⟩
        · rintro ⟨i, rfl⟩
          exact ⟨by omega, i.isLt⟩
      rw [hbij, Finset.sum_image (fun x _ y _ hxy ↦ Fin.ext (by dsimp [f] at hxy; omega))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f]
      rw [show ((i.val + 1 : ℕ) : ℤ) = (i.val : ℤ) + 1 by omega,
        charpolySubCoeff_standardCM]
    have hIcc_m (m : Fin l) :
        ∑ k ∈ Finset.Icc (1 : ℕ) l,
          charpolySubCoeff A k *
            (charpolySubCoeff A ((k : ℤ) - m.val) + charpolySubCoeff A ((k : ℤ) + m.val)) =
          ∑ i : Fin l, c i *
            (charpolySubCoeff A ((i.val : ℤ) + 1 - m.val) +
              charpolySubCoeff A ((i.val : ℤ) + 1 + m.val)) := by
      let f : Fin l → ℕ := fun i ↦ i.val + 1
      have hbij : Finset.Icc (1 : ℕ) l = Finset.univ.image f := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and, f]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨k - 1, by omega⟩, by dsimp; omega⟩
        · rintro ⟨i, rfl⟩
          exact ⟨by omega, i.isLt⟩
      rw [hbij, Finset.sum_image (fun x _ y _ hxy ↦ Fin.ext (by dsimp [f] at hxy; omega))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f]
      rw [show ((i.val + 1 : ℕ) : ℤ) = (i.val : ℤ) + 1 by omega,
        charpolySubCoeff_standardCM]
    have hrow0 : ∀ m ∈ Finset.univ.filter (fun m : Fin l ↦ 0 < m.val),
        contractionRelatedMatrix A e₀ m * ζ m =
          -(∑ i : Fin l, c i *
            (charpolySubCoeff A ((i.val : ℤ) + 1 - m.val) +
              charpolySubCoeff A ((i.val : ℤ) + 1 + m.val))) * ζ m := by
      intro m hm
      have hmpos : 0 < m.val := (Finset.mem_filter.mp hm).2
      simp only [contractionRelatedMatrix_apply, e₀, Nat.ne_of_gt hmpos, ↓reduceIte]
      rw [hIcc_m m]
    have h00 : contractionRelatedMatrix A e₀ e₀ * ζ e₀ =
        (1 - ∑ i : Fin l, (c i) ^ 2) * ζ e₀ := by
      simp [contractionRelatedMatrix_apply, e₀, hIcc]
    have hsum_neg : (∑ m ∈ Finset.univ.filter (fun m : Fin l ↦ 0 < m.val),
        contractionRelatedMatrix A e₀ m * ζ m) =
        -∑ i : Fin l, c i * ∑ m ∈ Finset.univ.filter (fun m : Fin l ↦ 0 < m.val),
          (charpolySubCoeff A ((i.val : ℤ) + 1 - m.val) +
            charpolySubCoeff A ((i.val : ℤ) + 1 + m.val)) * ζ m := by
      rw [Finset.sum_congr rfl hrow0]
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hγ_sum : ∑ i : Fin l, (-c i) * γ i =
        (∑ i : Fin l, (c i) ^ 2 * ζ e₀) +
        ∑ i : Fin l, c i * ∑ m ∈ Finset.univ.filter (fun m : Fin l ↦ 0 < m.val),
          (charpolySubCoeff A ((i.val : ℤ) + 1 - m.val) +
            charpolySubCoeff A ((i.val : ℤ) + 1 + m.val)) * ζ m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hγ i, charpolySubCoeff_standardCM]
      ring
    have hT00 : T e₀ e₀ = ζ e₀ := by simp [T, symmToeplitz_apply, e₀]
    rw [h00, hsum_neg, hγ_sum, hT00]
    simp_rw [sub_mul, Finset.sum_mul]
    ring
  have hmulVec_pos {u : Fin l} (hu : 0 < u.val) :
      (contractionRelatedMatrix A *ᵥ ζ) u =
        T ⟨0, Nat.zero_lt_of_lt u.isLt⟩ u - γ ⟨u.val - 1, by have := u.isLt; omega⟩ := by
    classical
    let e₀ : Fin l := ⟨0, Nat.zero_lt_of_lt u.isLt⟩
    let u₁ : Fin l := ⟨u.val - 1, by have := u.isLt; omega⟩
    have hγu₁ := symmToeplitz_mul_row0_eq c ζ u₁
    have hu₁ : (u₁.val : ℤ) + 1 = u.val := by dsimp [u₁]; omega
    rw [hu₁] at hγu₁
    have herase : Finset.univ.erase e₀ = Finset.univ.filter (fun m : Fin l ↦ 0 < m.val) := by
      ext m; simp [e₀, Finset.mem_erase, Fin.ext_iff, Nat.pos_iff_ne_zero]
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), herase]
    have h0term : contractionRelatedMatrix A u e₀ * ζ e₀ =
        charpolySubCoeff A u.val * ζ e₀ := by
      simp [contractionRelatedMatrix_apply, Nat.ne_of_gt hu, e₀]
    have hrest : (∑ m ∈ Finset.univ.filter (fun m : Fin l ↦ 0 < m.val),
        contractionRelatedMatrix A u m * ζ m) =
        ζ u + ∑ m ∈ Finset.univ.filter (fun m : Fin l ↦ 0 < m.val),
          (charpolySubCoeff A ((u.val : ℤ) - m.val) +
            charpolySubCoeff A ((u.val : ℤ) + m.val)) * ζ m := by
      have hrewrite : ∀ m ∈ Finset.univ.filter (fun m : Fin l ↦ 0 < m.val),
          contractionRelatedMatrix A u m * ζ m =
            (if u = m then ζ u else 0) +
              (charpolySubCoeff A ((u.val : ℤ) - m.val) +
                charpolySubCoeff A ((u.val : ℤ) + m.val)) * ζ m := by
        intro m hm
        have hmpos : 0 < m.val := (Finset.mem_filter.mp hm).2
        simp only [contractionRelatedMatrix_apply, Nat.ne_of_gt hu, Nat.ne_of_gt hmpos, ↓reduceIte]
        split_ifs with hum <;> [subst hum; skip] <;> ring
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib]
      congr 1
      have hu_mem : u ∈ Finset.univ.filter (fun m : Fin l ↦ 0 < m.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      rw [Finset.sum_eq_single u]
      · simp
      · intro m _ hm; simp [hm.symm]
      · intro hnot; exact absurd hu_mem hnot
    have hTu : T e₀ u = ζ u := by
      dsimp only [T]
      rw [symmToeplitz_apply]
      congr 1
      apply Fin.ext
      dsimp only [e₀]
      omega
    rw [h0term, hrest]
    change _ = T e₀ u - ∑ k : Fin l, (-c k) * symmToeplitz ζ k u₁
    rw [hγu₁, hTu]
    dsimp only [A, e₀]
    ring
  rw [Matrix.sub_apply]
  change T r s - (A * T * Aᵀ) r s = _
  rw [hATAt r s]
  by_cases hr : r.val = 0 <;> by_cases hs : s.val = 0
  · simp only [hr, hs, and_self, ↓reduceIte]
    have hr0 : r = ⟨0, Nat.zero_lt_of_lt r.isLt⟩ := Fin.ext hr
    have hs0 : s = ⟨0, Nat.zero_lt_of_lt r.isLt⟩ := Fin.ext hs
    rw [hr0, hs0]
    exact (hmulVec_zero (Nat.zero_lt_of_lt r.isLt)).symm
  · have hspos : 0 < s.val := Nat.pos_of_ne_zero hs
    simp only [hr, hs, and_false, ↓reduceIte]
    have hr0 : r = ⟨0, Nat.zero_lt_of_lt s.isLt⟩ := Fin.ext hr
    rw [hr0]
    exact (hmulVec_pos hspos).symm
  · have hrpos : 0 < r.val := Nat.pos_of_ne_zero hr
    simp only [hr, hs, false_and, ↓reduceIte]
    have hs0 : s = ⟨0, Nat.zero_lt_of_lt r.isLt⟩ := Fin.ext hs
    have hsymm : T r ⟨0, Nat.zero_lt_of_lt r.isLt⟩ = T ⟨0, Nat.zero_lt_of_lt r.isLt⟩ r :=
      (isSymm_symmToeplitz ζ).apply _ _
    rw [hs0, hsymm]
    exact (hmulVec_pos hrpos).symm
  · simp only [hr, hs, and_self, ↓reduceIte]
    have hT_shift : T r s =
        T ⟨r.val - 1, by have := r.isLt; omega⟩ ⟨s.val - 1, by have := s.isLt; omega⟩ := by
      simp only [T, symmToeplitz_apply]
      congr 1
      apply Fin.ext
      dsimp only
      have hrp : 1 ≤ r.val := Nat.pos_of_ne_zero hr
      have hsp : 1 ≤ s.val := Nat.pos_of_ne_zero hs
      omega
    rw [hT_shift, sub_self]

end ContractionRelatedAndToeplitz

/-! ### 4. Main Section 2 Results: Lemma 2.1, Proposition 2.1, Proposition 2.2 -/

section MainPrelims

/-- **Lemma 2.1** (general matrix form, [S42]): if every pair of complex eigenvalues `s_i, s_j` of
`A` satisfies `s_i * s_j ≠ 1`, then for every `C : Matrix (Fin l) (Fin l) ℝ` there exists a unique
`B : Matrix (Fin l) (Fin l) ℝ` solving `\Im_d(B, A, C) = 0`. -/
theorem lemma2_1_barraud_general {l : ℕ} {A : Matrix (Fin l) (Fin l) ℝ}
    (hspec : ∀ s₁ ∈ spectrum ℂ (A.map Complex.ofRealHom),
      ∀ s₂ ∈ spectrum ℂ (A.map Complex.ofRealHom), s₁ * s₂ ≠ 1)
    (C : Matrix (Fin l) (Fin l) ℝ) :
    ∃! B : Matrix (Fin l) (Fin l) ℝ, discreteLyapunovOp B A C = 0 := by
  simp only [discreteLyapunovOp_eq_zero_iff]
  have hbij := Matrix.bijective_steinLinearMap_transpose_of_spectrum_mul_ne_one hspec
  obtain ⟨B, hB⟩ := hbij.2 C
  exact ⟨B, hB, fun B' hB' ↦ hbij.1 (hB'.trans hB.symm)⟩

/-- **Lemma 2.1** (symmetric form, [S42]): under `s_i * s_j ≠ 1`, whenever `C` is symmetric, there
exists a unique symmetric matrix `B` solving `\Im_d(B, A, C) = 0`. (Symmetry of `C` is both
sufficient and necessary for a symmetric solution `B` to exist.) -/
theorem lemma2_1_barraud_symm {l : ℕ} {A C : Matrix (Fin l) (Fin l) ℝ}
    (hspec : ∀ s₁ ∈ spectrum ℂ (A.map Complex.ofRealHom),
      ∀ s₂ ∈ spectrum ℂ (A.map Complex.ofRealHom), s₁ * s₂ ≠ 1)
    (hC : C.IsSymm) :
    ∃! B : Matrix (Fin l) (Fin l) ℝ, B.IsSymm ∧ discreteLyapunovOp B A C = 0 := by
  have h := Matrix.existsUnique_isSymm_steinLinearMap_transpose_of_isSymm hspec hC
  obtain ⟨B, ⟨hBsymm, hBeq⟩, huniq⟩ := h
  refine ⟨B, ⟨hBsymm, (discreteLyapunovOp_eq_zero_iff B A C).mpr ?_⟩, fun B' ⟨hB's, hB'e⟩ ↦ ?_⟩
  · simpa [Matrix.steinLinearMap_apply] using hBeq
  · exact huniq B' ⟨hB's, by
      simpa [Matrix.steinLinearMap_apply] using (discreteLyapunovOp_eq_zero_iff B' A C).mp hB'e⟩

private lemma standardCM_pow_mulVec_stdBasisCol {l : ℕ} (c : Fin l → ℝ) :
    ∀ (k : ℕ) (hk : k < l),
      ((((standardCM c) ^ k) *ᵥ stdBasisCol l) ⟨k, hk⟩ = 1) ∧
      (∀ j : Fin l, k < j.val → (((standardCM c) ^ k) *ᵥ stdBasisCol l) j = 0) := by
  intro k
  induction k with
  | zero =>
    intro h0
    simp only [pow_zero, Matrix.one_mulVec]
    refine ⟨by simp [stdBasisCol_apply], fun j hj ↦ ?_⟩
    simp [stdBasisCol_apply, Nat.ne_of_gt hj]
  | succ k ih =>
    intro hk1
    obtain ⟨ih_diag, ih_zero⟩ := ih (Nat.lt_of_succ_lt hk1)
    have hpow : (standardCM c) ^ (k + 1) *ᵥ stdBasisCol l =
        standardCM c *ᵥ ((standardCM c) ^ k *ᵥ stdBasisCol l) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    have hstep : ∀ j : Fin l, k + 1 ≤ j.val →
        ((standardCM c) ^ (k + 1) *ᵥ stdBasisCol l) j =
          ((standardCM c) ^ k *ᵥ stdBasisCol l) ⟨j.val - 1, by omega⟩ := by
      intro j hj
      rw [hpow, Matrix.mulVec, dotProduct]
      have hj0 : j.val ≠ 0 := by omega
      rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
      · simp [standardCM_apply, hj0, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
      · intro r _ hr
        have hr' : r.val ≠ j.val - 1 := fun h ↦ hr (Fin.ext h)
        have hne : j.val ≠ r.val + 1 := by omega
        simp [standardCM_apply, hj0, hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [hstep ⟨k + 1, hk1⟩ (le_refl _)]
      exact ih_diag
    · rw [hstep j (Nat.le_of_lt hj)]
      exact ih_zero ⟨j.val - 1, by omega⟩ (by dsimp; omega)

/-- **Proposition 2.1**: for `0 < l` and `A ∈ \mathscr{T}(l)`:
1. `\Im_d(Ξ, A, \amalg_{l, 1}) = 0` has a unique solution `Ξ` (symmetric and positive definite);
2. the contraction-related matrix `\mathscr{G}_{c, A}` is invertible (`IsUnit`);
3. `Ξ` is the symmetric Toeplitz matrix `symmToeplitz ((contractionRelatedMatrix A)⁻¹ *ᵥ e_l)`
   (`(2.3)`). -/
theorem prop2_1_standardL0 {l : ℕ} (hl : 0 < l) {A : Matrix (Fin l) (Fin l) ℝ}
    (hA : IsStandardCM A) :
    (∃! Ξ : Matrix (Fin l) (Fin l) ℝ, discreteLyapunovOp Ξ A (diagUnit l ⟨0, hl⟩) = 0) ∧
      IsUnit (contractionRelatedMatrix A) ∧
      ∃ Ξ : Matrix (Fin l) (Fin l) ℝ,
        discreteLyapunovOp Ξ A (diagUnit l ⟨0, hl⟩) = 0 ∧
        Ξ.PosDef ∧
        Ξ = symmToeplitz ((contractionRelatedMatrix A)⁻¹ *ᵥ stdBasisCol l) := by
  obtain ⟨hA_cm, c, rfl⟩ := hA
  have hschur : (standardCM c).IsSchurStable := hA_cm.isSchurStable
  have hspec := hschur.forall_spectrum_mul_ne_one
  have huniq : ∃! Ξ : Matrix (Fin l) (Fin l) ℝ,
      discreteLyapunovOp Ξ (standardCM c) (diagUnit l ⟨0, hl⟩) = 0 :=
    lemma2_1_barraud_general hspec (diagUnit l ⟨0, hl⟩)
  let e₀ : Fin l := ⟨0, hl⟩
  let E : Matrix (Fin 1) (Fin l) ℝ := Matrix.of fun _ j ↦ stdBasisCol l j
  have hEE : Eᵀ * E = diagUnit l e₀ := by
    ext i j
    dsimp only [E]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, stdBasisCol_apply,
      diagUnit_apply, Fin.sum_univ_one, e₀, Fin.ext_iff]
    split_ifs <;> simp_all
  let Ξ₀ := Matrix.steinSeries (standardCM c)ᵀ (diagUnit l e₀)
  have hΞ₀_stein : Matrix.steinLinearMap (standardCM c)ᵀ Ξ₀ = diagUnit l e₀ :=
    hschur.transpose.steinLinearMap_steinSeries (diagUnit l e₀)
  have hΞ₀_eq : discreteLyapunovOp Ξ₀ (standardCM c) (diagUnit l e₀) = 0 :=
    (discreteLyapunovOp_eq_zero_iff Ξ₀ (standardCM c) (diagUnit l e₀)).mpr hΞ₀_stein
  have hΞ₀_psd : Ξ₀.PosSemidef :=
    hschur.transpose.posSemidef_steinSeries (posSemidef_diagUnit l e₀)
  have hobs : ∀ x : Fin l → ℝ,
      (∀ k : ℕ, (E * (standardCM c)ᵀ ^ k) *ᵥ x = 0) → x = 0 := by
    intro x hx
    have hdot : ∀ k : ℕ, k < l → ((standardCM c ^ k) *ᵥ stdBasisCol l) ⬝ᵥ x = 0 := by
      intro k _
      have hkx := congrFun (hx k) 0
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] at hkx
      have hrew : ((standardCM c ^ k) *ᵥ stdBasisCol l) ⬝ᵥ x =
          ∑ r : Fin l, (∑ j : Fin l, E 0 j * (((standardCM c)ᵀ ^ k) j r)) * x r := by
        simp only [dotProduct, Matrix.mulVec, E, Matrix.of_apply, ← Matrix.transpose_pow]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.transpose_apply, mul_comm]
      rwa [hrew]
    ext i
    induction hidx : i.val using Nat.strong_induction_on generalizing i with
    | _ m ih =>
      obtain ⟨h1, h0⟩ := standardCM_pow_mulVec_stdBasisCol c m (hidx ▸ i.isLt)
      have hm0 := hdot m (hidx ▸ i.isLt)
      rw [dotProduct, Finset.sum_eq_single i] at hm0
      · have hdiag : ((standardCM c ^ m) *ᵥ stdBasisCol l) i = 1 := by
          have : i = ⟨m, hidx ▸ i.isLt⟩ := Fin.ext hidx
          rw [this]; exact h1
        rwa [hdiag, one_mul] at hm0
      · intro j _ hji
        rcases Nat.lt_trichotomy j.val m with hlt | heq | hgt
        · have hxj : x j = 0 := ih j.val hlt j rfl
          rw [hxj, mul_zero]
        · exact absurd (Fin.ext (by omega)) hji
        · rw [h0 j hgt, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hΞ₀_pd : Ξ₀.PosDef := by
    refine Matrix.posDef_of_isSchurStable_of_posSemidef_steinLinearMap_sub
      hschur.transpose hΞ₀_psd ?_ hobs
    rw [hΞ₀_stein, hEE, sub_self]
    exact Matrix.PosSemidef.zero
  let G := contractionRelatedMatrix (standardCM c)
  have hG_inj : Function.Injective G.mulVec := by
    intro ζ₁ ζ₂ hζ
    rw [← sub_eq_zero]
    have hdiff : contractionRelatedMatrix (standardCM c) *ᵥ (ζ₁ - ζ₂) = 0 := by
      change G *ᵥ (ζ₁ - ζ₂) = 0
      rw [Matrix.mulVec_sub, hζ, sub_self]
    have hstein : discreteLyapunovOp (symmToeplitz (ζ₁ - ζ₂)) (standardCM c) 0 = 0 := by
      ext r s
      simp only [discreteLyapunovOp_apply, add_zero, Matrix.zero_apply]
      have hfm := symmToeplitz_stein_formula c (ζ₁ - ζ₂) r s
      simp only [hdiff, Pi.zero_apply, ite_self] at hfm
      have hneg : -((symmToeplitz (ζ₁ - ζ₂) -
          standardCM c * symmToeplitz (ζ₁ - ζ₂) * (standardCM c)ᵀ) r s) =
          (standardCM c * symmToeplitz (ζ₁ - ζ₂) * (standardCM c)ᵀ -
            symmToeplitz (ζ₁ - ζ₂)) r s := by
        rw [Matrix.sub_apply, Matrix.sub_apply, neg_sub]
      rw [← hneg, hfm, neg_zero]
    have h0 : discreteLyapunovOp (0 : Matrix (Fin l) (Fin l) ℝ) (standardCM c) 0 = 0 := by
      simp [discreteLyapunovOp_def]
    have huniq0 := lemma2_1_barraud_general hspec (0 : Matrix (Fin l) (Fin l) ℝ)
    have hT0 : symmToeplitz (ζ₁ - ζ₂) = 0 := huniq0.unique hstein h0
    ext j
    have hj := congrFun (congrFun hT0 e₀) j
    simpa [symmToeplitz_apply, e₀] using hj
  have hG_bij : Function.Bijective (Matrix.toLinAlgEquiv' G : (Fin l → ℝ) →ₗ[ℝ] Fin l → ℝ) := by
    have hinj : Function.Injective (Matrix.toLinAlgEquiv' G : (Fin l → ℝ) →ₗ[ℝ] Fin l → ℝ) :=
      fun x₁ x₂ hx ↦ hG_inj (by simpa [Matrix.toLinAlgEquiv'_apply] using hx)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hG_unit : IsUnit G :=
    (isUnit_map_iff (Matrix.toLinAlgEquiv' : Matrix (Fin l) (Fin l) ℝ ≃ₐ[ℝ] _) G).mp
      ((Module.End.isUnit_iff _).mpr hG_bij)
  let ζ : Fin l → ℝ := G⁻¹ *ᵥ stdBasisCol l
  have hGζ : G *ᵥ ζ = stdBasisCol l := by
    dsimp only [ζ]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG_unit), Matrix.one_mulVec]
  have hT_eq : discreteLyapunovOp (symmToeplitz ζ) (standardCM c) (diagUnit l e₀) = 0 := by
    ext r s
    simp only [discreteLyapunovOp_apply, Matrix.zero_apply]
    have hfm := symmToeplitz_stein_formula c ζ r s
    change (symmToeplitz ζ - standardCM c * symmToeplitz ζ * (standardCM c)ᵀ) r s = _ at hfm
    rw [hGζ] at hfm
    have hrhs : (if r.val = 0 ∧ s.val = 0 then stdBasisCol l r
        else if r.val = 0 then stdBasisCol l s
        else if s.val = 0 then stdBasisCol l r
        else 0) = diagUnit l e₀ r s := by
      by_cases hr : r.val = 0 <;> by_cases hs : s.val = 0 <;>
        simp [hr, hs, stdBasisCol_apply, diagUnit_apply, e₀, Fin.ext_iff]
    rw [hrhs] at hfm
    have hdiff : (standardCM c * symmToeplitz ζ * (standardCM c)ᵀ - symmToeplitz ζ) r s =
        -(symmToeplitz ζ - standardCM c * symmToeplitz ζ * (standardCM c)ᵀ) r s := by
      simp only [Matrix.sub_apply]
      ring
    rw [Matrix.add_apply, hdiff, hfm, neg_add_cancel]
  have hΞ₀_toeplitz : Ξ₀ = symmToeplitz ζ := huniq.unique hΞ₀_eq hT_eq
  exact ⟨huniq, hG_unit, Ξ₀, hΞ₀_eq, hΞ₀_pd, hΞ₀_toeplitz⟩

/-- Similarity transformation matrix `\mathcal{D}` from Proposition 2.2, whose `i`-th row is
`\boldsymbol{\beta}_l C^{l - 1 - i}`. -/
def upperCMTransform {l : ℕ} (C : Matrix (Fin l) (Fin l) ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i j ↦ (stdLastRow l ᵥ* (C ^ (l - 1 - i.val))) j

theorem upperCMTransform_def {l : ℕ} (C : Matrix (Fin l) (Fin l) ℝ) :
    upperCMTransform C =
      Matrix.of fun i j : Fin l ↦ (stdLastRow l ᵥ* (C ^ (l - 1 - i.val))) j := by rfl

@[simp, grind =]
theorem upperCMTransform_apply {l : ℕ} (C : Matrix (Fin l) (Fin l) ℝ) (i j : Fin l) :
    upperCMTransform C i j = (stdLastRow l ᵥ* (C ^ (l - 1 - i.val))) j := by rfl

private lemma stdLastRow_vecMul_pow_of_isUpperHessenberg {l : ℕ}
    {C : Matrix (Fin l) (Fin l) ℝ} (hH : C.IsUpperHessenberg) :
    ∀ (k : ℕ) (_hk : k < l),
      (∀ j : Fin l, j.val + k + 1 < l → (stdLastRow l ᵥ* (C ^ k)) j = 0) ∧
      ((stdLastRow l ᵥ* (C ^ k)) ⟨l - 1 - k, by omega⟩ =
        ∏ m : Fin (l - 1),
          if l - 1 - k ≤ m.val then C ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩ else 1) := by
  intro k
  induction k with
  | zero =>
    intro hl0
    simp only [pow_zero, Matrix.vecMul_one, Nat.sub_zero, stdLastRow_apply]
    constructor
    · intro j hj
      split_ifs with h
      · omega
      · rfl
    · have hdiag0 : (⟨l - 1, Nat.sub_lt hl0 Nat.one_pos⟩ : Fin l).val + 1 = l := by dsimp; omega
      simp only [hdiag0, ↓reduceIte]
      symm
      refine Finset.prod_eq_one fun m _ ↦ ?_
      split_ifs with h
      · have := m.isLt; omega
      · rfl
  | succ k ih =>
    intro hk1
    obtain ⟨ih_zero, ih_diag⟩ := ih (Nat.lt_of_succ_lt hk1)
    have hpow : stdLastRow l ᵥ* (C ^ (k + 1)) = (stdLastRow l ᵥ* (C ^ k)) ᵥ* C := by
      rw [pow_succ, Matrix.vecMul_vecMul]
    have hhess : ∀ r j : Fin l, j.val + 1 < r.val → C r j = 0 :=
      Matrix.isUpperHessenberg_fin_iff.mp hH
    constructor
    · intro j hj
      rw [hpow, Matrix.vecMul_eq_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hr : r.val < l - 1 - k
      · rw [ih_zero r (by omega), zero_mul]
      · have hC0 : C r j = 0 := hhess r j (by omega)
        rw [hC0, mul_zero]
    · rw [hpow, Matrix.vecMul_eq_sum, Finset.sum_apply]
      let r₀ : Fin l := ⟨l - 1 - k, by omega⟩
      rw [Finset.sum_eq_single r₀]
      · simp only [Pi.smul_apply, smul_eq_mul]
        rw [ih_diag]
        let m₀ : Fin (l - 1) := ⟨l - 1 - (k + 1), by omega⟩
        have hm₀lt : m₀.val < l - 1 := m₀.isLt
        have hr₀m : r₀ = ⟨m₀.val + 1, by omega⟩ := Fin.ext (by dsimp [r₀, m₀]; omega)
        have hjm : (⟨l - 1 - (k + 1), by omega⟩ : Fin l) = ⟨m₀.val, by omega⟩ :=
          Fin.ext rfl
        rw [hr₀m, hjm]
        have hm₀_eq : (∏ m : Fin (l - 1),
            if l - 1 - (k + 1) ≤ m.val then C ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩ else 1) =
            (if l - 1 - (k + 1) ≤ m₀.val then
              C ⟨m₀.val + 1, by omega⟩ ⟨m₀.val, by omega⟩ else 1) *
              ∏ m ∈ Finset.univ.erase m₀,
                (if l - 1 - (k + 1) ≤ m.val then
                  C ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩ else 1) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m₀)]
        have hi_eq : (∏ m : Fin (l - 1),
            if l - 1 - k ≤ m.val then C ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩ else 1) =
            (if l - 1 - k ≤ m₀.val then
              C ⟨m₀.val + 1, by omega⟩ ⟨m₀.val, by omega⟩ else 1) *
              ∏ m ∈ Finset.univ.erase m₀,
                (if l - 1 - k ≤ m.val then
                  C ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩ else 1) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m₀)]
        have hm1 : l - 1 - (k + 1) ≤ m₀.val := by dsimp [m₀]; omega
        have hm2 : ¬ l - 1 - k ≤ m₀.val := by dsimp [m₀]; omega
        rw [hm₀_eq, hi_eq]
        simp only [hm1, hm2, ↓reduceIte, one_mul, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun m hm ↦ ?_
        have hmne : m.val ≠ m₀.val := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h)
        have hm₀v : m₀.val = l - 1 - (k + 1) := rfl
        by_cases hmge : l - 1 - k ≤ m.val
        · have hmge' : l - 1 - (k + 1) ≤ m.val := by omega
          simp only [hmge, hmge', ↓reduceIte]
        · have hmgt' : ¬ l - 1 - (k + 1) ≤ m.val := by omega
          simp only [hmge, hmgt', ↓reduceIte]
      · intro r _ hr
        simp only [Pi.smul_apply, smul_eq_mul]
        have hr' : r.val ≠ l - 1 - k := fun h ↦ hr (Fin.ext h)
        rcases Nat.lt_trichotomy r.val (l - 1 - k) with hlt | heq | hgt
        · rw [ih_zero r (by omega), zero_mul]
        · exact absurd heq hr'
        · have hC0 : C r ⟨l - 1 - (k + 1), by omega⟩ = 0 := hhess r _ (by dsimp; omega)
          rw [hC0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot

theorem upperCMTransform_isUpperTriangular {l : ℕ} {C : Matrix (Fin l) (Fin l) ℝ}
    (hH : C.IsUpperHessenberg) : (upperCMTransform C).IsUpperTriangular := by
  intro i j hij
  have hij_nat : j.val < i.val := hij
  rw [upperCMTransform_apply]
  exact (stdLastRow_vecMul_pow_of_isUpperHessenberg hH (l - 1 - i.val) (by omega)).1 j
    (by omega)

theorem det_upperCMTransform {l : ℕ} {C : Matrix (Fin l) (Fin l) ℝ}
    (hH : C.IsUpperHessenberg) :
    (upperCMTransform C).det =
      ∏ m : Fin (l - 1), (C ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩) ^ (m.val + 1) := by
  rw [Matrix.det_of_isUpperTriangular (upperCMTransform_isUpperTriangular hH)]
  have hdiag : ∀ i : Fin l, upperCMTransform C i i =
      ∏ m : Fin (l - 1),
        if i.val ≤ m.val then C ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩ else 1 := by
    intro i
    rw [upperCMTransform_apply]
    have hrec := (stdLastRow_vecMul_pow_of_isUpperHessenberg hH (l - 1 - i.val) (by omega)).2
    have hi_eq : (⟨l - 1 - (l - 1 - i.val), by omega⟩ : Fin l) = i := by
      ext; dsimp only; have := i.isLt; omega
    rw [hi_eq] at hrec
    rw [hrec]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hi' : l - 1 - (l - 1 - i.val) = i.val := by have := i.isLt; omega
    rw [hi']
  simp_rw [hdiag]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  let s : Finset (Fin l) := Finset.univ.filter (fun i : Fin l ↦ i.val ≤ m.val)
  have hsplit : (∏ i : Fin l,
      if i.val ≤ m.val then C ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩ else 1) =
      (∏ _i ∈ s, C ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩) *
        (∏ _i ∈ Finset.univ.filter (fun i : Fin l ↦ ¬ i.val ≤ m.val), (1 : ℝ)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
      (p := fun i : Fin l ↦ i.val ≤ m.val)]
    refine congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i hi ↦ by
        have h : i.val ≤ m.val := (Finset.mem_filter.mp hi).2
        simp only [h, ↓reduceIte])
      (Finset.prod_congr rfl fun i hi ↦ by
        have h : ¬ i.val ≤ m.val := (Finset.mem_filter.mp hi).2
        simp only [h, ↓reduceIte])
  rw [hsplit, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  let f : Fin (m.val + 1) → Fin l := fun k ↦ ⟨k.val, by have := k.isLt; have := m.isLt; omega⟩
  have hbij : s = Finset.univ.image f := by
    ext i
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · intro hi; exact ⟨⟨i.val, by omega⟩, by ext; rfl⟩
    · rintro ⟨k, rfl⟩; exact Nat.lt_succ_iff.mp k.isLt
  rw [hbij, Finset.card_image_of_injective Finset.univ
    (fun x y h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)), Finset.card_fin]

theorem upperCMTransform_mul_diagUnit_mul_transpose {l : ℕ} (hl : 0 < l)
    {C : Matrix (Fin l) (Fin l) ℝ} (hH : C.IsUpperHessenberg) :
    upperCMTransform C * diagUnit l ⟨0, hl⟩ * (upperCMTransform C)ᵀ =
      (∏ m : Fin (l - 1), C ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩) ^ 2 •
        diagUnit l ⟨0, hl⟩ := by
  let e₀ : Fin l := ⟨0, hl⟩
  let D := upperCMTransform C
  have hUT := upperCMTransform_isUpperTriangular hH
  have hDe0 : ∀ r : Fin l, r ≠ e₀ → D r e₀ = 0 := fun r hr ↦ by
    apply hUT
    change e₀.val < r.val
    have : r.val ≠ 0 := fun h ↦ hr (Fin.ext h)
    dsimp [e₀]; omega
  have hD00 : D e₀ e₀ = ∏ m : Fin (l - 1), C ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩ := by
    have hrec := (stdLastRow_vecMul_pow_of_isUpperHessenberg hH (l - 1 - e₀.val) (by omega)).2
    have he₀ : (⟨l - 1 - (l - 1 - e₀.val), by omega⟩ : Fin l) = e₀ := by
      ext; simp [e₀]
    rw [he₀] at hrec
    dsimp only [D]
    rw [upperCMTransform_apply, hrec]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hm : l - 1 - (l - 1 - e₀.val) ≤ m.val := by simp [e₀]
    simp only [hm, ↓reduceIte]
  ext r s
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    diagUnit_apply]
  have hmul : (∑ x : Fin l, (∑ y : Fin l, D r y * (if y = e₀ ∧ x = e₀ then 1 else 0)) * D s x) =
      D r e₀ * D s e₀ := by
    rw [Finset.sum_eq_single e₀]
    · rw [Finset.sum_eq_single e₀]
      · simp
      · intro y _ hy; simp [hy]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro x _ hx
      have h0 : (∑ y : Fin l, D r y * (if y = e₀ ∧ x = e₀ then (1 : ℝ) else 0)) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by simp [hx]
      rw [h0, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  change (∑ x : Fin l, (∑ y : Fin l, D r y * (if y = e₀ ∧ x = e₀ then 1 else 0)) * D s x) = _
  rw [hmul]
  dsimp only [e₀]
  by_cases hre : r = e₀ <;> by_cases hse : s = e₀
  · rw [hre, hse, hD00, sq]
    dsimp only [e₀]
    simp only [and_self, ↓reduceIte, mul_one]
  · have hse' : ¬ (r = ⟨0, hl⟩ ∧ s = ⟨0, hl⟩) := fun h ↦ hse h.2
    rw [hDe0 s hse, mul_zero]
    simp only [hse', ↓reduceIte, mul_zero]
  · have hre' : ¬ (r = ⟨0, hl⟩ ∧ s = ⟨0, hl⟩) := fun h ↦ hre h.1
    rw [hDe0 r hre, zero_mul]
    simp only [hre', ↓reduceIte, mul_zero]
  · have hre' : ¬ (r = ⟨0, hl⟩ ∧ s = ⟨0, hl⟩) := fun h ↦ hre h.1
    rw [hDe0 r hre, zero_mul]
    simp only [hre', ↓reduceIte, mul_zero]

/-- **Proposition 2.2**: for every `C ∈ \mathcal{U}_{cm}(l)`, the matrix
`D = upperCMTransform C` is upper triangular and invertible (`IsUnit D`), satisfies
`IsStandardCM (D * C * D⁻¹)`, and maps `\amalg_{l, 1}` under congruence to
`(∏_{i} C_{i+1, i}) ^ 2 • \amalg_{l, 1}` (`(a.9)`--`(a.11)` and `(3.18)`). -/
theorem prop2_2_upperCMHessenberg {l : ℕ} {C : Matrix (Fin l) (Fin l) ℝ}
    (hC : IsUpperCMHessenberg C) :
    let D := upperCMTransform C
    D.IsUpperTriangular ∧ IsUnit D ∧ IsStandardCM (D * C * D⁻¹) ∧
      ∀ hl : 0 < l, D * diagUnit l ⟨0, hl⟩ * Dᵀ =
        (∏ m : Fin (l - 1), C ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩) ^ 2 •
          diagUnit l ⟨0, hl⟩ := by
  dsimp only
  obtain ⟨hCM, hH, hsub⟩ := hC
  let D := upperCMTransform C
  have hUT : D.IsUpperTriangular := upperCMTransform_isUpperTriangular hH
  have hDdet : IsUnit D.det := by
    rw [det_upperCMTransform hH, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro m _
    exact pow_ne_zero _
      (hsub ⟨m.val, by have := m.isLt; omega⟩ (by dsimp only; have := m.isLt; omega))
  have hDunit : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr hDdet
  have hDCM : IsContractingInvertible (D * C * D⁻¹) := hCM.conj hDunit
  let c : Fin l → ℝ := -((stdLastRow l ᵥ* (C ^ l)) ᵥ* D⁻¹)
  have hmul : D * C = standardCM c * D := by
    ext i j
    have hDC : (D * C) i j = (stdLastRow l ᵥ* (C ^ (l - 1 - i.val + 1))) j := by
      rw [Matrix.mul_apply, pow_succ, ← Matrix.vecMul_vecMul, Matrix.vecMul_eq_sum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [D]
      rw [Pi.smul_apply, smul_eq_mul, upperCMTransform_apply]
    rw [hDC]
    by_cases hi0 : i.val = 0
    · have hl0 : 0 < l := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hexp : l - 1 - i.val + 1 = l := by have := i.isLt; omega
      rw [hexp, Matrix.mul_apply]
      have hrow0 : (∑ k : Fin l, standardCM c i k * D k j) = (-c ᵥ* D) j := by
        rw [Matrix.vecMul_eq_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, standardCM_apply]
        simp only [hi0, ↓reduceIte]
      rw [hrow0]
      dsimp only [c]
      rw [neg_neg, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul D hDdet, Matrix.vecMul_one]
    · have hexp : l - 1 - i.val + 1 = l - 1 - (i.val - 1) := by have := i.isLt; omega
      rw [hexp, Matrix.mul_apply, Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · dsimp only [D]
        simp [standardCM_apply, hi0, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
      · intro r _ hr
        have hr' : r.val ≠ i.val - 1 := fun h ↦ hr (Fin.ext h)
        have hne : i.val ≠ r.val + 1 := by omega
        simp [standardCM_apply, hi0, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hconj : D * C * D⁻¹ = standardCM c := by
    rw [hmul, Matrix.mul_assoc, Matrix.mul_nonsing_inv D hDdet, Matrix.mul_one]
  refine ⟨hUT, hDunit, ⟨hDCM, c, hconj⟩, fun hl ↦
    upperCMTransform_mul_diagUnit_mul_transpose hl hH⟩

end MainPrelims

end Papers.arxiv_2407_09901
