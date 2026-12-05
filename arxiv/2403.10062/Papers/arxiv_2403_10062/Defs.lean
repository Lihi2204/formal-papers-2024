module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Bensliman, Ameur Yagoub, Kamel
   Toumache, "Product of rectangular Toeplitz (Hankel) matrices", arXiv:2403.10062 (v1),
   https://arxiv.org/abs/2403.10062. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.Ring

/-!
# Definitions for Rectangular Asymmetric Toeplitz and Hankel Matrices

This module defines the basic matrix operators, parameterizations, and vector transforms used in
the study of products and isometric properties of rectangular asymmetric Toeplitz and Hankel
matrices over `ℂ`:

- Standard basis vectors `stdBasis`, rectangular identity `rectEye`, rectangular anti-diagonal
  exchange `rectExchange`, subdiagonal shift `lowerShift`, square anti-diagonal exchange
  `exchangeMat`, displacement operator `displacement`, and rank-one outer product `rankOne`.
- Rectangular asymmetric Toeplitz and Hankel predicates (`IsAsymToeplitz`,
  `IsZeroDiagAsymToeplitz`, `IsAsymHankel`, `IsZeroAntiDiagAsymHankel`) and explicit vector
  parameterizations (`asymToeplitz0`, `asymToeplitz`, `asymHankel0`, `asymHankel`).
- Auxiliary vector transforms `hatVec`, `sharpVec`, Euclidean norm squared `vecNormSq`, and the
  isometric matrix predicate `IsIsometricMatrix`.

## Main declarations

- `Papers.arxiv_2403_10062.stdBasis`, `Papers.arxiv_2403_10062.rectEye`,
  `Papers.arxiv_2403_10062.rectExchange`, `Papers.arxiv_2403_10062.lowerShift`,
  `Papers.arxiv_2403_10062.exchangeMat`, `Papers.arxiv_2403_10062.displacement`,
  `Papers.arxiv_2403_10062.rankOne`.
- `Papers.arxiv_2403_10062.IsAsymToeplitz`, `Papers.arxiv_2403_10062.IsAsymHankel`,
  `Papers.arxiv_2403_10062.asymToeplitz0`, `Papers.arxiv_2403_10062.asymToeplitz`,
  `Papers.arxiv_2403_10062.asymHankel0`, `Papers.arxiv_2403_10062.asymHankel`.
- `Papers.arxiv_2403_10062.hatVec`, `Papers.arxiv_2403_10062.sharpVec`,
  `Papers.arxiv_2403_10062.vecNormSq`, `Papers.arxiv_2403_10062.IsIsometricMatrix`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.10062v1`), Section 2
(`Preliminaries`, lines 72–175) and Section 4 (`isometry of asymmetric Toeplitz (Hankel) matrix`,
lines 697–708). Indexing is 0-based (`0, ..., n - 1`) consistently across all matrix and vector
definitions.
-/

@[expose] public section

namespace Papers.arxiv_2403_10062

open Matrix Complex

/-! ### 1. Standard Basis, Rectangular Identity/Exchange, Shifts, Displacement, and Outer Product -/

/-- The `i`-th standard basis vector `e_i ∈ ℂ^n`. -/
noncomputable def stdBasis (n : ℕ) (i : Fin n) : Fin n → ℂ :=
  Pi.single i 1

/-- Definitional expansion of `stdBasis`. -/
theorem stdBasis_def (n : ℕ) (i : Fin n) : stdBasis n i = Pi.single i 1 :=
  rfl

/-- Entrywise evaluation of `stdBasis`. -/
@[simp, grind =]
theorem stdBasis_apply (n : ℕ) (i j : Fin n) :
    stdBasis n i j = if j = i then 1 else 0 := by
  simp [stdBasis, Pi.single_apply]

/-- The rectangular `n × m` identity matrix `I_{n × m}` with `1` on the main diagonal `i = j` and
`0` elsewhere. -/
def rectEye (n m : ℕ) : Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

/-- Definitional expansion of `rectEye`. -/
theorem rectEye_def (n m : ℕ) :
    rectEye n m = Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0 :=
  rfl

/-- Entrywise formula for `rectEye`. -/
@[simp, grind =]
theorem rectEye_apply (n m : ℕ) (i : Fin n) (j : Fin m) :
    rectEye n m i j = if i.1 = j.1 then 1 else 0 :=
  rfl

/-- Square `rectEye n n` coincides with the identity matrix `1`. -/
@[simp]
theorem rectEye_self (n : ℕ) : rectEye n n = 1 := by
  ext i j
  simp [Matrix.one_apply, Fin.ext_iff]

/-- Conjugate transpose of `rectEye n m` is `rectEye m n`. -/
@[simp]
theorem rectEye_conjTranspose (n m : ℕ) : (rectEye n m)ᴴ = rectEye m n := by
  ext i j
  simp [eq_comm]

/-- The rectangular `n × m` anti-diagonal exchange matrix `J_{n × m}` with `1` where
`i + j = m - 1` (i.e. `i + j + 1 = m`) and `0` elsewhere. -/
def rectExchange (n m : ℕ) : Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun i j ↦ if i.1 + j.1 + 1 = m then 1 else 0

/-- Definitional expansion of `rectExchange`. -/
theorem rectExchange_def (n m : ℕ) :
    rectExchange n m = Matrix.of fun i j ↦ if i.1 + j.1 + 1 = m then 1 else 0 :=
  rfl

/-- Entrywise formula for `rectExchange`. -/
@[simp, grind =]
theorem rectExchange_apply (n m : ℕ) (i : Fin n) (j : Fin m) :
    rectExchange n m i j = if i.1 + j.1 + 1 = m then 1 else 0 :=
  rfl

/-- The `n × n` anti-diagonal exchange matrix `P_n`, implemented via `PaperLib.Matrix.reversal`. -/
def exchangeMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  PaperLib.Matrix.reversal n ℂ

/-- Definitional expansion of `exchangeMat`. -/
theorem exchangeMat_def (n : ℕ) : exchangeMat n = PaperLib.Matrix.reversal n ℂ :=
  rfl

/-- Entrywise formula for `exchangeMat`. -/
@[simp, grind =]
theorem exchangeMat_apply (n : ℕ) (i j : Fin n) :
    exchangeMat n i j = if Fin.rev i = j then 1 else 0 := by
  rw [exchangeMat_def, PaperLib.Matrix.reversal_apply]

/-- `exchangeMat n` is self-adjoint (`P_nᴴ = P_n`). -/
@[simp]
theorem exchangeMat_conjTranspose (n : ℕ) : (exchangeMat n)ᴴ = exchangeMat n := by
  ext i j
  simp only [conjTranspose_apply, exchangeMat_apply]
  have hiff : Fin.rev j = i ↔ Fin.rev i = j := by rw [Fin.rev_eq_iff, eq_comm]
  simp [hiff]

/-- `exchangeMat n` is involutive (`P_n * P_n = 1`). -/
@[simp]
theorem exchangeMat_mul_self (n : ℕ) : exchangeMat n * exchangeMat n = 1 :=
  PaperLib.Matrix.reversal_mul_self n ℂ

/-- Square `rectExchange n n` coincides with `exchangeMat n`. -/
@[simp]
theorem rectExchange_self (n : ℕ) : rectExchange n n = exchangeMat n := by
  ext i j
  simp only [rectExchange_apply, exchangeMat_apply, Fin.ext_iff, Fin.val_rev]
  have hi : i.1 < n := i.2
  have hj : j.1 < n := j.2
  have hiff : n - (i.1 + 1) = j.1 ↔ i.1 + j.1 + 1 = n := by omega
  simp [hiff]

/-- `rectExchange n m` equals `rectEye n m * exchangeMat m`. -/
theorem rectExchange_eq_rectEye_mul_exchangeMat (n m : ℕ) :
    rectExchange n m = rectEye n m * exchangeMat m := by
  ext i j
  rw [exchangeMat_def, PaperLib.Matrix.mul_reversal_apply, rectExchange_apply, rectEye_apply,
    Fin.val_rev]
  have hj : j.1 < m := j.2
  have hiff : i.1 + j.1 + 1 = m ↔ i.1 = m - (j.1 + 1) := by omega
  simp [hiff]

/-- The `n × n` lower (subdiagonal) shift matrix `S_n`, defined as the transpose of
`TauCeti.superdiagonalShift n`. -/
def lowerShift (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℂ)ᵀ

/-- Definitional expansion of `lowerShift`. -/
theorem lowerShift_def (n : ℕ) :
    lowerShift n = (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℂ)ᵀ :=
  rfl

/-- Entrywise formula for `lowerShift`: `(S_n)_{i, j} = 1` iff `i = j + 1`. -/
@[simp, grind =]
theorem lowerShift_apply (n : ℕ) (i j : Fin n) :
    lowerShift n i j = if i.1 = j.1 + 1 then 1 else 0 := by
  rw [lowerShift_def, Matrix.transpose_apply, TauCeti.superdiagonalShift_apply]

/-- Conjugate transpose of `lowerShift n` has `(S_nᴴ)_{i, j} = 1` iff `j = i + 1`. -/
@[grind =]
theorem lowerShift_conjTranspose_apply (n : ℕ) (i j : Fin n) :
    (lowerShift n)ᴴ i j = if j.1 = i.1 + 1 then 1 else 0 := by
  simp [conjTranspose_apply, lowerShift_apply]

/-- Entrywise formula for `k`-th power `(lowerShift n) ^ k`. -/
@[simp, grind =]
theorem lowerShift_pow_apply (n k : ℕ) (i j : Fin n) :
    (lowerShift n ^ k) i j = if j.1 + k = i.1 then 1 else 0 := by
  rw [lowerShift_def, ← Matrix.transpose_pow, Matrix.transpose_apply,
    PaperLib.Matrix.superdiagonalShift_pow_apply]

/-- Entrywise formula for conjugate transpose of `(lowerShift n) ^ k`. -/
@[grind =]
theorem lowerShift_pow_conjTranspose_apply (n k : ℕ) (i j : Fin n) :
    ((lowerShift n ^ k)ᴴ) i j = if i.1 + k = j.1 then 1 else 0 := by
  simp [conjTranspose_apply, lowerShift_pow_apply]

/-- `lowerShift n` is nilpotent of index `n`: `S_n ^ n = 0`. -/
@[simp]
theorem lowerShift_pow_self (n : ℕ) : lowerShift n ^ n = 0 := by
  ext i j
  rw [lowerShift_pow_apply, Matrix.zero_apply, ite_eq_right_iff]
  intro h
  have hi : i.1 < n := i.2
  omega

/-- The displacement operator `Δ A = A - S_n A S_mᴴ` for `A : Matrix (Fin n) (Fin m) ℂ`. -/
def displacement {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) : Matrix (Fin n) (Fin m) ℂ :=
  A - lowerShift n * A * (lowerShift m)ᴴ

/-- Definitional expansion of `displacement`. -/
theorem displacement_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    displacement A = A - lowerShift n * A * (lowerShift m)ᴴ :=
  rfl

/-- `displacement` is additive. -/
theorem displacement_add {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℂ) :
    displacement (A + B) = displacement A + displacement B := by
  simp only [displacement_def, Matrix.mul_add, Matrix.add_mul]
  abel

/-- `displacement` preserves subtraction. -/
theorem displacement_sub {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℂ) :
    displacement (A - B) = displacement A - displacement B := by
  simp only [displacement_def, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- `displacement` commutes with scalar multiplication. -/
theorem displacement_smul {n m : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin m) ℂ) :
    displacement (c • A) = c • displacement A := by
  simp only [displacement_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- `displacement 0 = 0`. -/
@[simp]
theorem displacement_zero (n m : ℕ) : displacement (0 : Matrix (Fin n) (Fin m) ℂ) = 0 := by
  simp [displacement_def]

/-- The rank-one outer product `x ⊗ y` on `ℂ^n × ℂ^m`, with entries
`(x ⊗ y)_{i, j} = x_i * star y_j`, so that `(x ⊗ y) z = ⟨z, y⟩ x`. -/
def rankOne {n m : ℕ} (x : Fin n → ℂ) (y : Fin m → ℂ) : Matrix (Fin n) (Fin m) ℂ :=
  Matrix.vecMulVec x (star y)

/-- Definitional expansion of `rankOne`. -/
theorem rankOne_def {n m : ℕ} (x : Fin n → ℂ) (y : Fin m → ℂ) :
    rankOne x y = Matrix.vecMulVec x (star y) :=
  rfl

/-- Entrywise evaluation of `rankOne`. -/
@[simp, grind =]
theorem rankOne_apply {n m : ℕ} (x : Fin n → ℂ) (y : Fin m → ℂ) (i : Fin n) (j : Fin m) :
    rankOne x y i j = x i * star (y j) :=
  rfl

/-- Conjugate transpose of `rankOne x y` is `rankOne y x`. -/
@[simp]
theorem rankOne_conjTranspose {n m : ℕ} (x : Fin n → ℂ) (y : Fin m → ℂ) :
    (rankOne x y)ᴴ = rankOne y x := by
  ext i j
  simp [conjTranspose_apply, rankOne_apply, mul_comm]

/-! ### 2. Rectangular Asymmetric Toeplitz and Hankel Matrices -/

/-- A rectangular matrix `A : Matrix (Fin n) (Fin m) ℂ` is **asymmetric Toeplitz** (`A ∈ T(n, m)`)
if its entries are constant along every diagonal `(i : ℤ) - j`. -/
def IsAsymToeplitz {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) : Prop :=
  ∀ i i' : Fin n, ∀ j j' : Fin m, (i : ℤ) - j = (i' : ℤ) - j' → A i j = A i' j'

/-- Definitional expansion of `IsAsymToeplitz`. -/
theorem isAsymToeplitz_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    IsAsymToeplitz A ↔
      ∀ i i' : Fin n, ∀ j j' : Fin m, (i : ℤ) - j = (i' : ℤ) - j' → A i j = A i' j' :=
  Iff.rfl

/-- For square matrices, `IsAsymToeplitz` coincides with `Matrix.IsToeplitz`. -/
theorem isAsymToeplitz_sq_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsAsymToeplitz A ↔ A.IsToeplitz :=
  ⟨fun h i j i' j' hij ↦ h i i' j j' hij, fun h i i' j j' hij ↦ h i j i' j' hij⟩

/-- A matrix `A : Matrix (Fin n) (Fin m) ℂ` belongs to `T₀(n, m)` if it is asymmetric Toeplitz
and has zero main diagonal (`A_{i, i} = 0`). -/
def IsZeroDiagAsymToeplitz {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) : Prop :=
  IsAsymToeplitz A ∧ ∀ (i : Fin n) (j : Fin m), i.1 = j.1 → A i j = 0

/-- A rectangular matrix `H : Matrix (Fin n) (Fin m) ℂ` is **asymmetric Hankel** (`H ∈ H(n, m)`)
if its entries are constant along every anti-diagonal `i + j`. -/
def IsAsymHankel {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ) : Prop :=
  ∀ i i' : Fin n, ∀ j j' : Fin m, i.1 + j.1 = i'.1 + j'.1 → H i j = H i' j'

/-- Definitional expansion of `IsAsymHankel`. -/
theorem isAsymHankel_def {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ) :
    IsAsymHankel H ↔
      ∀ i i' : Fin n, ∀ j j' : Fin m, i.1 + j.1 = i'.1 + j'.1 → H i j = H i' j' :=
  Iff.rfl

/-- A matrix `H : Matrix (Fin n) (Fin m) ℂ` belongs to `H₀(n, m)` if it is asymmetric Hankel
and vanishes on the main anti-diagonal `i + j = m - 1`. -/
def IsZeroAntiDiagAsymHankel {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ) : Prop :=
  IsAsymHankel H ∧ ∀ (i : Fin n) (j : Fin m), i.1 + j.1 + 1 = m → H i j = 0

/-- The zero-diagonal asymmetric Toeplitz matrix `A(a, α) ∈ T₀(n, m)` generated by subdiagonal
vector `a : Fin n → ℂ` and superdiagonal vector `α : Fin m → ℂ` (ignoring `a 0` and `α 0`). -/
def asymToeplitz0 {n m : ℕ} (a : Fin n → ℂ) (α : Fin m → ℂ) : Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun i j ↦
    if h₁ : j.1 < i.1 then a ⟨i.1 - j.1, by omega⟩
    else if h₂ : i.1 < j.1 then star (α ⟨j.1 - i.1, by omega⟩)
    else 0

/-- Definitional expansion of `asymToeplitz0`. -/
theorem asymToeplitz0_def {n m : ℕ} (a : Fin n → ℂ) (α : Fin m → ℂ) :
    asymToeplitz0 a α = Matrix.of fun i j ↦
      if h₁ : j.1 < i.1 then a ⟨i.1 - j.1, by omega⟩
      else if h₂ : i.1 < j.1 then star (α ⟨j.1 - i.1, by omega⟩)
      else 0 :=
  rfl

/-- Diagonal entry of `asymToeplitz0` is `0`. -/
@[simp, grind =]
theorem asymToeplitz0_apply_diag {n m : ℕ} (a : Fin n → ℂ) (α : Fin m → ℂ)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) :
    asymToeplitz0 a α i j = 0 := by
  simp [asymToeplitz0_def, hij]

/-- Subdiagonal entry (`j < i`) of `asymToeplitz0`. -/
theorem asymToeplitz0_apply_lower {n m : ℕ} (a : Fin n → ℂ) (α : Fin m → ℂ)
    {i : Fin n} {j : Fin m} (hij : j.1 < i.1) :
    asymToeplitz0 a α i j = a ⟨i.1 - j.1, by omega⟩ := by
  simp [asymToeplitz0_def, hij]

/-- Superdiagonal entry (`i < j`) of `asymToeplitz0`. -/
theorem asymToeplitz0_apply_upper {n m : ℕ} (a : Fin n → ℂ) (α : Fin m → ℂ)
    {i : Fin n} {j : Fin m} (hij : i.1 < j.1) :
    asymToeplitz0 a α i j = star (α ⟨j.1 - i.1, by omega⟩) := by
  have hnot : ¬ j.1 < i.1 := by omega
  simp [asymToeplitz0_def, hnot, hij]

/-- Conjugate transpose of `asymToeplitz0 a α` is `asymToeplitz0 α a`. -/
@[simp]
theorem asymToeplitz0_conjTranspose {n m : ℕ} (a : Fin n → ℂ) (α : Fin m → ℂ) :
    (asymToeplitz0 a α)ᴴ = asymToeplitz0 α a := by
  ext i j
  rw [conjTranspose_apply]
  by_cases hlt : i.1 < j.1
  · rw [asymToeplitz0_apply_lower a α hlt, asymToeplitz0_apply_upper α a hlt]
  · by_cases hgt : j.1 < i.1
    · rw [asymToeplitz0_apply_upper a α hgt, asymToeplitz0_apply_lower α a hgt, star_star]
    · have heq : i.1 = j.1 := by omega
      rw [asymToeplitz0_apply_diag a α heq.symm, asymToeplitz0_apply_diag α a heq, star_zero]

/-- General asymmetric Toeplitz matrix `A(a, α) + a₀ I_{n × m}` with main diagonal `a₀ : ℂ`. -/
def asymToeplitz {n m : ℕ} (a₀ : ℂ) (a : Fin n → ℂ) (α : Fin m → ℂ) :
    Matrix (Fin n) (Fin m) ℂ :=
  asymToeplitz0 a α + a₀ • rectEye n m

/-- Definitional expansion of `asymToeplitz`. -/
theorem asymToeplitz_def {n m : ℕ} (a₀ : ℂ) (a : Fin n → ℂ) (α : Fin m → ℂ) :
    asymToeplitz a₀ a α = asymToeplitz0 a α + a₀ • rectEye n m :=
  rfl

/-- Diagonal entry of `asymToeplitz` is `a₀`. -/
@[simp, grind =]
theorem asymToeplitz_apply_diag {n m : ℕ} (a₀ : ℂ) (a : Fin n → ℂ) (α : Fin m → ℂ)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) :
    asymToeplitz a₀ a α i j = a₀ := by
  simp only [asymToeplitz_def, asymToeplitz0_apply_diag a α hij, Matrix.add_apply,
    Matrix.smul_apply, rectEye_apply, hij, ↓reduceIte, smul_eq_mul, mul_one, zero_add]

/-- Subdiagonal entry (`j < i`) of `asymToeplitz`. -/
theorem asymToeplitz_apply_lower {n m : ℕ} (a₀ : ℂ) (a : Fin n → ℂ) (α : Fin m → ℂ)
    {i : Fin n} {j : Fin m} (hij : j.1 < i.1) :
    asymToeplitz a₀ a α i j = a ⟨i.1 - j.1, by omega⟩ := by
  have hne : i.1 ≠ j.1 := by omega
  simp only [asymToeplitz_def, asymToeplitz0_apply_lower a α hij, Matrix.add_apply,
    Matrix.smul_apply, rectEye_apply, hne, ↓reduceIte, smul_zero, add_zero]

/-- Superdiagonal entry (`i < j`) of `asymToeplitz`. -/
theorem asymToeplitz_apply_upper {n m : ℕ} (a₀ : ℂ) (a : Fin n → ℂ) (α : Fin m → ℂ)
    {i : Fin n} {j : Fin m} (hij : i.1 < j.1) :
    asymToeplitz a₀ a α i j = star (α ⟨j.1 - i.1, by omega⟩) := by
  have hne : i.1 ≠ j.1 := by omega
  simp only [asymToeplitz_def, asymToeplitz0_apply_upper a α hij, Matrix.add_apply,
    Matrix.smul_apply, rectEye_apply, hne, ↓reduceIte, smul_zero, add_zero]

/-- Every `asymToeplitz0 a α` satisfies `IsAsymToeplitz`. -/
theorem isAsymToeplitz_asymToeplitz0 {n m : ℕ} (a : Fin n → ℂ) (α : Fin m → ℂ) :
    IsAsymToeplitz (asymToeplitz0 a α) := by
  intro i i' j j' hij
  by_cases hlt : j.1 < i.1
  · have hlt' : j'.1 < i'.1 := by omega
    rw [asymToeplitz0_apply_lower a α hlt, asymToeplitz0_apply_lower a α hlt']
    congr 1; ext; dsimp; omega
  · by_cases hgt : i.1 < j.1
    · have hgt' : i'.1 < j'.1 := by omega
      rw [asymToeplitz0_apply_upper a α hgt, asymToeplitz0_apply_upper a α hgt']
      congr 2; ext; dsimp; omega
    · have heq : i.1 = j.1 := by omega
      have heq' : i'.1 = j'.1 := by omega
      rw [asymToeplitz0_apply_diag a α heq, asymToeplitz0_apply_diag a α heq']

/-- `rectEye n m` satisfies `IsAsymToeplitz`. -/
theorem isAsymToeplitz_rectEye (n m : ℕ) : IsAsymToeplitz (rectEye n m) := by
  intro i i' j j' hij
  simp only [rectEye_apply]
  have hiff : i.1 = j.1 ↔ i'.1 = j'.1 := by omega
  simp [hiff]

/-- Every `asymToeplitz a₀ a α` satisfies `IsAsymToeplitz`. -/
theorem isAsymToeplitz_asymToeplitz {n m : ℕ} (a₀ : ℂ) (a : Fin n → ℂ) (α : Fin m → ℂ) :
    IsAsymToeplitz (asymToeplitz a₀ a α) := by
  intro i i' j j' hij
  rw [asymToeplitz_def, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    isAsymToeplitz_asymToeplitz0 a α i i' j j' hij, isAsymToeplitz_rectEye n m i i' j j' hij]

/-- Zero-anti-diagonal asymmetric Hankel matrix `H(a, α) ∈ H₀(n, m)`. -/
def asymHankel0 {n m : ℕ} (a : Fin m → ℂ) (α : Fin n → ℂ) : Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun i j ↦
    if h₁ : i.1 + j.1 + 1 < m then a ⟨i.1 + j.1 + 1, h₁⟩
    else if h₂ : m ≤ i.1 + j.1 then star (α ⟨i.1 + j.1 + 1 - m, by omega⟩)
    else 0

/-- General asymmetric Hankel matrix `H(a, α) + a₀ J_{n × m}`. -/
def asymHankel {n m : ℕ} (a₀ : ℂ) (a : Fin m → ℂ) (α : Fin n → ℂ) :
    Matrix (Fin n) (Fin m) ℂ :=
  asymHankel0 a α + a₀ • rectExchange n m

/-! ### 3. Canonical Parameter Extraction for `A ∈ T(n, m)` -/

/-- The `(0, 0)` diagonal entry `a₀` of `A : Matrix (Fin n) (Fin m) ℂ` (for `n, m ≥ 1`). -/
def diagEntry {n m : ℕ} [NeZero n] [NeZero m] (A : Matrix (Fin n) (Fin m) ℂ) : ℂ :=
  A 0 0

/-- Definitional expansion of `diagEntry`. -/
theorem diagEntry_def {n m : ℕ} [NeZero n] [NeZero m] (A : Matrix (Fin n) (Fin m) ℂ) :
    diagEntry A = A 0 0 :=
  rfl

/-- The subdiagonal parameter vector `a = (0, A_{1,0}, ..., A_{n-1,0})^T ∈ ℂ^n`. -/
def colVec {n m : ℕ} [NeZero m] (A : Matrix (Fin n) (Fin m) ℂ) : Fin n → ℂ :=
  fun i ↦ if i.1 = 0 then 0 else A i 0

/-- Definitional expansion of `colVec`. -/
theorem colVec_def {n m : ℕ} [NeZero m] (A : Matrix (Fin n) (Fin m) ℂ) :
    colVec A = fun i ↦ if i.1 = 0 then 0 else A i 0 :=
  rfl

/-- The superdiagonal parameter vector `α = (0, star A_{0,1}, ..., star A_{0,m-1})^T ∈ ℂ^m`. -/
def rowVec {n m : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin m) ℂ) : Fin m → ℂ :=
  fun j ↦ if j.1 = 0 then 0 else star (A 0 j)

/-- Definitional expansion of `rowVec`. -/
theorem rowVec_def {n m : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin m) ℂ) :
    rowVec A = fun j ↦ if j.1 = 0 then 0 else star (A 0 j) :=
  rfl

@[simp]
theorem colVec_zero {n m : ℕ} [NeZero n] [NeZero m] (A : Matrix (Fin n) (Fin m) ℂ) :
    colVec A 0 = 0 := by
  simp [colVec]

@[simp]
theorem rowVec_zero {n m : ℕ} [NeZero n] [NeZero m] (A : Matrix (Fin n) (Fin m) ℂ) :
    rowVec A 0 = 0 := by
  simp [rowVec]

/-- Every `A` satisfying `IsAsymToeplitz A` decomposes as
`asymToeplitz (diagEntry A) (colVec A) (rowVec A)`. -/
theorem IsAsymToeplitz.eq_asymToeplitz {n m : ℕ} [NeZero n] [NeZero m]
    {A : Matrix (Fin n) (Fin m) ℂ} (hA : IsAsymToeplitz A) :
    A = asymToeplitz (diagEntry A) (colVec A) (rowVec A) := by
  ext i j
  by_cases hlt : j.1 < i.1
  · rw [asymToeplitz_apply_lower _ _ _ hlt, colVec]
    have hne : i.1 - j.1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    exact hA i ⟨i.1 - j.1, by omega⟩ j 0 (by dsimp; omega)
  · by_cases hgt : i.1 < j.1
    · rw [asymToeplitz_apply_upper _ _ _ hgt, rowVec]
      have hne : j.1 - i.1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, star_star]
      exact hA i 0 j ⟨j.1 - i.1, by omega⟩ (by dsimp; omega)
    · have heq : i.1 = j.1 := by omega
      rw [asymToeplitz_apply_diag _ _ _ heq, diagEntry]
      exact hA i 0 j 0 (by dsimp; omega)

/-! ### 4. Auxiliary Vector Transforms `hatVec`, `sharpVec`, Norm Squared, and Isometry -/

/-- The reversed/combined vector transform `α̂_{(m, n)} ∈ ℂ^n` from Lemma 2.4(1):
- if `n ≤ m`: `(0, star α_{m-1}, ..., star α_{m-n+1})^T`;
- if `m < n`: `(0, star α_{m-1}, ..., star α_1, 0, a_1, ..., a_{n-m-1})^T`. -/
def hatVec (m n : ℕ) (α : Fin m → ℂ) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦
    if h0 : i.1 = 0 then 0
    else if hlt : i.1 < m then star (α ⟨m - i.1, by omega⟩)
    else if i.1 = m then 0
    else a ⟨i.1 - m, by omega⟩

/-- Definitional expansion of `hatVec`. -/
theorem hatVec_def (m n : ℕ) (α : Fin m → ℂ) (a : Fin n → ℂ) :
    hatVec m n α a = fun i ↦
      if h0 : i.1 = 0 then 0
      else if hlt : i.1 < m then star (α ⟨m - i.1, by omega⟩)
      else if i.1 = m then 0
      else a ⟨i.1 - m, by omega⟩ :=
  rfl

@[simp]
theorem hatVec_apply_zero (m n : ℕ) [NeZero n] (α : Fin m → ℂ) (a : Fin n → ℂ) :
    hatVec m n α a 0 = 0 := by
  simp [hatVec_def]

theorem hatVec_apply_of_lt {m n : ℕ} (α : Fin m → ℂ) (a : Fin n → ℂ)
    {i : Fin n} (h0 : 0 < i.1) (hlt : i.1 < m) :
    hatVec m n α a i = star (α ⟨m - i.1, by omega⟩) := by
  simp [hatVec_def, show i.1 ≠ 0 by omega, hlt]

theorem hatVec_apply_of_eq {m n : ℕ} (α : Fin m → ℂ) (a : Fin n → ℂ)
    {i : Fin n} (heq : i.1 = m) :
    hatVec m n α a i = 0 := by
  rw [hatVec_def]
  dsimp only
  split_ifs <;> first | rfl | omega

theorem hatVec_apply_of_gt {m n : ℕ} (α : Fin m → ℂ) (a : Fin n → ℂ)
    {i : Fin n} (hgt : m < i.1) :
    hatVec m n α a i = a ⟨i.1 - m, by omega⟩ := by
  rw [hatVec_def]
  dsimp only
  split_ifs <;> first | rfl | omega

/-- The truncated/zero-padded vector transform `a_{(n, m)}^♯ ∈ ℂ^m` from Lemma 2.4(5):
`(0, a_1, ..., a_{min(n, m) - 1}, 0, ..., 0)^T`. -/
def sharpVec (n m : ℕ) (a : Fin n → ℂ) : Fin m → ℂ :=
  fun j ↦
    if j.1 = 0 then 0
    else if hlt : j.1 < n then a ⟨j.1, hlt⟩
    else 0

/-- Definitional expansion of `sharpVec`. -/
theorem sharpVec_def (n m : ℕ) (a : Fin n → ℂ) :
    sharpVec n m a = fun j ↦
      if j.1 = 0 then 0
      else if hlt : j.1 < n then a ⟨j.1, hlt⟩
      else 0 :=
  rfl

@[simp]
theorem sharpVec_apply_zero (n m : ℕ) [NeZero m] (a : Fin n → ℂ) :
    sharpVec n m a 0 = 0 := by
  simp [sharpVec_def]

theorem sharpVec_apply_of_lt {n m : ℕ} (a : Fin n → ℂ) {j : Fin m}
    (h0 : 0 < j.1) (hlt : j.1 < n) :
    sharpVec n m a j = a ⟨j.1, hlt⟩ := by
  simp [sharpVec_def, show j.1 ≠ 0 by omega, hlt]

theorem sharpVec_apply_of_ge {n m : ℕ} (a : Fin n → ℂ) {j : Fin m} (hge : n ≤ j.1) :
    sharpVec n m a j = 0 := by
  rw [sharpVec_def]
  dsimp only
  split_ifs <;> first | rfl | omega

/-- The squared Euclidean norm `‖a‖² = ∑_{i=1}^{n-1} |a_i|²` of `a = (0, a_1, ..., a_{n-1})^T`. -/
noncomputable def vecNormSq {n : ℕ} (a : Fin n → ℂ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1), Complex.normSq (a i)

/-- Definitional expansion of `vecNormSq`. -/
theorem vecNormSq_def {n : ℕ} (a : Fin n → ℂ) :
    vecNormSq a = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1), Complex.normSq (a i) :=
  rfl

/-- A rectangular matrix `A : Matrix (Fin n) (Fin m) ℂ` is **isometric** if `Aᴴ * A = 1`. -/
def IsIsometricMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) : Prop :=
  Aᴴ * A = 1

/-- Definitional expansion of `IsIsometricMatrix`. -/
theorem isIsometricMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    IsIsometricMatrix A ↔ Aᴴ * A = 1 :=
  Iff.rfl

end Papers.arxiv_2403_10062
