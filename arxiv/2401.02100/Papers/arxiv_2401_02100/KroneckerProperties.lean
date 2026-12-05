module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ron Ofir and Michael Margaliot, "Multiplicative and additive compounds via Kronecker products and
Kronecker sums", arXiv:2401.02100, https://arxiv.org/abs/2401.02100. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2401_02100.AdditiveCompound
public import Papers.arxiv_2401_02100.LexIndex
public import Papers.arxiv_2401_02100.TransformMatrices

import PaperLib.Analysis.Matrix.OrderedSchur
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Kronecker Product and Kronecker Sum Calculus (Sections 2.2 and 2.3)

This module formalizes Sections 2.2 ("Kronecker product") and 2.3 ("The Kronecker sum") of Ofir
and Margaliot (`main.tex`, lines 437–602) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2401_02100.kroneckerLex_add`, `add_kroneckerLex`, `kroneckerLex_assoc`,
  `kroneckerLex_transpose`, `kroneckerLex_one`, `kroneckerLex_mul_kroneckerLex`:
  distributivity, associativity, transposition, identity, and mixed-product property
  `\eqref{eq:mixed_prod}` of `kroneckerLex`.
* `Papers.arxiv_2401_02100.vecLex_inj`, `vecLex_mul_add_mul`, `sylvester_eq_iff`:
  column-stacking vectorization injectivity and Sylvester equation equivalence
  `\eqref{eq:vecxvecc}`, `\eqref{eq:btvec}`.
* `Papers.arxiv_2401_02100.exp_kroneckerSumLex`, `kroneckerFamilyLex`, `kroneckerSumFamily`,
  `exp_kroneckerSumFamily`: matrix exponential formulas `\eqref{eq:exp2}` and
  `\eqref{eq:kron_exp}` for binary and `s`-fold Kronecker sums.
* `Papers.arxiv_2401_02100.kroneckerPowerLex_one`, `kroneckerPowerLex_succ`,
  `kroneckerPowerLex_mul`, `kroneckerPowerLex_mulVec_kronVec`,
  `charpoly_kroneckerPowerLex_complex`, `roots_charpoly_kroneckerPowerLex_complex`,
  `kroneckerSumPower_one`, `kroneckerSumPower_two`, `kroneckerSumPower_eq_sum_family`,
  `kroneckerSumPower_mulVec_kronVec`, `charpoly_kroneckerSumPower_complex`,
  `roots_charpoly_kroneckerSumPower_complex`: recurrences, tensor actions, and complex
  eigenvalues of `kroneckerPowerLex` and `kroneckerSumPower`.
* `Papers.arxiv_2401_02100.example_multi_mixed`, `example_mixed`: worked `4 × 4` block-diagonal
  calculations (`\label{exa:multi_mixed}` and `\label{exa:mixed}`).

## Source correspondence

Corresponds to `main.tex` lines 437–602:
* Section 2.2 (L437–538): Kronecker product properties, `\eqref{eq:mixed_prod}`,
  `\eqref{eq:vecxvecc}`, `\eqref{eq:exp2}`, `\eqref{eq:kron_exp}`, `k`-th Kronecker power
  recurrence and eigenvalues, and Example 1.
* Section 2.3 (L543–601): Kronecker sum definition, `\eqref{eq:btvec}`, Example 2, `k`-th
  Kronecker sum `\eqref{eq:def_k_kron_sum}`, and eigenvalues.
-/

public section

namespace Papers.arxiv_2401_02100

open scoped Matrix Kronecker Polynomial

/-! ### 1. Basic `kroneckerLex` and `kroneckerSumLex` identities (Sections 2.2–2.3) -/

section BasicKronecker

/-- Entrywise ring-homomorphism compatibility for `kroneckerLex`. -/
theorem map_kroneckerLex {R S : Type*} [Mul R] [Mul S] (φ : R →ₙ* S) {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    (kroneckerLex A B).map φ = kroneckerLex (A.map φ) (B.map φ) := by
  refine Matrix.ext fun r c ↦ ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨k, ℓ⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp [Matrix.map_apply, map_mul]

/-- Right distributivity of `kroneckerLex`: `A ⊗ (B + C) = A ⊗ B + A ⊗ C` (L453). -/
theorem kroneckerLex_add {R : Type*} [NonUnitalNonAssocSemiring R] {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B C : Matrix (Fin p) (Fin q) R) :
    kroneckerLex A (B + C) = kroneckerLex A B + kroneckerLex A C := by
  refine Matrix.ext fun r c ↦ ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨k, ℓ⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp [Matrix.add_apply, mul_add]

/-- Left distributivity of `kroneckerLex`: `(B + C) ⊗ A = B ⊗ A + C ⊗ A` (L454). -/
theorem add_kroneckerLex {R : Type*} [NonUnitalNonAssocSemiring R] {m n p q : ℕ}
    (B C : Matrix (Fin m) (Fin n) R) (A : Matrix (Fin p) (Fin q) R) :
    kroneckerLex (B + C) A = kroneckerLex B A + kroneckerLex C A := by
  refine Matrix.ext fun r c ↦ ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨k, ℓ⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp [Matrix.add_apply, add_mul]

/-- Associativity of `kroneckerLex`: `(A ⊗ B) ⊗ C = A ⊗ (B ⊗ C)` up to `finCongr (mul_assoc _ _ _)`
(L459). -/
theorem kroneckerLex_assoc {R : Type*} [Semigroup R] {m n p q r s : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
    (C : Matrix (Fin r) (Fin s) R) :
    kroneckerLex (kroneckerLex A B) C =
      (kroneckerLex A (kroneckerLex B C)).submatrix
        (finCongr (mul_assoc m p r)) (finCongr (mul_assoc n q s)) := by
  refine Matrix.ext fun row col ↦ ?_
  obtain ⟨⟨ij, k⟩, rfl⟩ := finProdFinEquiv.surjective row
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective ij
  obtain ⟨⟨i'j', k'⟩, rfl⟩ := finProdFinEquiv.surjective col
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective i'j'
  have hrow : finCongr (mul_assoc m p r) (finProdFinEquiv (finProdFinEquiv (i, j), k)) =
      finProdFinEquiv (i, finProdFinEquiv (j, k)) := by
    ext; simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]; ring
  have hcol : finCongr (mul_assoc n q s) (finProdFinEquiv (finProdFinEquiv (i', j'), k')) =
      finProdFinEquiv (i', finProdFinEquiv (j', k')) := by
    ext; simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]; ring
  rw [Matrix.submatrix_apply, hrow, hcol]
  simp only [kroneckerLex_apply, mul_assoc]

/-- Transposition distributes over `kroneckerLex`: `(A ⊗ B)ᵀ = Aᵀ ⊗ Bᵀ` (L463). -/
@[simp]
theorem kroneckerLex_transpose {R : Type*} [Mul R] {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    (kroneckerLex A B)ᵀ = kroneckerLex Aᵀ Bᵀ := by
  rw [kroneckerLex_def, Matrix.transpose_submatrix, Matrix.transpose_kronecker, kroneckerLex_def]

/-- Kronecker product of identity matrices is the identity matrix: `I_m ⊗ I_n = I_{mn}`. -/
@[simp]
theorem kroneckerLex_one {R : Type*} [MulZeroOneClass R] (m n : ℕ) :
    kroneckerLex (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [kroneckerLex_def, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **Mixed-product property (`\eqref{eq:mixed_prod}`).** Over a commutative semiring,
`(A ⊗ B)(C ⊗ D) = (AC) ⊗ (BD)`. -/
theorem kroneckerLex_mul_kroneckerLex {R : Type*} [CommSemiring R] {l m n p q r : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin p) (Fin q) R)
    (C : Matrix (Fin m) (Fin n) R) (D : Matrix (Fin q) (Fin r) R) :
    kroneckerLex A B * kroneckerLex C D = kroneckerLex (A * C) (B * D) := by
  rw [kroneckerLex_def, kroneckerLex_def, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    kroneckerLex_def]

/-- Expansion of `kroneckerSumLex A B` as `A ⊗ I_n + I_m ⊗ B` (L547). -/
theorem kroneckerSumLex_eq_kroneckerLex_add {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    kroneckerSumLex A B =
      kroneckerLex A (1 : Matrix (Fin n) (Fin n) R) +
        kroneckerLex (1 : Matrix (Fin m) (Fin m) R) B := by
  refine Matrix.ext fun r c ↦ ?_
  simp [kroneckerSumLex_def, kroneckerLex_def, Matrix.kroneckerSum_def]

/-- Entrywise evaluation of `kroneckerSumLex A B` at lexicographical product indices. -/
@[simp, grind =]
theorem kroneckerSumLex_apply {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R)
    (i k : Fin m) (j ℓ : Fin n) :
    kroneckerSumLex A B (finProdFinEquiv (i, j)) (finProdFinEquiv (k, ℓ)) =
      (if j = ℓ then A i k else 0) + (if i = k then B j ℓ else 0) := by
  simp [kroneckerSumLex_def]

/-- Transposition distributes over `kroneckerSumLex`: `(A ⊕ B)ᵀ = Aᵀ ⊕ Bᵀ`. -/
@[simp]
theorem kroneckerSumLex_transpose {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    (kroneckerSumLex A B)ᵀ = kroneckerSumLex Aᵀ Bᵀ := by
  rw [kroneckerSumLex_def, Matrix.transpose_submatrix, Matrix.transpose_kroneckerSum,
    kroneckerSumLex_def]

/-- The summands `A ⊗ I_n` and `I_m ⊗ B` of `kroneckerSumLex A B` commute (L485). -/
theorem commute_kroneckerLex_one_one_kroneckerLex {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    Commute (kroneckerLex A (1 : Matrix (Fin n) (Fin n) R))
      (kroneckerLex (1 : Matrix (Fin m) (Fin m) R) B) := by
  rw [Commute, SemiconjBy, kroneckerLex_mul_kroneckerLex, kroneckerLex_mul_kroneckerLex,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

end BasicKronecker

/-! ### 2. Column-stacking vectorization and Sylvester equations (`\eqref{eq:vecxvecc}`) -/

section Vectorization

/-- Injectivity of `vecLex`: `vecLex X = vecLex Y ↔ X = Y`. -/
theorem vecLex_inj {R : Type*} {n m : ℕ} {X Y : Matrix (Fin n) (Fin m) R} :
    vecLex X = vecLex Y ↔ X = Y := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hji := congr_fun h (finProdFinEquiv (j, i))
  simpa using hji

/-- **Sylvester vectorization identity (`\eqref{eq:vecxvecc}`, `\eqref{eq:btvec}`).**
For `A : Matrix (Fin n) (Fin n) R`, `B : Matrix (Fin m) (Fin m) R`, and
`X : Matrix (Fin n) (Fin m) R`, `(Bᵀ ⊕ A) vec(X) = vec(AX + XB)`. -/
theorem vecLex_mul_add_mul {R : Type*} [CommSemiring R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R)
    (X : Matrix (Fin n) (Fin m) R) :
    kroneckerSumLex Bᵀ A *ᵥ vecLex X = vecLex (A * X + X * B) := by
  have hvec := Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec A Bᵀ X
  rw [Matrix.transpose_transpose] at hvec
  ext idx
  have hidx := congr_fun hvec (finProdFinEquiv.symm idx)
  rw [vecLex_def, vecLex_def, Function.comp_apply, hidx]
  simp only [kroneckerSumLex_def, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    Function.comp_apply]
  exact Equiv.sum_comp finProdFinEquiv.symm fun p : Fin m × Fin n ↦
    Matrix.kroneckerSum Bᵀ A (finProdFinEquiv.symm idx) p * X.vec p

/-- **Sylvester matrix equation equivalence (`\eqref{eq:vecxvecc}`, `\eqref{eq:btvec}`).**
`AX + XB = C` holds if and only if `((I_m ⊗ A) + (Bᵀ ⊗ I_n)) vec(X) = vec(C)`. -/
theorem sylvester_eq_iff {R : Type*} [CommSemiring R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R)
    (X C : Matrix (Fin n) (Fin m) R) :
    A * X + X * B = C ↔ kroneckerSumLex Bᵀ A *ᵥ vecLex X = vecLex C := by
  rw [vecLex_mul_add_mul, vecLex_inj]

end Vectorization

/-! ### 3. Matrix exponentials of Kronecker sums (`\eqref{eq:exp2}`, `\eqref{eq:kron_exp}`) -/

section KroneckerExponential

open scoped Matrix.Norms.Operator

private lemma exp_comp_of_pow {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ →L[ℝ]
    Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hpow : ∀ k : ℕ, B ^ k = L (A ^ k)) :
    NormedSpace.exp B = L (NormedSpace.exp A) := by
  have hsum : Summable fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • A ^ k := by
    have hs := NormedSpace.expSeries_summable (𝕂 := ℝ) A
    simp only [NormedSpace.expSeries_apply_eq] at hs
    exact hs
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), NormedSpace.exp_eq_tsum (𝕂 := ℝ), L.map_tsum hsum]
  refine tsum_congr fun k ↦ ?_
  rw [map_smul, hpow k]

private lemma exp_kroneckerLex_one_right {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    NormedSpace.exp (kroneckerLex A (1 : Matrix (Fin n) (Fin n) ℝ)) =
      kroneckerLex (NormedSpace.exp A) (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let L : Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin (m * n)) (Fin (m * n)) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ kroneckerLex M (1 : Matrix (Fin n) (Fin n) ℝ)
        map_add' := fun M₁ M₂ ↦ add_kroneckerLex M₁ M₂ 1
        map_smul' := fun c M ↦ by
          refine Matrix.ext fun r c' ↦ ?_
          obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective r
          obtain ⟨⟨k, ℓ⟩, rfl⟩ := finProdFinEquiv.surjective c'
          simp [Matrix.smul_apply, smul_eq_mul, mul_assoc] }
  refine exp_comp_of_pow L A _ fun k ↦ ?_
  induction k with
  | zero => simp [L]
  | succ k ih =>
    rw [pow_succ, ih]
    change kroneckerLex (A ^ k) 1 * kroneckerLex A 1 = kroneckerLex (A ^ (k + 1)) 1
    rw [kroneckerLex_mul_kroneckerLex, ← pow_succ, Matrix.mul_one]

private lemma exp_kroneckerLex_one_left {m n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp (kroneckerLex (1 : Matrix (Fin m) (Fin m) ℝ) B) =
      kroneckerLex (1 : Matrix (Fin m) (Fin m) ℝ) (NormedSpace.exp B) := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin (m * n)) (Fin (m * n)) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ kroneckerLex (1 : Matrix (Fin m) (Fin m) ℝ) M
        map_add' := fun M₁ M₂ ↦ kroneckerLex_add 1 M₁ M₂
        map_smul' := fun c M ↦ by
          refine Matrix.ext fun r c' ↦ ?_
          obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective r
          obtain ⟨⟨k, ℓ⟩, rfl⟩ := finProdFinEquiv.surjective c'
          simp [Matrix.smul_apply, smul_eq_mul, mul_left_comm] }
  refine exp_comp_of_pow L B _ fun k ↦ ?_
  induction k with
  | zero => simp [L]
  | succ k ih =>
    rw [pow_succ, ih]
    change kroneckerLex 1 (B ^ k) * kroneckerLex 1 B = kroneckerLex 1 (B ^ (k + 1))
    rw [kroneckerLex_mul_kroneckerLex, ← pow_succ, Matrix.mul_one]

/-- **Matrix exponential of a binary Kronecker sum (`\eqref{eq:exp2}`, L551).**
For real square matrices `A₁` and `A₂`, `exp(A₁ ⊕ A₂) = exp(A₁) ⊗ exp(A₂)`. -/
theorem exp_kroneckerSumLex {m n : ℕ}
    (A₁ : Matrix (Fin m) (Fin m) ℝ) (A₂ : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp (kroneckerSumLex A₁ A₂) =
      kroneckerLex (NormedSpace.exp A₁) (NormedSpace.exp A₂) := by
  calc
    NormedSpace.exp (kroneckerSumLex A₁ A₂)
      = NormedSpace.exp
          (kroneckerLex A₁ (1 : Matrix (Fin n) (Fin n) ℝ) +
            kroneckerLex (1 : Matrix (Fin m) (Fin m) ℝ) A₂) := by
          rw [kroneckerSumLex_eq_kroneckerLex_add]
    _ = NormedSpace.exp (kroneckerLex A₁ (1 : Matrix (Fin n) (Fin n) ℝ)) *
          NormedSpace.exp (kroneckerLex (1 : Matrix (Fin m) (Fin m) ℝ) A₂) :=
          NormedSpace.exp_add_of_commute (commute_kroneckerLex_one_one_kroneckerLex A₁ A₂)
    _ = kroneckerLex (NormedSpace.exp A₁) (1 : Matrix (Fin n) (Fin n) ℝ) *
          kroneckerLex (1 : Matrix (Fin m) (Fin m) ℝ) (NormedSpace.exp A₂) := by
          rw [exp_kroneckerLex_one_right, exp_kroneckerLex_one_left]
    _ = kroneckerLex (NormedSpace.exp A₁) (NormedSpace.exp A₂) := by
          rw [kroneckerLex_mul_kroneckerLex, Matrix.mul_one, Matrix.one_mul]

/-- The `s`-fold Kronecker product $A_0 \otimes \dots \otimes A_{s-1}$ of a family
`A : Fin s → Matrix (Fin m) (Fin n) R` in lexicographical `Fin (m ^ s) × Fin (n ^ s)` indexing.
-/
@[expose] noncomputable def kroneckerFamilyLex {R : Type*} [CommMonoid R] {s m n : ℕ}
    (A : Fin s → Matrix (Fin m) (Fin n) R) : Matrix (Fin (m ^ s)) (Fin (n ^ s)) R :=
  (Matrix.of fun (u : Fin s → Fin m) (v : Fin s → Fin n) ↦
    ∏ ℓ : Fin s, A ℓ (u ℓ) (v ℓ)).submatrix (indRZero m s).symm (indRZero n s).symm

/-- Definitional expansion of `Papers.arxiv_2401_02100.kroneckerFamilyLex`. -/
theorem kroneckerFamilyLex_def {R : Type*} [CommMonoid R] {s m n : ℕ}
    (A : Fin s → Matrix (Fin m) (Fin n) R) :
    kroneckerFamilyLex A =
      (Matrix.of fun (u : Fin s → Fin m) (v : Fin s → Fin n) ↦
        ∏ ℓ : Fin s, A ℓ (u ℓ) (v ℓ)).submatrix (indRZero m s).symm (indRZero n s).symm :=
  rfl

/-- Entrywise product formula for `kroneckerFamilyLex A`. -/
@[simp, grind =]
theorem kroneckerFamilyLex_apply {R : Type*} [CommMonoid R] {s m n : ℕ}
    (A : Fin s → Matrix (Fin m) (Fin n) R) (u : Fin s → Fin m) (v : Fin s → Fin n) :
    kroneckerFamilyLex A (indRZero m s u) (indRZero n s v) = ∏ ℓ : Fin s, A ℓ (u ℓ) (v ℓ) := by
  simp [kroneckerFamilyLex_def]

/-- Constant-family `kroneckerFamilyLex` agrees with `kroneckerPowerLex`. -/
theorem kroneckerFamilyLex_const {R : Type*} [CommMonoid R] (s : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    kroneckerFamilyLex (fun _ : Fin s ↦ A) = kroneckerPowerLex s A := by
  refine Matrix.ext fun r c ↦ ?_
  obtain ⟨u, rfl⟩ := (indRZero m s).surjective r
  obtain ⟨v, rfl⟩ := (indRZero n s).surjective c
  simp

/-- The `s`-fold Kronecker product of identity matrices is `1`. -/
@[simp]
theorem kroneckerFamilyLex_one {R : Type*} [CommMonoidWithZero R] (s n : ℕ) :
    kroneckerFamilyLex (fun _ : Fin s ↦ (1 : Matrix (Fin n) (Fin n) R)) = 1 := by
  refine Matrix.ext fun r c ↦ ?_
  obtain ⟨u, rfl⟩ := (indRZero n s).surjective r
  obtain ⟨v, rfl⟩ := (indRZero n s).surjective c
  rw [kroneckerFamilyLex_apply]
  by_cases huv : u = v
  · subst huv; simp
  · obtain ⟨ℓ, hℓ⟩ := Function.ne_iff.mp huv
    rw [Matrix.one_apply_ne ((indRZero n s).injective.ne huv)]
    exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (Matrix.one_apply_ne hℓ)

/-- Factorwise mixed-product property for `kroneckerFamilyLex`. -/
theorem kroneckerFamilyLex_mul {R : Type*} [CommSemiring R] {s l m n : ℕ}
    (A : Fin s → Matrix (Fin l) (Fin m) R) (B : Fin s → Matrix (Fin m) (Fin n) R) :
    kroneckerFamilyLex A * kroneckerFamilyLex B = kroneckerFamilyLex (fun ℓ ↦ A ℓ * B ℓ) := by
  refine Matrix.ext fun r c ↦ ?_
  obtain ⟨u, rfl⟩ := (indRZero l s).surjective r
  obtain ⟨w, rfl⟩ := (indRZero n s).surjective c
  rw [Matrix.mul_apply, kroneckerFamilyLex_apply,
    ← Equiv.sum_comp (indRZero m s) fun v ↦
      kroneckerFamilyLex A (indRZero l s u) v * kroneckerFamilyLex B v (indRZero n s w)]
  simp only [kroneckerFamilyLex_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun ℓ x ↦ A ℓ (u ℓ) x * B ℓ x (w ℓ)).symm

/-- The `s`-fold Kronecker sum
$A_0 \otimes I_n \otimes \dots \otimes I_n + \dots + I_n \otimes \dots \otimes I_n \otimes A_{s-1}$
of a family `A : Fin s → Matrix (Fin n) (Fin n) R` (`\eqref{eq:kron_exp}`). -/
@[expose] noncomputable def kroneckerSumFamily {R : Type*} [CommSemiring R] {s n : ℕ}
    (A : Fin s → Matrix (Fin n) (Fin n) R) : Matrix (Fin (n ^ s)) (Fin (n ^ s)) R :=
  ∑ ℓ : Fin s, kroneckerFamilyLex (Function.update (fun _ ↦ 1) ℓ (A ℓ))

/-- Definitional expansion of `Papers.arxiv_2401_02100.kroneckerSumFamily`. -/
theorem kroneckerSumFamily_def {R : Type*} [CommSemiring R] {s n : ℕ}
    (A : Fin s → Matrix (Fin n) (Fin n) R) :
    kroneckerSumFamily A =
      ∑ ℓ : Fin s, kroneckerFamilyLex (Function.update (fun _ ↦ 1) ℓ (A ℓ)) :=
  rfl

private lemma commute_kroneckerFamilyLex_update {R : Type*} [CommSemiring R] {s n : ℕ}
    (A : Fin s → Matrix (Fin n) (Fin n) R) (ℓ₁ ℓ₂ : Fin s) :
    Commute (kroneckerFamilyLex (Function.update (fun _ ↦ 1) ℓ₁ (A ℓ₁)))
      (kroneckerFamilyLex (Function.update (fun _ ↦ 1) ℓ₂ (A ℓ₂))) := by
  rw [Commute, SemiconjBy, kroneckerFamilyLex_mul, kroneckerFamilyLex_mul]
  congr 1; funext j
  by_cases hj1 : j = ℓ₁
  · subst hj1; by_cases hj2 : j = ℓ₂ <;> simp [hj2]
  · simp [hj1]

private lemma exp_kroneckerFamilyLex_update {s n : ℕ}
    (A : Fin s → Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin s) :
    NormedSpace.exp (kroneckerFamilyLex (Function.update (fun _ ↦ 1) ℓ (A ℓ))) =
      kroneckerFamilyLex (Function.update (fun _ ↦ 1) ℓ (NormedSpace.exp (A ℓ))) := by
  have hrest : ∀ M : Matrix (Fin n) (Fin n) ℝ, ∀ u v : Fin s → Fin n,
      ∏ j ∈ Finset.univ.erase ℓ,
          Function.update (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) ℓ M j (u j) (v j) =
        ∏ j ∈ Finset.univ.erase ℓ, (1 : Matrix (Fin n) (Fin n) ℝ) (u j) (v j) :=
    fun M u v ↦ Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin (n ^ s)) (Fin (n ^ s)) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ kroneckerFamilyLex (Function.update (fun _ ↦ 1) ℓ M)
        map_add' := fun M₁ M₂ ↦ by
          refine Matrix.ext fun r c ↦ ?_
          obtain ⟨u, rfl⟩ := (indRZero n s).surjective r
          obtain ⟨v, rfl⟩ := (indRZero n s).surjective c
          simp only [Matrix.add_apply, kroneckerFamilyLex_apply,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ), Function.update_self]
          rw [hrest (M₁ + M₂), hrest M₁, hrest M₂]; ring
        map_smul' := fun c M ↦ by
          refine Matrix.ext fun r c' ↦ ?_
          obtain ⟨u, rfl⟩ := (indRZero n s).surjective r
          obtain ⟨v, rfl⟩ := (indRZero n s).surjective c'
          simp only [Matrix.smul_apply, smul_eq_mul, kroneckerFamilyLex_apply,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ), Function.update_self,
            RingHom.id_apply]
          rw [hrest (c • M), hrest M]; ring }
  refine exp_comp_of_pow L (A ℓ) _ fun k ↦ ?_
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    change (1 : Matrix (Fin (n ^ s)) (Fin (n ^ s)) ℝ) =
      kroneckerFamilyLex (Function.update (fun _ ↦ 1) ℓ 1)
    have hupd : Function.update (fun _ : Fin s ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) ℓ 1 =
        fun _ ↦ 1 := by
      funext j; by_cases hj : j = ℓ <;> simp [hj]
    rw [hupd, kroneckerFamilyLex_one]
  | succ k ih =>
    rw [pow_succ, ih]
    change kroneckerFamilyLex (Function.update (fun _ ↦ 1) ℓ (A ℓ ^ k)) *
        kroneckerFamilyLex (Function.update (fun _ ↦ 1) ℓ (A ℓ)) =
      kroneckerFamilyLex (Function.update (fun _ ↦ 1) ℓ (A ℓ ^ (k + 1)))
    rw [kroneckerFamilyLex_mul]
    congr 1; funext j; by_cases hj : j = ℓ <;> simp [hj, ← pow_succ]

/-- **Matrix exponential of an `s`-fold Kronecker sum (`\eqref{eq:kron_exp}`, L498).**
For `A : Fin s → Matrix (Fin n) (Fin n) ℝ`,
`exp(A_0 ⊗ I ⊗ ... ⊗ I + ... + I ⊗ ... ⊗ I ⊗ A_{s-1}) = exp(A_0) ⊗ ... ⊗ exp(A_{s-1})`. -/
theorem exp_kroneckerSumFamily {s n : ℕ} (A : Fin s → Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp (kroneckerSumFamily A) =
      kroneckerFamilyLex (fun ℓ ↦ NormedSpace.exp (A ℓ)) := by
  classical
  have hsubset : ∀ S : Finset (Fin s),
      NormedSpace.exp
          (∑ ℓ ∈ S, kroneckerFamilyLex (Function.update (fun _ ↦ 1) ℓ (A ℓ))) =
        kroneckerFamilyLex (fun ℓ ↦ if ℓ ∈ S then NormedSpace.exp (A ℓ) else 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, ↓reduceIte,
        kroneckerFamilyLex_one]
    | @insert a S ha ih =>
      have hcomm : Commute (kroneckerFamilyLex (Function.update (fun _ ↦ 1) a (A a)))
          (∑ ℓ ∈ S, kroneckerFamilyLex (Function.update (fun _ ↦ 1) ℓ (A ℓ))) :=
        Commute.sum_right _ _ _ fun ℓ _ ↦ commute_kroneckerFamilyLex_update A a ℓ
      have hexp :
          NormedSpace.exp
              (kroneckerFamilyLex (Function.update (fun _ ↦ 1) a (A a)) +
                ∑ x ∈ S, kroneckerFamilyLex (Function.update (fun _ ↦ 1) x (A x))) =
            NormedSpace.exp (kroneckerFamilyLex (Function.update (fun _ ↦ 1) a (A a))) *
              NormedSpace.exp
                (∑ ℓ ∈ S, kroneckerFamilyLex (Function.update (fun _ ↦ 1) ℓ (A ℓ))) :=
        NormedSpace.exp_add_of_commute hcomm
      rw [Finset.sum_insert ha, hexp, ih, exp_kroneckerFamilyLex_update, kroneckerFamilyLex_mul]
      congr 1; funext j; by_cases hja : j = a <;> simp [hja, ha]
  simpa [kroneckerSumFamily_def] using hsubset Finset.univ

end KroneckerExponential

/-! ### 4. Kronecker powers, `k`-th Kronecker sums, and eigenvalues (Sections 2.2–2.3) -/

section PowersAndEigenvalues

/-- Base case `k = 1` of `kroneckerPowerLex`: $A^{\otimes 1} = A$ up to `Fin.cast (pow_one _)`
(L509). -/
theorem kroneckerPowerLex_one {R : Type*} [CommMonoid R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    kroneckerPowerLex 1 A =
      A.submatrix (Fin.cast (pow_one m)) (Fin.cast (pow_one n)) := by
  refine Matrix.ext fun r c ↦ ?_
  obtain ⟨u, rfl⟩ := (indRZero m 1).surjective r
  obtain ⟨v, rfl⟩ := (indRZero n 1).surjective c
  rw [kroneckerPowerLex_apply, Fin.prod_univ_one, Matrix.submatrix_apply, indRZero_one,
    indRZero_one]
  rfl

/-- Inductive recurrence for `kroneckerPowerLex`: $A^{\otimes (k+1)} = A^{\otimes k} \otimes A$
up to `finCongr (pow_succ _ k)` (L507). -/
theorem kroneckerPowerLex_succ {R : Type*} [CommMonoid R] (k : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    kroneckerPowerLex (k + 1) A =
      (kroneckerLex (kroneckerPowerLex k A) A).submatrix
        (finCongr (pow_succ m k)) (finCongr (pow_succ n k)) := by
  refine Matrix.ext fun r c ↦ ?_
  obtain ⟨u', rfl⟩ := (indRZero m (k + 1)).surjective r
  obtain ⟨v', rfl⟩ := (indRZero n (k + 1)).surjective c
  rw [← Fin.snoc_init_self u', ← Fin.snoc_init_self v', kroneckerPowerLex_apply,
    Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_last, Matrix.submatrix_apply, indRZero_snoc,
    indRZero_snoc]
  have hcast_m :
      finCongr (pow_succ m k) (Fin.cast (pow_succ m k).symm
        (finProdFinEquiv (indRZero m k (Fin.init u'), u' (Fin.last k)))) =
      finProdFinEquiv (indRZero m k (Fin.init u'), u' (Fin.last k)) := Fin.ext rfl
  have hcast_n :
      finCongr (pow_succ n k) (Fin.cast (pow_succ n k).symm
        (finProdFinEquiv (indRZero n k (Fin.init v'), v' (Fin.last k)))) =
      finProdFinEquiv (indRZero n k (Fin.init v'), v' (Fin.last k)) := Fin.ext rfl
  rw [hcast_m, hcast_n, kroneckerLex_apply, kroneckerPowerLex_apply]
  congr 1
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Multiplicativity of `kroneckerPowerLex`: `(A * B)^{\otimes k} = A^{\otimes k} * B^{\otimes k}`.
-/
theorem kroneckerPowerLex_mul {R : Type*} [CommSemiring R] (k : ℕ) {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    kroneckerPowerLex k (A * B) = kroneckerPowerLex k A * kroneckerPowerLex k B := by
  rw [← kroneckerFamilyLex_const, ← kroneckerFamilyLex_const, ← kroneckerFamilyLex_const,
    kroneckerFamilyLex_mul]

/-- Tensor-product vector action of `kroneckerPowerLex`:
$A^{\otimes k} (x^0 \otimes \dots \otimes x^{k-1}) = (A x^0) \otimes \dots \otimes (A x^{k-1})$.
-/
theorem kroneckerPowerLex_mulVec_kronVec {R : Type*} [CommSemiring R] (k : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (x : Fin k → (Fin n → R)) :
    kroneckerPowerLex k A *ᵥ kronVec k x = kronVec k (fun ℓ ↦ A *ᵥ x ℓ) := by
  ext r
  obtain ⟨u, rfl⟩ := (indRZero m k).surjective r
  rw [Matrix.mulVec, dotProduct,
    ← Equiv.sum_comp (indRZero n k) fun v ↦
      kroneckerPowerLex k A (indRZero m k u) v * kronVec k x v,
    kronVec_apply]
  simp only [kroneckerPowerLex_apply, kronVec_apply, Matrix.mulVec, dotProduct,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun ℓ j ↦ A (u ℓ) j * x ℓ j).symm

/-- Agreement of `kroneckerSumPower k A` with the `k`-fold Kronecker sum
`kroneckerSumFamily (fun _ : Fin k ↦ A)` (`\eqref{eq:def_k_kron_sum}`). -/
theorem kroneckerSumPower_eq_sum_family {R : Type*} [CommSemiring R] (k : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    kroneckerSumPower k A = kroneckerSumFamily (fun _ : Fin k ↦ A) := by
  classical
  refine Matrix.ext fun r c ↦ ?_
  obtain ⟨u, rfl⟩ := (indRZero n k).surjective r
  obtain ⟨v, rfl⟩ := (indRZero n k).surjective c
  rw [kroneckerSumPower_apply, kroneckerSumFamily_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [kroneckerFamilyLex_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ), Function.update_self]
  by_cases hall : ∀ j : Fin k, j ≠ ℓ → u j = v j
  · have hrest :
        ∏ j ∈ Finset.univ.erase ℓ,
          Function.update (fun _ : Fin k ↦ (1 : Matrix (Fin n) (Fin n) R)) ℓ A j (u j) (v j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        have hjne : j ≠ ℓ := (Finset.mem_erase.mp hj).1
        rw [Function.update_of_ne hjne, hall j hjne, Matrix.one_apply_eq]
    rw [hrest, mul_one, ite_eq_left_iff.mpr fun h ↦ False.elim (h hall)]
  · push Not at hall
    obtain ⟨j₀, hj₀ne, hj₀uv⟩ := hall
    have hrest :
        ∏ j ∈ Finset.univ.erase ℓ,
          Function.update (fun _ : Fin k ↦ (1 : Matrix (Fin n) (Fin n) R)) ℓ A j (u j) (v j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj₀ne, Finset.mem_univ j₀⟩)
        (by rw [Function.update_of_ne hj₀ne, Matrix.one_apply_ne hj₀uv])
    rw [hrest, mul_zero, ite_eq_right_iff.mpr fun h ↦ False.elim (hj₀uv (h j₀ hj₀ne))]

/-- Base case `k = 1` of `kroneckerSumPower`: $A^{\oplus 1} = A$ up to `Fin.cast (pow_one _)`
(L594). -/
theorem kroneckerSumPower_one {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    kroneckerSumPower 1 A =
      A.submatrix (Fin.cast (pow_one n)) (Fin.cast (pow_one n)) := by
  refine Matrix.ext fun r c ↦ ?_
  obtain ⟨u, rfl⟩ := (indRZero n 1).surjective r
  obtain ⟨v, rfl⟩ := (indRZero n 1).surjective c
  rw [kroneckerSumPower_apply, Fin.sum_univ_one, Matrix.submatrix_apply, indRZero_one,
    indRZero_one]
  exact ite_eq_left_iff.mpr fun h ↦
    False.elim (h fun j hj ↦ False.elim (hj (Subsingleton.elim j 0)))

/-- Case `k = 2` of `kroneckerSumPower`: $A^{\oplus 2} = A \oplus A$ up to `finCongr (sq n)`
(L594). -/
theorem kroneckerSumPower_two {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    kroneckerSumPower 2 A =
      (kroneckerSumLex A A).submatrix (finCongr (sq n)) (finCongr (sq n)) := by
  refine Matrix.ext fun r c ↦ ?_
  obtain ⟨u, rfl⟩ := (indRZero n 2).surjective r
  obtain ⟨v, rfl⟩ := (indRZero n 2).surjective c
  have hcast : ∀ w : Fin 2 → Fin n,
      finCongr (sq n) (indRZero n 2 w) = finProdFinEquiv (w 0, w 1) := fun w ↦ by
    ext
    simp only [finCongr_apply, Fin.val_cast, indRZero_val, indRFun_def, Fin.sum_univ_two,
      Fin.val_zero, Fin.val_one, finProdFinEquiv, Equiv.coe_fn_mk]
    ring
  rw [kroneckerSumPower_apply, Fin.sum_univ_two, Matrix.submatrix_apply, hcast u, hcast v,
    kroneckerSumLex_apply]
  have h0 : (∀ j : Fin 2, j ≠ 0 → u j = v j) ↔ u 1 = v 1 :=
    ⟨fun h ↦ h 1 (by decide), fun h j hj ↦ by fin_cases j <;> simp_all⟩
  have h1 : (∀ j : Fin 2, j ≠ 1 → u j = v j) ↔ u 0 = v 0 :=
    ⟨fun h ↦ h 0 (by decide), fun h j hj ↦ by fin_cases j <;> simp_all⟩
  simp only [h0, h1]

/-- Tensor-product vector action of `kroneckerSumPower`:
$A^{\oplus k} (x^0 \otimes \dots \otimes x^{k-1}) = \sum_\ell x^0 \otimes \dots \otimes (A x^\ell)
\otimes \dots \otimes x^{k-1}$. -/
theorem kroneckerSumPower_mulVec_kronVec {R : Type*} [CommSemiring R] (k : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (x : Fin k → (Fin n → R)) :
    kroneckerSumPower k A *ᵥ kronVec k x =
      ∑ ℓ : Fin k, kronVec k (Function.update x ℓ (A *ᵥ x ℓ)) := by
  rw [kroneckerSumPower_eq_sum_family, kroneckerSumFamily_def, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ext r
  obtain ⟨u, rfl⟩ := (indRZero n k).surjective r
  rw [Matrix.mulVec, dotProduct,
    ← Equiv.sum_comp (indRZero n k) fun v ↦
      kroneckerFamilyLex (Function.update (fun _ ↦ 1) ℓ A) (indRZero n k u) v * kronVec k x v,
    kronVec_apply]
  simp only [kroneckerFamilyLex_apply, kronVec_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun j y ↦
    Function.update (fun _ ↦ (1 : Matrix (Fin n) (Fin n) R)) ℓ A j (u j) y * x j y]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j = ℓ
  · subst hj; simp [Matrix.mulVec, dotProduct]
  · simp [hj, Matrix.one_apply]

/-- Upper-triangular preservation for `kroneckerPowerLex`. -/
theorem isUpperTriangular_kroneckerPowerLex_of_isUpperTriangular {R : Type*} [CommRing R]
    (k : ℕ) {n : ℕ} {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) :
    (kroneckerPowerLex k T).IsUpperTriangular := by
  intro r c hcr
  change c < r at hcr
  have hlt : toLex ((indRZero n k).symm c) < toLex ((indRZero n k).symm r) :=
    (indRZero_lt_iff n k _ _).mp (by simpa only [Equiv.apply_symm_apply] using hcr)
  obtain ⟨ℓ, _, hℓ⟩ := hlt
  rw [← (indRZero n k).apply_symm_apply r, ← (indRZero n k).apply_symm_apply c,
    kroneckerPowerLex_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (hT hℓ)

/-- Diagonal entries of `kroneckerPowerLex k T`. -/
theorem kroneckerPowerLex_diag {R : Type*} [CommRing R]
    (k : ℕ) {n : ℕ} (T : Matrix (Fin n) (Fin n) R) (r : Fin (n ^ k)) :
    kroneckerPowerLex k T r r =
      ∏ ℓ : Fin k, T ((indRZero n k).symm r ℓ) ((indRZero n k).symm r ℓ) := by
  rw [← (indRZero n k).apply_symm_apply r, kroneckerPowerLex_apply]
  simp only [Equiv.symm_apply_apply]

/-- Characteristic polynomial of `kroneckerPowerLex k T` for an upper-triangular matrix `T`. -/
theorem charpoly_kroneckerPowerLex_of_isUpperTriangular {R : Type*} [CommRing R]
    (k : ℕ) {n : ℕ} {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) :
    (kroneckerPowerLex k T).charpoly =
      ∏ r : Fin (n ^ k),
        (Polynomial.X - Polynomial.C (∏ ℓ : Fin k,
          T ((indRZero n k).symm r ℓ) ((indRZero n k).symm r ℓ))) := by
  rw [Matrix.charpoly_of_isUpperTriangular _
    (isUpperTriangular_kroneckerPowerLex_of_isUpperTriangular k hT)]
  exact Finset.prod_congr rfl fun r _ ↦ by rw [kroneckerPowerLex_diag k T r]

/-- **Eigenvalue product formula for `kroneckerPowerLex` (L510–513).** -/
theorem charpoly_kroneckerPowerLex_complex (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {lam : Fin n → ℂ} (hlam : (List.ofFn lam : Multiset ℂ) = A.charpoly.roots) :
    (kroneckerPowerLex k A).charpoly =
      ∏ r : Fin (n ^ k),
        (Polynomial.X - Polynomial.C (∏ ℓ : Fin k, lam ((indRZero n k).symm r ℓ))) := by
  obtain ⟨U, hU, htri, hdiag⟩ :=
    Matrix.exists_mem_unitaryGroup_isUpperTriangular_diag_eq_complex A hlam
  let T := star U * A * U
  have hconj : kroneckerPowerLex k T =
      kroneckerPowerLex k (star U) * kroneckerPowerLex k A * kroneckerPowerLex k U := by
    simp [T, kroneckerPowerLex_mul]
  have hunit_mul : kroneckerPowerLex k U * kroneckerPowerLex k (star U) = 1 := by
    rw [← kroneckerPowerLex_mul, Matrix.mem_unitaryGroup_iff.mp hU, ← kroneckerFamilyLex_const,
      kroneckerFamilyLex_one]
  have hchar : (kroneckerPowerLex k A).charpoly = (kroneckerPowerLex k T).charpoly := by
    rw [hconj, Matrix.charpoly_mul_comm _ (kroneckerPowerLex k U), ← Matrix.mul_assoc, hunit_mul,
      Matrix.one_mul]
  rw [hchar, charpoly_kroneckerPowerLex_of_isUpperTriangular k htri]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  congr 2
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [hdiag ((indRZero n k).symm r ℓ)]; simp

/-- Eigenvalues of `kroneckerPowerLex k A` over `ℂ` as a multiset of `k`-fold eigenvalue products
(L510–513). -/
theorem roots_charpoly_kroneckerPowerLex_complex (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {lam : Fin n → ℂ} (hlam : (List.ofFn lam : Multiset ℂ) = A.charpoly.roots) :
    (kroneckerPowerLex k A).charpoly.roots =
      Finset.univ.val.map fun r ↦ ∏ ℓ : Fin k, lam ((indRZero n k).symm r ℓ) := by
  rw [charpoly_kroneckerPowerLex_complex k A hlam, Finset.prod_eq_multiset_prod]
  have hmap :
      (Finset.univ.val.map fun r : Fin (n ^ k) ↦
        Polynomial.X - Polynomial.C (∏ ℓ : Fin k, lam ((indRZero n k).symm r ℓ))) =
      (Finset.univ.val.map fun r : Fin (n ^ k) ↦
        ∏ ℓ : Fin k, lam ((indRZero n k).symm r ℓ)).map
        fun a ↦ Polynomial.X - Polynomial.C a := by
    rw [Multiset.map_map]; rfl
  rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]

/-- Upper-triangular preservation for `kroneckerSumPower`. -/
theorem isUpperTriangular_kroneckerSumPower_of_isUpperTriangular {R : Type*} [CommRing R]
    (k : ℕ) {n : ℕ} {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) :
    (kroneckerSumPower k T).IsUpperTriangular := by
  intro r c hcr
  change c < r at hcr
  have hlt : toLex ((indRZero n k).symm c) < toLex ((indRZero n k).symm r) :=
    (indRZero_lt_iff n k _ _).mp (by simpa only [Equiv.apply_symm_apply] using hcr)
  obtain ⟨ℓ₀, _, hℓ₀⟩ := hlt
  rw [← (indRZero n k).apply_symm_apply r, ← (indRZero n k).apply_symm_apply c,
    kroneckerSumPower_apply]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  by_cases hℓ : ℓ = ℓ₀
  · subst hℓ; split_ifs
    · exact hT hℓ₀
    · rfl
  · exact ite_eq_right_iff.mpr fun hall ↦ False.elim (hℓ₀.ne' (hall ℓ₀ (Ne.symm hℓ)))

/-- Diagonal entries of `kroneckerSumPower k T`. -/
theorem kroneckerSumPower_diag {R : Type*} [CommRing R] (k : ℕ) {n : ℕ}
    (T : Matrix (Fin n) (Fin n) R) (r : Fin (n ^ k)) :
    kroneckerSumPower k T r r =
      ∑ ℓ : Fin k, T ((indRZero n k).symm r ℓ) ((indRZero n k).symm r ℓ) := by
  rw [← (indRZero n k).apply_symm_apply r, kroneckerSumPower_apply]
  simp only [Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp

/-- Characteristic polynomial of `kroneckerSumPower k T` for an upper-triangular matrix `T`. -/
theorem charpoly_kroneckerSumPower_of_isUpperTriangular {R : Type*} [CommRing R]
    (k : ℕ) {n : ℕ} {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) :
    (kroneckerSumPower k T).charpoly =
      ∏ r : Fin (n ^ k),
        (Polynomial.X - Polynomial.C (∑ ℓ : Fin k,
          T ((indRZero n k).symm r ℓ) ((indRZero n k).symm r ℓ))) := by
  rw [Matrix.charpoly_of_isUpperTriangular _
    (isUpperTriangular_kroneckerSumPower_of_isUpperTriangular k hT)]
  exact Finset.prod_congr rfl fun r _ ↦ by rw [kroneckerSumPower_diag k T r]

/-- Similarity covariance of `kroneckerSumPower`:
`(T A T⁻¹)^{\oplus k} = T^{\otimes k} A^{\oplus k} (T^{\otimes k})⁻¹`. -/
theorem kroneckerSumPower_conj {R : Type*} [CommRing R] (k : ℕ) {n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : IsUnit T) (A : Matrix (Fin n) (Fin n) R) :
    kroneckerSumPower k (T * A * T⁻¹) =
      kroneckerPowerLex k T * kroneckerSumPower k A * kroneckerPowerLex k T⁻¹ := by
  have hTT' : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  rw [kroneckerSumPower_eq_sum_family, kroneckerSumPower_eq_sum_family, kroneckerSumFamily_def,
    kroneckerSumFamily_def, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← kroneckerFamilyLex_const, ← kroneckerFamilyLex_const, kroneckerFamilyLex_mul,
    kroneckerFamilyLex_mul]
  congr 1; funext j; by_cases hj : j = ℓ <;> simp [hj, hTT']

/-- **Eigenvalue sum formula for `kroneckerSumPower` (L596–599).** -/
theorem charpoly_kroneckerSumPower_complex (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {lam : Fin n → ℂ} (hlam : (List.ofFn lam : Multiset ℂ) = A.charpoly.roots) :
    (kroneckerSumPower k A).charpoly =
      ∏ r : Fin (n ^ k),
        (Polynomial.X - Polynomial.C (∑ ℓ : Fin k, lam ((indRZero n k).symm r ℓ))) := by
  obtain ⟨U, hU, htri, hdiag⟩ :=
    Matrix.exists_mem_unitaryGroup_isUpperTriangular_diag_eq_complex A hlam
  let T := star U * A * U
  have hmul_unit : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hstar_unit : IsUnit (star U) :=
    ⟨⟨star U, U, hmul_unit, Matrix.mem_unitaryGroup_iff.mp hU⟩, rfl⟩
  have hconj : kroneckerSumPower k T =
      kroneckerPowerLex k (star U) * kroneckerSumPower k A *
        kroneckerPowerLex k (star U)⁻¹ := by
    rw [show T = star U * A * (star U)⁻¹ by rw [Matrix.inv_eq_right_inv hmul_unit],
      kroneckerSumPower_conj k hstar_unit]
  have hunit_mul : kroneckerPowerLex k (star U)⁻¹ * kroneckerPowerLex k (star U) = 1 := by
    rw [← kroneckerPowerLex_mul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hstar_unit),
      ← kroneckerFamilyLex_const, kroneckerFamilyLex_one]
  have hchar : (kroneckerSumPower k A).charpoly = (kroneckerSumPower k T).charpoly := by
    rw [hconj, Matrix.charpoly_mul_comm _ (kroneckerPowerLex k (star U)⁻¹), ← Matrix.mul_assoc,
      hunit_mul, Matrix.one_mul]
  rw [hchar, charpoly_kroneckerSumPower_of_isUpperTriangular k htri]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [hdiag ((indRZero n k).symm r ℓ)]; simp

/-- Eigenvalues of `kroneckerSumPower k A` over `ℂ` as a multiset of `k`-fold eigenvalue sums
(L596–599). -/
theorem roots_charpoly_kroneckerSumPower_complex (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {lam : Fin n → ℂ} (hlam : (List.ofFn lam : Multiset ℂ) = A.charpoly.roots) :
    (kroneckerSumPower k A).charpoly.roots =
      Finset.univ.val.map fun r ↦ ∑ ℓ : Fin k, lam ((indRZero n k).symm r ℓ) := by
  rw [charpoly_kroneckerSumPower_complex k A hlam, Finset.prod_eq_multiset_prod]
  have hmap :
      (Finset.univ.val.map fun r : Fin (n ^ k) ↦
        Polynomial.X - Polynomial.C (∑ ℓ : Fin k, lam ((indRZero n k).symm r ℓ))) =
      (Finset.univ.val.map fun r : Fin (n ^ k) ↦
        ∑ ℓ : Fin k, lam ((indRZero n k).symm r ℓ)).map
        fun a ↦ Polynomial.X - Polynomial.C a := by
    rw [Multiset.map_map]; rfl
  rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]

end PowersAndEigenvalues

/-! ### 5. Block-diagonal examples -/

section Examples

/-- Canonical block-index equivalence between `(Fin 1 ⊕ Fin 4) ⊕ Fin 1`
(specifically `(Fin (2.choose 2) ⊕ Fin (2 * 2)) ⊕ Fin (2.choose 2)`) and `Fin (4.choose 2)`. -/
@[expose] def blockThreeEquiv :
    ((Fin (Nat.choose 2 2) ⊕ Fin (2 * 2)) ⊕ Fin (Nat.choose 2 2)) ≃ Fin (Nat.choose 4 2) :=
  ((finSumFinEquiv (m := Nat.choose 2 2) (n := 2 * 2)).sumCongr
    (Equiv.refl (Fin (Nat.choose 2 2)))).trans
    (finSumFinEquiv (m := Nat.choose 2 2 + 2 * 2) (n := Nat.choose 2 2))

private def mkEmb42 (a b : Fin 4) (hab : a < b) : Fin 2 ↪o Fin 4 :=
  ⟨⟨![a, b], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [hab.ne, hab.ne']⟩,
    fun {i j} ↦ by
      fin_cases i <;> fin_cases j <;> dsimp
      · simp
      · exact iff_of_true hab.le (by decide)
      · exact iff_of_false (not_le_of_gt hab) (by decide)
      · simp⟩

private lemma indQZero_four_two_symm {r : Fin (Nat.choose 4 2)} {α : Fin 2 ↪o Fin 4}
    (h : indQ 4 2 α = (r : ℕ) + 1) : (indQZero 4 2).symm r = α := by
  apply (indQZero 4 2).injective
  rw [(indQZero 4 2).apply_symm_apply, indQ_def] at *
  ext; exact Nat.succ.inj h.symm

private lemma indQZero_four_two_vals :
    ((indQZero 4 2).symm ⟨0, by decide⟩ : Fin 2 → Fin 4) = ![0, 1] ∧
    ((indQZero 4 2).symm ⟨1, by decide⟩ : Fin 2 → Fin 4) = ![0, 2] ∧
    ((indQZero 4 2).symm ⟨2, by decide⟩ : Fin 2 → Fin 4) = ![0, 3] ∧
    ((indQZero 4 2).symm ⟨3, by decide⟩ : Fin 2 → Fin 4) = ![1, 2] ∧
    ((indQZero 4 2).symm ⟨4, by decide⟩ : Fin 2 → Fin 4) = ![1, 3] ∧
    ((indQZero 4 2).symm ⟨5, by decide⟩ : Fin 2 → Fin 4) = ![2, 3] := by
  let α₀ := mkEmb42 0 1 (by decide); let α₁ := mkEmb42 0 2 (by decide)
  let α₂ := mkEmb42 0 3 (by decide); let α₃ := mkEmb42 1 2 (by decide)
  let α₄ := mkEmb42 1 3 (by decide); let α₅ := mkEmb42 2 3 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg DFunLike.coe (indQZero_four_two_symm (r := ⟨0, by decide⟩) (by
      change indQ 4 (0 + 2) α₀ = 1
      rw [indQ_eq_sum, Fin.sum_univ_one]; simp only [α₀, mkEmb42]; decide))
  · exact congrArg DFunLike.coe (indQZero_four_two_symm (r := ⟨1, by decide⟩) (by
      change indQ 4 (0 + 2) α₁ = 2
      rw [indQ_eq_sum, Fin.sum_univ_one]; simp only [α₁, mkEmb42]; decide))
  · exact congrArg DFunLike.coe (indQZero_four_two_symm (r := ⟨2, by decide⟩) (by
      change indQ 4 (0 + 2) α₂ = 3
      rw [indQ_eq_sum, Fin.sum_univ_one]; simp only [α₂, mkEmb42]; decide))
  · exact congrArg DFunLike.coe (indQZero_four_two_symm (r := ⟨3, by decide⟩) (by
      change indQ 4 (0 + 2) α₃ = 4
      rw [indQ_eq_sum, Fin.sum_univ_one]; simp only [α₃, mkEmb42]; decide))
  · exact congrArg DFunLike.coe (indQZero_four_two_symm (r := ⟨4, by decide⟩) (by
      change indQ 4 (0 + 2) α₄ = 5
      rw [indQ_eq_sum, Fin.sum_univ_one]; simp only [α₄, mkEmb42]; decide))
  · exact congrArg DFunLike.coe (indQZero_four_two_symm (r := ⟨5, by decide⟩) (by
      change indQ 4 (0 + 2) α₅ = 6
      rw [indQ_eq_sum, Fin.sum_univ_one]; simp only [α₅, mkEmb42]; decide))

private lemma blockThree_diag_eq {R : Type*} [Zero R] (x₀ x₁ x₂ x₃ x₄ x₅ : R) :
    Matrix.diagonal ![x₀, x₁, x₂, x₃, x₄, x₅] =
      (Matrix.fromBlocks
        (Matrix.fromBlocks (Matrix.diagonal ![x₀]) 0 0 (Matrix.diagonal ![x₁, x₂, x₃, x₄]))
        0 0 (Matrix.diagonal ![x₅])).submatrix blockThreeEquiv.symm blockThreeEquiv.symm := by
  refine Matrix.ext fun r c ↦ ?_
  fin_cases r <;> fin_cases c <;>
    simp [blockThreeEquiv, Matrix.fromBlocks, finSumFinEquiv] <;> rfl

/-- **Example 1 (`\label{exa:multi_mixed}`, L523–538).** For $B = \mathrm{diag}(d_1, \dots, d_4)$
written as a block matrix $B = \mathrm{diag}(B_1, B_2)$ with $B_1 = \mathrm{diag}(d_1, d_2)$ and
$B_2 = \mathrm{diag}(d_3, d_4)$,
$$B^{(2)} = \mathrm{diag}(d_1 d_2, d_1 d_3, d_1 d_4, d_2 d_3, d_2 d_4, d_3 d_4) =
\mathrm{diag}(B_1^{(2)}, B_1 \otimes B_2, B_2^{(2)}).$$ -/
theorem example_multi_mixed {R : Type*} [CommRing R] (d₁ d₂ d₃ d₄ : R) :
    let B : Matrix (Fin 4) (Fin 4) R := Matrix.diagonal ![d₁, d₂, d₃, d₄]
    let B₁ : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![d₁, d₂]
    let B₂ : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![d₃, d₄]
    compoundLex 2 B = Matrix.diagonal ![d₁ * d₂, d₁ * d₃, d₁ * d₄, d₂ * d₃, d₂ * d₄, d₃ * d₄] ∧
      compoundLex 2 B =
        (Matrix.fromBlocks
          (Matrix.fromBlocks (compoundLex 2 B₁) 0 0 (kroneckerLex B₁ B₂)) 0 0
          (compoundLex 2 B₂)).submatrix blockThreeEquiv.symm blockThreeEquiv.symm := by
  intro B B₁ B₂
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := indQZero_four_two_vals
  have hdiag :
      compoundLex 2 B =
        Matrix.diagonal ![d₁ * d₂, d₁ * d₃, d₁ * d₄, d₂ * d₃, d₂ * d₄, d₃ * d₄] := by
    rw [compoundLex_diagonal]
    refine congrArg Matrix.diagonal (funext fun r ↦ ?_)
    rw [Fin.prod_univ_two]
    fin_cases r <;> simp only [h0, h1, h2, h3, h4, h5, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> rfl
  have hB1 : compoundLex 2 B₁ = Matrix.diagonal ![d₁ * d₂] := by
    refine Matrix.ext fun r c ↦ ?_
    fin_cases r; fin_cases c
    change compoundLex 2 B₁ ⟨0, _⟩ ⟨0, _⟩ = Matrix.diagonal ![d₁ * d₂] (0 : Fin 1) (0 : Fin 1)
    rw [compoundLex_self_apply, Matrix.diagonal_apply_eq]; simp [B₁]
  have hB2 : compoundLex 2 B₂ = Matrix.diagonal ![d₃ * d₄] := by
    refine Matrix.ext fun r c ↦ ?_
    fin_cases r; fin_cases c
    change compoundLex 2 B₂ ⟨0, _⟩ ⟨0, _⟩ = Matrix.diagonal ![d₃ * d₄] (0 : Fin 1) (0 : Fin 1)
    rw [compoundLex_self_apply, Matrix.diagonal_apply_eq]; simp [B₂]
  have hkron : kroneckerLex B₁ B₂ = Matrix.diagonal ![d₁ * d₃, d₁ * d₄, d₂ * d₃, d₂ * d₄] := by
    refine Matrix.ext fun r c ↦ ?_
    fin_cases r <;> fin_cases c <;>
      simp [B₁, B₂, kroneckerLex_def, finProdFinEquiv, Fin.divNat, Fin.modNat]
  refine ⟨hdiag, ?_⟩
  rw [hdiag, hB1, hB2, hkron]
  exact blockThree_diag_eq _ _ _ _ _ _

/-- **Example 2 (`\label{exa:mixed}`, L563–582).** For $B = \mathrm{diag}(d_1, \dots, d_4)$ with
$s_i := 1 + \varepsilon d_i$ and $B = \mathrm{diag}(B_1, B_2)$ where $B_1 = \mathrm{diag}(d_1, d_2)$
and $B_2 = \mathrm{diag}(d_3, d_4)$,
$$(I_4 + \varepsilon B)^{(2)} =
\mathrm{diag}(s_1 s_2, s_1 s_3, s_1 s_4, s_2 s_3, s_2 s_4, s_3 s_4)$$
and
$$B^{[2]} = \mathrm{diag}(d_1 + d_2, d_1 + d_3, d_1 + d_4, d_2 + d_3, d_2 + d_4, d_3 + d_4) =
\mathrm{diag}(B_1^{[2]}, B_1 \oplus B_2, B_2^{[2]}).$$ -/
theorem example_mixed {R : Type*} [CommRing R] (d₁ d₂ d₃ d₄ ε : R) :
    let B : Matrix (Fin 4) (Fin 4) R := Matrix.diagonal ![d₁, d₂, d₃, d₄]
    let B₁ : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![d₁, d₂]
    let B₂ : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![d₃, d₄]
    let s₁ := 1 + ε * d₁
    let s₂ := 1 + ε * d₂
    let s₃ := 1 + ε * d₃
    let s₄ := 1 + ε * d₄
    compoundLex 2 (1 + ε • B) =
        Matrix.diagonal ![s₁ * s₂, s₁ * s₃, s₁ * s₄, s₂ * s₃, s₂ * s₄, s₃ * s₄] ∧
      additiveCompoundLex 2 B =
        Matrix.diagonal ![d₁ + d₂, d₁ + d₃, d₁ + d₄, d₂ + d₃, d₂ + d₄, d₃ + d₄] ∧
      additiveCompoundLex 2 B =
        (Matrix.fromBlocks
          (Matrix.fromBlocks (additiveCompoundLex 2 B₁) 0 0 (kroneckerSumLex B₁ B₂)) 0 0
          (additiveCompoundLex 2 B₂)).submatrix
            blockThreeEquiv.symm blockThreeEquiv.symm := by
  intro B B₁ B₂ s₁ s₂ s₃ s₄
  have h1eps : (1 : Matrix (Fin 4) (Fin 4) R) + ε • B = Matrix.diagonal ![s₁, s₂, s₃, s₄] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [B, s₁, s₂, s₃, s₄]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := indQZero_four_two_vals
  have hadd :
      additiveCompoundLex 2 B =
        Matrix.diagonal ![d₁ + d₂, d₁ + d₃, d₁ + d₄, d₂ + d₃, d₂ + d₄, d₃ + d₄] := by
    rw [additiveCompoundLex_diagonal]
    refine congrArg Matrix.diagonal (funext fun r ↦ ?_)
    rw [Fin.sum_univ_two]
    fin_cases r <;> simp only [h0, h1, h2, h3, h4, h5, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> rfl
  have hB1 : additiveCompoundLex 2 B₁ = Matrix.diagonal ![d₁ + d₂] := by
    refine Matrix.ext fun r c ↦ ?_
    fin_cases r; fin_cases c
    change additiveCompoundLex 2 B₁ ⟨0, _⟩ ⟨0, _⟩ =
      Matrix.diagonal ![d₁ + d₂] (0 : Fin 1) (0 : Fin 1)
    rw [additiveCompoundLex_self_apply, Matrix.diagonal_apply_eq]; simp [B₁]
  have hB2 : additiveCompoundLex 2 B₂ = Matrix.diagonal ![d₃ + d₄] := by
    refine Matrix.ext fun r c ↦ ?_
    fin_cases r; fin_cases c
    change additiveCompoundLex 2 B₂ ⟨0, _⟩ ⟨0, _⟩ =
      Matrix.diagonal ![d₃ + d₄] (0 : Fin 1) (0 : Fin 1)
    rw [additiveCompoundLex_self_apply, Matrix.diagonal_apply_eq]; simp [B₂]
  have hksum :
      kroneckerSumLex B₁ B₂ = Matrix.diagonal ![d₁ + d₃, d₁ + d₄, d₂ + d₃, d₂ + d₄] := by
    refine Matrix.ext fun r c ↦ ?_
    fin_cases r <;> fin_cases c <;>
      simp [B₁, B₂, kroneckerSumLex_def, Matrix.kroneckerSum_def, finProdFinEquiv,
        Fin.divNat, Fin.modNat]
  refine ⟨by rw [h1eps]; exact (example_multi_mixed s₁ s₂ s₃ s₄).1, hadd, ?_⟩
  rw [hadd, hB1, hB2, hksum]
  exact blockThree_diag_eq _ _ _ _ _ _

end Examples

end Papers.arxiv_2401_02100
