/-
Copyright (c) 2026 Joseph Hart, Bart van Bloemen Waanders, and the Formal Papers contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   "Hyper-differential sensitivity analysis with respect to model discrepancy: Posterior Optimal
   Solution Sampling", arXiv:2402.10957, https://arxiv.org/abs/2402.10957. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.Ring

/-!
# Core Matrix-Kronecker Blocks and Discrepancy Operators (`arXiv:2402.10957`)

Shared parameter indexing, Kronecker vector/block matrix builders, affine model discrepancy,
sensitivity mixed-derivative matrix, prior precision matrix, observation matrix, and data Gram
matrix for the Bayesian post-optimality sensitivity framework of Hart and van Bloemen Waanders
(`arXiv:2402.10957`, Sections 3 and 4).

## Main declarations

- `ThetaIdx`, `thetaIdxEquiv`: block index type `Fin m ⊕ (Fin m × Fin n)` of cardinality
  `m * (n + 1)`.
- `vec2`, `kronVec`, `kronColVec`, `kronRowVec`, `rowKronMat`: block vector and Kronecker vector
  constructors with complete elementwise, transpose, and matrix-product identities.
- `discrepancyMatrix`, `discrepancy`: affine model discrepancy operator
  `δ(z, θ) = [I_m, I_m ⊗ zᵀ M_z] θ`.
- `sensitivityMixedMatrix`: mixed second-derivative matrix `B = ∇_{z,θ} J(z̃, 0)`.
- `priorPrecision`: discrepancy prior precision matrix `W_θ`.
- `obsMatrix`, `dataGramMatrix`: stacked observation matrix `A` and data Gram matrix `G`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.10957`):
- Section 3: equations `\eqref{eqn:delta_kron}` and `\eqref{eqn:B}`.
- Section 4.1–4.3:
  equations `\eqref{eqn:M_theta}`, `\eqref{eqn:Aell}`, and data Gram matrix `G`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix

open scoped Kronecker

namespace Papers.arxiv_2402_10957

/-! ### 1. Discrepancy Parameter Indexing -/

/-- Index type for the discrepancy parameter space `ℝ^p` with `p = m * (n + 1)`, decomposed into
the `m`-dimensional nominal offset block and the `(m × n)`-dimensional linear-sensitivity block. -/
abbrev ThetaIdx (m n : ℕ) : Type := Fin m ⊕ (Fin m × Fin n)

/-- Canonical equivalence identifying `ThetaIdx m n` with `Fin (m * (n + 1))`. -/
def thetaIdxEquiv (m n : ℕ) : ThetaIdx m n ≃ Fin (m * (n + 1)) :=
  (Equiv.sumCongr (Equiv.refl (Fin m)) finProdFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by ring)))

theorem card_thetaIdx (m n : ℕ) : Fintype.card (ThetaIdx m n) = m * (n + 1) := by
  rw [Fintype.card_congr (thetaIdxEquiv m n), Fintype.card_fin]

/-! ### 2. Block Vectors and Kronecker Vector-Matrix Algebra -/

section Vec2

variable {α β R : Type*}

/-- Block vector formed by concatenating `u : α → R` and `v : β → R` on `α ⊕ β`. -/
def vec2 (u : α → R) (v : β → R) : α ⊕ β → R := Sum.elim u v

theorem vec2_def (u : α → R) (v : β → R) : vec2 u v = Sum.elim u v := by rfl

@[simp]
theorem vec2_inl (u : α → R) (v : β → R) (i : α) : vec2 u v (Sum.inl i) = u i := by rfl

@[simp]
theorem vec2_inr (u : α → R) (v : β → R) (j : β) : vec2 u v (Sum.inr j) = v j := by rfl

theorem vec2_ext_iff {u₁ u₂ : α → R} {v₁ v₂ : β → R} :
    vec2 u₁ v₁ = vec2 u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · simpa using congr_fun h (Sum.inl i)
    · simpa using congr_fun h (Sum.inr j)
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
theorem vec2_zero [Zero R] : vec2 (0 : α → R) (0 : β → R) = 0 := by
  ext (i | j) <;> rfl

@[simp]
theorem vec2_add [Add R] (u₁ u₂ : α → R) (v₁ v₂ : β → R) :
    vec2 u₁ v₁ + vec2 u₂ v₂ = vec2 (u₁ + u₂) (v₁ + v₂) := by
  ext (i | j) <;> rfl

@[simp]
theorem vec2_sub [Sub R] (u₁ u₂ : α → R) (v₁ v₂ : β → R) :
    vec2 u₁ v₁ - vec2 u₂ v₂ = vec2 (u₁ - u₂) (v₁ - v₂) := by
  ext (i | j) <;> rfl

@[simp]
theorem vec2_neg [Neg R] (u : α → R) (v : β → R) :
    -vec2 u v = vec2 (-u) (-v) := by
  ext (i | j) <;> rfl

@[simp]
theorem vec2_smul {S : Type*} [SMul S R] (c : S) (u : α → R) (v : β → R) :
    c • vec2 u v = vec2 (c • u) (c • v) := by
  ext (i | j) <;> rfl

theorem dotProduct_vec2 [Fintype α] [Fintype β] [Mul R] [AddCommMonoid R]
    (u₁ u₂ : α → R) (v₁ v₂ : β → R) :
    vec2 u₁ v₁ ⬝ᵥ vec2 u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type, vec2_def]

theorem fromBlocks_mulVec_vec2 {γ δ : Type*} [Fintype α] [Fintype β]
    [NonUnitalNonAssocSemiring R]
    (A₁₁ : Matrix γ α R) (A₁₂ : Matrix γ β R) (A₂₁ : Matrix δ α R) (A₂₂ : Matrix δ β R)
    (u : α → R) (v : β → R) :
    fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *ᵥ vec2 u v = vec2 (A₁₁ *ᵥ u + A₁₂ *ᵥ v) (A₂₁ *ᵥ u + A₂₂ *ᵥ v) := by
  ext (i | j) <;> simp [mulVec, dotProduct, Fintype.sum_sum_type, vec2_def]

theorem fromCols_mulVec_vec2 {γ : Type*} [Fintype α] [Fintype β] [Semiring R]
    (A₁ : Matrix γ α R) (A₂ : Matrix γ β R) (u : α → R) (v : β → R) :
    fromCols A₁ A₂ *ᵥ vec2 u v = A₁ *ᵥ u + A₂ *ᵥ v := by
  simp [vec2_def]

theorem vec2_surjective (x : α ⊕ β → R) :
    vec2 (fun i ↦ x (Sum.inl i)) (fun j ↦ x (Sum.inr j)) = x := by
  ext (i | j) <;> rfl

end Vec2

section KroneckerBlocks

variable {l m n p q R : Type*}

/-- Kronecker product of two vectors `u : α → R` and `v : β → R`. -/
def kronVec {α β : Type*} [Mul R] (u : α → R) (v : β → R) : α × β → R :=
  fun ij ↦ u ij.1 * v ij.2

theorem kronVec_def {α β : Type*} [Mul R] (u : α → R) (v : β → R) :
    kronVec u v = fun ij ↦ u ij.1 * v ij.2 := by rfl

@[simp]
theorem kronVec_apply {α β : Type*} [Mul R] (u : α → R) (v : β → R) (i : α) (j : β) :
    kronVec u v (i, j) = u i * v j := by rfl

@[simp]
theorem kronVec_zero_left {α β : Type*} [MulZeroClass R] (v : β → R) :
    kronVec (0 : α → R) v = 0 := by
  ext ⟨i, j⟩; simp

@[simp]
theorem kronVec_zero_right {α β : Type*} [MulZeroClass R] (u : α → R) :
    kronVec u (0 : β → R) = 0 := by
  ext ⟨i, j⟩; simp

theorem kronVec_add_left {α β : Type*} [Distrib R] (u₁ u₂ : α → R) (v : β → R) :
    kronVec (u₁ + u₂) v = kronVec u₁ v + kronVec u₂ v := by
  ext ⟨i, j⟩; simp [add_mul]

theorem kronVec_add_right {α β : Type*} [Distrib R] (u : α → R) (v₁ v₂ : β → R) :
    kronVec u (v₁ + v₂) = kronVec u v₁ + kronVec u v₂ := by
  ext ⟨i, j⟩; simp [mul_add]

theorem kronVec_smul_left {α β S : Type*} [Mul R] [SMul S R] [IsScalarTower S R R]
    (c : S) (u : α → R) (v : β → R) :
    kronVec (c • u) v = c • kronVec u v := by
  ext ⟨i, j⟩; simp [smul_mul_assoc]

theorem kronVec_smul_right {α β S : Type*} [Mul R] [SMul S R] [SMulCommClass S R R]
    (c : S) (u : α → R) (v : β → R) :
    kronVec u (c • v) = c • kronVec u v := by
  ext ⟨i, j⟩; simp [mul_smul_comm]

theorem dotProduct_kronVec {α β : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (u₁ u₂ : α → R) (v₁ v₂ : β → R) :
    kronVec u₁ v₁ ⬝ᵥ kronVec u₂ v₂ = (u₁ ⬝ᵥ u₂) * (v₁ ⬝ᵥ v₂) := by
  simp only [dotProduct, kronVec_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  ring

theorem kronecker_mulVec_kronVec [Fintype m] [Fintype q] [CommSemiring R]
    (A : Matrix l m R) (B : Matrix p q R) (u : m → R) (v : q → R) :
    (A ⊗ₖ B) *ᵥ kronVec u v = kronVec (A *ᵥ u) (B *ᵥ v) := by
  ext ⟨i, k⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, kronVec_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro j _
  ring

/-- Kronecker product `A ⊗ v` of a matrix `A : Matrix l m R` and column vector `v : n → R`. -/
def kronColVec [Mul R] (A : Matrix l m R) (v : n → R) : Matrix (l × n) m R :=
  Matrix.of fun ik j ↦ A ik.1 j * v ik.2

theorem kronColVec_def [Mul R] (A : Matrix l m R) (v : n → R) :
    kronColVec A v = Matrix.of fun ik j ↦ A ik.1 j * v ik.2 := by rfl

@[simp]
theorem kronColVec_apply [Mul R] (A : Matrix l m R) (v : n → R) (i : l) (k : n) (j : m) :
    kronColVec A v (i, k) j = A i j * v k := by rfl

/-- Kronecker product `A ⊗ vᵀ` of a matrix `A : Matrix l m R` and row vector `v : n → R`. -/
def kronRowVec [Mul R] (A : Matrix l m R) (v : n → R) : Matrix l (m × n) R :=
  Matrix.of fun i jk ↦ A i jk.1 * v jk.2

theorem kronRowVec_def [Mul R] (A : Matrix l m R) (v : n → R) :
    kronRowVec A v = Matrix.of fun i jk ↦ A i jk.1 * v jk.2 := by rfl

@[simp]
theorem kronRowVec_apply [Mul R] (A : Matrix l m R) (v : n → R) (i : l) (j : m) (k : n) :
    kronRowVec A v i (j, k) = A i j * v k := by rfl

/-- Kronecker product `rᵀ ⊗ B` of a row vector `r : m → R` and matrix `B : Matrix n p R`. -/
def rowKronMat [Mul R] (r : m → R) (B : Matrix n p R) : Matrix n (m × p) R :=
  Matrix.of fun i jk ↦ r jk.1 * B i jk.2

theorem rowKronMat_def [Mul R] (r : m → R) (B : Matrix n p R) :
    rowKronMat r B = Matrix.of fun i jk ↦ r jk.1 * B i jk.2 := by rfl

@[simp]
theorem rowKronMat_apply [Mul R] (r : m → R) (B : Matrix n p R) (i : n) (j : m) (k : p) :
    rowKronMat r B i (j, k) = r j * B i k := by rfl

theorem transpose_kronColVec [Mul R] (A : Matrix l m R) (v : n → R) :
    (kronColVec A v)ᵀ = kronRowVec Aᵀ v := by
  ext j ⟨i, k⟩; rfl

theorem transpose_kronRowVec [Mul R] (A : Matrix l m R) (v : n → R) :
    (kronRowVec A v)ᵀ = kronColVec Aᵀ v := by
  ext ⟨j, k⟩ i; rfl

theorem kronColVec_mulVec [Fintype m] [CommSemiring R]
    (A : Matrix l m R) (v : n → R) (x : m → R) :
    kronColVec A v *ᵥ x = kronVec (A *ᵥ x) v := by
  ext ⟨i, k⟩
  simp only [mulVec, dotProduct, kronColVec_apply, kronVec_apply, Finset.sum_mul,
    mul_assoc, mul_comm (v k)]

theorem kronRowVec_mulVec_kronVec [Fintype m] [Fintype n] [CommSemiring R]
    (A : Matrix l m R) (v : n → R) (u : m → R) (w : n → R) :
    kronRowVec A v *ᵥ kronVec u w = (v ⬝ᵥ w) • (A *ᵥ u) := by
  ext i
  simp only [mulVec, dotProduct, kronRowVec_apply, kronVec_apply, Fintype.sum_prod_type,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  ring

theorem rowKronMat_mulVec_kronVec [Fintype m] [Fintype p] [CommSemiring R]
    (r : m → R) (B : Matrix n p R) (u : m → R) (v : p → R) :
    rowKronMat r B *ᵥ kronVec u v = (r ⬝ᵥ u) • (B *ᵥ v) := by
  ext i
  simp only [mulVec, dotProduct, rowKronMat_apply, kronVec_apply, Fintype.sum_prod_type,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem kronColVec_mul [Fintype m] [CommSemiring R]
    (A : Matrix l m R) (v : n → R) (B : Matrix m p R) :
    kronColVec A v * B = kronColVec (A * B) v := by
  ext ⟨i, k⟩ j
  simp only [Matrix.mul_apply, kronColVec_apply, Finset.sum_mul, mul_assoc, mul_comm (v k)]

theorem mul_kronRowVec [Fintype l] [CommSemiring R]
    (B : Matrix p l R) (A : Matrix l m R) (v : n → R) :
    B * kronRowVec A v = kronRowVec (B * A) v := by
  ext i ⟨j, k⟩
  simp only [Matrix.mul_apply, kronRowVec_apply, Finset.sum_mul, mul_assoc]

theorem kronecker_mul_kronColVec [Fintype l] [Fintype n] [CommSemiring R]
    (B : Matrix p l R) (C : Matrix q n R) (A : Matrix l m R) (v : n → R) :
    (B ⊗ₖ C) * kronColVec A v = kronColVec (B * A) (C *ᵥ v) := by
  ext ⟨i, r⟩ j
  simp only [Matrix.mul_apply, kroneckerMap_apply, kronColVec_apply, mulVec, dotProduct,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _
  ring

theorem kronRowVec_mul_kronecker [Fintype m] [Fintype n] [CommSemiring R]
    (A : Matrix l m R) (v : n → R) (B : Matrix m p R) (C : Matrix n q R) :
    kronRowVec A v * (B ⊗ₖ C) = kronRowVec (A * B) (v ᵥ* C) := by
  ext i ⟨j, r⟩
  simp only [Matrix.mul_apply, kroneckerMap_apply, kronRowVec_apply, vecMul, dotProduct,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _
  ring

theorem kronRowVec_mul_kronColVec [Fintype m] [Fintype n] [CommSemiring R]
    (A : Matrix l m R) (u : n → R) (B : Matrix m p R) (v : n → R) :
    kronRowVec A u * kronColVec B v = (u ⬝ᵥ v) • (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, kronRowVec_apply, kronColVec_apply, dotProduct,
    Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro k _
  ring

theorem kronColVec_mul_kronRowVec [Fintype m] [CommSemiring R]
    (A : Matrix l m R) (u : n → R) (B : Matrix m p R) (v : q → R) :
    kronColVec A u * kronRowVec B v = (A * B) ⊗ₖ vecMulVec u v := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [Matrix.mul_apply, kronColVec_apply, kronRowVec_apply, kroneckerMap_apply,
    vecMulVec_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _
  ring

end KroneckerBlocks

/-! ### 3. Discrepancy Operator, Sensitivity Matrix, Prior Precision, Observation and Gram -/

section DiscrepancyOperators

variable {m n N : ℕ}

/-- Affine discrepancy matrix `[I_m, I_m ⊗ zᵀ M_z]` mapping `ℝ^p` (`ThetaIdx m n`) to `ℝ^m`. -/
def discrepancyMatrix (M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    Matrix (Fin m) (ThetaIdx m n) ℝ :=
  Matrix.fromCols (1 : Matrix (Fin m) (Fin m) ℝ)
    (kronRowVec (1 : Matrix (Fin m) (Fin m) ℝ) (z ᵥ* M_z))

theorem discrepancyMatrix_def (M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    discrepancyMatrix (m := m) M_z z =
      Matrix.fromCols (1 : Matrix (Fin m) (Fin m) ℝ)
        (kronRowVec (1 : Matrix (Fin m) (Fin m) ℝ) (z ᵥ* M_z)) := by rfl

@[simp]
theorem discrepancyMatrix_apply_inl (M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ)
    (i j : Fin m) :
    discrepancyMatrix M_z z i (Sum.inl j) = if i = j then 1 else 0 := by
  simp [discrepancyMatrix_def, Matrix.one_apply]

@[simp]
theorem discrepancyMatrix_apply_inr (M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ)
    (i j : Fin m) (k : Fin n) :
    discrepancyMatrix M_z z i (Sum.inr (j, k)) = if i = j then (z ᵥ* M_z) k else 0 := by
  simp [discrepancyMatrix_def, Matrix.one_apply]

/-- Affine model discrepancy `δ(z, θ) = [I_m, I_m ⊗ zᵀ M_z] θ`. -/
def discrepancy (M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) (θ : ThetaIdx m n → ℝ) :
    Fin m → ℝ :=
  discrepancyMatrix M_z z *ᵥ θ

theorem discrepancy_def (M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ)
    (θ : ThetaIdx m n → ℝ) :
    discrepancy M_z z θ = discrepancyMatrix M_z z *ᵥ θ := by rfl

@[simp]
theorem discrepancy_zero_right (M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    discrepancy (m := m) M_z z 0 = 0 := by
  simp [discrepancy_def]

@[simp]
theorem discrepancy_add_right (M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ)
    (θ₁ θ₂ : ThetaIdx m n → ℝ) :
    discrepancy M_z z (θ₁ + θ₂) = discrepancy M_z z θ₁ + discrepancy M_z z θ₂ := by
  simp [discrepancy_def, mulVec_add]

@[simp]
theorem discrepancy_smul_right (M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ)
    (c : ℝ) (θ : ThetaIdx m n → ℝ) :
    discrepancy M_z z (c • θ) = c • discrepancy M_z z θ := by
  simp [discrepancy_def, mulVec_smul]

theorem discrepancy_vec2 (M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ)
    (θ₀ : Fin m → ℝ) (θ₁ : Fin m × Fin n → ℝ) :
    discrepancy M_z z (vec2 θ₀ θ₁) =
      θ₀ + kronRowVec (1 : Matrix (Fin m) (Fin m) ℝ) (z ᵥ* M_z) *ᵥ θ₁ := by
  rw [discrepancy_def, discrepancyMatrix_def, fromCols_mulVec_vec2, one_mulVec]

theorem discrepancy_vec2_kronVec (M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ)
    (θ₀ a : Fin m → ℝ) (b : Fin n → ℝ) :
    discrepancy M_z z (vec2 θ₀ (kronVec a b)) = θ₀ + ((z ᵥ* M_z) ⬝ᵥ b) • a := by
  rw [discrepancy_vec2, kronRowVec_mulVec_kronVec, one_mulVec]

/-- Mixed second-derivative matrix `B = ∇_{z,θ} J(z̃, 0)`:
`B = ∇_z S̃ᵀ ∇_{u,u} J [I_m, I_m ⊗ z̃ᵀ M_z] + [0, ∇_u J ⊗ M_z]`. -/
def sensitivityMixedMatrix (J_u : Fin m → ℝ) (J_uu : Matrix (Fin m) (Fin m) ℝ)
    (S_z : Matrix (Fin m) (Fin n) ℝ) (M_z : Matrix (Fin n) (Fin n) ℝ) (ztilde : Fin n → ℝ) :
    Matrix (Fin n) (ThetaIdx m n) ℝ :=
  S_zᵀ * J_uu * discrepancyMatrix M_z ztilde +
    Matrix.fromCols (0 : Matrix (Fin n) (Fin m) ℝ) (rowKronMat J_u M_z)

theorem sensitivityMixedMatrix_def (J_u : Fin m → ℝ) (J_uu : Matrix (Fin m) (Fin m) ℝ)
    (S_z : Matrix (Fin m) (Fin n) ℝ) (M_z : Matrix (Fin n) (Fin n) ℝ) (ztilde : Fin n → ℝ) :
    sensitivityMixedMatrix J_u J_uu S_z M_z ztilde =
      S_zᵀ * J_uu * discrepancyMatrix M_z ztilde +
        Matrix.fromCols (0 : Matrix (Fin n) (Fin m) ℝ) (rowKronMat J_u M_z) := by rfl

theorem sensitivityMixedMatrix_mulVec_vec2_kronVec
    (J_u : Fin m → ℝ) (J_uu : Matrix (Fin m) (Fin m) ℝ)
    (S_z : Matrix (Fin m) (Fin n) ℝ) (M_z : Matrix (Fin n) (Fin n) ℝ) (ztilde : Fin n → ℝ)
    (s : ℝ) (u : Fin m → ℝ) (y : Fin n → ℝ) :
    sensitivityMixedMatrix J_u J_uu S_z M_z ztilde *ᵥ vec2 (s • u) (kronVec u y) =
      (s + (ztilde ᵥ* M_z) ⬝ᵥ y) • ((S_zᵀ * J_uu) *ᵥ u) + (J_u ⬝ᵥ u) • (M_z *ᵥ y) := by
  rw [sensitivityMixedMatrix_def, add_mulVec, ← mulVec_mulVec,
    ← discrepancy_def, discrepancy_vec2_kronVec, ← add_smul, mulVec_smul,
    fromCols_mulVec_vec2, zero_mulVec, zero_add, rowKronMat_mulVec_kronVec]

/-- Prior precision matrix `W_θ` on `ThetaIdx m n`:
`[[W_u, W_u ⊗ z̃ᵀ M_z], [W_u ⊗ M_z z̃, W_u ⊗ M_z (W_z + z̃ z̃ᵀ) M_z]]`. -/
def priorPrecision (W_u : Matrix (Fin m) (Fin m) ℝ) (W_z M_z : Matrix (Fin n) (Fin n) ℝ)
    (ztilde : Fin n → ℝ) : Matrix (ThetaIdx m n) (ThetaIdx m n) ℝ :=
  Matrix.fromBlocks
    W_u
    (kronRowVec W_u (ztilde ᵥ* M_z))
    (kronColVec W_u (M_z *ᵥ ztilde))
    (W_u ⊗ₖ (M_z * (W_z + vecMulVec ztilde ztilde) * M_z))

theorem priorPrecision_def (W_u : Matrix (Fin m) (Fin m) ℝ) (W_z M_z : Matrix (Fin n) (Fin n) ℝ)
    (ztilde : Fin n → ℝ) :
    priorPrecision W_u W_z M_z ztilde =
      Matrix.fromBlocks
        W_u
        (kronRowVec W_u (ztilde ᵥ* M_z))
        (kronColVec W_u (M_z *ᵥ ztilde))
        (W_u ⊗ₖ (M_z * (W_z + vecMulVec ztilde ztilde) * M_z)) := by rfl

/-- Stacked observation operator `A` whose `ℓ`-th row block is `discrepancyMatrix M_z (z ℓ)`. -/
def obsMatrix (M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) :
    Matrix (Fin N × Fin m) (ThetaIdx m n) ℝ :=
  Matrix.of fun ℓi j ↦ discrepancyMatrix M_z (z ℓi.1) ℓi.2 j

theorem obsMatrix_def (M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) :
    obsMatrix (m := m) M_z z =
      Matrix.of fun ℓi j ↦ discrepancyMatrix M_z (z ℓi.1) ℓi.2 j := by rfl

@[simp]
theorem obsMatrix_apply (M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ℓ : Fin N) (i : Fin m) (j : ThetaIdx m n) :
    obsMatrix M_z z (ℓ, i) j = discrepancyMatrix M_z (z ℓ) i j := by rfl

theorem obsMatrix_mulVec_apply (M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (θ : ThetaIdx m n → ℝ) (ℓ : Fin N) (i : Fin m) :
    (obsMatrix M_z z *ᵥ θ) (ℓ, i) = discrepancy M_z (z ℓ) θ i := by
  simp only [mulVec, dotProduct, obsMatrix_apply, discrepancy_def]

/-- Data Gram matrix `G = e eᵀ + (Z - z̃ eᵀ)ᵀ W_z⁻¹ (Z - z̃ eᵀ)` in `Matrix (Fin N) (Fin N) ℝ`. -/
def dataGramMatrix (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde : Fin n → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun ℓ₁ ℓ₂ ↦ 1 + (z ℓ₁ - ztilde) ⬝ᵥ (W_z⁻¹ *ᵥ (z ℓ₂ - ztilde))

theorem dataGramMatrix_def (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde : Fin n → ℝ) :
    dataGramMatrix W_z z ztilde =
      Matrix.of fun ℓ₁ ℓ₂ ↦ 1 + (z ℓ₁ - ztilde) ⬝ᵥ (W_z⁻¹ *ᵥ (z ℓ₂ - ztilde)) := by rfl

@[simp]
theorem dataGramMatrix_apply (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde : Fin n → ℝ) (ℓ₁ ℓ₂ : Fin N) :
    dataGramMatrix W_z z ztilde ℓ₁ ℓ₂ =
      1 + (z ℓ₁ - ztilde) ⬝ᵥ (W_z⁻¹ *ᵥ (z ℓ₂ - ztilde)) := by rfl

theorem dataGramMatrix_eq_vecMulVec_add (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde : Fin n → ℝ) :
    let Zc : Matrix (Fin n) (Fin N) ℝ := Matrix.of fun i ℓ ↦ z ℓ i - ztilde i
    dataGramMatrix W_z z ztilde =
      vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) + Zcᵀ * W_z⁻¹ * Zc := by
  intro Zc
  ext ℓ₁ ℓ₂
  simp only [dataGramMatrix_apply, Matrix.add_apply, vecMulVec_apply, mul_one, Matrix.mul_assoc,
    Matrix.mul_apply, transpose_apply, mulVec, dotProduct, Zc, Matrix.of_apply, Pi.sub_apply]

end DiscrepancyOperators

end Papers.arxiv_2402_10957
