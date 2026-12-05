module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Priyabrata Bag, Azad Rohilla, and Harsh Trivedi, "Quantum $U$-channels on $S$-spaces",
arXiv:2404.18160v1, https://arxiv.org/abs/2404.18160. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.OperatorSpace.Choi
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Kraus $U$-Decompositions and Choi $U$-Matrices

Formalization of Section 3 (`\label{sec3}`) of Bag, Rohilla, and Trivedi,
*Quantum $U$-channels on $S$-spaces* (`arXiv:2404.18160v1`), on complex matrix algebras
$M_A = M_m(\mathbb{C})$ and $M_B = M_n(\mathbb{C})$ modeled by `CStarMatrix m m ℂ` and
`CStarMatrix n n ℂ` with fundamental unitaries $U_A \in \mathcal{U}(M_A)$ and
$U_B \in \mathcal{U}(M_B)$:

1. **Matrix $U$-positivity, $(U_A, U_B)$-CP maps, and Kraus $U$-maps**:
   $R^{\#_{A,B}} = U_B R^* U_A^*$ and $\psi(V) = \sum_{i} R_i^{\#_{A,B}} V R_i$.
2. **Theorem 3.1**: a linear map $\psi : M_A \to M_B$ is $(U_A, U_B)$-CP if and only if it admits
   a Kraus $U$-decomposition $\psi(V) = \sum_{i} R_i^{\#_{A,B}} V R_i$.
3. **Universal $U$-Choi block matrix and Theorem 3.2**: $D = [U_A e_{ij}]_{i,j}$ is
   $(I_m \otimes U_A)$-positive, and $\psi : M_A \to M_B$ is $(U_A, U_B)$-CP if and only if
   $[U_B^* \psi(U_A e_{ij})]_{i,j} \ge 0$.
4. **Definition 3.3 and Theorem 3.4**: the Choi $U$-matrix
   $C_{\psi}^{U} = [ \psi(U_A e_{ij}) ]_{i,j} = \sum_{i,j} e_{ij} \otimes \psi(U_A e_{ij})$
   characterizes $(U_A, U_B)$-complete positivity via $(I_A \otimes U_B)$-positivity:
   $\psi$ is $(U_A, U_B)$-CP if and only if $C_{\psi}^{U}$ is $(I_A \otimes U_B)$-positive.

## Main declarations

- `Papers.«arxiv-2404.18160».Mat.IsUPositive`,
  `Papers.«arxiv-2404.18160».Mat.diagUnitary`,
  `Papers.«arxiv-2404.18160».Mat.IsUkPositive`,
  `Papers.«arxiv-2404.18160».Mat.IsCompletelyUPositive`,
  `Papers.«arxiv-2404.18160».Mat.IsCompletelyPositive`: matrix-algebra $U$-positivity and
  $(U_A, U_B)$-CP.
- `Papers.«arxiv-2404.18160».Mat.uTwist`, `Papers.«arxiv-2404.18160».Mat.uUntwist`,
  `Papers.«arxiv-2404.18160».Mat.isCompletelyPositive_iff_isCompletelyUPositive_uTwist`: matrix
  $U$-twist correspondence.
- `Papers.«arxiv-2404.18160».Mat.uAdjointMat`,
  `Papers.«arxiv-2404.18160».Mat.krausULinearMap`,
  `Papers.«arxiv-2404.18160».Mat.isCompletelyPositive_iff_exists_kraus`,
  `Papers.«arxiv-2404.18160».Mat.isCompletelyUPositive_krausULinearMap`: Kraus sums and
  Kraus $U$-maps.
- `Papers.«arxiv-2404.18160».Mat.isCompletelyUPositive_iff_exists_krausU`: Theorem 3.1.
- `Papers.«arxiv-2404.18160».Mat.kronCStar`, `Papers.«arxiv-2404.18160».Mat.unitaryKron`:
  Kronecker products of C⋆-matrices and fundamental unitaries.
- `Papers.«arxiv-2404.18160».Mat.universalUChoi`,
  `Papers.«arxiv-2404.18160».Mat.isUkPositive_universalUChoi`,
  `Papers.«arxiv-2404.18160».Mat.choiUMatrix`,
  `Papers.«arxiv-2404.18160».Mat.isCompletelyUPositive_iff_choiUMatrix_isUkPositive`,
  `Papers.«arxiv-2404.18160».Mat.isCompletelyUPositive_iff_block_choiUMatrix_isUPositive`,
  `Papers.«arxiv-2404.18160».Mat.isUkPositive_choiUMatrix_of_isCompletelyUPositive`: Theorems 3.2
  and 3.4 and Definition 3.3.

## Source correspondence

All references are to `main.tex` (`arXiv:2404.18160v1`):
- Section 3 (lines 350–365, `\label{kraus1}`, `\label{kraus}`):
  `isCompletelyPositive_iff_exists_kraus`, `uAdjointMat`, `krausULinearMap`,
  `isCompletelyUPositive_krausULinearMap`.
- Theorem 3.1 (lines 367–380): `isCompletelyUPositive_iff_exists_krausU`.
- Observation & Theorem 3.2 (lines 380–388): `universalUChoi`, `isUkPositive_universalUChoi`,
  `isCompletelyUPositive_iff_choiMatrix_uUntwist_nonneg`,
  `isUkPositive_choiUMatrix_of_isCompletelyUPositive`.
- Definition 3.3 & Theorem 3.4 (lines 390–401): `choiUMatrix`,
  `blockNonUnitalStarAlgEquiv_choiUMatrix`,
  `isCompletelyUPositive_iff_choiUMatrix_isUkPositive`,
  `isCompletelyUPositive_iff_block_choiUMatrix_isUPositive`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace Papers.arxiv_2404_18160

namespace Mat

section MatrixUPositivity

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

/-- A complex matrix $V \in M_m(\mathbb{C})$ (`CStarMatrix m m ℂ`) is **$U$-positive** with
respect to a fundamental unitary $U \in \mathcal{U}(M_m(\mathbb{C}))$ if $U^* V \ge 0$. -/
def IsUPositive [DecidableEq m] (U : unitary (CStarMatrix m m ℂ)) (V : CStarMatrix m m ℂ) : Prop :=
  0 ≤ star (U : CStarMatrix m m ℂ) * V

/-- Unfolding characterization of `IsUPositive`. -/
@[simp, grind =]
theorem isUPositive_iff [DecidableEq m] (U : unitary (CStarMatrix m m ℂ))
    (V : CStarMatrix m m ℂ) :
    IsUPositive U V ↔ 0 ≤ star (U : CStarMatrix m m ℂ) * V :=
  Iff.rfl

/-- Characterization of matrix $U$-positivity via `Matrix.PosSemidef`. -/
theorem isUPositive_iff_posSemidef [DecidableEq m] (U : unitary (CStarMatrix m m ℂ))
    (V : CStarMatrix m m ℂ) :
    IsUPositive U V ↔ (CStarMatrix.ofMatrix.symm (star (U : CStarMatrix m m ℂ) * V)).PosSemidef :=
  CStarMatrix.nonneg_iff_posSemidef

omit [Fintype k] in
/-- Diagonal matrix amplification $U^k = I_k \otimes U$ in
`CStarMatrix k k (CStarMatrix m m ℂ)`. -/
def diagUnitary [DecidableEq m] [DecidableEq k] (U : unitary (CStarMatrix m m ℂ)) :
    CStarMatrix k k (CStarMatrix m m ℂ) :=
  CStarMatrix.ofMatrix (Matrix.diagonal fun _ : k ↦ (U : CStarMatrix m m ℂ))

omit [Fintype k] in
/-- Definitional formula for `diagUnitary`. -/
theorem diagUnitary_def [DecidableEq m] [DecidableEq k] (U : unitary (CStarMatrix m m ℂ)) :
    diagUnitary (k := k) U =
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ : k ↦ (U : CStarMatrix m m ℂ)) :=
  by rfl

omit [Fintype k] in
/-- Entrywise evaluation of `diagUnitary`. -/
@[simp, grind =]
theorem diagUnitary_apply [DecidableEq m] [DecidableEq k] (U : unitary (CStarMatrix m m ℂ))
    (i j : k) :
    diagUnitary (k := k) U i j = if i = j then (U : CStarMatrix m m ℂ) else 0 := by
  simp [diagUnitary_def, Matrix.diagonal_apply]

omit [Fintype k] in
/-- Adjoint of `diagUnitary`. -/
@[simp, grind =]
theorem star_diagUnitary_apply [DecidableEq m] [DecidableEq k] (U : unitary (CStarMatrix m m ℂ))
    (i j : k) :
    (star (diagUnitary (k := k) U)) i j = if i = j then star (U : CStarMatrix m m ℂ) else 0 := by
  rw [CStarMatrix.star_apply, diagUnitary_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- $(U^k)^* U^k = 1$ in `CStarMatrix k k (CStarMatrix m m ℂ)`. -/
@[simp]
theorem star_diagUnitary_mul_self [DecidableEq m] [DecidableEq k]
    (U : unitary (CStarMatrix m m ℂ)) :
    star (diagUnitary (k := k) U) * diagUnitary (k := k) U = 1 := by
  ext i j a b
  have hmul : (star (diagUnitary (k := k) U) * diagUnitary (k := k) U) i j =
      if i = j then (1 : CStarMatrix m m ℂ) else 0 := by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
    · simp only [star_diagUnitary_apply, diagUnitary_apply, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro r _ hri; simp [star_diagUnitary_apply, hri.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hmul, CStarMatrix.one_apply]

/-- $U^k (U^k)^* = 1$ in `CStarMatrix k k (CStarMatrix m m ℂ)`. -/
@[simp]
theorem diagUnitary_mul_star_self [DecidableEq m] [DecidableEq k]
    (U : unitary (CStarMatrix m m ℂ)) :
    diagUnitary (k := k) U * star (diagUnitary (k := k) U) = 1 := by
  ext i j a b
  have hmul : (diagUnitary (k := k) U * star (diagUnitary (k := k) U)) i j =
      if i = j then (1 : CStarMatrix m m ℂ) else 0 := by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
    · simp only [diagUnitary_apply, star_diagUnitary_apply, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro r _ hri; simp [diagUnitary_apply, hri.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hmul, CStarMatrix.one_apply]

/-- Left multiplication by `diagUnitary U` acts entrywise by left multiplication by $U$. -/
@[simp, grind =]
theorem diagUnitary_mul_apply [DecidableEq m] [DecidableEq k] (U : unitary (CStarMatrix m m ℂ))
    (V : CStarMatrix k k (CStarMatrix m m ℂ)) (i j : k) :
    (diagUnitary (k := k) U * V) i j = (U : CStarMatrix m m ℂ) * V i j := by
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
  · simp [diagUnitary_apply]
  · intro r _ hri; simp [diagUnitary_apply, hri.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Left multiplication by `star (diagUnitary U)` acts entrywise by left multiplication by
$U^*$. -/
@[simp, grind =]
theorem star_diagUnitary_mul_apply [DecidableEq m] [DecidableEq k]
    (U : unitary (CStarMatrix m m ℂ))
    (V : CStarMatrix k k (CStarMatrix m m ℂ)) (i j : k) :
    (star (diagUnitary (k := k) U) * V) i j = star (U : CStarMatrix m m ℂ) * V i j := by
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
  · simp [star_diagUnitary_apply]
  · intro r _ hri; simp [star_diagUnitary_apply, hri.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Block matrix $V \in M_k(M_m(\mathbb{C}))$ is **$(I_k \otimes U)$-positive** if
$(U^k)^* V \ge 0$. -/
def IsUkPositive [DecidableEq m] [DecidableEq k] (U : unitary (CStarMatrix m m ℂ))
    (V : CStarMatrix k k (CStarMatrix m m ℂ)) : Prop :=
  0 ≤ star (diagUnitary (k := k) U) * V

/-- Unfolding characterization of `IsUkPositive`. -/
@[simp, grind =]
theorem isUkPositive_iff [DecidableEq m] [DecidableEq k] (U : unitary (CStarMatrix m m ℂ))
    (V : CStarMatrix k k (CStarMatrix m m ℂ)) :
    IsUkPositive U V ↔ 0 ≤ star (diagUnitary (k := k) U) * V :=
  Iff.rfl

/-- $U^k V$ is $(I_k \otimes U)$-positive if and only if $V \ge 0$. -/
theorem isUkPositive_diagUnitary_mul_iff [DecidableEq m] [DecidableEq k]
    (U : unitary (CStarMatrix m m ℂ)) (V : CStarMatrix k k (CStarMatrix m m ℂ)) :
    IsUkPositive U (diagUnitary (k := k) U * V) ↔ 0 ≤ V := by
  rw [isUkPositive_iff, ← mul_assoc, star_diagUnitary_mul_self, one_mul]

/-- Standard complete positivity of a linear map $\phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$. -/
def IsCompletelyPositive (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : Prop :=
  ∀ (l : ℕ) (V : CStarMatrix (Fin l) (Fin l) (CStarMatrix m m ℂ)), 0 ≤ V → 0 ≤ V.map φ

/-- Unfolding characterization of `IsCompletelyPositive`. -/
@[simp, grind =]
theorem isCompletelyPositive_iff (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompletelyPositive φ ↔
      ∀ (l : ℕ) (V : CStarMatrix (Fin l) (Fin l) (CStarMatrix m m ℂ)), 0 ≤ V → 0 ≤ V.map φ :=
  Iff.rfl

/-- Complete $(U_A, U_B)$-positivity of a linear map
$\psi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ (Definition 1.6(2) / Section 3). -/
def IsCompletelyUPositive [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : Prop :=
  ∀ (l : ℕ) (V : CStarMatrix (Fin l) (Fin l) (CStarMatrix m m ℂ)),
    IsUkPositive U_A V → IsUkPositive U_B (V.map ψ)

/-- Unfolding characterization of `IsCompletelyUPositive`. -/
@[simp, grind =]
theorem isCompletelyUPositive_iff [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompletelyUPositive U_A U_B ψ ↔
      ∀ (l : ℕ) (V : CStarMatrix (Fin l) (Fin l) (CStarMatrix m m ℂ)),
        IsUkPositive U_A V → IsUkPositive U_B (V.map ψ) :=
  Iff.rfl

/-- Matrix-level $U$-twist $\psi(X) = U_B \phi(U_A^* X)$. -/
def uTwist [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ where
  toFun X := (U_B : CStarMatrix n n ℂ) * φ (star (U_A : CStarMatrix m m ℂ) * X)
  map_add' X Y := by simp [mul_add]
  map_smul' c X := by simp

/-- Definitional formula for `uTwist`. -/
theorem uTwist_def [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    ⇑(uTwist U_A U_B φ) =
      fun X ↦ (U_B : CStarMatrix n n ℂ) * φ (star (U_A : CStarMatrix m m ℂ) * X) :=
  by rfl

/-- Pointwise evaluation of `uTwist`. -/
@[simp, grind =]
theorem uTwist_apply [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) (X : CStarMatrix m m ℂ) :
    uTwist U_A U_B φ X = (U_B : CStarMatrix n n ℂ) * φ (star (U_A : CStarMatrix m m ℂ) * X) :=
  by rfl

/-- Matrix-level inverse untwist $\phi(X) = U_B^* \psi(U_A X)$. -/
def uUntwist [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ where
  toFun X := star (U_B : CStarMatrix n n ℂ) * ψ ((U_A : CStarMatrix m m ℂ) * X)
  map_add' X Y := by simp [mul_add]
  map_smul' c X := by simp

/-- Definitional formula for `uUntwist`. -/
theorem uUntwist_def [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    ⇑(uUntwist U_A U_B ψ) =
      fun X ↦ star (U_B : CStarMatrix n n ℂ) * ψ ((U_A : CStarMatrix m m ℂ) * X) :=
  by rfl

/-- Pointwise evaluation of `uUntwist`. -/
@[simp, grind =]
theorem uUntwist_apply [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) (X : CStarMatrix m m ℂ) :
    uUntwist U_A U_B ψ X = star (U_B : CStarMatrix n n ℂ) * ψ ((U_A : CStarMatrix m m ℂ) * X) :=
  by rfl

/-- `Mat.uUntwist` is left-inverse to `Mat.uTwist`. -/
@[simp]
theorem uUntwist_uTwist [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    uUntwist U_A U_B (uTwist U_A U_B φ) = φ := by
  ext X i j
  simp only [uUntwist_apply, uTwist_apply, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]

/-- `Mat.uTwist` is left-inverse to `Mat.uUntwist`. -/
@[simp]
theorem uTwist_uUntwist [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    uTwist U_A U_B (uUntwist U_A U_B ψ) = ψ := by
  ext X i j
  simp only [uTwist_apply, uUntwist_apply, ← mul_assoc,
    Unitary.mul_star_self_of_mem U_A.2, Unitary.mul_star_self_of_mem U_B.2, one_mul]

/-- Amplification identity for `Mat.uTwist`. -/
theorem map_uTwist_eq [DecidableEq m] [DecidableEq n] [DecidableEq k]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ)
    (V : CStarMatrix k k (CStarMatrix m m ℂ)) :
    V.map (uTwist U_A U_B φ) =
      diagUnitary (k := k) U_B * (star (diagUnitary (k := k) U_A) * V).map φ := by
  ext i j a b
  simp [CStarMatrix.map_apply, diagUnitary_mul_apply, star_diagUnitary_mul_apply, uTwist_apply]

/-- Matrix-level Proposition 2.1: $\phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is CP if and only
if $\psi = \mathrm{uTwist}\,U_A\,U_B\,\phi$ is $(U_A, U_B)$-CP. -/
theorem isCompletelyPositive_iff_isCompletelyUPositive_uTwist [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompletelyPositive φ ↔ IsCompletelyUPositive U_A U_B (uTwist U_A U_B φ) := by
  constructor
  · intro hφ l V hV
    rw [isUkPositive_iff, map_uTwist_eq, ← mul_assoc, star_diagUnitary_mul_self, one_mul]
    exact hφ l (star (diagUnitary (k := Fin l) U_A) * V) hV
  · intro hψ l V hV
    have hUV : IsUkPositive U_A (diagUnitary (k := Fin l) U_A * V) :=
      (isUkPositive_diagUnitary_mul_iff U_A V).mpr hV
    have hmap := hψ l (diagUnitary (k := Fin l) U_A * V) hUV
    rw [isUkPositive_iff, map_uTwist_eq, ← mul_assoc, star_diagUnitary_mul_self, one_mul,
      ← mul_assoc, star_diagUnitary_mul_self, one_mul] at hmap
    exact hmap

/-- Untwisted matrix-level Proposition 2.1: $\psi$ is $(U_A, U_B)$-CP if and only if
$\phi(X) = U_B^* \psi(U_A X)$ is CP. -/
theorem isCompletelyUPositive_iff_isCompletelyPositive_uUntwist [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompletelyUPositive U_A U_B ψ ↔ IsCompletelyPositive (uUntwist U_A U_B ψ) := by
  have h := isCompletelyPositive_iff_isCompletelyUPositive_uTwist U_A U_B (uUntwist U_A U_B ψ)
  rw [uTwist_uUntwist] at h
  exact h.symm

/-! ### Kraus $U$-decomposition (Equations `\label{kraus1}`, `\label{kraus}` and Theorem 3.1) -/

/-- Equation `\label{kraus1}` (lines 351–354): a linear map
$\phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is completely positive if and only if it admits a
finite Kraus decomposition $\phi(V) = \sum_{i=1}^{l} R_i^* V R_i$ with
$R_i \in M_{m,n}(\mathbb{C})$. -/
theorem isCompletelyPositive_iff_exists_kraus
    (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompletelyPositive φ ↔
      ∃ (l : ℕ) (R : Fin l → CStarMatrix m n ℂ),
        ∀ V : CStarMatrix m m ℂ, φ V = ∑ i : Fin l, (R i).conjTranspose * V * R i := by
  constructor
  · intro hφ
    obtain ⟨K, hK⟩ := (CStarMatrix.forall_map_cstarMatrix_nonneg_iff_exists_kraus φ).mp hφ
    let e := Fintype.equivFin (m × n)
    refine ⟨Fintype.card (m × n), fun i ↦ K (e.symm i), fun V ↦ ?_⟩
    rw [hK V]
    exact (Equiv.sum_comp e.symm fun s ↦ (K s).conjTranspose * V * K s).symm
  · rintro ⟨l, R, hR⟩
    have heq : φ = CStarMatrix.krausLinearMap R := by
      ext V i j
      exact congrArg (fun M ↦ M i j) (hR V)
    rw [heq]
    intro k M hM
    exact (CStarMatrix.krausMap R).map_cstarMatrix_nonneg' k M hM

/-- The cross-matrix $U$-adjoint $R^{\#_{A,B}} := U_B R^* U_A^*$ of a rectangular matrix
$R \in M_{m,n}(\mathbb{C})$ (Section 3, line 358). -/
def uAdjointMat [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (R : CStarMatrix m n ℂ) : CStarMatrix n m ℂ :=
  (U_B : CStarMatrix n n ℂ) * R.conjTranspose * star (U_A : CStarMatrix m m ℂ)

/-- Definitional formula for `uAdjointMat`. -/
theorem uAdjointMat_def [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (R : CStarMatrix m n ℂ) :
    uAdjointMat U_A U_B R =
      (U_B : CStarMatrix n n ℂ) * R.conjTranspose * star (U_A : CStarMatrix m m ℂ) :=
  by rfl

/-- The Kraus $U$-sum linear map $\psi(V) = \sum_{s \in \iota} R_s^{\#_{A,B}} V R_s$
(Equation `\label{kraus}`, line 357). -/
def krausULinearMap [DecidableEq m] [DecidableEq n] {ι : Type*} [Fintype ι]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (R : ι → CStarMatrix m n ℂ) : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ where
  toFun V := ∑ s : ι, uAdjointMat U_A U_B (R s) * V * R s
  map_add' V W := by simp only [CStarMatrix.mul_add, CStarMatrix.add_mul, Finset.sum_add_distrib]
  map_smul' c V := by
    simp only [CStarMatrix.mul_smul, CStarMatrix.smul_mul, RingHom.id_apply, Finset.smul_sum]

/-- Definitional formula for `krausULinearMap`. -/
theorem krausULinearMap_def [DecidableEq m] [DecidableEq n] {ι : Type*} [Fintype ι]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (R : ι → CStarMatrix m n ℂ) :
    ⇑(krausULinearMap U_A U_B R) = fun V ↦ ∑ s : ι, uAdjointMat U_A U_B (R s) * V * R s :=
  by rfl

/-- Pointwise evaluation of `krausULinearMap`. -/
@[simp, grind =]
theorem krausULinearMap_apply [DecidableEq m] [DecidableEq n] {ι : Type*} [Fintype ι]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (R : ι → CStarMatrix m n ℂ) (V : CStarMatrix m m ℂ) :
    krausULinearMap U_A U_B R V = ∑ s : ι, uAdjointMat U_A U_B (R s) * V * R s :=
  by rfl

private lemma rect_mul_assoc {a b c d : Type*} [Fintype b] [Fintype c]
    (A : CStarMatrix a b ℂ) (B : CStarMatrix b c ℂ) (C : CStarMatrix c d ℂ) :
    A * B * C = A * (B * C) :=
  CStarMatrix.ofMatrix.symm.injective (Matrix.mul_assoc _ _ _)

/-- `krausULinearMap` is the $U$-twist of the ordinary Kraus map `CStarMatrix.krausLinearMap`. -/
theorem krausULinearMap_eq_uTwist [DecidableEq m] [DecidableEq n] {ι : Type*} [Fintype ι]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (R : ι → CStarMatrix m n ℂ) :
    krausULinearMap U_A U_B R = uTwist U_A U_B (CStarMatrix.krausLinearMap R) := by
  ext V i j
  simp only [krausULinearMap_apply, uTwist_apply, CStarMatrix.krausLinearMap_apply,
    uAdjointMat_def, Finset.mul_sum, CStarMatrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hterm :
      (U_B : CStarMatrix n n ℂ) * (R s).conjTranspose * star (U_A : CStarMatrix m m ℂ) * V * R s =
        (U_B : CStarMatrix n n ℂ) *
          ((R s).conjTranspose * (star (U_A : CStarMatrix m m ℂ) * V) * R s) := by
    simp only [rect_mul_assoc]
  exact congrArg (fun M ↦ M i j) hterm

/-- Sufficiency direction of **Theorem 3.1** (lines 357–364): every Kraus $U$-map
$V \mapsto \sum_{s} R_s^{\#_{A,B}} V R_s$ is $(U_A, U_B)$-CP. -/
theorem isCompletelyUPositive_krausULinearMap [DecidableEq m] [DecidableEq n] {ι : Type*}
    [Fintype ι] (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (R : ι → CStarMatrix m n ℂ) :
    IsCompletelyUPositive U_A U_B (krausULinearMap U_A U_B R) := by
  rw [krausULinearMap_eq_uTwist, ← isCompletelyPositive_iff_isCompletelyUPositive_uTwist]
  intro l M hM
  exact (CStarMatrix.krausMap R).map_cstarMatrix_nonneg' l M hM

/-- **Theorem 3.1** (lines 367–380): a linear map $\psi : M_A \to M_B$ is $(U_A, U_B)$-CP if and
only if it admits a finite Kraus $U$-decomposition
$\psi(V) = \sum_{i=1}^{l} R_i^{\#_{A,B}} V R_i$ with $R_i \in M_{m,n}(\mathbb{C})$. -/
theorem isCompletelyUPositive_iff_exists_krausU [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompletelyUPositive U_A U_B ψ ↔
      ∃ (l : ℕ) (R : Fin l → CStarMatrix m n ℂ),
        ∀ V : CStarMatrix m m ℂ, ψ V = ∑ i : Fin l, uAdjointMat U_A U_B (R i) * V * R i := by
  constructor
  · intro hψ
    have hφ : IsCompletelyPositive (uUntwist U_A U_B ψ) :=
      (isCompletelyUPositive_iff_isCompletelyPositive_uUntwist U_A U_B ψ).mp hψ
    obtain ⟨K, hK⟩ :=
      (CStarMatrix.forall_map_cstarMatrix_nonneg_iff_exists_kraus (uUntwist U_A U_B ψ)).mp hφ
    let e := Fintype.equivFin (m × n)
    refine ⟨Fintype.card (m × n), fun i ↦ K (e.symm i), fun V ↦ ?_⟩
    have hsum :
        (∑ i : Fin (Fintype.card (m × n)),
            uAdjointMat U_A U_B (K (e.symm i)) * V * K (e.symm i)) =
          ∑ s : m × n, uAdjointMat U_A U_B (K s) * V * K s :=
      Equiv.sum_comp e.symm fun s ↦ uAdjointMat U_A U_B (K s) * V * K s
    rw [hsum]
    have htwist : ψ V = uTwist U_A U_B (uUntwist U_A U_B ψ) V := by
      rw [uTwist_uUntwist]
    rw [htwist, uTwist_apply, hK (star (U_A : CStarMatrix m m ℂ) * V), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [uAdjointMat_def, rect_mul_assoc]
  · rintro ⟨l, R, hR⟩
    have heq : ψ = krausULinearMap U_A U_B R := by
      ext V i j
      exact congrArg (fun M ↦ M i j) (hR V)
    rw [heq]
    exact isCompletelyUPositive_krausULinearMap U_A U_B R

/-! ### Kronecker products of C⋆-matrices and fundamental unitaries -/

omit [Fintype m] [Fintype n] in
/-- Kronecker product $A \otimes B$ in `CStarMatrix (m × n) (m × n) ℂ`. -/
def kronCStar (A : CStarMatrix m m ℂ) (B : CStarMatrix n n ℂ) :
    CStarMatrix (m × n) (m × n) ℂ :=
  CStarMatrix.ofMatrix (Matrix.kroneckerMap (· * ·)
    (CStarMatrix.ofMatrix.symm A) (CStarMatrix.ofMatrix.symm B))

omit [Fintype m] [Fintype n] in
/-- Definitional formula for `kronCStar`. -/
theorem kronCStar_def (A : CStarMatrix m m ℂ) (B : CStarMatrix n n ℂ) :
    kronCStar A B = CStarMatrix.ofMatrix (Matrix.kroneckerMap (· * ·)
      (CStarMatrix.ofMatrix.symm A) (CStarMatrix.ofMatrix.symm B)) :=
  by rfl

omit [Fintype m] [Fintype n] in
/-- Entrywise evaluation of `kronCStar`. -/
@[simp, grind =]
theorem kronCStar_apply (A : CStarMatrix m m ℂ) (B : CStarMatrix n n ℂ) (p q : m × n) :
    kronCStar A B p q = A p.1 q.1 * B p.2 q.2 :=
  by rfl

/-- Multiplication of Kronecker products:
$(A_1 \otimes B_1)(A_2 \otimes B_2) = (A_1 A_2) \otimes (B_1 B_2)$. -/
theorem kronCStar_mul (A₁ A₂ : CStarMatrix m m ℂ) (B₁ B₂ : CStarMatrix n n ℂ) :
    kronCStar A₁ B₁ * kronCStar A₂ B₂ = kronCStar (A₁ * A₂) (B₁ * B₂) := by
  exact CStarMatrix.ofMatrix.symm.injective (Matrix.mul_kronecker_mul _ _ _ _).symm

omit [Fintype m] [Fintype n] in
/-- Adjoint of a Kronecker product: $(A \otimes B)^* = A^* \otimes B^*$. -/
@[simp]
theorem star_kronCStar (A : CStarMatrix m m ℂ) (B : CStarMatrix n n ℂ) :
    star (kronCStar A B) = kronCStar (star A) (star B) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [CStarMatrix.star_apply, star_mul']

omit [Fintype m] [Fintype n] in
/-- Kronecker product of identities is the identity: $I_m \otimes I_n = I_{m \times n}$. -/
@[simp]
theorem kronCStar_one [DecidableEq m] [DecidableEq n] :
    kronCStar (1 : CStarMatrix m m ℂ) (1 : CStarMatrix n n ℂ) = 1 :=
  CStarMatrix.ofMatrix.symm.injective Matrix.one_kronecker_one

/-- Kronecker product of two positive matrices is positive. -/
theorem kronCStar_nonneg {A : CStarMatrix m m ℂ} {B : CStarMatrix n n ℂ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ kronCStar A B := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
  rw [← kronCStar_mul, ← star_kronCStar]
  exact star_mul_self_nonneg (kronCStar R S)

/-- Kronecker product of two fundamental unitaries $U_A \otimes U_B$. -/
def unitaryKron [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ)) :
    unitary (CStarMatrix (m × n) (m × n) ℂ) :=
  ⟨kronCStar (U_A : CStarMatrix m m ℂ) (U_B : CStarMatrix n n ℂ), by
    rw [Unitary.mem_iff, star_kronCStar, kronCStar_mul, kronCStar_mul,
      Unitary.coe_star_mul_self, Unitary.coe_star_mul_self,
      Unitary.mul_star_self_of_mem U_A.2, Unitary.mul_star_self_of_mem U_B.2, kronCStar_one]
    exact ⟨rfl, rfl⟩⟩

/-- Underlying matrix of `unitaryKron U_A U_B` is `kronCStar U_A U_B`. -/
@[simp]
theorem coe_unitaryKron [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ)) :
    (unitaryKron U_A U_B : CStarMatrix (m × n) (m × n) ℂ) =
      kronCStar (U_A : CStarMatrix m m ℂ) (U_B : CStarMatrix n n ℂ) :=
  by rfl

/-- Block flattening identifies `diagUnitary (k := k) U` with $I_k \otimes U$. -/
theorem blockNonUnitalStarAlgEquiv_diagUnitary [DecidableEq m] [DecidableEq k]
    (U : unitary (CStarMatrix m m ℂ)) :
    CStarMatrix.blockNonUnitalStarAlgEquiv (diagUnitary (k := k) U) =
      (unitaryKron (1 : unitary (CStarMatrix k k ℂ)) U : CStarMatrix (k × m) (k × m) ℂ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, diagUnitary_apply,
    coe_unitaryKron, kronCStar_apply, OneMemClass.coe_one, CStarMatrix.one_apply]
  split_ifs <;> simp

/-! ### Universal $U$-Choi matrix and Choi $U$-matrix (Theorems 3.2, 3.4 & Definition 3.3) -/

/-- The universal $U$-Choi block matrix $D = [U_A e_{ij}]_{i,j} = (I_m \otimes U_A) \Omega_m$
in $M_m(M_m(\mathbb{C}))$ (Section 3, line 380). -/
def universalUChoi [DecidableEq m] (U_A : unitary (CStarMatrix m m ℂ)) :
    CStarMatrix m m (CStarMatrix m m ℂ) :=
  diagUnitary (k := m) U_A * CStarMatrix.universalChoi m

/-- Definitional formula for `universalUChoi`. -/
theorem universalUChoi_def [DecidableEq m] (U_A : unitary (CStarMatrix m m ℂ)) :
    universalUChoi U_A = diagUnitary (k := m) U_A * CStarMatrix.universalChoi m :=
  by rfl

/-- Entrywise formula for `universalUChoi`: the $(i, j)$-block is $U_A e_{ij}$. -/
@[simp, grind =]
theorem universalUChoi_apply [DecidableEq m] (U_A : unitary (CStarMatrix m m ℂ)) (i j : m) :
    universalUChoi U_A i j = (U_A : CStarMatrix m m ℂ) * CStarMatrix.stdBasis i j := by
  simp [universalUChoi_def, diagUnitary_mul_apply]

/-- Observation (Section 3, lines 380–382): $D = [U_A e_{ij}]_{i,j}$ is
$(I_m \otimes U_A)$-positive. -/
theorem isUkPositive_universalUChoi [DecidableEq m] (U_A : unitary (CStarMatrix m m ℂ)) :
    IsUkPositive U_A (universalUChoi U_A) := by
  rw [universalUChoi_def, isUkPositive_diagUnitary_mul_iff]
  exact CStarMatrix.universalChoi_nonneg

omit [Fintype n] in
/-- **Definition 3.3** (lines 391–393): the **Choi $U$-matrix**
$C_{\psi}^{U} = [\psi(U_A e_{ij})]_{i,j} \in M_m(M_n(\mathbb{C}))$ of a linear map
$\psi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$. -/
def choiUMatrix [DecidableEq m] (U_A : unitary (CStarMatrix m m ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    CStarMatrix m m (CStarMatrix n n ℂ) :=
  (universalUChoi U_A).map ψ

omit [Fintype n] in
/-- Explicit formula for `choiUMatrix`. -/
theorem choiUMatrix_def [DecidableEq m] (U_A : unitary (CStarMatrix m m ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    choiUMatrix U_A ψ = (universalUChoi U_A).map ψ :=
  by rfl

omit [Fintype n] in
/-- The $(i, j)$-block of $C_{\psi}^{U}$ is $\psi(U_A e_{ij})$. -/
@[simp, grind =]
theorem choiUMatrix_apply [DecidableEq m] (U_A : unitary (CStarMatrix m m ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) (i j : m) :
    choiUMatrix U_A ψ i j = ψ ((U_A : CStarMatrix m m ℂ) * CStarMatrix.stdBasis i j) := by
  simp [choiUMatrix_def, CStarMatrix.map_apply]

/-- Block-flattening identification of `choiUMatrix` with the Kronecker sum
$\sum_{i,j} e_{ij} \otimes \psi(U_A e_{ij})$ (Definition 3.3). -/
theorem blockNonUnitalStarAlgEquiv_choiUMatrix [DecidableEq m]
    (U_A : unitary (CStarMatrix m m ℂ)) (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv (choiUMatrix U_A ψ)) =
      ∑ i : m, ∑ j : m,
        Matrix.kroneckerMap (· * ·) (Matrix.single i j (1 : ℂ))
          (CStarMatrix.ofMatrix.symm
            (ψ ((U_A : CStarMatrix m m ℂ) * CStarMatrix.stdBasis i j))) := by
  ext ⟨a, α⟩ ⟨b, β⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
    choiUMatrix_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hia]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- The untwisted Choi matrix equals $(I_m \otimes U_B^*) C_{\psi}^{U}$:
$C_{uUntwist\,\psi} = (I_m \otimes U_B^*) C_{\psi}^{U}$. -/
theorem star_diagUnitary_mul_choiUMatrix [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    star (diagUnitary (k := m) U_B) * choiUMatrix U_A ψ =
      CStarMatrix.choiMatrix (uUntwist U_A U_B ψ) := by
  ext i j a b
  simp [star_diagUnitary_mul_apply, choiUMatrix_apply, CStarMatrix.choiMatrix_apply,
    uUntwist_apply]

/-- **Theorem 3.2** (lines 383–388): a linear map $\psi : M_A \to M_B$ is $(U_A, U_B)$-CP if and
only if $[U_B^* \psi(U_A e_{ij})]_{i,j}$ is positive. -/
theorem isCompletelyUPositive_iff_choiMatrix_uUntwist_nonneg [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompletelyUPositive U_A U_B ψ ↔
      0 ≤ CStarMatrix.ofMatrix (Matrix.of fun i j : m ↦
        star (U_B : CStarMatrix n n ℂ) *
          ψ ((U_A : CStarMatrix m m ℂ) * CStarMatrix.stdBasis i j)) := by
  rw [isCompletelyUPositive_iff_isCompletelyPositive_uUntwist, isCompletelyPositive_iff,
    CStarMatrix.forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg]
  have heq :
      CStarMatrix.choiMatrix (uUntwist U_A U_B ψ) =
        CStarMatrix.ofMatrix (Matrix.of fun i j : m ↦
          star (U_B : CStarMatrix n n ℂ) *
            ψ ((U_A : CStarMatrix m m ℂ) * CStarMatrix.stdBasis i j)) := by
    ext i j a b
    simp [CStarMatrix.choiMatrix_apply, uUntwist_apply]
  rw [heq]

/-- **Theorem 3.4** (lines 394–401, block form): a linear map $\psi : M_A \to M_B$ is
$(U_A, U_B)$-CP if and only if its block Choi $U$-matrix $C_{\psi}^{U}$ is
$(I_A \otimes U_B)$-positive. -/
theorem isCompletelyUPositive_iff_choiUMatrix_isUkPositive [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompletelyUPositive U_A U_B ψ ↔ IsUkPositive U_B (choiUMatrix U_A ψ) := by
  rw [isUkPositive_iff, star_diagUnitary_mul_choiUMatrix,
    isCompletelyUPositive_iff_isCompletelyPositive_uUntwist, isCompletelyPositive_iff,
    CStarMatrix.forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg]

/-- **Theorem 3.4** (lines 394–401, flattened tensor-product form): a linear map
$\psi : M_A \to M_B$ is $(U_A, U_B)$-CP if and only if the flattened Choi $U$-matrix
$C_{\psi}^{U} \in M_A \otimes M_B$ is $(I_A \otimes U_B)$-positive. -/
theorem isCompletelyUPositive_iff_block_choiUMatrix_isUPositive [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompletelyUPositive U_A U_B ψ ↔
      IsUPositive (unitaryKron (1 : unitary (CStarMatrix m m ℂ)) U_B)
        (CStarMatrix.blockNonUnitalStarAlgEquiv (choiUMatrix U_A ψ)) := by
  rw [isCompletelyUPositive_iff_choiUMatrix_isUkPositive U_A U_B ψ,
    isUPositive_iff, isUkPositive_iff,
    ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, map_mul, map_star,
    blockNonUnitalStarAlgEquiv_diagUnitary (k := m) U_B]

/-- Observation (Section 3, line 382): if $\psi : M_A \to M_B$ is $(U_A, U_B)$-CP, then its
Choi $U$-matrix $C_{\psi}^{U} = [\psi(U_A e_{ij})]_{i,j}$ is $(I_m \otimes U_B)$-positive. -/
theorem isUkPositive_choiUMatrix_of_isCompletelyUPositive [DecidableEq m] [DecidableEq n]
    {U_A : unitary (CStarMatrix m m ℂ)} {U_B : unitary (CStarMatrix n n ℂ)}
    {ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (hψ : IsCompletelyUPositive U_A U_B ψ) :
    IsUkPositive U_B (choiUMatrix U_A ψ) :=
  (isCompletelyUPositive_iff_choiUMatrix_isUkPositive U_A U_B ψ).mp hψ

end MatrixUPositivity

end Mat

end Papers.arxiv_2404_18160
