module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilbert J. Groenewald, Sanne ter Horst,
   Hugo J. Woerdeman, "Indefinite determinantal representations versus nonsingularities on the
   noncommutative d-torus", arXiv:2411.05385, https://arxiv.org/abs/2411.05385v1, DOI:
   https://doi.org/10.1016/j.laa.2025.04.024. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockScalarShift
public import PaperLib.Optimization.Conic.HermitianSemidefinite

import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness

/-!
# Block-Partition Slicing, the Hermitian Stein Subspace $\mathcal{W}_K$, and Orthogonal Duality

Block-row and diagonal-block matrix slicing along an ordered partition $N = \sum_{j=1}^d n_j$, the
real Hermitian block-Stein subspace
$$\mathcal{W}_K = \left\{\bigoplus_{j=1}^d H_j - K \left(\bigoplus_{j=1}^d H_j\right) K^* :
  H_j \in \mathcal{H}_{n_j}\right\} \le \mathcal{H}_N,$$
the trace-orthogonal complement $\mathcal{W}_K^\perp$ together with the row-block unitary
characterization of positive semidefinite Gram factorizations $L = X X^* \in \mathcal{W}_K^\perp$,
and the conic Hahn–Banach / Stiemke strict feasibility equivalence between
$\mathcal{W}_K \cap \mathrm{PD} \neq \emptyset$ and $\mathcal{W}_K^\perp \cap \mathrm{PSD} = \{0\}$.

## Main declarations

- `partEquiv`, `rowBlock`, `fromRowBlocks`, `diagBlock`, `rowBlock_fromRowBlocks`,
  `fromRowBlocks_rowBlock`, `rowBlock_ext_iff`, `rowBlock_blockDiagMatrix_mul`,
  `diagBlock_blockDiagMatrix`, `diagBlock_mul_conjTranspose`, `trace_mul_blockDiagMatrix`:
  ordered partition equivalence `(Σ j : Fin d, Fin (n j)) ≃ Fin N`, row-block decomposition,
  diagonal-block extraction, and trace pairing against block-diagonal matrices.
- `HermFrobenius.finrank_eq_sq`, `hermBlockSteinMap`, `hermSubspaceWK`, `mem_hermSubspaceWK_iff`,
  `mem_hermSubspaceWK_iff_exists_isHermitian`, `finrank_hermSubspaceWK_le`,
  `finrank_hermSubspaceWK_add_finrank_orthogonal`: real dimension $k^2$ of $\mathcal{H}_k$, the
  block-Stein linear operator, and the subspace $\mathcal{W}_K \le \mathcal{H}_N$ with dimension
  bound $\dim_{\mathbb{R}} \mathcal{W}_K \le \sum_{j=1}^d n_j^2$.
- `mem_orthogonal_hermSubspaceWK_iff`, `mem_orthogonal_hermSubspaceWK_iff_exists_unitary_rowBlock`,
  `mem_orthogonal_hermSubspaceWK_iff_exists_unitary`: diagonal-block vanishing description of
  $\mathcal{W}_K^\perp$ and row-block unitary characterization $K^* X = [X_j V_j]_{j=1}^d$ for
  $L = X X^*$.
- `exists_mem_hermSubspaceWK_posDef_iff`: conic strict feasibility equivalence
  $(\exists W \in \mathcal{W}_K,\, W > 0) \iff (\forall L \in \mathcal{W}_K^\perp,\, L \ge 0 \to
  L = 0)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.05385`), Section 2:
- Lines 154–158 ($\mathcal{W}_K \le \mathcal{H}_n$): `partEquiv`, `rowBlock`, `fromRowBlocks`,
  `diagBlock`, `hermBlockSteinMap`, `hermSubspaceWK`, `HermFrobenius.finrank_eq_sq`,
  `finrank_hermSubspaceWK_le`.
- `\label{L:WKperp}`, `\label{V1Vd}` (lines 160–193): `mem_orthogonal_hermSubspaceWK_iff`,
  `mem_orthogonal_hermSubspaceWK_iff_exists_unitary_rowBlock`,
  `mem_orthogonal_hermSubspaceWK_iff_exists_unitary`.
- `\label{P:Wequiv}` `(ii) ↔ (iii)` (lines 201–202 and 214): `exists_mem_hermSubspaceWK_posDef_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2411_05385

open Matrix

/-! ### 1. Ordered Partition Equivalence and Block Slicing -/

section BlockPartition

variable {d N : ℕ} {n : Fin d → ℕ}

/-- Canonical order-preserving equivalence `(Σ j : Fin d, Fin (n j)) ≃ Fin N` associated to an
ordered partition `hn : N = ∑ j : Fin d, n j`. -/
def partEquiv (hn : N = ∑ j : Fin d, n j) : (Σ j : Fin d, Fin (n j)) ≃ Fin N :=
  (Matrix.BlockScalar.blockIndexEquiv n).trans (finCongr hn.symm)

theorem partEquiv_def (hn : N = ∑ j : Fin d, n j) :
    partEquiv hn = (Matrix.BlockScalar.blockIndexEquiv n).trans (finCongr hn.symm) := rfl

/-- Extracts the `j`-th row block `Fin (n j) × α` of `X : Matrix (Fin N) α R` along the ordered
partition `hn : N = ∑ j : Fin d, n j`. -/
def rowBlock (hn : N = ∑ j : Fin d, n j) {α R : Type*} (X : Matrix (Fin N) α R) (j : Fin d) :
    Matrix (Fin (n j)) α R :=
  fun a l ↦ X (partEquiv hn ⟨j, a⟩) l

theorem rowBlock_def (hn : N = ∑ j : Fin d, n j) {α R : Type*} (X : Matrix (Fin N) α R)
    (j : Fin d) : rowBlock hn X j = fun a l ↦ X (partEquiv hn ⟨j, a⟩) l := rfl

@[simp, grind =]
theorem rowBlock_apply (hn : N = ∑ j : Fin d, n j) {α R : Type*} (X : Matrix (Fin N) α R)
    (j : Fin d) (a : Fin (n j)) (l : α) :
    rowBlock hn X j a l = X (partEquiv hn ⟨j, a⟩) l := rfl

/-- Reassembles a vertically stacked matrix `Matrix (Fin N) α R` from its row blocks
`B : ∀ j : Fin d, Matrix (Fin (n j)) α R` along `hn : N = ∑ j : Fin d, n j`. -/
def fromRowBlocks (hn : N = ∑ j : Fin d, n j) {α R : Type*}
    (B : ∀ j : Fin d, Matrix (Fin (n j)) α R) : Matrix (Fin N) α R :=
  fun i l ↦ B ((partEquiv hn).symm i).1 ((partEquiv hn).symm i).2 l

theorem fromRowBlocks_def (hn : N = ∑ j : Fin d, n j) {α R : Type*}
    (B : ∀ j : Fin d, Matrix (Fin (n j)) α R) :
    fromRowBlocks hn B = fun i l ↦ B ((partEquiv hn).symm i).1 ((partEquiv hn).symm i).2 l := rfl

@[simp, grind =]
theorem fromRowBlocks_partEquiv (hn : N = ∑ j : Fin d, n j) {α R : Type*}
    (B : ∀ j : Fin d, Matrix (Fin (n j)) α R) (j : Fin d) (a : Fin (n j)) (l : α) :
    fromRowBlocks hn B (partEquiv hn ⟨j, a⟩) l = B j a l := by
  simp only [fromRowBlocks_def]
  generalize h : (partEquiv hn).symm (partEquiv hn ⟨j, a⟩) = p
  obtain rfl : p = ⟨j, a⟩ := h.symm.trans ((partEquiv hn).symm_apply_apply ⟨j, a⟩)
  rfl

/-- Extracts the `j`-th diagonal block `Fin (n j) × Fin (n j)` of `A : Matrix (Fin N) (Fin N) R`
along `hn : N = ∑ j : Fin d, n j`. -/
def diagBlock (hn : N = ∑ j : Fin d, n j) {R : Type*} (A : Matrix (Fin N) (Fin N) R) (j : Fin d) :
    Matrix (Fin (n j)) (Fin (n j)) R :=
  fun a b ↦ A (partEquiv hn ⟨j, a⟩) (partEquiv hn ⟨j, b⟩)

theorem diagBlock_def (hn : N = ∑ j : Fin d, n j) {R : Type*} (A : Matrix (Fin N) (Fin N) R)
    (j : Fin d) :
    diagBlock hn A j = fun a b ↦ A (partEquiv hn ⟨j, a⟩) (partEquiv hn ⟨j, b⟩) := rfl

@[simp, grind =]
theorem diagBlock_apply (hn : N = ∑ j : Fin d, n j) {R : Type*} (A : Matrix (Fin N) (Fin N) R)
    (j : Fin d) (a b : Fin (n j)) :
    diagBlock hn A j a b = A (partEquiv hn ⟨j, a⟩) (partEquiv hn ⟨j, b⟩) := rfl

@[simp, grind =]
theorem rowBlock_fromRowBlocks (hn : N = ∑ j : Fin d, n j) {α R : Type*}
    (B : ∀ j : Fin d, Matrix (Fin (n j)) α R) (j : Fin d) :
    rowBlock hn (fromRowBlocks hn B) j = B j := by
  ext a l; exact fromRowBlocks_partEquiv hn B j a l

@[simp, grind =]
theorem fromRowBlocks_rowBlock (hn : N = ∑ j : Fin d, n j) {α R : Type*}
    (X : Matrix (Fin N) α R) :
    fromRowBlocks hn (rowBlock hn X) = X := by
  ext i l; simp [fromRowBlocks_def, rowBlock_apply]

/-- Two matrices on `Fin N × α` are equal if and only if all of their row blocks along `hn` agree.
-/
theorem rowBlock_ext_iff (hn : N = ∑ j : Fin d, n j) {α R : Type*}
    {X Y : Matrix (Fin N) α R} :
    X = Y ↔ ∀ j : Fin d, rowBlock hn X j = rowBlock hn Y j :=
  ⟨fun h j ↦ h ▸ rfl, fun h ↦ by
    rw [← fromRowBlocks_rowBlock hn X, ← fromRowBlocks_rowBlock hn Y, funext h]⟩

@[simp, grind =]
theorem rowBlock_zero (hn : N = ∑ j : Fin d, n j) {α R : Type*} [Zero R] (j : Fin d) :
    rowBlock hn (0 : Matrix (Fin N) α R) j = 0 := rfl

@[simp, grind =]
theorem rowBlock_add (hn : N = ∑ j : Fin d, n j) {α R : Type*} [Add R]
    (X Y : Matrix (Fin N) α R) (j : Fin d) :
    rowBlock hn (X + Y) j = rowBlock hn X j + rowBlock hn Y j := rfl

@[simp, grind =]
theorem rowBlock_sub (hn : N = ∑ j : Fin d, n j) {α R : Type*} [Sub R]
    (X Y : Matrix (Fin N) α R) (j : Fin d) :
    rowBlock hn (X - Y) j = rowBlock hn X j - rowBlock hn Y j := rfl

@[simp, grind =]
theorem rowBlock_smul (hn : N = ∑ j : Fin d, n j) {α S R : Type*} [SMul S R]
    (c : S) (X : Matrix (Fin N) α R) (j : Fin d) :
    rowBlock hn (c • X) j = c • rowBlock hn X j := rfl

@[simp, grind =]
theorem rowBlock_mul (hn : N = ∑ j : Fin d, n j) {α β R : Type*} [Fintype α] [Mul R]
    [AddCommMonoid R] (X : Matrix (Fin N) α R) (M : Matrix α β R) (j : Fin d) :
    rowBlock hn (X * M) j = rowBlock hn X j * M := by
  ext a b; simp [Matrix.mul_apply]

@[simp high, grind =]
theorem rowBlock_blockDiagMatrix_mul (hn : N = ∑ j : Fin d, n j) {α R : Type*}
    [NonUnitalNonAssocSemiring R] (D : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) R)
    (X : Matrix (Fin N) α R) (j : Fin d) :
    rowBlock hn (BlockScalar.blockDiagMatrix (partEquiv hn) D * X) j = D j * rowBlock hn X j := by
  ext a l
  simp only [rowBlock_apply, Matrix.mul_apply]
  rw [← (partEquiv hn).sum_comp, Fintype.sum_sigma, Finset.sum_eq_single j]
  · exact Finset.sum_congr rfl fun b _ ↦ by simp
  · intro i _ hij
    exact Finset.sum_eq_zero fun b _ ↦ by
      rw [BlockScalar.blockDiagMatrix_apply_ne (partEquiv hn) D hij.symm, zero_mul]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

@[simp, grind =]
theorem fromRowBlocks_zero (hn : N = ∑ j : Fin d, n j) {α R : Type*} [Zero R] :
    fromRowBlocks hn (0 : ∀ j : Fin d, Matrix (Fin (n j)) α R) = 0 := by
  rw [rowBlock_ext_iff hn]; intro j; simp

@[simp, grind =]
theorem fromRowBlocks_add (hn : N = ∑ j : Fin d, n j) {α R : Type*} [Add R]
    (B₁ B₂ : ∀ j : Fin d, Matrix (Fin (n j)) α R) :
    fromRowBlocks hn (B₁ + B₂) = fromRowBlocks hn B₁ + fromRowBlocks hn B₂ := by
  rw [rowBlock_ext_iff hn]; intro j; simp

@[simp, grind =]
theorem fromRowBlocks_sub (hn : N = ∑ j : Fin d, n j) {α R : Type*} [Sub R]
    (B₁ B₂ : ∀ j : Fin d, Matrix (Fin (n j)) α R) :
    fromRowBlocks hn (B₁ - B₂) = fromRowBlocks hn B₁ - fromRowBlocks hn B₂ := by
  rw [rowBlock_ext_iff hn]; intro j; simp

@[simp, grind =]
theorem fromRowBlocks_smul (hn : N = ∑ j : Fin d, n j) {α S R : Type*} [SMul S R]
    (c : S) (B : ∀ j : Fin d, Matrix (Fin (n j)) α R) :
    fromRowBlocks hn (c • B) = c • fromRowBlocks hn B := by
  rw [rowBlock_ext_iff hn]; intro j; simp

@[simp, grind =]
theorem fromRowBlocks_mul (hn : N = ∑ j : Fin d, n j) {α β R : Type*} [Fintype α] [Mul R]
    [AddCommMonoid R] (B : ∀ j : Fin d, Matrix (Fin (n j)) α R) (M : Matrix α β R) :
    fromRowBlocks hn B * M = fromRowBlocks hn (fun j ↦ B j * M) := by
  rw [rowBlock_ext_iff hn]; intro j; simp

@[simp, grind =]
theorem blockDiagMatrix_mul_fromRowBlocks (hn : N = ∑ j : Fin d, n j) {α R : Type*}
    [NonUnitalNonAssocSemiring R] (D : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) R)
    (B : ∀ j : Fin d, Matrix (Fin (n j)) α R) :
    BlockScalar.blockDiagMatrix (partEquiv hn) D * fromRowBlocks hn B =
      fromRowBlocks hn (fun j ↦ D j * B j) := by
  rw [rowBlock_ext_iff hn]; intro j; simp

@[simp, grind =]
theorem diagBlock_blockDiagMatrix (hn : N = ∑ j : Fin d, n j) {R : Type*} [Zero R]
    (D : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) R) (j : Fin d) :
    diagBlock hn (BlockScalar.blockDiagMatrix (partEquiv hn) D) j = D j := by
  ext a b; simp [diagBlock_apply]

@[simp, grind =]
theorem diagBlock_zero (hn : N = ∑ j : Fin d, n j) {R : Type*} [Zero R] (j : Fin d) :
    diagBlock hn (0 : Matrix (Fin N) (Fin N) R) j = 0 := rfl

@[simp, grind =]
theorem diagBlock_add (hn : N = ∑ j : Fin d, n j) {R : Type*} [Add R]
    (A B : Matrix (Fin N) (Fin N) R) (j : Fin d) :
    diagBlock hn (A + B) j = diagBlock hn A j + diagBlock hn B j := rfl

@[simp, grind =]
theorem diagBlock_sub (hn : N = ∑ j : Fin d, n j) {R : Type*} [Sub R]
    (A B : Matrix (Fin N) (Fin N) R) (j : Fin d) :
    diagBlock hn (A - B) j = diagBlock hn A j - diagBlock hn B j := rfl

@[simp, grind =]
theorem diagBlock_smul (hn : N = ∑ j : Fin d, n j) {S R : Type*} [SMul S R]
    (c : S) (A : Matrix (Fin N) (Fin N) R) (j : Fin d) :
    diagBlock hn (c • A) j = c • diagBlock hn A j := rfl

@[simp, grind =]
theorem diagBlock_conjTranspose (hn : N = ∑ j : Fin d, n j) {R : Type*} [Star R]
    (A : Matrix (Fin N) (Fin N) R) (j : Fin d) :
    diagBlock hn Aᴴ j = (diagBlock hn A j)ᴴ := rfl

/-- Every diagonal block of a Hermitian matrix along an ordered partition is Hermitian. -/
theorem IsHermitian.diagBlock {R : Type*} [Star R] {A : Matrix (Fin N) (Fin N) R}
    (hA : A.IsHermitian) (hn : N = ∑ j : Fin d, n j) (j : Fin d) :
    (diagBlock hn A j).IsHermitian := by
  rw [Matrix.IsHermitian, ← diagBlock_conjTranspose, hA.eq]

@[simp, grind =]
theorem diagBlock_mul_conjTranspose (hn : N = ∑ j : Fin d, n j) {α R : Type*} [Fintype α]
    [Mul R] [AddCommMonoid R] [Star R] (X Y : Matrix (Fin N) α R) (j : Fin d) :
    diagBlock hn (X * Yᴴ) j = rowBlock hn X j * (rowBlock hn Y j)ᴴ := by
  ext a b; simp [Matrix.mul_apply]

@[simp, grind =]
theorem trace_mul_blockDiagMatrix (hn : N = ∑ j : Fin d, n j) {R : Type*}
    [NonUnitalNonAssocSemiring R] (A : Matrix (Fin N) (Fin N) R)
    (D : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) R) :
    (A * BlockScalar.blockDiagMatrix (partEquiv hn) D).trace =
      ∑ j : Fin d, (diagBlock hn A j * D j).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, diagBlock_apply]
  rw [← (partEquiv hn).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← (partEquiv hn).sum_comp, Fintype.sum_sigma, Finset.sum_eq_single j]
  · exact Finset.sum_congr rfl fun b _ ↦ by simp
  · intro i _ hij
    exact Finset.sum_eq_zero fun b _ ↦ by
      rw [BlockScalar.blockDiagMatrix_apply_ne (partEquiv hn) D hij, mul_zero]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

end BlockPartition

/-! ### 2. Real Dimension of `HermFrobenius` and the Subspace $\mathcal{W}_K$ -/

namespace HermFrobenius

open Matrix.HermFrobenius

private noncomputable def realPartHerm {α : Type*} (M : Matrix α α ℂ) : HermFrobenius α :=
  ofIsHermitian ((2⁻¹ : ℂ) • (M + Mᴴ)) <| by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      star_mul', star_add, star_star, star_inv₀, star_ofNat]
    ring

private noncomputable def imagPartHerm {α : Type*} (M : Matrix α α ℂ) : HermFrobenius α :=
  ofIsHermitian ((-(2⁻¹ : ℂ) * Complex.I) • (M - Mᴴ)) <| by
    ext i j
    have hI : star Complex.I = -Complex.I := Complex.conj_I
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      star_mul', star_sub, star_star, star_neg, star_inv₀, star_ofNat, hI]
    ring

private noncomputable def prodLinearEquivMatrix (α : Type*) :
    (HermFrobenius α × HermFrobenius α) ≃ₗ[ℝ] Matrix α α ℂ where
  toFun p := p.1.toMatrix + Complex.I • p.2.toMatrix
  map_add' p q := by
    ext i j; simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add, Matrix.add_apply]; ring
  map_smul' r p := by
    ext i j
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, Matrix.add_apply,
      Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  invFun M := (realPartHerm M, imagPartHerm M)
  left_inv := fun ⟨X, Y⟩ ↦ by
    have hI : star Complex.I = -Complex.I := Complex.conj_I
    have hreal (M : Matrix α α ℂ) : (realPartHerm M).toMatrix = (2⁻¹ : ℂ) • (M + Mᴴ) := rfl
    have himag (M : Matrix α α ℂ) :
        (imagPartHerm M).toMatrix = (-(2⁻¹ : ℂ) * Complex.I) • (M - Mᴴ) := rfl
    apply Prod.ext <;> apply HermFrobenius.ext <;> intro i j
    · have hX : star (X.toMatrix j i) = X.toMatrix i j :=
        congrFun (congrFun X.conjTranspose_toMatrix i) j
      have hY : star (Y.toMatrix j i) = Y.toMatrix i j :=
        congrFun (congrFun Y.conjTranspose_toMatrix i) j
      dsimp only
      rw [hreal]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul,
        star_add, star_mul', hX, hY, hI]
      ring
    · have hX : star (X.toMatrix j i) = X.toMatrix i j :=
        congrFun (congrFun X.conjTranspose_toMatrix i) j
      have hY : star (Y.toMatrix j i) = Y.toMatrix i j :=
        congrFun (congrFun Y.conjTranspose_toMatrix i) j
      dsimp only
      rw [himag]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
        smul_eq_mul, star_add, star_mul', hX, hY, hI]
      linear_combination -(Y.toMatrix i j) * Complex.I_sq
  right_inv M := by
    have hreal : (realPartHerm M).toMatrix = (2⁻¹ : ℂ) • (M + Mᴴ) := rfl
    have himag : (imagPartHerm M).toMatrix = (-(2⁻¹ : ℂ) * Complex.I) • (M - Mᴴ) := rfl
    ext i j
    dsimp only
    rw [hreal, himag]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      smul_eq_mul]
    linear_combination -((2⁻¹ : ℂ) * (M i j - star (M j i))) * Complex.I_sq

/-- The real vector space `Matrix.HermFrobenius (Fin k)` of `k × k` complex Hermitian matrices has
real dimension `k ^ 2`. -/
@[simp, grind =]
theorem finrank_eq_sq (k : ℕ) : Module.finrank ℝ (HermFrobenius (Fin k)) = k ^ 2 := by
  have heq := (prodLinearEquivMatrix (Fin k)).finrank_eq
  rw [Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin, Complex.finrank_real_complex]
    at heq
  have hsq : k * k = k ^ 2 := (sq k).symm
  omega

end HermFrobenius

section SubspaceWK

variable {d N : ℕ} {n : Fin d → ℕ}

/-- Multi-block diagonal embedding preserves matrix addition. -/
@[simp, grind =]
theorem BlockScalar.blockDiagMatrix_add {R : Type*} [AddZeroClass R]
    (e : (Σ j : Fin d, Fin (n j)) ≃ Fin N)
    (M₁ M₂ : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) R) :
    BlockScalar.blockDiagMatrix e (M₁ + M₂) =
      BlockScalar.blockDiagMatrix e M₁ + BlockScalar.blockDiagMatrix e M₂ := by
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective y
  by_cases hij : i = j
  · subst hij; simp
  · simp [BlockScalar.blockDiagMatrix_apply_ne e _ hij]

/-- Multi-block diagonal embedding preserves scalar multiplication. -/
@[simp, grind =]
theorem BlockScalar.blockDiagMatrix_smul {S R : Type*} [Zero R] [SMulZeroClass S R]
    (e : (Σ j : Fin d, Fin (n j)) ≃ Fin N) (c : S)
    (M : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) R) :
    BlockScalar.blockDiagMatrix e (c • M) = c • BlockScalar.blockDiagMatrix e M := by
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective y
  by_cases hij : i = j
  · subst hij; simp
  · simp [BlockScalar.blockDiagMatrix_apply_ne e _ hij]

/-- For any Hermitian matrix `A`, the Stein expression `A - K * A * Kᴴ` is Hermitian. -/
theorem IsHermitian.sub_conjTranspose_stein {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (K : Matrix (Fin N) (Fin N) ℂ) : (A - K * A * Kᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

/-- The `ℝ`-linear block-Stein operator sending a tuple `H : ∀ j : Fin d, HermFrobenius (Fin (n j))`
of Hermitian blocks to $(\bigoplus_{j=1}^d H_j) - K (\bigoplus_{j=1}^d H_j) K^* \in \mathcal{H}_N$.
-/
noncomputable def hermBlockSteinMap (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) :
    (∀ j : Fin d, Matrix.HermFrobenius (Fin (n j))) →ₗ[ℝ] Matrix.HermFrobenius (Fin N) where
  toFun H := HermFrobenius.ofIsHermitian
    (BlockScalar.blockDiagMatrix (partEquiv hn) (fun j ↦ (H j).toMatrix) -
      K * BlockScalar.blockDiagMatrix (partEquiv hn) (fun j ↦ (H j).toMatrix) * Kᴴ)
    (IsHermitian.sub_conjTranspose_stein
      (by
        rw [Matrix.IsHermitian, BlockScalar.blockDiagMatrix_conjTranspose]
        congr 1; funext j; exact (H j).conjTranspose_toMatrix) K)
  map_add' H₁ H₂ := by
    apply HermFrobenius.toMatrix_injective
    rw [map_add]
    change BlockScalar.blockDiagMatrix (partEquiv hn)
        ((fun j ↦ (H₁ j).toMatrix) + (fun j ↦ (H₂ j).toMatrix)) -
      K * BlockScalar.blockDiagMatrix (partEquiv hn)
        ((fun j ↦ (H₁ j).toMatrix) + (fun j ↦ (H₂ j).toMatrix)) * Kᴴ =
      (BlockScalar.blockDiagMatrix (partEquiv hn) (fun j ↦ (H₁ j).toMatrix) -
        K * BlockScalar.blockDiagMatrix (partEquiv hn) (fun j ↦ (H₁ j).toMatrix) * Kᴴ) +
      (BlockScalar.blockDiagMatrix (partEquiv hn) (fun j ↦ (H₂ j).toMatrix) -
        K * BlockScalar.blockDiagMatrix (partEquiv hn) (fun j ↦ (H₂ j).toMatrix) * Kᴴ)
    rw [BlockScalar.blockDiagMatrix_add, Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' r H := by
    apply HermFrobenius.toMatrix_injective
    rw [map_smul]
    change BlockScalar.blockDiagMatrix (partEquiv hn) (r • fun j ↦ (H j).toMatrix) -
        K * BlockScalar.blockDiagMatrix (partEquiv hn) (r • fun j ↦ (H j).toMatrix) * Kᴴ =
      r • (BlockScalar.blockDiagMatrix (partEquiv hn) (fun j ↦ (H j).toMatrix) -
        K * BlockScalar.blockDiagMatrix (partEquiv hn) (fun j ↦ (H j).toMatrix) * Kᴴ)
    rw [BlockScalar.blockDiagMatrix_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

theorem hermBlockSteinMap_def (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ)
    (H : ∀ j : Fin d, Matrix.HermFrobenius (Fin (n j))) :
    (hermBlockSteinMap hn K H).toMatrix =
      BlockScalar.blockDiagMatrix (partEquiv hn) (fun j ↦ (H j).toMatrix) -
        K * BlockScalar.blockDiagMatrix (partEquiv hn) (fun j ↦ (H j).toMatrix) * Kᴴ := rfl

@[simp, grind =]
theorem toMatrix_hermBlockSteinMap (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ)
    (H : ∀ j : Fin d, Matrix.HermFrobenius (Fin (n j))) :
    (hermBlockSteinMap hn K H).toMatrix =
      BlockScalar.blockDiagMatrix (partEquiv hn) (fun j ↦ (H j).toMatrix) -
        K * BlockScalar.blockDiagMatrix (partEquiv hn) (fun j ↦ (H j).toMatrix) * Kᴴ := rfl

/-- The real Hermitian block-Stein subspace
$\mathcal{W}_K = \{(\bigoplus_j H_j) - K (\bigoplus_j H_j) K^* : H_j \in \mathcal{H}_{n_j}\} \le
\mathcal{H}_N$. -/
noncomputable def hermSubspaceWK (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ) :
    Submodule ℝ (Matrix.HermFrobenius (Fin N)) :=
  LinearMap.range (hermBlockSteinMap hn K)

theorem hermSubspaceWK_def (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ) :
    hermSubspaceWK hn K = LinearMap.range (hermBlockSteinMap hn K) := rfl

@[simp, grind =]
theorem mem_hermSubspaceWK_iff (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ)
    {W : Matrix.HermFrobenius (Fin N)} :
    W ∈ hermSubspaceWK hn K ↔
      ∃ H : ∀ j : Fin d, Matrix.HermFrobenius (Fin (n j)), hermBlockSteinMap hn K H = W := .rfl

/-- Matrix-level characterization of membership in `hermSubspaceWK hn K` via Hermitian block
tuples `H : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) ℂ`. -/
theorem mem_hermSubspaceWK_iff_exists_isHermitian (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) {W : Matrix.HermFrobenius (Fin N)} :
    W ∈ hermSubspaceWK hn K ↔
      ∃ H : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) ℂ,
        (∀ j : Fin d, (H j).IsHermitian) ∧
          W.toMatrix = BlockScalar.blockDiagMatrix (partEquiv hn) H -
            K * BlockScalar.blockDiagMatrix (partEquiv hn) H * Kᴴ := by
  rw [mem_hermSubspaceWK_iff]
  refine ⟨fun ⟨H, hH⟩ ↦ ⟨fun j ↦ (H j).toMatrix, fun j ↦ (H j).isHermitian_toMatrix, ?_⟩,
    fun ⟨H, hHerm, hW⟩ ↦ ⟨fun j ↦ HermFrobenius.ofIsHermitian (H j) (hHerm j), ?_⟩⟩
  · rw [← hH, toMatrix_hermBlockSteinMap]
  · apply HermFrobenius.toMatrix_injective
    rw [toMatrix_hermBlockSteinMap, hW]
    rfl

/-- The real dimension of `hermSubspaceWK hn K` is at most $\sum_{j=1}^d n_j^2$. -/
theorem finrank_hermSubspaceWK_le (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ) :
    Module.finrank ℝ (hermSubspaceWK hn K) ≤ ∑ j : Fin d, (n j) ^ 2 := by
  have hrk := (hermBlockSteinMap hn K).finrank_range_add_finrank_ker
  rw [← hermSubspaceWK_def, Module.finrank_pi_fintype] at hrk
  simp only [HermFrobenius.finrank_eq_sq] at hrk
  omega

/-- Orthogonal dimension decomposition $\dim_{\mathbb{R}} \mathcal{W}_K +
\dim_{\mathbb{R}} \mathcal{W}_K^\perp = N^2$ in `Matrix.HermFrobenius (Fin N)`. -/
theorem finrank_hermSubspaceWK_add_finrank_orthogonal (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) :
    Module.finrank ℝ (hermSubspaceWK hn K) + Module.finrank ℝ (hermSubspaceWK hn K)ᗮ = N ^ 2 := by
  have : CompleteSpace (hermSubspaceWK hn K) :=
    FiniteDimensional.completeSpace ℝ (hermSubspaceWK hn K)
  rw [Submodule.finrank_add_finrank_orthogonal, HermFrobenius.finrank_eq_sq]

/-! ### 3. Orthogonal Complement $\mathcal{W}_K^\perp$ and Gram Unitary Factorization -/

/-- Orthogonal complement characterization of $\mathcal{W}_K^\perp$ in $\mathcal{H}_N$: a Hermitian
matrix $L$ is trace-orthogonal to $\mathcal{W}_K$ if and only if every diagonal block of
$L - K^* L K$ along `hn` vanishes. -/
theorem mem_orthogonal_hermSubspaceWK_iff (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) (L : Matrix.HermFrobenius (Fin N)) :
    L ∈ (hermSubspaceWK hn K)ᗮ ↔
      ∀ j : Fin d, diagBlock hn (L.toMatrix - Kᴴ * L.toMatrix * K) j = 0 := by
  have hM : (L.toMatrix - Kᴴ * L.toMatrix * K).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, L.conjTranspose_toMatrix,
      Matrix.mul_assoc]
  let D : ∀ j : Fin d, HermFrobenius (Fin (n j)) := fun j ↦
    HermFrobenius.ofIsHermitian (diagBlock hn (L.toMatrix - Kᴴ * L.toMatrix * K) j)
      (IsHermitian.diagBlock hM hn j)
  have hpair (H : ∀ j : Fin d, HermFrobenius (Fin (n j))) :
      inner ℝ (hermBlockSteinMap hn K H) L = ∑ j : Fin d, inner ℝ (D j) (H j) := by
    let H_blk := BlockScalar.blockDiagMatrix (partEquiv hn) (fun j ↦ (H j).toMatrix)
    have htr : (L.toMatrix * (H_blk - K * H_blk * Kᴴ)).trace =
        ((L.toMatrix - Kᴴ * L.toMatrix * K) * H_blk).trace := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]
      congr 1
      calc (L.toMatrix * (K * H_blk * Kᴴ)).trace
          = ((L.toMatrix * K * H_blk) * Kᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (Kᴴ * (L.toMatrix * K * H_blk)).trace := Matrix.trace_mul_comm _ Kᴴ
        _ = ((Kᴴ * L.toMatrix * K) * H_blk).trace := by simp only [Matrix.mul_assoc]
    rw [real_inner_comm, HermFrobenius.inner_eq_re_trace_mul, toMatrix_hermBlockSteinMap, htr,
      trace_mul_blockDiagMatrix, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (HermFrobenius.inner_eq_re_trace_mul (D j) (H j)).symm
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h j₀ ↦ ?_, fun h W hW ↦ ?_⟩
  · classical
    have hj₀ := h (hermBlockSteinMap hn K (Pi.single j₀ (D j₀))) ⟨Pi.single j₀ (D j₀), rfl⟩
    rw [hpair, Finset.sum_eq_single j₀] at hj₀
    · rw [Pi.single_eq_same, inner_self_eq_zero] at hj₀
      exact HermFrobenius.toMatrix_eq_zero_iff.mpr hj₀
    · intro j _ hne; rw [Pi.single_eq_of_ne hne, inner_zero_right]
    · intro hj; exact False.elim (hj (Finset.mem_univ j₀))
  · obtain ⟨H, rfl⟩ := hW
    rw [hpair]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hDj : D j = 0 := HermFrobenius.toMatrix_eq_zero_iff.mp (h j)
      rw [hDj, inner_zero_left]

/-- Row-block unitary characterization of positive semidefinite Gram factorizations in
$\mathcal{W}_K^\perp$: when $L = X X^*$ with $X \in \mathbb{C}^{N \times m}$, one has
$L \in \mathcal{W}_K^\perp$ if and only if each row block of $K^* X$ equals the corresponding row
block of $X$ right-multiplied by an $m \times m$ unitary matrix $V_j$. -/
theorem mem_orthogonal_hermSubspaceWK_iff_exists_unitary_rowBlock (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) {m : ℕ} (L : Matrix.HermFrobenius (Fin N))
    (X : Matrix (Fin N) (Fin m) ℂ) (hL : L.toMatrix = X * Xᴴ) :
    L ∈ (hermSubspaceWK hn K)ᗮ ↔
      ∃ V : Fin d → Matrix.unitaryGroup (Fin m) ℂ,
        ∀ j : Fin d, rowBlock hn (Kᴴ * X) j =
          rowBlock hn X j * (V j : Matrix (Fin m) (Fin m) ℂ) := by
  have hKLK : Kᴴ * L.toMatrix * K = (Kᴴ * X) * (Kᴴ * X)ᴴ := by
    rw [hL, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [mem_orthogonal_hermSubspaceWK_iff, hKLK, hL]
  have hblk (j : Fin d) :
      diagBlock hn (X * Xᴴ - (Kᴴ * X) * (Kᴴ * X)ᴴ) j = 0 ↔
        ∃ Vj : Matrix.unitaryGroup (Fin m) ℂ,
          rowBlock hn (Kᴴ * X) j = rowBlock hn X j * (Vj : Matrix (Fin m) (Fin m) ℂ) := by
    rw [diagBlock_sub, sub_eq_zero, diagBlock_mul_conjTranspose, diagBlock_mul_conjTranspose]
    let A : Matrix (Fin m) (Fin (n j)) ℂ := (rowBlock hn X j)ᴴ
    let B : Matrix (Fin m) (Fin (n j)) ℂ := (rowBlock hn (Kᴴ * X) j)ᴴ
    have hAA : rowBlock hn X j * (rowBlock hn X j)ᴴ = Aᴴ * A := by simp [A]
    have hBB : rowBlock hn (Kᴴ * X) j * (rowBlock hn (Kᴴ * X) j)ᴴ = Bᴴ * B := by simp [B]
    rw [hAA, hBB, TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul]
    refine ⟨fun ⟨U, hU⟩ ↦ ⟨star U, ?_⟩, fun ⟨Vj, hVj⟩ ↦ ⟨star Vj, ?_⟩⟩
    · have hUc := congrArg Matrix.conjTranspose hU
      dsimp only [A, B] at hUc
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_conjTranspose] at hUc
      exact hUc
    · dsimp only [A, B]
      rw [hVj, Matrix.conjTranspose_mul]
      rfl
  simp_rw [hblk]
  exact Classical.skolem

/-- Stacked-block unitary characterization of positive semidefinite Gram factorizations in
$\mathcal{W}_K^\perp$: when $L = X X^*$ with $X \in \mathbb{C}^{N \times m}$, one has
$L \in \mathcal{W}_K^\perp$ if and only if there exist unitary matrices
$V_1, \dots, V_d \in \mathrm{U}_m(\mathbb{C})$ such that
$K^* X = \mathrm{fromRowBlocks}\,(j \mapsto X_j V_j)$. -/
theorem mem_orthogonal_hermSubspaceWK_iff_exists_unitary (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) {m : ℕ} (L : Matrix.HermFrobenius (Fin N))
    (X : Matrix (Fin N) (Fin m) ℂ) (hL : L.toMatrix = X * Xᴴ) :
    L ∈ (hermSubspaceWK hn K)ᗮ ↔
      ∃ V : Fin d → Matrix.unitaryGroup (Fin m) ℂ,
        Kᴴ * X = fromRowBlocks hn (fun j ↦ rowBlock hn X j * (V j : Matrix (Fin m) (Fin m) ℂ)) := by
  rw [mem_orthogonal_hermSubspaceWK_iff_exists_unitary_rowBlock hn K L X hL]
  refine exists_congr fun V ↦ ?_
  rw [rowBlock_ext_iff hn]
  exact forall_congr' fun j ↦ by rw [rowBlock_fromRowBlocks hn _ j]

/-! ### 4. Conic Hahn–Banach / Stiemke Strict Feasibility Equivalence -/

/-- Conic Hahn–Banach / Stiemke strict feasibility equivalence for the block-Stein Hermitian
subspace: $\mathcal{W}_K$ contains a positive definite matrix if and only if
$\mathcal{W}_K^\perp \cap \mathrm{PSD} = \{0\}$. -/
theorem exists_mem_hermSubspaceWK_posDef_iff (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) :
    (∃ W ∈ hermSubspaceWK hn K, W.toMatrix.PosDef) ↔
      ∀ L ∈ (hermSubspaceWK hn K)ᗮ, L.toMatrix.PosSemidef → L = 0 := by
  let U : Submodule ℝ (HermFrobenius (Fin N)) := hermSubspaceWK hn K
  have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  let P : HermFrobenius (Fin N) →L[ℝ] HermFrobenius (Fin N) := Uᗮ.starProjection
  have hPadj : P.adjoint = P := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (isSelfAdjoint_starProjection Uᗮ).star_eq
  have hstiemke :=
    ProperCone.IsSolid.exists_mem_interior_apply_eq_zero_iff
      (ProperCone.isSolid_hermPsdCone (Fin N)) P
  simp only [ProperCone.mem_interior_hermPsdCone_iff, ProperCone.innerDual_hermPsdCone,
    ProperCone.mem_hermPsdCone_iff, hPadj] at hstiemke
  have hlhs : (∃ W : HermFrobenius (Fin N), W.toMatrix.PosDef ∧ P W = 0) ↔
      ∃ W ∈ U, W.toMatrix.PosDef := by
    refine exists_congr fun W ↦ ?_
    rw [and_comm, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  rw [hlhs] at hstiemke
  rw [hstiemke]
  refine ⟨fun hno L hLU hLpsd ↦ ?_, fun hall ⟨y, hypsd, hyne⟩ ↦ ?_⟩
  · by_contra hLne
    have hPL : P L = L := Submodule.starProjection_eq_self_iff.mpr hLU
    exact hno ⟨L, by rwa [hPL], by rwa [hPL]⟩
  · exact hyne (hall (P y) (Submodule.starProjection_apply_mem Uᗮ y) hypsd)

end SubspaceWK

end Papers.arxiv_2411_05385
