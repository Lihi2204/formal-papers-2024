module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Broms, Alex H. Barnett, Anna-Karin
   Tornberg, "A Method of Fundamental Solutions for Large-Scale 3D Elastance and Mobility
   Problems", arXiv:2409.04215, https://arxiv.org/abs/2409.04215. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Multi-Body Block Algebra, Scalar Elastance Projectors, and 3D Rigid-Body Kinematics

This module formalizes, under standard Lean axioms, the multi-body block matrix and block vector
algebra, six-component rigid-body twist/wrench vectors, scalar Laplace elastance averaging
projectors and minimum-norm charge completions, three-dimensional skew-symmetric cross-product
matrices, single- and multi-particle rigid-body kinematics matrices, and the exact geometric
characterization of full column rank and Gram-matrix positive definiteness for the Method of
Fundamental Solutions (MFS) formulations of Broms, Barnett, and Tornberg (`arXiv:2409.04215`).

For systems of $P$ bodies with per-body index sets $I$ and $J$, stacked vectors live on
`Fin P × I` with canonical block slices `blockSlice` and assembly `ofBlockSlices`, while
block-diagonal operators and dense block-coupled interaction matrices are constructed via
`blockDiagMatrix` and `fromBlockMatrix`.

For the scalar Laplace elastance problem on $N$ proxy source nodes and $M$ surface collocation
nodes, `elastanceProj N` represents the rank-one orthogonal averaging projector
$L = \frac{1}{N}\mathbf{1}_N\mathbf{1}_N^T$, `1 - elastanceProj N` projects onto zero-sum charge
distributions, `elastanceRect M N` represents the rectangular ones-coupling matrix $L_r$, and
`elastanceCompletion0 N q` is proved to be the unique minimum-Euclidean-norm source vector whose
entries sum to the prescribed net charge $q$.

For three-dimensional Stokes resistance and mobility problems, rigid-body translational/rotational
velocities and net force/torque pairs live on `Fin 3 ⊕ Fin 3`, `rightCrossMatrix d` represents the
skew-symmetric right cross-product operator $(d)_\times : \omega \mapsto \omega \times d$, and
`rigidBodyMatrix pts c` (together with its multi-body block-diagonal counterpart
`multiRigidBodyMatrix`) maps rigid-body velocities to node velocities while its transpose extracts
total force and torque about the reference center $c$. Full column rank of `rigidBodyMatrix pts c`,
surjectivity of its transposed force-torque map, and positive definiteness and invertibility of the
$6 \times 6$ Gram matrix `rigidGram pts c` are all proved equivalent to geometric non-collinearity
(`AreNonCollinear pts`), which forces at least three distinct nodes and holds on explicit
three-dimensional spherical configurations.

## Main declarations

* `Papers.arxiv_2409_04215.blockSlice`, `Papers.arxiv_2409_04215.ofBlockSlices`,
  `Papers.arxiv_2409_04215.blockDiagMatrix`, `Papers.arxiv_2409_04215.fromBlockMatrix`:
  multi-body stacked vector slicing/assembly and block-diagonal/dense block matrix operations.
* `Papers.arxiv_2409_04215.rigidPair`, `Papers.arxiv_2409_04215.rigidTrans`,
  `Papers.arxiv_2409_04215.rigidRot`: canonical packing and projections on `Fin 3 ⊕ Fin 3`.
* `Papers.arxiv_2409_04215.onesVec`, `Papers.arxiv_2409_04215.elastanceProj`,
  `Papers.arxiv_2409_04215.elastanceRect`, `Papers.arxiv_2409_04215.elastanceCompletion0`,
  `Papers.arxiv_2409_04215.norm_sq_eq_elastanceCompletion0_add_sub`:
  scalar elastance projector $L$, rectangular coupling $L_r$, charge completion $\alpha_0$, and
  orthogonal Euclidean norm decomposition.
* `Papers.arxiv_2409_04215.rightCrossMatrix`, `Papers.arxiv_2409_04215.rigidBodyMatrix`,
  `Papers.arxiv_2409_04215.multiRigidBodyMatrix`:
  skew-symmetric right cross-product matrix $(d)_\times$ (with $\mathrm{SO}(3)$ conjugation law)
  and single- and multi-body rigid-body kinematics matrices $K_M, K_N$.
* `Papers.arxiv_2409_04215.AreNonCollinear`, `Papers.arxiv_2409_04215.rigidGram`,
  `Papers.arxiv_2409_04215.mulVec_rigidBodyMatrix_injective_iff`,
  `Papers.arxiv_2409_04215.posDef_rigidGram_iff`,
  `Papers.arxiv_2409_04215.isUnit_rigidGram_iff`,
  `Papers.arxiv_2409_04215.surjective_transpose_rigidBodyMatrix_mulVec_iff`:
  equivalence of non-collinearity with full column rank of $K$, positive definiteness and
  invertibility of $K^T K$, and surjectivity of the force-torque operator $K^T$.

## Source correspondence

* Section 2.1, eqs. (12)–(16) (`mfs_mobility.tex`, lines 468–513): `blockSlice`, `ofBlockSlices`,
  `blockDiagMatrix`, `fromBlockMatrix`, `blockSlice_fromBlockMatrix_mulVec`.
* Section 2.2, eqs. (22)–(27) (`mfs_mobility.tex`, lines 562–616): `rigidPair`, `rigidTrans`,
  `rigidRot`, `rightCrossMatrix`, `rigidBodyMatrix`, `rigidBodyMatrix_mulVec_rigidPair`,
  `transpose_rigidBodyMatrix_mulVec_inl`, `transpose_rigidBodyMatrix_mulVec_inr`,
  `multiRigidBodyMatrix`, `blockSlice_multiRigidBodyMatrix_mulVec`,
  `blockSlice_transpose_multiRigidBodyMatrix_mulVec`.
* Section 3.1, eqs. (34)–(38) (`mfs_mobility.tex`, lines 825–896): `onesVec`, `elastanceProj`,
  `elastanceRect`, `elastanceCompletion0`, `sum_one_sub_elastanceProj_mulVec`,
  `elastanceRect_mul_one_sub_elastanceProj`, `sum_one_sub_elastanceProj_add_completion0`,
  `norm_sq_eq_elastanceCompletion0_add_sub`.
* Section 3.2, eqs. (42)–(45) (`mfs_mobility.tex`, lines 989–1028): `AreNonCollinear`,
  `rigidGram`, `mulVec_rigidBodyMatrix_injective_iff`, `posDef_rigidGram_iff`,
  `isUnit_rigidGram_iff`, `surjective_transpose_rigidBodyMatrix_mulVec_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2409_04215

/-! ### Multi-body block vectors and block matrices -/

/-- Extracts the `k`-th body slice `I → ℝ` from a stacked multi-body vector `v : Fin P × I → ℝ`. -/
def blockSlice {P : ℕ} {I : Type*} (v : Fin P × I → ℝ) (k : Fin P) : I → ℝ := fun i ↦ v (k, i)

/-- Unfolding equation for `blockSlice`. -/
theorem blockSlice_def {P : ℕ} {I : Type*} (v : Fin P × I → ℝ) (k : Fin P) :
    blockSlice v k = fun i ↦ v (k, i) := rfl

/-- Evaluates `blockSlice v k` at per-body index `i`. -/
@[simp, grind =]
theorem blockSlice_apply {P : ℕ} {I : Type*} (v : Fin P × I → ℝ) (k : Fin P) (i : I) :
    blockSlice v k i = v (k, i) := rfl

/-- Assembles a family of per-body vectors `f : Fin P → I → ℝ` into a stacked multi-body vector
indexed by `Fin P × I`. -/
def ofBlockSlices {P : ℕ} {I : Type*} (f : Fin P → I → ℝ) : Fin P × I → ℝ := fun (k, i) ↦ f k i

/-- Unfolding equation for `ofBlockSlices`. -/
theorem ofBlockSlices_def {P : ℕ} {I : Type*} (f : Fin P → I → ℝ) :
    ofBlockSlices f = fun (k, i) ↦ f k i := rfl

/-- Evaluates `ofBlockSlices f` at block-index pair `(k, i)`. -/
@[simp, grind =]
theorem ofBlockSlices_apply {P : ℕ} {I : Type*} (f : Fin P → I → ℝ) (k : Fin P) (i : I) :
    ofBlockSlices f (k, i) = f k i := rfl

/-- Taking the `k`-th slice of `ofBlockSlices f` recovers `f k`. -/
@[simp]
theorem blockSlice_ofBlockSlices {P : ℕ} {I : Type*} (f : Fin P → I → ℝ) (k : Fin P) :
    blockSlice (ofBlockSlices f) k = f k := rfl

/-- Reassembling all block slices of `v` recovers `v`. -/
@[simp]
theorem ofBlockSlices_blockSlice {P : ℕ} {I : Type*} (v : Fin P × I → ℝ) :
    ofBlockSlices (blockSlice v) = v := by
  ext ⟨k, i⟩; rfl

/-- Two stacked multi-body vectors are equal when all of their per-body slices agree. -/
theorem blockVec_ext {P : ℕ} {I : Type*} {u v : Fin P × I → ℝ}
    (h : ∀ k : Fin P, blockSlice u k = blockSlice v k) : u = v := by
  ext ⟨k, i⟩; exact congr_fun (h k) i

/-- Assembling zero slices gives the zero stacked vector. -/
@[simp]
theorem ofBlockSlices_zero {P : ℕ} {I : Type*} : ofBlockSlices (0 : Fin P → I → ℝ) = 0 := rfl

/-- `ofBlockSlices` commutes with vector addition. -/
theorem ofBlockSlices_add {P : ℕ} {I : Type*} (f g : Fin P → I → ℝ) :
    ofBlockSlices (f + g) = ofBlockSlices f + ofBlockSlices g := rfl

/-- `ofBlockSlices` commutes with vector subtraction. -/
theorem ofBlockSlices_sub {P : ℕ} {I : Type*} (f g : Fin P → I → ℝ) :
    ofBlockSlices (f - g) = ofBlockSlices f - ofBlockSlices g := rfl

/-- `ofBlockSlices` commutes with negation. -/
theorem ofBlockSlices_neg {P : ℕ} {I : Type*} (f : Fin P → I → ℝ) :
    ofBlockSlices (-f) = -ofBlockSlices f := rfl

/-- `ofBlockSlices` commutes with real scalar multiplication. -/
theorem ofBlockSlices_smul {P : ℕ} {I : Type*} (c : ℝ) (f : Fin P → I → ℝ) :
    ofBlockSlices (c • f) = c • ofBlockSlices f := rfl

/-- Every slice of the zero stacked vector is zero. -/
@[simp]
theorem blockSlice_zero {P : ℕ} {I : Type*} (k : Fin P) :
    blockSlice (0 : Fin P × I → ℝ) k = 0 := rfl

/-- `blockSlice` commutes with vector addition. -/
theorem blockSlice_add {P : ℕ} {I : Type*} (u v : Fin P × I → ℝ) (k : Fin P) :
    blockSlice (u + v) k = blockSlice u k + blockSlice v k := rfl

/-- `blockSlice` commutes with vector subtraction. -/
theorem blockSlice_sub {P : ℕ} {I : Type*} (u v : Fin P × I → ℝ) (k : Fin P) :
    blockSlice (u - v) k = blockSlice u k - blockSlice v k := rfl

/-- `blockSlice` commutes with negation. -/
theorem blockSlice_neg {P : ℕ} {I : Type*} (v : Fin P × I → ℝ) (k : Fin P) :
    blockSlice (-v) k = -blockSlice v k := rfl

/-- `blockSlice` commutes with real scalar multiplication. -/
theorem blockSlice_smul {P : ℕ} {I : Type*} (c : ℝ) (v : Fin P × I → ℝ) (k : Fin P) :
    blockSlice (c • v) k = c • blockSlice v k := rfl

/-- `ofBlockSlices f` vanishes if and only if every slice `f k` vanishes. -/
@[simp]
theorem ofBlockSlices_eq_zero_iff {P : ℕ} {I : Type*} (f : Fin P → I → ℝ) :
    ofBlockSlices f = 0 ↔ ∀ k : Fin P, f k = 0 := by
  refine ⟨fun h k ↦ by rw [← blockSlice_ofBlockSlices f k, h, blockSlice_zero], fun h ↦ ?_⟩
  refine blockVec_ext fun k ↦ ?_
  rw [blockSlice_ofBlockSlices, h k, blockSlice_zero]

/-- Constructs a `P`-body block-diagonal matrix with diagonal blocks `B k : Matrix I J ℝ` and zero
off-diagonal blocks. -/
def blockDiagMatrix {P : ℕ} {I J : Type*} (B : Fin P → Matrix I J ℝ) :
    Matrix (Fin P × I) (Fin P × J) ℝ :=
  Matrix.of fun (k, i) (k', j) ↦ if k = k' then B k i j else 0

/-- Unfolding equation for `blockDiagMatrix`. -/
theorem blockDiagMatrix_def {P : ℕ} {I J : Type*} (B : Fin P → Matrix I J ℝ) :
    blockDiagMatrix B = Matrix.of fun (k, i) (k', j) ↦ if k = k' then B k i j else 0 := rfl

/-- Entry of `blockDiagMatrix B` at row `(k, i)` and column `(k', j)`. -/
@[simp, grind =]
theorem blockDiagMatrix_apply {P : ℕ} {I J : Type*} (B : Fin P → Matrix I J ℝ)
    (k k' : Fin P) (i : I) (j : J) :
    blockDiagMatrix B (k, i) (k', j) = if k = k' then B k i j else 0 := rfl

/-- Diagonal block entry of `blockDiagMatrix B` when both indices belong to body `k`. -/
theorem blockDiagMatrix_apply_same {P : ℕ} {I J : Type*} (B : Fin P → Matrix I J ℝ)
    (k : Fin P) (i : I) (j : J) : blockDiagMatrix B (k, i) (k, j) = B k i j := by simp

/-- Off-diagonal block entry of `blockDiagMatrix B` vanishes when `k ≠ k'`. -/
theorem blockDiagMatrix_apply_of_ne {P : ℕ} {I J : Type*} (B : Fin P → Matrix I J ℝ)
    {k k' : Fin P} (h : k ≠ k') (i : I) (j : J) : blockDiagMatrix B (k, i) (k', j) = 0 := by
  simp [h]

/-- Constructs a dense `P × P` block matrix on `(Fin P × I) × (Fin P × J)` from block family
`A : Fin P → Fin P → Matrix I J ℝ`. -/
def fromBlockMatrix {P : ℕ} {I J : Type*} (A : Fin P → Fin P → Matrix I J ℝ) :
    Matrix (Fin P × I) (Fin P × J) ℝ :=
  Matrix.of fun (k, i) (k', j) ↦ A k k' i j

/-- Unfolding equation for `fromBlockMatrix`. -/
theorem fromBlockMatrix_def {P : ℕ} {I J : Type*} (A : Fin P → Fin P → Matrix I J ℝ) :
    fromBlockMatrix A = Matrix.of fun (k, i) (k', j) ↦ A k k' i j := rfl

/-- Entry of `fromBlockMatrix A` at row `(k, i)` and column `(k', j)`. -/
@[simp, grind =]
theorem fromBlockMatrix_apply {P : ℕ} {I J : Type*} (A : Fin P → Fin P → Matrix I J ℝ)
    (k k' : Fin P) (i : I) (j : J) : fromBlockMatrix A (k, i) (k', j) = A k k' i j := rfl

/-- Expresses `blockDiagMatrix B` as a special case of `fromBlockMatrix`. -/
theorem blockDiagMatrix_eq_fromBlockMatrix {P : ℕ} {I J : Type*} (B : Fin P → Matrix I J ℝ) :
    blockDiagMatrix B = fromBlockMatrix fun k k' ↦ if k = k' then B k else 0 := by
  ext ⟨k, i⟩ ⟨k', j⟩
  by_cases hk : k = k' <;> simp [hk]

/-- `blockDiagMatrix` of zero blocks is the zero matrix. -/
@[simp]
theorem blockDiagMatrix_zero {P : ℕ} {I J : Type*} :
    blockDiagMatrix (fun _ : Fin P ↦ (0 : Matrix I J ℝ)) = 0 := by
  ext ⟨k, i⟩ ⟨k', j⟩; simp

/-- `blockDiagMatrix` commutes with blockwise addition. -/
theorem blockDiagMatrix_add {P : ℕ} {I J : Type*} (B₁ B₂ : Fin P → Matrix I J ℝ) :
    blockDiagMatrix (fun k ↦ B₁ k + B₂ k) = blockDiagMatrix B₁ + blockDiagMatrix B₂ := by
  ext ⟨k, i⟩ ⟨k', j⟩; by_cases hk : k = k' <;> simp [hk]

/-- `blockDiagMatrix` commutes with blockwise subtraction. -/
theorem blockDiagMatrix_sub {P : ℕ} {I J : Type*} (B₁ B₂ : Fin P → Matrix I J ℝ) :
    blockDiagMatrix (fun k ↦ B₁ k - B₂ k) = blockDiagMatrix B₁ - blockDiagMatrix B₂ := by
  ext ⟨k, i⟩ ⟨k', j⟩; by_cases hk : k = k' <;> simp [hk]

/-- `blockDiagMatrix` commutes with real scalar multiplication. -/
theorem blockDiagMatrix_smul {P : ℕ} {I J : Type*} (c : ℝ) (B : Fin P → Matrix I J ℝ) :
    blockDiagMatrix (fun k ↦ c • B k) = c • blockDiagMatrix B := by
  ext ⟨k, i⟩ ⟨k', j⟩; by_cases hk : k = k' <;> simp [hk]

/-- `blockDiagMatrix` of identity blocks is the global identity matrix. -/
@[simp]
theorem blockDiagMatrix_one {P : ℕ} {I : Type*} [DecidableEq I] :
    blockDiagMatrix (fun _ : Fin P ↦ (1 : Matrix I I ℝ)) = 1 := by
  ext ⟨k, i⟩ ⟨k', j⟩; by_cases hk : k = k' <;> simp [Matrix.one_apply, hk]

/-- Transposing `blockDiagMatrix B` transposes each diagonal block. -/
@[simp]
theorem transpose_blockDiagMatrix {P : ℕ} {I J : Type*} (B : Fin P → Matrix I J ℝ) :
    (blockDiagMatrix B)ᵀ = blockDiagMatrix fun k ↦ (B k)ᵀ := by
  ext ⟨k, j⟩ ⟨k', i⟩
  by_cases hk : k = k'
  · subst hk; simp
  · simp [hk, Ne.symm hk]

/-- Transposing `fromBlockMatrix A` swaps block indices and transposes each individual block. -/
@[simp]
theorem transpose_fromBlockMatrix {P : ℕ} {I J : Type*} (A : Fin P → Fin P → Matrix I J ℝ) :
    (fromBlockMatrix A)ᵀ = fromBlockMatrix fun k k' ↦ (A k' k)ᵀ := rfl

/-- Multiplying two block-diagonal matrices multiplies corresponding diagonal blocks. -/
@[simp]
theorem blockDiagMatrix_mul {P : ℕ} {I J K : Type*} [Fintype J]
    (B₁ : Fin P → Matrix I J ℝ) (B₂ : Fin P → Matrix J K ℝ) :
    blockDiagMatrix B₁ * blockDiagMatrix B₂ = blockDiagMatrix fun k ↦ B₁ k * B₂ k := by
  ext ⟨k, i⟩ ⟨k', l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hk : k = k'
  · subst hk
    rw [Finset.sum_eq_single k]
    · simp [Matrix.mul_apply]
    · intro m _ hmk; simp [Ne.symm hmk]
    · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
  · simp only [blockDiagMatrix_apply, hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hkm : k = m
    · subst hkm; simp [hk]
    · simp [hkm]

/-- Right-multiplying `fromBlockMatrix A` by `blockDiagMatrix B` scales each block column `k'` by
`B k'`. -/
@[simp]
theorem fromBlockMatrix_mul_blockDiagMatrix {P : ℕ} {I J K : Type*} [Fintype J]
    (A : Fin P → Fin P → Matrix I J ℝ) (B : Fin P → Matrix J K ℝ) :
    fromBlockMatrix A * blockDiagMatrix B = fromBlockMatrix fun k k' ↦ A k k' * B k' := by
  ext ⟨k, i⟩ ⟨k', l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k']
  · simp [Matrix.mul_apply]
  · intro m _ hmk'; simp [hmk']
  · intro hk'_mem; exact absurd (Finset.mem_univ k') hk'_mem

/-- Left-multiplying `fromBlockMatrix A` by `blockDiagMatrix B` scales each block row `k` by
`B k`. -/
@[simp]
theorem blockDiagMatrix_mul_fromBlockMatrix {P : ℕ} {I J K : Type*} [Fintype J]
    (B : Fin P → Matrix I J ℝ) (A : Fin P → Fin P → Matrix J K ℝ) :
    blockDiagMatrix B * fromBlockMatrix A = fromBlockMatrix fun k k' ↦ B k * A k k' := by
  ext ⟨k, i⟩ ⟨k', l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp [Matrix.mul_apply]
  · intro m _ hmk; simp [Ne.symm hmk]
  · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem

/-- Blockwise formula for the product of two `fromBlockMatrix` matrices. -/
theorem fromBlockMatrix_mul {P : ℕ} {I J K : Type*} [Fintype J]
    (A : Fin P → Fin P → Matrix I J ℝ) (B : Fin P → Fin P → Matrix J K ℝ) :
    fromBlockMatrix A * fromBlockMatrix B =
      fromBlockMatrix fun k k'' ↦ ∑ k' : Fin P, A k k' * B k' k'' := by
  ext ⟨k, i⟩ ⟨k'', l⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- The `k`-th block slice of `blockDiagMatrix B *ᵥ v` equals `B k *ᵥ blockSlice v k`. -/
@[simp]
theorem blockSlice_blockDiagMatrix_mulVec {P : ℕ} {I J : Type*} [Fintype J]
    (B : Fin P → Matrix I J ℝ) (v : Fin P × J → ℝ) (k : Fin P) :
    blockSlice (blockDiagMatrix B *ᵥ v) k = B k *ᵥ blockSlice v k := by
  ext i
  rw [blockSlice_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.sum_eq_single k]
  · simp [Matrix.mulVec, dotProduct]
  · intro m _ hmk; simp [Ne.symm hmk]
  · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem

/-- Applying `blockDiagMatrix B` to `ofBlockSlices f` applies `B k` independently to each slice
`f k`. -/
@[simp]
theorem blockDiagMatrix_mulVec_ofBlockSlices {P : ℕ} {I J : Type*} [Fintype J]
    (B : Fin P → Matrix I J ℝ) (f : Fin P → J → ℝ) :
    blockDiagMatrix B *ᵥ ofBlockSlices f = ofBlockSlices fun k ↦ B k *ᵥ f k := by
  refine blockVec_ext fun k ↦ by simp

/-- The `k`-th block slice of `fromBlockMatrix A *ᵥ v` sums the block interactions
`A k k' *ᵥ blockSlice v k'` over all bodies `k'`. -/
@[simp]
theorem blockSlice_fromBlockMatrix_mulVec {P : ℕ} {I J : Type*} [Fintype J]
    (A : Fin P → Fin P → Matrix I J ℝ) (v : Fin P × J → ℝ) (k : Fin P) :
    blockSlice (fromBlockMatrix A *ᵥ v) k =
      ∑ k' : Fin P, A k k' *ᵥ blockSlice v k' := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Matrix-vector multiplication by `blockDiagMatrix B` is injective if and only if matrix-vector
multiplication by every diagonal block `B k` is injective. -/
theorem injective_blockDiagMatrix_mulVec_iff {P : ℕ} {I J : Type*} [Fintype J]
    (B : Fin P → Matrix I J ℝ) :
    Function.Injective (blockDiagMatrix B).mulVec ↔
      ∀ k : Fin P, Function.Injective (B k).mulVec := by
  constructor
  · intro hinj k x y hxy
    let u : Fin P × J → ℝ := ofBlockSlices fun k' ↦ if k' = k then x else 0
    let w : Fin P × J → ℝ := ofBlockSlices fun k' ↦ if k' = k then y else 0
    have huw : blockDiagMatrix B *ᵥ u = blockDiagMatrix B *ᵥ w := by
      refine blockVec_ext fun k' ↦ ?_
      by_cases hk' : k' = k
      · subst hk'; simpa [u, w] using hxy
      · simp [u, w, hk']
    simpa [u, w] using congr_arg (fun z ↦ blockSlice z k) (hinj huw)
  · intro hinj u w huw
    refine blockVec_ext fun k ↦ hinj k ?_
    simpa using congr_arg (fun z ↦ blockSlice z k) huw

/-- Matrix-vector multiplication by `blockDiagMatrix B` is surjective if and only if matrix-vector
multiplication by every diagonal block `B k` is surjective. -/
theorem surjective_blockDiagMatrix_mulVec_iff {P : ℕ} {I J : Type*} [Fintype J]
    (B : Fin P → Matrix I J ℝ) :
    Function.Surjective (blockDiagMatrix B).mulVec ↔
      ∀ k : Fin P, Function.Surjective (B k).mulVec := by
  constructor
  · intro hsurj k y
    obtain ⟨u, hu⟩ := hsurj (ofBlockSlices fun k' ↦ if k' = k then y else 0)
    exact ⟨blockSlice u k, by simpa using congr_arg (fun z ↦ blockSlice z k) hu⟩
  · intro hsurj w
    refine ⟨ofBlockSlices fun k ↦ (hsurj k (blockSlice w k)).choose, blockVec_ext fun k ↦ ?_⟩
    simpa using (hsurj k (blockSlice w k)).choose_spec

/-! ### Six-component rigid-body vector helpers -/

/-- Packs a translational 3-vector `v` (or net force `f`) and a rotational 3-vector `ω` (or net
torque `t`) into a 6-component vector indexed by `Fin 3 ⊕ Fin 3`. -/
def rigidPair (v ω : Fin 3 → ℝ) : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim v ω

/-- Unfolding equation for `rigidPair`. -/
theorem rigidPair_def (v ω : Fin 3 → ℝ) : rigidPair v ω = Sum.elim v ω := rfl

/-- Evaluates `rigidPair v ω` on a translational component `Sum.inl α`. -/
@[simp, grind =]
theorem rigidPair_inl (v ω : Fin 3 → ℝ) (α : Fin 3) : rigidPair v ω (Sum.inl α) = v α := rfl

/-- Evaluates `rigidPair v ω` on a rotational component `Sum.inr α`. -/
@[simp, grind =]
theorem rigidPair_inr (v ω : Fin 3 → ℝ) (α : Fin 3) : rigidPair v ω (Sum.inr α) = ω α := rfl

/-- Extracts the translational (or net force) 3-vector from `U : Fin 3 ⊕ Fin 3 → ℝ`. -/
def rigidTrans (U : Fin 3 ⊕ Fin 3 → ℝ) : Fin 3 → ℝ := U ∘ Sum.inl

/-- Unfolding equation for `rigidTrans`. -/
theorem rigidTrans_def (U : Fin 3 ⊕ Fin 3 → ℝ) : rigidTrans U = U ∘ Sum.inl := rfl

/-- Evaluates `rigidTrans U` at coordinate `α`. -/
@[simp, grind =]
theorem rigidTrans_apply (U : Fin 3 ⊕ Fin 3 → ℝ) (α : Fin 3) :
    rigidTrans U α = U (Sum.inl α) := rfl

/-- Extracting the translational part of `rigidPair v ω` recovers `v`. -/
@[simp, grind =]
theorem rigidTrans_rigidPair (v ω : Fin 3 → ℝ) : rigidTrans (rigidPair v ω) = v := rfl

/-- Extracts the rotational (or net torque) 3-vector from `U : Fin 3 ⊕ Fin 3 → ℝ`. -/
def rigidRot (U : Fin 3 ⊕ Fin 3 → ℝ) : Fin 3 → ℝ := U ∘ Sum.inr

/-- Unfolding equation for `rigidRot`. -/
theorem rigidRot_def (U : Fin 3 ⊕ Fin 3 → ℝ) : rigidRot U = U ∘ Sum.inr := rfl

/-- Evaluates `rigidRot U` at coordinate `α`. -/
@[simp, grind =]
theorem rigidRot_apply (U : Fin 3 ⊕ Fin 3 → ℝ) (α : Fin 3) :
    rigidRot U α = U (Sum.inr α) := rfl

/-- Extracting the rotational part of `rigidPair v ω` recovers `ω`. -/
@[simp, grind =]
theorem rigidRot_rigidPair (v ω : Fin 3 → ℝ) : rigidRot (rigidPair v ω) = ω := rfl

/-- Reassembling the translational and rotational components of `U` recovers `U`. -/
@[simp]
theorem rigidPair_rigidTrans_rigidRot (U : Fin 3 ⊕ Fin 3 → ℝ) :
    rigidPair (rigidTrans U) (rigidRot U) = U := by
  ext x; cases x <;> rfl

/-- Two 6-component rigid-body vectors are equal when their translational and rotational parts
agree. -/
theorem rigidVec_ext {U V : Fin 3 ⊕ Fin 3 → ℝ}
    (ht : rigidTrans U = rigidTrans V) (hr : rigidRot U = rigidRot V) : U = V := by
  rw [← rigidPair_rigidTrans_rigidRot U, ← rigidPair_rigidTrans_rigidRot V, ht, hr]

/-- Packing two zero 3-vectors gives the zero 6-vector. -/
@[simp]
theorem rigidPair_zero_zero : rigidPair 0 0 = 0 := by
  ext x; cases x <;> rfl

/-- `rigidPair` is additive in both 3-vector arguments. -/
theorem rigidPair_add (v₁ ω₁ v₂ ω₂ : Fin 3 → ℝ) :
    rigidPair (v₁ + v₂) (ω₁ + ω₂) = rigidPair v₁ ω₁ + rigidPair v₂ ω₂ := by
  ext x; cases x <;> rfl

/-- `rigidPair` commutes with subtraction in both 3-vector arguments. -/
theorem rigidPair_sub (v₁ ω₁ v₂ ω₂ : Fin 3 → ℝ) :
    rigidPair (v₁ - v₂) (ω₁ - ω₂) = rigidPair v₁ ω₁ - rigidPair v₂ ω₂ := by
  ext x; cases x <;> rfl

/-- `rigidPair` commutes with negation in both 3-vector arguments. -/
theorem rigidPair_neg (v ω : Fin 3 → ℝ) : rigidPair (-v) (-ω) = -rigidPair v ω := by
  ext x; cases x <;> rfl

/-- `rigidPair` commutes with scalar multiplication. -/
theorem rigidPair_smul (c : ℝ) (v ω : Fin 3 → ℝ) :
    rigidPair (c • v) (c • ω) = c • rigidPair v ω := by
  ext x; cases x <;> rfl

/-- `rigidPair v ω` vanishes if and only if both `v` and `ω` vanish. -/
@[simp]
theorem rigidPair_eq_zero_iff (v ω : Fin 3 → ℝ) :
    rigidPair v ω = 0 ↔ v = 0 ∧ ω = 0 := by
  refine ⟨fun h ↦ ⟨by rw [← rigidTrans_rigidPair v ω, h]; rfl,
    by rw [← rigidRot_rigidPair v ω, h]; rfl⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact rigidPair_zero_zero

/-- Dot product of two `rigidPair` vectors splits as translational plus rotational dot products. -/
@[simp]
theorem dotProduct_rigidPair (v₁ ω₁ v₂ ω₂ : Fin 3 → ℝ) :
    rigidPair v₁ ω₁ ⬝ᵥ rigidPair v₂ ω₂ = v₁ ⬝ᵥ v₂ + ω₁ ⬝ᵥ ω₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-! ### Scalar elastance ones-vectors, projectors, and completion vectors -/

/-- The all-ones vector in `ℝ^m`. -/
def onesVec (m : ℕ) : Fin m → ℝ := fun _ ↦ 1

/-- Unfolding equation for `onesVec`. -/
theorem onesVec_def (m : ℕ) : onesVec m = fun _ ↦ 1 := rfl

/-- Every coordinate of `onesVec m` equals `1`. -/
@[simp, grind =]
theorem onesVec_apply (m : ℕ) (i : Fin m) : onesVec m i = 1 := rfl

/-- Taking the dot product with `onesVec m` on the left sums the entries of `α`. -/
@[simp]
theorem dotProduct_onesVec_left {m : ℕ} (α : Fin m → ℝ) :
    onesVec m ⬝ᵥ α = ∑ j : Fin m, α j := by
  simp [dotProduct]

/-- Taking the dot product with `onesVec m` on the right sums the entries of `α`. -/
@[simp]
theorem dotProduct_onesVec_right {m : ℕ} (α : Fin m → ℝ) :
    α ⬝ᵥ onesVec m = ∑ j : Fin m, α j := by
  simp [dotProduct]

/-- Coordinate sum of `onesVec m` equals `(m : ℝ)`. -/
theorem sum_onesVec (m : ℕ) : ∑ j : Fin m, onesVec m j = (m : ℝ) := by simp

/-- Squared Euclidean norm of `onesVec m` equals `(m : ℝ)`. -/
@[simp]
theorem norm_sq_onesVec (m : ℕ) : ‖WithLp.toLp 2 (onesVec m)‖ ^ 2 = (m : ℝ) := by
  simp [EuclideanSpace.real_norm_sq_eq]

/-- The `N × N` elastance averaging projector `L` with every entry equal to `N⁻¹`. -/
def elastanceProj (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ ↦ (N : ℝ)⁻¹

/-- Unfolding equation for `elastanceProj`. -/
theorem elastanceProj_def (N : ℕ) :
    elastanceProj N = Matrix.of fun _ _ ↦ (N : ℝ)⁻¹ := rfl

/-- Every entry of `elastanceProj N` equals `(N : ℝ)⁻¹`. -/
@[simp, grind =]
theorem elastanceProj_apply (N : ℕ) (i j : Fin N) : elastanceProj N i j = (N : ℝ)⁻¹ := rfl

/-- `elastanceProj N` equals `(N : ℝ)⁻¹` times the rank-one outer product of `onesVec N` with
itself. -/
theorem elastanceProj_eq_smul_vecMulVec (N : ℕ) :
    elastanceProj N = (N : ℝ)⁻¹ • Matrix.vecMulVec (onesVec N) (onesVec N) := by
  ext i j; simp [Matrix.vecMulVec_apply]

/-- `elastanceProj N` is symmetric. -/
@[simp]
theorem transpose_elastanceProj (N : ℕ) : (elastanceProj N)ᵀ = elastanceProj N := by
  ext i j; rfl

/-- `elastanceProj N` is positive semidefinite for every `N : ℕ`. -/
theorem posSemidef_elastanceProj (N : ℕ) : (elastanceProj N).PosSemidef := by
  rw [elastanceProj_eq_smul_vecMulVec]
  have hones : (Matrix.vecMulVec (onesVec N) (onesVec N)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (onesVec N)
  exact hones.smul (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- For `0 < N`, `elastanceProj N` is idempotent. -/
theorem elastanceProj_mul_self {N : ℕ} (hN : 0 < N) :
    elastanceProj N * elastanceProj N = elastanceProj N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext i j; simp [Matrix.mul_apply, hN0]

/-- For `0 < N`, `elastanceProj N` has trace `1`. -/
theorem trace_elastanceProj {N : ℕ} (hN : 0 < N) : (elastanceProj N).trace = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [Matrix.trace, hN0]

/-- Applying `elastanceProj N` to `α` produces the constant vector equal to the arithmetic mean of
`α`. -/
@[simp, grind =]
theorem elastanceProj_mulVec_apply {N : ℕ} (α : Fin N → ℝ) (i : Fin N) :
    (elastanceProj N *ᵥ α) i = (∑ j : Fin N, α j) / (N : ℝ) := by
  simp [Matrix.mulVec, dotProduct, div_eq_inv_mul, Finset.mul_sum]

/-- For `0 < N`, `elastanceProj N` fixes every constant vector. -/
theorem elastanceProj_mulVec_const {N : ℕ} (hN : 0 < N) (c : ℝ) :
    elastanceProj N *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext i; simp [hN0]

/-- For `0 < N`, `elastanceProj N` fixes `onesVec N`. -/
theorem elastanceProj_mulVec_onesVec {N : ℕ} (hN : 0 < N) :
    elastanceProj N *ᵥ onesVec N = onesVec N :=
  elastanceProj_mulVec_const hN 1

/-- For `0 < N`, `elastanceProj N` preserves total coordinate sum. -/
theorem sum_elastanceProj_mulVec {N : ℕ} (hN : 0 < N) (α : Fin N → ℝ) :
    ∑ i : Fin N, (elastanceProj N *ᵥ α) i = ∑ j : Fin N, α j := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [mul_div_cancel₀ _ hN0]

/-- The complementary elastance projector `1 - elastanceProj N` is symmetric. -/
theorem transpose_one_sub_elastanceProj (N : ℕ) :
    (1 - elastanceProj N)ᵀ = 1 - elastanceProj N := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, transpose_elastanceProj]

/-- For `0 < N`, the complementary projector `1 - elastanceProj N` is idempotent. -/
theorem one_sub_elastanceProj_mul_self {N : ℕ} (hN : 0 < N) :
    (1 - elastanceProj N) * (1 - elastanceProj N) = 1 - elastanceProj N := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    elastanceProj_mul_self hN, sub_self, sub_zero]

/-- For `0 < N`, `elastanceProj N` annihilates the complementary projector on the right. -/
theorem elastanceProj_mul_one_sub_elastanceProj {N : ℕ} (hN : 0 < N) :
    elastanceProj N * (1 - elastanceProj N) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, elastanceProj_mul_self hN, sub_self]

/-- For `0 < N`, the complementary projector annihilates `elastanceProj N` on the right. -/
theorem one_sub_elastanceProj_mul_elastanceProj {N : ℕ} (hN : 0 < N) :
    (1 - elastanceProj N) * elastanceProj N = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, elastanceProj_mul_self hN, sub_self]

/-- For `0 < N`, the complementary projector `1 - elastanceProj N` has trace `(N : ℝ) - 1`. -/
theorem trace_one_sub_elastanceProj {N : ℕ} (hN : 0 < N) :
    (1 - elastanceProj N).trace = (N : ℝ) - 1 := by
  rw [Matrix.trace_sub, Matrix.trace_one, trace_elastanceProj hN]
  simp

/-- For `0 < N`, the complementary projector `1 - elastanceProj N` annihilates constant vectors. -/
theorem one_sub_elastanceProj_mulVec_const {N : ℕ} (hN : 0 < N) (c : ℝ) :
    (1 - elastanceProj N) *ᵥ (fun _ ↦ c) = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, elastanceProj_mulVec_const hN c, sub_self]

/-- For `0 < N`, the complementary projector `1 - elastanceProj N` annihilates `onesVec N`. -/
theorem one_sub_elastanceProj_mulVec_onesVec {N : ℕ} (hN : 0 < N) :
    (1 - elastanceProj N) *ᵥ onesVec N = 0 :=
  one_sub_elastanceProj_mulVec_const hN 1

/-- For `0 < N`, every vector in the range of `1 - elastanceProj N` has zero coordinate sum. -/
theorem sum_one_sub_elastanceProj_mulVec {N : ℕ} (hN : 0 < N) (α : Fin N → ℝ) :
    ∑ j : Fin N, ((1 - elastanceProj N) *ᵥ α) j = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [Matrix.sub_mulVec, Finset.sum_sub_distrib, mul_div_cancel₀ _ hN0]

/-- For `0 < N`, `1 - elastanceProj N` fixes `α` if and only if the entries of `α` sum to `0`. -/
theorem one_sub_elastanceProj_mulVec_eq_self_iff {N : ℕ} (hN : 0 < N) (α : Fin N → ℝ) :
    (1 - elastanceProj N) *ᵥ α = α ↔ ∑ j : Fin N, α j = 0 := by
  refine ⟨fun h ↦ by rw [← h]; exact sum_one_sub_elastanceProj_mulVec hN α, fun hsum ↦ ?_⟩
  ext i
  simp [Matrix.sub_mulVec, hsum]

/-- Orthogonal dot-product identity between `elastanceProj N *ᵥ α` and `(1 - elastanceProj N) *ᵥ β`
for `0 < N`. -/
theorem dotProduct_elastanceProj_one_sub_elastanceProj {N : ℕ} (hN : 0 < N)
    (α β : Fin N → ℝ) :
    (elastanceProj N *ᵥ α) ⬝ᵥ ((1 - elastanceProj N) *ᵥ β) = 0 := by
  have hsum := sum_one_sub_elastanceProj_mulVec hN β
  calc
    (elastanceProj N *ᵥ α) ⬝ᵥ ((1 - elastanceProj N) *ᵥ β)
        = ∑ i : Fin N, ((∑ j : Fin N, α j) / (N : ℝ)) * ((1 - elastanceProj N) *ᵥ β) i := by
          simp [dotProduct]
    _ = ((∑ j : Fin N, α j) / (N : ℝ)) * ∑ i : Fin N, ((1 - elastanceProj N) *ᵥ β) i := by
          rw [← Finset.mul_sum]
    _ = 0 := by rw [hsum, mul_zero]

/-- The rectangular `M × N` elastance coupling matrix `L_r` with every entry equal to `N⁻¹`. -/
def elastanceRect (M N : ℕ) : Matrix (Fin M) (Fin N) ℝ := Matrix.of fun _ _ ↦ (N : ℝ)⁻¹

/-- Unfolding equation for `elastanceRect`. -/
theorem elastanceRect_def (M N : ℕ) :
    elastanceRect M N = Matrix.of fun _ _ ↦ (N : ℝ)⁻¹ := rfl

/-- Every entry of `elastanceRect M N` equals `(N : ℝ)⁻¹`. -/
@[simp, grind =]
theorem elastanceRect_apply (M N : ℕ) (i : Fin M) (j : Fin N) :
    elastanceRect M N i j = (N : ℝ)⁻¹ := rfl

/-- When `M = N`, `elastanceRect N N` coincides with `elastanceProj N`. -/
theorem elastanceRect_self (N : ℕ) : elastanceRect N N = elastanceProj N := rfl

/-- `elastanceRect M N` equals `(N : ℝ)⁻¹` times the outer product `onesVec M ⊗ onesVec N`. -/
theorem elastanceRect_eq_smul_vecMulVec (M N : ℕ) :
    elastanceRect M N = (N : ℝ)⁻¹ • Matrix.vecMulVec (onesVec M) (onesVec N) := by
  ext i j; simp [Matrix.vecMulVec_apply]

/-- Every entry of `elastanceRect M N *ᵥ α` equals the arithmetic mean `(∑ j, α j) / N`. -/
@[simp, grind =]
theorem elastanceRect_mulVec_apply {M N : ℕ} (α : Fin N → ℝ) (i : Fin M) :
    (elastanceRect M N *ᵥ α) i = (∑ j : Fin N, α j) / (N : ℝ) := by
  simp [Matrix.mulVec, dotProduct, div_eq_inv_mul, Finset.mul_sum]

/-- Every entry of `-(elastanceRect M N *ᵥ α)` equals the negative mean `-(∑ j, α j) / N`. -/
theorem neg_elastanceRect_mulVec_apply {M N : ℕ} (α : Fin N → ℝ) (i : Fin M) :
    (-(elastanceRect M N *ᵥ α)) i = -(∑ j : Fin N, α j) / (N : ℝ) := by
  simp [neg_div]

/-- For `0 < N`, `elastanceRect M N` absorbs `elastanceProj N` on the right. -/
theorem elastanceRect_mul_elastanceProj {M N : ℕ} (hN : 0 < N) :
    elastanceRect M N * elastanceProj N = elastanceRect M N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext i j; simp [Matrix.mul_apply, hN0]

/-- For `0 < N`, `elastanceRect M N` annihilates `1 - elastanceProj N` on the right. -/
theorem elastanceRect_mul_one_sub_elastanceProj {M N : ℕ} (hN : 0 < N) :
    elastanceRect M N * (1 - elastanceProj N) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, elastanceRect_mul_elastanceProj hN, sub_self]

/-- The constant elastance completion source vector `α_0 = (q / N) 1_N` imparting net charge `q`. -/
def elastanceCompletion0 (N : ℕ) (q : ℝ) : Fin N → ℝ := fun _ ↦ q / (N : ℝ)

/-- Unfolding equation for `elastanceCompletion0`. -/
theorem elastanceCompletion0_def (N : ℕ) (q : ℝ) :
    elastanceCompletion0 N q = fun _ ↦ q / (N : ℝ) := rfl

/-- Every entry of `elastanceCompletion0 N q` equals `q / (N : ℝ)`. -/
@[simp, grind =]
theorem elastanceCompletion0_apply (N : ℕ) (q : ℝ) (j : Fin N) :
    elastanceCompletion0 N q j = q / (N : ℝ) := rfl

/-- `elastanceCompletion0 N q` is the scalar multiple `(q / N) • onesVec N`. -/
theorem elastanceCompletion0_eq_smul_onesVec (N : ℕ) (q : ℝ) :
    elastanceCompletion0 N q = (q / (N : ℝ)) • onesVec N := by
  ext j; simp

/-- For `0 < N`, the entries of `elastanceCompletion0 N q` sum to the prescribed net charge `q`. -/
theorem sum_elastanceCompletion0 {N : ℕ} (hN : 0 < N) (q : ℝ) :
    ∑ j : Fin N, elastanceCompletion0 N q j = q := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [mul_div_cancel₀ _ hN0]

/-- For `0 < N`, `elastanceCompletion0 N q` lies in the fixed space of `elastanceProj N`. -/
theorem elastanceProj_mulVec_elastanceCompletion0 {N : ℕ} (hN : 0 < N) (q : ℝ) :
    elastanceProj N *ᵥ elastanceCompletion0 N q = elastanceCompletion0 N q :=
  elastanceProj_mulVec_const hN (q / (N : ℝ))

/-- For `0 < N`, `elastanceCompletion0 N q` is annihilated by `1 - elastanceProj N`. -/
theorem one_sub_elastanceProj_mulVec_elastanceCompletion0 {N : ℕ} (hN : 0 < N) (q : ℝ) :
    (1 - elastanceProj N) *ᵥ elastanceCompletion0 N q = 0 :=
  one_sub_elastanceProj_mulVec_const hN (q / (N : ℝ))

/-- For `0 < N`, adding `(1 - elastanceProj N) *ᵥ α` to `elastanceCompletion0 N q` preserves total
charge `q`. -/
theorem sum_one_sub_elastanceProj_add_completion0 {N : ℕ} (hN : 0 < N)
    (α : Fin N → ℝ) (q : ℝ) :
    ∑ j : Fin N, ((1 - elastanceProj N) *ᵥ α + elastanceCompletion0 N q : Fin N → ℝ) j = q := by
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  rw [sum_one_sub_elastanceProj_mulVec hN α, sum_elastanceCompletion0 hN q, zero_add]

/-- Explicit squared Euclidean norm `q ^ 2 / N` of `elastanceCompletion0 N q` when `0 < N`. -/
theorem norm_sq_elastanceCompletion0 {N : ℕ} (hN : 0 < N) (q : ℝ) :
    ‖WithLp.toLp 2 (elastanceCompletion0 N q)‖ ^ 2 = q ^ 2 / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [EuclideanSpace.real_norm_sq_eq]
  change ∑ j : Fin N, (elastanceCompletion0 N q j) ^ 2 = q ^ 2 / (N : ℝ)
  simp only [elastanceCompletion0_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN0]

/-- Orthogonal Euclidean Pythagorean decomposition for `elastanceCompletion0 N q`: any source
vector `μ` on `N > 0` nodes with coordinate sum `∑ j, μ j = q` satisfies
`‖μ‖₂² = ‖elastanceCompletion0 N q‖₂² + ‖μ - elastanceCompletion0 N q‖₂²`. -/
theorem norm_sq_eq_elastanceCompletion0_add_sub {N : ℕ} (hN : 0 < N) {q : ℝ}
    {μ : Fin N → ℝ} (hμ : ∑ j : Fin N, μ j = q) :
    ‖WithLp.toLp 2 μ‖ ^ 2 =
      ‖WithLp.toLp 2 (elastanceCompletion0 N q)‖ ^ 2 +
        ‖WithLp.toLp 2 (μ - elastanceCompletion0 N q)‖ ^ 2 := by
  let α₀ := elastanceCompletion0 N q
  let r := μ - α₀
  have hr_sum : ∑ j : Fin N, r j = 0 := by
    simp only [r, Pi.sub_apply, Finset.sum_sub_distrib, hμ]
    rw [sum_elastanceCompletion0 hN q, sub_self]
  have horth : ∑ j : Fin N, α₀ j * r j = 0 := by
    calc
      ∑ j : Fin N, α₀ j * r j = ∑ j : Fin N, (q / (N : ℝ)) * r j := rfl
      _ = (q / (N : ℝ)) * ∑ j : Fin N, r j := by rw [← Finset.mul_sum]
      _ = 0 := by rw [hr_sum, mul_zero]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hpt : ∀ j : Fin N, (μ j) ^ 2 = (α₀ j) ^ 2 + (r j) ^ 2 + 2 * (α₀ j * r j) := by
    intro j
    have hμj : μ j = α₀ j + r j := by simp [r]
    rw [hμj]; ring
  calc
    ∑ j : Fin N, (WithLp.toLp 2 μ j) ^ 2
        = ∑ j : Fin N, ((α₀ j) ^ 2 + (r j) ^ 2 + 2 * (α₀ j * r j)) :=
          Finset.sum_congr rfl fun j _ ↦ hpt j
    _ = (∑ j : Fin N, (α₀ j) ^ 2 + ∑ j : Fin N, (r j) ^ 2) +
          2 * ∑ j : Fin N, α₀ j * r j := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ j : Fin N, (WithLp.toLp 2 α₀ j) ^ 2 +
          ∑ j : Fin N, (WithLp.toLp 2 r j) ^ 2 := by
          rw [horth, mul_zero, add_zero]

/-- Among all source vectors `μ` on `N > 0` nodes with total charge `q`, `elastanceCompletion0 N q`
minimizes the squared Euclidean norm. -/
theorem norm_sq_elastanceCompletion0_le {N : ℕ} (hN : 0 < N) {q : ℝ}
    {μ : Fin N → ℝ} (hμ : ∑ j : Fin N, μ j = q) :
    ‖WithLp.toLp 2 (elastanceCompletion0 N q)‖ ^ 2 ≤ ‖WithLp.toLp 2 μ‖ ^ 2 := by
  rw [norm_sq_eq_elastanceCompletion0_add_sub hN hμ]
  linarith [sq_nonneg ‖WithLp.toLp 2 (μ - elastanceCompletion0 N q)‖]

/-- Uniqueness of the minimum-norm charge-`q` source vector: when `0 < N` and `∑ j, μ j = q`, `μ`
attains the minimum Euclidean norm if and only if `μ = elastanceCompletion0 N q`. -/
theorem norm_eq_elastanceCompletion0_iff {N : ℕ} (hN : 0 < N) {q : ℝ}
    {μ : Fin N → ℝ} (hμ : ∑ j : Fin N, μ j = q) :
    ‖WithLp.toLp 2 μ‖ = ‖WithLp.toLp 2 (elastanceCompletion0 N q)‖ ↔
      μ = elastanceCompletion0 N q := by
  constructor
  · intro hnorm
    have hsq := norm_sq_eq_elastanceCompletion0_add_sub hN hμ
    rw [hnorm] at hsq
    have hsub_sq : ‖WithLp.toLp 2 (μ - elastanceCompletion0 N q)‖ ^ 2 = 0 := by linarith
    have hsub_zero : WithLp.toLp 2 (μ - elastanceCompletion0 N q) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq)
    exact sub_eq_zero.mp (congr_arg WithLp.ofLp hsub_zero)
  · rintro rfl; rfl

/-! ### Three-dimensional right cross-product matrix and rigid-body kinematics matrices -/

/-- The skew-symmetric `3 × 3` matrix `(d)_×` representing right cross-product `ω ↦ ω ⨯₃ d`,
defined as the negation of the left hat matrix `TauCeti.crossProductMatrix ℝ d`. -/
def rightCrossMatrix (d : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -(TauCeti.crossProductMatrix ℝ d)

/-- Unfolding equation for `rightCrossMatrix`. -/
theorem rightCrossMatrix_def (d : Fin 3 → ℝ) :
    rightCrossMatrix d = -(TauCeti.crossProductMatrix ℝ d) := rfl

/-- Explicit `3 × 3` matrix representation of `rightCrossMatrix d` with entries
`![![0, d 2, -d 1], ![-d 2, 0, d 0], ![d 1, -d 0, 0]]`. -/
theorem rightCrossMatrix_eq_of (d : Fin 3 → ℝ) :
    rightCrossMatrix d =
      Matrix.of ![![0, d 2, -d 1], ![-d 2, 0, d 0], ![d 1, -d 0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rightCrossMatrix, TauCeti.crossProductMatrix_apply]

/-- Explicit entrywise formulas for all nine entries of `rightCrossMatrix d`. -/
theorem rightCrossMatrix_entry (d : Fin 3 → ℝ) :
    rightCrossMatrix d 0 0 = 0 ∧
      rightCrossMatrix d 0 1 = d 2 ∧
      rightCrossMatrix d 0 2 = -d 1 ∧
      rightCrossMatrix d 1 0 = -d 2 ∧
      rightCrossMatrix d 1 1 = 0 ∧
      rightCrossMatrix d 1 2 = d 0 ∧
      rightCrossMatrix d 2 0 = d 1 ∧
      rightCrossMatrix d 2 1 = -d 0 ∧
      rightCrossMatrix d 2 2 = 0 := by
  rw [rightCrossMatrix_eq_of]; simp

/-- `rightCrossMatrix d` acts on an angular velocity vector `ω` by `ω ⨯₃ d`. -/
@[simp, grind =]
theorem rightCrossMatrix_mulVec (d ω : Fin 3 → ℝ) :
    rightCrossMatrix d *ᵥ ω = ω ⨯₃ d := by
  rw [rightCrossMatrix, Matrix.neg_mulVec, TauCeti.crossProductMatrix_mulVec, cross_anticomm]

/-- `rightCrossMatrix d` is skew-symmetric. -/
@[simp]
theorem transpose_rightCrossMatrix (d : Fin 3 → ℝ) :
    (rightCrossMatrix d)ᵀ = -rightCrossMatrix d := by
  simp [rightCrossMatrix]

/-- The transpose of `rightCrossMatrix d` equals the left cross-product matrix
`TauCeti.crossProductMatrix ℝ d`. -/
theorem transpose_rightCrossMatrix_eq_crossProductMatrix (d : Fin 3 → ℝ) :
    (rightCrossMatrix d)ᵀ = TauCeti.crossProductMatrix ℝ d := by
  simp [rightCrossMatrix]

/-- The transpose of `rightCrossMatrix d` acts on a force vector `f` by `d ⨯₃ f`. -/
@[grind =]
theorem transpose_rightCrossMatrix_mulVec (d f : Fin 3 → ℝ) :
    (rightCrossMatrix d)ᵀ *ᵥ f = d ⨯₃ f := by
  rw [transpose_rightCrossMatrix_eq_crossProductMatrix, TauCeti.crossProductMatrix_mulVec]

/-- `rightCrossMatrix` maps `0` to `0`. -/
@[simp]
theorem rightCrossMatrix_zero : rightCrossMatrix 0 = 0 := by simp [rightCrossMatrix]

/-- `rightCrossMatrix` commutes with negation. -/
theorem rightCrossMatrix_neg (d : Fin 3 → ℝ) : rightCrossMatrix (-d) = -rightCrossMatrix d := by
  simp [rightCrossMatrix]

/-- `rightCrossMatrix` is additive in `d`. -/
theorem rightCrossMatrix_add (d₁ d₂ : Fin 3 → ℝ) :
    rightCrossMatrix (d₁ + d₂) = rightCrossMatrix d₁ + rightCrossMatrix d₂ := by
  ext i j; simp [rightCrossMatrix]; ring

/-- `rightCrossMatrix` respects subtraction. -/
theorem rightCrossMatrix_sub (d₁ d₂ : Fin 3 → ℝ) :
    rightCrossMatrix (d₁ - d₂) = rightCrossMatrix d₁ - rightCrossMatrix d₂ := by
  ext i j; simp [rightCrossMatrix]; ring

/-- `rightCrossMatrix` commutes with real scalar multiplication. -/
theorem rightCrossMatrix_smul (c : ℝ) (d : Fin 3 → ℝ) :
    rightCrossMatrix (c • d) = c • rightCrossMatrix d := by
  simp [rightCrossMatrix]

/-- `rightCrossMatrix d` has trace zero. -/
@[simp]
theorem trace_rightCrossMatrix (d : Fin 3 → ℝ) : (rightCrossMatrix d).trace = 0 := by
  rw [rightCrossMatrix_eq_of]; simp [Matrix.trace_fin_three]

/-- Under a proper rotation `R ∈ SO(3)`, `rightCrossMatrix (R *ᵥ d)` conjugates by `R`:
`rightCrossMatrix (R *ᵥ d) = R * rightCrossMatrix d * Rᵀ`. -/
theorem rightCrossMatrix_mulVec_rot {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (d : Fin 3 → ℝ) :
    rightCrossMatrix (R *ᵥ d) = R * rightCrossMatrix d * Rᵀ := by
  have hRRt : R * Rᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  refine Matrix.toLin'.injective (LinearMap.ext fun ω ↦ ?_)
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, rightCrossMatrix_mulVec]
  rw [← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hR (Rᵀ *ᵥ ω) d,
    Matrix.mulVec_mulVec, hRRt, Matrix.one_mulVec]

/-- Single-particle rigid-body kinematics matrix `K ∈ ℝ^{3m × 6}` on node positions `pts` with
reference center `c`, whose `i`-th `3 × 6` block row is `[I_3, (pts i - c)_×]`. -/
def rigidBodyMatrix {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin m × Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.of fun (i, α) col ↦
    match col with
    | Sum.inl β => (1 : Matrix (Fin 3) (Fin 3) ℝ) α β
    | Sum.inr β => rightCrossMatrix (pts i - c).ofLp α β

/-- Unfolding equation for `rigidBodyMatrix`. -/
theorem rigidBodyMatrix_def {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) :
    rigidBodyMatrix pts c = Matrix.of fun (i, α) col ↦
      match col with
      | Sum.inl β => (1 : Matrix (Fin 3) (Fin 3) ℝ) α β
      | Sum.inr β => rightCrossMatrix (pts i - c).ofLp α β := rfl

/-- Entry of `rigidBodyMatrix pts c` in a translational column `Sum.inl β`. -/
@[simp, grind =]
theorem rigidBodyMatrix_apply_inl {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (i : Fin m) (α β : Fin 3) :
    rigidBodyMatrix pts c (i, α) (Sum.inl β) = (1 : Matrix (Fin 3) (Fin 3) ℝ) α β := rfl

/-- Entry of `rigidBodyMatrix pts c` in a rotational column `Sum.inr β`. -/
@[simp, grind =]
theorem rigidBodyMatrix_apply_inr {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (i : Fin m) (α β : Fin 3) :
    rigidBodyMatrix pts c (i, α) (Sum.inr β) = rightCrossMatrix (pts i - c).ofLp α β := rfl

/-- Applying `rigidBodyMatrix pts c` to `rigidPair v ω` evaluates the rigid-body velocity
`v + ω ⨯₃ (pts i - c)` at every node `i` and coordinate `α`. -/
@[simp, grind =]
theorem rigidBodyMatrix_mulVec_rigidPair {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (v ω : Fin 3 → ℝ) (i : Fin m) (α : Fin 3) :
    (rigidBodyMatrix pts c *ᵥ rigidPair v ω) (i, α) =
      (v + ω ⨯₃ (pts i - c).ofLp) α := by
  have h1 : (∑ β : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) α β * v β) = v α :=
    congr_fun (Matrix.one_mulVec v) α
  have h2 : (∑ β : Fin 3, rightCrossMatrix (pts i - c).ofLp α β * ω β) =
      (ω ⨯₃ (pts i - c).ofLp) α :=
    congr_fun (rightCrossMatrix_mulVec (pts i - c).ofLp ω) α
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rigidBodyMatrix_apply_inl,
    rigidBodyMatrix_apply_inr, rigidPair_inl, rigidPair_inr, h1, h2, Pi.add_apply]

/-- Applying `rigidBodyMatrix pts c` to an arbitrary 6-vector `U` evaluates
`rigidTrans U + rigidRot U ⨯₃ (pts i - c)` at node `i`. -/
theorem rigidBodyMatrix_mulVec_apply {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (U : Fin 3 ⊕ Fin 3 → ℝ) (i : Fin m) (α : Fin 3) :
    (rigidBodyMatrix pts c *ᵥ U) (i, α) =
      (rigidTrans U + rigidRot U ⨯₃ (pts i - c).ofLp) α := by
  conv_lhs => rw [← rigidPair_rigidTrans_rigidRot U]
  exact rigidBodyMatrix_mulVec_rigidPair pts c (rigidTrans U) (rigidRot U) i α

/-- Translational rows `Sum.inl α` of `(rigidBodyMatrix pts c)ᵀ *ᵥ lam` sum the proxy strength
vectors across all `m` nodes to extract the net force component `α`. -/
@[simp, grind =]
theorem transpose_rigidBodyMatrix_mulVec_inl {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (lam : Fin m × Fin 3 → ℝ) (α : Fin 3) :
    ((rigidBodyMatrix pts c)ᵀ *ᵥ lam) (Sum.inl α) = ∑ j : Fin m, lam (j, α) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.transpose_apply,
    rigidBodyMatrix_apply_inl]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.one_apply]

/-- Rotational rows `Sum.inr α` of `(rigidBodyMatrix pts c)ᵀ *ᵥ lam` sum the moments
`(pts j - c) ⨯₃ lam_j` across all `m` nodes to extract the net torque component `α`. -/
@[simp, grind =]
theorem transpose_rigidBodyMatrix_mulVec_inr {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (lam : Fin m × Fin 3 → ℝ) (α : Fin 3) :
    ((rigidBodyMatrix pts c)ᵀ *ᵥ lam) (Sum.inr α) =
      ∑ j : Fin m, ((pts j - c).ofLp ⨯₃ fun β ↦ lam (j, β)) α := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.transpose_apply,
    rigidBodyMatrix_apply_inr]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact congr_fun (transpose_rightCrossMatrix_mulVec (pts j - c).ofLp fun β ↦ lam (j, β)) α

/-- Compact force-torque representation of `(rigidBodyMatrix pts c)ᵀ *ᵥ lam` as a `rigidPair`. -/
theorem transpose_rigidBodyMatrix_mulVec_eq_rigidPair {m : ℕ}
    (pts : Fin m → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    (lam : Fin m × Fin 3 → ℝ) :
    (rigidBodyMatrix pts c)ᵀ *ᵥ lam =
      rigidPair (fun α ↦ ∑ j : Fin m, lam (j, α))
        (fun α ↦ ∑ j : Fin m, ((pts j - c).ofLp ⨯₃ fun β ↦ lam (j, β)) α) := by
  ext x
  cases x with
  | inl α => exact transpose_rigidBodyMatrix_mulVec_inl pts c lam α
  | inr α => exact transpose_rigidBodyMatrix_mulVec_inr pts c lam α

/-- Simultaneous translation of all nodes `pts` and the reference center `c` by `t` leaves
`rigidBodyMatrix` unchanged. -/
theorem rigidBodyMatrix_translate {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    (c t : EuclideanSpace ℝ (Fin 3)) :
    rigidBodyMatrix (fun i ↦ t + pts i) (t + c) = rigidBodyMatrix pts c := by
  ext ⟨i, α⟩ col; cases col <;> simp [add_sub_add_left_eq_sub]

/-- Multi-body block-diagonal rigid-body kinematics matrix `K ∈ ℝ^{3mP × 6P}` for `P` particles
with node configurations `pts k` and reference centers `c k`. -/
def multiRigidBodyMatrix {P m : ℕ} (pts : Fin P → Fin m → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin P × (Fin m × Fin 3)) (Fin P × (Fin 3 ⊕ Fin 3)) ℝ :=
  blockDiagMatrix fun k ↦ rigidBodyMatrix (pts k) (c k)

/-- Unfolding equation for `multiRigidBodyMatrix`. -/
theorem multiRigidBodyMatrix_def {P m : ℕ} (pts : Fin P → Fin m → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    multiRigidBodyMatrix pts c = blockDiagMatrix fun k ↦ rigidBodyMatrix (pts k) (c k) := rfl

/-- Entrywise characterization of `multiRigidBodyMatrix pts c`. -/
@[simp, grind =]
theorem multiRigidBodyMatrix_apply {P m : ℕ} (pts : Fin P → Fin m → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3))
    (k k' : Fin P) (row : Fin m × Fin 3) (col : Fin 3 ⊕ Fin 3) :
    multiRigidBodyMatrix pts c (k, row) (k', col) =
      if k = k' then rigidBodyMatrix (pts k) (c k) row col else 0 := rfl

/-- The `k`-th body slice of `multiRigidBodyMatrix pts c *ᵥ U` evaluates the single-body kinematics
product `rigidBodyMatrix (pts k) (c k) *ᵥ blockSlice U k`. -/
@[simp]
theorem blockSlice_multiRigidBodyMatrix_mulVec {P m : ℕ}
    (pts : Fin P → Fin m → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3))
    (U : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) (k : Fin P) :
    blockSlice (multiRigidBodyMatrix pts c *ᵥ U) k =
      rigidBodyMatrix (pts k) (c k) *ᵥ blockSlice U k :=
  blockSlice_blockDiagMatrix_mulVec (fun k ↦ rigidBodyMatrix (pts k) (c k)) U k

/-- Pointwise surface velocity formula for `multiRigidBodyMatrix pts c *ᵥ U` at node `i` of body
`k` and coordinate `α`. -/
theorem multiRigidBodyMatrix_mulVec_apply {P m : ℕ}
    (pts : Fin P → Fin m → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3))
    (U : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) (k : Fin P) (i : Fin m) (α : Fin 3) :
    (multiRigidBodyMatrix pts c *ᵥ U) (k, (i, α)) =
      (rigidTrans (blockSlice U k) +
        rigidRot (blockSlice U k) ⨯₃ (pts k i - c k).ofLp) α := by
  change blockSlice (multiRigidBodyMatrix pts c *ᵥ U) k (i, α) = _
  rw [blockSlice_multiRigidBodyMatrix_mulVec, rigidBodyMatrix_mulVec_apply]

/-- Transposing `multiRigidBodyMatrix pts c` gives the block-diagonal matrix of transposed
single-body kinematics matrices. -/
theorem transpose_multiRigidBodyMatrix {P m : ℕ}
    (pts : Fin P → Fin m → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    (multiRigidBodyMatrix pts c)ᵀ =
      blockDiagMatrix fun k ↦ (rigidBodyMatrix (pts k) (c k))ᵀ :=
  transpose_blockDiagMatrix _

/-- The `k`-th body slice of `(multiRigidBodyMatrix pts c)ᵀ *ᵥ lam` extracts body `k`'s force-torque
6-vector `(rigidBodyMatrix (pts k) (c k))ᵀ *ᵥ blockSlice lam k`. -/
@[simp]
theorem blockSlice_transpose_multiRigidBodyMatrix_mulVec {P m : ℕ}
    (pts : Fin P → Fin m → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3))
    (lam : Fin P × (Fin m × Fin 3) → ℝ) (k : Fin P) :
    blockSlice ((multiRigidBodyMatrix pts c)ᵀ *ᵥ lam) k =
      (rigidBodyMatrix (pts k) (c k))ᵀ *ᵥ blockSlice lam k := by
  rw [transpose_multiRigidBodyMatrix, blockSlice_blockDiagMatrix_mulVec]

/-- Translational entry `(k, Sum.inl α)` of `(multiRigidBodyMatrix pts c)ᵀ *ᵥ lam` extracts the net
force component `α` on body `k`. -/
@[simp]
theorem transpose_multiRigidBodyMatrix_mulVec_inl {P m : ℕ}
    (pts : Fin P → Fin m → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3))
    (lam : Fin P × (Fin m × Fin 3) → ℝ) (k : Fin P) (α : Fin 3) :
    ((multiRigidBodyMatrix pts c)ᵀ *ᵥ lam) (k, Sum.inl α) =
      ∑ j : Fin m, lam (k, (j, α)) := by
  change blockSlice ((multiRigidBodyMatrix pts c)ᵀ *ᵥ lam) k (Sum.inl α) = _
  rw [blockSlice_transpose_multiRigidBodyMatrix_mulVec, transpose_rigidBodyMatrix_mulVec_inl]
  rfl

/-- Rotational entry `(k, Sum.inr α)` of `(multiRigidBodyMatrix pts c)ᵀ *ᵥ lam` extracts the net
torque component `α` on body `k` about `c k`. -/
@[simp]
theorem transpose_multiRigidBodyMatrix_mulVec_inr {P m : ℕ}
    (pts : Fin P → Fin m → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3))
    (lam : Fin P × (Fin m × Fin 3) → ℝ) (k : Fin P) (α : Fin 3) :
    ((multiRigidBodyMatrix pts c)ᵀ *ᵥ lam) (k, Sum.inr α) =
      ∑ j : Fin m, ((pts k j - c k).ofLp ⨯₃ fun β ↦ lam (k, (j, β))) α := by
  change blockSlice ((multiRigidBodyMatrix pts c)ᵀ *ᵥ lam) k (Sum.inr α) = _
  rw [blockSlice_transpose_multiRigidBodyMatrix_mulVec, transpose_rigidBodyMatrix_mulVec_inr]
  rfl

/-- Expresses the `k`-th body slice of `(multiRigidBodyMatrix pts c)ᵀ *ᵥ lam` as a `rigidPair` of
net force and net torque on body `k`. -/
theorem blockSlice_transpose_multiRigidBodyMatrix_mulVec_eq_rigidPair {P m : ℕ}
    (pts : Fin P → Fin m → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3))
    (lam : Fin P × (Fin m × Fin 3) → ℝ) (k : Fin P) :
    blockSlice ((multiRigidBodyMatrix pts c)ᵀ *ᵥ lam) k =
      rigidPair (fun α ↦ ∑ j : Fin m, lam (k, (j, α)))
        (fun α ↦ ∑ j : Fin m, ((pts k j - c k).ofLp ⨯₃ fun β ↦ lam (k, (j, β))) α) := by
  rw [blockSlice_transpose_multiRigidBodyMatrix_mulVec,
    transpose_rigidBodyMatrix_mulVec_eq_rigidPair]
  rfl

/-- Independent per-body translations `t k` of all nodes `pts k` and centers `c k` leave
`multiRigidBodyMatrix` unchanged. -/
theorem multiRigidBodyMatrix_translate {P m : ℕ}
    (pts : Fin P → Fin m → EuclideanSpace ℝ (Fin 3))
    (c t : Fin P → EuclideanSpace ℝ (Fin 3)) :
    multiRigidBodyMatrix (fun k i ↦ t k + pts k i) (fun k ↦ t k + c k) =
      multiRigidBodyMatrix pts c := by
  simp [multiRigidBodyMatrix, rigidBodyMatrix_translate]

/-! ### Geometric non-collinearity and `6 × 6` Gram matrix positive definiteness -/

/-- A finite 3D point configuration `pts` is non-collinear when it contains three points whose
relative displacement vectors have nonzero cross product. -/
def AreNonCollinear {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ i j k : Fin m, (pts j - pts i).ofLp ⨯₃ (pts k - pts i).ofLp ≠ 0

/-- Unfolding characterization of `AreNonCollinear`. -/
theorem areNonCollinear_def {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3)) :
    AreNonCollinear pts ↔
      ∃ i j k : Fin m, (pts j - pts i).ofLp ⨯₃ (pts k - pts i).ofLp ≠ 0 := Iff.rfl

/-- Simultaneous translation of all points preserves `AreNonCollinear`. -/
theorem areNonCollinear_translate_iff {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    (t : EuclideanSpace ℝ (Fin 3)) :
    AreNonCollinear (fun i ↦ t + pts i) ↔ AreNonCollinear pts := by
  simp [AreNonCollinear, add_sub_add_left_eq_sub]

/-- Proper rotations `R ∈ SO(3)` preserve `AreNonCollinear`. -/
theorem areNonCollinear_rot_iff {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    AreNonCollinear (fun i ↦ WithLp.toLp 2 (R *ᵥ (pts i).ofLp)) ↔ AreNonCollinear pts := by
  have hRtR : Rᵀ * R = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  refine ⟨?_, ?_⟩
  · rintro ⟨i, j, k, h⟩
    refine ⟨i, j, k, fun h0 ↦ h ?_⟩
    have hrel₁ : (WithLp.toLp 2 (R *ᵥ (pts j).ofLp) - WithLp.toLp 2 (R *ᵥ (pts i).ofLp)).ofLp =
        R *ᵥ (pts j - pts i).ofLp := by ext α; simp [Matrix.mulVec_sub]
    have hrel₂ : (WithLp.toLp 2 (R *ᵥ (pts k).ofLp) - WithLp.toLp 2 (R *ᵥ (pts i).ofLp)).ofLp =
        R *ᵥ (pts k - pts i).ofLp := by ext α; simp [Matrix.mulVec_sub]
    rw [hrel₁, hrel₂, Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hR, h0,
      Matrix.mulVec_zero]
  · rintro ⟨i, j, k, h⟩
    refine ⟨i, j, k, fun h0 ↦ h ?_⟩
    have hrel₁ : (WithLp.toLp 2 (R *ᵥ (pts j).ofLp) - WithLp.toLp 2 (R *ᵥ (pts i).ofLp)).ofLp =
        R *ᵥ (pts j - pts i).ofLp := by ext α; simp [Matrix.mulVec_sub]
    have hrel₂ : (WithLp.toLp 2 (R *ᵥ (pts k).ofLp) - WithLp.toLp 2 (R *ᵥ (pts i).ofLp)).ofLp =
        R *ᵥ (pts k - pts i).ofLp := by ext α; simp [Matrix.mulVec_sub]
    rw [hrel₁, hrel₂, Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hR] at h0
    have hRt := congr_arg (Rᵀ *ᵥ ·) h0
    rwa [Matrix.mulVec_mulVec, hRtR, Matrix.one_mulVec, Matrix.mulVec_zero] at hRt

/-- Every non-collinear point configuration in `ℝ³` has at least three points (`3 ≤ m`). -/
theorem AreNonCollinear.three_le {m : ℕ} {pts : Fin m → EuclideanSpace ℝ (Fin 3)}
    (h : AreNonCollinear pts) : 3 ≤ m := by
  rcases h with ⟨i, j, k, hcross⟩
  have hij : i ≠ j := by
    rintro rfl
    apply hcross
    have h0 : (pts i - pts i).ofLp = 0 := by simp
    rw [h0, LinearMap.map_zero₂]
  have hik : i ≠ k := by
    rintro rfl
    apply hcross
    have h0 : (pts i - pts i).ofLp = 0 := by simp
    rw [h0, map_zero]
  have hjk : j ≠ k := by rintro rfl; exact hcross (cross_self _)
  by_contra hm
  push Not at hm
  interval_cases m
  · exact Fin.elim0 i
  · exact hij (Subsingleton.elim i j)
  · fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals first | exact hij rfl | exact hik rfl | exact hjk rfl

/-- If `ω ⨯₃ u = 0` and `ω ⨯₃ w = 0` for two vectors with `u ⨯₃ w ≠ 0`, then `ω = 0`. -/
private theorem eq_zero_of_cross_eq_zero_of_cross_ne_zero {ω u w : Fin 3 → ℝ}
    (hu : ω ⨯₃ u = 0) (hw : ω ⨯₃ w = 0) (huw : u ⨯₃ w ≠ 0) : ω = 0 := by
  have hu_eq : (ω ⬝ᵥ ω) • u = (u ⬝ᵥ ω) • ω := by
    have h := (cross_cross_eq_smul_sub_smul ω u ω).symm
    rwa [hu, LinearMap.map_zero₂, sub_eq_zero] at h
  have hw_eq : (ω ⬝ᵥ ω) • w = (w ⬝ᵥ ω) • ω := by
    have h := (cross_cross_eq_smul_sub_smul ω w ω).symm
    rwa [hw, LinearMap.map_zero₂, sub_eq_zero] at h
  have hprod : ((ω ⬝ᵥ ω) * (ω ⬝ᵥ ω)) • (u ⨯₃ w) = 0 := by
    calc
      ((ω ⬝ᵥ ω) * (ω ⬝ᵥ ω)) • (u ⨯₃ w)
          = ((ω ⬝ᵥ ω) • u) ⨯₃ ((ω ⬝ᵥ ω) • w) := by rw [LinearMap.map_smul₂, map_smul, smul_smul]
      _ = ((u ⬝ᵥ ω) • ω) ⨯₃ ((w ⬝ᵥ ω) • ω) := by rw [hu_eq, hw_eq]
      _ = ((u ⬝ᵥ ω) * (w ⬝ᵥ ω)) • (ω ⨯₃ ω) := by rw [LinearMap.map_smul₂, map_smul, smul_smul]
      _ = 0 := by rw [cross_self, smul_zero]
  have hdot_sq : (ω ⬝ᵥ ω) * (ω ⬝ᵥ ω) = 0 := (smul_eq_zero.mp hprod).resolve_right huw
  exact dotProduct_self_eq_zero.mp (mul_self_eq_zero.mp hdot_sq)

/-- Adjointness of `Aᵀ *ᵥ x` and `A *ᵥ y` with respect to the standard real dot product. -/
private theorem transpose_mulVec_dotProduct {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (x : I → ℝ) (y : J → ℝ) :
    (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  have h : Aᵀ *ᵥ x = x ᵥ* A := funext fun _ ↦ dotProduct_comm _ _
  rw [h, ← Matrix.dotProduct_mulVec]

/-- The rigid-body kinematics matrix `rigidBodyMatrix pts c` has injective matrix-vector
multiplication (full column rank `6`) if and only if `pts` is non-collinear, independently of the
reference center `c`. -/
theorem mulVec_rigidBodyMatrix_injective_iff {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (rigidBodyMatrix pts c).mulVec ↔ AreNonCollinear pts := by
  constructor
  · intro hinj
    by_contra hnc
    rw [areNonCollinear_def] at hnc
    push Not at hnc
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · let U : Fin 3 ⊕ Fin 3 → ℝ := rigidPair ![1, 0, 0] 0
      have hU0 : rigidBodyMatrix pts c *ᵥ U = rigidBodyMatrix pts c *ᵥ 0 := by
        ext ⟨i, _⟩; exact Fin.elim0 i
      exact one_ne_zero (congr_fun (hinj hU0) (Sum.inl 0))
    · let i₀ : Fin m := ⟨0, hm⟩
      by_cases hall : ∀ j : Fin m, pts j = pts i₀
      · let ω : Fin 3 → ℝ := ![1, 0, 0]
        let v : Fin 3 → ℝ := -(ω ⨯₃ (pts i₀ - c).ofLp)
        have hK0 : rigidBodyMatrix pts c *ᵥ rigidPair v ω = rigidBodyMatrix pts c *ᵥ 0 := by
          ext ⟨j, α⟩
          rw [Matrix.mulVec_zero, rigidBodyMatrix_mulVec_rigidPair, hall j]
          change (-(ω ⨯₃ (pts i₀ - c).ofLp) + ω ⨯₃ (pts i₀ - c).ofLp) α = 0
          rw [neg_add_cancel]; rfl
        have hω : ω = 0 := (rigidPair_eq_zero_iff v ω).mp (hinj hK0) |>.2
        exact one_ne_zero (congr_fun hω 0)
      · push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        let ω : Fin 3 → ℝ := (pts j₀ - pts i₀).ofLp
        let v : Fin 3 → ℝ := -(ω ⨯₃ (pts i₀ - c).ofLp)
        have hω_ne : ω ≠ 0 := fun h0 ↦ hj₀ (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
        have hK0 : rigidBodyMatrix pts c *ᵥ rigidPair v ω = rigidBodyMatrix pts c *ᵥ 0 := by
          ext ⟨k, α⟩
          rw [Matrix.mulVec_zero, rigidBodyMatrix_mulVec_rigidPair]
          have hdecomp : (pts k - c).ofLp = (pts i₀ - c).ofLp + (pts k - pts i₀).ofLp := by
            ext β; simp
          have hk0 : v + ω ⨯₃ (pts k - c).ofLp = 0 := by
            change -(ω ⨯₃ (pts i₀ - c).ofLp) + ω ⨯₃ (pts k - c).ofLp = 0
            rw [hdecomp, map_add, ← add_assoc, neg_add_cancel, zero_add]
            exact hnc i₀ j₀ k
          exact congr_fun hk0 α
        exact hω_ne ((rigidPair_eq_zero_iff v ω).mp (hinj hK0)).2
  · rintro ⟨i, j, k, hcross⟩ U₁ U₂ hU
    have hsub : rigidBodyMatrix pts c *ᵥ (U₁ - U₂) = 0 := by
      rw [Matrix.mulVec_sub, hU, sub_self]
    let v := rigidTrans (U₁ - U₂)
    let ω := rigidRot (U₁ - U₂)
    have hp : ∀ p : Fin m, v + ω ⨯₃ (pts p - c).ofLp = 0 := by
      intro p; ext α
      have hα := congr_fun hsub (p, α)
      rwa [rigidBodyMatrix_mulVec_apply, Pi.zero_apply] at hα
    have hdiff : ∀ p : Fin m, ω ⨯₃ (pts p - pts i).ofLp = 0 := by
      intro p
      have hrel : (pts p - pts i).ofLp = (pts p - c).ofLp - (pts i - c).ofLp := by ext α; simp
      rw [hrel, map_sub]
      ext α
      have h1 := congr_fun (hp p) α
      have h2 := congr_fun (hp i) α
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢
      linarith
    have hω0 : ω = 0 := eq_zero_of_cross_eq_zero_of_cross_ne_zero (hdiff j) (hdiff k) hcross
    have hv0 : v = 0 := by
      have hi := hp i
      rwa [hω0, LinearMap.map_zero₂, add_zero] at hi
    have hU12 : U₁ - U₂ = 0 := by
      rw [← rigidPair_rigidTrans_rigidRot (U₁ - U₂)]
      change rigidPair v ω = 0
      rw [hv0, hω0, rigidPair_zero_zero]
    exact sub_eq_zero.mp hU12

/-- Multi-body kinematics matrix `multiRigidBodyMatrix pts c` is injective on `6P`-vectors if and
only if every body's node configuration `pts k` is non-collinear. -/
theorem injective_multiRigidBodyMatrix_mulVec_iff {P m : ℕ}
    (pts : Fin P → Fin m → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (multiRigidBodyMatrix pts c).mulVec ↔
      ∀ k : Fin P, AreNonCollinear (pts k) := by
  rw [multiRigidBodyMatrix_def, injective_blockDiagMatrix_mulVec_iff]
  exact forall_congr' fun k ↦ mulVec_rigidBodyMatrix_injective_iff (pts k) (c k)

/-- The `6 × 6` rigid-body Gram matrix `Kᵀ * K` associated with node positions `pts` and center
`c`. -/
def rigidGram {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  (rigidBodyMatrix pts c)ᵀ * rigidBodyMatrix pts c

/-- Unfolding equation for `rigidGram`. -/
theorem rigidGram_def {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) :
    rigidGram pts c = (rigidBodyMatrix pts c)ᵀ * rigidBodyMatrix pts c := rfl

/-- Simultaneous translation of `pts` and `c` leaves `rigidGram` invariant. -/
theorem rigidGram_translate {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    (c t : EuclideanSpace ℝ (Fin 3)) :
    rigidGram (fun i ↦ t + pts i) (t + c) = rigidGram pts c := by
  simp [rigidGram, rigidBodyMatrix_translate]

/-- `rigidGram pts c` is symmetric. -/
@[simp]
theorem transpose_rigidGram {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) :
    (rigidGram pts c)ᵀ = rigidGram pts c := by
  simp [rigidGram, Matrix.transpose_mul]

/-- `rigidGram pts c` is always positive semidefinite. -/
theorem posSemidef_rigidGram {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) :
    (rigidGram pts c).PosSemidef := by
  simpa [rigidGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (rigidBodyMatrix pts c)

/-- Under `AreNonCollinear pts`, the `6 × 6` Gram matrix `rigidGram pts c` is positive definite. -/
theorem posDef_rigidGram {m : ℕ} {pts : Fin m → EuclideanSpace ℝ (Fin 3)}
    (hpts : AreNonCollinear pts) (c : EuclideanSpace ℝ (Fin 3)) :
    (rigidGram pts c).PosDef := by
  have hinj := (mulVec_rigidBodyMatrix_injective_iff pts c).mpr hpts
  simpa [rigidGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self (rigidBodyMatrix pts c) hinj

/-- `rigidGram pts c` is positive definite if and only if `pts` is non-collinear. -/
theorem posDef_rigidGram_iff {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) :
    (rigidGram pts c).PosDef ↔ AreNonCollinear pts := by
  refine ⟨fun hpd ↦ (mulVec_rigidBodyMatrix_injective_iff pts c).mp fun U₁ U₂ hU ↦ ?_,
    fun hnc ↦ posDef_rigidGram hnc c⟩
  apply hpd.mulVec_injective
  simp [rigidGram, ← Matrix.mulVec_mulVec, hU]

/-- Under `AreNonCollinear pts`, the `6 × 6` Gram matrix `rigidGram pts c` is invertible. -/
theorem isUnit_rigidGram {m : ℕ} {pts : Fin m → EuclideanSpace ℝ (Fin 3)}
    (hpts : AreNonCollinear pts) (c : EuclideanSpace ℝ (Fin 3)) :
    IsUnit (rigidGram pts c) :=
  (posDef_rigidGram hpts c).isUnit

/-- `rigidGram pts c` is invertible if and only if `pts` is non-collinear. -/
theorem isUnit_rigidGram_iff {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) :
    IsUnit (rigidGram pts c) ↔ AreNonCollinear pts := by
  rw [← (posSemidef_rigidGram pts c).posDef_iff_isUnit, posDef_rigidGram_iff]

/-- Right inverse cancellation for `rigidGram pts c` when `AreNonCollinear pts`. -/
theorem rigidGram_mul_inv {m : ℕ} {pts : Fin m → EuclideanSpace ℝ (Fin 3)}
    (hpts : AreNonCollinear pts) (c : EuclideanSpace ℝ (Fin 3)) :
    rigidGram pts c * (rigidGram pts c)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rigidGram hpts c))

/-- Left inverse cancellation for `rigidGram pts c` when `AreNonCollinear pts`. -/
theorem inv_mul_rigidGram {m : ℕ} {pts : Fin m → EuclideanSpace ℝ (Fin 3)}
    (hpts : AreNonCollinear pts) (c : EuclideanSpace ℝ (Fin 3)) :
    (rigidGram pts c)⁻¹ * rigidGram pts c = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rigidGram hpts c))

/-- The transposed force-torque map `(rigidBodyMatrix pts c)ᵀ.mulVec` is surjective onto `ℝ⁶` if
and only if `pts` is non-collinear. -/
theorem surjective_transpose_rigidBodyMatrix_mulVec_iff {m : ℕ}
    (pts : Fin m → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3)) :
    Function.Surjective (rigidBodyMatrix pts c)ᵀ.mulVec ↔ AreNonCollinear pts := by
  constructor
  · intro hsurj
    refine (mulVec_rigidBodyMatrix_injective_iff pts c).mp fun U₁ U₂ hU ↦ ?_
    let W := U₁ - U₂
    have hKW : rigidBodyMatrix pts c *ᵥ W = 0 := by rw [Matrix.mulVec_sub, hU, sub_self]
    obtain ⟨lam, hlam⟩ := hsurj W
    have hWW : W ⬝ᵥ W = 0 := by
      calc
        W ⬝ᵥ W = ((rigidBodyMatrix pts c)ᵀ *ᵥ lam) ⬝ᵥ W := by rw [hlam]
        _ = lam ⬝ᵥ (rigidBodyMatrix pts c *ᵥ W) :=
          transpose_mulVec_dotProduct (rigidBodyMatrix pts c) lam W
        _ = 0 := by rw [hKW, dotProduct_zero]
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hWW)
  · intro hpts F
    refine ⟨rigidBodyMatrix pts c *ᵥ ((rigidGram pts c)⁻¹ *ᵥ F), ?_⟩
    rw [Matrix.mulVec_mulVec, ← rigidGram_def, Matrix.mulVec_mulVec, rigidGram_mul_inv hpts c,
      Matrix.one_mulVec]

/-- The multi-body force-torque extraction map `(multiRigidBodyMatrix pts c)ᵀ.mulVec` is surjective
onto `ℝ^{6P}` if and only if every body's node configuration `pts k` is non-collinear. -/
theorem surjective_transpose_multiRigidBodyMatrix_mulVec_iff {P m : ℕ}
    (pts : Fin P → Fin m → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    Function.Surjective (multiRigidBodyMatrix pts c)ᵀ.mulVec ↔
      ∀ k : Fin P, AreNonCollinear (pts k) := by
  rw [transpose_multiRigidBodyMatrix, surjective_blockDiagMatrix_mulVec_iff]
  exact forall_congr' fun k ↦ surjective_transpose_rigidBodyMatrix_mulVec_iff (pts k) (c k)

/-- Canonical three-point unit-sphere triad `(!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1])` witnessing
inhabitedness of `AreNonCollinear` in `ℝ³`. -/
def stdSphereTriad : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]

/-- Every node of `stdSphereTriad` lies on the unit sphere in `ℝ³`. -/
theorem norm_stdSphereTriad (i : Fin 3) : ‖stdSphereTriad i‖ = 1 := by
  fin_cases i <;> simp [stdSphereTriad, EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- The canonical unit-sphere triad `stdSphereTriad` is non-collinear. -/
theorem areNonCollinear_stdSphereTriad : AreNonCollinear stdSphereTriad := by
  refine ⟨0, 1, 2, fun h ↦ ?_⟩
  have h0 : ((stdSphereTriad 1 - stdSphereTriad 0).ofLp ⨯₃
      (stdSphereTriad 2 - stdSphereTriad 0).ofLp) 0 = 0 := congr_fun h 0
  norm_num [stdSphereTriad, cross_apply] at h0

/-- For every reference center `c`, the `6 × 6` Gram matrix of `stdSphereTriad` is positive
definite. -/
theorem posDef_rigidGram_stdSphereTriad (c : EuclideanSpace ℝ (Fin 3)) :
    (rigidGram stdSphereTriad c).PosDef :=
  posDef_rigidGram areNonCollinear_stdSphereTriad c

end Papers.arxiv_2409_04215
