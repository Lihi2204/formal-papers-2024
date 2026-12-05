module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Gabriele Gradoni, Bruno
   Clerckx, "Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided MIMO Systems",
   arXiv:2411.06309 (v1), https://arxiv.org/abs/2411.06309v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Block Matrix Helpers, Descending Products, and Block Lower-Bidiagonal Inversion

This module formalizes the block-matrix indexing infrastructure, descending ordered matrix products,
and Proposition 1 of Nerini–Gradoni–Clerckx (`arXiv:2411.06309v1`), giving the exact closed-form
inverse of a square block lower-bidiagonal matrix under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_06309.blockEntry`, `Papers.arxiv_2411_06309.ofBlockMatrix`,
  `Papers.arxiv_2411_06309.colBlock`, `Papers.arxiv_2411_06309.rowBlock`: product-indexed block
  submatrix extraction and block-matrix assembly.
* `Papers.arxiv_2411_06309.descProd`: descending ordered monoid product
  `f (lo + count - 1) * ... * f lo`.
* `Papers.arxiv_2411_06309.blockLowerBidiag`, `Papers.arxiv_2411_06309.blockLowerBidiagInv`:
  square block lower-bidiagonal matrix `M` and its explicit lower-triangular block inverse `N`.
* `Papers.arxiv_2411_06309.blockLowerBidiag_mul_inv`,
  `Papers.arxiv_2411_06309.blockLowerBidiag_isUnit_and_inv`: Proposition 1, proving `M * N = 1`,
  `IsUnit M`, and `M⁻¹ = N` whenever all diagonal blocks are invertible.

## Source correspondence

* `main.tex`: `\label{pro}`, `\label{eq:pro2}`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

namespace Papers.arxiv_2411_06309

open scoped Matrix BigOperators

/-! ### Square Matrix Unit Helpers -/

section MatrixUnitHelpers

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

private lemma isUnit_det_of_mul_eq_one {M N : Matrix n n R} (hR : M * N = 1) :
    IsUnit M.det := by
  have hdet : M.det * N.det = 1 := by rw [← Matrix.det_mul, hR, Matrix.det_one]
  exact ⟨⟨M.det, N.det, hdet, by rw [mul_comm, hdet]⟩, rfl⟩

private lemma matrix_mul_inv_of_isUnit {M : Matrix n n R} (hM : IsUnit M) : M * M⁻¹ = 1 := by
  rcases hM with ⟨u, rfl⟩
  exact Matrix.mul_nonsing_inv u.val (isUnit_det_of_mul_eq_one (Units.mul_inv u))

private lemma matrix_isUnit_and_inv_of_mul_eq_one {M N : Matrix n n R} (hR : M * N = 1) :
    IsUnit M ∧ N * M = 1 ∧ M⁻¹ = N := by
  have hLinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_det_of_mul_eq_one hR)
  have hMinv : M⁻¹ = N := by
    calc
      M⁻¹ = M⁻¹ * 1 := (Matrix.mul_one M⁻¹).symm
      _ = M⁻¹ * (M * N) := by rw [hR]
      _ = (M⁻¹ * M) * N := (Matrix.mul_assoc M⁻¹ M N).symm
      _ = 1 * N := by rw [hLinv]
      _ = N := Matrix.one_mul N
  have hL : N * M = 1 := by rw [← hMinv, hLinv]
  exact ⟨⟨⟨M, N, hR, hL⟩, rfl⟩, hL, hMinv⟩

end MatrixUnitHelpers

/-! ### Block Matrix Indexing Helpers -/

section BlockHelpers

variable {m n p o R : Type*}

/-- Extract the `(i, j)`-th `m × n` block of a block matrix indexed on `(m × o) × (n × o)`. -/
def blockEntry (M : Matrix (m × o) (n × o) R) (i j : o) : Matrix m n R :=
  M.submatrix (fun r ↦ (r, i)) (fun c ↦ (c, j))

lemma blockEntry_def (M : Matrix (m × o) (n × o) R) (i j : o) :
    blockEntry M i j = M.submatrix (fun r ↦ (r, i)) (fun c ↦ (c, j)) := by
  rfl

@[simp]
lemma blockEntry_apply (M : Matrix (m × o) (n × o) R) (i j : o) (r : m) (c : n) :
    blockEntry M i j r c = M (r, i) (c, j) := by
  rfl

@[simp]
lemma blockEntry_add [Add R] (M N : Matrix (m × o) (n × o) R) (i j : o) :
    blockEntry (M + N) i j = blockEntry M i j + blockEntry N i j := by
  ext r c; simp

@[simp]
lemma blockEntry_sub [Sub R] (M N : Matrix (m × o) (n × o) R) (i j : o) :
    blockEntry (M - N) i j = blockEntry M i j - blockEntry N i j := by
  ext r c; simp

@[simp]
lemma blockEntry_smul {S : Type*} [SMul S R] (a : S) (M : Matrix (m × o) (n × o) R) (i j : o) :
    blockEntry (a • M) i j = a • blockEntry M i j := by
  ext r c; simp

@[simp]
lemma blockEntry_zero [Zero R] (i j : o) :
    blockEntry (0 : Matrix (m × o) (n × o) R) i j = 0 := by
  ext r c; simp

lemma blockEntry_one [DecidableEq m] [DecidableEq o] [Zero R] [One R] (i j : o) :
    blockEntry (1 : Matrix (m × o) (m × o) R) i j = if i = j then 1 else 0 := by
  ext r c
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

lemma blockEntry_blockDiagonal [DecidableEq o] [Zero R] (D : o → Matrix m n R) (i j : o) :
    blockEntry (Matrix.blockDiagonal D) i j = if i = j then D i else 0 := by
  ext r c
  by_cases hij : i = j <;> simp [hij, Matrix.blockDiagonal_apply]

/-- Construct a block matrix on `(m × o) × (n × o)` from a block function `o → o → Matrix m n R`. -/
def ofBlockMatrix (B : o → o → Matrix m n R) : Matrix (m × o) (n × o) R :=
  Matrix.of fun (r, i) (c, j) ↦ B i j r c

lemma ofBlockMatrix_def (B : o → o → Matrix m n R) :
    ofBlockMatrix B = Matrix.of fun (r, i) (c, j) ↦ B i j r c := by
  rfl

@[simp]
lemma ofBlockMatrix_apply (B : o → o → Matrix m n R) (r : m) (i : o) (c : n) (j : o) :
    ofBlockMatrix B (r, i) (c, j) = B i j r c := by
  rfl

@[simp]
lemma blockEntry_ofBlockMatrix (B : o → o → Matrix m n R) (i j : o) :
    blockEntry (ofBlockMatrix B) i j = B i j := by
  ext r c; simp

/-- Block multiplication formula `(M * N)_{i,j} = ∑ k, M_{i,k} * N_{k,j}`. -/
lemma blockEntry_mul [Fintype n] [Fintype o] [NonUnitalNonAssocSemiring R]
    (M : Matrix (m × o) (n × o) R) (N : Matrix (n × o) (p × o) R) (i j : o) :
    blockEntry (M * N) i j = ∑ k : o, blockEntry M i k * blockEntry N k j := by
  ext r c
  simp only [blockEntry_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- Stack `o` blocks vertically into a block-column matrix of shape `(m × o) × n`. -/
def colBlock (B : o → Matrix m n R) : Matrix (m × o) n R :=
  Matrix.of fun (r, i) c ↦ B i r c

lemma colBlock_def (B : o → Matrix m n R) :
    colBlock B = Matrix.of fun (r, i) c ↦ B i r c := by
  rfl

@[simp]
lemma colBlock_apply (B : o → Matrix m n R) (r : m) (i : o) (c : n) :
    colBlock B (r, i) c = B i r c := by
  rfl

/-- Stack `o` blocks horizontally into a block-row matrix of shape `m × (n × o)`. -/
def rowBlock (B : o → Matrix m n R) : Matrix m (n × o) R :=
  Matrix.of fun r (c, j) ↦ B j r c

lemma rowBlock_def (B : o → Matrix m n R) :
    rowBlock B = Matrix.of fun r (c, j) ↦ B j r c := by
  rfl

@[simp]
lemma rowBlock_apply (B : o → Matrix m n R) (r : m) (c : n) (j : o) :
    rowBlock B r (c, j) = B j r c := by
  rfl

@[simp]
lemma rowBlock_smul {S : Type*} [SMul S R] (a : S) (B : o → Matrix m n R) :
    rowBlock (fun k ↦ a • B k) = a • rowBlock B := by
  ext r ⟨c, j⟩; simp

@[simp]
lemma colBlock_smul {S : Type*} [SMul S R] (a : S) (B : o → Matrix m n R) :
    colBlock (fun k ↦ a • B k) = a • colBlock B := by
  ext ⟨r, i⟩ c; simp

/-- Product of a block-row matrix and a block-column matrix. -/
lemma rowBlock_mul_colBlock [Fintype n] [Fintype o] [NonUnitalNonAssocSemiring R]
    (A : o → Matrix m n R) (B : o → Matrix n p R) :
    rowBlock A * colBlock B = ∑ k : o, A k * B k := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.sum_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- Quadratic/bilinear block expansion
`rowBlock A * M * colBlock B = ∑ i, ∑ j, A i * M_{i,j} * B j`. -/
lemma rowBlock_mul_matrix_mul_colBlock [Fintype n] [Fintype p] [Fintype o] [Semiring R]
    {q : Type*} (A : o → Matrix m n R) (M : Matrix (n × o) (p × o) R) (B : o → Matrix p q R) :
    rowBlock A * M * colBlock B = ∑ i : o, ∑ j : o, A i * blockEntry M i j * B j := by
  have hM : rowBlock A * M = rowBlock (fun j ↦ ∑ i : o, A i * blockEntry M i j) := by
    ext r ⟨c, j⟩
    simp only [rowBlock_apply, Matrix.mul_apply, Matrix.sum_apply, blockEntry_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [rowBlock_apply]
  rw [hM, rowBlock_mul_colBlock]
  have hdist : (∑ j : o, (∑ i : o, A i * blockEntry M i j) * B j) =
      ∑ j : o, ∑ i : o, A i * blockEntry M i j * B j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext r c
    simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hdist, Finset.sum_comm]

end BlockHelpers

/-! ### Descending Ordered Product -/

section DescProd

/-- Descending ordered product `f (lo + count - 1) * ... * f lo`, with empty product `1`. -/
def descProd {M : Type*} [Monoid M] (f : ℕ → M) (lo count : ℕ) : M :=
  ((List.range count).map (fun t ↦ f (lo + count - 1 - t))).prod

lemma descProd_def {M : Type*} [Monoid M] (f : ℕ → M) (lo count : ℕ) :
    descProd f lo count = ((List.range count).map (fun t ↦ f (lo + count - 1 - t))).prod := by
  rfl

@[simp]
lemma descProd_zero {M : Type*} [Monoid M] (f : ℕ → M) (lo : ℕ) :
    descProd f lo 0 = 1 := by
  simp [descProd]

@[simp]
lemma descProd_one {M : Type*} [Monoid M] (f : ℕ → M) (lo : ℕ) :
    descProd f lo 1 = f lo := by
  simp [descProd]

/-- Peel off the highest-index factor on the left of `descProd`. -/
lemma descProd_succ_left {M : Type*} [Monoid M] (f : ℕ → M) (lo count : ℕ) :
    descProd f lo (count + 1) = f (lo + count) * descProd f lo count := by
  have hmap :
      ((List.range (count + 1)).map (fun t ↦ f (lo + (count + 1) - 1 - t))) =
        f (lo + count) :: (List.range count).map (fun t ↦ f (lo + count - 1 - t)) := by
    rw [List.range_succ_eq_map, List.map_cons]
    refine congrArg₂ List.cons (by simp) ?_
    rw [List.map_map]
    refine List.map_congr_left fun t _ ↦ ?_
    simp only [Function.comp_apply]
    congr 1
    omega
  unfold descProd
  rw [hmap, List.prod_cons]

/-- Peel off the lowest-index factor on the right of `descProd`. -/
lemma descProd_succ_right {M : Type*} [Monoid M] (f : ℕ → M) (lo count : ℕ) :
    descProd f lo (count + 1) = descProd f (lo + 1) count * f lo := by
  unfold descProd
  rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
  have hsub : lo + (count + 1) - 1 - count = lo := by omega
  rw [hsub]
  congr 2
  refine List.map_congr_left fun t ht ↦ ?_
  have htlt : t < count := List.mem_range.mp ht
  congr 1
  omega

/-- Split a descending product of length `a + b` into an upper segment and a lower segment. -/
lemma descProd_add {M : Type*} [Monoid M] (f : ℕ → M) (lo a b : ℕ) :
    descProd f lo (a + b) = descProd f (lo + b) a * descProd f lo b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, descProd_succ_left, descProd_succ_left, ih, mul_assoc]
    congr 2
    omega

/-- Congruence for `descProd` on the active index interval `[lo, lo + count)`. -/
lemma descProd_congr {M : Type*} [Monoid M] {f g : ℕ → M} {lo count : ℕ}
    (h : ∀ k, lo ≤ k → k < lo + count → f k = g k) :
    descProd f lo count = descProd g lo count := by
  unfold descProd
  congr 1
  refine List.map_congr_left fun t ht ↦ ?_
  have htlt : t < count := List.mem_range.mp ht
  exact h _ (by omega) (by omega)

/-- Reassociation shift `A (lo + count) * ∏ (B k * A k) = (∏ (A (k + 1) * B k)) * A lo`. -/
lemma mul_descProd_shift {M : Type*} [Monoid M] (A B : ℕ → M) (lo count : ℕ) :
    A (lo + count) * descProd (fun k ↦ B k * A k) lo count =
      descProd (fun k ↦ A (k + 1) * B k) lo count * A lo := by
  induction count generalizing lo with
  | zero => simp
  | succ count ih =>
    calc
      A (lo + (count + 1)) * descProd (fun k ↦ B k * A k) lo (count + 1)
          = (A (lo + count + 1) * B (lo + count)) *
              (A (lo + count) * descProd (fun k ↦ B k * A k) lo count) := by
            rw [descProd_succ_left, ← Nat.add_assoc]
            simp only [mul_assoc]
      _ = (A (lo + count + 1) * B (lo + count)) *
            (descProd (fun k ↦ A (k + 1) * B k) lo count * A lo) := by
            rw [ih lo]
      _ = descProd (fun k ↦ A (k + 1) * B k) lo (count + 1) * A lo := by
            rw [descProd_succ_left]
            simp only [mul_assoc]

end DescProd

/-! ### Proposition 1: Block Lower-Bidiagonal Matrix Inverse -/

section Proposition1

variable {α R : Type*}

/-- Square block lower-bidiagonal matrix `M` with diagonal blocks `D ℓ` (`ℓ : Fin L`) and
subdiagonal blocks `S k` (`k : Fin (L - 1)`, positioned at block row `k + 1` and column `k`). -/
def blockLowerBidiag [Zero R] {L : ℕ} (D : Fin L → Matrix α α R)
    (S : Fin (L - 1) → Matrix α α R) : Matrix (α × Fin L) (α × Fin L) R :=
  ofBlockMatrix fun i j ↦
    if i = j then D i
    else if h : i.1 = j.1 + 1 then S ⟨j.1, by omega⟩
    else 0

lemma blockLowerBidiag_def [Zero R] {L : ℕ} (D : Fin L → Matrix α α R)
    (S : Fin (L - 1) → Matrix α α R) :
    blockLowerBidiag D S = ofBlockMatrix fun i j ↦
      if i = j then D i
      else if h : i.1 = j.1 + 1 then S ⟨j.1, by omega⟩
      else 0 := by
  rfl

@[simp]
lemma blockEntry_blockLowerBidiag_self [Zero R] {L : ℕ} (D : Fin L → Matrix α α R)
    (S : Fin (L - 1) → Matrix α α R) (i : Fin L) :
    blockEntry (blockLowerBidiag D S) i i = D i := by
  simp [blockLowerBidiag]

@[simp]
lemma blockEntry_blockLowerBidiag_subdiag [Zero R] {L : ℕ} (D : Fin L → Matrix α α R)
    (S : Fin (L - 1) → Matrix α α R) {i j : Fin L} (hij : i.1 = j.1 + 1) :
    blockEntry (blockLowerBidiag D S) i j = S ⟨j.1, by omega⟩ := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  simp [blockLowerBidiag, hne, hij]

@[simp]
lemma blockEntry_blockLowerBidiag_of_ne [Zero R] {L : ℕ} (D : Fin L → Matrix α α R)
    (S : Fin (L - 1) → Matrix α α R) {i j : Fin L} (h1 : i ≠ j) (h2 : i.1 ≠ j.1 + 1) :
    blockEntry (blockLowerBidiag D S) i j = 0 := by
  simp [blockLowerBidiag, h1, h2]

/-- Adding a block-diagonal matrix `Matrix.blockDiagonal Z_I` to `blockLowerBidiag D S` shifts
the diagonal blocks to `fun ℓ ↦ Z_I ℓ + D ℓ`. -/
@[simp]
lemma blockDiagonal_add_blockLowerBidiag [AddZeroClass R] {L : ℕ}
    (Z_I D : Fin L → Matrix α α R) (S : Fin (L - 1) → Matrix α α R) :
    Matrix.blockDiagonal Z_I + blockLowerBidiag D S =
      blockLowerBidiag (fun ℓ ↦ Z_I ℓ + D ℓ) S := by
  ext ⟨r, i⟩ ⟨c, j⟩
  by_cases hij : i = j
  · subst hij
    simp [blockLowerBidiag, Matrix.blockDiagonal_apply]
  · by_cases hsub : i.1 = j.1 + 1 <;>
      simp [blockLowerBidiag, hij, hsub, Matrix.blockDiagonal_apply]

/-- Explicit `(i, j)` block of the inverse of `blockLowerBidiag D S`: zero above the diagonal,
`Dinv i` on the diagonal, and `(-1)^{i-j} Dinv i ∏_{k=i-1}^{j} (S_{k+1,k} Dinv k)` below the
diagonal. -/
def blockLowerBidiagInvBlock [Fintype α] [DecidableEq α] [CommRing R] {L : ℕ}
    (Dinv : Fin L → Matrix α α R) (S : Fin (L - 1) → Matrix α α R) (i j : Fin L) :
    Matrix α α R :=
  if i < j then 0
  else if i = j then Dinv i
  else
    ((-1 : R) ^ (i.1 - j.1)) •
      (Dinv i * descProd (fun k ↦ if hk : k < L - 1 then
        S ⟨k, hk⟩ * Dinv ⟨k, by omega⟩ else 1) j.1 (i.1 - j.1))

/-- Explicit inverse block matrix `N` for `blockLowerBidiag D S`. -/
def blockLowerBidiagInv [Fintype α] [DecidableEq α] [CommRing R] {L : ℕ}
    (Dinv : Fin L → Matrix α α R) (S : Fin (L - 1) → Matrix α α R) :
    Matrix (α × Fin L) (α × Fin L) R :=
  ofBlockMatrix (blockLowerBidiagInvBlock Dinv S)

lemma blockLowerBidiagInv_def [Fintype α] [DecidableEq α] [CommRing R] {L : ℕ}
    (Dinv : Fin L → Matrix α α R) (S : Fin (L - 1) → Matrix α α R) :
    blockLowerBidiagInv Dinv S = ofBlockMatrix (blockLowerBidiagInvBlock Dinv S) := by
  rfl

@[simp]
lemma blockEntry_blockLowerBidiagInv [Fintype α] [DecidableEq α] [CommRing R] {L : ℕ}
    (Dinv : Fin L → Matrix α α R) (S : Fin (L - 1) → Matrix α α R) (i j : Fin L) :
    blockEntry (blockLowerBidiagInv Dinv S) i j = blockLowerBidiagInvBlock Dinv S i j := by
  simp [blockLowerBidiagInv]

lemma blockLowerBidiagInvBlock_lt [Fintype α] [DecidableEq α] [CommRing R] {L : ℕ}
    (Dinv : Fin L → Matrix α α R) (S : Fin (L - 1) → Matrix α α R) {i j : Fin L} (hij : i < j) :
    blockLowerBidiagInvBlock Dinv S i j = 0 := by
  simp [blockLowerBidiagInvBlock, hij]

@[simp]
lemma blockLowerBidiagInvBlock_self [Fintype α] [DecidableEq α] [CommRing R] {L : ℕ}
    (Dinv : Fin L → Matrix α α R) (S : Fin (L - 1) → Matrix α α R) (i : Fin L) :
    blockLowerBidiagInvBlock Dinv S i i = Dinv i := by
  simp [blockLowerBidiagInvBlock]

lemma blockLowerBidiagInvBlock_gt [Fintype α] [DecidableEq α] [CommRing R] {L : ℕ}
    (Dinv : Fin L → Matrix α α R) (S : Fin (L - 1) → Matrix α α R) {i j : Fin L} (hij : j < i) :
    blockLowerBidiagInvBlock Dinv S i j =
      ((-1 : R) ^ (i.1 - j.1)) •
        (Dinv i * descProd (fun k ↦ if hk : k < L - 1 then
          S ⟨k, hk⟩ * Dinv ⟨k, by omega⟩ else 1) j.1 (i.1 - j.1)) := by
  have h1 : ¬ i < j := not_lt.mpr (le_of_lt hij)
  have h2 : i ≠ j := ne_of_gt hij
  simp [blockLowerBidiagInvBlock, h1, h2]

/-- Subdiagonal recurrence `N_{i,j} = - D_i⁻¹ S_{i,i-1} N_{i-1,j}` for `j < i`. -/
lemma blockLowerBidiagInvBlock_recurrence [Fintype α] [DecidableEq α] [CommRing R] {L : ℕ}
    (Dinv : Fin L → Matrix α α R) (S : Fin (L - 1) → Matrix α α R) {i j : Fin L} (hij : j < i) :
    blockLowerBidiagInvBlock Dinv S i j =
      -(Dinv i * S ⟨i.1 - 1, by omega⟩ *
        blockLowerBidiagInvBlock Dinv S ⟨i.1 - 1, by omega⟩ j) := by
  let i' : Fin L := ⟨i.1 - 1, by omega⟩
  have hdif : i.1 - j.1 = (i'.1 - j.1) + 1 := by simp [i']; omega
  have hki' : i'.1 < L - 1 := by simp [i']; omega
  have hji'_le : j ≤ i' := Fin.le_def.mpr (by simp [i']; omega)
  rw [blockLowerBidiagInvBlock_gt Dinv S hij, hdif, descProd_succ_left]
  have hloc : j.1 + (i'.1 - j.1) = i'.1 := by omega
  rw [hloc]
  simp only [hki', ↓reduceDIte]
  by_cases heq : i' = j
  · have hdif0 : i'.1 - j.1 = 0 := by
      have hv : i'.1 = j.1 := congrArg Fin.val heq
      omega
    have hblk : blockLowerBidiagInvBlock Dinv S ⟨i.1 - 1, by omega⟩ j = Dinv j := by
      change blockLowerBidiagInvBlock Dinv S i' j = Dinv j
      rw [heq, blockLowerBidiagInvBlock_self]
    have hDinv : Dinv ⟨i'.1, by omega⟩ = Dinv j := congrArg Dinv heq
    rw [hdif0, hblk, hDinv]
    simp only [zero_add, pow_one, descProd_zero, Matrix.mul_one, neg_one_smul,
      Matrix.mul_assoc, i']
  · have hjlt : j < i' := lt_of_le_of_ne hji'_le (Ne.symm heq)
    rw [blockLowerBidiagInvBlock_gt Dinv S hjlt, pow_succ', neg_one_mul, neg_smul,
      Matrix.mul_smul, neg_inj]
    congr 1
    have hFin : (⟨i'.1, by omega⟩ : Fin L) = i' := rfl
    simp only [hFin, Matrix.mul_assoc, i']

/-- If every diagonal block `D i` of a block lower-bidiagonal matrix `M = blockLowerBidiag D S`
satisfies `D i * Dinv i = 1`, then `M * blockLowerBidiagInv Dinv S = 1`. -/
theorem blockLowerBidiag_mul_inv [Fintype α] [DecidableEq α] [CommRing R] {L : ℕ}
    (D Dinv : Fin L → Matrix α α R) (S : Fin (L - 1) → Matrix α α R)
    (hD : ∀ i, D i * Dinv i = 1) :
    blockLowerBidiag D S * blockLowerBidiagInv Dinv S = 1 := by
  ext ⟨r, i⟩ ⟨c, j⟩
  change blockEntry (blockLowerBidiag D S * blockLowerBidiagInv Dinv S) i j r c =
    blockEntry (1 : Matrix (α × Fin L) (α × Fin L) R) i j r c
  rw [blockEntry_mul, blockEntry_one]
  suffices hblock :
      ∑ k : Fin L, blockEntry (blockLowerBidiag D S) i k *
        blockEntry (blockLowerBidiagInv Dinv S) k j = if i = j then 1 else 0 by
    rw [hblock]
  by_cases hi0 : i.1 = 0
  · have hsum : ∑ k : Fin L, blockEntry (blockLowerBidiag D S) i k *
        blockEntry (blockLowerBidiagInv Dinv S) k j =
        D i * blockLowerBidiagInvBlock Dinv S i j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have hne : i ≠ k := hki.symm
        have hne2 : i.1 ≠ k.1 + 1 := by omega
        simp [hne, hne2]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hne : i ≠ j := ne_of_lt hij
      simp [hne, blockLowerBidiagInvBlock_lt Dinv S hij]
    · simp [hD i]
    · exfalso; omega
  · let i' : Fin L := ⟨i.1 - 1, by omega⟩
    have hi'ne : i' ≠ i := fun h ↦ by
      have : i'.1 = i.1 := congrArg Fin.val h
      simp [i'] at this; omega
    have hi'sub : i.1 = i'.1 + 1 := by simp [i']; omega
    have hsum : ∑ k : Fin L, blockEntry (blockLowerBidiag D S) i k *
        blockEntry (blockLowerBidiagInv Dinv S) k j =
        S ⟨i'.1, by omega⟩ * blockLowerBidiagInvBlock Dinv S i' j +
          D i * blockLowerBidiagInvBlock Dinv S i j := by
      have hpair : ∑ k : Fin L, blockEntry (blockLowerBidiag D S) i k *
          blockEntry (blockLowerBidiagInv Dinv S) k j =
          blockEntry (blockLowerBidiag D S) i i' *
            blockEntry (blockLowerBidiagInv Dinv S) i' j +
          blockEntry (blockLowerBidiag D S) i i *
            blockEntry (blockLowerBidiagInv Dinv S) i j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i')]
        rw [← Finset.add_sum_erase (Finset.univ.erase i') _
          (Finset.mem_erase.mpr ⟨hi'ne.symm, Finset.mem_univ i⟩)]
        have hzero : ∑ k ∈ (Finset.univ.erase i').erase i,
            blockEntry (blockLowerBidiag D S) i k *
              blockEntry (blockLowerBidiagInv Dinv S) k j = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk1 : k ≠ i := (Finset.mem_erase.mp hk).1
          have hk2 : k ≠ i' := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hne1 : i ≠ k := hk1.symm
          have hne2 : i.1 ≠ k.1 + 1 := by
            intro h
            apply hk2
            ext; omega
          simp [hne1, hne2]
        rw [hzero, add_zero]
      rw [hpair, blockEntry_blockLowerBidiag_subdiag D S hi'sub,
        blockEntry_blockLowerBidiag_self D S i,
        blockEntry_blockLowerBidiagInv, blockEntry_blockLowerBidiagInv]
    rw [hsum]
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hi'j : i' < j := lt_of_le_of_lt (Fin.le_def.mpr (by simp [i'])) hij
      have hne : i ≠ j := ne_of_lt hij
      simp [hne, blockLowerBidiagInvBlock_lt Dinv S hi'j,
        blockLowerBidiagInvBlock_lt Dinv S hij]
    · have hi'i : i' < i := Fin.lt_def.mpr (by simp [i']; omega)
      simp [blockLowerBidiagInvBlock_lt Dinv S hi'i, hD i]
    · have hne : i ≠ j := ne_of_gt hij
      rw [blockLowerBidiagInvBlock_recurrence Dinv S hij]
      have hassoc : D i * -(Dinv i * S ⟨i.1 - 1, by omega⟩ *
          blockLowerBidiagInvBlock Dinv S ⟨i.1 - 1, by omega⟩ j) =
          -((D i * Dinv i) * S ⟨i'.1, by omega⟩ * blockLowerBidiagInvBlock Dinv S i' j) := by
        simp [Matrix.mul_assoc, i']
      rw [hassoc, hD i, one_mul, add_neg_cancel]
      simp [hne]

/-- Two-sided inverse identity and unit certificate for `blockLowerBidiag D S` when each diagonal
block `D i` is invertible (`IsUnit (D i)`). -/
theorem blockLowerBidiag_isUnit_and_inv [Fintype α] [DecidableEq α] [CommRing R] {L : ℕ}
    (D : Fin L → Matrix α α R) (S : Fin (L - 1) → Matrix α α R) (hD : ∀ i, IsUnit (D i)) :
    IsUnit (blockLowerBidiag D S) ∧
      blockLowerBidiagInv (fun i ↦ (D i)⁻¹) S * blockLowerBidiag D S = 1 ∧
      (blockLowerBidiag D S)⁻¹ = blockLowerBidiagInv (fun i ↦ (D i)⁻¹) S := by
  have hmul : ∀ i, D i * (D i)⁻¹ = 1 := fun i ↦ matrix_mul_inv_of_isUnit (hD i)
  have hR : blockLowerBidiag D S * blockLowerBidiagInv (fun i ↦ (D i)⁻¹) S = 1 :=
    blockLowerBidiag_mul_inv D (fun i ↦ (D i)⁻¹) S hmul
  exact matrix_isUnit_and_inv_of_mul_eq_one hR

end Proposition1

end Papers.arxiv_2411_06309
