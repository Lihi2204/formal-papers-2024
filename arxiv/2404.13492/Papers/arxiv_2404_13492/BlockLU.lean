module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Wang, Shi-Hao Li, Kang-Ya Lu,
   Jian-Qing Sun, "Discrete non-commutative hungry Toda lattice and its application in matrix
   computation", arXiv:2404.13492, https://arxiv.org/abs/2404.13492. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.13492/README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2404_13492.FiniteToda
public import TauCeti.LinearAlgebra.Matrix.LDU

/-!
# Block `LU` Factorization, Partial-Pivot Uniqueness, and Continuity Near Identity

This module connects the row-major block-flattening equivalence `blockToFlatAlgEquiv` of
`arXiv:2404.13492v1` with the canonical `Matrix.BlockTriangular` and `Matrix.BlockUnitriangular`
predicates from `TauCeti.LinearAlgebra.Matrix.LDU`. It establishes:

* block triangularity, block unitriangularity, determinant, and characteristic-polynomial
  factorizations of flattened `n × n` matrices of `p × p` blocks, specialized to the truncated
  hungry Toda-II operators `finiteTodaR`, `finiteTodaQ`, `finiteTodaL`, `finiteTodaLProd`, and
  `finiteTodaP`;
* existence of block `LU` decompositions under unit leading principal block minors
  (`HasUnitLeadingBlockMinors`);
* uniqueness of block `LU` factors under invertibility of only the first `n - 1` diagonal `p × p`
  blocks (allowing a possibly singular final diagonal block);
* topological existence and convergence to `1` of block `LU` factors for perturbations `1 + G α`
  with `G α → 0` over any `RCLike` scalar field `𝕜`.

## Main declarations

* `blockRowIndex`: maps a flattened index `r : Fin (n * p)` to its `Fin n` block-row coordinate.
* `blockTriangular_blockToFlatAlgEquiv_iff`, `blockUnitriangular_toDual_blockToFlatAlgEquiv_iff`:
  exact characterizations of block upper triangularity and unit block lower triangularity under
  `blockToFlatAlgEquiv`.
* `det_blockToFlatAlgEquiv_of_blockTriangular`,
  `charpoly_blockToFlatAlgEquiv_of_blockTriangular`: product formulas for the determinant and
  characteristic polynomial of flattened block upper triangular matrices.
* `leadingBlockSubmatrix`, `HasUnitLeadingBlockMinors`,
  `exists_blockLU_of_hasUnitLeadingBlockMinors`,
  `exists_blockLU_isUnit_of_hasUnitLeadingBlockMinors`: leading `k * p × k * p` principal block
  submatrices (`1 ≤ k < n`) and resulting block `LU` factorizations.
* `eq_of_blockLU_eq_of_isUnit_init_diagBlocks`: uniqueness of `L` and `U` in `L₁ * U₁ = L₂ * U₂`
  whenever the first `n - 1` diagonal `p × p` blocks of `U₁` are units.
* `exists_tendsto_blockLU_one_add`: existence of unit block lower and block upper triangular
  factor sequences `LG, UG → 1` eventually factoring `1 + G α` when `G α → 0`.

## Source correspondence

* Section 4.2, eq. `\eqref{lnrn}` and proofs of `\label{th.1}` and `\label{th.2}`:
  `blockTriangular_blockToFlatAlgEquiv_finiteTodaR`,
  `blockTriangular_blockToFlatAlgEquiv_finiteTodaQ`,
  `blockUnitriangular_blockToFlatAlgEquiv_finiteTodaL`,
  `blockUnitriangular_blockToFlatAlgEquiv_finiteTodaLProd`,
  `blockUnitriangular_blockToFlatAlgEquiv_finiteTodaP`,
  `HasUnitLeadingBlockMinors`, `exists_blockLU_of_hasUnitLeadingBlockMinors`,
  `exists_blockLU_isUnit_of_hasUnitLeadingBlockMinors`,
  `eq_of_blockLU_eq_of_isUnit_init_diagBlocks`,
  `exists_tendsto_blockLU_one_add`.
-/

public section

namespace Papers.arxiv_2404_13492

open Matrix Filter Topology OrderDual

/-! ### Block-row ranking on `Fin (n * p)` -/

section BlockRowIndex

/-- Maps a flattened row or column index `r : Fin (n * p)` to its `Fin n` block coordinate via
`finProdFinEquiv.symm`. -/
def blockRowIndex (n p : ℕ) (r : Fin (n * p)) : Fin n :=
  (finProdFinEquiv.symm r).1

/-- Definitional unfolding of `blockRowIndex`. -/
theorem blockRowIndex_def (n p : ℕ) (r : Fin (n * p)) :
    blockRowIndex n p r = (finProdFinEquiv.symm r).1 := by rfl

@[simp, grind =]
theorem blockRowIndex_finProdFinEquiv (n p : ℕ) (i : Fin n) (a : Fin p) :
    blockRowIndex n p (finProdFinEquiv (i, a)) = i := by
  simp [blockRowIndex_def]

/-- The natural-number value of `blockRowIndex n p r` is `r.val / p`. -/
theorem val_blockRowIndex (n p : ℕ) (r : Fin (n * p)) :
    (blockRowIndex n p r).val = r.val / p := by rfl

/-- The block-row index map `blockRowIndex n p` is monotone with respect to the standard order on
`Fin (n * p)`. -/
theorem monotone_blockRowIndex (n p : ℕ) : Monotone (blockRowIndex n p) := by
  intro r s hrs
  exact Nat.div_le_div_right hrs

/-- Strict inequality on `blockRowIndex n p` implies strict inequality on `Fin (n * p)`. -/
theorem lt_of_blockRowIndex_lt {n p : ℕ} {r s : Fin (n * p)}
    (h : blockRowIndex n p r < blockRowIndex n p s) : r < s :=
  (monotone_blockRowIndex n p).reflect_lt h

/-- A flattened index `r : Fin (n * p)` lies in a block strictly before `k` if and only if
`r.val < k * p`. -/
theorem blockRowIndex_lt_iff_val_lt_mul {n p : ℕ} (r : Fin (n * p)) (k : ℕ) :
    (blockRowIndex n p r).val < k ↔ r.val < k * p := by
  have hp : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦ by
    subst hp0
    exact Nat.not_lt_zero _ r.isLt
  rw [val_blockRowIndex, Nat.div_lt_iff_lt_mul hp]

end BlockRowIndex

/-! ### Bridging `blockToFlatAlgEquiv` with `BlockTriangular` and `BlockUnitriangular` -/

section BlockToFlatTriangular

/-- A flattened `n × n` matrix of `p × p` blocks is `BlockTriangular` for `blockRowIndex n p` if
and only if all strict lower-triangular blocks `M i j` (`j < i`) vanish. -/
theorem blockTriangular_blockToFlatAlgEquiv_iff {n p : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    (M : Matrix (Fin n) (Fin n) (Matrix (Fin p) (Fin p) 𝕜)) :
    (blockToFlatAlgEquiv n p 𝕜 M).BlockTriangular (blockRowIndex n p) ↔
      ∀ i j : Fin n, j < i → M i j = 0 := by
  constructor
  · intro hBT i j hij
    ext a b
    have hlt : blockRowIndex n p (finProdFinEquiv (j, b)) <
        blockRowIndex n p (finProdFinEquiv (i, a)) := by
      simpa using hij
    rw [← blockToFlatAlgEquiv_apply n p 𝕜 M i j a b, hBT hlt]
    simp
  · intro hUpper r s hsr
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective s
    simp only [blockRowIndex_finProdFinEquiv] at hsr
    rw [blockToFlatAlgEquiv_apply, hUpper i j hsr]
    simp

/-- Entrywise block upper triangularity of `(blockToFlatAlgEquiv n p 𝕜).symm U` when `U` is
`BlockTriangular` for `blockRowIndex n p`. -/
theorem blockToFlatAlgEquiv_symm_eq_zero_of_lt {n p : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    {U : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜} (hU : U.BlockTriangular (blockRowIndex n p))
    {i j : Fin n} (hij : j < i) :
    (blockToFlatAlgEquiv n p 𝕜).symm U i j = 0 := by
  refine (blockTriangular_blockToFlatAlgEquiv_iff
    ((blockToFlatAlgEquiv n p 𝕜).symm U)).mp ?_ i j hij
  simpa using hU

/-- On `BlockTriangular (blockRowIndex n p)` matrices, extracting the `k`-th `p × p` diagonal
block via `(blockToFlatAlgEquiv n p 𝕜).symm` commutes with matrix multiplication. -/
theorem blockToFlatAlgEquiv_symm_mul_diag_of_blockTriangular {n p : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    {A B : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜}
    (hA : A.BlockTriangular (blockRowIndex n p))
    (hB : B.BlockTriangular (blockRowIndex n p)) (k : Fin n) :
    (blockToFlatAlgEquiv n p 𝕜).symm (A * B) k k =
      (blockToFlatAlgEquiv n p 𝕜).symm A k k * (blockToFlatAlgEquiv n p 𝕜).symm B k k := by
  rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single k]
  · intro m _ hmk
    rcases lt_or_gt_of_ne hmk with hmk_lt | hkm_lt
    · rw [blockToFlatAlgEquiv_symm_eq_zero_of_lt hA hmk_lt, zero_mul]
    · rw [blockToFlatAlgEquiv_symm_eq_zero_of_lt hB hkm_lt, mul_zero]
  · simp

/-- A flattened `n × n` matrix of `p × p` blocks is `BlockUnitriangular` for
`toDual ∘ blockRowIndex n p` (unit block lower triangular) if and only if all strict
upper-triangular blocks vanish and every diagonal block equals `1`. -/
theorem blockUnitriangular_toDual_blockToFlatAlgEquiv_iff {n p : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    (M : Matrix (Fin n) (Fin n) (Matrix (Fin p) (Fin p) 𝕜)) :
    (blockToFlatAlgEquiv n p 𝕜 M).BlockUnitriangular (toDual ∘ blockRowIndex n p) ↔
      (∀ i j : Fin n, i < j → M i j = 0) ∧ ∀ i : Fin n, M i i = 1 := by
  rw [Matrix.blockUnitriangular_iff]
  constructor
  · rintro ⟨hBT, hDiag⟩
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · ext a b
      have hlt : (toDual ∘ blockRowIndex n p) (finProdFinEquiv (j, b)) <
          (toDual ∘ blockRowIndex n p) (finProdFinEquiv (i, a)) := by
        simp [toDual_lt_toDual, hij]
      rw [← blockToFlatAlgEquiv_apply n p 𝕜 M i j a b, hBT hlt]
      simp
    · ext a b
      have heq : (toDual ∘ blockRowIndex n p) (finProdFinEquiv (i, a)) =
          (toDual ∘ blockRowIndex n p) (finProdFinEquiv (i, b)) := by simp
      rw [← blockToFlatAlgEquiv_apply n p 𝕜 M i i a b, hDiag heq]
      simp [Matrix.one_apply]
  · rintro ⟨hLower, hDiag⟩
    refine ⟨fun r s hsr ↦ ?_, fun r s hrs ↦ ?_⟩
    · obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective r
      obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective s
      have hij : i < j := by simpa [toDual_lt_toDual] using hsr
      rw [blockToFlatAlgEquiv_apply, hLower i j hij]
      simp
    · obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective r
      obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective s
      have hij : i = j := by simpa using toDual.injective hrs
      subst hij
      rw [blockToFlatAlgEquiv_apply, hDiag i]
      simp [Matrix.one_apply]

private def blockFiberEquiv (n p : ℕ) (k : Fin n) :
    {r : Fin (n * p) // blockRowIndex n p r = k} ≃ Fin p where
  toFun r := (finProdFinEquiv.symm r.1).2
  invFun a := ⟨finProdFinEquiv (k, a), blockRowIndex_finProdFinEquiv n p k a⟩
  left_inv r := by
    ext1
    have hk : (finProdFinEquiv.symm r.1).1 = k := r.2
    calc
      finProdFinEquiv (k, (finProdFinEquiv.symm r.1).2)
          = finProdFinEquiv ((finProdFinEquiv.symm r.1).1, (finProdFinEquiv.symm r.1).2) := by
              rw [hk]
      _ = r.1 := finProdFinEquiv.apply_symm_apply r.1
  right_inv a := by simp

private lemma toSquareBlock_blockRowIndex_eq_reindex {n p : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    (M : Matrix (Fin n) (Fin n) (Matrix (Fin p) (Fin p) 𝕜)) (k : Fin n) :
    (blockToFlatAlgEquiv n p 𝕜 M).toSquareBlock (blockRowIndex n p) k =
      Matrix.reindex (blockFiberEquiv n p k).symm (blockFiberEquiv n p k).symm (M k k) := by
  ext r s
  have hr : finProdFinEquiv (k, blockFiberEquiv n p k r) = r.1 :=
    congrArg Subtype.val ((blockFiberEquiv n p k).symm_apply_apply r)
  have hs : finProdFinEquiv (k, blockFiberEquiv n p k s) = s.1 :=
    congrArg Subtype.val ((blockFiberEquiv n p k).symm_apply_apply s)
  rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, ← hr, ← hs, blockToFlatAlgEquiv_apply]

/-- The determinant of a flattened block upper triangular matrix equals the product of the
determinants of its `p × p` diagonal blocks. -/
theorem det_blockToFlatAlgEquiv_of_blockTriangular {n p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    {M : Matrix (Fin n) (Fin n) (Matrix (Fin p) (Fin p) 𝕜)}
    (hM : (blockToFlatAlgEquiv n p 𝕜 M).BlockTriangular (blockRowIndex n p)) :
    (blockToFlatAlgEquiv n p 𝕜 M).det = ∏ k : Fin n, (M k k).det := by
  rw [hM.det_fintype]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [toSquareBlock_blockRowIndex_eq_reindex, Matrix.det_reindex_self]

/-- The characteristic polynomial of a flattened block upper triangular matrix equals the product
of the characteristic polynomials of its `p × p` diagonal blocks. -/
theorem charpoly_blockToFlatAlgEquiv_of_blockTriangular {n p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    {M : Matrix (Fin n) (Fin n) (Matrix (Fin p) (Fin p) 𝕜)}
    (hM : (blockToFlatAlgEquiv n p 𝕜 M).BlockTriangular (blockRowIndex n p)) :
    (blockToFlatAlgEquiv n p 𝕜 M).charpoly = ∏ k : Fin n, (M k k).charpoly := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hEmpty1 : IsEmpty (Fin (n * 0)) := by simp
    have hEmpty2 : IsEmpty (Fin 0) := Fin.isEmpty
    simp [Matrix.charpoly]
  · rw [hM.charpoly]
    have himg : Finset.univ.image (blockRowIndex n p) = Finset.univ := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨finProdFinEquiv (k, ⟨0, hp⟩), blockRowIndex_finProdFinEquiv n p k ⟨0, hp⟩⟩
    rw [himg]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [toSquareBlock_blockRowIndex_eq_reindex, Matrix.charpoly_reindex]

/-- Flattening `finiteTodaR q` produces a `BlockTriangular (blockRowIndex n p)` matrix. -/
theorem blockTriangular_blockToFlatAlgEquiv_finiteTodaR {n p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (q : Fin n → Matrix (Fin p) (Fin p) 𝕜) :
    (blockToFlatAlgEquiv n p 𝕜 (finiteTodaR q)).BlockTriangular (blockRowIndex n p) := by
  rw [blockTriangular_blockToFlatAlgEquiv_iff]
  intro i j hij
  exact finiteTodaR_apply_eq_zero q (ne_of_gt hij) (by omega)

/-- The characteristic polynomial of the flattened upper-bidiagonal spectral factor `finiteTodaR q`
is the product of the characteristic polynomials of its diagonal blocks `q k`. -/
theorem charpoly_blockToFlatAlgEquiv_finiteTodaR {n p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (q : Fin n → Matrix (Fin p) (Fin p) 𝕜) :
    (blockToFlatAlgEquiv n p 𝕜 (finiteTodaR q)).charpoly = ∏ k : Fin n, (q k).charpoly := by
  rw [charpoly_blockToFlatAlgEquiv_of_blockTriangular
    (blockTriangular_blockToFlatAlgEquiv_finiteTodaR q)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [finiteTodaR_apply_self]

/-- Flattening `finiteTodaQ θ q α` produces a `BlockTriangular (blockRowIndex n p)` matrix. -/
theorem blockTriangular_blockToFlatAlgEquiv_finiteTodaQ {n p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (θ : ℕ) (q : ℕ → Fin n → Matrix (Fin p) (Fin p) 𝕜) (α : ℕ) :
    (blockToFlatAlgEquiv n p 𝕜 (finiteTodaQ θ q α)).BlockTriangular (blockRowIndex n p) := by
  induction α with
  | zero =>
      rw [finiteTodaQ_zero, map_one]
      exact Matrix.blockTriangular_one
  | succ α ih =>
      rw [finiteTodaQ_succ, map_mul]
      exact (blockTriangular_blockToFlatAlgEquiv_finiteTodaR (q (θ * α))).mul ih

/-- Flattening `finiteTodaL e` produces a unit block lower triangular matrix. -/
theorem blockUnitriangular_blockToFlatAlgEquiv_finiteTodaL {n p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (e : Fin (n + 1) → Matrix (Fin p) (Fin p) 𝕜) :
    (blockToFlatAlgEquiv n p 𝕜 (finiteTodaL e)).BlockUnitriangular
      (toDual ∘ blockRowIndex n p) := by
  rw [blockUnitriangular_toDual_blockToFlatAlgEquiv_iff]
  refine ⟨fun i j hij ↦ finiteTodaL_apply_eq_zero e (ne_of_lt hij) (by omega),
    finiteTodaL_apply_self e⟩

/-- Flattening `finiteTodaLProd θ e α` produces a unit block lower triangular matrix. -/
theorem blockUnitriangular_blockToFlatAlgEquiv_finiteTodaLProd {n p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (θ : ℕ) (e : ℕ → Fin (n + 1) → Matrix (Fin p) (Fin p) 𝕜) (α : ℕ) :
    (blockToFlatAlgEquiv n p 𝕜 (finiteTodaLProd θ e α)).BlockUnitriangular
      (toDual ∘ blockRowIndex n p) := by
  induction θ with
  | zero =>
      rw [finiteTodaLProd_zero, map_one]
      exact Matrix.blockUnitriangular_one
  | succ θ ih =>
      rw [finiteTodaLProd_succ, map_mul]
      exact ih.mul (blockUnitriangular_blockToFlatAlgEquiv_finiteTodaL (e (α + θ)))

/-- Flattening `finiteTodaP e α` produces a unit block lower triangular matrix. -/
theorem blockUnitriangular_blockToFlatAlgEquiv_finiteTodaP {n p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (e : ℕ → Fin (n + 1) → Matrix (Fin p) (Fin p) 𝕜) (α : ℕ) :
    (blockToFlatAlgEquiv n p 𝕜 (finiteTodaP e α)).BlockUnitriangular
      (toDual ∘ blockRowIndex n p) := by
  induction α with
  | zero =>
      rw [finiteTodaP_zero, map_one]
      exact Matrix.blockUnitriangular_one
  | succ α ih =>
      rw [finiteTodaP_succ, map_mul]
      exact ih.mul (blockUnitriangular_blockToFlatAlgEquiv_finiteTodaL (e α))

end BlockToFlatTriangular

/-! ### Leading principal block submatrices and block `LU` existence -/

section LeadingBlockMinors

/-- The `k * p × k * p` leading principal block submatrix of an `(n * p) × (n * p)` matrix `M`
for `k ≤ n`. -/
def leadingBlockSubmatrix {n p : ℕ} {R : Type*} (M : Matrix (Fin (n * p)) (Fin (n * p)) R)
    (k : ℕ) (hk : k ≤ n) : Matrix (Fin (k * p)) (Fin (k * p)) R :=
  M.submatrix (Fin.castLE (Nat.mul_le_mul_right p hk)) (Fin.castLE (Nat.mul_le_mul_right p hk))

/-- Definitional unfolding of `leadingBlockSubmatrix`. -/
theorem leadingBlockSubmatrix_def {n p : ℕ} {R : Type*}
    (M : Matrix (Fin (n * p)) (Fin (n * p)) R) (k : ℕ) (hk : k ≤ n) :
    leadingBlockSubmatrix M k hk =
      M.submatrix (Fin.castLE (Nat.mul_le_mul_right p hk))
        (Fin.castLE (Nat.mul_le_mul_right p hk)) := by rfl

@[simp, grind =]
theorem leadingBlockSubmatrix_apply {n p : ℕ} {R : Type*}
    (M : Matrix (Fin (n * p)) (Fin (n * p)) R) (k : ℕ) (hk : k ≤ n)
    (r c : Fin (k * p)) :
    leadingBlockSubmatrix M k hk r c =
      M (Fin.castLE (Nat.mul_le_mul_right p hk) r)
        (Fin.castLE (Nat.mul_le_mul_right p hk) c) := by rfl

/-- Predicate asserting that the `n - 1` dominant leading principal block minors (`1 ≤ k < n`) of
`M : Matrix (Fin (n * p)) (Fin (n * p)) R` are units in `R`. -/
def HasUnitLeadingBlockMinors {n p : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (n * p)) (Fin (n * p)) R) : Prop :=
  ∀ (k : ℕ) (hk : k < n), 0 < k → IsUnit (leadingBlockSubmatrix M k (Nat.le_of_lt hk)).det

/-- Definitional unfolding of `HasUnitLeadingBlockMinors`. -/
theorem hasUnitLeadingBlockMinors_def {n p : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (n * p)) (Fin (n * p)) R) :
    HasUnitLeadingBlockMinors M ↔
      ∀ (k : ℕ) (hk : k < n), 0 < k →
        IsUnit (leadingBlockSubmatrix M k (Nat.le_of_lt hk)).det := Iff.rfl

/-- Over a field `𝕜`, `HasUnitLeadingBlockMinors M` holds if and only if each of the `n - 1`
dominant leading principal block minors (`1 ≤ k < n`) is nonzero. -/
theorem hasUnitLeadingBlockMinors_iff_det_ne_zero {n p : ℕ} {𝕜 : Type*} [Field 𝕜]
    (M : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜) :
    HasUnitLeadingBlockMinors M ↔
      ∀ (k : ℕ) (hk : k < n), 0 < k →
        (leadingBlockSubmatrix M k (Nat.le_of_lt hk)).det ≠ 0 := by
  simp [hasUnitLeadingBlockMinors_def]

private def strictPrefixBlockEquiv {n p : ℕ} (k : Fin n) :
    {s : Fin (n * p) // blockRowIndex n p s < k} ≃ Fin (k.val * p) where
  toFun s := ⟨s.1.val, (blockRowIndex_lt_iff_val_lt_mul s.1 k.val).mp s.2⟩
  invFun t :=
    ⟨Fin.castLE (Nat.mul_le_mul_right p (Nat.le_of_lt k.isLt)) t, by
      change (blockRowIndex n p _).val < k.val
      rw [blockRowIndex_lt_iff_val_lt_mul]
      exact t.isLt⟩
  left_inv s := by ext; rfl
  right_inv t := by ext; rfl

private lemma det_toSquareBlockProp_lt_eq_det_leadingBlockSubmatrix {n p : ℕ} {R : Type*}
    [CommRing R] (M : Matrix (Fin (n * p)) (Fin (n * p)) R) (k : Fin n) :
    (M.toSquareBlockProp fun s ↦ blockRowIndex n p s < k).det =
      (leadingBlockSubmatrix M k.val (Nat.le_of_lt k.isLt)).det := by
  have heq : (M.toSquareBlockProp fun s ↦ blockRowIndex n p s < k) =
      Matrix.reindex (strictPrefixBlockEquiv k).symm (strictPrefixBlockEquiv k).symm
        (leadingBlockSubmatrix M k.val (Nat.le_of_lt k.isLt)) := by
    ext s t
    rfl
  rw [heq, Matrix.det_reindex_self]

/-- `HasUnitLeadingBlockMinors M` is equivalent to invertibility of the strict initial-segment
blocks `M.toSquareBlockProp (fun s ↦ blockRowIndex n p s < blockRowIndex n p r)` at all indices
`r : Fin (n * p)`. -/
theorem hasUnitLeadingBlockMinors_iff_forall_toSquareBlockProp {n p : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (n * p)) (Fin (n * p)) R) :
    HasUnitLeadingBlockMinors M ↔
      ∀ r : Fin (n * p),
        IsUnit (M.toSquareBlockProp fun s ↦ blockRowIndex n p s < blockRowIndex n p r).det := by
  constructor
  · intro hM r
    rw [det_toSquareBlockProp_lt_eq_det_leadingBlockSubmatrix]
    rcases Nat.eq_zero_or_pos (blockRowIndex n p r).val with hk0 | hkpos
    · have hEmpty : IsEmpty (Fin ((blockRowIndex n p r).val * p)) := by
        rw [hk0, Nat.zero_mul]
        exact Fin.isEmpty
      simp
    · exact hM (blockRowIndex n p r).val (blockRowIndex n p r).isLt hkpos
  · intro hAll k hk hkpos
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have hEmpty : IsEmpty (Fin (k * 0)) := by simp
      simp
    · let r : Fin (n * p) := finProdFinEquiv (⟨k, hk⟩, ⟨0, hp⟩)
      have hr : blockRowIndex n p r = ⟨k, hk⟩ := blockRowIndex_finProdFinEquiv n p ⟨k, hk⟩ ⟨0, hp⟩
      have hu := hAll r
      rwa [hr, det_toSquareBlockProp_lt_eq_det_leadingBlockSubmatrix] at hu

/-- Forward projection of `hasUnitLeadingBlockMinors_iff_forall_toSquareBlockProp`. -/
theorem HasUnitLeadingBlockMinors.isUnit_det_toSquareBlockProp {n p : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin (n * p)) (Fin (n * p)) R} (hM : HasUnitLeadingBlockMinors M)
    (r : Fin (n * p)) :
    IsUnit (M.toSquareBlockProp fun s ↦ blockRowIndex n p s < blockRowIndex n p r).det :=
  (hasUnitLeadingBlockMinors_iff_forall_toSquareBlockProp M).mp hM r

/-- Every diagonal `p × p` block of an invertible `BlockTriangular (blockRowIndex n p)` matrix is
itself a unit in `Matrix (Fin p) (Fin p) R`. -/
theorem isUnit_diagBlock_of_blockTriangular {n p : ℕ} {R : Type*} [CommRing R]
    {U : Matrix (Fin (n * p)) (Fin (n * p)) R}
    (hU : U.BlockTriangular (blockRowIndex n p)) (hu : IsUnit U) (k : Fin n) :
    IsUnit ((blockToFlatAlgEquiv n p R).symm U k k) := by
  have hUdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hu
  have hBT : (blockToFlatAlgEquiv n p R ((blockToFlatAlgEquiv n p R).symm U)).BlockTriangular
      (blockRowIndex n p) := by simpa using hU
  have hprod := det_blockToFlatAlgEquiv_of_blockTriangular hBT
  rw [AlgEquiv.apply_symm_apply] at hprod
  rw [hprod, IsUnit.prod_univ_iff] at hUdet
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (hUdet k)

/-- If `HasUnitLeadingBlockMinors M` holds, then `M` admits a block `LU` decomposition `M = L * U`
with `L` unit block lower triangular and `U` block upper triangular for `blockRowIndex n p`. -/
theorem exists_blockLU_of_hasUnitLeadingBlockMinors {n p : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin (n * p)) (Fin (n * p)) R} (hM : HasUnitLeadingBlockMinors M) :
    ∃ L U : Matrix (Fin (n * p)) (Fin (n * p)) R,
      L.BlockUnitriangular (toDual ∘ blockRowIndex n p) ∧
        U.BlockTriangular (blockRowIndex n p) ∧ M = L * U := by
  obtain ⟨L, D, U₀, hL, hD, -, hU₀, hM_eq⟩ :=
    Matrix.exists_blockLDU M hM.isUnit_det_toSquareBlockProp
  refine ⟨L, D * U₀, hL, hD.mul hU₀.blockTriangular, ?_⟩
  rw [hM_eq, mul_assoc]

/-- If `HasUnitLeadingBlockMinors M` and `IsUnit M` both hold, then `M` admits a block `LU`
decomposition `M = L * U` in which `U` is a unit and every `p × p` diagonal block of `U` is a
unit. -/
theorem exists_blockLU_isUnit_of_hasUnitLeadingBlockMinors {n p : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin (n * p)) (Fin (n * p)) R} (hM : HasUnitLeadingBlockMinors M)
    (hu : IsUnit M) :
    ∃ L U : Matrix (Fin (n * p)) (Fin (n * p)) R,
      L.BlockUnitriangular (toDual ∘ blockRowIndex n p) ∧
        U.BlockTriangular (blockRowIndex n p) ∧ M = L * U ∧ IsUnit U ∧
        ∀ k : Fin n, IsUnit ((blockToFlatAlgEquiv n p R).symm U k k) := by
  obtain ⟨L, U, hL, hU, hLU⟩ := exists_blockLU_of_hasUnitLeadingBlockMinors hM
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
    rwa [hLU, Matrix.det_mul, hL.det_eq_one, one_mul] at hu
  exact ⟨L, U, hL, hU, hLU, hU_unit, isUnit_diagBlock_of_blockTriangular hU hU_unit⟩

end LeadingBlockMinors

/-! ### Uniqueness of block `LU` under invertibility of the first `n - 1` diagonal blocks -/

section Uniqueness

/-- Uniqueness of block `LU` factors when only the first `n - 1` diagonal `p × p` blocks of `U₁`
are assumed to be units (the final block `k = n - 1` may be singular). -/
theorem eq_of_blockLU_eq_of_isUnit_init_diagBlocks {n p : ℕ} {R : Type*} [CommRing R]
    {L₁ L₂ U₁ U₂ : Matrix (Fin (n * p)) (Fin (n * p)) R}
    (hL₁ : L₁.BlockUnitriangular (toDual ∘ blockRowIndex n p))
    (hL₂ : L₂.BlockUnitriangular (toDual ∘ blockRowIndex n p))
    (hU₁ : U₁.BlockTriangular (blockRowIndex n p))
    (hU₂ : U₂.BlockTriangular (blockRowIndex n p))
    (hEq : L₁ * U₁ = L₂ * U₂)
    (hInit : ∀ k : Fin n, k.val + 1 < n → IsUnit ((blockToFlatAlgEquiv n p R).symm U₁ k k)) :
    L₁ = L₂ ∧ U₁ = U₂ := by
  set Z : Matrix (Fin (n * p)) (Fin (n * p)) R := L₂⁻¹ * L₁
  have hZ : Z.BlockUnitriangular (toDual ∘ blockRowIndex n p) := hL₂.inv.mul hL₁
  have hZU : Z * U₁ = U₂ := by
    calc
      Z * U₁ = L₂⁻¹ * (L₁ * U₁) := by rw [mul_assoc]
      _ = L₂⁻¹ * (L₂ * U₂) := by rw [hEq]
      _ = U₂ := Matrix.nonsing_inv_mul_cancel_left L₂ U₂ hL₂.isUnit_det
  let φ := (blockToFlatAlgEquiv n p R).symm
  set ZB := φ Z
  set U₁B := φ U₁
  set U₂B := φ U₂
  have hZB_prop : (∀ i j : Fin n, i < j → ZB i j = 0) ∧ ∀ i : Fin n, ZB i i = 1 := by
    refine (blockUnitriangular_toDual_blockToFlatAlgEquiv_iff ZB).mp ?_
    simpa [ZB, φ] using hZ
  have hU₁B_upper : ∀ i j : Fin n, j < i → U₁B i j = 0 :=
    fun i j hij ↦ blockToFlatAlgEquiv_symm_eq_zero_of_lt hU₁ hij
  have hU₂B_upper : ∀ i j : Fin n, j < i → U₂B i j = 0 :=
    fun i j hij ↦ blockToFlatAlgEquiv_symm_eq_zero_of_lt hU₂ hij
  have hProdB : ZB * U₁B = U₂B := by
    dsimp [ZB, U₁B, U₂B]
    rw [← map_mul, hZU]
  have hOffDiag : ∀ (m : ℕ) (hm : m + 1 < n) (i : Fin n),
      m < i.val → ZB i ⟨m, by omega⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro hm i hmi
        let j : Fin n := ⟨m, by omega⟩
        have hji : j < i := hmi
        have hent : (ZB * U₁B) i j = 0 := by
          rw [hProdB]
          exact hU₂B_upper i j hji
        rw [Matrix.mul_apply, Finset.sum_eq_single j] at hent
        · exact (hInit j hm).mul_left_eq_zero.mp hent
        · intro k _ hkj
          rcases lt_or_gt_of_ne hkj with hkj_lt | hjk_lt
          · have hk_init : k.val + 1 < n := by
              have : k.val < m := hkj_lt
              omega
            have hki : k.val < i.val := lt_trans hkj_lt hmi
            rw [ih k.val hkj_lt hk_init i hki, zero_mul]
          · rw [hU₁B_upper k j hjk_lt, mul_zero]
        · simp
  have hZB_one : ZB = 1 := by
    ext i j a b
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hZB_prop.1 i j hij, Matrix.one_apply_ne (ne_of_lt hij)]
    · rw [hZB_prop.2 i, Matrix.one_apply_eq]
    · have hj_init : j.val + 1 < n := by
        have : j.val < i.val := hji
        have := i.isLt
        omega
      have hzero : ZB i j = 0 := hOffDiag j.val hj_init i hji
      rw [hzero, Matrix.one_apply_ne (ne_of_gt hji)]
  have hZ_one : L₂⁻¹ * L₁ = 1 := by
    have := congrArg (blockToFlatAlgEquiv n p R) hZB_one
    simpa [ZB, Z, φ] using this
  have hL_eq : L₁ = L₂ := by
    calc
      L₁ = L₂ * (L₂⁻¹ * L₁) := (Matrix.mul_nonsing_inv_cancel_left L₂ L₁ hL₂.isUnit_det).symm
      _ = L₂ * 1 := by rw [hZ_one]
      _ = L₂ := mul_one L₂
  refine ⟨hL_eq, ?_⟩
  dsimp only [Z] at hZU
  rw [← hZU, hZ_one, one_mul]

end Uniqueness

/-! ### Topological continuity of block `LU` near the identity over `[RCLike 𝕜]` -/

section Continuity

/-- Entrywise characterization of filter convergence `Tendsto` in the product topology on
matrices. -/
theorem tendsto_matrix_iff {ι m n R : Type*} [TopologicalSpace R] {l : Filter ι}
    {F : ι → Matrix m n R} {A : Matrix m n R} :
    Tendsto F l (nhds A) ↔ ∀ i j, Tendsto (fun α ↦ F α i j) l (nhds (A i j)) := by
  constructor
  · intro hF i j
    exact ((continuous_id.matrix_elem i j).tendsto A).comp hF
  · intro hEntry
    have hpi : Tendsto (fun α i j ↦ F α i j) l (nhds fun i j ↦ A i j) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hEntry i j
    exact ((continuous_matrixOf.mpr continuous_id).tendsto (fun i j ↦ A i j)).comp hpi

/-- Continuity of the block-flattening equivalence `blockToFlatAlgEquiv n p 𝕜`. -/
theorem continuous_blockToFlatAlgEquiv (n p : ℕ) (𝕜 : Type*)
    [CommSemiring 𝕜] [TopologicalSpace 𝕜] :
    Continuous (blockToFlatAlgEquiv n p 𝕜) := by
  refine continuous_matrix fun r s ↦ ?_
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective s
  have hcont : Continuous
      (fun M : Matrix (Fin n) (Fin n) (Matrix (Fin p) (Fin p) 𝕜) ↦ M i j a b) :=
    (continuous_id'.matrix_elem i j).matrix_elem a b
  simpa only [blockToFlatAlgEquiv_apply] using hcont

/-- Continuity of the inverse un-flattening equivalence `(blockToFlatAlgEquiv n p 𝕜).symm`. -/
theorem continuous_blockToFlatAlgEquiv_symm (n p : ℕ) (𝕜 : Type*)
    [CommSemiring 𝕜] [TopologicalSpace 𝕜] :
    Continuous (blockToFlatAlgEquiv n p 𝕜).symm := by
  refine continuous_matrix fun i j ↦ continuous_matrix fun a b ↦ ?_
  have hcont : Continuous (fun M : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜 ↦
      M (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b))) :=
    continuous_id'.matrix_elem (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b))
  simpa only [blockToFlatAlgEquiv_symm_apply] using hcont

private noncomputable def blockRowMultiplier (n p : ℕ) {R : Type*} [CommRing R]
    (M : Matrix (Fin (n * p)) (Fin (n * p)) R) : Matrix (Fin (n * p)) (Fin (n * p)) R :=
  Matrix.of fun i k ↦ if h : blockRowIndex n p k < blockRowIndex n p i then
    -((fun j : {j // blockRowIndex n p j < blockRowIndex n p i} ↦ M i j) ᵥ*
      (M.toSquareBlockProp fun j ↦ blockRowIndex n p j < blockRowIndex n p i)⁻¹) ⟨k, h⟩
    else 0

private lemma blockRowMultiplier_apply_of_lt {n p : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (n * p)) (Fin (n * p)) R) {i k : Fin (n * p)}
    (h : blockRowIndex n p k < blockRowIndex n p i) :
    blockRowMultiplier n p M i k =
      -((fun j : {j // blockRowIndex n p j < blockRowIndex n p i} ↦ M i j) ᵥ*
        (M.toSquareBlockProp fun j ↦ blockRowIndex n p j < blockRowIndex n p i)⁻¹) ⟨k, h⟩ := by
  rw [blockRowMultiplier, of_apply, dite_eq_left h]

private lemma blockRowMultiplier_apply_of_not_lt {n p : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (n * p)) (Fin (n * p)) R) {i k : Fin (n * p)}
    (h : ¬blockRowIndex n p k < blockRowIndex n p i) :
    blockRowMultiplier n p M i k = 0 := by
  rw [blockRowMultiplier, of_apply, dite_eq_right h]

private lemma blockUnitriangular_one_add_blockRowMultiplier {n p : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (n * p)) (Fin (n * p)) R) :
    (1 + blockRowMultiplier n p M).BlockUnitriangular (toDual ∘ blockRowIndex n p) := by
  rw [Matrix.blockUnitriangular_iff]
  refine ⟨fun i k hik ↦ ?_, fun i k hik ↦ ?_⟩
  · have hik' : blockRowIndex n p i < blockRowIndex n p k := toDual_lt_toDual.mp hik
    rw [Matrix.add_apply, blockRowMultiplier_apply_of_not_lt M hik'.not_gt, add_zero,
      Matrix.one_apply_ne fun h ↦ hik'.ne (congrArg (blockRowIndex n p) h)]
  · rw [Matrix.add_apply,
      blockRowMultiplier_apply_of_not_lt M (toDual.injective hik).symm.not_lt, add_zero]

private lemma blockTriangular_one_add_blockRowMultiplier_mul {n p : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (n * p)) (Fin (n * p)) R)
    (hM : ∀ i, IsUnit (M.toSquareBlockProp fun j ↦ blockRowIndex n p j < blockRowIndex n p i).det) :
    ((1 + blockRowMultiplier n p M) * M).BlockTriangular (blockRowIndex n p) := by
  intro i j hij
  have hx : (-((fun k : {k // blockRowIndex n p k < blockRowIndex n p i} ↦ M i k) ᵥ*
      (M.toSquareBlockProp fun k ↦ blockRowIndex n p k < blockRowIndex n p i)⁻¹)) ᵥ*
      (M.toSquareBlockProp fun k ↦ blockRowIndex n p k < blockRowIndex n p i) =
      -fun k : {k // blockRowIndex n p k < blockRowIndex n p i} ↦ M i k := by
    rw [neg_vecMul, vecMul_vecMul, nonsing_inv_mul _ (hM i), vecMul_one]
  have hN : ∀ k : {k // blockRowIndex n p k < blockRowIndex n p i},
      (M.toSquareBlockProp fun k ↦ blockRowIndex n p k < blockRowIndex n p i) k ⟨j, hij⟩ =
        M k j := fun _ ↦ rfl
  have hsum := congrFun hx ⟨j, hij⟩
  rw [vecMul, dotProduct, Pi.neg_apply] at hsum
  simp only [hN, Pi.neg_apply] at hsum
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype fun k ↦ blockRowIndex n p k < blockRowIndex n p i,
    Fintype.sum_eq_zero
      (fun k : {k // ¬blockRowIndex n p k < blockRowIndex n p i} ↦
        blockRowMultiplier n p M i k * M k j)
      (fun k ↦ by rw [blockRowMultiplier_apply_of_not_lt M k.2, zero_mul]),
    add_zero,
    Finset.sum_congr rfl fun (k : {k // blockRowIndex n p k < blockRowIndex n p i}) _ ↦ by
      rw [blockRowMultiplier_apply_of_lt M k.2, Subtype.coe_eta],
    hsum, add_neg_cancel]

private def upperBlockTruncate (n p : ℕ) {R : Type*} [Zero R]
    (A : Matrix (Fin (n * p)) (Fin (n * p)) R) : Matrix (Fin (n * p)) (Fin (n * p)) R :=
  Matrix.of fun i j ↦ if blockRowIndex n p j < blockRowIndex n p i then 0 else A i j

private lemma blockTriangular_upperBlockTruncate (n p : ℕ) {R : Type*} [Zero R]
    (A : Matrix (Fin (n * p)) (Fin (n * p)) R) :
    (upperBlockTruncate n p A).BlockTriangular (blockRowIndex n p) := by
  intro i j hij
  simp [upperBlockTruncate, hij]

private lemma upperBlockTruncate_eq_self {n p : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin (n * p)) (Fin (n * p)) R}
    (hA : A.BlockTriangular (blockRowIndex n p)) :
    upperBlockTruncate n p A = A := by
  ext i j
  by_cases hij : blockRowIndex n p j < blockRowIndex n p i
  · simp [upperBlockTruncate, hij, hA hij]
  · simp [upperBlockTruncate, hij]

/-- If a sequence of square matrices over `[RCLike 𝕜]` converges to `1`, then its determinants are
eventually units and its inverses converge to `1`. -/
theorem tendsto_matrix_inv_one {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [RCLike 𝕜]
    {S : ℕ → Matrix m m 𝕜} (hS : Tendsto S atTop (nhds 1)) :
    (∀ᶠ α in atTop, IsUnit (S α).det) ∧ Tendsto (fun α ↦ (S α)⁻¹) atTop (nhds 1) := by
  have hdet : Tendsto (fun α ↦ (S α).det) atTop (nhds 1) := by
    have h1 := ((Continuous.matrix_det continuous_id').tendsto (1 : Matrix m m 𝕜)).comp hS
    rwa [Matrix.det_one] at h1
  have hev : ∀ᶠ α in atTop, IsUnit (S α).det := by
    filter_upwards [hdet.eventually_ne one_ne_zero] with α hne
    exact isUnit_iff_ne_zero.mpr hne
  have hadj : Tendsto (fun α ↦ (S α).adjugate) atTop (nhds 1) := by
    have h1 := ((Continuous.matrix_adjugate continuous_id').tendsto (1 : Matrix m m 𝕜)).comp hS
    rwa [Matrix.adjugate_one] at h1
  have hinv_det : Tendsto (fun α ↦ Ring.inverse (S α).det) atTop (nhds (1 : 𝕜)) := by
    simp only [Ring.inverse_eq_inv]
    simpa using hdet.inv₀ one_ne_zero
  have hinv : Tendsto (fun α ↦ (S α)⁻¹) atTop (nhds 1) := by
    have hsmul := hinv_det.smul hadj
    rw [one_smul] at hsmul
    simpa only [← Matrix.inv_def] using hsmul
  exact ⟨hev, hinv⟩

/-- For any sequence of perturbations `G : ℕ → Matrix (Fin (n * p)) (Fin (n * p)) 𝕜` over an
`RCLike` field `𝕜` with `G α → 0`, there exist unit block lower triangular matrices `LG α → 1`
and block upper triangular matrices `UG α → 1` that eventually satisfy `1 + G α = LG α * UG α`
with `IsUnit (UG α)`. -/
theorem exists_tendsto_blockLU_one_add {n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {G : ℕ → Matrix (Fin (n * p)) (Fin (n * p)) 𝕜} (hG : Tendsto G atTop (nhds 0)) :
    ∃ LG UG : ℕ → Matrix (Fin (n * p)) (Fin (n * p)) 𝕜,
      (∀ α, (LG α).BlockUnitriangular (toDual ∘ blockRowIndex n p)) ∧
        (∀ α, (UG α).BlockTriangular (blockRowIndex n p)) ∧
        (∀ᶠ α in atTop, 1 + G α = LG α * UG α ∧ IsUnit (UG α)) ∧
        Tendsto LG atTop (nhds 1) ∧ Tendsto UG atTop (nhds 1) := by
  set M : ℕ → Matrix (Fin (n * p)) (Fin (n * p)) 𝕜 := fun α ↦ 1 + G α
  have hM : Tendsto M atTop (nhds 1) := by
    simpa [M] using (tendsto_const_nhds (x := (1 : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜))).add hG
  have hSub : ∀ i : Fin (n * p),
      Tendsto (fun α ↦ (M α).toSquareBlockProp fun j ↦ blockRowIndex n p j < blockRowIndex n p i)
        atTop (nhds 1) := by
    intro i
    have hsub_cont : Continuous
        (fun A : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜 ↦
          A.toSquareBlockProp fun j ↦ blockRowIndex n p j < blockRowIndex n p i) :=
      continuous_id'.matrix_submatrix Subtype.val Subtype.val
    have hone : ((1 : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜).toSquareBlockProp
        fun j ↦ blockRowIndex n p j < blockRowIndex n p i) = 1 :=
      Matrix.submatrix_one Subtype.val Subtype.val_injective
    have h1 := (hsub_cont.tendsto 1).comp hM
    rwa [hone] at h1
  have hMult : Tendsto (fun α ↦ blockRowMultiplier n p (M α)) atTop (nhds 0) := by
    rw [tendsto_matrix_iff]
    intro i k
    have hzero : (0 : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜) i k = 0 := Matrix.zero_apply i k
    rw [hzero]
    by_cases hik : blockRowIndex n p k < blockRowIndex n p i
    · simp only [blockRowMultiplier_apply_of_lt _ hik]
      have hrow : Tendsto
          (fun α (j : {j // blockRowIndex n p j < blockRowIndex n p i}) ↦ M α i j)
          atTop (nhds 0) := by
        rw [tendsto_pi_nhds]
        intro j
        have hne : i ≠ j.1 := fun h ↦ j.2.ne (congrArg (blockRowIndex n p) h.symm)
        have h1 := (tendsto_matrix_iff.mp hM) i j.1
        rw [Matrix.one_apply_ne hne] at h1
        exact h1
      have hinv := (tendsto_matrix_inv_one (hSub i)).2
      have hvec : Tendsto
          (fun α ↦ (fun j : {j // blockRowIndex n p j < blockRowIndex n p i} ↦ M α i j) ᵥ*
            ((M α).toSquareBlockProp fun j ↦ blockRowIndex n p j < blockRowIndex n p i)⁻¹)
          atTop (nhds 0) := by
        have hv := ((Continuous.matrix_vecMul continuous_fst continuous_snd).tendsto
          ((0 : {j // blockRowIndex n p j < blockRowIndex n p i} → 𝕜),
           (1 : Matrix {j // blockRowIndex n p j < blockRowIndex n p i}
             {j // blockRowIndex n p j < blockRowIndex n p i} 𝕜))).comp
          (hrow.prodMk_nhds hinv)
        rwa [Matrix.zero_vecMul] at hv
      have ht := ((tendsto_pi_nhds.mp hvec) ⟨k, hik⟩).neg
      simpa using ht
    · simp only [blockRowMultiplier_apply_of_not_lt _ hik]
      exact tendsto_const_nhds
  set P : ℕ → Matrix (Fin (n * p)) (Fin (n * p)) 𝕜 := fun α ↦ 1 + blockRowMultiplier n p (M α)
  have hP_uni : ∀ α, (P α).BlockUnitriangular (toDual ∘ blockRowIndex n p) :=
    fun α ↦ blockUnitriangular_one_add_blockRowMultiplier (M α)
  have hP_tendsto : Tendsto P atTop (nhds 1) := by
    simpa [P] using
      (tendsto_const_nhds (x := (1 : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜))).add hMult
  set LG : ℕ → Matrix (Fin (n * p)) (Fin (n * p)) 𝕜 := fun α ↦ (P α)⁻¹
  set UG : ℕ → Matrix (Fin (n * p)) (Fin (n * p)) 𝕜 := fun α ↦ upperBlockTruncate n p (P α * M α)
  have hLG_uni : ∀ α, (LG α).BlockUnitriangular (toDual ∘ blockRowIndex n p) :=
    fun α ↦ (hP_uni α).inv
  have hUG_tri : ∀ α, (UG α).BlockTriangular (blockRowIndex n p) :=
    fun α ↦ blockTriangular_upperBlockTruncate n p (P α * M α)
  have hLG_tendsto : Tendsto LG atTop (nhds 1) := (tendsto_matrix_inv_one hP_tendsto).2
  have hPM_tendsto : Tendsto (fun α ↦ P α * M α) atTop (nhds 1) := by
    simpa using hP_tendsto.mul hM
  have hUG_tendsto : Tendsto UG atTop (nhds 1) := by
    rw [tendsto_matrix_iff]
    intro i j
    by_cases hij : blockRowIndex n p j < blockRowIndex n p i
    · have hne : i ≠ j := fun h ↦ hij.ne (congrArg (blockRowIndex n p) h.symm)
      simp [UG, upperBlockTruncate, hij, Matrix.one_apply_ne hne]
    · simp only [UG, upperBlockTruncate, of_apply, ite_eq_right hij]
      exact (tendsto_matrix_iff.mp hPM_tendsto) i j
  have hev_sub : ∀ᶠ α in atTop,
      ∀ i : Fin (n * p),
        IsUnit ((M α).toSquareBlockProp
          fun j ↦ blockRowIndex n p j < blockRowIndex n p i).det := by
    rw [eventually_all]
    exact fun i ↦ (tendsto_matrix_inv_one (hSub i)).1
  have hev_Mdet : ∀ᶠ α in atTop, IsUnit (M α).det := (tendsto_matrix_inv_one hM).1
  have hev : ∀ᶠ α in atTop, 1 + G α = LG α * UG α ∧ IsUnit (UG α) := by
    filter_upwards [hev_sub, hev_Mdet] with α hα_sub hα_det
    have hBT : (P α * M α).BlockTriangular (blockRowIndex n p) :=
      blockTriangular_one_add_blockRowMultiplier_mul (M α) hα_sub
    have hUG_eq : UG α = P α * M α := upperBlockTruncate_eq_self hBT
    have hfact : 1 + G α = LG α * UG α := by
      rw [hUG_eq]
      exact (Matrix.nonsing_inv_mul_cancel_left (P α) (M α) (hP_uni α).isUnit_det).symm
    have hUG_unit : IsUnit (UG α) := by
      rw [Matrix.isUnit_iff_isUnit_det, hUG_eq, Matrix.det_mul, (hP_uni α).det_eq_one, one_mul]
      exact hα_det
    exact ⟨hfact, hUG_unit⟩
  exact ⟨LG, UG, hLG_uni, hUG_tri, hev, hLG_tendsto, hUG_tendsto⟩

end Continuity

end Papers.arxiv_2404_13492
