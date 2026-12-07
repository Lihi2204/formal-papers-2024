module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Y. Al-Dweik, Abdallah Sayyed-Ahmad,
   "Efficient tensor-based approach to solving linear systems involving Kronecker sum of
   matrices", arXiv:2410.04026 (v2), https://arxiv.org/abs/2410.04026. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurTriangular
public import Papers.arxiv_2410_04026.UpperTriangularKronecker

/-!
# Multi-Mode (`d`-Factor) Kronecker-Sum Solver Extension

This module formalizes the finite `d`-factor multi-mode generalization of the upper-triangular
splitting and recursive nilpotent Schur tensor solver from Ahmad Y. Al-Dweik and Abdallah
Sayyed-Ahmad, *"Efficient tensor-based approach to solving linear systems involving Kronecker sum
of matrices"* (`arXiv:2410.04026v2`).

## Main declarations

* `Papers.arxiv_2410_04026.nModeKronSumMap`, `Papers.arxiv_2410_04026.nModeKronSumMatrix`,
  `Papers.arxiv_2410_04026.nModeKronSumMatrix_mulVec_eq_nModeKronSumMap`: multi-mode Sylvester
  linear operator `∑ k, Matrix.modeEndoLinearMap k (A k)` and its standard-basis Kronecker-sum
  matrix representation on `((k : Fin d) → Fin (n k)) → K`.
* `Papers.arxiv_2410_04026.isStrictlyUpperTriangular_reindex_nModeKronSumMatrix`,
  `Papers.arxiv_2410_04026.pow_card_nModeKronSum_inv_mul_eq_zero`: strict upper-triangularity
  under `Matrix.colMajorEquiv n` and nilpotency bound `N ^ (∏ k, n k) = 0`.
* `Papers.arxiv_2410_04026.nModeTensorK`, `Papers.arxiv_2410_04026.nModeTensorSolver`,
  `Papers.arxiv_2410_04026.nModeTensorK_eq_zero_of_le`,
  `Papers.arxiv_2410_04026.nModeKroneckerSum_solve_iff`,
  `Papers.arxiv_2410_04026.nModeKronSumMap_solve_iff`,
  `Papers.arxiv_2410_04026.nModeKroneckerSum_solve_of_schur`: recursive `d`-mode iterate `K_j`,
  finite-step vanishing, and exact solver equivalences built on `Matrix.multilinearContract`,
  `Matrix.modeEndo`, `Matrix.diagPart`, and `Matrix.colMajorEquiv`.

## Source correspondence

* Section 4.2, Remark 4.6 (`arXiv:2410.04026v2`, lines 381–383).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04026

open Matrix
open scoped BigOperators Kronecker

section NModeRemark

/-- Linear operator `nModeKronSumMap A` on `((k : Fin d) → Fin (n k)) → K` defined directly
via `Matrix.modeEndoLinearMap`: `∑ k : Fin d, Matrix.modeEndoLinearMap k (A k)`. -/
def nModeKronSumMap {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommRing K]
    (A : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K) :
    (((k : Fin d) → Fin (n k)) → K) →ₗ[K] (((k : Fin d) → Fin (n k)) → K) :=
  ∑ k : Fin d, Matrix.modeEndoLinearMap k (A k)

/-- Definitional expansion of `nModeKronSumMap`. -/
theorem nModeKronSumMap_def {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommRing K]
    (A : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K) :
    nModeKronSumMap A = ∑ k : Fin d, Matrix.modeEndoLinearMap k (A k) := by
  rfl

/-- Evaluation of `nModeKronSumMap A` as a sum of mode contractions `Matrix.modeEndo`. -/
@[simp]
theorem nModeKronSumMap_apply {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommRing K]
    (A : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K)
    (G : ((k : Fin d) → Fin (n k)) → K) :
    nModeKronSumMap A G = ∑ k : Fin d, Matrix.modeEndo k (A k) G := by
  simp [nModeKronSumMap]

/-- Matrix representation of `nModeKronSumMap A` in the standard coordinate basis, i.e., the
`d`-factor Kronecker sum matrix on `((k : Fin d) → Fin (n k))`. -/
def nModeKronSumMatrix {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommRing K]
    (A : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K) :
    Matrix ((k : Fin d) → Fin (n k)) ((k : Fin d) → Fin (n k)) K :=
  Matrix.of fun ω σ ↦ ∑ k : Fin d,
    if ∀ r, r ≠ k → ω r = σ r then A k (ω k) (σ k) else 0

/-- Definitional expansion of `nModeKronSumMatrix`. -/
theorem nModeKronSumMatrix_def {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommRing K]
    (A : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K) :
    nModeKronSumMatrix A = Matrix.of fun ω σ ↦ ∑ k : Fin d,
      if ∀ r, r ≠ k → ω r = σ r then A k (ω k) (σ k) else 0 := by
  rfl

/-- Entrywise evaluation of `nModeKronSumMatrix`. -/
@[simp]
theorem nModeKronSumMatrix_apply {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommRing K]
    (A : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K)
    (ω σ : (k : Fin d) → Fin (n k)) :
    nModeKronSumMatrix A ω σ = ∑ k : Fin d,
      if ∀ r, r ≠ k → ω r = σ r then A k (ω k) (σ k) else 0 := by
  rfl

private def nModeKronProdMatrix {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommRing K]
    (U : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K) :
    Matrix ((k : Fin d) → Fin (n k)) ((k : Fin d) → Fin (n k)) K :=
  Matrix.of fun ω σ ↦ ∏ k : Fin d, U k (ω k) (σ k)

private lemma colMajorEquiv_strictMono_at {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (θ : (r : Fin d) → Fin (n r)) {a b : Fin (n k)} (hab : a < b) :
    Matrix.colMajorEquiv n (Function.update θ k a) <
      Matrix.colMajorEquiv n (Function.update θ k b) := by
  classical
  have hval : ∀ (x : Fin (n k)), (Matrix.colMajorEquiv n (Function.update θ k x) : ℕ) =
      (x : ℕ) * (∏ j : Fin k, n (Fin.castLE k.is_lt.le j)) +
        ∑ r ∈ Finset.univ.erase k,
          (θ r : ℕ) * (∏ j : Fin r, n (Fin.castLE r.is_lt.le j)) := by
    intro x
    rw [Matrix.val_colMajorEquiv, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  change (Matrix.colMajorEquiv n (Function.update θ k a) : ℕ) <
    (Matrix.colMajorEquiv n (Function.update θ k b) : ℕ)
  rw [hval a, hval b]
  have hprod_pos : 0 < ∏ j : Fin k, n (Fin.castLE k.is_lt.le j) :=
    Finset.prod_pos fun j _ ↦ Fin.pos (θ (Fin.castLE k.is_lt.le j))
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hab hprod_pos) _

/-- `nModeKronSumMatrix S` of strictly upper-triangular matrices `S k` is strictly
upper-triangular after column-major reindexing along `Matrix.colMajorEquiv n`. -/
theorem isStrictlyUpperTriangular_reindex_nModeKronSumMatrix {d : ℕ} {n : Fin d → ℕ} {R : Type*}
    [CommRing R] {S : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) R}
    (hS : ∀ k : Fin d, (S k).IsStrictlyUpperTriangular) :
    ((nModeKronSumMatrix S).reindex (Matrix.colMajorEquiv n)
      (Matrix.colMajorEquiv n)).IsStrictlyUpperTriangular := by
  classical
  rw [Matrix.isStrictlyUpperTriangular_iff_le]
  intro p q hpq
  obtain ⟨σ, rfl⟩ := (Matrix.colMajorEquiv n).surjective p
  obtain ⟨τ, rfl⟩ := (Matrix.colMajorEquiv n).surjective q
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, nModeKronSumMatrix_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs with hne
  · have hσ : Function.update τ k (σ k) = σ := by
      ext r
      by_cases hr : r = k
      · subst hr; simp
      · simp [hr, (hne r hr).symm]
    have hτ : Function.update τ k (τ k) = τ := Function.update_eq_self k τ
    by_cases hlt : σ k < τ k
    · exfalso
      apply not_lt_of_ge hpq
      rw [← hσ]
      simpa only [hτ] using colMajorEquiv_strictMono_at k τ hlt
    · exact hS k hlt
  · rfl

private lemma nModeKronSumMatrix_diag_eq {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
    (T : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K) :
    nModeKronSumMatrix (fun k ↦ Matrix.diagPart (T k)) =
      diagonal (fun σ : (k : Fin d) → Fin (n k) ↦ ∑ k, T k (σ k) (σ k)) := by
  ext σ τ
  simp only [nModeKronSumMatrix_apply, Matrix.diagPart_def, diagonal_apply, Matrix.diag_apply]
  by_cases hst : σ = τ
  · subst hst; simp
  · obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hst
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hst]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hother hk_eq
    · exfalso; apply hk₀
      by_cases hkk : k₀ = k
      · subst hkk; exact hk_eq
      · exact hother k₀ hkk
    · rfl
    · rfl

private lemma inv_nModeKronSumMatrix_diag {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
    (T : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K)
    (hsum : ∀ σ : (k : Fin d) → Fin (n k), (∑ k, T k (σ k) (σ k)) ≠ 0) :
    (nModeKronSumMatrix (fun k ↦ Matrix.diagPart (T k)))⁻¹ =
      diagonal (fun σ ↦ (∑ k, T k (σ k) (σ k))⁻¹) := by
  rw [nModeKronSumMatrix_diag_eq]
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  convert diagonal_one with σ
  simp [hsum σ]

private lemma reindex_diagonal_blockTriangular' {ι κ R : Type*} [DecidableEq ι] [LinearOrder κ]
    [CommSemiring R] (e : ι ≃ κ) (d : ι → R) :
    ((diagonal d).reindex e e).BlockTriangular id := by
  intro p q hqp
  simp only [reindex_apply, submatrix_apply]
  exact Matrix.diagonal_apply_ne d fun h ↦ (ne_of_gt hqp) (e.symm.injective h)

private lemma reindex_mul' {ι κ : Type*} [Fintype ι] [Fintype κ]
    {R : Type*} [NonUnitalNonAssocSemiring R] (e : ι ≃ κ) (A B : Matrix ι ι R) :
    (A * B).reindex e e = A.reindex e e * B.reindex e e := by
  ext i j
  simp only [reindex_apply, submatrix_apply, Matrix.mul_apply]
  exact (e.symm.sum_comp fun k ↦ A (e.symm i) k * B k (e.symm j)).symm

private lemma reindex_pow' {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {R : Type*} [Semiring R] (e : ι ≃ κ) (A : Matrix ι ι R) (k : ℕ) :
    (A ^ k).reindex e e = (A.reindex e e) ^ k := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply, e.symm_apply_eq]
  | succ k ih =>
    rw [pow_succ, pow_succ, reindex_mul', ih]

private lemma reindex_eq_zero_iff' {ι κ : Type*} {R : Type*} [Zero R]
    (e : ι ≃ κ) (A : Matrix ι ι R) : A.reindex e e = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrFun h (e i)) (e j)
    simpa [reindex_apply] using hij
  · rintro rfl; ext i j; simp

/-- Multi-mode (`d`-factor) nilpotency bound:
let `T k : Matrix (Fin (n k)) (Fin (n k)) K` be upper-triangular for `k : Fin d`, with
diagonal sums `∑ k, T k (σ k) (σ k) ≠ 0` for every multi-index `σ`. Then
`N = (nModeKronSumMatrix (fun k ↦ Matrix.diagPart (T k)))⁻¹ *`
`nModeKronSumMatrix (fun k ↦ strictUpperPart (T k))`
is nilpotent with `N ^ (∏ k, n k) = 0`. -/
theorem pow_card_nModeKronSum_inv_mul_eq_zero {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
    {T : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K}
    (hT : ∀ k : Fin d, (T k).IsUpperTriangular)
    (hsum : ∀ σ : (k : Fin d) → Fin (n k), (∑ k, T k (σ k) (σ k)) ≠ 0) :
    ((nModeKronSumMatrix (fun k ↦ Matrix.diagPart (T k)))⁻¹ *
      nModeKronSumMatrix (fun k ↦ strictUpperPart (T k))) ^ (∏ k, n k) = 0 := by
  let e := Matrix.colMajorEquiv n
  let D := nModeKronSumMatrix (fun k ↦ Matrix.diagPart (T k))
  let S := nModeKronSumMatrix (fun k ↦ strictUpperPart (T k))
  rw [← reindex_eq_zero_iff' e, reindex_pow']
  have hstrict : ((D⁻¹ * S).reindex e e).IsStrictlyUpperTriangular := by
    rw [reindex_mul', inv_nModeKronSumMatrix_diag T hsum]
    exact (isStrictlyUpperTriangular_reindex_nModeKronSumMatrix
      fun k ↦ isStrictlyUpperTriangular_strictUpperPart (hT k)).mul_left
      (reindex_diagonal_blockTriangular' (R := K) e _)
  simpa only [Fintype.card_fin] using hstrict.pow_card_eq_zero

/-- Multi-mode recursive tensor sequence `K_j` using `Matrix.multilinearContract` and
`Matrix.modeEndo` on canonical tensor type `((k : Fin d) → Fin (n k)) → K`. -/
def nModeTensorK {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K)
    (T : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K)
    (Y : ((k : Fin d) → Fin (n k)) → K) : ℕ → ((k : Fin d) → Fin (n k)) → K
  | 0 => fun σ ↦
    (∑ k, T k (σ k) (σ k))⁻¹ * Matrix.multilinearContract (fun k ↦ (U k)ᴴ) Y σ
  | j + 1 => fun σ ↦
    (∑ k, T k (σ k) (σ k))⁻¹ *
      (∑ k, Matrix.modeEndo k (strictUpperPart (T k)) (nModeTensorK U T Y j)) σ

/-- Definitional expansion of `nModeTensorK` at `0`. -/
@[simp]
theorem nModeTensorK_zero {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U T : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K)
    (Y : ((k : Fin d) → Fin (n k)) → K) :
    nModeTensorK U T Y 0 = fun σ ↦
      (∑ k, T k (σ k) (σ k))⁻¹ * Matrix.multilinearContract (fun k ↦ (U k)ᴴ) Y σ := by
  rw [nModeTensorK]

/-- Definitional expansion of `nModeTensorK` at `j + 1`. -/
@[simp]
theorem nModeTensorK_succ {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U T : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K)
    (Y : ((k : Fin d) → Fin (n k)) → K) (j : ℕ) :
    nModeTensorK U T Y (j + 1) = fun σ ↦
      (∑ k, T k (σ k) (σ k))⁻¹ *
        (∑ k, Matrix.modeEndo k (strictUpperPart (T k)) (nModeTensorK U T Y j)) σ := by
  rw [nModeTensorK]

/-- Multi-mode tensor-based solver via `Matrix.multilinearContract`. -/
def nModeTensorSolver {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K)
    (T : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K)
    (m : ℕ) (Y : ((k : Fin d) → Fin (n k)) → K) : ((k : Fin d) → Fin (n k)) → K :=
  Matrix.multilinearContract U (∑ j ∈ Finset.range m, (-1 : K) ^ j • nModeTensorK U T Y j)

/-- Definitional expansion of `nModeTensorSolver`. -/
theorem nModeTensorSolver_def {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommRing K] [StarRing K] [Inv K]
    (U T : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K)
    (m : ℕ) (Y : ((k : Fin d) → Fin (n k)) → K) :
    nModeTensorSolver U T m Y =
      Matrix.multilinearContract U (∑ j ∈ Finset.range m, (-1 : K) ^ j • nModeTensorK U T Y j) := by
  rw [nModeTensorSolver]

private lemma nModeKronProdMatrix_mulVec {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommRing K]
    (U : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K)
    (G : ((k : Fin d) → Fin (n k)) → K) :
    nModeKronProdMatrix U *ᵥ G = Matrix.multilinearContract U G := by
  ext ω
  simp [Matrix.mulVec, dotProduct, nModeKronProdMatrix, Matrix.multilinearContract_apply]

private lemma nModeKronProdMatrix_mul {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommRing K]
    (A B : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K) :
    nModeKronProdMatrix A * nModeKronProdMatrix B = nModeKronProdMatrix (fun k ↦ A k * B k) := by
  ext ω θ
  rw [Matrix.mul_apply]
  have hterm : ∀ σ : (k : Fin d) → Fin (n k),
      nModeKronProdMatrix A ω σ * nModeKronProdMatrix B σ θ =
        Matrix.outerProd (fun k s ↦ A k (ω k) s * B k s (θ k)) σ := fun σ ↦ by
    simp only [nModeKronProdMatrix, of_apply, Matrix.outerProd_apply, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [Matrix.sum_outerProd]
  simp [nModeKronProdMatrix, Matrix.mul_apply]

private lemma nModeKronProdMatrix_one {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommRing K] :
    nModeKronProdMatrix (fun k ↦ (1 : Matrix (Fin (n k)) (Fin (n k)) K)) = 1 := by
  ext ω θ
  simp only [nModeKronProdMatrix, of_apply, Matrix.one_apply]
  by_cases h : ω = θ
  · subst h; simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)

private lemma nModeKronProdMatrix_conjTranspose {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommRing K]
    [StarRing K] (U : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K) :
    (nModeKronProdMatrix U)ᴴ = nModeKronProdMatrix (fun k ↦ (U k)ᴴ) := by
  ext ω θ
  simp [nModeKronProdMatrix, star_prod]

private lemma nModeKronProdMatrix_mem_unitaryGroup {d : ℕ} {n : Fin d → ℕ} {K : Type*}
    [CommRing K] [StarRing K] {U : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K}
    (hU : ∀ k, U k ∈ unitaryGroup (Fin (n k)) K) :
    nModeKronProdMatrix U ∈ unitaryGroup ((k : Fin d) → Fin (n k)) K := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose,
    nModeKronProdMatrix_conjTranspose, nModeKronProdMatrix_mul]
  have h1 : (fun k ↦ U k * (U k)ᴴ) = fun k ↦ 1 :=
    funext fun k ↦ Matrix.mem_unitaryGroup_iff.mp (hU k)
  rw [h1, nModeKronProdMatrix_one]

/-- Matrix-vector action of `nModeKronSumMatrix P` equals the sum of mode contractions
`∑ k : Fin d, Matrix.modeEndo k (P k) G`. -/
theorem nModeKronSumMatrix_mulVec_eq_sum_modeEndo {d : ℕ} {n : Fin d → ℕ} {K : Type*}
    [CommRing K] (P : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K)
    (G : ((k : Fin d) → Fin (n k)) → K) :
    nModeKronSumMatrix P *ᵥ G = ∑ k : Fin d, Matrix.modeEndo k (P k) G := by
  classical
  ext ω
  simp only [Matrix.mulVec, dotProduct, nModeKronSumMatrix_apply, Finset.sum_apply,
    Matrix.modeEndo_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinj : Set.InjOn (fun s : Fin (n k) ↦ Function.update ω k s)
      (Finset.univ : Finset (Fin (n k))) :=
    fun s₁ _ s₂ _ h ↦ by simpa [Function.update_self] using congr_fun h k
  let imS : Finset ((r : Fin d) → Fin (n r)) :=
    Finset.image (fun s : Fin (n k) ↦ Function.update ω k s) Finset.univ
  have hsub : (∑ σ ∈ imS,
      (if ∀ r, r ≠ k → ω r = σ r then P k (ω k) (σ k) else 0) * G σ) =
      ∑ σ : (r : Fin d) → Fin (n r),
        (if ∀ r, r ≠ k → ω r = σ r then P k (ω k) (σ k) else 0) * G σ := by
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot ↦ ?_
    have hex : ∃ r ≠ k, ω r ≠ σ r := by
      by_contra! hall
      apply hnot
      refine Finset.mem_image.mpr ⟨σ k, Finset.mem_univ _, funext fun r ↦ ?_⟩
      by_cases hr : r = k
      · subst hr; exact Function.update_self _ _ _
      · rw [Function.update_of_ne hr]; exact hall r hr
    obtain ⟨r, hrk, hne⟩ := hex
    simp [show ¬ ∀ j, j ≠ k → ω j = σ j from fun h ↦ hne (h r hrk)]
  rw [← hsub, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcond : ∀ r : Fin d, r ≠ k → ω r = Function.update ω k s r :=
    fun r hr ↦ (Function.update_of_ne hr s ω).symm
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, Function.update_self]

/-- Bridge identifying matrix-vector multiplication by `nModeKronSumMatrix P` with the linear
Sylvester operator `nModeKronSumMap P`. -/
theorem nModeKronSumMatrix_mulVec_eq_nModeKronSumMap {d : ℕ} {n : Fin d → ℕ} {K : Type*}
    [CommRing K] (P : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K)
    (G : ((k : Fin d) → Fin (n k)) → K) :
    nModeKronSumMatrix P *ᵥ G = nModeKronSumMap P G := by
  rw [nModeKronSumMatrix_mulVec_eq_sum_modeEndo, nModeKronSumMap_apply]

/-- Multi-mode finite vanishing: for upper-triangular `T k` with `∑ k, T k (σ k) (σ k) ≠ 0`,
`nModeTensorK U T Y j = 0` for all `∏ k, n k ≤ j`. -/
theorem nModeTensorK_eq_zero_of_le {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K] [StarRing K]
    (U : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K)
    {T : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K}
    (hT : ∀ k, (T k).IsUpperTriangular)
    (hsum : ∀ σ : (k : Fin d) → Fin (n k), (∑ k, T k (σ k) (σ k)) ≠ 0)
    (Y : ((k : Fin d) → Fin (n k)) → K) {j : ℕ} (hj : (∏ k, n k) ≤ j) :
    nModeTensorK U T Y j = 0 := by
  let D := nModeKronSumMatrix (fun k ↦ Matrix.diagPart (T k))
  let S := nModeKronSumMatrix (fun k ↦ strictUpperPart (T k))
  let N := D⁻¹ * S
  have hDinv : D⁻¹ = diagonal (fun σ ↦ (∑ k, T k (σ k) (σ k))⁻¹) :=
    inv_nModeKronSumMatrix_diag T hsum
  have hK : ∀ r, nModeTensorK U T Y r =
      N ^ r *ᵥ (D⁻¹ *ᵥ ((nModeKronProdMatrix U)ᴴ *ᵥ Y)) := fun r ↦ by
    induction r with
    | zero =>
      rw [pow_zero, Matrix.one_mulVec]
      ext σ
      simp [nModeTensorK_zero, hDinv, mulVec_diagonal, nModeKronProdMatrix_conjTranspose,
        nModeKronProdMatrix_mulVec]
    | succ r ih =>
      ext σ
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
      simp only [nModeTensorK_succ, N, ← Matrix.mulVec_mulVec]
      rw [hDinv, mulVec_diagonal, nModeKronSumMatrix_mulVec_eq_sum_modeEndo]
  have hNj : N ^ j = 0 :=
    pow_eq_zero_of_le hj (pow_card_nModeKronSum_inv_mul_eq_zero hT hsum)
  rw [hK j, hNj, Matrix.zero_mulVec]

private lemma neg_one_smul_pow_eq_neg_pow' {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (N : Matrix ι ι R) (j : ℕ) :
    (-1 : R) ^ j • N ^ j = (-N) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, pow_succ, ← ih]
    simp

private lemma one_add_mul_altGeomSum' {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (N : Matrix ι ι K) {m : ℕ} (hm : N ^ m = 0) :
    (1 + N) * (∑ j ∈ Finset.range m, (-1 : K) ^ j • N ^ j) = 1 ∧
      (∑ j ∈ Finset.range m, (-1 : K) ^ j • N ^ j) * (1 + N) = 1 := by
  have hsum : (∑ j ∈ Finset.range m, (-1 : K) ^ j • N ^ j) =
      ∑ j ∈ Finset.range m, (-N) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ neg_one_smul_pow_eq_neg_pow' N j
  have hnegm : (-N) ^ m = 0 := by rw [neg_pow, hm, mul_zero]
  rw [hsum, show (1 + N : Matrix ι ι K) = 1 - (-N) by rw [sub_neg_eq_add]]
  exact ⟨by rw [mul_neg_geom_sum, hnegm, sub_zero], by rw [geom_sum_mul_neg, hnegm, sub_zero]⟩

/-- Multi-mode solver equivalence: given unitary Schur decompositions
`A k = U k * T k * (U k)ᴴ` for `k : Fin d` with `T k` upper-triangular and
`∑ k, T k (σ k) (σ k) ≠ 0`,
`nModeKronSumMatrix A *ᵥ X = Y ↔ X = nModeTensorSolver U T (∏ k, n k) Y`. -/
theorem nModeKroneckerSum_solve_iff {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K] [StarRing K]
    (A U T : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K)
    (hU : ∀ k, U k ∈ unitaryGroup (Fin (n k)) K)
    (hT : ∀ k, (T k).IsUpperTriangular)
    (hA : ∀ k, A k = U k * T k * (U k)ᴴ)
    (hsum : ∀ σ : (k : Fin d) → Fin (n k), (∑ k, T k (σ k) (σ k)) ≠ 0)
    (X Y : ((k : Fin d) → Fin (n k)) → K) :
    nModeKronSumMatrix A *ᵥ X = Y ↔
      X = nModeTensorSolver U T (∏ k, n k) Y := by
  classical
  let P := nModeKronProdMatrix U
  let D := nModeKronSumMatrix (fun k ↦ Matrix.diagPart (T k))
  let S := nModeKronSumMatrix (fun k ↦ strictUpperPart (T k))
  let N := D⁻¹ * S
  let TM := nModeKronSumMatrix T
  have hP_mem : P ∈ unitaryGroup ((k : Fin d) → Fin (n k)) K :=
    nModeKronProdMatrix_mem_unitaryGroup hU
  have hPP : P * Pᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hP_mem
  have hP'P : Pᴴ * P = 1 := Matrix.mem_unitaryGroup_iff'.mp hP_mem
  have hDinv : D⁻¹ = diagonal (fun σ ↦ (∑ k, T k (σ k) (σ k))⁻¹) :=
    inv_nModeKronSumMatrix_diag T hsum
  have hD_det : IsUnit D.det := by
    change IsUnit (nModeKronSumMatrix (fun k ↦ Matrix.diagPart (T k))).det
    rw [nModeKronSumMatrix_diag_eq, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro σ _; exact hsum σ
  have hDDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hD_det
  have hDinvD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hD_det
  have hT_split : TM = D * (1 + N) := by
    have hsumT : TM = D + S := by
      ext σ τ
      simp only [TM, D, S, nModeKronSumMatrix_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hcond
      · rw [← Matrix.add_apply, diagPart_add_strictUpperPart]
      · simp
    calc TM = D + S := hsumT
      _ = D * 1 + (D * D⁻¹) * S := by rw [Matrix.mul_one, hDDinv, Matrix.one_mul]
      _ = D * (1 + N) := by rw [Matrix.mul_add, Matrix.mul_assoc]
  obtain ⟨hRS, hSR⟩ := one_add_mul_altGeomSum' N (pow_card_nModeKronSum_inv_mul_eq_zero hT hsum)
  let G := ∑ j ∈ Finset.range (∏ k, n k), (-1 : K) ^ j • N ^ j
  let Tinv := G * D⁻¹
  have hTTinv : TM * Tinv = 1 := by
    dsimp only [Tinv]
    calc TM * (G * D⁻¹) = D * ((1 + N) * G) * D⁻¹ := by rw [hT_split]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRS, Matrix.mul_one, hDDinv]
  have hTinvT : Tinv * TM = 1 := by
    dsimp only [Tinv]
    calc (G * D⁻¹) * TM = G * ((D⁻¹ * D) * (1 + N)) := by
          rw [hT_split]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDinvD, Matrix.one_mul, hSR]
  let singleZero (k : Fin d) (B : Matrix (Fin (n k)) (Fin (n k)) K) :
      ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) K :=
    fun j ↦ if h : j = k then h ▸ B else 0
  have hA_conj : nModeKronSumMatrix A = P * TM * Pᴴ := by
    have hcongr_mode : ∀ k : Fin d,
        P * nModeKronSumMatrix (singleZero k (T k)) * Pᴴ =
          nModeKronSumMatrix (singleZero k (U k * T k * (U k)ᴴ)) := fun k ↦ by
      have hl : ∀ B : Matrix (Fin (n k)) (Fin (n k)) K,
          nModeKronSumMatrix (singleZero k B) =
            nModeKronProdMatrix (Matrix.singleModeEndo k B) := fun B ↦ by
        ext σ τ
        simp only [nModeKronSumMatrix_apply, nModeKronProdMatrix, of_apply, singleZero]
        rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp only [↓reduceDIte]
        by_cases hne : ∀ r, r ≠ k → σ r = τ r
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
            Matrix.singleModeEndo_same]
          have h1s : (∏ j ∈ Finset.univ.erase k,
              Matrix.singleModeEndo (Θ := fun d ↦ Fin (n d)) k B j (σ j) (τ j)) = 1 :=
            Finset.prod_eq_one fun j hj ↦ by
              have hjk : j ≠ k := Finset.ne_of_mem_erase hj
              rw [Matrix.singleModeEndo_ne (Θ := fun d ↦ Fin (n d)) _ _ hjk,
                hne j hjk, Matrix.one_apply_eq]
          rw [h1s, mul_one]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          have hex : ∃ j, j ≠ k ∧ σ j ≠ τ j := by
            by_contra! hall
            exact hne hall
          obtain ⟨j, hjk, hσ⟩ := hex
          exact (Finset.prod_eq_zero (Finset.mem_univ j) (by
            rw [Matrix.singleModeEndo_ne (Θ := fun d ↦ Fin (n d)) _ _ hjk,
              Matrix.one_apply_ne hσ])).symm
      rw [hl (T k), hl (U k * T k * (U k)ᴴ), nModeKronProdMatrix_conjTranspose,
        nModeKronProdMatrix_mul, nModeKronProdMatrix_mul]
      congr 1
      funext j
      by_cases hj : j = k
      · subst hj; simp
      · have hUj : U j * (U j)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hU j)
        simp [hj, hUj]
    have hsplit_gen : ∀ (M : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K),
        nModeKronSumMatrix M = ∑ k : Fin d, nModeKronSumMatrix (singleZero k (M k)) := fun M ↦ by
      ext σ τ
      simp only [nModeKronSumMatrix_apply, Matrix.sum_apply, singleZero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hcond
      · symm
        rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj.symm])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp
      · simp
    have hA_split : nModeKronSumMatrix A =
        ∑ k : Fin d, nModeKronSumMatrix (singleZero k (U k * T k * (U k)ᴴ)) := by
      rw [hsplit_gen A]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hA k]
    rw [hA_split, show TM = ∑ k : Fin d, nModeKronSumMatrix (singleZero k (T k)) from hsplit_gen T,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ (hcongr_mode k).symm
  have hK : ∀ r, nModeTensorK U T Y r = N ^ r *ᵥ (D⁻¹ *ᵥ (Pᴴ *ᵥ Y)) := fun r ↦ by
    induction r with
    | zero =>
      rw [pow_zero, Matrix.one_mulVec]
      ext σ
      simp [nModeTensorK_zero, hDinv, mulVec_diagonal, P, nModeKronProdMatrix_conjTranspose,
        nModeKronProdMatrix_mulVec]
    | succ r ih =>
      ext σ
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
      simp only [nModeTensorK_succ, N, ← Matrix.mulVec_mulVec]
      rw [hDinv, mulVec_diagonal, nModeKronSumMatrix_mulVec_eq_sum_modeEndo]
  have hSolver : nModeTensorSolver U T (∏ k, n k) Y = P *ᵥ (Tinv *ᵥ (Pᴴ *ᵥ Y)) := by
    rw [nModeTensorSolver_def, ← nModeKronProdMatrix_mulVec]
    congr 1
    rw [← Matrix.mulVec_mulVec]
    simp_rw [hK, ← Matrix.smul_mulVec]
    rw [← Matrix.sum_mulVec]
  rw [hA_conj, hSolver]
  constructor
  · intro hxy
    have h1 : TM *ᵥ (Pᴴ *ᵥ X) = Pᴴ *ᵥ Y := by
      calc TM *ᵥ (Pᴴ *ᵥ X)
          = (Pᴴ * P) *ᵥ (TM *ᵥ (Pᴴ *ᵥ X)) := by rw [hP'P, Matrix.one_mulVec]
        _ = Pᴴ *ᵥ ((P * TM * Pᴴ) *ᵥ X) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Pᴴ *ᵥ Y := by rw [hxy]
    have h2 : Pᴴ *ᵥ X = Tinv *ᵥ (Pᴴ *ᵥ Y) := by
      calc Pᴴ *ᵥ X = (Tinv * TM) *ᵥ (Pᴴ *ᵥ X) := by rw [hTinvT, Matrix.one_mulVec]
        _ = Tinv *ᵥ (TM *ᵥ (Pᴴ *ᵥ X)) := by rw [← Matrix.mulVec_mulVec]
        _ = Tinv *ᵥ (Pᴴ *ᵥ Y) := by rw [h1]
    calc X = (P * Pᴴ) *ᵥ X := by rw [hPP, Matrix.one_mulVec]
      _ = P *ᵥ (Pᴴ *ᵥ X) := by rw [Matrix.mulVec_mulVec]
      _ = P *ᵥ (Tinv *ᵥ (Pᴴ *ᵥ Y)) := by rw [h2]
  · intro hx
    rw [hx]
    dsimp only [Tinv]
    calc (P * TM * Pᴴ) *ᵥ (P *ᵥ ((G * D⁻¹) *ᵥ (Pᴴ *ᵥ Y)))
        = P *ᵥ (TM *ᵥ ((Pᴴ * P) *ᵥ ((G * D⁻¹) *ᵥ (Pᴴ *ᵥ Y)))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = P *ᵥ (TM *ᵥ ((G * D⁻¹) *ᵥ (Pᴴ *ᵥ Y))) := by rw [hP'P, Matrix.one_mulVec]
      _ = P *ᵥ ((TM * (G * D⁻¹)) *ᵥ (Pᴴ *ᵥ Y)) := by
            rw [Matrix.mulVec_mulVec (M := TM) (N := G * D⁻¹)]
      _ = (P * Pᴴ) *ᵥ Y := by rw [hTTinv, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      _ = Y := by rw [hPP, Matrix.one_mulVec]

/-- Operator-form multi-mode Sylvester solver equivalence stated directly on `nModeKronSumMap A`. -/
theorem nModeKronSumMap_solve_iff {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K] [StarRing K]
    (A U T : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) K)
    (hU : ∀ k, U k ∈ unitaryGroup (Fin (n k)) K)
    (hT : ∀ k, (T k).IsUpperTriangular)
    (hA : ∀ k, A k = U k * T k * (U k)ᴴ)
    (hsum : ∀ σ : (k : Fin d) → Fin (n k), (∑ k, T k (σ k) (σ k)) ≠ 0)
    (X Y : ((k : Fin d) → Fin (n k)) → K) :
    nModeKronSumMap A X = Y ↔
      X = nModeTensorSolver U T (∏ k, n k) Y := by
  rw [← nModeKronSumMatrix_mulVec_eq_nModeKronSumMap]
  exact nModeKroneckerSum_solve_iff A U T hU hT hA hsum X Y

/-- Unconditional complex Schur existence and uniqueness form of the `d`-factor Kronecker-sum
solver for arbitrary square matrices `A k : Matrix (Fin (n k)) (Fin (n k)) ℂ`. -/
theorem nModeKroneckerSum_solve_of_schur {d : ℕ} {n : Fin d → ℕ}
    (A : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    ∃ U T : (∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) ℂ),
      (∀ k, U k ∈ unitaryGroup (Fin (n k)) ℂ) ∧
      (∀ k, (T k).IsUpperTriangular) ∧
      (∀ k, A k = U k * T k * (U k)ᴴ) ∧
      ((∀ σ : (k : Fin d) → Fin (n k), (∑ k, T k (σ k) (σ k)) ≠ 0) →
        ∀ Y : ((k : Fin d) → Fin (n k)) → ℂ,
          (∃! X : ((k : Fin d) → Fin (n k)) → ℂ, nModeKronSumMap A X = Y) ∧
            nModeKronSumMap A (nModeTensorSolver U T (∏ k, n k) Y) = Y) := by
  have hschur : ∀ k : Fin d, ∃ U ∈ unitaryGroup (Fin (n k)) ℂ,
      (star U * A k * U).IsUpperTriangular :=
    fun k ↦ Matrix.exists_mem_unitaryGroup_isUpperTriangular (A k)
  choose U hU hT using hschur
  let T : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun k ↦ star (U k) * A k * U k
  have hA : ∀ k, A k = U k * T k * (U k)ᴴ := fun k ↦ by
    have hu : U k * (U k)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hU k)
    simp only [T, star_eq_conjTranspose, Matrix.mul_assoc, hu, Matrix.mul_one]
    rw [← Matrix.mul_assoc (U k), hu, Matrix.one_mul]
  refine ⟨U, T, hU, hT, hA, ?_⟩
  intro hsum Y
  have hsol : nModeKronSumMap A (nModeTensorSolver U T (∏ k, n k) Y) = Y :=
    (nModeKronSumMap_solve_iff A U T hU hT hA hsum _ Y).mpr rfl
  refine ⟨⟨nModeTensorSolver U T (∏ k, n k) Y, hsol, fun X hX ↦ ?_⟩, hsol⟩
  exact (nModeKronSumMap_solve_iff A U T hU hT hA hsum X Y).mp hX

end NModeRemark

end Papers.arxiv_2410_04026
