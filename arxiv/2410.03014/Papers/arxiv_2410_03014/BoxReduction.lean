module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Yang, Trevor Hastie, "A Fast
   Coordinate Descent Method for High-Dimensional Non-Negative Least Squares using a Unified
   Sparse Regression Framework", arXiv:2410.03014 (v1), https://arxiv.org/abs/2410.03014.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03014.Defs
public import PaperLib.Optimization.Convex.PolyhedralRegression.Basic

import PaperLib.Optimization.Convex.PolyhedralRegression.Sparsity

/-!
# Box-Constrained Polyhedral Reduction Helpers (arXiv:2410.03014v1)

Shared matrix-rank, diagonal sign-flip, full-dimensional polyhedral least-squares, and
box-inequality-simplex (`box_isls_sparse`) reduction lemmas used across `SparseModels.lean` and
`LassoModels.lean` for James Yang and Trevor Hastie, *A Fast Coordinate Descent Method for
High-Dimensional Non-Negative Least Squares using a Unified Sparse Regression Framework*
(`arXiv:2410.03014v1`).

## Main declarations

- `Papers.arxiv_2410_03014.rank_le_card_cols`
- `Papers.arxiv_2410_03014.mul_diagonal_sign_mulVec`,
  `Papers.arxiv_2410_03014.mul_diagonal_sign_mulVec_cancel`,
  `Papers.arxiv_2410_03014.rank_mul_diagonal_sign`
- `Papers.arxiv_2410_03014.rank_submatrix_cols_le`
- `Papers.arxiv_2410_03014.polyhedral_reg_sparse_fullDim`
- `Papers.arxiv_2410_03014.box_isls_sparse`

## Source correspondence

- Section 3.3 (Corollaries 3.10, 3.11, 3.12, and 3.13): shared full-dimensional polyhedral
  regression wrapper and box-constrained inequality-simplex reduction.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2410_03014

/-! ### Matrix rank and diagonal sign-flip helpers -/

section RankAndSignHelpers

private lemma rank_submatrix_empty {m n p : Type*} [IsEmpty m] [Fintype p]
    (A : Matrix n p ℝ) (f : m → n) :
    (A.submatrix f id).rank = 0 := by
  rw [Matrix.rank, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  rintro _ ⟨v, rfl⟩
  ext i
  exact (IsEmpty.false i).elim

/-- The rank of a matrix `X : Matrix n p ℝ` is at most the number of columns `Fintype.card p`. -/
lemma rank_le_card_cols {n p : Type*} [Fintype p] (X : Matrix n p ℝ) :
    X.rank ≤ Fintype.card p := by
  have hrn := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [← Matrix.rank, Module.finrank_pi ℝ] at hrn
  omega

/-- Action of `X * Matrix.diagonal s` on a vector `γ`. -/
lemma mul_diagonal_sign_mulVec {n p : Type*} [Fintype p] [DecidableEq p]
    (X : Matrix n p ℝ) (s : p → ℝ) (γ : p → ℝ) :
    (X * Matrix.diagonal s) *ᵥ γ = X *ᵥ (fun j ↦ s j * γ j) := by
  rw [← Matrix.mulVec_mulVec]
  congr 1
  ext j
  simp [Matrix.mulVec_diagonal]

/-- Involution cancellation of `(X * Matrix.diagonal s) *ᵥ (fun j ↦ s j * γ j)` when
`s j * s j = 1` everywhere. -/
lemma mul_diagonal_sign_mulVec_cancel {n p : Type*} [Fintype p] [DecidableEq p]
    (X : Matrix n p ℝ) (s : p → ℝ) (hs : ∀ j, s j * s j = 1) (γ : p → ℝ) :
    (X * Matrix.diagonal s) *ᵥ (fun j ↦ s j * γ j) = X *ᵥ γ := by
  rw [mul_diagonal_sign_mulVec]
  congr 1
  ext j
  rw [← mul_assoc, hs j, one_mul]

/-- Multiplying on the right by an involutive diagonal sign matrix preserves `Matrix.rank`. -/
lemma rank_mul_diagonal_sign {n p : Type*} [Fintype p] [DecidableEq p]
    (X : Matrix n p ℝ) (s : p → ℝ) (hs : ∀ j, s j * s j = 1) :
    (X * Matrix.diagonal s).rank = X.rank := by
  have hrange : LinearMap.range (X * Matrix.diagonal s).mulVecLin =
      LinearMap.range X.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      rw [LinearMap.mem_range]
      exact ⟨fun j ↦ s j * u j, by simp [mul_diagonal_sign_mulVec]⟩
    · rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_range]
      exact ⟨fun j ↦ s j * v j, by simp [mul_diagonal_sign_mulVec_cancel X s hs]⟩
  rw [Matrix.rank, Matrix.rank, hrange]

/-- Selecting a subset of columns does not increase matrix rank. -/
lemma rank_submatrix_cols_le {n p q : Type*} [Fintype p] [Fintype q]
    (X : Matrix n p ℝ) (f : q → p) :
    (X.submatrix id f).rank ≤ X.rank := by
  classical
  have hrange : LinearMap.range (X.submatrix id f).mulVecLin ≤
      LinearMap.range X.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun k ↦ ∑ j : q, if f j = k then v j else 0, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  exact Submodule.finrank_mono hrange

/-- Sparse optimal polyhedral least-squares attainment when `A.polyhedronMaxAffineSet b = ∅`
and `LinearMap.ker A.mulVecLin = ⊥`. -/
theorem polyhedral_reg_sparse_fullDim
    {m n p : Type*} [Finite m] [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ)
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hS : A.polyhedronMaxAffineSet b = ∅)
    (hkerA : LinearMap.ker A.mulVecLin = ⊥)
    (y : n → ℝ) :
    ∃ (βhat : p → ℝ) (T : Finset {i // i ∉ A.polyhedronMaxAffineSet b}),
      βhat ∈ A.halfspacePolyhedron b ∧
      (∀ β ∈ A.halfspacePolyhedron b,
        leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β) ∧
      (∀ i ∈ T, (A *ᵥ βhat) i.1 = b i.1) ∧
      T.card = Fintype.card p - X.rank := by
  classical
  let S := A.polyhedronMaxAffineSet b
  have hEmptyS : IsEmpty S :=
    ⟨fun ⟨i, hi⟩ ↦ by change i ∈ A.polyhedronMaxAffineSet b at hi; rw [hS] at hi; exact hi⟩
  have hAS_rank : (A.submatrix (Subtype.val : S → m) id).rank = 0 :=
    rank_submatrix_empty A Subtype.val
  have hdim : Fintype.card p = A.polyhedronDim b := by
    rw [Matrix.polyhedronDim_def, hAS_rank, Nat.sub_zero]
  have hVker : LinearMap.ker (1 : Matrix p p ℝ).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    simpa [LinearMap.mem_ker] using hu
  have hVA : (A.submatrix (Subtype.val : S → m) id) * (1 : Matrix p p ℝ) = 0 := by
    ext ⟨i, hi⟩
    exact (hEmptyS.false ⟨i, hi⟩).elim
  have hker_compl : LinearMap.ker
      (A.submatrix (Subtype.val : {i // i ∉ S} → m) id *
        (1 : Matrix p p ℝ)).mulVecLin = ⊥ := by
    rw [Matrix.mul_one, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
    have huA : u ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i
      exact congrFun hu ⟨i, fun hi ↦ hEmptyS.false ⟨i, hi⟩⟩
    rwa [hkerA, Submodule.mem_bot] at huA
  have hker : LinearMap.ker (X * (1 : Matrix p p ℝ)).mulVecLin ⊓
      LinearMap.ker (A.submatrix (Subtype.val : {i // i ∉ S} → m) id *
        (1 : Matrix p p ℝ)).mulVecLin = ⊥ := by
    rw [hker_compl, inf_bot_eq]
  obtain ⟨βhat, T, hβhat, hmin, hT, _, _, hcard, _⟩ :=
    PaperLib.Matrix.exists_sparse_polyhedral_least_squares
      X A b hne (1 : Matrix p p ℝ) hdim hVker hVA hker y
  refine ⟨βhat, T, hβhat, fun β hβ ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · rw [leastSquaresLoss_eq_withLp, leastSquaresLoss_eq_withLp]
    exact hmin β hβ
  · exact (Matrix.mem_polyhedronBindingSet_iff).mp (hT i hi)
  · rw [hcard, ← hdim, Matrix.mul_one]

end RankAndSignHelpers

/-! ### Box-constrained inequality-simplex sparse reduction -/

section BoxReduction

private noncomputable def boxLift {p : Type*} (ℓ u : p → ℝ)
    (β' : {j : p // ℓ j < u j} → ℝ) : p → ℝ :=
  let _ := Classical.propDecidable
  fun j ↦ if h : ℓ j < u j then β' ⟨j, h⟩ else ℓ j

private def boxRestrict {p : Type*} (ℓ u : p → ℝ)
    (β : p → ℝ) : {j : p // ℓ j < u j} → ℝ :=
  fun j ↦ β j.1

private def boxReducedMatrix {n p : Type*} (X : Matrix n p ℝ) (ℓ u : p → ℝ) :
    Matrix n {j : p // ℓ j < u j} ℝ :=
  X.submatrix id Subtype.val

private noncomputable def boxReducedVec {n p : Type*} [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (ℓ u : p → ℝ) : n → ℝ :=
  let _ := Classical.propDecidable
  fun i ↦ y i - ∑ j : p, if ℓ j < u j then 0 else X i j * ℓ j

private lemma boxLift_mem_box_iff {p : Type*} {ℓ u : p → ℝ} (hℓu : ℓ ≤ u)
    (β' : {j : p // ℓ j < u j} → ℝ) :
    (ℓ ≤ boxLift ℓ u β' ∧ boxLift ℓ u β' ≤ u) ↔
      ((fun j : {j : p // ℓ j < u j} ↦ ℓ j.1) ≤ β' ∧
        β' ≤ (fun j : {j : p // ℓ j < u j} ↦ u j.1)) := by
  classical
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ by simpa [boxLift, j.2] using h1 j.1,
      fun j ↦ by simpa [boxLift, j.2] using h2 j.1⟩, fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
  · dsimp only [boxLift]
    split_ifs with hj
    · exact h1 ⟨j, hj⟩
    · exact le_rfl
  · dsimp only [boxLift]
    split_ifs with hj
    · exact h2 ⟨j, hj⟩
    · exact hℓu j

private lemma boxLift_boxRestrict_eq {p : Type*} {ℓ u β : p → ℝ}
    (h1 : ℓ ≤ β) (h2 : β ≤ u) :
    boxLift ℓ u (boxRestrict ℓ u β) = β := by
  classical
  ext j
  by_cases hj : ℓ j < u j
  · simp [boxLift, boxRestrict, hj]
  · have heq : β j = ℓ j := le_antisymm ((h2 j).trans (le_of_not_gt hj)) (h1 j)
    simp [boxLift, hj, heq]

private lemma sum_subtype_ite {p : Type*} [Fintype p] (P : p → Prop) [DecidablePred P]
    (f : {j : p // P j} → ℝ) :
    (∑ j : p, if h : P j then f ⟨j, h⟩ else 0) = ∑ j : {j : p // P j}, f j := by
  have h1 : (∑ j : p, if h : P j then f ⟨j, h⟩ else 0) =
      ∑ j ∈ Finset.univ.filter P, if h : P j then f ⟨j, h⟩ else 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl
  rw [h1, ← Finset.sum_coe_sort (Finset.univ.filter P)]
  let e : {j : p // P j} ≃ ↥(Finset.univ.filter P) :=
    { toFun := fun j ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, j.2⟩⟩
      invFun := fun j ↦ ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.sum_equiv e _ _ fun j ↦ by simp [e, j.2]).symm

private lemma leastSquaresLoss_boxLift {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (ℓ u : p → ℝ)
    (β' : {j : p // ℓ j < u j} → ℝ) :
    leastSquaresLoss X y (boxLift ℓ u β') =
      leastSquaresLoss (boxReducedMatrix X ℓ u) (boxReducedVec X y ℓ u) β' := by
  classical
  rw [leastSquaresLoss_apply, leastSquaresLoss_apply]
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hmul : (X *ᵥ boxLift ℓ u β') i =
      (boxReducedMatrix X ℓ u *ᵥ β') i + ∑ j : p, if ℓ j < u j then 0 else X i j * ℓ j := by
    simp only [Matrix.mulVec, dotProduct, boxLift, boxReducedMatrix, Matrix.submatrix_apply, id_eq]
    have hsplit : (∑ j : p, X i j * if h : ℓ j < u j then β' ⟨j, h⟩ else ℓ j) =
        (∑ j : p, if h : ℓ j < u j then X i j * β' ⟨j, h⟩ else 0) +
          ∑ j : p, if ℓ j < u j then 0 else X i j * ℓ j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hsplit, sum_subtype_ite (fun j ↦ ℓ j < u j) (fun j ↦ X i j.1 * β' j)]
  dsimp only [boxReducedVec]
  rw [hmul]
  ring_nf

private lemma sum_boxLift {p : Type*} [Fintype p] (ℓ u : p → ℝ)
    (β' : {j : p // ℓ j < u j} → ℝ) :
    (∑ j : p, boxLift ℓ u β' j) =
      (∑ j : {j : p // ℓ j < u j}, β' j) + ∑ j : p, if ℓ j < u j then 0 else ℓ j := by
  classical
  dsimp only [boxLift]
  have hsplit : (∑ j : p, if h : ℓ j < u j then β' ⟨j, h⟩ else ℓ j) =
      (∑ j : p, if h : ℓ j < u j then β' ⟨j, h⟩ else 0) +
        ∑ j : p, if ℓ j < u j then 0 else ℓ j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hsplit, sum_subtype_ite (fun j ↦ ℓ j < u j) β']

private lemma card_bvlsInteriorSupport_boxLift {p : Type*} [Fintype p] (ℓ u : p → ℝ)
    (β' : {j : p // ℓ j < u j} → ℝ) :
    (bvlsInteriorSupport ℓ u (boxLift ℓ u β')).card =
      (bvlsInteriorSupport (fun j : {j : p // ℓ j < u j} ↦ ℓ j.1)
        (fun j : {j : p // ℓ j < u j} ↦ u j.1) β').card := by
  classical
  have heq : bvlsInteriorSupport ℓ u (boxLift ℓ u β') =
      (bvlsInteriorSupport (fun j : {j : p // ℓ j < u j} ↦ ℓ j.1)
        (fun j : {j : p // ℓ j < u j} ↦ u j.1) β').map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext j
    simp only [mem_bvlsInteriorSupport_iff, Finset.mem_map, Function.Embedding.coeFn_mk,
      Subtype.exists]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨j, h1.trans h2, ⟨by simpa [boxLift, h1.trans h2] using h1,
      by simpa [boxLift, h1.trans h2] using h2⟩, rfl⟩, ?_⟩
    rintro ⟨k, hk, ⟨h1, h2⟩, rfl⟩
    exact ⟨by simpa [boxLift, hk] using h1, by simpa [boxLift, hk] using h2⟩
  rw [heq, Finset.card_map]

private lemma exists_neg_sum_nonpos_ker {n p : Type*} [Fintype p]
    (X : Matrix n p ℝ) (I : Finset p) (hcard : X.rank < I.card) :
    ∃ v : p → ℝ, (∀ j ∉ I, v j = 0) ∧ X *ᵥ v = 0 ∧ (∑ j : p, v j ≤ 0) ∧
      ∃ j₀ ∈ I, v j₀ < 0 := by
  classical
  let X_I : Matrix n ↥I ℝ := X.submatrix id Subtype.val
  have hXI_rank : X_I.rank ≤ X.rank := rank_submatrix_cols_le X Subtype.val
  have hrn := LinearMap.finrank_range_add_finrank_ker X_I.mulVecLin
  rw [← Matrix.rank, Module.finrank_pi ℝ, Fintype.card_coe] at hrn
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker X_I.mulVecLin) := by
    change X_I.rank + Module.finrank ℝ (LinearMap.ker X_I.mulVecLin) = I.card at hrn
    omega
  have hker_ne : LinearMap.ker X_I.mulVecLin ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let w : ↥I → ℝ := if ∑ j : ↥I, v₀ j ≤ 0 then v₀ else -v₀
  have hw_mem : w ∈ LinearMap.ker X_I.mulVecLin := by
    dsimp only [w]
    split_ifs
    · exact hv₀_mem
    · exact Submodule.neg_mem _ hv₀_mem
  have hw_ne : w ≠ 0 := by
    dsimp only [w]
    split_ifs
    · exact hv₀_ne
    · exact neg_ne_zero.mpr hv₀_ne
  have hw_sum : ∑ j : ↥I, w j ≤ 0 := by
    dsimp only [w]
    split_ifs with h
    · exact h
    · simp_rw [Pi.neg_apply, Finset.sum_neg_distrib]
      linarith
  have hw_neg : ∃ j₀ : ↥I, w j₀ < 0 := by
    by_contra hno
    push Not at hno
    have hsum0 : (∑ j : ↥I, w j) = 0 :=
      le_antisymm hw_sum (Finset.sum_nonneg fun j _ ↦ hno j)
    have hw0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hno j).mp hsum0
    exact hw_ne (funext fun j ↦ hw0 j (Finset.mem_univ j))
  obtain ⟨j₀, hj₀_neg⟩ := hw_neg
  have hsum_finset (f : ↥I → ℝ) :
      (∑ j : p, if h : j ∈ I then f ⟨j, h⟩ else 0) = ∑ j : ↥I, f j := by
    rw [sum_subtype_ite (fun j ↦ j ∈ I) f]
    convert rfl
  refine ⟨fun j ↦ if h : j ∈ I then w ⟨j, h⟩ else 0,
    fun j hj ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hj, ?_, ?_,
    j₀.1, j₀.2, by simpa [j₀.2] using hj₀_neg⟩
  · ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsplit : (∑ j : p, X i j * if h : j ∈ I then w ⟨j, h⟩ else 0) =
        ∑ j : p, if h : j ∈ I then X i j * w ⟨j, h⟩ else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hsplit, hsum_finset (fun j ↦ X i j.1 * w j)]
    simpa [X_I, Matrix.mulVec, dotProduct] using congrFun (LinearMap.mem_ker.mp hw_mem) i
  · rw [hsum_finset w]
    exact hw_sum

private lemma box_isls_simplex_drop_coord
    {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (ℓ u : p → ℝ) (C : ℝ)
    (γhat : p → ℝ)
    (hfeas : ℓ ≤ γhat ∧ γhat ≤ u ∧ ∑ j : p, γhat j ≤ C)
    (hmin : ∀ γ : p → ℝ, ℓ ≤ γ → γ ≤ u → ∑ j : p, γ j ≤ C →
      leastSquaresLoss X y γhat ≤ leastSquaresLoss X y γ)
    (hcard : (bvlsInteriorSupport ℓ u γhat).card = X.rank + 1) :
    ∃ γtilde : p → ℝ,
      (ℓ ≤ γtilde ∧ γtilde ≤ u ∧ ∑ j : p, γtilde j ≤ C) ∧
      (∀ γ : p → ℝ, ℓ ≤ γ → γ ≤ u → ∑ j : p, γ j ≤ C →
        leastSquaresLoss X y γtilde ≤ leastSquaresLoss X y γ) ∧
      (bvlsInteriorSupport ℓ u γtilde).card ≤ X.rank := by
  classical
  let I : Finset p := bvlsInteriorSupport ℓ u γhat
  obtain ⟨v, hv_supp, hv_X, hv_sum, j₀, hj₀I, hj₀_neg⟩ :=
    exists_neg_sum_nonpos_ker X I (by dsimp only [I]; omega)
  let K : Finset p := I.filter (fun j ↦ v j ≠ 0)
  have hj₀K : j₀ ∈ K := Finset.mem_filter.mpr ⟨hj₀I, hj₀_neg.ne⟩
  let step : p → ℝ := fun j ↦
    if v j < 0 then (γhat j - ℓ j) / (-v j) else (u j - γhat j) / v j
  have hstep_pos : ∀ j ∈ K, 0 < step j := by
    intro j hjK
    obtain ⟨hjI, hj_ne⟩ := Finset.mem_filter.mp hjK
    obtain ⟨hℓj, huj⟩ := (mem_bvlsInteriorSupport_iff).mp hjI
    dsimp only [step]
    split_ifs with hvj
    · exact div_pos (sub_pos.mpr hℓj) (neg_pos.mpr hvj)
    · exact div_pos (sub_pos.mpr huj) (lt_of_le_of_ne (le_of_not_gt hvj) hj_ne.symm)
  obtain ⟨jStar, hjStarK, hmin_step⟩ := K.exists_min_image step ⟨j₀, hj₀K⟩
  let t : ℝ := step jStar
  have ht_pos : 0 < t := hstep_pos jStar hjStarK
  let γtilde : p → ℝ := γhat + t • v
  have hγtilde_box : ℓ ≤ γtilde ∧ γtilde ≤ u := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> dsimp only [γtilde] <;>
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · by_cases hjI : j ∈ I
      · by_cases hvj0 : v j = 0
        · rw [hvj0, mul_zero, add_zero]; exact hfeas.1 j
        · have htle := hmin_step j (Finset.mem_filter.mpr ⟨hjI, hvj0⟩)
          change t ≤ step j at htle
          rcases lt_or_ge (v j) 0 with hvj_neg | hvj_nonneg
          · have hsplit : step j = (γhat j - ℓ j) / (-v j) := by
              dsimp only [step]
              split_ifs with hlt
              · rfl
              · exact absurd hvj_neg hlt
            rw [hsplit] at htle
            have hmul := (le_div_iff₀ (neg_pos.mpr hvj_neg)).mp htle
            linarith
          · have hmul := mul_nonneg ht_pos.le hvj_nonneg
            linarith [hfeas.1 j]
      · rw [hv_supp j hjI, mul_zero, add_zero]; exact hfeas.1 j
    · by_cases hjI : j ∈ I
      · by_cases hvj0 : v j = 0
        · rw [hvj0, mul_zero, add_zero]; exact hfeas.2.1 j
        · have htle := hmin_step j (Finset.mem_filter.mpr ⟨hjI, hvj0⟩)
          change t ≤ step j at htle
          rcases lt_or_ge (v j) 0 with hvj_neg | hvj_nonneg
          · have hmul := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hvj_neg.le
            linarith [hfeas.2.1 j]
          · have hsplit : step j = (u j - γhat j) / v j := by
              dsimp only [step]
              split_ifs with hlt
              · exact absurd hvj_nonneg (not_le.mpr hlt)
              · rfl
            rw [hsplit] at htle
            have hvpos : 0 < v j := lt_of_le_of_ne hvj_nonneg (Ne.symm hvj0)
            have hmul := (le_div_iff₀ hvpos).mp htle
            linarith
      · rw [hv_supp j hjI, mul_zero, add_zero]; exact hfeas.2.1 j
  have hγtilde_sum : ∑ j : p, γtilde j ≤ C := by
    have hsum_eq : (∑ j : p, γtilde j) = (∑ j : p, γhat j) + t * ∑ j : p, v j := by
      simp only [γtilde, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
    have hmul_le := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hv_sum
    linarith [hfeas.2.2]
  have hγtilde_X : X *ᵥ γtilde = X *ᵥ γhat := by
    dsimp only [γtilde]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv_X, smul_zero, add_zero]
  have hsub : bvlsInteriorSupport ℓ u γtilde ⊆ I.erase jStar := by
    intro j hj
    rw [mem_bvlsInteriorSupport_iff] at hj
    have hj_ne : j ≠ jStar := by
      intro hjj
      rw [hjj] at hj
      obtain ⟨_, hjStar_ne⟩ := Finset.mem_filter.mp hjStarK
      have hγj : γtilde jStar = γhat jStar + t * v jStar := rfl
      dsimp only [t, step] at hγj
      split_ifs at hγj with hvneg
      · have hcancel := div_mul_cancel₀ (γhat jStar - ℓ jStar) (neg_ne_zero.mpr hvneg.ne)
        linarith [hj.1]
      · have hcancel := div_mul_cancel₀ (u jStar - γhat jStar) hjStar_ne
        linarith [hj.2]
    have hjI : j ∈ I := by
      by_contra hj_not
      have hγj : γtilde j = γhat j := by
        dsimp only [γtilde]
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv_supp j hj_not, mul_zero, add_zero]
      rw [hγj] at hj
      exact hj_not ((mem_bvlsInteriorSupport_iff).mpr hj)
    exact Finset.mem_erase.mpr ⟨hj_ne, hjI⟩
  have hcard_le : (bvlsInteriorSupport ℓ u γtilde).card ≤ X.rank := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hjStarK).1] at h1
    dsimp only [I] at h1
    omega
  refine ⟨γtilde, ⟨hγtilde_box.1, hγtilde_box.2, hγtilde_sum⟩, fun γ g1 g2 g3 ↦ ?_, hcard_le⟩
  have hloss_eq : leastSquaresLoss X y γtilde = leastSquaresLoss X y γhat := by
    simp only [leastSquaresLoss_apply, hγtilde_X]
  rw [hloss_eq]
  exact hmin γ g1 g2 g3

private lemma box_isls_maxAffineSet_empty {p : Type*} [Fintype p] [DecidableEq p]
    {ℓ u : p → ℝ} {C : ℝ} (hstrict : ∀ j, ℓ j < u j) (hClt : ∑ j : p, ℓ j < C) :
    let A : Matrix (p ⊕ p ⊕ Unit) p ℝ :=
      Matrix.of fun i k ↦ match i with
        | Sum.inl j => if j = k then -1 else 0
        | Sum.inr (Sum.inl j) => if j = k then 1 else 0
        | Sum.inr (Sum.inr ()) => 1
    let b : p ⊕ p ⊕ Unit → ℝ := Sum.elim (-ℓ) (Sum.elim u (fun _ ↦ C))
    A.polyhedronMaxAffineSet b = ∅ := by
  classical
  intro A b
  have hℓu : ℓ ≤ u := fun j ↦ (hstrict j).le
  have hrow_inl (γ : p → ℝ) (j : p) : (A *ᵥ γ) (Sum.inl j) = -γ j := by
    simp [A, Matrix.mulVec, dotProduct]
  have hrow_inr1 (γ : p → ℝ) (j : p) : (A *ᵥ γ) (Sum.inr (Sum.inl j)) = γ j := by
    simp [A, Matrix.mulVec, dotProduct]
  have hrow_inr2 (γ : p → ℝ) : (A *ᵥ γ) (Sum.inr (Sum.inr ())) = ∑ j : p, γ j := by
    simp [A, Matrix.mulVec, dotProduct]
  have hmem (γ : p → ℝ) : γ ∈ A.halfspacePolyhedron b ↔ ℓ ≤ γ ∧ γ ≤ u ∧ ∑ j : p, γ j ≤ C := by
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    constructor
    · intro hγ
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
      · have hj := hγ (Sum.inl j); rw [hrow_inl] at hj; simpa [b] using hj
      · have hj := hγ (Sum.inr (Sum.inl j)); rw [hrow_inr1] at hj; simpa [b] using hj
      · have hj := hγ (Sum.inr (Sum.inr ())); rw [hrow_inr2] at hj; simpa [b] using hj
    · rintro ⟨h1, h2, h3⟩ (j | j | ⟨⟩)
      · rw [hrow_inl]; simpa [b] using h1 j
      · rw [hrow_inr1]; simpa [b] using h2 j
      · rw [hrow_inr2]; simpa [b] using h3
  ext i
  simp only [Matrix.mem_polyhedronMaxAffineSet_iff, Set.mem_empty_iff_false, iff_false, not_forall]
  rcases i with j | j | ⟨⟩
  · let ε : ℝ := min (u j - ℓ j) (C - ∑ k : p, ℓ k)
    have hε_pos : 0 < ε := lt_min (sub_pos.mpr (hstrict j)) (sub_pos.mpr hClt)
    let γ : p → ℝ := Function.update ℓ j (ℓ j + ε)
    refine ⟨γ, (hmem γ).mpr ⟨fun k ↦ ?_, fun k ↦ ?_, ?_⟩, ?_⟩
    · by_cases hkj : k = j <;> simp [γ, hkj, hε_pos.le]
    · by_cases hkj : k = j
      · subst hkj; simp only [γ, Function.update_self]
        linarith [min_le_left (u k - ℓ k) (C - ∑ r, ℓ r)]
      · simp [γ, hkj, hℓu k]
    · have hsum : (∑ k : p, γ k) = (∑ k : p, ℓ k) + ε := by
        rw [← Finset.add_sum_erase _ γ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ ℓ (Finset.mem_univ j)]
        have hself : γ j = ℓ j + ε := Function.update_self j (ℓ j + ε) ℓ
        have hrest : (∑ k ∈ Finset.univ.erase j, γ k) = ∑ k ∈ Finset.univ.erase j, ℓ k :=
          Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ ℓ
        rw [hself, hrest]
        ring
      linarith [min_le_right (u j - ℓ j) (C - ∑ k : p, ℓ k)]
    · rw [hrow_inl]
      simp only [b, Sum.elim_inl, Pi.neg_apply, neg_inj, γ, Function.update_self]
      linarith
  · refine ⟨ℓ, (hmem ℓ).mpr ⟨le_rfl, hℓu, hClt.le⟩, ?_⟩
    rw [hrow_inr1]
    simp only [b, Sum.elim_inr, Sum.elim_inl]
    exact (hstrict j).ne
  · refine ⟨ℓ, (hmem ℓ).mpr ⟨le_rfl, hℓu, hClt.le⟩, ?_⟩
    rw [hrow_inr2]
    simp only [b, Sum.elim_inr]
    exact hClt.ne

private lemma box_isls_sparse_strict {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → ℝ} {C : ℝ}
    (hstrict : ∀ j, ℓ j < u j) (hC : ∑ j : p, ℓ j ≤ C) :
    ∃ γhat : p → ℝ,
      (ℓ ≤ γhat ∧ γhat ≤ u ∧ ∑ j : p, γhat j ≤ C) ∧
      (∀ γ : p → ℝ, ℓ ≤ γ → γ ≤ u → ∑ j : p, γ j ≤ C →
        leastSquaresLoss X y γhat ≤ leastSquaresLoss X y γ) ∧
      (bvlsInteriorSupport ℓ u γhat).card ≤ X.rank := by
  classical
  have hℓu : ℓ ≤ u := fun j ↦ (hstrict j).le
  rcases eq_or_lt_of_le hC with _ | hClt
  · refine ⟨ℓ, ⟨le_rfl, hℓu, hC⟩, fun γ g1 _ g3 ↦ ?_, ?_⟩
    · have hdiff : (∑ j : p, (γ j - ℓ j)) = 0 :=
        le_antisymm (by rw [Finset.sum_sub_distrib]; linarith)
          (Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (g1 j))
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (g1 j)).mp hdiff
      rw [funext fun j ↦ sub_eq_zero.mp (h0 j (Finset.mem_univ j))]
    · have hempty : bvlsInteriorSupport ℓ u ℓ = ∅ := by ext j; simp
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  · let A : Matrix (p ⊕ p ⊕ Unit) p ℝ :=
      Matrix.of fun i k ↦ match i with
        | Sum.inl j => if j = k then -1 else 0
        | Sum.inr (Sum.inl j) => if j = k then 1 else 0
        | Sum.inr (Sum.inr ()) => 1
    let b : p ⊕ p ⊕ Unit → ℝ := Sum.elim (-ℓ) (Sum.elim u (fun _ ↦ C))
    have hrow_inl (γ : p → ℝ) (j : p) : (A *ᵥ γ) (Sum.inl j) = -γ j := by
      simp [A, Matrix.mulVec, dotProduct]
    have hrow_inr1 (γ : p → ℝ) (j : p) : (A *ᵥ γ) (Sum.inr (Sum.inl j)) = γ j := by
      simp [A, Matrix.mulVec, dotProduct]
    have hrow_inr2 (γ : p → ℝ) : (A *ᵥ γ) (Sum.inr (Sum.inr ())) = ∑ j : p, γ j := by
      simp [A, Matrix.mulVec, dotProduct]
    have hmem_iff (γ : p → ℝ) :
        γ ∈ A.halfspacePolyhedron b ↔ ℓ ≤ γ ∧ γ ≤ u ∧ ∑ j : p, γ j ≤ C := by
      rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
      constructor
      · intro hγ
        refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
        · have hj := hγ (Sum.inl j); rw [hrow_inl] at hj; simpa [b] using hj
        · have hj := hγ (Sum.inr (Sum.inl j)); rw [hrow_inr1] at hj; simpa [b] using hj
        · have hj := hγ (Sum.inr (Sum.inr ())); rw [hrow_inr2] at hj; simpa [b] using hj
      · rintro ⟨h1, h2, h3⟩ (j | j | ⟨⟩)
        · rw [hrow_inl]; simpa [b] using h1 j
        · rw [hrow_inr1]; simpa [b] using h2 j
        · rw [hrow_inr2]; simpa [b] using h3
    have hne : (A.halfspacePolyhedron b).Nonempty := ⟨ℓ, (hmem_iff ℓ).mpr ⟨le_rfl, hℓu, hC⟩⟩
    have hS : A.polyhedronMaxAffineSet b = ∅ := box_isls_maxAffineSet_empty hstrict hClt
    have hkerA : LinearMap.ker A.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      ext j
      have hj := congrFun hv (Sum.inl j)
      rwa [hrow_inl, Pi.zero_apply, neg_eq_zero] at hj
    obtain ⟨γhat, T, hγhat, hmin, hT, hcard⟩ :=
      polyhedral_reg_sparse_fullDim X A b hne hS hkerA y
    obtain ⟨h1, h2, h3⟩ := (hmem_iff γhat).mp hγhat
    let Tlow : Finset p := Finset.univ.filter fun j ↦
      ∃ hi : Sum.inl j ∉ A.polyhedronMaxAffineSet b, (⟨Sum.inl j, hi⟩ : _) ∈ T
    let Thigh : Finset p := Finset.univ.filter fun j ↦
      ∃ hi : Sum.inr (Sum.inl j) ∉ A.polyhedronMaxAffineSet b,
        (⟨Sum.inr (Sum.inl j), hi⟩ : _) ∈ T
    have hT_le : T.card ≤ Tlow.card + Thigh.card + 1 := by
      let enc : p ⊕ p ⊕ Unit → Option (p ⊕ p) :=
        Sum.elim (fun j ↦ some (Sum.inl j)) (Sum.elim (fun j ↦ some (Sum.inr j)) (fun _ ↦ none))
      have henc_inj : Function.Injective enc := by
        rintro (a | a | ⟨⟩) (c | c | ⟨⟩) h <;>
          simp only [enc, Sum.elim_inl, Sum.elim_inr, Option.some.injEq,
            Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
        all_goals first | rfl | (subst h; rfl)
      let U : Finset (Option (p ⊕ p)) :=
        insert none (Tlow.image (some ∘ Sum.inl) ∪ Thigh.image (some ∘ Sum.inr))
      have hsub : T.image (enc ∘ Subtype.val) ⊆ U := by
        intro x hx
        obtain ⟨⟨i, hi⟩, hiT, rfl⟩ := Finset.mem_image.mp hx
        rcases i with j | j | ⟨⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi, hiT⟩)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi, hiT⟩)))
        · exact Finset.mem_insert_self none _
      rw [← Finset.card_image_of_injective T (henc_inj.comp Subtype.val_injective)]
      refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
      have h3' := (Finset.card_union_le (Tlow.image (some ∘ Sum.inl))
        (Thigh.image (some ∘ Sum.inr))).trans
        (add_le_add Finset.card_image_le Finset.card_image_le)
      omega
    have hdisj_lh : Disjoint Tlow Thigh := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      obtain ⟨hi1, hT1⟩ := (Finset.mem_filter.mp hj1).2
      obtain ⟨hi2, hT2⟩ := (Finset.mem_filter.mp hj2).2
      have hb1 := hT ⟨Sum.inl j, hi1⟩ hT1
      have hb2 := hT ⟨Sum.inr (Sum.inl j), hi2⟩ hT2
      rw [hrow_inl] at hb1
      rw [hrow_inr1] at hb2
      simp only [b, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_inj] at hb1 hb2
      linarith [hstrict j]
    have hdisj_int : Disjoint (bvlsInteriorSupport ℓ u γhat) (Tlow ∪ Thigh) := by
      rw [Finset.disjoint_left]
      intro j hjI hjU
      obtain ⟨g1, g2⟩ := (mem_bvlsInteriorSupport_iff).mp hjI
      rcases Finset.mem_union.mp hjU with hj1 | hj2
      · obtain ⟨hi1, hT1⟩ := (Finset.mem_filter.mp hj1).2
        have hb1 := hT ⟨Sum.inl j, hi1⟩ hT1
        rw [hrow_inl] at hb1
        simp only [b, Sum.elim_inl, Pi.neg_apply, neg_inj] at hb1
        linarith
      · obtain ⟨hi2, hT2⟩ := (Finset.mem_filter.mp hj2).2
        have hb2 := hT ⟨Sum.inr (Sum.inl j), hi2⟩ hT2
        rw [hrow_inr1] at hb2
        simp only [b, Sum.elim_inr, Sum.elim_inl] at hb2
        linarith
    have hsum_le : (bvlsInteriorSupport ℓ u γhat).card + (Tlow.card + Thigh.card) ≤
        Fintype.card p := by
      rw [← Finset.card_union_of_disjoint hdisj_lh, ← Finset.card_union_of_disjoint hdisj_int]
      exact Finset.card_le_univ _
    have hrank_le : X.rank ≤ Fintype.card p := rank_le_card_cols X
    have hI_le : (bvlsInteriorSupport ℓ u γhat).card ≤ X.rank + 1 := by omega
    rcases Nat.lt_or_eq_of_le hI_le with hlt | heq
    · exact ⟨γhat, ⟨h1, h2, h3⟩, fun γ g1 g2 g3 ↦ hmin γ ((hmem_iff γ).mpr ⟨g1, g2, g3⟩),
        Nat.lt_succ_iff.mp hlt⟩
    · exact box_isls_simplex_drop_coord X y ℓ u C γhat ⟨h1, h2, h3⟩
        (fun γ g1 g2 g3 ↦ hmin γ ((hmem_iff γ).mpr ⟨g1, g2, g3⟩)) heq

/-- Existence of a sparse box-and-sum-constrained least squares minimizer: for any feasible box
`ℓ ≤ u` and sum bound `∑ j, ℓ j ≤ C`, there exists a minimizer `γhat` with at most `X.rank`
strictly interior coordinates `ℓ j < γhat j < u j`. -/
theorem box_isls_sparse {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (ℓ u : p → ℝ) {C : ℝ}
    (hℓu : ℓ ≤ u) (hC : ∑ j : p, ℓ j ≤ C) :
    ∃ γhat : p → ℝ,
      (ℓ ≤ γhat ∧ γhat ≤ u ∧ ∑ j : p, γhat j ≤ C) ∧
      (∀ γ : p → ℝ, ℓ ≤ γ → γ ≤ u → ∑ j : p, γ j ≤ C →
        leastSquaresLoss X y γhat ≤ leastSquaresLoss X y γ) ∧
      (bvlsInteriorSupport ℓ u γhat).card ≤ X.rank := by
  classical
  let p' := {j : p // ℓ j < u j}
  let ℓ' : p' → ℝ := fun j ↦ ℓ j.1
  let u' : p' → ℝ := fun j ↦ u j.1
  let fixedSum : ℝ := ∑ j : p, if ℓ j < u j then 0 else ℓ j
  let C' : ℝ := C - fixedSum
  have hℓ_split : (∑ j : p, ℓ j) = (∑ j : p', ℓ' j) + fixedSum := by
    have hsplit : (∑ j : p, ℓ j) =
        (∑ j : p, if _ : ℓ j < u j then ℓ j else 0) + fixedSum := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hsplit, sum_subtype_ite (fun j ↦ ℓ j < u j) ℓ']
  have hC' : ∑ j : p', ℓ' j ≤ C' := by dsimp only [C']; linarith
  obtain ⟨γhat', ⟨h1', h2', h3'⟩, hmin', hcard'⟩ :=
    box_isls_sparse_strict (boxReducedMatrix X ℓ u) (boxReducedVec X y ℓ u)
      (fun j : p' ↦ j.2) hC'
  let γhat := boxLift ℓ u γhat'
  have hbox : ℓ ≤ γhat ∧ γhat ≤ u := (boxLift_mem_box_iff hℓu γhat').mpr ⟨h1', h2'⟩
  have hsum : ∑ j : p, γhat j ≤ C := by
    rw [sum_boxLift]
    change (∑ j : p', γhat' j) + fixedSum ≤ C
    linarith
  refine ⟨γhat, ⟨hbox.1, hbox.2, hsum⟩, fun γ g1 g2 g3 ↦ ?_, ?_⟩
  · have hrest3 : ∑ j : p', boxRestrict ℓ u γ j ≤ C' := by
      have heq := sum_boxLift ℓ u (boxRestrict ℓ u γ)
      rw [boxLift_boxRestrict_eq g1 g2] at heq
      dsimp only [C']
      linarith
    rw [leastSquaresLoss_boxLift, ← boxLift_boxRestrict_eq g1 g2, leastSquaresLoss_boxLift]
    exact hmin' (boxRestrict ℓ u γ) (fun j ↦ g1 j.1) (fun j ↦ g2 j.1) hrest3
  · rw [card_bvlsInteriorSupport_boxLift]
    exact hcard'.trans (rank_submatrix_cols_le X Subtype.val)

end BoxReduction

end Papers.arxiv_2410_03014
