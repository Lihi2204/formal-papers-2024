module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "Schmidt Decomposition of
   Multipartite States", arXiv:2411.02473 (v5), https://arxiv.org/abs/2411.02473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2411_02473.Defs

import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.Matrix.Normal
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Matrix Diagonalization, SVD, Commuting Gram Families, and Orthonormal Extensions

Formalizes the complex matrix background from Section 2 of `arXiv:2411.02473v5`: the unitary
spectral theorem for normal matrices, positive semidefiniteness and spectral coincidence of Gram
matrices `Aᴴ * A` and `A * Aᴴ`, square and rectangular singular value decompositions together with
the counterexample to arbitrary diagonalizing pairs, simultaneous unitary diagonalization of
commuting normal families, the counterexample and sharp repair for positively commuting matrix
families, scaled unitaries and their rectangular generalization, and orthonormal-basis extension
and Schmidt-support compression helpers.

## Main declarations

- `isUnitaryDiagonalizable_iff_isStarNormal`: spectral theorem for normal matrices.
- `posSemidef_conjTranspose_mul_self`, `posSemidef_mul_conjTranspose_self`,
  `filter_map_eigenvalues_conjTranspose_mul_self_eq`, `exists_unitary_rect_gram_diagonal_nonneg`,
  `exists_unitary_gram_eq_same_diagonal`: positive semidefiniteness, nonzero-spectrum
  coincidence, and rectangular/square Gram diagonalization.
- `exists_unitary_svd`, `exists_unitary_bidiagonalize_nonneg`, `hadamard2`,
  `counterexample_svd_arbitrary_diagonalizing_pair`: square and rectangular SVD plus the
  counterexample to arbitrary diagonalizing pairs.
- `isSimultaneouslyDiagonalizable_iff_pairwise_commute`,
  `isSimultaneouslyDiagonalizable_pair_iff_commute`: simultaneous diagonalization.
- `counterexample_positivelyCommutes_no_diagonalizingPair`,
  `exists_unitary_simultaneous_posSemidef_diagonalize`,
  `exists_unitary_simultaneous_gram_diagonalize_of_positivelyCommutes`: counterexample and sharp
  repair for positively commuting families.
- `isDiag_mul_conjTranspose_of_isScaledUnitary`,
  `isDiag_mul_conjTranspose_of_isRectScaledUnitary`, `isRectScaledUnitary_iff_isScaledUnitary`:
  scaled unitary diagonalization and square equivalence.
- `card_le_of_isOrthonormalVecFamily`, `exists_unitaryGroup_col_eq_of_isOrthonormalVecFamily`,
  `exists_unitaryGroup_row_eq_of_isOrthonormalVecFamily`, `exists_unitaryGroup_map_orthonormal`,
  `exists_hasSchmidtDecompOfRank_le_of_hasSchmidtDecompWithCoeffs`,
  `isSchmidtDecomposable_of_hasSchmidtDecompWithCoeffs`: orthonormal extension and Schmidt
  coefficient compression.

## Source correspondence

- `main.tex` (`arXiv:2411.02473v5`): Section 2 (lines 111–198).
- `counterexample_svd_arbitrary_diagonalizing_pair`: literal Theorem 3 at `main.tex:149–151`
  fails for `A = 1`, `P = 1`, `Q = hadamard2`.
- `counterexample_positivelyCommutes_no_diagonalizingPair`: literal Lemma 1 at `main.tex:170–178`
  fails for `![Matrix.single 0 0 1, Matrix.single 0 1 1]`; sharp repair proved in
  `exists_unitary_simultaneous_gram_diagonalize_of_positivelyCommutes`.
-/

public section

namespace Papers.arxiv_2411_02473

open scoped BigOperators ComplexOrder Matrix InnerProductSpace

/-! ### Private unitary and rectangular-SVD helpers -/

private theorem unitary_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.prop

private theorem conjTranspose_mul_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.prop

private theorem coe_star_unitary_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)ᴴ = (U : Matrix n n ℂ) := by
  change ((U : Matrix n n ℂ)ᴴ)ᴴ = (U : Matrix n n ℂ)
  exact Matrix.conjTranspose_conjTranspose _

private theorem isRectDiagonal_conjTranspose_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    IsRectDiagonal Mᴴ ↔ IsRectDiagonal M := by
  simp only [isRectDiagonal_iff, Matrix.conjTranspose_apply]
  constructor
  · intro h i j hij
    have hstar : star (M i j) = 0 := h j i hij.symm
    simpa using congrArg star hstar
  · intro h j i hji
    rw [h i j hji.symm, star_zero]

private theorem exists_unitary_bidiagonalize_of_le {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (P : Matrix.unitaryGroup (Fin m) ℂ) (Q : Matrix.unitaryGroup (Fin n) ℂ)
      (σ : Fin (min m n) → ℝ),
      (∀ k, 0 ≤ σ k) ∧
      IsRectDiagonal ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * A *
        (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) ∧
      (∀ k, rectDiagVec ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * A *
        (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) k = (σ k : ℂ)) := by
  have hadd : n + (m - n) = m := Nat.add_sub_of_le hnm
  let e : Fin n ⊕ Fin (m - n) ≃ Fin m :=
    finSumFinEquiv.trans (Fin.castOrderIso hadd).toEquiv
  let A' : Matrix (Fin n ⊕ Fin (m - n)) (Fin n) ℂ := A.submatrix e id
  obtain ⟨W, V, σ', hσ', hA'⟩ := Matrix.exists_unitary_tall_svd A'
  let Wm : Matrix (Fin n ⊕ Fin (m - n)) (Fin n ⊕ Fin (m - n)) ℂ := W
  let Vm : Matrix (Fin n) (Fin n) ℂ := V
  let Pmat : Matrix (Fin m) (Fin m) ℂ := Wm.submatrix e.symm e.symm
  have hPmem : Pmat ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i₁ i₂
    have hW := congr_fun₂ (unitary_mul_conjTranspose W) (e.symm i₁) (e.symm i₂)
    rw [Matrix.mul_apply] at hW
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply]
    simp only [Pmat, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
    rw [e.symm.sum_comp (fun x ↦ Wm (e.symm i₁) x * star (Wm (e.symm i₂) x))]
    simpa [Wm, Matrix.conjTranspose_apply, Matrix.one_apply] using hW
  let P : Matrix.unitaryGroup (Fin m) ℂ := ⟨Pmat, hPmem⟩
  let Q : Matrix.unitaryGroup (Fin n) ℂ := star V
  have hQstar : (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ = Vm :=
    coe_star_unitary_conjTranspose V
  let D : Matrix (Fin n ⊕ Fin (m - n)) (Fin n) ℂ :=
    Matrix.fromRows (Matrix.diagonal fun r ↦ (σ' r : ℂ)) 0
  have hPAQ : ∀ i j, ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * A *
      (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) i j = D (e.symm i) j := by
    intro i j
    have hmul : ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * A * (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) i j =
        (Wmᴴ * A' * Vm) (e.symm i) j := by
      rw [hQstar, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mul_apply, Matrix.mul_apply]
      congr 1
      refine e.sum_comp
        (fun a ↦ (P : Matrix (Fin m) (Fin m) ℂ)ᴴ i a * A a b) |>.symm.trans ?_
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [P, Pmat, Wm, A']
    have hWVA : Wmᴴ * A' * Vm = D := by
      rw [hA']
      calc Wmᴴ * (Wm * D * Vmᴴ) * Vm
          = Wmᴴ * (Wm * (D * (Vmᴴ * Vm))) := by simp only [Matrix.mul_assoc]
        _ = Wmᴴ * (Wm * D) := by rw [conjTranspose_mul_unitary V, Matrix.mul_one]
        _ = (Wmᴴ * Wm) * D := by rw [← Matrix.mul_assoc]
        _ = D := by rw [conjTranspose_mul_unitary W, Matrix.one_mul]
    rw [hmul, hWVA]
  let σ : Fin (min m n) → ℝ := fun k ↦ σ' ⟨k.1, lt_of_lt_of_le k.2 (min_le_right m n)⟩
  refine ⟨P, Q, σ, fun k ↦ hσ' _, ?_, ?_⟩
  · rw [isRectDiagonal_iff]
    intro i j hij
    rw [hPAQ i j]
    rcases hx : e.symm i with r | s
    · have hi : i = e (Sum.inl r) := e.symm_apply_eq.mp hx
      have hir : (i : ℕ) = (r : ℕ) := by simp [hi, e]
      have hrj : r ≠ j := fun h ↦ hij (by rw [hir, h])
      simp [D, Matrix.diagonal_apply_ne _ hrj]
    · simp [D]
  · intro k
    let i : Fin m := ⟨k.1, lt_of_lt_of_le k.2 (min_le_left m n)⟩
    let j : Fin n := ⟨k.1, lt_of_lt_of_le k.2 (min_le_right m n)⟩
    have hei : e (Sum.inl j) = i := by
      ext
      simp [e, i, j]
    have hesymm : e.symm i = Sum.inl j := e.symm_apply_eq.mpr hei.symm
    rw [rectDiagVec_apply, hPAQ, hesymm]
    simp [D, σ, j]

private theorem exists_unitary_bidiagonalize_nonneg_aux {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (P : Matrix.unitaryGroup (Fin m) ℂ) (Q : Matrix.unitaryGroup (Fin n) ℂ)
      (σ : Fin (min m n) → ℝ),
      (∀ k, 0 ≤ σ k) ∧
      IsRectDiagonal ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * A *
        (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) ∧
      (∀ k, rectDiagVec ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * A *
        (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) k = (σ k : ℂ)) := by
  rcases le_total n m with hnm | hmn
  · exact exists_unitary_bidiagonalize_of_le hnm A
  · obtain ⟨P₀, Q₀, σ₀, hσ₀, hdiag, hvec⟩ := exists_unitary_bidiagonalize_of_le hmn Aᴴ
    have hconj : ((star Q₀ : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)ᴴ * A *
        ((star P₀ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ =
        ((P₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ * Aᴴ *
          (Q₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ)ᴴ := by
      rw [coe_star_unitary_conjTranspose Q₀, coe_star_unitary_conjTranspose P₀]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    refine ⟨star Q₀, star P₀,
      fun k ↦ σ₀ ⟨k.1, lt_of_lt_of_le k.2 (le_of_eq (min_comm m n))⟩,
      fun k ↦ hσ₀ _, ?_, ?_⟩
    · rw [hconj, isRectDiagonal_conjTranspose_iff]
      exact hdiag
    · intro k
      let k' : Fin (min n m) := ⟨k.1, lt_of_lt_of_le k.2 (le_of_eq (min_comm m n))⟩
      have hk := hvec k'
      rw [rectDiagVec_apply] at hk ⊢
      rw [hconj, Matrix.conjTranspose_apply]
      have hhk : ((P₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ * Aᴴ * (Q₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ)
          ⟨k.1, lt_of_lt_of_le k.2 (min_le_right m n)⟩
          ⟨k.1, lt_of_lt_of_le k.2 (min_le_left m n)⟩ = (σ₀ k' : ℂ) := hk
      rw [hhk]
      simp [k']

/-! ### 1. Spectral theorem for normal matrices -/

/-- A square complex matrix is unitarily diagonalizable if and only if it is normal. -/
theorem isUnitaryDiagonalizable_iff_isStarNormal {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : IsUnitaryDiagonalizable A ↔ IsStarNormal A := by
  rw [isUnitaryDiagonalizable_iff,
    Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star]
  constructor
  · rintro ⟨U, d, rfl⟩
    refine ⟨(U : Matrix n n ℂ)ᴴ, (star U).prop, d, ?_⟩
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  · rintro ⟨U, hU, d, rfl⟩
    refine ⟨star ⟨U, hU⟩, d, ?_⟩
    simp [Matrix.star_eq_conjTranspose]

/-! ### 2. Positive semidefinite Gram matrices -/

/-- `Aᴴ * A` is positive semidefinite for any matrix `A`. -/
theorem posSemidef_conjTranspose_mul_self {m n : Type*} [Fintype m] [Finite n]
    (A : Matrix m n ℂ) : (Aᴴ * A).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self A

/-- `A * Aᴴ` is positive semidefinite for any matrix `A`. -/
theorem posSemidef_mul_conjTranspose_self {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℂ) : (A * Aᴴ).PosSemidef := by
  simpa only [Matrix.conjTranspose_conjTranspose] using
    Matrix.posSemidef_conjTranspose_mul_self Aᴴ

/-- `Aᴴ * A` and `A * Aᴴ` have the same nonzero eigenvalue multiset. -/
theorem filter_map_eigenvalues_conjTranspose_mul_self_eq {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) :
    (Finset.univ.val.map (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues).filter
      (· ≠ 0) =
    (Finset.univ.val.map (Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues).filter
      (· ≠ 0) :=
  Matrix.filter_map_eigenvalues_conjTranspose_mul_self A

private theorem conjTranspose_mul_self_of_isRectDiagonal {m n : ℕ}
    {R : Matrix (Fin m) (Fin n) ℂ} (hdiag : IsRectDiagonal R) (σ : Fin (min m n) → ℝ)
    (hvec : ∀ k, rectDiagVec R k = (σ k : ℂ)) :
    Rᴴ * R = Matrix.diagonal (fun j : Fin n ↦
      if h : j.1 < min m n then ((σ ⟨j.1, h⟩ ^ 2 : ℝ) : ℂ) else 0) := by
  ext j₁ j₂
  rw [Matrix.mul_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    rw [Matrix.diagonal_apply_eq]
    split_ifs with hlt
    · have hlt_m : j₁.1 < m := lt_of_lt_of_le hlt (min_le_left m n)
      rw [Finset.sum_eq_single ⟨j₁.1, hlt_m⟩]
      · have hv := hvec ⟨j₁.1, hlt⟩
        rw [rectDiagVec_apply] at hv
        rw [Matrix.conjTranspose_apply, hv]
        simp [sq]
      · intro i _ hi
        have hne : (i : ℕ) ≠ (j₁ : ℕ) := fun h ↦ hi (Fin.ext h)
        rw [Matrix.conjTranspose_apply, (isRectDiagonal_iff R).mp hdiag i j₁ hne]
        simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : (i : ℕ) ≠ (j₁ : ℕ) := by omega
      rw [Matrix.conjTranspose_apply, (isRectDiagonal_iff R).mp hdiag i j₁ hne]
      simp
  · rw [Matrix.diagonal_apply_ne _ hj]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi1 : (i : ℕ) = (j₁ : ℕ)
    · have hi2 : (i : ℕ) ≠ (j₂ : ℕ) := fun h ↦ hj (Fin.ext (hi1.symm.trans h))
      rw [(isRectDiagonal_iff R).mp hdiag i j₂ hi2, mul_zero]
    · rw [Matrix.conjTranspose_apply, (isRectDiagonal_iff R).mp hdiag i j₁ hi1]
      simp

/-- Rectangular Gram diagonalization: `Aᴴ * A` and `A * Aᴴ` are simultaneously unitarily
diagonalized to nonnegative diagonal matrices sharing the same `min m n` entries
(padded by `0`). -/
theorem exists_unitary_rect_gram_diagonal_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (P : Matrix.unitaryGroup (Fin m) ℂ) (Q : Matrix.unitaryGroup (Fin n) ℂ)
      (d : Fin (min m n) → ℝ),
      (∀ k, 0 ≤ d k) ∧
      Aᴴ * A = (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        Matrix.diagonal (fun j : Fin n ↦ if h : j.1 < min m n then (d ⟨j.1, h⟩ : ℂ) else 0) *
        (Q : Matrix (Fin n) (Fin n) ℂ) ∧
      A * Aᴴ = (P : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.diagonal (fun i : Fin m ↦ if h : i.1 < min m n then (d ⟨i.1, h⟩ : ℂ) else 0) *
        (P : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
  obtain ⟨P, Q, σ, _, hdiag, hvec⟩ := exists_unitary_bidiagonalize_nonneg_aux A
  let R : Matrix (Fin m) (Fin n) ℂ :=
    (P : Matrix (Fin m) (Fin m) ℂ)ᴴ * A * (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ
  have hA : A = (P : Matrix (Fin m) (Fin m) ℂ) * R * (Q : Matrix (Fin n) (Fin n) ℂ) := by
    calc A = ((P : Matrix (Fin m) (Fin m) ℂ) * (P : Matrix (Fin m) (Fin m) ℂ)ᴴ) * A *
            ((Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Q : Matrix (Fin n) (Fin n) ℂ)) := by
          rw [unitary_mul_conjTranspose P, conjTranspose_mul_unitary Q, Matrix.one_mul,
            Matrix.mul_one]
      _ = (P : Matrix (Fin m) (Fin m) ℂ) * R * (Q : Matrix (Fin n) (Fin n) ℂ) := by
          simp only [R, Matrix.mul_assoc]
  have hRHR := conjTranspose_mul_self_of_isRectDiagonal hdiag σ hvec
  have hRRH : R * Rᴴ = Matrix.diagonal (fun i : Fin m ↦
      if h : i.1 < min m n then ((σ ⟨i.1, h⟩ ^ 2 : ℝ) : ℂ) else 0) := by
    let σ' : Fin (min n m) → ℝ := fun k ↦ σ ⟨k.1, lt_of_lt_of_le k.2 (le_of_eq (min_comm n m))⟩
    have hR' := conjTranspose_mul_self_of_isRectDiagonal
      ((isRectDiagonal_conjTranspose_iff R).mpr hdiag) σ' (fun k ↦ by
        rw [rectDiagVec_apply, Matrix.conjTranspose_apply]
        have hk := hvec ⟨k.1, lt_of_lt_of_le k.2 (le_of_eq (min_comm n m))⟩
        rw [rectDiagVec_apply] at hk
        have hval : R ⟨k.1, lt_of_lt_of_le k.2 (min_le_right n m)⟩
            ⟨k.1, lt_of_lt_of_le k.2 (min_le_left n m)⟩ = (σ' k : ℂ) := hk
        rw [hval]
        simp)
    rw [Matrix.conjTranspose_conjTranspose] at hR'
    rw [hR']
    ext i₁ i₂
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [Matrix.diagonal_apply_eq]
      by_cases h₁ : i₁.1 < min m n
      · have h₂ : i₁.1 < min n m := lt_of_lt_of_le h₁ (le_of_eq (min_comm m n))
        simp [h₁, h₂, σ']
      · have h₂ : ¬ i₁.1 < min n m := fun h ↦ h₁ (lt_of_lt_of_le h (le_of_eq (min_comm n m)))
        simp [h₁, h₂]
    · simp [Matrix.diagonal_apply_ne _ hi]
  refine ⟨P, Q, fun k ↦ σ k ^ 2, fun k ↦ sq_nonneg _, ?_, ?_⟩
  · calc Aᴴ * A
        = (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ *
            (Rᴴ * ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * (P : Matrix (Fin m) (Fin m) ℂ)) * R) *
            (Q : Matrix (Fin n) (Fin n) ℂ) := by
          nth_rw 1 2 [hA]
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Rᴴ * R) * (Q : Matrix (Fin n) (Fin n) ℂ) := by
          rw [conjTranspose_mul_unitary P, Matrix.mul_one]
      _ = _ := by rw [hRHR]
  · calc A * Aᴴ
        = (P : Matrix (Fin m) (Fin m) ℂ) *
            (R * ((Q : Matrix (Fin n) (Fin n) ℂ) * (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) * Rᴴ) *
            (P : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
          nth_rw 1 2 [hA]
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (P : Matrix (Fin m) (Fin m) ℂ) * (R * Rᴴ) * (P : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
          rw [unitary_mul_conjTranspose Q, Matrix.mul_one]
      _ = _ := by rw [hRRH]

/-- Square Gram diagonalization (`thm:positive`): `Aᴴ * A = Qᴴ D Q` and `A * Aᴴ = P D Pᴴ` for
a shared nonnegative diagonal matrix `D`. -/
theorem exists_unitary_gram_eq_same_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (P Q : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℝ),
      (∀ i, 0 ≤ d i) ∧
      Aᴴ * A = (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        Matrix.diagonal (fun i ↦ (d i : ℂ)) * (Q : Matrix (Fin n) (Fin n) ℂ) ∧
      A * Aᴴ = (P : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i ↦ (d i : ℂ)) * (P : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  obtain ⟨P, Q, d, hd, hR, hL⟩ := exists_unitary_rect_gram_diagonal_nonneg A
  let d' : Fin n → ℝ := fun i ↦ d ⟨i.1, lt_of_lt_of_le i.2 (le_of_eq (min_self n).symm)⟩
  have hdiag : (fun j : Fin n ↦ if h : j.1 < min n n then (d ⟨j.1, h⟩ : ℂ) else 0) =
      fun i ↦ (d' i : ℂ) := by
    funext i
    simp [d']
  rw [hdiag] at hR hL
  exact ⟨P, Q, d', fun i ↦ hd _, hR, hL⟩

/-! ### 3. Singular value decomposition and literal-statement counterexample -/

/-- Entrywise expansion of `P * R * Q` when `R` is rectangular-diagonal. -/
theorem eq_sum_rectDiagVec_mul_of_isRectDiagonal {m n : ℕ}
    {P : Matrix (Fin m) (Fin m) ℂ} {R : Matrix (Fin m) (Fin n) ℂ}
    {Q : Matrix (Fin n) (Fin n) ℂ} (hR : IsRectDiagonal R) (i : Fin m) (j : Fin n) :
    (P * R * Q) i j = ∑ k : Fin (min m n),
      rectDiagVec R k * P i ⟨k.1, lt_of_lt_of_le k.2 (min_le_left m n)⟩ *
        Q ⟨k.1, lt_of_lt_of_le k.2 (min_le_right m n)⟩ j := by
  rw [Matrix.mul_apply]
  let g (b : Fin n) : ℂ :=
    if hb : b.1 < m then P i ⟨b.1, hb⟩ * R ⟨b.1, hb⟩ b * Q b j else 0
  have hrow : ∀ b : Fin n, (P * R) i b * Q b j = g b := by
    intro b
    rw [Matrix.mul_apply]
    dsimp only [g]
    split_ifs with hb
    · rw [Finset.sum_eq_single ⟨b.1, hb⟩]
      · intro a _ ha
        have hne : (a : ℕ) ≠ (b : ℕ) := fun h ↦ ha (Fin.ext h)
        simp [(isRectDiagonal_iff _).mp hR a b hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero, zero_mul]
      intro a _
      have hne : (a : ℕ) ≠ (b : ℕ) := by omega
      simp [(isRectDiagonal_iff _).mp hR a b hne]
  simp_rw [hrow]
  have hg : ∀ b : Fin n, g b = if b.1 < m then g b else 0 := fun b ↦ by
    dsimp only [g]
    split_ifs <;> rfl
  let s : Finset (Fin n) := Finset.univ.filter (fun b : Fin n ↦ b.1 < m)
  have hs : ∀ b : Fin n, b ∈ s ↔ b.1 < m := fun b ↦ by simp [s]
  calc ∑ b : Fin n, g b
      = ∑ b : Fin n, if b.1 < m then g b else 0 := Finset.sum_congr rfl fun b _ ↦ hg b
    _ = ∑ b ∈ s, g b := (Finset.sum_filter _ _).symm
    _ = ∑ b : ↥s, g b.1 := (Finset.sum_coe_sort s g).symm
    _ = ∑ k : Fin (min m n),
          rectDiagVec R k * P i ⟨k.1, lt_of_lt_of_le k.2 (min_le_left m n)⟩ *
            Q ⟨k.1, lt_of_lt_of_le k.2 (min_le_right m n)⟩ j := by
        let e : Fin (min m n) ≃ ↥s :=
          { toFun := fun k ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 (min_le_right m n)⟩,
              (hs _).mpr (lt_of_lt_of_le k.2 (min_le_left m n))⟩
            invFun := fun b ↦ ⟨b.1.1, lt_min ((hs _).mp b.2) b.1.2⟩
            left_inv := fun k ↦ Fin.ext rfl
            right_inv := fun b ↦ Subtype.ext (Fin.ext rfl) }
        have he_coe : ∀ k : Fin (min m n),
            (e k).1 = ⟨k.1, lt_of_lt_of_le k.2 (min_le_right m n)⟩ := fun _ ↦ rfl
        refine (Fintype.sum_equiv e _ _ fun k ↦ ?_).symm
        simp only [he_coe, g, rectDiagVec_apply]
        split_ifs with hlt
        · ring
        · exact absurd (lt_of_lt_of_le k.2 (min_le_left m n)) hlt

/-- Square singular value decomposition: `A = P * diagonal σ * Q` with `P, Q` unitary and
`σ ≥ 0`. -/
theorem exists_unitary_svd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (P Q : Matrix.unitaryGroup (Fin n) ℂ) (σ : Fin n → ℝ),
      (∀ i, 0 ≤ σ i) ∧
      A = (P : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
        (Q : Matrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨P, Q, hA⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  exact ⟨P, Q, _, fun i ↦ (Matrix.toEuclideanLin A).singularValues_nonneg i, hA⟩

/-- Rectangular singular value decomposition: `Pᴴ * A * Qᴴ` is rectangular-diagonal with
nonnegative real diagonal `σ : Fin (min m n) → ℝ` and `A = ∑ k, σ k * P _ k * Q k _`. -/
theorem exists_unitary_bidiagonalize_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (P : Matrix.unitaryGroup (Fin m) ℂ) (Q : Matrix.unitaryGroup (Fin n) ℂ)
      (σ : Fin (min m n) → ℝ),
      (∀ k, 0 ≤ σ k) ∧
      IsRectDiagonal ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * A *
        (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) ∧
      (∀ k, rectDiagVec ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * A *
        (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) k = (σ k : ℂ)) ∧
      (∀ i j, A i j = ∑ k : Fin (min m n),
        (σ k : ℂ) * (P : Matrix (Fin m) (Fin m) ℂ) i ⟨k.1, lt_of_lt_of_le k.2 (min_le_left m n)⟩ *
          (Q : Matrix (Fin n) (Fin n) ℂ) ⟨k.1, lt_of_lt_of_le k.2 (min_le_right m n)⟩ j) := by
  obtain ⟨P, Q, σ, hσ, hdiag, hvec⟩ := exists_unitary_bidiagonalize_nonneg_aux A
  refine ⟨P, Q, σ, hσ, hdiag, hvec, fun i j ↦ ?_⟩
  have hA : A = (P : Matrix (Fin m) (Fin m) ℂ) *
      ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * A * (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
      (Q : Matrix (Fin n) (Fin n) ℂ) := by
    calc A = ((P : Matrix (Fin m) (Fin m) ℂ) * (P : Matrix (Fin m) (Fin m) ℂ)ᴴ) * A *
            ((Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Q : Matrix (Fin n) (Fin n) ℂ)) := by
          rw [unitary_mul_conjTranspose P, conjTranspose_mul_unitary Q, Matrix.one_mul,
            Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hA, eq_sum_rectDiagVec_mul_of_isRectDiagonal hdiag]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hvec k]

/-- The `2 × 2` Hadamard unitary matrix `(1 / √2) • Matrix.of ![![1, 1], ![1, -1]]`. -/
noncomputable def hadamard2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)],
    ![1 / (Real.sqrt 2 : ℂ), -(1 / (Real.sqrt 2 : ℂ))]], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast
      exact Real.mul_self_sqrt (by norm_num)
    have hinv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
      rw [← mul_inv, hsq]
      norm_num
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hinv] <;>
      norm_num⟩

/-- Entrywise evaluation of `hadamard2`. -/
@[simp, grind =]
theorem hadamard2_apply (i j : Fin 2) :
    (hadamard2 : Matrix (Fin 2) (Fin 2) ℂ) i j =
      (![![1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)],
        ![1 / (Real.sqrt 2 : ℂ), -(1 / (Real.sqrt 2 : ℂ))]] :
        Fin 2 → Fin 2 → ℂ) i j := by rfl

/-- Erratum counterexample to `main.tex:141–143`: arbitrary independent unitaries `P` and `Q`
diagonalizing `A * Aᴴ` and `Aᴴ * A` need not yield diagonal `Pᴴ * A * Qᴴ`. -/
theorem counterexample_svd_arbitrary_diagonalizing_pair :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let P : Matrix.unitaryGroup (Fin 2) ℂ := 1
    let Q : Matrix.unitaryGroup (Fin 2) ℂ := hadamard2
    ∃ dP dQ : Fin 2 → ℂ,
      (A * Aᴴ = (P : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal dP *
        (P : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ∧
      ((P : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (A * Aᴴ) *
        (P : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal dP) ∧
      (Aᴴ * A = (Q : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * Matrix.diagonal dQ *
        (Q : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ((Q : Matrix (Fin 2) (Fin 2) ℂ) * (Aᴴ * A) *
        (Q : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = Matrix.diagonal dQ) ∧
      ¬ IsRectDiagonal ((P : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * A *
        (Q : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := by
  intro A P Q
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, ?_, ?_, ?_, ?_, ?_⟩
  · simp [A, P]
  · simp [A, P]
  · simp [A, conjTranspose_mul_unitary Q]
  · simp [A, unitary_mul_conjTranspose Q]
  · intro hdiag
    have h01 := (isRectDiagonal_iff _).mp hdiag 0 1 (by decide)
    simp [P, Q, A] at h01

/-! ### 4. Simultaneous unitary diagonalizability (`thm:commute`) -/

/-- A family of normal matrices is simultaneously unitarily diagonalizable if and only if its
members pairwise commute. -/
theorem isSimultaneouslyDiagonalizable_iff_pairwise_commute
    {ι n : Type*} [Fintype n] [DecidableEq n] (A : ι → Matrix n n ℂ)
    (hN : ∀ i, IsStarNormal (A i)) :
    IsSimultaneouslyDiagonalizable A ↔ Pairwise fun i j ↦ Commute (A i) (A j) := by
  constructor
  · intro hsim i j _
    obtain ⟨U, d, hd⟩ := (isSimultaneouslyDiagonalizable_iff A).mp hsim
    rw [hd i, hd j, commute_iff_eq]
    have hmul (d₁ d₂ : n → ℂ) :
        ((U : Matrix n n ℂ)ᴴ * Matrix.diagonal d₁ * (U : Matrix n n ℂ)) *
          ((U : Matrix n n ℂ)ᴴ * Matrix.diagonal d₂ * (U : Matrix n n ℂ)) =
          (U : Matrix n n ℂ)ᴴ * Matrix.diagonal (d₁ * d₂) * (U : Matrix n n ℂ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Matrix n n ℂ) (U : Matrix n n ℂ)ᴴ, unitary_mul_conjTranspose U,
        Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal d₁), Matrix.diagonal_mul_diagonal]
      rfl
    rw [hmul, hmul, mul_comm (d i) (d j)]
  · intro hcomm
    obtain ⟨U, hU, d, hd⟩ := TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal
      A hN hcomm
    let U₀ : Matrix.unitaryGroup n ℂ := ⟨U, hU⟩
    rw [isSimultaneouslyDiagonalizable_iff]
    refine ⟨star U₀, d, fun i ↦ ?_⟩
    have hstar : ((star U₀ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)ᴴ = U :=
      coe_star_unitary_conjTranspose U₀
    have hcoe : ((star U₀ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = star U := rfl
    rw [hstar, hcoe]
    have hUi := hd i
    calc A i = (U * star U) * A i * (U * star U) := by
          rw [Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * A i * U) * star U := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (d i) * star U := by rw [hUi]

/-- Two normal matrices are simultaneously unitarily diagonalizable if and only if they
commute. -/
theorem isSimultaneouslyDiagonalizable_pair_iff_commute
    {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : IsStarNormal A) (hB : IsStarNormal B) :
    (∃ (U : Matrix.unitaryGroup n ℂ) (dA dB : n → ℂ),
      A = (U : Matrix n n ℂ)ᴴ * Matrix.diagonal dA * (U : Matrix n n ℂ) ∧
      B = (U : Matrix n n ℂ)ᴴ * Matrix.diagonal dB * (U : Matrix n n ℂ)) ↔
    Commute A B := by
  let F : Bool → Matrix n n ℂ := fun b ↦ cond b A B
  have hN : ∀ b, IsStarNormal (F b) := fun b ↦ by cases b <;> assumption
  have hiff := isSimultaneouslyDiagonalizable_iff_pairwise_commute F hN
  constructor
  · rintro ⟨U, dA, dB, hAU, hBU⟩
    have hsim : IsSimultaneouslyDiagonalizable F :=
      (isSimultaneouslyDiagonalizable_iff F).mpr ⟨U, fun b ↦ cond b dA dB, fun b ↦ by
        cases b <;> assumption⟩
    exact (hiff.mp hsim) (by decide : true ≠ false)
  · intro hAB
    have hpair : Pairwise fun i j : Bool ↦ Commute (F i) (F j) := by
      intro i j hij
      cases i <;> cases j
      · exact absurd rfl hij
      · exact hAB.symm
      · exact hAB
      · exact absurd rfl hij
    obtain ⟨U, d, hd⟩ := (isSimultaneouslyDiagonalizable_iff F).mp (hiff.mpr hpair)
    exact ⟨U, d true, d false, hd true, hd false⟩

/-! ### 5. Lemma L162–169 counterexample and sharp repair -/

/-- Erratum counterexample to Lemma `main.tex:162–169`: the positively commuting family
`![E_{00}, E_{01}]` admits no common `IsDiagonalizingPair` sharing the same diagonal `D_i`
between `A_iᴴ A_i` and `A_i A_iᴴ`. -/
theorem counterexample_positivelyCommutes_no_diagonalizingPair :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![Matrix.single 0 0 1, Matrix.single 0 1 1]
    PositivelyCommutes A ∧
      ∀ P Q : Matrix.unitaryGroup (Fin 2) ℂ, ¬ IsDiagonalizingPair A P Q := by
  intro A
  have hR0 : (A 0)ᴴ * A 0 = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Matrix.single]
  have hR1 : (A 1)ᴴ * A 1 = Matrix.diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Matrix.single]
  have hL0 : A 0 * (A 0)ᴴ = Matrix.single 0 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Matrix.single]
  have hL1 : A 1 * (A 1)ᴴ = Matrix.single 0 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Matrix.single]
  refine ⟨?_, ?_⟩
  · rw [positivelyCommutes_iff]
    constructor
    · intro i j
      have h01 : Commute ((A 0)ᴴ * A 0) ((A 1)ᴴ * A 1) := by
        rw [hR0, hR1, commute_iff_eq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; ext k; fin_cases k <;> simp
      fin_cases i <;> fin_cases j <;> dsimp
      · exact Commute.refl _
      · exact h01
      · exact h01.symm
      · exact Commute.refl _
    · intro i j
      fin_cases i <;> fin_cases j <;> dsimp <;> simp [hL0, hL1, Commute.refl]
  · intro P Q hpair
    rw [isDiagonalizingPair_iff] at hpair
    obtain ⟨d₀, _, h0R, h0L⟩ := hpair 0
    obtain ⟨d₁, _, h1R, h1L⟩ := hpair 1
    have hLeq : A 0 * (A 0)ᴴ = A 1 * (A 1)ᴴ := hL0.trans hL1.symm
    rw [h0L, h1L] at hLeq
    have hdiag : Matrix.diagonal (fun k ↦ (d₀ k : ℂ)) =
        Matrix.diagonal (fun k ↦ (d₁ k : ℂ)) := by
      have hconj := congrArg (fun M ↦ (P : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * M *
        (P : Matrix (Fin 2) (Fin 2) ℂ)) hLeq
      simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc (P : Matrix (Fin 2) (Fin 2) ℂ)ᴴ,
        conjTranspose_mul_unitary P, Matrix.one_mul, Matrix.mul_one] using hconj
    have h00 := congr_fun₂ (by rw [h0R, h1R, hdiag] : (A 0)ᴴ * A 0 = (A 1)ᴴ * A 1) 0 0
    simp [hR0, hR1] at h00

/-- Simultaneous unitary diagonalization of any commuting family of positive semidefinite
matrices with nonnegative real eigenvalues. -/
theorem exists_unitary_simultaneous_posSemidef_diagonalize
    {ι n : Type*} [Fintype n] [DecidableEq n] {M : ι → Matrix n n ℂ}
    (hpsd : ∀ i, (M i).PosSemidef) (hcomm : ∀ i j, Commute (M i) (M j)) :
    ∃ (U : Matrix.unitaryGroup n ℂ) (d : ι → n → ℝ),
      (∀ i k, 0 ≤ d i k) ∧
      ∀ i, M i = (U : Matrix n n ℂ)ᴴ * Matrix.diagonal (fun k ↦ (d i k : ℂ)) *
        (U : Matrix n n ℂ) := by
  have hN : ∀ i, IsStarNormal (M i) := fun i ↦
    ⟨by rw [commute_iff_eq, Matrix.star_eq_conjTranspose, (hpsd i).isHermitian]⟩
  obtain ⟨U, dC, hdC⟩ := (isSimultaneouslyDiagonalizable_iff M).mp
    ((isSimultaneouslyDiagonalizable_iff_pairwise_commute M hN).mpr (fun i j _ ↦ hcomm i j))
  have hdiag_psd : ∀ i, (Matrix.diagonal (dC i)).PosSemidef := fun i ↦ by
    have hdiag_eq : Matrix.diagonal (dC i) = (U : Matrix n n ℂ) * M i * (U : Matrix n n ℂ)ᴴ := by
      calc Matrix.diagonal (dC i)
          = ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) * Matrix.diagonal (dC i) *
              ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) := by
            rw [unitary_mul_conjTranspose U, Matrix.one_mul, Matrix.mul_one]
        _ = (U : Matrix n n ℂ) * M i * (U : Matrix n n ℂ)ᴴ := by
            rw [hdC i]; simp only [Matrix.mul_assoc]
    rw [hdiag_eq]
    simpa using (hpsd i).conjTranspose_mul_mul_same (U : Matrix n n ℂ)ᴴ
  refine ⟨U, fun i k ↦ (dC i k).re, fun i k ↦
      (Complex.le_def.mp (Matrix.posSemidef_diagonal_iff.mp (hdiag_psd i) k)).1, fun i ↦ ?_⟩
  have hreal : (fun k ↦ ((dC i k).re : ℂ)) = dC i := by
    funext k
    have hk := Matrix.posSemidef_diagonal_iff.mp (hdiag_psd i) k
    have him : (dC i k).im = 0 := by simpa using (Complex.le_def.mp hk).2.symm
    exact Complex.ext rfl (by simp [him])
  rw [hreal, hdC i]

/-- Sharp repair of Lemma `main.tex:162–169`: if `A` positively commutes, then `A_iᴴ * A_i` and
`A_i * A_iᴴ` are simultaneously unitarily diagonalized by `(Q, P)` with independent nonnegative
diagonal spectra `dR i` and `dL i`. -/
theorem exists_unitary_simultaneous_gram_diagonalize_of_positivelyCommutes
    {ι m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : ι → Matrix m n ℂ} (hA : PositivelyCommutes A) :
    ∃ (P : Matrix.unitaryGroup m ℂ) (Q : Matrix.unitaryGroup n ℂ)
      (dR : ι → n → ℝ) (dL : ι → m → ℝ),
      (∀ i k, 0 ≤ dR i k) ∧ (∀ i k, 0 ≤ dL i k) ∧
      (∀ i, (A i)ᴴ * A i = (Q : Matrix n n ℂ)ᴴ *
        Matrix.diagonal (fun k ↦ (dR i k : ℂ)) * (Q : Matrix n n ℂ)) ∧
      (∀ i, A i * (A i)ᴴ = (P : Matrix m m ℂ) *
        Matrix.diagonal (fun k ↦ (dL i k : ℂ)) * (P : Matrix m m ℂ)ᴴ) := by
  obtain ⟨hRcomm, hLcomm⟩ := (positivelyCommutes_iff _).mp hA
  obtain ⟨Q, dR, hdR, hQR⟩ := exists_unitary_simultaneous_posSemidef_diagonalize
    (fun i ↦ posSemidef_conjTranspose_mul_self (A i)) hRcomm
  obtain ⟨P₀, dL, hdL, hPL⟩ := exists_unitary_simultaneous_posSemidef_diagonalize
    (fun i ↦ posSemidef_mul_conjTranspose_self (A i)) hLcomm
  refine ⟨star P₀, Q, dR, dL, hdR, hdL, hQR, fun i ↦ ?_⟩
  simpa [Matrix.star_eq_conjTranspose] using hPL i

/-! ### 6. Scaled unitary lemma and rectangular-to-square equivalence -/

/-- If `S` is a square scaled unitary matrix, then `S * Sᴴ` is diagonal with trace `1`. -/
theorem isDiag_mul_conjTranspose_of_isScaledUnitary {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hS : IsScaledUnitary S) :
    (S * Sᴴ).IsDiag ∧ (S * Sᴴ).trace = 1 := by
  obtain ⟨lam, U, _, hsum, rfl⟩ := (isScaledUnitary_iff _).mp hS
  have hstar : (star fun l ↦ (lam l : ℂ)) = fun l ↦ (lam l : ℂ) := by funext l; simp
  have hSS : (Matrix.diagonal (fun l ↦ (lam l : ℂ)) * (U : Matrix n n ℂ)) *
      (Matrix.diagonal (fun l ↦ (lam l : ℂ)) * (U : Matrix n n ℂ))ᴴ =
      Matrix.diagonal (fun l ↦ ((lam l ^ 2 : ℝ) : ℂ)) := by
    calc (Matrix.diagonal (fun l ↦ (lam l : ℂ)) * (U : Matrix n n ℂ)) *
          (Matrix.diagonal (fun l ↦ (lam l : ℂ)) * (U : Matrix n n ℂ))ᴴ
        = Matrix.diagonal (fun l ↦ (lam l : ℂ)) *
            ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) *
            Matrix.diagonal (fun l ↦ (lam l : ℂ)) := by
          rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, hstar]
          simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun l ↦ ((lam l ^ 2 : ℝ) : ℂ)) := by
          rw [unitary_mul_conjTranspose U, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 1; funext l; simp [sq]
  rw [hSS]
  refine ⟨Matrix.isDiag_diagonal _, ?_⟩
  rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]

/-- If `S` is a rectangular scaled unitary matrix, then `S * Sᴴ` is diagonal with trace `1`. -/
theorem isDiag_mul_conjTranspose_of_isRectScaledUnitary {r m : ℕ} {S : Matrix (Fin r) (Fin m) ℂ}
    (hS : IsRectScaledUnitary S) :
    (S * Sᴴ).IsDiag ∧ (S * Sᴴ).trace = 1 := by
  obtain ⟨lam, U, hnonneg, hsum, hU, rfl⟩ := (isRectScaledUnitary_iff _).mp hS
  have hSS : (Matrix.diagonal (fun l ↦ (lam l : ℂ)) * U) *
      (Matrix.diagonal (fun l ↦ (lam l : ℂ)) * U)ᴴ =
      Matrix.diagonal (fun l ↦ ((lam l ^ 2 : ℝ) : ℂ)) := by
    ext l₁ l₂
    rw [Matrix.mul_apply]
    have hmul : ∀ j : Fin m,
        (Matrix.diagonal (fun l ↦ (lam l : ℂ)) * U) l₁ j *
          ((Matrix.diagonal (fun l ↦ (lam l : ℂ)) * U)ᴴ j l₂) =
          (lam l₁ : ℂ) * (lam l₂ : ℂ) * (U l₁ j * star (U l₂ j)) := by
      intro j; simp [Matrix.conjTranspose_apply]; ring
    simp_rw [hmul, ← Finset.mul_sum]
    change (lam l₁ : ℂ) * (lam l₂ : ℂ) * dotProduct (U l₁) (star (U l₂)) =
      Matrix.diagonal (fun l ↦ ((lam l ^ 2 : ℝ) : ℂ)) l₁ l₂
    by_cases hl : l₁ = l₂
    · subst hl
      rw [Matrix.diagonal_apply_eq]
      rcases eq_or_lt_of_le (hnonneg l₁) with h0 | hpos
      · simp [← h0]
      · simp [hU l₁ l₁ hpos hpos, sq]
    · rw [Matrix.diagonal_apply_ne _ hl]
      rcases eq_or_lt_of_le (hnonneg l₁) with h01 | hpos1
      · simp [← h01]
      · rcases eq_or_lt_of_le (hnonneg l₂) with h02 | hpos2
        · simp [← h02]
        · simp [hU l₁ l₂ hpos1 hpos2, hl]
  rw [hSS]
  refine ⟨Matrix.isDiag_diagonal _, ?_⟩
  rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]

/-! ### 7. Orthonormal extension, square scaled-unitary equivalence, and support compression -/

private theorem exists_unitaryGroup_col_eq_on_set {α : Type*} [Fintype α] [DecidableEq α]
    (s : Set α) (v : α → α → ℂ)
    (hv : ∀ a ∈ s, ∀ b ∈ s, dotProduct (star (v a)) (v b) = if a = b then 1 else 0) :
    ∃ U : Matrix.unitaryGroup α ℂ, ∀ a ∈ s, ∀ i : α, (U : Matrix α α ℂ) i a = v a i := by
  let w : α → EuclideanSpace ℂ α := fun a ↦ WithLp.toLp 2 (v a)
  have hw : Orthonormal ℂ (s.domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hinner : ⟪w a, w b⟫_ℂ = dotProduct (star (v a)) (v b) := by
      rw [PiLp.inner_apply]
      simp [w, dotProduct, RCLike.inner_apply, mul_comm]
    simpa [Subtype.ext_iff, hinner] using hv a ha b hb
  obtain ⟨b, hb⟩ :=
    hw.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let Umat : Matrix α α ℂ := Matrix.of fun i j ↦ (b j : EuclideanSpace ℂ α) i
  have hUmem : Umat ∈ Matrix.unitaryGroup α ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext j₁ j₂
    have hdot : (Umatᴴ * Umat) j₁ j₂ = ⟪b j₁, b j₂⟫_ℂ := by
      rw [Matrix.mul_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Umat, Matrix.conjTranspose_apply, RCLike.inner_apply, mul_comm]
    rw [Matrix.star_eq_conjTranspose, hdot, (orthonormal_iff_ite.mp b.orthonormal) j₁ j₂,
      Matrix.one_apply]
  refine ⟨⟨Umat, hUmem⟩, fun a ha i ↦ ?_⟩
  have hba := congrArg (fun z : EuclideanSpace ℂ α ↦ z i) (hb a ha)
  simpa [Umat, w] using hba

/-- On square `m × m` matrices, `IsRectScaledUnitary` is equivalent to `IsScaledUnitary`. -/
theorem isRectScaledUnitary_iff_isScaledUnitary {m : ℕ} (S : Matrix (Fin m) (Fin m) ℂ) :
    IsRectScaledUnitary S ↔ IsScaledUnitary S := by
  rw [isRectScaledUnitary_iff, isScaledUnitary_iff]
  constructor
  · rintro ⟨lam, U, hnonneg, hsum, hU, hS⟩
    let s : Set (Fin m) := {l : Fin m | 0 < lam l}
    obtain ⟨W, hW⟩ := exists_unitaryGroup_col_eq_on_set s (fun l ↦ star (U l)) (by
      intro l₁ hl₁ l₂ hl₂
      have hstar : dotProduct (star (star (U l₁))) (star (U l₂)) =
          dotProduct (U l₁) (star (U l₂)) := by simp
      rw [hstar]
      exact hU l₁ l₂ hl₁ hl₂)
    refine ⟨lam, star W, hnonneg, hsum, ?_⟩
    rw [hS]
    ext l j
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul]
    by_cases h0 : lam l = 0
    · simp [h0]
    · have hl : l ∈ s := lt_of_le_of_ne (hnonneg l) (Ne.symm h0)
      have hWj : ((star W : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) l j =
          U l j := by
        change star ((W : Matrix (Fin m) (Fin m) ℂ) j l) = U l j
        rw [hW l hl j]
        simp
      rw [hWj]
  · rintro ⟨lam, U, hnonneg, hsum, hS⟩
    refine ⟨lam, (U : Matrix (Fin m) (Fin m) ℂ), hnonneg, hsum, ?_, hS⟩
    intro l₁ l₂ _ _
    have hUU := congr_fun₂ (unitary_mul_conjTranspose U) l₁ l₂
    simpa [Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, Matrix.one_apply] using hUU

/-- An orthonormal family of `r` vectors in `ℂ^m` satisfies `r ≤ m`. -/
theorem card_le_of_isOrthonormalVecFamily {m r : ℕ} {u : Fin r → Fin m → ℂ}
    (hu : IsOrthonormalVecFamily u) : r ≤ m := by
  have hortho := (isOrthonormalVecFamily_iff_orthonormal u).mp hu
  have hle := hortho.linearIndependent.fintype_card_le_finrank
  simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using hle

/-- An orthonormal family `u : Fin r → Fin m → ℂ` extends to the first `r` columns of a unitary
matrix `U ∈ U(m)`. -/
theorem exists_unitaryGroup_col_eq_of_isOrthonormalVecFamily {m r : ℕ} {u : Fin r → Fin m → ℂ}
    (hu : IsOrthonormalVecFamily u) :
    ∃ U : Matrix.unitaryGroup (Fin m) ℂ,
      ∀ (l : Fin r) (hl : l.1 < m) (i : Fin m),
        (U : Matrix (Fin m) (Fin m) ℂ) i ⟨l.1, hl⟩ = u l i := by
  let s : Set (Fin m) := {j : Fin m | j.1 < r}
  let v : Fin m → Fin m → ℂ := fun j ↦ if hj : j.1 < r then u ⟨j.1, hj⟩ else 0
  obtain ⟨U, hU⟩ := exists_unitaryGroup_col_eq_on_set s v (by
    intro a ha b hb
    change a.1 < r at ha
    change b.1 < r at hb
    simp only [v, dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hb)]
    simpa [Fin.ext_iff] using (isOrthonormalVecFamily_iff _).mp hu ⟨a.1, ha⟩ ⟨b.1, hb⟩)
  refine ⟨U, fun l hl i ↦ ?_⟩
  have hls : (⟨l.1, hl⟩ : Fin m) ∈ s := l.2
  have hcol := hU ⟨l.1, hl⟩ hls i
  simp only [v, dite_eq_left_of_eq_true (eq_true l.2)] at hcol
  exact hcol

/-- An orthonormal family `u : Fin r → Fin m → ℂ` extends to the first `r` rows of a unitary
matrix `U ∈ U(m)`. -/
theorem exists_unitaryGroup_row_eq_of_isOrthonormalVecFamily {m r : ℕ} {u : Fin r → Fin m → ℂ}
    (hu : IsOrthonormalVecFamily u) :
    ∃ U : Matrix.unitaryGroup (Fin m) ℂ,
      ∀ (l : Fin r) (hl : l.1 < m) (i : Fin m),
        (U : Matrix (Fin m) (Fin m) ℂ) ⟨l.1, hl⟩ i = u l i := by
  obtain ⟨W, hW⟩ := exists_unitaryGroup_col_eq_of_isOrthonormalVecFamily hu
  have hWT : (W : Matrix (Fin m) (Fin m) ℂ)ᵀ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    have hmul := congr_fun₂ (conjTranspose_mul_unitary W) j i
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.one_apply, mul_comm, eq_comm] using hmul
  exact ⟨⟨(W : Matrix (Fin m) (Fin m) ℂ)ᵀ, hWT⟩, fun l hl i ↦ hW l hl i⟩

/-- Any two orthonormal `r`-tuples in `ℂ^α` are mapped to one another by a unitary matrix
`U ∈ U(α)`. -/
theorem exists_unitaryGroup_map_orthonormal {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    {u v : Fin r → α → ℂ} (hu : IsOrthonormalVecFamily u) (hv : IsOrthonormalVecFamily v) :
    ∃ U : Matrix.unitaryGroup α ℂ,
      ∀ a : Fin r, (U : Matrix α α ℂ).mulVec (v a) = u a := by
  have hr : r ≤ Fintype.card α := by
    have hle := ((isOrthonormalVecFamily_iff_orthonormal u).mp hu).linearIndependent
      |>.fintype_card_le_finrank
    simpa only [Fintype.card_fin, finrank_euclideanSpace] using hle
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let f : Fin r → α := fun a ↦ e ⟨a.1, lt_of_lt_of_le a.2 hr⟩
  have hf : Function.Injective f := fun a b hab ↦
    Fin.ext <| by simpa [f] using e.injective hab
  let s : Set α := Set.range f
  classical
  let extVec (w : Fin r → α → ℂ) (x : α) : α → ℂ :=
    if hx : ∃ a : Fin r, f a = x then w hx.choose else 0
  have hextVec : ∀ (w : Fin r → α → ℂ) (a : Fin r), extVec w (f a) = w a := by
    intro w a
    dsimp only [extVec]
    split_ifs with hx
    · congr 1
      exact hf hx.choose_spec
    · exact absurd ⟨a, rfl⟩ hx
  have hortho_ext (w : Fin r → α → ℂ) (hw : IsOrthonormalVecFamily w) :
      ∀ x ∈ s, ∀ y ∈ s, dotProduct (star (extVec w x)) (extVec w y) = if x = y then 1 else 0 := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    simp only [hextVec, (isOrthonormalVecFamily_iff _).mp hw a b, hf.eq_iff]
  obtain ⟨Uu, hUu⟩ := exists_unitaryGroup_col_eq_on_set s (extVec u) (hortho_ext u hu)
  obtain ⟨Uv, hUv⟩ := exists_unitaryGroup_col_eq_on_set s (extVec v) (hortho_ext v hv)
  refine ⟨Uu * star Uv, fun a ↦ ?_⟩
  ext i
  change ((Uu : Matrix α α ℂ) * (Uv : Matrix α α ℂ)ᴴ).mulVec (v a) i = u a i
  rw [← Matrix.mulVec_mulVec]
  have hcolv : ∀ j : α, ((Uv : Matrix α α ℂ)ᴴ.mulVec (v a)) j = if j = f a then 1 else 0 := by
    intro j
    rw [Matrix.mulVec]
    have hdot : dotProduct ((Uv : Matrix α α ℂ)ᴴ j) (v a) =
        ((Uv : Matrix α α ℂ)ᴴ * (Uv : Matrix α α ℂ)) j (f a) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hUv (f a) ⟨a, rfl⟩ k, hextVec]
    rw [hdot, conjTranspose_mul_unitary Uv, Matrix.one_apply]
  rw [Matrix.mulVec]
  simp only [dotProduct, hcolv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [hUu (f a) ⟨a, rfl⟩ i, hextVec]

/-- Dropping zero coefficients from `HasSchmidtDecompWithCoeffs ψ lam` produces a genuine
positive-coefficient Schmidt decomposition of rank `r' ≤ r`. -/
theorem exists_hasSchmidtDecompOfRank_le_of_hasSchmidtDecompWithCoeffs
    {n : ℕ} {d : Fin n → ℕ} {ψ : (∀ k : Fin n, Fin (d k)) → ℂ}
    {r : ℕ} {lam : Fin r → ℝ} (h : HasSchmidtDecompWithCoeffs ψ lam) :
    ∃ r' ≤ r, HasSchmidtDecompOfRank ψ r' := by
  classical
  obtain ⟨hnonneg, u, hu, hψ⟩ := (hasSchmidtDecompWithCoeffs_iff _ _).mp h
  let s : Finset (Fin r) := Finset.univ.filter (fun l ↦ 0 < lam l)
  let r' : ℕ := s.card
  have hr' : r' ≤ r := (Finset.card_filter_le _ _).trans (by simp)
  let e : Fin r' ≃ s := (Finset.equivFin s).symm
  let lam' : Fin r' → ℝ := fun a ↦ lam (e a).1
  let u' : ∀ k : Fin n, Fin r' → (Fin (d k) → ℂ) := fun k a ↦ u k (e a).1
  refine ⟨r', hr', ?_⟩
  rw [hasSchmidtDecompOfRank_iff]
  refine ⟨lam', u', ?_, ?_, ?_⟩
  · intro a
    exact (Finset.mem_filter.mp (e a).2).2
  · intro k
    rw [isOrthonormalVecFamily_iff]
    intro a b
    have hinj : (e a).1 = (e b).1 ↔ a = b := by
      rw [Subtype.coe_inj, e.apply_eq_iff_eq]
    simpa [u', hinj] using (isOrthonormalVecFamily_iff _).mp (hu k) (e a).1 (e b).1
  · intro x
    rw [hψ x]
    have hsub :
        ∑ l : Fin r, (lam l : ℂ) * ∏ k : Fin n, u k l (x k) =
          ∑ l ∈ s, (lam l : ℂ) * ∏ k : Fin n, u k l (x k) := by
      refine (Finset.sum_subset (Finset.subset_univ s) fun l _ hls ↦ ?_).symm
      have hle : lam l ≤ 0 := by
        simpa [s] using hls
      have hzero : lam l = 0 := le_antisymm hle (hnonneg l)
      simp [hzero]
    rw [hsub, ← Finset.sum_coe_sort s]
    exact (Fintype.sum_equiv e _ _ fun a ↦ rfl).symm

/-- A state admitting a Schmidt decomposition with nonnegative coefficients is Schmidt
decomposable. -/
theorem isSchmidtDecomposable_of_hasSchmidtDecompWithCoeffs
    {n : ℕ} {d : Fin n → ℕ} {ψ : (∀ k : Fin n, Fin (d k)) → ℂ}
    {r : ℕ} {lam : Fin r → ℝ} (h : HasSchmidtDecompWithCoeffs ψ lam) :
    IsSchmidtDecomposable ψ :=
  (isSchmidtDecomposable_iff ψ).mpr
    (let ⟨r', _, hr'⟩ := exists_hasSchmidtDecompOfRank_le_of_hasSchmidtDecompWithCoeffs h
    ⟨r', hr'⟩)

end Papers.arxiv_2411_02473
