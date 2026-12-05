module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   Abhishek Pathapati, "On generators of $k$-PSD closures of the positive semidefinite cone",
   arXiv:2405.01208, https://arxiv.org/abs/2405.01208. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01208.Defs

/-!
# Compiled-Source Discrepancy Counterexamples

This module provides compiling Lean counterexamples on canonical carriers for the three
compiled-source statement discrepancies documented in `README.md#formalization-notes`:

1. `lemma6_missing_card_bound_counterexample`: on `Fin 2`, the family
   `ℱ = {{1}, {0}}` of two distinct `1`-element subsets has empty intersection, showing that
   Lemma 6 requires the hypothesis `ℱ.card < n` (`k ≤ n - 1`).
2. `theorem1_part2_rank_zero_submatrix_counterexample`: on `Fin 3`, the rank-`1` PSD matrix
   `diag(0, 0, 1)` spans an extreme ray of `kPsdClosure 3 2`, yet its `{0, 1}` principal
   submatrix is zero (rank `0 ≠ 1`), showing that Theorem 1(2)
   requires `rank ≤ 1` (or positive diagonal entries) on `2 × 2` principal submatrices.
3. `theorem1_part3_rank_zero_submatrix_counterexample`: on `Fin 3`, `diag(0, 0, 1)` spans an
   extreme ray of `kPsdClosure 3 2` (`n - 1 = 2`), yet its `{0, 1}` principal submatrix has
   rank `0 ≠ 1` and its determinant is `0`, showing that clause (a) of Theorem 1(3) applies to
   the rank of `X` itself rather than the rank of every
   `(n - 1) × (n - 1)` principal submatrix.

## Main declarations

* `Papers.arxiv_2405_01208.lemma6_missing_card_bound_counterexample`
* `Papers.arxiv_2405_01208.diagUnitThree`
* `Papers.arxiv_2405_01208.diagUnitThree_spansExtremeRay`
* `Papers.arxiv_2405_01208.theorem1_part2_rank_zero_submatrix_counterexample`
* `Papers.arxiv_2405_01208.theorem1_part3_rank_zero_submatrix_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2405.01208`):
  - Lemma 6 (`\label{lem:6}`, lines 308–312)
  - Theorem 1(2) (`\label{prop:extrays2}`, line 202)
  - Theorem 1(3) (`\label{prop:extrays3}`, lines 203–208)

## Formalization Notes

All three items are recorded with full context in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2405_01208

open Matrix Finset

/-- Counterexample to Lemma 6 when the cardinality hypothesis `k ≤ n - 1` is
omitted: on `Fin 2` (`n = 2`), the `2`-element family `ℱ = {{1}, {0}}` consists of pairwise
distinct subsets of cardinality `1 = n - 1`, yet `⋂ J ∈ ℱ, (J : Set (Fin 2)) = ∅`. -/
theorem lemma6_missing_card_bound_counterexample :
    ∃ (ℱ : Finset (Finset (Fin 2))),
      (∀ J ∈ ℱ, J.card = 2 - 1) ∧
      ¬ ∃ k : Fin 2, ∀ J ∈ ℱ, k ∈ J := by
  refine ⟨{({1} : Finset (Fin 2)), ({0} : Finset (Fin 2))}, ?_, ?_⟩
  · intro J hJ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl <;> rfl
  · rintro ⟨k, hk⟩
    fin_cases k
    · have h0 := hk {1} (by simp)
      simp at h0
    · have h1 := hk {0} (by simp)
      simp at h1

/-- The rank-`1` diagonal matrix `diag(0, 0, 1)` in `Matrix.SymmFrobenius (Fin 3)`. -/
def diagUnitThree : Matrix.SymmFrobenius (Fin 3) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.diagonal ![0, 0, (1 : ℝ)])
    (Matrix.isSymm_diagonal _)

/-- `diagUnitThree` belongs to `kPsdClosure 3 2`. -/
theorem diagUnitThree_mem_kPsdClosure : diagUnitThree ∈ kPsdClosure 3 2 := by
  refine psdCone_le_kPsdClosure 3 2 ?_
  rw [ProperCone.mem_psdCone_iff]
  change (Matrix.diagonal ![0, 0, (1 : ℝ)]).PosSemidef
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- `diagUnitThree` is nonzero. -/
theorem diagUnitThree_ne_zero : diagUnitThree ≠ 0 := by
  intro h0
  have h22 : diagUnitThree.toMatrix 2 2 = 0 := by rw [h0]; rfl
  simp [diagUnitThree] at h22

/-- `diagUnitThree` spans an extreme ray of `kPsdClosure 3 2`. -/
theorem diagUnitThree_spansExtremeRay :
    SpansExtremeRay (kPsdClosure 3 2) diagUnitThree := by
  rw [spansExtremeRay_iff_left]
  refine ⟨diagUnitThree_mem_kPsdClosure, diagUnitThree_ne_zero, fun U hU V hV hUV ↦ ?_⟩
  have hdiag0 : U.toMatrix 0 0 = 0 := by
    have hU0 := diag_nonneg_of_mem_kPsdClosure (by omega) (by omega) hU 0
    have hV0 := diag_nonneg_of_mem_kPsdClosure (by omega) (by omega) hV 0
    have hsum0 : U.toMatrix 0 0 + V.toMatrix 0 0 = 0 := by
      have := congrArg (fun X : Matrix.SymmFrobenius (Fin 3) ↦ X.toMatrix 0 0) hUV
      simpa [diagUnitThree] using this
    linarith
  have hdiag1 : U.toMatrix 1 1 = 0 := by
    have hU1 := diag_nonneg_of_mem_kPsdClosure (by omega) (by omega) hU 1
    have hV1 := diag_nonneg_of_mem_kPsdClosure (by omega) (by omega) hV 1
    have hsum1 : U.toMatrix 1 1 + V.toMatrix 1 1 = 0 := by
      have := congrArg (fun X : Matrix.SymmFrobenius (Fin 3) ↦ X.toMatrix 1 1) hUV
      simpa [diagUnitThree] using this
    linarith
  have hrow0 : ∀ j : Fin 3, U.toMatrix 0 j = 0 :=
    apply_eq_zero_of_diag_eq_zero_of_mem_kPsdClosure (by omega) (by omega) hU hdiag0
  have hrow1 : ∀ j : Fin 3, U.toMatrix 1 j = 0 :=
    apply_eq_zero_of_diag_eq_zero_of_mem_kPsdClosure (by omega) (by omega) hU hdiag1
  refine ⟨U.toMatrix 2 2, diag_nonneg_of_mem_kPsdClosure (by omega) (by omega) hU 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp [diagUnitThree, hrow0 0]
  · simp [diagUnitThree, hrow0 1]
  · simp [diagUnitThree, hrow0 2]
  · simp [diagUnitThree, hrow1 0]
  · simp [diagUnitThree, hrow1 1]
  · simp [diagUnitThree, hrow1 2]
  · simp [diagUnitThree, U.toMatrix_apply_comm 2 0, hrow0 2]
  · simp [diagUnitThree, U.toMatrix_apply_comm 2 1, hrow1 2]
  · simp [diagUnitThree]

/-- Counterexample to the literal "only if" direction of Theorem 1(2):
`diagUnitThree` spans an extreme ray of `kPsdClosure 3 2`, yet its `{0, 1}` principal submatrix
has rank `0 ≠ 1`. -/
theorem theorem1_part2_rank_zero_submatrix_counterexample :
    SpansExtremeRay (kPsdClosure 3 2) diagUnitThree ∧
      ¬ ∀ s : Finset (Fin 3), s.card = 2 →
        (principalSubmatrix diagUnitThree.toMatrix s).rank = 1 := by
  refine ⟨diagUnitThree_spansExtremeRay, fun hall ↦ ?_⟩
  have h01 : ({0, 1} : Finset (Fin 3)).card = 2 := Finset.card_pair (by decide)
  have hrank := hall {0, 1} h01
  have hzero : principalSubmatrix diagUnitThree.toMatrix ({0, 1} : Finset (Fin 3)) = 0 := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [diagUnitThree]
  rw [hzero, Matrix.rank_zero] at hrank
  omega

/-- Counterexample to the literal phrasing of Theorem 1(3)(a): on `Fin 3`
(`n - 1 = 2`), `diagUnitThree` spans an extreme ray of `kPsdClosure 3 2`, yet neither do all
`2 × 2` principal submatrices have rank `1` nor do all `2 × 2` principal submatrices have
rank `3 - 2 = 1` with `det < 0` (since `det(diagUnitThree) = 0`). -/
theorem theorem1_part3_rank_zero_submatrix_counterexample :
    SpansExtremeRay (kPsdClosure 3 2) diagUnitThree ∧
      ¬ ((∀ s : Finset (Fin 3), s.card = 2 →
            (principalSubmatrix diagUnitThree.toMatrix s).rank = 1) ∨
          ((∀ s : Finset (Fin 3), s.card = 2 →
            (principalSubmatrix diagUnitThree.toMatrix s).rank = 3 - 2) ∧
            diagUnitThree.toMatrix.det < 0)) := by
  refine ⟨diagUnitThree_spansExtremeRay, ?_⟩
  rintro (h1 | ⟨_, hdet⟩)
  · exact theorem1_part2_rank_zero_submatrix_counterexample.2 h1
  · have hdet0 : diagUnitThree.toMatrix.det = 0 := by
      simp [diagUnitThree, Matrix.det_diagonal, Fin.prod_univ_three]
    linarith

end Papers.arxiv_2405_01208
