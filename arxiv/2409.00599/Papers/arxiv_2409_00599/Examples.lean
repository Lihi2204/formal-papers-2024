module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihyun Lee, Kyungyong Lee, "An unexpected
   property of $\mathbf{g}$-vectors for rank 3 mutation-cyclic quivers", arXiv:2409.00599,
   https://arxiv.org/abs/2409.00599. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_00599/README.md.
-/

public import Papers.arxiv_2409_00599.Main

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Worked Examples and Errata Counterexamples for `arXiv:2409.00599`

This module formalizes the worked numerical examples from Lee–Lee (`arXiv:2409.00599`,
Subsections 2.1 and 3.1) on the Markov `(3,3,3)` exchange matrix `markovExchangeMatrix` (with
0-indexed vertices `0, 1, 2 : Fin 3` corresponding to 1-indexed vertices `1, 2, 3`), together with
genuine-carrier counterexamples documenting the scope discrepancies in
`README.md#formalization-notes`.

## Main declarations

- **Subsection `example2.1`**: `markov_quiver_arrows`, `markov_initial_framed`,
  `markov_example2_1_step1`, `markov_example2_1_step2`, `markov_example2_1_step3`.
- **Section 3.1 examples**: `markov_section3_example1`, `markov_section3_example2`.
- **Errata counterexamples on `markovExchangeMatrix`**: `errata_thm_rank3_nonreduced`,
  `errata_thm_rank3_regime1_len1`, `errata_thm_rank3_regime1_len2`,
  `errata_sub4_2_regime1_sign_failure`.

## Source correspondence

- `rank3_g_vec.tex` (`arXiv:2409.00599`):
  - `example2.1`: `markov_quiver_arrows`, `markov_initial_framed`, `markov_example2_1_step1`,
    `markov_example2_1_step2`, `markov_example2_1_step3`.
  - Section 3.1 Example 1 (lines 512–650): `markov_section3_example1`.
  - Section 3.1 Example 2 (lines 653–673): `markov_section3_example2`.
  - `README.md#formalization-notes` counterexamples to `thm-rank3`, `sub4.1`, and `sub4.2`:
    `errata_thm_rank3_nonreduced`, `errata_thm_rank3_regime1_len1`,
    `errata_thm_rank3_regime1_len2`, `errata_sub4_2_regime1_sign_failure`.
-/

public section

namespace Papers.arxiv_2409_00599

open Matrix TauCeti ClusterAlgebra

/-! ### 1. Computational Matrix Helpers on `markovExchangeMatrix` -/

section Helpers

private theorem cMatrix_step {B₀ C0 Bw : Matrix (Fin 3) (Fin 3) ℤ} {w : List (Fin 3)}
    {k : Fin 3} {ε : ℤ} (hC : (ySeedAtWord B₀ w).cMatrix = C0)
    (hB : TauCeti.matrixAtWord B₀ w = Bw)
    (hs : cVectorSign ((ySeedAtWord B₀ w).cMatrix k) = ε) :
    (ySeedAtWord B₀ (w ++ [k])).cMatrix =
      Matrix.of fun i j ↦ if i = k then -C0 k j else C0 i j + (ε * Bw k i)⁺ * C0 k j := by
  ext i j
  rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange,
    cMatrixMutation_apply, hs, hC, hB]
  rfl

private theorem gMatrix_step {B₀ G0 Bw : Matrix (Fin 3) (Fin 3) ℤ} {w : List (Fin 3)}
    {k : Fin 3} {ε : ℤ} (hB₀ : IsSkewSymmetric B₀) (hG : gMatrix B₀ w = G0)
    (hB : TauCeti.matrixAtWord B₀ w = Bw)
    (hs : cVectorSign ((ySeedAtWord B₀ w).cMatrix k) = ε) :
    gMatrix B₀ (w ++ [k]) =
      G0 * (diagSignFlip k + colOnly (posPartMat ((-ε) • Bw)) k) := by
  rw [gMatrix_append_singleton_eq_paper hB₀.isSkewSymmetrizer_one, hG, hB, hs]

private theorem cVectorSign_pos_witness {c : Fin 3 → ℤ} {j₀ : Fin 3} (hj : 0 < c j₀) :
    cVectorSign c = 1 :=
  (cVectorSign_eq_one_iff).mpr ⟨j₀, hj⟩

private theorem cVectorSign_neg_witness {c : Fin 3 → ℤ} (h : ∀ j : Fin 3, c j ≤ 0) :
    cVectorSign c = -1 :=
  (cVectorSign_eq_neg_one_iff).mpr h

private theorem markov_B_1 :
    TauCeti.matrixAtWord markovExchangeMatrix [1] =
      Matrix.of ![![0, 3, -6], ![-3, 0, 3], ![6, -3, 0]] := by
  ext i j
  rw [TauCeti.matrixAtWord_singleton, squareMatrixMutation_eq_paper]
  fin_cases i <;> fin_cases j <;> decide

private theorem markov_B_12 :
    TauCeti.matrixAtWord markovExchangeMatrix [1, 2] =
      Matrix.of ![![0, -15, 6], ![15, 0, -3], ![-6, 3, 0]] := by
  rw [show ([1, 2] : List (Fin 3)) = [1] ++ [2] from rfl, TauCeti.matrixAtWord_append,
    TauCeti.matrixAtWord_singleton, markov_B_1]
  ext i j
  rw [squareMatrixMutation_eq_paper]
  fin_cases i <;> fin_cases j <;> decide

private theorem markov_B_120 :
    TauCeti.matrixAtWord markovExchangeMatrix [1, 2, 0] =
      Matrix.of ![![0, 15, -6], ![-15, 0, 87], ![6, -87, 0]] := by
  rw [show ([1, 2, 0] : List (Fin 3)) = [1, 2] ++ [0] from rfl, TauCeti.matrixAtWord_append,
    TauCeti.matrixAtWord_singleton, markov_B_12]
  ext i j
  rw [squareMatrixMutation_eq_paper]
  fin_cases i <;> fin_cases j <;> decide

private theorem markov_B_1201 :
    TauCeti.matrixAtWord markovExchangeMatrix [1, 2, 0, 1] =
      Matrix.of ![![0, -15, 1299], ![15, 0, -87], ![-1299, 87, 0]] := by
  rw [show ([1, 2, 0, 1] : List (Fin 3)) = [1, 2, 0] ++ [1] from rfl,
    TauCeti.matrixAtWord_append, TauCeti.matrixAtWord_singleton, markov_B_120]
  ext i j
  rw [squareMatrixMutation_eq_paper]
  fin_cases i <;> fin_cases j <;> decide

private theorem markov_C_00_raw :
    (ySeedAtWord markovExchangeMatrix []).cMatrix = 1 := by
  rw [ySeedAtWord_nil, initialYSeed_cMatrix]

private theorem markov_C_1_raw :
    (ySeedAtWord markovExchangeMatrix [1]).cMatrix =
      Matrix.of ![![1, 3, 0], ![0, -1, 0], ![0, 0, 1]] := by
  have hs0 : cVectorSign ((ySeedAtWord markovExchangeMatrix []).cMatrix 1) = 1 := by
    rw [markov_C_00_raw]; exact cVectorSign_pos_witness (j₀ := 1) (by decide)
  rw [show ([1] : List (Fin 3)) = [] ++ [1] from rfl,
    cMatrix_step markov_C_00_raw (TauCeti.matrixAtWord_nil _) hs0]
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem markov_C_12_raw :
    (ySeedAtWord markovExchangeMatrix [1, 2]).cMatrix =
      Matrix.of ![![1, 3, 6], ![0, -1, 0], ![0, 0, -1]] := by
  have hs : cVectorSign ((ySeedAtWord markovExchangeMatrix [1]).cMatrix 2) = 1 := by
    rw [markov_C_1_raw]; exact cVectorSign_pos_witness (j₀ := 2) (by decide)
  rw [show ([1, 2] : List (Fin 3)) = [1] ++ [2] from rfl,
    cMatrix_step markov_C_1_raw markov_B_1 hs]
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem markov_C_120_raw :
    (ySeedAtWord markovExchangeMatrix [1, 2, 0]).cMatrix =
      Matrix.of ![![-1, -3, -6], ![0, -1, 0], ![6, 18, 35]] := by
  have hs : cVectorSign ((ySeedAtWord markovExchangeMatrix [1, 2]).cMatrix 0) = 1 := by
    rw [markov_C_12_raw]; exact cVectorSign_pos_witness (j₀ := 0) (by decide)
  rw [show ([1, 2, 0] : List (Fin 3)) = [1, 2] ++ [0] from rfl,
    cMatrix_step markov_C_12_raw markov_B_12 hs]
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem markov_C_1201_raw :
    (ySeedAtWord markovExchangeMatrix [1, 2, 0, 1]).cMatrix =
      Matrix.of ![![-1, -18, -6], ![0, 1, 0], ![6, 18, 35]] := by
  have hs : cVectorSign ((ySeedAtWord markovExchangeMatrix [1, 2, 0]).cMatrix 1) = -1 := by
    rw [markov_C_120_raw]
    exact cVectorSign_neg_witness fun j ↦ by fin_cases j <;> decide
  rw [show ([1, 2, 0, 1] : List (Fin 3)) = [1, 2, 0] ++ [1] from rfl,
    cMatrix_step markov_C_120_raw markov_B_120 hs]
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem markov_G_1 :
    gMatrix markovExchangeMatrix [1] = Matrix.of ![![1, 3, 0], ![0, -1, 0], ![0, 0, 1]] := by
  have hs : cVectorSign ((ySeedAtWord markovExchangeMatrix []).cMatrix 1) = 1 := by
    rw [ySeedAtWord_nil, initialYSeed_cMatrix]
    exact cVectorSign_pos_witness (j₀ := 1) (by decide)
  rw [show ([1] : List (Fin 3)) = [] ++ [1] from rfl,
    gMatrix_step isSkewSymmetric_markovExchangeMatrix (gMatrix_nil _)
      (TauCeti.matrixAtWord_nil _) hs]
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem markov_G_12 :
    gMatrix markovExchangeMatrix [1, 2] = Matrix.of ![![1, 3, 6], ![0, -1, 0], ![0, 0, -1]] := by
  have hs : cVectorSign ((ySeedAtWord markovExchangeMatrix [1]).cMatrix 2) = 1 := by
    rw [markov_C_1_raw]; exact cVectorSign_pos_witness (j₀ := 2) (by decide)
  rw [show ([1, 2] : List (Fin 3)) = [1] ++ [2] from rfl,
    gMatrix_step isSkewSymmetric_markovExchangeMatrix markov_G_1 markov_B_1 hs]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private theorem markov_G_120 :
    gMatrix markovExchangeMatrix [1, 2, 0] =
      Matrix.of ![![35, 3, 6], ![0, -1, 0], ![-6, 0, -1]] := by
  have hs : cVectorSign ((ySeedAtWord markovExchangeMatrix [1, 2]).cMatrix 0) = 1 := by
    rw [markov_C_12_raw]; exact cVectorSign_pos_witness (j₀ := 0) (by decide)
  rw [show ([1, 2, 0] : List (Fin 3)) = [1, 2] ++ [0] from rfl,
    gMatrix_step isSkewSymmetric_markovExchangeMatrix markov_G_12 markov_B_12 hs]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private theorem markov_G_1201 :
    gMatrix markovExchangeMatrix [1, 2, 0, 1] =
      Matrix.of ![![35, 522, 6], ![0, 1, 0], ![-6, -90, -1]] := by
  have hs : cVectorSign ((ySeedAtWord markovExchangeMatrix [1, 2, 0]).cMatrix 1) = -1 := by
    rw [markov_C_120_raw]
    exact cVectorSign_neg_witness fun j ↦ by fin_cases j <;> decide
  rw [show ([1, 2, 0, 1] : List (Fin 3)) = [1, 2, 0] ++ [1] from rfl,
    gMatrix_step isSkewSymmetric_markovExchangeMatrix markov_G_120 markov_B_120 hs]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private theorem markov_G_12010 :
    gMatrix markovExchangeMatrix [1, 2, 0, 1, 0] =
      Matrix.of ![![7795, 522, 6], ![15, 1, 0], ![-1344, -90, -1]] := by
  have hs : cVectorSign ((ySeedAtWord markovExchangeMatrix [1, 2, 0, 1]).cMatrix 0) = -1 := by
    rw [markov_C_1201_raw]
    exact cVectorSign_neg_witness fun j ↦ by fin_cases j <;> decide
  rw [show ([1, 2, 0, 1, 0] : List (Fin 3)) = [1, 2, 0, 1] ++ [0] from rfl,
    gMatrix_step isSkewSymmetric_markovExchangeMatrix markov_G_1201 markov_B_1201 hs]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

end Helpers

/-! ### 2. Subsection `example2.1`: Explicit $C$- and $G$-Matrix Calculations -/

section Example21

/-- Arrow counts in the initial Markov quiver `quiverOfMatrix markovExchangeMatrix`
(`rank3initialquiver`: `1 → 0` weight 3, `2 → 1` weight 3, `0 → 2` weight 3). -/
theorem markov_quiver_arrows :
    @Fintype.card ((quiverOfMatrix markovExchangeMatrix).Hom 1 0)
        (inferInstanceAs (Fintype (Fin (markovExchangeMatrix 1 0).toNat))) = 3 ∧
      @Fintype.card ((quiverOfMatrix markovExchangeMatrix).Hom 2 1)
        (inferInstanceAs (Fintype (Fin (markovExchangeMatrix 2 1).toNat))) = 3 ∧
      @Fintype.card ((quiverOfMatrix markovExchangeMatrix).Hom 0 2)
        (inferInstanceAs (Fintype (Fin (markovExchangeMatrix 0 2).toNat))) = 3 ∧
      @Fintype.card ((quiverOfMatrix markovExchangeMatrix).Hom 0 1)
        (inferInstanceAs (Fintype (Fin (markovExchangeMatrix 0 1).toNat))) = 0 ∧
      @Fintype.card ((quiverOfMatrix markovExchangeMatrix).Hom 1 2)
        (inferInstanceAs (Fintype (Fin (markovExchangeMatrix 1 2).toNat))) = 0 ∧
      @Fintype.card ((quiverOfMatrix markovExchangeMatrix).Hom 2 0)
        (inferInstanceAs (Fintype (Fin (markovExchangeMatrix 2 0).toNat))) = 0 := by
  simp only [arrowCount_quiverOfMatrix]
  decide

/-- Initial framed matrix `principalExtendedAtWord markovExchangeMatrix []` and initial matrices
`paperCMatrix markovExchangeMatrix [] = 1` and `gMatrix markovExchangeMatrix [] = 1`. -/
theorem markov_initial_framed :
    (principalExtendedAtWord markovExchangeMatrix []).submatrix Function.Embedding.inl id =
        markovExchangeMatrix ∧
      paperCMatrix markovExchangeMatrix [] = 1 ∧
      gMatrix markovExchangeMatrix [] = 1 := by
  refine ⟨?_, paperCMatrix_nil _, gMatrix_nil _⟩
  ext i j
  simp [principalExtendedAtWord_nil]

/-- Subsection `example2.1`, case (i): `w = [1]` (1-indexed `[2]`). -/
theorem markov_example2_1_step1 :
    cVectorSign ((ySeedAtWord markovExchangeMatrix []).cMatrix 1) = 1 ∧
      colOnly (posPartMat ((-1 : ℤ) • paperCMatrix markovExchangeMatrix [])) 1 = 0 ∧
      colOnly (posPartMat (-markovExchangeMatrix)) 1 =
        Matrix.of ![![0, 3, 0], ![0, 0, 0], ![0, 0, 0]] ∧
      gMatrix markovExchangeMatrix [1] = Matrix.of ![![1, 3, 0], ![0, -1, 0], ![0, 0, 1]] := by
  have hs : cVectorSign ((ySeedAtWord markovExchangeMatrix []).cMatrix 1) = 1 := by
    rw [ySeedAtWord_nil, initialYSeed_cMatrix]
    exact cVectorSign_pos_witness (j₀ := 1) (by decide)
  refine ⟨hs, ?_, ?_, markov_G_1⟩
  · ext i j; rw [paperCMatrix_nil]; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Subsection `example2.1`, case (ii): `w = [1, 2]` (1-indexed `[2, 3]`). -/
theorem markov_example2_1_step2 :
    TauCeti.matrixAtWord markovExchangeMatrix [1] =
        Matrix.of ![![0, 3, -6], ![-3, 0, 3], ![6, -3, 0]] ∧
      paperCMatrix markovExchangeMatrix [1] =
        Matrix.of ![![1, 0, 0], ![3, -1, 0], ![0, 0, 1]] ∧
      cVectorSign ((ySeedAtWord markovExchangeMatrix [1]).cMatrix 2) = 1 ∧
      colOnly (posPartMat ((-1 : ℤ) • paperCMatrix markovExchangeMatrix [1])) 2 = 0 ∧
      colOnly (posPartMat (-TauCeti.matrixAtWord markovExchangeMatrix [1])) 2 =
        Matrix.of ![![0, 0, 6], ![0, 0, 0], ![0, 0, 0]] ∧
      gMatrix markovExchangeMatrix [1, 2] =
        Matrix.of ![![1, 3, 6], ![0, -1, 0], ![0, 0, -1]] := by
  have hC : paperCMatrix markovExchangeMatrix [1] =
      Matrix.of ![![1, 0, 0], ![3, -1, 0], ![0, 0, 1]] := by
    ext i j; rw [paperCMatrix_apply, markov_C_1_raw]; fin_cases i <;> fin_cases j <;> decide
  have hs : cVectorSign ((ySeedAtWord markovExchangeMatrix [1]).cMatrix 2) = 1 := by
    rw [markov_C_1_raw]; exact cVectorSign_pos_witness (j₀ := 2) (by decide)
  refine ⟨markov_B_1, hC, hs, ?_, ?_, markov_G_12⟩
  · ext i j; rw [hC]; fin_cases i <;> fin_cases j <;> decide
  · ext i j; rw [markov_B_1]; fin_cases i <;> fin_cases j <;> decide

/-- Subsection `example2.1`, case (iii): `w = [1, 2, 0]` (1-indexed `[2, 3, 1]`). -/
theorem markov_example2_1_step3 :
    TauCeti.matrixAtWord markovExchangeMatrix [1, 2] =
        Matrix.of ![![0, -15, 6], ![15, 0, -3], ![-6, 3, 0]] ∧
      paperCMatrix markovExchangeMatrix [1, 2] =
        Matrix.of ![![1, 0, 0], ![3, -1, 0], ![6, 0, -1]] ∧
      cVectorSign ((ySeedAtWord markovExchangeMatrix [1, 2]).cMatrix 0) = 1 ∧
      colOnly (posPartMat ((-1 : ℤ) • paperCMatrix markovExchangeMatrix [1, 2])) 0 = 0 ∧
      colOnly (posPartMat (-TauCeti.matrixAtWord markovExchangeMatrix [1, 2])) 0 =
        Matrix.of ![![0, 0, 0], ![0, 0, 0], ![6, 0, 0]] ∧
      gMatrix markovExchangeMatrix [1, 2, 0] =
        Matrix.of ![![35, 3, 6], ![0, -1, 0], ![-6, 0, -1]] := by
  have hC : paperCMatrix markovExchangeMatrix [1, 2] =
      Matrix.of ![![1, 0, 0], ![3, -1, 0], ![6, 0, -1]] := by
    ext i j; rw [paperCMatrix_apply, markov_C_12_raw]; fin_cases i <;> fin_cases j <;> decide
  have hs : cVectorSign ((ySeedAtWord markovExchangeMatrix [1, 2]).cMatrix 0) = 1 := by
    rw [markov_C_12_raw]; exact cVectorSign_pos_witness (j₀ := 0) (by decide)
  refine ⟨markov_B_12, hC, hs, ?_, ?_, markov_G_120⟩
  · ext i j; rw [hC]; fin_cases i <;> fin_cases j <;> decide
  · ext i j; rw [markov_B_12]; fin_cases i <;> fin_cases j <;> decide

end Example21

/-! ### 3. Section 3.1 Examples of Theorem `thm-rank3` and Corollary `cor-rank3` -/

section Section31Examples

/-- Section 3.1, Example 1: explicit verification of `A^{[1]}`, `D^{(2,0)}`, `D^{(2,1)}`,
`A^{[1,2]} = (D^{(2,0)})ᵀ A^{[1]} D^{(2,0)} = (D^{(2,1)})ᵀ A^{[1]} D^{(2,1)} =
(G^{[1,2,0]})ᵀ A^{[1]} G^{[1,2,0]}`, and the extended identities for `[1,2,0,1]` and `[1,2,0,1,0]`.
-/
theorem markov_section3_example1 :
    let A1 := aMatrixAtWord markovExchangeMatrix [1]
    let A12 := aMatrixAtWord markovExchangeMatrix [1, 2]
    let A120 := aMatrixAtWord markovExchangeMatrix [1, 2, 0]
    let A1201 := aMatrixAtWord markovExchangeMatrix [1, 2, 0, 1]
    A1 = Matrix.of ![![2, 3, 6], ![3, 2, 3], ![6, 3, 2]] ∧
      dMatrix A1 2 0 = Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![6, 0, 1]] ∧
      dMatrix A1 2 1 = Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 3, 1]] ∧
      A12 = Matrix.of ![![2, 15, 6], ![15, 2, 3], ![6, 3, 2]] ∧
      (dMatrix A1 2 0)ᵀ * A1 * dMatrix A1 2 0 = A12 ∧
      (dMatrix A1 2 1)ᵀ * A1 * dMatrix A1 2 1 = A12 ∧
      A12 = (gMatrix markovExchangeMatrix [1, 2, 0])ᵀ * A1 *
        gMatrix markovExchangeMatrix [1, 2, 0] ∧
      gMatrix markovExchangeMatrix [1, 2, 0, 1] =
        Matrix.of ![![35, 522, 6], ![0, 1, 0], ![-6, -90, -1]] ∧
      A120 = Matrix.of ![![2, 15, 6], ![15, 2, 87], ![6, 87, 2]] ∧
      A120 = (gMatrix markovExchangeMatrix [1, 2, 0, 1])ᵀ * A1 *
        gMatrix markovExchangeMatrix [1, 2, 0, 1] ∧
      gMatrix markovExchangeMatrix [1, 2, 0, 1, 0] =
        Matrix.of ![![7795, 522, 6], ![15, 1, 0], ![-1344, -90, -1]] ∧
      A1201 = Matrix.of ![![2, 15, 1299], ![15, 2, 87], ![1299, 87, 2]] ∧
      A1201 = (gMatrix markovExchangeMatrix [1, 2, 0, 1, 0])ᵀ * A1 *
        gMatrix markovExchangeMatrix [1, 2, 0, 1, 0] := by
  have hcomp := isSkewSymmetric_markovExchangeMatrix.aMatrixAtWord_eq_pseudoCartanCompanion
    isMutationCyclic_markovExchangeMatrix
  have hA1 : aMatrixAtWord markovExchangeMatrix [1] =
      Matrix.of ![![2, 3, 6], ![3, 2, 3], ![6, 3, 2]] := by
    rw [hcomp [1], markov_B_1]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hA12 : aMatrixAtWord markovExchangeMatrix [1, 2] =
      Matrix.of ![![2, 15, 6], ![15, 2, 3], ![6, 3, 2]] := by
    rw [hcomp [1, 2], markov_B_12]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hA120 : aMatrixAtWord markovExchangeMatrix [1, 2, 0] =
      Matrix.of ![![2, 15, 6], ![15, 2, 87], ![6, 87, 2]] := by
    rw [hcomp [1, 2, 0], markov_B_120]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hA1201 : aMatrixAtWord markovExchangeMatrix [1, 2, 0, 1] =
      Matrix.of ![![2, 15, 1299], ![15, 2, 87], ![1299, 87, 2]] := by
    rw [hcomp [1, 2, 0, 1], markov_B_1201]; ext i j; fin_cases i <;> fin_cases j <;> decide
  refine ⟨hA1, ?_, ?_, hA12, ?_, ?_, ?_, markov_G_1201, hA120, ?_, markov_G_12010, hA1201, ?_⟩
  · ext i j; rw [hA1]; fin_cases i <;> fin_cases j <;> decide
  · ext i j; rw [hA1]; fin_cases i <;> fin_cases j <;> decide
  · ext i j; rw [hA1, hA12]; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; rw [hA1, hA12]; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  · exact thm_rank3_markov_witness
  · exact thm_rank3 isSkewSymmetric_markovExchangeMatrix isMutationCyclic_markovExchangeMatrix
      (by decide) (by rw [isReducedWord_iff]; decide) (by decide)
  · exact thm_rank3 isSkewSymmetric_markovExchangeMatrix isMutationCyclic_markovExchangeMatrix
      (by decide) (by rw [isReducedWord_iff]; decide) (by decide)

/-- Section 3.1, Example 2: `g`-vectors for `[], [1], [1, 2], [1, 2, 0]` on `markovExchangeMatrix`
and evaluation of `q(x) = x₀² + x₁² + x₂² + 3 x₀ x₁ + 3 x₁ x₂ + 6 x₂ x₀ = 1` on all six distinct
column vectors `![1,0,0]`, `![0,1,0]`, `![0,0,1]`, `![3,-1,0]`, `![6,0,-1]`, `![35,0,-6]`. -/
theorem markov_section3_example2 :
    let B1 := TauCeti.matrixAtWord markovExchangeMatrix [1]
    quadForm B1 (gVector markovExchangeMatrix [] 0) = 1 ∧
      quadForm B1 (gVector markovExchangeMatrix [] 1) = 1 ∧
      quadForm B1 (gVector markovExchangeMatrix [] 2) = 1 ∧
      quadForm B1 (gVector markovExchangeMatrix [1] 1) = 1 ∧
      quadForm B1 (gVector markovExchangeMatrix [1, 2] 2) = 1 ∧
      quadForm B1 (gVector markovExchangeMatrix [1, 2, 0] 0) = 1 ∧
      gVector markovExchangeMatrix [1] 1 = ![3, -1, 0] ∧
      gVector markovExchangeMatrix [1, 2] 2 = ![6, 0, -1] ∧
      gVector markovExchangeMatrix [1, 2, 0] 0 = ![35, 0, -6] ∧
      quadForm B1 ![1, 0, 0] = 1 ∧
      quadForm B1 ![0, 1, 0] = 1 ∧
      quadForm B1 ![0, 0, 1] = 1 ∧
      quadForm B1 ![3, -1, 0] = 1 ∧
      quadForm B1 ![6, 0, -1] = 1 ∧
      quadForm B1 ![35, 0, -6] = 1 := by
  have hg1 : gVector markovExchangeMatrix [1] 1 = ![3, -1, 0] := by
    ext i; rw [gVector_apply, markov_G_1]; fin_cases i <;> decide
  have hg2 : gVector markovExchangeMatrix [1, 2] 2 = ![6, 0, -1] := by
    ext i; rw [gVector_apply, markov_G_12]; fin_cases i <;> decide
  have hg3 : gVector markovExchangeMatrix [1, 2, 0] 0 = ![35, 0, -6] := by
    ext i; rw [gVector_apply, markov_G_120]; fin_cases i <;> decide
  refine ⟨cor_rank3_nil markovExchangeMatrix 1 0, cor_rank3_nil markovExchangeMatrix 1 1,
    cor_rank3_nil markovExchangeMatrix 1 2, ?_, ?_, cor_rank3_markov_witness 0, hg1, hg2, hg3,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cor_rank3 isSkewSymmetric_markovExchangeMatrix isMutationCyclic_markovExchangeMatrix
      (by decide) (by rw [isReducedWord_iff]; decide) 1
  · exact cor_rank3 isSkewSymmetric_markovExchangeMatrix isMutationCyclic_markovExchangeMatrix
      (by decide) (by rw [isReducedWord_iff]; decide) 2
  all_goals rw [quadForm_def, markov_B_1]; decide

end Section31Examples

/-! ### 4. Genuine-Carrier `README.md#formalization-notes` Counterexamples on
`markovExchangeMatrix` -/

section ErrataCounterexamples

private theorem markov_B_0 :
    TauCeti.matrixAtWord markovExchangeMatrix [0] =
      Matrix.of ![![0, 3, -3], ![-3, 0, 6], ![3, -6, 0]] := by
  ext i j
  rw [TauCeti.matrixAtWord_singleton, squareMatrixMutation_eq_paper]
  fin_cases i <;> fin_cases j <;> decide

private theorem markov_B_02 :
    TauCeti.matrixAtWord markovExchangeMatrix [0, 2] =
      Matrix.of ![![0, -15, 3], ![15, 0, -6], ![-3, 6, 0]] := by
  rw [show ([0, 2] : List (Fin 3)) = [0] ++ [2] from rfl, TauCeti.matrixAtWord_append,
    TauCeti.matrixAtWord_singleton, markov_B_0]
  ext i j
  rw [squareMatrixMutation_eq_paper]
  fin_cases i <;> fin_cases j <;> decide

private theorem markov_C_0_raw :
    (ySeedAtWord markovExchangeMatrix [0]).cMatrix =
      Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![3, 0, 1]] := by
  have hs : cVectorSign ((ySeedAtWord markovExchangeMatrix []).cMatrix 0) = 1 := by
    rw [markov_C_00_raw]; exact cVectorSign_pos_witness (j₀ := 0) (by decide)
  rw [show ([0] : List (Fin 3)) = [] ++ [0] from rfl,
    cMatrix_step markov_C_00_raw (TauCeti.matrixAtWord_nil _) hs]
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem markov_C_02_raw :
    (ySeedAtWord markovExchangeMatrix [0, 2]).cMatrix =
      Matrix.of ![![8, 0, 3], ![0, 1, 0], ![-3, 0, -1]] := by
  have hs : cVectorSign ((ySeedAtWord markovExchangeMatrix [0]).cMatrix 2) = 1 := by
    rw [markov_C_0_raw]; exact cVectorSign_pos_witness (j₀ := 2) (by decide)
  rw [show ([0, 2] : List (Fin 3)) = [0] ++ [2] from rfl,
    cMatrix_step markov_C_0_raw markov_B_0 hs]
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem markov_G_0 :
    gMatrix markovExchangeMatrix [0] = Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![3, 0, 1]] := by
  have hs : cVectorSign ((ySeedAtWord markovExchangeMatrix []).cMatrix 0) = 1 := by
    rw [ySeedAtWord_nil, initialYSeed_cMatrix]
    exact cVectorSign_pos_witness (j₀ := 0) (by decide)
  rw [show ([0] : List (Fin 3)) = [] ++ [0] from rfl,
    gMatrix_step isSkewSymmetric_markovExchangeMatrix (gMatrix_nil _)
      (TauCeti.matrixAtWord_nil _) hs]
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem markov_G_02 :
    gMatrix markovExchangeMatrix [0, 2] =
      Matrix.of ![![-1, 0, -3], ![0, 1, 0], ![3, 0, 8]] := by
  have hs : cVectorSign ((ySeedAtWord markovExchangeMatrix [0]).cMatrix 2) = 1 := by
    rw [markov_C_0_raw]; exact cVectorSign_pos_witness (j₀ := 2) (by decide)
  rw [show ([0, 2] : List (Fin 3)) = [0] ++ [2] from rfl,
    gMatrix_step isSkewSymmetric_markovExchangeMatrix markov_G_0 markov_B_0 hs]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private theorem markov_G_020 :
    gMatrix markovExchangeMatrix [0, 2, 0] =
      Matrix.of ![![-8, 0, -3], ![0, 1, 0], ![21, 0, 8]] := by
  have hs : cVectorSign ((ySeedAtWord markovExchangeMatrix [0, 2]).cMatrix 0) = 1 := by
    rw [markov_C_02_raw]; exact cVectorSign_pos_witness (j₀ := 0) (by decide)
  rw [show ([0, 2, 0] : List (Fin 3)) = [0, 2] ++ [0] from rfl,
    gMatrix_step isSkewSymmetric_markovExchangeMatrix markov_G_02 markov_B_02 hs]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- **Erratum counterexample (non-reduced `w ++ [m]`)**: on `markovExchangeMatrix` (which is
skew-symmetric and mutation-cyclic), `w = [1, 2]` is reduced of length `2 ≥ 1` starting at
`i₀ = 1`, and `m = 2` makes `w ++ [m] = [1, 2, 2]` non-reduced. Then `gMatrix` cancels `[2, 2]`
to `gMatrix markovExchangeMatrix [1]`, so `(G^{[1, 2, 2]})ᵀ * A^{[1]} * G^{[1, 2, 2]}` equals
`A^{[1, 0]}` rather than `A^{[1, 2]}`. -/
theorem errata_thm_rank3_nonreduced :
    IsSkewSymmetric markovExchangeMatrix ∧
      IsMutationCyclic markovExchangeMatrix ∧
      IsReducedWord [1, 2] ∧
      ([1, 2] : List (Fin 3)).head? = some 1 ∧
      ¬ IsReducedWord [1, 2, 2] ∧
      gMatrix markovExchangeMatrix [1, 2, 2] = gMatrix markovExchangeMatrix [1] ∧
      (gMatrix markovExchangeMatrix [1, 2, 2])ᵀ * aMatrixAtWord markovExchangeMatrix [1] *
          gMatrix markovExchangeMatrix [1, 2, 2] =
        aMatrixAtWord markovExchangeMatrix [1, 0] ∧
      aMatrixAtWord markovExchangeMatrix [1, 2] ≠
        (gMatrix markovExchangeMatrix [1, 2, 2])ᵀ * aMatrixAtWord markovExchangeMatrix [1] *
          gMatrix markovExchangeMatrix [1, 2, 2] := by
  have hg_cancel : gMatrix markovExchangeMatrix [1, 2, 2] = gMatrix markovExchangeMatrix [1] := by
    rw [show ([1, 2, 2] : List (Fin 3)) = [1] ++ [2, 2] from rfl,
      gMatrix_append_pair_same isSkewSymmetric_markovExchangeMatrix.isSkewSymmetrizer_one]
  have hreg1 : (gMatrix markovExchangeMatrix [1])ᵀ * aMatrixAtWord markovExchangeMatrix [1] *
      gMatrix markovExchangeMatrix [1] = aMatrixAtWord markovExchangeMatrix [1, 0] := by
    have hnot : inNeighbor markovExchangeMatrix 1 ∉ [1] := by
      simp [inNeighbor_def, markovExchangeMatrix_apply]
    obtain ⟨p, hlast, hinv1⟩ := (regime1_or_regime2 isSkewSymmetric_markovExchangeMatrix
      isMutationCyclic_markovExchangeMatrix 1 [1] (by decide)
      (by rw [isReducedWord_iff]; decide)).1 hnot
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    have hmul := regime1Invariant_mul_eq hinv1
    have hout : outNeighbor markovExchangeMatrix 1 = 0 := by
      simp [outNeighbor_def, markovExchangeMatrix_apply]
    simpa [hout] using hmul
  have hcomp := isSkewSymmetric_markovExchangeMatrix.aMatrixAtWord_eq_pseudoCartanCompanion
    isMutationCyclic_markovExchangeMatrix
  have hB10 : TauCeti.matrixAtWord markovExchangeMatrix [1, 0] =
      Matrix.of ![![0, -3, 6], ![3, 0, -15], ![-6, 15, 0]] := by
    rw [show ([1, 0] : List (Fin 3)) = [1] ++ [0] from rfl, TauCeti.matrixAtWord_append,
      TauCeti.matrixAtWord_singleton, markov_B_1]
    ext i j; rw [squareMatrixMutation_eq_paper]; fin_cases i <;> fin_cases j <;> decide
  have hne : aMatrixAtWord markovExchangeMatrix [1, 2] ≠
      aMatrixAtWord markovExchangeMatrix [1, 0] := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    rw [hcomp [1, 2], hcomp [1, 0], markov_B_12, hB10] at h01
    revert h01; decide
  refine ⟨isSkewSymmetric_markovExchangeMatrix, isMutationCyclic_markovExchangeMatrix,
    by rw [isReducedWord_iff]; decide, by decide, by rw [isReducedWord_iff]; decide,
    hg_cancel, ?_, ?_⟩
  · rw [hg_cancel]; exact hreg1
  · rw [hg_cancel, hreg1]; exact hne

/-- **Erratum counterexample (Regime 1 failure, length 1 reduced word)**: on
`markovExchangeMatrix`, `w = [0]` starts at `i₀ = 0`, `m = 2 = outNeighbor markovExchangeMatrix 0`,
so `w ++ [m] = [0, 2]` is reduced, yet `inNeighbor markovExchangeMatrix 0 = 1 ∉ [0, 2]`. Here
`aMatrixAtWord markovExchangeMatrix [0] ≠ (gMatrix markovExchangeMatrix [0, 2])ᵀ * ...`; instead
the RHS equals `aMatrixAtWord markovExchangeMatrix [0, 2, 0]` (`baseStep_one_three`). -/
theorem errata_thm_rank3_regime1_len1 :
    IsSkewSymmetric markovExchangeMatrix ∧
      IsMutationCyclic markovExchangeMatrix ∧
      ([0] : List (Fin 3)).head? = some 0 ∧
      IsReducedWord [0, 2] ∧
      inNeighbor markovExchangeMatrix 0 ∉ ([0, 2] : List (Fin 3)) ∧
      (gMatrix markovExchangeMatrix [0, 2])ᵀ * aMatrixAtWord markovExchangeMatrix [0] *
          gMatrix markovExchangeMatrix [0, 2] =
        aMatrixAtWord markovExchangeMatrix [0, 2, 0] ∧
      aMatrixAtWord markovExchangeMatrix [0] ≠
        (gMatrix markovExchangeMatrix [0, 2])ᵀ * aMatrixAtWord markovExchangeMatrix [0] *
          gMatrix markovExchangeMatrix [0, 2] := by
  have hcomp := isSkewSymmetric_markovExchangeMatrix.aMatrixAtWord_eq_pseudoCartanCompanion
    isMutationCyclic_markovExchangeMatrix
  have hB020 : TauCeti.matrixAtWord markovExchangeMatrix [0, 2, 0] =
      Matrix.of ![![0, 15, -3], ![-15, 0, 39], ![3, -39, 0]] := by
    rw [show ([0, 2, 0] : List (Fin 3)) = [0, 2] ++ [0] from rfl, TauCeti.matrixAtWord_append,
      TauCeti.matrixAtWord_singleton, markov_B_02]
    ext i j; rw [squareMatrixMutation_eq_paper]; fin_cases i <;> fin_cases j <;> decide
  have hA0 : aMatrixAtWord markovExchangeMatrix [0] =
      Matrix.of ![![2, 3, 3], ![3, 2, 6], ![3, 6, 2]] := by
    rw [hcomp [0], markov_B_0]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hrhs : (gMatrix markovExchangeMatrix [0, 2])ᵀ * aMatrixAtWord markovExchangeMatrix [0] *
      gMatrix markovExchangeMatrix [0, 2] = aMatrixAtWord markovExchangeMatrix [0, 2, 0] := by
    have hmk : markovExchangeMatrix = genericCyclicMatrix 3 3 3 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hmk]
    exact (baseStep_one_three (b₁₂ := 3) (b₁₃ := 3) (b₂₃ := 3)
      (by decide) (by decide) (by decide) (by decide)).2
  have hne : aMatrixAtWord markovExchangeMatrix [0] ≠
      aMatrixAtWord markovExchangeMatrix [0, 2, 0] := by
    intro h
    have h12 := congr_fun (congr_fun h 1) 2
    rw [hA0, hcomp [0, 2, 0], hB020] at h12
    revert h12; decide
  refine ⟨isSkewSymmetric_markovExchangeMatrix, isMutationCyclic_markovExchangeMatrix,
    by decide, by rw [isReducedWord_iff]; decide,
    by simp [inNeighbor_def, markovExchangeMatrix_apply], hrhs, ?_⟩
  rw [hrhs]; exact hne

/-- **Erratum counterexample (Regime 1 failure, length 2 reduced word)**: on
`markovExchangeMatrix`, `w = [0, 2]` starts at `i₀ = 0` and `w ++ [0] = [0, 2, 0]` is reduced of
length `3`, yet `inNeighbor markovExchangeMatrix 0 = 1 ∉ [0, 2, 0]`. Here
`aMatrixAtWord markovExchangeMatrix [0, 2] ≠ (gMatrix markovExchangeMatrix [0, 2, 0])ᵀ * ...`;
instead the RHS equals `aMatrixAtWord markovExchangeMatrix [0, 2, 0, 2]`. -/
theorem errata_thm_rank3_regime1_len2 :
    IsSkewSymmetric markovExchangeMatrix ∧
      IsMutationCyclic markovExchangeMatrix ∧
      ([0, 2] : List (Fin 3)).head? = some 0 ∧
      IsReducedWord [0, 2, 0] ∧
      inNeighbor markovExchangeMatrix 0 ∉ ([0, 2, 0] : List (Fin 3)) ∧
      (gMatrix markovExchangeMatrix [0, 2, 0])ᵀ * aMatrixAtWord markovExchangeMatrix [0] *
          gMatrix markovExchangeMatrix [0, 2, 0] =
        aMatrixAtWord markovExchangeMatrix [0, 2, 0, 2] ∧
      aMatrixAtWord markovExchangeMatrix [0, 2] ≠
        (gMatrix markovExchangeMatrix [0, 2, 0])ᵀ * aMatrixAtWord markovExchangeMatrix [0] *
          gMatrix markovExchangeMatrix [0, 2, 0] := by
  have hcomp := isSkewSymmetric_markovExchangeMatrix.aMatrixAtWord_eq_pseudoCartanCompanion
    isMutationCyclic_markovExchangeMatrix
  have hB020 : TauCeti.matrixAtWord markovExchangeMatrix [0, 2, 0] =
      Matrix.of ![![0, 15, -3], ![-15, 0, 39], ![3, -39, 0]] := by
    rw [show ([0, 2, 0] : List (Fin 3)) = [0, 2] ++ [0] from rfl, TauCeti.matrixAtWord_append,
      TauCeti.matrixAtWord_singleton, markov_B_02]
    ext i j; rw [squareMatrixMutation_eq_paper]; fin_cases i <;> fin_cases j <;> decide
  have hB0202 : TauCeti.matrixAtWord markovExchangeMatrix [0, 2, 0, 2] =
      Matrix.of ![![0, -102, 3], ![102, 0, -39], ![-3, 39, 0]] := by
    rw [show ([0, 2, 0, 2] : List (Fin 3)) = [0, 2, 0] ++ [2] from rfl,
      TauCeti.matrixAtWord_append, TauCeti.matrixAtWord_singleton, hB020]
    ext i j; rw [squareMatrixMutation_eq_paper]; fin_cases i <;> fin_cases j <;> decide
  have hA0 : aMatrixAtWord markovExchangeMatrix [0] =
      Matrix.of ![![2, 3, 3], ![3, 2, 6], ![3, 6, 2]] := by
    rw [hcomp [0], markov_B_0]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hrhs : (gMatrix markovExchangeMatrix [0, 2, 0])ᵀ * aMatrixAtWord markovExchangeMatrix [0] *
      gMatrix markovExchangeMatrix [0, 2, 0] = aMatrixAtWord markovExchangeMatrix [0, 2, 0, 2] := by
    ext i j
    rw [markov_G_020, hA0, hcomp [0, 2, 0, 2], hB0202]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hne : aMatrixAtWord markovExchangeMatrix [0, 2] ≠
      aMatrixAtWord markovExchangeMatrix [0, 2, 0, 2] := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    rw [hcomp [0, 2], markov_B_02, hcomp [0, 2, 0, 2], hB0202] at h01
    revert h01; decide
  refine ⟨isSkewSymmetric_markovExchangeMatrix, isMutationCyclic_markovExchangeMatrix,
    by decide, by rw [isReducedWord_iff]; decide,
    by simp [inNeighbor_def, markovExchangeMatrix_apply], hrhs, ?_⟩
  rw [hrhs]; exact hne

/-- **Erratum counterexample (Section 4.2 sign condition in Regime 1)**: at `w = [0]`, `m = 2`,
`u = 1` (`inNeighbor markovExchangeMatrix 0`), we have
`-cVectorSign ((ySeedAtWord markovExchangeMatrix [0, 2]).cMatrix 1) * B^{[0, 2]}_{2 1} = -6 < 0`,
so the positive-part factor `[-\mathrm{sgn}(\mathbf{c}_u^{\bw[m]}) b_{mu}^{\bw[m]}]_+` vanishes
outside Regime 2. -/
theorem errata_sub4_2_regime1_sign_failure :
    -cVectorSign ((ySeedAtWord markovExchangeMatrix [0, 2]).cMatrix 1) *
        TauCeti.matrixAtWord markovExchangeMatrix [0, 2] 2 1 = -6 ∧
      (-cVectorSign ((ySeedAtWord markovExchangeMatrix [0, 2]).cMatrix 1) *
        TauCeti.matrixAtWord markovExchangeMatrix [0, 2] 2 1)⁺ = 0 := by
  have hs : cVectorSign ((ySeedAtWord markovExchangeMatrix [0, 2]).cMatrix 1) = 1 := by
    rw [markov_C_02_raw]; exact cVectorSign_pos_witness (j₀ := 1) (by decide)
  have hval : -cVectorSign ((ySeedAtWord markovExchangeMatrix [0, 2]).cMatrix 1) *
      TauCeti.matrixAtWord markovExchangeMatrix [0, 2] 2 1 = -6 := by
    rw [hs, markov_B_02]; decide
  refine ⟨hval, ?_⟩
  rw [hval]; decide

end ErrataCounterexamples

end Papers.arxiv_2409_00599
