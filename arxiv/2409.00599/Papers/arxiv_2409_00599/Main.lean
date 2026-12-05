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

public import Papers.arxiv_2409_00599.TwoRegimes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Theorems for Rank-3 Mutation-Cyclic Quivers

This module proves the main results of Lee–Lee (`arXiv:2409.00599`, Sections 3–4):

1. **Repaired Theorem (`thm_rank3`) & dichotomy (`thm_rank3_dichotomy`)**: Proves
   `aMatrixAtWord B₀ w = (gMatrix B₀ (w ++ [m]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (w ++ [m])`
   under the sharp hypotheses `IsReducedWord (w ++ [m])` and `inNeighbor B₀ i₀ ∈ w ++ [m]`, plus
   `thm_rank3_companion` and the exact Regime-1 formula `thm_rank3_dichotomy` when
   `inNeighbor B₀ i₀ ∉ w ++ [m]`.
2. **Unconditional Corollary (`cor_rank3`, `cor_rank3_nil`)**: Every column `gVector B₀ w j` for
   every reduced word `w` starting at `i₀` (and `w = []`) satisfies
   `quadForm (TauCeti.matrixAtWord B₀ [i₀]) (gVector B₀ w j) = 1`.
3. **Section 4 explicit computations & Markov witness**: Symbolic §4.1 (`baseStep_one_two`,
   `baseStep_one_three`, `two_le_mul_sub_of_isMutationCyclic`), §4.2 (`inductiveStep_dMatrix_step`,
   `inductiveStep_sub4_2`), and non-vacuous Markov `(3,3,3)` instantiations
   (`thm_rank3_markov_witness`, `cor_rank3_markov_witness`).

## Main declarations

- `thm_rank3`, `thm_rank3_companion`, `thm_rank3_dichotomy`
- `cor_rank3`, `cor_rank3_nil`
- `genericCyclicMatrix`, `isSkewSymmetric_genericCyclicMatrix`, `two_le_mul_sub_of_isMutationCyclic`
- `baseStep_one_two`, `baseStep_one_three`, `inductiveStep_dMatrix_step`, `inductiveStep_sub4_2`
- `thm_rank3_markov_witness`, `cor_rank3_markov_witness`

## Source correspondence

- `rank3_g_vec.tex` (`arXiv:2409.00599`):
  - Theorem `thm-rank3`: `thm_rank3`, `thm_rank3_companion`, `thm_rank3_dichotomy`.
  - Corollary `cor-rank3`: `cor_rank3`, `cor_rank3_nil`.
  - Subsection `sub4.1`: `genericCyclicMatrix`, `two_le_mul_sub_of_isMutationCyclic`,
    `baseStep_one_two`, `baseStep_one_three`.
  - Subsection `sub4.2`: `inductiveStep_dMatrix_step`, `inductiveStep_sub4_2`.
-/

public section

namespace Papers.arxiv_2409_00599

open Matrix TauCeti ClusterAlgebra

private theorem fin3_cases_main (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by omega

private theorem matrix_one_row (i : Fin 3) : (1 : Matrix (Fin 3) (Fin 3) ℤ) i = Pi.single i 1 := by
  ext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-! ### 1. Main Theorem (`thm-rank3`), Dichotomy, and Unconditional Corollary (`cor-rank3`) -/

section MainResults

/-- **Theorem (`thm-rank3`, repaired)**: Let `B₀` be a `3 × 3` skew-symmetric mutation-cyclic
exchange matrix, `w` a mutation sequence starting with `i₀` (`w.head? = some i₀`), and
`m : Fin 3` such that `w ++ [m]` is reduced and visits `inNeighbor B₀ i₀`. Then
`aMatrixAtWord B₀ w = (gMatrix B₀ (w ++ [m]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (w ++ [m])`.
(See `README.md#formalization-notes` for why both `IsReducedWord (w ++ [m])` and
`inNeighbor B₀ i₀ ∈ w ++ [m]` are
necessary.) -/
theorem thm_rank3 {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (hmc : IsMutationCyclic B₀)
    {w : List (Fin 3)} {i₀ m : Fin 3} (hw : w.head? = some i₀)
    (hred : IsReducedWord (w ++ [m])) (hin : inNeighbor B₀ i₀ ∈ w ++ [m]) :
    aMatrixAtWord B₀ w =
      (gMatrix B₀ (w ++ [m]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (w ++ [m]) := by
  have hw_head : (w ++ [m]).head? = some i₀ := by
    cases w with
    | nil => simp at hw
    | cons a l => simpa using hw
  obtain ⟨u', k, heq, _, hinv2⟩ := (regime1_or_regime2 hB₀ hmc i₀ (w ++ [m]) hw_head hred).2 hin
  have hu' : u' = w ∧ k = m := by
    have h1 := congr_arg List.dropLast heq
    have h2 := congr_arg List.getLast? heq
    simp only [List.dropLast_concat, List.getLast?_concat, Option.some.injEq] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  obtain ⟨rfl, rfl⟩ := hu'
  exact (regime2At_mul_eq hinv2).symm

/-- Companion form of `thm_rank3` stated directly in terms of `pseudoCartanCompanion`. -/
theorem thm_rank3_companion {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (hmc : IsMutationCyclic B₀)
    {w : List (Fin 3)} {i₀ m : Fin 3} (hw : w.head? = some i₀)
    (hred : IsReducedWord (w ++ [m])) (hin : inNeighbor B₀ i₀ ∈ w ++ [m]) :
    pseudoCartanCompanion (TauCeti.matrixAtWord B₀ w) =
      (gMatrix B₀ (w ++ [m]))ᵀ *
        pseudoCartanCompanion (TauCeti.matrixAtWord B₀ [i₀]) *
        gMatrix B₀ (w ++ [m]) := by
  rw [← hB₀.aMatrixAtWord_eq_pseudoCartanCompanion hmc w,
    ← hB₀.aMatrixAtWord_eq_pseudoCartanCompanion hmc [i₀]]
  exact thm_rank3 hB₀ hmc hw hred hin

/-- Complete two-regime dichotomy for any reduced extension `w ++ [m]` starting at `i₀`:
either `inNeighbor B₀ i₀ ∈ w ++ [m]` and `A^w = (G^{w ++ [m]})ᵀ * A^{[i₀]} * G^{w ++ [m]}`, or
`inNeighbor B₀ i₀ ∉ w ++ [m]` (`w ++ [m]` stays in `{i₀, outNeighbor B₀ i₀}`) and
`(G^{w ++ [m]})ᵀ * A^{[i₀]} * G^{w ++ [m]} = A^{w ++ [m, q]}` where `q` is the partner of `m` in
`{i₀, outNeighbor B₀ i₀}`. -/
theorem thm_rank3_dichotomy {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (hmc : IsMutationCyclic B₀)
    {w : List (Fin 3)} {i₀ m : Fin 3} (hw : w.head? = some i₀)
    (hred : IsReducedWord (w ++ [m])) :
    (inNeighbor B₀ i₀ ∈ w ++ [m] ∧
      aMatrixAtWord B₀ w =
        (gMatrix B₀ (w ++ [m]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (w ++ [m])) ∨
    (inNeighbor B₀ i₀ ∉ w ++ [m] ∧
      let q := if m = i₀ then outNeighbor B₀ i₀ else i₀
      (q = i₀ ∨ q = outNeighbor B₀ i₀) ∧
        (gMatrix B₀ (w ++ [m]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (w ++ [m]) =
          aMatrixAtWord B₀ (w ++ [m, q])) := by
  have hw_head : (w ++ [m]).head? = some i₀ := by
    cases w with
    | nil => simp at hw
    | cons a l => simpa using hw
  by_cases hin : inNeighbor B₀ i₀ ∈ w ++ [m]
  · exact Or.inl ⟨hin, thm_rank3 hB₀ hmc hw hred hin⟩
  · obtain ⟨p, hlast, hinv1⟩ := (regime1_or_regime2 hB₀ hmc i₀ (w ++ [m]) hw_head hred).1 hin
    simp only [List.getLast?_concat, Option.some.injEq] at hlast
    subst hlast
    have hnb := hB₀.threeCycle_neighbors (hB₀.isOrientedThreeCycle_of_isMutationCyclic hmc) i₀
    refine Or.inr ⟨hin, ?_, ?_⟩
    · rcases regime1Invariant_mem hinv1 with rfl | rfl <;> simp [hnb.1]
    · simpa [List.append_assoc] using regime1Invariant_mul_eq hinv1

/-- **Corollary (`cor-rank3`, unconditional)**: For any skew-symmetric mutation-cyclic `3 × 3`
exchange matrix `B₀`, any reduced mutation sequence `w` starting at `i₀` (`w.head? = some i₀`),
and every `j : Fin 3`, the column `gVector B₀ w j` of `G^w` satisfies `q(gVector B₀ w j) = 1`
for the quadratic form attached to `TauCeti.matrixAtWord B₀ [i₀]`. -/
theorem cor_rank3 {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (hmc : IsMutationCyclic B₀)
    {w : List (Fin 3)} {i₀ : Fin 3} (hw : w.head? = some i₀)
    (hred : IsReducedWord w) (j : Fin 3) :
    quadForm (TauCeti.matrixAtWord B₀ [i₀]) (gVector B₀ w j) = 1 := by
  have hB1 : IsSkewSymmetric (TauCeti.matrixAtWord B₀ [i₀]) := hB₀.matrixAtWord [i₀]
  have hA1 : aMatrixAtWord B₀ [i₀] = pseudoCartanCompanion (TauCeti.matrixAtWord B₀ [i₀]) :=
    hB₀.aMatrixAtWord_eq_pseudoCartanCompanion hmc [i₀]
  by_cases hin : inNeighbor B₀ i₀ ∈ w
  · obtain ⟨u', m, rfl, _, hinv2⟩ := (regime1_or_regime2 hB₀ hmc i₀ w hw hred).2 hin
    have hEq := regime2At_mul_eq hinv2
    rw [hA1] at hEq
    exact quadForm_col_eq_one_of_transpose_mul hB1 hEq (hB₀.aMatrixAtWord_diag u' j)
  · obtain ⟨p, _, hinv1⟩ := (regime1_or_regime2 hB₀ hmc i₀ w hw hred).1 hin
    have hEq := regime1Invariant_mul_eq hinv1
    rw [hA1] at hEq
    exact quadForm_col_eq_one_of_transpose_mul hB1 hEq
      (hB₀.aMatrixAtWord_diag (w ++ [if p = i₀ then outNeighbor B₀ i₀ else i₀]) j)

/-- Base case `w = []` of Corollary `cor-rank3`: every standard basis vector `gVector B₀ [] j`
satisfies `q(gVector B₀ [] j) = 1` for every `i₀ : Fin 3`. -/
theorem cor_rank3_nil (B₀ : Matrix (Fin 3) (Fin 3) ℤ) (i₀ j : Fin 3) :
    quadForm (TauCeti.matrixAtWord B₀ [i₀]) (gVector B₀ [] j) = 1 := by
  rw [gVector_nil, quadForm_def]
  rcases fin3_cases_main j with rfl | rfl | rfl <;> simp

end MainResults

/-! ### 2. Section 4 Explicit Symbolic Steps and Markov `(3,3,3)` Non-Vacuity Witnesses -/

section Section4AndWitnesses

/-- The generic `3 × 3` skew-symmetric exchange matrix from Section 4 (`thmrank3initialquiver`),
with positive arrow weights `b₁₂, b₁₃, b₂₃`. -/
@[expose] def genericCyclicMatrix (b₁₂ b₁₃ b₂₃ : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![0, -b₁₂, b₁₃], ![b₁₂, 0, -b₂₃], ![-b₁₃, b₂₃, 0]]

theorem genericCyclicMatrix_def (b₁₂ b₁₃ b₂₃ : ℤ) :
    genericCyclicMatrix b₁₂ b₁₃ b₂₃ =
      Matrix.of ![![0, -b₁₂, b₁₃], ![b₁₂, 0, -b₂₃], ![-b₁₃, b₂₃, 0]] := rfl

@[simp, grind =]
theorem genericCyclicMatrix_apply (b₁₂ b₁₃ b₂₃ : ℤ) (i j : Fin 3) :
    genericCyclicMatrix b₁₂ b₁₃ b₂₃ i j =
      ![![0, -b₁₂, b₁₃], ![b₁₂, 0, -b₂₃], ![-b₁₃, b₂₃, 0]] i j := rfl

/-- `genericCyclicMatrix b₁₂ b₁₃ b₂₃` is skew-symmetric. -/
theorem isSkewSymmetric_genericCyclicMatrix (b₁₂ b₁₃ b₂₃ : ℤ) :
    IsSkewSymmetric (genericCyclicMatrix b₁₂ b₁₃ b₂₃) := by
  rw [isSkewSymmetric_iff_apply]
  intro i j
  rcases fin3_cases_main i with rfl | rfl | rfl <;>
    rcases fin3_cases_main j with rfl | rfl | rfl <;> simp

private theorem matrixAtWord_genericCyclic_zero {b₁₂ b₁₃ b₂₃ : ℤ}
    (hb₁₂ : 0 < b₁₂) (hb₁₃ : 0 < b₁₃) :
    TauCeti.matrixAtWord (genericCyclicMatrix b₁₂ b₁₃ b₂₃) [0] =
      Matrix.of
        ![![0, b₁₂, -b₁₃], ![-b₁₂, 0, b₁₂ * b₁₃ - b₂₃], ![b₁₃, -(b₁₂ * b₁₃ - b₂₃), 0]] := by
  ext i j
  rw [TauCeti.matrixAtWord_singleton, squareMatrixMutation_eq_paper]
  have hp12 : Int.sign b₁₂ = 1 := Int.sign_eq_one_of_pos hb₁₂
  have hp13 : Int.sign b₁₃ = 1 := Int.sign_eq_one_of_pos hb₁₃
  rcases fin3_cases_main i with rfl | rfl | rfl <;> rcases fin3_cases_main j with rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp
  · simp [max_eq_right (neg_nonpos.mpr (mul_nonneg hb₁₂.le hb₁₂.le))]
  · simp [hp12, max_eq_left (by nlinarith : 0 ≤ b₁₂ * b₁₃)]; ring
  · simp
  · simp [Int.sign_neg, hp13, max_eq_left (by nlinarith : 0 ≤ b₁₃ * b₁₂)]; ring
  · simp [max_eq_right (neg_nonpos.mpr (mul_nonneg hb₁₃.le hb₁₃.le))]

private theorem aMatrixAtWord_genericCyclic_zero {b₁₂ b₁₃ b₂₃ : ℤ}
    (hb₁₂ : 0 < b₁₂) (hb₁₃ : 0 < b₁₃) (hb₂₃ : 0 < b₂₃) :
    aMatrixAtWord (genericCyclicMatrix b₁₂ b₁₃ b₂₃) [0] =
      Matrix.of
        ![![2, b₁₂, b₁₃], ![b₁₂, 2, b₁₂ * b₁₃ - b₂₃], ![b₁₃, b₁₂ * b₁₃ - b₂₃, 2]] := by
  have hB := isSkewSymmetric_genericCyclicMatrix b₁₂ b₁₃ b₂₃
  ext i j
  rw [aMatrixAtWord_singleton, aMatrixStep_apply hB.isSymm_pseudoCartanCompanion
    (fun x ↦ by simp)]
  rcases fin3_cases_main i with rfl | rfl | rfl <;>
    rcases fin3_cases_main j with rfl | rfl | rfl <;>
    simp [abs_of_pos hb₁₂, abs_of_pos hb₁₃, abs_of_pos hb₂₃]; ring

private theorem gMatrix_generic_zero {b₁₂ b₁₃ b₂₃ : ℤ} (hb₁₂ : 0 < b₁₂) (hb₁₃ : 0 < b₁₃) :
    gMatrix (genericCyclicMatrix b₁₂ b₁₃ b₂₃) [0] =
      Matrix.of ![![(-1 : ℤ), 0, 0], ![0, 1, 0], ![b₁₃, 0, 1]] := by
  let B := genericCyclicMatrix b₁₂ b₁₃ b₂₃
  have hB : IsSkewSymmetric B := isSkewSymmetric_genericCyclicMatrix b₁₂ b₁₃ b₂₃
  have hnil := gMatrix_append_singleton_eq_paper hB.isSkewSymmetrizer_one [] 0
  simp only [List.nil_append, gMatrix_nil, one_mul, ySeedAtWord_nil, initialYSeed_cMatrix,
    TauCeti.matrixAtWord_nil] at hnil
  ext i j
  rw [hnil, Matrix.add_apply, diagSignFlip_apply, colOnly_apply, posPartMat_apply,
    Matrix.smul_apply, smul_eq_mul, matrix_one_row 0, cVectorSign_single_one]
  rcases fin3_cases_main i with rfl | rfl | rfl <;>
    rcases fin3_cases_main j with rfl | rfl | rfl <;>
    first | (simp [B]; done) | (simp [B]; omega)

/-- When `genericCyclicMatrix b₁₂ b₁₃ b₂₃` (`b₁₂, b₁₃ > 0`) is mutation-cyclic, mutating at
vertex `0` preserves cyclicity and forces `2 ≤ b₁₂ * b₁₃ - b₂₃`. -/
theorem two_le_mul_sub_of_isMutationCyclic {b₁₂ b₁₃ b₂₃ : ℤ}
    (hb₁₂ : 0 < b₁₂) (hb₁₃ : 0 < b₁₃)
    (hmc : IsMutationCyclic (genericCyclicMatrix b₁₂ b₁₃ b₂₃)) :
    2 ≤ b₁₂ * b₁₃ - b₂₃ := by
  have hB := isSkewSymmetric_genericCyclicMatrix b₁₂ b₁₃ b₂₃
  have hB0 := matrixAtWord_genericCyclic_zero (b₂₃ := b₂₃) hb₁₂ hb₁₃
  have hc0 : IsOrientedThreeCycle (TauCeti.matrixAtWord (genericCyclicMatrix b₁₂ b₁₃ b₂₃) [0]) :=
    (hB.matrixAtWord [0]).isOrientedThreeCycle_of_isMutationCyclic (hmc.matrixAtWord [0])
  have hpos : 0 < b₁₂ * b₁₃ - b₂₃ := by
    rw [hB0] at hc0
    rcases hc0 with ⟨_, h12, _⟩ | ⟨h10, _, _⟩
    · simpa using h12
    · exfalso; simp at h10; omega
  have h2 := hB.two_le_abs_matrixAtWord hmc [0] (by decide : (1 : Fin 3) ≠ 2)
  have h12 : TauCeti.matrixAtWord (genericCyclicMatrix b₁₂ b₁₃ b₂₃) [0] 1 2 =
      b₁₂ * b₁₃ - b₂₃ := by rw [hB0]; simp
  rw [h12, abs_of_pos hpos] at h2
  exact h2

/-- **Section 4.1 (`sub4.1`), case `(\mathbf{i}, m) = (1, 2)` (0-indexed `(0, 1)`)**:
symbolic computation of `G^{[0, 1]}` and `(G^{[0, 1]})ᵀ * A^{[0]} * G^{[0, 1]} = A^{[0]}`. -/
theorem baseStep_one_two {b₁₂ b₁₃ b₂₃ : ℤ} (hb₁₂ : 0 < b₁₂) (hb₁₃ : 0 < b₁₃)
    (hb₂₃ : 0 < b₂₃) (hdiff : 0 ≤ b₁₂ * b₁₃ - b₂₃) :
    let B := genericCyclicMatrix b₁₂ b₁₃ b₂₃
    gMatrix B [0, 1] =
        Matrix.of ![![(-1 : ℤ), 0, 0], ![0, -1, 0], ![b₁₃, b₁₂ * b₁₃ - b₂₃, 1]] ∧
      (gMatrix B [0, 1])ᵀ * aMatrixAtWord B [0] * gMatrix B [0, 1] = aMatrixAtWord B [0] := by
  let B := genericCyclicMatrix b₁₂ b₁₃ b₂₃
  have hB : IsSkewSymmetric B := isSkewSymmetric_genericCyclicMatrix b₁₂ b₁₃ b₂₃
  have hG0 := gMatrix_generic_zero (b₂₃ := b₂₃) hb₁₂ hb₁₃
  have hB0 := matrixAtWord_genericCyclic_zero (b₂₃ := b₂₃) hb₁₂ hb₁₃
  have hC0_1 : (ySeedAtWord B [0]).cMatrix 1 = Pi.single 1 1 := by
    ext j
    rw [ySeedAtWord_singleton, TropicalYSeed.mutate_cMatrix, initialYSeed_cMatrix,
      initialYSeed_exchange, cMatrixMutation_apply_of_ne (by decide), matrix_one_row 0,
      cVectorSign_single_one, one_mul]
    dsimp only [B]
    simp [posPart_eq_zero.mpr (by omega : -b₁₂ ≤ 0), matrix_one_row 1]
  have hb12_negPart : b₁₂⁻ = 0 := negPart_eq_zero.mpr hb₁₂.le
  have hpp_diff : (b₁₂ * b₁₃ - b₂₃)⁺ = b₁₂ * b₁₃ - b₂₃ := posPart_eq_self.mpr hdiff
  have hG01 : gMatrix B [0, 1] =
      Matrix.of ![![(-1 : ℤ), 0, 0], ![0, -1, 0], ![b₁₃, b₁₂ * b₁₃ - b₂₃, 1]] := by
    have hstep := gMatrix_append_singleton_eq_paper hB.isSkewSymmetrizer_one [0] 1
    rw [show ([0, 1] : List (Fin 3)) = [0] ++ [1] from rfl, hstep, hG0, hC0_1,
      cVectorSign_single_one, hB0]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    rcases fin3_cases_main i with rfl | rfl | rfl <;>
      rcases fin3_cases_main j with rfl | rfl | rfl <;>
      first | (simp; done) | (simp; omega) | simp [hb12_negPart, hpp_diff]
  refine ⟨hG01, ?_⟩
  have hA0 := aMatrixAtWord_genericCyclic_zero hb₁₂ hb₁₃ hb₂₃
  ext i j
  rw [hG01, hA0, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  rcases fin3_cases_main i with rfl | rfl | rfl <;>
    rcases fin3_cases_main j with rfl | rfl | rfl <;>
    first | (simp; done) | (simp; ring)

/-- **Section 4.1 (`sub4.1`), omitted case `(\mathbf{i}, m) = (1, 3)` (0-indexed `(0, 2)`)**:
because vertex `2` is `outNeighbor B 0` (`0 → 2 → 1 → 0`), `[0, 2]` lies in Regime 1 and yields
`A^{[0, 2, 0]}` rather than `A^{[0]}` whenever `0 ≤ b₁₂ * b₁₃ - b₂₃`. -/
theorem baseStep_one_three {b₁₂ b₁₃ b₂₃ : ℤ} (hb₁₂ : 0 < b₁₂) (hb₁₃ : 0 < b₁₃)
    (hb₂₃ : 0 < b₂₃) (hdiff : 0 ≤ b₁₂ * b₁₃ - b₂₃) :
    let B := genericCyclicMatrix b₁₂ b₁₃ b₂₃
    gMatrix B [0, 2] =
        Matrix.of ![![(-1 : ℤ), 0, -b₁₃], ![0, 1, 0], ![b₁₃, 0, b₁₃ ^ 2 - 1]] ∧
      (gMatrix B [0, 2])ᵀ * aMatrixAtWord B [0] * gMatrix B [0, 2] =
        aMatrixAtWord B [0, 2, 0] := by
  let B := genericCyclicMatrix b₁₂ b₁₃ b₂₃
  have hB : IsSkewSymmetric B := isSkewSymmetric_genericCyclicMatrix b₁₂ b₁₃ b₂₃
  have hG0 := gMatrix_generic_zero (b₂₃ := b₂₃) hb₁₂ hb₁₃
  have hB0 := matrixAtWord_genericCyclic_zero (b₂₃ := b₂₃) hb₁₂ hb₁₃
  have hC0_2 : (ySeedAtWord B [0]).cMatrix 2 = Pi.single 2 1 + b₁₃ • Pi.single 0 1 := by
    ext j
    rw [ySeedAtWord_singleton, TropicalYSeed.mutate_cMatrix, initialYSeed_cMatrix,
      initialYSeed_exchange, cMatrixMutation_apply_of_ne (by decide), matrix_one_row 0,
      cVectorSign_single_one, one_mul]
    dsimp only [B]
    simp [posPart_eq_self.mpr hb₁₃.le, matrix_one_row 2]
  have hsign0_2 : cVectorSign ((ySeedAtWord B [0]).cMatrix 2) = 1 := by
    rw [cVectorSign_eq_one_iff]
    refine ⟨2, ?_⟩
    rw [hC0_2]; simp
  have hp13 : (b₁₃)⁺ = b₁₃ := posPart_eq_self.mpr hb₁₃.le
  have hG02 : gMatrix B [0, 2] =
      Matrix.of ![![(-1 : ℤ), 0, -b₁₃], ![0, 1, 0], ![b₁₃, 0, b₁₃ ^ 2 - 1]] := by
    have hstep := gMatrix_append_singleton_eq_paper hB.isSkewSymmetrizer_one [0] 2
    rw [show ([0, 2] : List (Fin 3)) = [0] ++ [2] from rfl, hstep, hG0, hsign0_2, hB0]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    rcases fin3_cases_main i with rfl | rfl | rfl <;>
      rcases fin3_cases_main j with rfl | rfl | rfl <;>
      first | (simp; done) | (simp; linarith [hb₁₃, hdiff]) | (simp [hp13]; ring)
  refine ⟨hG02, ?_⟩
  have hA0 := aMatrixAtWord_genericCyclic_zero hb₁₂ hb₁₃ hb₂₃
  have hd0 : dMatrix (aMatrixAtWord B [0]) 0 2 =
      Matrix.of ![![1, 0, b₁₃], ![0, 1, 0], ![0, 0, -1]] := by
    ext i j
    rw [dMatrix_apply, hA0]
    rcases fin3_cases_main i with rfl | rfl | rfl <;>
      rcases fin3_cases_main j with rfl | rfl | rfl <;> simp
  have hprod : gMatrix B [0, 2] = gMatrix B [0] * dMatrix (aMatrixAtWord B [0]) 0 2 := by
    ext i j
    rw [hG02, Matrix.mul_apply, hG0, hd0, Fin.sum_univ_three]
    rcases fin3_cases_main i with rfl | rfl | rfl <;>
      rcases fin3_cases_main j with rfl | rfl | rfl <;>
      first | (simp; done) | (simp; ring)
  have hconj0 : (gMatrix B [0])ᵀ * aMatrixAtWord B [0] * gMatrix B [0] =
      aMatrixAtWord B [0, 2] := by
    have hd20 : gMatrix B [0] = dMatrix (aMatrixAtWord B [0]) 2 0 := by
      ext i j
      rw [hG0, dMatrix_apply, hA0]
      rcases fin3_cases_main i with rfl | rfl | rfl <;>
        rcases fin3_cases_main j with rfl | rfl | rfl <;> simp
    rw [hd20, show ([0, 2] : List (Fin 3)) = [0] ++ [2] from rfl,
      hB.aMatrixAtWord_append_singleton_eq_dMatrix [0] (k := 2) (l := 0) (by decide)]
  have hd_diff : dMatrix (aMatrixAtWord B [0]) 0 2 = dMatrix (aMatrixAtWord B [0, 2]) 0 2 := by
    ext i j
    rw [dMatrix_apply, dMatrix_apply, show ([0, 2] : List (Fin 3)) = [0] ++ [2] from rfl,
      aMatrixAtWord_append_singleton,
      aMatrixStep_apply (hB.isSymm_aMatrixAtWord [0]) (hB.aMatrixAtWord_diag [0])]
    rcases fin3_cases_main i with rfl | rfl | rfl <;>
      rcases fin3_cases_main j with rfl | rfl | rfl <;> simp
  calc
    (gMatrix B [0, 2])ᵀ * aMatrixAtWord B [0] * gMatrix B [0, 2]
      = (dMatrix (aMatrixAtWord B [0, 2]) 0 2)ᵀ *
          ((gMatrix B [0])ᵀ * aMatrixAtWord B [0] * gMatrix B [0]) *
          dMatrix (aMatrixAtWord B [0, 2]) 0 2 := by
        rw [hprod, hd_diff, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (dMatrix (aMatrixAtWord B [0, 2]) 0 2)ᵀ *
          aMatrixAtWord B [0, 2] * dMatrix (aMatrixAtWord B [0, 2]) 0 2 := by rw [hconj0]
    _ = aMatrixAtWord B [0, 2, 0] := by
        rw [show ([0, 2, 0] : List (Fin 3)) = [0, 2] ++ [0] from rfl]
        exact (hB.aMatrixAtWord_append_singleton_eq_dMatrix [0, 2] (k := 0) (l := 2)
          (by decide)).symm

/-- **Section 4.2 (`sub4.2`)**: inductive matrix-conjugation identity showing that once
`G^{w ++ [m, u]} = G^{w ++ [m]} * D^{(m, u)}(A^w)` (`u ≠ m`) and
`(G^{w ++ [m]})ᵀ * A^{[i₀]} * G^{w ++ [m]} = A^w`, conjugating gives
`(G^{w ++ [m, u]})ᵀ * A^{[i₀]} * G^{w ++ [m, u]} = A^{w ++ [m]}`. -/
theorem inductiveStep_dMatrix_step {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) {w : List (Fin 3)} {i₀ m u : Fin 3} (hum : u ≠ m)
    (hprev : (gMatrix B₀ (w ++ [m]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (w ++ [m]) =
      aMatrixAtWord B₀ w)
    (hstep : gMatrix B₀ (w ++ [m, u]) =
      gMatrix B₀ (w ++ [m]) * dMatrix (aMatrixAtWord B₀ w) m u) :
    aMatrixAtWord B₀ (w ++ [m]) =
      (gMatrix B₀ (w ++ [m, u]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (w ++ [m, u]) := by
  calc
    aMatrixAtWord B₀ (w ++ [m])
      = (dMatrix (aMatrixAtWord B₀ w) m u)ᵀ * aMatrixAtWord B₀ w *
          dMatrix (aMatrixAtWord B₀ w) m u :=
        hB₀.aMatrixAtWord_append_singleton_eq_dMatrix w hum
    _ = (dMatrix (aMatrixAtWord B₀ w) m u)ᵀ *
          ((gMatrix B₀ (w ++ [m]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (w ++ [m])) *
          dMatrix (aMatrixAtWord B₀ w) m u := by rw [hprev]
    _ = (gMatrix B₀ (w ++ [m, u]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (w ++ [m, u]) := by
        rw [hstep, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- **Section 4.2 (`sub4.2`), full Regime-2 step**: when `w ++ [m]` is reduced, starts at `i₀`,
and visits `inNeighbor B₀ i₀`, for every `u ≠ m`:
1. `-cVectorSign ((ySeedAtWord B₀ (w ++ [m])).cMatrix u) * B^{w ++ [m]}_{m u} > 0`,
2. Nakanishi–Zelevinsky's step factor `J_u + [-ε_u B^{w ++ [m]}]_+^{• u}` equals
   `dMatrix (aMatrixAtWord B₀ w) m u`,
3. `gMatrix B₀ (w ++ [m, u]) = gMatrix B₀ (w ++ [m]) * dMatrix (aMatrixAtWord B₀ w) m u`, and
4. `aMatrixAtWord B₀ (w ++ [m]) = (gMatrix B₀ (w ++ [m, u]))ᵀ * aMatrixAtWord B₀ [i₀] * ...`. -/
theorem inductiveStep_sub4_2 {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (hmc : IsMutationCyclic B₀)
    {w : List (Fin 3)} {i₀ m u : Fin 3} (hw : w.head? = some i₀)
    (hred : IsReducedWord (w ++ [m])) (hin : inNeighbor B₀ i₀ ∈ w ++ [m]) (hum : u ≠ m) :
    0 < -cVectorSign ((ySeedAtWord B₀ (w ++ [m])).cMatrix u) *
        TauCeti.matrixAtWord B₀ (w ++ [m]) m u ∧
      diagSignFlip u +
          colOnly
            (posPartMat
              ((-cVectorSign ((ySeedAtWord B₀ (w ++ [m])).cMatrix u)) •
                TauCeti.matrixAtWord B₀ (w ++ [m])))
            u =
        dMatrix (aMatrixAtWord B₀ w) m u ∧
      gMatrix B₀ (w ++ [m, u]) =
        gMatrix B₀ (w ++ [m]) * dMatrix (aMatrixAtWord B₀ w) m u ∧
      aMatrixAtWord B₀ (w ++ [m]) =
        (gMatrix B₀ (w ++ [m, u]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (w ++ [m, u]) := by
  have hw_head : (w ++ [m]).head? = some i₀ := by
    cases w with
    | nil => simp at hw
    | cons a l => simpa using hw
  obtain ⟨u', k, heq, _, hinv2⟩ := (regime1_or_regime2 hB₀ hmc i₀ (w ++ [m]) hw_head hred).2 hin
  have hu' : u' = w ∧ k = m := by
    have h1 := congr_arg List.dropLast heq
    have h2 := congr_arg List.getLast? heq
    simp only [List.dropLast_concat, List.getLast?_concat, Option.some.injEq] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  rw [hu'.1, hu'.2] at hinv2
  have hpos := regime2At_pos_edge hinv2 hum
  have hBw' : IsSkewSymmetric (TauCeti.matrixAtWord B₀ (w ++ [m])) := hB₀.matrixAtWord (w ++ [m])
  have hc' : IsOrientedThreeCycle (TauCeti.matrixAtWord B₀ (w ++ [m])) :=
    hBw'.isOrientedThreeCycle_of_isMutationCyclic (hmc.matrixAtWord (w ++ [m]))
  set ε := cVectorSign ((ySeedAtWord B₀ (w ++ [m])).cMatrix u)
  have hε : ε = 1 ∨ ε = -1 := cVectorSign_eq_one_or_neg_one _
  have hother : ∀ r : Fin 3, r ≠ m → r ≠ u → (-ε * TauCeti.matrixAtWord B₀ (w ++ [m]) r u) ≤ 0 := by
    intro r hrm hru
    have hopp := hBw'.threeCycle_col_opposite_signs hc' hrm.symm hru hum
    have h1 : ε * ε = 1 := by rcases hε with h | h <;> simp [h]
    have hmul : (-ε * TauCeti.matrixAtWord B₀ (w ++ [m]) m u) *
        (-ε * TauCeti.matrixAtWord B₀ (w ++ [m]) r u) < 0 := by
      have hfac : (-ε * TauCeti.matrixAtWord B₀ (w ++ [m]) m u) *
            (-ε * TauCeti.matrixAtWord B₀ (w ++ [m]) r u) =
          (ε * ε) * (TauCeti.matrixAtWord B₀ (w ++ [m]) m u *
            TauCeti.matrixAtWord B₀ (w ++ [m]) r u) := by ring
      rw [hfac, h1, one_mul]
      exact hopp.1
    nlinarith [hpos]
  have habs : (-ε * TauCeti.matrixAtWord B₀ (w ++ [m]) m u)⁺ = aMatrixAtWord B₀ w m u := by
    rw [posPart_eq_self.mpr hpos.le]
    have habs' : -ε * TauCeti.matrixAtWord B₀ (w ++ [m]) m u =
        |TauCeti.matrixAtWord B₀ (w ++ [m]) m u| := by
      rcases hε with hε1 | hε1
      · rw [hε1] at hpos ⊢
        rw [abs_of_neg (by omega : TauCeti.matrixAtWord B₀ (w ++ [m]) m u < 0)]; ring
      · rw [hε1] at hpos ⊢
        rw [abs_of_pos (by omega : 0 < TauCeti.matrixAtWord B₀ (w ++ [m]) m u)]; ring
    rw [habs', TauCeti.matrixAtWord_append, TauCeti.matrixAtWord_singleton,
      squareMatrixMutation_apply_row, abs_neg,
      hB₀.aMatrixAtWord_eq_pseudoCartanCompanion hmc w,
      pseudoCartanCompanion_apply_of_ne _ hum.symm]
  have hN : diagSignFlip u +
      colOnly (posPartMat ((-ε) • TauCeti.matrixAtWord B₀ (w ++ [m]))) u =
      dMatrix (aMatrixAtWord B₀ w) m u := by
    rw [gStepMat_eq_singleEntryMat (hBw'.apply_self u) hother, habs,
      ← dMatrix_eq_diagSignFlip_add_singleEntryMat _ hum]
  have hg : gMatrix B₀ (w ++ [m, u]) =
      gMatrix B₀ (w ++ [m]) * dMatrix (aMatrixAtWord B₀ w) m u := by
    rw [show w ++ [m, u] = (w ++ [m]) ++ [u] from by simp,
      gMatrix_append_singleton_eq_paper hB₀.isSkewSymmetrizer_one (w ++ [m]) u, hN]
  exact ⟨hpos, hN, hg, inductiveStep_dMatrix_step hB₀ hum (regime2At_mul_eq hinv2) hg⟩

/-- Non-vacuity witness for `thm_rank3` on the Markov `(3,3,3)` exchange matrix (`w = [1, 2]`,
`i₀ = 1`, `m = 0`), jointly verifying all hypotheses. -/
theorem thm_rank3_markov_witness :
    aMatrixAtWord markovExchangeMatrix [1, 2] =
      (gMatrix markovExchangeMatrix [1, 2, 0])ᵀ *
        aMatrixAtWord markovExchangeMatrix [1] *
        gMatrix markovExchangeMatrix [1, 2, 0] :=
  thm_rank3 isSkewSymmetric_markovExchangeMatrix isMutationCyclic_markovExchangeMatrix
    (by decide) (by rw [isReducedWord_iff]; decide) (by decide)

/-- Non-vacuity witness for `cor_rank3` on the Markov `(3,3,3)` exchange matrix (`w = [1, 2, 0]`,
`i₀ = 1`), jointly verifying all hypotheses for every `j : Fin 3`. -/
theorem cor_rank3_markov_witness (j : Fin 3) :
    quadForm (TauCeti.matrixAtWord markovExchangeMatrix [1])
        (gVector markovExchangeMatrix [1, 2, 0] j) =
      1 :=
  cor_rank3 isSkewSymmetric_markovExchangeMatrix isMutationCyclic_markovExchangeMatrix
    (by decide) (by rw [isReducedWord_iff]; decide) j

end Section4AndWitnesses

end Papers.arxiv_2409_00599
