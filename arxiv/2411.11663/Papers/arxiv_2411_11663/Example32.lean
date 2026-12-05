module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Calvert, Karmen Grizelj, Andrey
   Krutov, Pavle Pandžić, "Clifford algebras and Littlewood-Richardson coefficients",
   arXiv:2411.11663 (v1), https://arxiv.org/abs/2411.11663v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVarieties.SchubertCalculus
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2411_11663.Examples

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# The `2 × 3` Clifford–Schubert Table (Example 3.2) and `𝔤𝔩_3 ⊕ 𝔤𝔩_2` Erratum

This module formalizes, under standard Lean axioms, Example 3.2 of Section 3
of Calvert–Grizelj–Krutov–Pandžić (`arXiv:2411.11663v1`, `main.tex`,
lines 841–929) for `\mathfrak{g} = \mathfrak{gl}_5` and `\mathfrak{k} = \mathfrak{gl}_2 \oplus
\mathfrak{gl}_3` (`k = 2, m = 3`, `2 × 3` box, `|W^1| = 10`), together with formal
counterexamples establishing the source's `\mathfrak{gl}_3 \oplus \mathfrak{gl}_2` erratum:

- **Ordered `2 × 3` partitions and `(2, 3)`-shuffles**: `ex32Diag : Fin 10 ≃ BoxDiagram 2 3`,
  `ex32Shuffle : Fin 10 ≃ shuffles 2 3`, and the `10` Weyl-orbit vectors `σ • ρ` for
  `ρ = (2, 1, 0, -1, -2)`.
- **Exact `10 × 10` change-of-basis matrices**: `ex32M` and `ex32MInv`, their identification with
  `schurEvalMatrix ℚ 2 3 (weylVector ℚ 5)`, and `ex32M * ex32MInv = 1` / `ex32MInv * ex32M = 1`.
- **Deformed bullet product and Schubert/Littlewood–Richardson projection**: `ex32Bullet`, its
  identification with multiplication in `weylInvariants ℚ 2 3 ⧸ typeAShiftedIdeal ℚ 2 3 ρ`, all
  `45` deformed bullet products (`1 ≤ i ≤ j ≤ 9`), and top-degree recovery of `SchubertRing ℚ 2 3`
  and `TauCeti.LRTableau` counts across all `10 × 10 × 10` triples.
- **Counterexamples to `\mathfrak{k} = \mathfrak{gl}_3 \oplus \mathfrak{gl}_2` (`line 842`)**:
  `ex32_gl3_gl2_rowLen_not_fitsInBox` (`(3, 0) ∉ ℬ(3, 2)`) and `ex32_gl3_gl2_no_eval_neg64`
  (no `λ ∈ ℬ(3, 2)` and `σ ∈ W^1(3, 2)` evaluates `s_λ(σ • ρ)` to `-64`).

## Main declarations

- `Papers.arxiv_2411_11663.ex32Diag`, `Papers.arxiv_2411_11663.ex32Diag_rowLens`,
  `Papers.arxiv_2411_11663.ex32Diag_card`, `Papers.arxiv_2411_11663.ex32Shuffle`,
  `Papers.arxiv_2411_11663.ex32OrbitPoints_eq`.
- `Papers.arxiv_2411_11663.ex32M`, `Papers.arxiv_2411_11663.ex32MInv`,
  `Papers.arxiv_2411_11663.ex32M_eq_transpose_schurEvalMatrix`,
  `Papers.arxiv_2411_11663.ex32SchurEval_eq`, `Papers.arxiv_2411_11663.ex32M_mul_ex32MInv`,
  `Papers.arxiv_2411_11663.ex32MInv_mul_ex32M`, `Papers.arxiv_2411_11663.ex32M_inv`.
- `Papers.arxiv_2411_11663.ex32Basis`, `Papers.arxiv_2411_11663.ex32Bullet`,
  `Papers.arxiv_2411_11663.ex32Bullet_eq_quotient_mul`, the `45` product theorems
  `ex32_bullet_10_10` through `ex32_bullet_33_33`, `Papers.arxiv_2411_11663.ex32DegProj`,
  `Papers.arxiv_2411_11663.ex32Bullet_dropLower_eq_degProj`,
  `Papers.arxiv_2411_11663.ex32Bullet_degProj_eq_schubertClass_mul`,
  `Papers.arxiv_2411_11663.ex32Bullet_degProj_eq_lrCoeff`.
- `Papers.arxiv_2411_11663.ex32_gl3_gl2_rowLen_not_fitsInBox`,
  `Papers.arxiv_2411_11663.ex32_gl3_gl2_no_eval_neg64`.

## Source correspondence

- `main.tex`, Section 3, Example 3.2
  (lines 841–929).

## Formalization Notes

- On line 842 of `main.tex` (`arXiv:2411.11663v1`), the text states
  `\mathfrak{k} = \mathfrak{gl}_3 \oplus \mathfrak{gl}_2` (`k = 3, m = 2`), whereas the `10`
  partitions `(0,0), (1,0), (2,0), (1,1), (3,0), (2,1), (3,1), (2,2), (3,2), (3,3)` and the
  matrices `M, M^{-1}` (including entry `s_{(3,3)}(2, -2) = -64`) are those of
  `\mathfrak{k} = \mathfrak{gl}_2 \oplus \mathfrak{gl}_3` (`k = 2, m = 3`; proved in
  `ex32_gl3_gl2_rowLen_not_fitsInBox` and `ex32_gl3_gl2_no_eval_neg64`).
- On line 880 of `main.tex` (`arXiv:2411.11663v1`), the underline
  placement `s_{(1,0)} \bullet s_{(3,0)} = s_{(3,1)} - \underline{4 s_{(0,0)} + 5 s_{(2,0)}}`
  visually groups `- (4 s_{(0,0)} + 5 s_{(2,0)})`; the true product is
  `s_{(3,1)} - 4 s_{(0,0)} + 5 s_{(2,0)}` (`ex32_bullet_10_30`).
-/

public section

namespace Papers.arxiv_2411_11663

open scoped Matrix

/-! ### Example 3.2: `\mathfrak{g} = \mathfrak{gl}_5`, `k = 2, m = 3` (`2 × 3` Box) -/

section Example32

private def ex32DiagFun : Fin 10 → YoungDiagram.BoxDiagram 2 3
  | 0 => twoRowBox 0 0 le_rfl (by decide)
  | 1 => twoRowBox 1 0 (by decide) (by decide)
  | 2 => twoRowBox 2 0 (by decide) (by decide)
  | 3 => twoRowBox 1 1 le_rfl (by decide)
  | 4 => twoRowBox 3 0 (by decide) le_rfl
  | 5 => twoRowBox 2 1 (by decide) (by decide)
  | 6 => twoRowBox 3 1 (by decide) le_rfl
  | 7 => twoRowBox 2 2 le_rfl (by decide)
  | 8 => twoRowBox 3 2 (by decide) le_rfl
  | 9 => twoRowBox 3 3 le_rfl le_rfl

private theorem ex32DiagFun_bijective : Function.Bijective ex32DiagFun := by
  refine (Fintype.bijective_iff_injective_and_card ex32DiagFun).mpr
    ⟨?_, by simp only [Fintype.card_fin, YoungDiagram.BoxDiagram.card_boxDiagram,
      Nat.reduceAdd]; decide⟩
  intro i j hij
  have h0 := congrArg (fun d : YoungDiagram.BoxDiagram 2 3 ↦ d.1.rowLen 0) hij
  have h1 := congrArg (fun d : YoungDiagram.BoxDiagram 2 3 ↦ d.1.rowLen 1) hij
  clear hij
  fin_cases i <;> fin_cases j <;> simp_all [ex32DiagFun]

/-- Ordered bijection from `Fin 10` onto `YoungDiagram.BoxDiagram 2 3` listing the ten
partitions `(0,0), (1,0), (2,0), (1,1), (3,0), (2,1), (3,1), (2,2), (3,2), (3,3)`. -/
noncomputable def ex32Diag : Fin 10 ≃ YoungDiagram.BoxDiagram 2 3 :=
  Equiv.ofBijective ex32DiagFun ex32DiagFun_bijective

/-- Row-length pairs `(rowLen 0, rowLen 1)` of `ex32Diag`. -/
theorem ex32Diag_rowLens :
    (fun i : Fin 10 ↦ ((ex32Diag i).1.rowLen 0, (ex32Diag i).1.rowLen 1)) =
      ![(0, 0), (1, 0), (2, 0), (1, 1), (3, 0), (2, 1), (3, 1), (2, 2), (3, 2), (3, 3)] := by
  ext i <;> fin_cases i <;> simp [ex32Diag, ex32DiagFun]

/-- Partition sizes `(ex32Diag i).1.card` for `i : Fin 10`. -/
@[simp, grind =] theorem ex32Diag_card (i : Fin 10) :
    (ex32Diag i).1.card = (![0, 1, 2, 2, 3, 3, 4, 4, 5, 6] : Fin 10 → ℕ) i := by
  fin_cases i <;> simp [ex32Diag, ex32DiagFun]

private def ex32Perm10 : Equiv.Perm (Fin 10) where
  toFun := ![9, 8, 6, 4, 7, 5, 2, 3, 1, 0]
  invFun := ![9, 8, 6, 7, 3, 5, 2, 4, 1, 0]
  left_inv := by decide
  right_inv := by decide

/-- Ordered bijection from `Fin 10` onto `shuffles 2 3` indexing the ten `(2, 3)`-shuffles of the
Weyl vector `weylVector ℚ 5 = (2, 1, 0, -1, -2)`. -/
noncomputable def ex32Shuffle : Fin 10 ≃ shuffles 2 3 :=
  ex32Perm10.trans (ex32Diag.trans (boxDiagramEquivShuffle 2 3))

/-- Explicit formula for `ex32Shuffle` via `boxDiagramEquivShuffle 2 3`. -/
theorem ex32Shuffle_def (r : Fin 10) :
    ex32Shuffle r = boxDiagramEquivShuffle 2 3
      (ex32Diag ((![9, 8, 6, 4, 7, 5, 2, 3, 1, 0] : Fin 10 → Fin 10) r)) := (rfl)

/-- The ten Weyl-orbit points `σ • ρ ∈ ℚ^5` for `σ ∈ shuffles 2 3` and
`ρ = (2, 1, 0, -1, -2)`. -/
theorem ex32OrbitPoints_eq :
    (fun r : Fin 10 ↦ permWeightAction ℚ 5 (ex32Shuffle r).1 (weylVector ℚ 5)) =
      ![![2, 1, 0, -1, -2],
        ![2, 0, 1, -1, -2],
        ![2, -1, 1, 0, -2],
        ![2, -2, 1, 0, -1],
        ![1, 0, 2, -1, -2],
        ![1, -1, 2, 0, -2],
        ![1, -2, 2, 0, -1],
        ![0, -1, 2, 1, -2],
        ![0, -2, 2, 1, -1],
        ![-1, -2, 2, 1, 0]] := by
  ext r j
  change permWeightAction ℚ (2 + 3) (ex32Shuffle r).1 (weylVector ℚ (2 + 3)) j = _
  have hj : j = 0 ∨ j = 1 ∨ j = Fin.natAdd 2 (0 : Fin 3) ∨
      j = Fin.natAdd 2 (1 : Fin 3) ∨ j = Fin.natAdd 2 (2 : Fin 3) := by
    fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · rw [ex32Shuffle_def, permWeight_boxShuffle_zero]
    fin_cases r <;> norm_num [ex32Diag, ex32DiagFun]
  · rw [ex32Shuffle_def, permWeight_boxShuffle_one]
    fin_cases r <;> norm_num [ex32Diag, ex32DiagFun]
  · rw [ex32Shuffle_def, permWeight_boxShuffle_natAdd]
    fin_cases r <;> norm_num [ex32Diag, ex32DiagFun, colLen_twoRowBox]
  · rw [ex32Shuffle_def, permWeight_boxShuffle_natAdd]
    fin_cases r <;> norm_num [ex32Diag, ex32DiagFun, colLen_twoRowBox]
  · rw [ex32Shuffle_def, permWeight_boxShuffle_natAdd]
    fin_cases r <;> norm_num [ex32Diag, ex32DiagFun, colLen_twoRowBox]

/-- Exact `10 × 10` Schur evaluation matrix `M` (`rows = BoxDiagram 2 3`, `cols = shuffles 2 3`)
for `\mathfrak{gl}_5 / (\mathfrak{gl}_2 \oplus \mathfrak{gl}_3)`. -/
def ex32M : Matrix (Fin 10) (Fin 10) ℚ :=
  Matrix.of
    ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      ![3, 2, 1, 0, 1, 0, -1, -1, -2, -3],
      ![7, 4, 3, 4, 1, 1, 3, 1, 4, 7],
      ![2, 0, -2, -4, 0, -1, -2, 0, 0, 2],
      ![15, 8, 5, 0, 1, 0, -5, -1, -8, -15],
      ![6, 0, -2, 0, 0, 0, 2, 0, 0, -6],
      ![14, 0, -6, -16, 0, -1, -6, 0, 0, 14],
      ![4, 0, 4, 16, 0, 1, 4, 0, 0, 4],
      ![12, 0, 4, 0, 0, 0, -4, 0, 0, -12],
      ![8, 0, -8, -64, 0, -1, -8, 0, 0, 8]]

/-- Explicit matrix entries of `ex32M`. -/
theorem ex32M_def : ex32M = Matrix.of
    ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      ![3, 2, 1, 0, 1, 0, -1, -1, -2, -3],
      ![7, 4, 3, 4, 1, 1, 3, 1, 4, 7],
      ![2, 0, -2, -4, 0, -1, -2, 0, 0, 2],
      ![15, 8, 5, 0, 1, 0, -5, -1, -8, -15],
      ![6, 0, -2, 0, 0, 0, 2, 0, 0, -6],
      ![14, 0, -6, -16, 0, -1, -6, 0, 0, 14],
      ![4, 0, 4, 16, 0, 1, 4, 0, 0, 4],
      ![12, 0, 4, 0, 0, 0, -4, 0, 0, -12],
      ![8, 0, -8, -64, 0, -1, -8, 0, 0, 8]] := (rfl)

/-- Exact `10 × 10` inverse matrix `M⁻¹` (`rows = shuffles 2 3`, `cols = BoxDiagram 2 3`) for
`\mathfrak{gl}_5 / (\mathfrak{gl}_2 \oplus \mathfrak{gl}_3)`. -/
def ex32MInv : Matrix (Fin 10) (Fin 10) ℚ :=
  Matrix.of
    ![![0, 0, 0, 1 / 36, 0, 1 / 24, 1 / 72, 7 / 144, 1 / 48, 1 / 144],
      ![-1 / 6, -1 / 12, 1 / 6, -5 / 24, 1 / 12, 0, 1 / 24, -5 / 24, -1 / 12, -1 / 24],
      ![0, 0, 0, 1 / 4, 0, -1 / 8, -1 / 8, 3 / 16, 1 / 16, 1 / 16],
      ![0, 0, 0, -1 / 36, 0, 0, 1 / 36, -1 / 36, 0, -1 / 36],
      ![2 / 3, 2 / 3, -1 / 6, 5 / 6, -1 / 6, 0, -1 / 6, 5 / 24, 1 / 24, 1 / 24],
      ![0, 0, 0, -16 / 9, 0, 0, 4 / 9, -4 / 9, 0, -1 / 9],
      ![0, 0, 0, 1 / 4, 0, 1 / 8, -1 / 8, 3 / 16, -1 / 16, 1 / 16],
      ![2 / 3, -2 / 3, -1 / 6, 5 / 6, 1 / 6, 0, -1 / 6, 5 / 24, -1 / 24, 1 / 24],
      ![-1 / 6, 1 / 12, 1 / 6, -5 / 24, -1 / 12, 0, 1 / 24, -5 / 24, 1 / 12, -1 / 24],
      ![0, 0, 0, 1 / 36, 0, -1 / 24, 1 / 72, 7 / 144, -1 / 48, 1 / 144]]

/-- Explicit matrix entries of `ex32MInv`. -/
theorem ex32MInv_def : ex32MInv = Matrix.of
    ![![0, 0, 0, 1 / 36, 0, 1 / 24, 1 / 72, 7 / 144, 1 / 48, 1 / 144],
      ![-1 / 6, -1 / 12, 1 / 6, -5 / 24, 1 / 12, 0, 1 / 24, -5 / 24, -1 / 12, -1 / 24],
      ![0, 0, 0, 1 / 4, 0, -1 / 8, -1 / 8, 3 / 16, 1 / 16, 1 / 16],
      ![0, 0, 0, -1 / 36, 0, 0, 1 / 36, -1 / 36, 0, -1 / 36],
      ![2 / 3, 2 / 3, -1 / 6, 5 / 6, -1 / 6, 0, -1 / 6, 5 / 24, 1 / 24, 1 / 24],
      ![0, 0, 0, -16 / 9, 0, 0, 4 / 9, -4 / 9, 0, -1 / 9],
      ![0, 0, 0, 1 / 4, 0, 1 / 8, -1 / 8, 3 / 16, -1 / 16, 1 / 16],
      ![2 / 3, -2 / 3, -1 / 6, 5 / 6, 1 / 6, 0, -1 / 6, 5 / 24, -1 / 24, 1 / 24],
      ![-1 / 6, 1 / 12, 1 / 6, -5 / 24, -1 / 12, 0, 1 / 24, -5 / 24, 1 / 12, -1 / 24],
      ![0, 0, 0, 1 / 36, 0, -1 / 24, 1 / 72, 7 / 144, -1 / 48, 1 / 144]] := (rfl)

/-- `ex32M` is the transpose of `schurEvalMatrix ℚ 2 3 (weylVector ℚ 5)` reindexed along
`ex32Shuffle` and `ex32Diag`. -/
theorem ex32M_eq_transpose_schurEvalMatrix :
    ex32M = ((schurEvalMatrix ℚ 2 3 (weylVector ℚ 5)).submatrix ex32Shuffle ex32Diag)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.submatrix_apply, schurEvalMatrix_apply]
  have horb := congr_fun (congr_fun ex32OrbitPoints_eq j)
  fin_cases i
  · change ex32M 0 j = MvPolynomial.aeval _ (firstVarsSchur ℚ 2 3 (twoRowDiagram 0 0 le_rfl)).1
    rw [aeval_firstVarsSchur_twoRow, horb 0, horb 1]
    fin_cases j <;> norm_num [ex32M]
  · change ex32M 1 j =
      MvPolynomial.aeval _ (firstVarsSchur ℚ 2 3 (twoRowDiagram 1 0 (by decide))).1
    rw [aeval_firstVarsSchur_twoRow, horb 0, horb 1]
    fin_cases j <;> norm_num [ex32M, Finset.sum_range_succ]
  · change ex32M 2 j =
      MvPolynomial.aeval _ (firstVarsSchur ℚ 2 3 (twoRowDiagram 2 0 (by decide))).1
    rw [aeval_firstVarsSchur_twoRow, horb 0, horb 1]
    fin_cases j <;> norm_num [ex32M, Finset.sum_range_succ]
  · change ex32M 3 j = MvPolynomial.aeval _ (firstVarsSchur ℚ 2 3 (twoRowDiagram 1 1 le_rfl)).1
    rw [aeval_firstVarsSchur_twoRow, horb 0, horb 1]
    fin_cases j <;> norm_num [ex32M]
  · change ex32M 4 j =
      MvPolynomial.aeval _ (firstVarsSchur ℚ 2 3 (twoRowDiagram 3 0 (by decide))).1
    rw [aeval_firstVarsSchur_twoRow, horb 0, horb 1]
    fin_cases j <;> norm_num [ex32M, Finset.sum_range_succ]
  · change ex32M 5 j =
      MvPolynomial.aeval _ (firstVarsSchur ℚ 2 3 (twoRowDiagram 2 1 (by decide))).1
    rw [aeval_firstVarsSchur_twoRow, horb 0, horb 1]
    fin_cases j <;> norm_num [ex32M, Finset.sum_range_succ]
  · change ex32M 6 j =
      MvPolynomial.aeval _ (firstVarsSchur ℚ 2 3 (twoRowDiagram 3 1 (by decide))).1
    rw [aeval_firstVarsSchur_twoRow, horb 0, horb 1]
    fin_cases j <;> norm_num [ex32M, Finset.sum_range_succ]
  · change ex32M 7 j = MvPolynomial.aeval _ (firstVarsSchur ℚ 2 3 (twoRowDiagram 2 2 le_rfl)).1
    rw [aeval_firstVarsSchur_twoRow, horb 0, horb 1]
    fin_cases j <;> norm_num [ex32M]
  · change ex32M 8 j =
      MvPolynomial.aeval _ (firstVarsSchur ℚ 2 3 (twoRowDiagram 3 2 (by decide))).1
    rw [aeval_firstVarsSchur_twoRow, horb 0, horb 1]
    fin_cases j <;> norm_num [ex32M, Finset.sum_range_succ]
  · change ex32M 9 j = MvPolynomial.aeval _ (firstVarsSchur ℚ 2 3 (twoRowDiagram 3 3 le_rfl)).1
    rw [aeval_firstVarsSchur_twoRow, horb 0, horb 1]
    fin_cases j <;> norm_num [ex32M]

/-- All ten Schur evaluation vectors `j ↦ ev_ρ(s_{ex32Diag i})(ex32Shuffle j)` in `ℚ^10`. -/
theorem ex32SchurEval_eq (i : Fin 10) :
    (fun j : Fin 10 ↦
        typeAOrbitEval ℚ 2 3 (weylVector ℚ 5) (firstVarsSchur ℚ 2 3 (ex32Diag i).1)
          (ex32Shuffle j)) =
      ex32M i := by
  ext j
  rw [ex32M_eq_transpose_schurEvalMatrix, Matrix.transpose_apply, Matrix.submatrix_apply,
    schurEvalMatrix_apply, typeAOrbitEval_apply]

private theorem ex32M_mul_row0 (j : Fin 10) :
    (ex32M * ex32MInv) 0 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 0 j := by
  rw [Matrix.mul_apply, sum_fin10, Matrix.one_apply]; fin_cases j <;> norm_num [ex32M, ex32MInv]

private theorem ex32M_mul_row1 (j : Fin 10) :
    (ex32M * ex32MInv) 1 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 1 j := by
  rw [Matrix.mul_apply, sum_fin10, Matrix.one_apply]; fin_cases j <;> norm_num [ex32M, ex32MInv]

private theorem ex32M_mul_row2 (j : Fin 10) :
    (ex32M * ex32MInv) 2 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 2 j := by
  rw [Matrix.mul_apply, sum_fin10, Matrix.one_apply]; fin_cases j <;> norm_num [ex32M, ex32MInv]

private theorem ex32M_mul_row3 (j : Fin 10) :
    (ex32M * ex32MInv) 3 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 3 j := by
  rw [Matrix.mul_apply, sum_fin10, Matrix.one_apply]; fin_cases j <;> norm_num [ex32M, ex32MInv]

private theorem ex32M_mul_row4 (j : Fin 10) :
    (ex32M * ex32MInv) 4 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 4 j := by
  rw [Matrix.mul_apply, sum_fin10, Matrix.one_apply]; fin_cases j <;> norm_num [ex32M, ex32MInv]

private theorem ex32M_mul_row5 (j : Fin 10) :
    (ex32M * ex32MInv) 5 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 5 j := by
  rw [Matrix.mul_apply, sum_fin10, Matrix.one_apply]; fin_cases j <;> norm_num [ex32M, ex32MInv]

private theorem ex32M_mul_row6 (j : Fin 10) :
    (ex32M * ex32MInv) 6 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 6 j := by
  rw [Matrix.mul_apply, sum_fin10, Matrix.one_apply]; fin_cases j <;> norm_num [ex32M, ex32MInv]

private theorem ex32M_mul_row7 (j : Fin 10) :
    (ex32M * ex32MInv) 7 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 7 j := by
  rw [Matrix.mul_apply, sum_fin10, Matrix.one_apply]; fin_cases j <;> norm_num [ex32M, ex32MInv]

private theorem ex32M_mul_row8 (j : Fin 10) :
    (ex32M * ex32MInv) 8 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 8 j := by
  rw [Matrix.mul_apply, sum_fin10, Matrix.one_apply]; fin_cases j <;> norm_num [ex32M, ex32MInv]

private theorem ex32M_mul_row9 (j : Fin 10) :
    (ex32M * ex32MInv) 9 j = (1 : Matrix (Fin 10) (Fin 10) ℚ) 9 j := by
  rw [Matrix.mul_apply, sum_fin10, Matrix.one_apply]; fin_cases j <;> norm_num [ex32M, ex32MInv]

/-- Right-inverse verification `ex32M * ex32MInv = 1`. -/
theorem ex32M_mul_ex32MInv : ex32M * ex32MInv = 1 := by
  ext i j
  fin_cases i
  · exact ex32M_mul_row0 j
  · exact ex32M_mul_row1 j
  · exact ex32M_mul_row2 j
  · exact ex32M_mul_row3 j
  · exact ex32M_mul_row4 j
  · exact ex32M_mul_row5 j
  · exact ex32M_mul_row6 j
  · exact ex32M_mul_row7 j
  · exact ex32M_mul_row8 j
  · exact ex32M_mul_row9 j

/-- Left-inverse verification `ex32MInv * ex32M = 1`. -/
theorem ex32MInv_mul_ex32M : ex32MInv * ex32M = 1 :=
  mul_eq_one_comm.mp ex32M_mul_ex32MInv

/-- Matrix inverse identity `ex32M⁻¹ = ex32MInv`. -/
@[simp] theorem ex32M_inv : ex32M⁻¹ = ex32MInv :=
  Matrix.inv_eq_right_inv ex32M_mul_ex32MInv

/-- Standard coordinate basis vector `e_i ∈ ℚ^10` representing `s_{ex32Diag i}`. -/
def ex32Basis (i : Fin 10) : Fin 10 → ℚ := Pi.single i 1

/-- Explicit definition of `ex32Basis`. -/
theorem ex32Basis_def (i : Fin 10) : ex32Basis i = Pi.single i 1 := (rfl)

/-- Coordinate evaluation of `ex32Basis i` at `k`. -/
@[simp, grind =] theorem ex32Basis_apply (i k : Fin 10) :
    ex32Basis i k = if k = i then 1 else 0 :=
  Pi.single_apply i 1 k

/-- Deformed Clifford–Schur bullet multiplication `u • v = ((u ᵥ* ex32M) * (v ᵥ* ex32M)) ᵥ*
ex32MInv` on `ℚ^10`. -/
def ex32Bullet (u v : Fin 10 → ℚ) : Fin 10 → ℚ :=
  ((u ᵥ* ex32M) * (v ᵥ* ex32M)) ᵥ* ex32MInv

/-- Explicit formula for `ex32Bullet`. -/
theorem ex32Bullet_def (u v : Fin 10 → ℚ) :
    ex32Bullet u v = ((u ᵥ* ex32M) * (v ᵥ* ex32M)) ᵥ* ex32MInv := (rfl)

/-- Commutativity of `ex32Bullet`. -/
theorem ex32Bullet_comm (u v : Fin 10 → ℚ) : ex32Bullet u v = ex32Bullet v u := by
  simp [ex32Bullet, mul_comm]

private theorem ex32Bullet_basis_apply (i j k : Fin 10) :
    ex32Bullet (ex32Basis i) (ex32Basis j) k =
      ex32M i 0 * ex32M j 0 * ex32MInv 0 k +
      ex32M i 1 * ex32M j 1 * ex32MInv 1 k +
      ex32M i 2 * ex32M j 2 * ex32MInv 2 k +
      ex32M i 3 * ex32M j 3 * ex32MInv 3 k +
      ex32M i 4 * ex32M j 4 * ex32MInv 4 k +
      ex32M i 5 * ex32M j 5 * ex32MInv 5 k +
      ex32M i 6 * ex32M j 6 * ex32MInv 6 k +
      ex32M i 7 * ex32M j 7 * ex32MInv 7 k +
      ex32M i 8 * ex32M j 8 * ex32MInv 8 k +
      ex32M i 9 * ex32M j 9 * ex32MInv 9 k := by
  rw [ex32Bullet, ex32Basis_def, ex32Basis_def, single_one_vecMul, single_one_vecMul,
    Matrix.vecMul, dotProduct, sum_fin10]
  simp only [Pi.mul_apply]

/-- `ex32Bullet` coincides with multiplication in the shifted Weyl quotient algebra
`weylInvariants ℚ 2 3 ⧸ typeAShiftedIdeal ℚ 2 3 ρ` in the basis `basisQuotientTypeAShiftedIdeal`
reindexed by `ex32Diag`. -/
theorem ex32Bullet_eq_quotient_mul (u v : Fin 10 → ℚ) :
    let b := (basisQuotientTypeAShiftedIdeal ℚ 2 3 (weylVector_injective ℚ 5)).reindex ex32Diag.symm
    ex32Bullet u v = fun r ↦ b.repr (b.equivFun.symm u * b.equivFun.symm v) r :=
  reindexed_hadamard_eq_quotient_mul (weylVector_injective ℚ 5) ex32Shuffle ex32Diag
    ex32M_eq_transpose_schurEvalMatrix ex32MInv_mul_ex32M u v

/-- Bullet product `s_{(1,0)} • s_{(1,0)} = s_{(1,1)} + s_{(2,0)}` in `ℚ^10`. -/
theorem ex32_bullet_10_10 :
    ex32Bullet (ex32Basis 1) (ex32Basis 1) = ex32Basis 3 + ex32Basis 2 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(1,0)} • s_{(2,0)} = s_{(2,1)} + s_{(3,0)}` in `ℚ^10`. -/
theorem ex32_bullet_10_20 :
    ex32Bullet (ex32Basis 1) (ex32Basis 2) = ex32Basis 5 + ex32Basis 4 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(1,0)} • s_{(1,1)} = s_{(2,1)}` in `ℚ^10`. -/
theorem ex32_bullet_10_11 :
    ex32Bullet (ex32Basis 1) (ex32Basis 3) = ex32Basis 5 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(1,0)} • s_{(3,0)} = s_{(3,1)} - 4 s_{(0,0)} + 5 s_{(2,0)}` in `ℚ^10`
(resolving the line-880 `- \underline{4 s_{(0,0)} + 5 s_{(2,0)}}` underline-brace quirk). -/
theorem ex32_bullet_10_30 :
    ex32Bullet (ex32Basis 1) (ex32Basis 4) =
      ex32Basis 6 - (4 : ℚ) • ex32Basis 0 + (5 : ℚ) • ex32Basis 2 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(1,0)} • s_{(2,1)} = s_{(2,2)} + s_{(3,1)}` in `ℚ^10`. -/
theorem ex32_bullet_10_21 :
    ex32Bullet (ex32Basis 1) (ex32Basis 5) = ex32Basis 7 + ex32Basis 6 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(1,0)} • s_{(3,1)} = s_{(3,2)} + 5 s_{(2,1)}` in `ℚ^10`. -/
theorem ex32_bullet_10_31 :
    ex32Bullet (ex32Basis 1) (ex32Basis 6) = ex32Basis 8 + (5 : ℚ) • ex32Basis 5 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(1,0)} • s_{(2,2)} = s_{(3,2)}` in `ℚ^10`. -/
theorem ex32_bullet_10_22 :
    ex32Bullet (ex32Basis 1) (ex32Basis 7) = ex32Basis 8 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(1,0)} • s_{(3,2)} = s_{(3,3)} + 4 s_{(1,1)} + 5 s_{(2,2)}` in `ℚ^10`. -/
theorem ex32_bullet_10_32 :
    ex32Bullet (ex32Basis 1) (ex32Basis 8) =
      ex32Basis 9 + (4 : ℚ) • ex32Basis 3 + (5 : ℚ) • ex32Basis 7 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(1,0)} • s_{(3,3)} = 4 s_{(2,1)}` in `ℚ^10`. -/
theorem ex32_bullet_10_33 :
    ex32Bullet (ex32Basis 1) (ex32Basis 9) = (4 : ℚ) • ex32Basis 5 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(2,0)} • s_{(2,0)} = s_{(2,2)} + s_{(3,1)} - 4 s_{(0,0)} + 5 s_{(2,0)}`
in `ℚ^10`. -/
theorem ex32_bullet_20_20 :
    ex32Bullet (ex32Basis 2) (ex32Basis 2) =
      ex32Basis 7 + ex32Basis 6 - (4 : ℚ) • ex32Basis 0 + (5 : ℚ) • ex32Basis 2 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(1,1)} • s_{(2,0)} = s_{(3,1)}` in `ℚ^10`. -/
theorem ex32_bullet_11_20 :
    ex32Bullet (ex32Basis 3) (ex32Basis 2) = ex32Basis 6 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(2,0)} • s_{(3,0)} = s_{(3,2)} - 4 s_{(1,0)} + 5 s_{(2,1)} + 5 s_{(3,0)}`
in `ℚ^10`. -/
theorem ex32_bullet_20_30 :
    ex32Bullet (ex32Basis 2) (ex32Basis 4) =
      ex32Basis 8 - (4 : ℚ) • ex32Basis 1 + (5 : ℚ) • ex32Basis 5 + (5 : ℚ) • ex32Basis 4 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(2,0)} • s_{(2,1)} = s_{(3,2)} + 5 s_{(2,1)}` in `ℚ^10`. -/
theorem ex32_bullet_20_21 :
    ex32Bullet (ex32Basis 2) (ex32Basis 5) = ex32Basis 8 + (5 : ℚ) • ex32Basis 5 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(2,0)} • s_{(3,1)} = s_{(3,3)} + 5 s_{(2,2)} + 5 s_{(3,1)}` in `ℚ^10`. -/
theorem ex32_bullet_20_31 :
    ex32Bullet (ex32Basis 2) (ex32Basis 6) =
      ex32Basis 9 + (5 : ℚ) • ex32Basis 7 + (5 : ℚ) • ex32Basis 6 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(2,0)} • s_{(2,2)} = 4 s_{(1,1)} + 5 s_{(2,2)}` in `ℚ^10`. -/
theorem ex32_bullet_20_22 :
    ex32Bullet (ex32Basis 2) (ex32Basis 7) = (4 : ℚ) • ex32Basis 3 + (5 : ℚ) • ex32Basis 7 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(2,0)} • s_{(3,2)} = 4 s_{(2,1)} + 5 s_{(3,2)}` in `ℚ^10`. -/
theorem ex32_bullet_20_32 :
    ex32Bullet (ex32Basis 2) (ex32Basis 8) = (4 : ℚ) • ex32Basis 5 + (5 : ℚ) • ex32Basis 8 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(2,0)} • s_{(3,3)} = 4 s_{(2,2)} + 5 s_{(3,3)}` in `ℚ^10`. -/
theorem ex32_bullet_20_33 :
    ex32Bullet (ex32Basis 2) (ex32Basis 9) = (4 : ℚ) • ex32Basis 7 + (5 : ℚ) • ex32Basis 9 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(1,1)} • s_{(1,1)} = s_{(2,2)}` in `ℚ^10`. -/
theorem ex32_bullet_11_11 :
    ex32Bullet (ex32Basis 3) (ex32Basis 3) = ex32Basis 7 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(1,1)} • s_{(3,0)} = 5 s_{(2,1)}` in `ℚ^10`. -/
theorem ex32_bullet_11_30 :
    ex32Bullet (ex32Basis 3) (ex32Basis 4) = (5 : ℚ) • ex32Basis 5 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(1,1)} • s_{(2,1)} = s_{(3,2)}` in `ℚ^10`. -/
theorem ex32_bullet_11_21 :
    ex32Bullet (ex32Basis 3) (ex32Basis 5) = ex32Basis 8 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(1,1)} • s_{(3,1)} = 4 s_{(1,1)} + 5 s_{(2,2)}` in `ℚ^10`. -/
theorem ex32_bullet_11_31 :
    ex32Bullet (ex32Basis 3) (ex32Basis 6) = (4 : ℚ) • ex32Basis 3 + (5 : ℚ) • ex32Basis 7 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(1,1)} • s_{(2,2)} = s_{(3,3)}` in `ℚ^10`. -/
theorem ex32_bullet_11_22 :
    ex32Bullet (ex32Basis 3) (ex32Basis 7) = ex32Basis 9 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(1,1)} • s_{(3,2)} = 4 s_{(2,1)}` in `ℚ^10`. -/
theorem ex32_bullet_11_32 :
    ex32Bullet (ex32Basis 3) (ex32Basis 8) = (4 : ℚ) • ex32Basis 5 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(1,1)} • s_{(3,3)} = 4 s_{(3,1)} - 5 s_{(3,3)}` in `ℚ^10`. -/
theorem ex32_bullet_11_33 :
    ex32Bullet (ex32Basis 3) (ex32Basis 9) = (4 : ℚ) • ex32Basis 6 - (5 : ℚ) • ex32Basis 9 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(3,0)} • s_{(3,0)} = s_{(3,3)} - 20 s_{(0,0)} + 21 s_{(2,0)} + 5 s_{(2,2)}
+ 5 s_{(3,1)}` in `ℚ^10`. -/
theorem ex32_bullet_30_30 :
    ex32Bullet (ex32Basis 4) (ex32Basis 4) =
      ex32Basis 9 - (20 : ℚ) • ex32Basis 0 + (21 : ℚ) • ex32Basis 2 +
        (5 : ℚ) • ex32Basis 7 + (5 : ℚ) • ex32Basis 6 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(2,1)} • s_{(3,0)} = 5 s_{(2,2)} + 5 s_{(3,1)}` in `ℚ^10`. -/
theorem ex32_bullet_21_30 :
    ex32Bullet (ex32Basis 5) (ex32Basis 4) = (5 : ℚ) • ex32Basis 7 + (5 : ℚ) • ex32Basis 6 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(3,0)} • s_{(3,1)} = 25 s_{(2,1)} + 5 s_{(3,2)}` in `ℚ^10`. -/
theorem ex32_bullet_30_31 :
    ex32Bullet (ex32Basis 4) (ex32Basis 6) = (25 : ℚ) • ex32Basis 5 + (5 : ℚ) • ex32Basis 8 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(2,2)} • s_{(3,0)} = 5 s_{(3,2)}` in `ℚ^10`. -/
theorem ex32_bullet_22_30 :
    ex32Bullet (ex32Basis 7) (ex32Basis 4) = (5 : ℚ) • ex32Basis 8 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(3,0)} • s_{(3,2)} = 20 s_{(1,1)} + 25 s_{(2,2)} + 5 s_{(3,3)}` in
`ℚ^10`. -/
theorem ex32_bullet_30_32 :
    ex32Bullet (ex32Basis 4) (ex32Basis 8) =
      (20 : ℚ) • ex32Basis 3 + (25 : ℚ) • ex32Basis 7 + (5 : ℚ) • ex32Basis 9 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(3,0)} • s_{(3,3)} = 20 s_{(2,1)}` in `ℚ^10`. -/
theorem ex32_bullet_30_33 :
    ex32Bullet (ex32Basis 4) (ex32Basis 9) = (20 : ℚ) • ex32Basis 5 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(2,1)} • s_{(2,1)} = s_{(3,3)} + 4 s_{(1,1)} + 5 s_{(2,2)}` in `ℚ^10`. -/
theorem ex32_bullet_21_21 :
    ex32Bullet (ex32Basis 5) (ex32Basis 5) =
      ex32Basis 9 + (4 : ℚ) • ex32Basis 3 + (5 : ℚ) • ex32Basis 7 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(2,1)} • s_{(3,1)} = 4 s_{(2,1)} + 5 s_{(3,2)}` in `ℚ^10`. -/
theorem ex32_bullet_21_31 :
    ex32Bullet (ex32Basis 5) (ex32Basis 6) = (4 : ℚ) • ex32Basis 5 + (5 : ℚ) • ex32Basis 8 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(2,1)} • s_{(2,2)} = 4 s_{(2,1)}` in `ℚ^10`. -/
theorem ex32_bullet_21_22 :
    ex32Bullet (ex32Basis 5) (ex32Basis 7) = (4 : ℚ) • ex32Basis 5 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(2,1)} • s_{(3,2)} = 4 s_{(2,2)} + 4 s_{(3,1)}` in `ℚ^10`. -/
theorem ex32_bullet_21_32 :
    ex32Bullet (ex32Basis 5) (ex32Basis 8) = (4 : ℚ) • ex32Basis 7 + (4 : ℚ) • ex32Basis 6 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(2,1)} • s_{(3,3)} = 4 s_{(3,2)}` in `ℚ^10`. -/
theorem ex32_bullet_21_33 :
    ex32Bullet (ex32Basis 5) (ex32Basis 9) = (4 : ℚ) • ex32Basis 8 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(3,1)} • s_{(3,1)} = 20 s_{(1,1)} + 25 s_{(2,2)} + 4 s_{(3,1)}` in
`ℚ^10`. -/
theorem ex32_bullet_31_31 :
    ex32Bullet (ex32Basis 6) (ex32Basis 6) =
      (20 : ℚ) • ex32Basis 3 + (25 : ℚ) • ex32Basis 7 + (4 : ℚ) • ex32Basis 6 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(2,2)} • s_{(3,1)} = 4 s_{(2,2)} + 5 s_{(3,3)}` in `ℚ^10`. -/
theorem ex32_bullet_22_31 :
    ex32Bullet (ex32Basis 7) (ex32Basis 6) = (4 : ℚ) • ex32Basis 7 + (5 : ℚ) • ex32Basis 9 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(3,1)} • s_{(3,2)} = 20 s_{(2,1)} + 4 s_{(3,2)}` in `ℚ^10`. -/
theorem ex32_bullet_31_32 :
    ex32Bullet (ex32Basis 6) (ex32Basis 8) = (20 : ℚ) • ex32Basis 5 + (4 : ℚ) • ex32Basis 8 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(3,1)} • s_{(3,3)} = 20 s_{(3,1)} - 21 s_{(3,3)}` in `ℚ^10`. -/
theorem ex32_bullet_31_33 :
    ex32Bullet (ex32Basis 6) (ex32Basis 9) = (20 : ℚ) • ex32Basis 6 - (21 : ℚ) • ex32Basis 9 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(2,2)} • s_{(2,2)} = 4 s_{(3,1)} - 5 s_{(3,3)}` in `ℚ^10`. -/
theorem ex32_bullet_22_22 :
    ex32Bullet (ex32Basis 7) (ex32Basis 7) = (4 : ℚ) • ex32Basis 6 - (5 : ℚ) • ex32Basis 9 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(2,2)} • s_{(3,2)} = 4 s_{(3,2)}` in `ℚ^10`. -/
theorem ex32_bullet_22_32 :
    ex32Bullet (ex32Basis 7) (ex32Basis 8) = (4 : ℚ) • ex32Basis 8 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(2,2)} • s_{(3,3)} = 16 s_{(1,1)} + 20 s_{(2,2)} - 20 s_{(3,1)} +
25 s_{(3,3)}` in `ℚ^10`. -/
theorem ex32_bullet_22_33 :
    ex32Bullet (ex32Basis 7) (ex32Basis 9) =
      (16 : ℚ) • ex32Basis 3 + (20 : ℚ) • ex32Basis 7 -
        (20 : ℚ) • ex32Basis 6 + (25 : ℚ) • ex32Basis 9 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(3,2)} • s_{(3,2)} = 16 s_{(1,1)} + 20 s_{(2,2)} + 4 s_{(3,3)}` in
`ℚ^10`. -/
theorem ex32_bullet_32_32 :
    ex32Bullet (ex32Basis 8) (ex32Basis 8) =
      (16 : ℚ) • ex32Basis 3 + (20 : ℚ) • ex32Basis 7 + (4 : ℚ) • ex32Basis 9 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(3,2)} • s_{(3,3)} = 16 s_{(2,1)}` in `ℚ^10`. -/
theorem ex32_bullet_32_33 :
    ex32Bullet (ex32Basis 8) (ex32Basis 9) = (16 : ℚ) • ex32Basis 5 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Bullet product `s_{(3,3)} • s_{(3,3)} = -80 s_{(1,1)} - 84 s_{(2,2)} + 100 s_{(3,1)} -
105 s_{(3,3)}` in `ℚ^10`. -/
theorem ex32_bullet_33_33 :
    ex32Bullet (ex32Basis 9) (ex32Basis 9) =
      (-80 : ℚ) • ex32Basis 3 - (84 : ℚ) • ex32Basis 7 +
        (100 : ℚ) • ex32Basis 6 - (105 : ℚ) • ex32Basis 9 := by
  ext k; rw [ex32Bullet_basis_apply]; fin_cases k <;> norm_num [ex32M, ex32MInv, ex32Basis_apply]

/-- Homogeneous degree-`d` coordinate projection on `ℚ^10` indexed by `ex32Diag`. -/
noncomputable def ex32DegProj (d : ℕ) (u : Fin 10 → ℚ) : Fin 10 → ℚ :=
  fun k ↦ if (ex32Diag k).1.card = d then u k else 0

/-- Explicit definition of `ex32DegProj`. -/
theorem ex32DegProj_def (d : ℕ) (u : Fin 10 → ℚ) :
    ex32DegProj d u = fun k ↦ if (ex32Diag k).1.card = d then u k else 0 := (rfl)

/-- Coordinate evaluation of `ex32DegProj d u` at `k`. -/
@[simp, grind =] theorem ex32DegProj_apply (d : ℕ) (u : Fin 10 → ℚ) (k : Fin 10) :
    ex32DegProj d u k = if (ex32Diag k).1.card = d then u k else 0 := (rfl)

/-- Deleting coordinates of partition size strictly below `|λ| + |μ|` in `ex32Bullet` coincides
with projecting onto exact partition size `|λ| + |μ|`. -/
theorem ex32Bullet_dropLower_eq_degProj (i j k : Fin 10) :
    (if (ex32Diag i).1.card + (ex32Diag j).1.card ≤ (ex32Diag k).1.card then
        ex32Bullet (ex32Basis i) (ex32Basis j) k else 0) =
      ex32DegProj ((ex32Diag i).1.card + (ex32Diag j).1.card)
        (ex32Bullet (ex32Basis i) (ex32Basis j)) k := by
  let bShift := basisQuotientTypeAShiftedIdeal ℚ 2 3 (weylVector_injective ℚ 5)
  have hrepr : ex32Bullet (ex32Basis i) (ex32Basis j) k =
      bShift.repr (bShift (ex32Diag i) * bShift (ex32Diag j)) (ex32Diag k) :=
    (congr_fun (ex32Bullet_eq_quotient_mul (ex32Basis i) (ex32Basis j)) k).trans
      (reindexed_basis_mul_repr (weylVector_injective ℚ 5) ex32Diag i j k)
  obtain ⟨hzero, -⟩ := shiftedBasis_mul_degProj_eq_schubertClass_mul 2 3
    (weylVector_injective ℚ 5) (ex32Diag i) (ex32Diag j)
  rw [ex32DegProj_apply, hrepr]
  split_ifs with hle heq heq
  · rfl
  · exact hzero (ex32Diag k) (lt_of_le_of_ne hle (Ne.symm heq))
  · exact False.elim (hle (le_of_eq heq.symm))
  · rfl

/-- Projecting `ex32Bullet (ex32Basis i) (ex32Basis j)` to degree `|λ| + |μ|` recovers the exact
Schubert product `σ_λ * σ_μ` in `SchubertRing ℚ 2 3` for all `i, j : Fin 10`. -/
theorem ex32Bullet_degProj_eq_schubertClass_mul (i j : Fin 10) :
    ∑ k : Fin 10,
        ex32DegProj ((ex32Diag i).1.card + (ex32Diag j).1.card)
          (ex32Bullet (ex32Basis i) (ex32Basis j)) k •
            MvPolynomial.schubertClass ℚ 2 3 (ex32Diag k).1 =
      MvPolynomial.schubertClass ℚ 2 3 (ex32Diag i).1 *
        MvPolynomial.schubertClass ℚ 2 3 (ex32Diag j).1 := by
  let bShift := basisQuotientTypeAShiftedIdeal ℚ 2 3 (weylVector_injective ℚ 5)
  have hrepr (k : Fin 10) : ex32Bullet (ex32Basis i) (ex32Basis j) k =
      bShift.repr (bShift (ex32Diag i) * bShift (ex32Diag j)) (ex32Diag k) :=
    (congr_fun (ex32Bullet_eq_quotient_mul (ex32Basis i) (ex32Basis j)) k).trans
      (reindexed_basis_mul_repr (weylVector_injective ℚ 5) ex32Diag i j k)
  obtain ⟨-, hschub⟩ := shiftedBasis_mul_degProj_eq_schubertClass_mul 2 3
    (weylVector_injective ℚ 5) (ex32Diag i) (ex32Diag j)
  rw [← hschub]
  refine Equiv.sum_comp ex32Diag
    (fun ν ↦ (if ν.1.card = (ex32Diag i).1.card + (ex32Diag j).1.card then
        bShift.repr (bShift (ex32Diag i) * bShift (ex32Diag j)) ν else 0) •
      MvPolynomial.schubertClass ℚ 2 3 ν.1) |>.symm.trans ?_ |> Eq.symm
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ex32DegProj_apply, hrepr k]

/-- For all `i, j, k : Fin 10`, the degree-projected `k`-th coordinate of `ex32Bullet` equals the
Littlewood–Richardson coefficient `|LR(ex32Diag i, ex32Diag k, ex32Diag j)|`. -/
theorem ex32Bullet_degProj_eq_lrCoeff (i j k : Fin 10) :
    ex32DegProj ((ex32Diag i).1.card + (ex32Diag j).1.card)
        (ex32Bullet (ex32Basis i) (ex32Basis j)) k =
      (Nat.card (TauCeti.LRTableau (ex32Diag i).1 (ex32Diag k).1 (ex32Diag j).1) : ℚ) := by
  have heq := (ex32Bullet_degProj_eq_schubertClass_mul i j).trans
    (MvPolynomial.schubertClass_mul_schubertClass ℚ (ex32Diag i) (ex32Diag j))
  rw [← Equiv.sum_comp ex32Diag] at heq
  let sb := (MvPolynomial.schubertBasis ℚ 2 3).reindex ex32Diag.symm
  have hsb (r : Fin 10) : MvPolynomial.schubertClass ℚ 2 3 (ex32Diag r).1 = sb r := by
    simp [sb, Module.Basis.reindex_apply, Equiv.symm_symm]
  simp_rw [hsb] at heq
  let evalK : MvPolynomial.SchubertRing ℚ 2 3 →ₗ[ℚ] ℚ :=
    (Finsupp.lapply k : (Fin 10 →₀ ℚ) →ₗ[ℚ] ℚ).comp sb.repr.toLinearMap
  have hrepr := congrArg evalK heq
  simpa only [evalK, map_sum, map_smul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    sb.repr_self, Finsupp.lapply_apply, Finsupp.single_apply, smul_eq_mul, mul_boole,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hrepr

end Example32

/-! ### Erratum Counterexamples for `\mathfrak{k} = \mathfrak{gl}_3 \oplus \mathfrak{gl}_2` -/

section Gl3Gl2Erratum

/-- The partition `(3, 0)` appearing in Example 3.2 does not fit in the `3 × 2` rectangle of
`\mathfrak{gl}_3 \oplus \mathfrak{gl}_2`. -/
theorem ex32_gl3_gl2_rowLen_not_fitsInBox :
    ¬ (twoRowDiagram 3 0 (by decide)).FitsInBox 3 2 := by
  rw [YoungDiagram.fitsInBox_iff, rowLen_zero_twoRowDiagram]
  omega

private theorem eval_hsymm_fin_three (f : Fin 3 → ℚ) (d : ℕ) :
    MvPolynomial.eval f (MvPolynomial.hsymm (Fin 3) ℚ d) =
      ∑ p ∈ Finset.range (d + 1),
        (∑ q ∈ Finset.range (p + 1), f 0 ^ q * f 1 ^ (p - q)) * f 2 ^ (d - p) := by
  rw [← MvPolynomial.aeval_eq_eval]
  have h := congrArg (PowerSeries.coeff d)
    (TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (σ := Fin 3) (R := ℚ) f)
  rw [PowerSeries.coeff_mk, Fin.prod_univ_three, PowerSeries.coeff_mul] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ PowerSeries.coeff a
        ((PowerSeries.mk fun n ↦ f 0 ^ n) * PowerSeries.mk fun n ↦ f 1 ^ n) *
      PowerSeries.coeff b (PowerSeries.mk fun n ↦ f 2 ^ n))] at h
  refine h.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (PowerSeries.mk fun n ↦ f 0 ^ n) *
        PowerSeries.coeff b (PowerSeries.mk fun n ↦ f 1 ^ n))]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]

private def hsymm3Z (x y z : ℤ) (d : ℤ) : ℤ :=
  match d with
  | 0 => 1
  | 1 => x + y + z
  | 2 => x ^ 2 + y ^ 2 + z ^ 2 + x * y + x * z + y * z
  | 3 => x ^ 3 + y ^ 3 + z ^ 3 + x ^ 2 * (y + z) + y ^ 2 * (x + z) + z ^ 2 * (x + y) +
      x * y * z
  | 4 => x ^ 4 + y ^ 4 + z ^ 4 + x ^ 3 * (y + z) + y ^ 3 * (x + z) + z ^ 3 * (x + y) +
      x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2 + x * y * z * (x + y + z)
  | _ => 0

private theorem eval_hsymmInt_fin_three (x y z : ℤ) {d : ℤ} (hd : d ≤ 4) :
    MvPolynomial.eval (fun i : Fin 3 ↦ ((![x, y, z] i : ℤ) : ℚ))
        (TauCeti.hsymmInt (Fin 3) ℚ d) =
      (hsymm3Z x y z d : ℚ) := by
  by_cases hneg : d < 0
  · rw [TauCeti.hsymmInt_of_neg hneg, map_zero]
    rcases d with n | n
    · exact absurd hneg (not_lt.mpr (Int.natCast_nonneg n))
    · simp [hsymm3Z]
  · have hnn : 0 ≤ d := not_lt.mp hneg
    have hnat : d = (d.toNat : ℤ) := (Int.toNat_of_nonneg hnn).symm
    have hle4 : d.toNat ≤ 4 := by omega
    rw [hnat, TauCeti.hsymmInt_natCast, eval_hsymm_fin_three]
    interval_cases n : d.toNat <;>
      simp [hsymm3Z, Finset.sum_range_succ] <;> ring

private def schur32Z (r0 r1 r2 : ℕ) (x0 x1 x2 : ℤ) : ℤ :=
  let h (r : ℕ) (i j : ℤ) := hsymm3Z x0 x1 x2 ((r : ℤ) - i + j)
  h r0 0 0 * (h r1 1 1 * h r2 2 2 - h r1 1 2 * h r2 2 1) -
    h r0 0 1 * (h r1 1 0 * h r2 2 2 - h r1 1 2 * h r2 2 0) +
    h r0 0 2 * (h r1 1 0 * h r2 2 1 - h r1 1 1 * h r2 2 0)

private theorem schur32Z_ne_neg64 :
    ∀ (r0 r1 r2 : Fin 3) (i0 i1 i2 : Fin 5),
      r2 ≤ r1 → r1 ≤ r0 → i0 < i1 → i1 < i2 →
        schur32Z r0.val r1.val r2.val (2 - i0.val) (2 - i1.val) (2 - i2.val) ≠ -64 := by
  decide

/-- For `k = 3, m = 2` (`\mathfrak{gl}_3 \oplus \mathfrak{gl}_2`), no Schur polynomial
`s_λ` (`λ ∈ ℬ(3, 2)`) evaluates to `-64` on any `(3, 2)`-shuffle of `weylVector ℚ 5`,
showing that entry `ex32M 9 3 = -64` cannot occur for `\mathfrak{gl}_3 \oplus \mathfrak{gl}_2`. -/
theorem ex32_gl3_gl2_no_eval_neg64 :
    ∀ (lam : YoungDiagram.BoxDiagram 3 2) (σ : shuffles 3 2),
      typeAOrbitEval ℚ 3 2 (weylVector ℚ 5) (firstVarsSchur ℚ 3 2 lam.1) σ ≠ -64 := by
  intro lam σ
  let f : Fin 3 → ℚ := fun i ↦
    permWeightAction ℚ (3 + 2) σ.1 (weylVector ℚ (3 + 2)) (Fin.castAdd 2 i)
  let i0 : Fin 5 := σ.1⁻¹ (finSumFinEquiv (.inl 0))
  let i1 : Fin 5 := σ.1⁻¹ (finSumFinEquiv (.inl 1))
  let i2 : Fin 5 := σ.1⁻¹ (finSumFinEquiv (.inl 2))
  have hmono : StrictMono (fun i : Fin 3 ↦ σ.1⁻¹ (finSumFinEquiv (.inl i))) :=
    (mem_shuffles_iff.mp σ.2).1
  have hi01 : i0 < i1 := hmono (by decide)
  have hi12 : i1 < i2 := hmono (by decide)
  have hf_eq : f = fun i : Fin 3 ↦ ((![(2 : ℤ) - i0.val, 2 - i1.val, 2 - i2.val] i : ℤ) : ℚ) := by
    ext i
    change permWeightAction ℚ 5 σ.1 (weylVector ℚ 5)
        ((finSumFinEquiv : Fin 3 ⊕ Fin 2 → Fin 5) (.inl i)) = _
    rw [permWeightAction_apply, weylVector_apply]
    fin_cases i
    · change (((5 : ℤ) - 1 - 2 * (i0.val : ℤ) : ℤ) : ℚ) / 2 = (((2 : ℤ) - i0.val : ℤ) : ℚ)
      push_cast; ring
    · change (((5 : ℤ) - 1 - 2 * (i1.val : ℤ) : ℤ) : ℚ) / 2 = (((2 : ℤ) - i1.val : ℤ) : ℚ)
      push_cast; ring
    · change (((5 : ℤ) - 1 - 2 * (i2.val : ℤ) : ℤ) : ℚ) / 2 = (((2 : ℤ) - i2.val : ℤ) : ℚ)
      push_cast; ring
  let r0 : Fin 3 := ⟨lam.1.rowLen 0, Nat.lt_succ_of_le (lam.rowLen_le 0)⟩
  let r1 : Fin 3 := ⟨lam.1.rowLen 1, Nat.lt_succ_of_le (lam.rowLen_le 1)⟩
  let r2 : Fin 3 := ⟨lam.1.rowLen 2, Nat.lt_succ_of_le (lam.rowLen_le 2)⟩
  have hr21 : r2 ≤ r1 := lam.1.rowLen_anti 1 2 (by decide)
  have hr10 : r1 ≤ r0 := lam.1.rowLen_anti 0 1 (by decide)
  have hschur : typeAOrbitEval ℚ 3 2 (weylVector ℚ 5) (firstVarsSchur ℚ 3 2 lam.1) σ =
      (schur32Z r0.val r1.val r2.val (2 - i0.val) (2 - i1.val) (2 - i2.val) : ℚ) := by
    rw [typeAOrbitEval_apply]
    have h1 : (firstVarsSchur ℚ 3 2 lam.1).1 =
        MvPolynomial.rename (Fin.castAdd 2) (MvPolynomial.schurSym ℚ 3 lam.1).1 := by
      rw [coe_firstVarsSchur, ← MvPolynomial.coe_schurSym]
    rw [h1, MvPolynomial.aeval_rename,
      MvPolynomial.schurSym_eq_det_hsymmSym ℚ 3 lam.1 lam.colLen_zero_le]
    change MvPolynomial.aeval f _ = _
    rw [hf_eq, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul,
      MvPolynomial.coe_hsymmSym, map_sub, map_add, map_mul, MvPolynomial.aeval_eq_eval]
    rw [eval_hsymmInt_fin_three _ _ _ (by have := lam.rowLen_le 0; omega),
      eval_hsymmInt_fin_three _ _ _ (by have := lam.rowLen_le 1; omega),
      eval_hsymmInt_fin_three _ _ _ (by have := lam.rowLen_le 2; omega),
      eval_hsymmInt_fin_three _ _ _ (by have := lam.rowLen_le 1; omega),
      eval_hsymmInt_fin_three _ _ _ (by have := lam.rowLen_le 2; omega),
      eval_hsymmInt_fin_three _ _ _ (by have := lam.rowLen_le 0; omega),
      eval_hsymmInt_fin_three _ _ _ (by have := lam.rowLen_le 1; omega),
      eval_hsymmInt_fin_three _ _ _ (by have := lam.rowLen_le 2; omega),
      eval_hsymmInt_fin_three _ _ _ (by have := lam.rowLen_le 0; omega)]
    simp only [schur32Z, r0, r1, r2]
    push_cast
    ring
  rw [hschur]
  exact_mod_cast schur32Z_ne_neg64 r0 r1 r2 i0 i1 i2 hr21 hr10 hi01 hi12

end Gl3Gl2Erratum

end Papers.arxiv_2411_11663
