module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brittany A. Erickson, "Approximating
   Analytic Spectra of Hyperbolic Systems with Summation-by-Parts Finite Difference Operators",
   arXiv:2412.05399, https://arxiv.org/abs/2412.05399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05399.DiscreteSpectra
public import Papers.arxiv_2412_05399.ManufacturedSolutions
public import Papers.arxiv_2412_05399.Table1Spectra

import PaperLib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Complex.Sqrt

/-!
# Concrete Grid Characteristic Polynomials and Discrete Spectrum Witnesses (`N = 1`)

Formalization of explicit `N = 1` characteristic polynomials, nonreal and spurious discrete
eigenvalue witnesses for `uniformCenteredDiff 2 1` and `trapezoidalDiff` (`L = 1, N = 1`), and
the Case 2b coarse-mesh strict-stability failure (`11 / 2 < s.re`) in Section 6 of Brittany A.
Erickson, `arXiv:2412.05399`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.05399».charpoly_eval_table1_case2b_N1`
- `Papers.«arxiv-2412.05399».exists_isDiscreteEigenvalue_table1_case2b_N1_gt`
- `Papers.«arxiv-2412.05399».charpoly_eval_table1_case2a_N1`
- `Papers.«arxiv-2412.05399».exists_nonreal_and_spurious_isDiscreteEigenvalue_table1_case2a_N1`
- `Papers.«arxiv-2412.05399».isDiscreteEigenpair_trapezoidal_case2a_neg_two`
- `Papers.«arxiv-2412.05399».charpoly_eval_trapezoidal_case2a`
- `Papers.«arxiv-2412.05399».exists_nonreal_isDiscreteEigenvalue_trapezoidal_case2a`

## Source correspondence (`main.tex`, lines 817–826)

- Lines 817–820: Table 1 Case 2a concrete `N = 1` nonreal/spurious discrete eigenvalues on
  `uniformCenteredDiff 2 1` and `trapezoidalDiff`.
- Lines 823–826: Table 1 Case 2b strict-stability failure on `uniformCenteredDiff 2 1`, where
  a nonreal discrete eigenvalue satisfies `11 / 2 < s.re`, exceeding both `d = 4` and `s₀ = 11/2`.
-/

public section

namespace Papers.arxiv_2412_05399

open MeasureTheory Set
open scoped Matrix Kronecker
open NumericalAnalysis.SummationByParts

/-! ### 1. Explicit `4 × 4` Characteristic Polynomial and Operator Entry Helpers -/

section ConcreteSpectrumHelpers

private lemma det_fin4 (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (Fin.succAbove 0)).det -
        A 0 1 * (A.submatrix Fin.succ (Fin.succAbove 1)).det +
        A 0 2 * (A.submatrix Fin.succ (Fin.succAbove 2)).det -
        A 0 3 * (A.submatrix Fin.succ (Fin.succAbove 3)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

private lemma det_fin4_expand (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 + A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 -
        A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 + A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 -
        A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 + A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 -
        A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 + A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 -
        A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 - A 1 2 * A 2 1 * A 3 0) := by
  have hs0 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := rfl
  have hs1 : (Fin.succ (1 : Fin 3) : Fin 4) = 2 := rfl
  have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  have ha00 : (Fin.succAbove (0 : Fin 4) 0 : Fin 4) = 1 := rfl
  have ha01 : (Fin.succAbove (0 : Fin 4) 1 : Fin 4) = 2 := rfl
  have ha02 : (Fin.succAbove (0 : Fin 4) 2 : Fin 4) = 3 := rfl
  have ha10 : (Fin.succAbove (1 : Fin 4) 0 : Fin 4) = 0 := rfl
  have ha11 : (Fin.succAbove (1 : Fin 4) 1 : Fin 4) = 2 := rfl
  have ha12 : (Fin.succAbove (1 : Fin 4) 2 : Fin 4) = 3 := rfl
  have ha20 : (Fin.succAbove (2 : Fin 4) 0 : Fin 4) = 0 := rfl
  have ha21 : (Fin.succAbove (2 : Fin 4) 1 : Fin 4) = 1 := rfl
  have ha22 : (Fin.succAbove (2 : Fin 4) 2 : Fin 4) = 3 := rfl
  have ha30 : (Fin.succAbove (3 : Fin 4) 0 : Fin 4) = 0 := rfl
  have ha31 : (Fin.succAbove (3 : Fin 4) 1 : Fin 4) = 1 := rfl
  have ha32 : (Fin.succAbove (3 : Fin 4) 2 : Fin 4) = 2 := rfl
  rw [det_fin4]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hs0, hs1, hs2,
    ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22, ha30, ha31, ha32]
  ring

private lemma charpoly_eval_fin2x2 (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (c00 c01 c02 c03 c10 c11 c12 c13 c20 c21 c22 c23 c30 c31 c32 c33 : ℂ)
    (h00 : M (0, 0) (0, 0) = c00) (h01 : M (0, 0) (0, 1) = c01)
    (h02 : M (0, 0) (1, 0) = c02) (h03 : M (0, 0) (1, 1) = c03)
    (h10 : M (0, 1) (0, 0) = c10) (h11 : M (0, 1) (0, 1) = c11)
    (h12 : M (0, 1) (1, 0) = c12) (h13 : M (0, 1) (1, 1) = c13)
    (h20 : M (1, 0) (0, 0) = c20) (h21 : M (1, 0) (0, 1) = c21)
    (h22 : M (1, 0) (1, 0) = c22) (h23 : M (1, 0) (1, 1) = c23)
    (h30 : M (1, 1) (0, 0) = c30) (h31 : M (1, 1) (0, 1) = c31)
    (h32 : M (1, 1) (1, 0) = c32) (h33 : M (1, 1) (1, 1) = c33)
    (s : ℂ) :
    M.charpoly.eval s =
      (s - c00) * ((s - c11) * (s - c22) * (s - c33) + (-c12) * (-c23) * (-c31) +
        (-c13) * (-c21) * (-c32) - (s - c11) * (-c23) * (-c32) -
        (-c12) * (-c21) * (s - c33) - (-c13) * (s - c22) * (-c31)) -
      (-c01) * ((-c10) * (s - c22) * (s - c33) + (-c12) * (-c23) * (-c30) +
        (-c13) * (-c20) * (-c32) - (-c10) * (-c23) * (-c32) -
        (-c12) * (-c20) * (s - c33) - (-c13) * (s - c22) * (-c30)) +
      (-c02) * ((-c10) * (-c21) * (s - c33) + (s - c11) * (-c23) * (-c30) +
        (-c13) * (-c20) * (-c31) - (-c10) * (-c23) * (-c31) -
        (s - c11) * (-c20) * (s - c33) - (-c13) * (-c21) * (-c30)) -
      (-c03) * ((-c10) * (-c21) * (-c32) + (s - c11) * (s - c22) * (-c30) +
        (-c12) * (-c20) * (-c31) - (-c10) * (s - c22) * (-c31) -
        (s - c11) * (-c20) * (-c32) - (-c12) * (-c21) * (-c30)) := by
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv (m := 2) (n := 2)
  let A : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.reindex e e (Matrix.scalar (Fin 2 × Fin 2) s - M)
  have hdet : M.charpoly.eval s = A.det := by
    rw [Matrix.eval_charpoly, ← Matrix.det_reindex_self e]
  have hs0 : e.symm (0 : Fin 4) = (0, 0) := by decide
  have hs1 : e.symm (1 : Fin 4) = (0, 1) := by decide
  have hs2 : e.symm (2 : Fin 4) = (1, 0) := by decide
  have hs3 : e.symm (3 : Fin 4) = (1, 1) := by decide
  have hentry : ∀ (i j : Fin 4) (p q : Fin 2 × Fin 2),
      e.symm i = p → e.symm j = q → A i j = (if i = j then s else 0) - M p q := by
    intro i j p q hp hq
    dsimp only [A]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hp, hq, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply]
    have hij : p = q ↔ i = j := by
      rw [← hp, ← hq]
      exact e.symm.injective.eq_iff
    simp only [hij]
  have hA00 : A 0 0 = s - c00 := by simpa [h00] using hentry 0 0 (0, 0) (0, 0) hs0 hs0
  have hA01 : A 0 1 = -c01 := by simpa [h01] using hentry 0 1 (0, 0) (0, 1) hs0 hs1
  have hA02 : A 0 2 = -c02 := by simpa [h02] using hentry 0 2 (0, 0) (1, 0) hs0 hs2
  have hA03 : A 0 3 = -c03 := by simpa [h03] using hentry 0 3 (0, 0) (1, 1) hs0 hs3
  have hA10 : A 1 0 = -c10 := by simpa [h10] using hentry 1 0 (0, 1) (0, 0) hs1 hs0
  have hA11 : A 1 1 = s - c11 := by simpa [h11] using hentry 1 1 (0, 1) (0, 1) hs1 hs1
  have hA12 : A 1 2 = -c12 := by simpa [h12] using hentry 1 2 (0, 1) (1, 0) hs1 hs2
  have hA13 : A 1 3 = -c13 := by simpa [h13] using hentry 1 3 (0, 1) (1, 1) hs1 hs3
  have hA20 : A 2 0 = -c20 := by simpa [h20] using hentry 2 0 (1, 0) (0, 0) hs2 hs0
  have hA21 : A 2 1 = -c21 := by simpa [h21] using hentry 2 1 (1, 0) (0, 1) hs2 hs1
  have hA22 : A 2 2 = s - c22 := by simpa [h22] using hentry 2 2 (1, 0) (1, 0) hs2 hs2
  have hA23 : A 2 3 = -c23 := by simpa [h23] using hentry 2 3 (1, 0) (1, 1) hs2 hs3
  have hA30 : A 3 0 = -c30 := by simpa [h30] using hentry 3 0 (1, 1) (0, 0) hs3 hs0
  have hA31 : A 3 1 = -c31 := by simpa [h31] using hentry 3 1 (1, 1) (0, 1) hs3 hs1
  have hA32 : A 3 2 = -c32 := by simpa [h32] using hentry 3 2 (1, 1) (1, 0) hs3 hs2
  have hA33 : A 3 3 = s - c33 := by simpa [h33] using hentry 3 3 (1, 1) (1, 1) hs3 hs3
  rw [hdet, det_fin4_expand,
    hA00, hA01, hA02, hA03, hA10, hA11, hA12, hA13,
    hA20, hA21, hA22, hA23, hA30, hA31, hA32, hA33]

private lemma complexSemiDiscreteOp_const_N1_apply {p : Fin (1 + 1) → ℝ}
    {D : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ} {L a b c d c₀ : ℝ} (hL : L ≠ 0)
    (hp : ∀ i : Fin (1 + 1), p i = L / 2)
    (hD : ∀ i j : Fin (1 + 1), D i j = if j = 0 then -(1 / L) else 1 / L)
    (k l : Fin 2 × Fin (1 + 1)) :
    complexSemiDiscreteOp p D (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
      (fun _ ↦ c₀) 1 1 (-c₀) (-c₀) k l =
      if k = (0, 0) then
        if l = (0, 0) then ((a - c₀ / L : ℝ) : ℂ)
        else if l = (0, 1) then ((c₀ / L : ℝ) : ℂ)
        else if l = (1, 0) then (b : ℂ) else 0
      else if k = (0, 1) then
        if l = (0, 0) then ((-(c₀ / L) : ℝ) : ℂ)
        else if l = (0, 1) then ((a - c₀ / L : ℝ) : ℂ)
        else if l = (1, 0) then 0 else ((b + 2 * c₀ / L : ℝ) : ℂ)
      else if k = (1, 0) then
        if l = (0, 0) then ((c + 2 * c₀ / L : ℝ) : ℂ)
        else if l = (0, 1) then 0
        else if l = (1, 0) then ((d - c₀ / L : ℝ) : ℂ) else ((-(c₀ / L) : ℝ) : ℂ)
      else
        if l = (0, 0) then 0
        else if l = (0, 1) then (c : ℂ)
        else if l = (1, 0) then ((c₀ / L : ℝ) : ℂ) else ((d - c₀ / L : ℝ) : ℂ) := by
  have hD1 : D *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp [hD]
  have hsk : skewWaveOp D (fun _ ↦ c₀) = Matrix.diagonal ![-c₀, c₀] ⊗ₖ D :=
    skewWaveOp_const D c₀ hD1
  have hsat : satPenaltyMatrix p 1 1 (-c₀) (-c₀) k l =
      (if k.1 = 1 ∧ k.2 = 0 ∧ l.2 = 0 then (if l.1 = 1 then -c₀ else c₀) * (2 / L) else 0) +
      (if k.1 = 0 ∧ k.2 = 1 ∧ l.2 = 1 then (if l.1 = 0 then -c₀ else c₀) * (2 / L) else 0) := by
    rw [satPenaltyMatrix_def]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.sub_apply, twoCompWeightMatrix_def, hp]
    rcases k with ⟨k1, k2⟩
    rcases l with ⟨l1, l2⟩
    fin_cases k1 <;> fin_cases k2 <;> fin_cases l1 <;> fin_cases l2 <;> simp
  have hL_C : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  rcases k with ⟨k1, k2⟩
  rcases l with ⟨l1, l2⟩
  rw [complexSemiDiscreteOp_apply, semiDiscreteOp_def, Matrix.add_apply, Matrix.add_apply,
    Matrix.neg_apply, hsk, hsat, Matrix.kroneckerMap_apply, couplingBlock_apply]
  fin_cases k1 <;> fin_cases k2 <;> fin_cases l1 <;> fin_cases l2 <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Prod.mk.injEq, hD, zero_ne_one, one_ne_zero, ↓reduceIte,
      and_self, and_true, and_false, neg_mul, neg_neg, zero_mul, neg_zero,
      add_zero, zero_add, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div]
  all_goals push_cast
  all_goals field_simp [hL_C]
  all_goals ring

private lemma uniformCenteredDiff_L_1_entry {L : ℝ} (hL : L ≠ 0) (i j : Fin 2) :
    uniformCenteredDiff L 1 i j = if j = 0 then -(1 / L) else 1 / L := by
  rw [uniformCenteredDiff_def, Matrix.of_apply, uniformTrapWeights_def]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hL]

private lemma uniformTrapWeights_L_1_entry (L : ℝ) (i : Fin 2) :
    uniformTrapWeights L 1 i = L / 2 := by
  rw [uniformTrapWeights_def]
  fin_cases i <;> simp

private lemma trapezoidalDiff_entry (i j : Fin 2) :
    trapezoidalDiff i j = if j = 0 then -(1 / (1 : ℝ)) else 1 / (1 : ℝ) := by
  rw [trapezoidalDiff_def, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma trapezoidalWeights_entry (i : Fin 2) :
    trapezoidalWeights i = (1 : ℝ) / 2 := by
  rw [trapezoidalWeights_def]
  fin_cases i <;> simp

private lemma charpoly_eval_const_N1 {p : Fin (1 + 1) → ℝ}
    {D : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ} {L a b c d c₀ : ℝ} (hL : L ≠ 0)
    (hp : ∀ i : Fin (1 + 1), p i = L / 2)
    (hD : ∀ i j : Fin (1 + 1), D i j = if j = 0 then -(1 / L) else 1 / L) (s : ℂ) :
    (complexSemiDiscreteOp p D (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
      (fun _ ↦ c₀) 1 1 (-c₀) (-c₀)).charpoly.eval s =
      (s - ((a - c₀ / L : ℝ) : ℂ)) * ((s - ((a - c₀ / L : ℝ) : ℂ)) *
          (s - ((d - c₀ / L : ℝ) : ℂ)) * (s - ((d - c₀ / L : ℝ) : ℂ)) -
        (-0) * (-((b + 2 * c₀ / L : ℝ) : ℂ)) * (-((c : ℝ) : ℂ)) -
        (-((b + 2 * c₀ / L : ℝ) : ℂ)) * (-0) * (s - ((d - c₀ / L : ℝ) : ℂ)) -
        (s - ((a - c₀ / L : ℝ) : ℂ)) * (-((-(c₀ / L) : ℝ) : ℂ)) * (-((c₀ / L : ℝ) : ℂ)) -
        (-0) * (-0) * (s - ((d - c₀ / L : ℝ) : ℂ)) -
        (-((b + 2 * c₀ / L : ℝ) : ℂ)) * (s - ((d - c₀ / L : ℝ) : ℂ)) * (-((c : ℝ) : ℂ))) -
      (-((c₀ / L : ℝ) : ℂ)) * ((-((-(c₀ / L) : ℝ) : ℂ)) * (s - ((d - c₀ / L : ℝ) : ℂ)) *
          (s - ((d - c₀ / L : ℝ) : ℂ)) +
        (-0) * (-((-(c₀ / L) : ℝ) : ℂ)) * (-0) +
        (-((b + 2 * c₀ / L : ℝ) : ℂ)) * (-((c + 2 * c₀ / L : ℝ) : ℂ)) * (-((c₀ / L : ℝ) : ℂ)) -
        (-((-(c₀ / L) : ℝ) : ℂ)) * (-((-(c₀ / L) : ℝ) : ℂ)) * (-((c₀ / L : ℝ) : ℂ)) -
        (-0) * (-((c + 2 * c₀ / L : ℝ) : ℂ)) * (s - ((d - c₀ / L : ℝ) : ℂ)) -
        (-((b + 2 * c₀ / L : ℝ) : ℂ)) * (s - ((d - c₀ / L : ℝ) : ℂ)) * (-0)) +
      (-((b : ℝ) : ℂ)) * ((-((-(c₀ / L) : ℝ) : ℂ)) * (-0) * (s - ((d - c₀ / L : ℝ) : ℂ)) +
        (s - ((a - c₀ / L : ℝ) : ℂ)) * (-((-(c₀ / L) : ℝ) : ℂ)) * (-0) +
        (-((b + 2 * c₀ / L : ℝ) : ℂ)) * (-((c + 2 * c₀ / L : ℝ) : ℂ)) * (-((c : ℝ) : ℂ)) -
        (-((-(c₀ / L) : ℝ) : ℂ)) * (-((-(c₀ / L) : ℝ) : ℂ)) * (-((c : ℝ) : ℂ)) -
        (s - ((a - c₀ / L : ℝ) : ℂ)) * (-((c + 2 * c₀ / L : ℝ) : ℂ)) *
          (s - ((d - c₀ / L : ℝ) : ℂ)) -
        (-((b + 2 * c₀ / L : ℝ) : ℂ)) * (-0) * (-0)) -
      (-0) * ((-((-(c₀ / L) : ℝ) : ℂ)) * (-0) * (-((c₀ / L : ℝ) : ℂ)) +
        (s - ((a - c₀ / L : ℝ) : ℂ)) * (s - ((d - c₀ / L : ℝ) : ℂ)) * (-0) +
        (-0) * (-((c + 2 * c₀ / L : ℝ) : ℂ)) * (-((c : ℝ) : ℂ)) -
        (-((-(c₀ / L) : ℝ) : ℂ)) * (s - ((d - c₀ / L : ℝ) : ℂ)) * (-((c : ℝ) : ℂ)) -
        (s - ((a - c₀ / L : ℝ) : ℂ)) * (-((c + 2 * c₀ / L : ℝ) : ℂ)) * (-((c₀ / L : ℝ) : ℂ)) -
        (-0) * (-0) * (-0)) := by
  let M := complexSemiDiscreteOp p D (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
    (fun _ ↦ c₀) 1 1 (-c₀) (-c₀)
  have hm : ∀ k l, M k l =
      if k = (0, 0) then
        if l = (0, 0) then ((a - c₀ / L : ℝ) : ℂ)
        else if l = (0, 1) then ((c₀ / L : ℝ) : ℂ)
        else if l = (1, 0) then (b : ℂ) else 0
      else if k = (0, 1) then
        if l = (0, 0) then ((-(c₀ / L) : ℝ) : ℂ)
        else if l = (0, 1) then ((a - c₀ / L : ℝ) : ℂ)
        else if l = (1, 0) then 0 else ((b + 2 * c₀ / L : ℝ) : ℂ)
      else if k = (1, 0) then
        if l = (0, 0) then ((c + 2 * c₀ / L : ℝ) : ℂ)
        else if l = (0, 1) then 0
        else if l = (1, 0) then ((d - c₀ / L : ℝ) : ℂ) else ((-(c₀ / L) : ℝ) : ℂ)
      else
        if l = (0, 0) then 0
        else if l = (0, 1) then (c : ℂ)
        else if l = (1, 0) then ((c₀ / L : ℝ) : ℂ) else ((d - c₀ / L : ℝ) : ℂ) :=
    complexSemiDiscreteOp_const_N1_apply hL hp hD
  have hcp := charpoly_eval_fin2x2 M
    ((a - c₀ / L : ℝ) : ℂ) ((c₀ / L : ℝ) : ℂ) ((b : ℝ) : ℂ) 0
    ((-(c₀ / L) : ℝ) : ℂ) ((a - c₀ / L : ℝ) : ℂ) 0 ((b + 2 * c₀ / L : ℝ) : ℂ)
    ((c + 2 * c₀ / L : ℝ) : ℂ) 0 ((d - c₀ / L : ℝ) : ℂ) ((-(c₀ / L) : ℝ) : ℂ)
    0 ((c : ℝ) : ℂ) ((c₀ / L : ℝ) : ℂ) ((d - c₀ / L : ℝ) : ℂ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s
  · rw [hcp]; ring
  all_goals (rw [hm]; simp)

end ConcreteSpectrumHelpers

/-! ### 2. Concrete Characteristic Polynomials and Spectrum Witnesses (`N = 1`) -/

section ConcreteSpectra

/-- Explicit characteristic polynomial evaluation for Table 1 Case 2b at `N = 1`
(`uniformCenteredDiff 2 1`): `det(s I - D_h) = ((s - 12/5)^2 - 241/25)^2 + 351/625`. -/
theorem charpoly_eval_table1_case2b_N1 (s : ℂ) :
    (complexSemiDiscreteOp (uniformTrapWeights table1Length 1)
      (uniformCenteredDiff table1Length 1)
      (fun i ↦ table1A .case2b (uniformGrid table1Length 1 i))
      (fun i ↦ table1B .case2b (uniformGrid table1Length 1 i))
      (fun i ↦ table1C .case2b (uniformGrid table1Length 1 i))
      (fun i ↦ table1D .case2b (uniformGrid table1Length 1 i))
      (fun i ↦ table1CBar .case2b (uniformGrid table1Length 1 i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case2b (uniformGrid table1Length 1 0)))
      (-(table1CBar .case2b (uniformGrid table1Length 1 (Fin.last 1))))).charpoly.eval s =
      ((s - 12 / 5) ^ 2 - 241 / 25) ^ 2 + 351 / 625 := by
  have heq : complexSemiDiscreteOp (uniformTrapWeights table1Length 1)
      (uniformCenteredDiff table1Length 1)
      (fun i ↦ table1A .case2b (uniformGrid table1Length 1 i))
      (fun i ↦ table1B .case2b (uniformGrid table1Length 1 i))
      (fun i ↦ table1C .case2b (uniformGrid table1Length 1 i))
      (fun i ↦ table1D .case2b (uniformGrid table1Length 1 i))
      (fun i ↦ table1CBar .case2b (uniformGrid table1Length 1 i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case2b (uniformGrid table1Length 1 0)))
      (-(table1CBar .case2b (uniformGrid table1Length 1 (Fin.last 1)))) =
      complexSemiDiscreteOp (uniformTrapWeights 2 1) (uniformCenteredDiff 2 1)
        (fun _ ↦ 2) (fun _ ↦ 3) (fun _ ↦ 2) (fun _ ↦ 4) (fun _ ↦ (12 / 10 : ℝ))
        1 1 (-(12 / 10)) (-(12 / 10)) := by
    simp only [table1Length_eq, table1ReflCoeff_eq, table1A_case2b, table1B_case2b,
      table1C_case2b, table1D_case2b, table1CBar_case2b]
  rw [heq, charpoly_eval_const_N1 (by norm_num : (2 : ℝ) ≠ 0) (uniformTrapWeights_L_1_entry 2)
    (uniformCenteredDiff_L_1_entry (by norm_num))]
  push_cast
  ring

/-- Strict-stability failure on a coarse mesh for Table 1 Case 2b (`uniformCenteredDiff 2 1`):
there exists a nonreal discrete eigenvalue `s` (`s.im ≠ 0`) with `11 / 2 < s.re` (`5.5 < s.re`),
exceeding BOTH the conjectured `d = 4` bound of line 826 AND the largest continuous eigenvalue
`s₀ = 11 / 2`. -/
theorem exists_isDiscreteEigenvalue_table1_case2b_N1_gt :
    ∃ s : ℂ, IsDiscreteEigenvalue (uniformTrapWeights table1Length 1)
      (uniformCenteredDiff table1Length 1)
      (fun i ↦ table1A .case2b (uniformGrid table1Length 1 i))
      (fun i ↦ table1B .case2b (uniformGrid table1Length 1 i))
      (fun i ↦ table1C .case2b (uniformGrid table1Length 1 i))
      (fun i ↦ table1D .case2b (uniformGrid table1Length 1 i))
      (fun i ↦ table1CBar .case2b (uniformGrid table1Length 1 i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case2b (uniformGrid table1Length 1 0)))
      (-(table1CBar .case2b (uniformGrid table1Length 1 (Fin.last 1)))) s ∧
      s.im ≠ 0 ∧ 11 / 2 < s.re := by
  let z : ℂ := Complex.sqrt ((241 / 25 : ℂ) + (3 * Real.sqrt 39 / 25 : ℝ) * Complex.I)
  let s : ℂ := (12 / 5 : ℂ) + z
  have hz_sq : z ^ 2 = (241 / 25 : ℂ) + (3 * Real.sqrt 39 / 25 : ℝ) * Complex.I :=
    Complex.sq_sqrt _
  have hre_sq : z.re ^ 2 - z.im ^ 2 = 241 / 25 := by
    have h := congrArg Complex.re hz_sq
    simpa [sq, Complex.mul_re] using h
  have him_prod : 2 * z.re * z.im = 3 * Real.sqrt 39 / 25 := by
    have h := congrArg Complex.im hz_sq
    simp [sq, Complex.mul_im] at h
    linarith
  have hsq39 : (0 : ℝ) < Real.sqrt 39 := Real.sqrt_pos.mpr (by norm_num)
  have him_ne : z.im ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at him_prod
    linarith
  have hre_gt : (31 / 10 : ℝ) < z.re := by
    have hre_nn : 0 ≤ z.re := Complex.sqrt_re_nonneg _
    have him_sq : 0 < z.im ^ 2 := sq_pos_iff.mpr him_ne
    have hsq_gt : (31 / 10 : ℝ) ^ 2 < z.re ^ 2 := by linarith
    nlinarith
  have hroot : IsDiscreteEigenvalue (uniformTrapWeights table1Length 1)
      (uniformCenteredDiff table1Length 1)
      (fun i ↦ table1A .case2b (uniformGrid table1Length 1 i))
      (fun i ↦ table1B .case2b (uniformGrid table1Length 1 i))
      (fun i ↦ table1C .case2b (uniformGrid table1Length 1 i))
      (fun i ↦ table1D .case2b (uniformGrid table1Length 1 i))
      (fun i ↦ table1CBar .case2b (uniformGrid table1Length 1 i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case2b (uniformGrid table1Length 1 0)))
      (-(table1CBar .case2b (uniformGrid table1Length 1 (Fin.last 1)))) s := by
    rw [isDiscreteEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      charpoly_eval_table1_case2b_N1]
    have hsub : s - 12 / 5 = z := by dsimp [s]; ring
    rw [hsub, hz_sq, show (241 / 25 : ℂ) + (3 * Real.sqrt 39 / 25 : ℝ) * Complex.I - 241 / 25 =
        ((3 * Real.sqrt 39 / 25 : ℝ) : ℂ) * Complex.I by ring,
      mul_pow, Complex.I_sq, mul_neg_one]
    have hsq_eq : ((3 * Real.sqrt 39 / 25 : ℝ) : ℂ) ^ 2 = (351 / 625 : ℂ) := by
      have hr : (3 * Real.sqrt 39 / 25 : ℝ) ^ 2 = 351 / 625 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 39)]
      simpa using congrArg ((↑) : ℝ → ℂ) hr
    rw [hsq_eq]
    ring
  refine ⟨s, hroot, ?_, ?_⟩
  · simpa [s] using him_ne
  · have hre_s : s.re = 12 / 5 + z.re := by simp [s]
    linarith

/-- Explicit characteristic polynomial evaluation for Table 1 Case 2a at `N = 1`
(`uniformCenteredDiff 2 1`):
`det(s I - D_h) = (s + 2) * (5 * s + 16) * (25 * s ^ 2 + 130 * s + 196) / 125`. -/
theorem charpoly_eval_table1_case2a_N1 (s : ℂ) :
    (complexSemiDiscreteOp (uniformTrapWeights table1Length 1)
      (uniformCenteredDiff table1Length 1)
      (fun i ↦ table1A .case2a (uniformGrid table1Length 1 i))
      (fun i ↦ table1B .case2a (uniformGrid table1Length 1 i))
      (fun i ↦ table1C .case2a (uniformGrid table1Length 1 i))
      (fun i ↦ table1D .case2a (uniformGrid table1Length 1 i))
      (fun i ↦ table1CBar .case2a (uniformGrid table1Length 1 i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case2a (uniformGrid table1Length 1 0)))
      (-(table1CBar .case2a (uniformGrid table1Length 1 (Fin.last 1))))).charpoly.eval s =
      (s + 2) * (5 * s + 16) * (25 * s ^ 2 + 130 * s + 196) / 125 := by
  have heq : complexSemiDiscreteOp (uniformTrapWeights table1Length 1)
      (uniformCenteredDiff table1Length 1)
      (fun i ↦ table1A .case2a (uniformGrid table1Length 1 i))
      (fun i ↦ table1B .case2a (uniformGrid table1Length 1 i))
      (fun i ↦ table1C .case2a (uniformGrid table1Length 1 i))
      (fun i ↦ table1D .case2a (uniformGrid table1Length 1 i))
      (fun i ↦ table1CBar .case2a (uniformGrid table1Length 1 i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case2a (uniformGrid table1Length 1 0)))
      (-(table1CBar .case2a (uniformGrid table1Length 1 (Fin.last 1)))) =
      complexSemiDiscreteOp (uniformTrapWeights 2 1) (uniformCenteredDiff 2 1)
        (fun _ ↦ 1) (fun _ ↦ -3) (fun _ ↦ 3) (fun _ ↦ -5) (fun _ ↦ (12 / 10 : ℝ))
        1 1 (-(12 / 10)) (-(12 / 10)) := by
    simp only [table1Length_eq, table1ReflCoeff_eq, table1A_case2a, table1B_case2a,
      table1C_case2a, table1D_case2a, table1CBar_case2a]
  rw [heq, charpoly_eval_const_N1 (by norm_num : (2 : ℝ) ≠ 0) (uniformTrapWeights_L_1_entry 2)
    (uniformCenteredDiff_L_1_entry (by norm_num))]
  push_cast
  ring

/-- Concrete nonreal discrete eigenvalue `-(13/5) + (3√3/5) i` and spurious real eigenvalue
`-16/5 ≠ -2` for Table 1 Case 2a on `uniformCenteredDiff 2 1`. -/
theorem exists_nonreal_and_spurious_isDiscreteEigenvalue_table1_case2a_N1 :
    (∃ s : ℂ, IsDiscreteEigenvalue (uniformTrapWeights table1Length 1)
        (uniformCenteredDiff table1Length 1)
        (fun i ↦ table1A .case2a (uniformGrid table1Length 1 i))
        (fun i ↦ table1B .case2a (uniformGrid table1Length 1 i))
        (fun i ↦ table1C .case2a (uniformGrid table1Length 1 i))
        (fun i ↦ table1D .case2a (uniformGrid table1Length 1 i))
        (fun i ↦ table1CBar .case2a (uniformGrid table1Length 1 i))
        table1ReflCoeff table1ReflCoeff
        (-(table1CBar .case2a (uniformGrid table1Length 1 0)))
        (-(table1CBar .case2a (uniformGrid table1Length 1 (Fin.last 1)))) s ∧
        s.im ≠ 0 ∧ s.re = -(13 / 5)) ∧
      (IsDiscreteEigenvalue (uniformTrapWeights table1Length 1)
        (uniformCenteredDiff table1Length 1)
        (fun i ↦ table1A .case2a (uniformGrid table1Length 1 i))
        (fun i ↦ table1B .case2a (uniformGrid table1Length 1 i))
        (fun i ↦ table1C .case2a (uniformGrid table1Length 1 i))
        (fun i ↦ table1D .case2a (uniformGrid table1Length 1 i))
        (fun i ↦ table1CBar .case2a (uniformGrid table1Length 1 i))
        table1ReflCoeff table1ReflCoeff
        (-(table1CBar .case2a (uniformGrid table1Length 1 0)))
        (-(table1CBar .case2a (uniformGrid table1Length 1 (Fin.last 1)))) (-(16 / 5) : ℂ)) := by
  let s : ℂ := -(13 / 5 : ℂ) + (3 * Real.sqrt 3 / 5 : ℝ) * Complex.I
  refine ⟨⟨s, ?_, ?_, ?_⟩, ?_⟩
  · rw [isDiscreteEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      charpoly_eval_table1_case2a_N1]
    have hfac : 25 * s ^ 2 + 130 * s + 196 = (5 * s + 13) ^ 2 + 27 := by ring
    have hlin : 5 * s + 13 = ((3 * Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
      dsimp [s]
      push_cast
      ring
    have hsq : ((3 * Real.sqrt 3 : ℝ) : ℂ) ^ 2 = (27 : ℂ) := by
      have hr : (3 * Real.sqrt 3 : ℝ) ^ 2 = 27 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      simpa using congrArg ((↑) : ℝ → ℂ) hr
    rw [hfac, hlin, mul_pow, Complex.I_sq, mul_neg_one, hsq]
    ring
  · have him : s.im = 3 * Real.sqrt 3 / 5 := by simp [s]
    rw [him]
    exact ne_of_gt (by positivity)
  · simp [s]
  · rw [isDiscreteEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      charpoly_eval_table1_case2a_N1]
    ring

/-- Exact `s = -2` discrete eigenpair on `trapezoidalDiff` (`L = 1, N = 1`) for Case 2a. -/
theorem isDiscreteEigenpair_trapezoidal_case2a_neg_two :
    IsDiscreteEigenpair trapezoidalWeights trapezoidalDiff
      (fun i ↦ table1A .case2a (trapezoidalGrid i))
      (fun i ↦ table1B .case2a (trapezoidalGrid i))
      (fun i ↦ table1C .case2a (trapezoidalGrid i))
      (fun i ↦ table1D .case2a (trapezoidalGrid i))
      (fun i ↦ table1CBar .case2a (trapezoidalGrid i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case2a (trapezoidalGrid 0)))
      (-(table1CBar .case2a (trapezoidalGrid (Fin.last 1)))) (-2 : ℂ) (fun _ ↦ 1) :=
  isDiscreteEigenpair_table1_case2a_neg_two isFSBPOperator_trapezoidal
    (Submodule.subset_span (Set.mem_insert _ _))

/-- Explicit characteristic polynomial evaluation on `trapezoidalDiff` (`L = 1, N = 1`) for Case 2a:
`det(s I - D_h) = (s + 2) * (5 * s + 22) * (25 * s ^ 2 + 160 * s + 364) / 125`. -/
theorem charpoly_eval_trapezoidal_case2a (s : ℂ) :
    (complexSemiDiscreteOp trapezoidalWeights trapezoidalDiff
      (fun i ↦ table1A .case2a (trapezoidalGrid i))
      (fun i ↦ table1B .case2a (trapezoidalGrid i))
      (fun i ↦ table1C .case2a (trapezoidalGrid i))
      (fun i ↦ table1D .case2a (trapezoidalGrid i))
      (fun i ↦ table1CBar .case2a (trapezoidalGrid i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case2a (trapezoidalGrid 0)))
      (-(table1CBar .case2a (trapezoidalGrid (Fin.last 1))))).charpoly.eval s =
      (s + 2) * (5 * s + 22) * (25 * s ^ 2 + 160 * s + 364) / 125 := by
  have heq : complexSemiDiscreteOp trapezoidalWeights trapezoidalDiff
      (fun i ↦ table1A .case2a (trapezoidalGrid i))
      (fun i ↦ table1B .case2a (trapezoidalGrid i))
      (fun i ↦ table1C .case2a (trapezoidalGrid i))
      (fun i ↦ table1D .case2a (trapezoidalGrid i))
      (fun i ↦ table1CBar .case2a (trapezoidalGrid i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case2a (trapezoidalGrid 0)))
      (-(table1CBar .case2a (trapezoidalGrid (Fin.last 1)))) =
      complexSemiDiscreteOp trapezoidalWeights trapezoidalDiff
        (fun _ ↦ 1) (fun _ ↦ -3) (fun _ ↦ 3) (fun _ ↦ -5) (fun _ ↦ (12 / 10 : ℝ))
        1 1 (-(12 / 10)) (-(12 / 10)) := by
    simp only [table1ReflCoeff_eq, table1A_case2a, table1B_case2a,
      table1C_case2a, table1D_case2a, table1CBar_case2a]
  rw [heq, charpoly_eval_const_N1 (by norm_num : (1 : ℝ) ≠ 0) trapezoidalWeights_entry
    trapezoidalDiff_entry]
  push_cast
  ring

/-- Concrete nonreal discrete eigenvalue `-(16/5) + (6√3/5) i` on `trapezoidalDiff` (`L = 1, N = 1`)
for Table 1 Case 2a. -/
theorem exists_nonreal_isDiscreteEigenvalue_trapezoidal_case2a :
    ∃ s : ℂ, IsDiscreteEigenvalue trapezoidalWeights trapezoidalDiff
      (fun i ↦ table1A .case2a (trapezoidalGrid i))
      (fun i ↦ table1B .case2a (trapezoidalGrid i))
      (fun i ↦ table1C .case2a (trapezoidalGrid i))
      (fun i ↦ table1D .case2a (trapezoidalGrid i))
      (fun i ↦ table1CBar .case2a (trapezoidalGrid i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case2a (trapezoidalGrid 0)))
      (-(table1CBar .case2a (trapezoidalGrid (Fin.last 1)))) s ∧
      s.im ≠ 0 ∧ s.re = -(16 / 5) := by
  let s : ℂ := -(16 / 5 : ℂ) + (6 * Real.sqrt 3 / 5 : ℝ) * Complex.I
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [isDiscreteEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      charpoly_eval_trapezoidal_case2a]
    have hfac : 25 * s ^ 2 + 160 * s + 364 = (5 * s + 16) ^ 2 + 108 := by ring
    have hlin : 5 * s + 16 = ((6 * Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
      dsimp [s]
      push_cast
      ring
    have hsq : ((6 * Real.sqrt 3 : ℝ) : ℂ) ^ 2 = (108 : ℂ) := by
      have hr : (6 * Real.sqrt 3 : ℝ) ^ 2 = 108 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      simpa using congrArg ((↑) : ℝ → ℂ) hr
    rw [hfac, hlin, mul_pow, Complex.I_sq, mul_neg_one, hsq]
    ring
  · have him : s.im = 6 * Real.sqrt 3 / 5 := by simp [s]
    rw [him]
    exact ne_of_gt (by positivity)
  · simp [s]

end ConcreteSpectra

end Papers.arxiv_2412_05399
