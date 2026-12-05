module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian-Xiao He, Roksana Słowik, "Total
   Positivity of Almost-Riordan Arrays", arXiv:2406.03774 (v1),
   https://arxiv.org/abs/2406.03774, DOI: https://doi.org/10.1007/s00373-025-02979-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03774.Section2
public import PaperLib.Analysis.TotalPositivity.JacobiTridiagonal
public import PaperLib.RingTheory.PowerSeries.Sqrt

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Section 3.1–3.2: Production Matrices and the Tridiagonal Case

This module formalizes Subsections 3.1 and 3.2 of Tian-Xiao He and Roksana Słowik,
*Total Positivity of Almost-Riordan Arrays* (`arXiv:2406.03774v1`):
- **Proposition 3.1**: total nonnegativity of production matrix `J` transfers
  to both `(d | g, f)` and `(g, f)`.
- **Tridiagonal production matrix `J` and Toeplitz determinants (`Eqs. (19)–(21)`)**:
  contiguous principal minor identities, closed-form characteristic-root formulas, and Theorem
  3.4 together with its sign-oscillation example (`L683–685`).
- **Generating-series reconstruction (`Eqs. (0+1)–(0+4)`)**: canonical formal-power-series
  reconstruction `(d(t) | g(t), f(t))` from `(a₀, a₁, a₂, z₀, z₁, z₂, w₀, w₁, d₀)`.
- **Theorems 3.2, 3.3, and 3.5 (`thm:one_root`, `thm:two_roots_R`, `thm:3.4`)**:
  compiling counterexamples to the literal inequalities together with sharp necessary-and-sufficient
  repairs governed by `r_+ = (a₁ + √(a₁^2 - 4 a₀ a₂)) / 2` and the row-`1` contiguous principal
  minor condition `z₁ r_+ - z₂ a₀ ≥ 0` (redundant whenever `w₀ > 0`).

All results are proved under standard Lean axioms.

## Main declarations

- **Subsection 3.1**:
  `Papers.arxiv_2406_03774.isTotallyNonneg_almostRiordan_and_riordan_of_productionMatrix`,
  `Papers.arxiv_2406_03774.isTotallyNonneg_almostRiordanArray_of_productionMatrix`.
- **Subsection 3.2 carriers and determinant formulas**:
  `Papers.arxiv_2406_03774.threeTermSeq`,
  `Papers.arxiv_2406_03774.tridiagProductionMatrix`,
  `Papers.arxiv_2406_03774.isInfTridiagonal_tridiagProductionMatrix`,
  `Papers.arxiv_2406_03774.det_tridiagProductionMatrix_leading`,
  `Papers.arxiv_2406_03774.det_tridiagProductionMatrix_row_one`,
  `Papers.arxiv_2406_03774.det_tridiagonalToeplitz_closed_forms`.
- **Generating-series reconstruction (`Eqs. (0+1)–(0+4)`)**:
  `Papers.arxiv_2406_03774.tridiagReconstructF`,
  `Papers.arxiv_2406_03774.tridiagReconstructDenom`,
  `Papers.arxiv_2406_03774.tridiagReconstructD`,
  `Papers.arxiv_2406_03774.tridiagReconstructG`,
  `Papers.arxiv_2406_03774.tridiagReconstruct_formulas`,
  `Papers.arxiv_2406_03774.tridiagReconstruct_ltMul_productionMatrix`.
- **Theorems 3.2–3.5 (sharp characterizations and counterexamples)**:
  `Papers.arxiv_2406_03774.tridiagCharRootPos`,
  `Papers.arxiv_2406_03774.exists_det_tridiagToeplitz_neg_of_discrim_neg`,
  `Papers.arxiv_2406_03774.example_tridiagToeplitz_complex_roots`,
  `Papers.arxiv_2406_03774.isTotallyNonneg_tridiagProductionMatrix_iff`,
  `Papers.arxiv_2406_03774.isTotallyNonneg_tridiagProductionMatrix_iff_of_discrim_ne_zero`,
  `Papers.arxiv_2406_03774.isTotallyNonneg_tridiagProductionMatrix_iff_of_w0_pos`,
  `Papers.arxiv_2406_03774.thm_3_4_literal_counterexample`,
  `Papers.arxiv_2406_03774.thm_one_root_literal_counterexample`,
  `Papers.arxiv_2406_03774.isTotallyNonneg_almostRiordan_of_one_root`,
  `Papers.arxiv_2406_03774.isTotallyNonneg_almostRiordan_of_one_root_w0_pos`,
  `Papers.arxiv_2406_03774.thm_two_roots_literal_counterexample`,
  `Papers.arxiv_2406_03774.isTotallyNonneg_almostRiordan_of_two_roots`,
  `Papers.arxiv_2406_03774.isTotallyNonneg_almostRiordan_of_two_roots_w0_pos`.

## Source correspondence

- `main.tex`, Section 3.1–3.2 (`arXiv:2406.03774v1`):
  - `\label{pro:3.1}`, Eqs. `\eqref{eq:2}`–`\eqref{eq:3}` (L500–521):
    `isTotallyNonneg_almostRiordan_and_riordan_of_productionMatrix`,
    `isTotallyNonneg_almostRiordanArray_of_productionMatrix`.
  - Eqs. `\eqref{eq:det(J_n)}`, `\eqref{eq:T_n}`, `\eqref{eq:det(T_n)}` (L540–598):
    `threeTermSeq`, `tridiagProductionMatrix`, `isInfTridiagonal_tridiagProductionMatrix`,
    `det_tridiagProductionMatrix_leading`, `det_tridiagProductionMatrix_row_one`,
    `det_tridiagonalToeplitz_closed_forms`.
  - `\label{thm:one_root}` (L602–639): `thm_one_root_literal_counterexample`,
    `isTotallyNonneg_almostRiordan_of_one_root`, `isTotallyNonneg_almostRiordan_of_one_root_w0_pos`.
  - `\label{thm:two_roots_R}` (L643–656): `thm_two_roots_literal_counterexample`,
    `isTotallyNonneg_almostRiordan_of_two_roots`,
    `isTotallyNonneg_almostRiordan_of_two_roots_w0_pos`.
  - `\label{thm:det(T_n)<0}` and Example (L660–685):
    `exists_det_tridiagToeplitz_neg_of_discrim_neg`, `example_tridiagToeplitz_complex_roots`.
  - `\label{thm:3.4}` (L689–697): `thm_3_4_literal_counterexample`,
    `isTotallyNonneg_tridiagProductionMatrix_iff`,
    `isTotallyNonneg_tridiagProductionMatrix_iff_of_discrim_ne_zero`,
    `isTotallyNonneg_tridiagProductionMatrix_iff_of_w0_pos`.
  - Eqs. `\eqref{0+1}`–`\eqref{0+4}` (L701–710): `tridiagReconstructF`, `tridiagReconstructDenom`,
    `tridiagReconstructD`, `tridiagReconstructG`, `tridiagReconstruct_formulas`,
    `tridiagReconstruct_ltMul_productionMatrix`.

## Formalization Notes

See `README.md#formalization-notes` for full details on two oversights in Section 3.2:
1. When `w₀ = 0`, the leading principal minors of `J` do not constrain the row-`1` contiguous
   principal minors `z₁ det(T_{m+1}) - z₂ a₀ det(T_m)` (`thm_one_root_literal_counterexample`);
   adding `0 ≤ z₁ r_+ - z₂ a₀` (automatic whenever `w₀ > 0`) restores total nonnegativity.
2. When `a₁^2 - 4 a₀ a₂ > 0`, the ratio `det(T_{m+1}) / det(T_m)` decreases to
   `r_+ = (a₁ + √(a₁^2 - 4 a₀ a₂)) / 2` instead of staying `≥ a₁`
   (`thm_3_4_literal_counterexample`, `thm_two_roots_literal_counterexample`); replacing `a₁` by
   `r_+` yields the exact necessary and sufficient characterization
   (`isTotallyNonneg_tridiagProductionMatrix_iff`).
-/

public section

namespace Papers.arxiv_2406_03774

open Combinatorics
open scoped PowerSeries Matrix BigOperators

/-! ### 1. Subsection 3.1: Proposition 3.1 (Production-Matrix Positivity Transfer) -/

private lemma isTotallyNonneg_prependNonnegRow {m : ℕ} {B : Matrix (Fin m) (Fin (m + 1)) ℝ}
    (hB : B.IsTotallyNonnegRect) {d₀ : ℝ} (hd₀ : 0 ≤ d₀) :
    (Matrix.of fun i j : Fin (m + 1) ↦
      if hi : i = 0 then (if j = 0 then d₀ else 0)
      else B (i.pred hi) j).IsTotallyNonneg := by
  have hunit := Matrix.IsTotallyNonneg.prependUnitRow hB
  rw [Matrix.isTotallyNonnegRect_iff_isTotallyNonneg] at hunit
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦
      if hi : i = 0 then (if j = 0 then d₀ else 0)
      else B (i.pred hi) j
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦
      if hi : i = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
      else B ⟨i.1 - 1, by
        have := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
        omega⟩ j
  have hunit' : U.IsTotallyNonneg := hunit
  have hBpred : ∀ (i : Fin (m + 1)) (hi : i ≠ 0) (j : Fin (m + 1)),
      B ⟨i.1 - 1, by have := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi); omega⟩ j =
        B (i.pred hi) j := by
    intro i hi j
    exact congrArg (fun k ↦ B k j) (Fin.ext (Fin.val_pred i hi)).symm
  change M.IsTotallyNonneg
  intro k rows cols hr hc
  cases k with
  | zero => simp [zero_le_one]
  | succ r =>
    by_cases hr0 : rows 0 = 0
    · by_cases hc0 : cols 0 = 0
      · have hM : (M.submatrix rows cols).det =
            d₀ * ((M.submatrix rows cols).submatrix Fin.succ
              ((0 : Fin (r + 1)).succAbove)).det := by
          rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
          · simp [M, hr0, hc0]
          · intro j _ hj
            have hcj : cols j ≠ 0 := by
              intro h0
              exact hj (hc.injective (h0.trans hc0.symm))
            simp [M, hr0, hcj]
          · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
        have hU : (U.submatrix rows cols).det =
            ((M.submatrix rows cols).submatrix Fin.succ
              ((0 : Fin (r + 1)).succAbove)).det := by
          rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
          · have hsub : (U.submatrix rows cols).submatrix Fin.succ
                ((0 : Fin (r + 1)).succAbove) =
              (M.submatrix rows cols).submatrix Fin.succ
                ((0 : Fin (r + 1)).succAbove) := by
              ext a b
              have hra : rows a.succ ≠ 0 := by
                intro h0
                exact (Fin.succ_ne_zero a) (hr.injective (h0.trans hr0.symm))
              simp [U, M, hra, hBpred (rows a.succ) hra]
            rw [hsub]
            simp [U, hr0, hc0]
          · intro j _ hj
            have hcj : cols j ≠ 0 := by
              intro h0
              exact hj (hc.injective (h0.trans hc0.symm))
            simp [U, hr0, hcj]
          · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
        rw [hM, ← hU]
        exact mul_nonneg hd₀ (hunit' hr hc)
      · refine le_of_eq (Matrix.det_eq_zero_of_row_eq_zero 0 fun b ↦ ?_).symm
        have hcb : cols b ≠ 0 := by
          intro h0
          have hle : cols 0 ≤ cols b := hc.monotone (Fin.zero_le b)
          rw [h0] at hle
          exact hc0 (le_antisymm hle (Fin.zero_le _))
        simp [M, hr0, hcb]
    · have hsub : M.submatrix rows cols = U.submatrix rows cols := by
        ext a b
        have hra : rows a ≠ 0 := by
          intro h0
          have hle : rows 0 ≤ rows a := hr.monotone (Fin.zero_le a)
          rw [h0] at hle
          exact hr0 (le_antisymm hle (Fin.zero_le _))
        simp [M, U, hra, hBpred (rows a) hra]
      rw [hsub]
      exact hunit' hr hc

/-- **Proposition 3.1 (`\label{pro:3.1}`, L515–521).** Let `R = (d | g, f)` over `ℝ` satisfy
`f(0) = 0` and `0 ≤ d(0)`, and suppose `R.ltMul J = shiftRowMatrix R` where
`J = quasiRiordanProductionMatrix w z a`. If `J` is totally nonnegative, then both
`(d | g, f)` and `(g, f)` are totally nonnegative. -/
theorem isTotallyNonneg_almostRiordan_and_riordan_of_productionMatrix
    {d g f : ℝ⟦X⟧} (hf : PowerSeries.constantCoeff f = 0)
    (hd0 : 0 ≤ PowerSeries.constantCoeff d) {w z a : ℕ → ℝ}
    (hprod : (almostRiordanMatrix d g f).ltMul (quasiRiordanProductionMatrix w z a) =
      shiftRowMatrix (almostRiordanMatrix d g f))
    (hJ : (quasiRiordanProductionMatrix w z a).IsTotallyNonneg) :
    (almostRiordanMatrix d g f).IsTotallyNonneg ∧ (riordanMatrix g f).IsTotallyNonneg := by
  let R := almostRiordanMatrix d g f
  let J := quasiRiordanProductionMatrix w z a
  have hJrect : J.IsTotallyNonnegRect := hJ
  have hz0 : 0 ≤ z 0 := by simpa [J] using hJrect.entry_nonneg 0 1
  have ha0 : 0 ≤ a 0 := by simpa [J] using hJrect.entry_nonneg 1 2
  have hdiag : ∀ n : ℕ, 0 ≤ R n n := by
    intro n
    induction n with
    | zero => simpa [R] using hd0
    | succ m ih =>
      have hstep := congrArg (fun M : Matrix ℕ ℕ ℝ ↦ M m (m + 1)) hprod
      rw [shiftRowMatrix_apply] at hstep
      change 0 ≤ almostRiordanMatrix d g f (m + 1) (m + 1)
      rw [← hstep, Matrix.ltMul_apply]
      cases m with
      | zero =>
        rw [Finset.sum_range_one]
        have hJ01 : J 0 1 = z 0 := by simp [J]
        exact mul_nonneg ih (by simpa [J, hJ01] using hz0)
      | succ s =>
        rw [Finset.sum_eq_single (s + 1)]
        · have hJss : quasiRiordanProductionMatrix w z a (s + 1) (s + 2) = a 0 := by simp
          rw [hJss]
          exact mul_nonneg ih ha0
        · intro j hj hne
          have hlt : j < s + 1 := by
            have := Finset.mem_range.mp hj
            omega
          have hJ0 : quasiRiordanProductionMatrix w z a j (s + 2) = 0 := by
            rw [quasiRiordanProductionMatrix_apply_add_two]
            exact ite_eq_right (by omega)
          rw [hJ0, mul_zero]
        · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
  have hR : R.IsTotallyNonneg := by
    rw [Matrix.isTotallyNonneg_iff_forall_leadPrincipal]
    intro n
    induction n with
    | zero =>
      intro k rows cols hr hc
      cases k with
      | zero => simp [zero_le_one]
      | succ r =>
        cases r with
        | zero =>
          rw [Matrix.det_fin_one]
          have hr0 : rows 0 = 0 := Fin.ext (by have := (rows 0).2; omega)
          have hc0 : cols 0 = 0 := Fin.ext (by have := (cols 0).2; omega)
          simpa [Matrix.leadPrincipal_apply, hr0, hc0] using hdiag 0
        | succ r' =>
          exfalso
          have h01 : rows (⟨0, by omega⟩ : Fin (r' + 2)) < rows ⟨1, by omega⟩ :=
            hr (Fin.lt_def.mpr (show 0 < 1 by omega))
          have h0 := (rows ⟨0, by omega⟩).2
          have h1 := (rows ⟨1, by omega⟩).2
          omega
    | succ m ih =>
      have hJm : (J.leadPrincipal m).IsTotallyNonneg :=
        (Matrix.isTotallyNonneg_iff_forall_leadPrincipal J).mp hJ m
      have hshift : (shiftRowMatrix R).leadPrincipal m = R.leadPrincipal m * J.leadPrincipal m := by
        rw [← (isLowerTriangular_almostRiordanMatrix d g hf).leadPrincipal_ltMul m, hprod]
      have hB : ((shiftRowMatrix R).leadPrincipal m).IsTotallyNonnegRect := by
        rw [Matrix.isTotallyNonnegRect_iff_isTotallyNonneg, hshift]
        exact ih.mul hJm
      have hcol := Matrix.IsTotallyNonneg.appendBottomCol hB (hdiag (m + 1))
      have hfull := isTotallyNonneg_prependNonnegRow hcol hd0
      convert hfull using 1
      ext i j
      rw [Matrix.leadPrincipal_apply, Matrix.of_apply]
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj; simp [R]
        · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_of_ne hj)
          simp [R, hj, hj']
      · rw [dite_eq_right_of_eq_false (eq_false hi), Matrix.of_apply]
        have hi_pos : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hi)
        by_cases hj_lt : j.1 < m + 1
        · rw [dite_eq_left_of_eq_true (eq_true hj_lt), Matrix.leadPrincipal_apply,
            shiftRowMatrix_apply, Fin.val_pred]
          congr 1; omega
        · rw [dite_eq_right_of_eq_false (eq_false hj_lt), Fin.val_pred]
          have hj_eq : j.1 = m + 1 := by have := j.2; omega
          by_cases hi_last : i.1 - 1 = m
          · have hi_eq : i.1 = m + 1 := by omega
            rw [ite_eq_left hi_last, hi_eq, hj_eq]
          · rw [ite_eq_right hi_last]
            exact almostRiordanMatrix_eq_zero_of_lt d g hf (by have := i.2; omega)
  exact ⟨hR, isTotallyNonneg_riordan_of_almostRiordan hR⟩

/-- Proper `AlmostRiordanArray ℝ` form of **Proposition 3.1**: if `0 ≤ d(0)` and
the canonical `(A, Z, W)` production matrix of `M` is totally nonnegative, then both `M.toMatrix`
and `M.toRiordanArray.toMatrix` are totally nonnegative. -/
theorem isTotallyNonneg_almostRiordanArray_of_productionMatrix (M : AlmostRiordanArray ℝ)
    (hd0 : 0 ≤ PowerSeries.constantCoeff M.d)
    (hJ : (quasiRiordanProductionMatrix M.wSeq M.zSeq M.aSeq).IsTotallyNonneg) :
    M.toMatrix.IsTotallyNonneg ∧ M.toRiordanArray.toMatrix.IsTotallyNonneg := by
  have hprod := M.toMatrix_ltMul_productionMatrix
  rw [M.toMatrix_def] at hprod ⊢
  obtain ⟨hR, hgf⟩ := isTotallyNonneg_almostRiordan_and_riordan_of_productionMatrix
    M.constantCoeff_f hd0 hprod hJ
  rw [← riordanMatrix_eq_toMatrix, M.toRiordanArray_g, M.toRiordanArray_f]
  exact ⟨hR, hgf⟩

/-! ### 2. Subsection 3.2: Tridiagonal Production Matrix and Contiguous Principal Minors -/

/-- Three-term sequence `c₀, c₁, c₂, 0, 0, …` (`ℕ → R`). -/
def threeTermSeq {R : Type*} [Zero R] (c₀ c₁ c₂ : R) : ℕ → R
  | 0 => c₀
  | 1 => c₁
  | 2 => c₂
  | _ + 3 => 0

@[simp, grind =]
theorem threeTermSeq_zero {R : Type*} [Zero R] (c₀ c₁ c₂ : R) :
    threeTermSeq c₀ c₁ c₂ 0 = c₀ := by
  rfl

@[simp, grind =]
theorem threeTermSeq_one {R : Type*} [Zero R] (c₀ c₁ c₂ : R) :
    threeTermSeq c₀ c₁ c₂ 1 = c₁ := by
  rfl

@[simp, grind =]
theorem threeTermSeq_two {R : Type*} [Zero R] (c₀ c₁ c₂ : R) :
    threeTermSeq c₀ c₁ c₂ 2 = c₂ := by
  rfl

@[simp, grind =]
theorem threeTermSeq_add_three {R : Type*} [Zero R] (c₀ c₁ c₂ : R) (n : ℕ) :
    threeTermSeq c₀ c₁ c₂ (n + 3) = 0 := by
  rfl

/-- The tridiagonal almost-Riordan production matrix `J` (`Section 3.2, L540–548`) with
`W = w₀ + w₁ t`, `Z = z₀ + z₁ t + z₂ t^2`, and `A = a₀ + a₁ t + a₂ t^2`. -/
def tridiagProductionMatrix {R : Type*} [Zero R] (a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ : R) :
    Matrix ℕ ℕ R :=
  quasiRiordanProductionMatrix (twoTermSeq w₀ w₁) (threeTermSeq z₀ z₁ z₂) (threeTermSeq a₀ a₁ a₂)

theorem tridiagProductionMatrix_def {R : Type*} [Zero R] (a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ : R) :
    tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ =
      quasiRiordanProductionMatrix (twoTermSeq w₀ w₁) (threeTermSeq z₀ z₁ z₂)
        (threeTermSeq a₀ a₁ a₂) := by
  rfl

/-- Every `tridiagProductionMatrix` is an infinite tridiagonal (`Jacobi`) matrix. -/
theorem isInfTridiagonal_tridiagProductionMatrix {R : Type*} [Zero R]
    (a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ : R) :
    (tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁).IsInfTridiagonal := by
  rw [Matrix.isInfTridiagonal_iff]
  intro i j hij
  rcases j with _ | _ | k
  · rcases hij with hij | hij
    · omega
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
      simp [tridiagProductionMatrix]
  · rcases hij with hij | hij
    · omega
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 3 := ⟨i - 3, by omega⟩
      simp [tridiagProductionMatrix]
  · rw [tridiagProductionMatrix_def, quasiRiordanProductionMatrix_apply_add_two]
    rcases hij with hij | hij
    · exact ite_eq_right (by omega)
    · rw [ite_eq_left (by omega)]
      obtain ⟨m, hm⟩ : ∃ m, i - (k + 1) = m + 3 := ⟨i - (k + 1) - 3, by omega⟩
      rw [hm]
      rfl

/-- Every contiguous principal submatrix of `tridiagProductionMatrix` starting at row/column
`i₀ ≥ 2` equals the Toeplitz tridiagonal matrix `Matrix.tridiagonalToeplitz a₂ a₁ a₀ k`. -/
theorem tridiagProductionMatrix_contiguousPrincipal_ge_two {R : Type*} [Zero R]
    (a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ : R) {i₀ : ℕ} (hi₀ : 2 ≤ i₀) (k : ℕ) :
    (tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁).infContiguousPrincipalSubmatrix i₀ k =
      Matrix.tridiagonalToeplitz a₂ a₁ a₀ k := by
  obtain ⟨s, rfl⟩ : ∃ s, i₀ = s + 2 := ⟨i₀ - 2, by omega⟩
  ext a b
  rw [Matrix.infContiguousPrincipalSubmatrix_apply, Matrix.tridiagonalToeplitz_apply]
  have hcol : s + 2 + b.1 = (s + b.1) + 2 := by omega
  rw [hcol, tridiagProductionMatrix_def, quasiRiordanProductionMatrix_apply_add_two]
  by_cases hle : s + b.1 + 1 ≤ s + 2 + a.1
  · rw [ite_eq_left hle]
    by_cases hdiag : a.1 = b.1
    · have hdiff : s + 2 + a.1 - (s + b.1 + 1) = 1 := by omega
      rw [hdiff]
      simp [hdiag]
    · by_cases hsup : a.1 + 1 = b.1
      · have hdiff : s + 2 + a.1 - (s + b.1 + 1) = 0 := by omega
        rw [hdiff]
        simp [hdiag, hsup]
      · by_cases hsub : a.1 = b.1 + 1
        · have hnsup : a.1 + 1 ≠ b.1 := by omega
          have hdiff : s + 2 + a.1 - (s + b.1 + 1) = 2 := by omega
          rw [hdiff, ite_eq_right hdiag, ite_eq_right hnsup, ite_eq_left hsub]
          rfl
        · have hnsup : a.1 + 1 ≠ b.1 := by omega
          obtain ⟨m, hm⟩ : ∃ m, s + 2 + a.1 - (s + b.1 + 1) = m + 3 :=
            ⟨s + 2 + a.1 - (s + b.1 + 1) - 3, by omega⟩
          rw [hm]
          simp [hdiag, hnsup, hsub]
  · have h1 : a.1 ≠ b.1 := by omega
    have h2 : a.1 + 1 ≠ b.1 := by omega
    have h3 : a.1 ≠ b.1 + 1 := by omega
    simp [hle, h1, h2, h3]

/-- Shifted row-`1` contiguous principal minor formulas of `tridiagProductionMatrix`:
for `k = 1` the minor is `z₁`, and for `k = m + 2` (`m ≥ 0`) it equals
`z₁ * det(T_{m + 1}) - z₂ * a₀ * det(T_m)`. -/
theorem det_tridiagProductionMatrix_row_one {R : Type*} [CommRing R]
    (a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ : R) :
    let J := tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
    (J.infContiguousPrincipalSubmatrix 1 1).det = z₁ ∧
    ∀ m : ℕ,
      (J.infContiguousPrincipalSubmatrix 1 (m + 2)).det =
        z₁ * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ (m + 1)).det -
          z₂ * a₀ * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ m).det := by
  let J := tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
  refine ⟨by rw [Matrix.det_fin_one]; simp [tridiagProductionMatrix], fun m ↦ ?_⟩
  let S := J.infContiguousPrincipalSubmatrix 1 (m + 2)
  change S.det = _
  rw [Matrix.det_succ_column_zero S]
  have hsum : ∑ i : Fin (m + 2),
        (-1 : R) ^ (i : ℕ) * S i 0 * (S.submatrix i.succAbove Fin.succ).det =
      (-1 : R) ^ (0 : ℕ) * S 0 0 * (S.submatrix (0 : Fin (m + 2)).succAbove Fin.succ).det +
      (-1 : R) ^ (1 : ℕ) * S 1 0 * (S.submatrix (1 : Fin (m + 2)).succAbove Fin.succ).det := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero]
    · simp
    · intro x _
      have hSx : S x.succ.succ 0 = 0 := by
        dsimp only [S]
        rw [Matrix.infContiguousPrincipalSubmatrix_apply]
        have hidx : 1 + (x.succ.succ : ℕ) = x.1 + 3 := by simp [Fin.val_succ]; omega
        rw [hidx]
        simp [J, tridiagProductionMatrix]
      rw [hSx, mul_zero, zero_mul]
  rw [hsum]
  have hS00 : S 0 0 = z₁ := by simp [S, J, tridiagProductionMatrix]
  have hS10 : S 1 0 = z₂ := by simp [S, J, tridiagProductionMatrix]
  have hM0 : S.submatrix (0 : Fin (m + 2)).succAbove Fin.succ =
      Matrix.tridiagonalToeplitz a₂ a₁ a₀ (m + 1) := by
    rw [← tridiagProductionMatrix_contiguousPrincipal_ge_two a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
      (i₀ := 2) (by omega) (m + 1)]
    ext a b
    dsimp only [S, J]
    simp only [Matrix.submatrix_apply, Matrix.infContiguousPrincipalSubmatrix_apply,
      Fin.zero_succAbove, Fin.val_succ]
    congr 1 <;> omega
  have hM1 : (S.submatrix (1 : Fin (m + 2)).succAbove Fin.succ).det =
      a₀ * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ m).det := by
    let M₁ := S.submatrix (1 : Fin (m + 2)).succAbove Fin.succ
    rw [Matrix.det_succ_row_zero M₁, Finset.sum_eq_single 0]
    · have hM100 : M₁ 0 0 = a₀ := by
        dsimp only [M₁, S, J]
        simp [tridiagProductionMatrix]
      have hsub : M₁.submatrix Fin.succ ((0 : Fin (m + 1)).succAbove) =
          Matrix.tridiagonalToeplitz a₂ a₁ a₀ m := by
        rw [← tridiagProductionMatrix_contiguousPrincipal_ge_two a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
          (i₀ := 3) (by omega) m]
        ext a b
        have hrow : ((1 : Fin (m + 2)).succAbove a.succ).1 = a.1 + 2 := by
          simp [Fin.succAbove, Fin.lt_def]
        dsimp only [M₁, S, J]
        simp only [Matrix.submatrix_apply, Matrix.infContiguousPrincipalSubmatrix_apply,
          Fin.zero_succAbove, Fin.val_succ, hrow]
        congr 1 <;> omega
      rw [Fin.val_zero, pow_zero, one_mul, hM100, hsub]
    · intro j _ hj
      have hMj : M₁ 0 j = 0 := by
        have hj_pos : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hj)
        have hs0 : ((1 : Fin (m + 2)).succAbove 0).1 = 0 := by simp
        dsimp only [M₁, S, J]
        simp only [Matrix.submatrix_apply, Matrix.infContiguousPrincipalSubmatrix_apply,
          hs0, add_zero, Fin.val_succ]
        have hcol : 1 + (j.1 + 1) = j.1 + 2 := by omega
        rw [hcol, tridiagProductionMatrix_def, quasiRiordanProductionMatrix_apply_add_two]
        exact ite_eq_right (by omega)
      rw [hMj, mul_zero, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
  rw [hS00, hS10, hM0, hM1]
  ring

/-- **Leading Principal Minor Formulas (`Eq. (eq:det(J_n))`, L553–558).** For
`J = tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁` and
`J_n = J.infContiguousPrincipalSubmatrix 0 n`:
- `det(J_1) = w₀`,
- `det(J_2) = w₀ z₁ - z₀ w₁`,
- `det(J_3) = w₀ z₁ a₁ - w₀ z₂ a₀ - w₁ z₀ a₁`, and
- for all `m : ℕ` (`n = m + 3 ≥ 3`),
  `det(J_{m + 3}) = (w₀ z₁ - w₁ z₀) det(T_{m + 1}) - w₀ z₂ a₀ det(T_m)`. -/
theorem det_tridiagProductionMatrix_leading {R : Type*} [CommRing R]
    (a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ : R) :
    let J := tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
    (J.infContiguousPrincipalSubmatrix 0 1).det = w₀ ∧
    (J.infContiguousPrincipalSubmatrix 0 2).det = w₀ * z₁ - z₀ * w₁ ∧
    (J.infContiguousPrincipalSubmatrix 0 3).det =
      w₀ * z₁ * a₁ - w₀ * z₂ * a₀ - w₁ * z₀ * a₁ ∧
    ∀ m : ℕ,
      (J.infContiguousPrincipalSubmatrix 0 (m + 3)).det =
        (w₀ * z₁ - w₁ * z₀) * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ (m + 1)).det -
          w₀ * z₂ * a₀ * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ m).det := by
  let J := tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
  have h1 : (J.infContiguousPrincipalSubmatrix 0 1).det = w₀ := by
    rw [Matrix.det_fin_one]; simp [J, tridiagProductionMatrix]
  have h2 : (J.infContiguousPrincipalSubmatrix 0 2).det = w₀ * z₁ - z₀ * w₁ := by
    rw [Matrix.det_fin_two]; simp [J, tridiagProductionMatrix]
  have hgen : ∀ m : ℕ,
      (J.infContiguousPrincipalSubmatrix 0 (m + 3)).det =
        (w₀ * z₁ - w₁ * z₀) * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ (m + 1)).det -
          w₀ * z₂ * a₀ * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ m).det := by
    intro m
    let S := J.infContiguousPrincipalSubmatrix 0 (m + 3)
    change S.det = _
    rw [Matrix.det_succ_row_zero S]
    have hsum : ∑ j : Fin (m + 3),
          (-1 : R) ^ (j : ℕ) * S 0 j * (S.submatrix Fin.succ j.succAbove).det =
        (-1 : R) ^ (0 : ℕ) * S 0 0 * (S.submatrix Fin.succ (0 : Fin (m + 3)).succAbove).det +
        (-1 : R) ^ (1 : ℕ) * S 0 1 * (S.submatrix Fin.succ (1 : Fin (m + 3)).succAbove).det := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero]
      · simp
      · intro x _
        have hSx : S 0 x.succ.succ = 0 := by
          dsimp only [S]
          rw [Matrix.infContiguousPrincipalSubmatrix_apply]
          simp [Fin.val_succ, J, tridiagProductionMatrix]
        rw [hSx, mul_zero, zero_mul]
    rw [hsum]
    have hS00 : S 0 0 = w₀ := by simp [S, J, tridiagProductionMatrix]
    have hS01 : S 0 1 = z₀ := by simp [S, J, tridiagProductionMatrix]
    have hM0 : (S.submatrix Fin.succ (0 : Fin (m + 3)).succAbove).det =
        z₁ * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ (m + 1)).det -
          z₂ * a₀ * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ m).det := by
      have heq : S.submatrix Fin.succ (0 : Fin (m + 3)).succAbove =
          J.infContiguousPrincipalSubmatrix 1 (m + 2) := by
        ext a b
        dsimp only [S]
        simp only [Matrix.submatrix_apply, Matrix.infContiguousPrincipalSubmatrix_apply,
          Fin.zero_succAbove, Fin.val_succ]
        congr 1 <;> omega
      rw [heq]
      exact (det_tridiagProductionMatrix_row_one a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁).2 m
    have hM1 : (S.submatrix Fin.succ (1 : Fin (m + 3)).succAbove).det =
        w₁ * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ (m + 1)).det := by
      let M₁ := S.submatrix Fin.succ (1 : Fin (m + 3)).succAbove
      rw [Matrix.det_succ_column_zero M₁, Finset.sum_eq_single 0]
      · have hM100 : M₁ 0 0 = w₁ := by simp [M₁, S, J, tridiagProductionMatrix]
        have hsub : M₁.submatrix ((0 : Fin (m + 2)).succAbove) Fin.succ =
            Matrix.tridiagonalToeplitz a₂ a₁ a₀ (m + 1) := by
          rw [← tridiagProductionMatrix_contiguousPrincipal_ge_two a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
            (i₀ := 2) (by omega) (m + 1)]
          ext a b
          have hcol : ((1 : Fin (m + 3)).succAbove b.succ).1 = b.1 + 2 := by
            simp [Fin.succAbove, Fin.lt_def]
          dsimp only [M₁, S, J]
          simp only [Matrix.submatrix_apply, Matrix.infContiguousPrincipalSubmatrix_apply,
            Fin.zero_succAbove, Fin.val_succ, hcol]
          congr 1 <;> omega
        rw [Fin.val_zero, pow_zero, one_mul, hM100, hsub]
      · intro i _ hi
        have hMi : M₁ i 0 = 0 := by
          have hi_pos : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hi)
          obtain ⟨u, hu⟩ : ∃ u, i.1 + 1 = u + 2 := ⟨i.1 - 1, by omega⟩
          have h0 : ((1 : Fin (m + 3)).succAbove 0).1 = 0 := by simp
          dsimp only [M₁, S]
          simp only [Matrix.submatrix_apply, Matrix.infContiguousPrincipalSubmatrix_apply,
            Fin.val_succ, zero_add, h0]
          rw [hu]
          simp [J, tridiagProductionMatrix]
        rw [hMi, mul_zero, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
    rw [hS00, hS01, hM0, hM1]
    ring
  have h3 : (J.infContiguousPrincipalSubmatrix 0 3).det =
      w₀ * z₁ * a₁ - w₀ * z₂ * a₀ - w₁ * z₀ * a₁ := by
    rw [hgen 0, Matrix.det_tridiagonalToeplitz_one, Matrix.det_tridiagonalToeplitz_zero]
    ring
  exact ⟨h1, h2, h3, hgen⟩

/-- **Toeplitz Determinant Recurrence and Closed Forms (`Eq. (eq:det(T_n))`, L577–592).** -/
theorem det_tridiagonalToeplitz_closed_forms (a₀ a₁ a₂ : ℝ) (n : ℕ) :
    (Matrix.tridiagonalToeplitz a₂ a₁ a₀ (n + 2)).det =
      a₁ * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ (n + 1)).det -
        a₀ * a₂ * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ n).det ∧
    (0 < a₁ ^ 2 - 4 * a₀ * a₂ →
      (Matrix.tridiagonalToeplitz a₂ a₁ a₀ n).det =
        (((a₁ + Real.sqrt (a₁ ^ 2 - 4 * a₀ * a₂)) / 2) ^ (n + 1) -
          ((a₁ - Real.sqrt (a₁ ^ 2 - 4 * a₀ * a₂)) / 2) ^ (n + 1)) /
          Real.sqrt (a₁ ^ 2 - 4 * a₀ * a₂)) ∧
    (a₁ ^ 2 - 4 * a₀ * a₂ = 0 →
      (Matrix.tridiagonalToeplitz a₂ a₁ a₀ n).det = (n + 1 : ℝ) * (a₁ / 2) ^ n) := by
  refine ⟨?_, fun hpos ↦ ?_, fun hzero ↦ ?_⟩
  · rw [Matrix.det_tridiagonalToeplitz_add_two]
    ring
  · let s := Real.sqrt (a₁ ^ 2 - 4 * a₀ * a₂)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs_sq : s ^ 2 = a₁ ^ 2 - 4 * a₀ * a₂ := Real.sq_sqrt hpos.le
    let r₁ := (a₁ + s) / 2
    let r₂ := (a₁ - s) / 2
    have hsum : r₁ + r₂ = a₁ := by dsimp [r₁, r₂]; ring
    have hprod : r₁ * r₂ = a₂ * a₀ := by dsimp [r₁, r₂]; nlinarith [hs_sq]
    have hdiff : r₁ - r₂ = s := by dsimp [r₁, r₂]; ring
    have hmul := Matrix.sub_mul_det_tridiagonalToeplitz_eq_pow_sub_pow hsum hprod n
    rw [hdiff, mul_comm] at hmul
    exact eq_div_of_mul_eq hs_pos.ne' hmul
  · exact Matrix.det_tridiagonalToeplitz_of_double_root (r := a₁ / 2) (by ring) (by linarith) n

/-! ### 3. Generating-Series Reconstruction (`Eqs. (0+1)–(0+4)`, L701–710) -/

/-- Formal square-root radical `√(1 - 2 a₁ t + (a₁^2 - 4 a₀ a₂) t^2)` in `ℝ⟦X⟧`. -/
noncomputable def tridiagReconstructSqrt (a₀ a₁ a₂ : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.posSqrt
    (1 - PowerSeries.C (2 * a₁) * PowerSeries.X +
      PowerSeries.C (a₁ ^ 2 - 4 * a₀ * a₂) * PowerSeries.X ^ 2)

theorem tridiagReconstructSqrt_sq (a₀ a₁ a₂ : ℝ) :
    tridiagReconstructSqrt a₀ a₁ a₂ ^ 2 =
      1 - PowerSeries.C (2 * a₁) * PowerSeries.X +
        PowerSeries.C (a₁ ^ 2 - 4 * a₀ * a₂) * PowerSeries.X ^ 2 := by
  apply PowerSeries.posSqrt_sq
  simp [map_mul]

/-- Reconstructed multiplier series
`f(t) = 2 a₀ t / (1 - a₁ t + √(1 - 2 a₁ t + (a₁^2 - 4 a₀ a₂) t^2))`
(`Eq. (0+3)` rationalized so that `a₂ = 0` is also uniformly handled). -/
noncomputable def tridiagReconstructF (a₀ a₁ a₂ : ℝ) : ℝ⟦X⟧ :=
  let U := 1 - PowerSeries.C a₁ * PowerSeries.X + tridiagReconstructSqrt a₀ a₁ a₂
  PowerSeries.C (2 * a₀) * PowerSeries.X * PowerSeries.invOfUnit U (Units.mk0 2 two_ne_zero)

/-- Reconstructed denominator `F(t) = 1 - (w₀ + z₁) t + (w₀ z₁ - w₁ z₀) t^2 - z₂(1 - w₀ t) t f(t)`
(`Eq. (0+4)`, L709). -/
noncomputable def tridiagReconstructDenom (a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ : ℝ) : ℝ⟦X⟧ :=
  1 - PowerSeries.C (w₀ + z₁) * PowerSeries.X +
    PowerSeries.C (w₀ * z₁ - w₁ * z₀) * PowerSeries.X ^ 2 -
    PowerSeries.C z₂ * (1 - PowerSeries.C w₀ * PowerSeries.X) * PowerSeries.X *
      tridiagReconstructF a₀ a₁ a₂

/-- Reconstructed column-`0` series `d(t) = d₀ (1 - z₁ t - z₂ t f(t)) / F(t)` (`Eq. (0+1)`). -/
noncomputable def tridiagReconstructD (a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ d₀ : ℝ) : ℝ⟦X⟧ :=
  let F := tridiagReconstructDenom a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
  let f := tridiagReconstructF a₀ a₁ a₂
  PowerSeries.C d₀ * (1 - PowerSeries.C z₁ * PowerSeries.X - PowerSeries.C z₂ * PowerSeries.X * f) *
    PowerSeries.invOfUnit F 1

/-- Reconstructed Riordan `g`-series `g(t) = d₀ z₀ / F(t)` (`Eq. (0+2)`, L703). -/
noncomputable def tridiagReconstructG (a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ d₀ : ℝ) : ℝ⟦X⟧ :=
  let F := tridiagReconstructDenom a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
  PowerSeries.C (d₀ * z₀) * PowerSeries.invOfUnit F 1

theorem tridiagReconstructDenom_def (a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ : ℝ) :
    tridiagReconstructDenom a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ =
      1 - PowerSeries.C (w₀ + z₁) * PowerSeries.X +
        PowerSeries.C (w₀ * z₁ - w₁ * z₀) * PowerSeries.X ^ 2 -
        PowerSeries.C z₂ * (1 - PowerSeries.C w₀ * PowerSeries.X) * PowerSeries.X *
          tridiagReconstructF a₀ a₁ a₂ := by
  rfl

/-- Algebraic identities (`Eqs. (0+1)–(0+4)`) satisfied by the reconstructed generating series
`d(t)`, `g(t)`, `f(t)`, and `F(t)`. -/
theorem tridiagReconstruct_formulas (a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ d₀ : ℝ) :
    let f := tridiagReconstructF a₀ a₁ a₂
    let F := tridiagReconstructDenom a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
    let d := tridiagReconstructD a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ d₀
    let g := tridiagReconstructG a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ d₀
    PowerSeries.constantCoeff f = 0 ∧
    PowerSeries.coeff 1 f = a₀ ∧
    PowerSeries.C (2 * a₂) * PowerSeries.X * f =
      1 - PowerSeries.C a₁ * PowerSeries.X - tridiagReconstructSqrt a₀ a₁ a₂ ∧
    PowerSeries.X * (PowerSeries.C a₀ + PowerSeries.C a₁ * f + PowerSeries.C a₂ * f ^ 2) = f ∧
    PowerSeries.constantCoeff F = 1 ∧
    d * F = PowerSeries.C d₀ *
      (1 - PowerSeries.C z₁ * PowerSeries.X - PowerSeries.C z₂ * PowerSeries.X * f) ∧
    g * F = PowerSeries.C (d₀ * z₀) ∧
    PowerSeries.constantCoeff d = d₀ ∧
    PowerSeries.constantCoeff g = d₀ * z₀ := by
  let S := tridiagReconstructSqrt a₀ a₁ a₂
  let U := 1 - PowerSeries.C a₁ * PowerSeries.X + S
  let u₂ : ℝˣ := Units.mk0 2 two_ne_zero
  have hS0 : PowerSeries.constantCoeff S = 1 := PowerSeries.constantCoeff_posSqrt _
  have hU0 : PowerSeries.constantCoeff U = ↑u₂ := by
    dsimp [U, u₂]
    rw [map_add, map_sub, map_one, map_mul, PowerSeries.constantCoeff_X, mul_zero, sub_zero, hS0]
    norm_num
  have hUinv : PowerSeries.invOfUnit U u₂ * U = 1 := PowerSeries.invOfUnit_mul U u₂ hU0
  let f := tridiagReconstructF a₀ a₁ a₂
  have hf_mul_U : f * U = PowerSeries.C (2 * a₀) * PowerSeries.X := by
    dsimp [f, tridiagReconstructF]
    rw [mul_assoc, hUinv, mul_one]
  have hf0 : PowerSeries.constantCoeff f = 0 := by
    dsimp [f, tridiagReconstructF]
    simp [map_mul]
  have hf1 : PowerSeries.coeff 1 f = a₀ := by
    have h1 := congrArg (PowerSeries.coeff 1) hf_mul_U
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one] at h1
    simp only [Nat.sub_zero, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0,
      zero_mul, zero_add, hU0] at h1
    have h1' : PowerSeries.coeff 1 f * 2 = 2 * a₀ := by
      simpa [u₂, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X] using h1
    linarith
  have hrad_U : (PowerSeries.C (2 * a₂) * PowerSeries.X * f) * U =
      (1 - PowerSeries.C a₁ * PowerSeries.X - S) * U := by
    calc
      (PowerSeries.C (2 * a₂) * PowerSeries.X * f) * U =
          PowerSeries.C (2 * a₂) * PowerSeries.X * (f * U) := by ring
      _ = PowerSeries.C (4 * a₀ * a₂) * PowerSeries.X ^ 2 := by
        rw [hf_mul_U, show PowerSeries.C (2 * a₂) * PowerSeries.X *
            (PowerSeries.C (2 * a₀) * PowerSeries.X) =
            (PowerSeries.C (2 * a₂) * PowerSeries.C (2 * a₀)) * PowerSeries.X ^ 2 by ring,
          ← map_mul, show (2 * a₂) * (2 * a₀) = 4 * a₀ * a₂ by ring]
      _ = (1 - PowerSeries.C a₁ * PowerSeries.X) ^ 2 - S ^ 2 := by
        dsimp [S]
        rw [tridiagReconstructSqrt_sq]
        simp only [map_sub, map_mul, map_pow, map_ofNat]
        ring
      _ = (1 - PowerSeries.C a₁ * PowerSeries.X - S) * U := by
        dsimp [U]
        ring
  have hrad : PowerSeries.C (2 * a₂) * PowerSeries.X * f =
      1 - PowerSeries.C a₁ * PowerSeries.X - S := by
    calc
      PowerSeries.C (2 * a₂) * PowerSeries.X * f =
          ((PowerSeries.C (2 * a₂) * PowerSeries.X * f) * U) * PowerSeries.invOfUnit U u₂ := by
        rw [mul_assoc _ U, mul_comm U, hUinv, mul_one]
      _ = ((1 - PowerSeries.C a₁ * PowerSeries.X - S) * U) * PowerSeries.invOfUnit U u₂ := by
        rw [hrad_U]
      _ = 1 - PowerSeries.C a₁ * PowerSeries.X - S := by
        rw [mul_assoc _ U, mul_comm U, hUinv, mul_one]
  have hf_quad :
      PowerSeries.X * (PowerSeries.C a₀ + PowerSeries.C a₁ * f + PowerSeries.C a₂ * f ^ 2) = f := by
    have hS_eq : S = 1 - PowerSeries.C a₁ * PowerSeries.X -
        PowerSeries.C (2 * a₂) * PowerSeries.X * f := by
      calc
        S = 1 - PowerSeries.C a₁ * PowerSeries.X -
            (1 - PowerSeries.C a₁ * PowerSeries.X - S) := by ring
        _ = 1 - PowerSeries.C a₁ * PowerSeries.X -
            PowerSeries.C (2 * a₂) * PowerSeries.X * f := by rw [← hrad]
    have h2 : f * U = 2 * f -
        2 * PowerSeries.X * (PowerSeries.C a₁ * f + PowerSeries.C a₂ * f ^ 2) := by
      dsimp [U]
      rw [hS_eq]
      simp only [map_mul, map_ofNat]
      ring
    have h3 : PowerSeries.C (2 : ℝ) * (f - PowerSeries.X *
        (PowerSeries.C a₀ + PowerSeries.C a₁ * f + PowerSeries.C a₂ * f ^ 2)) = 0 := by
      have heq := hf_mul_U
      rw [h2] at heq
      simp only [map_mul, map_ofNat] at heq ⊢
      calc
        2 * (f - PowerSeries.X *
            (PowerSeries.C a₀ + PowerSeries.C a₁ * f + PowerSeries.C a₂ * f ^ 2)) =
          (2 * f - 2 * PowerSeries.X * (PowerSeries.C a₁ * f + PowerSeries.C a₂ * f ^ 2)) -
            2 * PowerSeries.C a₀ * PowerSeries.X := by ring
        _ = 2 * PowerSeries.C a₀ * PowerSeries.X - 2 * PowerSeries.C a₀ * PowerSeries.X := by
          rw [heq]
        _ = 0 := sub_self _
    have h4 := congrArg (fun φ : ℝ⟦X⟧ ↦ PowerSeries.C ((2 : ℝ)⁻¹) * φ) h3
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), map_one, one_mul,
      mul_zero] at h4
    exact (sub_eq_zero.mp h4).symm
  let F := tridiagReconstructDenom a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
  have hF0 : PowerSeries.constantCoeff F = ↑(1 : ℝˣ) := by
    dsimp [F, tridiagReconstructDenom]
    simp [map_mul]
  have hFinv : F * PowerSeries.invOfUnit F 1 = 1 := by
    rw [mul_comm]
    exact PowerSeries.invOfUnit_mul F 1 hF0
  let d := tridiagReconstructD a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ d₀
  let g := tridiagReconstructG a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ d₀
  have hdF : d * F = PowerSeries.C d₀ *
      (1 - PowerSeries.C z₁ * PowerSeries.X - PowerSeries.C z₂ * PowerSeries.X * f) := by
    dsimp [d, tridiagReconstructD]
    rw [mul_assoc, mul_comm (PowerSeries.invOfUnit F 1) F, hFinv, mul_one]
  have hgF : g * F = PowerSeries.C (d₀ * z₀) := by
    dsimp [g, tridiagReconstructG]
    rw [mul_assoc, mul_comm (PowerSeries.invOfUnit F 1) F, hFinv, mul_one]
  have hd0 : PowerSeries.constantCoeff d = d₀ := by
    have hc := congrArg PowerSeries.constantCoeff hdF
    rw [map_mul, show PowerSeries.constantCoeff F = 1 from hF0, mul_one] at hc
    simpa [map_mul, hf0] using hc
  have hg0 : PowerSeries.constantCoeff g = d₀ * z₀ := by
    have hc := congrArg PowerSeries.constantCoeff hgF
    rw [map_mul, show PowerSeries.constantCoeff F = 1 from hF0, mul_one,
      PowerSeries.constantCoeff_C] at hc
    exact hc
  exact ⟨hf0, hf1, hrad, hf_quad, hF0, hdF, hgF, hd0, hg0⟩

/-- Constant-series substitution `(C c).subst f = C c` whenever `HasSubst f`. -/
theorem subst_C_of_hasSubst {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hs : PowerSeries.HasSubst f) (c : R) :
    (PowerSeries.C c).subst f = PowerSeries.C c := by
  have h1 : PowerSeries.C c = c • (1 : R⟦X⟧) := by
    ext n; cases n <;> simp [PowerSeries.coeff_C, PowerSeries.coeff_one]
  rw [h1, ← PowerSeries.coe_substAlgHom hs, map_smul, map_one]

/-- **Production-Matrix Verification for Reconstructed Series (`Eqs. (0+1)–(0+4)`).** For all
real parameters `a₀, a₁, a₂, z₀, z₁, z₂, w₀, w₁, d₀`, the reconstructed almost-Riordan matrix
`(d | g, f)` satisfies `(d | g, f).ltMul J = shiftRowMatrix (d | g, f)` with
`J = tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁`. -/
theorem tridiagReconstruct_ltMul_productionMatrix (a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ d₀ : ℝ) :
    let d := tridiagReconstructD a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ d₀
    let g := tridiagReconstructG a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ d₀
    let f := tridiagReconstructF a₀ a₁ a₂
    let J := tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
    (almostRiordanMatrix d g f).ltMul J = shiftRowMatrix (almostRiordanMatrix d g f) := by
  obtain ⟨hf0, _, _, hf_quad, hF0, hdF, hgF, hd0, _⟩ :=
    tridiagReconstruct_formulas a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ d₀
  let d := tridiagReconstructD a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ d₀
  let g := tridiagReconstructG a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ d₀
  let f := tridiagReconstructF a₀ a₁ a₂
  let F := tridiagReconstructDenom a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
  have hFinv : F * PowerSeries.invOfUnit F 1 = 1 := by
    rw [mul_comm]
    exact PowerSeries.invOfUnit_mul F 1 hF0
  have hcancel {P Q : ℝ⟦X⟧} (hPQ : P * F = Q * F) : P = Q := by
    calc
      P = P * F * PowerSeries.invOfUnit F 1 := by rw [mul_assoc, hFinv, mul_one]
      _ = Q * F * PowerSeries.invOfUnit F 1 := by rw [hPQ]
      _ = Q := by rw [mul_assoc, hFinv, mul_one]
  have hsf : PowerSeries.HasSubst f := .of_constantCoeff_zero' hf0
  have hsh_w : PowerSeries.shift (PowerSeries.mk (twoTermSeq w₀ w₁)) = PowerSeries.C w₁ := by
    ext n; cases n <;> simp
  have hsh_z : PowerSeries.shift (PowerSeries.mk (threeTermSeq z₀ z₁ z₂)) =
      PowerSeries.C z₁ + PowerSeries.C z₂ * PowerSeries.X := by
    ext n; rcases n with _ | _ | m <;> simp [threeTermSeq]
  have hmk_a : PowerSeries.mk (threeTermSeq a₀ a₁ a₂) =
      PowerSeries.C a₀ + PowerSeries.C a₁ * PowerSeries.X +
        PowerSeries.C a₂ * PowerSeries.X ^ 2 := by
    ext n; rcases n with _ | _ | _ | m <;> simp [threeTermSeq, PowerSeries.coeff_X_pow]
  rw [tridiagProductionMatrix_def]
  refine almostRiordanMatrix_ltMul_productionMatrix_eq_shiftRow hf0 ?_ ?_ ?_
  · rw [twoTermSeq_zero, hsh_w, subst_C_of_hasSubst hsf, Algebra.smul_def]
    have hmulX : PowerSeries.X * (PowerSeries.C w₀ * d + PowerSeries.X * g * PowerSeries.C w₁) =
        PowerSeries.X * PowerSeries.shift d := by
      have hd_sh : PowerSeries.X * PowerSeries.shift d = d - PowerSeries.C d₀ := by
        have h := PowerSeries.X_mul_shift_add_C d
        rw [hd0] at h
        linear_combination h
      rw [hd_sh]
      apply hcancel
      calc
        PowerSeries.X * (PowerSeries.C w₀ * d + PowerSeries.X * g * PowerSeries.C w₁) * F =
            PowerSeries.C w₀ * PowerSeries.X * (d * F) +
              PowerSeries.C w₁ * PowerSeries.X ^ 2 * (g * F) := by ring
        _ = (d - PowerSeries.C d₀) * F := by
          rw [hdF, hgF, sub_mul, hdF]
          dsimp [F, tridiagReconstructDenom]
          simp only [map_add, map_sub, map_mul]
          ring
    have hsh := congrArg PowerSeries.shift hmulX
    rwa [PowerSeries.shift_X_mul, PowerSeries.shift_X_mul] at hsh
  · rw [threeTermSeq_zero, hsh_z, ← PowerSeries.coe_substAlgHom hsf, map_add, map_mul]
    simp only [PowerSeries.coe_substAlgHom, subst_C_of_hasSubst hsf, PowerSeries.subst_X hsf,
      Algebra.smul_def]
    apply hcancel
    calc
      (PowerSeries.C z₀ * d +
          PowerSeries.X * g * (PowerSeries.C z₁ + PowerSeries.C z₂ * f)) * F =
        PowerSeries.C z₀ * (d * F) +
          PowerSeries.X * (PowerSeries.C z₁ + PowerSeries.C z₂ * f) * (g * F) := by ring
      _ = g * F := by
        rw [hdF, hgF]
        simp only [map_mul]
        ring
  · rw [hmk_a, ← PowerSeries.coe_substAlgHom hsf, map_add, map_add, map_mul, map_mul, map_pow]
    simp only [PowerSeries.coe_substAlgHom, subst_C_of_hasSubst hsf, PowerSeries.subst_X hsf]
    exact hf_quad

/-! ### 4. Theorems 3.2, 3.3, 3.4, and 3.5: Sharp Characterizations and Counterexamples -/

/-- Dominant root `r_+ = (a₁ + √(a₁^2 - 4 a₀ a₂)) / 2` of `x^2 - a₁ x + a₀ a₂ = 0`. -/
noncomputable def tridiagCharRootPos (a₀ a₁ a₂ : ℝ) : ℝ :=
  (a₁ + Real.sqrt (a₁ ^ 2 - 4 * a₀ * a₂)) / 2

@[simp, grind =]
theorem tridiagCharRootPos_def (a₀ a₁ a₂ : ℝ) :
    tridiagCharRootPos a₀ a₁ a₂ = (a₁ + Real.sqrt (a₁ ^ 2 - 4 * a₀ * a₂)) / 2 := by
  rfl

theorem tridiagCharRootPos_of_discrim_zero {a₀ a₁ a₂ : ℝ} (h : a₁ ^ 2 = 4 * a₀ * a₂) :
    tridiagCharRootPos a₀ a₁ a₂ = a₁ / 2 := by
  simp [tridiagCharRootPos, h]

/-- **Theorem 3.4 (`\label{thm:det(T_n)<0}`, L660–663).** If `a₁^2 - 4 a₀ a₂ < 0`, then there
exists `n ≥ 1` such that `det(T_n) < 0`. -/
theorem exists_det_tridiagToeplitz_neg_of_discrim_neg {a₀ a₁ a₂ : ℝ}
    (hΔ : a₁ ^ 2 - 4 * a₀ * a₂ < 0) :
    ∃ n : ℕ, 1 ≤ n ∧ (Matrix.tridiagonalToeplitz a₂ a₁ a₀ n).det < 0 :=
  Matrix.exists_det_tridiagonalToeplitz_lt_zero hΔ

/-- **Example (`Section 3.2, L683–685`).** For `(a₀, a₁, a₂) = (2, 3, 5)`,
`det(T_2) = 3^2 - 2 · 5 = -1 < 0` (correcting the minor `1/2^2` factor typo `-4` at `L684`);
for `(a₀, a₁, a₂) = (3, 5, 3)`, `det(T_1), det(T_2), det(T_3), det(T_4) > 0` while
`det(T_5) = -160 < 0`. -/
theorem example_tridiagToeplitz_complex_roots :
    (Matrix.tridiagonalToeplitz (5 : ℝ) 3 2 2).det = -1 ∧
    0 < (Matrix.tridiagonalToeplitz (3 : ℝ) 5 3 1).det ∧
    0 < (Matrix.tridiagonalToeplitz (3 : ℝ) 5 3 2).det ∧
    0 < (Matrix.tridiagonalToeplitz (3 : ℝ) 5 3 3).det ∧
    0 < (Matrix.tridiagonalToeplitz (3 : ℝ) 5 3 4).det ∧
    (Matrix.tridiagonalToeplitz (3 : ℝ) 5 3 5).det = -160 := by
  have hrec (n : ℕ) : (Matrix.tridiagonalToeplitz (3 : ℝ) 5 3 (n + 2)).det =
      5 * (Matrix.tridiagonalToeplitz (3 : ℝ) 5 3 (n + 1)).det -
        9 * (Matrix.tridiagonalToeplitz (3 : ℝ) 5 3 n).det := by
    rw [Matrix.det_tridiagonalToeplitz_add_two]
    ring
  have hd0 : (Matrix.tridiagonalToeplitz (3 : ℝ) 5 3 0).det = 1 :=
    Matrix.det_tridiagonalToeplitz_zero _ _ _
  have hd1 : (Matrix.tridiagonalToeplitz (3 : ℝ) 5 3 1).det = 5 :=
    Matrix.det_tridiagonalToeplitz_one _ _ _
  have hd2 : (Matrix.tridiagonalToeplitz (3 : ℝ) 5 3 2).det = 16 := by
    rw [hrec 0, hd1, hd0]; norm_num
  have hd3 : (Matrix.tridiagonalToeplitz (3 : ℝ) 5 3 3).det = 35 := by
    rw [hrec 1, hd2, hd1]; norm_num
  have hd4 : (Matrix.tridiagonalToeplitz (3 : ℝ) 5 3 4).det = 31 := by
    rw [hrec 2, hd3, hd2]; norm_num
  have hd5 : (Matrix.tridiagonalToeplitz (3 : ℝ) 5 3 5).det = -160 := by
    rw [hrec 3, hd4, hd3]; norm_num
  refine ⟨?_, by rw [hd1]; norm_num, by rw [hd2]; norm_num, by rw [hd3]; norm_num,
    by rw [hd4]; norm_num, hd5⟩
  rw [Matrix.det_tridiagonalToeplitz_two]
  norm_num

private lemma linear_comb_toeplitz_nonneg_iff {a₀ a₁ a₂ X Y : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hΔ : 0 ≤ a₁ ^ 2 - 4 * a₀ * a₂) (hX : 0 ≤ X) :
    (∀ m : ℕ,
      0 ≤ X * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ (m + 1)).det -
        Y * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ m).det) ↔
      0 ≤ X * tridiagCharRootPos a₀ a₁ a₂ - Y := by
  let s := Real.sqrt (a₁ ^ 2 - 4 * a₀ * a₂)
  let r₁ := tridiagCharRootPos a₀ a₁ a₂
  let r₂ := (a₁ - s) / 2
  have hs_le : s ≤ a₁ := by
    rw [← Real.sqrt_sq ha₁]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hr₁_ge : 0 ≤ r₁ := div_nonneg (add_nonneg ha₁ (Real.sqrt_nonneg _)) (by norm_num)
  have hr₂_ge : 0 ≤ r₂ := div_nonneg (sub_nonneg.mpr hs_le) (by norm_num)
  have hr₂_le_r₁ : r₂ ≤ r₁ := by
    dsimp [r₁, tridiagCharRootPos, r₂]
    linarith [Real.sqrt_nonneg (a₁ ^ 2 - 4 * a₀ * a₂)]
  have hsum : r₁ + r₂ = a₁ := by dsimp [r₁, tridiagCharRootPos, r₂]; ring
  have hprod : r₁ * r₂ = a₂ * a₀ := by
    have hsq : s ^ 2 = a₁ ^ 2 - 4 * a₀ * a₂ := Real.sq_sqrt hΔ
    dsimp [r₁, tridiagCharRootPos, r₂]
    nlinarith
  have hident : ∀ m : ℕ,
      X * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ (m + 1)).det -
        Y * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ m).det =
      (X * r₁ - Y) * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ m).det + X * r₂ ^ (m + 1) := by
    intro m
    rw [Matrix.det_tridiagonalToeplitz_succ_of_roots hsum hprod m]
    ring
  refine ⟨fun hall ↦ ?_, fun hcond m ↦ ?_⟩
  · by_contra hneg
    push Not at hneg
    by_cases hr₂0 : r₂ = 0
    · have h0 := hall 0
      rw [hident 0, Matrix.det_tridiagonalToeplitz_zero, hr₂0] at h0
      dsimp only [r₁] at h0
      simp only [mul_one, zero_add, pow_one, mul_zero, add_zero] at h0
      exact absurd h0 (not_le.mpr hneg)
    · have hr₂_pos : 0 < r₂ := lt_of_le_of_ne hr₂_ge (Ne.symm hr₂0)
      have hT_lb : ∀ m : ℕ,
          (m + 1 : ℝ) * r₂ ^ m ≤ (Matrix.tridiagonalToeplitz a₂ a₁ a₀ m).det := by
        intro m
        rw [Matrix.det_tridiagonalToeplitz_eq_sum_pow hsum hprod m]
        have hterm : ∀ k ∈ Finset.range (m + 1), r₂ ^ m ≤ r₁ ^ (m - k) * r₂ ^ k := by
          intro k hk
          have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          calc
            r₂ ^ m = r₂ ^ (m - k) * r₂ ^ k := by rw [← pow_add, Nat.sub_add_cancel hle]
            _ ≤ r₁ ^ (m - k) * r₂ ^ k :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₂_ge hr₂_le_r₁ _) (pow_nonneg hr₂_ge _)
        calc
          (m + 1 : ℝ) * r₂ ^ m = ∑ _k ∈ Finset.range (m + 1), r₂ ^ m := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          _ ≤ ∑ k ∈ Finset.range (m + 1), r₁ ^ (m - k) * r₂ ^ k := Finset.sum_le_sum hterm
      obtain ⟨m, hm⟩ := exists_nat_gt ((X * r₂) / (Y - X * r₁))
      have hm_neg : (X * r₁ - Y) * (m + 1 : ℝ) + X * r₂ < 0 := by
        have hpos : 0 < Y - X * r₁ := by dsimp only [r₁]; linarith
        have hlt : X * r₂ < (m : ℝ) * (Y - X * r₁) := (div_lt_iff₀ hpos).mp hm
        nlinarith
      have hmul_le :
          (X * r₁ - Y) * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ m).det ≤
            (X * r₁ - Y) * ((m + 1 : ℝ) * r₂ ^ m) :=
        mul_le_mul_of_nonpos_left (hT_lb m) (by dsimp only [r₁]; exact hneg.le)
      have hub :
          (X * r₁ - Y) * (Matrix.tridiagonalToeplitz a₂ a₁ a₀ m).det + X * r₂ ^ (m + 1) ≤
            ((X * r₁ - Y) * (m + 1 : ℝ) + X * r₂) * r₂ ^ m := by
        have hpow : r₂ ^ (m + 1) = r₂ * r₂ ^ m := pow_succ' r₂ m
        rw [hpow]
        linarith
      have hrhs_neg : ((X * r₁ - Y) * (m + 1 : ℝ) + X * r₂) * r₂ ^ m < 0 :=
        mul_neg_of_neg_of_pos hm_neg (pow_pos hr₂_pos m)
      have hm_ge := hall m
      rw [hident m] at hm_ge
      linarith
  · rw [hident m]
    exact add_nonneg
      (mul_nonneg hcond (Matrix.det_tridiagonalToeplitz_nonneg_of_discrim_nonneg ha₂ ha₁ ha₀ hΔ m))
      (mul_nonneg hX (pow_nonneg hr₂_ge _))

/-- **Sharp Characterization of Total Nonnegativity of `tridiagProductionMatrix`
(Repaired Theorem 3.5, L689–697).** For `a₀, a₁, a₂, z₀, z₁, z₂, w₀, w₁ ≥ 0`,
`J = tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁` is totally nonnegative if and only if
`0 ≤ a₁^2 - 4 a₀ a₂`, `0 ≤ w₀ z₁ - w₁ z₀`,
`0 ≤ (w₀ z₁ - w₁ z₀) r_+ - w₀ z₂ a₀`, and `0 ≤ z₁ r_+ - z₂ a₀`, where
`r_+ = tridiagCharRootPos a₀ a₁ a₂ = (a₁ + √(a₁^2 - 4 a₀ a₂)) / 2`. -/
theorem isTotallyNonneg_tridiagProductionMatrix_iff
    {a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) :
    (tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁).IsTotallyNonneg ↔
      0 ≤ a₁ ^ 2 - 4 * a₀ * a₂ ∧
      0 ≤ w₀ * z₁ - w₁ * z₀ ∧
      0 ≤ (w₀ * z₁ - w₁ * z₀) * tridiagCharRootPos a₀ a₁ a₂ - w₀ * z₂ * a₀ ∧
      0 ≤ z₁ * tridiagCharRootPos a₀ a₁ a₂ - z₂ * a₀ := by
  let J := tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
  have hTri := isInfTridiagonal_tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
  rw [hTri.isTotallyNonneg_iff]
  have hEntries : ∀ i j : ℕ, 0 ≤ J i j := by
    intro i j
    rcases j with _ | _ | k
    · rcases i with _ | _ | i' <;> simp [J, tridiagProductionMatrix, hw₀, hw₁]
    · rcases i with _ | _ | _ | i' <;>
        simp [J, tridiagProductionMatrix, threeTermSeq, hz₀, hz₁, hz₂]
    · dsimp [J, tridiagProductionMatrix]
      rw [quasiRiordanProductionMatrix_apply_add_two]
      split_ifs with hle
      · rcases i - (k + 1) with _ | _ | _ | m <;> simp [threeTermSeq, ha₀, ha₁, ha₂]
      · exact le_rfl
  obtain ⟨hJ1, hJ2, _, hJm⟩ := det_tridiagProductionMatrix_leading a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
  obtain ⟨hR1, hRm⟩ := det_tridiagProductionMatrix_row_one a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
  refine ⟨fun ⟨_, hPrin⟩ ↦ ?_, fun ⟨hΔ, hdet2, hlead, hrow1⟩ ↦ ⟨hEntries, fun i₀ k ↦ ?_⟩⟩
  · have hΔ : 0 ≤ a₁ ^ 2 - 4 * a₀ * a₂ := by
      by_contra hneg
      push Not at hneg
      obtain ⟨n, _, hn⟩ := exists_det_tridiagToeplitz_neg_of_discrim_neg hneg
      have hge := hPrin 2 n
      rw [tridiagProductionMatrix_contiguousPrincipal_ge_two _ _ _ _ _ _ _ _ le_rfl n] at hge
      linarith
    have hdet2 : 0 ≤ w₀ * z₁ - w₁ * z₀ := by
      have hge := hPrin 0 2
      rw [hJ2] at hge
      linarith
    have hlead : 0 ≤ (w₀ * z₁ - w₁ * z₀) * tridiagCharRootPos a₀ a₁ a₂ - w₀ * z₂ * a₀ := by
      rw [← linear_comb_toeplitz_nonneg_iff ha₀ ha₁ ha₂ hΔ hdet2]
      intro m
      have hge := hPrin 0 (m + 3)
      rwa [hJm m] at hge
    have hrow1 : 0 ≤ z₁ * tridiagCharRootPos a₀ a₁ a₂ - z₂ * a₀ := by
      rw [← linear_comb_toeplitz_nonneg_iff ha₀ ha₁ ha₂ hΔ hz₁]
      intro m
      have hge := hPrin 1 (m + 2)
      rwa [hRm m] at hge
    exact ⟨hΔ, hdet2, hlead, hrow1⟩
  · rcases i₀ with _ | _ | s
    · rcases k with _ | _ | _ | m
      · simp
      · rw [hJ1]; exact hw₀
      · rw [hJ2]; linarith
      · rw [hJm m]
        exact (linear_comb_toeplitz_nonneg_iff ha₀ ha₁ ha₂ hΔ hdet2).mpr hlead m
    · rcases k with _ | _ | m
      · simp
      · rw [hR1]; exact hz₁
      · rw [hRm m]
        exact (linear_comb_toeplitz_nonneg_iff ha₀ ha₁ ha₂ hΔ hz₁).mpr hrow1 m
    · rw [tridiagProductionMatrix_contiguousPrincipal_ge_two _ _ _ _ _ _ _ _ (by omega) k]
      exact Matrix.det_tridiagonalToeplitz_nonneg_of_discrim_nonneg ha₂ ha₁ ha₀ hΔ k

/-- Nonzero-discriminant form of **Repaired Theorem 3.5 (`\label{thm:3.4}`, L689–697)**. -/
theorem isTotallyNonneg_tridiagProductionMatrix_iff_of_discrim_ne_zero
    {a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hΔ_ne : a₁ ^ 2 - 4 * a₀ * a₂ ≠ 0) :
    (tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁).IsTotallyNonneg ↔
      0 < a₁ ^ 2 - 4 * a₀ * a₂ ∧
      0 ≤ w₀ * z₁ - w₁ * z₀ ∧
      0 ≤ (w₀ * z₁ - w₁ * z₀) * tridiagCharRootPos a₀ a₁ a₂ - w₀ * z₂ * a₀ ∧
      0 ≤ z₁ * tridiagCharRootPos a₀ a₁ a₂ - z₂ * a₀ := by
  rw [isTotallyNonneg_tridiagProductionMatrix_iff ha₀ ha₁ ha₂ hz₀ hz₁ hz₂ hw₀ hw₁]
  refine and_congr_left' ⟨fun hle ↦ lt_of_le_of_ne hle hΔ_ne.symm, le_of_lt⟩

/-- Positive-`w₀` simplification of **Repaired Theorem 3.5**: when `0 < w₀`, the row-`1` condition
`0 ≤ z₁ r_+ - z₂ a₀` is implied automatically by `0 ≤ (w₀ z₁ - w₁ z₀) r_+ - w₀ z₂ a₀`. -/
theorem isTotallyNonneg_tridiagProductionMatrix_iff_of_w0_pos
    {a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hw₀ : 0 < w₀) (hw₁ : 0 ≤ w₁) :
    (tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁).IsTotallyNonneg ↔
      0 ≤ a₁ ^ 2 - 4 * a₀ * a₂ ∧
      0 ≤ w₀ * z₁ - w₁ * z₀ ∧
      0 ≤ (w₀ * z₁ - w₁ * z₀) * tridiagCharRootPos a₀ a₁ a₂ - w₀ * z₂ * a₀ := by
  rw [isTotallyNonneg_tridiagProductionMatrix_iff ha₀ ha₁ ha₂ hz₀ hz₁ hz₂ hw₀.le hw₁]
  refine ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, ?_⟩⟩
  have hr_ge : 0 ≤ tridiagCharRootPos a₀ a₁ a₂ :=
    div_nonneg (add_nonneg ha₁ (Real.sqrt_nonneg _)) (by norm_num)
  have hw_mul : 0 ≤ w₀ * (z₁ * tridiagCharRootPos a₀ a₁ a₂ - z₂ * a₀) := by
    have hprod_ge : 0 ≤ w₁ * z₀ * tridiagCharRootPos a₀ a₁ a₂ :=
      mul_nonneg (mul_nonneg hw₁ hz₀) hr_ge
    linarith
  exact nonneg_of_mul_nonneg_right hw_mul hw₀

/-- **Counterexample to the literal inequality in Theorem 3.5 (`\label{thm:3.4}`, L689–697).**
At `(a₀, a₁, a₂, z₀, z₁, z₂, w₀, w₁) = (1, 3, 1, 1, 1, 1, 1, 2/3)`, all eight parameters are
strictly positive, `a₁^2 - 4 a₀ a₂ = 5 > 0`, `w₀ z₁ - w₁ z₀ = 1/3 ≥ 0`, and
`w₀ z₁ a₁ - w₀ z₂ a₀ - w₁ z₀ a₁ = 0 ≥ 0`, yet `det(J_4) = -1/3 < 0` and `J` is not totally
nonnegative. -/
theorem thm_3_4_literal_counterexample :
    let a₀ : ℝ := 1; let a₁ : ℝ := 3; let a₂ : ℝ := 1
    let z₀ : ℝ := 1; let z₁ : ℝ := 1; let z₂ : ℝ := 1
    let w₀ : ℝ := 1; let w₁ : ℝ := 2 / 3
    let J := tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
    0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < z₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < w₀ ∧ 0 < w₁ ∧
    0 < a₁ ^ 2 - 4 * a₀ * a₂ ∧
    0 ≤ w₀ * z₁ - w₁ * z₀ ∧
    0 ≤ w₀ * z₁ * a₁ - w₀ * z₂ * a₀ - w₁ * z₀ * a₁ ∧
    (J.infContiguousPrincipalSubmatrix 0 4).det = -1 / 3 ∧
    ¬ J.IsTotallyNonneg := by
  let J := tridiagProductionMatrix (1 : ℝ) 3 1 1 1 1 1 (2 / 3)
  have hdet4 : (J.infContiguousPrincipalSubmatrix 0 4).det = -1 / 3 := by
    rw [(det_tridiagProductionMatrix_leading (1 : ℝ) 3 1 1 1 1 1 (2 / 3)).2.2.2 1,
      Matrix.det_tridiagonalToeplitz_two, Matrix.det_tridiagonalToeplitz_one]
    norm_num
  have hnot : ¬ J.IsTotallyNonneg := by
    intro hTP
    have hsm : StrictMono (fun a : Fin 4 ↦ 0 + a.1) :=
      fun a b hab ↦ Nat.add_lt_add_left (Fin.lt_def.mp hab) 0
    have hge : 0 ≤ (J.infContiguousPrincipalSubmatrix 0 4).det := by
      rw [Matrix.infContiguousPrincipalSubmatrix_def]
      exact hTP hsm hsm
    linarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hdet4, hnot⟩

/-- **Counterexample to literal Theorem 3.2 (`\label{thm:one_root}`, L602–611) when `w₀ = 0`.**
At `(a₀, a₁, a₂, z₀, z₁, z₂, w₀, w₁) = (1, 2, 1, 1, 1, 4, 0, 0)` with `d₀ = 1`, all parameters are
nonnegative, `a₁^2 = 4 a₀ a₂`, `w₀ z₁ - w₁ z₀ = 0 ≥ 0`, and
`w₀ z₁ a₁ - w₁ z₀ a₁ - 2 w₀ z₂ a₀ = 0 ≥ 0`, and the reconstructed `(d | g, f)` is normalized
(`d(0) = g(0) = [X¹] f = 1`), yet both `J` and `(d | g, f)` have a `-2 < 0` minor of order `2` and
fail to be totally nonnegative. -/
theorem thm_one_root_literal_counterexample :
    let a₀ : ℝ := 1; let a₁ : ℝ := 2; let a₂ : ℝ := 1
    let z₀ : ℝ := 1; let z₁ : ℝ := 1; let z₂ : ℝ := 4
    let w₀ : ℝ := 0; let w₁ : ℝ := 0
    let J := tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
    let d := tridiagReconstructD a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ 1
    let g := tridiagReconstructG a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ 1
    let f := tridiagReconstructF a₀ a₁ a₂
    (a₁ ^ 2 = 4 * a₀ * a₂ ∧
      0 ≤ w₀ * z₁ - w₁ * z₀ ∧
      0 ≤ w₀ * z₁ * a₁ - w₁ * z₀ * a₁ - 2 * w₀ * z₂ * a₀) ∧
    (PowerSeries.constantCoeff d = 1 ∧
      PowerSeries.constantCoeff g = 1 ∧
      PowerSeries.coeff 1 f = 1 ∧
      (almostRiordanMatrix d g f).ltMul J = shiftRowMatrix (almostRiordanMatrix d g f)) ∧
    (J.infContiguousPrincipalSubmatrix 1 2).det = -2 ∧
    ((almostRiordanMatrix d g f).submatrix ![2, 3] ![1, 2]).det = -2 ∧
    ¬ J.IsTotallyNonneg ∧
    ¬ (almostRiordanMatrix d g f).IsTotallyNonneg := by
  let J := tridiagProductionMatrix (1 : ℝ) 2 1 1 1 4 0 0
  let d := tridiagReconstructD 1 2 1 1 1 4 0 0 1
  let g := tridiagReconstructG 1 2 1 1 1 4 0 0 1
  let f := tridiagReconstructF 1 2 1
  obtain ⟨hf0, hf1, _, _, hF0, hdF, hgF, hd0, hg0⟩ :=
    tridiagReconstruct_formulas 1 2 1 1 1 4 0 0 1
  have hprod := tridiagReconstruct_ltMul_productionMatrix 1 2 1 1 1 4 0 0 1
  have hJ_min : (J.infContiguousPrincipalSubmatrix 1 2).det = -2 := by
    rw [(det_tridiagProductionMatrix_row_one (1 : ℝ) 2 1 1 1 4 0 0).2 0,
      Matrix.det_tridiagonalToeplitz_one, Matrix.det_tridiagonalToeplitz_zero]
    norm_num
  -- Compute `d = 1` and the `2 × 2` minor `R[2, 3 | 1, 2]` directly from `R_2 * J_2 = (shift R)_2`:
  have hd_eq : d = 1 := by
    let F := tridiagReconstructDenom 1 2 1 1 1 4 0 0
    have hFinv : F * PowerSeries.invOfUnit F 1 = 1 := by
      rw [mul_comm]
      exact PowerSeries.invOfUnit_mul F 1 hF0
    have hFd : d * F = 1 * F := by
      rw [hdF, one_mul]
      dsimp [F, tridiagReconstructDenom]
      simp only [map_one, map_zero, zero_add, sub_zero, zero_mul, one_mul]
      ring
    calc
      d = d * F * PowerSeries.invOfUnit F 1 := by rw [mul_assoc, hFinv, mul_one]
      _ = 1 * F * PowerSeries.invOfUnit F 1 := by rw [hFd]
      _ = 1 := by rw [mul_assoc, hFinv, mul_one]
  let R := almostRiordanMatrix d g f
  have hprodR : R.ltMul J = shiftRowMatrix R := hprod
  have hR11 : R 1 1 = 1 := by
    change almostRiordanMatrix d g f 1 1 = 1
    rw [almostRiordanMatrix_succ_succ, riordanMatrix_zero_zero]
    linarith [hg0]
  have hR22 : R 2 2 = 1 := by
    have hstep := congrArg (fun M : Matrix ℕ ℕ ℝ ↦ M 1 2) hprodR
    rw [shiftRowMatrix_apply] at hstep
    change R (1 + 1) 2 = 1
    rw [← hstep, Matrix.ltMul_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have hJ02 : J 0 2 = 0 := by simp [J, tridiagProductionMatrix]
    have hJ12 : J 1 2 = 1 := by simp [J, tridiagProductionMatrix]
    rw [hJ02, mul_zero, zero_add, hR11, hJ12, one_mul]
  have hR12 : R 1 2 = 0 := almostRiordanMatrix_eq_zero_of_lt d g hf0 (by omega)
  have hR_min : (R.submatrix ![2, 3] ![1, 2]).det = -2 := by
    have hprod_sub : R.submatrix ![2, 3] ![1, 2] =
        (R.submatrix ![1, 2] ![1, 2]) * (J.infContiguousPrincipalSubmatrix 1 2) := by
      ext a b
      have ha : (![2, 3] : Fin 2 → ℕ) a = (![1, 2] : Fin 2 → ℕ) a + 1 := by
        fin_cases a <;> rfl
      have hsh_ab : R ((![1, 2] : Fin 2 → ℕ) a + 1) ((![1, 2] : Fin 2 → ℕ) b) =
          (R.ltMul J) ((![1, 2] : Fin 2 → ℕ) a) ((![1, 2] : Fin 2 → ℕ) b) := by
        rw [hprodR, shiftRowMatrix_apply]
      rw [Matrix.submatrix_apply, ha, hsh_ab, Matrix.ltMul_apply,
        Matrix.mul_apply, Fin.sum_univ_two]
      have hR10 : R 1 0 = 0 := by simp [R, hd_eq]
      have hR20 : R 2 0 = 0 := by simp [R, hd_eq]
      fin_cases a <;> fin_cases b <;>
        simp [Finset.sum_range_succ, hR10, hR20, hR12]
    rw [hprod_sub, Matrix.det_mul, hJ_min]
    have hdetR12 : (R.submatrix ![1, 2] ![1, 2]).det = 1 := by
      rw [Matrix.det_fin_two]
      simp [hR11, hR22, hR12]
    rw [hdetR12, one_mul]
  have hnotJ : ¬ J.IsTotallyNonneg := by
    intro hTP
    have hsm : StrictMono (fun a : Fin 2 ↦ 1 + a.1) :=
      fun a b hab ↦ Nat.add_lt_add_left (Fin.lt_def.mp hab) 1
    have hge : 0 ≤ (J.infContiguousPrincipalSubmatrix 1 2).det := by
      rw [Matrix.infContiguousPrincipalSubmatrix_def]
      exact hTP hsm hsm
    linarith
  have hnotR : ¬ R.IsTotallyNonneg := by
    intro hTP
    have hr : StrictMono (![2, 3] : Fin 2 → ℕ) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    have hc : StrictMono (![1, 2] : Fin 2 → ℕ) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    have hge := hTP hr hc
    linarith
  exact ⟨⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨hd0, by linarith [hg0], hf1, hprod⟩, hJ_min, hR_min, hnotJ, hnotR⟩

private lemma tridiag_and_almostRiordan_tp_of_production
    {a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ : ℝ}
    (hJ : (tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁).IsTotallyNonneg) :
    (tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁).IsTotallyNonneg ∧
    ∀ {d g f : ℝ⟦X⟧},
      PowerSeries.constantCoeff f = 0 →
      0 ≤ PowerSeries.constantCoeff d →
      (almostRiordanMatrix d g f).ltMul (tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁) =
        shiftRowMatrix (almostRiordanMatrix d g f) →
      (almostRiordanMatrix d g f).IsTotallyNonneg ∧ (riordanMatrix g f).IsTotallyNonneg :=
  ⟨hJ, fun hf hd0 hprod ↦
    isTotallyNonneg_almostRiordan_and_riordan_of_productionMatrix hf hd0 hprod hJ⟩

/-- **Repaired Theorem 3.2 (`\label{thm:one_root}`, L602–611).** Suppose
`a₀, a₁, a₂, z₀, z₁, z₂, w₀, w₁ ≥ 0`, `a₁^2 = 4 a₀ a₂`, `0 ≤ w₀ z₁ - w₁ z₀`,
`0 ≤ w₀ z₁ a₁ - w₁ z₀ a₁ - 2 w₀ z₂ a₀`, and `0 ≤ z₁ a₁ - 2 z₂ a₀`. Then
`J = tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁` is totally nonnegative, and every
almost-Riordan array `(d | g, f)` with `f(0) = 0`, `0 ≤ d(0)`, and `(d | g, f).ltMul J =
shiftRowMatrix (d | g, f)` (in particular the reconstructed array for `0 ≤ d₀`) is totally
nonnegative. -/
theorem isTotallyNonneg_almostRiordan_of_one_root
    {a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hΔ : a₁ ^ 2 = 4 * a₀ * a₂)
    (hdet2 : 0 ≤ w₀ * z₁ - w₁ * z₀)
    (hlead : 0 ≤ w₀ * z₁ * a₁ - w₁ * z₀ * a₁ - 2 * w₀ * z₂ * a₀)
    (hrow1 : 0 ≤ z₁ * a₁ - 2 * z₂ * a₀) :
    (tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁).IsTotallyNonneg ∧
    ∀ {d g f : ℝ⟦X⟧},
      PowerSeries.constantCoeff f = 0 →
      0 ≤ PowerSeries.constantCoeff d →
      (almostRiordanMatrix d g f).ltMul (tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁) =
        shiftRowMatrix (almostRiordanMatrix d g f) →
      (almostRiordanMatrix d g f).IsTotallyNonneg ∧ (riordanMatrix g f).IsTotallyNonneg := by
  apply tridiag_and_almostRiordan_tp_of_production
  rw [isTotallyNonneg_tridiagProductionMatrix_iff ha₀ ha₁ ha₂ hz₀ hz₁ hz₂ hw₀ hw₁,
    tridiagCharRootPos_of_discrim_zero hΔ]
  exact ⟨by linarith, hdet2, by linarith, by linarith⟩

/-- Positive-`w₀` specialization of **Theorem 3.2**: when `0 < w₀`, the original inequalities of
`\label{thm:one_root}` suffice without any extra hypothesis. -/
theorem isTotallyNonneg_almostRiordan_of_one_root_w0_pos
    {a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hw₀ : 0 < w₀) (hw₁ : 0 ≤ w₁)
    (hΔ : a₁ ^ 2 = 4 * a₀ * a₂)
    (hdet2 : 0 ≤ w₀ * z₁ - w₁ * z₀)
    (hlead : 0 ≤ w₀ * z₁ * a₁ - w₁ * z₀ * a₁ - 2 * w₀ * z₂ * a₀) :
    (tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁).IsTotallyNonneg ∧
    ∀ {d g f : ℝ⟦X⟧},
      PowerSeries.constantCoeff f = 0 →
      0 ≤ PowerSeries.constantCoeff d →
      (almostRiordanMatrix d g f).ltMul (tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁) =
        shiftRowMatrix (almostRiordanMatrix d g f) →
      (almostRiordanMatrix d g f).IsTotallyNonneg ∧ (riordanMatrix g f).IsTotallyNonneg := by
  have hrow1 : 0 ≤ z₁ * a₁ - 2 * z₂ * a₀ := by
    have hw_mul : 0 ≤ w₀ * (z₁ * a₁ - 2 * z₂ * a₀) := by
      have : 0 ≤ w₁ * z₀ * a₁ := mul_nonneg (mul_nonneg hw₁ hz₀) ha₁
      linarith
    exact nonneg_of_mul_nonneg_right hw_mul hw₀
  exact isTotallyNonneg_almostRiordan_of_one_root ha₀ ha₁ ha₂ hz₀ hz₁ hz₂ hw₀.le hw₁ hΔ hdet2
    hlead hrow1

/-- **Counterexample to literal Theorem 3.3 (`\label{thm:two_roots_R}`, L643–652).**
At `(a₀, a₁, a₂, z₀, z₁, z₂, w₀, w₁) = (1, 3, 1, 1, 1, 1, 1, 2/3)` with `d₀ = 1`, all eight
parameters are strictly positive, `a₁^2 - 4 a₀ a₂ = 5 > 0`, `w₀ z₁ - w₁ z₀ = 1/3 ≥ 0`, and
`w₀ z₁ a₁ - w₀ z₂ a₀ - w₁ z₀ a₁ = 0 ≥ 0`, and the reconstructed `(d | g, f)` is normalized
(`d(0) = g(0) = [X¹] f = 1`), yet its `4 × 4` minor `R[1, 2, 3, 4 | 0, 1, 2, 3]` equals
`-1/3 < 0` and `(d | g, f)` is not totally nonnegative. -/
theorem thm_two_roots_literal_counterexample :
    let a₀ : ℝ := 1; let a₁ : ℝ := 3; let a₂ : ℝ := 1
    let z₀ : ℝ := 1; let z₁ : ℝ := 1; let z₂ : ℝ := 1
    let w₀ : ℝ := 1; let w₁ : ℝ := 2 / 3
    let J := tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁
    let d := tridiagReconstructD a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ 1
    let g := tridiagReconstructG a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ 1
    let f := tridiagReconstructF a₀ a₁ a₂
    (0 < a₁ ^ 2 - 4 * a₀ * a₂ ∧
      0 ≤ w₀ * z₁ - w₁ * z₀ ∧
      0 ≤ w₀ * z₁ * a₁ - w₀ * z₂ * a₀ - w₁ * z₀ * a₁) ∧
    (PowerSeries.constantCoeff d = 1 ∧
      PowerSeries.constantCoeff g = 1 ∧
      PowerSeries.coeff 1 f = 1 ∧
      (almostRiordanMatrix d g f).ltMul J = shiftRowMatrix (almostRiordanMatrix d g f)) ∧
    ((almostRiordanMatrix d g f).submatrix ![1, 2, 3, 4] ![0, 1, 2, 3]).det = -1 / 3 ∧
    ¬ (almostRiordanMatrix d g f).IsTotallyNonneg := by
  let J := tridiagProductionMatrix (1 : ℝ) 3 1 1 1 1 1 (2 / 3)
  let d := tridiagReconstructD 1 3 1 1 1 1 1 (2 / 3) 1
  let g := tridiagReconstructG 1 3 1 1 1 1 1 (2 / 3) 1
  let f := tridiagReconstructF 1 3 1
  let R := almostRiordanMatrix d g f
  obtain ⟨hf0, hf1, _, _, _, _, _, hd0, hg0⟩ :=
    tridiagReconstruct_formulas 1 3 1 1 1 1 1 (2 / 3) 1
  have hprod := tridiagReconstruct_ltMul_productionMatrix 1 3 1 1 1 1 1 (2 / 3) 1
  have hprodR : R.ltMul J = shiftRowMatrix R := hprod
  have hJ_det : (J.leadPrincipal 3).det = -1 / 3 := by
    have heq : J.leadPrincipal 3 = J.infContiguousPrincipalSubmatrix 0 4 := by
      ext a b; simp [Matrix.leadPrincipal_apply]
    rw [heq]
    exact thm_3_4_literal_counterexample.2.2.2.2.2.2.2.2.2.2.2.1
  have hsub_eq : R.submatrix ![1, 2, 3, 4] ![0, 1, 2, 3] = (shiftRowMatrix R).leadPrincipal 3 := by
    ext a b
    simp only [Matrix.leadPrincipal_apply, shiftRowMatrix_apply, Matrix.submatrix_apply]
    fin_cases a <;> fin_cases b <;> rfl
  have hshift_eq : (shiftRowMatrix R).leadPrincipal 3 = R.leadPrincipal 3 * J.leadPrincipal 3 := by
    rw [← (isLowerTriangular_almostRiordanMatrix d g hf0).leadPrincipal_ltMul 3, hprod]
  have hR_det : (R.leadPrincipal 3).det = 1 := by
    have hlow : (R.leadPrincipal 3).BlockTriangular OrderDual.toDual := by
      intro a b hab
      have hlt : a.1 < b.1 := OrderDual.toDual_lt_toDual.mp hab
      exact almostRiordanMatrix_eq_zero_of_lt d g hf0 hlt
    rw [Matrix.det_of_isLowerTriangular _ hlow]
    have hR00 : R 0 0 = 1 := by simpa [R] using hd0
    have hR11 : R 1 1 = 1 := by
      change almostRiordanMatrix d g f 1 1 = 1
      rw [almostRiordanMatrix_succ_succ, riordanMatrix_zero_zero]
      linarith [hg0]
    have hR22 : R 2 2 = 1 := by
      have hs := congrArg (fun M : Matrix ℕ ℕ ℝ ↦ M 1 2) hprodR
      rw [shiftRowMatrix_apply] at hs
      change R (1 + 1) 2 = 1
      rw [← hs, Matrix.ltMul_apply, Finset.sum_range_succ, Finset.sum_range_one]
      have hJ02 : J 0 2 = 0 := by simp [J, tridiagProductionMatrix]
      have hJ12 : J 1 2 = 1 := by simp [J, tridiagProductionMatrix]
      rw [hJ02, mul_zero, zero_add, hR11, hJ12, one_mul]
    have hR33 : R 3 3 = 1 := by
      have hs := congrArg (fun M : Matrix ℕ ℕ ℝ ↦ M 2 3) hprodR
      rw [shiftRowMatrix_apply] at hs
      change R (2 + 1) 3 = 1
      rw [← hs, Matrix.ltMul_apply, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      have hJ03 : J 0 3 = 0 := by simp [J, tridiagProductionMatrix]
      have hJ13 : J 1 3 = 0 := by simp [J, tridiagProductionMatrix]
      have hJ23 : J 2 3 = 1 := by simp [J, tridiagProductionMatrix]
      rw [hJ03, hJ13, hJ23, mul_zero, mul_zero, add_zero, zero_add, hR22, one_mul]
    rw [Fin.prod_univ_four]
    simp [Matrix.leadPrincipal_apply, hR00, hR11, hR22, hR33]
  have hmin : (R.submatrix ![1, 2, 3, 4] ![0, 1, 2, 3]).det = -1 / 3 := by
    rw [hsub_eq, hshift_eq, Matrix.det_mul, hR_det, one_mul, hJ_det]
  have hnotR : ¬ R.IsTotallyNonneg := by
    intro hTP
    have hr : StrictMono (![1, 2, 3, 4] : Fin 4 → ℕ) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    have hc : StrictMono (![0, 1, 2, 3] : Fin 4 → ℕ) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    have hge := hTP hr hc
    linarith
  exact ⟨⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨hd0, by linarith [hg0], hf1, hprod⟩, hmin, hnotR⟩

/-- **Repaired Theorem 3.3 (`\label{thm:two_roots_R}`, L643–652).** Suppose
`a₀, a₁, a₂, z₀, z₁, z₂, w₀, w₁ ≥ 0`, `0 < a₁^2 - 4 a₀ a₂`, `0 ≤ w₀ z₁ - w₁ z₀`,
`0 ≤ (w₀ z₁ - w₁ z₀) r_+ - w₀ z₂ a₀`, and `0 ≤ z₁ r_+ - z₂ a₀`, where
`r_+ = tridiagCharRootPos a₀ a₁ a₂ = (a₁ + √(a₁^2 - 4 a₀ a₂)) / 2`. Then
`J = tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁` is totally nonnegative, and every
almost-Riordan array `(d | g, f)` with `f(0) = 0`, `0 ≤ d(0)`, and `(d | g, f).ltMul J =
shiftRowMatrix (d | g, f)` is totally nonnegative. -/
theorem isTotallyNonneg_almostRiordan_of_two_roots
    {a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hΔ : 0 < a₁ ^ 2 - 4 * a₀ * a₂)
    (hdet2 : 0 ≤ w₀ * z₁ - w₁ * z₀)
    (hlead : 0 ≤ (w₀ * z₁ - w₁ * z₀) * tridiagCharRootPos a₀ a₁ a₂ - w₀ * z₂ * a₀)
    (hrow1 : 0 ≤ z₁ * tridiagCharRootPos a₀ a₁ a₂ - z₂ * a₀) :
    (tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁).IsTotallyNonneg ∧
    ∀ {d g f : ℝ⟦X⟧},
      PowerSeries.constantCoeff f = 0 →
      0 ≤ PowerSeries.constantCoeff d →
      (almostRiordanMatrix d g f).ltMul (tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁) =
        shiftRowMatrix (almostRiordanMatrix d g f) →
      (almostRiordanMatrix d g f).IsTotallyNonneg ∧ (riordanMatrix g f).IsTotallyNonneg := by
  apply tridiag_and_almostRiordan_tp_of_production
  rw [isTotallyNonneg_tridiagProductionMatrix_iff ha₀ ha₁ ha₂ hz₀ hz₁ hz₂ hw₀ hw₁]
  exact ⟨hΔ.le, hdet2, hlead, hrow1⟩

/-- Positive-`w₀` specialization of **Repaired Theorem 3.3**: when `0 < w₀`, `0 ≤ z₁ r_+ - z₂ a₀`
is redundant. -/
theorem isTotallyNonneg_almostRiordan_of_two_roots_w0_pos
    {a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hw₀ : 0 < w₀) (hw₁ : 0 ≤ w₁)
    (hΔ : 0 < a₁ ^ 2 - 4 * a₀ * a₂)
    (hdet2 : 0 ≤ w₀ * z₁ - w₁ * z₀)
    (hlead : 0 ≤ (w₀ * z₁ - w₁ * z₀) * tridiagCharRootPos a₀ a₁ a₂ - w₀ * z₂ * a₀) :
    (tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁).IsTotallyNonneg ∧
    ∀ {d g f : ℝ⟦X⟧},
      PowerSeries.constantCoeff f = 0 →
      0 ≤ PowerSeries.constantCoeff d →
      (almostRiordanMatrix d g f).ltMul (tridiagProductionMatrix a₀ a₁ a₂ z₀ z₁ z₂ w₀ w₁) =
        shiftRowMatrix (almostRiordanMatrix d g f) →
      (almostRiordanMatrix d g f).IsTotallyNonneg ∧ (riordanMatrix g f).IsTotallyNonneg := by
  apply tridiag_and_almostRiordan_tp_of_production
  exact (isTotallyNonneg_tridiagProductionMatrix_iff_of_w0_pos ha₀ ha₁ ha₂ hz₀ hz₁ hz₂ hw₀ hw₁).mpr
    ⟨hΔ.le, hdet2, hlead⟩

end Papers.arxiv_2406_03774
