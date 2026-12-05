module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian-Xiao He, Roksana Słowik, "Total
   Positivity of Quasi-Riordan Arrays", arXiv:2406.07120 (v1), https://arxiv.org/abs/2406.07120.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07120.SpecialCases

/-!
# Total Positivity of Quasi-Riordan Arrays: Section 4.2 Quadratic Series and Order-2 Analysis

This module formalizes Subsection 4.2 of Tian-Xiao He and Roksana Słowik,
*Total Positivity of Quasi-Riordan Arrays* (`arXiv:2406.07120v1`), analyzing quasi-Riordan
arrays `[g₀ + g₁ t + g₂ t², t / (1 - α t)]` whose column-`0` generating polynomial has negative
discriminant and is therefore not a Pólya frequency formal power series, together with the
closing remark on `[1 + t², f(t)]`, proved under standard Lean axioms.

## Main declarations

- **Quadratic formal power series and Pólya frequency obstruction**:
  `Papers.arxiv_2406_07120.quadPolySeries`,
  `Papers.arxiv_2406_07120.not_isPolyaFreq_quadPolySeries_of_discriminant_neg`.
- **Order-`2` total nonnegativity characterization (`TP₂` repair)**:
  `Papers.arxiv_2406_07120.isTotallyNonneg_quasiRiordanMatrix_one_geomShift`,
  `Papers.arxiv_2406_07120.quadPoly_geomShift_minor_12_01`,
  `Papers.arxiv_2406_07120.isTotallyNonnegOfOrder_two_quadPoly_geomShift_iff`,
  `Papers.arxiv_2406_07120.cor_g_not_isTotallyNonnegOfOrder_two`.
- **Exact `3 × 3` minor formula and refutation of full total nonnegativity (`TP_∞`)**:
  `Papers.arxiv_2406_07120.quadPoly_geomShift_minor_123_012`,
  `Papers.arxiv_2406_07120.not_isTotallyNonnegOfOrder_three_quadPoly_geomShift`,
  `Papers.arxiv_2406_07120.not_isTotallyNonneg_quadPoly_geomShift`.
- **Concrete `[1 + t + t², t / (1 - 2t)]` array**:
  `Papers.arxiv_2406_07120.exGNotArray`,
  `Papers.arxiv_2406_07120.isPolyaFreq_exGNot_f`,
  `Papers.arxiv_2406_07120.not_isPolyaFreq_exGNot_g`,
  `Papers.arxiv_2406_07120.isTotallyNonnegOfOrder_two_exGNot`,
  `Papers.arxiv_2406_07120.exGNot_minor_12_01`,
  `Papers.arxiv_2406_07120.exGNot_minor_12_02`,
  `Papers.arxiv_2406_07120.exGNot_minor_12_03`,
  `Papers.arxiv_2406_07120.exGNot_minor_123_012`,
  `Papers.arxiv_2406_07120.not_isTotallyNonneg_exGNot`.
- **Closing remark on `[1 + t², f(t)]`**:
  `Papers.arxiv_2406_07120.oneAddXSq_minor_12_01`,
  `Papers.arxiv_2406_07120.not_isTotallyNonnegOfOrder_two_oneAddXSq`,
  `Papers.arxiv_2406_07120.not_isTotallyNonneg_oneAddXSq`.

## Source correspondence

- `\label{ex:g_not}` (`TP_of_quasi-Riordan_arrays.tex`, L628–670):
  `exGNotArray`, `isPolyaFreq_exGNot_f`, `not_isPolyaFreq_exGNot_g`,
  `isTotallyNonnegOfOrder_two_exGNot`, `exGNot_minor_12_01`, `exGNot_minor_12_02`,
  `exGNot_minor_12_03`, `exGNot_minor_12_0_add_three`, `exGNot_minor_123_012`,
  `not_isTotallyNonnegOfOrder_three_exGNot`, `not_isTotallyNonneg_exGNot`.
- `\label{cor:g_not}` (`TP_of_quasi-Riordan_arrays.tex`, L674–693):
  `not_isPolyaFreq_quadPolySeries_of_discriminant_neg`,
  `quadPoly_geomShift_minor_12_01`,
  `isTotallyNonnegOfOrder_two_quadPoly_geomShift_iff`,
  `cor_g_not_isTotallyNonnegOfOrder_two`,
  `quadPoly_geomShift_minor_123_012`,
  `not_isTotallyNonnegOfOrder_three_quadPoly_geomShift`,
  `not_isTotallyNonneg_quadPoly_geomShift`.
- Closing remark (`TP_of_quasi-Riordan_arrays.tex`, L695–705):
  `oneAddXSq_minor_12_01`, `not_isTotallyNonnegOfOrder_two_oneAddXSq`,
  `not_isTotallyNonneg_oneAddXSq`.

## Formalization Notes

In `\label{ex:g_not}` (`TP_of_quasi-Riordan_arrays.tex`, L669) and `\label{cor:g_not}`
(`TP_of_quasi-Riordan_arrays.tex`, L674–693), expanding a minor of order `n ≥ 3` containing
column `0` and both rows `1` and `2` along column `0` produces cofactors of `[1, f(t)]` of
order `n - 1`, and triangular cofactors of `[1, f(t)]` are positive rather than zero. Already
for `n = 3`, the `3 × 3` minor on rows `(1, 2, 3)` and columns `(0, 1, 2)` of
`[g₀ + g₁ t + g₂ t², t / (1 - α t)]` equals `-g₂ α` (`quadPoly_geomShift_minor_123_012`), which
equals `-2 < 0` in `\label{ex:g_not}` (`exGNot_minor_123_012`) and is strictly negative for all
`α > 0` and `g₂ > 0` (`not_isTotallyNonneg_quadPoly_geomShift`). Thus full total nonnegativity
(`IsTotallyNonneg`) fails throughout the parameter regime of `\label{cor:g_not}`, whereas the
paper's `2 × 2` minor analysis establishes the sharp order-`2` characterization
`IsTotallyNonnegOfOrder 2 ↔ 0 ≤ g₁ * α - g₂`
(`isTotallyNonnegOfOrder_two_quadPoly_geomShift_iff`, `cor_g_not_isTotallyNonnegOfOrder_two`).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_07120

open PaperLib Combinatorics
open scoped PowerSeries Polynomial Matrix BigOperators

/-! ### 1. Quadratic Formal Power Series and Pólya Frequency Obstruction -/

/-- Quadratic formal power series `g₀ + g₁ X + g₂ X² ∈ ℝ⟦X⟧`. -/
noncomputable def quadPolySeries (g₀ g₁ g₂ : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.C g₀ + g₁ • PowerSeries.X + g₂ • PowerSeries.X ^ 2

/-- Unfolding formula for `quadPolySeries`. -/
theorem quadPolySeries_def (g₀ g₁ g₂ : ℝ) :
    quadPolySeries g₀ g₁ g₂ =
      PowerSeries.C g₀ + g₁ • PowerSeries.X + g₂ • PowerSeries.X ^ 2 := by
  rfl

/-- Constant coefficient `(quadPolySeries g₀ g₁ g₂)(0) = g₀`. -/
@[simp, grind =]
theorem constantCoeff_quadPolySeries (g₀ g₁ g₂ : ℝ) :
    PowerSeries.constantCoeff (quadPolySeries g₀ g₁ g₂) = g₀ := by
  simp [quadPolySeries_def]

/-- Degree-`0` coefficient of `quadPolySeries g₀ g₁ g₂`. -/
@[simp, grind =]
theorem coeff_zero_quadPolySeries (g₀ g₁ g₂ : ℝ) :
    PowerSeries.coeff 0 (quadPolySeries g₀ g₁ g₂) = g₀ := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_quadPolySeries]

/-- Degree-`1` coefficient of `quadPolySeries g₀ g₁ g₂`. -/
@[simp, grind =]
theorem coeff_one_quadPolySeries (g₀ g₁ g₂ : ℝ) :
    PowerSeries.coeff 1 (quadPolySeries g₀ g₁ g₂) = g₁ := by
  have hX2 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 : ℝ⟦X⟧) = 0 := by
    rw [PowerSeries.coeff_X_pow]
    simp
  simp [quadPolySeries_def, PowerSeries.coeff_X, hX2]

/-- Degree-`2` coefficient of `quadPolySeries g₀ g₁ g₂`. -/
@[simp, grind =]
theorem coeff_two_quadPolySeries (g₀ g₁ g₂ : ℝ) :
    PowerSeries.coeff 2 (quadPolySeries g₀ g₁ g₂) = g₂ := by
  have hC : PowerSeries.coeff 2 (PowerSeries.C g₀ : ℝ⟦X⟧) = 0 := by
    rw [PowerSeries.coeff_C]
    simp
  have hX1 : PowerSeries.coeff 2 (PowerSeries.X : ℝ⟦X⟧) = 0 := by
    rw [PowerSeries.coeff_X]
    simp
  have hX2 : PowerSeries.coeff 2 (PowerSeries.X ^ 2 : ℝ⟦X⟧) = 1 := by
    rw [PowerSeries.coeff_X_pow]
    simp
  simp [quadPolySeries_def, hC, hX1, hX2]

/-- Coefficients of `quadPolySeries g₀ g₁ g₂` vanish in every degree `n + 3 ≥ 3`. -/
@[simp, grind =]
theorem coeff_add_three_quadPolySeries (g₀ g₁ g₂ : ℝ) (n : ℕ) :
    PowerSeries.coeff (n + 3) (quadPolySeries g₀ g₁ g₂) = 0 := by
  have hC : PowerSeries.coeff (n + 3) (PowerSeries.C g₀ : ℝ⟦X⟧) = 0 := by
    rw [PowerSeries.coeff_C]
    simp
  have hX1 : PowerSeries.coeff (n + 3) (PowerSeries.X : ℝ⟦X⟧) = 0 := by
    rw [PowerSeries.coeff_X]
    simp
  have hX2 : PowerSeries.coeff (n + 3) (PowerSeries.X ^ 2 : ℝ⟦X⟧) = 0 := by
    rw [PowerSeries.coeff_X_pow]
    simp
  simp [quadPolySeries_def, hC, hX1, hX2]

/-- Specialization `quadPolySeries 1 1 1 = 1 + X + X²`. -/
theorem quadPolySeries_one_one_one :
    quadPolySeries 1 1 1 = 1 + (PowerSeries.X : ℝ⟦X⟧) + PowerSeries.X ^ 2 := by
  simp [quadPolySeries_def]

/-- Specialization `quadPolySeries 1 0 1 = 1 + X²`. -/
theorem quadPolySeries_one_zero_one :
    quadPolySeries 1 0 1 = 1 + (PowerSeries.X : ℝ⟦X⟧) ^ 2 := by
  simp [quadPolySeries_def]

/-- Whenever the discriminant `g₁² - 4 g₀ g₂` is strictly negative, the quadratic formal power
series `g₀ + g₁ X + g₂ X²` has no real roots and therefore does not have a Pólya frequency
coefficient sequence. -/
theorem not_isPolyaFreq_quadPolySeries_of_discriminant_neg {g₀ g₁ g₂ : ℝ}
    (hdisc : g₁ ^ 2 - 4 * g₀ * g₂ < 0) :
    ¬ IsPolyaFreq (fun n ↦ PowerSeries.coeff n (quadPolySeries g₀ g₁ g₂)) := by
  intro hpf
  let p : ℝ[X] := Polynomial.C g₀ + Polynomial.C g₁ * Polynomial.X +
    Polynomial.C g₂ * Polynomial.X ^ 2
  have hp_coeff0 : p.coeff 0 = g₀ := by
    simp [p]
  have hp_coeff1 : p.coeff 1 = g₁ := by
    simp [p, Polynomial.coeff_X_pow]
  have hp_coeff2 : p.coeff 2 = g₂ := by
    simp [p, Polynomial.coeff_X_pow]
  have hp_coeff_gt : ∀ k : ℕ, 2 < k → p.coeff k = 0 := fun k hk ↦ by
    have hk0 : k ≠ 0 := by omega
    have hk1 : (1 : ℕ) ≠ k := by omega
    have hk2 : k ≠ 2 := by omega
    simp [p, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow, hk0, hk1, hk2]
  have heq : p.coeff = fun n ↦ PowerSeries.coeff n (quadPolySeries g₀ g₁ g₂) := by
    ext n
    rcases n with _ | _ | _ | m
    · simp [hp_coeff0]
    · simp [hp_coeff1]
    · simp [hp_coeff2]
    · rw [coeff_add_three_quadPolySeries]
      exact hp_coeff_gt (m + 3) (by omega)
  have hg₂_ne : g₂ ≠ 0 := by
    intro hg₂0
    have hsq : 0 ≤ g₁ ^ 2 := sq_nonneg g₁
    linarith [show 4 * g₀ * g₂ = 0 by rw [hg₂0]; ring]
  have hp0 : p ≠ 0 := by
    intro hpz
    apply hg₂_ne
    simpa [hp_coeff2] using congrArg (fun q : ℝ[X] ↦ q.coeff 2) hpz
  have hdeg_le : p.natDegree ≤ 2 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hp_coeff_gt
  have hdeg : p.natDegree = 2 :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (hp_coeff2.symm ▸ hg₂_ne))
  have hreal : p.IsNonposRealRooted :=
    Polynomial.isNonposRealRooted_of_isPolyaFreq_coeff hp0 (heq ▸ hpf)
  have hlen : p.sortedRootsDesc.length = 2 :=
    (Polynomial.length_sortedRootsDesc_of_splits hreal.splits).trans hdeg
  have hpos_len : 0 < p.sortedRootsDesc.length := by omega
  let r : ℝ := p.sortedRootsDesc[0]
  have hmem : r ∈ p.roots :=
    Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem hpos_len)
  have heval : p.eval r = 0 := Polynomial.isRoot_of_mem_roots hmem
  have hcomp : (2 * g₂ * r + g₁) ^ 2 - (g₁ ^ 2 - 4 * g₀ * g₂) = 4 * g₂ * p.eval r := by
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  rw [heval, mul_zero] at hcomp
  have hsq : 0 ≤ (2 * g₂ * r + g₁) ^ 2 := sq_nonneg _
  linarith

/-! ### 2. Sharp Order-2 Total Nonnegativity (`TP₂`) Characterization -/

private lemma coeff_X_pow_mul_geomShiftSeries (α : ℝ) (i c : ℕ) :
    PowerSeries.coeff i (PowerSeries.X ^ c * geomShiftSeries α) =
      if c + 1 ≤ i then α ^ (i - (c + 1)) else 0 := by
  rw [geomShiftSeries_def, ← mul_assoc, ← pow_succ, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · exact coeff_invOneSubSmulX α (i - (c + 1))
  · rfl

private lemma quasiRiordanMatrix_quadPoly_geomShift_entry_nonneg {α g₀ g₁ g₂ : ℝ}
    (hα : 0 ≤ α) (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (i j : ℕ) :
    0 ≤ quasiRiordanMatrix (quadPolySeries g₀ g₁ g₂) (geomShiftSeries α) i j := by
  cases j with
  | zero =>
    rcases i with _ | _ | _ | m
    · simpa using hg₀
    · simpa using hg₁
    · simpa using hg₂
    · simp
  | succ c =>
    rw [quasiRiordanMatrix_apply_succ, coeff_X_pow_mul_geomShiftSeries]
    split_ifs
    · exact pow_nonneg hα _
    · exact le_rfl

/-- For `0 ≤ α`, the Toeplitz quasi-Riordan matrix `[1, X (1 - α X)⁻¹]` is totally
nonnegative. -/
theorem isTotallyNonneg_quasiRiordanMatrix_one_geomShift {α : ℝ} (hα : 0 ≤ α) :
    (quasiRiordanMatrix 1 (geomShiftSeries α)).IsTotallyNonneg := by
  have hf0 : PowerSeries.constantCoeff (geomShiftSeries α) = 0 :=
    constantCoeff_geomShiftSeries α
  have hf1 : PowerSeries.coeff 1 (geomShiftSeries α) ≠ 0 := by simp
  exact ((toeplitz_case_tfae hf0 hf1).out 1 3).mp (isPolyaFreq_coeff_geomShiftSeries hα)

/-- The `2 × 2` minor of `[g₀ + g₁ X + g₂ X², X (1 - α X)⁻¹]` on rows `(1, 2)` and columns
`(0, 1)` equals `g₁ * α - g₂`. -/
theorem quadPoly_geomShift_minor_12_01 (g₀ g₁ g₂ α : ℝ) :
    ((quasiRiordanMatrix (quadPolySeries g₀ g₁ g₂) (geomShiftSeries α)).submatrix
      ![1, 2] ![0, 1]).det = g₁ * α - g₂ := by
  rw [Matrix.det_fin_two]
  simp

/-- **Sharp order-`2` total nonnegativity criterion for `[g₀ + g₁ X + g₂ X², X (1 - α X)⁻¹]`.**
For `0 < α` and `0 ≤ g₀, g₁, g₂`, the quasi-Riordan matrix
`[g₀ + g₁ X + g₂ X², X (1 - α X)⁻¹]` is totally nonnegative of order `2` (`TP₂`) if and only if
`0 ≤ g₁ * α - g₂`. -/
theorem isTotallyNonnegOfOrder_two_quadPoly_geomShift_iff {α g₀ g₁ g₂ : ℝ}
    (hα : 0 < α) (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    (quasiRiordanMatrix (quadPolySeries g₀ g₁ g₂)
        (geomShiftSeries α)).IsTotallyNonnegOfOrder 2 ↔
      0 ≤ g₁ * α - g₂ := by
  let R := quasiRiordanMatrix (quadPolySeries g₀ g₁ g₂) (geomShiftSeries α)
  change R.IsTotallyNonnegOfOrder 2 ↔ 0 ≤ g₁ * α - g₂
  constructor
  · intro hTP2
    have hdet := hTP2 (le_refl 2) (by decide : StrictMono (![1, 2] : Fin 2 → ℕ))
      (by decide : StrictMono (![0, 1] : Fin 2 → ℕ))
    rwa [quadPoly_geomShift_minor_12_01] at hdet
  · intro hcond k hk rows cols hr hc
    rcases k with _ | _ | _ | k'
    · simp
    · rw [Matrix.det_fin_one]
      exact quasiRiordanMatrix_quadPoly_geomShift_entry_nonneg hα.le hg₀ hg₁ hg₂
        (rows 0) (cols 0)
    · by_cases hc0 : cols 0 = 0
      · have hc1_pos : 0 < cols 1 := by
          have hlt := hc (by decide : (0 : Fin 2) < 1)
          omega
        obtain ⟨c, hc1⟩ : ∃ c : ℕ, cols 1 = c + 1 := ⟨cols 1 - 1, by omega⟩
        have hr_lt : rows 0 < rows 1 := hr (by decide : (0 : Fin 2) < 1)
        rw [Matrix.det_fin_two]
        dsimp only [Matrix.submatrix_apply]
        rw [hc0, hc1]
        by_cases hr0 : rows 0 = 0
        · have hz : R 0 (c + 1) = 0 := by simp [R]
          rw [hr0, hz, zero_mul, sub_zero]
          exact mul_nonneg
            (quasiRiordanMatrix_quadPoly_geomShift_entry_nonneg hα.le hg₀ hg₁ hg₂ 0 0)
            (quasiRiordanMatrix_quadPoly_geomShift_entry_nonneg hα.le hg₀ hg₁ hg₂
              (rows 1) (c + 1))
        · by_cases hr1 : 3 ≤ rows 1
          · obtain ⟨m, hm⟩ : ∃ m : ℕ, rows 1 = m + 3 := ⟨rows 1 - 3, by omega⟩
            have hz : R (m + 3) 0 = 0 := by simp [R]
            rw [hm, hz, mul_zero, sub_zero]
            exact mul_nonneg
              (quasiRiordanMatrix_quadPoly_geomShift_entry_nonneg hα.le hg₀ hg₁ hg₂ (rows 0) 0)
              (quasiRiordanMatrix_quadPoly_geomShift_entry_nonneg hα.le hg₀ hg₁ hg₂
                (m + 3) (c + 1))
          · have hr0_eq : rows 0 = 1 := by omega
            have hr1_eq : rows 1 = 2 := by omega
            rw [hr0_eq, hr1_eq]
            rcases c with _ | _ | c'
            · simp only [R, quasiRiordanMatrix_apply_zero, coeff_one_quadPolySeries,
                coeff_two_quadPolySeries, quasiRiordanMatrix_apply_succ,
                coeff_X_pow_mul_geomShiftSeries]
              norm_num
              linarith
            · simp only [R, quasiRiordanMatrix_apply_zero, coeff_one_quadPolySeries,
                coeff_two_quadPolySeries, quasiRiordanMatrix_apply_succ,
                coeff_X_pow_mul_geomShiftSeries]
              norm_num
              exact hg₁
            · have h1 : ¬ (c' + 3 ≤ 1) := by omega
              have h2 : ¬ (c' + 3 ≤ 2) := by omega
              simp [R, coeff_X_pow_mul_geomShiftSeries, h1, h2]
      · have hc_pos : ∀ b : Fin 2, 0 < cols b := fun b ↦
          lt_of_lt_of_le (Nat.pos_of_ne_zero hc0) (hc.monotone (Fin.zero_le b))
        have hsub : R.submatrix rows cols =
            (quasiRiordanMatrix 1 (geomShiftSeries α)).submatrix rows cols := by
          ext a b
          obtain ⟨c, hcb⟩ : ∃ c : ℕ, cols b = c + 1 := ⟨cols b - 1, by have := hc_pos b; omega⟩
          simp [R, hcb, quasiRiordanMatrix_apply_succ]
        rw [hsub]
        exact isTotallyNonneg_quasiRiordanMatrix_one_geomShift hα.le hr hc
    · omega

/-- Repaired order-`2` statement for quadratic-geometric quasi-Riordan arrays: whenever `0 < α`,
`0 < g₀, g₁, g₂`, `g₁² - 4 g₀ g₂ < 0`, and `0 ≤ g₁ * α - g₂`, the quasi-Riordan matrix
`[g₀ + g₁ X + g₂ X², X (1 - α X)⁻¹]` is totally nonnegative of order `2`, even though
`g₀ + g₁ X + g₂ X²` is not a Pólya frequency formal power series. -/
theorem cor_g_not_isTotallyNonnegOfOrder_two {α g₀ g₁ g₂ : ℝ}
    (hα : 0 < α) (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hdisc : g₁ ^ 2 - 4 * g₀ * g₂ < 0) (hcond : 0 ≤ g₁ * α - g₂) :
    (quasiRiordanMatrix (quadPolySeries g₀ g₁ g₂)
        (geomShiftSeries α)).IsTotallyNonnegOfOrder 2 ∧
      ¬ IsPolyaFreq (fun n ↦ PowerSeries.coeff n (quadPolySeries g₀ g₁ g₂)) :=
  ⟨(isTotallyNonnegOfOrder_two_quadPoly_geomShift_iff hα hg₀.le hg₁.le hg₂.le).mpr hcond,
    not_isPolyaFreq_quadPolySeries_of_discriminant_neg hdisc⟩

/-! ### 3. Exact `3 × 3` Minor Formula and Universal Refutation of `TP_∞` -/

/-- For all `g₀, g₁, g₂, α ∈ ℝ`, the `3 × 3` minor of `[g₀ + g₁ X + g₂ X², X (1 - α X)⁻¹]` on
rows `(1, 2, 3)` and columns `(0, 1, 2)` equals `-g₂ * α`. -/
theorem quadPoly_geomShift_minor_123_012 (g₀ g₁ g₂ α : ℝ) :
    ((quasiRiordanMatrix (quadPolySeries g₀ g₁ g₂) (geomShiftSeries α)).submatrix
      ![1, 2, 3] ![0, 1, 2]).det = -g₂ * α := by
  have hg3 : PowerSeries.coeff 3 (quadPolySeries g₀ g₁ g₂) = 0 :=
    coeff_add_three_quadPolySeries g₀ g₁ g₂ 0
  rw [Matrix.det_fin_three]
  simp [hg3]
  ring

/-- Whenever `0 < α` and `0 < g₂`, the quasi-Riordan matrix
`[g₀ + g₁ X + g₂ X², X (1 - α X)⁻¹]` is not totally nonnegative of order `3`. -/
theorem not_isTotallyNonnegOfOrder_three_quadPoly_geomShift {α g₀ g₁ g₂ : ℝ}
    (hα : 0 < α) (hg₂ : 0 < g₂) :
    ¬ (quasiRiordanMatrix (quadPolySeries g₀ g₁ g₂)
        (geomShiftSeries α)).IsTotallyNonnegOfOrder 3 := by
  intro hTP3
  have hdet := hTP3 (le_refl 3) (by decide : StrictMono (![1, 2, 3] : Fin 3 → ℕ))
    (by decide : StrictMono (![0, 1, 2] : Fin 3 → ℕ))
  rw [quadPoly_geomShift_minor_123_012] at hdet
  nlinarith

/-- Whenever `0 < α` and `0 < g₂`, the quasi-Riordan matrix
`[g₀ + g₁ X + g₂ X², X (1 - α X)⁻¹]` is not totally nonnegative (`TP_∞`). In particular, no
parameter tuple `(α, g₀, g₁, g₂)` with `α > 0` and `g₂ > 0` yields a totally nonnegative
quasi-Riordan array `[g₀ + g₁ X + g₂ X², X (1 - α X)⁻¹]`. -/
theorem not_isTotallyNonneg_quadPoly_geomShift {α g₀ g₁ g₂ : ℝ}
    (hα : 0 < α) (hg₂ : 0 < g₂) :
    ¬ (quasiRiordanMatrix (quadPolySeries g₀ g₁ g₂) (geomShiftSeries α)).IsTotallyNonneg := by
  intro hTP
  exact not_isTotallyNonnegOfOrder_three_quadPoly_geomShift hα hg₂
    (((Matrix.isTotallyNonnegRect_iff_isTotallyNonneg _).mpr hTP).ofOrder 3)

/-! ### 4. Concrete Array `[1 + X + X², X (1 - 2 X)⁻¹]` -/

/-- Proper quasi-Riordan array `[1 + X + X², X (1 - 2 X)⁻¹]` over `ℝ`. -/
noncomputable def exGNotArray : QuasiRiordanArray ℝ where
  g := quadPolySeries 1 1 1
  f := geomShiftSeries 2
  isUnit_constantCoeff_g := by simp
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by simp

/-- First generating series of `exGNotArray`. -/
@[simp, grind =]
theorem exGNotArray_g : exGNotArray.g = quadPolySeries 1 1 1 := by
  rfl

/-- Second generating series of `exGNotArray`. -/
@[simp, grind =]
theorem exGNotArray_f : exGNotArray.f = geomShiftSeries 2 := by
  rfl

/-- The second generating series `f(t) = t / (1 - 2t)` of `exGNotArray` is a Pólya frequency
formal power series. -/
theorem isPolyaFreq_exGNot_f :
    IsPolyaFreq (fun n ↦ PowerSeries.coeff n exGNotArray.f) := by
  rw [exGNotArray_f]
  exact isPolyaFreq_coeff_geomShiftSeries (by norm_num)

/-- The first generating series `g(t) = 1 + t + t²` of `exGNotArray` is not a Pólya frequency
formal power series. -/
theorem not_isPolyaFreq_exGNot_g :
    ¬ IsPolyaFreq (fun n ↦ PowerSeries.coeff n exGNotArray.g) := by
  rw [exGNotArray_g]
  exact not_isPolyaFreq_quadPolySeries_of_discriminant_neg (by norm_num)

/-- The quasi-Riordan matrix `[1 + X + X², X (1 - 2 X)⁻¹]` is totally nonnegative of order
`2`. -/
theorem isTotallyNonnegOfOrder_two_exGNot :
    exGNotArray.toMatrix.IsTotallyNonnegOfOrder 2 := by
  rw [QuasiRiordanArray.toMatrix_def, exGNotArray_g, exGNotArray_f,
    isTotallyNonnegOfOrder_two_quadPoly_geomShift_iff (by norm_num)
      zero_le_one zero_le_one zero_le_one]
  norm_num

/-- The `2 × 2` minor of `exGNotArray` on rows `(1, 2)` and columns `(0, 1)` equals `1`. -/
theorem exGNot_minor_12_01 :
    (exGNotArray.toMatrix.submatrix ![1, 2] ![0, 1]).det = 1 := by
  rw [QuasiRiordanArray.toMatrix_def, exGNotArray_g, exGNotArray_f,
    quadPoly_geomShift_minor_12_01]
  norm_num

/-- The `2 × 2` minor of `exGNotArray` on rows `(1, 2)` and columns `(0, 2)` equals `1`. -/
theorem exGNot_minor_12_02 :
    (exGNotArray.toMatrix.submatrix ![1, 2] ![0, 2]).det = 1 := by
  rw [QuasiRiordanArray.toMatrix_def, exGNotArray_g, exGNotArray_f, Matrix.det_fin_two]
  simp

/-- Every `2 × 2` minor of `exGNotArray` on rows `(1, 2)` and columns `(0, k + 3)` vanishes. -/
theorem exGNot_minor_12_0_add_three (k : ℕ) :
    (exGNotArray.toMatrix.submatrix ![1, 2] ![0, k + 3]).det = 0 := by
  have h1 : ¬ (k + 3 ≤ 1) := by omega
  have h2 : ¬ (k + 3 ≤ 2) := by omega
  rw [QuasiRiordanArray.toMatrix_def, exGNotArray_g, exGNotArray_f, Matrix.det_fin_two]
  simp [coeff_X_pow_mul_geomShiftSeries, h1, h2]

/-- The `2 × 2` minor of `exGNotArray` on rows `(1, 2)` and columns `(0, 3)` equals `0`. -/
theorem exGNot_minor_12_03 :
    (exGNotArray.toMatrix.submatrix ![1, 2] ![0, 3]).det = 0 :=
  exGNot_minor_12_0_add_three 0

/-- The `3 × 3` minor of `exGNotArray` on rows `(1, 2, 3)` and columns `(0, 1, 2)` equals
`-2`. -/
theorem exGNot_minor_123_012 :
    (exGNotArray.toMatrix.submatrix ![1, 2, 3] ![0, 1, 2]).det = -2 := by
  rw [QuasiRiordanArray.toMatrix_def, exGNotArray_g, exGNotArray_f,
    quadPoly_geomShift_minor_123_012]
  norm_num

/-- The quasi-Riordan array `[1 + X + X², X (1 - 2 X)⁻¹]` is not totally nonnegative of order
`3`. -/
theorem not_isTotallyNonnegOfOrder_three_exGNot :
    ¬ exGNotArray.toMatrix.IsTotallyNonnegOfOrder 3 := by
  rw [QuasiRiordanArray.toMatrix_def, exGNotArray_g, exGNotArray_f]
  exact not_isTotallyNonnegOfOrder_three_quadPoly_geomShift (by norm_num) zero_lt_one

/-- Despite having nonnegative minors of orders `1` and `2`, the quasi-Riordan array
`[1 + X + X², X (1 - 2 X)⁻¹]` is not totally nonnegative (`TP_∞`). -/
theorem not_isTotallyNonneg_exGNot :
    ¬ exGNotArray.toMatrix.IsTotallyNonneg := by
  rw [QuasiRiordanArray.toMatrix_def, exGNotArray_g, exGNotArray_f]
  exact not_isTotallyNonneg_quadPoly_geomShift (by norm_num) zero_lt_one

/-! ### 5. Closing Remark on `[1 + X², f(X)]` -/

/-- For every formal power series `f ∈ ℝ⟦X⟧`, the `2 × 2` minor of `[1 + X², f]` on rows
`(1, 2)` and columns `(0, 1)` equals `-[X¹] f`. -/
theorem oneAddXSq_minor_12_01 (f : ℝ⟦X⟧) :
    ((quasiRiordanMatrix (1 + (PowerSeries.X : ℝ⟦X⟧) ^ 2) f).submatrix ![1, 2] ![0, 1]).det =
      -PowerSeries.coeff 1 f := by
  have hg1 : PowerSeries.coeff 1 (1 + (PowerSeries.X : ℝ⟦X⟧) ^ 2) = 0 := by
    rw [← quadPolySeries_one_zero_one, coeff_one_quadPolySeries]
  have hg2 : PowerSeries.coeff 2 (1 + (PowerSeries.X : ℝ⟦X⟧) ^ 2) = 1 := by
    rw [← quadPolySeries_one_zero_one, coeff_two_quadPolySeries]
  rw [Matrix.det_fin_two]
  simp [hg1, hg2]

/-- Whenever `0 < [X¹] f`, the quasi-Riordan matrix `[1 + X², f]` is not totally nonnegative of
order `2`. -/
theorem not_isTotallyNonnegOfOrder_two_oneAddXSq {f : ℝ⟦X⟧}
    (hf₁ : 0 < PowerSeries.coeff 1 f) :
    ¬ (quasiRiordanMatrix (1 + (PowerSeries.X : ℝ⟦X⟧) ^ 2) f).IsTotallyNonnegOfOrder 2 := by
  intro hTP2
  have hdet := hTP2 (le_refl 2) (by decide : StrictMono (![1, 2] : Fin 2 → ℕ))
    (by decide : StrictMono (![0, 1] : Fin 2 → ℕ))
  rw [oneAddXSq_minor_12_01] at hdet
  linarith

/-- Whenever `0 < [X¹] f`, the quasi-Riordan matrix `[1 + X², f]` is not totally nonnegative. -/
theorem not_isTotallyNonneg_oneAddXSq {f : ℝ⟦X⟧}
    (hf₁ : 0 < PowerSeries.coeff 1 f) :
    ¬ (quasiRiordanMatrix (1 + (PowerSeries.X : ℝ⟦X⟧) ^ 2) f).IsTotallyNonneg := by
  intro hTP
  exact not_isTotallyNonnegOfOrder_two_oneAddXSq hf₁
    (((Matrix.isTotallyNonnegRect_iff_isTotallyNonneg _).mpr hTP).ofOrder 2)

end Papers.arxiv_2406_07120
