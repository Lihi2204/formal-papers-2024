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

public import Papers.arxiv_2406_03774.Section3

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Section 3.3–3.4: Parametric Tridiagonal Families `AZW₁`–`AZW₄` and Converse Counterexample

This module formalizes Subsections 3.3 and 3.4 of Tian-Xiao He and Roksana Słowik,
*Total Positivity of Almost-Riordan Arrays* (`arXiv:2406.03774v1`):
- **Example 3.6 (`\label{ex:delta=0_e1}`, `AZW₁(α, β)`)**: exact `↔` characterization
  `0 ≤ α ∧ 0 ≤ β ∧ 2 ≤ α * (1 - β)` and total nonnegativity of the concrete arrays at
  `(α, β) = (2, 0)` and `(4, 1/3)`.
- **Example 3.7 (`\label{ex:delta=0_e2}`, `AZW₂(α, β)`)**: exact `↔` characterization
  `0 ≤ α ∧ 0 ≤ β ∧ β ≤ α / 4` and total nonnegativity at `(α, β) = (1, 1/4)` and `(1/2, 1/16)`.
- **Example 3.8 (`\label{ex:delta>0_e1}`, `AZW₃(α, β)`, `α > 2`)**: counterexample at
  `(α, β) = (3, 2/3)` to the literal upper bound `β ≤ 1 - 1/α`, sharp `↔` characterization
  `0 ≤ β ∧ β ≤ 1 - 2 / (α + √(α^2 - 4))`, and total nonnegativity at `(3, 0)` and `(4, 1/3)`.
- **Example 3.9 (`\label{ex:delta>0_e2}`, `AZW₄(α, β)`, `2 < α ≤ 3`)**: sufficiency of the
  paper's stated region `0 ≤ β ≤ 1 - α / 3`, sharp `↔` characterization
  `0 ≤ β ∧ β ≤ (α + √(α^2 - 4)) / 3` (with converse counterexample at `(3, 1/2)`), and total
  nonnegativity at `(3, 0)` and `(5/2, 1/24)`.
- **Example 3.10 (`Section 3.4, L1042–1080`)**: Pólya frequency property of `2 t + t^2`, total
  nonnegativity of `(d₀ + d₁ t | g(t), 2 t + t^2)` for Pólya frequency `g ∈ ℱ₀` and `d₀, d₁ ≥ 0`,
  and the explicit counterexample `(1 + 3 t | 1 + t, 2 t + t^2)` to the converse of Proposition
  3.1 (`f̄(t) = √(1 + t) - 1`, `A(t) = √(1 + t) + 1`, `a₂ = -1/8`, `z₁ = -2`, `w₁ = -9`).

All results are proved under standard Lean axioms.

## Main declarations

- **Subsection 3.3 (`AZW₁`–`AZW₄`)**:
  `Papers.arxiv_2406_03774.azw1ProductionMatrix`,
  `Papers.arxiv_2406_03774.azw1_isTotallyNonneg_iff`,
  `Papers.arxiv_2406_03774.azw1_concrete_arrays_tp`,
  `Papers.arxiv_2406_03774.azw2ProductionMatrix`,
  `Papers.arxiv_2406_03774.azw2_isTotallyNonneg_iff`,
  `Papers.arxiv_2406_03774.azw2_concrete_arrays_tp`,
  `Papers.arxiv_2406_03774.azw3ProductionMatrix`,
  `Papers.arxiv_2406_03774.azw3_literal_bound_counterexample`,
  `Papers.arxiv_2406_03774.azw3_isTotallyNonneg_iff`,
  `Papers.arxiv_2406_03774.azw3_concrete_arrays_tp`,
  `Papers.arxiv_2406_03774.azw4ProductionMatrix`,
  `Papers.arxiv_2406_03774.azw4_isTotallyNonneg_iff`,
  `Papers.arxiv_2406_03774.azw4_paper_region_sufficient`,
  `Papers.arxiv_2406_03774.azw4_literal_converse_counterexample`,
  `Papers.arxiv_2406_03774.azw4_concrete_arrays_tp`.
- **Subsection 3.4 (Counterexample to converse of Proposition 3.1)**:
  `Papers.arxiv_2406_03774.isPolyaFreqSeries_two_X_add_X_sq`,
  `Papers.arxiv_2406_03774.isTotallyNonneg_almostRiordan_linear_two_X_add_X_sq`,
  `Papers.arxiv_2406_03774.converse_prop_3_1_counterexampleArray`,
  `Papers.arxiv_2406_03774.converse_prop_3_1_counterexample`.

## Source correspondence

- `main.tex`, Section 3.3–3.4 (`arXiv:2406.03774v1`):
  - `\label{ex:delta=0_e1}` (L719–807): `azw1ProductionMatrix`, `azw1_isTotallyNonneg_iff`,
    `azw1_concrete_arrays_tp`.
  - `\label{ex:delta=0_e2}` (L809–884): `azw2ProductionMatrix`, `azw2_isTotallyNonneg_iff`,
    `azw2_concrete_arrays_tp`.
  - `\label{ex:delta>0_e1}` (L886–960): `azw3ProductionMatrix`,
    `azw3_literal_bound_counterexample`, `azw3_isTotallyNonneg_iff`, `azw3_concrete_arrays_tp`.
  - `\label{ex:delta>0_e2}` (L962–1033): `azw4ProductionMatrix`, `azw4_isTotallyNonneg_iff`,
    `azw4_paper_region_sufficient`, `azw4_literal_converse_counterexample`,
    `azw4_concrete_arrays_tp`.
  - Unlabelled Example in Subsection 3.4 (L1042–1080): `isPolyaFreqSeries_two_X_add_X_sq`,
    `isTotallyNonneg_almostRiordan_linear_two_X_add_X_sq`,
    `converse_prop_3_1_counterexampleArray`, `converse_prop_3_1_counterexample`.

## Formalization Notes

In Examples 3.8 and 3.9, substituting Theorem 3.5's unadjusted `a₁` inequality gave `0 ≤ β ≤ 1 -
1/α` (`AZW₃`) and `0 ≤ β ≤ 1 - α/3` (`AZW₄`), whereas the exact feasible regions are
`0 ≤ β ≤ 1 - 2 / (α + √(α^2 - 4))` and `0 ≤ β ≤ (α + √(α^2 - 4)) / 3`. All eight concrete numerical
parameter pairs in Examples 3.6–3.9 lie inside the true feasible regions and produce genuinely
totally nonnegative almost-Riordan arrays; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_03774

open Combinatorics
open PaperLib (IsPolyaFreq)
open scoped PowerSeries Polynomial Matrix BigOperators

/-! ### 1. Example 3.6 (`AZW₁`): `A = 1 + α t + (α^2 / 4) t^2`, `Z = 1 + t + t^2`, `W = 1 + β t` -/

/-- Production matrix `J` for the family `AZW₁(α, β)` (`Example 3.6). -/
noncomputable def azw1ProductionMatrix (α β : ℝ) : Matrix ℕ ℕ ℝ :=
  tridiagProductionMatrix 1 α (α ^ 2 / 4) 1 1 1 1 β

theorem azw1ProductionMatrix_def (α β : ℝ) :
    azw1ProductionMatrix α β = tridiagProductionMatrix 1 α (α ^ 2 / 4) 1 1 1 1 β := by
  rfl

/-- **Example 3.6 (`\label{ex:delta=0_e1}`, L729–733).** For all `α, β : ℝ`, the production matrix
`azw1ProductionMatrix α β` is totally nonnegative if and only if `0 ≤ α`, `0 ≤ β`, and
`2 ≤ α * (1 - β)`, in which case the reconstructed `(d | g, f)` (`d₀ = 1`) is also totally
nonnegative. -/
theorem azw1_isTotallyNonneg_iff (α β : ℝ) :
    (azw1ProductionMatrix α β).IsTotallyNonneg ↔
      0 ≤ α ∧ 0 ≤ β ∧ 2 ≤ α * (1 - β) := by
  refine ⟨fun hJ ↦ ?_, fun ⟨hα, hβ, hcond⟩ ↦ ?_⟩
  · have hrect : (azw1ProductionMatrix α β).IsTotallyNonnegRect := hJ
    have hα : 0 ≤ α := by
      simpa [azw1ProductionMatrix_def, tridiagProductionMatrix_def] using hrect.entry_nonneg 2 2
    have hβ : 0 ≤ β := by
      simpa [azw1ProductionMatrix_def, tridiagProductionMatrix_def] using hrect.entry_nonneg 1 0
    have hiff := (isTotallyNonneg_tridiagProductionMatrix_iff_of_w0_pos
      zero_le_one hα (by positivity) zero_le_one zero_le_one zero_le_one zero_lt_one hβ).mp hJ
    rw [tridiagCharRootPos_of_discrim_zero (by ring)] at hiff
    exact ⟨hα, hβ, by linarith [hiff.2.2]⟩
  · have h1β : 0 ≤ 1 - β := by
      by_contra hneg
      push Not at hneg
      have : α * (1 - β) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα hneg.le
      linarith
    rw [azw1ProductionMatrix_def,
      isTotallyNonneg_tridiagProductionMatrix_iff_of_w0_pos
        zero_le_one hα (by positivity) zero_le_one zero_le_one zero_le_one zero_lt_one hβ,
      tridiagCharRootPos_of_discrim_zero (by ring)]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Concrete instances `(α, β) = (2, 0)` and `(α, β) = (4, 1/3)` in **Example 3.6 (`L756–807`)**:
both production matrices and reconstructed almost-Riordan arrays (`d₀ = 1`) are totally
nonnegative. -/
theorem azw1_concrete_arrays_tp :
    (azw1ProductionMatrix 2 0).IsTotallyNonneg ∧
    (almostRiordanMatrix
      (tridiagReconstructD 1 2 1 1 1 1 1 0 1)
      (tridiagReconstructG 1 2 1 1 1 1 1 0 1)
      (tridiagReconstructF 1 2 1)).IsTotallyNonneg ∧
    (azw1ProductionMatrix 4 (1 / 3)).IsTotallyNonneg ∧
    (almostRiordanMatrix
      (tridiagReconstructD 1 4 4 1 1 1 1 (1 / 3) 1)
      (tridiagReconstructG 1 4 4 1 1 1 1 (1 / 3) 1)
      (tridiagReconstructF 1 4 4)).IsTotallyNonneg := by
  have hJ1 : (azw1ProductionMatrix 2 0).IsTotallyNonneg := by
    rw [azw1_isTotallyNonneg_iff]; norm_num
  have hJ2 : (azw1ProductionMatrix 4 (1 / 3)).IsTotallyNonneg := by
    rw [azw1_isTotallyNonneg_iff]; norm_num
  have hR1 : (almostRiordanMatrix
      (tridiagReconstructD 1 2 1 1 1 1 1 0 1)
      (tridiagReconstructG 1 2 1 1 1 1 1 0 1)
      (tridiagReconstructF 1 2 1)).IsTotallyNonneg := by
    obtain ⟨hf0, _, _, _, _, _, _, hd0, _⟩ := tridiagReconstruct_formulas 1 2 1 1 1 1 1 0 1
    have hprod := tridiagReconstruct_ltMul_productionMatrix 1 2 1 1 1 1 1 0 1
    rw [tridiagProductionMatrix_def] at hprod
    have hJ1' : (quasiRiordanProductionMatrix (twoTermSeq (1 : ℝ) 0)
        (threeTermSeq 1 1 1) (threeTermSeq 1 2 1)).IsTotallyNonneg := by
      have heq : (2 : ℝ) ^ 2 / 4 = 1 := by norm_num
      simpa [azw1ProductionMatrix, tridiagProductionMatrix_def, heq] using hJ1
    exact (isTotallyNonneg_almostRiordan_and_riordan_of_productionMatrix
      hf0 (by linarith) hprod hJ1').1
  have hR2 : (almostRiordanMatrix
      (tridiagReconstructD 1 4 4 1 1 1 1 (1 / 3) 1)
      (tridiagReconstructG 1 4 4 1 1 1 1 (1 / 3) 1)
      (tridiagReconstructF 1 4 4)).IsTotallyNonneg := by
    obtain ⟨hf0, _, _, _, _, _, _, hd0, _⟩ :=
      tridiagReconstruct_formulas 1 4 4 1 1 1 1 (1 / 3) 1
    have hprod := tridiagReconstruct_ltMul_productionMatrix 1 4 4 1 1 1 1 (1 / 3) 1
    rw [tridiagProductionMatrix_def] at hprod
    have hJ2' : (quasiRiordanProductionMatrix (twoTermSeq (1 : ℝ) (1 / 3))
        (threeTermSeq 1 1 1) (threeTermSeq 1 4 4)).IsTotallyNonneg := by
      have heq : (4 : ℝ) ^ 2 / 4 = 4 := by norm_num
      simpa [azw1ProductionMatrix, tridiagProductionMatrix_def, heq] using hJ2
    exact (isTotallyNonneg_almostRiordan_and_riordan_of_productionMatrix
      hf0 (by linarith) hprod hJ2').1
  exact ⟨hJ1, hR1, hJ2, hR2⟩

/-! ### 2. Example 3.7 (`AZW₂`): `A = 1 + α t + α^2 t^2 / 4`, `Z = 1 + t + β t^2`, `W = 1 + t/2` -/

/-- Production matrix `J` for the family `AZW₂(α, β)` (`Example 3.7). -/
noncomputable def azw2ProductionMatrix (α β : ℝ) : Matrix ℕ ℕ ℝ :=
  tridiagProductionMatrix 1 α (α ^ 2 / 4) 1 1 β 1 (1 / 2)

theorem azw2ProductionMatrix_def (α β : ℝ) :
    azw2ProductionMatrix α β = tridiagProductionMatrix 1 α (α ^ 2 / 4) 1 1 β 1 (1 / 2) := by
  rfl

/-- **Example 3.7 (`\label{ex:delta=0_e2}`, L819–822).** For all `α, β : ℝ`, the production matrix
`azw2ProductionMatrix α β` is totally nonnegative if and only if `0 ≤ α`, `0 ≤ β`, and
`β ≤ α / 4`. -/
theorem azw2_isTotallyNonneg_iff (α β : ℝ) :
    (azw2ProductionMatrix α β).IsTotallyNonneg ↔
      0 ≤ α ∧ 0 ≤ β ∧ β ≤ α / 4 := by
  refine ⟨fun hJ ↦ ?_, fun ⟨hα, hβ, hcond⟩ ↦ ?_⟩
  · have hrect : (azw2ProductionMatrix α β).IsTotallyNonnegRect := hJ
    have hα : 0 ≤ α := by
      simpa [azw2ProductionMatrix, tridiagProductionMatrix_def] using hrect.entry_nonneg 2 2
    have hβ : 0 ≤ β := by
      simpa [azw2ProductionMatrix, tridiagProductionMatrix_def] using hrect.entry_nonneg 2 1
    have hiff := (isTotallyNonneg_tridiagProductionMatrix_iff_of_w0_pos
      zero_le_one hα (by positivity) zero_le_one zero_le_one hβ zero_lt_one (by norm_num)).mp hJ
    rw [tridiagCharRootPos_of_discrim_zero (by ring)] at hiff
    exact ⟨hα, hβ, by linarith [hiff.2.2]⟩
  · rw [azw2ProductionMatrix_def,
      isTotallyNonneg_tridiagProductionMatrix_iff_of_w0_pos
        zero_le_one hα (by positivity) zero_le_one zero_le_one hβ zero_lt_one (by norm_num),
      tridiagCharRootPos_of_discrim_zero (by ring)]
    exact ⟨by linarith, by norm_num, by linarith⟩

/-- Concrete instances `(α, β) = (1, 1/4)` and `(1/2, 1/16)` in **Example 3.7 (`L841–884`)**:
both production matrices and reconstructed almost-Riordan arrays (`d₀ = 1`) are totally
nonnegative. -/
theorem azw2_concrete_arrays_tp :
    (azw2ProductionMatrix 1 (1 / 4)).IsTotallyNonneg ∧
    (almostRiordanMatrix
      (tridiagReconstructD 1 1 (1 / 4) 1 1 (1 / 4) 1 (1 / 2) 1)
      (tridiagReconstructG 1 1 (1 / 4) 1 1 (1 / 4) 1 (1 / 2) 1)
      (tridiagReconstructF 1 1 (1 / 4))).IsTotallyNonneg ∧
    (azw2ProductionMatrix (1 / 2) (1 / 16)).IsTotallyNonneg ∧
    (almostRiordanMatrix
      (tridiagReconstructD 1 (1 / 2) (1 / 16) 1 1 (1 / 16) 1 (1 / 2) 1)
      (tridiagReconstructG 1 (1 / 2) (1 / 16) 1 1 (1 / 16) 1 (1 / 2) 1)
      (tridiagReconstructF 1 (1 / 2) (1 / 16))).IsTotallyNonneg := by
  have hJ1 : (azw2ProductionMatrix 1 (1 / 4)).IsTotallyNonneg := by
    rw [azw2_isTotallyNonneg_iff]; norm_num
  have hJ2 : (azw2ProductionMatrix (1 / 2) (1 / 16)).IsTotallyNonneg := by
    rw [azw2_isTotallyNonneg_iff]; norm_num
  have hR1 : (almostRiordanMatrix
      (tridiagReconstructD 1 1 (1 / 4) 1 1 (1 / 4) 1 (1 / 2) 1)
      (tridiagReconstructG 1 1 (1 / 4) 1 1 (1 / 4) 1 (1 / 2) 1)
      (tridiagReconstructF 1 1 (1 / 4))).IsTotallyNonneg := by
    obtain ⟨hf0, _, _, _, _, _, _, hd0, _⟩ :=
      tridiagReconstruct_formulas 1 1 (1 / 4) 1 1 (1 / 4) 1 (1 / 2) 1
    have hprod := tridiagReconstruct_ltMul_productionMatrix 1 1 (1 / 4) 1 1 (1 / 4) 1 (1 / 2) 1
    rw [tridiagProductionMatrix_def] at hprod
    have hJ1' : (quasiRiordanProductionMatrix (twoTermSeq (1 : ℝ) (1 / 2))
        (threeTermSeq 1 1 (1 / 4)) (threeTermSeq 1 1 (1 / 4))).IsTotallyNonneg := by
      have heq : (1 : ℝ) ^ 2 / 4 = 1 / 4 := by norm_num
      simpa [azw2ProductionMatrix, tridiagProductionMatrix_def, heq] using hJ1
    exact (isTotallyNonneg_almostRiordan_and_riordan_of_productionMatrix
      hf0 (by linarith) hprod hJ1').1
  have hR2 : (almostRiordanMatrix
      (tridiagReconstructD 1 (1 / 2) (1 / 16) 1 1 (1 / 16) 1 (1 / 2) 1)
      (tridiagReconstructG 1 (1 / 2) (1 / 16) 1 1 (1 / 16) 1 (1 / 2) 1)
      (tridiagReconstructF 1 (1 / 2) (1 / 16))).IsTotallyNonneg := by
    obtain ⟨hf0, _, _, _, _, _, _, hd0, _⟩ :=
      tridiagReconstruct_formulas 1 (1 / 2) (1 / 16) 1 1 (1 / 16) 1 (1 / 2) 1
    have hprod :=
      tridiagReconstruct_ltMul_productionMatrix 1 (1 / 2) (1 / 16) 1 1 (1 / 16) 1 (1 / 2) 1
    rw [tridiagProductionMatrix_def] at hprod
    have hJ2' : (quasiRiordanProductionMatrix (twoTermSeq (1 : ℝ) (1 / 2))
        (threeTermSeq 1 1 (1 / 16)) (threeTermSeq 1 (1 / 2) (1 / 16))).IsTotallyNonneg := by
      have htmp := hJ2
      rw [azw2ProductionMatrix_def, tridiagProductionMatrix_def,
        show (1 / 2 : ℝ) ^ 2 / 4 = 1 / 16 by norm_num] at htmp
      exact htmp
    exact (isTotallyNonneg_almostRiordan_and_riordan_of_productionMatrix
      hf0 (by linarith) hprod hJ2').1
  exact ⟨hJ1, hR1, hJ2, hR2⟩

/-! ### 3. Example 3.8 (`AZW₃`): `A = 1 + α t + t^2`, `Z = 1 + t + t^2`, `W = 1 + β t` (`α > 2`) -/

/-- Production matrix `J` for the family `AZW₃(α, β)` (`Example 3.8). -/
def azw3ProductionMatrix (α β : ℝ) : Matrix ℕ ℕ ℝ :=
  tridiagProductionMatrix 1 α 1 1 1 1 1 β

theorem azw3ProductionMatrix_def (α β : ℝ) :
    azw3ProductionMatrix α β = tridiagProductionMatrix 1 α 1 1 1 1 1 β := by
  rfl

/-- **Counterexample to the literal upper bound `β ≤ 1 - 1 / α` in Example 3.8 (`L899`).**
At `(α, β) = (3, 2/3)`, `2 < α` and `0 ≤ β ≤ 1 - 1 / α`, yet neither `azw3ProductionMatrix 3 (2/3)`
nor the reconstructed almost-Riordan array (`d₀ = 1`) is totally nonnegative (`det(J_4) = -1/3`). -/
theorem azw3_literal_bound_counterexample :
    let α : ℝ := 3
    let β : ℝ := 2 / 3
    2 < α ∧ 0 ≤ β ∧ β ≤ 1 - 1 / α ∧
    ¬ (azw3ProductionMatrix α β).IsTotallyNonneg ∧
    ¬ (almostRiordanMatrix
        (tridiagReconstructD 1 α 1 1 1 1 1 β 1)
        (tridiagReconstructG 1 α 1 1 1 1 1 β 1)
        (tridiagReconstructF 1 α 1)).IsTotallyNonneg := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · simpa [azw3ProductionMatrix] using thm_3_4_literal_counterexample.2.2.2.2.2.2.2.2.2.2.2.2
  · exact thm_two_roots_literal_counterexample.2.2.2

/-- **Sharp characterization for Example 3.8.** For `2 < α` and arbitrary
`β : ℝ`, `azw3ProductionMatrix α β` is totally nonnegative if and only if
`0 ≤ β ∧ β ≤ 1 - 2 / (α + √(α^2 - 4))`. -/
theorem azw3_isTotallyNonneg_iff {α : ℝ} (hα : 2 < α) (β : ℝ) :
    (azw3ProductionMatrix α β).IsTotallyNonneg ↔
      0 ≤ β ∧ β ≤ 1 - 2 / (α + Real.sqrt (α ^ 2 - 4)) := by
  have hΔ : 0 ≤ α ^ 2 - 4 * (1 : ℝ) * 1 := by nlinarith
  have hdenom_pos : 0 < α + Real.sqrt (α ^ 2 - 4) :=
    add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
  refine ⟨fun hJ ↦ ?_, fun ⟨hβ0, hβ_ub⟩ ↦ ?_⟩
  · have hrect : (azw3ProductionMatrix α β).IsTotallyNonnegRect := hJ
    have hβ0 : 0 ≤ β := by
      simpa [azw3ProductionMatrix, tridiagProductionMatrix_def] using hrect.entry_nonneg 1 0
    have hiff := (isTotallyNonneg_tridiagProductionMatrix_iff_of_w0_pos
      zero_le_one (by linarith) zero_le_one zero_le_one zero_le_one zero_le_one
      zero_lt_one hβ0).mp hJ
    have hlead := hiff.2.2
    rw [tridiagCharRootPos_def] at hlead
    have h4 : α ^ 2 - 4 * (1 : ℝ) * 1 = α ^ 2 - 4 := by ring
    rw [h4] at hlead
    have hdiv : 2 / (α + Real.sqrt (α ^ 2 - 4)) ≤ 1 - β := by
      rw [div_le_iff₀ hdenom_pos]
      linarith
    exact ⟨hβ0, by linarith⟩
  · have hdiv : 2 / (α + Real.sqrt (α ^ 2 - 4)) ≤ 1 - β := by linarith
    have h1β : 0 ≤ 1 - β := le_trans (by positivity) hdiv
    have hmul : 2 ≤ (1 - β) * (α + Real.sqrt (α ^ 2 - 4)) := (div_le_iff₀ hdenom_pos).mp hdiv
    rw [azw3ProductionMatrix_def,
      isTotallyNonneg_tridiagProductionMatrix_iff_of_w0_pos
        zero_le_one (by linarith) zero_le_one zero_le_one zero_le_one zero_le_one
        zero_lt_one hβ0,
      tridiagCharRootPos_def]
    have h4 : α ^ 2 - 4 * (1 : ℝ) * 1 = α ^ 2 - 4 := by ring
    rw [h4]
    exact ⟨by nlinarith, by linarith, by linarith⟩

/-- Concrete instances `(α, β) = (3, 0)` and `(α, β) = (4, 1/3)` in **Example 3.8 (`L920–959`)**:
both lie in the sharp feasible region and yield totally nonnegative production matrices and
reconstructed almost-Riordan arrays (`d₀ = 1`). -/
theorem azw3_concrete_arrays_tp :
    (azw3ProductionMatrix 3 0).IsTotallyNonneg ∧
    (almostRiordanMatrix
      (tridiagReconstructD 1 3 1 1 1 1 1 0 1)
      (tridiagReconstructG 1 3 1 1 1 1 1 0 1)
      (tridiagReconstructF 1 3 1)).IsTotallyNonneg ∧
    (azw3ProductionMatrix 4 (1 / 3)).IsTotallyNonneg ∧
    (almostRiordanMatrix
      (tridiagReconstructD 1 4 1 1 1 1 1 (1 / 3) 1)
      (tridiagReconstructG 1 4 1 1 1 1 1 (1 / 3) 1)
      (tridiagReconstructF 1 4 1)).IsTotallyNonneg := by
  have hJ1 : (azw3ProductionMatrix 3 0).IsTotallyNonneg := by
    rw [azw3_isTotallyNonneg_iff (by norm_num)]
    refine ⟨le_rfl, ?_⟩
    have hpos : 0 < (3 : ℝ) + Real.sqrt (3 ^ 2 - 4) :=
      add_pos_of_pos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hle : 2 / ((3 : ℝ) + Real.sqrt (3 ^ 2 - 4)) ≤ 1 := by
      rw [div_le_iff₀ hpos]
      linarith [Real.sqrt_nonneg ((3 : ℝ) ^ 2 - 4)]
    linarith
  have hJ2 : (azw3ProductionMatrix 4 (1 / 3)).IsTotallyNonneg := by
    rw [azw3_isTotallyNonneg_iff (by norm_num)]
    refine ⟨by norm_num, ?_⟩
    have hpos : 0 < (4 : ℝ) + Real.sqrt (4 ^ 2 - 4) :=
      add_pos_of_pos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hle : 2 / ((4 : ℝ) + Real.sqrt (4 ^ 2 - 4)) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]
      linarith [Real.sqrt_nonneg ((4 : ℝ) ^ 2 - 4)]
    linarith
  have hR1 : (almostRiordanMatrix
      (tridiagReconstructD 1 3 1 1 1 1 1 0 1)
      (tridiagReconstructG 1 3 1 1 1 1 1 0 1)
      (tridiagReconstructF 1 3 1)).IsTotallyNonneg := by
    obtain ⟨hf0, _, _, _, _, _, _, hd0, _⟩ := tridiagReconstruct_formulas 1 3 1 1 1 1 1 0 1
    have hprod := tridiagReconstruct_ltMul_productionMatrix 1 3 1 1 1 1 1 0 1
    rw [tridiagProductionMatrix_def] at hprod
    rw [azw3ProductionMatrix_def, tridiagProductionMatrix_def] at hJ1
    exact (isTotallyNonneg_almostRiordan_and_riordan_of_productionMatrix
      hf0 (by linarith) hprod hJ1).1
  have hR2 : (almostRiordanMatrix
      (tridiagReconstructD 1 4 1 1 1 1 1 (1 / 3) 1)
      (tridiagReconstructG 1 4 1 1 1 1 1 (1 / 3) 1)
      (tridiagReconstructF 1 4 1)).IsTotallyNonneg := by
    obtain ⟨hf0, _, _, _, _, _, _, hd0, _⟩ :=
      tridiagReconstruct_formulas 1 4 1 1 1 1 1 (1 / 3) 1
    have hprod := tridiagReconstruct_ltMul_productionMatrix 1 4 1 1 1 1 1 (1 / 3) 1
    rw [tridiagProductionMatrix_def] at hprod
    rw [azw3ProductionMatrix_def, tridiagProductionMatrix_def] at hJ2
    exact (isTotallyNonneg_almostRiordan_and_riordan_of_productionMatrix
      hf0 (by linarith) hprod hJ2).1
  exact ⟨hJ1, hR1, hJ2, hR2⟩

/-! ### 4. Example 3.9 (`AZW₄`): `A = 1 + α t + t^2`, `Z = 1 + t + β t^2`, `W = 1 + t/3` -/

/-- Production matrix `J` for the family `AZW₄(α, β)` (`Example 3.9). -/
noncomputable def azw4ProductionMatrix (α β : ℝ) : Matrix ℕ ℕ ℝ :=
  tridiagProductionMatrix 1 α 1 1 1 β 1 (1 / 3)

theorem azw4ProductionMatrix_def (α β : ℝ) :
    azw4ProductionMatrix α β = tridiagProductionMatrix 1 α 1 1 1 β 1 (1 / 3) := by
  rfl

/-- **Sharp characterization for Example 3.9.** For `2 < α` and arbitrary
`β : ℝ`, `azw4ProductionMatrix α β` is totally nonnegative if and only if
`0 ≤ β ∧ β ≤ (α + √(α^2 - 4)) / 3`. -/
theorem azw4_isTotallyNonneg_iff {α : ℝ} (hα : 2 < α) (β : ℝ) :
    (azw4ProductionMatrix α β).IsTotallyNonneg ↔
      0 ≤ β ∧ β ≤ (α + Real.sqrt (α ^ 2 - 4)) / 3 := by
  refine ⟨fun hJ ↦ ?_, fun ⟨hβ0, hβ_ub⟩ ↦ ?_⟩
  · have hrect : (azw4ProductionMatrix α β).IsTotallyNonnegRect := hJ
    have hβ0 : 0 ≤ β := by
      simpa [azw4ProductionMatrix, tridiagProductionMatrix_def] using hrect.entry_nonneg 2 1
    have hiff := (isTotallyNonneg_tridiagProductionMatrix_iff_of_w0_pos
      zero_le_one (by linarith) zero_le_one zero_le_one zero_le_one hβ0
      zero_lt_one (by norm_num)).mp hJ
    have hlead := hiff.2.2
    rw [tridiagCharRootPos_def] at hlead
    have h4 : α ^ 2 - 4 * (1 : ℝ) * 1 = α ^ 2 - 4 := by ring
    rw [h4] at hlead
    exact ⟨hβ0, by linarith⟩
  · rw [azw4ProductionMatrix_def,
      isTotallyNonneg_tridiagProductionMatrix_iff_of_w0_pos
        zero_le_one (by linarith) zero_le_one zero_le_one zero_le_one hβ0
        zero_lt_one (by norm_num),
      tridiagCharRootPos_def]
    have h4 : α ^ 2 - 4 * (1 : ℝ) * 1 = α ^ 2 - 4 := by ring
    rw [h4]
    exact ⟨by nlinarith, by norm_num, by linarith⟩

/-- **Sufficiency of the paper's stated region in Example 3.9 (`L974`).** Whenever `2 < α ≤ 3` and
`0 ≤ β ≤ 1 - α / 3`, both `azw4ProductionMatrix α β` and the reconstructed almost-Riordan array
(`d₀ = 1`) are totally nonnegative. -/
theorem azw4_paper_region_sufficient {α β : ℝ} (hα_gt : 2 < α) (_hα_le : α ≤ 3)
    (hβ0 : 0 ≤ β) (hβ_ub : β ≤ 1 - α / 3) :
    (azw4ProductionMatrix α β).IsTotallyNonneg ∧
    (almostRiordanMatrix
      (tridiagReconstructD 1 α 1 1 1 β 1 (1 / 3) 1)
      (tridiagReconstructG 1 α 1 1 1 β 1 (1 / 3) 1)
      (tridiagReconstructF 1 α 1)).IsTotallyNonneg := by
  have hJ : (azw4ProductionMatrix α β).IsTotallyNonneg := by
    rw [azw4_isTotallyNonneg_iff hα_gt]
    refine ⟨hβ0, ?_⟩
    have hsqrt : 0 ≤ Real.sqrt (α ^ 2 - 4) := Real.sqrt_nonneg _
    linarith
  obtain ⟨hf0, _, _, _, _, _, _, hd0, _⟩ :=
    tridiagReconstruct_formulas 1 α 1 1 1 β 1 (1 / 3) 1
  have hprod := tridiagReconstruct_ltMul_productionMatrix 1 α 1 1 1 β 1 (1 / 3) 1
  rw [tridiagProductionMatrix_def] at hprod
  have hJ' := hJ
  rw [azw4ProductionMatrix_def, tridiagProductionMatrix_def] at hJ'
  exact ⟨hJ, (isTotallyNonneg_almostRiordan_and_riordan_of_productionMatrix
    hf0 (by linarith) hprod hJ').1⟩

/-- **Counterexample to the converse of `β ≤ 1 - α / 3` in Example 3.9 (`L974`).** At
`(α, β) = (3, 1/2)`, `2 < α ≤ 3` and `β = 1/2 > 0 = 1 - α / 3`, yet `azw4ProductionMatrix 3 (1/2)`
is totally nonnegative because `1/2 ≤ (3 + √5) / 3`. -/
theorem azw4_literal_converse_counterexample :
    let α : ℝ := 3
    let β : ℝ := 1 / 2
    2 < α ∧ α ≤ 3 ∧ ¬ (β ≤ 1 - α / 3) ∧
    (azw4ProductionMatrix α β).IsTotallyNonneg := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [azw4_isTotallyNonneg_iff (by norm_num)]
  refine ⟨by norm_num, le_trans (by norm_num : (1 / 2 : ℝ) ≤ (3 + 0) / 3) ?_⟩
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (Real.sqrt_nonneg _)) (by norm_num)

/-- Concrete instances `(α, β) = (3, 0)` and `(5/2, 1/24)` in **Example 3.9 (`L993–1033`)**:
both production matrices and reconstructed almost-Riordan arrays (`d₀ = 1`) are totally
nonnegative. -/
theorem azw4_concrete_arrays_tp :
    (azw4ProductionMatrix 3 0).IsTotallyNonneg ∧
    (almostRiordanMatrix
      (tridiagReconstructD 1 3 1 1 1 0 1 (1 / 3) 1)
      (tridiagReconstructG 1 3 1 1 1 0 1 (1 / 3) 1)
      (tridiagReconstructF 1 3 1)).IsTotallyNonneg ∧
    (azw4ProductionMatrix (5 / 2) (1 / 24)).IsTotallyNonneg ∧
    (almostRiordanMatrix
      (tridiagReconstructD 1 (5 / 2) 1 1 1 (1 / 24) 1 (1 / 3) 1)
      (tridiagReconstructG 1 (5 / 2) 1 1 1 (1 / 24) 1 (1 / 3) 1)
      (tridiagReconstructF 1 (5 / 2) 1)).IsTotallyNonneg := by
  obtain ⟨hJ1, hR1⟩ := azw4_paper_region_sufficient (α := 3) (β := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hJ2, hR2⟩ := azw4_paper_region_sufficient (α := 5 / 2) (β := 1 / 24)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hJ1, hR1, hJ2, hR2⟩

/-! ### 5. Subsection 3.4: Counterexample to the Converse of Proposition 3.1 (`L1042–1080`) -/

/-- `f(t) = 2 t + t^2` is a Pólya frequency formal power series (`Section 3.4, L1043`). -/
theorem isPolyaFreqSeries_two_X_add_X_sq :
    IsPolyaFreqSeries (PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2) := by
  have hp_lin : IsPolyaFreq (Polynomial.X + Polynomial.C (2 : ℝ)).coeff := by
    intro r row col hrow hcol
    let A : Matrix (Fin (max (Finset.univ.sup row) (Finset.univ.sup col) + 1))
        (Fin (max (Finset.univ.sup row) (Finset.univ.sup col) + 1)) ℝ :=
      PaperLib.Matrix.finSeqToeplitz _ (Polynomial.X + Polynomial.C (2 : ℝ)).coeff
    let N := max (Finset.univ.sup row) (Finset.univ.sup col) + 1
    have hAtri : A.IsTridiagonal := by
      intro i j hij
      dsimp [A, PaperLib.Matrix.finSeqToeplitz_apply]
      rcases hij with hij | hij
      · rw [ite_eq_left (by omega)]
        have h0 : j.1 - i.1 ≠ 0 := by omega
        have h1 : 1 ≠ j.1 - i.1 := by omega
        simp [Polynomial.coeff_X, Polynomial.coeff_C, h0, h1]
      · exact ite_eq_right (by omega)
    have hcoeff_nonneg (n : ℕ) : 0 ≤ (Polynomial.X + Polynomial.C (2 : ℝ)).coeff n := by
      rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
      split_ifs <;> norm_num
    have hAent : ∀ i j : Fin N, 0 ≤ A i j := by
      intro i j
      dsimp [A, PaperLib.Matrix.finSeqToeplitz_apply]
      split_ifs
      · exact hcoeff_nonneg _
      · exact le_rfl
    have hAprin : A.HasNonnegContiguousPrincipalMinors := by
      rw [Matrix.hasNonnegContiguousPrincipalMinors_iff]
      intro k i₀ hk
      let S := A.contiguousSubmatrix k hk hk
      have hup : S.BlockTriangular id := by
        intro a b hab
        change A ⟨i₀ + a.1, _⟩ ⟨i₀ + b.1, _⟩ = 0
        dsimp [A, PaperLib.Matrix.finSeqToeplitz_apply]
        have hlt : b.1 < a.1 := hab
        exact ite_eq_right (fun hle ↦ by
          have hle' : i₀ + a.1 ≤ i₀ + b.1 := Fin.le_def.mp hle
          omega)
      rw [Matrix.det_of_isUpperTriangular hup]
      have hdiag : ∀ a : Fin k, S a a = 2 := by
        intro a
        change A ⟨i₀ + a.1, _⟩ ⟨i₀ + a.1, _⟩ = 2
        dsimp [A, PaperLib.Matrix.finSeqToeplitz_apply]
        simp [Polynomial.coeff_X, Polynomial.coeff_C]
      simp_rw [hdiag]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      positivity
    have hATP := hAtri.isTotallyNonneg_of_hasNonnegContiguousPrincipalMinors hAent hAprin
    let rowF : Fin r → Fin N := fun a ↦ ⟨row a, lt_of_le_of_lt
      ((Finset.le_sup (Finset.mem_univ a)).trans (le_max_left _ _)) (Nat.lt_succ_self _)⟩
    let colF : Fin r → Fin N := fun b ↦ ⟨col b, lt_of_le_of_lt
      ((Finset.le_sup (Finset.mem_univ b)).trans (le_max_right _ _)) (Nat.lt_succ_self _)⟩
    have hsub : (PaperLib.Matrix.seqToeplitz
        (Polynomial.X + Polynomial.C (2 : ℝ)).coeff).submatrix row col =
          A.submatrix rowF colF := by
      ext a b
      simp [A, rowF, colF, PaperLib.Matrix.finSeqToeplitz_apply,
        PaperLib.Matrix.seqToeplitz_apply]
    rw [hsub]
    exact hATP (fun _ _ hab ↦ Fin.lt_def.mpr (hrow hab))
      (fun _ _ hab ↦ Fin.lt_def.mpr (hcol hab))
  rw [isPolyaFreqSeries_iff]
  intro r row col hrow hcol
  let p : ℝ[X] := Polynomial.X
  let q : ℝ[X] := Polynomial.X + Polynomial.C 2
  let N := max (Finset.univ.sup row) (Finset.univ.sup col) + 1
  let rowF : Fin r → Fin N := fun a ↦ ⟨row a, lt_of_le_of_lt
    ((Finset.le_sup (Finset.mem_univ a)).trans (le_max_left _ _)) (Nat.lt_succ_self _)⟩
  let colF : Fin r → Fin N := fun b ↦ ⟨col b, lt_of_le_of_lt
    ((Finset.le_sup (Finset.mem_univ b)).trans (le_max_right _ _)) (Nat.lt_succ_self _)⟩
  have hcoeff_eq : (fun n ↦ PowerSeries.coeff n (PowerSeries.C 2 * PowerSeries.X +
      PowerSeries.X ^ 2)) = (p * q).coeff := by
    ext n
    have hpq : p * q = Polynomial.C 2 * Polynomial.X + Polynomial.X ^ 2 := by
      dsimp [p, q]; ring
    rw [hpq]
    rcases n with _ | _ | _ | m <;>
      simp [PowerSeries.coeff_X_pow, Polynomial.coeff_X_pow]
  rw [hcoeff_eq]
  have hsub_eq {k : ℕ} (a : ℕ → ℝ) (rf cf : Fin k → Fin N) :
      (PaperLib.Matrix.finSeqToeplitz N a).submatrix rf cf =
        (PaperLib.Matrix.seqToeplitz a).submatrix (fun i ↦ (rf i).1) (fun j ↦ (cf j).1) := by
    ext i j
    simp [PaperLib.Matrix.finSeqToeplitz_apply, PaperLib.Matrix.seqToeplitz_apply]
  have hX_pf : IsPolyaFreq (Polynomial.X : ℝ[X]).coeff := by
    have hpf := example_polyaFreq_almostRiordan_not_tp.2.2.1
    rw [isPolyaFreqSeries_iff] at hpf
    convert hpf using 1
    ext n
    simp [Polynomial.coeff_X, PowerSeries.coeff_X, eq_comm]
  have hpN : (PaperLib.Matrix.finSeqToeplitz N p.coeff).IsTotallyNonneg := by
    intro k rf cf hrf hcf
    rw [hsub_eq]
    exact hX_pf k _ _ (fun _ _ hij ↦ Fin.lt_def.mp (hrf hij))
      (fun _ _ hij ↦ Fin.lt_def.mp (hcf hij))
  have hqN : (PaperLib.Matrix.finSeqToeplitz N q.coeff).IsTotallyNonneg := by
    intro k rf cf hrf hcf
    rw [hsub_eq]
    exact hp_lin k _ _ (fun _ _ hij ↦ Fin.lt_def.mp (hrf hij))
      (fun _ _ hij ↦ Fin.lt_def.mp (hcf hij))
  rw [show (PaperLib.Matrix.seqToeplitz (p * q).coeff).submatrix row col =
        (PaperLib.Matrix.finSeqToeplitz N (p * q).coeff).submatrix rowF colF from
      (hsub_eq (p * q).coeff rowF colF).symm,
    PaperLib.Matrix.finSeqToeplitz_coeff_mul]
  exact (hpN.mul hqN) (fun _ _ hij ↦ Fin.lt_def.mpr (hrow hij))
    (fun _ _ hij ↦ Fin.lt_def.mpr (hcol hij))

/-- General family of **Example 3.10 (`L1043–1044`)**: for every Pólya frequency formal power
series `g ∈ ℱ₀` and every `d₀, d₁ ≥ 0` (in particular `d₀, d₁ > 0`), the almost-Riordan matrix
`(d₀ + d₁ t | g(t), 2 t + t^2)` is totally nonnegative. -/
theorem isTotallyNonneg_almostRiordan_linear_two_X_add_X_sq {g : ℝ⟦X⟧}
    (hg_ord : MemFormalOrder 0 g) (hg_pf : IsPolyaFreqSeries g) {d₀ d₁ : ℝ}
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) :
    (almostRiordanMatrix
      (PowerSeries.C d₀ + PowerSeries.C d₁ * PowerSeries.X)
      g (PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2)).IsTotallyNonneg := by
  let D : RiordanArray ℝ :=
    { g := g
      f := PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2
      isUnit_constantCoeff_g := memFormalOrder_zero_iff.mp hg_ord
      constantCoeff_f := by simp [map_mul]
      isUnit_coeff_one_f := by simp [PowerSeries.coeff_X_pow] }
  have hD : D.toMatrix.IsTotallyNonneg :=
    D.isTotallyNonneg_of_isPolyaFreq (isPolyaFreqSeries_iff.mp hg_pf)
      (isPolyaFreqSeries_iff.mp isPolyaFreqSeries_two_X_add_X_sq)
  have hgf :
      (riordanMatrix g (PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2)).IsTotallyNonneg := by
    rw [show g = D.g from rfl,
      show PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2 = D.f from rfl,
      riordanMatrix_eq_toMatrix]
    exact hD
  exact isTotallyNonneg_almostRiordan_linear hd₀ hd₁ hgf

/-- The concrete proper almost-Riordan array `M = (1 + 3 t | 1 + t, 2 t + t^2)` of
**Example 3.10 (`L1051`)**. -/
noncomputable def converse_prop_3_1_counterexampleArray : AlmostRiordanArray ℝ where
  d := 1 + PowerSeries.C 3 * PowerSeries.X
  g := 1 + PowerSeries.X
  f := PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2
  isUnit_constantCoeff_d := by simp [map_mul]
  isUnit_constantCoeff_g := by simp
  constantCoeff_f := by simp [map_mul]
  isUnit_coeff_one_f := by simp [PowerSeries.coeff_X_pow]

/-- **Counterexample to the Converse of Proposition 3.1 (`Example 3.10, L1042–1080`).**
The proper almost-Riordan array `M = (1 + 3 t | 1 + t, 2 t + t^2)` is totally nonnegative, yet its
compositional inverse and `(A, Z, W)` sequences satisfy
`f̄(t) = √(1 + t) - 1`, `A(t) = √(1 + t) + 1`, `a₂ = -1/8 < 0`, `z₀ = 1`, `z₁ = -2 < 0`,
`w₀ = 3`, `w₁ = -9 < 0`, so its canonical production matrix `J` is not totally nonnegative. -/
theorem converse_prop_3_1_counterexample :
    let M := converse_prop_3_1_counterexampleArray
    M.toMatrix.IsTotallyNonneg ∧
    (M.toRiordanArray⁻¹).f = PowerSeries.posSqrt (1 + PowerSeries.X) - 1 ∧
    M.aSeries = PowerSeries.posSqrt (1 + PowerSeries.X) + 1 ∧
    M.aSeq 2 = -1 / 8 ∧
    M.zSeq 0 = 1 ∧
    M.zSeq 1 = -2 ∧
    M.wSeq 0 = 3 ∧
    M.wSeq 1 = -9 ∧
    ¬ (quasiRiordanProductionMatrix M.wSeq M.zSeq M.aSeq).IsTotallyNonneg := by
  let M := converse_prop_3_1_counterexampleArray
  have hM_tp : M.toMatrix.IsTotallyNonneg := by
    rw [M.toMatrix_def]
    change (almostRiordanMatrix (1 + PowerSeries.C 3 * PowerSeries.X)
      (1 + PowerSeries.X)
      (PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2)).IsTotallyNonneg
    rw [← map_one PowerSeries.C]
    refine isTotallyNonneg_almostRiordan_linear_two_X_add_X_sq ?_ ?_ zero_le_one (by norm_num)
    · rw [memFormalOrder_zero_iff]; simp
    · rw [isPolyaFreqSeries_iff_lowerToeplitz]
      let L : Matrix ℕ ℕ ℝ := Matrix.of fun i j ↦
        if j ≤ i then PowerSeries.coeff (i - j) (1 + PowerSeries.X) else 0
      have hcoeff_gt : ∀ m : ℕ, 2 ≤ m →
          PowerSeries.coeff m (1 + PowerSeries.X : ℝ⟦X⟧) = 0 := by
        intro m hm
        rcases m with _ | _ | k
        · omega
        · omega
        · simp [PowerSeries.coeff_X]
      have htri : L.IsInfTridiagonal := by
        rw [Matrix.isInfTridiagonal_iff]
        intro i j hij
        dsimp [L]
        rcases hij with hij | hij
        · rw [ite_eq_right (by omega)]
        · rw [ite_eq_left (by omega)]
          exact hcoeff_gt (i - j) (by omega)
      have hentry : ∀ i j : ℕ, 0 ≤ L i j := by
        intro i j
        dsimp [L]
        split_ifs with hji
        · rcases eq_or_lt_of_le hji with rfl | hlt
          · simp
          · by_cases h1 : i - j = 1
            · rw [h1]; simp
            · rw [hcoeff_gt (i - j) (by omega)]
        · exact le_rfl
      have hprin : ∀ i₀ k : ℕ, 0 ≤ (L.infContiguousPrincipalSubmatrix i₀ k).det := by
        intro i₀ k
        let S := L.infContiguousPrincipalSubmatrix i₀ k
        have hlow : S.BlockTriangular OrderDual.toDual := by
          intro a b hab
          have hlt : a.1 < b.1 := OrderDual.toDual_lt_toDual.mp hab
          dsimp [S]
          rw [Matrix.infContiguousPrincipalSubmatrix_apply]
          dsimp [L]
          exact ite_eq_right (not_le.mpr (Nat.add_lt_add_left hlt i₀))
        rw [Matrix.det_of_isLowerTriangular S hlow]
        have hdiag : ∀ a : Fin k, S a a = 1 := by
          intro a
          dsimp [S, Matrix.infContiguousPrincipalSubmatrix_apply, L]
          simp
        simp_rw [hdiag]
        simp
      exact Matrix.IsInfTridiagonal.isTotallyNonneg_of_contiguousPrincipal htri hentry hprin
  let S := PowerSeries.posSqrt (1 + PowerSeries.X : ℝ⟦X⟧)
  have hS_sq : S ^ 2 = 1 + PowerSeries.X := PowerSeries.posSqrt_sq (by simp)
  let φ : ℝ⟦X⟧ := S - 1
  have hφ0 : PowerSeries.constantCoeff φ = 0 := by
    dsimp [φ, S]
    simp
  have hφ0_coeff : PowerSeries.coeff 0 φ = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact hφ0
  have hsφ : PowerSeries.HasSubst φ := .of_constantCoeff_zero' hφ0
  have hMf : M.f = PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2 := rfl
  have hsubst_f : M.f.subst φ = PowerSeries.X := by
    rw [hMf, ← PowerSeries.coe_substAlgHom hsφ, map_add, map_mul, map_pow]
    simp only [PowerSeries.coe_substAlgHom, PowerSeries.subst_X hsφ, map_ofNat]
    calc
      2 * φ + φ ^ 2 = S ^ 2 - 1 := by dsimp [φ]; ring
      _ = PowerSeries.X := by rw [hS_sq]; ring
  have hfbar : (M.toRiordanArray⁻¹).f = φ := by
    have hmul := congrArg RiordanArray.f (mul_inv_cancel M.toRiordanArray)
    rw [RiordanArray.mul_f, RiordanArray.one_f, M.toRiordanArray_f] at hmul
    have hsMf : PowerSeries.HasSubst M.f := .of_constantCoeff_zero' M.constantCoeff_f
    have hcomp := congrArg (fun ψ : ℝ⟦X⟧ ↦ ψ.subst φ) hmul
    rw [PowerSeries.subst_comp_subst_apply hsMf hsφ (M.toRiordanArray⁻¹).f, hsubst_f,
      PowerSeries.X_subst, PowerSeries.subst_X hsφ] at hcomp
    exact hcomp
  have ha : M.aSeries = S + 1 := by
    have ha_id := almostRiordan_aSeries_formula M
    rw [hfbar] at ha_id
    have hprod_S : φ * (S + 1) = PowerSeries.X := by
      calc
        φ * (S + 1) = S ^ 2 - 1 := by dsimp [φ]; ring
        _ = PowerSeries.X := by rw [hS_sq]; ring
    have hdiff : φ * (M.aSeries - (S + 1)) = 0 := by
      linear_combination ha_id - hprod_S
    have hmulX : PowerSeries.X * (M.aSeries - (S + 1)) = 0 := by
      calc
        PowerSeries.X * (M.aSeries - (S + 1)) = (S + 1) * (φ * (M.aSeries - (S + 1))) := by
          rw [← hprod_S]; ring
        _ = 0 := by rw [hdiff, mul_zero]
    have hsh := congrArg PowerSeries.shift hmulX
    rw [PowerSeries.shift_X_mul, PowerSeries.shift_zero] at hsh
    exact sub_eq_zero.mp hsh
  have hS1 : PowerSeries.coeff 1 S = 1 / 2 := by
    dsimp [S]
    rw [PowerSeries.coeff_one_posSqrt]
    norm_num
  have hS2 : PowerSeries.coeff 2 S = -1 / 8 := by
    have hc2 := congrArg (PowerSeries.coeff 2) hS_sq
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hc2
    have hS0 : PowerSeries.coeff 0 S = 1 := PowerSeries.coeff_zero_posSqrt _
    simp only [Nat.sub_zero, Nat.sub_self, Nat.reduceSub, hS0, hS1, map_add,
      PowerSeries.coeff_one, PowerSeries.coeff_X] at hc2
    norm_num at hc2
    linarith
  have ha2 : M.aSeq 2 = -1 / 8 := by
    rw [M.aSeq_def, ha, map_add, hS2, PowerSeries.coeff_one, ite_eq_right (by decide)]
    ring
  have hd0 : M.IsUnitFirst := by
    rw [AlmostRiordanArray.isUnitFirst_iff]
    change PowerSeries.constantCoeff (1 + PowerSeries.C 3 * PowerSeries.X : ℝ⟦X⟧) = 1
    simp [map_mul]
  obtain ⟨hz0_eq, hz_id⟩ := almostRiordan_zSeries_formula M hd0
  obtain ⟨hw0_eq, hw_id⟩ := almostRiordan_wSeries_formula M hd0
  have hz0 : M.zSeq 0 = 1 := by
    rw [hz0_eq]
    change PowerSeries.constantCoeff (1 + PowerSeries.X : ℝ⟦X⟧) = 1
    simp
  have hw0 : M.wSeq 0 = 3 := by
    rw [hw0_eq]
    change PowerSeries.coeff 1 (1 + PowerSeries.C 3 * PowerSeries.X : ℝ⟦X⟧) = 3
    simp
  have hMg : M.g = 1 + PowerSeries.X := rfl
  have hMd : M.d = 1 + PowerSeries.C 3 * PowerSeries.X := rfl
  have hφ1 : PowerSeries.coeff 1 φ = 1 / 2 := by
    dsimp [φ]
    rw [map_sub, hS1, PowerSeries.coeff_one, ite_eq_right Nat.one_ne_zero, sub_zero]
  have hz1 : M.zSeq 1 = -2 := by
    have hsub_g : M.g.subst φ = S := by
      rw [hMg, ← PowerSeries.coe_substAlgHom hsφ, map_add, map_one,
        PowerSeries.coe_substAlgHom, PowerSeries.subst_X hsφ]
      dsimp [φ]; ring
    have hsub_d : M.d.subst φ = 1 + PowerSeries.C 3 * φ := by
      rw [hMd, ← PowerSeries.coe_substAlgHom hsφ, map_add, map_one, map_mul,
        PowerSeries.coe_substAlgHom, subst_C_of_hasSubst hsφ, PowerSeries.subst_X hsφ]
    have hz_eq := hz_id
    rw [hfbar, hsub_g, hsub_d, show PowerSeries.constantCoeff M.g = (1 : ℝ) by rw [← hz0_eq, hz0],
      map_one, one_smul] at hz_eq
    -- Extract `[X^2]` on both sides of `φ * S * (M.zSeries - 1) = X * (-2 * φ)`:
    have hc2 := congrArg (PowerSeries.coeff 2) hz_eq
    have hrhs : PowerSeries.coeff 2 (PowerSeries.X * (S - (1 + PowerSeries.C 3 * φ))) = -1 := by
      have hlin : S - (1 + PowerSeries.C 3 * φ) = PowerSeries.C (-2) * φ := by
        dsimp [φ]; simp only [map_neg, map_ofNat]; ring
      rw [hlin, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, hφ1]
      norm_num
    have hlhs : PowerSeries.coeff 2 (φ * S * (M.zSeries - 1)) = (1 / 2) * M.zSeq 1 := by
      have hφS0 : PowerSeries.coeff 0 (φ * S) = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hφ0, zero_mul]
      have hφS1 : PowerSeries.coeff 1 (φ * S) = 1 / 2 := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Finset.sum_range_one]
        have hS0 : PowerSeries.coeff 0 S = 1 := PowerSeries.coeff_zero_posSqrt _
        simp [hφ0_coeff, hS0, hφ1]
      have hz_c0 : PowerSeries.coeff 0 (M.zSeries - 1) = 0 := by
        rw [map_sub, ← M.zSeq_def, hz0, PowerSeries.coeff_one, ite_eq_left rfl, sub_self]
      have hz_c1 : PowerSeries.coeff 1 (M.zSeries - 1) = M.zSeq 1 := by
        rw [map_sub, ← M.zSeq_def, PowerSeries.coeff_one, ite_eq_right Nat.one_ne_zero, sub_zero]
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [hφS0, hφS1, hz_c0, hz_c1]
    rw [hlhs, hrhs] at hc2
    linarith
  have hw1 : M.wSeq 1 = -9 := by
    have hsub_g : M.g.subst φ = S := by
      rw [hMg, ← PowerSeries.coe_substAlgHom hsφ, map_add, map_one,
        PowerSeries.coe_substAlgHom, PowerSeries.subst_X hsφ]
      dsimp [φ]; ring
    have hsub_d : M.d.subst φ = 1 + PowerSeries.C 3 * φ := by
      rw [hMd, ← PowerSeries.coe_substAlgHom hsφ, map_add, map_one, map_mul,
        PowerSeries.coe_substAlgHom, subst_C_of_hasSubst hsφ, PowerSeries.subst_X hsφ]
    have hsmul3 (ψ : ℝ⟦X⟧) : (3 : ℝ) • ψ = PowerSeries.C 3 * ψ := by
      ext n; simp [PowerSeries.coeff_C_mul]
    have hw_eq := hw_id
    rw [hfbar, hsub_g, hsub_d, show PowerSeries.coeff 1 M.d = (3 : ℝ) by rw [← hw0_eq, hw0],
      hsmul3] at hw_eq
    -- Extract `[X^3]` on both sides of `φ^2 * S * (M.wSeries - C 3) = X * (-9 * φ^2)`:
    have hc3 := congrArg (PowerSeries.coeff 3) hw_eq
    have hφ2_0 : PowerSeries.coeff 0 (φ ^ 2) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hφ0, zero_pow two_ne_zero]
    have hφ2_1 : PowerSeries.coeff 1 (φ ^ 2) = 0 := by
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp [hφ0_coeff]
    have hφ2_2 : PowerSeries.coeff 2 (φ ^ 2) = 1 / 4 := by
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [hφ0_coeff, hφ1]
      norm_num
    have hrhs : PowerSeries.coeff 3
        (PowerSeries.X * (1 + PowerSeries.C 3 * φ - 1 -
          PowerSeries.C 3 * (φ * (1 + PowerSeries.C 3 * φ)))) = -9 / 4 := by
      have hquad : (1 : ℝ⟦X⟧) + PowerSeries.C 3 * φ - 1 -
          PowerSeries.C 3 * (φ * (1 + PowerSeries.C 3 * φ)) =
          PowerSeries.C (-9) * φ ^ 2 := by
        simp only [map_neg, map_ofNat]; ring
      rw [hquad, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, hφ2_2]
      norm_num
    have hlhs : PowerSeries.coeff 3 (φ ^ 2 * S * (M.wSeries - PowerSeries.C 3)) =
        (1 / 4) * M.wSeq 1 := by
      have hP0 : PowerSeries.coeff 0 (φ ^ 2 * S) = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply (φ ^ 2), hφ2_0, zero_mul]
      have hP1 : PowerSeries.coeff 1 (φ ^ 2 * S) = 0 := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Finset.sum_range_one]
        simp [hφ2_0, hφ2_1]
      have hP2 : PowerSeries.coeff 2 (φ ^ 2 * S) = 1 / 4 := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        have hS0 : PowerSeries.coeff 0 S = 1 := PowerSeries.coeff_zero_posSqrt _
        simp [hφ2_0, hφ2_1, hφ2_2, hS0]
      have hw_c0 : PowerSeries.coeff 0 (M.wSeries - PowerSeries.C 3) = 0 := by
        rw [map_sub, ← M.wSeq_def, hw0, PowerSeries.coeff_C, ite_eq_left rfl, sub_self]
      have hw_c1 : PowerSeries.coeff 1 (M.wSeries - PowerSeries.C 3) = M.wSeq 1 := by
        rw [map_sub, ← M.wSeq_def, PowerSeries.coeff_C, ite_eq_right Nat.one_ne_zero, sub_zero]
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp [hP0, hP1, hP2, hw_c0, hw_c1]
    rw [hlhs, hrhs] at hc3
    linarith
  have hnotJ : ¬ (quasiRiordanProductionMatrix M.wSeq M.zSeq M.aSeq).IsTotallyNonneg := by
    intro hTP
    have hrect : (quasiRiordanProductionMatrix M.wSeq M.zSeq M.aSeq).IsTotallyNonnegRect := hTP
    have hge : 0 ≤ M.wSeq 1 := by simpa using hrect.entry_nonneg 1 0
    linarith [hw1]
  exact ⟨hM_tp, hfbar, ha, ha2, hz0, hz1, hw0, hw1, hnotJ⟩

end Papers.arxiv_2406_03774
