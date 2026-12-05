module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Fogg, Jaime Ortiz, Ivan Pocrnić, J. A.
   Julian Hall, Gregor Gorjanc, "Robust Optimal Contribution Selection", arXiv:2412.02888,
   https://arxiv.org/abs/2412.02888. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02888.SQPCuttingPlanes

import Mathlib.Tactic.FinCases

/-!
# Three-Candidate Toy Cohort, Non-Vacuity, and Section 2.3 Verification

This module formalizes the concrete three-candidate cohort from Sections 2.1 and 2.3 of
*Robust Optimal Contribution Selection* (`arXiv:2412.02888`), establishes joint non-vacuity of
all standing hypotheses in the preceding modules, and provides compiling Lean counterexamples and
sharp repairs for the two mathematical discrepancies in Section 2.3:

1. **Concrete cohort (`Fin 3`)**: `toyMuBar = ![1, 2, 1]`, `toyOmega = diagonal ![1 / 9, 4, 1]`,
   `toySigma = 1`, `toySires = {0, 1}`, `toyDams = {2}`, `toyKappa = 1`, `toyLambda = 1 / 10`.
2. **Ellipsoid geometry and non-robust optimum (Section 2.1)**: exact quadratic-form expansion,
   coordinate projection bounds `2 / 3 ≤ μ 0 ≤ 4 / 3`, `0 ≤ μ 1 ≤ 4`, `0 ≤ μ 2 ≤ 2`, exclusion
   of the simultaneous coordinate-wise worst case `![2 / 3, 0, 0]`, and optimality/Pareto
   efficiency of `toyNonRobustW = ![0, 1 / 2, 1 / 2]` with non-robust objective `59 / 40 = 1.475`.
3. **Section 2.3 1D reduction and Line 369 discrepancy**: sharp repaired 1D objective
   `-(1 / 10) * t ^ 2 - (19 / 20) * t + 59 / 40 - √((37 / 9) * t ^ 2 - 4 * t + 5 / 4)` for
   `t ∈ [0, 1 / 2]` with strictly positive radicand, together with counterexamples showing that
   `t = 1` violates nonnegativity `w 1 ≥ 0` and that the printed radicand
   `(37 / 9) * t ^ 2 - 4 * t + (5 / 4) * t` becomes negative at `t = 1 / 3`.
4. **Lines 376–384 inner-minimizer discrepancy and verified robust improvement**: counterexample
   showing `![4 / 3, 0, 0] ∉ uncertaintySet toyMuBar toyOmega 1`, derivation of the true inner
   minimizer at `toyNonRobustW` and true worst-case outer objective `59 / 40 - √(5 / 4) > 7 / 20`
   (refuting `-0.025`), existence and uniqueness of the robust optimum `wStar`, and verification
   that `toyApproxRobustW = ![3359 / 10000, 1641 / 10000, 1 / 2]` achieves objective in
   `(0.5361, 0.5362)`, strictly outperforming the worst-case non-robust objective.

## Main declarations

- `Papers.arxiv_2412_02888.toyMuBar`, `Papers.arxiv_2412_02888.toyOmega`,
  `Papers.arxiv_2412_02888.toySigma`, `Papers.arxiv_2412_02888.toySires`,
  `Papers.arxiv_2412_02888.toyDams`, `Papers.arxiv_2412_02888.toyNonRobustW`,
  `Papers.arxiv_2412_02888.toyApproxRobustW`.
- `Papers.arxiv_2412_02888.toyOmega_posDef`, `Papers.arxiv_2412_02888.toySigma_posDef`,
  `Papers.arxiv_2412_02888.isOCSOptimal_toyNonRobustW`,
  `Papers.arxiv_2412_02888.existsUnique_toyRobustOpt`.
- `Papers.arxiv_2412_02888.toy_robust_obj_1d_eq`,
  `Papers.arxiv_2412_02888.toy_erratum_line369_interval_infeasible`,
  `Papers.arxiv_2412_02888.toy_erratum_line369_radicand_neg`,
  `Papers.arxiv_2412_02888.toy_erratum_bad_mu_not_mem`,
  `Papers.arxiv_2412_02888.toy_true_inner_min_at_nonRobust`,
  `Papers.arxiv_2412_02888.toy_true_worst_case_at_nonRobust`,
  `Papers.arxiv_2412_02888.toyApproxRobustW_beats_nonRobust`.

## Source correspondence

- `\label{sec:example-intuition}` (Section 2.1): `mem_toyUncertaintySet_iff`,
  `toyUncertaintySet_coord_bounds`, `simultaneous_worst_not_mem_toyUncertaintySet`,
  `isOCSOptimal_toyNonRobustW`.
- Section 2.3 (*Example solution*): `toy_robust_obj_1d_eq`, `toy_radicand_pos`,
  `existsUnique_toyRobustOpt`, `toyApproxRobustW_obj_bounds`,
  `toyApproxRobustW_beats_nonRobust`.
-/

@[expose] public section

namespace Papers.arxiv_2412_02888

open Matrix

section CohortData

/-- Nominal EBV vector `![1, 2, 1]` of the three-candidate cohort. -/
noncomputable def toyMuBar : Fin 3 → ℝ := ![1, 2, 1]

/-- Posterior covariance matrix `diagonal ![1 / 9, 4, 1]` of the three-candidate cohort. -/
noncomputable def toyOmega : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1 / 9, 4, 1]

/-- Genetic relationship matrix `1` (`I₃`) of the three-candidate cohort. -/
def toySigma : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Sire index set `{0, 1}` (candidates #1 and #2). -/
def toySires : Finset (Fin 3) := {0, 1}

/-- Dam index set `{2}` (candidate #3). -/
def toyDams : Finset (Fin 3) := {2}

/-- Lower contribution bound `0` on `Fin 3`. -/
def toyLower : Fin 3 → ℝ := 0

/-- Upper contribution bound `1` on `Fin 3`. -/
def toyUpper : Fin 3 → ℝ := 1

/-- Uncertainty radius `κ = 1`. -/
def toyKappa : ℝ := 1

/-- Inbreeding penalty parameter `λ = 0.1`. -/
noncomputable def toyLambda : ℝ := 1 / 10

/-- Equality constraint matrix for the three-candidate sire/dam cohort. -/
def toyMatrix : Matrix (Fin 2) (Fin 3) ℝ := sireDamMatrix toySires toyDams

/-- Equality constraint RHS `![1 / 2, 1 / 2]` for the three-candidate cohort. -/
noncomputable def toyRHS : Fin 2 → ℝ := sireDamRHS

/-- Standard non-robust optimal contribution vector `![0, 1 / 2, 1 / 2]`. -/
noncomputable def toyNonRobustW : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]

/-- Approximate robust optimal contribution vector `![0.3359, 0.1641, 0.5]`. -/
noncomputable def toyApproxRobustW : Fin 3 → ℝ := ![3359 / 10000, 1641 / 10000, 1 / 2]

/-- `toyOmega` is positive definite. -/
theorem toyOmega_posDef : toyOmega.PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- `toySigma = 1` is positive definite. -/
theorem toySigma_posDef : toySigma.PosDef := Matrix.PosDef.one

/-- Explicit inverse `toyOmega⁻¹ = diagonal ![9, 1 / 4, 1]`. -/
theorem toyOmega_inv_eq : toyOmega⁻¹ = Matrix.diagonal ![9, 1 / 4, 1] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toyOmega, Matrix.mul_apply, Fin.sum_univ_three]

end CohortData

section EllipsoidAndNonRobust

/-- Explicit quadratic-form characterization of `uncertaintySet toyMuBar toyOmega 1`. -/
theorem mem_toyUncertaintySet_iff (mu : Fin 3 → ℝ) :
    mu ∈ uncertaintySet toyMuBar toyOmega 1 ↔
      9 * (mu 0 - 1) ^ 2 + (1 / 4 : ℝ) * (mu 1 - 2) ^ 2 + (mu 2 - 1) ^ 2 ≤ 1 := by
  rw [mem_uncertaintySet_iff, toyOmega_inv_eq]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, Pi.sub_apply, toyMuBar,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one_pow]
  norm_num [Matrix.cons_val]
  ring_nf

/-- Coordinate projection bounds (`2 / 3 ≤ μ₀ ≤ 4 / 3`, `0 ≤ μ₁ ≤ 4`, `0 ≤ μ₂ ≤ 2`) for any
`μ ∈ uncertaintySet toyMuBar toyOmega 1`. -/
theorem toyUncertaintySet_coord_bounds {mu : Fin 3 → ℝ}
    (hmu : mu ∈ uncertaintySet toyMuBar toyOmega 1) :
    (2 / 3 : ℝ) ≤ mu 0 ∧ mu 0 ≤ 4 / 3 ∧ 0 ≤ mu 1 ∧ mu 1 ≤ 4 ∧ 0 ≤ mu 2 ∧ mu 2 ≤ 2 := by
  rw [mem_toyUncertaintySet_iff] at hmu
  have h0sq : (mu 0 - 1) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (mu 1 - 2), sq_nonneg (mu 2 - 1)]
  have h1sq : (mu 1 - 2) ^ 2 ≤ 2 ^ 2 := by nlinarith [sq_nonneg (mu 0 - 1), sq_nonneg (mu 2 - 1)]
  have h2sq : (mu 2 - 1) ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (mu 0 - 1), sq_nonneg (mu 1 - 2)]
  have h0 := abs_le_of_sq_le_sq' h0sq (by norm_num)
  have h1 := abs_le_of_sq_le_sq' h1sq (by norm_num)
  have h2 := abs_le_of_sq_le_sq' h2sq (by norm_num)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The simultaneous coordinatewise worst-case vector `![2 / 3, 0, 0]` does not belong to the
ellipsoidal uncertainty set `uncertaintySet toyMuBar toyOmega 1`. -/
theorem simultaneous_worst_not_mem_toyUncertaintySet :
    (![2 / 3, 0, 0] : Fin 3 → ℝ) ∉ uncertaintySet toyMuBar toyOmega 1 := by
  rw [mem_toyUncertaintySet_iff]
  norm_num

/-- Exact 1D parameterization of the three-candidate feasible set:
`IsOCSFeasible toyLower toyUpper toyMatrix toyRHS w ↔ ∃ t ∈ [0, 1 / 2], w = ![t, 1 / 2 - t, 1 / 2]`.
-/
theorem toyFeasible_iff (w : Fin 3 → ℝ) :
    IsOCSFeasible toyLower toyUpper toyMatrix toyRHS w ↔
      ∃ t ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ), w = ![t, 1 / 2 - t, 1 / 2] := by
  rw [isOCSFeasible_iff, toyMatrix, toyRHS, sireDamMatrix_mulVec_eq_iff, isSireDamFeasible_iff,
    isBoxFeasible_iff]
  have hsires : ∑ i ∈ toySires, w i = w 0 + w 1 := by
    simp [toySires, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  have hdams : ∑ i ∈ toyDams, w i = w 2 := by simp [toyDams]
  rw [hsires, hdams]
  constructor
  · rintro ⟨hbox, hS, hD⟩
    have hbox0 := hbox 0
    have hbox1 := hbox 1
    simp only [toyLower, toyUpper, Pi.zero_apply, Pi.one_apply] at hbox0 hbox1
    refine ⟨w 0, ⟨hbox0.1, by linarith⟩, ?_⟩
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨fun i ↦ ?_, by norm_num, by norm_num⟩
    fin_cases i
    · refine ⟨by simpa [toyLower] using ht0, ?_⟩
      change t ≤ 1
      linarith
    · refine ⟨?_, ?_⟩
      · change 0 ≤ 1 / 2 - t; linarith
      · change 1 / 2 - t ≤ 1; linarith
    · change (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1
      norm_num

/-- Non-vacuity witness: the toy feasible set is nonempty. -/
theorem toyFeasible_nonempty : ∃ w, IsOCSFeasible toyLower toyUpper toyMatrix toyRHS w := by
  refine ⟨toyNonRobustW, (toyFeasible_iff toyNonRobustW).mpr ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩⟩
  ext i; fin_cases i <;> simp [toyNonRobustW]

/-- Value of the non-robust objective at `toyNonRobustW = ![0, 1 / 2, 1 / 2]`: `59 / 40 = 1.475`. -/
theorem ocsObj_toyNonRobustW :
    ocsObj toyMuBar toySigma toyLambda toyNonRobustW = 59 / 40 := by
  simp [ocsObj_def, toyMuBar, toySigma, toyLambda, toyNonRobustW, dotProduct, Fin.sum_univ_three]
  norm_num

/-- `toyNonRobustW = ![0, 1 / 2, 1 / 2]` is the global optimum of standard non-robust OCS on the
three-candidate cohort. -/
theorem isOCSOptimal_toyNonRobustW :
    IsOCSOptimal toyMuBar toySigma toyLambda toyLower toyUpper toyMatrix toyRHS toyNonRobustW := by
  have hfeas : IsOCSFeasible toyLower toyUpper toyMatrix toyRHS toyNonRobustW := by
    refine (toyFeasible_iff toyNonRobustW).mpr ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    ext i; fin_cases i <;> simp [toyNonRobustW]
  refine ⟨hfeas, fun v hv ↦ ?_⟩
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := (toyFeasible_iff v).mp hv
  rw [ocsObj_toyNonRobustW, ocsObj_def]
  simp only [toyMuBar, toySigma, toyLambda, Matrix.one_mulVec, dotProduct, Fin.sum_univ_three]
  norm_num [Matrix.cons_val]
  nlinarith [sq_nonneg t]

/-- `toyNonRobustW` is Pareto efficient for the dual-objective OCS problem on the three-candidate
cohort. -/
theorem isEfficient_toyNonRobustW :
    Multiobjective.IsEfficient (ocsFeasibleSet toyLower toyUpper toyMatrix toyRHS)
      (ocsDualObj toySigma toyMuBar) toyNonRobustW :=
  isEfficient_ocsDualObj_of_isOCSOptimal (by norm_num [toyLambda]) isOCSOptimal_toyNonRobustW

end EllipsoidAndNonRobust

section Section23AndErrata

/-- Sharp repaired 1D expression for the robust objective along `![t, 1 / 2 - t, 1 / 2]`:
`-(1 / 10) * t ^ 2 - (19 / 20) * t + 59 / 40 - √((37 / 9) * t ^ 2 - 4 * t + 5 / 4)`. -/
theorem toy_robust_obj_1d_eq (t : ℝ) :
    robustOcsSqrtObj toyMuBar toyOmega toySigma toyKappa toyLambda ![t, 1 / 2 - t, 1 / 2] =
      -(1 / 10 : ℝ) * t ^ 2 - (19 / 20 : ℝ) * t + 59 / 40 -
        Real.sqrt ((37 / 9 : ℝ) * t ^ 2 - 4 * t + 5 / 4) := by
  rw [robustOcsSqrtObj_def]
  have hlin : (![t, 1 / 2 - t, 1 / 2] : Fin 3 → ℝ) ⬝ᵥ toyMuBar -
      (toyLambda / 2) * ((![t, 1 / 2 - t, 1 / 2] : Fin 3 → ℝ) ⬝ᵥ
        (toySigma *ᵥ ![t, 1 / 2 - t, 1 / 2])) =
      -(1 / 10 : ℝ) * t ^ 2 - (19 / 20 : ℝ) * t + 59 / 40 := by
    simp only [toyMuBar, toySigma, toyLambda, Matrix.one_mulVec, dotProduct, Fin.sum_univ_three]
    norm_num [Matrix.cons_val]
    ring
  have hquad : (![t, 1 / 2 - t, 1 / 2] : Fin 3 → ℝ) ⬝ᵥ
      (toyOmega *ᵥ ![t, 1 / 2 - t, 1 / 2]) =
      (37 / 9 : ℝ) * t ^ 2 - 4 * t + 5 / 4 := by
    simp only [toyOmega, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
    norm_num [Matrix.cons_val]
    ring
  rw [toyKappa, one_mul, hquad]
  linarith

/-- The repaired radicand `(37 / 9) * t ^ 2 - 4 * t + 5 / 4` is strictly positive for all
`t : ℝ`. -/
theorem toy_radicand_pos (t : ℝ) : 0 < (37 / 9 : ℝ) * t ^ 2 - 4 * t + 5 / 4 := by
  have hsq : (37 / 9 : ℝ) * t ^ 2 - 4 * t + 5 / 4 =
      (37 / 9 : ℝ) * (t - 18 / 37) ^ 2 + 41 / 148 := by ring
  rw [hsq]
  positivity

/-- Infeasibility counterexample for the univariate upper endpoint `w₁ = 1`:
`![1, 1 / 2 - 1, 1 / 2]` violates nonnegativity of the second coordinate (`1 / 2 - 1 < 0`). -/
theorem toy_erratum_line369_interval_infeasible :
    ¬ IsBoxFeasible toyLower toyUpper ![1, 1 / 2 - 1, 1 / 2] := by
  intro h
  have h1 := (h 1).1
  simp [toyLower] at h1
  norm_num at h1

/-- Counterexample showing that at the feasible point `t = 1 / 3 ∈ [0, 1 / 2]`, the quadratic
expression `(37 / 9) * t ^ 2 - 4 * t + (5 / 4) * t` is strictly negative. -/
theorem toy_erratum_line369_radicand_neg :
    (37 / 9 : ℝ) * (1 / 3 : ℝ) ^ 2 - 4 * (1 / 3 : ℝ) + (5 / 4 : ℝ) * (1 / 3 : ℝ) < 0 := by
  norm_num

/-- Counterexample showing that the vector `![4 / 3, 0, 0]` lies outside
`uncertaintySet toyMuBar toyOmega 1` (its quadratic form evaluates to `3 > 1`). -/
theorem toy_erratum_bad_mu_not_mem :
    (![4 / 3, 0, 0] : Fin 3 → ℝ) ∉ uncertaintySet toyMuBar toyOmega 1 := by
  rw [mem_toyUncertaintySet_iff]
  norm_num

/-- Exact inner minimizer at `toyNonRobustW`: `innerMinimizer toyMuBar toyOmega 1 toyNonRobustW`
equals `![1, 2 - 2 / √(5 / 4), 1 - (1 / 2) / √(5 / 4)]`, attaining the minimum `3 / 2 - √(5 / 4)`
over `uncertaintySet toyMuBar toyOmega 1`. -/
theorem toy_true_inner_min_at_nonRobust :
    innerMinimizer toyMuBar toyOmega 1 toyNonRobustW =
        ![1, 2 - 2 / Real.sqrt (5 / 4), 1 - (1 / 2) / Real.sqrt (5 / 4)] ∧
      IsLeast ((fun mu ↦ toyNonRobustW ⬝ᵥ mu) '' uncertaintySet toyMuBar toyOmega 1)
        (3 / 2 - Real.sqrt (5 / 4)) := by
  have hq : toyNonRobustW ⬝ᵥ (toyOmega *ᵥ toyNonRobustW) = 5 / 4 := by
    simp [toyNonRobustW, toyOmega, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
    norm_num
  have hlin : toyNonRobustW ⬝ᵥ toyMuBar = 3 / 2 := by
    simp [toyNonRobustW, toyMuBar, dotProduct, Fin.sum_univ_three]
    norm_num
  have hmul : (toyOmega *ᵥ toyNonRobustW) = ![0, 2, 1 / 2] := by
    ext i
    fin_cases i <;> simp [toyOmega, toyNonRobustW, Matrix.mulVec_diagonal]; norm_num
  constructor
  · rw [innerMinimizer_def, hq, hmul]
    ext i
    fin_cases i
    · simp [toyMuBar]
    · simp [toyMuBar, div_eq_mul_inv]; ring
    · simp [toyMuBar, div_eq_mul_inv]; ring
  · have hl := isLeast_inner_uncertaintySet toyMuBar toyOmega_posDef (by norm_num : (0 : ℝ) ≤ 1)
      toyNonRobustW
    rwa [hq, hlin, one_mul] at hl

/-- True worst-case outer objective at `toyNonRobustW`: equals `59 / 40 - √(5 / 4)`, which is
strictly greater than `7 / 20` (and hence strictly exceeds `-0.025`). -/
theorem toy_true_worst_case_at_nonRobust :
    sInf ((fun mu ↦ toyNonRobustW ⬝ᵥ mu) '' uncertaintySet toyMuBar toyOmega 1) -
        (toyLambda / 2) * (toyNonRobustW ⬝ᵥ (toySigma *ᵥ toyNonRobustW)) =
      59 / 40 - Real.sqrt (5 / 4) ∧
    (7 / 20 : ℝ) < 59 / 40 - Real.sqrt (5 / 4) := by
  have hsInf := bilevelObj_eq_robustOcsSqrtObj toyMuBar toyOmega_posDef toySigma
    (by norm_num : (0 : ℝ) ≤ 1) toyLambda toyNonRobustW
  have hval : robustOcsSqrtObj toyMuBar toyOmega toySigma 1 toyLambda toyNonRobustW =
      59 / 40 - Real.sqrt (5 / 4) := by
    have h1d := toy_robust_obj_1d_eq 0
    have heq : (![0, 1 / 2 - 0, 1 / 2] : Fin 3 → ℝ) = toyNonRobustW := by
      ext i; fin_cases i <;> simp [toyNonRobustW]
    rw [heq] at h1d
    simpa [toyKappa] using h1d
  have hrt : Real.sqrt (5 / 4) < 9 / 8 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨hsInf.trans hval, by linarith⟩

/-- Existence and uniqueness of the robust OCS optimal solution on the three-candidate cohort. -/
theorem existsUnique_toyRobustOpt :
    ∃! wStar, IsRobustOCSOptimal toyMuBar toyOmega toySigma toyKappa toyLambda
      toyLower toyUpper toyMatrix toyRHS wStar :=
  existsUnique_isRobustOCSOptimal toyMuBar toyOmega_posDef.posSemidef toySigma_posDef
    (by norm_num [toyKappa]) (by norm_num [toyLambda]) toyLower toyUpper toyMatrix toyRHS
    toyFeasible_nonempty

/-- `toyApproxRobustW = ![0.3359, 0.1641, 0.5]` is feasible for the three-candidate cohort. -/
theorem isOCSFeasible_toyApproxRobustW :
    IsOCSFeasible toyLower toyUpper toyMatrix toyRHS toyApproxRobustW := by
  refine (toyFeasible_iff toyApproxRobustW).mpr ⟨3359 / 10000, ⟨by norm_num, by norm_num⟩, ?_⟩
  ext i
  fin_cases i <;> simp [toyApproxRobustW]; norm_num

/-- Quantitative bounds `0.5361 < robustOcsSqrtObj ... toyApproxRobustW < 0.5362`. -/
theorem toyApproxRobustW_obj_bounds :
    (5361 / 10000 : ℝ) <
      robustOcsSqrtObj toyMuBar toyOmega toySigma toyKappa toyLambda toyApproxRobustW ∧
    robustOcsSqrtObj toyMuBar toyOmega toySigma toyKappa toyLambda toyApproxRobustW <
      (5362 / 10000 : ℝ) := by
  have heq : toyApproxRobustW = ![3359 / 10000, 1 / 2 - 3359 / 10000, 1 / 2] := by
    ext i; fin_cases i <;> simp [toyApproxRobustW]; norm_num
  rw [heq, toy_robust_obj_1d_eq]
  set r : ℝ := (37 / 9 : ℝ) * (3359 / 10000 : ℝ) ^ 2 - 4 * (3359 / 10000 : ℝ) + 5 / 4
  set lin : ℝ := -(1 / 10 : ℝ) * (3359 / 10000 : ℝ) ^ 2 -
    (19 / 20 : ℝ) * (3359 / 10000 : ℝ) + 59 / 40
  have hrt_lo : lin - 5362 / 10000 < Real.sqrt r := by
    rw [Real.lt_sqrt (by dsimp [lin]; norm_num)]
    dsimp [lin, r]; norm_num
  have hrt_hi : Real.sqrt r < lin - 5361 / 10000 := by
    rw [Real.sqrt_lt' (by dsimp [lin]; norm_num)]
    dsimp [lin, r]; norm_num
  exact ⟨by linarith, by linarith⟩

/-- The approximate robust solution `toyApproxRobustW` strictly outperforms the true worst-case
objective of the non-robust solution `toyNonRobustW`. -/
theorem toyApproxRobustW_beats_nonRobust :
    59 / 40 - Real.sqrt (5 / 4) <
      robustOcsSqrtObj toyMuBar toyOmega toySigma toyKappa toyLambda toyApproxRobustW := by
  have hrt_lo : (11 / 10 : ℝ) < Real.sqrt (5 / 4) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hbounds := toyApproxRobustW_obj_bounds.1
  linarith

end Section23AndErrata

end Papers.arxiv_2412_02888
