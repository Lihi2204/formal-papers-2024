module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan He, Honglin Wen, Yufan Zhang, Yize
   Chen, Danny H. K. Tsang, "Efficient Unit Commitment Constraint Screening under Uncertainty",
   arXiv:2408.05185 (v1), https://arxiv.org/abs/2408.05185v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05185.Models
import Mathlib.Tactic.FinCases

/-!
# Source Discrepancy Counterexamples for Unit Commitment Screening under Uncertainty

This module formalizes four concrete counterexamples on genuine `PowerGrid` carriers witnessing
discrepancies in `arXiv:2408.05185v1` ("Efficient Unit Commitment Constraint Screening under
Uncertainty" by Xuan He, Honglin Wen, Yufan Zhang, Yize Chen, and Danny H. K. Tsang):

1. **Affine recourse policy sign and system power balance**:
   - `recourse_sign_balance_counterexample`: on `twoBusGrid` (`IsPowerGrid twoBusGrid`) with
     balanced nominal dispatch `x = ![5, 5]` and forecast error `ω = ![1, 0]` (`Ω = 1`), the
     literal printed recourse `x_i + α_i Ω` yields a nonzero system power imbalance of `2`,
     whereas `PowerGrid.recourseDispatch` (`x_i - α_i Ω`) preserves exact power balance `0`.
2. **Chance-constrained line-flow variance formula**:
   - `printedFlawedFlowVar`, `printedFlawedFlowVar_def`, and `printedFlawedFlowVar_apply`: the
     printed variance sum `∑ i, a_{i,j}^2 (σ_{ω_i}^2 + α_i^2 σ_Ω^2)`.
   - `cc_flow_variance_counterexample`: on `twoBusGrid` with independent unit-variance Gaussian
     errors `S = 1`, `printedFlawedFlowVar twoBusGrid ![1, 1] 2 0 = 3 / 2`, whereas the true
     line-flow variance `(twoBusGrid.ccFlowStd 1 0) ^ 2 = 1 / 2` (and even under the `+ α_i Ω`
     literal recourse sign, the directional projection variance is `5 / 2`).
3. **Unshifted chance-constrained line screening vs. CC-UC feasibility**:
   - `threeBusCCErrataGrid` and `IsPowerGrid threeBusCCErrataGrid`: a three-bus, two-line
     Gaussian power grid with `cost = ![1, 1, 1]`, `genMax = ![10, 10, 10]`,
     `ptdf = Matrix.of ![![1, 1], ![0, 0], ![0, 0]]`,
     `flowLimit = ![1 + √(2 / 3), 1 / 2 + √(2 / 3)]`, and `participation = ![1 / 3, 1 / 3, 1 / 3]`.
   - `PowerGrid.paperUnshiftedCCScreenedSet` and `PowerGrid.ccRealActiveSetErrata`: the
     unshifted screening set comparing nominal flow against `G.flowLimit j` vs. the true active
     line set of `PowerGrid.ccFeasible`.
   - `cc_screening_unshifted_counterexample`: for `lHat = ![5, 5, 5]`, `S = 1`, and
     `ε = 1 - cdf (gaussianReal 0 1) 1`, line `1` is omitted from `paperUnshiftedCCScreenedSet`
     yet belongs to `ccRealActiveSetErrata` (witnessed by `(![1, 1, 1], ![11 / 2, 5, 9 / 2])`),
     and dropping line `1` strictly enlarges the feasible region of `PowerGrid.ccFeasible`
     (witnessed by `(![1, 1, 1], ![6, 5, 4])`).
4. **Printed lower transmission line-flow bound**:
   - `PowerGrid.literalPrintedDetFeasible` and `PowerGrid.literalPrintedRobustFeasible`:
     feasibility sets using the literal printed lower bound `+G.flowLimit j ≤ G.lineFlow ...`.
   - `literal_lower_flow_bound_counterexample`: on `twoBusGrid`, `(![1, 1], ![2, 8])` is
     deterministic feasible yet excluded from `literalPrintedDetFeasible` (line flow `-3 < 3`),
     and `(![1, 1], ![5, 5])` is robust feasible yet excluded from `literalPrintedRobustFeasible`
     (at `ω = 0`, line flow `0 < 3`).

## Source correspondence

- `Problem_formulation.tex`:
  - Eqs. `(2)`–`(3)` vs. Eqs. `(4d)` and `(6g)`: Counterexample 1.
  - Eqs. `(1c)` and `(4c)`: Counterexample 4.
- `arxiv_ver.tex`:
  - Section 3.2, line 252 of `arxiv_ver.tex`: Counterexample 2.
  - Section 3.2, Eq. `(12)` and Lemma 2:
    Counterexample 3.
  - Section 3, Eq. `(7c)`: Counterexample 4.

## Formalization Notes

All four items correspond to mathematical discrepancies in `arXiv:2408.05185v1` under the paper's
standing assumptions, witnessed on physical `PowerGrid` instances below.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2408_05185

private lemma twoBusGrid_genMin : twoBusGrid.genMin = ![0, 0] := rfl
private lemma twoBusGrid_genMax : twoBusGrid.genMax = ![8, 8] := rfl
private lemma twoBusGrid_ptdf : twoBusGrid.ptdf = Matrix.of ![![1], ![0]] := rfl
private lemma twoBusGrid_flowLimit : twoBusGrid.flowLimit = ![3] := rfl
private lemma twoBusGrid_participation : twoBusGrid.participation = ![1 / 2, 1 / 2] := rfl
private lemma twoBusForecast_eq : twoBusForecast = ![5, 5] := rfl

/-! ### Counterexample 1: Recourse Policy Sign vs. System Power Balance -/

/-- **Counterexample 1 (Recourse Policy Sign vs. Power Balance)**: on `twoBusGrid`
(`IsPowerGrid twoBusGrid`), for balanced nominal dispatch `x = ![5, 5]` and forecast error
`ω = ![1, 0]` (`∑ i, ω i = 1 ≠ 0`), the additive recourse rule `x i + α i * ∑ k, ω k` produces a
net system power imbalance of `2 ≠ 0`, whereas `twoBusGrid.recourseDispatch x ω` achieves exact
power balance `0`. -/
theorem recourse_sign_balance_counterexample :
    let x : Fin 2 → ℝ := ![5, 5]
    let ω : Fin 2 → ℝ := ![1, 0]
    IsPowerGrid twoBusGrid ∧
      (∑ i, x i - ∑ i, twoBusForecast i = 0) ∧
      (∑ i, ω i = 1 ∧ ∑ i, ω i ≠ 0) ∧
      (∑ i, twoBusGrid.literalRecourseDispatch x ω i - ∑ i, (twoBusForecast i - ω i) = 2) ∧
      (∑ i, twoBusGrid.literalRecourseDispatch x ω i - ∑ i, (twoBusForecast i - ω i) ≠ 0) ∧
      (∑ i, twoBusGrid.recourseDispatch x ω i - ∑ i, (twoBusForecast i - ω i) = 0) := by
  intro x ω
  refine ⟨inferInstance, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · norm_num [x, twoBusForecast_eq, Fin.sum_univ_two]
  · norm_num [ω, Fin.sum_univ_two]
  · norm_num [ω, Fin.sum_univ_two]
  · simp only [PowerGrid.literalRecourseDispatch_apply, twoBusGrid_participation, x, ω,
      twoBusForecast_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · simp only [PowerGrid.literalRecourseDispatch_apply, twoBusGrid_participation, x, ω,
      twoBusForecast_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [twoBusGrid.recourse_balance_eq (IsPowerGrid.sum_participation (G := twoBusGrid))
      x twoBusForecast ω]
    norm_num [x, twoBusForecast_eq, Fin.sum_univ_two]

/-! ### Counterexample 2: Chance-Constrained Line-Flow Variance Formula -/

/-- Printed chance-constrained line-flow variance expression
`∑ i, (G.ptdf i j) ^ 2 * (σSq i + (G.participation i) ^ 2 * σOmegaSq)`, which omits the
covariance between nodal forecast errors `ω i` and total mismatch `∑ k, ω k` as well as cross-bus
PTDF terms. -/
def printedFlawedFlowVar {N M : ℕ} (G : PowerGrid N M) (σSq : Fin N → ℝ)
    (σOmegaSq : ℝ) (j : Fin M) : ℝ :=
  ∑ i, (G.ptdf i j) ^ 2 * (σSq i + (G.participation i) ^ 2 * σOmegaSq)

/-- Definitional expansion of `printedFlawedFlowVar`. -/
theorem printedFlawedFlowVar_def {N M : ℕ} (G : PowerGrid N M) (σSq : Fin N → ℝ)
    (σOmegaSq : ℝ) (j : Fin M) :
    printedFlawedFlowVar G σSq σOmegaSq j =
      ∑ i, (G.ptdf i j) ^ 2 * (σSq i + (G.participation i) ^ 2 * σOmegaSq) := by rfl

/-- Evaluation formula for `printedFlawedFlowVar`. -/
@[simp, grind =]
theorem printedFlawedFlowVar_apply {N M : ℕ} (G : PowerGrid N M) (σSq : Fin N → ℝ)
    (σOmegaSq : ℝ) (j : Fin M) :
    printedFlawedFlowVar G σSq σOmegaSq j =
      ∑ i, (G.ptdf i j) ^ 2 * (σSq i + (G.participation i) ^ 2 * σOmegaSq) := by rfl

private lemma twoBusGrid_literalCCLineFlow_eq (x lHat : Fin 2 → ℝ)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    twoBusGrid.lineFlow (twoBusGrid.literalRecourseDispatch x ω) (lHat - ω) 0 =
      twoBusGrid.lineFlow x lHat 0 +
        ⟪(!₂[3 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2)), ω⟫ := by
  simp only [PowerGrid.lineFlow_apply, PowerGrid.literalRecourseDispatch_apply, Pi.sub_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, twoBusGrid_ptdf,
    twoBusGrid_participation, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  change 1 * (x 0 + (1 / 2) * (ω 0 + ω 1) - (lHat 0 - ω 0)) +
      0 * (x 1 + (1 / 2) * (ω 0 + ω 1) - (lHat 1 - ω 1)) =
    1 * (x 0 - lHat 0) + 0 * (x 1 - lHat 1) + (ω 0 * (3 / 2) + ω 1 * (1 / 2))
  ring

/-- **Counterexample 2 (Chance-Constrained Line-Flow Variance Formula)**: on `twoBusGrid`
(`IsPowerGrid twoBusGrid`) with independent unit-variance Gaussian forecast errors (`S = 1`,
marginal variances `![1, 1]`, and total mismatch variance
`(twoBusGrid.totalMismatchStd 1) ^ 2 = 2`), the true line-flow variance is
`(twoBusGrid.ccFlowStd 1 0) ^ 2 = 1 / 2` (and even under the additive `+ α_i Ω` recourse sign, the
directional sensitivity vector `!₂[3 / 2, 1 / 2]` has variance
`ProbabilityTheory.gaussianProjVar 1 (!₂[3 / 2, 1 / 2]) = 5 / 2`), whereas
`printedFlawedFlowVar twoBusGrid ![1, 1] 2 0 = 3 / 2`, differing from both `1 / 2` and `5 / 2`. -/
theorem cc_flow_variance_counterexample :
    let qLit : EuclideanSpace ℝ (Fin 2) := !₂[3 / 2, 1 / 2]
    IsPowerGrid twoBusGrid ∧
      (∀ x lHat : Fin 2 → ℝ, ∀ ω : EuclideanSpace ℝ (Fin 2),
        twoBusGrid.lineFlow (twoBusGrid.literalRecourseDispatch x ω) (lHat - ω) 0 =
          twoBusGrid.lineFlow x lHat 0 + ⟪qLit, ω⟫) ∧
      (twoBusGrid.totalMismatchStd 1) ^ 2 = 2 ∧
      (twoBusGrid.ccFlowStd 1 0) ^ 2 = 1 / 2 ∧
      ProbabilityTheory.gaussianProjVar 1 qLit = 5 / 2 ∧
      printedFlawedFlowVar twoBusGrid ![1, 1] ((twoBusGrid.totalMismatchStd 1) ^ 2) 0 = 3 / 2 ∧
      printedFlawedFlowVar twoBusGrid ![1, 1] 2 0 ≠ (twoBusGrid.ccFlowStd 1 0) ^ 2 ∧
      printedFlawedFlowVar twoBusGrid ![1, 1] 2 0 ≠
        ProbabilityTheory.gaussianProjVar 1 qLit := by
  intro qLit
  have hmis2 : (twoBusGrid.totalMismatchStd 1) ^ 2 = 2 := by
    rw [twoBus_ccFeasible_witness.1]
    norm_num
  have hflow2 : (twoBusGrid.ccFlowStd 1 0) ^ 2 = 1 / 2 := by
    rw [twoBus_ccFeasible_witness.2.1, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hlit : ProbabilityTheory.gaussianProjVar 1 qLit = 5 / 2 := by
    rw [ProbabilityTheory.gaussianProjVar_eq_sum]
    simp [qLit, Fin.sum_univ_two, Matrix.one_apply]
    norm_num
  have hflawed2 : printedFlawedFlowVar twoBusGrid ![1, 1] 2 0 = 3 / 2 := by
    rw [printedFlawedFlowVar_apply]
    simp [twoBusGrid_ptdf, twoBusGrid_participation, Fin.sum_univ_two]
    norm_num
  have hflawed :
      printedFlawedFlowVar twoBusGrid ![1, 1] ((twoBusGrid.totalMismatchStd 1) ^ 2) 0 = 3 / 2 := by
    rw [hmis2, hflawed2]
  refine ⟨inferInstance, twoBusGrid_literalCCLineFlow_eq, hmis2, hflow2, hlit, hflawed, ?_, ?_⟩
  · rw [hflawed2, hflow2]
    norm_num
  · rw [hflawed2, hlit]
    norm_num

/-! ### Counterexample 3: Unshifted Chance-Constrained Line Screening vs. CC-UC Feasibility -/

/-- Three-bus, two-line Gaussian power grid witnessing that comparing against unshifted physical
line limits during chance-constrained line screening can omit active constraints. -/
noncomputable def threeBusCCErrataGrid : PowerGrid 3 2 where
  cost := ![1, 1, 1]
  genMin := ![0, 0, 0]
  genMax := ![10, 10, 10]
  ptdf := Matrix.of ![![1, 1], ![0, 0], ![0, 0]]
  flowLimit := ![1 + √(2 / 3), 1 / 2 + √(2 / 3)]
  participation := ![1 / 3, 1 / 3, 1 / 3]

private lemma threeBusCCErrataGrid_genMin : threeBusCCErrataGrid.genMin = ![0, 0, 0] := rfl
private lemma threeBusCCErrataGrid_genMax : threeBusCCErrataGrid.genMax = ![10, 10, 10] := rfl
private lemma threeBusCCErrataGrid_ptdf :
    threeBusCCErrataGrid.ptdf = Matrix.of ![![1, 1], ![0, 0], ![0, 0]] := rfl
private lemma threeBusCCErrataGrid_flowLimit :
    threeBusCCErrataGrid.flowLimit = ![1 + √(2 / 3), 1 / 2 + √(2 / 3)] := rfl
private lemma threeBusCCErrataGrid_participation :
    threeBusCCErrataGrid.participation = ![1 / 3, 1 / 3, 1 / 3] := rfl

/-- `threeBusCCErrataGrid` satisfies all physical `IsPowerGrid` invariants. -/
instance : IsPowerGrid threeBusCCErrataGrid where
  genMin_le_genMax i := by
    rw [threeBusCCErrataGrid_genMin, threeBusCCErrataGrid_genMax]
    fin_cases i <;> norm_num
  flowLimit_nonneg j := by
    rw [threeBusCCErrataGrid_flowLimit]
    have hnn : 0 ≤ √(2 / 3) := Real.sqrt_nonneg (2 / 3)
    fin_cases j
    · change 0 ≤ 1 + √(2 / 3)
      linarith
    · change 0 ≤ 1 / 2 + √(2 / 3)
      linarith
  sum_participation := by
    rw [threeBusCCErrataGrid_participation]
    norm_num [Fin.sum_univ_three]

namespace PowerGrid

/-- Unshifted chance-constrained line screening set: retains line `j` iff there exists `(u, x, r)`
in the continuous-commitment reserve-and-flow screening domain satisfying the effective flow limits
on all `k ≠ j` while reaching the unshifted physical limit `G.flowLimit j ≤ |G.lineFlow x lHat j|`.
-/
noncomputable def paperUnshiftedCCScreenedSet {N M : ℕ} (G : PowerGrid N M)
    (S_cov : Matrix (Fin N) (Fin N) ℝ) (lHat : Fin N → ℝ) (εx εf : ℝ) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun j ↦
    ∃ (u x r : Fin N → ℝ),
      (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      (∀ i, u i * G.genMin i + r i ≤ x i ∧ x i ≤ u i * G.genMax i - r i) ∧
      (∀ i, |G.participation i| * G.totalMismatchStd S_cov *
        (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx) ≤ r i) ∧
      (∑ i, x i - ∑ i, lHat i = 0) ∧
      (∀ k ≠ j, |G.lineFlow x lHat k| ≤ G.ccEffectiveFlowLimit S_cov εf k) ∧
      G.flowLimit j ≤ |G.lineFlow x lHat j|

/-- Definitional expansion of `PowerGrid.paperUnshiftedCCScreenedSet`. -/
theorem paperUnshiftedCCScreenedSet_def {N M : ℕ} (G : PowerGrid N M)
    (S_cov : Matrix (Fin N) (Fin N) ℝ) (lHat : Fin N → ℝ) (εx εf : ℝ) :
    G.paperUnshiftedCCScreenedSet S_cov lHat εx εf =
      (by classical exact Finset.univ.filter fun j ↦
        ∃ (u x r : Fin N → ℝ),
          (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
          (∀ i, u i * G.genMin i + r i ≤ x i ∧ x i ≤ u i * G.genMax i - r i) ∧
          (∀ i, |G.participation i| * G.totalMismatchStd S_cov *
            (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx) ≤ r i) ∧
          (∑ i, x i - ∑ i, lHat i = 0) ∧
          (∀ k ≠ j, |G.lineFlow x lHat k| ≤ G.ccEffectiveFlowLimit S_cov εf k) ∧
          G.flowLimit j ≤ |G.lineFlow x lHat j|) := by rfl

/-- Membership characterization for `PowerGrid.paperUnshiftedCCScreenedSet`. -/
@[simp, grind =]
theorem mem_paperUnshiftedCCScreenedSet_iff {N M : ℕ} {G : PowerGrid N M}
    {S_cov : Matrix (Fin N) (Fin N) ℝ} {lHat : Fin N → ℝ} {εx εf : ℝ} {j : Fin M} :
    j ∈ G.paperUnshiftedCCScreenedSet S_cov lHat εx εf ↔
      ∃ (u x r : Fin N → ℝ),
        (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
        (∀ i, u i * G.genMin i + r i ≤ x i ∧ x i ≤ u i * G.genMax i - r i) ∧
        (∀ i, |G.participation i| * G.totalMismatchStd S_cov *
          (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx) ≤ r i) ∧
        (∑ i, x i - ∑ i, lHat i = 0) ∧
        (∀ k ≠ j, |G.lineFlow x lHat k| ≤ G.ccEffectiveFlowLimit S_cov εf k) ∧
        G.flowLimit j ≤ |G.lineFlow x lHat j| := by
  rw [paperUnshiftedCCScreenedSet_def]
  classical simp

/-- True active line set of the chance-constrained UC feasible region: lines `j` for which there
exists a feasible schedule in `G.ccFeasible P ω lHat εx εf` attaining equality in one of the two
chance constraints on line `j`. -/
noncomputable def ccRealActiveSetErrata {N M : ℕ} (G : PowerGrid N M)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Ω → EuclideanSpace ℝ (Fin N)) (lHat : Fin N → ℝ) (εx εf : ℝ) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun j ↦
    ∃ ux, ux ∈ G.ccFeasible P ω lHat εx εf ∧
      (P.real {ω' | -G.flowLimit j ≤
        G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j} = 1 - εf ∨
      P.real {ω' | G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j ≤
        G.flowLimit j} = 1 - εf)

/-- Definitional expansion of `PowerGrid.ccRealActiveSetErrata`. -/
theorem ccRealActiveSetErrata_def {N M : ℕ} (G : PowerGrid N M)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Ω → EuclideanSpace ℝ (Fin N)) (lHat : Fin N → ℝ) (εx εf : ℝ) :
    G.ccRealActiveSetErrata P ω lHat εx εf =
      (by classical exact Finset.univ.filter fun j ↦
        ∃ ux, ux ∈ G.ccFeasible P ω lHat εx εf ∧
          (P.real {ω' | -G.flowLimit j ≤
            G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j} = 1 - εf ∨
          P.real {ω' | G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j ≤
            G.flowLimit j} = 1 - εf)) := by rfl

/-- Membership characterization for `PowerGrid.ccRealActiveSetErrata`. -/
@[simp, grind =]
theorem mem_ccRealActiveSetErrata_iff {N M : ℕ} {G : PowerGrid N M}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {lHat : Fin N → ℝ} {εx εf : ℝ} {j : Fin M} :
    j ∈ G.ccRealActiveSetErrata P ω lHat εx εf ↔
      ∃ ux, ux ∈ G.ccFeasible P ω lHat εx εf ∧
        (P.real {ω' | -G.flowLimit j ≤
          G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j} = 1 - εf ∨
        P.real {ω' | G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j ≤
          G.flowLimit j} = 1 - εf) := by
  rw [ccRealActiveSetErrata_def]
  classical simp

/-- Base-feasible characterization for `PowerGrid.ccRealActiveSetErrata`. -/
theorem mem_ccRealActiveSetErrata_iff_base {N M : ℕ} {G : PowerGrid N M}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {lHat : Fin N → ℝ} {εx εf : ℝ} {j : Fin M} :
    j ∈ G.ccRealActiveSetErrata P ω lHat εx εf ↔
      ∃ ux, ux ∈ G.ccBaseFeasible P ω lHat εx ∧
        (∀ k ≠ j,
          P.real {ω' | -G.flowLimit k ≤
            G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') k} ≥ 1 - εf ∧
          P.real {ω' | G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') k ≤
            G.flowLimit k} ≥ 1 - εf) ∧
        (P.real {ω' | -G.flowLimit j ≤
            G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j} ≥ 1 - εf ∧
          P.real {ω' | G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j ≤
            G.flowLimit j} ≥ 1 - εf) ∧
        (P.real {ω' | -G.flowLimit j ≤
            G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j} = 1 - εf ∨
          P.real {ω' | G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j ≤
            G.flowLimit j} = 1 - εf) := by
  rw [mem_ccRealActiveSetErrata_iff]
  refine exists_congr fun ux ↦ ?_
  rw [mem_ccFeasible_iff]
  constructor
  · rintro ⟨⟨hbase, hall⟩, heq⟩
    exact ⟨hbase, fun k _ ↦ hall k, hall j, heq⟩
  · rintro ⟨hbase, hne, hj, heq⟩
    refine ⟨⟨hbase, fun k ↦ ?_⟩, heq⟩
    by_cases hkj : k = j
    · subst hkj
      exact hj
    · exact hne k hkj

end PowerGrid

private lemma threeBusCCErrataGrid_lineFlow_eq (x lHat : Fin 3 → ℝ) (j : Fin 2) :
    threeBusCCErrataGrid.lineFlow x lHat j = x 0 - lHat 0 := by
  rw [PowerGrid.lineFlow_apply, threeBusCCErrataGrid_ptdf]
  fin_cases j <;>
    simp [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma threeBusCCErrataGrid_ccFlowDir_eq (j : Fin 2) :
    threeBusCCErrataGrid.ccFlowDir j = (!₂[2 / 3, -1 / 3, -1 / 3] : EuclideanSpace ℝ (Fin 3)) := by
  ext i
  simp only [PowerGrid.ccFlowDir_apply, threeBusCCErrataGrid_ptdf,
    threeBusCCErrataGrid_participation, Fin.sum_univ_three]
  fin_cases j <;> fin_cases i <;>
    simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

private lemma threeBusCCErrataGrid_ccFlowVar (j : Fin 2) :
    ProbabilityTheory.gaussianProjVar 1 (threeBusCCErrataGrid.ccFlowDir j) = 2 / 3 := by
  rw [threeBusCCErrataGrid_ccFlowDir_eq, ProbabilityTheory.gaussianProjVar_eq_sum]
  simp [Fin.sum_univ_three, Matrix.one_apply]
  norm_num

private lemma threeBusCCErrataGrid_ccFlowStd (j : Fin 2) :
    threeBusCCErrataGrid.ccFlowStd 1 j = √(2 / 3) := by
  rw [PowerGrid.ccFlowStd_apply, ProbabilityTheory.gaussianProjStd_apply,
    threeBusCCErrataGrid_ccFlowVar]

private lemma threeBusCCErrataGrid_totalMismatchStd :
    threeBusCCErrataGrid.totalMismatchStd 1 = √3 := by
  rw [PowerGrid.totalMismatchStd_apply, ProbabilityTheory.gaussianProjStd_apply,
    ProbabilityTheory.gaussianProjVar_eq_sum]
  simp [oneEuclideanVec_apply, Matrix.one_apply]

/-- **Counterexample 3 (Unshifted Chance-Constrained Line Screening vs. CC-UC Feasibility)**:
on `threeBusCCErrataGrid` with forecasted net demand `lHat = ![5, 5, 5]`, covariance `S = 1`, and
confidence parameter `ε = 1 - cdf (gaussianReal 0 1) 1 ∈ Set.Ioo 0 1`:
1. Line `1` is omitted from `threeBusCCErrataGrid.paperUnshiftedCCScreenedSet 1 lHat ε ε` because
   line `0` enforces `|x 0 - 5| ≤ ccEffectiveFlowLimit 1 ε 0 = 1 < 1 / 2 + √(2 / 3) = flowLimit 1`.
2. Line `1` belongs to `threeBusCCErrataGrid.ccRealActiveSetErrata`, witnessed by
   `(![1, 1, 1], ![11 / 2, 5, 9 / 2])` where `|x 0 - 5| = 1 / 2 = ccEffectiveFlowLimit 1 ε 1`,
   refuting `ccRealActiveSetErrata ⊆ paperUnshiftedCCScreenedSet`.
3. Dropping line `1` strictly enlarges the chance-constrained feasible set, witnessed by
   `(![1, 1, 1], ![6, 5, 4])`, which belongs to `ccReducedFeasible ... {0}` yet violates line `1`'s
   chance constraint (`|6 - 5| = 1 > 1 / 2`). -/
theorem cc_screening_unshifted_counterexample :
    let lHat : Fin 3 → ℝ := ![5, 5, 5]
    let ε : ℝ := 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1
    IsPowerGrid threeBusCCErrataGrid ∧
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 : Fin 2) ∉ threeBusCCErrataGrid.paperUnshiftedCCScreenedSet 1 lHat ε ε ∧
      (1 : Fin 2) ∈
        threeBusCCErrataGrid.ccRealActiveSetErrata
          (ProbabilityTheory.multivariateGaussian 0 1) id lHat ε ε ∧
      ¬ (threeBusCCErrataGrid.ccRealActiveSetErrata
          (ProbabilityTheory.multivariateGaussian 0 1) id lHat ε ε ⊆
        threeBusCCErrataGrid.paperUnshiftedCCScreenedSet 1 lHat ε ε) ∧
      (![1, 1, 1], ![6, 5, 4]) ∈
        threeBusCCErrataGrid.ccReducedFeasible
          (ProbabilityTheory.multivariateGaussian 0 1) id lHat ε ε {0} ∧
      (![1, 1, 1], ![6, 5, 4]) ∉
        threeBusCCErrataGrid.ccFeasible
          (ProbabilityTheory.multivariateGaussian 0 1) id lHat ε ε ∧
      threeBusCCErrataGrid.ccReducedFeasible
          (ProbabilityTheory.multivariateGaussian 0 1) id lHat ε ε {0} ≠
        threeBusCCErrataGrid.ccFeasible
          (ProbabilityTheory.multivariateGaussian 0 1) id lHat ε ε := by
  intro lHat ε
  have hS : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hsum : ∑ i, threeBusCCErrataGrid.participation i = 1 :=
    IsPowerGrid.sum_participation (G := threeBusCCErrataGrid)
  have hlaw : ProbabilityTheory.HasLaw (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (ProbabilityTheory.multivariateGaussian 0 1)
      (ProbabilityTheory.multivariateGaussian 0 1) :=
    ProbabilityTheory.HasLaw.id
  have hcdf_pos : 0 < ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero 1
  have hcdf_lt : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 1
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hcdf_lt, sub_lt_self 1 hcdf_pos⟩
  have hq : (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) = 1 := by
    have h1ε : 1 - ε = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 := by ring
    rw [h1ε]
    exact MeasureTheory.Measure.quantile_cdf (ProbabilityTheory.gaussianReal 0 1)
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
      ⟨hcdf_pos, hcdf_lt⟩
  have heff0 : threeBusCCErrataGrid.ccEffectiveFlowLimit 1 ε 0 = 1 := by
    rw [PowerGrid.ccEffectiveFlowLimit_apply, threeBusCCErrataGrid_ccFlowStd, hq,
      threeBusCCErrataGrid_flowLimit]
    simp
  have heff1 : threeBusCCErrataGrid.ccEffectiveFlowLimit 1 ε 1 = 1 / 2 := by
    rw [PowerGrid.ccEffectiveFlowLimit_apply, threeBusCCErrataGrid_ccFlowStd, hq,
      threeBusCCErrataGrid_flowLimit]
    simp
  have hhalf_lt_sqrt : (1 / 2 : ℝ) < √(2 / 3) := by
    have hsq : √(2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ √(2 / 3) := Real.sqrt_nonneg (2 / 3)
    nlinarith
  have hsqrt3_lt : √3 < 2 := by
    have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ √3 := Real.sqrt_nonneg 3
    nlinarith
  have hnot_screen : (1 : Fin 2) ∉ threeBusCCErrataGrid.paperUnshiftedCCScreenedSet 1 lHat ε ε := by
    rw [PowerGrid.mem_paperUnshiftedCCScreenedSet_iff]
    rintro ⟨_, x, _, _, _, _, _, hother, hreach⟩
    have hline0 := hother 0 (by decide)
    rw [threeBusCCErrataGrid_lineFlow_eq, heff0] at hline0
    rw [threeBusCCErrataGrid_lineFlow_eq, threeBusCCErrataGrid_flowLimit] at hreach
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hreach
    linarith
  have hmem_active :
      (1 : Fin 2) ∈ threeBusCCErrataGrid.ccRealActiveSetErrata
        (ProbabilityTheory.multivariateGaussian 0 1) id lHat ε ε := by
    rw [PowerGrid.mem_ccRealActiveSetErrata_iff]
    refine ⟨(![1, 1, 1], ![11 / 2, 5, 9 / 2]), ?_, Or.inr ?_⟩
    · rw [threeBusCCErrataGrid.mem_ccFeasible_det_iff hsum hS hlaw lHat hε hε]
      refine ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ ?_, ?_, fun j ↦ ?_⟩
      · rw [threeBusCCErrataGrid_genMin, threeBusCCErrataGrid_genMax,
          threeBusCCErrataGrid_participation, threeBusCCErrataGrid_totalMismatchStd, hq]
        fin_cases i <;> simp <;> norm_num <;> constructor <;> linarith
      · norm_num [lHat, Fin.sum_univ_three]
      · rw [threeBusCCErrataGrid_lineFlow_eq]
        have hx0 : ((![11 / 2, 5, 9 / 2] : Fin 3 → ℝ) 0 - lHat 0) = 1 / 2 := by
          norm_num [lHat]
        rw [hx0, abs_of_pos (by norm_num)]
        fin_cases j
        · change (1 / 2 : ℝ) ≤ threeBusCCErrataGrid.ccEffectiveFlowLimit 1 ε 0
          rw [heff0]
          norm_num
        · change (1 / 2 : ℝ) ≤ threeBusCCErrataGrid.ccEffectiveFlowLimit 1 ε 1
          rw [heff1]
    · have hflow_nom : threeBusCCErrataGrid.lineFlow ![11 / 2, 5, 9 / 2] lHat 1 = 1 / 2 := by
        rw [threeBusCCErrataGrid_lineFlow_eq]
        norm_num [lHat]
      have hlim1 : threeBusCCErrataGrid.flowLimit 1 = 1 / 2 + √(2 / 3) := by
        simp [threeBusCCErrataGrid_flowLimit]
      have hevent :
          {ω' : EuclideanSpace ℝ (Fin 3) |
            threeBusCCErrataGrid.lineFlow
              (threeBusCCErrataGrid.recourseDispatch ![11 / 2, 5, 9 / 2] ω')
              (lHat - ω') 1 ≤ threeBusCCErrataGrid.flowLimit 1} =
            (fun ω' : EuclideanSpace ℝ (Fin 3) ↦
              ⟪threeBusCCErrataGrid.ccFlowDir 1, ω'⟫) ⁻¹' Set.Iic (√(2 / 3)) := by
        ext ω'
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic,
          threeBusCCErrataGrid.ccLineFlow_eq_add_inner, hflow_nom, hlim1]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      dsimp only [id_eq]
      rw [hevent]
      have hcont : Continuous
          (fun ω' : EuclideanSpace ℝ (Fin 3) ↦ ⟪threeBusCCErrataGrid.ccFlowDir 1, ω'⟫) := by
        fun_prop
      rw [← MeasureTheory.map_measureReal_apply hcont.measurable measurableSet_Iic,
        ← ProbabilityTheory.cdf_eq_real]
      let v : ℝ≥0 := (2 / 3 : ℝ).toNNReal
      have hv_coe : (v : ℝ) = 2 / 3 := Real.coe_toNNReal (2 / 3) (by norm_num)
      have hmap :
          (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) 1).map
            (fun ω' ↦ ⟪threeBusCCErrataGrid.ccFlowDir 1, ω'⟫) =
            ProbabilityTheory.gaussianReal 0 v := by
        rw [TauCeti.Probability.map_inner_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin 3)) (threeBusCCErrataGrid.ccFlowDir 1) hS,
          inner_zero_right, ← ProbabilityTheory.gaussianProjVar_apply,
          threeBusCCErrataGrid_ccFlowVar 1]
      have hv : v ≠ 0 := by
        intro h
        have hval : (v : ℝ) = 0 := congrArg NNReal.toReal h
        rw [hv_coe] at hval
        norm_num at hval
      rw [hmap, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv (√(2 / 3)),
        hv_coe, sub_zero, div_self (Real.sqrt_ne_zero'.mpr (by norm_num))]
      ring
  have hnot_sub :
      ¬ (threeBusCCErrataGrid.ccRealActiveSetErrata
          (ProbabilityTheory.multivariateGaussian 0 1) id lHat ε ε ⊆
        threeBusCCErrataGrid.paperUnshiftedCCScreenedSet 1 lHat ε ε) :=
    fun hsub ↦ hnot_screen (hsub hmem_active)
  have hmem_red :
      (![1, 1, 1], ![6, 5, 4]) ∈
        threeBusCCErrataGrid.ccReducedFeasible
          (ProbabilityTheory.multivariateGaussian 0 1) id lHat ε ε {0} := by
    rw [threeBusCCErrataGrid.mem_ccReducedFeasible_iff hsum hS hlaw lHat hε hε {0}]
    refine ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ ?_, ?_, fun j hj ↦ ?_⟩
    · rw [threeBusCCErrataGrid_genMin, threeBusCCErrataGrid_genMax,
        threeBusCCErrataGrid_participation, threeBusCCErrataGrid_totalMismatchStd, hq]
      fin_cases i <;> simp <;> norm_num <;> constructor <;> linarith
    · norm_num [lHat, Fin.sum_univ_three]
    · obtain rfl := Finset.mem_singleton.mp hj
      rw [threeBusCCErrataGrid_lineFlow_eq, heff0]
      norm_num [lHat]
  have hnot_mem_full :
      (![1, 1, 1], ![6, 5, 4]) ∉
        threeBusCCErrataGrid.ccFeasible
          (ProbabilityTheory.multivariateGaussian 0 1) id lHat ε ε := by
    rw [threeBusCCErrataGrid.mem_ccFeasible_det_iff hsum hS hlaw lHat hε hε]
    rintro ⟨_, _, _, hlines⟩
    have hline1 := hlines 1
    rw [threeBusCCErrataGrid_lineFlow_eq, heff1] at hline1
    norm_num [lHat] at hline1
  have hneq_feas :
      threeBusCCErrataGrid.ccReducedFeasible
          (ProbabilityTheory.multivariateGaussian 0 1) id lHat ε ε {0} ≠
        threeBusCCErrataGrid.ccFeasible
          (ProbabilityTheory.multivariateGaussian 0 1) id lHat ε ε := by
    intro heq
    rw [heq] at hmem_red
    exact hnot_mem_full hmem_red
  exact ⟨inferInstance, hε, hnot_screen, hmem_active, hnot_sub, hmem_red, hnot_mem_full,
    hneq_feas⟩

/-! ### Counterexample 4: Printed Lower Transmission Line-Flow Bound -/

namespace PowerGrid

variable {N M : ℕ} (G : PowerGrid N M)

/-- Single-step deterministic UC feasible set using the literal printed positive lower flow bound
`G.flowLimit j ≤ G.lineFlow ux.2 lHat j` in place of `-G.flowLimit j ≤ G.lineFlow ux.2 lHat j`. -/
def literalPrintedDetFeasible (lHat : Fin N → ℝ) : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  {ux ∈ G.singleStepDetBaseFeasible lHat |
    ∀ j, G.flowLimit j ≤ G.lineFlow ux.2 lHat j ∧ G.lineFlow ux.2 lHat j ≤ G.flowLimit j}

/-- Definitional expansion of `PowerGrid.literalPrintedDetFeasible`. -/
theorem literalPrintedDetFeasible_def (lHat : Fin N → ℝ) :
    G.literalPrintedDetFeasible lHat = {ux ∈ G.singleStepDetBaseFeasible lHat |
      ∀ j, G.flowLimit j ≤ G.lineFlow ux.2 lHat j ∧ G.lineFlow ux.2 lHat j ≤ G.flowLimit j} := by
  rfl

/-- Membership characterization for `PowerGrid.literalPrintedDetFeasible`. -/
@[simp, grind =]
theorem mem_literalPrintedDetFeasible_iff {lHat : Fin N → ℝ} {ux : (Fin N → ℝ) × (Fin N → ℝ)} :
    ux ∈ G.literalPrintedDetFeasible lHat ↔ ux ∈ G.singleStepDetBaseFeasible lHat ∧
      ∀ j, G.flowLimit j ≤ G.lineFlow ux.2 lHat j ∧ G.lineFlow ux.2 lHat j ≤ G.flowLimit j := by
  rfl

/-- Robust UC feasible set using the literal printed positive lower flow bound
`G.flowLimit j ≤ G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j` in place of
`-G.flowLimit j ≤ ...`. -/
def literalPrintedRobustFeasible (β₁ β₂ lHat : Fin N → ℝ) :
    Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  {ux ∈ G.robustBaseFeasible β₁ β₂ lHat | ∀ ω ∈ boxUncertaintySet β₁ β₂ lHat, ∀ j,
    G.flowLimit j ≤ G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j ∧
      G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j ≤ G.flowLimit j}

/-- Definitional expansion of `PowerGrid.literalPrintedRobustFeasible`. -/
theorem literalPrintedRobustFeasible_def (β₁ β₂ lHat : Fin N → ℝ) :
    G.literalPrintedRobustFeasible β₁ β₂ lHat =
      {ux ∈ G.robustBaseFeasible β₁ β₂ lHat | ∀ ω ∈ boxUncertaintySet β₁ β₂ lHat, ∀ j,
        G.flowLimit j ≤ G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j ∧
          G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j ≤ G.flowLimit j} := by
  rfl

/-- Membership characterization for `PowerGrid.literalPrintedRobustFeasible`. -/
@[simp, grind =]
theorem mem_literalPrintedRobustFeasible_iff {β₁ β₂ lHat : Fin N → ℝ}
    {ux : (Fin N → ℝ) × (Fin N → ℝ)} :
    ux ∈ G.literalPrintedRobustFeasible β₁ β₂ lHat ↔
      ux ∈ G.robustBaseFeasible β₁ β₂ lHat ∧ ∀ ω ∈ boxUncertaintySet β₁ β₂ lHat, ∀ j,
        G.flowLimit j ≤ G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j ∧
          G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j ≤ G.flowLimit j := by
  rfl

end PowerGrid

/-- **Counterexample 4 (Printed Lower Line-Flow Bound)**: on `twoBusGrid`
(`IsPowerGrid twoBusGrid`):
1. `(![1, 1], ![2, 8])` belongs to `twoBusGrid.singleStepDetFeasible twoBusForecast` yet not to
   `twoBusGrid.literalPrintedDetFeasible twoBusForecast` (since
   `twoBusGrid.lineFlow ![2, 8] twoBusForecast 0 = -3 < 3`).
2. `(![1, 1], ![5, 5])` belongs to
   `twoBusGrid.robustFeasible twoBusBetaLo twoBusBetaHi twoBusForecast` yet not to
   `twoBusGrid.literalPrintedRobustFeasible twoBusBetaLo twoBusBetaHi twoBusForecast` (since at
   `ω = 0`, `twoBusGrid.lineFlow ![5, 5] twoBusForecast 0 = 0 < 3`). -/
theorem literal_lower_flow_bound_counterexample :
    IsPowerGrid twoBusGrid ∧
      (![1, 1], ![2, 8]) ∈ twoBusGrid.singleStepDetFeasible twoBusForecast ∧
      (![1, 1], ![2, 8]) ∉ twoBusGrid.literalPrintedDetFeasible twoBusForecast ∧
      (![1, 1], ![5, 5]) ∈
        twoBusGrid.robustFeasible twoBusBetaLo twoBusBetaHi twoBusForecast ∧
      (![1, 1], ![5, 5]) ∉
        twoBusGrid.literalPrintedRobustFeasible twoBusBetaLo twoBusBetaHi twoBusForecast := by
  refine ⟨inferInstance,
    ((PowerGrid.IsSingleStepDetOptimal_def twoBusGrid twoBusForecast (![1, 1], ![2, 8])).mp
      twoBus_detOptimal_witness.1).1, ?_, twoBus_robustFeasible_witness.2.2.2, ?_⟩
  · rw [PowerGrid.mem_literalPrintedDetFeasible_iff]
    rintro ⟨_, hflow⟩
    have h0 := (hflow 0).1
    simp only [PowerGrid.lineFlow_apply, twoBusGrid_ptdf, twoBusGrid_flowLimit,
      twoBusForecast_eq, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0
    norm_num at h0
  · rw [PowerGrid.mem_literalPrintedRobustFeasible_iff]
    rintro ⟨_, hflow⟩
    have h0 := (hflow 0 twoBus_robustFeasible_witness.2.2.1 0).1
    simp only [PowerGrid.recourseDispatch_zero, sub_zero, PowerGrid.lineFlow_apply,
      twoBusGrid_ptdf, twoBusGrid_flowLimit, twoBusForecast_eq, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    norm_num at h0

end Papers.arxiv_2408_05185
