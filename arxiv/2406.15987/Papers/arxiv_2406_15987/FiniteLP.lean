module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Francis C. Motta, Kevin McGoff, Breschine
Cummins, and Steven B. Haase, "Generalized Measures of Population Synchrony", arXiv:2406.15987
(v1), https://arxiv.org/abs/2406.15987v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2406_15987.Defs

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Data.Fin.VecNotation
import Papers.arxiv_2406_15987.Properties

/-!
# Generalized Measures of Population Synchrony: Finite-State Linear Program

Formalization of Section 5.1 (`\label{ssec:computing_finite_state_spaces}`, Proposition 7
`\label{prop:finite_state_lp_problem}`) and Appendix F of
Francis C. Motta, Kevin McGoff, Breschine Cummins, and Steven B. Haase, *Generalized Measures of
Population Synchrony* (`arXiv:2406.15987v1`).

## Main declarations

- `Papers.arxiv_2406_15987.sqDistMatrix` and `Papers.arxiv_2406_15987.sqDistMatrixFin`:
  the squared distance matrix $C[i, j] = d(i, j)^2$.
- `Papers.arxiv_2406_15987.probVecOfMeasure`, `Papers.arxiv_2406_15987.measureOfProbVec`,
  and `Papers.arxiv_2406_15987.probabilityMeasureEquivProbVec`: the bijection between
  `ProbabilityMeasure M` and length-$p$ probability vectors, together with
  `frechetVariance_eq_iInf_sqDistMatrixFin_mulVec`, `toReal_wassersteinEDist_dirac_sq`, and
  `syncNormConst_sq_eq_iSup_probVec` (Eq. `\eqref{eq:norm_const_finite_state}`).
- `Papers.arxiv_2406_15987.IsFiniteLPFeasible` and
  `Papers.arxiv_2406_15987.IsFiniteLPOptimal`: the $(p + 1)$-variable conceptual LP with
  $1$ equality constraint and $2p$ inequality constraints
  (Eq. `\eqref{eq:norm_const_finite_state_lp}`).
- `Papers.arxiv_2406_15987.lpCostVec`, `Papers.arxiv_2406_15987.lpIneqMatrix`,
  `Papers.arxiv_2406_15987.lpEqMatrix`,
  `Papers.arxiv_2406_15987.IsStandardFiniteLPFeasible`, and
  `Papers.arxiv_2406_15987.IsStandardFiniteLPOptimal`: the standard-form matrix LP in $p + 1$
  variables (Eq. `\eqref{eq:norm_const_finite_state_lp_standard}`), with exact optimality
  equivalences `isFiniteLPOptimal_iff`, `isStandardFiniteLPOptimal_iff`, and existence
  `exists_isStandardFiniteLPOptimal`.
- `Papers.arxiv_2406_15987.lpSlackMatrix`, `Papers.arxiv_2406_15987.lpSlackRhs`,
  `Papers.arxiv_2406_15987.lpSlackCost`: equivalence with `LinearProgramming.IsPrimalOptimal`
  and strong LP duality (`exists_isDualOptimal_of_isStandardFiniteLPOptimal`).
- Concrete three-point witness `{0, 1, 3} ⊂ ℝ` verifying joint non-vacuity of feasibility,
  suboptimality, infeasibility, and optimality.

## Source correspondence

- Section 5.1 (`\label{eq:norm_const_finite_state}`, Proposition 7
  `\label{prop:finite_state_lp_problem}`): `sqDistMatrixFin`,
  `frechetVariance_eq_iInf_sqDistMatrixFin_mulVec`, `syncNormConst_sq_eq_iSup_probVec`,
  `IsFiniteLPOptimal`, `IsStandardFiniteLPOptimal`.
- Appendix F: `IsFiniteLPFeasible`,
  `isFiniteLPOptimal_iff`, `lpCostVec`, `lpIneqMatrix`, `lpEqMatrix`,
  `IsStandardFiniteLPFeasible`, `isStandardFiniteLPOptimal_iff`,
  `exists_isStandardFiniteLPOptimal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Matrix ENNReal

namespace Papers.arxiv_2406_15987

section SquaredDistanceMatrix

/-- The squared-distance matrix `C[x, y] = dist x y ^ 2` on a pseudometric space `M`. -/
def sqDistMatrix (M : Type*) [PseudoMetricSpace M] : Matrix M M ℝ :=
  Matrix.of fun x y ↦ dist x y ^ 2

/-- Definitional unfolding of `sqDistMatrix`. -/
theorem sqDistMatrix_def (M : Type*) [PseudoMetricSpace M] :
    sqDistMatrix M = Matrix.of fun x y ↦ dist x y ^ 2 := by
  rfl

/-- Entry evaluation for `sqDistMatrix`. -/
@[simp, grind =]
theorem sqDistMatrix_apply (M : Type*) [PseudoMetricSpace M] (x y : M) :
    sqDistMatrix M x y = dist x y ^ 2 := by
  rfl

/-- Every entry of `sqDistMatrix M` is nonnegative. -/
theorem sqDistMatrix_nonneg (M : Type*) [PseudoMetricSpace M] (x y : M) :
    0 ≤ sqDistMatrix M x y :=
  sq_nonneg _

/-- Diagonal entries of `sqDistMatrix M` vanish. -/
theorem sqDistMatrix_self (M : Type*) [PseudoMetricSpace M] (x : M) :
    sqDistMatrix M x x = 0 := by
  simp

/-- `sqDistMatrix M` is symmetric entrywise. -/
theorem sqDistMatrix_comm (M : Type*) [PseudoMetricSpace M] (x y : M) :
    sqDistMatrix M x y = sqDistMatrix M y x := by
  simp [dist_comm]

/-- `sqDistMatrix M` is a symmetric matrix. -/
theorem isSymm_sqDistMatrix (M : Type*) [PseudoMetricSpace M] :
    (sqDistMatrix M).IsSymm := by
  ext x y
  exact sqDistMatrix_comm M y x

/-- The indexed `p × p` squared-distance matrix `C[i, j] = dist (e.symm i) (e.symm j) ^ 2`
associated with an enumeration `e : M ≃ Fin p`. -/
def sqDistMatrixFin (M : Type*) {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ dist (e.symm i) (e.symm j) ^ 2

/-- Definitional unfolding of `sqDistMatrixFin`. -/
theorem sqDistMatrixFin_def (M : Type*) {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p) :
    sqDistMatrixFin M e = Matrix.of fun i j ↦ dist (e.symm i) (e.symm j) ^ 2 := by
  rfl

/-- Entry evaluation for `sqDistMatrixFin`. -/
@[simp, grind =]
theorem sqDistMatrixFin_apply (M : Type*) {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p)
    (i j : Fin p) :
    sqDistMatrixFin M e i j = dist (e.symm i) (e.symm j) ^ 2 := by
  rfl

/-- Every entry of `sqDistMatrixFin M e` is nonnegative. -/
theorem sqDistMatrixFin_nonneg (M : Type*) {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p)
    (i j : Fin p) :
    0 ≤ sqDistMatrixFin M e i j :=
  sq_nonneg _

/-- Diagonal entries of `sqDistMatrixFin M e` vanish. -/
theorem sqDistMatrixFin_self (M : Type*) {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p)
    (i : Fin p) :
    sqDistMatrixFin M e i i = 0 := by
  simp

/-- `sqDistMatrixFin M e` is symmetric entrywise. -/
theorem sqDistMatrixFin_comm (M : Type*) {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p)
    (i j : Fin p) :
    sqDistMatrixFin M e i j = sqDistMatrixFin M e j i := by
  simp [dist_comm]

/-- `sqDistMatrixFin M e` is a symmetric matrix. -/
theorem isSymm_sqDistMatrixFin (M : Type*) {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p) :
    (sqDistMatrixFin M e).IsSymm := by
  ext i j
  exact sqDistMatrixFin_comm M e j i

/-- `sqDistMatrixFin M e` is the `e.symm`-submatrix of `sqDistMatrix M`. -/
theorem sqDistMatrixFin_eq_submatrix (M : Type*) {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p) :
    sqDistMatrixFin M e = (sqDistMatrix M).submatrix e.symm e.symm := by
  rfl

/-- Explicit coordinate formula for `sqDistMatrixFin M e *ᵥ π`. -/
theorem sqDistMatrixFin_mulVec_apply (M : Type*) {p : ℕ} [PseudoMetricSpace M]
    (e : M ≃ Fin p) (π : Fin p → ℝ) (i : Fin p) :
    (sqDistMatrixFin M e *ᵥ π) i = ∑ j : Fin p, dist (e.symm i) (e.symm j) ^ 2 * π j := by
  simp [Matrix.mulVec, dotProduct]

end SquaredDistanceMatrix

section ProbabilityVectorBridge

/-- The probability vector in `Fin p → ℝ` induced by a probability measure `π` on `M` via
`e : M ≃ Fin p`. -/
def probVecOfMeasure {M : Type*} {p : ℕ} [MeasurableSpace M] (e : M ≃ Fin p)
    (π : ProbabilityMeasure M) : Fin p → ℝ :=
  fun i ↦ (π : Measure M).real {e.symm i}

/-- Definitional unfolding of `probVecOfMeasure`. -/
theorem probVecOfMeasure_def {M : Type*} {p : ℕ} [MeasurableSpace M] (e : M ≃ Fin p)
    (π : ProbabilityMeasure M) :
    probVecOfMeasure e π = fun i ↦ (π : Measure M).real {e.symm i} := by
  rfl

/-- Coordinate formula for `probVecOfMeasure`. -/
@[simp, grind =]
theorem probVecOfMeasure_apply {M : Type*} {p : ℕ} [MeasurableSpace M] (e : M ≃ Fin p)
    (π : ProbabilityMeasure M) (i : Fin p) :
    probVecOfMeasure e π i = (π : Measure M).real {e.symm i} := by
  rfl

/-- Every coordinate of `probVecOfMeasure e π` is nonnegative. -/
theorem probVecOfMeasure_nonneg {M : Type*} {p : ℕ} [MeasurableSpace M] (e : M ≃ Fin p)
    (π : ProbabilityMeasure M) (i : Fin p) :
    0 ≤ probVecOfMeasure e π i :=
  measureReal_nonneg

/-- Coordinates of `probVecOfMeasure e π` sum to `1` on a finite space. -/
theorem sum_probVecOfMeasure {M : Type*} {p : ℕ} [MeasurableSpace M]
    [MeasurableSingletonClass M] (e : M ≃ Fin p) (π : ProbabilityMeasure M) :
    ∑ i : Fin p, probVecOfMeasure e π i = 1 := by
  have : Finite M := Finite.of_equiv (Fin p) e.symm
  let : Fintype M := Fintype.ofFinite M
  have hint : ∫ _ : M, (1 : ℝ) ∂(π : Measure M) =
      ∑ x : M, (π : Measure M).real {x} • (1 : ℝ) :=
    integral_fintype (integrable_const (1 : ℝ))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hint
  rw [probVecOfMeasure_def]
  calc ∑ i : Fin p, (π : Measure M).real {e.symm i}
      = ∑ x : M, (π : Measure M).real {x} := e.symm.sum_comp fun x ↦ (π : Measure M).real {x}
    _ = 1 := hint.symm

/-- The discrete measure on `M` with weights `π : Fin p → ℝ` along `e : M ≃ Fin p`. -/
def measureOfVec {M : Type*} {p : ℕ} [MeasurableSpace M] (e : M ≃ Fin p)
    (π : Fin p → ℝ) : Measure M :=
  Measure.sum fun i : Fin p ↦ ENNReal.ofReal (π i) • Measure.dirac (e.symm i)

/-- Definitional unfolding of `measureOfVec`. -/
theorem measureOfVec_def {M : Type*} {p : ℕ} [MeasurableSpace M] (e : M ≃ Fin p)
    (π : Fin p → ℝ) :
    measureOfVec e π =
      Measure.sum fun i : Fin p ↦ ENNReal.ofReal (π i) • Measure.dirac (e.symm i) := by
  rfl

/-- Mass assigned to `{e.symm j}` by `measureOfVec e π`. -/
@[simp]
theorem measureOfVec_singleton {M : Type*} {p : ℕ} [MeasurableSpace M]
    [MeasurableSingletonClass M] (e : M ≃ Fin p) (π : Fin p → ℝ) (j : Fin p) :
    measureOfVec e π {e.symm j} = ENNReal.ofReal (π j) := by
  rw [measureOfVec_def, Measure.sum_apply_of_countable, tsum_fintype]
  simp only [smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Total mass of `measureOfVec e π` on `Set.univ`. -/
theorem measureOfVec_univ {M : Type*} {p : ℕ} [MeasurableSpace M] (e : M ≃ Fin p)
    (π : Fin p → ℝ) :
    measureOfVec e π Set.univ = ∑ i : Fin p, ENNReal.ofReal (π i) := by
  rw [measureOfVec_def, Measure.sum_apply_of_countable, tsum_fintype]
  simp

/-- A nonnegative vector summing to `1` induces a probability measure on `M`. -/
theorem isProbabilityMeasure_measureOfVec {M : Type*} {p : ℕ} [MeasurableSpace M]
    (e : M ≃ Fin p) {π : Fin p → ℝ} (hnn : ∀ i, 0 ≤ π i) (hsum : ∑ i, π i = 1) :
    IsProbabilityMeasure (measureOfVec e π) := by
  refine ⟨?_⟩
  rw [measureOfVec_univ, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnn i), hsum,
    ENNReal.ofReal_one]

/-- The `ProbabilityMeasure M` associated with a probability vector `π : Fin p → ℝ`. -/
def measureOfProbVec {M : Type*} {p : ℕ} [MeasurableSpace M] (e : M ≃ Fin p)
    {π : Fin p → ℝ} (hnn : ∀ i, 0 ≤ π i) (hsum : ∑ i, π i = 1) : ProbabilityMeasure M :=
  ⟨measureOfVec e π, isProbabilityMeasure_measureOfVec e hnn hsum⟩

/-- Underlying measure of `measureOfProbVec`. -/
@[simp]
theorem coe_measureOfProbVec {M : Type*} {p : ℕ} [MeasurableSpace M] (e : M ≃ Fin p)
    {π : Fin p → ℝ} (hnn : ∀ i, 0 ≤ π i) (hsum : ∑ i, π i = 1) :
    (measureOfProbVec e hnn hsum : Measure M) = measureOfVec e π := by
  rfl

/-- Converting a probability vector to a `ProbabilityMeasure` and back recovers the vector. -/
@[simp]
theorem probVecOfMeasure_measureOfProbVec {M : Type*} {p : ℕ} [MeasurableSpace M]
    [MeasurableSingletonClass M] (e : M ≃ Fin p) {π : Fin p → ℝ}
    (hnn : ∀ i, 0 ≤ π i) (hsum : ∑ i, π i = 1) :
    probVecOfMeasure e (measureOfProbVec e hnn hsum) = π := by
  ext j
  rw [probVecOfMeasure_apply, coe_measureOfProbVec, measureReal_def,
    measureOfVec_singleton, ENNReal.toReal_ofReal (hnn j)]

/-- Converting a `ProbabilityMeasure` to a probability vector and back recovers the measure. -/
@[simp]
theorem measureOfProbVec_probVecOfMeasure {M : Type*} {p : ℕ} [MeasurableSpace M]
    [MeasurableSingletonClass M] (e : M ≃ Fin p) (π : ProbabilityMeasure M) :
    measureOfProbVec e (probVecOfMeasure_nonneg e π) (sum_probVecOfMeasure e π) = π := by
  have : Countable M := Function.Injective.countable e.injective
  refine Subtype.ext (Measure.ext_of_singleton fun x ↦ ?_)
  change (measureOfProbVec e (probVecOfMeasure_nonneg e π)
    (sum_probVecOfMeasure e π) : Measure M) {x} = (π : Measure M) {x}
  rw [coe_measureOfProbVec, ← e.symm_apply_apply x, measureOfVec_singleton,
    probVecOfMeasure_apply, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top (π : Measure M) _)]

/-- Explicit bijection between `ProbabilityMeasure M` and length-`p` probability vectors. -/
def probabilityMeasureEquivProbVec {M : Type*} {p : ℕ} [MeasurableSpace M]
    [MeasurableSingletonClass M] (e : M ≃ Fin p) :
    ProbabilityMeasure M ≃ {v : Fin p → ℝ // (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1} where
  toFun π := ⟨probVecOfMeasure e π, probVecOfMeasure_nonneg e π, sum_probVecOfMeasure e π⟩
  invFun v := measureOfProbVec e v.2.1 v.2.2
  left_inv π := measureOfProbVec_probVecOfMeasure e π
  right_inv v := Subtype.ext (probVecOfMeasure_measureOfProbVec e v.2.1 v.2.2)

/-- Forward application of `probabilityMeasureEquivProbVec`. -/
@[simp]
theorem probabilityMeasureEquivProbVec_apply {M : Type*} {p : ℕ} [MeasurableSpace M]
    [MeasurableSingletonClass M] (e : M ≃ Fin p) (π : ProbabilityMeasure M) :
    (probabilityMeasureEquivProbVec e π : Fin p → ℝ) = probVecOfMeasure e π := by
  rfl

/-- Inverse application of `probabilityMeasureEquivProbVec`. -/
@[simp]
theorem probabilityMeasureEquivProbVec_symm_apply {M : Type*} {p : ℕ} [MeasurableSpace M]
    [MeasurableSingletonClass M] (e : M ≃ Fin p)
    (v : {v : Fin p → ℝ // (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}) :
    (probabilityMeasureEquivProbVec e).symm v = measureOfProbVec e v.2.1 v.2.2 := by
  rfl

section VarianceFormula

variable {M : Type*} {p : ℕ} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The expected squared distance from `e.symm i` under `π` equals `(C *ᵥ π_vec) i`. -/
theorem integral_dist_sq_eq_sqDistMatrixFin_mulVec (e : M ≃ Fin p) (π : ProbabilityMeasure M)
    (i : Fin p) :
    ∫ x : M, dist x (e.symm i) ^ 2 ∂(π : Measure M) =
      (sqDistMatrixFin M e *ᵥ probVecOfMeasure e π) i := by
  have : Finite M := Finite.of_equiv (Fin p) e.symm
  let : Fintype M := Fintype.ofFinite M
  have : CompactSpace M := Finite.compactSpace
  rw [integral_fintype (integrable_dist_sq (π : Measure M) (e.symm i)),
    sqDistMatrixFin_mulVec_apply, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [probVecOfMeasure_apply, smul_eq_mul, mul_comm, dist_comm]

/-- The squared `2`-Wasserstein distance between `π` and `δ_{e.symm i}` equals `(C *ᵥ π_vec) i`
(Section 5.1, line 570; Appendix F, line 1880). -/
theorem toReal_wassersteinEDist_dirac_sq (e : M ≃ Fin p) (π : ProbabilityMeasure M) (i : Fin p) :
    (TauCeti.wassersteinEDist 2 (π : Measure M) (Measure.dirac (e.symm i))).toReal ^ 2 =
      (sqDistMatrixFin M e *ᵥ probVecOfMeasure e π) i := by
  have : Finite M := Finite.of_equiv (Fin p) e.symm
  have : CompactSpace M := Finite.compactSpace
  have : SecondCountableTopology M := inferInstance
  rw [toReal_wassersteinEDist_two_dirac (π : Measure M) (e.symm i)
      (integrable_dist_sq (π : Measure M) (e.symm i)),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    integral_dist_sq_eq_sqDistMatrixFin_mulVec]

/-- Fréchet variance on a finite metric space equals `⨅ i, (C *ᵥ probVecOfMeasure e π) i`. -/
theorem frechetVariance_eq_iInf_sqDistMatrixFin_mulVec (e : M ≃ Fin p)
    (π : ProbabilityMeasure M) :
    frechetVariance (π : Measure M) =
      ⨅ i : Fin p, (sqDistMatrixFin M e *ᵥ probVecOfMeasure e π) i := by
  rw [frechetVariance_def, ← e.symm.iInf_comp]
  exact iInf_congr fun i ↦ integral_dist_sq_eq_sqDistMatrixFin_mulVec e π i

/-- Fréchet variance of `measureOfProbVec e hnn hsum` equals `⨅ i, (C *ᵥ π) i`. -/
theorem frechetVariance_measureOfProbVec (e : M ≃ Fin p) {π : Fin p → ℝ}
    (hnn : ∀ i, 0 ≤ π i) (hsum : ∑ i, π i = 1) :
    frechetVariance (measureOfProbVec e hnn hsum : Measure M) =
      ⨅ i : Fin p, (sqDistMatrixFin M e *ᵥ π) i := by
  rw [frechetVariance_eq_iInf_sqDistMatrixFin_mulVec e (measureOfProbVec e hnn hsum),
    probVecOfMeasure_measureOfProbVec]

/-- Eq. `\eqref{eq:norm_const_finite_state}`: on a nonempty finite Borel metric space,
`ν_{(M, d)}^2 = sup_{π ∈ P(M)} min_i (C *ᵥ π)_i`. -/
theorem syncNormConst_sq_eq_iSup_probVec [Nonempty M] (e : M ≃ Fin p) :
    syncNormConst M ^ 2 =
      ⨆ v : {v : Fin p → ℝ // (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1},
        ⨅ i : Fin p, (sqDistMatrixFin M e *ᵥ v.1) i := by
  have : Finite M := Finite.of_equiv (Fin p) e.symm
  have : CompactSpace M := Finite.compactSpace
  rw [syncNormConst_sq_eq_iSup_frechetVariance,
    ← (probabilityMeasureEquivProbVec e).symm.iSup_comp]
  refine iSup_congr fun v ↦ ?_
  rw [probabilityMeasureEquivProbVec_symm_apply, frechetVariance_measureOfProbVec]

end VarianceFormula

end ProbabilityVectorBridge

section FiniteLPFormulations

/-- Feasibility for the conceptual `(p + 1)`-variable LP
(Eq. `\eqref{eq:norm_const_finite_state_lp}`): `t ≤ (C *ᵥ π) i` for all `i`, `∑ i, π i = 1`,
and `0 ≤ π i` for all `i` (`1` equality constraint and `2p` inequality constraints). -/
def IsFiniteLPFeasible (M : Type*) [PseudoMetricSpace M] {p : ℕ} (e : M ≃ Fin p)
    (π : Fin p → ℝ) (t : ℝ) : Prop :=
  (∀ i : Fin p, t ≤ (sqDistMatrixFin M e *ᵥ π) i) ∧ ∑ i : Fin p, π i = 1 ∧ ∀ i : Fin p, 0 ≤ π i

/-- Definitional unfolding of `IsFiniteLPFeasible`. -/
theorem isFiniteLPFeasible_def (M : Type*) [PseudoMetricSpace M] {p : ℕ} (e : M ≃ Fin p)
    (π : Fin p → ℝ) (t : ℝ) :
    IsFiniteLPFeasible M e π t =
      ((∀ i : Fin p, t ≤ (sqDistMatrixFin M e *ᵥ π) i) ∧
        ∑ i : Fin p, π i = 1 ∧ ∀ i : Fin p, 0 ≤ π i) := by
  rfl

/-- Characterization of `IsFiniteLPFeasible`. -/
@[simp, grind =]
theorem isFiniteLPFeasible_iff (M : Type*) [PseudoMetricSpace M] {p : ℕ} (e : M ≃ Fin p)
    (π : Fin p → ℝ) (t : ℝ) :
    IsFiniteLPFeasible M e π t ↔
      (∀ i : Fin p, t ≤ (sqDistMatrixFin M e *ᵥ π) i) ∧
        ∑ i : Fin p, π i = 1 ∧ ∀ i : Fin p, 0 ≤ π i :=
  .rfl

/-- Epigraph inequality for a feasible `(π, t)`. -/
theorem IsFiniteLPFeasible.le_mulVec {M : Type*} [PseudoMetricSpace M] {p : ℕ}
    {e : M ≃ Fin p} {π : Fin p → ℝ} {t : ℝ} (h : IsFiniteLPFeasible M e π t) (i : Fin p) :
    t ≤ (sqDistMatrixFin M e *ᵥ π) i := h.1 i

/-- Probability normalization equality for a feasible `(π, t)`. -/
theorem IsFiniteLPFeasible.sum_eq_one {M : Type*} [PseudoMetricSpace M] {p : ℕ}
    {e : M ≃ Fin p} {π : Fin p → ℝ} {t : ℝ} (h : IsFiniteLPFeasible M e π t) :
    ∑ i : Fin p, π i = 1 := h.2.1

/-- Coordinatewise nonnegativity for a feasible `(π, t)`. -/
theorem IsFiniteLPFeasible.nonneg {M : Type*} [PseudoMetricSpace M] {p : ℕ}
    {e : M ≃ Fin p} {π : Fin p → ℝ} {t : ℝ} (h : IsFiniteLPFeasible M e π t) (i : Fin p) :
    0 ≤ π i := h.2.2 i

/-- Optimality for the conceptual `(p + 1)`-variable LP
(Eq. `\eqref{eq:norm_const_finite_state_lp}`): `(π, t)` is feasible and maximizes `t`. -/
def IsFiniteLPOptimal (M : Type*) [PseudoMetricSpace M] {p : ℕ} (e : M ≃ Fin p)
    (π : Fin p → ℝ) (t : ℝ) : Prop :=
  IsFiniteLPFeasible M e π t ∧ ∀ π' t', IsFiniteLPFeasible M e π' t' → t' ≤ t

/-- Definitional unfolding of `IsFiniteLPOptimal`. -/
theorem isFiniteLPOptimal_def (M : Type*) [PseudoMetricSpace M] {p : ℕ} (e : M ≃ Fin p)
    (π : Fin p → ℝ) (t : ℝ) :
    IsFiniteLPOptimal M e π t =
      (IsFiniteLPFeasible M e π t ∧ ∀ π' t', IsFiniteLPFeasible M e π' t' → t' ≤ t) := by
  rfl

/-- An optimal `(π, t)` is feasible. -/
theorem IsFiniteLPOptimal.isFiniteLPFeasible {M : Type*} [PseudoMetricSpace M] {p : ℕ}
    {e : M ≃ Fin p} {π : Fin p → ℝ} {t : ℝ} (h : IsFiniteLPOptimal M e π t) :
    IsFiniteLPFeasible M e π t := h.1

/-- Objective bound for an optimal `(π, t)`. -/
theorem IsFiniteLPOptimal.le_of_feasible {M : Type*} [PseudoMetricSpace M] {p : ℕ}
    {e : M ≃ Fin p} {π : Fin p → ℝ} {t : ℝ} (h : IsFiniteLPOptimal M e π t)
    {π' : Fin p → ℝ} {t' : ℝ} (h' : IsFiniteLPFeasible M e π' t') : t' ≤ t := h.2 π' t' h'

/-- Cost vector `c = [0, ..., 0, -1] ∈ ℝ^{p+1}` in
Eq. `\eqref{eq:norm_const_finite_state_lp_standard}`. -/
def lpCostVec (p : ℕ) : Fin (p + 1) → ℝ :=
  Fin.snoc (fun _ : Fin p ↦ (0 : ℝ)) (-1)

/-- Definitional unfolding of `lpCostVec`. -/
theorem lpCostVec_def (p : ℕ) :
    lpCostVec p = Fin.snoc (fun _ : Fin p ↦ (0 : ℝ)) (-1) := by
  rfl

/-- First `p` coordinates of `lpCostVec p` vanish. -/
@[simp, grind =]
theorem lpCostVec_castSucc (p : ℕ) (i : Fin p) : lpCostVec p i.castSucc = 0 := by
  simp [lpCostVec]

/-- Last coordinate of `lpCostVec p` is `-1`. -/
@[simp, grind =]
theorem lpCostVec_last (p : ℕ) : lpCostVec p (Fin.last p) = -1 := by
  simp [lpCostVec]

/-- Objective evaluation `lpCostVec p ⬝ᵥ x = -x (Fin.last p)`. -/
@[simp]
theorem lpCostVec_dotProduct (p : ℕ) (x : Fin (p + 1) → ℝ) :
    lpCostVec p ⬝ᵥ x = -x (Fin.last p) := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp

/-- Inequality matrix `A_ub = [-C | 1] : Matrix (Fin p) (Fin (p + 1)) ℝ` in
Eq. `\eqref{eq:norm_const_finite_state_lp_standard}`. -/
def lpIneqMatrix (M : Type*) {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p) :
    Matrix (Fin p) (Fin (p + 1)) ℝ :=
  Matrix.of fun i ↦ Fin.snoc (fun j ↦ -sqDistMatrixFin M e i j) 1

/-- Definitional unfolding of `lpIneqMatrix`. -/
theorem lpIneqMatrix_def (M : Type*) {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p) :
    lpIneqMatrix M e = Matrix.of fun i ↦ Fin.snoc (fun j ↦ -sqDistMatrixFin M e i j) 1 := by
  rfl

/-- Entry of `lpIneqMatrix` on the first `p` columns. -/
@[simp, grind =]
theorem lpIneqMatrix_castSucc (M : Type*) {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p)
    (i j : Fin p) :
    lpIneqMatrix M e i j.castSucc = -sqDistMatrixFin M e i j := by
  simp [lpIneqMatrix]

/-- Entry of `lpIneqMatrix` in the last column. -/
@[simp, grind =]
theorem lpIneqMatrix_last (M : Type*) {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p)
    (i : Fin p) :
    lpIneqMatrix M e i (Fin.last p) = 1 := by
  simp [lpIneqMatrix]

/-- Matrix-vector action of `lpIneqMatrix M e`. -/
@[simp]
theorem lpIneqMatrix_mulVec_apply (M : Type*) {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p)
    (x : Fin (p + 1) → ℝ) (i : Fin p) :
    (lpIneqMatrix M e *ᵥ x) i = -(sqDistMatrixFin M e *ᵥ Fin.init x) i + x (Fin.last p) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp [Matrix.mulVec, dotProduct, Fin.init]

/-- Equality constraint matrix `A_eq = [1, ..., 1, 0] : Matrix Unit (Fin (p + 1)) ℝ` in
Eq. `\eqref{eq:norm_const_finite_state_lp_standard}`. -/
def lpEqMatrix (p : ℕ) : Matrix Unit (Fin (p + 1)) ℝ :=
  Matrix.of fun _ ↦ Fin.snoc (fun _ : Fin p ↦ (1 : ℝ)) 0

/-- Definitional unfolding of `lpEqMatrix`. -/
theorem lpEqMatrix_def (p : ℕ) :
    lpEqMatrix p = Matrix.of fun _ ↦ Fin.snoc (fun _ : Fin p ↦ (1 : ℝ)) 0 := by
  rfl

/-- Entry of `lpEqMatrix` on the first `p` columns. -/
@[simp, grind =]
theorem lpEqMatrix_castSucc (p : ℕ) (u : Unit) (i : Fin p) :
    lpEqMatrix p u i.castSucc = 1 := by
  simp [lpEqMatrix]

/-- Entry of `lpEqMatrix` in the last column. -/
@[simp, grind =]
theorem lpEqMatrix_last (p : ℕ) (u : Unit) :
    lpEqMatrix p u (Fin.last p) = 0 := by
  simp [lpEqMatrix]

/-- Matrix-vector action of `lpEqMatrix p`. -/
@[simp]
theorem lpEqMatrix_mulVec_apply (p : ℕ) (x : Fin (p + 1) → ℝ) (u : Unit) :
    (lpEqMatrix p *ᵥ x) u = ∑ i : Fin p, x i.castSucc := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp

/-- Feasibility for the standard-form matrix LP
(Eq. `\eqref{eq:norm_const_finite_state_lp_standard}`): `A_ub x ≤ 0`, `A_eq x = 1`, and
`0 ≤ x i.castSucc` for `i : Fin p` (while `t = x (Fin.last p)` is sign-unrestricted). -/
def IsStandardFiniteLPFeasible (M : Type*) [PseudoMetricSpace M] {p : ℕ} (e : M ≃ Fin p)
    (x : Fin (p + 1) → ℝ) : Prop :=
  (∀ i : Fin p, (lpIneqMatrix M e *ᵥ x) i ≤ 0) ∧
    (lpEqMatrix p *ᵥ x) () = 1 ∧ ∀ i : Fin p, 0 ≤ x i.castSucc

/-- Definitional unfolding of `IsStandardFiniteLPFeasible`. -/
theorem isStandardFiniteLPFeasible_def (M : Type*) [PseudoMetricSpace M] {p : ℕ}
    (e : M ≃ Fin p) (x : Fin (p + 1) → ℝ) :
    IsStandardFiniteLPFeasible M e x =
      ((∀ i : Fin p, (lpIneqMatrix M e *ᵥ x) i ≤ 0) ∧
        (lpEqMatrix p *ᵥ x) () = 1 ∧ ∀ i : Fin p, 0 ≤ x i.castSucc) := by
  rfl

/-- Inequality constraints of `IsStandardFiniteLPFeasible`. -/
theorem IsStandardFiniteLPFeasible.ineq_le_zero {M : Type*} [PseudoMetricSpace M] {p : ℕ}
    {e : M ≃ Fin p} {x : Fin (p + 1) → ℝ} (h : IsStandardFiniteLPFeasible M e x) (i : Fin p) :
    (lpIneqMatrix M e *ᵥ x) i ≤ 0 := h.1 i

/-- Equality constraint of `IsStandardFiniteLPFeasible`. -/
theorem IsStandardFiniteLPFeasible.eq_one {M : Type*} [PseudoMetricSpace M] {p : ℕ}
    {e : M ≃ Fin p} {x : Fin (p + 1) → ℝ} (h : IsStandardFiniteLPFeasible M e x) :
    (lpEqMatrix p *ᵥ x) () = 1 := h.2.1

/-- Nonnegativity of probability coordinates in `IsStandardFiniteLPFeasible`. -/
theorem IsStandardFiniteLPFeasible.nonneg {M : Type*} [PseudoMetricSpace M] {p : ℕ}
    {e : M ≃ Fin p} {x : Fin (p + 1) → ℝ} (h : IsStandardFiniteLPFeasible M e x) (i : Fin p) :
    0 ≤ x i.castSucc := h.2.2 i

/-- Optimality for the standard-form matrix LP
(Eq. `\eqref{eq:norm_const_finite_state_lp_standard}`): `x` is feasible and minimizes
`lpCostVec p ⬝ᵥ x`. -/
def IsStandardFiniteLPOptimal (M : Type*) [PseudoMetricSpace M] {p : ℕ} (e : M ≃ Fin p)
    (x : Fin (p + 1) → ℝ) : Prop :=
  IsStandardFiniteLPFeasible M e x ∧
    ∀ x', IsStandardFiniteLPFeasible M e x' → lpCostVec p ⬝ᵥ x ≤ lpCostVec p ⬝ᵥ x'

/-- Definitional unfolding of `IsStandardFiniteLPOptimal`. -/
theorem isStandardFiniteLPOptimal_def (M : Type*) [PseudoMetricSpace M] {p : ℕ}
    (e : M ≃ Fin p) (x : Fin (p + 1) → ℝ) :
    IsStandardFiniteLPOptimal M e x =
      (IsStandardFiniteLPFeasible M e x ∧
        ∀ x', IsStandardFiniteLPFeasible M e x' → lpCostVec p ⬝ᵥ x ≤ lpCostVec p ⬝ᵥ x') := by
  rfl

/-- An optimal standard-form LP vector is feasible. -/
theorem IsStandardFiniteLPOptimal.isStandardFiniteLPFeasible {M : Type*} [PseudoMetricSpace M]
    {p : ℕ} {e : M ≃ Fin p} {x : Fin (p + 1) → ℝ} (h : IsStandardFiniteLPOptimal M e x) :
    IsStandardFiniteLPFeasible M e x := h.1

/-- Objective bound for an optimal standard-form LP vector. -/
theorem IsStandardFiniteLPOptimal.dotProduct_le {M : Type*} [PseudoMetricSpace M] {p : ℕ}
    {e : M ≃ Fin p} {x : Fin (p + 1) → ℝ} (h : IsStandardFiniteLPOptimal M e x)
    {x' : Fin (p + 1) → ℝ} (h' : IsStandardFiniteLPFeasible M e x') :
    lpCostVec p ⬝ᵥ x ≤ lpCostVec p ⬝ᵥ x' := h.2 x' h'

/-- Equivalence between standard-form matrix LP feasibility and conceptual LP feasibility. -/
theorem isStandardFiniteLPFeasible_iff_isFiniteLPFeasible {M : Type*} [PseudoMetricSpace M]
    {p : ℕ} (e : M ≃ Fin p) (x : Fin (p + 1) → ℝ) :
    IsStandardFiniteLPFeasible M e x ↔ IsFiniteLPFeasible M e (Fin.init x) (x (Fin.last p)) := by
  rw [isStandardFiniteLPFeasible_def, isFiniteLPFeasible_iff]
  simp only [lpIneqMatrix_mulVec_apply, lpEqMatrix_mulVec_apply, neg_add_le_iff_le_add,
    add_zero, Fin.init]

/-- Standard-form LP feasibility for `Fin.snoc π t`. -/
@[simp]
theorem isStandardFiniteLPFeasible_snoc_iff {M : Type*} [PseudoMetricSpace M] {p : ℕ}
    (e : M ≃ Fin p) (π : Fin p → ℝ) (t : ℝ) :
    IsStandardFiniteLPFeasible M e (Fin.snoc π t) ↔ IsFiniteLPFeasible M e π t := by
  rw [isStandardFiniteLPFeasible_iff_isFiniteLPFeasible, Fin.init_snoc, Fin.snoc_last]

/-- Exact equivalence between standard-form LP optimality and conceptual LP optimality. -/
theorem isStandardFiniteLPOptimal_iff_isFiniteLPOptimal {M : Type*} [PseudoMetricSpace M]
    {p : ℕ} (e : M ≃ Fin p) (x : Fin (p + 1) → ℝ) :
    IsStandardFiniteLPOptimal M e x ↔ IsFiniteLPOptimal M e (Fin.init x) (x (Fin.last p)) := by
  rw [isStandardFiniteLPOptimal_def, isFiniteLPOptimal_def,
    isStandardFiniteLPFeasible_iff_isFiniteLPFeasible]
  refine and_congr_right fun _ ↦ ⟨fun h π' t' h' ↦ ?_, fun h x' h' ↦ ?_⟩
  · have h'std := (isStandardFiniteLPFeasible_snoc_iff e π' t').mpr h'
    have hle := h (Fin.snoc π' t') h'std
    simp only [lpCostVec_dotProduct, Fin.snoc_last] at hle
    linarith
  · have h'fin := (isStandardFiniteLPFeasible_iff_isFiniteLPFeasible e x').mp h'
    have hle := h (Fin.init x') (x' (Fin.last p)) h'fin
    simp only [lpCostVec_dotProduct]
    linarith

/-- Standard-form LP optimality for `Fin.snoc π t`. -/
@[simp]
theorem isStandardFiniteLPOptimal_snoc_iff {M : Type*} [PseudoMetricSpace M] {p : ℕ}
    (e : M ≃ Fin p) (π : Fin p → ℝ) (t : ℝ) :
    IsStandardFiniteLPOptimal M e (Fin.snoc π t) ↔ IsFiniteLPOptimal M e π t := by
  rw [isStandardFiniteLPOptimal_iff_isFiniteLPOptimal, Fin.init_snoc, Fin.snoc_last]

private lemma nonempty_fin_of_equiv {M : Type*} {p : ℕ} [Nonempty M] (e : M ≃ Fin p) :
    Nonempty (Fin p) :=
  ⟨e ‹Nonempty M›.some⟩

/-- Any optimal solution `(π, t)` of the conceptual LP satisfies `0 ≤ t`. -/
theorem IsFiniteLPOptimal.nonneg {M : Type*} {p : ℕ} [PseudoMetricSpace M] [Nonempty M]
    {e : M ≃ Fin p} {π : Fin p → ℝ} {t : ℝ} (h : IsFiniteLPOptimal M e π t) : 0 ≤ t := by
  obtain ⟨m₀⟩ := ‹Nonempty M›
  let π₀ : Fin p → ℝ := fun i ↦ if i = e m₀ then 1 else 0
  have hfeas₀ : IsFiniteLPFeasible M e π₀ 0 := by
    refine ⟨fun i ↦ ?_, by simp [π₀], fun i ↦ by dsimp [π₀]; split_ifs <;> norm_num⟩
    rw [sqDistMatrixFin_mulVec_apply]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sq_nonneg _) (by dsimp [π₀]; split_ifs <;> norm_num)
  exact h.le_of_feasible hfeas₀

/-- Any optimal solution `x` of the standard-form LP automatically satisfies
`0 ≤ x (Fin.last p)`. -/
theorem IsStandardFiniteLPOptimal.last_nonneg {M : Type*} {p : ℕ} [PseudoMetricSpace M]
    [Nonempty M] {e : M ≃ Fin p} {x : Fin (p + 1) → ℝ}
    (h : IsStandardFiniteLPOptimal M e x) : 0 ≤ x (Fin.last p) :=
  ((isStandardFiniteLPOptimal_iff_isFiniteLPOptimal e x).mp h).nonneg

section OptimalityEquivalence

variable {M : Type*} {p : ℕ} [Nonempty M] [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Every feasible `(π, t)` satisfies
`t ≤ frechetVariance (measureOfProbVec e hnn hsum) ≤ ν^2`. -/
theorem IsFiniteLPFeasible.le_frechetVariance {e : M ≃ Fin p} {π : Fin p → ℝ} {t : ℝ}
    (h : IsFiniteLPFeasible M e π t) :
    t ≤ frechetVariance (measureOfProbVec e h.nonneg h.sum_eq_one : Measure M) := by
  have : Nonempty (Fin p) := nonempty_fin_of_equiv e
  rw [frechetVariance_measureOfProbVec]
  exact le_ciInf h.le_mulVec

/-- Every feasible `(π, t)` satisfies `t ≤ syncNormConst M ^ 2`. -/
theorem IsFiniteLPFeasible.le_syncNormConst_sq {e : M ≃ Fin p} {π : Fin p → ℝ} {t : ℝ}
    (h : IsFiniteLPFeasible M e π t) :
    t ≤ syncNormConst M ^ 2 := by
  have : Finite M := Finite.of_equiv (Fin p) e.symm
  have : CompactSpace M := Finite.compactSpace
  exact h.le_frechetVariance.trans (frechetVariance_le_syncNormConst_sq _)

/-- Exact optimality characterization for the conceptual LP (Proposition 7, Appendix F):
`IsFiniteLPOptimal M e π t` iff `π` is a probability vector whose induced probability measure
achieves `frechetVariance = t = syncNormConst M ^ 2`. -/
theorem isFiniteLPOptimal_iff (e : M ≃ Fin p) (π : Fin p → ℝ) (t : ℝ) :
    IsFiniteLPOptimal M e π t ↔
      ∃ (hnn : ∀ i, 0 ≤ π i) (hsum : ∑ i, π i = 1),
        t = frechetVariance (measureOfProbVec e hnn hsum : Measure M) ∧
          t = syncNormConst M ^ 2 := by
  have : Finite M := Finite.of_equiv (Fin p) e.symm
  have : CompactSpace M := Finite.compactSpace
  have : Nonempty (Fin p) := nonempty_fin_of_equiv e
  constructor
  · intro hopt
    have hfeas := hopt.isFiniteLPFeasible
    obtain ⟨π_star, _, hsqrt⟩ := exists_maximizer_frechetVariance (M := M)
    let π' := probVecOfMeasure e π_star
    let t' := frechetVariance (π_star : Measure M)
    have hfeas' : IsFiniteLPFeasible M e π' t' := by
      refine ⟨fun i ↦ ?_, sum_probVecOfMeasure e π_star, probVecOfMeasure_nonneg e π_star⟩
      dsimp [t', π']
      rw [frechetVariance_eq_iInf_sqDistMatrixFin_mulVec e π_star]
      exact ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i
    have ht'_eq : t' = syncNormConst M ^ 2 := by
      rw [← hsqrt, Real.sq_sqrt (frechetVariance_nonneg _)]
    have ht_ge : syncNormConst M ^ 2 ≤ t := ht'_eq ▸ hopt.le_of_feasible hfeas'
    have ht_le_var :
        t ≤ frechetVariance (measureOfProbVec e hfeas.nonneg hfeas.sum_eq_one : Measure M) :=
      hfeas.le_frechetVariance
    have hvar_le_nu :
        frechetVariance (measureOfProbVec e hfeas.nonneg hfeas.sum_eq_one : Measure M) ≤
          syncNormConst M ^ 2 :=
      frechetVariance_le_syncNormConst_sq _
    exact ⟨hfeas.nonneg, hfeas.sum_eq_one, by linarith, by linarith⟩
  · rintro ⟨hnn, hsum, htvar, htnu⟩
    have hfeas : IsFiniteLPFeasible M e π t := by
      refine ⟨fun i ↦ ?_, hsum, hnn⟩
      rw [htvar, frechetVariance_measureOfProbVec]
      exact ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i
    refine ⟨hfeas, fun π' t' hfeas' ↦ ?_⟩
    exact hfeas'.le_syncNormConst_sq.trans_eq htnu.symm

/-- Exact optimality characterization for the standard-form matrix LP (Proposition 7, Appendix F):
`IsStandardFiniteLPOptimal M e x` iff `Fin.init x` is a probability vector inducing a
maximal-variance measure on `M` and `lpCostVec p ⬝ᵥ x = -(syncNormConst M ^ 2)`. -/
theorem isStandardFiniteLPOptimal_iff (e : M ≃ Fin p) (x : Fin (p + 1) → ℝ) :
    IsStandardFiniteLPOptimal M e x ↔
      ∃ (hnn : ∀ i : Fin p, 0 ≤ Fin.init x i) (hsum : ∑ i : Fin p, Fin.init x i = 1),
        x (Fin.last p) = frechetVariance (measureOfProbVec e hnn hsum : Measure M) ∧
          lpCostVec p ⬝ᵥ x = -(syncNormConst M ^ 2) := by
  rw [isStandardFiniteLPOptimal_iff_isFiniteLPOptimal, isFiniteLPOptimal_iff]
  refine exists_congr fun hnn ↦ exists_congr fun hsum ↦ and_congr_right fun _ ↦ ?_
  rw [lpCostVec_dotProduct]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Any optimal solution of the standard-form LP induces a probability measure maximizing
`frechetVariance` over `ProbabilityMeasure M`. -/
theorem IsStandardFiniteLPOptimal.isMaximizer {e : M ≃ Fin p} {x : Fin (p + 1) → ℝ}
    (h : IsStandardFiniteLPOptimal M e x) (μ : ProbabilityMeasure M) :
    frechetVariance (μ : Measure M) ≤
      frechetVariance (measureOfProbVec e h.isStandardFiniteLPFeasible.nonneg
        ((isStandardFiniteLPFeasible_iff_isFiniteLPFeasible e x).mp
          h.isStandardFiniteLPFeasible).sum_eq_one : Measure M) := by
  have : Finite M := Finite.of_equiv (Fin p) e.symm
  have : CompactSpace M := Finite.compactSpace
  obtain ⟨hnn, hsum, htvar, hcost⟩ := (isStandardFiniteLPOptimal_iff e x).mp h
  rw [lpCostVec_dotProduct] at hcost
  have hvar :
      frechetVariance (measureOfProbVec e hnn hsum : Measure M) = syncNormConst M ^ 2 := by
    linarith
  exact (frechetVariance_le_syncNormConst_sq μ).trans_eq hvar.symm

/-- Existence of an optimal solution to the conceptual `(p + 1)`-variable LP
(Proposition 7). -/
theorem exists_isFiniteLPOptimal (e : M ≃ Fin p) :
    ∃ (π : Fin p → ℝ) (t : ℝ), IsFiniteLPOptimal M e π t := by
  have : Finite M := Finite.of_equiv (Fin p) e.symm
  have : CompactSpace M := Finite.compactSpace
  obtain ⟨π_star, _, hsqrt⟩ := exists_maximizer_frechetVariance (M := M)
  refine ⟨probVecOfMeasure e π_star, frechetVariance (π_star : Measure M), ?_⟩
  rw [isFiniteLPOptimal_iff]
  refine ⟨probVecOfMeasure_nonneg e π_star, sum_probVecOfMeasure e π_star, ?_, ?_⟩
  · rw [measureOfProbVec_probVecOfMeasure]
  · rw [← hsqrt, Real.sq_sqrt (frechetVariance_nonneg _)]

/-- Existence of an optimal solution to the standard-form matrix LP
(Proposition 7,
Eq. `\eqref{eq:norm_const_finite_state_lp_standard}`). -/
theorem exists_isStandardFiniteLPOptimal (e : M ≃ Fin p) :
    ∃ x : Fin (p + 1) → ℝ, IsStandardFiniteLPOptimal M e x := by
  obtain ⟨π, t, hopt⟩ := exists_isFiniteLPOptimal e
  exact ⟨Fin.snoc π t, (isStandardFiniteLPOptimal_snoc_iff e π t).mpr hopt⟩

end OptimalityEquivalence

/-- Existence of an enumeration `e : M ≃ Fin (Fintype.card M)` and an optimal standard-form LP
solution for any finite nonempty Borel metric space `M` (Proposition 7). -/
theorem exists_isStandardFiniteLPOptimal_card (M : Type*) [Fintype M] [Nonempty M]
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] :
    ∃ (e : M ≃ Fin (Fintype.card M)) (x : Fin (Fintype.card M + 1) → ℝ),
      IsStandardFiniteLPOptimal M e x :=
  let e := Fintype.equivFin M
  ⟨e, exists_isStandardFiniteLPOptimal e⟩

end FiniteLPFormulations

section StandardFormBridge

/-- Constraint matrix for the nonnegative-variable standard-form LP obtained by adding slacks
`s ∈ ℝ^p` and splitting `t = t⁺ - t⁻`. -/
def lpSlackMatrix (M : Type*) {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p) :
    Matrix (Fin p ⊕ Unit) (Fin p ⊕ Bool ⊕ Fin p) ℝ :=
  Matrix.of fun r k ↦
    match r, k with
    | .inl i, .inl j => -sqDistMatrixFin M e i j
    | .inl _, .inr (.inl true) => 1
    | .inl _, .inr (.inl false) => -1
    | .inl i, .inr (.inr i') => if i = i' then 1 else 0
    | .inr (), .inl _ => 1
    | .inr (), .inr _ => 0

/-- Definitional unfolding of `lpSlackMatrix`. -/
theorem lpSlackMatrix_def (M : Type*) {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p) :
    lpSlackMatrix M e = Matrix.of fun r k ↦
      match r, k with
      | .inl i, .inl j => -sqDistMatrixFin M e i j
      | .inl _, .inr (.inl true) => 1
      | .inl _, .inr (.inl false) => -1
      | .inl i, .inr (.inr i') => if i = i' then 1 else 0
      | .inr (), .inl _ => 1
      | .inr (), .inr _ => 0 := by
  rfl

/-- Right-hand side vector for the slack-augmented standard-form LP. -/
def lpSlackRhs (p : ℕ) : Fin p ⊕ Unit → ℝ :=
  fun r ↦ match r with | .inl _ => 0 | .inr () => 1

/-- Definitional unfolding of `lpSlackRhs`. -/
theorem lpSlackRhs_def (p : ℕ) :
    lpSlackRhs p = fun r ↦ match r with | .inl _ => 0 | .inr () => 1 := by
  rfl

/-- Cost vector for the slack-augmented standard-form LP. -/
def lpSlackCost (p : ℕ) : Fin p ⊕ Bool ⊕ Fin p → ℝ :=
  fun k ↦ match k with
    | .inl _ => 0
    | .inr (.inl true) => -1
    | .inr (.inl false) => 1
    | .inr (.inr _) => 0

/-- Definitional unfolding of `lpSlackCost`. -/
theorem lpSlackCost_def (p : ℕ) :
    lpSlackCost p = fun k ↦ match k with
      | .inl _ => 0
      | .inr (.inl true) => -1
      | .inr (.inl false) => 1
      | .inr (.inr _) => 0 := by
  rfl

/-- Projection from a slack-augmented standard-form vector `z` to
`(π, t⁺ - t⁻) : Fin (p + 1) → ℝ`. -/
def projOfSlackVec {p : ℕ} (z : Fin p ⊕ Bool ⊕ Fin p → ℝ) : Fin (p + 1) → ℝ :=
  Fin.snoc (fun i ↦ z (.inl i)) (z (.inr (.inl true)) - z (.inr (.inl false)))

/-- Definitional unfolding of `projOfSlackVec`. -/
theorem projOfSlackVec_def {p : ℕ} (z : Fin p ⊕ Bool ⊕ Fin p → ℝ) :
    projOfSlackVec z =
      Fin.snoc (fun i ↦ z (.inl i)) (z (.inr (.inl true)) - z (.inr (.inl false))) := by
  rfl

/-- Lifting from `x : Fin (p + 1) → ℝ` to a slack-augmented vector `(π, t⁺, t⁻, s)`. -/
def slackVecOf {M : Type*} {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p)
    (x : Fin (p + 1) → ℝ) : Fin p ⊕ Bool ⊕ Fin p → ℝ :=
  fun k ↦ match k with
    | .inl i => x i.castSucc
    | .inr (.inl true) => max (x (Fin.last p)) 0
    | .inr (.inl false) => max (-x (Fin.last p)) 0
    | .inr (.inr i) => -(lpIneqMatrix M e *ᵥ x) i

/-- Definitional unfolding of `slackVecOf`. -/
theorem slackVecOf_def {M : Type*} {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p)
    (x : Fin (p + 1) → ℝ) :
    slackVecOf e x = fun k ↦ match k with
      | .inl i => x i.castSucc
      | .inr (.inl true) => max (x (Fin.last p)) 0
      | .inr (.inl false) => max (-x (Fin.last p)) 0
      | .inr (.inr i) => -(lpIneqMatrix M e *ᵥ x) i := by
  rfl

/-- First `p` coordinates of `slackVecOf e x` recover `x i.castSucc`. -/
@[simp]
theorem slackVecOf_inl {M : Type*} {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p)
    (x : Fin (p + 1) → ℝ) (i : Fin p) :
    slackVecOf e x (.inl i) = x i.castSucc := by
  rfl

/-- Positive part of `t` in `slackVecOf e x`. -/
@[simp]
theorem slackVecOf_inr_inl_true {M : Type*} {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p)
    (x : Fin (p + 1) → ℝ) :
    slackVecOf e x (.inr (.inl true)) = max (x (Fin.last p)) 0 := by
  rfl

/-- Negative part of `t` in `slackVecOf e x`. -/
@[simp]
theorem slackVecOf_inr_inl_false {M : Type*} {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p)
    (x : Fin (p + 1) → ℝ) :
    slackVecOf e x (.inr (.inl false)) = max (-x (Fin.last p)) 0 := by
  rfl

/-- Slack coordinates of `slackVecOf e x`. -/
@[simp]
theorem slackVecOf_inr_inr {M : Type*} {p : ℕ} [PseudoMetricSpace M] (e : M ≃ Fin p)
    (x : Fin (p + 1) → ℝ) (i : Fin p) :
    slackVecOf e x (.inr (.inr i)) = -(lpIneqMatrix M e *ᵥ x) i := by
  rfl

private lemma lpSlackMatrix_mulVec_inl {M : Type*} {p : ℕ} [PseudoMetricSpace M]
    (e : M ≃ Fin p) (z : Fin p ⊕ Bool ⊕ Fin p → ℝ) (i : Fin p) :
    (lpSlackMatrix M e *ᵥ z) (.inl i) =
      -(sqDistMatrixFin M e *ᵥ fun j ↦ z (.inl j)) i +
        (z (.inr (.inl true)) - z (.inr (.inl false))) + z (.inr (.inr i)) := by
  simp only [lpSlackMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_bool, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
  ring

private lemma lpSlackMatrix_mulVec_inr {M : Type*} {p : ℕ} [PseudoMetricSpace M]
    (e : M ≃ Fin p) (z : Fin p ⊕ Bool ⊕ Fin p → ℝ) :
    (lpSlackMatrix M e *ᵥ z) (.inr ()) = ∑ j : Fin p, z (.inl j) := by
  simp [lpSlackMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma lpSlackCost_dotProduct {p : ℕ} (z : Fin p ⊕ Bool ⊕ Fin p → ℝ) :
    lpSlackCost p ⬝ᵥ z = -(z (.inr (.inl true)) - z (.inr (.inl false))) := by
  simp only [lpSlackCost, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool,
    zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  ring

private lemma lpSlackCost_dotProduct_slackVecOf {M : Type*} {p : ℕ} [PseudoMetricSpace M]
    (e : M ≃ Fin p) (x : Fin (p + 1) → ℝ) :
    lpSlackCost p ⬝ᵥ slackVecOf e x = lpCostVec p ⬝ᵥ x := by
  rw [lpSlackCost_dotProduct, lpCostVec_dotProduct]
  simp only [slackVecOf_inr_inl_true, slackVecOf_inr_inl_false]
  rcases le_total 0 (x (Fin.last p)) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

/-- Feasibility of `slackVecOf e x` in `LinearProgramming.IsPrimalFeasible` is equivalent to
`IsStandardFiniteLPFeasible M e x`. -/
theorem isPrimalFeasible_lpSlack_iff {M : Type*} {p : ℕ} [PseudoMetricSpace M]
    (e : M ≃ Fin p) (x : Fin (p + 1) → ℝ) :
    LinearProgramming.IsPrimalFeasible (lpSlackMatrix M e) (lpSlackRhs p) (slackVecOf e x) ↔
      IsStandardFiniteLPFeasible M e x := by
  rw [LinearProgramming.isPrimalFeasible_iff, isStandardFiniteLPFeasible_def]
  constructor
  · rintro ⟨hAx, hnn⟩
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ hnn (.inl i)⟩
    · have hs := hnn (.inr (.inr i))
      rw [slackVecOf_inr_inr] at hs
      linarith
    · rw [lpEqMatrix_mulVec_apply]
      have heq := congrFun hAx (.inr ())
      rw [lpSlackMatrix_mulVec_inr] at heq
      simpa [lpSlackRhs] using heq
  · rintro ⟨hineq, heq, hnn⟩
    refine ⟨funext fun r ↦ ?_, ?_⟩
    · rcases r with i | ⟨⟩
      · rw [lpSlackMatrix_mulVec_inl]
        have hdiff : max (x (Fin.last p)) 0 - max (-x (Fin.last p)) 0 = x (Fin.last p) := by
          rcases le_total 0 (x (Fin.last p)) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
          · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
        simp only [slackVecOf_inl, slackVecOf_inr_inl_true, slackVecOf_inr_inl_false,
          slackVecOf_inr_inr, lpSlackRhs]
        rw [hdiff, lpIneqMatrix_mulVec_apply]
        change -(sqDistMatrixFin M e *ᵥ Fin.init x) i + x (Fin.last p) +
          -(-(sqDistMatrixFin M e *ᵥ Fin.init x) i + x (Fin.last p)) = 0
        ring
      · rw [lpSlackMatrix_mulVec_inr]
        simpa [lpSlackRhs, lpEqMatrix_mulVec_apply] using heq
    · rintro (j | (b | i))
      · exact hnn j
      · cases b <;> simp
      · rw [slackVecOf_inr_inr]
        exact neg_nonneg.mpr (hineq i)

/-- Optimality of `slackVecOf e x` in `LinearProgramming.IsPrimalOptimal` is equivalent to
`IsStandardFiniteLPOptimal M e x`. -/
theorem isPrimalOptimal_lpSlack_iff {M : Type*} {p : ℕ} [PseudoMetricSpace M]
    (e : M ≃ Fin p) (x : Fin (p + 1) → ℝ) :
    LinearProgramming.IsPrimalOptimal (lpSlackMatrix M e) (lpSlackRhs p) (lpSlackCost p)
        (slackVecOf e x) ↔
      IsStandardFiniteLPOptimal M e x := by
  rw [LinearProgramming.isPrimalOptimal_iff, isStandardFiniteLPOptimal_def,
    isPrimalFeasible_lpSlack_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x' hx' ↦ ?_, fun h z hz ↦ ?_⟩
  · have h' := (isPrimalFeasible_lpSlack_iff e x').mpr hx'
    have hle := h (slackVecOf e x') h'
    rwa [lpSlackCost_dotProduct_slackVecOf, lpSlackCost_dotProduct_slackVecOf] at hle
  · have hz_feas : IsStandardFiniteLPFeasible M e (projOfSlackVec z) := by
      rw [isStandardFiniteLPFeasible_iff_isFiniteLPFeasible, isFiniteLPFeasible_iff]
      refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
      · have hi := congrFun hz.mulVec_eq (.inl i)
        rw [lpSlackMatrix_mulVec_inl] at hi
        simp only [lpSlackRhs] at hi
        have hs : 0 ≤ z (.inr (.inr i)) := hz.nonneg (.inr (.inr i))
        simp only [projOfSlackVec, Fin.init_snoc, Fin.snoc_last]
        linarith
      · have hu := congrFun hz.mulVec_eq (.inr ())
        rw [lpSlackMatrix_mulVec_inr] at hu
        simpa [projOfSlackVec, lpSlackRhs, Fin.init] using hu
      · simpa [projOfSlackVec, Fin.init] using hz.nonneg (.inl i)
    have hle := h (projOfSlackVec z) hz_feas
    have hcost : lpCostVec p ⬝ᵥ projOfSlackVec z =
        -(z (.inr (.inl true)) - z (.inr (.inl false))) := by
      simp [projOfSlackVec]
    rw [lpSlackCost_dotProduct_slackVecOf, lpSlackCost_dotProduct]
    exact hle.trans_eq hcost

/-- Strong LP duality for the finite-state synchrony LP: every optimal standard-form solution `x`
admits a dual optimal multiplier `y : Fin p ⊕ Unit → ℝ` with zero duality gap
`-(syncNormConst M ^ 2)`. -/
theorem exists_isDualOptimal_of_isStandardFiniteLPOptimal {M : Type*} {p : ℕ}
    [Nonempty M] [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (e : M ≃ Fin p) {x : Fin (p + 1) → ℝ} (hx : IsStandardFiniteLPOptimal M e x) :
    ∃ y : Fin p ⊕ Unit → ℝ,
      LinearProgramming.IsDualOptimal (lpSlackMatrix M e) (lpSlackRhs p) (lpSlackCost p) y ∧
        lpSlackRhs p ⬝ᵥ y = -(syncNormConst M ^ 2) := by
  have hx' := (isPrimalOptimal_lpSlack_iff e x).mpr hx
  obtain ⟨y, hy, hEq⟩ := LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal hx'
  obtain ⟨_, _, _, hcost⟩ := (isStandardFiniteLPOptimal_iff e x).mp hx
  refine ⟨y, hy, hEq.trans ?_⟩
  rw [lpSlackCost_dotProduct_slackVecOf, hcost]

end StandardFormBridge

section ConcreteWitness

/-- Finite metric subspace `{0, 1, 3} ⊂ ℝ` used as a concrete non-uniform witness. -/
abbrev ThreePointSpace : Type := ({(0 : ℝ), 1, 3} : Set ℝ)

/-- Canonical enumeration `ThreePointSpace ≃ Fin 3` mapping `0 ↦ 0`, `1 ↦ 1`, `3 ↦ 2`. -/
def threePointEquiv : ThreePointSpace ≃ Fin 3 where
  toFun x := if (x : ℝ) = 0 then 0 else if (x : ℝ) = 1 then 1 else 2
  invFun i :=
    if i = 0 then ⟨0, by simp⟩
    else if i = 1 then ⟨1, by simp⟩
    else ⟨3, by simp⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  right_inv i := by fin_cases i <;> norm_num

private lemma threePoint_dist_sq (i j : Fin 3) :
    dist (threePointEquiv.symm i) (threePointEquiv.symm j) ^ 2 =
      (![![(0 : ℝ), 1, 9], ![1, 0, 4], ![9, 4, 0]] i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [threePointEquiv, Subtype.dist_eq, Real.dist_eq] <;>
    norm_num

/-- Concrete three-point witness on `{0, 1, 3} ⊂ ℝ`: the non-uniform vector
`x_opt = [1/3, 0, 2/3, 3]` is standard-form optimal with `syncNormConst ^ 2 = 3`, while
`x_unif = [1/3, 1/3, 1/3, 5/3]` is feasible yet suboptimal and `x_infeas = [1/3, 0, 2/3, 4]` is
infeasible. -/
theorem exists_isStandardFiniteLP_witness_threePoint :
    let xOpt : Fin 4 → ℝ := Fin.snoc ![1 / 3, 0, 2 / 3] 3
    let xUnif : Fin 4 → ℝ := Fin.snoc ![1 / 3, 1 / 3, 1 / 3] (5 / 3)
    let xInfeas : Fin 4 → ℝ := Fin.snoc ![1 / 3, 0, 2 / 3] 4
    IsStandardFiniteLPOptimal ThreePointSpace threePointEquiv xOpt ∧
      IsStandardFiniteLPFeasible ThreePointSpace threePointEquiv xUnif ∧
      ¬ IsStandardFiniteLPOptimal ThreePointSpace threePointEquiv xUnif ∧
      ¬ IsStandardFiniteLPFeasible ThreePointSpace threePointEquiv xInfeas ∧
      syncNormConst ThreePointSpace ^ 2 = 3 := by
  intro xOpt xUnif xInfeas
  have hopt : IsStandardFiniteLPOptimal ThreePointSpace threePointEquiv xOpt := by
    rw [isStandardFiniteLPOptimal_snoc_iff, isFiniteLPOptimal_def, isFiniteLPFeasible_iff]
    refine ⟨⟨fun i ↦ ?_, by norm_num [Fin.sum_univ_three],
        fun i ↦ by fin_cases i <;> norm_num⟩,
      fun π' t' h' ↦ ?_⟩
    · fin_cases i <;>
        simp [sqDistMatrixFin_mulVec_apply, Fin.sum_univ_three, threePoint_dist_sq] <;>
        norm_num
    · have h1 := h'.le_mulVec 1
      have h2 := h'.le_mulVec 2
      have hsum := h'.sum_eq_one
      have hnn1 := h'.nonneg 1
      simp only [sqDistMatrixFin_mulVec_apply, Fin.sum_univ_three, threePoint_dist_sq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
      simp only [Fin.sum_univ_three] at hsum
      linarith
  have hunif : IsStandardFiniteLPFeasible ThreePointSpace threePointEquiv xUnif := by
    rw [isStandardFiniteLPFeasible_snoc_iff, isFiniteLPFeasible_iff]
    refine ⟨fun i ↦ ?_, by norm_num [Fin.sum_univ_three],
      fun i ↦ by fin_cases i <;> norm_num⟩
    fin_cases i <;>
      simp [sqDistMatrixFin_mulVec_apply, Fin.sum_univ_three, threePoint_dist_sq] <;>
      norm_num
  have hunif_not_opt : ¬ IsStandardFiniteLPOptimal ThreePointSpace threePointEquiv xUnif := by
    intro h
    have hle := h.dotProduct_le hopt.isStandardFiniteLPFeasible
    simp only [xOpt, xUnif, lpCostVec_dotProduct, Fin.snoc_last] at hle
    linarith
  have hinfeas : ¬ IsStandardFiniteLPFeasible ThreePointSpace threePointEquiv xInfeas := by
    rw [isStandardFiniteLPFeasible_snoc_iff, isFiniteLPFeasible_iff]
    rintro ⟨h, -, -⟩
    have h1 := h 1
    simp [sqDistMatrixFin_mulVec_apply, Fin.sum_univ_three, threePoint_dist_sq] at h1
    norm_num at h1
  have hnu : syncNormConst ThreePointSpace ^ 2 = 3 := by
    obtain ⟨_, _, _, hcost⟩ := (isStandardFiniteLPOptimal_iff threePointEquiv xOpt).mp hopt
    simp only [xOpt, lpCostVec_dotProduct, Fin.snoc_last] at hcost
    linarith
  exact ⟨hopt, hunif, hunif_not_opt, hinfeas, hnu⟩

end ConcreteWitness

end Papers.arxiv_2406_15987

end
