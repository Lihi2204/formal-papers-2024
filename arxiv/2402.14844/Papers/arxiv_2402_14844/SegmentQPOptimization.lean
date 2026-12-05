module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Bramao, Ilia Tarygin, "The New Era
   of Dynamic Pricing: Synergizing Supervised Learning and Quadratic Programming",
   arXiv:2402.14844, https://arxiv.org/abs/2402.14844. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Segment Quadratic Optimization, Risk Aggregation, and Opportunity Cost

Formalization of the segment-level dynamic pricing quadratic optimization solver, stochastic
mean-variance formulation, Euclidean policy risk aggregation, choice opportunity cost, and fleet
reallocation opportunity cost from Bramao and Tarygin, "The New Era of Dynamic Pricing:
Synergizing Supervised Learning and Quadratic Programming" (arXiv:2402.14844):

1. **Booking segments & deterministic margin model**: `BookingSegment` (`long`, `medium`, `short`),
   linear-elasticity segment demand `segmentDemand`, aggregate demand `totalSegmentDemand`,
   revenue `segmentRevenue`, cost `segmentTotalCost`, and margin `segmentMargin`.
2. **Mean-variance stochastic quadratic program & QP bridge**: exact expectation identity
   `integral_segmentMargin_eq` and pairwise-independent variance identity
   `variance_segmentMargin_eq`, deterministic mean-variance objective `meanVarMarginObj`, exact
   reduction of deterministic margin maximization to `Optimization.qpObj` with diagonal Hessian
   `segmentMarginHessian` (positive definite under positive baseline demand, positive base price,
   and negative elasticity), global existence and uniqueness (`existsUnique_segmentQP_primalOpt`),
   first-order KKT equivalence (`isSegmentQP_primalOpt_iff_exists_kkt`), and risk-aversion
   comparative statics (`variance_le_of_meanVarOpt_le`).
3. **Euclidean policy risk aggregation**: `cumulativePolicyRisk` bridging to
   `EuclideanSpace ℝ (Fin 2)` norms (`cumulativePolicyRisk_eq_sum_norm_fin2`), nonnegativity,
   zero characterization, coordinate bounds (`abs_le_sqrt_sq_add_sq`,
   `sqrt_sq_add_sq_le_abs_add_abs`), subset monotonicity (`cumulativePolicyRisk_mono`), and
   Minkowski triangle inequality (`cumulativePolicyRisk_add_le`).
4. **Choice & fleet reallocation opportunity cost**: `opportunityCost` over finite choice sets and
   `constrainedOptProfit`, `unconstrainedOptProfit`, `vehicleOpportunityCost` for fleet
   reallocation flexibility.
5. **Concrete 3-segment witness**: `exists_nontrivial_bookingSegment_qp_witness` on `BookingSegment`
   exhibiting strictly positive segment demands, interior price adjustments, an active capacity
   constraint with strictly positive multiplier, and a unique global QP optimum.

## Main declarations

- `BookingSegment`, `card_bookingSegment`, `segmentDemand`, `totalSegmentDemand`,
  `segmentRevenue`, `segmentTotalCost`, `segmentMargin`.
- `integral_segmentMargin_eq`, `variance_segmentMargin_eq`, `segmentMarginVar`,
  `meanVarMarginObj`, `expectation_sub_mul_variance_segmentMargin_eq`.
- `segmentMarginHessian`, `segmentMarginGrad`, `segmentQPMatrix`, `segmentQPRHS`,
  `segmentMargin_eq_sub_qpObj`, `segmentMarginHessian_posDef`, `isQPFeasible_segmentQP_iff`,
  `existsUnique_segmentQP_primalOpt`, `existsUnique_segmentMargin_maximizer`,
  `isSegmentQP_primalOpt_iff_exists_kkt`, `variance_le_of_meanVarOpt_le`.
- `cumulativePolicyRisk`, `cumulativePolicyRisk_eq_sum_norm_fin2`,
  `cumulativePolicyRisk_nonneg`, `cumulativePolicyRisk_eq_zero_iff`, `abs_le_sqrt_sq_add_sq`,
  `sqrt_sq_add_sq_le_abs_add_abs`, `cumulativePolicyRisk_mono`, `cumulativePolicyRisk_add_le`.
- `opportunityCost`, `opportunityCost_nonneg`, `opportunityCost_eq_zero_iff`,
  `sub_le_opportunityCost`, `opportunityCost_add_const`.
- `constrainedOptProfit`, `unconstrainedOptProfit`,
  `constrainedOptProfit_le_unconstrainedOptProfit`, `vehicleOpportunityCost`,
  `vehicleOpportunityCost_nonneg`, `constrainedOptProfit_eq_unconstrainedOptProfit_of_mem`,
  `vehicleOpportunityCost_eq_zero_of_mem`.
- `exists_nontrivial_bookingSegment_qp_witness`.

## Source correspondence

Anchored to `paper.tex`, Section 3 ("Optimization Solver for
Maximizing Margin with Minimum Risk"):
- Booking segments and demand/revenue/cost/margin equations: `BookingSegment`, `segmentDemand`,
  `totalSegmentDemand`, `segmentRevenue`, `segmentTotalCost`, `segmentMargin`.
- Stochastic mean-variance quadratic program: `integral_segmentMargin_eq`,
  `variance_segmentMargin_eq`, `meanVarMarginObj`, `existsUnique_segmentQP_primalOpt`,
  `isSegmentQP_primalOpt_iff_exists_kkt`, `variance_le_of_meanVarOpt_le`.
- Risk formulation: `cumulativePolicyRisk` and its Euclidean norm and triangle-inequality API.
- Opportunity cost and second property of opportunity cost in car rental operations:
  `opportunityCost`, `constrainedOptProfit`, `unconstrainedOptProfit`, `vehicleOpportunityCost`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2402_14844

/-! ### Booking Segments and Margin Formulation -/

section SegmentMarginModel

/-- Booking duration segments (`long`, `medium`, `short`) in the dynamic pricing model. -/
inductive BookingSegment : Type
  | long
  | medium
  | short
  deriving DecidableEq, Repr

instance : Fintype BookingSegment where
  elems := {.long, .medium, .short}
  complete x := by cases x <;> simp

/-- There are three booking segments (`long`, `medium`, `short`). -/
theorem card_bookingSegment : Fintype.card BookingSegment = 3 := rfl

/-- Segment demand $D'_i = B_i (1 + E_i \Delta P_i)$ under baseline bookings `B`, price
elasticity `E`, and relative price change `ΔP`. -/
def segmentDemand (B E ΔP : ℝ) : ℝ := B * (1 + E * ΔP)

/-- Unfolding lemma for `segmentDemand`. -/
lemma segmentDemand_def (B E ΔP : ℝ) :
    segmentDemand B E ΔP = B * (1 + E * ΔP) := rfl

/-- At zero relative price change, `segmentDemand` reduces to baseline bookings `B`. -/
@[simp, grind =] lemma segmentDemand_zero (B E : ℝ) :
    segmentDemand B E 0 = B := by simp [segmentDemand_def]

/-- Total demand $D_{\mathrm{total}} = \sum_{i \in \iota} B_i (1 + E_i \Delta P_i)$ across all
booking segments in `ι`. -/
def totalSegmentDemand {ι : Type*} [Fintype ι] (B E ΔP : ι → ℝ) : ℝ :=
  ∑ i : ι, segmentDemand (B i) (E i) (ΔP i)

/-- Unfolding lemma for `totalSegmentDemand`. -/
lemma totalSegmentDemand_def {ι : Type*} [Fintype ι] (B E ΔP : ι → ℝ) :
    totalSegmentDemand B E ΔP = ∑ i : ι, segmentDemand (B i) (E i) (ΔP i) := rfl

/-- At zero relative price change, `totalSegmentDemand` equals the sum of baseline bookings. -/
@[simp, grind =] lemma totalSegmentDemand_zero {ι : Type*} [Fintype ι] (B E : ι → ℝ) :
    totalSegmentDemand B E 0 = ∑ i : ι, B i := by simp [totalSegmentDemand_def]

/-- Total revenue $R = \sum_{i \in \iota} P_i (1 + \Delta P_i) D'_i$ across all segments in `ι`. -/
def segmentRevenue {ι : Type*} [Fintype ι] (B P E ΔP : ι → ℝ) : ℝ :=
  ∑ i : ι, (P i * (1 + ΔP i)) * segmentDemand (B i) (E i) (ΔP i)

/-- Unfolding lemma for `segmentRevenue`. -/
lemma segmentRevenue_def {ι : Type*} [Fintype ι] (B P E ΔP : ι → ℝ) :
    segmentRevenue B P E ΔP =
      ∑ i : ι, (P i * (1 + ΔP i)) * segmentDemand (B i) (E i) (ΔP i) := rfl

/-- At zero relative price change, `segmentRevenue` equals $\sum_i P_i B_i$. -/
@[simp, grind =] lemma segmentRevenue_zero {ι : Type*} [Fintype ι] (B P E : ι → ℝ) :
    segmentRevenue B P E 0 = ∑ i : ι, P i * B i := by simp [segmentRevenue_def]

/-- Total variable booking cost $C = D_{\mathrm{total}} \cdot c_{\mathrm{booking}}$ for fixed
per-booking cost `cBooking`. -/
def segmentTotalCost {ι : Type*} [Fintype ι] (B E ΔP : ι → ℝ) (cBooking : ℝ) : ℝ :=
  totalSegmentDemand B E ΔP * cBooking

/-- Unfolding lemma for `segmentTotalCost`. -/
lemma segmentTotalCost_def {ι : Type*} [Fintype ι] (B E ΔP : ι → ℝ) (cBooking : ℝ) :
    segmentTotalCost B E ΔP cBooking = totalSegmentDemand B E ΔP * cBooking := rfl

/-- When per-booking cost is zero, `segmentTotalCost` vanishes. -/
@[simp, grind =] lemma segmentTotalCost_zero_cost {ι : Type*} [Fintype ι] (B E ΔP : ι → ℝ) :
    segmentTotalCost B E ΔP 0 = 0 := by simp [segmentTotalCost_def]

/-- Total margin $M = R - C$ across all segments in `ι`. -/
def segmentMargin {ι : Type*} [Fintype ι] (B P E ΔP : ι → ℝ) (cBooking : ℝ) : ℝ :=
  segmentRevenue B P E ΔP - segmentTotalCost B E ΔP cBooking

/-- Unfolding lemma for `segmentMargin`. -/
lemma segmentMargin_def {ι : Type*} [Fintype ι] (B P E ΔP : ι → ℝ) (cBooking : ℝ) :
    segmentMargin B P E ΔP cBooking =
      segmentRevenue B P E ΔP - segmentTotalCost B E ΔP cBooking := rfl

/-- When per-booking cost is zero, `segmentMargin` equals `segmentRevenue`. -/
@[simp, grind =] lemma segmentMargin_zero_cost {ι : Type*} [Fintype ι] (B P E ΔP : ι → ℝ) :
    segmentMargin B P E ΔP 0 = segmentRevenue B P E ΔP := by simp [segmentMargin_def]

/-- Linearity of `segmentMargin` in the baseline booking vector `B`:
$M(B, \Delta P) = \sum_{i \in \iota} B_i (1 + E_i \Delta P_i)(P_i (1 + \Delta P_i) - c)$. -/
theorem segmentMargin_eq_sum {ι : Type*} [Fintype ι] (B P E ΔP : ι → ℝ) (cBooking : ℝ) :
    segmentMargin B P E ΔP cBooking =
      ∑ i : ι, B i * ((1 + E i * ΔP i) * (P i * (1 + ΔP i) - cBooking)) := by
  simp only [segmentMargin_def, segmentRevenue_def, segmentTotalCost_def,
    totalSegmentDemand_def, segmentDemand_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end SegmentMarginModel

/-! ### Mean-Variance Stochastic Quadratic Program and QP Bridge -/

section MeanVarianceAndQP

/-- Exact expectation identity for total margin under random baseline bookings `B`:
$\mathbb{E}[M(B, \Delta P)] = M(\mathbb{E}[B], \Delta P)$. -/
theorem integral_segmentMargin_eq {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (B : ι → Ω → ℝ)
    (hB : ∀ i, MeasureTheory.Integrable (B i) μ)
    (P E : ι → ℝ) (cBooking : ℝ) (ΔP : ι → ℝ) :
    (∫ ω, segmentMargin (fun i ↦ B i ω) P E ΔP cBooking ∂μ) =
      segmentMargin (fun i ↦ ∫ ω, B i ω ∂μ) P E ΔP cBooking := by
  let w : ι → ℝ := fun i ↦ (1 + E i * ΔP i) * (P i * (1 + ΔP i) - cBooking)
  have hfun : (fun ω ↦ segmentMargin (fun i ↦ B i ω) P E ΔP cBooking) =
      fun ω ↦ ∑ i : ι, B i ω * w i := by
    ext ω
    exact segmentMargin_eq_sum (fun i ↦ B i ω) P E ΔP cBooking
  rw [hfun, MeasureTheory.integral_finsetSum _ fun i _ ↦ (hB i).mul_const (w i),
    segmentMargin_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ MeasureTheory.integral_mul_const (w i) (B i)

/-- Exact variance identity for total margin when random baseline bookings `B` are pairwise
independent and square-integrable:
$\mathrm{Var}[M(B, \Delta P)] =
\sum_{i \in \iota} ((1 + E_i \Delta P_i)(P_i(1 + \Delta P_i) - c))^2 \mathrm{Var}[B_i]$. -/
theorem variance_segmentMargin_eq {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (B : ι → Ω → ℝ)
    (hIndep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (B i) (B j) μ)
    (hLp : ∀ i, MeasureTheory.MemLp (B i) 2 μ)
    (P E : ι → ℝ) (cBooking : ℝ) (ΔP : ι → ℝ) :
    ProbabilityTheory.variance
        (fun ω ↦ segmentMargin (fun i ↦ B i ω) P E ΔP cBooking) μ =
      ∑ i : ι, ((1 + E i * ΔP i) * (P i * (1 + ΔP i) - cBooking)) ^ 2 *
        ProbabilityTheory.variance (B i) μ := by
  let w : ι → ℝ := fun i ↦ (1 + E i * ΔP i) * (P i * (1 + ΔP i) - cBooking)
  have hfun : (fun ω ↦ segmentMargin (fun i ↦ B i ω) P E ΔP cBooking) =
      ∑ i : ι, fun ω ↦ B i ω * w i := by
    ext ω
    rw [segmentMargin_eq_sum, Finset.sum_apply]
  rw [hfun, ProbabilityTheory.IndepFun.variance_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ProbabilityTheory.variance_mul_const, mul_comm]
  · intro i _
    exact (hLp i).mul_const (w i)
  · intro i _ j _ hij
    exact (hIndep hij).comp (measurable_mul_const (w i)) (measurable_mul_const (w j))

/-- Deterministic margin variance induced by segment booking variances `vB`:
$\sum_{i \in \iota} \bigl((1 + E_i \Delta P_i)(P_i(1 + \Delta P_i) - c_{\mathrm{booking}})\bigr)^2
v_{B, i}$. -/
def segmentMarginVar {ι : Type*} [Fintype ι] (vB P E : ι → ℝ)
    (cBooking : ℝ) (ΔP : ι → ℝ) : ℝ :=
  ∑ i : ι, ((1 + E i * ΔP i) * (P i * (1 + ΔP i) - cBooking)) ^ 2 * vB i

/-- Unfolding lemma for `segmentMarginVar`. -/
lemma segmentMarginVar_def {ι : Type*} [Fintype ι] (vB P E : ι → ℝ)
    (cBooking : ℝ) (ΔP : ι → ℝ) :
    segmentMarginVar vB P E cBooking ΔP =
      ∑ i : ι, ((1 + E i * ΔP i) * (P i * (1 + ΔP i) - cBooking)) ^ 2 * vB i := rfl

/-- When all segment booking variances are zero, `segmentMarginVar` vanishes. -/
@[simp, grind =] lemma segmentMarginVar_zero {ι : Type*} [Fintype ι] (P E : ι → ℝ)
    (cBooking : ℝ) (ΔP : ι → ℝ) :
    segmentMarginVar 0 P E cBooking ΔP = 0 := by simp [segmentMarginVar_def]

/-- Deterministic mean-variance objective
$\mathbb{E}[M(\Delta P)] - \lambda \cdot \mathrm{Var}[M(\Delta P)]$
parametrized by expected bookings `μB`, booking variances `vB`, base prices `P`, elasticities `E`,
per-booking cost `cBooking`, and risk aversion parameter `lam`. -/
def meanVarMarginObj {ι : Type*} [Fintype ι] (μB vB P E : ι → ℝ)
    (cBooking lam : ℝ) (ΔP : ι → ℝ) : ℝ :=
  segmentMargin μB P E ΔP cBooking -
    lam * ∑ i : ι, ((1 + E i * ΔP i) * (P i * (1 + ΔP i) - cBooking)) ^ 2 * vB i

/-- Unfolding lemma for `meanVarMarginObj`. -/
lemma meanVarMarginObj_def {ι : Type*} [Fintype ι] (μB vB P E : ι → ℝ)
    (cBooking lam : ℝ) (ΔP : ι → ℝ) :
    meanVarMarginObj μB vB P E cBooking lam ΔP =
      segmentMargin μB P E ΔP cBooking -
        lam * ∑ i : ι, ((1 + E i * ΔP i) * (P i * (1 + ΔP i) - cBooking)) ^ 2 * vB i := rfl

/-- At zero risk aversion (`lam = 0`), `meanVarMarginObj` reduces to deterministic `segmentMargin`.
-/
@[simp, grind =] lemma meanVarMarginObj_zero_lam {ι : Type*} [Fintype ι] (μB vB P E : ι → ℝ)
    (cBooking : ℝ) (ΔP : ι → ℝ) :
    meanVarMarginObj μB vB P E cBooking 0 ΔP = segmentMargin μB P E ΔP cBooking := by
  simp [meanVarMarginObj_def]

/-- Equivalence between `meanVarMarginObj` and `segmentMargin - lam * segmentMarginVar`. -/
theorem meanVarMarginObj_eq_sub_var {ι : Type*} [Fintype ι] (μB vB P E : ι → ℝ)
    (cBooking lam : ℝ) (ΔP : ι → ℝ) :
    meanVarMarginObj μB vB P E cBooking lam ΔP =
      segmentMargin μB P E ΔP cBooking - lam * segmentMarginVar vB P E cBooking ΔP := rfl

/-- Exact bridge from the stochastic mean-variance objective
$\mathbb{E}[M(B, \Delta P)] - \lambda \cdot \mathrm{Var}[M(B, \Delta P)]$
to `meanVarMarginObj` for pairwise independent square-integrable baseline bookings `B`. -/
theorem expectation_sub_mul_variance_segmentMargin_eq {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (B : ι → Ω → ℝ)
    (hIndep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (B i) (B j) μ)
    (hLp : ∀ i, MeasureTheory.MemLp (B i) 2 μ)
    (P E : ι → ℝ) (cBooking lam : ℝ) (ΔP : ι → ℝ) :
    (∫ ω, segmentMargin (fun i ↦ B i ω) P E ΔP cBooking ∂μ) -
      lam * ProbabilityTheory.variance
        (fun ω ↦ segmentMargin (fun i ↦ B i ω) P E ΔP cBooking) μ =
    meanVarMarginObj (fun i ↦ ∫ ω, B i ω ∂μ)
      (fun i ↦ ProbabilityTheory.variance (B i) μ) P E cBooking lam ΔP := by
  rw [integral_segmentMargin_eq μ B (fun i ↦ (hLp i).integrable one_le_two),
    variance_segmentMargin_eq μ B hIndep hLp, meanVarMarginObj_def]

/-- Diagonal Hessian matrix $H = \mathrm{diag}(-2 \mu_{B, i} P_i E_i)$ of the negated
deterministic segment margin $-\mathrm{segmentMargin}(\mu_B, P, E, \Delta P, c_{\mathrm{booking}})$.
-/
def segmentMarginHessian {ι : Type*} [DecidableEq ι] (μB P E : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ -2 * μB i * P i * E i

/-- Unfolding lemma for `segmentMarginHessian`. -/
lemma segmentMarginHessian_def {ι : Type*} [DecidableEq ι] (μB P E : ι → ℝ) :
    segmentMarginHessian μB P E = Matrix.diagonal fun i ↦ -2 * μB i * P i * E i := rfl

/-- Entrywise evaluation of `segmentMarginHessian`. -/
@[simp, grind =] lemma segmentMarginHessian_apply {ι : Type*} [DecidableEq ι]
    (μB P E : ι → ℝ) (i j : ι) :
    segmentMarginHessian μB P E i j = if i = j then -2 * μB i * P i * E i else 0 := by
  simp [segmentMarginHessian_def, Matrix.diagonal_apply]

/-- Linear gradient vector $g_i = -\mu_{B, i} (P_i + E_i (P_i - c_{\mathrm{booking}}))$ of the
negated deterministic segment margin. -/
def segmentMarginGrad {ι : Type*} (μB P E : ι → ℝ) (cBooking : ℝ) : ι → ℝ :=
  fun i ↦ -μB i * (P i + E i * (P i - cBooking))

/-- Unfolding lemma for `segmentMarginGrad`. -/
lemma segmentMarginGrad_def {ι : Type*} (μB P E : ι → ℝ) (cBooking : ℝ) :
    segmentMarginGrad μB P E cBooking =
      fun i ↦ -μB i * (P i + E i * (P i - cBooking)) := rfl

/-- Coordinate evaluation of `segmentMarginGrad`. -/
@[simp, grind =] lemma segmentMarginGrad_apply {ι : Type*} (μB P E : ι → ℝ) (cBooking : ℝ)
    (i : ι) :
    segmentMarginGrad μB P E cBooking i = -μB i * (P i + E i * (P i - cBooking)) := rfl

/-- Constraint matrix $A$ encoding the capacity constraint $D_{\mathrm{total}}(\Delta P) \le
\mathrm{cap}$ (`Sum.inl ()`), upper price-change bounds $\Delta P_i \le \delta_{\max}$
(`Sum.inr (Sum.inl i)`), and lower price-change bounds $-\Delta P_i \le -\delta_{\min}$
(`Sum.inr (Sum.inr i)`). -/
def segmentQPMatrix {ι : Type*} [DecidableEq ι] (μB E : ι → ℝ) :
    Matrix (Unit ⊕ ι ⊕ ι) ι ℝ :=
  Matrix.of fun r j ↦ match r with
    | Sum.inl _ => μB j * E j
    | Sum.inr (Sum.inl i) => if j = i then 1 else 0
    | Sum.inr (Sum.inr i) => if j = i then -1 else 0

/-- Unfolding lemma for `segmentQPMatrix`. -/
lemma segmentQPMatrix_def {ι : Type*} [DecidableEq ι] (μB E : ι → ℝ) :
    segmentQPMatrix μB E = Matrix.of fun r j ↦ match r with
      | Sum.inl _ => μB j * E j
      | Sum.inr (Sum.inl i) => if j = i then 1 else 0
      | Sum.inr (Sum.inr i) => if j = i then -1 else 0 := rfl

/-- Capacity-constraint row of `segmentQPMatrix`. -/
@[simp, grind =] lemma segmentQPMatrix_inl {ι : Type*} [DecidableEq ι]
    (μB E : ι → ℝ) (u : Unit) (j : ι) :
    segmentQPMatrix μB E (Sum.inl u) j = μB j * E j := rfl

/-- Upper-bound row of `segmentQPMatrix`. -/
@[simp, grind =] lemma segmentQPMatrix_inr_inl {ι : Type*} [DecidableEq ι]
    (μB E : ι → ℝ) (i j : ι) :
    segmentQPMatrix μB E (Sum.inr (Sum.inl i)) j = if j = i then 1 else 0 := rfl

/-- Lower-bound row of `segmentQPMatrix`. -/
@[simp, grind =] lemma segmentQPMatrix_inr_inr {ι : Type*} [DecidableEq ι]
    (μB E : ι → ℝ) (i j : ι) :
    segmentQPMatrix μB E (Sum.inr (Sum.inr i)) j = if j = i then -1 else 0 := rfl

/-- Right-hand side vector $b$ matching `segmentQPMatrix` for capacity `cap` and box bounds
`[δMin, δMax]`. -/
def segmentQPRHS {ι : Type*} [Fintype ι] (μB : ι → ℝ) (cap δMin δMax : ℝ) :
    (Unit ⊕ ι ⊕ ι) → ℝ
  | Sum.inl _ => cap - ∑ j : ι, μB j
  | Sum.inr (Sum.inl _) => δMax
  | Sum.inr (Sum.inr _) => -δMin

/-- Unfolding lemma for `segmentQPRHS`. -/
lemma segmentQPRHS_def {ι : Type*} [Fintype ι] (μB : ι → ℝ) (cap δMin δMax : ℝ) :
    segmentQPRHS μB cap δMin δMax = fun r ↦ match r with
      | Sum.inl _ => cap - ∑ j : ι, μB j
      | Sum.inr (Sum.inl _) => δMax
      | Sum.inr (Sum.inr _) => -δMin := by
  ext r; rcases r with _ | _ | _ <;> rfl

/-- Capacity component of `segmentQPRHS`. -/
@[simp, grind =] lemma segmentQPRHS_inl {ι : Type*} [Fintype ι] (μB : ι → ℝ)
    (cap δMin δMax : ℝ) (u : Unit) :
    segmentQPRHS μB cap δMin δMax (Sum.inl u) = cap - ∑ j : ι, μB j := rfl

/-- Upper-bound component of `segmentQPRHS`. -/
@[simp, grind =] lemma segmentQPRHS_inr_inl {ι : Type*} [Fintype ι] (μB : ι → ℝ)
    (cap δMin δMax : ℝ) (i : ι) :
    segmentQPRHS μB cap δMin δMax (Sum.inr (Sum.inl i)) = δMax := rfl

/-- Lower-bound component of `segmentQPRHS`. -/
@[simp, grind =] lemma segmentQPRHS_inr_inr {ι : Type*} [Fintype ι] (μB : ι → ℝ)
    (cap δMin δMax : ℝ) (i : ι) :
    segmentQPRHS μB cap δMin δMax (Sum.inr (Sum.inr i)) = -δMin := rfl

/-- Exact quadratic bridge between `segmentMargin` and `Optimization.qpObj`:
$M(\mu_B, P, E, \Delta P, c) = M(\mu_B, P, E, 0, c) - \mathrm{qpObj}(H, g, \Delta P)$. -/
theorem segmentMargin_eq_sub_qpObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μB P E : ι → ℝ) (cBooking : ℝ) (ΔP : ι → ℝ) :
    segmentMargin μB P E ΔP cBooking =
      segmentMargin μB P E 0 cBooking -
        Optimization.qpObj (segmentMarginHessian μB P E)
          (segmentMarginGrad μB P E cBooking) ΔP := by
  rw [Optimization.qpObj_def, segmentMargin_eq_sum, segmentMargin_eq_sum]
  simp only [Pi.zero_apply, mul_zero, add_zero, dotProduct, segmentMarginGrad_apply,
    segmentMarginHessian_def, Matrix.mulVec_diagonal]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Positive definiteness of `segmentMarginHessian` when expected bookings `μB` and base prices `P`
are strictly positive and price elasticities `E` are strictly negative. -/
theorem segmentMarginHessian_posDef {ι : Type*} [DecidableEq ι]
    {μB P E : ι → ℝ} (hB : ∀ i, 0 < μB i) (hP : ∀ i, 0 < P i) (hE : ∀ i, E i < 0) :
    (segmentMarginHessian μB P E).PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  have hBi : 0 < μB i := hB i
  have hPi : 0 < P i := hP i
  have hnegE : 0 < -E i := neg_pos.mpr (hE i)
  have hpos : 0 < 2 * μB i * P i * (-E i) := by positivity
  linarith

/-- Equivalence between `Optimization.IsQPFeasible` for `(segmentQPMatrix μB E, segmentQPRHS ...)`
and the capacity and box constraints
$D_{\mathrm{total}}(\Delta P) \le \mathrm{cap} \wedge \forall i,\, \delta_{\min} \le \Delta P_i \le
\delta_{\max}$. -/
theorem isQPFeasible_segmentQP_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μB E : ι → ℝ) (cap δMin δMax : ℝ) (ΔP : ι → ℝ) :
    Optimization.IsQPFeasible (segmentQPMatrix μB E)
        (segmentQPRHS μB cap δMin δMax) ΔP ↔
      totalSegmentDemand μB E ΔP ≤ cap ∧ ∀ i : ι, δMin ≤ ΔP i ∧ ΔP i ≤ δMax := by
  rw [Optimization.isQPFeasible_iff, Sum.forall, Sum.forall]
  have hcap : (∀ u : Unit,
      (segmentQPMatrix μB E *ᵥ ΔP) (Sum.inl u) ≤ segmentQPRHS μB cap δMin δMax (Sum.inl u)) ↔
      totalSegmentDemand μB E ΔP ≤ cap := by
    simp only [Unique.forall_iff, Matrix.mulVec, dotProduct, segmentQPMatrix_inl,
      segmentQPRHS_inl, totalSegmentDemand_def, segmentDemand_def]
    have hsum : ∑ x : ι, μB x * (1 + E x * ΔP x) =
        ∑ x : ι, μB x + ∑ x : ι, μB x * E x * ΔP x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    exact le_sub_iff_add_le'
  have hub : (∀ i : ι,
      (segmentQPMatrix μB E *ᵥ ΔP) (Sum.inr (Sum.inl i)) ≤
        segmentQPRHS μB cap δMin δMax (Sum.inr (Sum.inl i))) ↔
      ∀ i : ι, ΔP i ≤ δMax := by
    refine forall_congr' fun i ↦ ?_
    simp [Matrix.mulVec, dotProduct, segmentQPMatrix_inr_inl, segmentQPRHS_inr_inl]
  have hlb : (∀ i : ι,
      (segmentQPMatrix μB E *ᵥ ΔP) (Sum.inr (Sum.inr i)) ≤
        segmentQPRHS μB cap δMin δMax (Sum.inr (Sum.inr i))) ↔
      ∀ i : ι, δMin ≤ ΔP i := by
    refine forall_congr' fun i ↦ ?_
    simp [Matrix.mulVec, dotProduct, segmentQPMatrix_inr_inr, segmentQPRHS_inr_inr]
  rw [hcap, hub, hlb]
  exact and_congr_right fun _ ↦ forall_and.symm.trans (forall_congr' fun _ ↦ and_comm)

/-- Equivalence between `Optimization.IsQPPrimalOpt` for the segment quadratic program and global
margin maximization over the capacity- and box-constrained feasible set. -/
theorem isQPPrimalOpt_segmentQP_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μB P E : ι → ℝ) (cBooking cap δMin δMax : ℝ) (ΔP : ι → ℝ) :
    Optimization.IsQPPrimalOpt (segmentMarginHessian μB P E)
        (segmentMarginGrad μB P E cBooking) (segmentQPMatrix μB E)
        (segmentQPRHS μB cap δMin δMax) ΔP ↔
      (totalSegmentDemand μB E ΔP ≤ cap ∧ ∀ i : ι, δMin ≤ ΔP i ∧ ΔP i ≤ δMax) ∧
        ∀ ΔQ : ι → ℝ,
          (totalSegmentDemand μB E ΔQ ≤ cap ∧ ∀ i : ι, δMin ≤ ΔQ i ∧ ΔQ i ≤ δMax) →
          segmentMargin μB P E ΔQ cBooking ≤ segmentMargin μB P E ΔP cBooking := by
  rw [Optimization.isQPPrimalOpt_iff, isQPFeasible_segmentQP_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun ΔQ ↦ ?_
  rw [isQPFeasible_segmentQP_iff]
  refine imp_congr_right fun _ ↦ ?_
  rw [segmentMargin_eq_sub_qpObj μB P E cBooking ΔQ,
    segmentMargin_eq_sub_qpObj μB P E cBooking ΔP]
  exact (sub_le_sub_iff_left (segmentMargin μB P E 0 cBooking)).symm

/-- Existence and uniqueness of the optimal segment pricing policy for any nonempty feasible set
under positive baseline demands `μB`, positive base prices `P`, and negative elasticities `E`. -/
theorem existsUnique_segmentQP_primalOpt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μB P E : ι → ℝ} (hB : ∀ i, 0 < μB i) (hP : ∀ i, 0 < P i) (hE : ∀ i, E i < 0)
    (cBooking cap δMin δMax : ℝ)
    (hfeas : ∃ ΔP₀ : ι → ℝ,
      totalSegmentDemand μB E ΔP₀ ≤ cap ∧ ∀ i : ι, δMin ≤ ΔP₀ i ∧ ΔP₀ i ≤ δMax) :
    ∃! ΔP : ι → ℝ,
      Optimization.IsQPPrimalOpt (segmentMarginHessian μB P E)
        (segmentMarginGrad μB P E cBooking) (segmentQPMatrix μB E)
        (segmentQPRHS μB cap δMin δMax) ΔP := by
  obtain ⟨ΔP₀, hΔP₀⟩ := hfeas
  exact Optimization.existsUnique_isQPPrimalOpt_of_posDef
    (segmentMarginHessian_posDef hB hP hE) (segmentMarginGrad μB P E cBooking)
    (segmentQPMatrix μB E) (segmentQPRHS μB cap δMin δMax)
    ⟨ΔP₀, (isQPFeasible_segmentQP_iff μB E cap δMin δMax ΔP₀).mpr hΔP₀⟩

/-- Existence and uniqueness of the deterministic segment-margin maximizer over the
capacity- and box-constrained feasible set. -/
theorem existsUnique_segmentMargin_maximizer {ι : Type*} [Fintype ι]
    {μB P E : ι → ℝ} (hB : ∀ i, 0 < μB i) (hP : ∀ i, 0 < P i) (hE : ∀ i, E i < 0)
    (cBooking cap δMin δMax : ℝ)
    (hfeas : ∃ ΔP₀ : ι → ℝ,
      totalSegmentDemand μB E ΔP₀ ≤ cap ∧ ∀ i : ι, δMin ≤ ΔP₀ i ∧ ΔP₀ i ≤ δMax) :
    ∃! ΔP : ι → ℝ,
      (totalSegmentDemand μB E ΔP ≤ cap ∧ ∀ i : ι, δMin ≤ ΔP i ∧ ΔP i ≤ δMax) ∧
        ∀ ΔQ : ι → ℝ,
          (totalSegmentDemand μB E ΔQ ≤ cap ∧ ∀ i : ι, δMin ≤ ΔQ i ∧ ΔQ i ≤ δMax) →
          segmentMargin μB P E ΔQ cBooking ≤ segmentMargin μB P E ΔP cBooking := by
  classical
  obtain ⟨ΔPStar, hopt, huniq⟩ :=
    existsUnique_segmentQP_primalOpt hB hP hE cBooking cap δMin δMax hfeas
  exact ⟨ΔPStar, (isQPPrimalOpt_segmentQP_iff μB P E cBooking cap δMin δMax ΔPStar).mp hopt,
    fun ΔQ hQ ↦
      huniq ΔQ ((isQPPrimalOpt_segmentQP_iff μB P E cBooking cap δMin δMax ΔQ).mpr hQ)⟩

/-- Exact KKT characterization of global optimality for the segment quadratic program under positive
baseline demands `μB`, positive base prices `P`, and negative elasticities `E`. -/
theorem isSegmentQP_primalOpt_iff_exists_kkt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μB P E : ι → ℝ} (hB : ∀ i, 0 < μB i) (hP : ∀ i, 0 < P i) (hE : ∀ i, E i < 0)
    (cBooking cap δMin δMax : ℝ) (ΔP : ι → ℝ) :
    Optimization.IsQPPrimalOpt (segmentMarginHessian μB P E)
        (segmentMarginGrad μB P E cBooking) (segmentQPMatrix μB E)
        (segmentQPRHS μB cap δMin δMax) ΔP ↔
      ∃ lam : (Unit ⊕ ι ⊕ ι) → ℝ,
        Optimization.IsQPKKT (segmentMarginHessian μB P E)
          (segmentMarginGrad μB P E cBooking) (segmentQPMatrix μB E)
          (segmentQPRHS μB cap δMin δMax) ΔP lam :=
  Optimization.isQPPrimalOpt_iff_exists_isQPKKT
    (segmentMarginHessian_posDef hB hP hE).posSemidef _ _ _ _

/-- Risk-aversion comparative statics: if `ΔP₁` maximizes `meanVarMarginObj ... lam₁` on a
feasible set `S` and `ΔP₂` maximizes `meanVarMarginObj ... lam₂` on `S` with `lam₁ < lam₂`, then
the variance term at `ΔP₂` is at most the variance term at `ΔP₁`. -/
theorem variance_le_of_meanVarOpt_le {ι : Type*} [Fintype ι] (μB vB P E : ι → ℝ)
    (cBooking lam₁ lam₂ : ℝ) (hlam : lam₁ < lam₂) (S : Set (ι → ℝ))
    {ΔP₁ ΔP₂ : ι → ℝ} (h₁S : ΔP₁ ∈ S) (h₂S : ΔP₂ ∈ S)
    (hopt₁ : ∀ ΔP ∈ S,
      meanVarMarginObj μB vB P E cBooking lam₁ ΔP ≤
        meanVarMarginObj μB vB P E cBooking lam₁ ΔP₁)
    (hopt₂ : ∀ ΔP ∈ S,
      meanVarMarginObj μB vB P E cBooking lam₂ ΔP ≤
        meanVarMarginObj μB vB P E cBooking lam₂ ΔP₂) :
    (∑ i : ι, ((1 + E i * ΔP₂ i) * (P i * (1 + ΔP₂ i) - cBooking)) ^ 2 * vB i) ≤
      ∑ i : ι, ((1 + E i * ΔP₁ i) * (P i * (1 + ΔP₁ i) - cBooking)) ^ 2 * vB i := by
  have h12 := hopt₁ ΔP₂ h₂S
  have h21 := hopt₂ ΔP₁ h₁S
  rw [meanVarMarginObj_def, meanVarMarginObj_def] at h12 h21
  set V₁ : ℝ := ∑ i : ι, ((1 + E i * ΔP₁ i) * (P i * (1 + ΔP₁ i) - cBooking)) ^ 2 * vB i
  set V₂ : ℝ := ∑ i : ι, ((1 + E i * ΔP₂ i) * (P i * (1 + ΔP₂ i) - cBooking)) ^ 2 * vB i
  have hmul : (lam₂ - lam₁) * V₂ ≤ (lam₂ - lam₁) * V₁ := by linarith
  exact le_of_mul_le_mul_left hmul (sub_pos.mpr hlam)

end MeanVarianceAndQP

/-! ### Euclidean Policy Risk Aggregation -/

section PolicyRiskAggregation

/-- Cumulative policy risk
$\mathcal{R} = \sum_{i \in s} \sqrt{\sigma_{BF, i}^2 + \sigma_{E, i}^2}$
aggregating booking-forecast standard deviations `σBF` and elasticity standard deviations `σE` over
a finite decision set `s`. -/
noncomputable def cumulativePolicyRisk {ι : Type*} (s : Finset ι) (σBF σE : ι → ℝ) : ℝ :=
  ∑ i ∈ s, Real.sqrt (σBF i ^ 2 + σE i ^ 2)

/-- Unfolding lemma for `cumulativePolicyRisk`. -/
lemma cumulativePolicyRisk_def {ι : Type*} (s : Finset ι) (σBF σE : ι → ℝ) :
    cumulativePolicyRisk s σBF σE = ∑ i ∈ s, Real.sqrt (σBF i ^ 2 + σE i ^ 2) := rfl

/-- Cumulative policy risk over the empty decision set is zero. -/
@[simp, grind =] lemma cumulativePolicyRisk_empty {ι : Type*} (σBF σE : ι → ℝ) :
    cumulativePolicyRisk ∅ σBF σE = 0 := by simp [cumulativePolicyRisk_def]

/-- Cumulative policy risk over a singleton decision set `{i}` is
$\sqrt{\sigma_{BF, i}^2 + \sigma_{E, i}^2}$. -/
@[simp, grind =] lemma cumulativePolicyRisk_singleton {ι : Type*} (i : ι) (σBF σE : ι → ℝ) :
    cumulativePolicyRisk {i} σBF σE = Real.sqrt (σBF i ^ 2 + σE i ^ 2) := by
  simp [cumulativePolicyRisk_def]

/-- Cumulative policy risk vanishes identically when both standard deviation functions are zero. -/
@[simp, grind =] lemma cumulativePolicyRisk_zero {ι : Type*} (s : Finset ι) :
    cumulativePolicyRisk s 0 0 = 0 := by simp [cumulativePolicyRisk_def]

private lemma norm_fin2_eq_sqrt (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Bridge expressing `cumulativePolicyRisk` as a sum of `EuclideanSpace ℝ (Fin 2)` norms:
$\mathcal{R} = \sum_{i \in s} \|(\sigma_{BF, i}, \sigma_{E, i})\|_2$. -/
theorem cumulativePolicyRisk_eq_sum_norm_fin2 {ι : Type*} (s : Finset ι) (σBF σE : ι → ℝ) :
    cumulativePolicyRisk s σBF σE =
      ∑ i ∈ s, ‖(!₂[σBF i, σE i] : EuclideanSpace ℝ (Fin 2))‖ := by
  rw [cumulativePolicyRisk_def]
  exact Finset.sum_congr rfl fun i _ ↦ (norm_fin2_eq_sqrt (σBF i) (σE i)).symm

/-- Nonnegativity of `cumulativePolicyRisk`. -/
theorem cumulativePolicyRisk_nonneg {ι : Type*} (s : Finset ι) (σBF σE : ι → ℝ) :
    0 ≤ cumulativePolicyRisk s σBF σE :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- Characterization of zero cumulative policy risk: $\mathcal{R} = 0$ if and only if both
standard deviations vanish at every $i \in s$. -/
theorem cumulativePolicyRisk_eq_zero_iff {ι : Type*} (s : Finset ι) (σBF σE : ι → ℝ) :
    cumulativePolicyRisk s σBF σE = 0 ↔ ∀ i ∈ s, σBF i = 0 ∧ σE i = 0 := by
  rw [cumulativePolicyRisk_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Real.sqrt_nonneg _)]
  refine forall₂_congr fun i _ ↦ ?_
  have hnn : 0 ≤ σBF i ^ 2 + σE i ^ 2 := by positivity
  rw [Real.sqrt_eq_zero hnn, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff]

/-- Coordinate dominance bounds $|a| \le \sqrt{a^2 + b^2}$ and $|b| \le \sqrt{a^2 + b^2}$. -/
theorem abs_le_sqrt_sq_add_sq (a b : ℝ) :
    |a| ≤ Real.sqrt (a ^ 2 + b ^ 2) ∧ |b| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg a))

/-- Upper bound $\sqrt{a^2 + b^2} \le |a| + |b|$ on each Euclidean risk term. -/
theorem sqrt_sq_add_sq_le_abs_add_abs (a b : ℝ) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [← sq_abs a, ← sq_abs b]
  nlinarith [abs_nonneg a, abs_nonneg b]

/-- Monotonicity of `cumulativePolicyRisk` under inclusion of finite decision sets `s ⊆ t`. -/
theorem cumulativePolicyRisk_mono {ι : Type*} {s t : Finset ι} (hst : s ⊆ t) (σBF σE : ι → ℝ) :
    cumulativePolicyRisk s σBF σE ≤ cumulativePolicyRisk t σBF σE :=
  Finset.sum_le_sum_of_subset_of_nonneg hst fun _ _ _ ↦ Real.sqrt_nonneg _

/-- Subadditivity (Minkowski triangle inequality) of `cumulativePolicyRisk` under componentwise
addition of standard deviation vectors. -/
theorem cumulativePolicyRisk_add_le {ι : Type*} (s : Finset ι) (σBF₁ σE₁ σBF₂ σE₂ : ι → ℝ) :
    cumulativePolicyRisk s (σBF₁ + σBF₂) (σE₁ + σE₂) ≤
      cumulativePolicyRisk s σBF₁ σE₁ + cumulativePolicyRisk s σBF₂ σE₂ := by
  rw [cumulativePolicyRisk_eq_sum_norm_fin2, cumulativePolicyRisk_eq_sum_norm_fin2,
    cumulativePolicyRisk_eq_sum_norm_fin2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hvec : (!₂[(σBF₁ + σBF₂) i, (σE₁ + σE₂) i] : EuclideanSpace ℝ (Fin 2)) =
      !₂[σBF₁ i, σE₁ i] + !₂[σBF₂ i, σE₂ i] := by
    ext j
    fin_cases j <;> simp
  rw [hvec]
  exact norm_add_le _ _

end PolicyRiskAggregation

/-! ### Opportunity Cost and Fleet Reallocation Flexibility -/

section OpportunityCostAndFleet

/-- Opportunity cost $OC(C_k) = \max_{i \in s} V(C_i) - V(C_k)$ of choosing alternative `k`
relative to a nonempty finite choice set `s` with value function `V`. -/
def opportunityCost {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (V : ι → ℝ) (k : ι) : ℝ :=
  s.sup' hs V - V k

/-- Unfolding lemma for `opportunityCost`. -/
lemma opportunityCost_def {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (V : ι → ℝ) (k : ι) :
    opportunityCost s hs V k = s.sup' hs V - V k := rfl

/-- Opportunity cost over a singleton choice set `{k}` is zero. -/
@[simp, grind =] lemma opportunityCost_singleton {ι : Type*} (k : ι) (V : ι → ℝ) :
    opportunityCost {k} (Finset.singleton_nonempty k) V k = 0 := by
  simp [opportunityCost_def]

/-- Opportunity cost under a constant value function is zero. -/
@[simp] lemma opportunityCost_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (c : ℝ) (k : ι) :
    opportunityCost s hs (fun _ ↦ c) k = 0 := by simp [opportunityCost_def]

/-- Nonnegativity of `opportunityCost` for every alternative `k ∈ s`. -/
theorem opportunityCost_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (V : ι → ℝ)
    {k : ι} (hk : k ∈ s) : 0 ≤ opportunityCost s hs V k :=
  sub_nonneg.mpr (Finset.le_sup' V hk)

/-- An alternative `k ∈ s` has zero opportunity cost if and only if it attains the maximum value
over `s`. -/
theorem opportunityCost_eq_zero_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (V : ι → ℝ)
    {k : ι} (hk : k ∈ s) :
    opportunityCost s hs V k = 0 ↔ ∀ j ∈ s, V j ≤ V k := by
  rw [opportunityCost_def, sub_eq_zero, le_antisymm_iff]
  exact ⟨fun h j hj ↦ (Finset.le_sup' V hj).trans h.1,
    fun h ↦ ⟨Finset.sup'_le hs V h, Finset.le_sup' V hk⟩⟩

/-- Value gap bound $V(j) - V(k) \le OC(k)$ for every alternative `j ∈ s`. -/
theorem sub_le_opportunityCost {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (V : ι → ℝ)
    {j : ι} (hj : j ∈ s) (k : ι) :
    V j - V k ≤ opportunityCost s hs V k :=
  sub_le_sub_right (Finset.le_sup' V hj) (V k)

/-- Translation invariance of `opportunityCost` under adding a constant `c` to all values. -/
theorem opportunityCost_add_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (V : ι → ℝ)
    (c : ℝ) (k : ι) :
    opportunityCost s hs (fun i ↦ V i + c) k = opportunityCost s hs V k := by
  rw [opportunityCost_def, opportunityCost_def]
  have hsup : s.sup' hs (fun i ↦ V i + c) = s.sup' hs V + c := by
    refine le_antisymm
      (Finset.sup'_le hs _ fun i hi ↦ by linarith [Finset.le_sup' V hi]) ?_
    have hle : s.sup' hs V ≤ s.sup' hs (fun i ↦ V i + c) - c :=
      Finset.sup'_le hs V fun i hi ↦ by linarith [Finset.le_sup' (fun j ↦ V j + c) hi]
    linarith
  rw [hsup]
  ring

/-- Optimal profit $P_c = \sup_{x \in F_c} \mathrm{profit}(x)$ under fixed capacity constraints
`Fc`. -/
noncomputable def constrainedOptProfit {α : Type*} (Fc : Set α) (profit : α → ℝ) : ℝ :=
  sSup (profit '' Fc)

/-- Unfolding lemma for `constrainedOptProfit`. -/
lemma constrainedOptProfit_def {α : Type*} (Fc : Set α) (profit : α → ℝ) :
    constrainedOptProfit Fc profit = sSup (profit '' Fc) := rfl

/-- Constrained optimal profit over an empty feasible set defaults to `0`. -/
@[simp, grind =] lemma constrainedOptProfit_empty {α : Type*} (profit : α → ℝ) :
    constrainedOptProfit ∅ profit = 0 := by simp [constrainedOptProfit_def]

/-- Optimal profit $P_u = \sup_{x \in F_u} \mathrm{profit}(x)$ with capacity unconstrained `Fu`. -/
noncomputable def unconstrainedOptProfit {α : Type*} (Fu : Set α) (profit : α → ℝ) : ℝ :=
  sSup (profit '' Fu)

/-- Unfolding lemma for `unconstrainedOptProfit`. -/
lemma unconstrainedOptProfit_def {α : Type*} (Fu : Set α) (profit : α → ℝ) :
    unconstrainedOptProfit Fu profit = sSup (profit '' Fu) := rfl

/-- Unconstrained optimal profit over an empty feasible set defaults to `0`. -/
@[simp, grind =] lemma unconstrainedOptProfit_empty {α : Type*} (profit : α → ℝ) :
    unconstrainedOptProfit ∅ profit = 0 := by simp [unconstrainedOptProfit_def]

/-- Relaxing capacity constraints (`Fc ⊆ Fu`) never decreases optimal profit: $P_c \le P_u$. -/
theorem constrainedOptProfit_le_unconstrainedOptProfit {α : Type*} {Fc Fu : Set α}
    (profit : α → ℝ) (hFc : Fc.Nonempty) (hFu_bdd : BddAbove (profit '' Fu))
    (hsub : Fc ⊆ Fu) :
    constrainedOptProfit Fc profit ≤ unconstrainedOptProfit Fu profit :=
  csSup_le_csSup hFu_bdd (hFc.image profit) (Set.image_mono hsub)

/-- Opportunity cost per reallocated vehicle
$OC_{\mathrm{vehicle}} = \frac{P_u - P_c}{N_{\mathrm{optimal}} - N_{\mathrm{constrained}}}$. -/
noncomputable def vehicleOpportunityCost (Pu Pc nOpt nCon : ℝ) : ℝ :=
  (Pu - Pc) / (nOpt - nCon)

/-- Unfolding lemma for `vehicleOpportunityCost`. -/
lemma vehicleOpportunityCost_def (Pu Pc nOpt nCon : ℝ) :
    vehicleOpportunityCost Pu Pc nOpt nCon = (Pu - Pc) / (nOpt - nCon) := rfl

/-- When constrained and unconstrained profits coincide, `vehicleOpportunityCost` is zero. -/
@[simp, grind =] lemma vehicleOpportunityCost_self (P nOpt nCon : ℝ) :
    vehicleOpportunityCost P P nOpt nCon = 0 := by simp [vehicleOpportunityCost_def]

/-- Nonnegativity of `vehicleOpportunityCost` when unconstrained profit dominates constrained
profit (`Pc ≤ Pu`) and optimal fleet size strictly exceeds constrained fleet size (`nCon < nOpt`).
-/
theorem vehicleOpportunityCost_nonneg {Pu Pc nOpt nCon : ℝ}
    (hP : Pc ≤ Pu) (hn : nCon < nOpt) :
    0 ≤ vehicleOpportunityCost Pu Pc nOpt nCon :=
  div_nonneg (sub_nonneg.mpr hP) (sub_pos.mpr hn).le

/-- When an unconstrained profit maximizer `xStar ∈ Fu` already satisfies the capacity constraints
(`xStar ∈ Fc`), constrained and unconstrained optimal profits coincide ($P_c = P_u$). -/
theorem constrainedOptProfit_eq_unconstrainedOptProfit_of_mem {α : Type*}
    {Fc Fu : Set α} (profit : α → ℝ) (hFu_bdd : BddAbove (profit '' Fu))
    (hsub : Fc ⊆ Fu) {xStar : α} (hxFc : xStar ∈ Fc)
    (hmax : ∀ x ∈ Fu, profit x ≤ profit xStar) :
    constrainedOptProfit Fc profit = unconstrainedOptProfit Fu profit := by
  have hFc_ne : Fc.Nonempty := ⟨xStar, hxFc⟩
  have hle : constrainedOptProfit Fc profit ≤ unconstrainedOptProfit Fu profit :=
    constrainedOptProfit_le_unconstrainedOptProfit profit hFc_ne hFu_bdd hsub
  have hFu_le : unconstrainedOptProfit Fu profit ≤ profit xStar := by
    refine csSup_le ((hFc_ne.mono hsub).image profit) ?_
    rintro y ⟨x, hxFu, rfl⟩
    exact hmax x hxFu
  have hFc_ge : profit xStar ≤ constrainedOptProfit Fc profit :=
    le_csSup (hFu_bdd.mono (Set.image_mono hsub)) ⟨xStar, hxFc, rfl⟩
  exact le_antisymm hle (hFu_le.trans hFc_ge)

/-- When an unconstrained profit maximizer `xStar ∈ Fu` already satisfies the capacity constraints
(`xStar ∈ Fc`), the vehicle reallocation opportunity cost vanishes. -/
theorem vehicleOpportunityCost_eq_zero_of_mem {α : Type*}
    {Fc Fu : Set α} (profit : α → ℝ) (hFu_bdd : BddAbove (profit '' Fu))
    (hsub : Fc ⊆ Fu) {xStar : α} (hxFc : xStar ∈ Fc)
    (hmax : ∀ x ∈ Fu, profit x ≤ profit xStar) (nOpt nCon : ℝ) :
    vehicleOpportunityCost (unconstrainedOptProfit Fu profit)
      (constrainedOptProfit Fc profit) nOpt nCon = 0 := by
  rw [constrainedOptProfit_eq_unconstrainedOptProfit_of_mem profit hFu_bdd hsub hxFc hmax,
    vehicleOpportunityCost_self]

end OpportunityCostAndFleet

/-! ### Concrete Non-Degenerate 3-Segment Witness -/

section Witness

private def witnessBookings : BookingSegment → ℝ
  | .long => 10
  | .medium => 20
  | .short => 25

private def witnessPrices : BookingSegment → ℝ
  | .long => 20
  | .medium => 24
  | .short => 30

private noncomputable def witnessElasticities : BookingSegment → ℝ
  | .long => -2
  | .medium => -5 / 2
  | .short => -3

private noncomputable def witnessOptDeltaP : BookingSegment → ℝ
  | .long => 1 / 20
  | .medium => -1 / 20
  | .short => -2 / 15

private def witnessOptMultipliers :
    (Unit ⊕ BookingSegment ⊕ BookingSegment) → ℝ
  | Sum.inl _ => 2
  | Sum.inr _ => 0

private lemma sum_bookingSegment (f : BookingSegment → ℝ) :
    (∑ i : BookingSegment, f i) = f .long + f .medium + f .short := by
  have hlm : (BookingSegment.long : BookingSegment) ≠ .medium := by decide
  have hls : (BookingSegment.long : BookingSegment) ≠ .short := by decide
  have hms : (BookingSegment.medium : BookingSegment) ≠ .short := by decide
  change Finset.sum {.long, .medium, .short} f = _
  rw [Finset.sum_insert (by simp [hlm, hls]), Finset.sum_insert (by simp [hms]),
    Finset.sum_singleton]
  ring

private lemma forall_bookingSegment (P : BookingSegment → Prop) :
    (∀ i : BookingSegment, P i) ↔ P .long ∧ P .medium ∧ P .short :=
  ⟨fun h ↦ ⟨h .long, h .medium, h .short⟩,
    fun ⟨hl, hm, hs⟩ i ↦ by cases i <;> assumption⟩

/-- Concrete non-degenerate 3-segment pricing QP witness on `BookingSegment` (`long`, `medium`,
`short`) with strictly positive baseline demands, strictly positive base prices, strictly negative
elasticities, positive per-booking cost, strictly positive realized segment demands, strictly
interior box bounds, active capacity constraint, positive KKT capacity multiplier, and unique
global QP optimum. -/
theorem exists_nontrivial_bookingSegment_qp_witness :
    ∃ (μB P E : BookingSegment → ℝ) (cBooking cap δMin δMax : ℝ)
      (ΔPStar : BookingSegment → ℝ) (lam : (Unit ⊕ BookingSegment ⊕ BookingSegment) → ℝ),
      (∀ i, 0 < μB i) ∧ (∀ i, 0 < P i) ∧ (∀ i, E i < 0) ∧ 0 < cBooking ∧
      (∀ i, 0 < segmentDemand (μB i) (E i) (ΔPStar i)) ∧
      (∀ i, δMin < ΔPStar i ∧ ΔPStar i < δMax) ∧
      totalSegmentDemand μB E ΔPStar = cap ∧
      0 < lam (Sum.inl ()) ∧
      (∀ i, lam (Sum.inr (Sum.inl i)) = 0 ∧ lam (Sum.inr (Sum.inr i)) = 0) ∧
      Optimization.IsQPKKT (segmentMarginHessian μB P E)
        (segmentMarginGrad μB P E cBooking) (segmentQPMatrix μB E)
        (segmentQPRHS μB cap δMin δMax) ΔPStar lam ∧
      (∀ ΔQ : BookingSegment → ℝ,
        Optimization.IsQPPrimalOpt (segmentMarginHessian μB P E)
          (segmentMarginGrad μB P E cBooking) (segmentQPMatrix μB E)
          (segmentQPRHS μB cap δMin δMax) ΔQ ↔ ΔQ = ΔPStar) := by
  let μB := witnessBookings
  let P := witnessPrices
  let E := witnessElasticities
  let cBooking : ℝ := 10
  let cap : ℝ := 133 / 2
  let δMin : ℝ := -1 / 5
  let δMax : ℝ := 1 / 5
  let ΔPStar := witnessOptDeltaP
  let lam := witnessOptMultipliers
  have hB : ∀ i, 0 < μB i := (forall_bookingSegment _).mpr
    (by norm_num [μB, witnessBookings])
  have hP : ∀ i, 0 < P i := (forall_bookingSegment _).mpr
    (by norm_num [P, witnessPrices])
  have hE : ∀ i, E i < 0 := (forall_bookingSegment _).mpr
    (by norm_num [E, witnessElasticities])
  have hdem : ∀ i, 0 < segmentDemand (μB i) (E i) (ΔPStar i) :=
    (forall_bookingSegment _).mpr (by
      norm_num [segmentDemand_def, μB, E, ΔPStar, witnessBookings, witnessElasticities,
        witnessOptDeltaP])
  have hbox : ∀ i, δMin < ΔPStar i ∧ ΔPStar i < δMax :=
    (forall_bookingSegment _).mpr (by
      norm_num [δMin, δMax, ΔPStar, witnessOptDeltaP])
  have hcap : totalSegmentDemand μB E ΔPStar = cap := by
    simp only [totalSegmentDemand_def, segmentDemand_def, sum_bookingSegment]
    norm_num [μB, E, ΔPStar, cap, witnessBookings, witnessElasticities, witnessOptDeltaP]
  have hfeas : Optimization.IsQPFeasible (segmentQPMatrix μB E)
      (segmentQPRHS μB cap δMin δMax) ΔPStar :=
    (isQPFeasible_segmentQP_iff μB E cap δMin δMax ΔPStar).mpr
      ⟨hcap.le, fun i ↦ ⟨(hbox i).1.le, (hbox i).2.le⟩⟩
  have hcomp : ∀ r : Unit ⊕ BookingSegment ⊕ BookingSegment,
      lam r * ((segmentQPMatrix μB E *ᵥ ΔPStar) r - segmentQPRHS μB cap δMin δMax r) = 0 := by
    rintro (u | i | i)
    · have hu : (segmentQPMatrix μB E *ᵥ ΔPStar) (Sum.inl u) =
          segmentQPRHS μB cap δMin δMax (Sum.inl u) := by
        simp only [Matrix.mulVec, dotProduct, segmentQPMatrix_inl, segmentQPRHS_inl,
          sum_bookingSegment]
        norm_num [μB, E, ΔPStar, cap, witnessBookings, witnessElasticities, witnessOptDeltaP]
      rw [hu, sub_self, mul_zero]
    · simp [lam, witnessOptMultipliers]
    · simp [lam, witnessOptMultipliers]
  have hstat : segmentMarginGrad μB P E cBooking +
      segmentMarginHessian μB P E *ᵥ ΔPStar +
      (segmentQPMatrix μB E)ᵀ *ᵥ lam = 0 := by
    ext i
    have hAt : ((segmentQPMatrix μB E)ᵀ *ᵥ lam) i = 2 * (μB i * E i) := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [Matrix.transpose_apply, segmentQPMatrix_inl, segmentQPMatrix_inr_inl,
        segmentQPMatrix_inr_inr, lam, witnessOptMultipliers, mul_comm]
    simp only [Pi.add_apply, Pi.zero_apply, segmentMarginGrad_apply, segmentMarginHessian_def,
      Matrix.mulVec_diagonal, hAt]
    cases i <;> norm_num [μB, P, E, ΔPStar, cBooking, witnessBookings, witnessPrices,
      witnessElasticities, witnessOptDeltaP]
  have hkkt : Optimization.IsQPKKT (segmentMarginHessian μB P E)
      (segmentMarginGrad μB P E cBooking) (segmentQPMatrix μB E)
      (segmentQPRHS μB cap δMin δMax) ΔPStar lam := by
    refine ⟨hfeas, ?_, hcomp, hstat⟩
    rintro (u | i | i) <;> norm_num [lam, witnessOptMultipliers]
  have hH : (segmentMarginHessian μB P E).PosDef := segmentMarginHessian_posDef hB hP hE
  have hopt : Optimization.IsQPPrimalOpt (segmentMarginHessian μB P E)
      (segmentMarginGrad μB P E cBooking) (segmentQPMatrix μB E)
      (segmentQPRHS μB cap δMin δMax) ΔPStar :=
    Optimization.isQPPrimalOpt_of_isQPKKT hH.posSemidef hkkt
  refine ⟨μB, P, E, cBooking, cap, δMin, δMax, ΔPStar, lam,
    hB, hP, hE, by norm_num [cBooking], hdem, hbox, hcap,
    by norm_num [lam, witnessOptMultipliers],
    fun i ↦ by simp [lam, witnessOptMultipliers],
    hkkt, fun ΔQ ↦ ⟨fun hq ↦ Optimization.eq_of_isQPPrimalOpt_of_posDef hH hq hopt,
      fun hq ↦ hq ▸ hopt⟩⟩

end Witness

end Papers.arxiv_2402_14844
