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

public import Papers.arxiv_2408_05185.ConstraintScreening
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FinCases

/-!
# DC Power Grid and Unit Commitment Formulations under Uncertainty

This module formalizes the mathematical carriers, deterministic and uncertain unit commitment (UC)
formulations, exact Gaussian chance-constraint reformulations, and two-bus benchmark witnesses from
Section 2 and Figure 1 of `arXiv:2408.05185v1` ("Efficient Unit Commitment Constraint Screening
under Uncertainty" by Xuan He, Honglin Wen, Yufan Zhang, Yize Chen, and Danny H. K. Tsang):

1. **DC PTDF power grid carrier and affine recourse policy**:
   - `PowerGrid` and `IsPowerGrid`: DC network parameters (`cost`, `genMin`, `genMax`, `ptdf`,
     `flowLimit`, `participation`) and physical invariants (`genMin ≤ genMax`, `0 ≤ flowLimit`,
     and `∑ i, G.participation i = 1`).
   - `PowerGrid.lineFlow` and `PowerGrid.lineFlowAffine`: DC line flow evaluation and its affine
     map representation.
   - `PowerGrid.recourseDispatch`, `PowerGrid.literalRecourseDispatch`, `recourse_balance_eq`,
     and `recourse_balance_iff`: affine generation recourse policy `x i - α i * ∑ k, ω k`
     maintaining power balance across forecast errors `ω = lHat - l`, alongside the literal
     Eq. `(3)` sign variant.
2. **Deterministic UC model (multi-step and single-step)**:
   - `PowerGrid.detCost`, `PowerGrid.detBaseFeasible`, `PowerGrid.detReducedFeasible`,
     `PowerGrid.detFeasible`, `PowerGrid.IsDetOptimal`, `PowerGrid.detOptVal`,
     `bddBelow_detCost_detFeasible`, and `IsDetOptimal.detCost_eq_detOptVal`.
   - Single-step specializations `PowerGrid.singleStepDetCost`,
     `PowerGrid.singleStepDetBaseFeasible`, `PowerGrid.singleStepDetReducedFeasible`,
     `PowerGrid.singleStepDetFeasible`, `PowerGrid.IsSingleStepDetOptimal`,
     `PowerGrid.singleStepDetOptVal`, `bddBelow_singleStepDetCost_feasible`,
     `IsSingleStepDetOptimal.singleStepDetCost_eq_singleStepDetOptVal`, and
     `mem_detReducedFeasible_finOne_iff`.
3. **Box uncertainty and robust UC model**:
   - `boxUncertaintySet`, `convex_boxUncertaintySet`, and `zero_mem_boxUncertaintySet_iff`.
   - `PowerGrid.robustBaseFeasible`, `PowerGrid.robustReducedFeasible`,
     `PowerGrid.robustFeasible`, `PowerGrid.robustWorstCaseCost`, `PowerGrid.IsRobustOptimal`,
     `PowerGrid.robustOptVal`, `bddAbove_robustDispatchCost_of_feasible`,
     `bddBelow_robustWorstCaseCost_feasible`, `IsRobustOptimal.worstCaseCost_eq_robustOptVal`, and
     `robustReducedFeasible_subset_singleStepDet`.
4. **Gaussian chance-constrained UC model and exact deterministic reformulations**:
   - `oneEuclideanVec`, `PowerGrid.totalMismatchStd`, `PowerGrid.ccFlowDir`,
     `PowerGrid.ccFlowStd`, and `PowerGrid.ccEffectiveFlowLimit`.
   - Exact inner-product decompositions `recourseDispatch_eq_sub_inner` and
     `ccLineFlow_eq_add_inner`, and exact quantile reformulations `ccGenChance_iff`,
     `ccReserveChance_iff`, `ccReserveChance_iff_exists`, `ccReserve_iff_exists`,
     `ccReserve_iff_exists_of_nonneg`, and `ccFlowChance_iff`.
   - `PowerGrid.ccBaseFeasible`, `PowerGrid.ccReducedFeasible`, `PowerGrid.ccFeasible`,
     `PowerGrid.ccExpectedCost`, `PowerGrid.IsCCOptimal`, `PowerGrid.ccOptVal`,
     `ccExpectedCost_eq`, `mem_ccReducedFeasible_iff`, `bddBelow_ccExpectedCost_feasible`, and
     `IsCCOptimal.ccExpectedCost_eq_ccOptVal`.
5. **Two-bus network benchmark and joint non-vacuity witnesses**:
   - `twoBusGrid`, `IsPowerGrid twoBusGrid`, `twoBusForecast`, `twoBusBetaLo`, `twoBusBetaHi`,
     `twoBus_detOptimal_witness`, `twoBus_robustFeasible_witness`, and `twoBus_ccFeasible_witness`.

## Source correspondence

- `Problem_formulation.tex`: Section 2.1 deterministic UC
  (Eq. `(1)`), Section 2.2 net-demand uncertainty and affine recourse
  (Eqs. `(2)`–`(3)`), Section 2.3 box
  uncertainty and robust UC (Eqs. `(4)`–`(5)`),
  and Section 2.4 chance-constrained UC (Eq. `(6)`).
- `arxiv_ver.tex`: Section 3.2 reserve chance constraints and
  Gaussian quantile reformulations (Eqs. `(10)`–`(12)`).
- `Uncertain_influence.jpg`: Figure 1 two-bus system
  (`c = [5, 2]`, `xMax = [8, 8]`, `fMax = 3`, `lHat = [5, 5]`) and deterministic, robust, and
  chance-constrained feasibility witnesses.

## Formalization Notes

- In `Problem_formulation.tex` Eqs. `(1c)` and `(4c)`,
  and `arxiv_ver.tex` Eq. `(7c)`, the lower transmission limit is
  printed as `+\overline{\mathbf{f}}_j` (respectively `+\overline{\mathbf{f}}_k`) rather than
  `-\overline{\mathbf{f}}_j` (respectively `-\overline{\mathbf{f}}_k`); this module uses the
  intended symmetric lower bound matching the prose in Section 2.1 and Eqs. `(6d)`, `(8c)`,
  `(9c)`, and `(12d)`.
- In `Problem_formulation.tex` Eq. `(3)`, the recourse rule is printed
  with `+ \alpha_i \Omega` under `\hat{\ell} = \ell + \omega`, whereas Figure 1 and Eqs. `(4d)`
  and `(6g)` require `x_i(\omega) = x_i - \alpha_i \Omega`; `PowerGrid.recourseDispatch`
  implements the balance-preserving sign while `PowerGrid.literalRecourseDispatch` records the
  literal sign.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2408_05185

/-! ### Section 1: DC PTDF Power Grid Carrier and Affine Recourse Policy -/

/-- DC power network with `numBuses` buses and `numLines` transmission lines, parameterized by
linear generation costs, capacity bounds, PTDF matrix, symmetric line limits, and participation
factors. -/
@[ext]
structure PowerGrid (numBuses numLines : ℕ) where
  /-- Linear generation cost coefficients at each bus. -/
  cost : Fin numBuses → ℝ
  /-- Minimum generation output when committed at each bus. -/
  genMin : Fin numBuses → ℝ
  /-- Maximum generation output when committed at each bus. -/
  genMax : Fin numBuses → ℝ
  /-- Power Transfer Distribution Factor (PTDF) matrix mapping nodal injections to line flows. -/
  ptdf : Matrix (Fin numBuses) (Fin numLines) ℝ
  /-- Symmetric thermal flow limit on each transmission line. -/
  flowLimit : Fin numLines → ℝ
  /-- Participation factor of each generator in balancing total net-demand mismatch. -/
  participation : Fin numBuses → ℝ

/-- Structural invariants of a physical DC power grid: ordered generation limits, nonnegative line
thermal ratings, and participation factors summing to unity. -/
class IsPowerGrid {numBuses numLines : ℕ} (G : PowerGrid numBuses numLines) : Prop where
  /-- Lower generation limit does not exceed upper generation limit at every bus. -/
  genMin_le_genMax : ∀ i, G.genMin i ≤ G.genMax i
  /-- Transmission line flow limits are nonnegative. -/
  flowLimit_nonneg : ∀ j, 0 ≤ G.flowLimit j
  /-- Participation factors sum to one across all buses so total mismatch is balanced. -/
  sum_participation : ∑ i, G.participation i = 1

namespace PowerGrid

section CoreOperations

variable {N M : ℕ} (G : PowerGrid N M)

/-- DC power flow on transmission line `j` induced by generation `x` and net demand `l`. -/
def lineFlow (x l : Fin N → ℝ) (j : Fin M) : ℝ := ∑ i, G.ptdf i j * (x i - l i)

/-- Definitional expansion of `PowerGrid.lineFlow`. -/
theorem lineFlow_def (x l : Fin N → ℝ) (j : Fin M) :
    G.lineFlow x l j = ∑ i, G.ptdf i j * (x i - l i) := by rfl

/-- Evaluation formula for `PowerGrid.lineFlow`. -/
@[simp, grind =]
theorem lineFlow_apply (x l : Fin N → ℝ) (j : Fin M) :
    G.lineFlow x l j = ∑ i, G.ptdf i j * (x i - l i) := by rfl

/-- DC power flow on line `j` as an affine functional of generation `x` for fixed demand `l`. -/
def lineFlowAffine (l : Fin N → ℝ) (j : Fin M) : (Fin N → ℝ) →ᵃ[ℝ] ℝ where
  toFun x := G.lineFlow x l j
  linear :=
    { toFun := fun v ↦ ∑ i, G.ptdf i j * v i
      map_add' := fun u v ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
  map_vadd' p v := by
    simp only [vadd_eq_add, Pi.add_apply, lineFlow_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Function-level definitional expansion of `PowerGrid.lineFlowAffine`. -/
theorem lineFlowAffine_def (l : Fin N → ℝ) (j : Fin M) :
    (G.lineFlowAffine l j : (Fin N → ℝ) → ℝ) = fun x ↦ G.lineFlow x l j := by rfl

/-- Pointwise evaluation formula for `PowerGrid.lineFlowAffine`. -/
@[simp, grind =]
theorem lineFlowAffine_apply (l : Fin N → ℝ) (j : Fin M) (x : Fin N → ℝ) :
    G.lineFlowAffine l j x = G.lineFlow x l j := by rfl

/-- Affine generation recourse policy `x i - G.participation i * ∑ k, ω k` under net-demand
forecast error `ω = lHat - l`. -/
def recourseDispatch (x ω : Fin N → ℝ) (i : Fin N) : ℝ :=
  x i - G.participation i * (∑ k, ω k)

/-- Definitional expansion of `PowerGrid.recourseDispatch`. -/
theorem recourseDispatch_def (x ω : Fin N → ℝ) (i : Fin N) :
    G.recourseDispatch x ω i = x i - G.participation i * (∑ k, ω k) := by rfl

/-- Pointwise evaluation formula for `PowerGrid.recourseDispatch`. -/
@[simp, grind =]
theorem recourseDispatch_apply (x ω : Fin N → ℝ) (i : Fin N) :
    G.recourseDispatch x ω i = x i - G.participation i * (∑ k, ω k) := by rfl

/-- Under zero forecast error `ω = 0`, affine recourse dispatch coincides with nominal dispatch. -/
@[simp]
theorem recourseDispatch_zero (x : Fin N → ℝ) : G.recourseDispatch x 0 = x := by
  funext i
  simp [recourseDispatch_apply]

/-- Literal sign variant `x i + G.participation i * ∑ k, ω k` as printed with `+` in the text of
the recourse formula. -/
def literalRecourseDispatch (x ω : Fin N → ℝ) (i : Fin N) : ℝ :=
  x i + G.participation i * (∑ k, ω k)

/-- Definitional expansion of `PowerGrid.literalRecourseDispatch`. -/
theorem literalRecourseDispatch_def (x ω : Fin N → ℝ) (i : Fin N) :
    G.literalRecourseDispatch x ω i = x i + G.participation i * (∑ k, ω k) := by rfl

/-- Pointwise evaluation formula for `PowerGrid.literalRecourseDispatch`. -/
@[simp, grind =]
theorem literalRecourseDispatch_apply (x ω : Fin N → ℝ) (i : Fin N) :
    G.literalRecourseDispatch x ω i = x i + G.participation i * (∑ k, ω k) := by rfl

/-- When participation factors sum to one, the net power imbalance under `recourseDispatch` at any
realization `ω` equals the nominal power imbalance `∑ i, x i - ∑ i, lHat i`. -/
theorem recourse_balance_eq (hsum : ∑ i, G.participation i = 1) (x lHat ω : Fin N → ℝ) :
    ∑ i, G.recourseDispatch x ω i - ∑ i, (lHat i - ω i) = ∑ i, x i - ∑ i, lHat i := by
  simp only [recourseDispatch_apply, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  ring

/-- When participation factors sum to one, `recourseDispatch` balances realized net demand for all
forecast errors `ω` if and only if nominal dispatch balances forecasted net demand. -/
theorem recourse_balance_iff (hsum : ∑ i, G.participation i = 1) (x lHat : Fin N → ℝ) :
    (∀ ω, ∑ i, G.recourseDispatch x ω i - ∑ i, (lHat i - ω i) = 0) ↔
      ∑ i, x i - ∑ i, lHat i = 0 := by
  simp_rw [G.recourse_balance_eq hsum x lHat]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

end CoreOperations

/-! ### Section 2: Deterministic Unit Commitment Model -/

section DeterministicUC

variable {N M T : ℕ} (G : PowerGrid N M)

/-- Total linear generation cost over a `T`-step horizon for dispatch trajectory `x`. -/
def detCost (x : Fin T → Fin N → ℝ) : ℝ := ∑ t, ∑ i, G.cost i * x t i

/-- Definitional expansion of `PowerGrid.detCost`. -/
theorem detCost_def (x : Fin T → Fin N → ℝ) : G.detCost x = ∑ t, ∑ i, G.cost i * x t i := by rfl

/-- Evaluation formula for `PowerGrid.detCost`. -/
@[simp, grind =]
theorem detCost_apply (x : Fin T → Fin N → ℝ) : G.detCost x = ∑ t, ∑ i, G.cost i * x t i := by rfl

/-- Base feasible set for multi-step deterministic UC (excluding transmission line limits). -/
def detBaseFeasible (lHat : Fin T → Fin N → ℝ) (temporalSet : Set (Fin T → Fin N → ℝ)) :
    Set ((Fin T → Fin N → ℝ) × (Fin T → Fin N → ℝ)) :=
  {ux | (∀ t i, ux.1 t i = 0 ∨ ux.1 t i = 1) ∧
    (∀ t i, ux.1 t i * G.genMin i ≤ ux.2 t i ∧ ux.2 t i ≤ ux.1 t i * G.genMax i) ∧
    (∀ t, ∑ i, ux.2 t i - ∑ i, lHat t i = 0) ∧ ux.2 ∈ temporalSet}

/-- Definitional expansion of `PowerGrid.detBaseFeasible`. -/
theorem detBaseFeasible_def (lHat : Fin T → Fin N → ℝ) (temporalSet : Set (Fin T → Fin N → ℝ)) :
    G.detBaseFeasible lHat temporalSet = {ux | (∀ t i, ux.1 t i = 0 ∨ ux.1 t i = 1) ∧
      (∀ t i, ux.1 t i * G.genMin i ≤ ux.2 t i ∧ ux.2 t i ≤ ux.1 t i * G.genMax i) ∧
      (∀ t, ∑ i, ux.2 t i - ∑ i, lHat t i = 0) ∧ ux.2 ∈ temporalSet} := by rfl

/-- Membership characterization for `PowerGrid.detBaseFeasible`. -/
@[simp, grind =]
theorem mem_detBaseFeasible_iff {lHat : Fin T → Fin N → ℝ}
    {temporalSet : Set (Fin T → Fin N → ℝ)} {ux : (Fin T → Fin N → ℝ) × (Fin T → Fin N → ℝ)} :
    ux ∈ G.detBaseFeasible lHat temporalSet ↔ (∀ t i, ux.1 t i = 0 ∨ ux.1 t i = 1) ∧
      (∀ t i, ux.1 t i * G.genMin i ≤ ux.2 t i ∧ ux.2 t i ≤ ux.1 t i * G.genMax i) ∧
      (∀ t, ∑ i, ux.2 t i - ∑ i, lHat t i = 0) ∧ ux.2 ∈ temporalSet := by rfl

/-- Reduced feasible set for multi-step deterministic UC enforcing symmetric transmission line
limits only on the retained line subsets `S t`. -/
def detReducedFeasible (lHat : Fin T → Fin N → ℝ) (temporalSet : Set (Fin T → Fin N → ℝ))
    (S : Fin T → Finset (Fin M)) : Set ((Fin T → Fin N → ℝ) × (Fin T → Fin N → ℝ)) :=
  {ux ∈ G.detBaseFeasible lHat temporalSet | ∀ t, ∀ j ∈ S t,
    -G.flowLimit j ≤ G.lineFlow (ux.2 t) (lHat t) j ∧
      G.lineFlow (ux.2 t) (lHat t) j ≤ G.flowLimit j}

/-- Definitional expansion of `PowerGrid.detReducedFeasible`. -/
theorem detReducedFeasible_def (lHat : Fin T → Fin N → ℝ) (temporalSet : Set (Fin T → Fin N → ℝ))
    (S : Fin T → Finset (Fin M)) :
    G.detReducedFeasible lHat temporalSet S = {ux ∈ G.detBaseFeasible lHat temporalSet |
      ∀ t, ∀ j ∈ S t, -G.flowLimit j ≤ G.lineFlow (ux.2 t) (lHat t) j ∧
        G.lineFlow (ux.2 t) (lHat t) j ≤ G.flowLimit j} := by rfl

/-- Membership characterization for `PowerGrid.detReducedFeasible`. -/
@[simp, grind =]
theorem mem_detReducedFeasible_iff {lHat : Fin T → Fin N → ℝ}
    {temporalSet : Set (Fin T → Fin N → ℝ)} {S : Fin T → Finset (Fin M)}
    {ux : (Fin T → Fin N → ℝ) × (Fin T → Fin N → ℝ)} :
    ux ∈ G.detReducedFeasible lHat temporalSet S ↔
      ux ∈ G.detBaseFeasible lHat temporalSet ∧ ∀ t, ∀ j ∈ S t,
        -G.flowLimit j ≤ G.lineFlow (ux.2 t) (lHat t) j ∧
          G.lineFlow (ux.2 t) (lHat t) j ≤ G.flowLimit j := by rfl

/-- Enlarging the retained line constraint subsets shrinks `PowerGrid.detReducedFeasible`. -/
theorem detReducedFeasible_antitone (lHat : Fin T → Fin N → ℝ)
    (temporalSet : Set (Fin T → Fin N → ℝ)) {S₁ S₂ : Fin T → Finset (Fin M)}
    (hsub : ∀ t, S₁ t ⊆ S₂ t) :
    G.detReducedFeasible lHat temporalSet S₂ ⊆ G.detReducedFeasible lHat temporalSet S₁ :=
  fun _ hux ↦ ⟨hux.1, fun t j hj ↦ hux.2 t j (hsub t hj)⟩

/-- Full feasible set for multi-step deterministic UC retaining all transmission lines. -/
def detFeasible (lHat : Fin T → Fin N → ℝ) (temporalSet : Set (Fin T → Fin N → ℝ)) :
    Set ((Fin T → Fin N → ℝ) × (Fin T → Fin N → ℝ)) :=
  G.detReducedFeasible lHat temporalSet (fun _ ↦ Finset.univ)

/-- Definitional expansion of `PowerGrid.detFeasible`. -/
theorem detFeasible_def (lHat : Fin T → Fin N → ℝ) (temporalSet : Set (Fin T → Fin N → ℝ)) :
    G.detFeasible lHat temporalSet =
      G.detReducedFeasible lHat temporalSet (fun _ ↦ Finset.univ) := by rfl

/-- Membership characterization for `PowerGrid.detFeasible`. -/
@[simp, grind =]
theorem mem_detFeasible_iff {lHat : Fin T → Fin N → ℝ}
    {temporalSet : Set (Fin T → Fin N → ℝ)} {ux : (Fin T → Fin N → ℝ) × (Fin T → Fin N → ℝ)} :
    ux ∈ G.detFeasible lHat temporalSet ↔ ux ∈ G.detBaseFeasible lHat temporalSet ∧ ∀ t j,
      -G.flowLimit j ≤ G.lineFlow (ux.2 t) (lHat t) j ∧
        G.lineFlow (ux.2 t) (lHat t) j ≤ G.flowLimit j := by simp [detFeasible_def]

/-- Predicate asserting that commitment-dispatch pair `ux` minimizes `detCost` over
`detFeasible`. -/
def IsDetOptimal (lHat : Fin T → Fin N → ℝ) (temporalSet : Set (Fin T → Fin N → ℝ))
    (ux : (Fin T → Fin N → ℝ) × (Fin T → Fin N → ℝ)) : Prop :=
  ux ∈ G.detFeasible lHat temporalSet ∧
    ∀ ux' ∈ G.detFeasible lHat temporalSet, G.detCost ux.2 ≤ G.detCost ux'.2

/-- Definitional expansion of `PowerGrid.IsDetOptimal`. -/
theorem IsDetOptimal_def (lHat : Fin T → Fin N → ℝ) (temporalSet : Set (Fin T → Fin N → ℝ))
    (ux : (Fin T → Fin N → ℝ) × (Fin T → Fin N → ℝ)) :
    G.IsDetOptimal lHat temporalSet ux ↔ ux ∈ G.detFeasible lHat temporalSet ∧
      ∀ ux' ∈ G.detFeasible lHat temporalSet, G.detCost ux.2 ≤ G.detCost ux'.2 := by rfl

/-- Optimal objective value of multi-step deterministic UC. -/
noncomputable def detOptVal (lHat : Fin T → Fin N → ℝ) (temporalSet : Set (Fin T → Fin N → ℝ)) :
    ℝ :=
  sInf ((fun ux ↦ G.detCost ux.2) '' G.detFeasible lHat temporalSet)

/-- Definitional expansion of `PowerGrid.detOptVal`. -/
theorem detOptVal_def (lHat : Fin T → Fin N → ℝ) (temporalSet : Set (Fin T → Fin N → ℝ)) :
    G.detOptVal lHat temporalSet =
      sInf ((fun ux ↦ G.detCost ux.2) '' G.detFeasible lHat temporalSet) := by rfl

private lemma interval_cost_lower_bound (c a b y : ℝ) (hy : a ≤ y ∧ y ≤ b) :
    min (c * a) (c * b) ≤ c * y := by
  rcases le_total 0 c with hc | hc
  · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 hc)
  · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 hc)

private lemma cost_term_lower_bound (c gMin gMax u x : ℝ)
    (hu : u = 0 ∨ u = 1) (hx : u * gMin ≤ x ∧ x ≤ u * gMax) :
    min 0 (min (c * gMin) (c * gMax)) ≤ c * x := by
  rcases hu with rfl | rfl
  · simp only [zero_mul] at hx
    rw [le_antisymm hx.2 hx.1, mul_zero]
    exact min_le_left _ _
  · simp only [one_mul] at hx
    exact le_trans (min_le_right _ _) (interval_cost_lower_bound c gMin gMax x hx)

private lemma sInf_image_eq_of_isMin {α : Type*} {F : Set α} {obj : α → ℝ} {x : α}
    (hbdd : BddBelow (obj '' F)) (hx : x ∈ F) (hmin : ∀ y ∈ F, obj x ≤ obj y) :
    obj x = sInf (obj '' F) := by
  refine le_antisymm ?_ (csInf_le hbdd ⟨x, hx, rfl⟩)
  refine le_csInf ⟨obj x, x, hx, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hmin y hy

/-- The deterministic UC cost image over `detFeasible` is always bounded below, guarding
`detOptVal` against `sInf` fallback defaults. -/
theorem bddBelow_detCost_detFeasible (lHat : Fin T → Fin N → ℝ)
    (temporalSet : Set (Fin T → Fin N → ℝ)) :
    BddBelow ((fun ux ↦ G.detCost ux.2) '' G.detFeasible lHat temporalSet) := by
  refine ⟨∑ _t : Fin T, ∑ i : Fin N, min 0 (min (G.cost i * G.genMin i) (G.cost i * G.genMax i)),
    ?_⟩
  rintro _ ⟨ux, hux, rfl⟩
  dsimp only
  rw [detCost_apply]
  exact Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦
    cost_term_lower_bound (G.cost i) (G.genMin i) (G.genMax i) (ux.1 t i) (ux.2 t i)
      (hux.1.1 t i) (hux.1.2.1 t i)

/-- Every optimal multi-step deterministic UC schedule achieves `detOptVal`. -/
theorem IsDetOptimal.detCost_eq_detOptVal {G : PowerGrid N M}
    {lHat : Fin T → Fin N → ℝ} {temporalSet : Set (Fin T → Fin N → ℝ)}
    {ux : (Fin T → Fin N → ℝ) × (Fin T → Fin N → ℝ)}
    (hopt : G.IsDetOptimal lHat temporalSet ux) :
    G.detCost ux.2 = G.detOptVal lHat temporalSet :=
  sInf_image_eq_of_isMin (G.bddBelow_detCost_detFeasible lHat temporalSet) hopt.1 hopt.2

end DeterministicUC

/-! ### Section 2A: Single-Step Deterministic UC Specialization -/

section SingleStepDeterministicUC

variable {N M : ℕ} (G : PowerGrid N M)

/-- Single-step linear generation cost `∑ i, G.cost i * x i`. -/
def singleStepDetCost (x : Fin N → ℝ) : ℝ := ∑ i, G.cost i * x i

/-- Definitional expansion of `PowerGrid.singleStepDetCost`. -/
theorem singleStepDetCost_def (x : Fin N → ℝ) :
    G.singleStepDetCost x = ∑ i, G.cost i * x i := by rfl

/-- Evaluation formula for `PowerGrid.singleStepDetCost`. -/
@[simp, grind =]
theorem singleStepDetCost_apply (x : Fin N → ℝ) :
    G.singleStepDetCost x = ∑ i, G.cost i * x i := by rfl

/-- Base feasible set for single-step deterministic UC (excluding transmission line limits). -/
def singleStepDetBaseFeasible (lHat : Fin N → ℝ) : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  {ux | (∀ i, ux.1 i = 0 ∨ ux.1 i = 1) ∧
    (∀ i, ux.1 i * G.genMin i ≤ ux.2 i ∧ ux.2 i ≤ ux.1 i * G.genMax i) ∧
    ∑ i, ux.2 i - ∑ i, lHat i = 0}

/-- Definitional expansion of `PowerGrid.singleStepDetBaseFeasible`. -/
theorem singleStepDetBaseFeasible_def (lHat : Fin N → ℝ) :
    G.singleStepDetBaseFeasible lHat = {ux | (∀ i, ux.1 i = 0 ∨ ux.1 i = 1) ∧
      (∀ i, ux.1 i * G.genMin i ≤ ux.2 i ∧ ux.2 i ≤ ux.1 i * G.genMax i) ∧
      ∑ i, ux.2 i - ∑ i, lHat i = 0} := by rfl

/-- Membership characterization for `PowerGrid.singleStepDetBaseFeasible`. -/
@[simp, grind =]
theorem mem_singleStepDetBaseFeasible_iff {lHat : Fin N → ℝ} {ux : (Fin N → ℝ) × (Fin N → ℝ)} :
    ux ∈ G.singleStepDetBaseFeasible lHat ↔ (∀ i, ux.1 i = 0 ∨ ux.1 i = 1) ∧
      (∀ i, ux.1 i * G.genMin i ≤ ux.2 i ∧ ux.2 i ≤ ux.1 i * G.genMax i) ∧
      ∑ i, ux.2 i - ∑ i, lHat i = 0 := by rfl

/-- Reduced feasible set for single-step deterministic UC enforcing symmetric line limits on `S`. -/
def singleStepDetReducedFeasible (lHat : Fin N → ℝ) (S : Finset (Fin M)) :
    Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  {ux ∈ G.singleStepDetBaseFeasible lHat |
    ∀ j ∈ S, -G.flowLimit j ≤ G.lineFlow ux.2 lHat j ∧ G.lineFlow ux.2 lHat j ≤ G.flowLimit j}

/-- Definitional expansion of `PowerGrid.singleStepDetReducedFeasible`. -/
theorem singleStepDetReducedFeasible_def (lHat : Fin N → ℝ) (S : Finset (Fin M)) :
    G.singleStepDetReducedFeasible lHat S = {ux ∈ G.singleStepDetBaseFeasible lHat |
      ∀ j ∈ S, -G.flowLimit j ≤ G.lineFlow ux.2 lHat j ∧
        G.lineFlow ux.2 lHat j ≤ G.flowLimit j} := by rfl

/-- Membership characterization for `PowerGrid.singleStepDetReducedFeasible`. -/
@[simp, grind =]
theorem mem_singleStepDetReducedFeasible_iff {lHat : Fin N → ℝ} {S : Finset (Fin M)}
    {ux : (Fin N → ℝ) × (Fin N → ℝ)} :
    ux ∈ G.singleStepDetReducedFeasible lHat S ↔ ux ∈ G.singleStepDetBaseFeasible lHat ∧
      ∀ j ∈ S, -G.flowLimit j ≤ G.lineFlow ux.2 lHat j ∧
        G.lineFlow ux.2 lHat j ≤ G.flowLimit j := by rfl

/-- Enlarging the retained line set shrinks `PowerGrid.singleStepDetReducedFeasible`. -/
theorem singleStepDetReducedFeasible_antitone (lHat : Fin N → ℝ) :
    Antitone (G.singleStepDetReducedFeasible lHat) :=
  fun _ _ hsub _ hux ↦ ⟨hux.1, fun j hj ↦ hux.2 j (hsub hj)⟩

/-- Full feasible set for single-step deterministic UC retaining all transmission lines. -/
def singleStepDetFeasible (lHat : Fin N → ℝ) : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  G.singleStepDetReducedFeasible lHat Finset.univ

/-- Definitional expansion of `PowerGrid.singleStepDetFeasible`. -/
theorem singleStepDetFeasible_def (lHat : Fin N → ℝ) :
    G.singleStepDetFeasible lHat = G.singleStepDetReducedFeasible lHat Finset.univ := by rfl

/-- Membership characterization for `PowerGrid.singleStepDetFeasible`. -/
@[simp, grind =]
theorem mem_singleStepDetFeasible_iff {lHat : Fin N → ℝ} {ux : (Fin N → ℝ) × (Fin N → ℝ)} :
    ux ∈ G.singleStepDetFeasible lHat ↔ ux ∈ G.singleStepDetBaseFeasible lHat ∧
      ∀ j, -G.flowLimit j ≤ G.lineFlow ux.2 lHat j ∧ G.lineFlow ux.2 lHat j ≤ G.flowLimit j := by
  simp [singleStepDetFeasible_def]

/-- Predicate asserting that `ux` minimizes `singleStepDetCost` over `singleStepDetFeasible`. -/
def IsSingleStepDetOptimal (lHat : Fin N → ℝ) (ux : (Fin N → ℝ) × (Fin N → ℝ)) : Prop :=
  ux ∈ G.singleStepDetFeasible lHat ∧
    ∀ ux' ∈ G.singleStepDetFeasible lHat, G.singleStepDetCost ux.2 ≤ G.singleStepDetCost ux'.2

/-- Definitional expansion of `PowerGrid.IsSingleStepDetOptimal`. -/
theorem IsSingleStepDetOptimal_def (lHat : Fin N → ℝ) (ux : (Fin N → ℝ) × (Fin N → ℝ)) :
    G.IsSingleStepDetOptimal lHat ux ↔ ux ∈ G.singleStepDetFeasible lHat ∧
      ∀ ux' ∈ G.singleStepDetFeasible lHat,
        G.singleStepDetCost ux.2 ≤ G.singleStepDetCost ux'.2 := by rfl

/-- Optimal objective value of single-step deterministic UC. -/
noncomputable def singleStepDetOptVal (lHat : Fin N → ℝ) : ℝ :=
  sInf ((fun ux ↦ G.singleStepDetCost ux.2) '' G.singleStepDetFeasible lHat)

/-- Definitional expansion of `PowerGrid.singleStepDetOptVal`. -/
theorem singleStepDetOptVal_def (lHat : Fin N → ℝ) :
    G.singleStepDetOptVal lHat =
      sInf ((fun ux ↦ G.singleStepDetCost ux.2) '' G.singleStepDetFeasible lHat) := by rfl

/-- The single-step deterministic UC cost image over `singleStepDetFeasible` is bounded below. -/
theorem bddBelow_singleStepDetCost_feasible (lHat : Fin N → ℝ) :
    BddBelow ((fun ux ↦ G.singleStepDetCost ux.2) '' G.singleStepDetFeasible lHat) := by
  refine ⟨∑ i : Fin N, min 0 (min (G.cost i * G.genMin i) (G.cost i * G.genMax i)), ?_⟩
  rintro _ ⟨ux, hux, rfl⟩
  dsimp only
  rw [singleStepDetCost_apply]
  exact Finset.sum_le_sum fun i _ ↦
    cost_term_lower_bound (G.cost i) (G.genMin i) (G.genMax i) (ux.1 i) (ux.2 i)
      (hux.1.1 i) (hux.1.2.1 i)

/-- Every optimal single-step deterministic UC schedule achieves `singleStepDetOptVal`. -/
theorem IsSingleStepDetOptimal.singleStepDetCost_eq_singleStepDetOptVal {G : PowerGrid N M}
    {lHat : Fin N → ℝ} {ux : (Fin N → ℝ) × (Fin N → ℝ)}
    (hopt : G.IsSingleStepDetOptimal lHat ux) :
    G.singleStepDetCost ux.2 = G.singleStepDetOptVal lHat :=
  sInf_image_eq_of_isMin (G.bddBelow_singleStepDetCost_feasible lHat) hopt.1 hopt.2

/-- For horizon `T = 1`, `detCost` equals `singleStepDetCost` evaluated at timestep `0`. -/
theorem detCost_finOne_eq (x : Fin 1 → Fin N → ℝ) : G.detCost x = G.singleStepDetCost (x 0) := by
  simp [detCost_apply, singleStepDetCost_apply]

/-- For horizon `T = 1` with `temporalSet = Set.univ`, reduced multi-step deterministic UC
feasibility reduces to single-step reduced feasibility at timestep `0`. -/
theorem mem_detReducedFeasible_finOne_iff (lHat : Fin 1 → Fin N → ℝ)
    (S : Fin 1 → Finset (Fin M)) (ux : (Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)) :
    ux ∈ G.detReducedFeasible lHat Set.univ S ↔
      (ux.1 0, ux.2 0) ∈ G.singleStepDetReducedFeasible (lHat 0) (S 0) := by
  simp only [mem_detReducedFeasible_iff, mem_detBaseFeasible_iff, Set.mem_univ, and_true,
    Fin.forall_fin_one, mem_singleStepDetReducedFeasible_iff, mem_singleStepDetBaseFeasible_iff]

/-- For horizon `T = 1` with `temporalSet = Set.univ`, multi-step deterministic UC feasibility
reduces to single-step feasibility at timestep `0`. -/
theorem mem_detFeasible_finOne_iff (lHat : Fin 1 → Fin N → ℝ)
    (ux : (Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)) :
    ux ∈ G.detFeasible lHat Set.univ ↔
      (ux.1 0, ux.2 0) ∈ G.singleStepDetFeasible (lHat 0) :=
  G.mem_detReducedFeasible_finOne_iff lHat (fun _ ↦ Finset.univ) ux

end SingleStepDeterministicUC

end PowerGrid

/-! ### Section 3: Box Uncertainty Set and Robust Unit Commitment Model -/

section RobustUC

/-- Box uncertainty set of net-demand forecast errors `ω = lHat - l` defined by elementwise lower
and upper scaling vectors `β₁, β₂ : Fin N → ℝ`. -/
def boxUncertaintySet {N : ℕ} (β₁ β₂ lHat : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {ω | ∀ i, β₁ i * lHat i ≤ lHat i - ω i ∧ lHat i - ω i ≤ β₂ i * lHat i}

/-- Definitional expansion of `boxUncertaintySet`. -/
theorem boxUncertaintySet_def {N : ℕ} (β₁ β₂ lHat : Fin N → ℝ) :
    boxUncertaintySet β₁ β₂ lHat =
      {ω | ∀ i, β₁ i * lHat i ≤ lHat i - ω i ∧ lHat i - ω i ≤ β₂ i * lHat i} := by rfl

/-- Membership characterization for `boxUncertaintySet`. -/
@[simp, grind =]
theorem mem_boxUncertaintySet_iff {N : ℕ} {β₁ β₂ lHat ω : Fin N → ℝ} :
    ω ∈ boxUncertaintySet β₁ β₂ lHat ↔
      ∀ i, β₁ i * lHat i ≤ lHat i - ω i ∧ lHat i - ω i ≤ β₂ i * lHat i := by rfl

/-- Every box uncertainty set `boxUncertaintySet β₁ β₂ lHat` is convex. -/
theorem convex_boxUncertaintySet {N : ℕ} (β₁ β₂ lHat : Fin N → ℝ) :
    Convex ℝ (boxUncertaintySet β₁ β₂ lHat) := by
  intro ω₀ hω₀ ω₁ hω₁ a b ha hb hab i
  have hcomb :
      lHat i - (a • ω₀ + b • ω₁) i = a * (lHat i - ω₀ i) + b * (lHat i - ω₁ i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      lHat i - (a * ω₀ i + b * ω₁ i) = (a + b) * lHat i - (a * ω₀ i + b * ω₁ i) := by
        rw [hab, one_mul]
      _ = a * (lHat i - ω₀ i) + b * (lHat i - ω₁ i) := by ring
  rw [hcomb]
  refine ⟨?_, ?_⟩
  · calc
      β₁ i * lHat i = a * (β₁ i * lHat i) + b * (β₁ i * lHat i) := by
        rw [← add_mul, hab, one_mul]
      _ ≤ a * (lHat i - ω₀ i) + b * (lHat i - ω₁ i) :=
        add_le_add (mul_le_mul_of_nonneg_left (hω₀ i).1 ha)
          (mul_le_mul_of_nonneg_left (hω₁ i).1 hb)
  · calc
      a * (lHat i - ω₀ i) + b * (lHat i - ω₁ i) ≤ a * (β₂ i * lHat i) + b * (β₂ i * lHat i) :=
        add_le_add (mul_le_mul_of_nonneg_left (hω₀ i).2 ha)
          (mul_le_mul_of_nonneg_left (hω₁ i).2 hb)
      _ = β₂ i * lHat i := by
        rw [← add_mul, hab, one_mul]

/-- Zero forecast error belongs to `boxUncertaintySet β₁ β₂ lHat` if and only if
`β₁ i * lHat i ≤ lHat i ≤ β₂ i * lHat i` at every bus. -/
theorem zero_mem_boxUncertaintySet_iff {N : ℕ} (β₁ β₂ lHat : Fin N → ℝ) :
    (0 : Fin N → ℝ) ∈ boxUncertaintySet β₁ β₂ lHat ↔
      ∀ i, β₁ i * lHat i ≤ lHat i ∧ lHat i ≤ β₂ i * lHat i := by
  simp [mem_boxUncertaintySet_iff]

namespace PowerGrid

variable {N M : ℕ} (G : PowerGrid N M)

/-- Base feasible set for robust UC under box uncertainty (excluding transmission line limits). -/
def robustBaseFeasible (β₁ β₂ lHat : Fin N → ℝ) : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  {ux | (∀ i, ux.1 i = 0 ∨ ux.1 i = 1) ∧ ∀ ω ∈ boxUncertaintySet β₁ β₂ lHat,
    (∀ i, ux.1 i * G.genMin i ≤ G.recourseDispatch ux.2 ω i ∧
      G.recourseDispatch ux.2 ω i ≤ ux.1 i * G.genMax i) ∧
    ∑ i, G.recourseDispatch ux.2 ω i - ∑ i, (lHat i - ω i) = 0}

/-- Definitional expansion of `PowerGrid.robustBaseFeasible`. -/
theorem robustBaseFeasible_def (β₁ β₂ lHat : Fin N → ℝ) :
    G.robustBaseFeasible β₁ β₂ lHat =
      {ux | (∀ i, ux.1 i = 0 ∨ ux.1 i = 1) ∧ ∀ ω ∈ boxUncertaintySet β₁ β₂ lHat,
        (∀ i, ux.1 i * G.genMin i ≤ G.recourseDispatch ux.2 ω i ∧
          G.recourseDispatch ux.2 ω i ≤ ux.1 i * G.genMax i) ∧
        ∑ i, G.recourseDispatch ux.2 ω i - ∑ i, (lHat i - ω i) = 0} := by rfl

/-- Membership characterization for `PowerGrid.robustBaseFeasible`. -/
@[simp, grind =]
theorem mem_robustBaseFeasible_iff {β₁ β₂ lHat : Fin N → ℝ} {ux : (Fin N → ℝ) × (Fin N → ℝ)} :
    ux ∈ G.robustBaseFeasible β₁ β₂ lHat ↔
      (∀ i, ux.1 i = 0 ∨ ux.1 i = 1) ∧ ∀ ω ∈ boxUncertaintySet β₁ β₂ lHat,
        (∀ i, ux.1 i * G.genMin i ≤ G.recourseDispatch ux.2 ω i ∧
          G.recourseDispatch ux.2 ω i ≤ ux.1 i * G.genMax i) ∧
        ∑ i, G.recourseDispatch ux.2 ω i - ∑ i, (lHat i - ω i) = 0 := by rfl

/-- Reduced feasible set for robust UC enforcing worst-case symmetric line flow limits on `S`. -/
def robustReducedFeasible (β₁ β₂ lHat : Fin N → ℝ) (S : Finset (Fin M)) :
    Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  {ux ∈ G.robustBaseFeasible β₁ β₂ lHat | ∀ ω ∈ boxUncertaintySet β₁ β₂ lHat, ∀ j ∈ S,
    -G.flowLimit j ≤ G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j ∧
      G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j ≤ G.flowLimit j}

/-- Definitional expansion of `PowerGrid.robustReducedFeasible`. -/
theorem robustReducedFeasible_def (β₁ β₂ lHat : Fin N → ℝ) (S : Finset (Fin M)) :
    G.robustReducedFeasible β₁ β₂ lHat S =
      {ux ∈ G.robustBaseFeasible β₁ β₂ lHat | ∀ ω ∈ boxUncertaintySet β₁ β₂ lHat, ∀ j ∈ S,
        -G.flowLimit j ≤ G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j ∧
          G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j ≤ G.flowLimit j} := by rfl

/-- Membership characterization for `PowerGrid.robustReducedFeasible`. -/
@[simp, grind =]
theorem mem_robustReducedFeasible_iff {β₁ β₂ lHat : Fin N → ℝ} {S : Finset (Fin M)}
    {ux : (Fin N → ℝ) × (Fin N → ℝ)} :
    ux ∈ G.robustReducedFeasible β₁ β₂ lHat S ↔
      ux ∈ G.robustBaseFeasible β₁ β₂ lHat ∧ ∀ ω ∈ boxUncertaintySet β₁ β₂ lHat, ∀ j ∈ S,
        -G.flowLimit j ≤ G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j ∧
          G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j ≤ G.flowLimit j := by rfl

/-- Enlarging the retained line set shrinks `PowerGrid.robustReducedFeasible`. -/
theorem robustReducedFeasible_antitone (β₁ β₂ lHat : Fin N → ℝ) :
    Antitone (G.robustReducedFeasible β₁ β₂ lHat) :=
  fun _ _ hsub _ hux ↦ ⟨hux.1, fun ω hω j hj ↦ hux.2 ω hω j (hsub hj)⟩

/-- Full feasible set for robust UC retaining all transmission lines. -/
def robustFeasible (β₁ β₂ lHat : Fin N → ℝ) : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  G.robustReducedFeasible β₁ β₂ lHat Finset.univ

/-- Definitional expansion of `PowerGrid.robustFeasible`. -/
theorem robustFeasible_def (β₁ β₂ lHat : Fin N → ℝ) :
    G.robustFeasible β₁ β₂ lHat = G.robustReducedFeasible β₁ β₂ lHat Finset.univ := by rfl

/-- Membership characterization for `PowerGrid.robustFeasible`. -/
@[simp, grind =]
theorem mem_robustFeasible_iff {β₁ β₂ lHat : Fin N → ℝ} {ux : (Fin N → ℝ) × (Fin N → ℝ)} :
    ux ∈ G.robustFeasible β₁ β₂ lHat ↔
      ux ∈ G.robustBaseFeasible β₁ β₂ lHat ∧ ∀ ω ∈ boxUncertaintySet β₁ β₂ lHat, ∀ j,
        -G.flowLimit j ≤ G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j ∧
          G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j ≤ G.flowLimit j := by
  simp [robustFeasible_def]

/-- Worst-case linear generation cost over `boxUncertaintySet β₁ β₂ lHat`. -/
noncomputable def robustWorstCaseCost (β₁ β₂ lHat x : Fin N → ℝ) : ℝ :=
  sSup ((fun ω ↦ ∑ i, G.cost i * G.recourseDispatch x ω i) '' boxUncertaintySet β₁ β₂ lHat)

/-- Definitional expansion of `PowerGrid.robustWorstCaseCost`. -/
theorem robustWorstCaseCost_def (β₁ β₂ lHat x : Fin N → ℝ) :
    G.robustWorstCaseCost β₁ β₂ lHat x = sSup ((fun ω ↦ ∑ i, G.cost i * G.recourseDispatch x ω i) ''
      boxUncertaintySet β₁ β₂ lHat) := by rfl

/-- Predicate asserting that `ux` minimizes `robustWorstCaseCost` over `robustFeasible`. -/
def IsRobustOptimal (β₁ β₂ lHat : Fin N → ℝ) (ux : (Fin N → ℝ) × (Fin N → ℝ)) : Prop :=
  ux ∈ G.robustFeasible β₁ β₂ lHat ∧ ∀ ux' ∈ G.robustFeasible β₁ β₂ lHat,
    G.robustWorstCaseCost β₁ β₂ lHat ux.2 ≤ G.robustWorstCaseCost β₁ β₂ lHat ux'.2

/-- Definitional expansion of `PowerGrid.IsRobustOptimal`. -/
theorem IsRobustOptimal_def (β₁ β₂ lHat : Fin N → ℝ) (ux : (Fin N → ℝ) × (Fin N → ℝ)) :
    G.IsRobustOptimal β₁ β₂ lHat ux ↔ ux ∈ G.robustFeasible β₁ β₂ lHat ∧
      ∀ ux' ∈ G.robustFeasible β₁ β₂ lHat,
        G.robustWorstCaseCost β₁ β₂ lHat ux.2 ≤ G.robustWorstCaseCost β₁ β₂ lHat ux'.2 := by rfl

/-- Optimal objective value of robust UC. -/
noncomputable def robustOptVal (β₁ β₂ lHat : Fin N → ℝ) : ℝ :=
  sInf ((fun ux ↦ G.robustWorstCaseCost β₁ β₂ lHat ux.2) '' G.robustFeasible β₁ β₂ lHat)

/-- Definitional expansion of `PowerGrid.robustOptVal`. -/
theorem robustOptVal_def (β₁ β₂ lHat : Fin N → ℝ) :
    G.robustOptVal β₁ β₂ lHat =
      sInf ((fun ux ↦ G.robustWorstCaseCost β₁ β₂ lHat ux.2) ''
        G.robustFeasible β₁ β₂ lHat) := by rfl

/-- For any reduced-feasible robust UC schedule `ux`, the recourse dispatch cost image over
`boxUncertaintySet β₁ β₂ lHat` is bounded above. -/
theorem bddAbove_robustDispatchCost_of_feasible {β₁ β₂ lHat : Fin N → ℝ}
    {S : Finset (Fin M)} {ux : (Fin N → ℝ) × (Fin N → ℝ)}
    (hux : ux ∈ G.robustReducedFeasible β₁ β₂ lHat S) :
    BddAbove ((fun ω ↦ ∑ i, G.cost i * G.recourseDispatch ux.2 ω i) ''
      boxUncertaintySet β₁ β₂ lHat) := by
  refine ⟨∑ i : Fin N, max (G.cost i * (ux.1 i * G.genMin i))
    (G.cost i * (ux.1 i * G.genMax i)), ?_⟩
  rintro _ ⟨ω, hω, rfl⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hbounds := (hux.1.2 ω hω).1 i
  rcases le_total 0 (G.cost i) with hc | hc
  · exact le_trans (mul_le_mul_of_nonneg_left hbounds.2 hc) (le_max_right _ _)
  · exact le_trans (mul_le_mul_of_nonpos_left hbounds.1 hc) (le_max_left _ _)

/-- The worst-case cost image over `robustFeasible` is always bounded below, guarding
`robustOptVal` against `sInf` fallback defaults. -/
theorem bddBelow_robustWorstCaseCost_feasible (β₁ β₂ lHat : Fin N → ℝ) :
    BddBelow ((fun ux ↦ G.robustWorstCaseCost β₁ β₂ lHat ux.2) ''
      G.robustFeasible β₁ β₂ lHat) := by
  refine ⟨min 0 (∑ i : Fin N, min 0 (min (G.cost i * G.genMin i) (G.cost i * G.genMax i))), ?_⟩
  rintro _ ⟨ux, hux, rfl⟩
  dsimp only
  rw [robustWorstCaseCost_def]
  by_cases hne : (boxUncertaintySet β₁ β₂ lHat).Nonempty
  · obtain ⟨ω, hω⟩ := hne
    have hle : ∑ i, G.cost i * G.recourseDispatch ux.2 ω i ≤
        sSup ((fun ω' ↦ ∑ i, G.cost i * G.recourseDispatch ux.2 ω' i) ''
          boxUncertaintySet β₁ β₂ lHat) :=
      le_csSup (G.bddAbove_robustDispatchCost_of_feasible hux) ⟨ω, hω, rfl⟩
    refine le_trans (min_le_right _ _) (le_trans ?_ hle)
    exact Finset.sum_le_sum fun i _ ↦
      cost_term_lower_bound (G.cost i) (G.genMin i) (G.genMax i) (ux.1 i)
        (G.recourseDispatch ux.2 ω i) (hux.1.1 i) ((hux.1.2 ω hω).1 i)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Every optimal robust UC schedule achieves `robustOptVal`. -/
theorem IsRobustOptimal.worstCaseCost_eq_robustOptVal {G : PowerGrid N M}
    {β₁ β₂ lHat : Fin N → ℝ} {ux : (Fin N → ℝ) × (Fin N → ℝ)}
    (hopt : G.IsRobustOptimal β₁ β₂ lHat ux) :
    G.robustWorstCaseCost β₁ β₂ lHat ux.2 = G.robustOptVal β₁ β₂ lHat :=
  sInf_image_eq_of_isMin (G.bddBelow_robustWorstCaseCost_feasible β₁ β₂ lHat) hopt.1 hopt.2

/-- When zero forecast error belongs to `boxUncertaintySet β₁ β₂ lHat`, every reduced-feasible
robust UC schedule is also feasible for single-step deterministic UC. -/
theorem robustReducedFeasible_subset_singleStepDet {β₁ β₂ lHat : Fin N → ℝ}
    (h0 : (0 : Fin N → ℝ) ∈ boxUncertaintySet β₁ β₂ lHat) (S : Finset (Fin M)) :
    G.robustReducedFeasible β₁ β₂ lHat S ⊆ G.singleStepDetReducedFeasible lHat S := by
  intro ux hux
  have hbase0 := hux.1.2 0 h0
  have hline0 := hux.2 0 h0
  simp only [recourseDispatch_zero, Pi.zero_apply, sub_zero] at hbase0 hline0
  exact ⟨⟨hux.1.1, hbase0.1, hbase0.2⟩, hline0⟩

/-- When zero forecast error belongs to `boxUncertaintySet β₁ β₂ lHat`, every robust-feasible UC
schedule is also single-step deterministic feasible. -/
theorem robustFeasible_subset_singleStepDet {β₁ β₂ lHat : Fin N → ℝ}
    (h0 : (0 : Fin N → ℝ) ∈ boxUncertaintySet β₁ β₂ lHat) :
    G.robustFeasible β₁ β₂ lHat ⊆ G.singleStepDetFeasible lHat :=
  G.robustReducedFeasible_subset_singleStepDet h0 Finset.univ

end PowerGrid

end RobustUC

/-! ### Section 4: Gaussian Chance-Constrained UC Model and Exact Reformulations -/

section ChanceConstrainedUC

/-- All-ones vector in `EuclideanSpace ℝ (Fin N)`. -/
def oneEuclideanVec (N : ℕ) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Coordinate evaluation of `oneEuclideanVec`. -/
@[simp]
theorem oneEuclideanVec_apply (N : ℕ) (i : Fin N) : oneEuclideanVec N i = 1 := by rfl

namespace PowerGrid

variable {N M : ℕ}

/-- Standard deviation `√(1ᵀ S 1)` of the total net-demand forecast mismatch `∑ k, ω k` under
covariance matrix `S`. -/
noncomputable def totalMismatchStd (_G : PowerGrid N M) (S : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ProbabilityTheory.gaussianProjStd S (oneEuclideanVec N)

/-- Definitional expansion of `PowerGrid.totalMismatchStd`. -/
theorem totalMismatchStd_def (G : PowerGrid N M) (S : Matrix (Fin N) (Fin N) ℝ) :
    G.totalMismatchStd S = ProbabilityTheory.gaussianProjStd S (oneEuclideanVec N) := by rfl

/-- Evaluation formula for `PowerGrid.totalMismatchStd`. -/
@[simp, grind =]
theorem totalMismatchStd_apply (G : PowerGrid N M) (S : Matrix (Fin N) (Fin N) ℝ) :
    G.totalMismatchStd S = ProbabilityTheory.gaussianProjStd S (oneEuclideanVec N) := by rfl

variable (G : PowerGrid N M)

/-- Sensitivity direction vector in `EuclideanSpace ℝ (Fin N)` mapping forecast error `ω` to the
realized line flow perturbation on line `j`. -/
def ccFlowDir (j : Fin M) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ G.ptdf i j - ∑ m, G.ptdf m j * G.participation m

/-- Coordinate evaluation of `PowerGrid.ccFlowDir`. -/
@[simp, grind =]
theorem ccFlowDir_apply (j : Fin M) (i : Fin N) :
    G.ccFlowDir j i = G.ptdf i j - ∑ m, G.ptdf m j * G.participation m := by rfl

/-- Standard deviation of the realized power flow on line `j` under covariance matrix `S`. -/
noncomputable def ccFlowStd (S : Matrix (Fin N) (Fin N) ℝ) (j : Fin M) : ℝ :=
  ProbabilityTheory.gaussianProjStd S (G.ccFlowDir j)

/-- Definitional expansion of `PowerGrid.ccFlowStd`. -/
theorem ccFlowStd_def (S : Matrix (Fin N) (Fin N) ℝ) (j : Fin M) :
    G.ccFlowStd S j = ProbabilityTheory.gaussianProjStd S (G.ccFlowDir j) := by rfl

/-- Evaluation formula for `PowerGrid.ccFlowStd`. -/
@[simp, grind =]
theorem ccFlowStd_apply (S : Matrix (Fin N) (Fin N) ℝ) (j : Fin M) :
    G.ccFlowStd S j = ProbabilityTheory.gaussianProjStd S (G.ccFlowDir j) := by rfl

/-- Effective deterministic flow bound `G.flowLimit j - G.ccFlowStd S j * Φ⁻¹(1 - εf)` on line `j`
under Gaussian forecast errors with covariance `S` and violation level `εf`. -/
noncomputable def ccEffectiveFlowLimit (S : Matrix (Fin N) (Fin N) ℝ) (εf : ℝ)
    (j : Fin M) : ℝ :=
  G.flowLimit j - G.ccFlowStd S j * (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εf)

/-- Definitional expansion of `PowerGrid.ccEffectiveFlowLimit`. -/
theorem ccEffectiveFlowLimit_def (S : Matrix (Fin N) (Fin N) ℝ) (εf : ℝ) (j : Fin M) :
    G.ccEffectiveFlowLimit S εf j =
      G.flowLimit j - G.ccFlowStd S j * (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εf) := by
  rfl

/-- Evaluation formula for `PowerGrid.ccEffectiveFlowLimit`. -/
@[simp, grind =]
theorem ccEffectiveFlowLimit_apply (S : Matrix (Fin N) (Fin N) ℝ) (εf : ℝ) (j : Fin M) :
    G.ccEffectiveFlowLimit S εf j =
      G.flowLimit j - G.ccFlowStd S j * (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εf) := by
  rfl

/-- Exact Euclidean inner-product decomposition of the affine generation recourse policy. -/
theorem recourseDispatch_eq_sub_inner (x : Fin N → ℝ) (ω : EuclideanSpace ℝ (Fin N))
    (i : Fin N) :
    G.recourseDispatch x ω i =
      x i + ⟪-(G.participation i) • oneEuclideanVec N, ω⟫ := by
  rw [recourseDispatch_apply, inner_smul_left, PiLp.inner_apply]
  simp only [oneEuclideanVec_apply, RCLike.inner_apply, conj_trivial]
  have hsum : (∑ k, ω.ofLp k) = ∑ k, ω k * 1 :=
    Finset.sum_congr rfl fun k _ ↦ (mul_one (ω k)).symm
  rw [hsum]
  ring

/-- Exact Euclidean inner-product decomposition of the realized DC line flow under affine generation
recourse. -/
theorem ccLineFlow_eq_add_inner (x lHat : Fin N → ℝ) (ω : EuclideanSpace ℝ (Fin N))
    (j : Fin M) :
    G.lineFlow (G.recourseDispatch x ω) (lHat - ω) j =
      G.lineFlow x lHat j + ⟪G.ccFlowDir j, ω⟫ := by
  simp only [lineFlow_apply, recourseDispatch_apply, Pi.sub_apply, PiLp.inner_apply,
    ccFlowDir_apply, RCLike.inner_apply, conj_trivial]
  have hsplit :
      ∑ i, G.ptdf i j * (x i - G.participation i * ∑ k, ω.ofLp k - (lHat i - ω.ofLp i)) =
        (∑ i, G.ptdf i j * (x i - lHat i)) + (∑ i, G.ptdf i j * ω i) -
          ∑ i, G.ptdf i j * G.participation i * ∑ k, ω.ofLp k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change G.ptdf i j * (x i - G.participation i * ∑ k, ω k - (lHat i - ω i)) =
      G.ptdf i j * (x i - lHat i) + G.ptdf i j * ω i -
        G.ptdf i j * G.participation i * ∑ k, ω k
    ring
  have hswap :
      (∑ i, G.ptdf i j * G.participation i * ∑ k, ω.ofLp k) =
        ∑ k, (∑ m, G.ptdf m j * G.participation m) * ω k := by
    calc
      (∑ i, G.ptdf i j * G.participation i * ∑ k, ω.ofLp k)
        = (∑ i, G.ptdf i j * G.participation i) * ∑ k, ω k := by
            rw [← Finset.sum_mul]
      _ = ∑ k, (∑ m, G.ptdf m j * G.participation m) * ω k := Finset.mul_sum _ _ _
  rw [hsplit, hswap, sub_eq_add_neg, add_assoc]
  congr 1
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma gaussianProjStd_neg_smul_one (S : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) :
    ProbabilityTheory.gaussianProjStd S (-α • oneEuclideanVec N) =
      |α| * G.totalMismatchStd S := by
  rw [ProbabilityTheory.gaussianProjStd_smul, abs_neg, totalMismatchStd_apply]

/-- **Exact Generation Chance-Constraint Reformulation**: under centered Gaussian forecast errors
with covariance `S`, the two-sided generation chance constraints at bus `i` hold with confidence
`1 - εx` if and only if `x i` lies within `[u i * genMin i + m, u i * genMax i - m]` where
`m = |G.participation i| * G.totalMismatchStd S * Φ⁻¹(1 - εx)`. -/
theorem ccGenChance_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosSemidef)
    (hω : ProbabilityTheory.HasLaw ω (ProbabilityTheory.multivariateGaussian 0 S) P)
    (u x : Fin N → ℝ) {εx : ℝ} (hεx : εx ∈ Set.Ioo 0 1) (i : Fin N) :
    (P.real {ω' | u i * G.genMin i ≤ G.recourseDispatch x (ω ω') i} ≥ 1 - εx ∧
      P.real {ω' | G.recourseDispatch x (ω ω') i ≤ u i * G.genMax i} ≥ 1 - εx) ↔
      (u i * G.genMin i +
        |G.participation i| * G.totalMismatchStd S *
          (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx) ≤ x i ∧
      x i ≤ u i * G.genMax i -
        |G.participation i| * G.totalMismatchStd S *
          (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx)) := by
  let q : EuclideanSpace ℝ (Fin N) := -(G.participation i) • oneEuclideanVec N
  have hdispatch : ∀ ω', G.recourseDispatch x (ω ω') i = x i + ⟪q, ω ω'⟫ :=
    fun ω' ↦ G.recourseDispatch_eq_sub_inner x (ω ω') i
  simp_rw [hdispatch]
  have hlo := ProbabilityTheory.prob_le_add_inner_iff_of_hasLaw hS hω q (x i)
    (u i * G.genMin i) hεx
  have hhi := ProbabilityTheory.prob_add_inner_le_iff_of_hasLaw hS hω q (x i)
    (u i * G.genMax i) hεx
  simp only [inner_zero_right, add_zero] at hlo hhi
  rw [hlo, hhi, G.gaussianProjStd_neg_smul_one S (G.participation i)]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩

/-- **Symmetric Reserve Chance-Constraint Reformulation**: for centered Gaussian forecast errors and
risk level `εx ∈ (0, 1/2]`, symmetric reserve adequacy `Pr(-r ≤ α_i Ω) ≥ 1 - εx` and
`Pr(α_i Ω ≤ r) ≥ 1 - εx` holds if and only if
`|G.participation i| * G.totalMismatchStd S * Φ⁻¹(1 - εx) ≤ r`. -/
theorem ccReserveChance_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosSemidef)
    (hω : ProbabilityTheory.HasLaw ω (ProbabilityTheory.multivariateGaussian 0 S) P)
    (r : ℝ) {εx : ℝ} (hεx : εx ∈ Set.Ioc 0 (1 / 2)) (i : Fin N) :
    (P.real {ω' | -r ≤ G.participation i * ∑ k, ω ω' k} ≥ 1 - εx ∧
      P.real {ω' | G.participation i * ∑ k, ω ω' k ≤ r} ≥ 1 - εx) ↔
      |G.participation i| * G.totalMismatchStd S *
        (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx) ≤ r := by
  let q : EuclideanSpace ℝ (Fin N) := (G.participation i) • oneEuclideanVec N
  have hinner : ∀ ω', G.participation i * ∑ k, ω ω' k = ⟪q, ω ω'⟫ := by
    intro ω'
    rw [inner_smul_left, PiLp.inner_apply]
    simp only [oneEuclideanVec_apply, RCLike.inner_apply, conj_trivial]
    have hsum : (∑ k, ω ω' k) = ∑ k, ω ω' k * 1 :=
      Finset.sum_congr rfl fun k _ ↦ (mul_one (ω ω' k)).symm
    rw [hsum]
  simp_rw [hinner]
  have hsymm := ProbabilityTheory.prob_symm_inner_le_iff_of_hasLaw hS hω q r hεx
  have hstd : ProbabilityTheory.gaussianProjStd S q =
      |G.participation i| * G.totalMismatchStd S := by
    rw [ProbabilityTheory.gaussianProjStd_smul, totalMismatchStd_apply]
  rwa [hstd] at hsymm

/-- **Auxiliary Reserve Variable Equivalence**: the generation chance constraints at bus `i` hold
if and only if there exists a reserve capacity `r : ℝ` satisfying
`u i * genMin i + r ≤ x i ≤ u i * genMax i - r` and
`|G.participation i| * G.totalMismatchStd S * Φ⁻¹(1 - εx) ≤ r`. -/
theorem ccReserve_iff_exists {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosSemidef)
    (hω : ProbabilityTheory.HasLaw ω (ProbabilityTheory.multivariateGaussian 0 S) P)
    (u x : Fin N → ℝ) {εx : ℝ} (hεx : εx ∈ Set.Ioo 0 1) (i : Fin N) :
    (P.real {ω' | u i * G.genMin i ≤ G.recourseDispatch x (ω ω') i} ≥ 1 - εx ∧
      P.real {ω' | G.recourseDispatch x (ω ω') i ≤ u i * G.genMax i} ≥ 1 - εx) ↔
      ∃ r : ℝ,
        u i * G.genMin i + r ≤ x i ∧
        x i ≤ u i * G.genMax i - r ∧
        |G.participation i| * G.totalMismatchStd S *
          (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx) ≤ r := by
  rw [G.ccGenChance_iff hS hω u x hεx i]
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨|G.participation i| * G.totalMismatchStd S *
      (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx), hlo, hhi, le_rfl⟩
  · rintro ⟨r, hlo, hhi, hr⟩
    exact ⟨by linarith, by linarith⟩

/-- **Reserve Chance-Constraint Formulation Equivalence**: for risk level `εx ∈ (0, 1/2]`, the
direct generation chance constraints are equivalent to the existence of a reserve variable `r : ℝ`
satisfying `u i * genMin i + r ≤ x i ≤ u i * genMax i - r` and symmetric reserve chance
constraints `Pr(-r ≤ α_i Ω) ≥ 1 - εx` and `Pr(α_i Ω ≤ r) ≥ 1 - εx`. -/
theorem ccReserveChance_iff_exists {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef)
    (hω : ProbabilityTheory.HasLaw ω (ProbabilityTheory.multivariateGaussian 0 S) P)
    (u x : Fin N → ℝ) {εx : ℝ} (hεx : εx ∈ Set.Ioc 0 (1 / 2)) (i : Fin N) :
    (P.real {ω' | u i * G.genMin i ≤ G.recourseDispatch x (ω ω') i} ≥ 1 - εx ∧
      P.real {ω' | G.recourseDispatch x (ω ω') i ≤ u i * G.genMax i} ≥ 1 - εx) ↔
      ∃ r : ℝ, u i * G.genMin i + r ≤ x i ∧ x i ≤ u i * G.genMax i - r ∧
        P.real {ω' | -r ≤ G.participation i * ∑ k, ω ω' k} ≥ 1 - εx ∧
        P.real {ω' | G.participation i * ∑ k, ω ω' k ≤ r} ≥ 1 - εx := by
  have hεx' : εx ∈ Set.Ioo (0 : ℝ) 1 := ⟨hεx.1, lt_of_le_of_lt hεx.2 (by norm_num)⟩
  rw [G.ccReserve_iff_exists hS hω u x hεx' i]
  exact exists_congr fun r ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    (G.ccReserveChance_iff hS hω r hεx i).symm

/-- **Nonnegative-Participation Reserve Equivalence**: when `0 ≤ G.participation i`, the reserve
lower bound simplifies to `G.participation i * G.totalMismatchStd S * Φ⁻¹(1 - εx) ≤ r`. -/
theorem ccReserve_iff_exists_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosSemidef)
    (hω : ProbabilityTheory.HasLaw ω (ProbabilityTheory.multivariateGaussian 0 S) P)
    (u x : Fin N → ℝ) {εx : ℝ} (hεx : εx ∈ Set.Ioo 0 1) (i : Fin N)
    (hα : 0 ≤ G.participation i) :
    (P.real {ω' | u i * G.genMin i ≤ G.recourseDispatch x (ω ω') i} ≥ 1 - εx ∧
      P.real {ω' | G.recourseDispatch x (ω ω') i ≤ u i * G.genMax i} ≥ 1 - εx) ↔
      ∃ r : ℝ,
        u i * G.genMin i + r ≤ x i ∧
        x i ≤ u i * G.genMax i - r ∧
        G.participation i * G.totalMismatchStd S *
          (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx) ≤ r := by
  rw [G.ccReserve_iff_exists hS hω u x hεx i, abs_of_nonneg hα]

/-- **Exact Transmission Line Chance-Constraint Reformulation**: under centered Gaussian forecast
errors with covariance `S` and violation level `εf ∈ (0, 1)`, the two-sided line flow chance
constraints on line `j` hold if and only if
`|G.lineFlow x lHat j| ≤ G.ccEffectiveFlowLimit S εf j`. -/
theorem ccFlowChance_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosSemidef)
    (hω : ProbabilityTheory.HasLaw ω (ProbabilityTheory.multivariateGaussian 0 S) P)
    (x lHat : Fin N → ℝ) {εf : ℝ} (hεf : εf ∈ Set.Ioo 0 1) (j : Fin M) :
    (P.real {ω' | -G.flowLimit j ≤
        G.lineFlow (G.recourseDispatch x (ω ω')) (lHat - ω ω') j} ≥ 1 - εf ∧
      P.real {ω' |
        G.lineFlow (G.recourseDispatch x (ω ω')) (lHat - ω ω') j ≤
        G.flowLimit j} ≥ 1 - εf) ↔
      |G.lineFlow x lHat j| ≤ G.ccEffectiveFlowLimit S εf j := by
  have hflow : ∀ ω',
      G.lineFlow (G.recourseDispatch x (ω ω')) (lHat - ω ω') j =
        G.lineFlow x lHat j + ⟪G.ccFlowDir j, ω ω'⟫ :=
    fun ω' ↦ G.ccLineFlow_eq_add_inner x lHat (ω ω') j
  simp_rw [hflow]
  have hlo := ProbabilityTheory.prob_le_add_inner_iff_of_hasLaw hS hω (G.ccFlowDir j)
    (G.lineFlow x lHat j) (-G.flowLimit j) hεf
  have hhi := ProbabilityTheory.prob_add_inner_le_iff_of_hasLaw hS hω (G.ccFlowDir j)
    (G.lineFlow x lHat j) (G.flowLimit j) hεf
  simp only [inner_zero_right, add_zero] at hlo hhi
  rw [hlo, hhi, ← ccFlowStd_apply, abs_le, ccEffectiveFlowLimit_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Base feasible set for chance-constrained UC (excluding line flow chance constraints). -/
def ccBaseFeasible {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Ω → EuclideanSpace ℝ (Fin N)) (lHat : Fin N → ℝ) (εx : ℝ) :
    Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  {ux | (∀ i, ux.1 i = 0 ∨ ux.1 i = 1) ∧
    (∀ i, P.real {ω' | ux.1 i * G.genMin i ≤ G.recourseDispatch ux.2 (ω ω') i} ≥ 1 - εx ∧
      P.real {ω' | G.recourseDispatch ux.2 (ω ω') i ≤ ux.1 i * G.genMax i} ≥ 1 - εx) ∧
    (∀ ω', ∑ i, G.recourseDispatch ux.2 (ω ω') i - ∑ i, (lHat i - ω ω' i) = 0)}

/-- Definitional expansion of `PowerGrid.ccBaseFeasible`. -/
theorem ccBaseFeasible_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Ω → EuclideanSpace ℝ (Fin N)) (lHat : Fin N → ℝ) (εx : ℝ) :
    G.ccBaseFeasible P ω lHat εx = {ux | (∀ i, ux.1 i = 0 ∨ ux.1 i = 1) ∧
      (∀ i, P.real {ω' | ux.1 i * G.genMin i ≤ G.recourseDispatch ux.2 (ω ω') i} ≥ 1 - εx ∧
        P.real {ω' | G.recourseDispatch ux.2 (ω ω') i ≤ ux.1 i * G.genMax i} ≥ 1 - εx) ∧
      (∀ ω', ∑ i, G.recourseDispatch ux.2 (ω ω') i - ∑ i, (lHat i - ω ω' i) = 0)} := by rfl

/-- Membership characterization for `PowerGrid.ccBaseFeasible`. -/
@[simp, grind =]
theorem mem_ccBaseFeasible_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {lHat : Fin N → ℝ} {εx : ℝ}
    {ux : (Fin N → ℝ) × (Fin N → ℝ)} :
    ux ∈ G.ccBaseFeasible P ω lHat εx ↔ (∀ i, ux.1 i = 0 ∨ ux.1 i = 1) ∧
      (∀ i, P.real {ω' | ux.1 i * G.genMin i ≤ G.recourseDispatch ux.2 (ω ω') i} ≥ 1 - εx ∧
        P.real {ω' | G.recourseDispatch ux.2 (ω ω') i ≤ ux.1 i * G.genMax i} ≥ 1 - εx) ∧
      (∀ ω', ∑ i, G.recourseDispatch ux.2 (ω ω') i - ∑ i, (lHat i - ω ω' i) = 0) := by rfl

/-- Reduced feasible set for chance-constrained UC enforcing line flow chance constraints on `S`. -/
def ccReducedFeasible {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Ω → EuclideanSpace ℝ (Fin N)) (lHat : Fin N → ℝ) (εx εf : ℝ)
    (S : Finset (Fin M)) : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  {ux ∈ G.ccBaseFeasible P ω lHat εx | ∀ j ∈ S,
    P.real {ω' | -G.flowLimit j ≤
      G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j} ≥ 1 - εf ∧
    P.real {ω' | G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j ≤
      G.flowLimit j} ≥ 1 - εf}

/-- Definitional expansion of `PowerGrid.ccReducedFeasible`. -/
theorem ccReducedFeasible_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Ω → EuclideanSpace ℝ (Fin N)) (lHat : Fin N → ℝ) (εx εf : ℝ) (S : Finset (Fin M)) :
    G.ccReducedFeasible P ω lHat εx εf S = {ux ∈ G.ccBaseFeasible P ω lHat εx | ∀ j ∈ S,
      P.real {ω' | -G.flowLimit j ≤
        G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j} ≥ 1 - εf ∧
      P.real {ω' | G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j ≤
        G.flowLimit j} ≥ 1 - εf} := by rfl

/-- Definitional membership characterization for `PowerGrid.ccReducedFeasible`. -/
@[simp, grind =]
theorem mem_ccReducedFeasible_def_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {lHat : Fin N → ℝ} {εx εf : ℝ}
    {S : Finset (Fin M)} {ux : (Fin N → ℝ) × (Fin N → ℝ)} :
    ux ∈ G.ccReducedFeasible P ω lHat εx εf S ↔
      ux ∈ G.ccBaseFeasible P ω lHat εx ∧ ∀ j ∈ S,
        P.real {ω' | -G.flowLimit j ≤
          G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j} ≥ 1 - εf ∧
        P.real {ω' | G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j ≤
          G.flowLimit j} ≥ 1 - εf := by rfl

/-- Enlarging the retained line set shrinks `PowerGrid.ccReducedFeasible`. -/
theorem ccReducedFeasible_antitone {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Ω → EuclideanSpace ℝ (Fin N)) (lHat : Fin N → ℝ) (εx εf : ℝ) :
    Antitone (G.ccReducedFeasible P ω lHat εx εf) :=
  fun _ _ hsub _ hux ↦ ⟨hux.1, fun j hj ↦ hux.2 j (hsub hj)⟩

/-- Full feasible set for chance-constrained UC retaining all transmission lines. -/
def ccFeasible {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Ω → EuclideanSpace ℝ (Fin N)) (lHat : Fin N → ℝ) (εx εf : ℝ) :
    Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  G.ccReducedFeasible P ω lHat εx εf Finset.univ

/-- Definitional expansion of `PowerGrid.ccFeasible`. -/
theorem ccFeasible_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Ω → EuclideanSpace ℝ (Fin N)) (lHat : Fin N → ℝ) (εx εf : ℝ) :
    G.ccFeasible P ω lHat εx εf = G.ccReducedFeasible P ω lHat εx εf Finset.univ := by rfl

/-- Membership characterization for `PowerGrid.ccFeasible`. -/
@[simp, grind =]
theorem mem_ccFeasible_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {lHat : Fin N → ℝ} {εx εf : ℝ}
    {ux : (Fin N → ℝ) × (Fin N → ℝ)} :
    ux ∈ G.ccFeasible P ω lHat εx εf ↔ ux ∈ G.ccBaseFeasible P ω lHat εx ∧ ∀ j,
      P.real {ω' | -G.flowLimit j ≤
        G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j} ≥ 1 - εf ∧
      P.real {ω' | G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j ≤
        G.flowLimit j} ≥ 1 - εf := by simp [ccFeasible_def]

/-- Expected linear generation cost `∑ i, E[c_i x_i(ω)]` in chance-constrained UC. -/
noncomputable def ccExpectedCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Ω → EuclideanSpace ℝ (Fin N)) (x : Fin N → ℝ) : ℝ :=
  ∑ i, ∫ ω', G.cost i * G.recourseDispatch x (ω ω') i ∂P

/-- Definitional expansion of `PowerGrid.ccExpectedCost`. -/
theorem ccExpectedCost_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Ω → EuclideanSpace ℝ (Fin N)) (x : Fin N → ℝ) :
    G.ccExpectedCost P ω x = ∑ i, ∫ ω', G.cost i * G.recourseDispatch x (ω ω') i ∂P := by rfl

/-- Predicate asserting that `ux` minimizes `ccExpectedCost` over `ccFeasible`. -/
def IsCCOptimal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Ω → EuclideanSpace ℝ (Fin N)) (lHat : Fin N → ℝ) (εx εf : ℝ)
    (ux : (Fin N → ℝ) × (Fin N → ℝ)) : Prop :=
  ux ∈ G.ccFeasible P ω lHat εx εf ∧
    ∀ ux' ∈ G.ccFeasible P ω lHat εx εf, G.ccExpectedCost P ω ux.2 ≤ G.ccExpectedCost P ω ux'.2

/-- Definitional expansion of `PowerGrid.IsCCOptimal`. -/
theorem IsCCOptimal_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Ω → EuclideanSpace ℝ (Fin N)) (lHat : Fin N → ℝ) (εx εf : ℝ)
    (ux : (Fin N → ℝ) × (Fin N → ℝ)) :
    G.IsCCOptimal P ω lHat εx εf ux ↔ ux ∈ G.ccFeasible P ω lHat εx εf ∧
      ∀ ux' ∈ G.ccFeasible P ω lHat εx εf,
        G.ccExpectedCost P ω ux.2 ≤ G.ccExpectedCost P ω ux'.2 := by rfl

/-- Optimal objective value of chance-constrained UC. -/
noncomputable def ccOptVal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Ω → EuclideanSpace ℝ (Fin N)) (lHat : Fin N → ℝ) (εx εf : ℝ) : ℝ :=
  sInf ((fun ux ↦ G.ccExpectedCost P ω ux.2) '' G.ccFeasible P ω lHat εx εf)

/-- Definitional expansion of `PowerGrid.ccOptVal`. -/
theorem ccOptVal_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Ω → EuclideanSpace ℝ (Fin N)) (lHat : Fin N → ℝ) (εx εf : ℝ) :
    G.ccOptVal P ω lHat εx εf =
      sInf ((fun ux ↦ G.ccExpectedCost P ω ux.2) '' G.ccFeasible P ω lHat εx εf) := by rfl

/-- Under centered Gaussian forecast errors, the expected generation cost equals the nominal
linear generation cost `∑ i, G.cost i * x i`. -/
theorem ccExpectedCost_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosSemidef)
    (hω : ProbabilityTheory.HasLaw ω (ProbabilityTheory.multivariateGaussian 0 S) P)
    (x : Fin N → ℝ) :
    G.ccExpectedCost P ω x = ∑ i, G.cost i * x i := by
  rw [ccExpectedCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let q : EuclideanSpace ℝ (Fin N) := -(G.participation i) • oneEuclideanVec N
  have hrew : (fun ω' ↦ G.cost i * G.recourseDispatch x (ω ω') i) =
      fun ω' ↦ G.cost i * x i + G.cost i * ⟪q, ω ω'⟫ := by
    funext ω'
    rw [G.recourseDispatch_eq_sub_inner x (ω ω') i, mul_add]
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin N) ↦ ⟪q, y⟫) := by fun_prop
  have hmap : P.map (fun ω' ↦ ⟪q, ω ω'⟫) =
      ProbabilityTheory.gaussianReal 0 (⟪q, S.toEuclideanLin q⟫).toNNReal := by
    change P.map ((fun y : EuclideanSpace ℝ (Fin N) ↦ ⟪q, y⟫) ∘ ω) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hω.aemeasurable, hω.map_eq]
    simpa only [inner_zero_right] using
      TauCeti.Probability.map_inner_multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) q hS
  have hae : AEMeasurable (fun ω' ↦ ⟪q, ω ω'⟫) P :=
    hmeas.aemeasurable.comp_aemeasurable hω.aemeasurable
  have hint_proj : Integrable (fun ω' ↦ ⟪q, ω ω'⟫) P := by
    have hid : Integrable id (P.map fun ω' ↦ ⟪q, ω ω'⟫) := by
      rw [hmap]
      exact ProbabilityTheory.IsGaussian.integrable_id
    exact (integrable_map_measure aestronglyMeasurable_id hae).mp hid
  have hint_val : ∫ ω', ⟪q, ω ω'⟫ ∂P = 0 := by
    calc
      ∫ ω', ⟪q, ω ω'⟫ ∂P = ∫ z : ℝ, z ∂(P.map fun ω' ↦ ⟪q, ω ω'⟫) :=
        (integral_map hae aestronglyMeasurable_id).symm
      _ = ∫ z : ℝ, z ∂ProbabilityTheory.gaussianReal 0 (⟪q, S.toEuclideanLin q⟫).toNNReal := by
        rw [hmap]
      _ = 0 := ProbabilityTheory.integral_id_gaussianReal
  have hprob : IsProbabilityMeasure P := hω.isProbabilityMeasure
  rw [hrew, integral_add (integrable_const _) (hint_proj.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, hint_val, mul_zero, add_zero]

/-- **Deterministic Reformulation of Chance-Constrained UC Feasibility**: when participation factors
sum to one and forecast errors follow `N(0, S_cov)` with risk levels `εx, εf ∈ (0, 1)`, membership
in `ccReducedFeasible` is equivalent to binary commitments, reserve-tightened generation bounds,
nominal power balance, and effective deterministic line bounds
`|G.lineFlow ux.2 lHat j| ≤ G.ccEffectiveFlowLimit S_cov εf j`. -/
theorem mem_ccReducedFeasible_iff {Ω : Type*} [MeasurableSpace Ω]
    (hsum : ∑ i, G.participation i = 1) {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {S_cov : Matrix (Fin N) (Fin N) ℝ}
    (hS : S_cov.PosSemidef)
    (hω : ProbabilityTheory.HasLaw ω (ProbabilityTheory.multivariateGaussian 0 S_cov) P)
    (lHat : Fin N → ℝ) {εx εf : ℝ} (hεx : εx ∈ Set.Ioo 0 1) (hεf : εf ∈ Set.Ioo 0 1)
    (S : Finset (Fin M)) (ux : (Fin N → ℝ) × (Fin N → ℝ)) :
    ux ∈ G.ccReducedFeasible P ω lHat εx εf S ↔
      (∀ i, ux.1 i = 0 ∨ ux.1 i = 1) ∧
      (∀ i,
        ux.1 i * G.genMin i +
          |G.participation i| * G.totalMismatchStd S_cov *
            (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx) ≤ ux.2 i ∧
        ux.2 i ≤
          ux.1 i * G.genMax i -
            |G.participation i| * G.totalMismatchStd S_cov *
              (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx)) ∧
      (∑ i, ux.2 i - ∑ i, lHat i = 0) ∧
      (∀ j ∈ S, |G.lineFlow ux.2 lHat j| ≤ G.ccEffectiveFlowLimit S_cov εf j) := by
  rw [mem_ccReducedFeasible_def_iff, mem_ccBaseFeasible_iff]
  have hgen := fun i ↦ G.ccGenChance_iff hS hω ux.1 ux.2 hεx i
  have hline := fun j ↦ G.ccFlowChance_iff hS hω ux.2 lHat hεf j
  have hbal :
      (∀ ω', ∑ i, G.recourseDispatch ux.2 (ω ω') i - ∑ i, (lHat i - ω ω' i) = 0) ↔
        ∑ i, ux.2 i - ∑ i, lHat i = 0 := by
    have hprob : IsProbabilityMeasure P := hω.isProbabilityMeasure
    have hne : Nonempty Ω := by
      by_contra hnot
      have hempty : (Set.univ : Set Ω) = ∅ := Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hnot)
      have h1 : P Set.univ = 1 := measure_univ
      rw [hempty, measure_empty] at h1
      exact zero_ne_one h1
    obtain ⟨ω₀⟩ := hne
    exact ⟨fun h ↦ (G.recourse_balance_eq hsum ux.2 lHat (ω ω₀)).symm.trans (h ω₀),
      fun h ω' ↦ (G.recourse_balance_eq hsum ux.2 lHat (ω ω')).trans h⟩
  simp_rw [hgen, hline, hbal]
  tauto

/-- Deterministic reformulation of full chance-constrained UC feasibility `ccFeasible`. -/
theorem mem_ccFeasible_det_iff {Ω : Type*} [MeasurableSpace Ω]
    (hsum : ∑ i, G.participation i = 1) {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {S_cov : Matrix (Fin N) (Fin N) ℝ}
    (hS : S_cov.PosSemidef)
    (hω : ProbabilityTheory.HasLaw ω (ProbabilityTheory.multivariateGaussian 0 S_cov) P)
    (lHat : Fin N → ℝ) {εx εf : ℝ} (hεx : εx ∈ Set.Ioo 0 1) (hεf : εf ∈ Set.Ioo 0 1)
    (ux : (Fin N → ℝ) × (Fin N → ℝ)) :
    ux ∈ G.ccFeasible P ω lHat εx εf ↔
      (∀ i, ux.1 i = 0 ∨ ux.1 i = 1) ∧
      (∀ i,
        ux.1 i * G.genMin i +
          |G.participation i| * G.totalMismatchStd S_cov *
            (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx) ≤ ux.2 i ∧
        ux.2 i ≤
          ux.1 i * G.genMax i -
            |G.participation i| * G.totalMismatchStd S_cov *
              (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx)) ∧
      (∑ i, ux.2 i - ∑ i, lHat i = 0) ∧
      (∀ j, |G.lineFlow ux.2 lHat j| ≤ G.ccEffectiveFlowLimit S_cov εf j) := by
  simpa only [ccFeasible_def, Finset.mem_univ, forall_true_left] using
    G.mem_ccReducedFeasible_iff hsum hS hω lHat hεx hεf Finset.univ ux

/-- Under centered Gaussian forecast errors, the expected generation cost over `ccFeasible` is
bounded below, guarding `ccOptVal` against `sInf` fallback defaults. -/
theorem bddBelow_ccExpectedCost_feasible {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : Ω → EuclideanSpace ℝ (Fin N)}
    {S_cov : Matrix (Fin N) (Fin N) ℝ} (hS : S_cov.PosSemidef)
    (hω : ProbabilityTheory.HasLaw ω (ProbabilityTheory.multivariateGaussian 0 S_cov) P)
    (lHat : Fin N → ℝ) {εx : ℝ} (hεx : εx ∈ Set.Ioo 0 1) (εf : ℝ) :
    BddBelow ((fun ux ↦ G.ccExpectedCost P ω ux.2) '' G.ccFeasible P ω lHat εx εf) := by
  let margin : Fin N → ℝ := fun i ↦
    |G.participation i| * G.totalMismatchStd S_cov *
      (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx)
  refine ⟨∑ i : Fin N,
    min (min (G.cost i * margin i) (G.cost i * (-margin i)))
      (min (G.cost i * (G.genMin i + margin i)) (G.cost i * (G.genMax i - margin i))), ?_⟩
  rintro _ ⟨ux, hux, rfl⟩
  dsimp only
  rw [G.ccExpectedCost_eq hS hω]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hgen := (G.ccGenChance_iff hS hω ux.1 ux.2 hεx i).mp (hux.1.2.1 i)
  change ux.1 i * G.genMin i + margin i ≤ ux.2 i ∧
    ux.2 i ≤ ux.1 i * G.genMax i - margin i at hgen
  rcases hux.1.1 i with hu | hu
  · have hgen' : margin i ≤ ux.2 i ∧ ux.2 i ≤ -margin i := by
      simpa [hu] using hgen
    exact le_trans (min_le_left _ _) (interval_cost_lower_bound (G.cost i) (margin i)
      (-margin i) (ux.2 i) hgen')
  · have hgen' : G.genMin i + margin i ≤ ux.2 i ∧ ux.2 i ≤ G.genMax i - margin i := by
      simpa [hu] using hgen
    exact le_trans (min_le_right _ _) (interval_cost_lower_bound (G.cost i)
      (G.genMin i + margin i) (G.genMax i - margin i) (ux.2 i) hgen')

/-- Every optimal chance-constrained UC schedule achieves `ccOptVal`. -/
theorem IsCCOptimal.ccExpectedCost_eq_ccOptVal {Ω : Type*} [MeasurableSpace Ω]
    {G : PowerGrid N M} {P : Measure Ω} {ω : Ω → EuclideanSpace ℝ (Fin N)}
    {S_cov : Matrix (Fin N) (Fin N) ℝ} (hS : S_cov.PosSemidef)
    (hω : ProbabilityTheory.HasLaw ω (ProbabilityTheory.multivariateGaussian 0 S_cov) P)
    {lHat : Fin N → ℝ} {εx εf : ℝ} (hεx : εx ∈ Set.Ioo 0 1)
    {ux : (Fin N → ℝ) × (Fin N → ℝ)}
    (hopt : G.IsCCOptimal P ω lHat εx εf ux) :
    G.ccExpectedCost P ω ux.2 = G.ccOptVal P ω lHat εx εf :=
  sInf_image_eq_of_isMin (G.bddBelow_ccExpectedCost_feasible hS hω lHat hεx εf) hopt.1 hopt.2

end PowerGrid

end ChanceConstrainedUC

/-! ### Section 5: Two-Bus Benchmark Network and Joint Non-Vacuity Witnesses -/

section TwoBusBenchmark

/-- Two-bus, one-line benchmark power grid from Figure 1 (`c = [5, 2]`, `xMax = [8, 8]`,
`fMax = 3`, `α = [1/2, 1/2]`). -/
@[expose] noncomputable def twoBusGrid : PowerGrid 2 1 where
  cost := ![5, 2]
  genMin := ![0, 0]
  genMax := ![8, 8]
  ptdf := Matrix.of ![![1], ![0]]
  flowLimit := ![3]
  participation := ![1 / 2, 1 / 2]

private lemma twoBusGrid_cost : twoBusGrid.cost = ![5, 2] := rfl
private lemma twoBusGrid_genMin : twoBusGrid.genMin = ![0, 0] := rfl
private lemma twoBusGrid_genMax : twoBusGrid.genMax = ![8, 8] := rfl
private lemma twoBusGrid_ptdf : twoBusGrid.ptdf = Matrix.of ![![1], ![0]] := rfl
private lemma twoBusGrid_flowLimit : twoBusGrid.flowLimit = ![3] := rfl
private lemma twoBusGrid_participation : twoBusGrid.participation = ![1 / 2, 1 / 2] := rfl

/-- `twoBusGrid` satisfies all physical `IsPowerGrid` invariants. -/
instance : IsPowerGrid twoBusGrid where
  genMin_le_genMax i := by
    rw [twoBusGrid_genMin, twoBusGrid_genMax]
    fin_cases i <;> norm_num
  flowLimit_nonneg j := by
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [twoBusGrid_flowLimit]
    norm_num
  sum_participation := by
    rw [twoBusGrid_participation]
    norm_num [Fin.sum_univ_two]

/-- Nominal forecasted net demand vector `![5, 5]` on the two-bus network. -/
@[expose] def twoBusForecast : Fin 2 → ℝ := ![5, 5]

/-- Box uncertainty lower scaling vector `![2 / 5, 2 / 5]` yielding lower load bound `2`. -/
@[expose] noncomputable def twoBusBetaLo : Fin 2 → ℝ := ![2 / 5, 2 / 5]

/-- Box uncertainty upper scaling vector `![8 / 5, 8 / 5]` yielding upper load bound `8`. -/
@[expose] noncomputable def twoBusBetaHi : Fin 2 → ℝ := ![8 / 5, 8 / 5]

/-- **Deterministic Two-Bus Benchmark Witness**: on `twoBusGrid` with forecasted net demand
`![5, 5]`, commitment `![1, 1]` and dispatch `![2, 8]` is globally optimal for single-step
deterministic UC with total cost `26`, and fails power balance at realized net demand `![2, 2]`. -/
theorem twoBus_detOptimal_witness :
    twoBusGrid.IsSingleStepDetOptimal twoBusForecast (![1, 1], ![2, 8]) ∧
      twoBusGrid.singleStepDetCost ![2, 8] = 26 ∧
      ∑ i, (![2, 8] : Fin 2 → ℝ) i - ∑ i, (![2, 2] : Fin 2 → ℝ) i ≠ 0 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [PowerGrid.mem_singleStepDetFeasible_iff, PowerGrid.mem_singleStepDetBaseFeasible_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ ?_, ?_⟩, fun j ↦ ?_⟩
    · rw [twoBusGrid_genMin, twoBusGrid_genMax]
      fin_cases i <;> norm_num
    · norm_num [twoBusForecast, Fin.sum_univ_two]
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      norm_num [PowerGrid.lineFlow_apply, twoBusGrid_ptdf, twoBusGrid_flowLimit, twoBusForecast,
        Fin.sum_univ_two]
  · intro ux' hux'
    rw [PowerGrid.mem_singleStepDetFeasible_iff,
      PowerGrid.mem_singleStepDetBaseFeasible_iff] at hux'
    rcases hux' with ⟨⟨_, _, hbal⟩, hflow⟩
    have hflow0 := (hflow 0).1
    simp only [PowerGrid.lineFlow_apply, twoBusGrid_ptdf, twoBusGrid_flowLimit, twoBusForecast,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hbal hflow0
    have hcost1 : twoBusGrid.singleStepDetCost ux'.2 = 5 * ux'.2 0 + 2 * ux'.2 1 := by
      simp [PowerGrid.singleStepDetCost_apply, twoBusGrid_cost, Fin.sum_univ_two]
    have hcost2 : twoBusGrid.singleStepDetCost (![1, 1], ![2, 8]).2 = 26 := by
      norm_num [PowerGrid.singleStepDetCost_apply, twoBusGrid_cost, Fin.sum_univ_two]
    rw [hcost1, hcost2]
    linarith
  · norm_num [PowerGrid.singleStepDetCost_apply, twoBusGrid_cost, Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]

/-- **Robust Two-Bus Benchmark Witness**: jointly inhabits `IsPowerGrid twoBusGrid`, convexity and
zero-membership of the box uncertainty set `[2, 8]²`, and robust feasibility of `(![1, 1], ![5, 5])`
across all net-demand realizations in `[2, 8]²`. -/
theorem twoBus_robustFeasible_witness :
    IsPowerGrid twoBusGrid ∧
      Convex ℝ (boxUncertaintySet twoBusBetaLo twoBusBetaHi twoBusForecast) ∧
      (0 : Fin 2 → ℝ) ∈ boxUncertaintySet twoBusBetaLo twoBusBetaHi twoBusForecast ∧
      (![1, 1], ![5, 5]) ∈
        twoBusGrid.robustFeasible twoBusBetaLo twoBusBetaHi twoBusForecast := by
  refine ⟨inferInstance, convex_boxUncertaintySet twoBusBetaLo twoBusBetaHi twoBusForecast, ?_, ?_⟩
  · rw [zero_mem_boxUncertaintySet_iff]
    intro i
    fin_cases i <;> norm_num [twoBusBetaLo, twoBusBetaHi, twoBusForecast]
  · rw [PowerGrid.mem_robustFeasible_iff, PowerGrid.mem_robustBaseFeasible_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> simp, fun ω hω ↦ ⟨?_, ?_⟩⟩, fun ω hω j ↦ ?_⟩
    · have h0 := hω 0
      have h1 := hω 1
      simp only [twoBusBetaLo, twoBusBetaHi, twoBusForecast, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      norm_num at h0 h1
      rw [twoBusGrid_genMin, twoBusGrid_genMax, Fin.forall_fin_two]
      simp only [PowerGrid.recourseDispatch_apply, twoBusGrid_participation, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rw [twoBusGrid.recourse_balance_eq (IsPowerGrid.sum_participation (G := twoBusGrid))
        ![5, 5] twoBusForecast ω]
      norm_num [twoBusForecast, Fin.sum_univ_two]
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      have h0 := hω 0
      have h1 := hω 1
      simp only [twoBusBetaLo, twoBusBetaHi, twoBusForecast, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      norm_num at h0 h1
      have hlim : twoBusGrid.flowLimit 0 = 3 := rfl
      rw [hlim]
      simp only [PowerGrid.lineFlow_apply, PowerGrid.recourseDispatch_apply, Pi.sub_apply,
        twoBusGrid_ptdf, twoBusGrid_participation, twoBusForecast, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith, by linarith⟩

/-- **Chance-Constrained Two-Bus Benchmark Witness**: for standard normal forecast errors
`N(0, I₂)` and confidence level `1 - ε = Φ(1)`, computes `totalMismatchStd = √2` and
`ccFlowStd = √2 / 2`, and proves `(![1, 1], ![3, 7])` is chance-constrained feasible. -/
theorem twoBus_ccFeasible_witness :
    let ε : ℝ := 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1
    twoBusGrid.totalMismatchStd 1 = √2 ∧
      twoBusGrid.ccFlowStd 1 0 = √2 / 2 ∧
      (![1, 1], ![3, 7]) ∈
        twoBusGrid.ccFeasible (ProbabilityTheory.multivariateGaussian 0 1)
          id twoBusForecast ε ε := by
  intro ε
  have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := Matrix.PosSemidef.one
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
  have hmismatch : twoBusGrid.totalMismatchStd 1 = √2 := by
    rw [twoBusGrid.totalMismatchStd_apply, ProbabilityTheory.gaussianProjStd_apply,
      ProbabilityTheory.gaussianProjVar_eq_sum]
    simp only [oneEuclideanVec_apply, Fin.sum_univ_two, Matrix.one_apply]
    norm_num
  have hflowstd : twoBusGrid.ccFlowStd 1 0 = √2 / 2 := by
    rw [twoBusGrid.ccFlowStd_apply, ProbabilityTheory.gaussianProjStd_apply,
      ProbabilityTheory.gaussianProjVar_eq_sum]
    have hvar :
        (∑ i : Fin 2, ∑ k : Fin 2,
          twoBusGrid.ccFlowDir 0 i * (1 : Matrix (Fin 2) (Fin 2) ℝ) i k *
            twoBusGrid.ccFlowDir 0 k) = 1 / 2 := by
      simp only [PowerGrid.ccFlowDir_apply, twoBusGrid_ptdf, twoBusGrid_participation,
        Fin.sum_univ_two, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    rw [hvar, Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp
    norm_num
  refine ⟨hmismatch, hflowstd, ?_⟩
  rw [twoBusGrid.mem_ccFeasible_det_iff
    (IsPowerGrid.sum_participation (G := twoBusGrid)) hS
    (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.multivariateGaussian 0 1))
    twoBusForecast hε hε (![1, 1], ![3, 7])]
  have hsqrt2 : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨fun i ↦ by fin_cases i <;> simp, ?_, ?_, fun j ↦ ?_⟩
  · rw [hmismatch, hq, twoBusGrid_genMin, twoBusGrid_genMax, twoBusGrid_participation,
      Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · norm_num [twoBusForecast, Fin.sum_univ_two]
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [twoBusGrid.ccEffectiveFlowLimit_apply, hflowstd, hq]
    have hflowval : twoBusGrid.lineFlow ![3, 7] twoBusForecast 0 = -2 := by
      simp only [PowerGrid.lineFlow_apply, twoBusGrid_ptdf, twoBusForecast, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hlimval : twoBusGrid.flowLimit 0 = 3 := by simp [twoBusGrid_flowLimit]
    rw [hflowval, hlimval, abs_neg, abs_of_pos (by norm_num)]
    linarith

end TwoBusBenchmark

end Papers.arxiv_2408_05185
