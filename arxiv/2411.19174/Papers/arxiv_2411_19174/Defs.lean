module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerstin Schneider, Helene Krieg,
   Dimitri Nowak, and Karl-Heinz Küfer, "An Adaptive Three-Stage Algorithm For Solving
   Adjustable Min-Max-Regret Problems", arXiv:2411.19174 (v1),
   https://arxiv.org/abs/2411.19174.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Order.Compact

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Adjustable Min-Max-Regret Problems: Core Definitions and Structure

Core mathematical objects for the adjustable min-max-regret robust optimization problem with an
affine linear decision rule, adapted from Section 2 and Section 3 of Kerstin Schneider, Helene
Krieg, Dimitri Nowak, and Karl-Heinz Küfer, *An Adaptive Three-Stage Algorithm For Solving
Adjustable Min-Max-Regret Problems* (`arXiv:2411.19174v1`).

## Mathematical content

- **Interval-shaped uncertainty sets**: coordinate boxes `intervalUncertaintySet uMin uMax`
  `[uMin, uMax] ⊆ EuclideanSpace ℝ (Fin n_u)`, their extremal scenario set
  `extremalScenarios uMin uMax`, compactness, convexity, finite cardinality `≤ 2 ^ n_u`, and exact
  identification with `Set.extremePoints ℝ (intervalUncertaintySet uMin uMax)`.
- **Affine linear decision rules**: parameters `AffineDecisionRule n_x n_u` consisting of
  `(π⁰, Π) ∈ ℝ^{n_x} × ℝ^{n_x × n_u}`, evaluation `eval π u = π⁰ + Π u`, induced
  linearized constraint matrix `constraintMatrix A u` satisfying
  `constraintMatrix A u *ᵥ (toVec π).ofLp = A *ᵥ (eval π u).ofLp`, bounded-adjustment compact
  parameter space `canonicalXPi N`, and continuity of `eval` and the reformulated objective
  `objectiveInPi`.
- **Uncertain optimization problem & min-max-regret formulation**: `AdjustableMinMaxRegretProblem`
  bundling `X`, `f`, `A`, affine right-hand side `b(u) = b₀ + B u`, box bounds `uMin, uMax`, and
  parameter set `XPi`; lower-level feasible set mapping `lowerLevelFeasible`, optimal value
  mapping `optimalValue`, scenario regret `regret`, worst-case regret `maxRegret` /
  `discretizedMaxRegret`, semi-infinite and discretized feasible sets `feasibleSet` /
  `discretizedFeasibleSet`, and global/discretized optimal regret values.
- **Three-stage algorithm criteria and execution trace**: `maxConstraintViolation`,
  `SatisfiesFeasibilityCriterion`, `SatisfiesEpsTerminationCriterion`, `IsThreeStageTrace`, and
  `IsSolutionOfOrder` (order `p ∈ {1, 2}` local growth condition).

## Main declarations

- `Papers.arxiv_2411_19174.intervalUncertaintySet`
- `Papers.arxiv_2411_19174.extremalScenarios`
- `Papers.arxiv_2411_19174.extremalScenarios_eq_extremePoints`
- `Papers.arxiv_2411_19174.AffineDecisionRule`
- `Papers.arxiv_2411_19174.AdjustableMinMaxRegretProblem`
- `Papers.arxiv_2411_19174.AdjustableMinMaxRegretProblem.lowerLevelFeasible`
- `Papers.arxiv_2411_19174.AdjustableMinMaxRegretProblem.optimalValue`
- `Papers.arxiv_2411_19174.AdjustableMinMaxRegretProblem.regret`
- `Papers.arxiv_2411_19174.AdjustableMinMaxRegretProblem.maxRegret`
- `Papers.arxiv_2411_19174.AdjustableMinMaxRegretProblem.discretizedMaxRegret`
- `Papers.arxiv_2411_19174.AdjustableMinMaxRegretProblem.SatisfiesFeasibilityCriterion`
- `Papers.arxiv_2411_19174.AdjustableMinMaxRegretProblem.IsThreeStageTrace`
- `Papers.arxiv_2411_19174.AdjustableMinMaxRegretProblem.IsSolutionOfOrder`

## Source correspondence

- `main.tex` Section 2,
  equations (1)–(11),
  `\label{eq:feasible_set_lower_level_problem}`.
- `main.tex` Section 3, `\label{eq:solution_of_order_p}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_19174

open Set Metric Filter
open scoped Matrix Topology

/-! ### 1. Interval-Shaped Uncertainty Sets and Extremal Scenarios -/

section IntervalUncertainty

variable {n_u : ℕ}

/-- Interval-shaped uncertainty set
`U = [uMin, uMax] ⊆ EuclideanSpace ℝ (Fin n_u)`, consisting of all scenarios `u` with
`uMin i ≤ u i ≤ uMax i` for every coordinate `i : Fin n_u`. -/
def intervalUncertaintySet (uMin uMax : Fin n_u → ℝ) : Set (EuclideanSpace ℝ (Fin n_u)) :=
  {u | ∀ i : Fin n_u, uMin i ≤ u i ∧ u i ≤ uMax i}

/-- Definitional unfolding of `intervalUncertaintySet`. -/
lemma intervalUncertaintySet_def (uMin uMax : Fin n_u → ℝ) :
    intervalUncertaintySet uMin uMax =
      {u | ∀ i : Fin n_u, uMin i ≤ u i ∧ u i ≤ uMax i} := rfl

/-- Membership characterization for `intervalUncertaintySet`. -/
@[simp, grind =]
lemma mem_intervalUncertaintySet_iff {uMin uMax : Fin n_u → ℝ}
    {u : EuclideanSpace ℝ (Fin n_u)} :
    u ∈ intervalUncertaintySet uMin uMax ↔ ∀ i : Fin n_u, uMin i ≤ u i ∧ u i ≤ uMax i :=
  Iff.rfl

/-- Set of extremal scenarios (vertices) of the interval-shaped uncertainty set:
`U^{extr} = {u ∈ U | ∀ i, u_i ∈ {uMin i, uMax i}}`. -/
def extremalScenarios (uMin uMax : Fin n_u → ℝ) : Set (EuclideanSpace ℝ (Fin n_u)) :=
  {u ∈ intervalUncertaintySet uMin uMax | ∀ i : Fin n_u, u i = uMin i ∨ u i = uMax i}

/-- Definitional unfolding of `extremalScenarios`. -/
lemma extremalScenarios_def (uMin uMax : Fin n_u → ℝ) :
    extremalScenarios uMin uMax =
      {u ∈ intervalUncertaintySet uMin uMax | ∀ i : Fin n_u, u i = uMin i ∨ u i = uMax i} := rfl

/-- Membership characterization for `extremalScenarios`. -/
@[simp, grind =]
lemma mem_extremalScenarios_iff {uMin uMax : Fin n_u → ℝ}
    {u : EuclideanSpace ℝ (Fin n_u)} :
    u ∈ extremalScenarios uMin uMax ↔
      u ∈ intervalUncertaintySet uMin uMax ∧ ∀ i : Fin n_u, u i = uMin i ∨ u i = uMax i :=
  Iff.rfl

/-- Every extremal scenario lies in the interval uncertainty set. -/
lemma extremalScenarios_subset_intervalUncertaintySet (uMin uMax : Fin n_u → ℝ) :
    extremalScenarios uMin uMax ⊆ intervalUncertaintySet uMin uMax :=
  fun _ hu ↦ hu.1

/-- The map constructing a vertex of `[uMin, uMax]` from a Boolean choice vector. -/
def cornerScenario (uMin uMax : Fin n_u → ℝ) (b : Fin n_u → Bool) :
    EuclideanSpace ℝ (Fin n_u) :=
  (WithLp.equiv 2 (Fin n_u → ℝ)).symm fun i ↦ if b i then uMax i else uMin i

/-- Coordinate evaluation of `cornerScenario`. -/
@[simp, grind =]
lemma cornerScenario_apply (uMin uMax : Fin n_u → ℝ) (b : Fin n_u → Bool) (i : Fin n_u) :
    cornerScenario uMin uMax b i = if b i then uMax i else uMin i := rfl

/-- When `uMin ≤ uMax`, every `cornerScenario` is an extremal scenario. -/
lemma cornerScenario_mem_extremalScenarios {uMin uMax : Fin n_u → ℝ} (hle : uMin ≤ uMax)
    (b : Fin n_u → Bool) :
    cornerScenario uMin uMax b ∈ extremalScenarios uMin uMax := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · cases h : b i <;> simp [h, hle i]
  · cases h : b i <;> simp [h]

/-- When `uMin ≤ uMax`, the interval uncertainty set is nonempty (it contains `uMin`). -/
lemma intervalUncertaintySet_nonempty {uMin uMax : Fin n_u → ℝ} (hle : uMin ≤ uMax) :
    (intervalUncertaintySet uMin uMax).Nonempty :=
  ⟨cornerScenario uMin uMax (fun _ ↦ false),
    (cornerScenario_mem_extremalScenarios hle _).1⟩

/-- When `uMin ≤ uMax`, the extremal scenario set is nonempty. -/
lemma extremalScenarios_nonempty {uMin uMax : Fin n_u → ℝ} (hle : uMin ≤ uMax) :
    (extremalScenarios uMin uMax).Nonempty :=
  ⟨cornerScenario uMin uMax (fun _ ↦ false), cornerScenario_mem_extremalScenarios hle _⟩

/-- Every extremal scenario is of the form `cornerScenario uMin uMax b` for some Boolean vector. -/
lemma extremalScenarios_eq_range_cornerScenario {uMin uMax : Fin n_u → ℝ} (hle : uMin ≤ uMax) :
    extremalScenarios uMin uMax = Set.range (cornerScenario uMin uMax) := by
  classical
  ext u
  constructor
  · intro ⟨_, hcoord⟩
    refine ⟨fun i ↦ decide (u i = uMax i), ?_⟩
    ext i
    simp only [cornerScenario_apply]
    rcases hcoord i with hmin | hmax
    · by_cases heq : u i = uMax i
      · simp [heq]
      · simp only [hmin] at heq ⊢
        simp [heq]
    · simp [hmax]
  · rintro ⟨b, rfl⟩
    exact cornerScenario_mem_extremalScenarios hle b

/-- The extremal scenario set is finite. -/
theorem finite_extremalScenarios (uMin uMax : Fin n_u → ℝ) :
    (extremalScenarios uMin uMax).Finite := by
  by_cases hle : uMin ≤ uMax
  · rw [extremalScenarios_eq_range_cornerScenario hle]
    exact Set.finite_range _
  · have hemp : extremalScenarios uMin uMax = ∅ := by
      ext u
      simp only [mem_extremalScenarios_iff, mem_intervalUncertaintySet_iff, mem_empty_iff_false,
        iff_false, not_and]
      intro hu _
      exact hle fun i ↦ (hu i).1.trans (hu i).2
    rw [hemp]
    exact Set.finite_empty

/-- Explicit finset of extremal scenarios of `[uMin, uMax]`,
having cardinality at most `2 ^ n_u`. -/
noncomputable def extremalScenariosFinset (uMin uMax : Fin n_u → ℝ) :
    Finset (EuclideanSpace ℝ (Fin n_u)) :=
  (finite_extremalScenarios uMin uMax).toFinset

/-- Membership in `extremalScenariosFinset`. -/
@[simp, grind =]
lemma mem_extremalScenariosFinset_iff {uMin uMax : Fin n_u → ℝ}
    {u : EuclideanSpace ℝ (Fin n_u)} :
    u ∈ extremalScenariosFinset uMin uMax ↔ u ∈ extremalScenarios uMin uMax :=
  Set.Finite.mem_toFinset _

/-- Coercion of `extremalScenariosFinset` back to `Set`. -/
@[simp]
lemma coe_extremalScenariosFinset (uMin uMax : Fin n_u → ℝ) :
    (extremalScenariosFinset uMin uMax : Set (EuclideanSpace ℝ (Fin n_u))) =
      extremalScenarios uMin uMax :=
  Set.Finite.coe_toFinset _

/-- The number of extremal scenarios of an `n_u`-dimensional interval box is at most `2 ^ n_u`. -/
theorem card_extremalScenariosFinset_le (uMin uMax : Fin n_u → ℝ) :
    (extremalScenariosFinset uMin uMax).card ≤ 2 ^ n_u := by
  classical
  by_cases hle : uMin ≤ uMax
  · have hsub : extremalScenariosFinset uMin uMax ⊆
        Finset.univ.image (cornerScenario uMin uMax) := by
      intro u hu
      rw [mem_extremalScenariosFinset_iff, extremalScenarios_eq_range_cornerScenario hle] at hu
      rcases hu with ⟨b, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
    calc (extremalScenariosFinset uMin uMax).card
        ≤ (Finset.univ.image (cornerScenario uMin uMax)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin n_u → Bool)).card := Finset.card_image_le
      _ = 2 ^ n_u := by simp
  · have hemp : extremalScenariosFinset uMin uMax = ∅ := by
      ext u
      simp only [mem_extremalScenariosFinset_iff, mem_extremalScenarios_iff,
        mem_intervalUncertaintySet_iff, Finset.notMem_empty, iff_false, not_and]
      intro hu _
      exact hle fun i ↦ (hu i).1.trans (hu i).2
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

/-- When `uMin i < uMax i` for all `i`, there are exactly `2 ^ n_u` extremal scenarios. -/
theorem card_extremalScenariosFinset_eq {uMin uMax : Fin n_u → ℝ}
    (hlt : ∀ i, uMin i < uMax i) :
    (extremalScenariosFinset uMin uMax).card = 2 ^ n_u := by
  classical
  have hle : uMin ≤ uMax := fun i ↦ (hlt i).le
  have hinj : Function.Injective (cornerScenario uMin uMax) := by
    intro b₁ b₂ h
    funext i
    have hi : cornerScenario uMin uMax b₁ i = cornerScenario uMin uMax b₂ i :=
      congrArg (fun v ↦ v i) h
    simp only [cornerScenario_apply] at hi
    cases hb₁ : b₁ i <;> cases hb₂ : b₂ i
    · rfl
    · rw [hb₁, hb₂] at hi; exact absurd (by simpa using hi) (hlt i).ne
    · rw [hb₁, hb₂] at hi; exact absurd (by simpa using hi.symm) (hlt i).ne
    · rfl
  have heq : extremalScenariosFinset uMin uMax =
      Finset.univ.image (cornerScenario uMin uMax) := by
    ext u
    rw [mem_extremalScenariosFinset_iff, extremalScenarios_eq_range_cornerScenario hle,
      Finset.mem_image]
    simp [Set.mem_range]
  rw [heq, Finset.card_image_of_injective _ hinj]
  simp

/-- The interval-shaped uncertainty set `intervalUncertaintySet uMin uMax` is compact. -/
theorem isCompact_intervalUncertaintySet (uMin uMax : Fin n_u → ℝ) :
    IsCompact (intervalUncertaintySet uMin uMax) := by
  let e := WithLp.linearEquiv 2 ℝ (Fin n_u → ℝ)
  have hbox : IsCompact (Set.univ.pi fun i : Fin n_u ↦ Set.Icc (uMin i) (uMax i)) :=
    isCompact_univ_pi fun i ↦ isCompact_Icc
  have hcont : Continuous (e.symm : (Fin n_u → ℝ) → EuclideanSpace ℝ (Fin n_u)) :=
    (e.symm.toContinuousLinearMap).continuous
  have himg : (e.symm '' Set.univ.pi fun i : Fin n_u ↦ Set.Icc (uMin i) (uMax i)) =
      intervalUncertaintySet uMin uMax := by
    ext u
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
      mem_intervalUncertaintySet_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩ i
      exact hv i
    · intro hu
      exact ⟨e u, fun i ↦ hu i, e.symm_apply_apply u⟩
  rw [← himg]
  exact hbox.image hcont

/-- The interval-shaped uncertainty set is convex. -/
theorem convex_intervalUncertaintySet (uMin uMax : Fin n_u → ℝ) :
    Convex ℝ (intervalUncertaintySet uMin uMax) := by
  intro u hu v hv a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · calc uMin i = (a + b) * uMin i := by rw [hab, one_mul]
      _ = a * uMin i + b * uMin i := add_mul a b (uMin i)
      _ ≤ a * u i + b * v i :=
        add_le_add (mul_le_mul_of_nonneg_left (hu i).1 ha) (mul_le_mul_of_nonneg_left (hv i).1 hb)
  · calc a * u i + b * v i
        ≤ a * uMax i + b * uMax i :=
          add_le_add (mul_le_mul_of_nonneg_left (hu i).2 ha) (mul_le_mul_of_nonneg_left (hv i).2 hb)
      _ = (a + b) * uMax i := (add_mul a b (uMax i)).symm
      _ = uMax i := by rw [hab, one_mul]

/-- The extremal scenarios of `intervalUncertaintySet uMin uMax` coincide exactly with its
extreme points in the sense of convex geometry (`Set.extremePoints`). -/
theorem extremalScenarios_eq_extremePoints (uMin uMax : Fin n_u → ℝ) :
    extremalScenarios uMin uMax = Set.extremePoints ℝ (intervalUncertaintySet uMin uMax) := by
  ext u
  constructor
  · intro ⟨hu, hcoord⟩
    refine ⟨hu, fun x hx y hy hseg ↦ ?_⟩
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    ext i
    have hci : a * x i + b * y i = u i := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n_u) ↦ v i) hcomb
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    rcases hcoord i with hmin | hmax
    · have hxi : uMin i ≤ x i := (hx i).1
      have hyi : uMin i ≤ y i := (hy i).1
      have hsum : a * (x i - uMin i) + b * (y i - uMin i) = 0 := by
        calc a * (x i - uMin i) + b * (y i - uMin i)
            = (a * x i + b * y i) - (a + b) * uMin i := by ring
          _ = u i - 1 * uMin i := by rw [hci, hab]
          _ = 0 := by rw [hmin, one_mul, sub_self]
      have hax : 0 ≤ a * (x i - uMin i) := mul_nonneg ha.le (sub_nonneg.mpr hxi)
      have hby : 0 ≤ b * (y i - uMin i) := mul_nonneg hb.le (sub_nonneg.mpr hyi)
      have hax0 : a * (x i - uMin i) = 0 := by linarith
      have hx_eq : x i = uMin i := by
        rcases mul_eq_zero.mp hax0 with ha0 | hxm
        · exact absurd ha0 ha.ne'
        · linarith
      rw [hx_eq, hmin]
    · have hxi : x i ≤ uMax i := (hx i).2
      have hyi : y i ≤ uMax i := (hy i).2
      have hsum : a * (uMax i - x i) + b * (uMax i - y i) = 0 := by
        calc a * (uMax i - x i) + b * (uMax i - y i)
            = (a + b) * uMax i - (a * x i + b * y i) := by ring
          _ = 1 * uMax i - u i := by rw [hci, hab]
          _ = 0 := by rw [hmax, one_mul, sub_self]
      have hax : 0 ≤ a * (uMax i - x i) := mul_nonneg ha.le (sub_nonneg.mpr hxi)
      have hby : 0 ≤ b * (uMax i - y i) := mul_nonneg hb.le (sub_nonneg.mpr hyi)
      have hax0 : a * (uMax i - x i) = 0 := by linarith
      have hx_eq : x i = uMax i := by
        rcases mul_eq_zero.mp hax0 with ha0 | hxm
        · exact absurd ha0 ha.ne'
        · linarith
      rw [hx_eq, hmax]
  · intro ⟨hu, hext⟩
    refine ⟨hu, fun i ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have hlt_min : uMin i < u i := lt_of_le_of_ne (hu i).1 (Ne.symm hnot.1)
    have hlt_max : u i < uMax i := lt_of_le_of_ne (hu i).2 hnot.2
    let δ : ℝ := min (u i - uMin i) (uMax i - u i)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hlt_min) (sub_pos.mpr hlt_max)
    let x : EuclideanSpace ℝ (Fin n_u) :=
      (WithLp.equiv 2 (Fin n_u → ℝ)).symm (Function.update u.ofLp i (u i + δ))
    let y : EuclideanSpace ℝ (Fin n_u) :=
      (WithLp.equiv 2 (Fin n_u → ℝ)).symm (Function.update u.ofLp i (u i - δ))
    have hx : x ∈ intervalUncertaintySet uMin uMax := fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simp only [x, WithLp.equiv_symm_apply, Function.update_self]
        exact ⟨by linarith [min_le_left (u j - uMin j) (uMax j - u j)],
          by linarith [min_le_right (u j - uMin j) (uMax j - u j)]⟩
      · simp only [x, WithLp.equiv_symm_apply, Function.update_of_ne hj]
        exact hu j
    have hy : y ∈ intervalUncertaintySet uMin uMax := fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simp only [y, WithLp.equiv_symm_apply, Function.update_self]
        exact ⟨by linarith [min_le_left (u j - uMin j) (uMax j - u j)],
          by linarith [min_le_right (u j - uMin j) (uMax j - u j)]⟩
      · simp only [y, WithLp.equiv_symm_apply, Function.update_of_ne hj]
        exact hu j
    have hseg : u ∈ openSegment ℝ x y := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x, y, WithLp.equiv_symm_apply]
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        ring
      · simp only [Function.update_of_ne hj]
        ring
    have hxu := hext hx hy hseg
    have hxi := congrArg (fun v : EuclideanSpace ℝ (Fin n_u) ↦ v i) hxu
    simp only [x, WithLp.equiv_symm_apply, Function.update_self] at hxi
    linarith

/-- Every point of `intervalUncertaintySet uMin uMax` is a convex combination of extremal
scenarios, i.e., `intervalUncertaintySet uMin uMax = convexHull ℝ (extremalScenarios uMin uMax)`. -/
theorem intervalUncertaintySet_eq_convexHull_extremalScenarios (uMin uMax : Fin n_u → ℝ) :
    intervalUncertaintySet uMin uMax = convexHull ℝ (extremalScenarios uMin uMax) := by
  rw [extremalScenarios_eq_extremePoints]
  have hfin : (Set.extremePoints ℝ (intervalUncertaintySet uMin uMax)).Finite := by
    rw [← extremalScenarios_eq_extremePoints]
    exact finite_extremalScenarios uMin uMax
  have hclosed : IsClosed (convexHull ℝ (Set.extremePoints ℝ (intervalUncertaintySet uMin uMax))) :=
    (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
  rw [← hclosed.closure_eq]
  exact (closure_convexHull_extremePoints (isCompact_intervalUncertaintySet uMin uMax)
    (convex_intervalUncertaintySet uMin uMax)).symm

/-- Every affine function on `intervalUncertaintySet uMin uMax` attains its maximum over the box
at an extremal scenario: if `∀ v ∈ extremalScenarios uMin uMax, c + ⟪a, v⟫ ≤ t`, then
`∀ u ∈ intervalUncertaintySet uMin uMax, c + ⟪a, u⟫ ≤ t`. -/
theorem affine_le_of_forall_extremalScenarios {uMin uMax : Fin n_u → ℝ}
    (a : Fin n_u → ℝ) (c t : ℝ)
    (hext : ∀ v ∈ extremalScenarios uMin uMax, c + ∑ i : Fin n_u, a i * v i ≤ t)
    {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ intervalUncertaintySet uMin uMax) :
    c + ∑ i : Fin n_u, a i * u i ≤ t := by
  let S : Set (EuclideanSpace ℝ (Fin n_u)) :=
    {v | c + ∑ i : Fin n_u, a i * v i ≤ t}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy α β hα hβ hαβ
    change c + ∑ i : Fin n_u, a i * (α * x i + β * y i) ≤ t
    have hsum : ∑ i : Fin n_u, a i * (α * x i + β * y i) =
        α * (∑ i : Fin n_u, a i * x i) + β * (∑ i : Fin n_u, a i * y i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    have hc : c = α * c + β * c := by rw [← add_mul, hαβ, one_mul]
    have ht : α * t + β * t = t := by rw [← add_mul, hαβ, one_mul]
    have hx' : c + ∑ i : Fin n_u, a i * x i ≤ t := hx
    have hy' : c + ∑ i : Fin n_u, a i * y i ≤ t := hy
    calc c + (α * ∑ i : Fin n_u, a i * x i + β * ∑ i : Fin n_u, a i * y i)
        = (α * c + β * c) + (α * ∑ i : Fin n_u, a i * x i + β * ∑ i : Fin n_u, a i * y i) :=
          by rw [← hc]
      _ = α * (c + ∑ i : Fin n_u, a i * x i) + β * (c + ∑ i : Fin n_u, a i * y i) := by ring
      _ ≤ α * t + β * t :=
          add_le_add (mul_le_mul_of_nonneg_left hx' hα) (mul_le_mul_of_nonneg_left hy' hβ)
      _ = t := ht
  have hsub : convexHull ℝ (extremalScenarios uMin uMax) ⊆ S :=
    convexHull_min hext hS_conv
  rw [← intervalUncertaintySet_eq_convexHull_extremalScenarios] at hsub
  exact hsub hu

end IntervalUncertainty

/-! ### 2. Affine Linear Decision Rules -/

section AffineDecisionRule

/-- Affine linear decision rule parameter `π = (π⁰, Π)` representing
`x(u) = π⁰ + Π u` with `π⁰ : EuclideanSpace ℝ (Fin n_x)` and `Π : Matrix (Fin n_x) (Fin n_u) ℝ`.
Equipped with the Euclidean `L²` metric induced by flattening `(π⁰, Π)` onto
`EuclideanSpace ℝ (Fin n_x ⊕ (Fin n_x × Fin n_u))` of dimension `(n_u + 1) * n_x`. -/
@[ext]
structure AffineDecisionRule (n_x n_u : ℕ) where
  /-- Constant (here-and-now) decision vector `π⁰ ∈ ℝ^{n_x}`. -/
  constPart : EuclideanSpace ℝ (Fin n_x)
  /-- Linear adjustment matrix `Π ∈ ℝ^{n_x × n_u}`. -/
  linearPart : Matrix (Fin n_x) (Fin n_u) ℝ

namespace AffineDecisionRule

variable {n_x n_u : ℕ}

/-- Evaluation of the affine decision rule `x(u) = π⁰ + Π u` in `EuclideanSpace ℝ (Fin n_x)`. -/
def eval (π : AffineDecisionRule n_x n_u) (u : EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin n_x) :=
  (WithLp.equiv 2 (Fin n_x → ℝ)).symm fun i ↦
    π.constPart i + ∑ j : Fin n_u, π.linearPart i j * u j

/-- Coordinate evaluation of `AffineDecisionRule.eval`. -/
@[simp, grind =]
lemma eval_apply (π : AffineDecisionRule n_x n_u) (u : EuclideanSpace ℝ (Fin n_u)) (i : Fin n_x) :
    π.eval u i = π.constPart i + ∑ j : Fin n_u, π.linearPart i j * u j := rfl

/-- Vector-space flattening `toVec : AffineDecisionRule n_x n_u ≃
EuclideanSpace ℝ (Fin n_x ⊕ (Fin n_x × Fin n_u))` packing all `(n_u + 1) n_x` entries of `(π⁰, Π)`
into a single Euclidean vector `π ∈ ℝ^{n_π}`. -/
def toVec (π : AffineDecisionRule n_x n_u) :
    EuclideanSpace ℝ (Fin n_x ⊕ (Fin n_x × Fin n_u)) :=
  (WithLp.equiv 2 _).symm fun idx ↦
    match idx with
    | Sum.inl i => π.constPart i
    | Sum.inr (i, j) => π.linearPart i j

/-- Inverse of `toVec`, reconstructing `(π⁰, Π)` from its flattened vector `π ∈ ℝ^{n_π}`. -/
def ofVec (v : EuclideanSpace ℝ (Fin n_x ⊕ (Fin n_x × Fin n_u))) :
    AffineDecisionRule n_x n_u where
  constPart := (WithLp.equiv 2 _).symm fun i ↦ v (Sum.inl i)
  linearPart := Matrix.of fun i j ↦ v (Sum.inr (i, j))

@[simp, grind =]
lemma ofVec_constPart_apply (v : EuclideanSpace ℝ (Fin n_x ⊕ (Fin n_x × Fin n_u))) (i : Fin n_x) :
    (ofVec v).constPart i = v (Sum.inl i) := rfl

@[simp, grind =]
lemma ofVec_linearPart_apply (v : EuclideanSpace ℝ (Fin n_x ⊕ (Fin n_x × Fin n_u))) (i : Fin n_x)
    (j : Fin n_u) :
    (ofVec v).linearPart i j = v (Sum.inr (i, j)) := rfl

@[simp, grind =]
lemma toVec_apply_inl (π : AffineDecisionRule n_x n_u) (i : Fin n_x) :
    π.toVec (Sum.inl i) = π.constPart i := rfl

@[simp, grind =]
lemma toVec_apply_inr (π : AffineDecisionRule n_x n_u) (i : Fin n_x) (j : Fin n_u) :
    π.toVec (Sum.inr (i, j)) = π.linearPart i j := rfl

@[simp, grind =]
lemma ofVec_toVec (π : AffineDecisionRule n_x n_u) : ofVec (toVec π) = π := by
  ext i <;> rfl

@[simp, grind =]
lemma toVec_ofVec (v : EuclideanSpace ℝ (Fin n_x ⊕ (Fin n_x × Fin n_u))) :
    toVec (ofVec v) = v := by
  ext idx
  cases idx with
  | inl i => rfl
  | inr p => rfl

/-- Equivalence between `AffineDecisionRule n_x n_u` and
`EuclideanSpace ℝ (Fin n_x ⊕ (Fin n_x × Fin n_u))`. -/
def equivVec :
    AffineDecisionRule n_x n_u ≃ EuclideanSpace ℝ (Fin n_x ⊕ (Fin n_x × Fin n_u)) where
  toFun := toVec
  invFun := ofVec
  left_inv := ofVec_toVec
  right_inv := toVec_ofVec

@[simp, grind =]
lemma equivVec_apply (π : AffineDecisionRule n_x n_u) :
    (equivVec π) = π.toVec := rfl

@[simp, grind =]
lemma equivVec_symm_apply (v : EuclideanSpace ℝ (Fin n_x ⊕ (Fin n_x × Fin n_u))) :
    equivVec.symm v = ofVec v := rfl

/-- Dimension identity: `Fintype.card (Fin n_x ⊕ (Fin n_x × Fin n_u)) = (n_u + 1) * n_x`. -/
theorem card_paramIndex (n_x n_u : ℕ) :
    Fintype.card (Fin n_x ⊕ (Fin n_x × Fin n_u)) = (n_u + 1) * n_x := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Canonical `MetricSpace` on `AffineDecisionRule n_x n_u` induced by the Euclidean embedding
`toVec : AffineDecisionRule n_x n_u ↪ EuclideanSpace ℝ (Fin n_x ⊕ (Fin n_x × Fin n_u))`. -/
noncomputable instance instMetricSpace : MetricSpace (AffineDecisionRule n_x n_u) :=
  MetricSpace.induced toVec equivVec.injective inferInstance

/-- `toVec` is an isometry onto `EuclideanSpace ℝ (Fin n_x ⊕ (Fin n_x × Fin n_u))`. -/
lemma isometry_toVec : Isometry (toVec (n_x := n_x) (n_u := n_u)) :=
  fun _ _ ↦ rfl

/-- Distance between two affine decision rules equals the Euclidean norm of the difference of
their flattened parameter vectors `‖π₁.toVec - π₂.toVec‖`. -/
lemma dist_eq_norm_toVec (π₁ π₂ : AffineDecisionRule n_x n_u) :
    dist π₁ π₂ = ‖π₁.toVec - π₂.toVec‖ :=
  dist_eq_norm π₁.toVec π₂.toVec

/-- `toVec` is continuous. -/
lemma continuous_toVec : Continuous (toVec (n_x := n_x) (n_u := n_u)) :=
  isometry_toVec.continuous

/-- `ofVec` is continuous. -/
lemma continuous_ofVec : Continuous (ofVec (n_x := n_x) (n_u := n_u)) := by
  have hisom : Isometry (ofVec (n_x := n_x) (n_u := n_u)) := fun v₁ v₂ ↦ by
    change edist (ofVec v₁).toVec (ofVec v₂).toVec = edist v₁ v₂
    simp
  exact hisom.continuous

/-- `constPart` coordinate projection is continuous. -/
lemma continuous_constPart_apply (i : Fin n_x) :
    Continuous (fun π : AffineDecisionRule n_x n_u ↦ π.constPart i) :=
  (PiLp.continuous_apply 2 _ (Sum.inl i)).comp continuous_toVec

/-- `linearPart` entry projection is continuous. -/
lemma continuous_linearPart_apply (i : Fin n_x) (j : Fin n_u) :
    Continuous (fun π : AffineDecisionRule n_x n_u ↦ π.linearPart i j) :=
  (PiLp.continuous_apply 2 _ (Sum.inr (i, j))).comp continuous_toVec

/-- Joint continuity of `(π, u) ↦ π.eval u`. -/
theorem continuous_eval :
    Continuous (fun p : AffineDecisionRule n_x n_u × EuclideanSpace ℝ (Fin n_u) ↦
      p.1.eval p.2) := by
  have hcomp : Continuous fun p : AffineDecisionRule n_x n_u × EuclideanSpace ℝ (Fin n_u) ↦
      (fun i : Fin n_x ↦ p.1.constPart i + ∑ j : Fin n_u, p.1.linearPart i j * p.2 j) := by
    refine continuous_pi fun i ↦ ?_
    refine ((continuous_constPart_apply i).comp continuous_fst).add ?_
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact ((continuous_linearPart_apply i j).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 _ j).comp continuous_snd)
  exact ((WithLp.linearEquiv 2 ℝ (Fin n_x → ℝ)).symm.toContinuousLinearMap.continuous).comp hcomp

/-- Induced constraint matrix `A^π(u) ∈ ℝ^{m × n_π}` satisfying
`(A^π(u) *ᵥ π.toVec.ofLp) k = (A *ᵥ (π.eval u).ofLp) k`. -/
def constraintMatrix {m : ℕ} (A : Matrix (Fin m) (Fin n_x) ℝ)
    (u : EuclideanSpace ℝ (Fin n_u)) :
    Matrix (Fin m) (Fin n_x ⊕ (Fin n_x × Fin n_u)) ℝ :=
  Matrix.of fun k idx ↦
    match idx with
    | Sum.inl i => A k i
    | Sum.inr (i, j) => A k i * u j

/-- Fundamental matrix-vector identity `A^π(u) · π = A · (π⁰ + Π u)`. -/
theorem constraintMatrix_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin n_x) ℝ)
    (π : AffineDecisionRule n_x n_u) (u : EuclideanSpace ℝ (Fin n_u)) :
    constraintMatrix A u *ᵥ π.toVec.ofLp = A *ᵥ (π.eval u).ofLp := by
  ext k
  simp only [Matrix.mulVec, dotProduct, constraintMatrix, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  change ∑ i : Fin n_x, A k i * π.constPart i +
      ∑ i : Fin n_x, ∑ j : Fin n_u, A k i * u j * π.linearPart i j =
      ∑ i : Fin n_x, A k i * (π.constPart i + ∑ j : Fin n_u, π.linearPart i j * u j)
  have h1 : ∑ i : Fin n_x, A k i * (π.constPart i + ∑ j : Fin n_u, π.linearPart i j * u j) =
      ∑ i : Fin n_x, A k i * π.constPart i +
        ∑ i : Fin n_x, ∑ j : Fin n_u, A k i * u j * π.linearPart i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact h1.symm

end AffineDecisionRule

end AffineDecisionRule

/-! ### 3. The Adjustable Min-Max-Regret Problem -/

section ProblemStructure

/-- Problem data for the adjustable min-max-regret robust optimization problem
`\min_{π ∈ X^π} \max_{u' ∈ U} (f^π(π, u') - \min_{x ∈ F(u')} f(x))`
subject to `A^π(u) π ≤ b(u)` for all `u ∈ U`, with linear right-hand side `b(u) = b₀ + B u`
and interval-shaped uncertainty set `U = [uMin, uMax]`. -/
@[ext]
structure AdjustableMinMaxRegretProblem (n_x n_u m : ℕ) where
  /-- Compact decision space `X ⊆ ℝ^{n_x}` for the underlying decision variable `x`. -/
  X : Set (EuclideanSpace ℝ (Fin n_x))
  /-- Objective function `f : ℝ^{n_x} → ℝ` (continuous and convex on `X`). -/
  f : EuclideanSpace ℝ (Fin n_x) → ℝ
  /-- Constraint matrix `A ∈ ℝ^{m × n_x}`. -/
  A : Matrix (Fin m) (Fin n_x) ℝ
  /-- Constant part `b₀ ∈ ℝ^m` of the affine right-hand side `b(u) = b₀ + B u`. -/
  bConst : Fin m → ℝ
  /-- Linear dependence matrix `B ∈ ℝ^{m × n_u}` of `b(u) = b₀ + B u`. -/
  bLinear : Matrix (Fin m) (Fin n_u) ℝ
  /-- Componentwise lower bounds `u^{min} ∈ ℝ^{n_u}` of the interval uncertainty set `U`. -/
  uMin : Fin n_u → ℝ
  /-- Componentwise upper bounds `u^{max} ∈ ℝ^{n_u}` of the interval uncertainty set `U`. -/
  uMax : Fin n_u → ℝ
  /-- Parameter space `X^π ⊆ AffineDecisionRule n_x n_u` (compact, with bounded adjustment
  entries `|π_{ij}| ≤ N` and `π.eval u ∈ X` for all `u ∈ U`). -/
  XPi : Set (AffineDecisionRule n_x n_u)

namespace AdjustableMinMaxRegretProblem

variable {n_x n_u m : ℕ} (P : AdjustableMinMaxRegretProblem n_x n_u m)

/-- Uncertainty set `U = [uMin, uMax] ⊆ EuclideanSpace ℝ (Fin n_u)`. -/
def U : Set (EuclideanSpace ℝ (Fin n_u)) :=
  intervalUncertaintySet P.uMin P.uMax

lemma U_def : P.U = intervalUncertaintySet P.uMin P.uMax := rfl

@[simp, grind =]
lemma mem_U_iff {u : EuclideanSpace ℝ (Fin n_u)} :
    u ∈ P.U ↔ ∀ i : Fin n_u, P.uMin i ≤ u i ∧ u i ≤ P.uMax i :=
  Iff.rfl

/-- Extremal scenarios `U^{extr}` of `P.U`. -/
def UExtr : Set (EuclideanSpace ℝ (Fin n_u)) :=
  extremalScenarios P.uMin P.uMax

lemma UExtr_def : P.UExtr = extremalScenarios P.uMin P.uMax := rfl

/-- Affine right-hand side vector `b(u) = bConst + bLinear *ᵥ u ∈ ℝ^m`. -/
def rhs (u : EuclideanSpace ℝ (Fin n_u)) : Fin m → ℝ :=
  fun j ↦ P.bConst j + ∑ i : Fin n_u, P.bLinear j i * u i

/-- Coordinate evaluation of `rhs`. -/
@[simp, grind =]
lemma rhs_apply (u : EuclideanSpace ℝ (Fin n_u)) (j : Fin m) :
    P.rhs u j = P.bConst j + ∑ i : Fin n_u, P.bLinear j i * u i := rfl

/-- Continuity of `P.rhs · j` in `u`. -/
lemma continuous_rhs_apply (j : Fin m) :
    Continuous (fun u : EuclideanSpace ℝ (Fin n_u) ↦ P.rhs u j) :=
  continuous_const.add <| continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul (PiLp.continuous_apply 2 _ i)

/-- Continuity of `P.rhs : EuclideanSpace ℝ (Fin n_u) → (Fin m → ℝ)`. -/
lemma continuous_rhs : Continuous P.rhs :=
  continuous_pi fun j ↦ P.continuous_rhs_apply j

/-- Canonical bounded-adjustment parameter set
`X^π(N) = {π | (∀ i j, |π.linearPart i j| ≤ N) ∧ (∀ u ∈ U, π.eval u ∈ X)}`. -/
def canonicalXPi (N : ℝ) : Set (AffineDecisionRule n_x n_u) :=
  {π | (∀ i j, |π.linearPart i j| ≤ N) ∧ ∀ u ∈ P.U, π.eval u ∈ P.X}

@[simp, grind =]
lemma mem_canonicalXPi_iff {N : ℝ} {π : AffineDecisionRule n_x n_u} :
    π ∈ P.canonicalXPi N ↔ (∀ i j, |π.linearPart i j| ≤ N) ∧ ∀ u ∈ P.U, π.eval u ∈ P.X :=
  Iff.rfl

/-- When `P.X` is compact and `P.uMin ≤ P.uMax`, `P.canonicalXPi N` is compact. -/
theorem isCompact_canonicalXPi {N : ℝ} (hX : IsCompact P.X) (hle : P.uMin ≤ P.uMax) :
    IsCompact (P.canonicalXPi N) := by
  have hclosed : IsClosed (P.canonicalXPi N) := by
    have h1 : IsClosed {π : AffineDecisionRule n_x n_u | ∀ i j, |π.linearPart i j| ≤ N} := by
      rw [show {π : AffineDecisionRule n_x n_u | ∀ i j, |π.linearPart i j| ≤ N} =
          ⋂ i : Fin n_x, ⋂ j : Fin n_u, {π | |π.linearPart i j| ≤ N} by ext π; simp]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le (continuous_abs.comp (AffineDecisionRule.continuous_linearPart_apply i j))
          continuous_const
    have h2 : IsClosed {π : AffineDecisionRule n_x n_u | ∀ u ∈ P.U, π.eval u ∈ P.X} := by
      rw [show {π : AffineDecisionRule n_x n_u | ∀ u ∈ P.U, π.eval u ∈ P.X} =
          ⋂ u ∈ P.U, {π | π.eval u ∈ P.X} by ext π; simp]
      exact isClosed_biInter fun u _ ↦
        hX.isClosed.preimage (AffineDecisionRule.continuous_eval.comp
          (continuous_id.prodMk continuous_const))
    exact h1.inter h2
  obtain ⟨u₀, hu₀⟩ := intervalUncertaintySet_nonempty hle
  obtain ⟨R, hR⟩ := hX.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n_x))
  have hbdd : Bornology.IsBounded (P.canonicalXPi N) := by
    let M : ℝ := max 0 R + (∑ j : Fin n_u, |u₀ j|) * max 0 N + max 0 N
    have hM_nonneg : 0 ≤ M := add_nonneg
      (add_nonneg (le_max_left 0 R)
        (mul_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (le_max_left 0 N)))
      (le_max_left 0 N)
    rw [Metric.isBounded_iff_subset_closedBall (AffineDecisionRule.ofVec 0)]
    refine ⟨Real.sqrt ((Fintype.card (Fin n_x ⊕ (Fin n_x × Fin n_u)) : ℝ)) * M, fun π hπ ↦ ?_⟩
    rw [Metric.mem_closedBall, AffineDecisionRule.dist_eq_norm_toVec,
      AffineDecisionRule.toVec_ofVec, sub_zero, EuclideanSpace.norm_eq]
    have hentry : ∀ idx : Fin n_x ⊕ (Fin n_x × Fin n_u), |π.toVec idx| ≤ M := by
      intro idx
      cases idx with
      | inl i =>
        have hx0 : π.eval u₀ ∈ P.X := hπ.2 u₀ hu₀
        have hnorm : ‖π.eval u₀‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hx0
        have hi : |π.eval u₀ i| ≤ max 0 R :=
          (PiLp.norm_apply_le (π.eval u₀) i).trans (hnorm.trans (le_max_right 0 R))
        have hsum : |∑ j : Fin n_u, π.linearPart i j * u₀ j| ≤
            (∑ j : Fin n_u, |u₀ j|) * max 0 N := by
          calc |∑ j : Fin n_u, π.linearPart i j * u₀ j|
              ≤ ∑ j : Fin n_u, |π.linearPart i j * u₀ j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin n_u, |π.linearPart i j| * |u₀ j| := by
                refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
            _ ≤ ∑ j : Fin n_u, max 0 N * |u₀ j| :=
                Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_right ((hπ.1 i j).trans (le_max_right 0 N)) (abs_nonneg _)
            _ = (∑ j : Fin n_u, |u₀ j|) * max 0 N := by
                rw [← Finset.mul_sum, mul_comm]
        have heq : π.constPart i = π.eval u₀ i - ∑ j : Fin n_u, π.linearPart i j * u₀ j := by
          simp [AffineDecisionRule.eval_apply]
        calc |π.toVec (Sum.inl i)| = |π.constPart i| := rfl
          _ ≤ |π.eval u₀ i| + |∑ j : Fin n_u, π.linearPart i j * u₀ j| := by
              rw [heq]; exact abs_sub _ _
          _ ≤ max 0 R + (∑ j : Fin n_u, |u₀ j|) * max 0 N := add_le_add hi hsum
          _ ≤ M := by dsimp only [M]; linarith [le_max_left 0 N]
      | inr p =>
        have hN : |π.linearPart p.1 p.2| ≤ max 0 N := (hπ.1 p.1 p.2).trans (le_max_right 0 N)
        have h1 : 0 ≤ max 0 R := le_max_left 0 R
        have h2 : 0 ≤ (∑ j : Fin n_u, |u₀ j|) * max 0 N :=
          mul_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (le_max_left 0 N)
        calc |π.toVec (Sum.inr p)| = |π.linearPart p.1 p.2| := rfl
          _ ≤ max 0 N := hN
          _ ≤ M := by dsimp only [M]; linarith
    calc √(∑ idx : Fin n_x ⊕ (Fin n_x × Fin n_u), ‖π.toVec idx‖ ^ 2)
        ≤ √(∑ _idx : Fin n_x ⊕ (Fin n_x × Fin n_u), M ^ 2) := by
          apply Real.sqrt_le_sqrt
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (π.toVec idx), hentry idx]) (hentry idx)
      _ = √((Fintype.card (Fin n_x ⊕ (Fin n_x × Fin n_u)) : ℝ) * M ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = √(Fintype.card (Fin n_x ⊕ (Fin n_x × Fin n_u)) : ℝ) * M := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM_nonneg]
  have hcomp_img : IsCompact (AffineDecisionRule.toVec '' P.canonicalXPi N) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have himg : AffineDecisionRule.toVec '' P.canonicalXPi N =
          AffineDecisionRule.ofVec ⁻¹' P.canonicalXPi N := by
        ext v
        simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨π, hπ, hv⟩ ↦ by rw [← hv, AffineDecisionRule.ofVec_toVec]; exact hπ,
          fun hv ↦ ⟨AffineDecisionRule.ofVec v, hv, AffineDecisionRule.toVec_ofVec v⟩⟩
      rw [himg]
      exact hclosed.preimage AffineDecisionRule.continuous_ofVec
    · exact AffineDecisionRule.isometry_toVec.lipschitzWith.isBounded_image hbdd
  have hpre : AffineDecisionRule.ofVec '' (AffineDecisionRule.toVec '' P.canonicalXPi N) =
      P.canonicalXPi N := by
    ext π
    simp [AffineDecisionRule.ofVec_toVec]
  rw [← hpre]
  exact hcomp_img.image AffineDecisionRule.continuous_ofVec

/-- Reformulated objective in terms of the decision rule: `f^π(π, u) = f(π⁰ + Π u)`. -/
def objectiveInPi (π : AffineDecisionRule n_x n_u) (u : EuclideanSpace ℝ (Fin n_u)) : ℝ :=
  P.f (π.eval u)

/-- Definitional unfolding of `objectiveInPi`. -/
lemma objectiveInPi_def (π : AffineDecisionRule n_x n_u) (u : EuclideanSpace ℝ (Fin n_u)) :
    P.objectiveInPi π u = P.f (π.eval u) := rfl

/-- Joint continuity of `(π, u) ↦ P.objectiveInPi π u` on `P.XPi ×ˢ P.U` when `P.f` is continuous
on `P.X` and `∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X`. -/
theorem continuousOn_objectiveInPi (hf : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X) :
    ContinuousOn (Function.uncurry P.objectiveInPi) (P.XPi ×ˢ P.U) :=
  hf.comp AffineDecisionRule.continuous_eval.continuousOn fun p hp ↦ hmap p.1 hp.1 p.2 hp.2

/-- Constraint residual `g_j(π, u) = (A^π(u) π - b(u))_j = (A (π⁰ + Π u) - b(u))_j`. -/
def constraintResidual (π : AffineDecisionRule n_x n_u) (u : EuclideanSpace ℝ (Fin n_u))
    (j : Fin m) : ℝ :=
  (P.A *ᵥ (π.eval u).ofLp) j - P.rhs u j

@[simp, grind =]
lemma constraintResidual_apply (π : AffineDecisionRule n_x n_u) (u : EuclideanSpace ℝ (Fin n_u))
    (j : Fin m) :
    P.constraintResidual π u j = (P.A *ᵥ (π.eval u).ofLp) j - P.rhs u j := rfl

/-- `constraintResidual` agrees with `(A^π(u) *ᵥ π.toVec)_j - b(u)_j`. -/
lemma constraintResidual_eq_constraintMatrix (π : AffineDecisionRule n_x n_u)
    (u : EuclideanSpace ℝ (Fin n_u)) (j : Fin m) :
    P.constraintResidual π u j =
      (AffineDecisionRule.constraintMatrix P.A u *ᵥ π.toVec.ofLp) j - P.rhs u j := by
  rw [AffineDecisionRule.constraintMatrix_mulVec]
  rfl

/-- Joint continuity of `(π, u) ↦ P.constraintResidual π u j`. -/
lemma continuous_constraintResidual (j : Fin m) :
    Continuous (fun p : AffineDecisionRule n_x n_u × EuclideanSpace ℝ (Fin n_u) ↦
      P.constraintResidual p.1 p.2 j) := by
  have h1 : Continuous (fun p : AffineDecisionRule n_x n_u × EuclideanSpace ℝ (Fin n_u) ↦
      (P.A *ᵥ (p.1.eval p.2).ofLp) j) := by
    change Continuous fun p : AffineDecisionRule n_x n_u × EuclideanSpace ℝ (Fin n_u) ↦
      ∑ i : Fin n_x, P.A j i * (p.1.eval p.2) i
    refine continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul ?_
    exact (PiLp.continuous_apply 2 _ i).comp AffineDecisionRule.continuous_eval
  exact h1.sub ((P.continuous_rhs_apply j).comp continuous_snd)

/-- Maximum constraint violation at `(π, u)`: `max_{1 ≤ j ≤ m} g_j(π, u)` (for `m > 0`, and `0`
if `m = 0`). -/
def maxConstraintViolation (π : AffineDecisionRule n_x n_u) (u : EuclideanSpace ℝ (Fin n_u)) : ℝ :=
  if hm : 0 < m then
    Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ P.constraintResidual π u j)
  else 0

lemma maxConstraintViolation_of_not_pos {π : AffineDecisionRule n_x n_u}
    {u : EuclideanSpace ℝ (Fin n_u)} (hm : ¬ 0 < m) :
    P.maxConstraintViolation π u = 0 := by
  simp [maxConstraintViolation, hm]

lemma maxConstraintViolation_eq_sup' {π : AffineDecisionRule n_x n_u}
    {u : EuclideanSpace ℝ (Fin n_u)} (hm : 0 < m) :
    P.maxConstraintViolation π u =
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        (fun j : Fin m ↦ P.constraintResidual π u j) := by
  simp [maxConstraintViolation, hm]

@[simp, grind =]
lemma maxConstraintViolation_zero {n_x n_u : ℕ} (P : AdjustableMinMaxRegretProblem n_x n_u 0)
    (π : AffineDecisionRule n_x n_u) (u : EuclideanSpace ℝ (Fin n_u)) :
    P.maxConstraintViolation π u = 0 := by
  simp [maxConstraintViolation]

/-- Every coordinate residual is bounded above by `maxConstraintViolation`. -/
lemma constraintResidual_le_maxConstraintViolation (π : AffineDecisionRule n_x n_u)
    (u : EuclideanSpace ℝ (Fin n_u)) (j : Fin m) :
    P.constraintResidual π u j ≤ P.maxConstraintViolation π u := by
  have hm : 0 < m := Fin.pos j
  simp only [maxConstraintViolation, hm, dite_true]
  exact Finset.le_sup' (fun j : Fin m ↦ P.constraintResidual π u j) (Finset.mem_univ j)

/-- Characterization of `maxConstraintViolation π u ≤ t` when `0 < m`. -/
lemma maxConstraintViolation_le_iff {π : AffineDecisionRule n_x n_u}
    {u : EuclideanSpace ℝ (Fin n_u)} {t : ℝ} (hm : 0 < m) :
    P.maxConstraintViolation π u ≤ t ↔ ∀ j : Fin m, P.constraintResidual π u j ≤ t := by
  constructor
  · intro h j
    exact (P.constraintResidual_le_maxConstraintViolation π u j).trans h
  · intro h
    simp only [maxConstraintViolation, hm, dite_true]
    exact Finset.sup'_le _ _ fun j _ ↦ h j

/-- Joint continuity of `(π, u) ↦ P.maxConstraintViolation π u`. -/
lemma continuous_maxConstraintViolation :
    Continuous (fun p : AffineDecisionRule n_x n_u × EuclideanSpace ℝ (Fin n_u) ↦
      P.maxConstraintViolation p.1 p.2) := by
  by_cases hm : 0 < m
  · have hsup : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
        Continuous (fun p : AffineDecisionRule n_x n_u × EuclideanSpace ℝ (Fin n_u) ↦
          s.sup' hs (fun j : Fin m ↦ P.constraintResidual p.1 p.2 j)) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton j =>
        simpa using P.continuous_constraintResidual j
      | cons j t hj ht ih =>
        have hEq : (fun p : AffineDecisionRule n_x n_u × EuclideanSpace ℝ (Fin n_u) ↦
            (t.cons j hj).sup' (Finset.cons_nonempty hj)
              (fun k ↦ P.constraintResidual p.1 p.2 k)) =
            fun p ↦ max (P.constraintResidual p.1 p.2 j)
              (t.sup' ht (fun k ↦ P.constraintResidual p.1 p.2 k)) := by
          ext p
          exact Finset.sup'_cons ht (f := fun k ↦ P.constraintResidual p.1 p.2 k)
        rw [hEq]
        exact (P.continuous_constraintResidual j).max ih
    have heq : (fun p : AffineDecisionRule n_x n_u × EuclideanSpace ℝ (Fin n_u) ↦
        P.maxConstraintViolation p.1 p.2) =
        fun p ↦ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          (fun j : Fin m ↦ P.constraintResidual p.1 p.2 j) := by
      ext p; simp [maxConstraintViolation, hm]
    rw [heq]
    exact hsup Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  · have heq : (fun p : AffineDecisionRule n_x n_u × EuclideanSpace ℝ (Fin n_u) ↦
        P.maxConstraintViolation p.1 p.2) = fun _ ↦ 0 := by
      ext p; simp [maxConstraintViolation, hm]
    rw [heq]
    exact continuous_const

/-- Lower-level feasible set mapping `F(u) = {x ∈ X | ∀ j, (A x - b(u))_j ≤ 0}`. -/
def lowerLevelFeasible (u : EuclideanSpace ℝ (Fin n_u)) : Set (EuclideanSpace ℝ (Fin n_x)) :=
  {x ∈ P.X | ∀ j : Fin m, (P.A *ᵥ x.ofLp) j ≤ P.rhs u j}

/-- Membership characterization for `lowerLevelFeasible`. -/
@[simp, grind =]
lemma mem_lowerLevelFeasible_iff {u : EuclideanSpace ℝ (Fin n_u)}
    {x : EuclideanSpace ℝ (Fin n_x)} :
    x ∈ P.lowerLevelFeasible u ↔ x ∈ P.X ∧ ∀ j : Fin m, (P.A *ᵥ x.ofLp) j ≤ P.rhs u j :=
  Iff.rfl

/-- Lower-level optimal value mapping `φ(u) = inf_{x ∈ F(u)} f(x)`. -/
noncomputable def optimalValue (u : EuclideanSpace ℝ (Fin n_u)) : ℝ :=
  sInf (P.f '' P.lowerLevelFeasible u)

/-- Definitional unfolding of `optimalValue`. -/
lemma optimalValue_def (u : EuclideanSpace ℝ (Fin n_u)) :
    P.optimalValue u = sInf (P.f '' P.lowerLevelFeasible u) := rfl

/-- Regret of decision rule `π` in scenario `u`: `r(π, u) = f^π(π, u) - φ(u)`. -/
noncomputable def regret (π : AffineDecisionRule n_x n_u) (u : EuclideanSpace ℝ (Fin n_u)) : ℝ :=
  P.objectiveInPi π u - P.optimalValue u

/-- Definitional unfolding of `regret`. -/
lemma regret_def (π : AffineDecisionRule n_x n_u) (u : EuclideanSpace ℝ (Fin n_u)) :
    P.regret π u = P.objectiveInPi π u - P.optimalValue u := rfl

/-- Pointwise feasibility of decision rule `π` at scenario `u`: `A^π(u) π ≤ b(u)`. -/
def IsFeasibleAt (π : AffineDecisionRule n_x n_u) (u : EuclideanSpace ℝ (Fin n_u)) : Prop :=
  ∀ j : Fin m, P.constraintResidual π u j ≤ 0

lemma isFeasibleAt_iff_residual {π : AffineDecisionRule n_x n_u}
    {u : EuclideanSpace ℝ (Fin n_u)} :
    P.IsFeasibleAt π u ↔ ∀ j : Fin m, P.constraintResidual π u j ≤ 0 :=
  Iff.rfl

/-- Membership equivalence for `IsFeasibleAt`. -/
@[simp, grind =]
lemma isFeasibleAt_iff {π : AffineDecisionRule n_x n_u} {u : EuclideanSpace ℝ (Fin n_u)} :
    P.IsFeasibleAt π u ↔ ∀ j : Fin m, (P.A *ᵥ (π.eval u).ofLp) j ≤ P.rhs u j := by
  simp [IsFeasibleAt, constraintResidual]

/-- When `π` is feasible at `u` and `π.eval u ∈ P.X`, `π.eval u ∈ P.lowerLevelFeasible u`. -/
lemma eval_mem_lowerLevelFeasible {π : AffineDecisionRule n_x n_u}
    {u : EuclideanSpace ℝ (Fin n_u)} (hX : π.eval u ∈ P.X) (hfeas : P.IsFeasibleAt π u) :
    π.eval u ∈ P.lowerLevelFeasible u :=
  ⟨hX, (P.isFeasibleAt_iff).mp hfeas⟩

/-- Feasible set `F(U_dot) = {π ∈ X^π | ∀ u ∈ U_dot, A^π(u) π ≤ b(u)}` for a subset `U_dot ⊆ U`. -/
def discretizedFeasibleSet (Udot : Set (EuclideanSpace ℝ (Fin n_u))) :
    Set (AffineDecisionRule n_x n_u) :=
  {π ∈ P.XPi | ∀ u ∈ Udot, P.IsFeasibleAt π u}

/-- Full semi-infinite feasible set `F^* = {π ∈ X^π | ∀ u ∈ U, A^π(u) π ≤ b(u)}`. -/
def feasibleSet : Set (AffineDecisionRule n_x n_u) :=
  P.discretizedFeasibleSet P.U

/-- Membership in `discretizedFeasibleSet`. -/
@[simp, grind =]
lemma mem_discretizedFeasibleSet_iff {Udot : Set (EuclideanSpace ℝ (Fin n_u))}
    {π : AffineDecisionRule n_x n_u} :
    π ∈ P.discretizedFeasibleSet Udot ↔ π ∈ P.XPi ∧ ∀ u ∈ Udot, P.IsFeasibleAt π u :=
  Iff.rfl

/-- Membership in `feasibleSet`. -/
@[simp, grind =]
lemma mem_feasibleSet_iff {π : AffineDecisionRule n_x n_u} :
    π ∈ P.feasibleSet ↔ π ∈ P.XPi ∧ ∀ u ∈ P.U, P.IsFeasibleAt π u :=
  Iff.rfl

/-- Antitonicity of discretized feasible sets: `U₁ ⊆ U₂ → F(U₂) ⊆ F(U₁)`. -/
lemma discretizedFeasibleSet_anti {U₁ U₂ : Set (EuclideanSpace ℝ (Fin n_u))} (h : U₁ ⊆ U₂) :
    P.discretizedFeasibleSet U₂ ⊆ P.discretizedFeasibleSet U₁ :=
  fun _ hπ ↦ ⟨hπ.1, fun u hu ↦ hπ.2 u (h hu)⟩

/-- Worst-case regret of `π` over a subset `Udot ⊆ U`:
`R_{Udot}(π) = sup_{u ∈ Udot} r(π, u)`. -/
noncomputable def discretizedMaxRegret (Udot : Set (EuclideanSpace ℝ (Fin n_u)))
    (π : AffineDecisionRule n_x n_u) : ℝ :=
  sSup (P.regret π '' Udot)

lemma discretizedMaxRegret_def (Udot : Set (EuclideanSpace ℝ (Fin n_u)))
    (π : AffineDecisionRule n_x n_u) :
    P.discretizedMaxRegret Udot π = sSup (P.regret π '' Udot) := rfl

/-- Worst-case regret of `π` over the full uncertainty set `U`:
`R(π) = sup_{u ∈ U} r(π, u)`. -/
noncomputable def maxRegret (π : AffineDecisionRule n_x n_u) : ℝ :=
  P.discretizedMaxRegret P.U π

lemma maxRegret_def (π : AffineDecisionRule n_x n_u) :
    P.maxRegret π = sSup (P.regret π '' P.U) := rfl

/-- Optimal objective value of the discretized min-max-regret problem `P_{Min-Max-Regret}(Udot)`. -/
noncomputable def discretizedOptimalRegret (Udot : Set (EuclideanSpace ℝ (Fin n_u))) : ℝ :=
  sInf (P.discretizedMaxRegret Udot '' P.discretizedFeasibleSet Udot)

lemma discretizedOptimalRegret_def (Udot : Set (EuclideanSpace ℝ (Fin n_u))) :
    P.discretizedOptimalRegret Udot =
      sInf (P.discretizedMaxRegret Udot '' P.discretizedFeasibleSet Udot) := rfl

/-- Global optimal objective value `r^*` of `P_{Min-Max-Regret}`. -/
noncomputable def globalOptimalRegret : ℝ :=
  sInf (P.maxRegret '' P.feasibleSet)

lemma globalOptimalRegret_def :
    P.globalOptimalRegret = sInf (P.maxRegret '' P.feasibleSet) := rfl

/-- Global optimality predicate for `P_{Min-Max-Regret}`:
`π* ∈ F^*` and `R(π*) ≤ R(π)` for all `π ∈ F^*`. -/
def IsGlobalOptimal (π : AffineDecisionRule n_x n_u) : Prop :=
  π ∈ P.feasibleSet ∧ IsMinOn P.maxRegret P.feasibleSet π

@[simp, grind =]
lemma isGlobalOptimal_iff {π : AffineDecisionRule n_x n_u} :
    P.IsGlobalOptimal π ↔ π ∈ P.feasibleSet ∧ IsMinOn P.maxRegret P.feasibleSet π :=
  Iff.rfl

/-- Optimal solution predicate for the discretized problem `P_{Min-Max-Regret}(Udot)`. -/
def IsDiscretizedOptimal (Udot : Set (EuclideanSpace ℝ (Fin n_u)))
    (π : AffineDecisionRule n_x n_u) : Prop :=
  π ∈ P.discretizedFeasibleSet Udot ∧
    IsMinOn (P.discretizedMaxRegret Udot) (P.discretizedFeasibleSet Udot) π

@[simp, grind =]
lemma isDiscretizedOptimal_iff {Udot : Set (EuclideanSpace ℝ (Fin n_u))}
    {π : AffineDecisionRule n_x n_u} :
    P.IsDiscretizedOptimal Udot π ↔
      π ∈ P.discretizedFeasibleSet Udot ∧
        IsMinOn (P.discretizedMaxRegret Udot) (P.discretizedFeasibleSet Udot) π :=
  Iff.rfl

/-- Solution predicate for the Stage 2 max-infeasibility problem `P_{Max-Infeasibility}(π, U)`. -/
def IsMaxInfeasibilitySol (π : AffineDecisionRule n_x n_u)
    (u : EuclideanSpace ℝ (Fin n_u)) : Prop :=
  u ∈ P.U ∧ IsMaxOn (P.maxConstraintViolation π) P.U u

@[simp, grind =]
lemma isMaxInfeasibilitySol_iff {π : AffineDecisionRule n_x n_u}
    {u : EuclideanSpace ℝ (Fin n_u)} :
    P.IsMaxInfeasibilitySol π u ↔ u ∈ P.U ∧ IsMaxOn (P.maxConstraintViolation π) P.U u :=
  Iff.rfl

/-- Solution predicate for the Stage 3 max-regret problem `P_{Max-Regret}(π, U)`. -/
def IsMaxRegretSol (π : AffineDecisionRule n_x n_u)
    (u : EuclideanSpace ℝ (Fin n_u)) : Prop :=
  u ∈ P.U ∧ IsMaxOn (P.regret π) P.U u

@[simp, grind =]
lemma isMaxRegretSol_iff {π : AffineDecisionRule n_x n_u} {u : EuclideanSpace ℝ (Fin n_u)} :
    P.IsMaxRegretSol π u ↔ u ∈ P.U ∧ IsMaxOn (P.regret π) P.U u :=
  Iff.rfl

/-- Feasibility criterion at `(π, u)`: `max_{1 ≤ j ≤ m} (A^π(u) π - b(u))_j ≤ 0`. -/
def SatisfiesFeasibilityCriterion (π : AffineDecisionRule n_x n_u)
    (u : EuclideanSpace ℝ (Fin n_u)) : Prop :=
  P.maxConstraintViolation π u ≤ 0

/-- Definitional equivalence for `SatisfiesFeasibilityCriterion`. -/
@[simp, grind =]
lemma satisfiesFeasibilityCriterion_iff {π : AffineDecisionRule n_x n_u}
    {u : EuclideanSpace ℝ (Fin n_u)} :
    P.SatisfiesFeasibilityCriterion π u ↔ P.maxConstraintViolation π u ≤ 0 :=
  Iff.rfl

/-- If `u` solves `P_{Max-Infeasibility}(π, U)` and `(π, u)` satisfies the feasibility criterion,
then `π` is feasible for every `v ∈ P.U`. -/
theorem forall_isFeasibleAt_of_feasibilityCriterion {π : AffineDecisionRule n_x n_u}
    {u : EuclideanSpace ℝ (Fin n_u)} (hmax : P.IsMaxInfeasibilitySol π u)
    (hcrit : P.SatisfiesFeasibilityCriterion π u) :
    ∀ v ∈ P.U, P.IsFeasibleAt π v := by
  intro v hv j
  calc P.constraintResidual π v j
      ≤ P.maxConstraintViolation π v := P.constraintResidual_le_maxConstraintViolation π v j
    _ ≤ P.maxConstraintViolation π u := hmax.2 hv
    _ ≤ 0 := hcrit

/-- `ε`-termination criterion at `(Udot, π, u)`: `r(π, u) - R_{Udot}(π) < ε`. -/
def SatisfiesEpsTerminationCriterion (Udot : Set (EuclideanSpace ℝ (Fin n_u)))
    (π : AffineDecisionRule n_x n_u) (u : EuclideanSpace ℝ (Fin n_u)) (ε : ℝ) : Prop :=
  P.regret π u - P.discretizedMaxRegret Udot π < ε

/-- Definitional equivalence for `SatisfiesEpsTerminationCriterion`. -/
@[simp, grind =]
lemma satisfiesEpsTerminationCriterion_iff {Udot : Set (EuclideanSpace ℝ (Fin n_u))}
    {π : AffineDecisionRule n_x n_u} {u : EuclideanSpace ℝ (Fin n_u)} {ε : ℝ} :
    P.SatisfiesEpsTerminationCriterion Udot π u ε ↔
      P.regret π u - P.discretizedMaxRegret Udot π < ε :=
  Iff.rfl

/-- Local order-`p` growth condition at `πStar`: `πStar ∈ F^*` and there exist `c > 0` and a
neighborhood `V ∈ 𝓝 πStar` such that `c * dist π πStar ^ p ≤ R(π) - R(πStar)` for all
`π ∈ V ∩ F^*`. -/
def IsSolutionOfOrder (p : ℕ) (πStar : AffineDecisionRule n_x n_u) : Prop :=
  πStar ∈ P.feasibleSet ∧
    ∃ c > 0, ∃ V ∈ 𝓝 πStar, ∀ π ∈ V ∩ P.feasibleSet,
      c * dist π πStar ^ p ≤ P.maxRegret π - P.maxRegret πStar

/-- Definitional unfolding of `IsSolutionOfOrder`. -/
lemma isSolutionOfOrder_def (p : ℕ) (πStar : AffineDecisionRule n_x n_u) :
    P.IsSolutionOfOrder p πStar =
      (πStar ∈ P.feasibleSet ∧
        ∃ c > 0, ∃ V ∈ 𝓝 πStar, ∀ π ∈ V ∩ P.feasibleSet,
          c * dist π πStar ^ p ≤ P.maxRegret π - P.maxRegret πStar) := rfl

/-- Membership characterization for `IsSolutionOfOrder`. -/
@[simp, grind =]
lemma isSolutionOfOrder_iff (p : ℕ) (πStar : AffineDecisionRule n_x n_u) :
    P.IsSolutionOfOrder p πStar ↔
      πStar ∈ P.feasibleSet ∧
        ∃ c > 0, ∃ V ∈ 𝓝 πStar, ∀ π ∈ V ∩ P.feasibleSet,
          c * dist π πStar ^ p ≤ P.maxRegret π - P.maxRegret πStar :=
  Iff.rfl

/-- Adaptive three-stage execution trace: models an infinite sequence of discretizations
`Udot k ⊆ U`, Stage-1 optimal decision rules `πSeq k`, Stage-2 max-infeasibility scenarios
`uFeas k ∈ U`, and added scenarios `uSeq k ∈ U`, where:
- `Udot 0` is a nonempty subset of `P.U`,
- `Udot (k + 1) = Udot k ∪ {uSeq k}`,
- `πSeq k` solves `P_{Min-Max-Regret}(Udot k)`,
- `uFeas k` solves `P_{Max-Infeasibility}(πSeq k, U)`,
- if `(πSeq k, uFeas k)` violates the feasibility criterion, then `uSeq k = uFeas k` (Stage 2);
- if `(πSeq k, uFeas k)` satisfies the feasibility criterion, then `uSeq k` solves
  `P_{Max-Regret}(πSeq k, U)` (Stage 3). -/
structure IsThreeStageTrace
    (Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u)))
    (πSeq : ℕ → AffineDecisionRule n_x n_u)
    (uFeas : ℕ → EuclideanSpace ℝ (Fin n_u))
    (uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)) : Prop where
  /-- The initial discretization `Udot 0` is nonempty. -/
  init_nonempty : (Udot 0).Nonempty
  /-- The initial discretization `Udot 0` is contained in `P.U`. -/
  init_subset : Udot 0 ⊆ P.U
  /-- Successive augmentation `Udot (k + 1) = Udot k ∪ {uSeq k}`. -/
  step_discretization : ∀ k, Udot (k + 1) = Udot k ∪ {uSeq k}
  /-- Stage 1: `πSeq k` solves `P_{Min-Max-Regret}(Udot k)`. -/
  stage1_opt : ∀ k, P.IsDiscretizedOptimal (Udot k) (πSeq k)
  /-- Stage 2: `uFeas k` solves `P_{Max-Infeasibility}(πSeq k, U)`. -/
  stage2_maxInfeas : ∀ k, P.IsMaxInfeasibilitySol (πSeq k) (uFeas k)
  /-- Stage 2 branch: when feasibility criterion fails, `uSeq k = uFeas k`. -/
  stage2_infeasible_branch : ∀ k,
    ¬ P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k) → uSeq k = uFeas k
  /-- Stage 3 branch: when feasibility criterion holds, `uSeq k` solves
  `P_{Max-Regret}(πSeq k, U)`. -/
  stage3_feasible_branch : ∀ k,
    P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k) → P.IsMaxRegretSol (πSeq k) (uSeq k)

variable {P}

/-- Every added scenario `uSeq k` in a three-stage trace belongs to `P.U`. -/
lemma IsThreeStageTrace.uSeq_mem_U {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq) (k : ℕ) :
    uSeq k ∈ P.U := by
  by_cases hcrit : P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k)
  · exact (h.stage3_feasible_branch k hcrit).1
  · rw [h.stage2_infeasible_branch k hcrit]
    exact (h.stage2_maxInfeas k).1

/-- Monotonicity of discretizations `k₁ ≤ k₂ → Udot k₁ ⊆ Udot k₂`. -/
lemma IsThreeStageTrace.Udot_mono {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq) :
    Monotone Udot :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [h.step_discretization k]
    exact Set.subset_union_left

/-- Every discretization `Udot k` is nonempty. -/
lemma IsThreeStageTrace.Udot_nonempty {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq) (k : ℕ) :
    (Udot k).Nonempty :=
  h.init_nonempty.mono (h.Udot_mono (Nat.zero_le k))

/-- Every discretization `Udot k` is a subset of `P.U`. -/
lemma IsThreeStageTrace.Udot_subset_U {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq) (k : ℕ) :
    Udot k ⊆ P.U := by
  induction k with
  | zero => exact h.init_subset
  | succ k ih =>
    rw [h.step_discretization k]
    exact Set.union_subset ih (Set.singleton_subset_iff.mpr (h.uSeq_mem_U k))

/-- For all `k < k'`, the scenario `uSeq k` belongs to `Udot k'`. -/
lemma IsThreeStageTrace.uSeq_mem_Udot_of_lt {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))}
    {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)}
    (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq) {k k' : ℕ} (hk : k < k') :
    uSeq k ∈ Udot k' := by
  have h1 : uSeq k ∈ Udot (k + 1) := by
    rw [h.step_discretization k]
    exact Set.mem_union_right _ (Set.mem_singleton _)
  exact h.Udot_mono (Nat.succ_le_of_lt hk) h1

end AdjustableMinMaxRegretProblem

end ProblemStructure

end Papers.arxiv_2411_19174
