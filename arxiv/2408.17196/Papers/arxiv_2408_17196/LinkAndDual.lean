module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Guseva, Ilya Sklonin, Irina
   Podlipnova, Demyan Yarmoshik, Alexander Gasnikov, "An Equilibrium Dynamic Traffic Assignment
   Model with Linear Programming Formulation", arXiv:2408.17196, https://arxiv.org/abs/2408.17196.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17196.EquilibriumLP
public import Papers.arxiv_2408_17196.TimeExpandedNetwork

import Papers.arxiv_2408_17196.ToyExample
import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Link-Based Formulation, Column-Generation Optimality, Lagrangian Duality, and Integration

Formalizes the algorithmic reformulations of the minimum-cost multicommodity flow (MCMF) linear
program for equilibrium dynamic traffic assignment and integrates the equilibrium, VI, path-LP,
link-LP, and Lagrangian dual formulations on `(TimeExpandedVertex, TimeExpandedHom)`:
1. **Link-based MCMF**: `OriginLinkFlow`, `linkTravelCost`, Kirchhoff flow conservation
   (`kirchhoffRhs`, `IsFeasibleLinkFlow`), projection `pathToOriginLinkFlow`, and path–cycle
   decomposition (`exists_feasiblePathFlow_le_of_isFeasibleLinkFlow`,
   `exists_isOptimalLinkFlow_iff_exists_isLPMinPathFlow`).
2. **Column generation and Lagrangian duality**: `IsDemandSimplexFlow`, `capacityLagrangian`,
   `allOrNothingPathFlow`, `dualObjective` (`isLeast_capacityLagrangian_demandSimplexFlows`,
   `dualObjective_supergradient_ineq`), KKT/reduced-cost saddle-point equivalence
   (`isCapacitySaddlePoint_iff_kkt`, `penalized_pathCost_eq_of_isCapacitySaddlePoint`), and strong
   LP duality (`exists_isCapacitySaddlePoint_of_isLPMinPathFlow`,
   `sSup_dualObjective_eq_sInf_totalTravelCost`).
3. **Time-expanded integration**: `origTE`, `destTE`, junction-capacity reduction
   (`isFeasiblePathFlow_timeExpandedCap_iff_junctionCap`), cycle-free decomposition
   (`exists_feasiblePathFlow_eq_of_isFeasibleLinkFlow_timeExpanded`), integrated existence and
   duality (`timeExpanded_equilibrium_lp_duality`), and a multi-period witness on
   `multiODBottleneckNetwork` with `arrivalPenalty` (`bottleneck_timeExpanded_pipeline_witness`).

## Main declarations

* `Papers.arxiv_2408_17196.OriginLinkFlow`, `Papers.arxiv_2408_17196.linkTravelCost`,
  `Papers.arxiv_2408_17196.kirchhoffRhs`, `Papers.arxiv_2408_17196.IsFeasibleLinkFlow`,
  `Papers.arxiv_2408_17196.feasibleLinkFlows`, `Papers.arxiv_2408_17196.IsOptimalLinkFlow`,
  `Papers.arxiv_2408_17196.pathToOriginLinkFlow`,
  `Papers.arxiv_2408_17196.exists_feasiblePathFlow_le_of_isFeasibleLinkFlow`,
  `Papers.arxiv_2408_17196.exists_feasiblePathFlow_eq_of_isFeasibleLinkFlow_of_isAcyclic`,
  `Papers.arxiv_2408_17196.isOptimalLinkFlow_pathToOriginLinkFlow`,
  `Papers.arxiv_2408_17196.exists_isLPMinPathFlow_of_isOptimalLinkFlow`,
  `Papers.arxiv_2408_17196.exists_isOptimalLinkFlow_iff_exists_isLPMinPathFlow`.
* `Papers.arxiv_2408_17196.IsDemandSimplexFlow`, `Papers.arxiv_2408_17196.demandSimplexFlows`,
  `Papers.arxiv_2408_17196.capacityLagrangian`, `Papers.arxiv_2408_17196.allOrNothingPathFlow`,
  `Papers.arxiv_2408_17196.dualObjective`,
  `Papers.arxiv_2408_17196.isLeast_capacityLagrangian_demandSimplexFlows`,
  `Papers.arxiv_2408_17196.dualObjective_supergradient_ineq`,
  `Papers.arxiv_2408_17196.IsCapacitySaddlePoint`,
  `Papers.arxiv_2408_17196.isCapacitySaddlePoint_iff_kkt`,
  `Papers.arxiv_2408_17196.penalized_pathCost_eq_of_isCapacitySaddlePoint`,
  `Papers.arxiv_2408_17196.exists_isCapacitySaddlePoint_of_isLPMinPathFlow`,
  `Papers.arxiv_2408_17196.isLPMinPathFlow_iff_exists_isCapacitySaddlePoint`,
  `Papers.arxiv_2408_17196.isLPMinPathFlow_iff_exists_dual_kkt`,
  `Papers.arxiv_2408_17196.sSup_dualObjective_eq_sInf_totalTravelCost`.
* `Papers.arxiv_2408_17196.origTE`, `Papers.arxiv_2408_17196.destTE`,
  `Papers.arxiv_2408_17196.isFeasiblePathFlow_timeExpandedCap_iff_junctionCap`,
  `Papers.arxiv_2408_17196.isFeasiblePathFlow_timeExpandedCap_iff_withTop`,
  `Papers.arxiv_2408_17196.isAvailablePath_timeExpandedCap_iff_junctionCap`,
  `Papers.arxiv_2408_17196.isAvailablePath_timeExpandedCap_iff_withTop`,
  `Papers.arxiv_2408_17196.isEquilibriumPathFlow_timeExpandedCap_iff_withTop`,
  `Papers.arxiv_2408_17196.exists_feasiblePathFlow_eq_of_isFeasibleLinkFlow_timeExpanded`,
  `Papers.arxiv_2408_17196.timeExpanded_equilibrium_lp_duality`,
  `Papers.arxiv_2408_17196.bottleneck_timeExpanded_pipeline_witness`.

## Source correspondence

Formalizes Section 4 ("Algorithmic Approaches") of `main.tex`
(`arXiv:2408.17196v1`, lines 491–561) and connects it with Section 3
("Mathematical Formulation in Discrete Time"):
* Section 4.1 ("Link-Based", capacity constraints and Kirchhoff flow conservation):
  `OriginLinkFlow`, `linkTravelCost`, `kirchhoffRhs`, `IsFeasibleLinkFlow`, `IsOptimalLinkFlow`,
  `pathToOriginLinkFlow`, `exists_feasiblePathFlow_le_of_isFeasibleLinkFlow`,
  `exists_isOptimalLinkFlow_iff_exists_isLPMinPathFlow`.
* Section 4.2 ("Column Generation"): `isCapacitySaddlePoint_iff_kkt`,
  `penalized_pathCost_eq_of_isCapacitySaddlePoint`, `isLPMinPathFlow_iff_exists_dual_kkt`.
* Section 4.3 ("Dual Subgradient Methods"): `IsDemandSimplexFlow`, `capacityLagrangian`,
  `allOrNothingPathFlow`, `dualObjective`, `isLeast_capacityLagrangian_demandSimplexFlows`,
  `dualObjective_supergradient_ineq`, `IsCapacitySaddlePoint`,
  `exists_isCapacitySaddlePoint_of_isLPMinPathFlow`, `sSup_dualObjective_eq_sInf_totalTravelCost`.
* Integrated time-expanded dynamic traffic theorem: `timeExpanded_equilibrium_lp_duality`,
  `bottleneck_timeExpanded_pipeline_witness`.
-/

public section
namespace Papers.arxiv_2408_17196
open Finset
open scoped Matrix

section CostHelpers
variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
private lemma assignmentCost_comm (c f : TauCeti.Assignment Q ℝ) :
    TauCeti.assignmentCost c f = TauCeti.assignmentCost f c := by
  simp only [TauCeti.assignmentCost_def, smul_eq_mul, mul_comm]
private lemma assignmentCost_nonneg {c f : TauCeti.Assignment Q ℝ} (hc : 0 ≤ c) (hf : 0 ≤ f) :
    0 ≤ TauCeti.assignmentCost c f := by
  rw [TauCeti.assignmentCost_def]
  exact sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ sum_nonneg fun e _ ↦
    mul_nonneg (hf u v e) (hc u v e)
private lemma assignmentCost_mono_right {c f g : TauCeti.Assignment Q ℝ} (hc : 0 ≤ c) (h : f ≤ g) :
    TauCeti.assignmentCost c f ≤ TauCeti.assignmentCost c g := by
  rw [TauCeti.assignmentCost_def, TauCeti.assignmentCost_def]
  exact sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_right (h u v e) (hc u v e)
private lemma assignmentCost_eq_zero_iff_of_nonneg {c f : TauCeti.Assignment Q ℝ}
    (hc : 0 ≤ c) (hf : 0 ≤ f) :
    TauCeti.assignmentCost c f = 0 ↔ ∀ ⦃u v : V⦄ (e : Q u v), c e * f e = 0 := by
  rw [TauCeti.assignmentCost_def]; simp only [smul_eq_mul]
  rw [sum_eq_zero_iff_of_nonneg fun u _ ↦ sum_nonneg fun v _ ↦
    sum_nonneg fun e _ ↦ mul_nonneg (hf u v e) (hc u v e)]
  refine ⟨fun h u v e ↦ ?_, fun h u _ ↦ sum_eq_zero fun v _ ↦ sum_eq_zero fun e _ ↦ by
    rw [mul_comm, h e]⟩
  have hv := (sum_eq_zero_iff_of_nonneg fun v' _ ↦ sum_nonneg fun e' _ ↦
    mul_nonneg (hf u v' e') (hc u v' e')).mp (h u (mem_univ u)) v (mem_univ v)
  have he := (sum_eq_zero_iff_of_nonneg fun e' _ ↦
    mul_nonneg (hf u v e') (hc u v e')).mp hv e (mem_univ e)
  rwa [mul_comm]
end CostHelpers

/-! ### Link-based multicommodity flow formulation -/
section LinkBased
variable {V : Type*} {Q : V → V → Type*} {I J : Type*}
/-- An origin-based link flow assigning `f i e` on each arrow `e` for every origin `i : I`. -/
abbrev OriginLinkFlow (Q : V → V → Type*) (I : Type*) := I → TauCeti.Assignment Q ℝ

section LinkCost
variable [Fintype V] [∀ u v, Fintype (Q u v)] [Fintype I]
/-- Total travel cost of an origin-based link flow `f` under link travel costs `cost`. -/
@[expose] def linkTravelCost (cost : TauCeti.Assignment Q ℝ) (f : OriginLinkFlow Q I) : ℝ :=
  TauCeti.assignmentCost cost (TauCeti.totalArcFlow f)
theorem linkTravelCost_def (cost : TauCeti.Assignment Q ℝ) (f : OriginLinkFlow Q I) :
    linkTravelCost cost f = TauCeti.assignmentCost cost (TauCeti.totalArcFlow f) := rfl
@[simp] theorem linkTravelCost_zero (cost : TauCeti.Assignment Q ℝ) :
    linkTravelCost cost (0 : OriginLinkFlow Q I) = 0 := by
  rw [linkTravelCost_def, TauCeti.totalArcFlow_zero, TauCeti.assignmentCost_zero_right]
@[simp] theorem linkTravelCost_add (cost : TauCeti.Assignment Q ℝ) (f g : OriginLinkFlow Q I) :
    linkTravelCost cost (f + g) = linkTravelCost cost f + linkTravelCost cost g := by
  rw [linkTravelCost_def, TauCeti.totalArcFlow_add, TauCeti.assignmentCost_add_right,
    linkTravelCost_def, linkTravelCost_def]
@[simp] theorem linkTravelCost_smul (cost : TauCeti.Assignment Q ℝ) (c : ℝ)
    (f : OriginLinkFlow Q I) : linkTravelCost cost (c • f) = c * linkTravelCost cost f := by
  have hsmul : TauCeti.totalArcFlow (c • f) = c • TauCeti.totalArcFlow f := by
    funext u v e; simp [TauCeti.totalArcFlow_apply, mul_sum]
  rw [linkTravelCost_def, hsmul, TauCeti.assignmentCost_smul_right, smul_eq_mul, linkTravelCost_def]
/-- Monotonicity of `linkTravelCost` under nonnegative link travel costs. -/
theorem linkTravelCost_mono {cost : TauCeti.Assignment Q ℝ} (hcost : 0 ≤ cost)
    {f g : OriginLinkFlow Q I} (hfg : ∀ i, f i ≤ g i) :
    linkTravelCost cost f ≤ linkTravelCost cost g :=
  assignmentCost_mono_right hcost (TauCeti.totalArcFlow_mono hfg)
end LinkCost

section Kirchhoff
variable [Fintype J]
/-- Net-outflow right-hand side of Kirchhoff's current law for origin `i` at vertex `v`. -/
@[expose] noncomputable def kirchhoffRhs (orig : I → V) (dest : J → V) (demand : I → J → ℝ)
    (i : I) (v : V) : ℝ := by
  classical exact (if v = orig i then ∑ j : J, demand i j else 0) -
    ∑ j ∈ univ.filter (fun j ↦ dest j = v), demand i j
theorem kirchhoffRhs_def (orig : I → V) (dest : J → V) (demand : I → J → ℝ) (i : I) (v : V) :
    kirchhoffRhs orig dest demand i v = (by classical
      exact (if v = orig i then ∑ j : J, demand i j else 0) -
        ∑ j ∈ univ.filter (fun j ↦ dest j = v), demand i j) := rfl
/-- Explicit decidable formula for `kirchhoffRhs` when `V` carries `DecidableEq`. -/
theorem kirchhoffRhs_eq_ite [DecidableEq V] (orig : I → V) (dest : J → V) (demand : I → J → ℝ)
    (i : I) (v : V) : kirchhoffRhs orig dest demand i v =
      (if v = orig i then ∑ j : J, demand i j else 0) -
        ∑ j ∈ univ.filter (fun j ↦ dest j = v), demand i j := by
  classical rw [kirchhoffRhs_def]; congr 1
  · split_ifs <;> rfl
  · exact sum_congr (filter_congr_decidable _ _ _) fun _ _ ↦ rfl
/-- At `orig i`, when disjoint from `dest`, `kirchhoffRhs` equals `∑ j, demand i j`. -/
theorem kirchhoffRhs_orig {orig : I → V} {dest : J → V} (demand : I → J → ℝ) (i : I)
    (hdisj : ∀ j, orig i ≠ dest j) :
    kirchhoffRhs orig dest demand i (orig i) = ∑ j : J, demand i j := by
  classical
  rw [kirchhoffRhs_def]
  have hemp : univ.filter (fun j ↦ dest j = orig i) = ∅ :=
    filter_eq_empty_iff.mpr fun j _ h ↦ hdisj j h.symm
  simp [hemp]
/-- At `dest j`, when `dest` is injective and `orig i ≠ dest j`, `kirchhoffRhs` equals
`-demand i j`. -/
theorem kirchhoffRhs_dest {orig : I → V} {dest : J → V} (demand : I → J → ℝ) (i : I) (j : J)
    (hdest : Function.Injective dest) (hdisj : orig i ≠ dest j) :
    kirchhoffRhs orig dest demand i (dest j) = -demand i j := by
  classical
  rw [kirchhoffRhs_def]
  have hfilt : univ.filter (fun j' ↦ dest j' = dest j) = {j} := by ext j'; simp [hdest.eq_iff]
  simp [hdisj.symm, hfilt]
/-- At any vertex `v` distinct from `orig i` and every `dest j`, `kirchhoffRhs` vanishes. -/
theorem kirchhoffRhs_other {orig : I → V} {dest : J → V} (demand : I → J → ℝ) (i : I) {v : V}
    (hv_orig : v ≠ orig i) (hv_dest : ∀ j, v ≠ dest j) :
    kirchhoffRhs orig dest demand i v = 0 := by
  classical
  rw [kirchhoffRhs_def]
  have hemp : univ.filter (fun j ↦ dest j = v) = ∅ :=
    filter_eq_empty_iff.mpr fun j _ h ↦ hv_dest j h.symm
  simp [hv_orig, hemp]
end Kirchhoff

section LinkFeasibility
variable [Fintype V] [∀ u v, Fintype (Q u v)] [Fintype I] [Fintype J]
/-- Feasibility of an origin-based link flow `f`: nonnegativity, aggregate arc loads bounded by
`cap`, and Kirchhoff's current law (net outflow equals `kirchhoffRhs`) for every `i` and `v`. -/
@[expose] def IsFeasibleLinkFlow (orig : I → V) (dest : J → V) (cap : TauCeti.Assignment Q ℝ)
    (demand : I → J → ℝ) (f : OriginLinkFlow Q I) : Prop :=
  (∀ i, 0 ≤ f i) ∧ TauCeti.totalArcFlow f ≤ cap ∧
    ∀ i v, TauCeti.outflowAt (f i) v - TauCeti.inflowAt (f i) v = kirchhoffRhs orig dest demand i v
theorem isFeasibleLinkFlow_def (orig : I → V) (dest : J → V) (cap : TauCeti.Assignment Q ℝ)
    (demand : I → J → ℝ) (f : OriginLinkFlow Q I) :
    IsFeasibleLinkFlow orig dest cap demand f = ((∀ i, 0 ≤ f i) ∧ TauCeti.totalArcFlow f ≤ cap ∧
      ∀ i v, TauCeti.outflowAt (f i) v - TauCeti.inflowAt (f i) v =
        kirchhoffRhs orig dest demand i v) := rfl
@[simp] theorem isFeasibleLinkFlow_iff {orig : I → V} {dest : J → V}
    {cap : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ} {f : OriginLinkFlow Q I} :
    IsFeasibleLinkFlow orig dest cap demand f ↔ (∀ i, 0 ≤ f i) ∧ TauCeti.totalArcFlow f ≤ cap ∧
      ∀ i v, TauCeti.outflowAt (f i) v - TauCeti.inflowAt (f i) v =
        kirchhoffRhs orig dest demand i v := Iff.rfl
/-- Excess-based characterization of `IsFeasibleLinkFlow`. -/
theorem isFeasibleLinkFlow_iff_excessAt {orig : I → V} {dest : J → V}
    {cap : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ} {f : OriginLinkFlow Q I} :
    IsFeasibleLinkFlow orig dest cap demand f ↔ (∀ i, 0 ≤ f i) ∧ TauCeti.totalArcFlow f ≤ cap ∧
      ∀ i v, TauCeti.excessAt (f i) v = -kirchhoffRhs orig dest demand i v := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun v ↦
    by rw [TauCeti.excessAt_eq_inflowAt_sub_outflowAt]; constructor <;> (intro; linarith)
/-- Excess form of Kirchhoff's law: `TauCeti.excessAt (f i) v = -kirchhoffRhs orig dest demand i v`.
-/
theorem IsFeasibleLinkFlow.excessAt_eq {orig : I → V} {dest : J → V} {cap : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {f : OriginLinkFlow Q I}
    (hf : IsFeasibleLinkFlow orig dest cap demand f) (i : I) (v : V) :
    TauCeti.excessAt (f i) v = -kirchhoffRhs orig dest demand i v :=
  (isFeasibleLinkFlow_iff_excessAt.mp hf).2.2 i v
/-- The feasible set of origin-based link flows. -/
@[expose] def feasibleLinkFlows (orig : I → V) (dest : J → V) (cap : TauCeti.Assignment Q ℝ)
    (demand : I → J → ℝ) : Set (OriginLinkFlow Q I) :=
  {f | IsFeasibleLinkFlow orig dest cap demand f}
theorem feasibleLinkFlows_def (orig : I → V) (dest : J → V) (cap : TauCeti.Assignment Q ℝ)
    (demand : I → J → ℝ) :
    feasibleLinkFlows orig dest cap demand = {f | IsFeasibleLinkFlow orig dest cap demand f} := rfl
@[simp] theorem mem_feasibleLinkFlows_iff {orig : I → V} {dest : J → V}
    {cap : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ} {f : OriginLinkFlow Q I} :
    f ∈ feasibleLinkFlows orig dest cap demand ↔
      IsFeasibleLinkFlow orig dest cap demand f := Iff.rfl
/-- Optimality of an origin-based link flow `f` in the link-based MCMF linear program. -/
@[expose] def IsOptimalLinkFlow (orig : I → V) (dest : J → V) (cap cost : TauCeti.Assignment Q ℝ)
    (demand : I → J → ℝ) (f : OriginLinkFlow Q I) : Prop :=
  IsFeasibleLinkFlow orig dest cap demand f ∧
    ∀ f' : OriginLinkFlow Q I, IsFeasibleLinkFlow orig dest cap demand f' →
      linkTravelCost cost f ≤ linkTravelCost cost f'
theorem isOptimalLinkFlow_def (orig : I → V) (dest : J → V) (cap cost : TauCeti.Assignment Q ℝ)
    (demand : I → J → ℝ) (f : OriginLinkFlow Q I) :
    IsOptimalLinkFlow orig dest cap cost demand f = (IsFeasibleLinkFlow orig dest cap demand f ∧
      ∀ f' : OriginLinkFlow Q I, IsFeasibleLinkFlow orig dest cap demand f' →
        linkTravelCost cost f ≤ linkTravelCost cost f') := rfl
@[simp] theorem isOptimalLinkFlow_iff {orig : I → V} {dest : J → V}
    {cap cost : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ} {f : OriginLinkFlow Q I} :
    IsOptimalLinkFlow orig dest cap cost demand f ↔ IsFeasibleLinkFlow orig dest cap demand f ∧
      ∀ f' : OriginLinkFlow Q I, IsFeasibleLinkFlow orig dest cap demand f' →
        linkTravelCost cost f ≤ linkTravelCost cost f' := Iff.rfl
end LinkFeasibility

section PathProjectionBasic
variable [Finite V] [∀ u v, Finite (Q u v)] [Fintype J] {orig : I → V} {dest : J → V}
/-- Projection of a multi-commodity path flow `x` to an origin-based link flow `f`. -/
@[expose] noncomputable def pathToOriginLinkFlow (x : PathFlow Q orig dest) : OriginLinkFlow Q I :=
  fun i ↦ TauCeti.totalArcFlow (TauCeti.pathFlowToArc (s := fun _ : J ↦ orig i) (t := dest) (x i))
theorem pathToOriginLinkFlow_def (x : PathFlow Q orig dest) :
    pathToOriginLinkFlow x = fun i ↦ TauCeti.totalArcFlow
      (TauCeti.pathFlowToArc (s := fun _ : J ↦ orig i) (t := dest) (x i)) := rfl
/-- Filtered-sum formula for `pathToOriginLinkFlow x i e`. -/
theorem pathToOriginLinkFlow_apply_eq_sum (x : PathFlow Q orig dest) (i : I) {u v : V} (e : Q u v) :
    pathToOriginLinkFlow x i e = (by classical
      exact ∑ j : J, ∑ p ∈ (TauCeti.simplePathFinset Q (orig i) (dest j)).filter
        (fun p ↦ (⟨u, v, e⟩ : Σ a b, Q a b) ∈ p.1.arrows), x i j p) := by
  classical
  change TauCeti.totalArcFlow (TauCeti.pathFlowToArc (s := fun _ : J ↦ orig i) (t := dest) (x i))
    e = _
  rw [TauCeti.totalArcFlow_apply]
  exact sum_congr rfl fun j _ ↦
    TauCeti.pathFlowToArc_apply_eq_sum_filter (s := fun _ : J ↦ orig i) (t := dest) (x i) j e
@[simp] theorem pathToOriginLinkFlow_zero :
    pathToOriginLinkFlow (0 : PathFlow Q orig dest) = 0 := by
  classical funext i u v e; change pathToOriginLinkFlow (0 : PathFlow Q orig dest) i e = 0
  rw [pathToOriginLinkFlow_apply_eq_sum]; simp
@[simp] theorem pathToOriginLinkFlow_add (x y : PathFlow Q orig dest) :
    pathToOriginLinkFlow (x + y) = pathToOriginLinkFlow x + pathToOriginLinkFlow y := by
  classical funext i u v e
  change pathToOriginLinkFlow (x + y) i e = pathToOriginLinkFlow x i e + pathToOriginLinkFlow y i e
  simp only [pathToOriginLinkFlow_apply_eq_sum, Pi.add_apply, sum_add_distrib]
/-- Summing `pathToOriginLinkFlow x` over all origins recovers `edgeLoad x`. -/
theorem totalArcFlow_pathToOriginLinkFlow [Fintype I] (x : PathFlow Q orig dest) :
    TauCeti.totalArcFlow (pathToOriginLinkFlow x) = edgeLoad x := by
  classical funext u v e; rw [TauCeti.totalArcFlow_apply, edgeLoad_apply_eq_sum]
  exact sum_congr rfl fun i _ ↦ pathToOriginLinkFlow_apply_eq_sum x i e

private lemma exists_originPathWeights_of_list [DecidableEq V]
    (hdest : Function.Injective dest) (i : I) (l : List (TauCeti.WeightedWalk Q ℝ))
    (hl : ∀ w ∈ l, w.source = orig i ∧ (∃ j : J, w.target = dest j) ∧
      w.walk.IsPath ∧ 0 ≤ w.weight) :
    ∃ xi : ∀ j : J, TauCeti.SimplePath Q (orig i) (dest j) → ℝ, (∀ j p, 0 ≤ xi j p) ∧
      (∀ j, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), xi j p =
        ((l.filter fun w ↦ w.target = dest j).map TauCeti.WeightedWalk.weight).sum) ∧
      TauCeti.totalArcFlow (TauCeti.pathFlowToArc (s := fun _ : J ↦ orig i) (t := dest) xi) =
        (l.map TauCeti.WeightedWalk.assignment).sum := by
  classical
  have hed_unit : ∀ z : PathFlow Q (fun _ : Unit ↦ orig i) dest,
      TauCeti.totalArcFlow (TauCeti.pathFlowToArc (s := fun _ : J ↦ orig i) (t := dest) (z ())) =
        edgeLoad z := fun z ↦ by
    funext u v e
    have h2 := edgeLoad_apply_eq_sum z e; rw [Fintype.sum_unique] at h2
    exact (pathToOriginLinkFlow_apply_eq_sum z () e).trans h2.symm
  induction l with
  | nil =>
    refine ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun _ ↦ by simp, ?_⟩
    funext u v e; rw [TauCeti.totalArcFlow_apply]; simp [TauCeti.pathFlowToArc_apply]
  | cons w l' ih =>
    obtain ⟨hw, hl'⟩ := List.forall_mem_cons.mp hl
    obtain ⟨xi', hxi'_nonneg, hxi'_sum, hxi'_arc⟩ := ih hl'
    obtain ⟨s', t', walk, wt⟩ := w
    rcases hw with ⟨hs', ⟨j₀, ht'⟩, hpath, hwt⟩; subst hs'; subst ht'
    let x₀ : PathFlow Q (fun _ : Unit ↦ orig i) dest :=
      addSinglePathFlow (fun _ ↦ xi') () j₀ ⟨walk, hpath⟩ wt
    refine ⟨x₀ (), fun j p ↦ ?_, fun j ↦ ?_, ?_⟩
    · dsimp [x₀]; rw [addSinglePathFlow_def]
      exact add_nonneg (hxi'_nonneg j p) (by split_ifs <;> [exact hwt; exact le_rfl])
    · have hs := sum_addSinglePathFlow (orig := fun _ : Unit ↦ orig i) (dest := dest)
        (fun _ ↦ xi') () () j₀ j ⟨walk, hpath⟩ wt
      change (∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), x₀ () j p) = _
      rw [hs, hxi'_sum j, List.filter_cons]
      by_cases hj : j = j₀
      · subst hj; simp [add_comm]
      · simp [hj, show dest j₀ ≠ dest j from fun h ↦ hj (hdest h).symm]
    · rw [hed_unit x₀, edgeLoad_addSinglePathFlow, ← hed_unit (fun _ : Unit ↦ xi'), hxi'_arc,
        List.map_cons, List.sum_cons, TauCeti.WeightedWalk.assignment_def, add_comm]
end PathProjectionBasic

section PathLinkEquiv
variable [Fintype V] [∀ u v, Fintype (Q u v)] [Fintype J] {orig : I → V} {dest : J → V}
/-- Kirchhoff net outflow of `pathToOriginLinkFlow x i` at every vertex `v`. -/
theorem outflowAt_sub_inflowAt_pathToOriginLinkFlow (x : PathFlow Q orig dest) (i : I) (v : V) :
    TauCeti.outflowAt (pathToOriginLinkFlow x i) v -
        TauCeti.inflowAt (pathToOriginLinkFlow x i) v =
      kirchhoffRhs orig dest
        (fun i' j' ↦ ∑ p ∈ TauCeti.simplePathFinset Q (orig i') (dest j'), x i' j' p) i v := by
  classical
  rw [show TauCeti.outflowAt (pathToOriginLinkFlow x i) v -
      TauCeti.inflowAt (pathToOriginLinkFlow x i) v =
      -TauCeti.excessAt (pathToOriginLinkFlow x i) v by
        rw [TauCeti.excessAt_eq_inflowAt_sub_outflowAt, neg_sub]]
  have hsum_arc : pathToOriginLinkFlow x i =
      ∑ j : J, TauCeti.pathFlowToArc (s := fun _ : J ↦ orig i) (t := dest) (x i) j := by
    funext a b e; simp [pathToOriginLinkFlow_def]
  have hex : TauCeti.excessAt (pathToOriginLinkFlow x i) v =
      ∑ j : J, TauCeti.excessAt
        (TauCeti.pathFlowToArc (s := fun _ : J ↦ orig i) (t := dest) (x i) j) v := by
    rw [hsum_arc, ← TauCeti.excessHom_apply, map_sum, Fintype.sum_apply]
    simp only [TauCeti.excessHom_apply]
  rw [hex]; simp only [TauCeti.excessAt_pathFlowToArc, sum_sub_distrib, neg_sub]
  rw [kirchhoffRhs_def]; congr 1
  · split_ifs <;> simp
  · rw [sum_filter]; exact sum_congr rfl fun j _ ↦ by
      by_cases hv : v = dest j
      · subst hv; simp
      · have hne : dest j ≠ v := Ne.symm hv; simp [hv, hne]

variable [Fintype I]
/-- The link-based travel cost of `pathToOriginLinkFlow x` equals `totalTravelCost cost x`. -/
theorem linkTravelCost_pathToOriginLinkFlow (cost : TauCeti.Assignment Q ℝ)
    (x : PathFlow Q orig dest) :
    linkTravelCost cost (pathToOriginLinkFlow x) = totalTravelCost cost x := by
  rw [linkTravelCost_def, totalArcFlow_pathToOriginLinkFlow,
    totalTravelCost_eq_assignmentCost_edgeLoad]

/-- **Path-to-link feasibility projection.** -/
theorem isFeasibleLinkFlow_pathToOriginLinkFlow {cap : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {x : PathFlow Q orig dest} (hx : IsFeasiblePathFlow cap demand x) :
    IsFeasibleLinkFlow orig dest cap demand (pathToOriginLinkFlow x) := by
  refine ⟨fun i ↦ TauCeti.totalArcFlow_nonneg fun j ↦
      TauCeti.pathFlowToArc_nonneg (hx.nonneg i) j,
    totalArcFlow_pathToOriginLinkFlow x ▸ hx.edgeLoad_le, fun i v ↦ ?_⟩
  rw [outflowAt_sub_inflowAt_pathToOriginLinkFlow,
    show (fun i' j' ↦ ∑ p ∈ TauCeti.simplePathFinset Q (orig i') (dest j'), x i' j' p) =
      demand from funext fun i' ↦ funext fun j' ↦ hx.sum_eq_demand i' j']

/-- **Origin-based link-to-path flow decomposition.** -/
theorem exists_feasiblePathFlow_le_of_isFeasibleLinkFlow {cap : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {f : OriginLinkFlow Q I}
    (hdest : Function.Injective dest) (hdisj : ∀ i j, orig i ≠ dest j)
    (hdem : ∀ i j, 0 ≤ demand i j) (hf : IsFeasibleLinkFlow orig dest cap demand f) :
    ∃ x : PathFlow Q orig dest, IsFeasiblePathFlow cap demand x ∧
      (∀ i, pathToOriginLinkFlow x i ≤ f i) ∧
      (∀ i, TauCeti.IsCirculation (f i - pathToOriginLinkFlow x i)) ∧
      (∀ i, (f i).IsAcyclic → pathToOriginLinkFlow x i = f i) := by
  classical
  have hdecomp : ∀ i : I, ∃ xi : ∀ j : J, TauCeti.SimplePath Q (orig i) (dest j) → ℝ,
      (∀ j p, 0 ≤ xi j p) ∧
      (∀ j, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), xi j p = demand i j) ∧
      TauCeti.totalArcFlow (TauCeti.pathFlowToArc (s := fun _ : J ↦ orig i) (t := dest) xi) ≤ f i ∧
      TauCeti.IsCirculation (f i - TauCeti.totalArcFlow
        (TauCeti.pathFlowToArc (s := fun _ : J ↦ orig i) (t := dest) xi)) ∧
      ((f i).IsAcyclic → TauCeti.totalArcFlow
        (TauCeti.pathFlowToArc (s := fun _ : J ↦ orig i) (t := dest) xi) = f i) := fun i ↦ by
    obtain ⟨D⟩ := TauCeti.nonempty_pathCycleDecomposition (hf.1 i)
    have hsrc : ∀ w ∈ D.paths, w.source = orig i := fun w hw ↦ by
      by_contra hne
      have hneg := D.excessAt_source_neg w hw
      rw [hf.excessAt_eq i w.source, kirchhoffRhs_def] at hneg
      simp only [hne, ↓reduceIte, zero_sub, neg_neg] at hneg
      exact hneg.not_ge (sum_nonneg fun j _ ↦ hdem i j)
    have htgt : ∀ w ∈ D.paths, ∃ j : J, w.target = dest j := fun w hw ↦ by
      by_contra hno; push Not at hno
      have hpos := D.excessAt_target_pos w hw
      have hemp : univ.filter (fun j ↦ dest j = w.target) = ∅ :=
        filter_eq_empty_iff.mpr fun j _ h ↦ hno j h.symm
      rw [hf.excessAt_eq i w.target, kirchhoffRhs_def, hemp] at hpos
      simp only [sum_empty, sub_zero] at hpos
      have hnn : 0 ≤ if w.target = orig i then ∑ j : J, demand i j else 0 := by
        split_ifs <;> [exact sum_nonneg fun j _ ↦ hdem i j; exact le_rfl]
      linarith
    obtain ⟨xi, hxi_nonneg, hxi_sum, hxi_arc⟩ := exists_originPathWeights_of_list hdest i D.paths
      fun w hw ↦ ⟨hsrc w hw, htgt w hw, D.isPath_walk w hw, (D.weight_pos_of_mem_paths w hw).le⟩
    have hsum_eq : ∀ j : J,
        ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), xi j p = demand i j := fun j ↦ by
      rw [hxi_sum j]
      have hfs : (D.paths.filter fun w ↦ w.source = dest j) = [] :=
        List.filter_eq_nil_iff.mpr fun w hw ↦ by simp [hsrc w hw, hdisj i j]
      have hexj := D.excessAt_eq_sum_sub_sum (dest j)
      rw [hf.excessAt_eq i (dest j), kirchhoffRhs_dest demand i j hdest (hdisj i j), neg_neg,
        hfs, List.map_nil, List.sum_nil, sub_zero] at hexj
      exact hexj.symm
    have hdiff : f i - TauCeti.totalArcFlow
        (TauCeti.pathFlowToArc (s := fun _ : J ↦ orig i) (t := dest) xi) = D.cycleAssignment := by
      rw [hxi_arc, ← D.pathAssignment_def]
      exact sub_eq_of_eq_add' D.pathAssignment_add_cycleAssignment.symm
    refine ⟨xi, hxi_nonneg, hsum_eq, hxi_arc ▸ D.pathAssignment_def ▸ D.pathAssignment_le,
      hdiff ▸ D.isCirculation_cycleAssignment, fun hacyc ↦ ?_⟩
    have hcyc_nil : D.cycles = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc ↦
      (TauCeti.Assignment.isAcyclic_def (f i)).mp hacyc c.walk (D.isCycle_walk c hc)
        fun a ha ↦ D.pos_of_mem_arrows_of_mem_cycles hc ha
    have hpa := D.pathAssignment_add_cycleAssignment
    rw [D.cycleAssignment_def, hcyc_nil, List.map_nil, List.sum_nil, add_zero] at hpa
    rw [hxi_arc, ← D.pathAssignment_def, hpa]
  choose x hx_nonneg hx_sum hx_le hx_circ hx_acyc using hdecomp
  exact ⟨x, ⟨hx_nonneg, totalArcFlow_pathToOriginLinkFlow x ▸
    (TauCeti.totalArcFlow_mono hx_le).trans hf.2.1, hx_sum⟩, hx_le, hx_circ, hx_acyc⟩

/-- **Cycle-free link-to-path decomposition.** -/
theorem exists_feasiblePathFlow_eq_of_isFeasibleLinkFlow_of_isAcyclic
    {cap cost : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ} {f : OriginLinkFlow Q I}
    (hdest : Function.Injective dest) (hdisj : ∀ i j, orig i ≠ dest j)
    (hdem : ∀ i j, 0 ≤ demand i j) (hacyc : ∀ i, (f i).IsAcyclic)
    (hf : IsFeasibleLinkFlow orig dest cap demand f) :
    ∃ x : PathFlow Q orig dest, IsFeasiblePathFlow cap demand x ∧
      pathToOriginLinkFlow x = f ∧ totalTravelCost cost x = linkTravelCost cost f := by
  obtain ⟨x, hx_feas, -, -, hx_acyc⟩ :=
    exists_feasiblePathFlow_le_of_isFeasibleLinkFlow hdest hdisj hdem hf
  have hproj : pathToOriginLinkFlow x = f := funext fun i ↦ hx_acyc i (hacyc i)
  exact ⟨x, hx_feas, hproj, by rw [← linkTravelCost_pathToOriginLinkFlow, hproj]⟩

/-- **Path-LP optimality implies link-LP optimality.** -/
theorem isOptimalLinkFlow_pathToOriginLinkFlow {cap cost : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {x : PathFlow Q orig dest}
    (hdest : Function.Injective dest) (hdisj : ∀ i j, orig i ≠ dest j)
    (hcost : 0 ≤ cost) (hx : IsLPMinPathFlow cap cost demand x) :
    IsOptimalLinkFlow orig dest cap cost demand (pathToOriginLinkFlow x) := by
  have hdem : ∀ i j, 0 ≤ demand i j := fun i j ↦
    (hx.1.sum_eq_demand i j).symm ▸ sum_nonneg fun p _ ↦ hx.1.nonneg i j p
  refine ⟨isFeasibleLinkFlow_pathToOriginLinkFlow hx.1, fun f' hf' ↦ ?_⟩
  obtain ⟨x', hx'_feas, hx'_le, -, -⟩ :=
    exists_feasiblePathFlow_le_of_isFeasibleLinkFlow hdest hdisj hdem hf'
  exact (linkTravelCost_pathToOriginLinkFlow cost x).trans_le ((hx.2 x' hx'_feas).trans
    ((linkTravelCost_pathToOriginLinkFlow cost x').symm ▸ linkTravelCost_mono hcost hx'_le))

/-- **Link-LP optimality implies path-LP optimality.** -/
theorem exists_isLPMinPathFlow_of_isOptimalLinkFlow {cap cost : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {f : OriginLinkFlow Q I}
    (hdest : Function.Injective dest) (hdisj : ∀ i j, orig i ≠ dest j)
    (hdem : ∀ i j, 0 ≤ demand i j) (hcost : 0 ≤ cost)
    (hf : IsOptimalLinkFlow orig dest cap cost demand f) :
    ∃ x : PathFlow Q orig dest,
      IsLPMinPathFlow cap cost demand x ∧ totalTravelCost cost x = linkTravelCost cost f := by
  obtain ⟨x, hx_feas, hx_le, -, -⟩ :=
    exists_feasiblePathFlow_le_of_isFeasibleLinkFlow hdest hdisj hdem hf.1
  have heq : totalTravelCost cost x = linkTravelCost cost f := le_antisymm
    (linkTravelCost_pathToOriginLinkFlow cost x ▸ linkTravelCost_mono hcost hx_le)
    (linkTravelCost_pathToOriginLinkFlow cost x ▸
      hf.2 _ (isFeasibleLinkFlow_pathToOriginLinkFlow hx_feas))
  refine ⟨x, ⟨hx_feas, fun x' hx' ↦ ?_⟩, heq⟩
  rw [heq, ← linkTravelCost_pathToOriginLinkFlow cost x']
  exact hf.2 _ (isFeasibleLinkFlow_pathToOriginLinkFlow hx')

/-- **Equivalence of the path-based and link-based MCMF linear programs.** -/
theorem exists_isOptimalLinkFlow_iff_exists_isLPMinPathFlow {cap cost : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} (hdest : Function.Injective dest) (hdisj : ∀ i j, orig i ≠ dest j)
    (hdem : ∀ i j, 0 ≤ demand i j) (hcost : 0 ≤ cost) :
    (∃ f : OriginLinkFlow Q I, IsOptimalLinkFlow orig dest cap cost demand f) ↔
      ∃ x : PathFlow Q orig dest, IsLPMinPathFlow cap cost demand x :=
  ⟨fun ⟨_, hf⟩ ↦ (exists_isLPMinPathFlow_of_isOptimalLinkFlow hdest hdisj hdem hcost hf).imp
      fun _ h ↦ h.1,
    fun ⟨x, hx⟩ ↦ ⟨pathToOriginLinkFlow x,
      isOptimalLinkFlow_pathToOriginLinkFlow hdest hdisj hcost hx⟩⟩
end PathLinkEquiv
end LinkBased

/-! ### Column-generation reduced-cost optimality and Lagrangian duality -/
section DemandSimplexBasic
variable {V : Type*} {Q : V → V → Type*} {I J : Type*} {orig : I → V} {dest : J → V}
/-- All-or-nothing traffic assignment placing `demand i j` onto a single path `choice i j`. -/
@[expose] noncomputable def allOrNothingPathFlow (demand : I → J → ℝ)
    (choice : ∀ i j, TauCeti.SimplePath Q (orig i) (dest j)) : PathFlow Q orig dest := by
  classical exact fun i j p ↦ if p = choice i j then demand i j else 0
theorem allOrNothingPathFlow_def (demand : I → J → ℝ)
    (choice : ∀ i j, TauCeti.SimplePath Q (orig i) (dest j)) :
    allOrNothingPathFlow demand choice =
      (by classical exact fun i j p ↦ if p = choice i j then demand i j else 0) := rfl
@[simp] theorem allOrNothingPathFlow_self (demand : I → J → ℝ)
    (choice : ∀ i j, TauCeti.SimplePath Q (orig i) (dest j)) (i : I) (j : J) :
    allOrNothingPathFlow demand choice i j (choice i j) = demand i j := by
  classical simp [allOrNothingPathFlow_def]
/-- An all-or-nothing assignment vanishes on every path other than `choice i j`. -/
theorem allOrNothingPathFlow_of_ne (demand : I → J → ℝ)
    (choice : ∀ i j, TauCeti.SimplePath Q (orig i) (dest j)) {i : I} {j : J}
    {p : TauCeti.SimplePath Q (orig i) (dest j)} (hp : p ≠ choice i j) :
    allOrNothingPathFlow demand choice i j p = 0 := by
  classical simp [allOrNothingPathFlow_def, hp]

section FiniteGraphSimplex
variable [Finite V] [∀ u v, Finite (Q u v)]
/-- Demand-simplex constraint on path flows: nonnegativity and demand satisfaction. -/
@[expose] def IsDemandSimplexFlow (demand : I → J → ℝ) (x : PathFlow Q orig dest) : Prop :=
  (∀ i j p, 0 ≤ x i j p) ∧
    ∀ i j, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), x i j p = demand i j
theorem isDemandSimplexFlow_def (demand : I → J → ℝ) (x : PathFlow Q orig dest) :
    IsDemandSimplexFlow demand x = ((∀ i j p, 0 ≤ x i j p) ∧
      ∀ i j, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), x i j p = demand i j) := rfl
@[simp] theorem isDemandSimplexFlow_iff {demand : I → J → ℝ} {x : PathFlow Q orig dest} :
    IsDemandSimplexFlow demand x ↔ (∀ i j p, 0 ≤ x i j p) ∧
      ∀ i j, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), x i j p = demand i j := Iff.rfl
/-- Existence of a demand-simplex path flow forces every demand to be nonnegative. -/
theorem IsDemandSimplexFlow.demand_nonneg {demand : I → J → ℝ} {x : PathFlow Q orig dest}
    (hx : IsDemandSimplexFlow demand x) (i : I) (j : J) : 0 ≤ demand i j :=
  (hx.2 i j).symm ▸ sum_nonneg fun p _ ↦ hx.1 i j p
/-- The set of all path flows satisfying nonnegativity and demand equations. -/
@[expose] def demandSimplexFlows (demand : I → J → ℝ) : Set (PathFlow Q orig dest) :=
  {x | IsDemandSimplexFlow demand x}
theorem demandSimplexFlows_def (demand : I → J → ℝ) :
    demandSimplexFlows (Q := Q) (orig := orig) (dest := dest) demand =
      {x | IsDemandSimplexFlow demand x} := rfl
@[simp] theorem mem_demandSimplexFlows_iff {demand : I → J → ℝ} {x : PathFlow Q orig dest} :
    x ∈ demandSimplexFlows demand ↔ IsDemandSimplexFlow demand x := Iff.rfl
/-- Under nonnegative demands, every all-or-nothing path assignment lies in the demand simplex. -/
theorem isDemandSimplexFlow_allOrNothingPathFlow {demand : I → J → ℝ}
    (hdem : ∀ i j, 0 ≤ demand i j) (choice : ∀ i j, TauCeti.SimplePath Q (orig i) (dest j)) :
    IsDemandSimplexFlow demand (allOrNothingPathFlow demand choice) := by
  classical refine ⟨fun i j p ↦ ?_, fun i j ↦ ?_⟩
  · by_cases hp : p = choice i j
    · rw [hp, allOrNothingPathFlow_self]; exact hdem i j
    · rw [allOrNothingPathFlow_of_ne demand choice hp]
  · rw [sum_eq_single (choice i j) (fun p _ hp ↦ allOrNothingPathFlow_of_ne demand choice hp)
      (fun h ↦ False.elim (h (TauCeti.mem_simplePathFinset (choice i j)))),
      allOrNothingPathFlow_self]
/-- Exact total travel cost of an all-or-nothing traffic assignment. -/
theorem totalTravelCost_allOrNothingPathFlow [Fintype I] [Fintype J]
    (cost : TauCeti.Assignment Q ℝ) (demand : I → J → ℝ)
    (choice : ∀ i j, TauCeti.SimplePath Q (orig i) (dest j)) :
    totalTravelCost cost (allOrNothingPathFlow demand choice) =
      ∑ i : I, ∑ j : J, demand i j * pathCost cost (choice i j) := by
  rw [totalTravelCost_def]; refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [sum_eq_single (choice i j)
    (fun p _ hp ↦ by rw [allOrNothingPathFlow_of_ne demand choice hp, zero_mul])
    (fun h ↦ False.elim (h (TauCeti.mem_simplePathFinset (choice i j)))),
    allOrNothingPathFlow_self]
/-- Every feasible path flow lies in the demand simplex. -/
theorem IsFeasiblePathFlow.isDemandSimplexFlow [Fintype I] [Fintype J]
    {cap : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ} {x : PathFlow Q orig dest}
    (hx : IsFeasiblePathFlow cap demand x) : IsDemandSimplexFlow demand x :=
  ⟨hx.nonneg, hx.sum_eq_demand⟩
/-- A path flow is feasible iff it lies in the demand simplex and satisfies the link capacities. -/
theorem isFeasiblePathFlow_iff_isDemandSimplexFlow_and_edgeLoad_le [Fintype I] [Fintype J]
    {cap : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ} {x : PathFlow Q orig dest} :
    IsFeasiblePathFlow cap demand x ↔ IsDemandSimplexFlow demand x ∧ edgeLoad x ≤ cap := by
  simp only [isFeasiblePathFlow_iff, isDemandSimplexFlow_iff]; tauto
private lemma shortestPathCost_le_pathCost {c : TauCeti.Assignment Q ℝ} (hc : 0 ≤ c) {s t : V}
    (p : TauCeti.SimplePath Q s t) : TauCeti.shortestPathCost c s t ≤ pathCost c p :=
  pathCost_def c p ▸ TauCeti.shortestPathCost_le_walkCost hc
    (fun _ _ e ↦ ⟨(TauCeti.ArrowWalk.nil _).cons e⟩)
    (fun _ _ e ↦ TauCeti.shortestPathCost_le_arrow hc e) p.1
end FiniteGraphSimplex
end DemandSimplexBasic

section LagrangianDuality
variable {V : Type*} {Q : V → V → Type*} {I J : Type*}
  [Fintype V] [∀ u v, Fintype (Q u v)] [Fintype I] [Fintype J]
  {orig : I → V} {dest : J → V}
/-- Capacity-relaxed Lagrangian of the path-based MCMF linear program. -/
@[expose] noncomputable def capacityLagrangian (cap cost : TauCeti.Assignment Q ℝ)
    (x : PathFlow Q orig dest) (y : TauCeti.Assignment Q ℝ) : ℝ :=
  TauCeti.assignmentCost cost (edgeLoad x) + TauCeti.assignmentCost y (edgeLoad x - cap)
theorem capacityLagrangian_def (cap cost : TauCeti.Assignment Q ℝ)
    (x : PathFlow Q orig dest) (y : TauCeti.Assignment Q ℝ) :
    capacityLagrangian cap cost x y =
      TauCeti.assignmentCost cost (edgeLoad x) + TauCeti.assignmentCost y (edgeLoad x - cap) := rfl
@[simp] theorem capacityLagrangian_zero_right (cap cost : TauCeti.Assignment Q ℝ)
    (x : PathFlow Q orig dest) :
    capacityLagrangian cap cost x 0 = totalTravelCost cost x := by
  rw [capacityLagrangian_def, TauCeti.assignmentCost_zero_left, add_zero,
    totalTravelCost_eq_assignmentCost_edgeLoad]
/-- **Penalized path-cost form of the Lagrangian.** -/
theorem capacityLagrangian_eq_penalized_totalTravelCost (cap cost : TauCeti.Assignment Q ℝ)
    (x : PathFlow Q orig dest) (y : TauCeti.Assignment Q ℝ) :
    capacityLagrangian cap cost x y =
      totalTravelCost (cost + y) x - TauCeti.assignmentCost y cap := by
  rw [capacityLagrangian_def, TauCeti.assignmentCost_sub_right, ← add_sub_assoc,
    ← TauCeti.assignmentCost_add_left, ← totalTravelCost_eq_assignmentCost_edgeLoad]
/-- **Lagrangian weak upper bound.** -/
theorem capacityLagrangian_le_totalTravelCost {cap cost : TauCeti.Assignment Q ℝ}
    {x : PathFlow Q orig dest} {y : TauCeti.Assignment Q ℝ}
    (hcap : edgeLoad x ≤ cap) (hy : 0 ≤ y) :
    capacityLagrangian cap cost x y ≤ totalTravelCost cost x := by
  rw [capacityLagrangian_def, totalTravelCost_eq_assignmentCost_edgeLoad]
  have hnp : TauCeti.assignmentCost y (edgeLoad x - cap) ≤ 0 := by
    rw [show edgeLoad x - cap = -(cap - edgeLoad x) by abel, TauCeti.assignmentCost_neg_right]
    exact neg_nonpos.mpr (assignmentCost_nonneg hy fun u v e ↦ sub_nonneg.mpr (hcap u v e))
  linarith
/-- Closed-form Lagrangian dual objective under penalized link travel costs `cost + y`. -/
@[expose] noncomputable def dualObjective (cap cost : TauCeti.Assignment Q ℝ) (demand : I → J → ℝ)
    (y : TauCeti.Assignment Q ℝ) : ℝ :=
  (∑ i : I, ∑ j : J, demand i j * TauCeti.shortestPathCost (cost + y) (orig i) (dest j)) -
    TauCeti.assignmentCost y cap
theorem dualObjective_def (cap cost : TauCeti.Assignment Q ℝ) (demand : I → J → ℝ)
    (y : TauCeti.Assignment Q ℝ) :
    dualObjective (orig := orig) (dest := dest) cap cost demand y =
      (∑ i : I, ∑ j : J, demand i j * TauCeti.shortestPathCost (cost + y) (orig i) (dest j)) -
        TauCeti.assignmentCost y cap := rfl
/-- For `0 ≤ cost + y`, `dualObjective` bounds `capacityLagrangian` from below on the demand
simplex. -/
theorem dualObjective_le_capacityLagrangian {cap cost y : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {x : PathFlow Q orig dest}
    (hcy : 0 ≤ cost + y) (hx : IsDemandSimplexFlow demand x) :
    dualObjective (orig := orig) (dest := dest) cap cost demand y ≤
      capacityLagrangian cap cost x y := by
  rw [dualObjective_def, capacityLagrangian_eq_penalized_totalTravelCost, totalTravelCost_def]
  refine sub_le_sub_right (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_) _
  rw [← hx.2 i j, sum_mul]
  exact sum_le_sum fun p _ ↦
    mul_le_mul_of_nonneg_left (shortestPathCost_le_pathCost hcy p) (hx.1 i j p)

/-- **All-or-nothing shortest-path attainment of the inner Lagrangian minimum.** -/
theorem exists_allOrNothing_attaining_dualObjective {cap cost y : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} (hcy : 0 ≤ cost + y)
    (hne : (demandSimplexFlows (Q := Q) (orig := orig) (dest := dest) demand).Nonempty) :
    ∃ x : PathFlow Q orig dest, IsDemandSimplexFlow demand x ∧
      capacityLagrangian cap cost x y =
        dualObjective (orig := orig) (dest := dest) cap cost demand y := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have hpair : ∀ i j, ∃ xij : TauCeti.SimplePath Q (orig i) (dest j) → ℝ,
      (∀ p, 0 ≤ xij p) ∧ (∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), xij p = demand i j) ∧
      (∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), xij p * pathCost (cost + y) p =
        demand i j * TauCeti.shortestPathCost (cost + y) (orig i) (dest j)) := fun i j ↦ by
    rcases (hx₀.demand_nonneg i j).eq_or_lt with hzero | hpos
    · exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp [← hzero], by simp [← hzero]⟩
    · obtain ⟨p₀, _⟩ := nonempty_of_sum_ne_zero (by rw [hx₀.2 i j]; exact hpos.ne')
      have hreach : Nonempty (TauCeti.ArrowWalk Q (orig i) (dest j)) := ⟨p₀.1⟩
      obtain ⟨p, hp⟩ := TauCeti.exists_simplePath_walkCost_eq_shortestPathCompletion hcy hreach
      have hp_cost : pathCost (cost + y) p =
          TauCeti.shortestPathCost (cost + y) (orig i) (dest j) := WithTop.coe_injective (by
        rw [pathCost_def, hp, TauCeti.coe_shortestPathCost_of_nonempty hcy hreach])
      refine ⟨fun q ↦ if q = p then demand i j else 0,
        fun q ↦ by by_cases hqp : q = p <;> simp [hqp, hpos.le], ?_, ?_⟩
      · rw [sum_eq_single p (fun q _ hqp ↦ by simp [hqp])
          (fun h ↦ False.elim (h (TauCeti.mem_simplePathFinset p)))]; simp
      · rw [sum_eq_single p (fun q _ hqp ↦ by simp [hqp])
          (fun h ↦ False.elim (h (TauCeti.mem_simplePathFinset p)))]; simp [hp_cost]
  choose x hx_nonneg hx_sum hx_cost using hpair
  refine ⟨x, ⟨hx_nonneg, hx_sum⟩, ?_⟩
  rw [capacityLagrangian_eq_penalized_totalTravelCost, totalTravelCost_def, dualObjective_def]
  congr 1; exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ hx_cost i j

/-- **Closed-form inner minimum of the Lagrangian.** -/
theorem isLeast_capacityLagrangian_demandSimplexFlows {cap cost y : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} (hcy : 0 ≤ cost + y)
    (hne : (demandSimplexFlows (Q := Q) (orig := orig) (dest := dest) demand).Nonempty) :
    IsLeast ((fun x ↦ capacityLagrangian cap cost x y) ''
        demandSimplexFlows (Q := Q) (orig := orig) (dest := dest) demand)
      (dualObjective (orig := orig) (dest := dest) cap cost demand y) := by
  obtain ⟨x, hx, hEq⟩ := exists_allOrNothing_attaining_dualObjective (cap := cap) hcy hne
  exact ⟨⟨x, hx, hEq⟩,
    by rintro _ ⟨x', hx', rfl⟩; exact dualObjective_le_capacityLagrangian hcy hx'⟩

/-- **Weak duality for the Lagrangian dual.** -/
theorem dualObjective_le_totalTravelCost {cap cost y : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {x : PathFlow Q orig dest}
    (hcost : 0 ≤ cost) (hy : 0 ≤ y) (hx : IsFeasiblePathFlow cap demand x) :
    dualObjective (orig := orig) (dest := dest) cap cost demand y ≤ totalTravelCost cost x :=
  (dualObjective_le_capacityLagrangian (add_nonneg hcost hy) hx.isDemandSimplexFlow).trans
    (capacityLagrangian_le_totalTravelCost hx.edgeLoad_le hy)

/-- **Dual supergradient inequality.** -/
theorem dualObjective_supergradient_ineq {cap cost y y' : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {x : PathFlow Q orig dest}
    (hcy' : 0 ≤ cost + y') (hx : IsDemandSimplexFlow demand x)
    (hatt : capacityLagrangian cap cost x y =
      dualObjective (orig := orig) (dest := dest) cap cost demand y) :
    dualObjective (orig := orig) (dest := dest) cap cost demand y' ≤
      dualObjective (orig := orig) (dest := dest) cap cost demand y +
        TauCeti.assignmentCost (y' - y) (edgeLoad x - cap) := by
  have hle := dualObjective_le_capacityLagrangian (cap := cap) hcy' hx
  rw [← hatt, capacityLagrangian_def]; rw [capacityLagrangian_def] at hle
  rw [TauCeti.assignmentCost_sub_left]; linarith

/-- Saddle-point optimality for `capacityLagrangian` on `demandSimplexFlows demand × {y | 0 ≤ y}`.
-/
@[expose] def IsCapacitySaddlePoint (cap cost : TauCeti.Assignment Q ℝ) (demand : I → J → ℝ)
    (x : PathFlow Q orig dest) (y : TauCeti.Assignment Q ℝ) : Prop :=
  IsDemandSimplexFlow demand x ∧ 0 ≤ y ∧
    (∀ y' : TauCeti.Assignment Q ℝ, 0 ≤ y' →
      capacityLagrangian cap cost x y' ≤ capacityLagrangian cap cost x y) ∧
    (∀ x' : PathFlow Q orig dest, IsDemandSimplexFlow demand x' →
      capacityLagrangian cap cost x y ≤ capacityLagrangian cap cost x' y)
theorem isCapacitySaddlePoint_def (cap cost : TauCeti.Assignment Q ℝ) (demand : I → J → ℝ)
    (x : PathFlow Q orig dest) (y : TauCeti.Assignment Q ℝ) :
    IsCapacitySaddlePoint cap cost demand x y = (IsDemandSimplexFlow demand x ∧ 0 ≤ y ∧
      (∀ y' : TauCeti.Assignment Q ℝ, 0 ≤ y' →
        capacityLagrangian cap cost x y' ≤ capacityLagrangian cap cost x y) ∧
      (∀ x' : PathFlow Q orig dest, IsDemandSimplexFlow demand x' →
        capacityLagrangian cap cost x y ≤ capacityLagrangian cap cost x' y)) := rfl
@[simp] theorem isCapacitySaddlePoint_iff {cap cost : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {x : PathFlow Q orig dest} {y : TauCeti.Assignment Q ℝ} :
    IsCapacitySaddlePoint cap cost demand x y ↔ IsDemandSimplexFlow demand x ∧ 0 ≤ y ∧
      (∀ y' : TauCeti.Assignment Q ℝ, 0 ≤ y' →
        capacityLagrangian cap cost x y' ≤ capacityLagrangian cap cost x y) ∧
      (∀ x' : PathFlow Q orig dest, IsDemandSimplexFlow demand x' →
        capacityLagrangian cap cost x y ≤ capacityLagrangian cap cost x' y) := Iff.rfl

/-- **Saddle-point characterization via complementary slackness and column-generation reduced-cost
optimality.** -/
theorem isCapacitySaddlePoint_iff_kkt {cap cost : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ}
    {x : PathFlow Q orig dest} {y : TauCeti.Assignment Q ℝ} :
    IsCapacitySaddlePoint cap cost demand x y ↔
      IsFeasiblePathFlow cap demand x ∧ 0 ≤ y ∧
      (∀ ⦃u v : V⦄ (e : Q u v), y e * (cap e - edgeLoad x e) = 0) ∧
      (∀ (i : I) (j : J) (p p' : TauCeti.SimplePath Q (orig i) (dest j)),
        0 < x i j p → pathCost (cost + y) p ≤ pathCost (cost + y) p') := by
  classical constructor
  · rintro ⟨hx_dem, hy0, hmax, hmin⟩
    have hcap : edgeLoad x ≤ cap := fun u v e ↦ by
      by_contra hlt; rw [not_le] at hlt
      let y' : TauCeti.Assignment Q ℝ := y + TauCeti.Assignment.single e (1 : ℝ)
      have hy'0 : 0 ≤ y' := fun a b e' ↦ add_nonneg (hy0 a b e') (by
        by_cases he : (⟨a, b, e'⟩ : Σ w z, Q w z) = ⟨u, v, e⟩
        · rcases he with ⟨rfl, rfl, rfl⟩; simp [TauCeti.Assignment.single_apply_self]
        · rw [TauCeti.Assignment.single_apply_of_ne e (1 : ℝ) he])
      have hle := hmax y' hy'0
      rw [capacityLagrangian_def, capacityLagrangian_def, TauCeti.assignmentCost_add_left,
        assignmentCost_comm (TauCeti.Assignment.single e (1 : ℝ)), TauCeti.assignmentCost_single,
        one_smul] at hle
      change _ + (_ + (edgeLoad x e - cap e)) ≤ _ at hle; linarith
    have hcs_sum : TauCeti.assignmentCost y (cap - edgeLoad x) = 0 := by
      have h0 := hmax 0 le_rfl
      rw [capacityLagrangian_zero_right, capacityLagrangian_def,
        totalTravelCost_eq_assignmentCost_edgeLoad] at h0
      have hnp : TauCeti.assignmentCost y (edgeLoad x - cap) ≤ 0 := by
        rw [show edgeLoad x - cap = -(cap - edgeLoad x) by abel, TauCeti.assignmentCost_neg_right]
        exact neg_nonpos.mpr (assignmentCost_nonneg hy0 fun u v e ↦ sub_nonneg.mpr (hcap u v e))
      have hzero : TauCeti.assignmentCost y (edgeLoad x - cap) = 0 := by linarith
      rw [show cap - edgeLoad x = -(edgeLoad x - cap) by abel, TauCeti.assignmentCost_neg_right,
        hzero, neg_zero]
    have hcs : ∀ ⦃u v : V⦄ (e : Q u v), y e * (cap e - edgeLoad x e) = 0 :=
      (assignmentCost_eq_zero_iff_of_nonneg (f := cap - edgeLoad x) hy0
        fun u v e ↦ sub_nonneg.mpr (hcap u v e)).mp hcs_sum
    refine ⟨isFeasiblePathFlow_iff_isDemandSimplexFlow_and_edgeLoad_le.mpr ⟨hx_dem, hcap⟩,
      hy0, hcs, fun i j p p' hpos ↦ ?_⟩
    have hle := hmin (shiftPathFlow x i j p p' (x i j p))
      (isFeasiblePathFlow_shiftPathFlow (cap := edgeLoad x + fun _ _ _ ↦ x i j p)
        ⟨hx_dem.1, fun _ _ _ ↦ le_add_of_nonneg_right hpos.le, hx_dem.2⟩
        hpos.le le_rfl (fun _ _ _ _ ↦ le_rfl)).isDemandSimplexFlow
    rw [capacityLagrangian_eq_penalized_totalTravelCost,
      capacityLagrangian_eq_penalized_totalTravelCost, totalTravelCost_shiftPathFlow] at hle
    linarith [nonneg_of_mul_nonneg_right (show 0 ≤ x i j p *
      (pathCost (cost + y) p' - pathCost (cost + y) p) by linarith) hpos]
  · rintro ⟨hx_feas, hy0, hcs, hcol⟩
    have h0 : TauCeti.assignmentCost y (cap - edgeLoad x) = 0 :=
      (assignmentCost_eq_zero_iff_of_nonneg (f := cap - edgeLoad x) hy0
        fun u v e ↦ sub_nonneg.mpr (hx_feas.edgeLoad_le u v e)).mpr hcs
    have hcs_zero : TauCeti.assignmentCost y (edgeLoad x - cap) = 0 := by
      rw [show edgeLoad x - cap = -(cap - edgeLoad x) by abel, TauCeti.assignmentCost_neg_right,
        h0, neg_zero]
    refine ⟨hx_feas.isDemandSimplexFlow, hy0, fun y' hy'0 ↦
      (capacityLagrangian_le_totalTravelCost hx_feas.edgeLoad_le hy'0).trans_eq
        (by rw [capacityLagrangian_def, hcs_zero, add_zero,
          totalTravelCost_eq_assignmentCost_edgeLoad]), fun x' hx'_dem ↦ ?_⟩
    rw [capacityLagrangian_eq_penalized_totalTravelCost,
      capacityLagrangian_eq_penalized_totalTravelCost, sub_le_sub_iff_right,
      totalTravelCost_def, totalTravelCost_def]
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
    rcases (hx_feas.isDemandSimplexFlow.demand_nonneg i j).eq_or_lt with hzero | hpos
    · have hx0 := (sum_eq_zero_iff_of_nonneg fun p _ ↦ hx_feas.nonneg i j p).mp
        (hx_feas.sum_eq_demand i j |>.trans hzero.symm)
      have hx'0 := (sum_eq_zero_iff_of_nonneg fun p _ ↦ hx'_dem.1 i j p).mp
        (hx'_dem.2 i j |>.trans hzero.symm)
      rw [sum_eq_zero fun p hp ↦ by rw [hx0 p hp, zero_mul],
        sum_eq_zero fun p hp ↦ by rw [hx'0 p hp, zero_mul]]
    · have hprod : (∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j),
          x i j p * pathCost (cost + y) p) * demand i j ≤
          demand i j * ∑ p' ∈ TauCeti.simplePathFinset Q (orig i) (dest j),
            x' i j p' * pathCost (cost + y) p' := by
        rw [show (∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j),
            x i j p * pathCost (cost + y) p) * demand i j =
            ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j),
              ∑ p' ∈ TauCeti.simplePathFinset Q (orig i) (dest j),
                (x i j p * pathCost (cost + y) p) * x' i j p' by
              rw [← hx'_dem.2 i j, sum_mul]; exact sum_congr rfl fun _ _ ↦ mul_sum _ _ _,
          show demand i j * ∑ p' ∈ TauCeti.simplePathFinset Q (orig i) (dest j),
            x' i j p' * pathCost (cost + y) p' =
            ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j),
              ∑ p' ∈ TauCeti.simplePathFinset Q (orig i) (dest j),
                x i j p * (x' i j p' * pathCost (cost + y) p') by
              rw [← hx_feas.sum_eq_demand i j, sum_mul]
              exact sum_congr rfl fun _ _ ↦ mul_sum _ _ _]
        refine sum_le_sum fun p _ ↦ sum_le_sum fun p' _ ↦ ?_
        rcases (hx_feas.nonneg i j p).eq_or_lt with hxp0 | hxp_pos
        · simp [← hxp0]
        · linarith [mul_le_mul_of_nonneg_left (hcol i j p p' hxp_pos)
            (mul_nonneg hxp_pos.le (hx'_dem.1 i j p'))]
      nlinarith

/-- **Equal penalized active-path costs (column-generation equilibrium condition).** -/
theorem penalized_pathCost_eq_of_isCapacitySaddlePoint {cap cost : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {x : PathFlow Q orig dest} {y : TauCeti.Assignment Q ℝ}
    (hsad : IsCapacitySaddlePoint cap cost demand x y) {i : I} {j : J}
    {p₁ p₂ : TauCeti.SimplePath Q (orig i) (dest j)}
    (hp₁ : 0 < x i j p₁) (hp₂ : 0 < x i j p₂) :
    pathCost (cost + y) p₁ = pathCost (cost + y) p₂ :=
  le_antisymm ((isCapacitySaddlePoint_iff_kkt.mp hsad).2.2.2 i j p₁ p₂ hp₁)
    ((isCapacitySaddlePoint_iff_kkt.mp hsad).2.2.2 i j p₂ p₁ hp₂)

/-- Every primal component of a capacity saddle point solves the path-based MCMF linear program. -/
theorem isLPMinPathFlow_of_isCapacitySaddlePoint {cap cost : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {x : PathFlow Q orig dest} {y : TauCeti.Assignment Q ℝ}
    (hsad : IsCapacitySaddlePoint cap cost demand x y) :
    IsLPMinPathFlow cap cost demand x := by
  have hkkt := isCapacitySaddlePoint_iff_kkt.mp hsad
  have h0 : TauCeti.assignmentCost y (cap - edgeLoad x) = 0 :=
    (assignmentCost_eq_zero_iff_of_nonneg (f := cap - edgeLoad x) hkkt.2.1
      fun u v e ↦ sub_nonneg.mpr (hkkt.1.edgeLoad_le u v e)).mpr hkkt.2.2.1
  have hlag_eq : capacityLagrangian cap cost x y = totalTravelCost cost x := by
    rw [capacityLagrangian_def, show edgeLoad x - cap = -(cap - edgeLoad x) by abel,
      TauCeti.assignmentCost_neg_right, h0, neg_zero, add_zero,
      totalTravelCost_eq_assignmentCost_edgeLoad]
  refine ⟨hkkt.1, fun x' hx' ↦ hlag_eq ▸ (hsad.2.2.2 x' hx'.isDemandSimplexFlow).trans
    (capacityLagrangian_le_totalTravelCost hx'.edgeLoad_le hsad.2.1)⟩

/-- At any capacity saddle point `(x, y)` under `0 ≤ cost`, `dualObjective` equals
`totalTravelCost cost x` and maximizes `dualObjective` over `y' ≥ 0`. -/
theorem dualObjective_eq_totalTravelCost_of_isCapacitySaddlePoint
    {cap cost : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ}
    {x : PathFlow Q orig dest} {y : TauCeti.Assignment Q ℝ}
    (hcost : 0 ≤ cost) (hsad : IsCapacitySaddlePoint cap cost demand x y) :
    dualObjective (orig := orig) (dest := dest) cap cost demand y = totalTravelCost cost x ∧
      ∀ y' : TauCeti.Assignment Q ℝ, 0 ≤ y' →
        dualObjective (orig := orig) (dest := dest) cap cost demand y' ≤
          dualObjective (orig := orig) (dest := dest) cap cost demand y := by
  have hkkt := isCapacitySaddlePoint_iff_kkt.mp hsad
  obtain ⟨x_aon, hx_aon, hatt⟩ := exists_allOrNothing_attaining_dualObjective (cap := cap)
    (add_nonneg hcost hsad.2.1) ⟨x, hkkt.1.isDemandSimplexFlow⟩
  have hlag_ge : totalTravelCost cost x ≤ capacityLagrangian cap cost x y := by
    simpa only [capacityLagrangian_zero_right] using hsad.2.2.1 0 le_rfl
  have hdual_eq : dualObjective (orig := orig) (dest := dest) cap cost demand y =
      totalTravelCost cost x := le_antisymm (dualObjective_le_totalTravelCost hcost hsad.2.1 hkkt.1)
    (hlag_ge.trans ((hsad.2.2.2 x_aon hx_aon).trans_eq hatt))
  exact ⟨hdual_eq, fun y' hy' ↦ hdual_eq ▸ dualObjective_le_totalTravelCost hcost hy' hkkt.1⟩

/-- **Strong LP duality for the capacity-relaxed Lagrangian.** -/
theorem exists_isCapacitySaddlePoint_of_isLPMinPathFlow {cap cost : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {x : PathFlow Q orig dest} (hx : IsLPMinPathFlow cap cost demand x) :
    ∃ y : TauCeti.Assignment Q ℝ, IsCapacitySaddlePoint cap cost demand x y := by
  classical
  let instFP : ∀ s t, Fintype (TauCeti.SimplePath Q s t) := fun s t ↦ Fintype.ofFinite _
  let Col := Σ (i : I) (j : J), TauCeti.SimplePath Q (orig i) (dest j)
  let Arr := Σ (u : V) (v : V), Q u v
  have huniv : ∀ i j, (univ : Finset (TauCeti.SimplePath Q (orig i) (dest j))) =
      TauCeti.simplePathFinset Q (orig i) (dest j) := fun _ _ ↦ by ext p; simp
  let A : Matrix (Arr ⊕ (I × J)) (Col ⊕ Arr) ℝ := Matrix.of fun r col ↦ match r, col with
    | .inl a, .inl p => if a ∈ p.2.2.1.arrows then 1 else 0
    | .inl a, .inr a' => if a = a' then 1 else 0
    | .inr k, .inl p => if k.1 = p.1 ∧ k.2 = p.2.1 then 1 else 0
    | .inr _, .inr _ => 0
  let b : Arr ⊕ (I × J) → ℝ := Sum.elim (fun a ↦ cap a.2.2) (fun k ↦ demand k.1 k.2)
  let c : Col ⊕ Arr → ℝ := Sum.elim (fun p ↦ pathCost cost p.2.2) 0
  let toStd : PathFlow Q orig dest → (Col ⊕ Arr → ℝ) := fun z ↦
    Sum.elim (fun p ↦ z p.1 p.2.1 p.2.2) (fun a ↦ cap a.2.2 - edgeLoad z a.2.2)
  have hc_dot : ∀ v : Col ⊕ Arr → ℝ,
      c ⬝ᵥ v = totalTravelCost cost (fun i j p ↦ v (.inl ⟨i, j, p⟩)) := fun v ↦ by
    rw [dotProduct, Fintype.sum_sum_type,
      sum_eq_zero fun (a : Arr) _ ↦ by simp [c], add_zero,
      Fintype.sum_sigma, totalTravelCost_def]
    refine sum_congr rfl fun i _ ↦ ?_; rw [Fintype.sum_sigma]; refine sum_congr rfl fun j _ ↦ ?_
    rw [huniv i j]; exact sum_congr rfl fun p _ ↦ mul_comm _ _
  have hmul_inl : ∀ (v : Col ⊕ Arr → ℝ) (a : Arr),
      (A *ᵥ v) (.inl a) = edgeLoad (fun i j p ↦ v (.inl ⟨i, j, p⟩)) a.2.2 + v (.inr a) :=
    fun v ⟨u, w, e⟩ ↦ by
      change (∑ col : Col ⊕ Arr, A (.inl ⟨u, w, e⟩) col * v col) = _
      rw [Fintype.sum_sum_type]; congr 1
      · rw [Fintype.sum_sigma, edgeLoad_apply_eq_sum]; refine sum_congr rfl fun i _ ↦ ?_
        rw [Fintype.sum_sigma]; refine sum_congr rfl fun j _ ↦ ?_; rw [huniv i j, sum_filter]
        exact sum_congr rfl fun p _ ↦ by dsimp [A]; split_ifs <;> ring
      · rw [Fintype.sum_eq_single ⟨u, w, e⟩ fun a' ha' ↦ by simp [A, ha'.symm]]; simp [A]
  have hmul_inr : ∀ (v : Col ⊕ Arr → ℝ) (i' : I) (j' : J),
      (A *ᵥ v) (.inr (i', j')) =
        ∑ p ∈ TauCeti.simplePathFinset Q (orig i') (dest j'), v (.inl ⟨i', j', p⟩) :=
    fun v i' j' ↦ by
      change (∑ col : Col ⊕ Arr, A (.inr (i', j')) col * v col) = _
      rw [Fintype.sum_sum_type, sum_eq_zero fun (a : Arr) _ ↦ by simp [A], add_zero,
        Fintype.sum_sigma, Fintype.sum_eq_single i' fun i hi ↦ by
          rw [Fintype.sum_sigma]
          exact sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by simp [A, hi.symm],
        Fintype.sum_sigma, Fintype.sum_eq_single j' fun j hj ↦
          sum_eq_zero fun _ _ ↦ by simp [A, hj.symm], huniv i' j']
      exact sum_congr rfl fun p _ ↦ by simp [A]
  have hfeas_x : LinearProgramming.IsPrimalFeasible A b (toStd x) := by
    refine ⟨funext fun r ↦ ?_, fun col ↦ ?_⟩
    · rcases r with ⟨u, w, e⟩ | ⟨i, j⟩
      · rw [hmul_inl]; simp [toStd, b]
      · rw [hmul_inr]; simpa [toStd, b] using hx.1.sum_eq_demand i j
    · rcases col with ⟨i, j, p⟩ | ⟨u, w, e⟩
      · exact hx.1.nonneg i j p
      · exact sub_nonneg.mpr (hx.1.edgeLoad_le u w e)
  have hopt : LinearProgramming.IsPrimalOptimal A b c (toStd x) := ⟨hfeas_x, fun v hv ↦ by
    rw [hc_dot, hc_dot]
    refine hx.2 _ ⟨fun i j p ↦ hv.2 (.inl ⟨i, j, p⟩), fun u w e ↦ ?_, fun i j ↦ ?_⟩
    · have h1 := congrFun hv.1 (.inl ⟨u, w, e⟩); rw [hmul_inl] at h1
      dsimp [b] at h1; linarith [hv.2 (.inr ⟨u, w, e⟩)]
    · have h1 := congrFun hv.1 (.inr (i, j)); rwa [hmul_inr] at h1⟩
  obtain ⟨u, hu_feas, hu_eq⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hopt
  let y : TauCeti.Assignment Q ℝ := fun u' v' e ↦ -u (.inl ⟨u', v', e⟩)
  have hy0 : 0 ≤ y := fun u' v' e ↦ by
    have h := hu_feas (.inr ⟨u', v', e⟩)
    change (∑ r : Arr ⊕ (I × J), A r (.inr ⟨u', v', e⟩) * u r) ≤ 0 at h
    rw [Fintype.sum_sum_type, sum_eq_zero fun (k : I × J) _ ↦ by simp [A], add_zero,
      Fintype.sum_eq_single ⟨u', v', e⟩ fun a ha ↦ by simp [A, ha]] at h
    simp only [A, Matrix.of_apply, ↓reduceIte, one_mul] at h; dsimp [y]; linarith
  have hdual_col : ∀ (i : I) (j : J) (p : TauCeti.SimplePath Q (orig i) (dest j)),
      u (.inr (i, j)) ≤ pathCost (cost + y) p := fun i j p ↦ by
    have hle := hu_feas (.inl ⟨i, j, p⟩)
    change (∑ r : Arr ⊕ (I × J), A r (.inl ⟨i, j, p⟩) * u r) ≤ c (.inl ⟨i, j, p⟩) at hle
    rw [Fintype.sum_sum_type] at hle
    have harr : (∑ a : Arr, A (.inl a) (.inl ⟨i, j, p⟩) * u (.inl a)) = -pathCost y p := by
      rw [show pathCost y p = TauCeti.assignmentCost y (TauCeti.walkAssignment p.1 (1 : ℝ)) by
        rw [pathCost_def, TauCeti.assignmentCost_walkAssignment, one_smul],
        TauCeti.assignmentCost_def, Fintype.sum_sigma, ← sum_neg_distrib]
      refine sum_congr rfl fun u' _ ↦ ?_; rw [Fintype.sum_sigma, ← sum_neg_distrib]
      refine sum_congr rfl fun v' _ ↦ ?_; rw [← sum_neg_distrib]; refine sum_congr rfl fun e _ ↦ ?_
      dsimp [A, y]; by_cases he : (⟨u', v', e⟩ : Σ a b, Q a b) ∈ p.1.arrows
      · rw [TauCeti.walkAssignment_eq_of_mem p.2.nodup_arrows (1 : ℝ) he]; simp [he]
      · rw [TauCeti.walkAssignment_eq_zero_of_notMem p.1 (1 : ℝ) he]; simp [he]
    have hinr : (∑ k : I × J, A (.inr k) (.inl ⟨i, j, p⟩) * u (.inr k)) = u (.inr (i, j)) := by
      rw [Fintype.sum_eq_single (i, j) fun k hk ↦ by
        simp [A, show ¬(k.1 = i ∧ k.2 = j) from fun ⟨h1, h2⟩ ↦ hk (Prod.ext h1 h2)]]; simp [A]
    rw [harr, hinr] at hle; dsimp [c] at hle; rw [pathCost_add]; linarith
  have hbu : b ⬝ᵥ u =
      (∑ i : I, ∑ j : J, demand i j * u (.inr (i, j))) - TauCeti.assignmentCost y cap := by
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have harr : (∑ a : Arr, b (.inl a) * u (.inl a)) = -TauCeti.assignmentCost y cap := by
      rw [TauCeti.assignmentCost_def, Fintype.sum_sigma, ← sum_neg_distrib]
      refine sum_congr rfl fun _ _ ↦ ?_; rw [Fintype.sum_sigma, ← sum_neg_distrib]
      refine sum_congr rfl fun _ _ ↦ ?_; rw [← sum_neg_distrib]
      exact sum_congr rfl fun _ _ ↦ by simp [b, y, smul_eq_mul]
    rw [harr]; simp only [b, Sum.elim_inr]; ring
  have hlower : ∀ x' : PathFlow Q orig dest, IsDemandSimplexFlow demand x' →
      totalTravelCost cost x ≤ capacityLagrangian cap cost x' y := fun x' hx' ↦ by
    have hcx : totalTravelCost cost x = c ⬝ᵥ toStd x := (hc_dot (toStd x)).symm
    rw [hcx, ← hu_eq, hbu, capacityLagrangian_eq_penalized_totalTravelCost, totalTravelCost_def]
    refine sub_le_sub_right (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_) _
    rw [← hx'.2 i j, sum_mul]
    exact sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hdual_col i j p) (hx'.1 i j p)
  have hlag_eq := le_antisymm (capacityLagrangian_le_totalTravelCost hx.1.edgeLoad_le hy0)
    (hlower x hx.1.isDemandSimplexFlow)
  exact ⟨y, hx.1.isDemandSimplexFlow, hy0,
    fun y' hy' ↦ hlag_eq ▸ capacityLagrangian_le_totalTravelCost hx.1.edgeLoad_le hy',
    fun x' hx' ↦ hlag_eq ▸ hlower x' hx'⟩

/-- **Primal-dual saddle-point characterization of path-LP optimality.** -/
theorem isLPMinPathFlow_iff_exists_isCapacitySaddlePoint {cap cost : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {x : PathFlow Q orig dest} :
    IsLPMinPathFlow cap cost demand x ↔
      ∃ y : TauCeti.Assignment Q ℝ, IsCapacitySaddlePoint cap cost demand x y :=
  ⟨exists_isCapacitySaddlePoint_of_isLPMinPathFlow,
    fun ⟨_, hsad⟩ ↦ isLPMinPathFlow_of_isCapacitySaddlePoint hsad⟩

/-- **Minimax strong duality (`max_{y ≥ 0} min_{x ∈ DemandSimplex} L(x, y) = min_{x ∈ X} c·x`).** -/
theorem sSup_dualObjective_eq_sInf_totalTravelCost {cap cost : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} (hcost : 0 ≤ cost)
    (hne : (feasiblePathFlows (orig := orig) (dest := dest) cap demand).Nonempty) :
    sSup (dualObjective (orig := orig) (dest := dest) cap cost demand ''
        {y : TauCeti.Assignment Q ℝ | 0 ≤ y}) =
      sInf (totalTravelCost (orig := orig) (dest := dest) cost ''
        feasiblePathFlows (orig := orig) (dest := dest) cap demand) := by
  obtain ⟨x, hx⟩ := exists_isLPMinPathFlow (cost := cost) hne
  obtain ⟨y, hsad⟩ := exists_isCapacitySaddlePoint_of_isLPMinPathFlow hx
  obtain ⟨hEq, hmax⟩ := dualObjective_eq_totalTravelCost_of_isCapacitySaddlePoint hcost hsad
  have hsup : IsGreatest (dualObjective (orig := orig) (dest := dest) cap cost demand ''
      {y' : TauCeti.Assignment Q ℝ | 0 ≤ y'})
      (dualObjective (orig := orig) (dest := dest) cap cost demand y) :=
    ⟨⟨y, hsad.2.1, rfl⟩, by rintro _ ⟨y', hy', rfl⟩; exact hmax y' hy'⟩
  have hinf : IsLeast (totalTravelCost (orig := orig) (dest := dest) cost ''
      feasiblePathFlows (orig := orig) (dest := dest) cap demand) (totalTravelCost cost x) :=
    ⟨⟨x, hx.1, rfl⟩, by rintro _ ⟨x', hx', rfl⟩; exact hx.2 x' hx'⟩
  rw [hsup.csSup_eq, hinf.csInf_eq, hEq]
end LagrangianDuality

section DualKktFinite
variable {V : Type*} {Q : V → V → Type*} {I J : Type*}
  [Finite V] [∀ u v, Finite (Q u v)] [Fintype I] [Fintype J]
  {orig : I → V} {dest : J → V}
/-- **Column-generation KKT optimality criterion.** -/
theorem isLPMinPathFlow_iff_exists_dual_kkt {cap cost : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {x : PathFlow Q orig dest} :
    IsLPMinPathFlow cap cost demand x ↔
      IsFeasiblePathFlow cap demand x ∧
      ∃ y : TauCeti.Assignment Q ℝ, 0 ≤ y ∧
        (∀ ⦃u v : V⦄ (e : Q u v), y e * (cap e - edgeLoad x e) = 0) ∧
        (∀ (i : I) (j : J) (p p' : TauCeti.SimplePath Q (orig i) (dest j)),
          0 < x i j p → pathCost (cost + y) p ≤ pathCost (cost + y) p') := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ u v, Fintype (Q u v) := fun u v ↦ Fintype.ofFinite (Q u v)
  rw [isLPMinPathFlow_iff_exists_isCapacitySaddlePoint]; simp only [isCapacitySaddlePoint_iff_kkt]
  exact ⟨fun ⟨y, hx, hy, hcs, hcol⟩ ↦ ⟨hx, y, hy, hcs, hcol⟩,
    fun ⟨hx, y, hy, hcs, hcol⟩ ↦ ⟨y, hx, hy, hcs, hcol⟩⟩
end DualKktFinite

/-! ### End-to-end integration on the time-expanded transportation network -/
section TimeExpandedIntegration
variable {R I J : Type*} {T : ℕ}
/-- Canonical embedding of origin centroids `I` into `TimeExpandedVertex R I J T`. -/
@[expose] def origTE : I → TimeExpandedVertex R I J T := TimeExpandedVertex.origin
theorem origTE_def : (origTE : I → TimeExpandedVertex R I J T) = TimeExpandedVertex.origin := rfl
@[simp, grind =] theorem origTE_apply (i : I) :
    (origTE i : TimeExpandedVertex R I J T) = .origin i := rfl
/-- Canonical embedding of aimed-arrival destination pairs `J × Fin T` into
`TimeExpandedVertex R I J T`. -/
@[expose] def destTE : J × Fin T → TimeExpandedVertex R I J T := fun jt ↦ .aimedDest jt.1 jt.2
theorem destTE_def :
    (destTE : J × Fin T → TimeExpandedVertex R I J T) = fun jt ↦ .aimedDest jt.1 jt.2 := rfl
@[simp, grind =] theorem destTE_apply (jt : J × Fin T) :
    (destTE jt : TimeExpandedVertex R I J T) = .aimedDest jt.1 jt.2 := rfl
/-- The origin embedding `origTE` is injective. -/
theorem injective_origTE : Function.Injective (origTE : I → TimeExpandedVertex R I J T) :=
  fun _ _ h ↦ by injection h
/-- The aimed-destination embedding `destTE` is injective. -/
theorem injective_destTE :
    Function.Injective (destTE : J × Fin T → TimeExpandedVertex R I J T) := by
  rintro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h; simp only [destTE_apply] at h; injection h with hj ht
  exact Prod.ext hj ht
/-- Origin vertices and aimed-destination vertices in `TimeExpandedVertex R I J T` are disjoint. -/
theorem origTE_ne_destTE (i : I) (jt : J × Fin T) :
    (origTE i : TimeExpandedVertex R I J T) ≠ destTE jt := by simp

private def isUncapacitatedTEHom {N : SpatialNetwork R I J}
    {a b : TimeExpandedVertex R I J T} : TimeExpandedHom N T a b → Prop
  | .junction _ _ => False
  | .originToReg _ | .road _ _ | .regToArrival _ _ | .arrivalToAimed _ _ _ => True

/-- `TimeExpandedVertex R I J T` is finite whenever `R`, `I`, and `J` are finite. -/
instance instFiniteTimeExpandedVertex [Finite R] [Finite I] [Finite J] :
    Finite (TimeExpandedVertex R I J T) :=
  Finite.of_equiv _ (timeExpandedVertexEquiv R I J T).symm

/-- **Uncapacitated-link reduction on the time-expanded network.** Whenever `M` is at least the
total network demand, feasibility under `timeExpandedCap N T M` depends solely on junction
capacities `N.junctionCap`. -/
theorem isFeasiblePathFlow_timeExpandedCap_iff_junctionCap
    [Finite R] [Fintype I] [Fintype J] (N : SpatialNetwork R I J) (T : ℕ)
    {M : ℝ} {demand : I → J × Fin T → ℝ} (hM : ∑ i : I, ∑ jt : J × Fin T, demand i jt ≤ M)
    {x : PathFlow (TimeExpandedHom N T) origTE destTE} :
    IsFeasiblePathFlow (timeExpandedCap N T M) demand x ↔
      (∀ i jt p, 0 ≤ x i jt p) ∧
      (∀ ⦃u v : R⦄ ⦃t₁ t₂ : Fin T⦄ (h : (u, v) ∈ N.junctionEdge)
        (ht : t₂.val = t₁.val + N.junctionFreeTime u v h),
        edgeLoad x (TimeExpandedHom.junction h ht) ≤ N.junctionCap u v h) ∧
      (∀ i jt, ∑ p ∈ TauCeti.simplePathFinset (TimeExpandedHom N T) (origTE i) (destTE jt),
        x i jt p = demand i jt) := by
  let U : Set (Σ a b, TimeExpandedHom N T a b) := {e | isUncapacitatedTEHom e.2.2}
  rw [isFeasiblePathFlow_cap_of_totalDemand (U := U) (cap := timeExpandedCap N T M)
    (fun _ _ _ _ ↦ rfl) (fun a b e he ↦ by
      cases e with
      | junction _ _ => exact False.elim he
      | originToReg _ | road _ _ | regToArrival _ | arrivalToAimed _ _ _ => simpa using hM)]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h u v t₁ t₂ hj ht ↦ ?_, ?_⟩
  · simpa [timeExpandedCap_junction] using h (TimeExpandedHom.junction hj ht) (fun hmem ↦ hmem)
  · intro h a b e he; cases e with
    | junction hj ht => simpa [timeExpandedCap_junction] using h hj ht
    | originToReg _ | road _ _ | regToArrival _ | arrivalToAimed _ _ _ =>
      exact False.elim (he (by simp [U, isUncapacitatedTEHom]))

/-- **Extended-capacity feasibility equivalence on the time-expanded network.** Whenever `M` is at
least the total network demand, `IsFeasiblePathFlow (timeExpandedCap N T M) demand x` is
equivalent to nonnegativity, demand satisfaction, and the `WithTop ℝ` capacity bounds
`timeExpandedCapWithTop N T` (where non-junction links have infinite capacity `⊤`). -/
theorem isFeasiblePathFlow_timeExpandedCap_iff_withTop
    [Finite R] [Fintype I] [Fintype J] (N : SpatialNetwork R I J) (T : ℕ)
    {M : ℝ} {demand : I → J × Fin T → ℝ} (hM : ∑ i : I, ∑ jt : J × Fin T, demand i jt ≤ M)
    {x : PathFlow (TimeExpandedHom N T) origTE destTE} :
    IsFeasiblePathFlow (timeExpandedCap N T M) demand x ↔
      (∀ i jt p, 0 ≤ x i jt p) ∧
      (∀ ⦃a b : TimeExpandedVertex R I J T⦄ (e : TimeExpandedHom N T a b),
        (edgeLoad x e : WithTop ℝ) ≤ timeExpandedCapWithTop N T e) ∧
      (∀ i jt, ∑ p ∈ TauCeti.simplePathFinset (TimeExpandedHom N T) (origTE i) (destTE jt),
        x i jt p = demand i jt) := by
  rw [isFeasiblePathFlow_timeExpandedCap_iff_junctionCap N T hM]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h a b e ↦ ?_, fun h u v t₁ t₂ hj ht ↦ ?_⟩
  · cases e with
    | junction hj ht => simpa [timeExpandedCapWithTop_junction] using h hj ht
    | originToReg _ | road _ _ | regToArrival _ | arrivalToAimed _ _ _ => exact le_top
  · simpa [timeExpandedCapWithTop_junction] using h (TimeExpandedHom.junction hj ht)

/-- **Junction-only path availability on the time-expanded network.** Whenever `x` is nonnegative,
meets `demand`, and `M` strictly exceeds the total network demand, a simple path `p` is available at
`x` under `timeExpandedCap N T M` if and only if every junction link traversed by `p` has strictly
positive residual capacity `edgeLoad x e < N.junctionCap u v h`. -/
theorem isAvailablePath_timeExpandedCap_iff_junctionCap
    [Finite R] [Fintype I] [Fintype J] (N : SpatialNetwork R I J) (T : ℕ)
    {M : ℝ} {demand : I → J × Fin T → ℝ} (hM : ∑ i : I, ∑ jt : J × Fin T, demand i jt < M)
    {x : PathFlow (TimeExpandedHom N T) origTE destTE}
    (hnonneg : ∀ i jt p, 0 ≤ x i jt p)
    (hdem : ∀ i jt, ∑ p ∈ TauCeti.simplePathFinset (TimeExpandedHom N T) (origTE i) (destTE jt),
      x i jt p = demand i jt)
    {i : I} {jt : J × Fin T}
    (p : TauCeti.SimplePath (TimeExpandedHom N T) (origTE i) (destTE jt)) :
    IsAvailablePath (timeExpandedCap N T M) x p ↔
      ∀ ⦃u v : R⦄ ⦃t₁ t₂ : Fin T⦄ (h : (u, v) ∈ N.junctionEdge)
        (ht : t₂.val = t₁.val + N.junctionFreeTime u v h),
        (⟨TimeExpandedVertex.regular u t₁, TimeExpandedVertex.regular v t₂,
            TimeExpandedHom.junction h ht⟩ :
          Σ a b, TimeExpandedHom N T a b) ∈ p.1.arrows →
          edgeLoad x (TimeExpandedHom.junction h ht) < N.junctionCap u v h := by
  rw [isAvailablePath_iff_forall_lt]
  refine ⟨fun h u v t₁ t₂ hj ht hmem ↦ ?_, fun h a b e hmem ↦ ?_⟩
  · simpa [timeExpandedCap_junction] using h (TimeExpandedHom.junction hj ht) hmem
  · cases e with
    | junction hj ht => simpa [timeExpandedCap_junction] using h hj ht hmem
    | originToReg _ | road _ _ | regToArrival _ | arrivalToAimed _ _ _ =>
      exact (edgeLoad_le_totalDemand hnonneg hdem _).trans_lt (by simpa using hM)

/-- **Extended-capacity path availability equivalence on the time-expanded network.** Whenever `x`
is nonnegative, meets `demand`, and `M` strictly exceeds total demand, `IsAvailablePath` under
`timeExpandedCap N T M` coincides with strict inequality under `timeExpandedCapWithTop N T`. -/
theorem isAvailablePath_timeExpandedCap_iff_withTop
    [Finite R] [Fintype I] [Fintype J] (N : SpatialNetwork R I J) (T : ℕ)
    {M : ℝ} {demand : I → J × Fin T → ℝ} (hM : ∑ i : I, ∑ jt : J × Fin T, demand i jt < M)
    {x : PathFlow (TimeExpandedHom N T) origTE destTE}
    (hnonneg : ∀ i jt p, 0 ≤ x i jt p)
    (hdem : ∀ i jt, ∑ p ∈ TauCeti.simplePathFinset (TimeExpandedHom N T) (origTE i) (destTE jt),
      x i jt p = demand i jt)
    {i : I} {jt : J × Fin T}
    (p : TauCeti.SimplePath (TimeExpandedHom N T) (origTE i) (destTE jt)) :
    IsAvailablePath (timeExpandedCap N T M) x p ↔
      ∀ ⦃a b : TimeExpandedVertex R I J T⦄ (e : TimeExpandedHom N T a b),
        (⟨a, b, e⟩ : Σ u v, TimeExpandedHom N T u v) ∈ p.1.arrows →
          (edgeLoad x e : WithTop ℝ) < timeExpandedCapWithTop N T e := by
  rw [isAvailablePath_timeExpandedCap_iff_junctionCap N T hM hnonneg hdem p]
  refine ⟨fun h a b e hmem ↦ ?_, fun h u v t₁ t₂ hj ht hmem ↦ ?_⟩
  · cases e with
    | junction hj ht => simpa [timeExpandedCapWithTop_junction] using h hj ht hmem
    | originToReg _ | road _ _ | regToArrival _ | arrivalToAimed _ _ _ =>
      exact WithTop.coe_lt_top _
  · simpa [timeExpandedCapWithTop_junction] using h (TimeExpandedHom.junction hj ht) hmem

/-- **Extended-capacity user-equilibrium equivalence on the time-expanded network.** Whenever `M`
strictly exceeds the total network demand, `IsEquilibriumPathFlow (timeExpandedCap N T M)` is
equivalent to feasibility and complementarity with respect to the extended capacities
`timeExpandedCapWithTop N T`. -/
theorem isEquilibriumPathFlow_timeExpandedCap_iff_withTop
    [Finite R] [Fintype I] [Fintype J] (N : SpatialNetwork R I J) (T : ℕ)
    (arrivalCost : J → Fin T → Fin T → ℝ) {M : ℝ} {demand : I → J × Fin T → ℝ}
    (hM : ∑ i : I, ∑ jt : J × Fin T, demand i jt < M)
    {x : PathFlow (TimeExpandedHom N T) origTE destTE} :
    IsEquilibriumPathFlow (timeExpandedCap N T M) (timeExpandedCost N T arrivalCost) demand x ↔
      (∀ i jt p, 0 ≤ x i jt p) ∧
      (∀ ⦃a b : TimeExpandedVertex R I J T⦄ (e : TimeExpandedHom N T a b),
        (edgeLoad x e : WithTop ℝ) ≤ timeExpandedCapWithTop N T e) ∧
      (∀ i jt, ∑ p ∈ TauCeti.simplePathFinset (TimeExpandedHom N T) (origTE i) (destTE jt),
        x i jt p = demand i jt) ∧
      ∀ (i : I) (jt : J × Fin T)
        (p p' : TauCeti.SimplePath (TimeExpandedHom N T) (origTE i) (destTE jt)),
        (∀ ⦃a b : TimeExpandedVertex R I J T⦄ (e : TimeExpandedHom N T a b),
          (⟨a, b, e⟩ : Σ u v, TimeExpandedHom N T u v) ∈ p'.1.arrows →
            (edgeLoad x e : WithTop ℝ) < timeExpandedCapWithTop N T e) →
        0 ≤ (pathCost (timeExpandedCost N T arrivalCost) p' -
          pathCost (timeExpandedCost N T arrivalCost) p) * x i jt p := by
  rw [isEquilibriumPathFlow_iff, isFeasiblePathFlow_timeExpandedCap_iff_withTop N T hM.le]
  refine ⟨fun ⟨⟨hnn, hcap, hdem⟩, hcomp⟩ ↦ ⟨hnn, hcap, hdem, fun i jt p p' hp' ↦ ?_⟩,
    fun ⟨hnn, hcap, hdem, hcomp⟩ ↦ ⟨⟨hnn, hcap, hdem⟩, fun i jt p p' hp' ↦ ?_⟩⟩
  · exact hcomp i jt p p'
      ((isAvailablePath_timeExpandedCap_iff_withTop N T hM hnn hdem p').mpr hp')
  · exact hcomp i jt p p'
      ((isAvailablePath_timeExpandedCap_iff_withTop N T hM hnn hdem p').mp hp')

section IntegrationTheorems
variable [Fintype R] [Fintype I] [Fintype J]
/-- **Cycle-free link-to-path decomposition on a strictly layered time-expanded network.** -/
theorem exists_feasiblePathFlow_eq_of_isFeasibleLinkFlow_timeExpanded (N : SpatialNetwork R I J)
    (T : ℕ) (arrivalCost : J → Fin T → Fin T → ℝ) (M : ℝ) {demand : I → J × Fin T → ℝ}
    (hroad : ∀ u v h, 1 ≤ N.roadFreeTime u v h) (hjunc : ∀ u v h, 1 ≤ N.junctionFreeTime u v h)
    (hdem : ∀ i jt, 0 ≤ demand i jt) {f : OriginLinkFlow (TimeExpandedHom N T) I}
    (hf : IsFeasibleLinkFlow origTE destTE (timeExpandedCap N T M) demand f) :
    ∃ x : PathFlow (TimeExpandedHom N T) origTE destTE,
      IsFeasiblePathFlow (timeExpandedCap N T M) demand x ∧ pathToOriginLinkFlow x = f ∧
      totalTravelCost (timeExpandedCost N T arrivalCost) x =
        linkTravelCost (timeExpandedCost N T arrivalCost) f :=
  exists_feasiblePathFlow_eq_of_isFeasibleLinkFlow_of_isAcyclic injective_destTE origTE_ne_destTE
    hdem (fun i ↦ isAcyclic_assignment_timeExpandedHom (N := N) hroad hjunc (f i)) hf

/-- **End-to-end dynamic traffic equilibrium, link-based MCMF, and strong Lagrangian duality on a
time-expanded transportation network.** -/
theorem timeExpanded_equilibrium_lp_duality (N : SpatialNetwork R I J) (T : ℕ)
    {arrivalCost : J → Fin T → Fin T → ℝ} (harr : ∀ j t' t, 0 ≤ arrivalCost j t' t)
    (M : ℝ) {demand : I → J × Fin T → ℝ}
    (hne : (feasiblePathFlows (Q := TimeExpandedHom N T) (orig := origTE) (dest := destTE)
      (timeExpandedCap N T M) demand).Nonempty) :
    ∃ (x : PathFlow (TimeExpandedHom N T) origTE destTE)
      (y : TauCeti.Assignment (TimeExpandedHom N T) ℝ),
      IsEquilibriumPathFlow (timeExpandedCap N T M) (timeExpandedCost N T arrivalCost) demand x ∧
      IsVISol (timeExpandedCap N T M) (timeExpandedCost N T arrivalCost) demand x ∧
      IsLPMinPathFlow (timeExpandedCap N T M) (timeExpandedCost N T arrivalCost) demand x ∧
      IsOptimalLinkFlow origTE destTE (timeExpandedCap N T M)
        (timeExpandedCost N T arrivalCost) demand (pathToOriginLinkFlow x) ∧
      IsCapacitySaddlePoint (timeExpandedCap N T M) (timeExpandedCost N T arrivalCost) demand x y ∧
      linkTravelCost (timeExpandedCost N T arrivalCost) (pathToOriginLinkFlow x) =
        totalTravelCost (timeExpandedCost N T arrivalCost) x ∧
      dualObjective (orig := origTE) (dest := destTE) (timeExpandedCap N T M)
        (timeExpandedCost N T arrivalCost) demand y =
        totalTravelCost (timeExpandedCost N T arrivalCost) x ∧
      0 ≤ y ∧
      (∀ ⦃a b : TimeExpandedVertex R I J T⦄ (e : TimeExpandedHom N T a b),
        y e * (timeExpandedCap N T M e - edgeLoad x e) = 0) ∧
      (∀ (i : I) (jt : J × Fin T)
        (p p' : TauCeti.SimplePath (TimeExpandedHom N T) (origTE i) (destTE jt)),
        0 < x i jt p → pathCost (timeExpandedCost N T arrivalCost + y) p ≤
          pathCost (timeExpandedCost N T arrivalCost + y) p') := by
  have hcost : 0 ≤ timeExpandedCost N T arrivalCost := timeExpandedCost_nonneg N T harr
  obtain ⟨x, hx_eq, hx_lp⟩ :=
    exists_isEquilibriumPathFlow_and_isLPMinPathFlow
      (cost := timeExpandedCost N T arrivalCost) hne
  obtain ⟨y, hsad⟩ := exists_isCapacitySaddlePoint_of_isLPMinPathFlow hx_lp
  obtain ⟨hdual_eq, -⟩ := dualObjective_eq_totalTravelCost_of_isCapacitySaddlePoint hcost hsad
  have hkkt := isCapacitySaddlePoint_iff_kkt.mp hsad
  exact ⟨x, y, hx_eq, isVISol_iff_isLPMinPathFlow.mpr hx_lp, hx_lp,
    isOptimalLinkFlow_pathToOriginLinkFlow injective_destTE origTE_ne_destTE hcost hx_lp,
    hsad, linkTravelCost_pathToOriginLinkFlow _ x, hdual_eq, hkkt.2.1, hkkt.2.2.1, hkkt.2.2.2⟩
end IntegrationTheorems

section BottleneckWitness
/-- Concrete multi-OD bottleneck spatial network on three regular nodes (`Fin 3`), two origin
centroids (`Fin 2`), and two destination centroids (`Fin 2`), sharing a point-queue road `0 → 1`
(free-flow time `1`) and capacitated bottleneck junction `1 → 2` (free-flow time `1`,
capacity `1`). -/
@[expose] def multiODBottleneckNetwork : SpatialNetwork (Fin 3) (Fin 2) (Fin 2) where
  roadEdge := {p | p.1 = 0 ∧ p.2 = 1}
  junctionEdge := {p | p.1 = 1 ∧ p.2 = 2}
  disjoint_edges u v h := by rcases h with ⟨⟨rfl, _⟩, ⟨h1, _⟩⟩; cases h1
  originConn := {p | p.2 = 0}
  destConn := {p | p.1 = 2}
  roadFreeTime _ _ _ := 1
  junctionFreeTime _ _ _ := 1
  originFreeTime _ _ _ := 0
  destFreeTime _ _ _ := 0
  junctionCap _ _ _ := 1
  junctionCap_nonneg _ _ _ := zero_le_one

private def bnAimedWalk (i : Fin 2) (jt : Fin 2 × Fin 5) :
    TauCeti.ArrowWalk (TimeExpandedHom multiODBottleneckNetwork 5)
      (.origin i) (.aimedDest jt.1 jt.2) :=
  (((((TauCeti.ArrowWalk.nil (TimeExpandedVertex.origin i)).cons
      (TimeExpandedHom.originToReg (N := multiODBottleneckNetwork) (T := 5)
        (t := ⟨1, by omega⟩) (show (i, (0 : Fin 3)) ∈ multiODBottleneckNetwork.originConn
          from rfl))).cons
      (TimeExpandedHom.road (N := multiODBottleneckNetwork) (T := 5)
        (t₁ := ⟨1, by omega⟩) (t₂ := ⟨2, by omega⟩) ⟨rfl, rfl⟩ (Nat.le_refl 2))).cons
      (TimeExpandedHom.junction (N := multiODBottleneckNetwork) (T := 5)
        (t₁ := ⟨2, by omega⟩) (t₂ := ⟨3, by omega⟩) ⟨rfl, rfl⟩ rfl)).cons
      (TimeExpandedHom.regToArrival (N := multiODBottleneckNetwork) (T := 5)
        (t₁ := ⟨3, by omega⟩) (t₂ := ⟨3, by omega⟩)
        (show ((2 : Fin 3), jt.1) ∈ multiODBottleneckNetwork.destConn from rfl) rfl)).cons
      (TimeExpandedHom.arrivalToAimed jt.1 ⟨3, by omega⟩ jt.2)

private def bnAimedPath (i : Fin 2) (jt : Fin 2 × Fin 5) :
    TauCeti.SimplePath (TimeExpandedHom multiODBottleneckNetwork 5) (origTE i) (destTE jt) :=
  ⟨bnAimedWalk i jt,
    isPath_of_arrowWalk_timeExpandedHom (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) _⟩

private lemma walkCost_bnAimedWalk (arrivalCost : Fin 2 → Fin 5 → Fin 5 → ℝ)
    (i : Fin 2) (jt : Fin 2 × Fin 5) :
    TauCeti.walkCost (timeExpandedCost multiODBottleneckNetwork 5 arrivalCost)
      (bnAimedWalk i jt) =
      2 + arrivalCost jt.1 ⟨3, by omega⟩ jt.2 := by
  have h := walkCost_origin_to_aimedDest (N := multiODBottleneckNetwork) (T := 5) arrivalCost
    (i := i) (j := jt.1) (t_aim := jt.2)
    (show (i, (0 : Fin 3)) ∈ multiODBottleneckNetwork.originConn from rfl)
    (show ((2 : Fin 3), jt.1) ∈ multiODBottleneckNetwork.destConn from rfl)
    (show (⟨3, by omega⟩ : Fin 5).val = (⟨3, by omega⟩ : Fin 5).val +
      multiODBottleneckNetwork.destFreeTime 2 jt.1 _ by rfl)
    (((TauCeti.ArrowWalk.nil (.regular 0 ⟨1, by omega⟩)).cons
      (TimeExpandedHom.road (N := multiODBottleneckNetwork) (T := 5)
        (t₁ := ⟨1, by omega⟩) (t₂ := ⟨2, by omega⟩) ⟨rfl, rfl⟩ (Nat.le_refl 2))).cons
      (TimeExpandedHom.junction (N := multiODBottleneckNetwork) (T := 5)
        (t₁ := ⟨2, by omega⟩) (t₂ := ⟨3, by omega⟩) ⟨rfl, rfl⟩ rfl))
  have h0 : multiODBottleneckNetwork.originFreeTime i 0
      (show (i, (0 : Fin 3)) ∈ multiODBottleneckNetwork.originConn from rfl) = 0 := rfl
  rw [h0, Nat.cast_zero, zero_add] at h
  exact h.trans (by norm_num)

/-- **Concrete multi-period, multi-OD dynamic bottleneck witness.** On `multiODBottleneckNetwork`
with two origins, two destinations, bottleneck capacity `1`, horizon `T = 5`, schedule-delay cost
`arrivalPenalty 2 (1/2)`, and multi-OD aimed demands `(0, 0, t = 3)` and `(1, 1, t = 4)`, the
end-to-end pipeline is jointly inhabited with strictly positive optimal travel cost bounded above
by `7 / 4`. -/
theorem bottleneck_timeExpanded_pipeline_witness :
    let N := multiODBottleneckNetwork
    let arrivalCost : Fin 2 → Fin 5 → Fin 5 → ℝ :=
      fun _ t' t ↦ 2 * max 0 ((t'.val : ℝ) - (t.val : ℝ)) +
        (1 / 2) * max 0 ((t.val : ℝ) - (t'.val : ℝ))
    let demand : Fin 2 → Fin 2 × Fin 5 → ℝ := fun i jt ↦
      if i = 0 ∧ jt.1 = 0 ∧ jt.2 = ⟨3, by omega⟩ then 1 / 2
      else if i = 1 ∧ jt.1 = 1 ∧ jt.2 = ⟨4, by omega⟩ then 1 / 4
      else 0
    ∃ (x : PathFlow (TimeExpandedHom N 5) origTE destTE)
      (y : TauCeti.Assignment (TimeExpandedHom N 5) ℝ),
      IsEquilibriumPathFlow (timeExpandedCap N 5 1)
        (timeExpandedCost N 5 arrivalCost) demand x ∧
      IsVISol (timeExpandedCap N 5 1) (timeExpandedCost N 5 arrivalCost) demand x ∧
      IsLPMinPathFlow (timeExpandedCap N 5 1) (timeExpandedCost N 5 arrivalCost) demand x ∧
      IsOptimalLinkFlow origTE destTE (timeExpandedCap N 5 1)
        (timeExpandedCost N 5 arrivalCost) demand (pathToOriginLinkFlow x) ∧
      IsCapacitySaddlePoint (timeExpandedCap N 5 1)
        (timeExpandedCost N 5 arrivalCost) demand x y ∧
      dualObjective (orig := origTE) (dest := destTE) (timeExpandedCap N 5 1)
        (timeExpandedCost N 5 arrivalCost) demand y =
        totalTravelCost (timeExpandedCost N 5 arrivalCost) x ∧
      0 < totalTravelCost (timeExpandedCost N 5 arrivalCost) x ∧
      totalTravelCost (timeExpandedCost N 5 arrivalCost) x ≤ 7 / 4 := by
  intro N arrivalCost demand
  let x₀ : PathFlow (TimeExpandedHom N 5) origTE destTE :=
    allOrNothingPathFlow demand bnAimedPath
  have hdem_nn : ∀ i jt, 0 ≤ demand i jt := fun _ _ ↦ by
    dsimp [demand]; split_ifs <;> norm_num
  have htot_dem : ∑ i : Fin 2, ∑ jt : Fin 2 × Fin 5, demand i jt = 3 / 4 := by
    simp only [Fin.sum_univ_two, Fintype.sum_prod_type, Fin.sum_univ_five, demand]
    norm_num
  have hsim₀ := isDemandSimplexFlow_allOrNothingPathFlow hdem_nn bnAimedPath
  have hfeas₀ : IsFeasiblePathFlow (timeExpandedCap N 5 1) demand x₀ :=
    ⟨hsim₀.1, fun a b e ↦ (edgeLoad_le_totalDemand hsim₀.1 hsim₀.2 e).trans
      (by
        rw [htot_dem]
        cases e with
        | junction _ _ =>
          rw [timeExpandedCap_junction]; dsimp [N, multiODBottleneckNetwork]; norm_num
        | originToReg _ => rw [timeExpandedCap_originToReg]; norm_num
        | road _ _ => rw [timeExpandedCap_road]; norm_num
        | regToArrival _ _ => rw [timeExpandedCap_regToArrival]; norm_num
        | arrivalToAimed _ _ _ => rw [timeExpandedCap_arrivalToAimed]; norm_num),
      hsim₀.2⟩
  have harr : ∀ j t' t, 0 ≤ arrivalCost j t' t := fun _ _ _ ↦ by
    simpa only [arrivalPenalty_def] using
      arrivalPenalty_nonneg (α := (2 : ℝ)) (β := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨x, y, hx_eq, hx_vi, hx_lp, hx_link, hsad, -, hdual_eq, -, -, -⟩ :=
    timeExpanded_equilibrium_lp_duality N 5 harr 1 ⟨x₀, hfeas₀⟩
  have hcost_path : ∀ (i : Fin 2) (jt : Fin 2 × Fin 5),
      pathCost (timeExpandedCost N 5 arrivalCost) (bnAimedPath i jt) =
        2 + arrivalCost jt.1 ⟨3, by omega⟩ jt.2 := fun i jt ↦ by
    rw [pathCost_def]; exact walkCost_bnAimedWalk arrivalCost i jt
  have hcost_x₀ : totalTravelCost (timeExpandedCost N 5 arrivalCost) x₀ = 13 / 8 := by
    dsimp [x₀]; rw [totalTravelCost_allOrNothingPathFlow, Fin.sum_univ_two]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_five, hcost_path,
      demand, arrivalCost]
    norm_num
  have hpath_ge : ∀ p : TauCeti.SimplePath (TimeExpandedHom N 5)
      (origTE (0 : Fin 2)) (destTE ((0 : Fin 2), ⟨3, by omega⟩)),
      1 ≤ pathCost (timeExpandedCost N 5 arrivalCost) p := fun p ↦ by
    rw [pathCost_def]
    obtain ⟨v₀', v_end, t_dep', t_end, t_arr', h₀', h_dest, ht_dest, r, hp⟩ :=
      exists_decomp_origin_to_aimedDest (N := N) (T := 5)
        (i := (0 : Fin 2)) (j := (0 : Fin 2)) (t_aim := ⟨3, by omega⟩) p.1
    rw [(congrArg (TauCeti.walkCost (timeExpandedCost N 5 arrivalCost)) hp).trans
      (walkCost_origin_to_aimedDest arrivalCost h₀' h_dest ht_dest r)]
    have hv0 : v₀' = 0 := h₀'; have hvend : v_end = 2 := h_dest; subst hv0; subst hvend
    have hr_ne : r.length ≠ 0 := fun h0 ↦ by
      have hveq : (TimeExpandedVertex.regular (0 : Fin 3) t_dep' :
          TimeExpandedVertex (Fin 3) (Fin 2) (Fin 2) 5) = .regular 2 t_end :=
        @Quiver.Path.eq_of_length_zero _ ⟨TimeExpandedHom N 5⟩ _ _ r h0
      injection hveq with h02; cases h02
    have hrank := vertexRank_lt_of_arrowWalk_of_length_pos (fun _ _ _ ↦ le_rfl)
      (fun _ _ _ ↦ le_rfl) r (Nat.pos_of_ne_zero hr_ne)
    simp only [vertexRank_regular] at hrank
    have hnat : t_dep'.val + 1 ≤ t_arr'.val := by
      have : N.destFreeTime 2 0 h_dest = 0 := rfl; omega
    have hcast : ((t_dep'.val + 1 : ℕ) : ℝ) ≤ (t_arr'.val : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast
    linarith [harr 0 t_arr' ⟨3, by omega⟩, (Nat.cast_nonneg (N.originFreeTime 0 0 h₀') :
      (0 : ℝ) ≤ (N.originFreeTime 0 0 h₀' : ℝ))]
  have hdem0 : demand 0 ((0 : Fin 2), ⟨3, by omega⟩) = 1 / 2 := by simp [demand]
  have hsum_ge : (1 / 2 : ℝ) ≤ ∑ p ∈ TauCeti.simplePathFinset (TimeExpandedHom N 5)
      (origTE (0 : Fin 2)) (destTE ((0 : Fin 2), ⟨3, by omega⟩)),
      x 0 ((0 : Fin 2), ⟨3, by omega⟩) p * pathCost (timeExpandedCost N 5 arrivalCost) p := by
    calc (1 / 2 : ℝ) = ∑ p ∈ TauCeti.simplePathFinset (TimeExpandedHom N 5)
            (origTE (0 : Fin 2)) (destTE ((0 : Fin 2), ⟨3, by omega⟩)),
            x 0 ((0 : Fin 2), ⟨3, by omega⟩) p * 1 := by
          simp only [mul_one]
          exact ((hx_lp.1.sum_eq_demand 0 ((0 : Fin 2), ⟨3, by omega⟩)).trans hdem0).symm
      _ ≤ _ := sum_le_sum fun p _ ↦
          mul_le_mul_of_nonneg_left (hpath_ge p) (hx_lp.1.nonneg 0 _ p)
  have htot_ge : (∑ p ∈ TauCeti.simplePathFinset (TimeExpandedHom N 5)
      (origTE (0 : Fin 2)) (destTE ((0 : Fin 2), ⟨3, by omega⟩)),
      x 0 ((0 : Fin 2), ⟨3, by omega⟩) p * pathCost (timeExpandedCost N 5 arrivalCost) p) ≤
      totalTravelCost (timeExpandedCost N 5 arrivalCost) x := by
    rw [totalTravelCost_def]
    refine (single_le_sum (f := fun jt : Fin 2 × Fin 5 ↦
        ∑ p ∈ TauCeti.simplePathFinset (TimeExpandedHom N 5) (origTE (0 : Fin 2)) (destTE jt),
          x 0 jt p * pathCost (timeExpandedCost N 5 arrivalCost) p)
      (fun jt _ ↦ sum_nonneg fun p _ ↦ mul_nonneg (hx_lp.1.nonneg 0 jt p)
        (pathCost_nonneg (timeExpandedCost_nonneg N 5 harr) p))
      (mem_univ ((0 : Fin 2), ⟨3, by omega⟩))).trans ?_
    exact single_le_sum (f := fun i : Fin 2 ↦ ∑ jt : Fin 2 × Fin 5,
        ∑ p ∈ TauCeti.simplePathFinset (TimeExpandedHom N 5) (origTE i) (destTE jt),
          x i jt p * pathCost (timeExpandedCost N 5 arrivalCost) p)
      (fun i _ ↦ sum_nonneg fun jt _ ↦ sum_nonneg fun p _ ↦ mul_nonneg (hx_lp.1.nonneg i jt p)
        (pathCost_nonneg (timeExpandedCost_nonneg N 5 harr) p)) (mem_univ (0 : Fin 2))
  have hle_opt := (hx_lp.2 x₀ hfeas₀).trans_eq hcost_x₀
  exact ⟨x, y, hx_eq, hx_vi, hx_lp, hx_link, hsad, hdual_eq, by linarith, by linarith⟩
end BottleneckWitness
end TimeExpandedIntegration
end Papers.arxiv_2408_17196
