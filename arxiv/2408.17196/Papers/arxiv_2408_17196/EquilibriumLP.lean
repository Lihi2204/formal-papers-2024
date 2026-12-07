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

public import PaperLib.Combinatorics.Network.MultiCommodity
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Equilibrium Traffic Assignment via Complementarity, Variational Inequality, and Linear Programming

Formalizes the discrete-time mathematical formulations of equilibrium dynamic traffic assignment on
a finite directed network `Q : V → V → Type*` (`TauCeti.Assignment`, `TauCeti.SimplePath`,
`TauCeti.walkCost`, `TauCeti.pathFlowToArc`, `TauCeti.totalArcFlow`):

* Path flows (`PathFlow`), path travel costs (`pathCost`), aggregate arc loads (`edgeLoad`),
  total travel cost (`totalTravelCost`), and exact path-to-link cost equivalence with
  `TauCeti.assignmentCost`.
* The feasible polytope (`IsFeasiblePathFlow`, `feasiblePathFlows`), its convexity, closedness,
  and compactness, plus uncapacitated-edge capping equivalence at the total network demand.
* Available paths (`IsAvailablePath`), their strict-slack and incremental-capacity
  characterizations, and the complementarity user-equilibrium condition (`IsEquilibriumPathFlow`).
* The variational inequality (`IsVISol`), the VI-to-equilibrium implication
  (`isEquilibriumPathFlow_of_isVISol`), equivalence with the linear program (`IsLPMinPathFlow`,
  `isVISol_iff_isLPMinPathFlow`), and existence of an equilibrium LP minimizer whenever the
  feasible set is nonempty (`exists_isEquilibriumPathFlow_and_isLPMinPathFlow`).
* A concrete 4-vertex, 2-commodity bottleneck witness
  (`exists_nonunique_equilibrium_strict_cost_gap`) showing non-uniqueness of equilibria, a strict
  cost gap between a non-optimal equilibrium and the system optimum, and failure of the converse of
  `isEquilibriumPathFlow_of_isVISol`.

## Main declarations

* `Papers.arxiv_2408_17196.PathFlow`, `Papers.arxiv_2408_17196.pathCost`,
  `Papers.arxiv_2408_17196.edgeLoad`, `Papers.arxiv_2408_17196.totalTravelCost`,
  `Papers.arxiv_2408_17196.totalTravelCost_eq_assignmentCost_edgeLoad`.
* `Papers.arxiv_2408_17196.IsFeasiblePathFlow`, `Papers.arxiv_2408_17196.feasiblePathFlows`,
  `Papers.arxiv_2408_17196.convex_feasiblePathFlows`,
  `Papers.arxiv_2408_17196.isClosed_feasiblePathFlows`,
  `Papers.arxiv_2408_17196.isCompact_feasiblePathFlows`,
  `Papers.arxiv_2408_17196.isFeasiblePathFlow_cap_of_totalDemand`.
* `Papers.arxiv_2408_17196.IsAvailablePath`,
  `Papers.arxiv_2408_17196.isAvailablePath_iff_forall_lt`,
  `Papers.arxiv_2408_17196.addSinglePathFlow`, `Papers.arxiv_2408_17196.shiftPathFlow`,
  `Papers.arxiv_2408_17196.isAvailablePath_iff_exists_inc_cap`.
* `Papers.arxiv_2408_17196.IsEquilibriumPathFlow`,
  `Papers.arxiv_2408_17196.isEquilibriumPathFlow_iff_eq_zero_or_le`.
* `Papers.arxiv_2408_17196.IsVISol`, `Papers.arxiv_2408_17196.isEquilibriumPathFlow_of_isVISol`.
* `Papers.arxiv_2408_17196.IsLPMinPathFlow`, `Papers.arxiv_2408_17196.isVISol_iff_isLPMinPathFlow`,
  `Papers.arxiv_2408_17196.isEquilibriumPathFlow_of_isLPMinPathFlow`,
  `Papers.arxiv_2408_17196.exists_isLPMinPathFlow`,
  `Papers.arxiv_2408_17196.exists_isEquilibriumPathFlow_and_isLPMinPathFlow`.
* `Papers.arxiv_2408_17196.exists_nonunique_equilibrium_strict_cost_gap`.

## Source correspondence

Formalizes Section 3.1 ("Mathematical Formulations") and the non-uniqueness remark in the
Conclusion of `main.tex` (`arXiv:2408.17196v1`):
* Complementarity and feasible set (Section 3.1, complementarity and capacity/demand conditions):
  `PathFlow`, `pathCost`, `edgeLoad`, `IsFeasiblePathFlow`, `feasiblePathFlows`,
  `IsAvailablePath`, `IsEquilibriumPathFlow`, `isEquilibriumPathFlow_iff_eq_zero_or_le`.
* Variational inequality (Section 3.1) and Lemma 1 (VI implies equilibrium):
  `IsVISol`, `isEquilibriumPathFlow_of_isVISol`.
* Linear programming (Section 3.1) and Theorem 3.1 (existence of equilibrium LP minimizer):
  `totalTravelCost`, `convex_feasiblePathFlows`, `isCompact_feasiblePathFlows`,
  `IsLPMinPathFlow`, `isVISol_iff_isLPMinPathFlow`, `isEquilibriumPathFlow_of_isLPMinPathFlow`,
  `exists_isLPMinPathFlow`, `exists_isEquilibriumPathFlow_and_isLPMinPathFlow`.
* Non-uniqueness and cost gap (Conclusion): `exists_nonunique_equilibrium_strict_cost_gap`.
-/

public section
namespace Papers.arxiv_2408_17196
open Finset

/-! ### Path flows, path travel costs, and elementary updates -/
section BasicDefs
variable {V : Type*} {Q : V → V → Type*} {I J : Type*}

/-- A multi-commodity path flow vector assigning a real flow value `x i j p` to every simple
directed path `p` from origin `orig i` to destination `dest j` in the arrow family `Q`. -/
abbrev PathFlow (Q : V → V → Type*) (orig : I → V) (dest : J → V) :=
  ∀ (i : I) (j : J), TauCeti.SimplePath Q (orig i) (dest j) → ℝ

/-- The fixed additive travel cost `pathCost cost p` of a simple directed path `p`, given by the
sum of arrow travel costs `TauCeti.walkCost cost p.1` along its traversed arrows. -/
@[expose] def pathCost (cost : TauCeti.Assignment Q ℝ) {s t : V}
    (p : TauCeti.SimplePath Q s t) : ℝ :=
  TauCeti.walkCost cost p.1
theorem pathCost_def (cost : TauCeti.Assignment Q ℝ) {s t : V} (p : TauCeti.SimplePath Q s t) :
    pathCost cost p = TauCeti.walkCost cost p.1 := rfl
@[simp] theorem pathCost_nil (cost : TauCeti.Assignment Q ℝ) (s : V) :
    pathCost cost (TauCeti.SimplePath.nil (Q := Q) s) = 0 := rfl
@[simp] theorem pathCost_single (cost : TauCeti.Assignment Q ℝ) {s t : V} (e : Q s t)
    (hst : s ≠ t) : pathCost cost (TauCeti.SimplePath.single e hst) = cost e := by
  simp [pathCost_def]
@[simp] theorem pathCost_zero {s t : V} (p : TauCeti.SimplePath Q s t) :
    pathCost (0 : TauCeti.Assignment Q ℝ) p = 0 := TauCeti.walkCost_zero p.1
@[simp] theorem pathCost_add (c₁ c₂ : TauCeti.Assignment Q ℝ) {s t : V}
    (p : TauCeti.SimplePath Q s t) : pathCost (c₁ + c₂) p = pathCost c₁ p + pathCost c₂ p :=
  TauCeti.walkCost_add c₁ c₂ p.1
@[simp] theorem pathCost_neg (c : TauCeti.Assignment Q ℝ) {s t : V}
    (p : TauCeti.SimplePath Q s t) : pathCost (-c) p = -pathCost c p := TauCeti.walkCost_neg c p.1
@[simp] theorem pathCost_sub (c₁ c₂ : TauCeti.Assignment Q ℝ) {s t : V}
    (p : TauCeti.SimplePath Q s t) : pathCost (c₁ - c₂) p = pathCost c₁ p - pathCost c₂ p :=
  TauCeti.walkCost_sub c₁ c₂ p.1

/-- Arrowwise nonnegative travel costs yield nonnegative path travel costs. -/
theorem pathCost_nonneg {cost : TauCeti.Assignment Q ℝ} (hcost : 0 ≤ cost) {s t : V}
    (p : TauCeti.SimplePath Q s t) : 0 ≤ pathCost cost p := by
  rw [pathCost_def, TauCeti.walkCost_def]
  exact List.sum_nonneg fun r hr ↦ by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hr; exact hcost a.1 a.2.1 a.2.2

/-- Path flow obtained from `x` by adding `δ` to the flow on the single simple path `p` of
origin-destination pair `(i, j)` while leaving all other path flows unchanged. -/
@[expose] noncomputable def addSinglePathFlow {orig : I → V} {dest : J → V}
    (x : PathFlow Q orig dest) (i : I) (j : J)
    (p : TauCeti.SimplePath Q (orig i) (dest j)) (δ : ℝ) : PathFlow Q orig dest := by
  classical
  exact fun i' j' q ↦ x i' j' q +
    if (⟨i', j', q⟩ : Σ (a : I) (b : J), TauCeti.SimplePath Q (orig a) (dest b)) = ⟨i, j, p⟩
      then δ else 0
theorem addSinglePathFlow_def {orig : I → V} {dest : J → V}
    (x : PathFlow Q orig dest) (i : I) (j : J)
    (p : TauCeti.SimplePath Q (orig i) (dest j)) (δ : ℝ) :
    addSinglePathFlow x i j p δ =
      (by classical
        exact fun i' j' q ↦ x i' j' q +
          if (⟨i', j', q⟩ : Σ (a : I) (b : J), TauCeti.SimplePath Q (orig a) (dest b)) =
            ⟨i, j, p⟩ then δ else 0) := rfl
@[simp] theorem addSinglePathFlow_self {orig : I → V} {dest : J → V}
    (x : PathFlow Q orig dest) (i : I) (j : J)
    (p : TauCeti.SimplePath Q (orig i) (dest j)) (δ : ℝ) :
    addSinglePathFlow x i j p δ i j p = x i j p + δ := by
  classical simp [addSinglePathFlow_def]
private lemma sigma_path_ne_of_ne_path {orig : I → V} {dest : J → V} {i : I} {j : J}
    {p q : TauCeti.SimplePath Q (orig i) (dest j)} (hq : q ≠ p) :
    (⟨i, j, q⟩ : Σ (a : I) (b : J), TauCeti.SimplePath Q (orig a) (dest b)) ≠ ⟨i, j, p⟩ := fun h ↦
  hq (eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2 :
    (⟨j, q⟩ : Σ b : J, TauCeti.SimplePath Q (orig i) (dest b)) = ⟨j, p⟩)).2)
private lemma sigma_path_ne_of_ne_pair {orig : I → V} {dest : J → V} {i i' : I} {j j' : J}
    {p : TauCeti.SimplePath Q (orig i) (dest j)}
    {q : TauCeti.SimplePath Q (orig i') (dest j')} (hne : i' ≠ i ∨ j' ≠ j) :
    (⟨i', j', q⟩ : Σ (a : I) (b : J), TauCeti.SimplePath Q (orig a) (dest b)) ≠ ⟨i, j, p⟩ := by
  intro h; rcases Sigma.mk.inj_iff.mp h with ⟨rfl, h2⟩
  rcases Sigma.mk.inj_iff.mp (eq_of_heq h2 :
    (⟨j', q⟩ : Σ b : J, TauCeti.SimplePath Q (orig i') (dest b)) = ⟨j, p⟩) with ⟨rfl, -⟩
  exact hne.elim (fun h' ↦ h' rfl) (fun h' ↦ h' rfl)

/-- Evaluating `addSinglePathFlow x i j p δ` on a different path `q ≠ p` of `(i, j)` leaves
`x i j q` unchanged. -/
theorem addSinglePathFlow_apply_ne_path {orig : I → V} {dest : J → V}
    (x : PathFlow Q orig dest) (i : I) (j : J)
    {p q : TauCeti.SimplePath Q (orig i) (dest j)} (hq : q ≠ p) (δ : ℝ) :
    addSinglePathFlow x i j p δ i j q = x i j q := by
  classical simp [addSinglePathFlow_def, sigma_path_ne_of_ne_path hq]

/-- Evaluating `addSinglePathFlow x i j p δ` on a different pair `(i', j')` leaves `x i' j' q`
unchanged. -/
theorem addSinglePathFlow_apply_of_ne {orig : I → V} {dest : J → V}
    (x : PathFlow Q orig dest) {i i' : I} {j j' : J}
    (p : TauCeti.SimplePath Q (orig i) (dest j))
    (q : TauCeti.SimplePath Q (orig i') (dest j')) (δ : ℝ) (hne : i' ≠ i ∨ j' ≠ j) :
    addSinglePathFlow x i j p δ i' j' q = x i' j' q := by
  classical simp [addSinglePathFlow_def, sigma_path_ne_of_ne_pair hne]

/-- Path flow obtained from `x` by shifting flow `δ` from path `p` to path `p'` for the same
origin-destination pair `(i, j)`. -/
@[expose] noncomputable def shiftPathFlow {orig : I → V} {dest : J → V}
    (x : PathFlow Q orig dest) (i : I) (j : J)
    (p p' : TauCeti.SimplePath Q (orig i) (dest j)) (δ : ℝ) : PathFlow Q orig dest :=
  addSinglePathFlow (addSinglePathFlow x i j p (-δ)) i j p' δ
theorem shiftPathFlow_def {orig : I → V} {dest : J → V}
    (x : PathFlow Q orig dest) (i : I) (j : J)
    (p p' : TauCeti.SimplePath Q (orig i) (dest j)) (δ : ℝ) :
    shiftPathFlow x i j p p' δ =
      addSinglePathFlow (addSinglePathFlow x i j p (-δ)) i j p' δ := rfl
end BasicDefs

/-! ### Path-sum preservation under single-path updates -/

section FiniteGraphUpdates
variable {V : Type*} {Q : V → V → Type*} {I J : Type*}
  [Finite V] [∀ u v, Finite (Q u v)] {orig : I → V} {dest : J → V}

/-- Adding `δ` on a single path `p` of pair `(i, j)` increases the total flow of pair `(i, j)` by
`δ` and leaves all other origin-destination pairs unchanged. -/
theorem sum_addSinglePathFlow (x : PathFlow Q orig dest) (i i' : I) (j j' : J)
    (p : TauCeti.SimplePath Q (orig i) (dest j)) (δ : ℝ) :
    (∑ q ∈ TauCeti.simplePathFinset Q (orig i') (dest j'),
      addSinglePathFlow x i j p δ i' j' q) =
      (∑ q ∈ TauCeti.simplePathFinset Q (orig i') (dest j'), x i' j' q) +
        (by classical exact if i' = i ∧ j' = j then δ else 0) := by
  classical
  simp only [addSinglePathFlow_def, Finset.sum_add_distrib]; congr 1
  by_cases hij : i' = i ∧ j' = j
  · rcases hij with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
    rw [Finset.sum_eq_single p (fun q _ hqp ↦ by simp [sigma_path_ne_of_ne_path hqp])
      (fun h ↦ False.elim (h (TauCeti.mem_simplePathFinset p)))]; simp
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun q _ ↦ by simp [sigma_path_ne_of_ne_pair (not_and_or.mp hij)]

/-- Shifting flow between two paths of the same origin-destination pair preserves the total flow
of every origin-destination pair. -/
theorem sum_shiftPathFlow (x : PathFlow Q orig dest) (i i' : I) (j j' : J)
    (p p' : TauCeti.SimplePath Q (orig i) (dest j)) (δ : ℝ) :
    (∑ q ∈ TauCeti.simplePathFinset Q (orig i') (dest j'),
      shiftPathFlow x i j p p' δ i' j' q) =
      ∑ q ∈ TauCeti.simplePathFinset Q (orig i') (dest j'), x i' j' q := by
  classical rw [shiftPathFlow_def, sum_addSinglePathFlow, sum_addSinglePathFlow]; split_ifs <;> ring
end FiniteGraphUpdates

/-! ### Edge loads, total travel cost, and feasible path flows -/

section FiniteNetwork
variable {V : Type*} {Q : V → V → Type*} {I J : Type*}
  [Finite V] [∀ u v, Finite (Q u v)] [Fintype I] [Fintype J]
  {orig : I → V} {dest : J → V}

/-- Aggregate arc load induced by a multi-commodity path flow `x`, obtained by summing the
per-pair projected path flows `TauCeti.pathFlowToArc` via `TauCeti.totalArcFlow`. -/
@[expose] noncomputable def edgeLoad (x : PathFlow Q orig dest) : TauCeti.Assignment Q ℝ :=
  TauCeti.totalArcFlow (fun k : I × J ↦
    TauCeti.pathFlowToArc (s := fun k' : I × J ↦ orig k'.1) (t := fun k' : I × J ↦ dest k'.2)
      (fun k' ↦ x k'.1 k'.2) k)
theorem edgeLoad_def (x : PathFlow Q orig dest) :
    edgeLoad x =
      TauCeti.totalArcFlow (fun k : I × J ↦
        TauCeti.pathFlowToArc (s := fun k' : I × J ↦ orig k'.1) (t := fun k' : I × J ↦ dest k'.2)
          (fun k' ↦ x k'.1 k'.2) k) := rfl

/-- Filtered-sum formula expressing `edgeLoad x e` as the sum of path flows `x i j p` over all
origin-destination pairs `(i, j)` and all simple paths `p` traversing arrow `e`. -/
theorem edgeLoad_apply_eq_sum (x : PathFlow Q orig dest) {u v : V} (e : Q u v) :
    edgeLoad x e =
      (by classical
        exact ∑ i : I, ∑ j : J,
          ∑ p ∈ (TauCeti.simplePathFinset Q (orig i) (dest j)).filter
            (fun p ↦ (⟨u, v, e⟩ : Σ a b, Q a b) ∈ p.1.arrows), x i j p) := by
  classical
  rw [edgeLoad_def, TauCeti.totalArcFlow_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    TauCeti.pathFlowToArc_apply_eq_sum_filter
      (s := fun k' : I × J ↦ orig k'.1) (t := fun k' : I × J ↦ dest k'.2)
      (fun k' ↦ x k'.1 k'.2) (i, j) e

@[simp] theorem edgeLoad_zero : edgeLoad (0 : PathFlow Q orig dest) = 0 := by
  classical funext u v e; rw [edgeLoad_apply_eq_sum]; simp
@[simp] theorem edgeLoad_add (x y : PathFlow Q orig dest) :
    edgeLoad (x + y) = edgeLoad x + edgeLoad y := by
  classical funext u v e; simp only [edgeLoad_apply_eq_sum, Pi.add_apply, Finset.sum_add_distrib]
@[simp] theorem edgeLoad_neg (x : PathFlow Q orig dest) : edgeLoad (-x) = -edgeLoad x := by
  classical funext u v e; simp only [edgeLoad_apply_eq_sum, Pi.neg_apply, Finset.sum_neg_distrib]
@[simp] theorem edgeLoad_sub (x y : PathFlow Q orig dest) :
    edgeLoad (x - y) = edgeLoad x - edgeLoad y := by
  classical funext u v e; simp only [edgeLoad_apply_eq_sum, Pi.sub_apply, Finset.sum_sub_distrib]
@[simp] theorem edgeLoad_smul (c : ℝ) (x : PathFlow Q orig dest) :
    edgeLoad (c • x) = c • edgeLoad x := by
  classical funext u v e
  simp only [edgeLoad_apply_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- A nonnegative path flow induces a nonnegative aggregate arc load. -/
theorem edgeLoad_nonneg {x : PathFlow Q orig dest} (hx : ∀ i j p, 0 ≤ x i j p) :
    0 ≤ edgeLoad x := by
  classical intro u v e; rw [edgeLoad_apply_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun p _ ↦ hx i j p

/-- For every arrow `e`, `x ↦ edgeLoad x e` is continuous on `PathFlow Q orig dest`. -/
theorem continuous_edgeLoad_apply {u v : V} (e : Q u v) :
    Continuous (fun x : PathFlow Q orig dest ↦ edgeLoad x e) := by
  classical
  rw [show (fun x : PathFlow Q orig dest ↦ edgeLoad x e) =
    fun x ↦ ∑ i : I, ∑ j : J, ∑ p ∈ (TauCeti.simplePathFinset Q (orig i) (dest j)).filter
      (fun p ↦ (⟨u, v, e⟩ : Σ a b, Q a b) ∈ p.1.arrows), x i j p from
    funext fun x ↦ edgeLoad_apply_eq_sum x e]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_finsetSum _ fun p _ ↦
      (continuous_apply p).comp ((continuous_apply j).comp (continuous_apply i))

/-- Total travel cost `∑ i, ∑ j, ∑ p, x i j p * pathCost cost p` of a path flow `x`. -/
@[expose] noncomputable def totalTravelCost (cost : TauCeti.Assignment Q ℝ)
    (x : PathFlow Q orig dest) : ℝ :=
  ∑ i : I, ∑ j : J, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j),
    x i j p * pathCost cost p
theorem totalTravelCost_def (cost : TauCeti.Assignment Q ℝ) (x : PathFlow Q orig dest) :
    totalTravelCost cost x =
      ∑ i : I, ∑ j : J, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j),
        x i j p * pathCost cost p := rfl
@[simp] theorem totalTravelCost_zero (cost : TauCeti.Assignment Q ℝ) :
    totalTravelCost cost (0 : PathFlow Q orig dest) = 0 := by simp [totalTravelCost_def]
@[simp] theorem totalTravelCost_add (cost : TauCeti.Assignment Q ℝ)
    (x y : PathFlow Q orig dest) :
    totalTravelCost cost (x + y) = totalTravelCost cost x + totalTravelCost cost y := by
  simp [totalTravelCost_def, add_mul, Finset.sum_add_distrib]
@[simp] theorem totalTravelCost_neg (cost : TauCeti.Assignment Q ℝ)
    (x : PathFlow Q orig dest) :
    totalTravelCost cost (-x) = -totalTravelCost cost x := by
  simp [totalTravelCost_def, Finset.sum_neg_distrib]
@[simp] theorem totalTravelCost_sub (cost : TauCeti.Assignment Q ℝ)
    (x y : PathFlow Q orig dest) :
    totalTravelCost cost (x - y) = totalTravelCost cost x - totalTravelCost cost y := by
  simp [totalTravelCost_def, sub_mul, Finset.sum_sub_distrib]
@[simp] theorem totalTravelCost_smul (cost : TauCeti.Assignment Q ℝ) (c : ℝ)
    (x : PathFlow Q orig dest) :
    totalTravelCost cost (c • x) = c * totalTravelCost cost x := by
  simp [totalTravelCost_def, Finset.mul_sum, mul_assoc]

/-- The total travel cost functional `totalTravelCost cost` is continuous on
`PathFlow Q orig dest`. -/
theorem continuous_totalTravelCost (cost : TauCeti.Assignment Q ℝ) :
    Continuous (totalTravelCost (orig := orig) (dest := dest) cost) := by
  rw [show totalTravelCost (orig := orig) (dest := dest) cost =
    fun x ↦ ∑ i : I, ∑ j : J, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j),
      x i j p * pathCost cost p from rfl]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_finsetSum _ fun p _ ↦ ?_
  have hcoord : Continuous (fun x : PathFlow Q orig dest ↦ x i j p) :=
    (continuous_apply p).comp ((continuous_apply j).comp (continuous_apply i))
  exact hcoord.mul continuous_const

/-- Adding `δ` on a single simple path `p` adds `TauCeti.walkAssignment p.1 δ` to `edgeLoad`. -/
theorem edgeLoad_addSinglePathFlow (x : PathFlow Q orig dest) (i : I) (j : J)
    (p : TauCeti.SimplePath Q (orig i) (dest j)) (δ : ℝ) :
    edgeLoad (addSinglePathFlow x i j p δ) = edgeLoad x + TauCeti.walkAssignment p.1 δ := by
  classical
  funext u v e
  change edgeLoad (addSinglePathFlow x i j p δ) e = edgeLoad x e + TauCeti.walkAssignment p.1 δ e
  rw [edgeLoad_apply_eq_sum, edgeLoad_apply_eq_sum]
  simp only [addSinglePathFlow_def, Finset.sum_add_distrib]; congr 1
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single j]
  · by_cases he : (⟨u, v, e⟩ : Σ a b, Q a b) ∈ p.1.arrows
    · rw [TauCeti.walkAssignment_eq_of_mem p.2.nodup_arrows δ he,
        Finset.sum_eq_single p (fun q _ hqp ↦ by simp [sigma_path_ne_of_ne_path hqp])
          (fun h ↦ False.elim (h (Finset.mem_filter.mpr ⟨TauCeti.mem_simplePathFinset p, he⟩)))]
      simp
    · rw [TauCeti.walkAssignment_eq_zero_of_notMem p.1 δ he]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hqp : q ≠ p := fun h ↦ he (h ▸ (Finset.mem_filter.mp hq).2)
      simp [sigma_path_ne_of_ne_path hqp]
  · intro j' hj'; exact Finset.sum_eq_zero fun q _ ↦ by simp [sigma_path_ne_of_ne_pair (Or.inr hj')]
  · intro i' hi'; exact Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun q _ ↦ by
      simp [sigma_path_ne_of_ne_pair (Or.inl hi')]

/-- Adding `δ` on a single simple path `p` changes `totalTravelCost cost` by
`δ * pathCost cost p`. -/
theorem totalTravelCost_addSinglePathFlow (cost : TauCeti.Assignment Q ℝ)
    (x : PathFlow Q orig dest) (i : I) (j : J)
    (p : TauCeti.SimplePath Q (orig i) (dest j)) (δ : ℝ) :
    totalTravelCost cost (addSinglePathFlow x i j p δ) =
      totalTravelCost cost x + δ * pathCost cost p := by
  classical
  rw [totalTravelCost_def, totalTravelCost_def]
  simp only [addSinglePathFlow_def, add_mul, Finset.sum_add_distrib]; congr 1
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single j,
    Finset.sum_eq_single p (fun q _ hqp ↦ by simp [sigma_path_ne_of_ne_path hqp])
      (fun h ↦ False.elim (h (TauCeti.mem_simplePathFinset p)))]
  · simp
  · intro j' hj'; exact Finset.sum_eq_zero fun q _ ↦ by simp [sigma_path_ne_of_ne_pair (Or.inr hj')]
  · intro i' hi'; exact Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun q _ ↦ by
      simp [sigma_path_ne_of_ne_pair (Or.inl hi')]

/-- Shifting flow `δ` from `p` to `p'` adds `walkAssignment p.1 (-δ) + walkAssignment p'.1 δ` to
`edgeLoad`. -/
theorem edgeLoad_shiftPathFlow (x : PathFlow Q orig dest) (i : I) (j : J)
    (p p' : TauCeti.SimplePath Q (orig i) (dest j)) (δ : ℝ) :
    edgeLoad (shiftPathFlow x i j p p' δ) =
      edgeLoad x + TauCeti.walkAssignment p.1 (-δ) + TauCeti.walkAssignment p'.1 δ := by
  rw [shiftPathFlow_def, edgeLoad_addSinglePathFlow, edgeLoad_addSinglePathFlow]

/-- Shifting flow `δ` from `p` to `p'` changes `totalTravelCost cost` by
`δ * (pathCost cost p' - pathCost cost p)`. -/
theorem totalTravelCost_shiftPathFlow (cost : TauCeti.Assignment Q ℝ)
    (x : PathFlow Q orig dest) (i : I) (j : J)
    (p p' : TauCeti.SimplePath Q (orig i) (dest j)) (δ : ℝ) :
    totalTravelCost cost (shiftPathFlow x i j p p' δ) =
      totalTravelCost cost x + δ * (pathCost cost p' - pathCost cost p) := by
  rw [shiftPathFlow_def, totalTravelCost_addSinglePathFlow, totalTravelCost_addSinglePathFlow]; ring

/-- Feasibility of a path flow `x` with respect to arrow capacities `cap` and origin-destination
demands `demand`: every path flow is nonnegative, aggregate arc loads do not exceed capacities,
and the path flows for each pair `(i, j)` sum to `demand i j`. -/
@[expose] def IsFeasiblePathFlow (cap : TauCeti.Assignment Q ℝ) (demand : I → J → ℝ)
    (x : PathFlow Q orig dest) : Prop :=
  (∀ i j p, 0 ≤ x i j p) ∧ edgeLoad x ≤ cap ∧
    (∀ i j, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), x i j p = demand i j)
theorem isFeasiblePathFlow_def (cap : TauCeti.Assignment Q ℝ) (demand : I → J → ℝ)
    (x : PathFlow Q orig dest) :
    IsFeasiblePathFlow cap demand x = ((∀ i j p, 0 ≤ x i j p) ∧ edgeLoad x ≤ cap ∧
      (∀ i j, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), x i j p = demand i j)) := rfl
@[simp] theorem isFeasiblePathFlow_iff {cap : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ}
    {x : PathFlow Q orig dest} :
    IsFeasiblePathFlow cap demand x ↔ (∀ i j p, 0 ≤ x i j p) ∧ edgeLoad x ≤ cap ∧
      (∀ i j, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), x i j p = demand i j) := Iff.rfl
/-- Nonnegativity component of a feasible path flow. -/
theorem IsFeasiblePathFlow.nonneg {cap : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ}
    {x : PathFlow Q orig dest} (hx : IsFeasiblePathFlow cap demand x) :
    ∀ i j p, 0 ≤ x i j p := hx.1
/-- Capacity component of a feasible path flow. -/
theorem IsFeasiblePathFlow.edgeLoad_le {cap : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ}
    {x : PathFlow Q orig dest} (hx : IsFeasiblePathFlow cap demand x) : edgeLoad x ≤ cap := hx.2.1
/-- Demand-satisfaction component of a feasible path flow. -/
theorem IsFeasiblePathFlow.sum_eq_demand {cap : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ}
    {x : PathFlow Q orig dest} (hx : IsFeasiblePathFlow cap demand x) :
    ∀ i j, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), x i j p = demand i j := hx.2.2
/-- Every component `x i j p` of a feasible path flow is bounded above by `demand i j`. -/
theorem IsFeasiblePathFlow.le_demand {cap : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ}
    {x : PathFlow Q orig dest} (hx : IsFeasiblePathFlow cap demand x)
    (i : I) (j : J) (p : TauCeti.SimplePath Q (orig i) (dest j)) : x i j p ≤ demand i j :=
  (Finset.single_le_sum (fun q _ ↦ hx.nonneg i j q) (TauCeti.mem_simplePathFinset p)).trans_eq
    (hx.sum_eq_demand i j)

/-- The feasible set `X` of all path flows satisfying nonnegativity, arc capacity bounds, and
origin-destination demand equations. -/
@[expose] def feasiblePathFlows (cap : TauCeti.Assignment Q ℝ) (demand : I → J → ℝ) :
    Set (PathFlow Q orig dest) := {x | IsFeasiblePathFlow cap demand x}
theorem feasiblePathFlows_def (cap : TauCeti.Assignment Q ℝ) (demand : I → J → ℝ) :
    feasiblePathFlows (orig := orig) (dest := dest) cap demand =
      {x | IsFeasiblePathFlow cap demand x} := rfl
@[simp] theorem mem_feasiblePathFlows_iff {cap : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ}
    {x : PathFlow Q orig dest} :
    x ∈ feasiblePathFlows cap demand ↔ IsFeasiblePathFlow cap demand x := Iff.rfl

/-- The set `feasiblePathFlows cap demand` of feasible path flows is convex. -/
theorem convex_feasiblePathFlows (cap : TauCeti.Assignment Q ℝ) (demand : I → J → ℝ) :
    Convex ℝ (feasiblePathFlows (orig := orig) (dest := dest) cap demand) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i j p ↦ add_nonneg (mul_nonneg ha (hx.nonneg i j p))
      (mul_nonneg hb (hy.nonneg i j p)), fun u v e ↦ ?_, fun i j ↦ ?_⟩
  · rw [edgeLoad_add, edgeLoad_smul, edgeLoad_smul]
    change a * edgeLoad x e + b * edgeLoad y e ≤ cap e
    calc a * edgeLoad x e + b * edgeLoad y e ≤ a * cap e + b * cap e :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.edgeLoad_le u v e) ha)
            (mul_le_mul_of_nonneg_left (hy.edgeLoad_le u v e) hb)
      _ = (a + b) * cap e := by ring
      _ = cap e := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.sum_eq_demand i j, hy.sum_eq_demand i j]
    calc a * demand i j + b * demand i j = (a + b) * demand i j := by ring
      _ = demand i j := by rw [hab, one_mul]

/-- The set `feasiblePathFlows cap demand` of feasible path flows is closed in the product
topology. -/
theorem isClosed_feasiblePathFlows (cap : TauCeti.Assignment Q ℝ) (demand : I → J → ℝ) :
    IsClosed (feasiblePathFlows (orig := orig) (dest := dest) cap demand) := by
  have h1 : IsClosed {x : PathFlow Q orig dest | ∀ i j p, 0 ≤ x i j p} := by
    rw [show {x : PathFlow Q orig dest | ∀ i j p, 0 ≤ x i j p} =
      ⋂ (i : I) (j : J) (p : TauCeti.SimplePath Q (orig i) (dest j)),
        {x : PathFlow Q orig dest | 0 ≤ x i j p} by ext x; simp]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun p ↦
      isClosed_le continuous_const
        ((continuous_apply p).comp ((continuous_apply j).comp (continuous_apply i)))
  have h2 : IsClosed {x : PathFlow Q orig dest | edgeLoad x ≤ cap} := by
    rw [show {x : PathFlow Q orig dest | edgeLoad x ≤ cap} =
      ⋂ (u : V) (v : V) (e : Q u v), {x : PathFlow Q orig dest | edgeLoad x e ≤ cap e} by
        ext x; simp [Pi.le_def]]
    exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun e ↦
      isClosed_le (continuous_edgeLoad_apply e) continuous_const
  have h3 : IsClosed {x : PathFlow Q orig dest |
      ∀ i j, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), x i j p = demand i j} := by
    rw [show {x : PathFlow Q orig dest |
        ∀ i j, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), x i j p = demand i j} =
      ⋂ (i : I) (j : J), {x : PathFlow Q orig dest |
        ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), x i j p = demand i j} by ext x; simp]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq
      (continuous_finsetSum _ fun p _ ↦
        (continuous_apply p).comp ((continuous_apply j).comp (continuous_apply i))) continuous_const
  rw [show feasiblePathFlows (orig := orig) (dest := dest) cap demand =
    {x : PathFlow Q orig dest | ∀ i j p, 0 ≤ x i j p} ∩
    ({x : PathFlow Q orig dest | edgeLoad x ≤ cap} ∩ {x : PathFlow Q orig dest |
      ∀ i j, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), x i j p = demand i j}) by
      ext x; simp [feasiblePathFlows_def]]
  exact h1.inter (h2.inter h3)

/-- The set `feasiblePathFlows cap demand` of feasible path flows is compact in the product
topology, as a closed subset of the compact coordinate box `∏ i j p, [0, demand i j]`. -/
theorem isCompact_feasiblePathFlows (cap : TauCeti.Assignment Q ℝ) (demand : I → J → ℝ) :
    IsCompact (feasiblePathFlows (orig := orig) (dest := dest) cap demand) :=
  (isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦
    isCompact_univ_pi fun (_ : TauCeti.SimplePath Q (orig i) (dest j)) ↦
      isCompact_Icc (a := (0 : ℝ)) (b := demand i j)).of_isClosed_subset
    (isClosed_feasiblePathFlows cap demand)
    fun _ hx i _ j _ p _ ↦ ⟨hx.nonneg i j p, hx.le_demand i j p⟩

/-- Any nonnegative path flow meeting all origin-destination demands has aggregate load at most the
total network demand `∑ i, ∑ j, demand i j` on every arrow. -/
theorem edgeLoad_le_totalDemand {x : PathFlow Q orig dest} {demand : I → J → ℝ}
    (hnonneg : ∀ i j p, 0 ≤ x i j p)
    (hdem : ∀ i j, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), x i j p = demand i j)
    {u v : V} (e : Q u v) : edgeLoad x e ≤ ∑ i : I, ∑ j : J, demand i j := by
  classical
  rw [edgeLoad_apply_eq_sum]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun p _ _ ↦ hnonneg i j p).trans_eq (hdem i j)

/-- **Uncapacitated-edge capping equivalence.** Replacing infinite capacities on a set `U` of
unconstrained arrows with any finite upper bounds `cap' e ≥ ∑ i, ∑ j, demand i j` while keeping
`cap' e = cap e` on all arrows outside `U` yields the exact same feasible set of path flows. -/
theorem isFeasiblePathFlow_cap_of_totalDemand
    {U : Set (Σ u v, Q u v)} {cap cap' : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ}
    (hagree : ∀ ⦃u v : V⦄ (e : Q u v), (⟨u, v, e⟩ : Σ a b, Q a b) ∉ U → cap' e = cap e)
    (hcap' : ∀ ⦃u v : V⦄ (e : Q u v), (⟨u, v, e⟩ : Σ a b, Q a b) ∈ U →
      ∑ i : I, ∑ j : J, demand i j ≤ cap' e)
    {x : PathFlow Q orig dest} :
    IsFeasiblePathFlow cap' demand x ↔
      (∀ i j p, 0 ≤ x i j p) ∧
      (∀ ⦃u v : V⦄ (e : Q u v), (⟨u, v, e⟩ : Σ a b, Q a b) ∉ U → edgeLoad x e ≤ cap e) ∧
      (∀ i j, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j), x i j p = demand i j) := by
  refine ⟨fun hx ↦ ⟨hx.nonneg, fun u v e he ↦ by rw [← hagree e he]; exact hx.edgeLoad_le u v e,
      hx.sum_eq_demand⟩,
    fun ⟨hnonneg, hcap_sub, hdem⟩ ↦ ⟨hnonneg, fun u v e ↦ ?_, hdem⟩⟩
  by_cases he : (⟨u, v, e⟩ : Σ a b, Q a b) ∈ U
  · exact (edgeLoad_le_totalDemand hnonneg hdem e).trans (hcap' e he)
  · rw [hagree e he]; exact hcap_sub e he

/-! ### Available paths and complementarity (user equilibrium) -/

/-- A simple path `p` from `orig i` to `dest j` is *available* at path flow `x` if there exists a
strictly positive increment `δ > 0` such that adding `δ` along every arrow of `p` stays within the
capacity `cap`. -/
@[expose] def IsAvailablePath (cap : TauCeti.Assignment Q ℝ) (x : PathFlow Q orig dest)
    {i : I} {j : J} (p : TauCeti.SimplePath Q (orig i) (dest j)) : Prop :=
  ∃ δ > 0, ∀ ⦃u v : V⦄ (e : Q u v),
    (⟨u, v, e⟩ : Σ a b, Q a b) ∈ p.1.arrows → edgeLoad x e + δ ≤ cap e

theorem isAvailablePath_def (cap : TauCeti.Assignment Q ℝ) (x : PathFlow Q orig dest)
    {i : I} {j : J} (p : TauCeti.SimplePath Q (orig i) (dest j)) :
    IsAvailablePath cap x p = (∃ δ > 0, ∀ ⦃u v : V⦄ (e : Q u v),
      (⟨u, v, e⟩ : Σ a b, Q a b) ∈ p.1.arrows → edgeLoad x e + δ ≤ cap e) := rfl
@[simp] theorem isAvailablePath_iff {cap : TauCeti.Assignment Q ℝ} {x : PathFlow Q orig dest}
    {i : I} {j : J} {p : TauCeti.SimplePath Q (orig i) (dest j)} :
    IsAvailablePath cap x p ↔ ∃ δ > 0, ∀ ⦃u v : V⦄ (e : Q u v),
      (⟨u, v, e⟩ : Σ a b, Q a b) ∈ p.1.arrows → edgeLoad x e + δ ≤ cap e := Iff.rfl

/-- A simple path is available at `x` if and only if every arrow it traverses has strictly positive
residual capacity (`edgeLoad x e < cap e`). -/
theorem isAvailablePath_iff_forall_lt {cap : TauCeti.Assignment Q ℝ} {x : PathFlow Q orig dest}
    {i : I} {j : J} {p : TauCeti.SimplePath Q (orig i) (dest j)} :
    IsAvailablePath cap x p ↔
      ∀ ⦃u v : V⦄ (e : Q u v), (⟨u, v, e⟩ : Σ a b, Q a b) ∈ p.1.arrows → edgeLoad x e < cap e := by
  constructor
  · rintro ⟨δ, hδ, hcap⟩ u v e he; linarith [hcap e he]
  · intro hlt; by_cases hne : p.1.arrows = []
    · exact ⟨1, zero_lt_one, fun u v e he ↦ by simp [hne] at he⟩
    · let slack : TauCeti.Assignment Q ℝ := fun _ _ e ↦ cap e - edgeLoad x e
      refine ⟨p.1.bottleneck slack hne,
        TauCeti.ArrowWalk.lt_bottleneck_iff.mpr fun a ha ↦ sub_pos.mpr (hlt a.2.2 ha),
        fun u v e he ↦ ?_⟩
      linarith [TauCeti.ArrowWalk.bottleneck_le (c := slack) (hne := hne) he]

/-- For a capacity-feasible path flow (`edgeLoad x ≤ cap`), a simple path `p` is available if and
only if its flow can be increased by some `δ > 0` without violating any arc capacity constraint. -/
theorem isAvailablePath_iff_exists_inc_cap {cap : TauCeti.Assignment Q ℝ}
    {x : PathFlow Q orig dest} (hx : edgeLoad x ≤ cap) {i : I} {j : J}
    {p : TauCeti.SimplePath Q (orig i) (dest j)} :
    IsAvailablePath cap x p ↔ ∃ δ > 0, edgeLoad (addSinglePathFlow x i j p δ) ≤ cap := by
  constructor
  · rintro ⟨δ, hδ, hcap⟩; refine ⟨δ, hδ, fun u v e ↦ ?_⟩
    rw [edgeLoad_addSinglePathFlow]; change edgeLoad x e + TauCeti.walkAssignment p.1 δ e ≤ cap e
    by_cases he : (⟨u, v, e⟩ : Σ a b, Q a b) ∈ p.1.arrows
    · rw [TauCeti.walkAssignment_eq_of_mem p.2.nodup_arrows δ he]; exact hcap e he
    · rw [TauCeti.walkAssignment_eq_zero_of_notMem p.1 δ he, add_zero]; exact hx u v e
  · rintro ⟨δ, hδ, hcap⟩; refine ⟨δ, hδ, fun u v e he ↦ ?_⟩
    have hle := hcap u v e; rw [edgeLoad_addSinglePathFlow] at hle
    change edgeLoad x e + TauCeti.walkAssignment p.1 δ e ≤ cap e at hle
    rwa [TauCeti.walkAssignment_eq_of_mem p.2.nodup_arrows δ he] at hle

/-- Shifting a nonnegative amount `δ ≤ x i j p` from path `p` to path `p'` preserves feasibility
whenever `edgeLoad x e + δ ≤ cap e` on every arrow `e` of `p'`. -/
theorem isFeasiblePathFlow_shiftPathFlow {cap : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ}
    {x : PathFlow Q orig dest} (hx : IsFeasiblePathFlow cap demand x)
    {i : I} {j : J} {p p' : TauCeti.SimplePath Q (orig i) (dest j)} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδp : δ ≤ x i j p)
    (hcap' : ∀ ⦃u v : V⦄ (e : Q u v),
      (⟨u, v, e⟩ : Σ a b, Q a b) ∈ p'.1.arrows → edgeLoad x e + δ ≤ cap e) :
    IsFeasiblePathFlow cap demand (shiftPathFlow x i j p p' δ) := by
  refine ⟨fun i' j' q ↦ ?_, fun u v e ↦ ?_, fun i' j' ↦ ?_⟩
  · rw [shiftPathFlow_def]; by_cases hij : i' = i ∧ j' = j
    · rcases hij with ⟨rfl, rfl⟩; by_cases hqp' : q = p'
      · rw [hqp', addSinglePathFlow_self]; by_cases hpp : p' = p
        · rw [hpp, addSinglePathFlow_self]; linarith [hx.nonneg i' j' p]
        · rw [addSinglePathFlow_apply_ne_path _ _ _ hpp]; linarith [hx.nonneg i' j' p']
      · rw [addSinglePathFlow_apply_ne_path _ _ _ hqp']; by_cases hqp : q = p
        · rw [hqp, addSinglePathFlow_self]; linarith
        · rw [addSinglePathFlow_apply_ne_path _ _ _ hqp]; exact hx.nonneg i' j' q
    · have hne : i' ≠ i ∨ j' ≠ j := not_and_or.mp hij
      rw [addSinglePathFlow_apply_of_ne _ _ _ _ hne, addSinglePathFlow_apply_of_ne _ _ _ _ hne]
      exact hx.nonneg i' j' q
  · rw [edgeLoad_shiftPathFlow]
    change edgeLoad x e + TauCeti.walkAssignment p.1 (-δ) e +
      TauCeti.walkAssignment p'.1 δ e ≤ cap e
    have hp_nonpos : TauCeti.walkAssignment p.1 (-δ) e ≤ 0 := by
      by_cases hep : (⟨u, v, e⟩ : Σ a b, Q a b) ∈ p.1.arrows
      · rw [TauCeti.walkAssignment_eq_of_mem p.2.nodup_arrows (-δ) hep]; linarith
      · rw [TauCeti.walkAssignment_eq_zero_of_notMem p.1 (-δ) hep]
    by_cases hep' : (⟨u, v, e⟩ : Σ a b, Q a b) ∈ p'.1.arrows
    · rw [TauCeti.walkAssignment_eq_of_mem p'.2.nodup_arrows δ hep']; linarith [hcap' e hep']
    · rw [TauCeti.walkAssignment_eq_zero_of_notMem p'.1 δ hep']; linarith [hx.edgeLoad_le u v e]
  · rw [sum_shiftPathFlow]; exact hx.sum_eq_demand i' j'

/-- User-equilibrium (nonlinear complementarity) condition for a path flow `x`: `x` is feasible
and for every origin-destination pair `(i, j)`, every path `p`, and every available path `p'`,
`(pathCost cost p' - pathCost cost p) * x i j p ≥ 0`. -/
@[expose] def IsEquilibriumPathFlow (cap cost : TauCeti.Assignment Q ℝ) (demand : I → J → ℝ)
    (x : PathFlow Q orig dest) : Prop :=
  IsFeasiblePathFlow cap demand x ∧
    ∀ (i : I) (j : J) (p p' : TauCeti.SimplePath Q (orig i) (dest j)),
      IsAvailablePath cap x p' → 0 ≤ (pathCost cost p' - pathCost cost p) * x i j p

theorem isEquilibriumPathFlow_def (cap cost : TauCeti.Assignment Q ℝ) (demand : I → J → ℝ)
    (x : PathFlow Q orig dest) :
    IsEquilibriumPathFlow cap cost demand x = (IsFeasiblePathFlow cap demand x ∧
      ∀ (i : I) (j : J) (p p' : TauCeti.SimplePath Q (orig i) (dest j)),
        IsAvailablePath cap x p' → 0 ≤ (pathCost cost p' - pathCost cost p) * x i j p) := rfl
@[simp] theorem isEquilibriumPathFlow_iff {cap cost : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {x : PathFlow Q orig dest} :
    IsEquilibriumPathFlow cap cost demand x ↔ IsFeasiblePathFlow cap demand x ∧
      ∀ (i : I) (j : J) (p p' : TauCeti.SimplePath Q (orig i) (dest j)),
        IsAvailablePath cap x p' → 0 ≤ (pathCost cost p' - pathCost cost p) * x i j p := Iff.rfl

/-- Every equilibrium path flow is feasible. -/
theorem IsEquilibriumPathFlow.feasible {cap cost : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {x : PathFlow Q orig dest}
    (hx : IsEquilibriumPathFlow cap cost demand x) : IsFeasiblePathFlow cap demand x := hx.1

/-- Complementarity characterization of user equilibrium: a feasible path flow `x` is an
equilibrium if and only if every path `p` either carries zero flow (`x i j p = 0`) or has travel
cost at most that of every available path `p'` for the same origin-destination pair. -/
theorem isEquilibriumPathFlow_iff_eq_zero_or_le {cap cost : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {x : PathFlow Q orig dest} :
    IsEquilibriumPathFlow cap cost demand x ↔
      IsFeasiblePathFlow cap demand x ∧
        ∀ (i : I) (j : J) (p : TauCeti.SimplePath Q (orig i) (dest j)),
          x i j p = 0 ∨ ∀ p' : TauCeti.SimplePath Q (orig i) (dest j),
            IsAvailablePath cap x p' → pathCost cost p ≤ pathCost cost p' := by
  constructor
  · rintro ⟨hfeas, hcomp⟩; refine ⟨hfeas, fun i j p ↦ ?_⟩
    rcases (hfeas.nonneg i j p).eq_or_lt with hzero | hpos
    · exact Or.inl hzero.symm
    · exact Or.inr fun p' hp' ↦ by linarith [nonneg_of_mul_nonneg_left (hcomp i j p p' hp') hpos]
  · rintro ⟨hfeas, hdisj⟩; refine ⟨hfeas, fun i j p p' hp' ↦ ?_⟩
    rcases hdisj i j p with hzero | hle
    · rw [hzero, mul_zero]
    · exact mul_nonneg (sub_nonneg.mpr (hle p' hp')) (hfeas.nonneg i j p)

/-! ### Variational inequality and linear programming formulations -/

/-- Variational inequality formulation of the path-flow problem: `x` is feasible and
`∑ i, ∑ j, ∑ p, pathCost cost p * (x' i j p - x i j p) ≥ 0` for every feasible `x'`. -/
@[expose] def IsVISol (cap cost : TauCeti.Assignment Q ℝ) (demand : I → J → ℝ)
    (x : PathFlow Q orig dest) : Prop :=
  IsFeasiblePathFlow cap demand x ∧
    ∀ x' : PathFlow Q orig dest, IsFeasiblePathFlow cap demand x' →
      0 ≤ ∑ i : I, ∑ j : J, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j),
        pathCost cost p * (x' i j p - x i j p)

theorem isVISol_def (cap cost : TauCeti.Assignment Q ℝ) (demand : I → J → ℝ)
    (x : PathFlow Q orig dest) :
    IsVISol cap cost demand x = (IsFeasiblePathFlow cap demand x ∧
      ∀ x' : PathFlow Q orig dest, IsFeasiblePathFlow cap demand x' →
        0 ≤ ∑ i : I, ∑ j : J, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j),
          pathCost cost p * (x' i j p - x i j p)) := rfl
@[simp] theorem isVISol_iff {cap cost : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ}
    {x : PathFlow Q orig dest} :
    IsVISol cap cost demand x ↔ IsFeasiblePathFlow cap demand x ∧
      ∀ x' : PathFlow Q orig dest, IsFeasiblePathFlow cap demand x' →
        0 ≤ ∑ i : I, ∑ j : J, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j),
          pathCost cost p * (x' i j p - x i j p) := Iff.rfl

/-- Algebraic identity expressing the variational inequality pairing as the difference of total
travel costs `totalTravelCost cost x' - totalTravelCost cost x`. -/
theorem viSum_eq_totalTravelCost_sub (cost : TauCeti.Assignment Q ℝ)
    (x x' : PathFlow Q orig dest) :
    (∑ i : I, ∑ j : J, ∑ p ∈ TauCeti.simplePathFinset Q (orig i) (dest j),
      pathCost cost p * (x' i j p - x i j p)) =
      totalTravelCost cost x' - totalTravelCost cost x := by
  rw [totalTravelCost_def, totalTravelCost_def]; simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun p _ ↦ by ring

/-- **Every variational inequality solution is a user equilibrium.** If `x` solves the variational
inequality, then no origin-destination pair can shift positive flow onto an available path of
strictly lower travel cost without violating the variational inequality. -/
theorem isEquilibriumPathFlow_of_isVISol {cap cost : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {x : PathFlow Q orig dest}
    (hx : IsVISol cap cost demand x) : IsEquilibriumPathFlow cap cost demand x := by
  rw [isEquilibriumPathFlow_iff_eq_zero_or_le]; refine ⟨hx.1, fun i j p ↦ ?_⟩
  rcases (hx.1.nonneg i j p).eq_or_lt with hzero | hpos
  · exact Or.inl hzero.symm
  · refine Or.inr fun p' hp' ↦ ?_; by_contra hlt; rw [not_le] at hlt
    obtain ⟨δ, hδ, hcap⟩ := hp'; let ε : ℝ := min δ (x i j p)
    have hε_pos : 0 < ε := lt_min hδ hpos
    have hfeas' : IsFeasiblePathFlow cap demand (shiftPathFlow x i j p p' ε) :=
      isFeasiblePathFlow_shiftPathFlow hx.1 hε_pos.le (min_le_right _ _) fun u v e he ↦
        (add_le_add_right (min_le_left _ _) (edgeLoad x e)).trans (hcap e he)
    have hvi := hx.2 (shiftPathFlow x i j p p' ε) hfeas'
    rw [viSum_eq_totalTravelCost_sub, totalTravelCost_shiftPathFlow, add_sub_cancel_left] at hvi
    linarith [mul_neg_of_pos_of_neg hε_pos (sub_neg.mpr hlt)]

/-- Linear programming minimality for path flows: `x` is feasible and minimizes
`totalTravelCost cost` over all feasible path flows. -/
@[expose] def IsLPMinPathFlow (cap cost : TauCeti.Assignment Q ℝ) (demand : I → J → ℝ)
    (x : PathFlow Q orig dest) : Prop :=
  IsFeasiblePathFlow cap demand x ∧
    ∀ x' : PathFlow Q orig dest, IsFeasiblePathFlow cap demand x' →
      totalTravelCost cost x ≤ totalTravelCost cost x'

theorem isLPMinPathFlow_def (cap cost : TauCeti.Assignment Q ℝ) (demand : I → J → ℝ)
    (x : PathFlow Q orig dest) :
    IsLPMinPathFlow cap cost demand x = (IsFeasiblePathFlow cap demand x ∧
      ∀ x' : PathFlow Q orig dest, IsFeasiblePathFlow cap demand x' →
        totalTravelCost cost x ≤ totalTravelCost cost x') := rfl
@[simp] theorem isLPMinPathFlow_iff {cap cost : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ}
    {x : PathFlow Q orig dest} :
    IsLPMinPathFlow cap cost demand x ↔ IsFeasiblePathFlow cap demand x ∧
      ∀ x' : PathFlow Q orig dest, IsFeasiblePathFlow cap demand x' →
        totalTravelCost cost x ≤ totalTravelCost cost x' := Iff.rfl

/-- **Equivalence of the variational inequality and linear programming formulations.** Because
`totalTravelCost cost` is linear on the feasible set, `x` solves the variational inequality if and
only if `x` minimizes total travel cost over all feasible path flows. -/
theorem isVISol_iff_isLPMinPathFlow {cap cost : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ}
    {x : PathFlow Q orig dest} :
    IsVISol cap cost demand x ↔ IsLPMinPathFlow cap cost demand x := by
  simp only [isVISol_iff, isLPMinPathFlow_iff, viSum_eq_totalTravelCost_sub, sub_nonneg]

/-- **System optimum is always a user equilibrium.** Every linear-program minimizer of total
travel cost satisfies the user-equilibrium complementarity conditions. -/
theorem isEquilibriumPathFlow_of_isLPMinPathFlow {cap cost : TauCeti.Assignment Q ℝ}
    {demand : I → J → ℝ} {x : PathFlow Q orig dest}
    (hx : IsLPMinPathFlow cap cost demand x) : IsEquilibriumPathFlow cap cost demand x :=
  isEquilibriumPathFlow_of_isVISol (isVISol_iff_isLPMinPathFlow.mpr hx)

/-- **Existence of a linear-program minimizer.** Whenever the feasible path-flow set is nonempty,
the continuous total travel cost attains its minimum on the compact feasible set. -/
theorem exists_isLPMinPathFlow {cap cost : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ}
    (hne : (feasiblePathFlows (orig := orig) (dest := dest) cap demand).Nonempty) :
    ∃ x : PathFlow Q orig dest, IsLPMinPathFlow cap cost demand x := by
  obtain ⟨x, hx_mem, hx_min⟩ :=
    (isCompact_feasiblePathFlows (orig := orig) (dest := dest) cap demand).exists_isMinOn hne
      (continuous_totalTravelCost (orig := orig) (dest := dest) cost).continuousOn
  exact ⟨x, hx_mem, fun x' hx' ↦ hx_min hx'⟩

/-- **Existence of an equilibrium linear-program solution.** Whenever the feasible path-flow set
is nonempty, there exists a path flow that simultaneously satisfies the user-equilibrium
complementarity conditions and solves the total-travel-cost linear program. -/
theorem exists_isEquilibriumPathFlow_and_isLPMinPathFlow
    {cap cost : TauCeti.Assignment Q ℝ} {demand : I → J → ℝ}
    (hne : (feasiblePathFlows (orig := orig) (dest := dest) cap demand).Nonempty) :
    ∃ x : PathFlow Q orig dest,
      IsEquilibriumPathFlow cap cost demand x ∧ IsLPMinPathFlow cap cost demand x := by
  obtain ⟨x, hx⟩ := exists_isLPMinPathFlow (cost := cost) hne
  exact ⟨x, isEquilibriumPathFlow_of_isLPMinPathFlow hx, hx⟩
end FiniteNetwork

/-! ### Path-to-link total travel cost identity -/

section LinkCostEquivalence
variable {V : Type*} {Q : V → V → Type*} {I J : Type*}
  [Fintype V] [∀ u v, Fintype (Q u v)] [Fintype I] [Fintype J] {orig : I → V} {dest : J → V}

/-- **Exact path-to-link travel cost identity.** The path-based total travel cost
`totalTravelCost cost x` equals the arc-based pairing `TauCeti.assignmentCost cost (edgeLoad x)`.
-/
theorem totalTravelCost_eq_assignmentCost_edgeLoad (cost : TauCeti.Assignment Q ℝ)
    (x : PathFlow Q orig dest) :
    totalTravelCost cost x = TauCeti.assignmentCost cost (edgeLoad x) := by
  symm; rw [TauCeti.assignmentCost_def, edgeLoad_def]
  let f : I × J → TauCeti.Assignment Q ℝ := fun k ↦
    TauCeti.pathFlowToArc (s := fun k' : I × J ↦ orig k'.1) (t := fun k' : I × J ↦ dest k'.2)
      (fun k' ↦ x k'.1 k'.2) k
  have hsum : (∑ u : V, ∑ v : V, ∑ e : Q u v, (TauCeti.totalArcFlow f e) • cost e) =
      ∑ k : I × J, TauCeti.assignmentCost cost (f k) := by
    simp only [TauCeti.totalArcFlow_apply, smul_eq_mul, Finset.sum_mul, TauCeti.assignmentCost_def]
    calc (∑ u : V, ∑ v : V, ∑ e : Q u v, ∑ k : I × J, f k e * cost e)
        = ∑ u : V, ∑ v : V, ∑ k : I × J, ∑ e : Q u v, f k e * cost e :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u : V, ∑ k : I × J, ∑ v : V, ∑ e : Q u v, f k e * cost e :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : I × J, ∑ u : V, ∑ v : V, ∑ e : Q u v, f k e * cost e := Finset.sum_comm
  rw [hsum, Fintype.sum_prod_type, totalTravelCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.assignmentCost_pathFlowToArc]; simp only [smul_eq_mul, pathCost_def]
end LinkCostEquivalence

/-! ### Non-uniqueness and strict equilibrium-to-optimum cost gap witness -/

section Witness
private def wHom (u v : Fin 4) : Type :=
  PLift ((u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3))
private instance instFintypeWHom (u v : Fin 4) : Fintype (wHom u v) := by
  unfold wHom; infer_instance
private instance instSubsingletonWHom (u v : Fin 4) : Subsingleton (wHom u v) := by
  unfold wHom; infer_instance
private abbrev wOrig : Fin 2 → Fin 4 | 0 => 0 | 1 => 1
private abbrev wDest : Fin 1 → Fin 4 := fun _ ↦ 3
private def wDemand : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
private def wCap : TauCeti.Assignment wHom ℝ := fun u v _ ↦ if u = 2 ∧ v = 3 then 1 else 10
private noncomputable def wCost : TauCeti.Assignment wHom ℝ :=
  fun u v _ ↦ if u = 0 ∧ v = 3 then 10 else if u = 1 ∧ v = 3 then 2 else (1 : ℝ) / 2
private def wE02 : wHom 0 2 := ⟨Or.inl ⟨rfl, rfl⟩⟩
private def wE12 : wHom 1 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
private def wE23 : wHom 2 3 := ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
private def wE03 : wHom 0 3 := ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
private def wE13 : wHom 1 3 := ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
private def wPath2 {u v w : Fin 4} (e₁ : wHom u v) (e₂ : wHom v w)
    (h : ((TauCeti.ArrowWalk.nil u).cons e₁ |>.cons e₂).IsPath) : TauCeti.SimplePath wHom u w :=
  ⟨((TauCeti.ArrowWalk.nil u).cons e₁).cons e₂, h⟩
private def wP0F : TauCeti.SimplePath wHom 0 3 := wPath2 wE02 wE23 (by
  rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
    TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; decide)
private def wP0S : TauCeti.SimplePath wHom 0 3 := TauCeti.SimplePath.single wE03 (by decide)
private def wP1F : TauCeti.SimplePath wHom 1 3 := wPath2 wE12 wE23 (by
  rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
    TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; decide)
private def wP1M : TauCeti.SimplePath wHom 1 3 := TauCeti.SimplePath.single wE13 (by decide)
private lemma wHom_target_ge2 {u v : Fin 4} (e : wHom u v) : 2 ≤ v.val := by
  rcases e with ⟨⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> decide
private lemma wWalk_lt2 {s t : Fin 4} (ht : t.val < 2) (w : TauCeti.ArrowWalk wHom s t) :
    ∃ h : s = t, w = h ▸ (TauCeti.ArrowWalk.nil (Q := wHom) t) := by
  cases w with | nil => exact ⟨rfl, rfl⟩ | cons _ e => exact absurd (wHom_target_ge2 e) (by omega)
private lemma wWalk_to3 {s : Fin 4} (hs : s.val < 2) (w : TauCeti.ArrowWalk wHom s 3) :
    (∃ (h : s = 0), w = h ▸ (((TauCeti.ArrowWalk.nil (Q := wHom) 0).cons wE02).cons wE23) ∨
      w = h ▸ ((TauCeti.ArrowWalk.nil (Q := wHom) 0).cons wE03)) ∨
    (∃ (h : s = 1), w = h ▸ (((TauCeti.ArrowWalk.nil (Q := wHom) 1).cons wE12).cons wE23) ∨
      w = h ▸ ((TauCeti.ArrowWalk.nil (Q := wHom) 1).cons wE13)) := by
  cases w with | nil => exact absurd hs (by decide) | @cons _ _ q e =>
    rcases e with ⟨⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
      try exact absurd h (by decide)
    · cases q with | nil => exact absurd hs (by decide) | @cons _ _ r e' =>
        rcases e' with ⟨⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩ <;>
          try exact absurd h (by decide)
        · obtain ⟨rfl, hr⟩ := wWalk_lt2 (by decide) r; exact Or.inl ⟨rfl, Or.inl (by rw [hr]; rfl)⟩
        · obtain ⟨rfl, hr⟩ := wWalk_lt2 (by decide) r; exact Or.inr ⟨rfl, Or.inl (by rw [hr]; rfl)⟩
    · obtain ⟨rfl, hq⟩ := wWalk_lt2 (by decide) q; exact Or.inl ⟨rfl, Or.inr (by rw [hq]; rfl)⟩
    · obtain ⟨rfl, hq⟩ := wWalk_lt2 (by decide) q; exact Or.inr ⟨rfl, Or.inr (by rw [hq]; rfl)⟩
private lemma wSum_pair {s t : Fin 4} {p₁ p₂ : TauCeti.SimplePath wHom s t}
    (hne : p₁ ≠ p₂) (hc : ∀ p, p = p₁ ∨ p = p₂) (f : TauCeti.SimplePath wHom s t → ℝ) :
    (∑ p ∈ TauCeti.simplePathFinset wHom s t, f p) = f p₁ + f p₂ := by
  classical
  have hset : TauCeti.simplePathFinset wHom s t = {p₁, p₂} := by
    ext p; simp only [TauCeti.mem_simplePathFinset, Finset.mem_insert, Finset.mem_singleton,
      true_iff]; exact hc p
  rw [hset, Finset.sum_pair hne]
private lemma wPath0_cases (p : TauCeti.SimplePath wHom 0 3) : p = wP0F ∨ p = wP0S := by
  rcases wWalk_to3 (by decide) p.1 with ⟨_, h | h⟩ | ⟨h01, _⟩
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)
  · exact absurd h01 (by decide)
private lemma wPath1_cases (p : TauCeti.SimplePath wHom 1 3) : p = wP1F ∨ p = wP1M := by
  rcases wWalk_to3 (by decide) p.1 with ⟨h10, _⟩ | ⟨_, h | h⟩
  · exact absurd h10 (by decide)
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)
private lemma wSum_0 (f : TauCeti.SimplePath wHom 0 3 → ℝ) :
    (∑ p ∈ TauCeti.simplePathFinset wHom 0 3, f p) = f wP0F + f wP0S :=
  wSum_pair (fun h ↦ by
    have := congrArg (fun p : TauCeti.SimplePath wHom 0 3 ↦ p.1.length) h
    simp [wP0F, wP0S, wPath2] at this) wPath0_cases f
private lemma wSum_1 (f : TauCeti.SimplePath wHom 1 3 → ℝ) :
    (∑ p ∈ TauCeti.simplePathFinset wHom 1 3, f p) = f wP1F + f wP1M :=
  wSum_pair (fun h ↦ by
    have := congrArg (fun p : TauCeti.SimplePath wHom 1 3 ↦ p.1.length) h
    simp [wP1F, wP1M, wPath2] at this) wPath1_cases f
private def wXOpt : PathFlow wHom wOrig wDest
  | 0, _, p => if p.1.length = 2 then 1 else 0
  | 1, _, p => if p.1.length = 1 then 1 else 0
private def wXEq : PathFlow wHom wOrig wDest
  | 0, _, p => if p.1.length = 1 then 1 else 0
  | 1, _, p => if p.1.length = 2 then 1 else 0
private lemma wTotalCost_eq (x : PathFlow wHom wOrig wDest) :
    totalTravelCost wCost x = x 0 0 wP0F * 1 + x 0 0 wP0S * 10 +
      (x 1 0 wP1F * 1 + x 1 0 wP1M * 2) := by
  rw [totalTravelCost_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one, wSum_0, wSum_1]
  simp [pathCost_def, wP0F, wP0S, wP1F, wP1M, wPath2, wCost]; norm_num
private lemma wEdgeLoad_23 (x : PathFlow wHom wOrig wDest) :
    edgeLoad x wE23 = x 0 0 wP0F + x 1 0 wP1F := by
  classical
  rw [edgeLoad_apply_eq_sum, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Finset.sum_filter]; rw [wSum_0, wSum_1]
  have h0f : (⟨2, 3, wE23⟩ : Σ a b, wHom a b) ∈ wP0F.1.arrows := by
    simp [wP0F, wPath2, TauCeti.ArrowWalk.arrows_cons]
  have h1f : (⟨2, 3, wE23⟩ : Σ a b, wHom a b) ∈ wP1F.1.arrows := by
    simp [wP1F, wPath2, TauCeti.ArrowWalk.arrows_cons]
  have h0s : (⟨2, 3, wE23⟩ : Σ a b, wHom a b) ∉ wP0S.1.arrows := by simp [wP0S]
  have h1m : (⟨2, 3, wE23⟩ : Σ a b, wHom a b) ∉ wP1M.1.arrows := by simp [wP1M]
  simp [h0f, h0s, h1f, h1m]
private lemma wIsFeasible {x : PathFlow wHom wOrig wDest}
    (hnonneg : ∀ i j p, 0 ≤ x i j p) (hd0 : x 0 0 wP0F + x 0 0 wP0S = 1)
    (hd1 : x 1 0 wP1F + x 1 0 wP1M = 1) (hb : x 0 0 wP0F + x 1 0 wP1F ≤ 1) :
    IsFeasiblePathFlow wCap wDemand x := by
  have hdem : ∀ i j, ∑ p ∈ TauCeti.simplePathFinset wHom (wOrig i) (wDest j), x i j p =
      wDemand i j := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · rw [wSum_0]; simpa [wDemand] using hd0
    · rw [wSum_1]; simpa [wDemand] using hd1
  refine ⟨hnonneg, fun u v e ↦ ?_, hdem⟩
  by_cases h23 : u = 2 ∧ v = 3
  · rcases h23 with ⟨rfl, rfl⟩
    rw [Subsingleton.elim e wE23, wEdgeLoad_23]; simpa [wCap] using hb
  · have := edgeLoad_le_totalDemand hnonneg hdem e
    have hsum : (∑ i : Fin 2, ∑ j : Fin 1, wDemand i j) = 2 := by simp [wDemand]
    have hcap : wCap e = 10 := by simp [wCap, h23]
    linarith

/-- **Non-uniqueness of user equilibria and strict equilibrium-to-optimum cost gap.**
There exists a finite directed network with strictly positive capacities, travel costs, and
demands admitting two distinct user-equilibrium path flows `x_opt` and `x_eq` such that `x_opt`
solves the linear program (with total travel cost `3`), whereas `x_eq` is neither a variational
inequality solution nor a linear-program minimizer (with strictly larger total travel cost `11`).
In particular, the existence theorem for equilibrium linear-program solutions is non-vacuous,
equilibria are not unique in general, and the converse of `isEquilibriumPathFlow_of_isVISol` fails.
-/
theorem exists_nonunique_equilibrium_strict_cost_gap :
    ∃ (Q : Fin 4 → Fin 4 → Type) (_ : ∀ u v, Fintype (Q u v))
      (orig : Fin 2 → Fin 4) (dest : Fin 1 → Fin 4)
      (cap cost : TauCeti.Assignment Q ℝ) (demand : Fin 2 → Fin 1 → ℝ)
      (x_opt x_eq : PathFlow Q orig dest),
      (∀ ⦃u v : Fin 4⦄ (e : Q u v), 0 < cap e) ∧ (∀ ⦃u v : Fin 4⦄ (e : Q u v), 0 < cost e) ∧
      (∀ i j, 0 < demand i j) ∧ IsEquilibriumPathFlow cap cost demand x_opt ∧
      IsLPMinPathFlow cap cost demand x_opt ∧ IsEquilibriumPathFlow cap cost demand x_eq ∧
      ¬ IsVISol cap cost demand x_eq ∧ ¬ IsLPMinPathFlow cap cost demand x_eq ∧
      x_opt ≠ x_eq ∧ totalTravelCost cost x_opt = 3 ∧ totalTravelCost cost x_eq = 11 ∧
      totalTravelCost cost x_opt < totalTravelCost cost x_eq := by
  have hcap_pos : ∀ ⦃u v : Fin 4⦄ (e : wHom u v), 0 < wCap e := fun u v _ ↦ by
    dsimp [wCap]; split_ifs <;> norm_num
  have hcost_pos : ∀ ⦃u v : Fin 4⦄ (e : wHom u v), 0 < wCost e := fun u v _ ↦ by
    dsimp [wCost]; split_ifs <;> norm_num
  have hdem_pos : ∀ i j, 0 < wDemand i j := fun _ _ ↦ by norm_num [wDemand]
  have hfeas_opt : IsFeasiblePathFlow wCap wDemand wXOpt :=
    wIsFeasible (fun i j p ↦ by fin_cases i <;> (dsimp [wXOpt]; split_ifs <;> norm_num))
      (by simp [wXOpt, wP0F, wP0S, wPath2]) (by simp [wXOpt, wP1F, wP1M, wPath2])
      (by simp [wXOpt, wP0F, wP1F, wPath2])
  have hfeas_eq : IsFeasiblePathFlow wCap wDemand wXEq :=
    wIsFeasible (fun i j p ↦ by fin_cases i <;> (dsimp [wXEq]; split_ifs <;> norm_num))
      (by simp [wXEq, wP0F, wP0S, wPath2]) (by simp [wXEq, wP1F, wP1M, wPath2])
      (by simp [wXEq, wP0F, wP1F, wPath2])
  have hcost_opt : totalTravelCost wCost wXOpt = 3 := by
    rw [wTotalCost_eq]; simp [wXOpt, wP0F, wP0S, wP1F, wP1M, wPath2]; norm_num
  have hcost_eq : totalTravelCost wCost wXEq = 11 := by
    rw [wTotalCost_eq]; simp [wXEq, wP0F, wP0S, wP1F, wP1M, wPath2]; norm_num
  have hlp_opt : IsLPMinPathFlow wCap wCost wDemand wXOpt := by
    refine ⟨hfeas_opt, fun x' hx' ↦ ?_⟩; rw [hcost_opt, wTotalCost_eq]
    have hd0 : x' 0 0 wP0F + x' 0 0 wP0S = 1 := by
      have h := hx'.sum_eq_demand 0 0; rwa [wSum_0] at h
    have hd1 : x' 1 0 wP1F + x' 1 0 wP1M = 1 := by
      have h := hx'.sum_eq_demand 1 0; rwa [wSum_1] at h
    have hc23 : x' 0 0 wP0F + x' 1 0 wP1F ≤ 1 := by
      have h := hx'.edgeLoad_le 2 3 wE23; rw [wEdgeLoad_23] at h; simpa [wCap] using h
    linarith [hx'.nonneg 0 0 wP0S]
  have heq_eq : IsEquilibriumPathFlow wCap wCost wDemand wXEq := by
    rw [isEquilibriumPathFlow_iff_eq_zero_or_le]; refine ⟨hfeas_eq, fun i j p ↦ ?_⟩
    have hload23 : edgeLoad wXEq wE23 = 1 := by
      rw [wEdgeLoad_23]; simp [wXEq, wP0F, wP1F, wPath2]
    fin_cases i <;> fin_cases j
    · rcases wPath0_cases p with rfl | rfl
      · left; simp [wXEq, wP0F, wPath2]
      · right; intro p' hp'; rcases wPath0_cases p' with rfl | rfl
        · exfalso
          have hmem : (⟨2, 3, wE23⟩ : Σ a b, wHom a b) ∈ wP0F.1.arrows := by
            simp [wP0F, wPath2, TauCeti.ArrowWalk.arrows_cons]
          have hlt := (isAvailablePath_iff_forall_lt.mp hp') wE23 hmem
          have hcap23 : wCap wE23 = 1 := by simp [wCap]
          linarith
        · exact le_rfl
    · rcases wPath1_cases p with rfl | rfl
      · right; intro p' hp'; rcases wPath1_cases p' with rfl | rfl
        · exact le_rfl
        · simp [pathCost_def, wP1F, wP1M, wPath2, wCost]; norm_num
      · left; simp [wXEq, wP1M]
  have hnot_lp : ¬ IsLPMinPathFlow wCap wCost wDemand wXEq := fun h ↦ by
    linarith [h.2 wXOpt hfeas_opt]
  exact ⟨wHom, instFintypeWHom, wOrig, wDest, wCap, wCost, wDemand, wXOpt, wXEq,
    hcap_pos, hcost_pos, hdem_pos, isEquilibriumPathFlow_of_isLPMinPathFlow hlp_opt, hlp_opt,
    heq_eq, fun h ↦ hnot_lp (isVISol_iff_isLPMinPathFlow.mp h), hnot_lp,
    fun h ↦ by have := congrArg (totalTravelCost wCost) h; linarith,
    hcost_opt, hcost_eq, by linarith⟩
end Witness

end Papers.arxiv_2408_17196
