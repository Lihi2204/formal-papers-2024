module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Bökler, Markus Chimani, Henning
   Jasper, Mirko H. Wagner, "Exact Minimum Weight Spanners via Column Generation",
   arXiv:2406.19164 (v1), https://arxiv.org/abs/2406.19164v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spanner.Weighted
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Path-Based ILP Formulation, Column Generation, and Pricing for Minimum-Weight Spanners

Formalization of the path-based ILP `(PB)` for the Minimum Weight Spanner Problem, its LP
relaxation, Restricted Master Problem (RMP), dual LP, column generation optimality and pruning
criteria, and preprocessing/pricing speedup techniques under standard Lean axioms:

1. **Terminal pair sets and stretch-feasible simple paths**: `allTerminalPairs` (`\binom{V}{2}`),
   `adjTerminalPairs` (`K = E`), `adjTerminalPairs_subset_allTerminalPairs`,
   `totalEdgeWeight_const_one_eq_card`, `finite_path`, `finite_isPath_walk`,
   `path_edges_toFinset_injective`, `pbPaths`, `pbPairPaths`, `pbPairPaths_mk`, and
   `sum_pbPairPaths_weight_eq`.
2. **Path-based ILP `(PB)` and LP relaxation**: `pbObjective`, `IsPBFractionalFeasible`,
   `IsPBIntegralFeasible`, `exists_isPBIntegralFeasible_iff_isWeightedMultSpanner`,
   `pb_adjTerminalPairs_eq_allTerminalPairs`, `pb_opt_eq_totalEdgeWeight_of_isMinWeightSpanner`,
   and `[0, 1]` vs nonnegative LP equivalence `exists_isPBFractionalFeasible_of_unbounded`.
3. **Restricted Master Problem, duality, and B&B pruning**: `IsRMPPrimalFeasible`,
   `IsRMPIntegralFeasible`, `isRMPPrimalFeasible_mono`, `IsPBDualFeasible`,
   `IsRMPDualFeasible`, `pbDualObjective`, `reducedCost`, `pb_weak_duality`,
   `isPBFractionalOptimal_of_rmp`, and `pb_branch_zero_edge_pruning`.
4. **Speedup techniques**: `heuristicInit_feasible_and_upperBound`, `kSP1Init_feasible`,
   `pb_opt_metricize_eq`, `pb_mandatory_var_fixing`, `dominatesLabel`, `inParetoFront`,
   `exists_inParetoFront_le_reducedCost`, and `muCSP_pruning_sound`.

## Source correspondence

Formalizes Sections 1–3 of `paper.tex` (`arXiv:2406.19164v1`).

## Formalization Notes

In `paper.tex` (`arXiv:2406.19164v1`, lines 258 and 265), the dual
constraint `(PB-D)` is printed with reversed inequality `\sum_{e \in P} \pi^{uv}_e \le \sigma_{uv}`
and the reduced cost as `\sigma_{uv} - \sum_{e \in P} \pi^{uv}_e`. Both are repaired here to
`\sigma_k \le \sum_{e \in P} \pi^k_e` and `(\sum_{e \in P} \pi^k_e) - \sigma_k` (consistent with
lines 267–269, 279–280, and 354–357 of the source); see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2406_19164

open SimpleGraph

variable {V : Type*}

/-! ### Terminal pair sets and stretch-feasible simple path sets -/

section TerminalPairsAndPaths

/-- The set `\binom{V}{2}` of all unordered distinct vertex pairs in `V`. -/
def allTerminalPairs (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  Finset.univ.filter (fun e ↦ ¬ e.IsDiag)

/-- Definitional expansion of `allTerminalPairs`. -/
lemma allTerminalPairs_def (V : Type*) [Fintype V] [DecidableEq V] :
    allTerminalPairs V = Finset.univ.filter (fun e ↦ ¬ e.IsDiag) := rfl

/-- Membership characterization for `allTerminalPairs`. -/
@[simp, grind =]
lemma mem_allTerminalPairs [Fintype V] [DecidableEq V] (e : Sym2 V) :
    e ∈ allTerminalPairs V ↔ ¬ e.IsDiag := by simp [allTerminalPairs_def]

/-- The set `K = E` of adjacent terminal pairs of `G`. -/
def adjTerminalPairs (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Finset (Sym2 V) :=
  G.edgeFinset

/-- Definitional expansion of `adjTerminalPairs`. -/
lemma adjTerminalPairs_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    adjTerminalPairs G = G.edgeFinset := rfl

/-- Membership characterization for `adjTerminalPairs`. -/
@[simp, grind =]
lemma mem_adjTerminalPairs (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (e : Sym2 V) :
    e ∈ adjTerminalPairs G ↔ e ∈ G.edgeFinset := Iff.rfl

/-- Every adjacent terminal pair of `G` is a distinct unordered vertex pair in
`allTerminalPairs V`. -/
lemma adjTerminalPairs_subset_allTerminalPairs (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    adjTerminalPairs G ⊆ allTerminalPairs V := by
  intro e he
  rw [mem_adjTerminalPairs, mem_edgeFinset] at he
  exact (mem_allTerminalPairs e).mpr (G.not_isDiag_of_mem_edgeSet he)

private lemma isWeightedMultSpanner_of_terminalPairs (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {w : V → V → ℝ} {α : ℝ} (hα : 1 ≤ α)
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {K : Finset (Sym2 V)}
    (hEK : adjTerminalPairs G ⊆ K) {H : SimpleGraph V} (hHG : H ≤ G)
    (hK : ∀ u v : V, s(u, v) ∈ K → G.Reachable u v →
      H.Reachable u v ∧ H.weightedDist w u v ≤ α * G.weightedDist w u v) :
    G.IsWeightedMultSpanner w α H := by
  rw [isWeightedMultSpanner_iff_forall_adj hα hw]
  exact ⟨hHG, fun u v huv ↦ hK u v (hEK (mem_edgeFinset.mpr huv)) huv.reachable⟩

/-- Under unit edge weights `w ≡ 1`, `H.totalEdgeWeight` equals the edge cardinality
`(H.edgeFinset.card : ℝ)`. -/
lemma totalEdgeWeight_const_one_eq_card (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] :
    H.totalEdgeWeight (Sym2.lift ⟨fun _ _ ↦ (1 : ℝ), fun _ _ ↦ rfl⟩) =
      (H.edgeFinset.card : ℝ) := by
  rw [totalEdgeWeight_eq_sum]
  have hterm : ∀ e ∈ H.edgeFinset,
      Sym2.lift ⟨fun _ _ ↦ (1 : ℝ), fun _ _ ↦ rfl⟩ e = 1 := fun e _ ↦ by
    induction e using Sym2.ind with
    | _ a b => rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Every pair `k ∈ adjTerminalPairs G` is reachable in `G`. -/
lemma reachable_of_mem_adjTerminalPairs (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {k : Sym2 V} (hk : k ∈ adjTerminalPairs G) :
    G.Reachable k.out.1 k.out.2 := by
  have hk_eq : s(k.out.1, k.out.2) = k := Quot.out_eq k
  rw [mem_adjTerminalPairs, mem_edgeFinset, ← hk_eq, mem_edgeSet] at hk
  exact hk.reachable

/-- On a finite graph, the type `G.Path u v` of simple `u`-`v`-paths is finite. -/
theorem finite_path (G : SimpleGraph V) [Finite V] (u v : V) : Finite (G.Path u v) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Finite.of_injective
    (fun p : G.Path u v ↦ (⟨p.val.support, p.2.support_nodup⟩ : {l : List V // l.Nodup}))
    (fun _ _ h ↦ Subtype.ext (Walk.support_injective (congrArg Subtype.val h)))

/-- On a finite graph, the set of simple `u`-`v`-paths `{p : G.Walk u v | p.IsPath}` is
finite. -/
theorem finite_isPath_walk (G : SimpleGraph V) [Finite V] (u v : V) :
    {p : G.Walk u v | p.IsPath}.Finite :=
  Set.finite_coe_iff.mp (finite_path G u v)

private lemma walk_eq_of_isPath_of_edges_toFinset_eq {G : SimpleGraph V} [DecidableEq V] :
    ∀ {u v : V} {p₁ p₂ : G.Walk u v},
      p₁.IsPath → p₂.IsPath → p₁.edges.toFinset = p₂.edges.toFinset → p₁ = p₂
  | _, _, .nil, .nil, _, _, _ => rfl
  | u, _, .nil, .cons (v := z) _ _, _, _, heq => by
    have hmem : s(u, z) ∈ (Walk.nil : G.Walk u u).edges.toFinset := by
      rw [heq]; simp
    simp at hmem
  | u, _, .cons (v := z) _ _, .nil, _, _, heq => by
    have hmem : s(u, z) ∈ (Walk.nil : G.Walk u u).edges.toFinset := by
      rw [← heq]; simp
    simp at hmem
  | u, _, .cons (v := z) huz q₁, .cons (v := z') huz' q₂, hp₁, hp₂, heq => by
    have hu₁ : u ∉ q₁.support := by
      have hnd := hp₁.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hu₂ : u ∉ q₂.support := by
      have hnd := hp₂.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hnot₁ : ∀ w, s(u, w) ∉ q₁.edges.toFinset := fun w hmem ↦
      hu₁ (Walk.fst_mem_support_of_mem_edges q₁ (List.mem_toFinset.mp hmem))
    have hnot₂ : ∀ w, s(u, w) ∉ q₂.edges.toFinset := fun w hmem ↦
      hu₂ (Walk.fst_mem_support_of_mem_edges q₂ (List.mem_toFinset.mp hmem))
    have hmem' : s(u, z') ∈ (Walk.cons huz q₁).edges.toFinset := by
      rw [heq]; simp
    rw [Walk.edges_cons, List.toFinset_cons, Finset.mem_insert] at hmem'
    have hpair : s(u, z') = s(u, z) := hmem'.resolve_right (hnot₁ z')
    have hzz' : z' = z := by
      rcases Sym2.eq_iff.mp hpair with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (G.ne_of_adj huz)
    subst hzz'
    have hqeq : q₁.edges.toFinset = q₂.edges.toFinset := by
      have her := congrArg (fun S ↦ S.erase s(u, z')) heq
      simp only [Walk.edges_cons, List.toFinset_cons] at her
      rwa [Finset.erase_insert (hnot₁ z'), Finset.erase_insert (hnot₂ z')] at her
    rw [walk_eq_of_isPath_of_edges_toFinset_eq hp₁.of_cons hp₂.of_cons hqeq]

/-- Distinct simple `u`–`v`-paths have distinct edge sets, justifying indexing `(PB)` path
variables by finite edge sets `P : Finset (Sym2 V)`. -/
theorem path_edges_toFinset_injective (G : SimpleGraph V) [DecidableEq V] (u v : V) :
    Function.Injective (fun p : G.Path u v ↦ p.val.edges.toFinset) :=
  fun p₁ p₂ h ↦ Subtype.ext (walk_eq_of_isPath_of_edges_toFinset_eq p₁.2 p₂.2 h)

/-- The finite set of edge sets of simple `u`-`v`-paths in `G` whose total weight under `w` is at
most `α * G.weightedDist w u v`. -/
noncomputable def pbPaths (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (α : ℝ) (u v : V) : Finset (Finset (Sym2 V)) := by
  classical
  have _ : Finite (G.Path u v) := finite_path G u v
  let _ : Fintype (G.Path u v) := Fintype.ofFinite (G.Path u v)
  exact ((Finset.univ : Finset (G.Path u v)).filter
    (fun p ↦ p.val.weight w ≤ α * G.weightedDist w u v)).image
    (fun p : G.Path u v ↦ p.val.edges.toFinset)

/-- Membership characterization of `pbPaths`. -/
@[simp, grind =]
theorem mem_pbPaths_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (α : ℝ) (u v : V) (P : Finset (Sym2 V)) :
    P ∈ pbPaths G w α u v ↔
      ∃ p : G.Path u v, p.val.weight w ≤ α * G.weightedDist w u v ∧
        p.val.edges.toFinset = P := by
  classical
  have _ : Finite (G.Path u v) := finite_path G u v
  let _ : Fintype (G.Path u v) := Fintype.ofFinite (G.Path u v)
  simp only [pbPaths, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Symmetry of `pbPaths` in its endpoints for symmetric edge weights `w`. -/
theorem pbPaths_symm (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) (α : ℝ) (u v : V) :
    pbPaths G w α u v = pbPaths G w α v u := by
  ext P; rw [mem_pbPaths_iff, mem_pbPaths_iff]
  constructor <;> rintro ⟨p, hp_wt, rfl⟩
  · exact ⟨⟨p.val.reverse, p.2.reverse⟩,
      by rw [Walk.weight_reverse hw, weightedDist_symm hw v u]; exact hp_wt,
      by simp [Walk.edges_reverse]⟩
  · exact ⟨⟨p.val.reverse, p.2.reverse⟩,
      by rw [Walk.weight_reverse hw, weightedDist_symm hw u v]; exact hp_wt,
      by simp [Walk.edges_reverse]⟩

/-- The finite set of stretch-feasible simple-path edge sets for an unordered terminal pair
`k : Sym2 V`. -/
noncomputable def pbPairPaths (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (α : ℝ) (k : Sym2 V) : Finset (Finset (Sym2 V)) :=
  pbPaths G w α k.out.1 k.out.2

/-- Definitional expansion of `pbPairPaths`. -/
lemma pbPairPaths_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (α : ℝ) (k : Sym2 V) :
    pbPairPaths G w α k = pbPaths G w α k.out.1 k.out.2 := rfl

/-- For symmetric edge weights `w`, `pbPairPaths G w α s(u, v)` equals `pbPaths G w α u v`. -/
theorem pbPairPaths_mk (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) (α : ℝ) (u v : V) :
    pbPairPaths G w α s(u, v) = pbPaths G w α u v := by
  rw [pbPairPaths_def]
  have hout : s(s(u, v).out.1, s(u, v).out.2) = s(u, v) := Quot.out_eq s(u, v)
  rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, pbPaths_symm G hw α v u]

private lemma sum_edges_toFinset_eq_weight [DecidableEq V] {G : SimpleGraph V}
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) :
    ∀ {a b : V} (q : G.Walk a b), q.edges.Nodup →
      ∑ e ∈ q.edges.toFinset, Sym2.lift ⟨w, hw⟩ e = q.weight w
  | a, _, .nil, _ => by simp
  | a, b, .cons (v := c) _ q, hnodup => by
    rw [Walk.edges_cons, List.nodup_cons] at hnodup
    have hnot : s(a, c) ∉ q.edges.toFinset := by simpa using hnodup.1
    rw [Walk.edges_cons, List.toFinset_cons, Finset.sum_insert hnot, Sym2.lift_mk,
      sum_edges_toFinset_eq_weight w hw q hnodup.2, Walk.weight_cons]

/-- For any simple path `p : G.Path u v` and symmetric edge weights `w`, the sum of `w` over
`p.val.edges.toFinset` equals `p.val.weight w`. -/
lemma sum_path_edges_toFinset_eq_weight [DecidableEq V] {G : SimpleGraph V}
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) {u v : V} (p : G.Path u v) :
    ∑ e ∈ p.val.edges.toFinset, Sym2.lift ⟨w, hw⟩ e = p.val.weight w :=
  sum_edges_toFinset_eq_weight w hw p.val p.2.isTrail.edges_nodup

/-- Every path edge set `P ∈ pbPaths G w α u v` has total weight at most
`α * G.weightedDist w u v`. -/
theorem sum_pbPairPaths_weight_eq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) {α : ℝ} {u v : V}
    {P : Finset (Sym2 V)} (hP : P ∈ pbPaths G w α u v) :
    ∑ e ∈ P, Sym2.lift ⟨w, hw⟩ e ≤ α * G.weightedDist w u v := by
  obtain ⟨p, hp_wt, rfl⟩ := (mem_pbPaths_iff G w α u v P).mp hP
  exact (sum_path_edges_toFinset_eq_weight w hw p).trans_le hp_wt

/-- Every `P ∈ pbPaths G w α u v` is a subset of `G.edgeFinset`. -/
lemma pbPaths_subset_edgeFinset (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {w : V → V → ℝ} {α : ℝ} {u v : V}
    {P : Finset (Sym2 V)} (hP : P ∈ pbPaths G w α u v) :
    P ⊆ G.edgeFinset := by
  obtain ⟨p, _, rfl⟩ := (mem_pbPaths_iff G w α u v P).mp hP
  exact fun e he ↦ mem_edgeFinset.mpr (p.val.edges_subset_edgeSet (List.mem_toFinset.mp he))

/-- Every `P ∈ pbPairPaths G w α k` is a subset of `G.edgeFinset`. -/
lemma pbPairPaths_subset_edgeFinset (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {w : V → V → ℝ} {α : ℝ} {k : Sym2 V}
    {P : Finset (Sym2 V)} (hP : P ∈ pbPairPaths G w α k) :
    P ⊆ G.edgeFinset :=
  pbPaths_subset_edgeFinset G hP

end TerminalPairsAndPaths

/-! ### Path-based ILP `(PB)`, RMP, dual LP, and duality -/

section PathBasedILPAndRMP

/-- Objective value `\sum_{e \in E} w_e x_e` of the path-based formulation `(PB)`. -/
def pbObjective (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (x : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e * x e

/-- Definitional expansion of `pbObjective`. -/
lemma pbObjective_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (x : Sym2 V → ℝ) :
    pbObjective G w hw x = ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e * x e := rfl

/-- Dual objective value `\sum_{k \in K} \sigma_k`. -/
def pbDualObjective (K : Finset (Sym2 V)) (σ : Sym2 V → ℝ) : ℝ := ∑ k ∈ K, σ k

/-- Definitional expansion of `pbDualObjective`. -/
lemma pbDualObjective_def (K : Finset (Sym2 V)) (σ : Sym2 V → ℝ) :
    pbDualObjective K σ = ∑ k ∈ K, σ k := rfl

/-- Reduced cost `\sum_{e \in P} \pi^k_e - \sigma_k` of path `P` for terminal pair `k`. -/
def reducedCost (π : Sym2 V → Sym2 V → ℝ) (σ : Sym2 V → ℝ)
    (k : Sym2 V) (P : Finset (Sym2 V)) : ℝ :=
  (∑ e ∈ P, π k e) - σ k

/-- Definitional expansion of `reducedCost`. -/
lemma reducedCost_def (π : Sym2 V → Sym2 V → ℝ) (σ : Sym2 V → ℝ)
    (k : Sym2 V) (P : Finset (Sym2 V)) :
    reducedCost π σ k P = (∑ e ∈ P, π k e) - σ k := rfl

/-- Nonnegativity of `reducedCost` is equivalent to the dual path inequality. -/
lemma zero_le_reducedCost_iff (π : Sym2 V → Sym2 V → ℝ) (σ : Sym2 V → ℝ)
    (k : Sym2 V) (P : Finset (Sym2 V)) :
    0 ≤ reducedCost π σ k P ↔ σ k ≤ ∑ e ∈ P, π k e := sub_nonneg

/-- Dual feasibility for the Restricted Master Problem (RMP) over `P'`. -/
def IsRMPDualFeasible (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (K : Finset (Sym2 V))
    (P' : Sym2 V → Finset (Finset (Sym2 V)))
    (σ : Sym2 V → ℝ) (π : Sym2 V → Sym2 V → ℝ) : Prop :=
  (∀ k ∈ K, 0 ≤ σ k) ∧ (∀ k ∈ K, ∀ e ∈ G.edgeFinset, 0 ≤ π k e) ∧
  (∀ e ∈ G.edgeFinset, (∑ k ∈ K, π k e) ≤ Sym2.lift ⟨w, hw⟩ e) ∧
  (∀ k ∈ K, ∀ P ∈ P' k, σ k ≤ ∑ e ∈ P, π k e)

/-- Definitional expansion of `IsRMPDualFeasible`. -/
lemma isRMPDualFeasible_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (K : Finset (Sym2 V))
    (P' : Sym2 V → Finset (Finset (Sym2 V)))
    (σ : Sym2 V → ℝ) (π : Sym2 V → Sym2 V → ℝ) :
    IsRMPDualFeasible G w hw K P' σ π = ((∀ k ∈ K, 0 ≤ σ k) ∧
      (∀ k ∈ K, ∀ e ∈ G.edgeFinset, 0 ≤ π k e) ∧
      (∀ e ∈ G.edgeFinset, (∑ k ∈ K, π k e) ≤ Sym2.lift ⟨w, hw⟩ e) ∧
      (∀ k ∈ K, ∀ P ∈ P' k, σ k ≤ ∑ e ∈ P, π k e)) := rfl

/-- Logical characterization of `IsRMPDualFeasible`. -/
lemma isRMPDualFeasible_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (K : Finset (Sym2 V))
    (P' : Sym2 V → Finset (Finset (Sym2 V)))
    (σ : Sym2 V → ℝ) (π : Sym2 V → Sym2 V → ℝ) :
    IsRMPDualFeasible G w hw K P' σ π ↔ (∀ k ∈ K, 0 ≤ σ k) ∧
      (∀ k ∈ K, ∀ e ∈ G.edgeFinset, 0 ≤ π k e) ∧
      (∀ e ∈ G.edgeFinset, (∑ k ∈ K, π k e) ≤ Sym2.lift ⟨w, hw⟩ e) ∧
      (∀ k ∈ K, ∀ P ∈ P' k, σ k ≤ ∑ e ∈ P, π k e) := Iff.rfl

section WithGraph

variable (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Fractional feasibility for the LP relaxation of `(PB)`. -/
def IsPBFractionalFeasible (w : V → V → ℝ) (α : ℝ) (K : Finset (Sym2 V))
    (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
  (∀ k ∈ K, ∀ P ∈ pbPairPaths G w α k, 0 ≤ y k P ∧ y k P ≤ 1) ∧
  (∀ k ∈ K, 1 ≤ ∑ P ∈ pbPairPaths G w α k, y k P) ∧
  (∀ k ∈ K, ∀ e ∈ G.edgeFinset,
    (∑ P ∈ (pbPairPaths G w α k).filter (fun P ↦ e ∈ P), y k P) ≤ x e)

/-- Definitional expansion of `IsPBFractionalFeasible`. -/
lemma isPBFractionalFeasible_def (w : V → V → ℝ) (α : ℝ) (K : Finset (Sym2 V))
    (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ) :
    IsPBFractionalFeasible G w α K x y = ((∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
      (∀ k ∈ K, ∀ P ∈ pbPairPaths G w α k, 0 ≤ y k P ∧ y k P ≤ 1) ∧
      (∀ k ∈ K, 1 ≤ ∑ P ∈ pbPairPaths G w α k, y k P) ∧ (∀ k ∈ K, ∀ e ∈ G.edgeFinset,
        (∑ P ∈ (pbPairPaths G w α k).filter (fun P ↦ e ∈ P), y k P) ≤ x e)) := rfl

/-- Logical characterization of `IsPBFractionalFeasible`. -/
lemma isPBFractionalFeasible_iff (w : V → V → ℝ) (α : ℝ) (K : Finset (Sym2 V))
    (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ) :
    IsPBFractionalFeasible G w α K x y ↔ (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
      (∀ k ∈ K, ∀ P ∈ pbPairPaths G w α k, 0 ≤ y k P ∧ y k P ≤ 1) ∧
      (∀ k ∈ K, 1 ≤ ∑ P ∈ pbPairPaths G w α k, y k P) ∧ (∀ k ∈ K, ∀ e ∈ G.edgeFinset,
        (∑ P ∈ (pbPairPaths G w α k).filter (fun P ↦ e ∈ P), y k P) ≤ x e) := Iff.rfl

/-- Integral feasibility for the path-based ILP `(PB)`. -/
def IsPBIntegralFeasible (w : V → V → ℝ) (α : ℝ) (K : Finset (Sym2 V))
    (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ) : Prop :=
  IsPBFractionalFeasible G w α K x y ∧ (∀ e ∈ G.edgeFinset, x e = 0 ∨ x e = 1) ∧
  (∀ k ∈ K, ∀ P ∈ pbPairPaths G w α k, y k P = 0 ∨ y k P = 1)

/-- Definitional expansion of `IsPBIntegralFeasible`. -/
lemma isPBIntegralFeasible_def (w : V → V → ℝ) (α : ℝ) (K : Finset (Sym2 V))
    (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ) :
    IsPBIntegralFeasible G w α K x y = (IsPBFractionalFeasible G w α K x y ∧
      (∀ e ∈ G.edgeFinset, x e = 0 ∨ x e = 1) ∧
      (∀ k ∈ K, ∀ P ∈ pbPairPaths G w α k, y k P = 0 ∨ y k P = 1)) := rfl

/-- Logical characterization of `IsPBIntegralFeasible`. -/
lemma isPBIntegralFeasible_iff (w : V → V → ℝ) (α : ℝ) (K : Finset (Sym2 V))
    (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ) :
    IsPBIntegralFeasible G w α K x y ↔ IsPBFractionalFeasible G w α K x y ∧
      (∀ e ∈ G.edgeFinset, x e = 0 ∨ x e = 1) ∧
      (∀ k ∈ K, ∀ P ∈ pbPairPaths G w α k, y k P = 0 ∨ y k P = 1) := Iff.rfl

/-- Primal feasibility for the Restricted Master Problem (RMP) over `P' k \subseteq
\mathcal{P}_k`. -/
def IsRMPPrimalFeasible (w : V → V → ℝ) (α : ℝ) (K : Finset (Sym2 V))
    (P' : Sym2 V → Finset (Finset (Sym2 V)))
    (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ) : Prop :=
  (∀ k ∈ K, P' k ⊆ pbPairPaths G w α k) ∧ (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
  (∀ k ∈ K, ∀ P ∈ P' k, 0 ≤ y k P ∧ y k P ≤ 1) ∧ (∀ k ∈ K, 1 ≤ ∑ P ∈ P' k, y k P) ∧
  (∀ k ∈ K, ∀ e ∈ G.edgeFinset, (∑ P ∈ (P' k).filter (fun P ↦ e ∈ P), y k P) ≤ x e)

/-- Definitional expansion of `IsRMPPrimalFeasible`. -/
lemma isRMPPrimalFeasible_def (w : V → V → ℝ) (α : ℝ) (K : Finset (Sym2 V))
    (P' : Sym2 V → Finset (Finset (Sym2 V)))
    (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ) :
    IsRMPPrimalFeasible G w α K P' x y = ((∀ k ∈ K, P' k ⊆ pbPairPaths G w α k) ∧
      (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
      (∀ k ∈ K, ∀ P ∈ P' k, 0 ≤ y k P ∧ y k P ≤ 1) ∧ (∀ k ∈ K, 1 ≤ ∑ P ∈ P' k, y k P) ∧
      (∀ k ∈ K, ∀ e ∈ G.edgeFinset,
        (∑ P ∈ (P' k).filter (fun P ↦ e ∈ P), y k P) ≤ x e)) := rfl

/-- Logical characterization of `IsRMPPrimalFeasible`. -/
lemma isRMPPrimalFeasible_iff (w : V → V → ℝ) (α : ℝ) (K : Finset (Sym2 V))
    (P' : Sym2 V → Finset (Finset (Sym2 V)))
    (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ) :
    IsRMPPrimalFeasible G w α K P' x y ↔ (∀ k ∈ K, P' k ⊆ pbPairPaths G w α k) ∧
      (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
      (∀ k ∈ K, ∀ P ∈ P' k, 0 ≤ y k P ∧ y k P ≤ 1) ∧ (∀ k ∈ K, 1 ≤ ∑ P ∈ P' k, y k P) ∧
      (∀ k ∈ K, ∀ e ∈ G.edgeFinset,
        (∑ P ∈ (P' k).filter (fun P ↦ e ∈ P), y k P) ≤ x e) := Iff.rfl

/-- Integral feasibility for the Restricted Master Problem (RMP). -/
def IsRMPIntegralFeasible (w : V → V → ℝ) (α : ℝ) (K : Finset (Sym2 V))
    (P' : Sym2 V → Finset (Finset (Sym2 V)))
    (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ) : Prop :=
  IsRMPPrimalFeasible G w α K P' x y ∧ (∀ e ∈ G.edgeFinset, x e = 0 ∨ x e = 1) ∧
  (∀ k ∈ K, ∀ P ∈ P' k, y k P = 0 ∨ y k P = 1)

/-- Definitional expansion of `IsRMPIntegralFeasible`. -/
lemma isRMPIntegralFeasible_def (w : V → V → ℝ) (α : ℝ) (K : Finset (Sym2 V))
    (P' : Sym2 V → Finset (Finset (Sym2 V)))
    (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ) :
    IsRMPIntegralFeasible G w α K P' x y = (IsRMPPrimalFeasible G w α K P' x y ∧
      (∀ e ∈ G.edgeFinset, x e = 0 ∨ x e = 1) ∧
      (∀ k ∈ K, ∀ P ∈ P' k, y k P = 0 ∨ y k P = 1)) := rfl

/-- Logical characterization of `IsRMPIntegralFeasible`. -/
lemma isRMPIntegralFeasible_iff (w : V → V → ℝ) (α : ℝ) (K : Finset (Sym2 V))
    (P' : Sym2 V → Finset (Finset (Sym2 V)))
    (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ) :
    IsRMPIntegralFeasible G w α K P' x y ↔ IsRMPPrimalFeasible G w α K P' x y ∧
      (∀ e ∈ G.edgeFinset, x e = 0 ∨ x e = 1) ∧
      (∀ k ∈ K, ∀ P ∈ P' k, y k P = 0 ∨ y k P = 1) := Iff.rfl

/-- Enlarging the RMP path sets `P₁' k ⊆ P₂' k ⊆ pbPairPaths G w α k` preserves primal
feasibility via zero-extension of the path variables `y`. -/
theorem isRMPPrimalFeasible_mono
    {w : V → V → ℝ} {α : ℝ} {K : Finset (Sym2 V)}
    {P₁' P₂' : Sym2 V → Finset (Finset (Sym2 V))}
    {x : Sym2 V → ℝ} {y : Sym2 V → Finset (Sym2 V) → ℝ}
    (hrmp : IsRMPPrimalFeasible G w α K P₁' x y)
    (hmono : ∀ k ∈ K, P₁' k ⊆ P₂' k ∧ P₂' k ⊆ pbPairPaths G w α k) :
    IsRMPPrimalFeasible G w α K P₂' x (fun k P ↦ if P ∈ P₁' k then y k P else 0) := by
  rcases hrmp with ⟨_, hx, hy, hy1, hxy⟩
  refine ⟨fun k hk ↦ (hmono k hk).2, hx, fun k hk P _ ↦ ?_, fun k hk ↦ ?_,
    fun k hk e he ↦ ?_⟩
  · dsimp only; split_ifs with hP
    · exact hy k hk P hP
    · norm_num
  · have hsum :
        ∑ P ∈ P₂' k, (if P ∈ P₁' k then y k P else 0) = ∑ P ∈ P₁' k, y k P := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext P
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun h ↦ (hmono k hk).1 h
    exact hsum ▸ hy1 k hk
  · have hsum :
        ∑ P ∈ (P₂' k).filter (fun P ↦ e ∈ P), (if P ∈ P₁' k then y k P else 0) =
          ∑ P ∈ (P₁' k).filter (fun P ↦ e ∈ P), y k P := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext P
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨(hmono k hk).1 h1, h2⟩, h1⟩⟩
    exact hsum ▸ hxy k hk e he

/-- Zero-extension of RMP path variables `y` outside `P' k` yields a full LP feasible solution. -/
theorem isPBFractionalFeasible_extendRMPY
    {w : V → V → ℝ} {α : ℝ} {K : Finset (Sym2 V)}
    {P' : Sym2 V → Finset (Finset (Sym2 V))}
    {x : Sym2 V → ℝ} {y : Sym2 V → Finset (Sym2 V) → ℝ}
    (hrmp : IsRMPPrimalFeasible G w α K P' x y) :
    IsPBFractionalFeasible G w α K x (fun k P ↦ if P ∈ P' k then y k P else 0) := by
  classical
  rcases hrmp with ⟨hsub, hx, hy, hy1, hxy⟩
  refine ⟨hx, fun k hk P _ ↦ ?_, fun k hk ↦ ?_, fun k hk e he ↦ ?_⟩
  · dsimp only; split_ifs with hP
    · exact hy k hk P hP
    · norm_num
  · have hsum :
        ∑ P ∈ pbPairPaths G w α k, (if P ∈ P' k then y k P else 0) = ∑ P ∈ P' k, y k P := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext P
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun h ↦ hsub k hk h
    exact hsum ▸ hy1 k hk
  · have hsum :
        ∑ P ∈ (pbPairPaths G w α k).filter (fun P ↦ e ∈ P), (if P ∈ P' k then y k P else 0) =
          ∑ P ∈ (P' k).filter (fun P ↦ e ∈ P), y k P := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext P
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hsub k hk h1, h2⟩, h1⟩⟩
    exact hsum ▸ hxy k hk e he

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma map_walk_weight {H G₀ : SimpleGraph V} (hHG : H ≤ G₀) (w : V → V → ℝ) :
    ∀ {a b : V} (q : H.Walk a b), (q.map (Hom.ofLE hHG)).weight w = q.weight w
  | _, _, .nil => rfl
  | _, _, .cons _ q => by simp [Walk.map_cons, Walk.weight_cons, map_walk_weight hHG w q]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma lift_walk_of_edges_subset {G₀ H : SimpleGraph V} (w : V → V → ℝ) :
    ∀ {a b : V} (q : G₀.Walk a b), (∀ e ∈ q.edges, e ∈ H.edgeSet) →
      ∃ q' : H.Walk a b, q'.weight w = q.weight w
  | _, _, .nil, _ => ⟨.nil, rfl⟩
  | a, b, .cons (v := c) _ q, hE => by
    have hacH : H.Adj a c := hE s(a, c) (by simp)
    obtain ⟨q', hwt⟩ := lift_walk_of_edges_subset w q fun e he ↦ hE e (by simp [he])
    exact ⟨.cons hacH q', by rw [Walk.weight_cons, Walk.weight_cons, hwt]⟩

omit [DecidableRel G.Adj] in
private lemma exists_witness_path_of_spanner
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} {H : SimpleGraph V}
    (hH : G.IsWeightedMultSpanner w α H) {u v : V} (hrG : G.Reachable u v) :
    ∃ P ∈ pbPaths G w α u v, ∀ e ∈ P, e ∈ H.edgeSet := by
  obtain ⟨hrH, hdistH⟩ := hH.2 u v hrG
  obtain ⟨pH, hpH_wt⟩ :=
    exists_isPath_weight_eq_weightedDist H (fun _ _ hadj ↦ hw.nonneg (hH.le hadj)) hrH
  let pG : G.Walk u v := pH.val.map (Hom.ofLE hH.le)
  have hpG_path : pG.IsPath :=
    Walk.IsPath.mk' (by rw [Walk.support_map]; simp [pH.2.support_nodup])
  have hpG_wt : pG.weight w ≤ α * G.weightedDist w u v :=
    (map_walk_weight hH.le w pH.val).trans_le (hpH_wt.le.trans hdistH)
  refine ⟨pG.edges.toFinset, (mem_pbPaths_iff G w α u v _).mpr ⟨⟨pG, hpG_path⟩, hpG_wt, rfl⟩,
    fun e he ↦ ?_⟩
  rw [List.mem_toFinset, Walk.edges_map, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  simp [pH.val.edges_subset_edgeSet he']

omit [DecidableEq V] in
private lemma pbObjective_indicator_eq_totalEdgeWeight (H : SimpleGraph V)
    {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) (hHG : H ≤ G) :
    pbObjective G w hw (fun e ↦ by classical exact if e ∈ H.edgeSet then 1 else 0) =
      H.totalEdgeWeight (Sym2.lift ⟨w, hw⟩) := by
  classical
  rw [pbObjective_def, totalEdgeWeight_eq_sum]
  have hsub : H.edgeFinset ⊆ G.edgeFinset := fun e he ↦
    mem_edgeFinset.mpr (edgeSet_mono hHG (mem_edgeFinset.mp he))
  have hite :
      (∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e * (if e ∈ H.edgeSet then (1 : ℝ) else 0)) =
        ∑ e ∈ G.edgeFinset, if e ∈ H.edgeFinset then Sym2.lift ⟨w, hw⟩ e else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ H.edgeSet
    · simp [he, mem_edgeFinset.mpr he]
    · have he' : e ∉ H.edgeFinset := fun h ↦ he (mem_edgeFinset.mp h)
      simp [he, he']
  rw [hite, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h ↦ hsub h

/-- **Heuristic spanner initialization**: any weighted multiplicative `α`-spanner `H'` yields
singleton RMP path sets `P' k = \{Q_k\} \subseteq \mathcal{P}_k` (`k \in K`) and an integral RMP
solution `(x, y)` whose objective value equals `H'.totalEdgeWeight`. -/
theorem heuristicInit_feasible_and_upperBound
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} {K : Finset (Sym2 V)}
    {H' : SimpleGraph V} (hH' : G.IsWeightedMultSpanner w α H')
    (hreach : ∀ k ∈ K, G.Reachable k.out.1 k.out.2) :
    ∃ (P' : Sym2 V → Finset (Finset (Sym2 V))) (x : Sym2 V → ℝ)
      (y : Sym2 V → Finset (Sym2 V) → ℝ),
      (∀ k ∈ K, (P' k).card = 1 ∧ P' k ⊆ pbPairPaths G w α k) ∧
      IsRMPIntegralFeasible G w α K P' x y ∧
      pbObjective G w hw.symm x = H'.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩) := by
  classical
  have hchoose : ∀ k : Sym2 V, ∃ P : Finset (Sym2 V),
      (k ∈ K → P ∈ pbPairPaths G w α k ∧ ∀ e ∈ P, e ∈ H'.edgeSet) := fun k ↦ by
    by_cases hk : k ∈ K
    · obtain ⟨P, hP, hPH'⟩ := exists_witness_path_of_spanner G hw hH' (hreach k hk)
      exact ⟨P, fun _ ↦ ⟨hP, hPH'⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hk⟩
  let Q : Sym2 V → Finset (Sym2 V) := fun k ↦ Classical.choose (hchoose k)
  let P' : Sym2 V → Finset (Finset (Sym2 V)) := fun k ↦ if k ∈ K then {Q k} else ∅
  let x : Sym2 V → ℝ := fun e ↦ if e ∈ H'.edgeSet then 1 else 0
  let y : Sym2 V → Finset (Sym2 V) → ℝ := fun k P ↦ if P ∈ P' k then 1 else 0
  have hcard_sub : ∀ k ∈ K, (P' k).card = 1 ∧ P' k ⊆ pbPairPaths G w α k := fun k hk ↦ by
    have hP'_eq : P' k = {Q k} := by simp [P', hk]
    rw [hP'_eq]
    exact ⟨Finset.card_singleton _,
      Finset.singleton_subset_iff.mpr ((Classical.choose_spec (hchoose k)) hk).1⟩
  refine ⟨P', x, y, hcard_sub, ⟨⟨fun k hk ↦ (hcard_sub k hk).2, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro e _; dsimp only [x]; split_ifs <;> norm_num
  · intro k _ P hP; simp [y, hP]
  · intro k hk; have hP'_eq : P' k = {Q k} := by simp [P', hk]
    rw [hP'_eq, Finset.sum_singleton]; simp [y, hP'_eq]
  · intro k hk e _
    have hP'_eq : P' k = {Q k} := by simp [P', hk]
    have hQH' := ((Classical.choose_spec (hchoose k)) hk).2
    rw [hP'_eq]
    by_cases he : e ∈ Q k
    · have hx1 : x e = 1 := by simp [x, hQH' e he]
      have hfilt : ({Q k} : Finset (Finset (Sym2 V))).filter (fun P ↦ e ∈ P) = {Q k} := by
        ext P; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ he⟩⟩
      rw [hfilt, Finset.sum_singleton, hx1]; simp [y, hP'_eq]
    · have hfilt : ({Q k} : Finset (Finset (Sym2 V))).filter (fun P ↦ e ∈ P) = ∅ := by
        ext P; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and]; rintro rfl; exact he
      rw [hfilt, Finset.sum_empty]; dsimp only [x]; split_ifs <;> norm_num
  · intro e _; dsimp only [x]; split_ifs <;> simp
  · intro k _ P hP; simp [y, hP]
  · exact pbObjective_indicator_eq_totalEdgeWeight G H' hw.symm hH'.le

/-- Every weighted multiplicative `α`-spanner `H` of `G` induces an integral feasible solution
`(x, y)` of `(PB)` with identical objective value, provided all terminal pairs in `K` are
`G`-reachable. -/
theorem exists_isPBIntegralFeasible_of_isWeightedMultSpanner
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} {K : Finset (Sym2 V)}
    {H : SimpleGraph V} (hH : G.IsWeightedMultSpanner w α H)
    (hreach : ∀ k ∈ K, G.Reachable k.out.1 k.out.2) :
    ∃ (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ),
      IsPBIntegralFeasible G w α K x y ∧
      pbObjective G w hw.symm x = H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩) := by
  classical
  obtain ⟨P', x, y, _, hrmp, hobj⟩ := heuristicInit_feasible_and_upperBound G hw hH hreach
  refine ⟨x, fun k P ↦ if P ∈ P' k then y k P else 0,
    ⟨isPBFractionalFeasible_extendRMPY G hrmp.1, hrmp.2.1, fun k hk P _ ↦ ?_⟩, hobj⟩
  dsimp only; split_ifs with hP
  · exact hrmp.2.2 k hk P hP
  · exact Or.inl rfl

/-- Conversely, every integral feasible solution `(x, y)` of `(PB)` induces the subgraph
`H = SimpleGraph.fromEdgeSet {e ∈ G.edgeFinset | x e = 1}` of `G`, which is a weighted
multiplicative `α`-spanner of `G` with `totalEdgeWeight` equal to `pbObjective`. -/
theorem isWeightedMultSpanner_of_isPBIntegralFeasible
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} {K : Finset (Sym2 V)}
    (hα : 1 ≤ α) (hEK : adjTerminalPairs G ⊆ K)
    {x : Sym2 V → ℝ} {y : Sym2 V → Finset (Sym2 V) → ℝ}
    (hfeas : IsPBIntegralFeasible G w α K x y) :
    let H : SimpleGraph V := SimpleGraph.fromEdgeSet ({e ∈ G.edgeFinset | x e = 1} : Set (Sym2 V))
    H ≤ G ∧ G.IsWeightedMultSpanner w α H ∧
      H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩) = pbObjective G w hw.symm x := by
  classical
  dsimp only
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet ({e ∈ G.edgeFinset | x e = 1} : Set (Sym2 V))
  have hHG : H ≤ G := fun _ _ hab ↦ by rw [fromEdgeSet_adj] at hab; exact mem_edgeFinset.mp hab.1.1
  have hH_span : G.IsWeightedMultSpanner w α H := by
    refine isWeightedMultSpanner_of_terminalPairs G hα (fun _ _ h ↦ hw.nonneg h) hEK hHG
      fun u v huvK _ ↦ ?_
    have hsum1 : 1 ≤ ∑ P ∈ pbPairPaths G w α s(u, v), y s(u, v) P := hfeas.1.2.2.1 s(u, v) huvK
    rw [pbPairPaths_mk G hw.symm α u v] at hsum1
    have hex : ∃ P ∈ pbPaths G w α u v, y s(u, v) P ≠ 0 := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ P ∈ pbPaths G w α u v, y s(u, v) P = 0 := Finset.sum_eq_zero hnone
      linarith
    obtain ⟨P, hP_mem, hy_ne⟩ := hex
    have hy1 : y s(u, v) P = 1 :=
      (hfeas.2.2 s(u, v) huvK P ((pbPairPaths_mk G hw.symm α u v).symm ▸ hP_mem)).resolve_left hy_ne
    have hP_edges : ∀ e ∈ P, e ∈ H.edgeSet := by
      intro e heP
      have heG : e ∈ G.edgeFinset := pbPaths_subset_edgeFinset G hP_mem heP
      have hle_x := hfeas.1.2.2.2 s(u, v) huvK e heG
      rw [pbPairPaths_mk G hw.symm α u v] at hle_x
      have hsingle : y s(u, v) P ≤
          ∑ Q ∈ (pbPaths G w α u v).filter (fun Q ↦ e ∈ Q), y s(u, v) Q := by
        refine Finset.single_le_sum (fun Q hQ ↦ ?_) (Finset.mem_filter.mpr ⟨hP_mem, heP⟩)
        exact (hfeas.1.2.1 s(u, v) huvK Q
          ((pbPairPaths_mk G hw.symm α u v).symm ▸ (Finset.mem_filter.mp hQ).1)).1
      have hx1 : x e = 1 := le_antisymm (hfeas.1.1 e heG).2 (by linarith)
      rw [edgeSet_fromEdgeSet]
      exact ⟨⟨heG, hx1⟩, G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp heG)⟩
    obtain ⟨p, hp_wt, rfl⟩ := (mem_pbPaths_iff G w α u v P).mp hP_mem
    obtain ⟨pH, hpH_wt⟩ := lift_walk_of_edges_subset w p.val
      fun e he ↦ hP_edges e (List.mem_toFinset.mpr he)
    exact ⟨⟨pH⟩, (weightedDist_le_weight (fun _ _ hadj ↦ hw.nonneg (hHG hadj)) pH).trans
      (hpH_wt.le.trans hp_wt)⟩
  refine ⟨hHG, hH_span, ?_⟩
  rw [totalEdgeWeight_eq_sum, pbObjective_def]
  have hH_fin : H.edgeFinset = G.edgeFinset.filter (fun e ↦ x e = 1) := by
    ext e; simp only [H, mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_filter,
      Set.mem_sep_iff]
    exact ⟨fun ⟨h1, _⟩ ↦ h1, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, G.not_isDiag_of_mem_edgeSet h1⟩⟩
  rw [hH_fin, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e heG ↦ ?_
  rcases hfeas.2.1 e heG with h | h <;> simp [h]

/-- Exact equivalence between achievable objective values of integral `(PB)` solutions and total
edge weights of weighted multiplicative `α`-spanners. -/
theorem exists_isPBIntegralFeasible_iff_isWeightedMultSpanner
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} {K : Finset (Sym2 V)}
    (hα : 1 ≤ α) (hEK : adjTerminalPairs G ⊆ K)
    (hreach : ∀ k ∈ K, G.Reachable k.out.1 k.out.2) (c : ℝ) :
    (∃ (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ),
        IsPBIntegralFeasible G w α K x y ∧ pbObjective G w hw.symm x = c) ↔
      (∃ H : SimpleGraph V, G.IsWeightedMultSpanner w α H ∧
        H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩) = c) := by
  constructor
  · rintro ⟨x, y, hfeas, rfl⟩
    obtain ⟨_, hspan, hobj⟩ := isWeightedMultSpanner_of_isPBIntegralFeasible G hw hα hEK hfeas
    exact ⟨_, hspan, hobj⟩
  · rintro ⟨H, hspan, rfl⟩
    exact exists_isPBIntegralFeasible_of_isWeightedMultSpanner G hw hspan hreach

/-- On a preconnected finite graph with `1 ≤ α` and positive symmetric edge weights, the optimal
integer objective value of `(PB)` with adjacent terminal pairs `K = E` equals that with all
terminal pairs `K = \binom{V}{2}`. -/
theorem pb_adjTerminalPairs_eq_allTerminalPairs
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} (hα : 1 ≤ α)
    (hG : G.Preconnected) :
    sInf {c : ℝ | ∃ (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ),
      IsPBIntegralFeasible G w α (adjTerminalPairs G) x y ∧ pbObjective G w hw.symm x = c} =
    sInf {c : ℝ | ∃ (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ),
      IsPBIntegralFeasible G w α (allTerminalPairs V) x y ∧ pbObjective G w hw.symm x = c} := by
  congr 1; ext c
  exact (exists_isPBIntegralFeasible_iff_isWeightedMultSpanner G hw hα Finset.Subset.rfl
      (fun _ hk ↦ reachable_of_mem_adjTerminalPairs G hk) c).trans
    (exists_isPBIntegralFeasible_iff_isWeightedMultSpanner G hw hα
      (adjTerminalPairs_subset_allTerminalPairs G) (fun k _ ↦ hG k.out.1 k.out.2) c).symm

/-- For any minimum-weight `α`-spanner `H` of a finite graph `G` with `1 ≤ α` and positive
symmetric edge weights, the optimal integer objective value of `(PB)` over `adjTerminalPairs G`
(and hence over `allTerminalPairs V` when `G.Preconnected`) equals `H.totalEdgeWeight`. -/
theorem pb_opt_eq_totalEdgeWeight_of_isMinWeightSpanner
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} (hα : 1 ≤ α)
    {H : SimpleGraph V} (hH : G.IsMinWeightSpanner w hw.symm α H) :
    sInf {c : ℝ | ∃ (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ),
      IsPBIntegralFeasible G w α (adjTerminalPairs G) x y ∧ pbObjective G w hw.symm x = c} =
    H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩) := by
  have hequiv := exists_isPBIntegralFeasible_iff_isWeightedMultSpanner G hw hα Finset.Subset.rfl
    (fun _ hk ↦ reachable_of_mem_adjTerminalPairs G hk)
  have hmem : H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩) ∈
      {c : ℝ | ∃ (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ),
        IsPBIntegralFeasible G w α (adjTerminalPairs G) x y ∧ pbObjective G w hw.symm x = c} :=
    (hequiv (H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩))).mpr
      ⟨H, hH.isWeightedMultSpanner, rfl⟩
  have hle : ∀ c ∈ {c : ℝ | ∃ (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ),
      IsPBIntegralFeasible G w α (adjTerminalPairs G) x y ∧ pbObjective G w hw.symm x = c},
      H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩) ≤ c := by
    rintro c hc; obtain ⟨H', hH', rfl⟩ := (hequiv c).mp hc; exact hH.le_totalEdgeWeight hH'
  exact le_antisymm
    (csInf_le ⟨H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩), hle⟩ hmem) (le_csInf ⟨_, hmem⟩ hle)

/-- Equivalence between `[0, 1]` box bounds and nonnegative bounds `x_e \geq 0, y_{k,P} \geq 0` in
the LP relaxation of `(PB)`: clamping `x'_e = \min(x_e, 1)` and normalizing
`y'_{k,P} = y_{k,P} / \sum_{Q \in \mathcal{P}_k} y_{k,Q}` yields a feasible fractional solution
with non-increasing objective value. -/
theorem exists_isPBFractionalFeasible_of_unbounded
    {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x)
    (hw_nonneg : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b)
    {α : ℝ} {K : Finset (Sym2 V)}
    {x : Sym2 V → ℝ} {y : Sym2 V → Finset (Sym2 V) → ℝ}
    (hx0 : ∀ e ∈ G.edgeFinset, 0 ≤ x e)
    (hy0 : ∀ k ∈ K, ∀ P ∈ pbPairPaths G w α k, 0 ≤ y k P)
    (hy1 : ∀ k ∈ K, 1 ≤ ∑ P ∈ pbPairPaths G w α k, y k P)
    (hxy : ∀ k ∈ K, ∀ e ∈ G.edgeFinset,
      (∑ P ∈ (pbPairPaths G w α k).filter (fun P ↦ e ∈ P), y k P) ≤ x e) :
    let x' : Sym2 V → ℝ := fun e ↦ min (x e) 1
    let y' : Sym2 V → Finset (Sym2 V) → ℝ :=
      fun k P ↦ y k P / (∑ Q ∈ pbPairPaths G w α k, y k Q)
    IsPBFractionalFeasible G w α K x' y' ∧
      pbObjective G w hw x' ≤ pbObjective G w hw x := by
  dsimp only
  let S : Sym2 V → ℝ := fun k ↦ ∑ Q ∈ pbPairPaths G w α k, y k Q
  let x' : Sym2 V → ℝ := fun e ↦ min (x e) 1
  let y' : Sym2 V → Finset (Sym2 V) → ℝ := fun k P ↦ y k P / S k
  refine ⟨⟨fun e he ↦ ⟨le_min (hx0 e he) zero_le_one, min_le_right (x e) 1⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro k hk P hP
    have hS_pos : 0 < S k := lt_of_lt_of_le zero_lt_one (hy1 k hk)
    exact ⟨div_nonneg (hy0 k hk P hP) hS_pos.le,
      (div_le_one hS_pos).mpr (Finset.single_le_sum (fun Q hQ ↦ hy0 k hk Q hQ) hP)⟩
  · intro k hk
    have hS_pos : 0 < S k := lt_of_lt_of_le zero_lt_one (hy1 k hk)
    dsimp only [y']; simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    rw [div_self hS_pos.ne']
  · intro k hk e he
    have hS_ge : 1 ≤ S k := hy1 k hk
    have hS_pos : 0 < S k := lt_of_lt_of_le zero_lt_one hS_ge
    let F : Finset (Finset (Sym2 V)) := (pbPairPaths G w α k).filter (fun P ↦ e ∈ P)
    have hF_nonneg : 0 ≤ ∑ P ∈ F, y k P :=
      Finset.sum_nonneg fun P hP ↦ hy0 k hk P (Finset.mem_filter.mp hP).1
    have hF_le_S : ∑ P ∈ F, y k P ≤ S k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ ↦ hy0 k hk P hP
    dsimp only [y', x']; simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    exact le_min ((div_le_self hF_nonneg hS_ge).trans (hxy k hk e he))
      ((div_le_one hS_pos).mpr hF_le_S)
  · rw [pbObjective_def, pbObjective_def]
    refine Finset.sum_le_sum fun e he ↦ ?_
    have hw_e : 0 ≤ Sym2.lift ⟨w, hw⟩ e := by
      induction e using Sym2.ind with
      | _ a b => rw [mem_edgeFinset, mem_edgeSet] at he; exact hw_nonneg he
    exact mul_le_mul_of_nonneg_left (min_le_left (x e) 1) hw_e

/-- Dual feasibility for the LP relaxation of `(PB)`. -/
def IsPBDualFeasible (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (α : ℝ)
    (K : Finset (Sym2 V)) (σ : Sym2 V → ℝ) (π : Sym2 V → Sym2 V → ℝ) : Prop :=
  (∀ k ∈ K, 0 ≤ σ k) ∧ (∀ k ∈ K, ∀ e ∈ G.edgeFinset, 0 ≤ π k e) ∧
  (∀ e ∈ G.edgeFinset, (∑ k ∈ K, π k e) ≤ Sym2.lift ⟨w, hw⟩ e) ∧
  (∀ k ∈ K, ∀ P ∈ pbPairPaths G w α k, σ k ≤ ∑ e ∈ P, π k e)

/-- Definitional expansion of `IsPBDualFeasible`. -/
lemma isPBDualFeasible_def (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (α : ℝ)
    (K : Finset (Sym2 V)) (σ : Sym2 V → ℝ) (π : Sym2 V → Sym2 V → ℝ) :
    IsPBDualFeasible G w hw α K σ π = ((∀ k ∈ K, 0 ≤ σ k) ∧
      (∀ k ∈ K, ∀ e ∈ G.edgeFinset, 0 ≤ π k e) ∧
      (∀ e ∈ G.edgeFinset, (∑ k ∈ K, π k e) ≤ Sym2.lift ⟨w, hw⟩ e) ∧
      (∀ k ∈ K, ∀ P ∈ pbPairPaths G w α k, σ k ≤ ∑ e ∈ P, π k e)) := rfl

/-- Logical characterization of `IsPBDualFeasible`. -/
lemma isPBDualFeasible_iff (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (α : ℝ)
    (K : Finset (Sym2 V)) (σ : Sym2 V → ℝ) (π : Sym2 V → Sym2 V → ℝ) :
    IsPBDualFeasible G w hw α K σ π ↔ (∀ k ∈ K, 0 ≤ σ k) ∧
      (∀ k ∈ K, ∀ e ∈ G.edgeFinset, 0 ≤ π k e) ∧
      (∀ e ∈ G.edgeFinset, (∑ k ∈ K, π k e) ≤ Sym2.lift ⟨w, hw⟩ e) ∧
      (∀ k ∈ K, ∀ P ∈ pbPairPaths G w α k, σ k ≤ ∑ e ∈ P, π k e) := Iff.rfl

/-- **Weak LP duality** for the path-based formulation `(PB)`. -/
theorem pb_weak_duality
    {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) {α : ℝ} {K : Finset (Sym2 V)}
    {x : Sym2 V → ℝ} {y : Sym2 V → Finset (Sym2 V) → ℝ}
    {σ : Sym2 V → ℝ} {π : Sym2 V → Sym2 V → ℝ}
    (hprimal : IsPBFractionalFeasible G w α K x y)
    (hdual : IsPBDualFeasible G w hw α K σ π) :
    pbDualObjective K σ ≤ pbObjective G w hw x := by
  classical
  rcases hprimal with ⟨hx, hy, hy1, hxy⟩
  rcases hdual with ⟨hσ, hπ, hπw, hdualP⟩
  have hstep1 :
      pbDualObjective K σ ≤
        ∑ k ∈ K, ∑ P ∈ pbPairPaths G w α k, (∑ e ∈ P, π k e) * y k P := by
    rw [pbDualObjective_def]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    calc σ k = σ k * 1 := (mul_one _).symm
      _ ≤ σ k * ∑ P ∈ pbPairPaths G w α k, y k P :=
          mul_le_mul_of_nonneg_left (hy1 k hk) (hσ k hk)
      _ = ∑ P ∈ pbPairPaths G w α k, σ k * y k P := Finset.mul_sum _ _ _
      _ ≤ ∑ P ∈ pbPairPaths G w α k, (∑ e ∈ P, π k e) * y k P :=
          Finset.sum_le_sum fun P hP ↦
            mul_le_mul_of_nonneg_right (hdualP k hk P hP) (hy k hk P hP).1
  have hstep2 :
      ∀ k ∈ K,
        (∑ P ∈ pbPairPaths G w α k, (∑ e ∈ P, π k e) * y k P) =
          ∑ e ∈ G.edgeFinset,
            π k e * (∑ P ∈ (pbPairPaths G w α k).filter (fun P ↦ e ∈ P), y k P) := by
    intro k _
    have hinner :
        ∀ P ∈ pbPairPaths G w α k,
          (∑ e ∈ P, π k e) * y k P =
            ∑ e ∈ G.edgeFinset, if e ∈ P then π k e * y k P else 0 := by
      intro P hP
      rw [Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e; rw [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨pbPairPaths_subset_edgeFinset G hP h, h⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.mul_sum, ← Finset.sum_filter]
  have hstep3 :
      (∑ k ∈ K, ∑ P ∈ pbPairPaths G w α k, (∑ e ∈ P, π k e) * y k P) ≤
        ∑ k ∈ K, ∑ e ∈ G.edgeFinset, π k e * x e :=
    Finset.sum_le_sum fun k hk ↦ (hstep2 k hk).symm ▸
      Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (hxy k hk e he) (hπ k hk e he)
  have hstep4 : (∑ k ∈ K, ∑ e ∈ G.edgeFinset, π k e * x e) ≤ pbObjective G w hw x := by
    rw [Finset.sum_comm, pbObjective_def]
    refine Finset.sum_le_sum fun e he ↦ ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hπw e he) (hx e he).1
  exact hstep1.trans (hstep3.trans hstep4)

/-- **Column generation stopping criterion**: if `(x, y)` is primal feasible for the RMP on `P'`,
`(\sigma, \pi)` is dual feasible for the RMP on `P'` with equal objective value, and every
full-model path `P \in \mathcal{P}_k` has nonnegative reduced cost, then `(\sigma, \pi)` is
dual feasible for the full LP and the zero-extension of `(x, y)` is globally optimal for the full
LP relaxation of `(PB)`. -/
theorem isPBFractionalOptimal_of_rmp
    {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) {α : ℝ} {K : Finset (Sym2 V)}
    {P' : Sym2 V → Finset (Finset (Sym2 V))}
    {x : Sym2 V → ℝ} {y : Sym2 V → Finset (Sym2 V) → ℝ}
    {σ : Sym2 V → ℝ} {π : Sym2 V → Sym2 V → ℝ}
    (hprimal : IsRMPPrimalFeasible G w α K P' x y)
    (hdual : IsRMPDualFeasible G w hw K P' σ π)
    (heq : pbObjective G w hw x = pbDualObjective K σ)
    (hrc : ∀ k ∈ K, ∀ P ∈ pbPairPaths G w α k, 0 ≤ reducedCost π σ k P) :
    IsPBDualFeasible G w hw α K σ π ∧
    IsPBFractionalFeasible G w α K x (fun k P ↦ if P ∈ P' k then y k P else 0) ∧
    (∀ x' y', IsPBFractionalFeasible G w α K x' y' →
      pbObjective G w hw x ≤ pbObjective G w hw x') := by
  have hdual_full : IsPBDualFeasible G w hw α K σ π :=
    ⟨hdual.1, hdual.2.1, hdual.2.2.1, fun k hk P hP ↦
      (zero_le_reducedCost_iff π σ k P).mp (hrc k hk P hP)⟩
  refine ⟨hdual_full, isPBFractionalFeasible_extendRMPY G hprimal, fun x' y' hx'y' ↦ ?_⟩
  rw [heq]; exact pb_weak_duality G hw hx'y' hdual_full

/-- **Branch-and-bound zero-edge pruning**: when an edge `e_0` is fixed to `0` at a B&B node
and its dual cost `\pi'^k_{e_0}` is set to `\sigma_k` (keeping `\pi^k_e \geq 0` on all other
edges), every path `P \subseteq E` containing `e_0` has nonnegative reduced cost. -/
theorem pb_branch_zero_edge_pruning
    (π π' : Sym2 V → Sym2 V → ℝ) (σ : Sym2 V → ℝ) (k e₀ : Sym2 V)
    (hπ : ∀ e ∈ G.edgeFinset, 0 ≤ π k e)
    (hπ' : ∀ e ∈ G.edgeFinset, π' k e = if e = e₀ then σ k else π k e)
    {P : Finset (Sym2 V)} (hP : P ⊆ G.edgeFinset) (he₀P : e₀ ∈ P) :
    0 ≤ reducedCost π' σ k P := by
  rw [zero_le_reducedCost_iff, ← Finset.add_sum_erase P (fun e ↦ π' k e) he₀P,
    hπ' e₀ (hP he₀P)]
  simp only [↓reduceIte]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun e he ↦ ?_)
  obtain ⟨hne, heP⟩ := Finset.mem_erase.mp he
  rw [hπ' e (hP heP)]
  split_ifs with h
  · exact absurd h hne
  · exact hπ e (hP heP)

end WithGraph

end PathBasedILPAndRMP

/-! ### Section 3 variable fixing and `μ`-CSP pricing speedups -/

section PricingAndFixing

/-- **Mandatory variable fixing**: if `pbPairPaths G w α k = \{P\}` is a singleton for some
`k \in K`, then every fractional feasible solution `(x, y)` of `(PB)` satisfies `y_{k,P} = 1`
and `x_e = 1` for every edge `e \in P \cap E`. -/
theorem pb_mandatory_var_fixing
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {w : V → V → ℝ} {α : ℝ} {K : Finset (Sym2 V)}
    {x : Sym2 V → ℝ} {y : Sym2 V → Finset (Sym2 V) → ℝ}
    (hfeas : IsPBFractionalFeasible G w α K x y)
    {k : Sym2 V} (hk : k ∈ K) {P : Finset (Sym2 V)}
    (huniq : pbPairPaths G w α k = {P}) :
    y k P = 1 ∧ ∀ e ∈ P, e ∈ G.edgeFinset → x e = 1 := by
  have hP_mem : P ∈ pbPairPaths G w α k := huniq ▸ Finset.mem_singleton_self P
  have hy_eq : y k P = 1 := le_antisymm (hfeas.2.1 k hk P hP_mem).2
    (by have hsum := hfeas.2.2.1 k hk; rwa [huniq, Finset.sum_singleton] at hsum)
  refine ⟨hy_eq, fun e heP heG ↦ ?_⟩
  have hxy := hfeas.2.2.2 k hk e heG
  have hfilt : (pbPairPaths G w α k).filter (fun Q ↦ e ∈ Q) = {P} := by
    rw [huniq]
    ext Q; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ heP⟩⟩
  rw [hfilt, Finset.sum_singleton, hy_eq] at hxy
  exact le_antisymm (hfeas.1 e heG).2 hxy

/-- Componentwise dominance `(c_1, w_1) \leq (c_2, w_2)` on bicriteria `(cost, weight)` labels
used in `μ`-BiA`^*`. -/
def dominatesLabel (c₁ w₁ c₂ w₂ : ℝ) : Prop := c₁ ≤ c₂ ∧ w₁ ≤ w₂

/-- Definitional expansion of `dominatesLabel`. -/
lemma dominatesLabel_def (c₁ w₁ c₂ w₂ : ℝ) :
    dominatesLabel c₁ w₁ c₂ w₂ = (c₁ ≤ c₂ ∧ w₁ ≤ w₂) := rfl

/-- Logical characterization of `dominatesLabel`. -/
@[simp, grind =]
lemma dominatesLabel_iff (c₁ w₁ c₂ w₂ : ℝ) :
    dominatesLabel c₁ w₁ c₂ w₂ ↔ c₁ ≤ c₂ ∧ w₁ ≤ w₂ := Iff.rfl

/-- Membership in the Pareto front of stretch-feasible paths for terminal pair `k`: `P \in
\mathcal{P}_k` is non-dominated in `(cost, weight)` among all paths `Q \in \mathcal{P}_k`. -/
def inParetoFront (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (α : ℝ)
    (π : Sym2 V → Sym2 V → ℝ) (k : Sym2 V) (P : Finset (Sym2 V)) : Prop :=
  P ∈ pbPairPaths G w α k ∧ ∀ Q ∈ pbPairPaths G w α k,
    dominatesLabel (∑ e ∈ Q, π k e) (∑ e ∈ Q, Sym2.lift ⟨w, hw⟩ e)
      (∑ e ∈ P, π k e) (∑ e ∈ P, Sym2.lift ⟨w, hw⟩ e) →
    (∑ e ∈ Q, π k e) = (∑ e ∈ P, π k e) ∧
      (∑ e ∈ Q, Sym2.lift ⟨w, hw⟩ e) = (∑ e ∈ P, Sym2.lift ⟨w, hw⟩ e)

/-- Definitional expansion of `inParetoFront`. -/
lemma inParetoFront_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (α : ℝ)
    (π : Sym2 V → Sym2 V → ℝ) (k : Sym2 V) (P : Finset (Sym2 V)) :
    inParetoFront G w hw α π k P = (P ∈ pbPairPaths G w α k ∧ ∀ Q ∈ pbPairPaths G w α k,
      dominatesLabel (∑ e ∈ Q, π k e) (∑ e ∈ Q, Sym2.lift ⟨w, hw⟩ e)
        (∑ e ∈ P, π k e) (∑ e ∈ P, Sym2.lift ⟨w, hw⟩ e) →
      (∑ e ∈ Q, π k e) = (∑ e ∈ P, π k e) ∧
        (∑ e ∈ Q, Sym2.lift ⟨w, hw⟩ e) = (∑ e ∈ P, Sym2.lift ⟨w, hw⟩ e)) := rfl

/-- Logical characterization of `inParetoFront`. -/
lemma inParetoFront_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (α : ℝ)
    (π : Sym2 V → Sym2 V → ℝ) (k : Sym2 V) (P : Finset (Sym2 V)) :
    inParetoFront G w hw α π k P ↔ P ∈ pbPairPaths G w α k ∧ ∀ Q ∈ pbPairPaths G w α k,
      dominatesLabel (∑ e ∈ Q, π k e) (∑ e ∈ Q, Sym2.lift ⟨w, hw⟩ e)
        (∑ e ∈ P, π k e) (∑ e ∈ P, Sym2.lift ⟨w, hw⟩ e) →
      (∑ e ∈ Q, π k e) = (∑ e ∈ P, π k e) ∧
        (∑ e ∈ Q, Sym2.lift ⟨w, hw⟩ e) = (∑ e ∈ P, Sym2.lift ⟨w, hw⟩ e) := Iff.rfl

/-- **Pareto-front pricing completeness**: for every stretch-feasible path `P \in \mathcal{P}_k`,
there exists a Pareto-optimal path `Q_opt` in the Pareto front for `k` whose reduced cost is at
most `reducedCost \pi \sigma k P`. -/
theorem exists_inParetoFront_le_reducedCost (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) (α : ℝ)
    (π : Sym2 V → Sym2 V → ℝ) (σ : Sym2 V → ℝ) (k : Sym2 V)
    {P : Finset (Sym2 V)} (hP : P ∈ pbPairPaths G w α k) :
    ∃ Q, inParetoFront G w hw α π k Q ∧ reducedCost π σ k Q ≤ reducedCost π σ k P := by
  classical
  let c : Finset (Sym2 V) → ℝ := fun Q ↦ ∑ e ∈ Q, π k e
  let wt : Finset (Sym2 V) → ℝ := fun Q ↦ ∑ e ∈ Q, Sym2.lift ⟨w, hw⟩ e
  let S₁ : Finset (Finset (Sym2 V)) := (pbPairPaths G w α k).filter (fun Q ↦ c Q ≤ c P)
  obtain ⟨Q₁, hQ₁_mem, hQ₁_min⟩ :=
    Finset.exists_min_image S₁ c ⟨P, Finset.mem_filter.mpr ⟨hP, le_rfl⟩⟩
  let S₂ : Finset (Finset (Sym2 V)) := S₁.filter (fun Q ↦ c Q = c Q₁)
  obtain ⟨Q_opt, hQ_mem, hQ_min⟩ :=
    Finset.exists_min_image S₂ wt ⟨Q₁, Finset.mem_filter.mpr ⟨hQ₁_mem, rfl⟩⟩
  obtain ⟨hQ_S₁, hQ_c⟩ := Finset.mem_filter.mp hQ_mem
  obtain ⟨hQ_pb, hQ_leP⟩ := Finset.mem_filter.mp hQ_S₁
  refine ⟨Q_opt, ⟨hQ_pb, fun Q hQ ⟨hcQ, hwtQ⟩ ↦ ?_⟩, sub_le_sub_right hQ_leP (σ k)⟩
  have hQ_S₁' : Q ∈ S₁ := Finset.mem_filter.mpr ⟨hQ, hcQ.trans hQ_leP⟩
  have hc_eq : c Q = c Q_opt := le_antisymm hcQ (hQ_c ▸ hQ₁_min Q hQ_S₁')
  exact ⟨hc_eq, le_antisymm hwtQ (hQ_min Q (Finset.mem_filter.mpr ⟨hQ_S₁', hc_eq.trans hQ_c⟩))⟩

/-- **Soundness of `μ`-CSP pricing call pruning**: if no path in `\mathcal{P}_k` had negative
reduced cost under stored dual values `(\pi, \sigma)`, and for the new dual values `(\pi', \sigma')`
we have `\sigma'_k \leq \sigma_k` and `\pi^k_e \leq \pi'^k_e` on all `e \in E`, then no path in
`\mathcal{P}_k` has negative reduced cost under `(\pi', \sigma')`. -/
theorem muCSP_pruning_sound
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {w : V → V → ℝ} {α : ℝ} {k : Sym2 V}
    (π π' : Sym2 V → Sym2 V → ℝ) (σ σ' : Sym2 V → ℝ)
    (hrc : ∀ P ∈ pbPairPaths G w α k, 0 ≤ reducedCost π σ k P)
    (hσ : σ' k ≤ σ k)
    (hπ : ∀ e ∈ G.edgeFinset, π k e ≤ π' k e) :
    ∀ P ∈ pbPairPaths G w α k, 0 ≤ reducedCost π' σ' k P := by
  intro P hP
  have hsub := pbPairPaths_subset_edgeFinset G hP
  have hsum : ∑ e ∈ P, π k e ≤ ∑ e ∈ P, π' k e := Finset.sum_le_sum fun e he ↦ hπ e (hsub he)
  have hP_rc := hrc P hP
  rw [reducedCost_def] at hP_rc ⊢
  linarith

/-- **`1`-SP initialization**: when `1 ≤ α` and all pairs in `K` are `G`-reachable, initializing
each `P' k` with a single shortest `u`–`v`-path in `G` yields a feasible singleton RMP
configuration and integral solution. -/
theorem kSP1Init_feasible
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} (hα : 1 ≤ α)
    {K : Finset (Sym2 V)} (hreach : ∀ k ∈ K, G.Reachable k.out.1 k.out.2) :
    ∃ (P' : Sym2 V → Finset (Finset (Sym2 V))) (x : Sym2 V → ℝ)
      (y : Sym2 V → Finset (Sym2 V) → ℝ),
      (∀ k ∈ K, (P' k).card = 1 ∧ P' k ⊆ pbPairPaths G w α k) ∧
      IsRMPIntegralFeasible G w α K P' x y ∧
      pbObjective G w hw.symm x = G.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩) :=
  heuristicInit_feasible_and_upperBound G hw
    (isWeightedMultSpanner_self G hα (fun _ _ h ↦ hw.nonneg h)) hreach

/-- **Lazy constraint addition in RMP**: if an edge `e` does not appear in any path `P ∈ P' k`,
the coupling constraint `\sum_{P ∈ P' k : e ∈ P} y_{k,P} ≤ x_e` holds automatically from
`0 ≤ x_e`. -/
lemma rmp_unused_edge_constraint_redundant [DecidableEq V]
    {P' : Sym2 V → Finset (Finset (Sym2 V))} {x : Sym2 V → ℝ}
    {y : Sym2 V → Finset (Sym2 V) → ℝ} {k e : Sym2 V}
    (hx : 0 ≤ x e) (hnone : ∀ P ∈ P' k, e ∉ P) :
    (∑ P ∈ (P' k).filter (fun P ↦ e ∈ P), y k P) ≤ x e := by
  have hfilt : (P' k).filter (fun P ↦ e ∈ P) = ∅ :=
    Finset.filter_eq_empty_iff.mpr hnone
  rw [hfilt, Finset.sum_empty]
  exact hx

/-- **Branch-and-bound zero-edge fixing (primal consequence)**: in any fractional `(PB)`
solution `(x, y)` with `x e₀ = 0`, every path `P ∈ pbPairPaths G w α k` containing `e₀`
satisfies `y k P = 0`. -/
theorem pb_branch_zero_edge_forces_path_zero
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {w : V → V → ℝ} {α : ℝ} {K : Finset (Sym2 V)}
    {x : Sym2 V → ℝ} {y : Sym2 V → Finset (Sym2 V) → ℝ}
    (hfeas : IsPBFractionalFeasible G w α K x y)
    {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeFinset) (hx₀ : x e₀ = 0)
    {k : Sym2 V} (hk : k ∈ K) {P : Finset (Sym2 V)}
    (hP : P ∈ pbPairPaths G w α k) (he₀P : e₀ ∈ P) :
    y k P = 0 := by
  have hnonneg : 0 ≤ y k P := (hfeas.2.1 k hk P hP).1
  have hsingle : y k P ≤
      ∑ Q ∈ (pbPairPaths G w α k).filter (fun Q ↦ e₀ ∈ Q), y k Q := by
    refine Finset.single_le_sum (fun Q hQ ↦ ?_) (Finset.mem_filter.mpr ⟨hP, he₀P⟩)
    exact (hfeas.2.1 k hk Q (Finset.mem_filter.mp hQ).1).1
  have hle_x := hfeas.2.2.2 k hk e₀ he₀
  linarith

/-- **Metrication invariance of `(PB)`**: for positive symmetric edge weights and `1 ≤ α`,
removing non-metric edges (`G.metricize w`) preserves the exact set of achievable integral `(PB)`
objective values (and hence the optimal integer objective value). -/
theorem pb_opt_metricize_eq
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {w : V → V → ℝ} [DecidableRel (G.metricize w).Adj]
    (hw : G.IsPosEdgeWeight w) {α : ℝ} (hα : 1 ≤ α) :
    sInf {c : ℝ | ∃ (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ),
      IsPBIntegralFeasible (G.metricize w) w α (adjTerminalPairs (G.metricize w)) x y ∧
        pbObjective (G.metricize w) w hw.symm x = c} =
    sInf {c : ℝ | ∃ (x : Sym2 V → ℝ) (y : Sym2 V → Finset (Sym2 V) → ℝ),
      IsPBIntegralFeasible G w α (adjTerminalPairs G) x y ∧
        pbObjective G w hw.symm x = c} := by
  have hwM : (G.metricize w).IsPosEdgeWeight w :=
    ⟨fun _ _ h ↦ hw.pos (G.metricize_le w h), hw.symm⟩
  obtain ⟨H₀, hH₀⟩ := exists_isMinWeightSpanner G hw.symm (fun _ _ h ↦ hw.nonneg h) hα
  have hH₀M : (G.metricize w).IsMinWeightSpanner w hw.symm α H₀ :=
    (isMinWeightSpanner_metricize_iff hw hα).mpr hH₀
  rw [pb_opt_eq_totalEdgeWeight_of_isMinWeightSpanner (G.metricize w) hwM hα hH₀M,
    pb_opt_eq_totalEdgeWeight_of_isMinWeightSpanner G hw hα hH₀]

end PricingAndFixing

end Papers.arxiv_2406_19164
