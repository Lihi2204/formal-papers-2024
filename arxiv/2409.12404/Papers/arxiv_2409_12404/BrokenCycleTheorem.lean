module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, "Polynomials counting group
   colorings in graphs", arXiv:2409.12404, https://arxiv.org/abs/2409.12404, DOI:
   https://doi.org/10.1016/j.ejc.2026.104348. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12404.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.List.Sort
import Mathlib.Order.RelClasses
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Ring

/-!
# Generalized Whitney's Broken Cycle Theorem for Cycle-Assigning Polynomials

This module formalizes Section 4 (`\label{Sec3}`) of `arXiv:2409.12404` under standard Lean
axioms, developing broken $\alpha$-compatible cycles, the oriented theta-graph compatibility
lemma, the no-broken-circuit edge-addition lemma, Fu's direct partition-involution proof of the
Generalized Whitney's Broken Cycle Theorem (including order-independence of the unsigned
coefficients), the evaluation at $-1$, and Whitney's classical Broken Cycle Theorem for chromatic
polynomials.

## Main declarations

* `Papers.arxiv_2409_12404.IsAlphaCompatibleCycle`,
  `Papers.arxiv_2409_12404.IsBrokenAlphaCycle`,
  `Papers.arxiv_2409_12404.IsNBCAlphaSpanning`,
  `Papers.arxiv_2409_12404.nbcAlphaCount`,
  `Papers.arxiv_2409_12404.nbcAlphaTotalCount`,
  `Papers.arxiv_2409_12404.unsignedCoeff`: broken $\alpha$-compatible cycles, NBC spanning
  subgraphs (proved to be forests), NBC counts, and order-independent unsigned coefficients.
* `Papers.arxiv_2409_12404.ThetaGraph`,
  `Papers.arxiv_2409_12404.ThetaGraph.inducedAssigning_cycle₁_eq_zero`: oriented theta-graph
  three-path decomposition and compatibility propagation across its three cycles.
* `Papers.arxiv_2409_12404.isAlphaCompatibleSubgraph_addEdge_of_brokenCycle`: adding the missing
  maximal edge of a broken $\alpha$-compatible cycle preserves $\alpha$-compatibility.
* `Papers.arxiv_2409_12404.cycleAssigningPoly_eq_sum_nbcAlphaCount`,
  `Papers.arxiv_2409_12404.unsignedCoeff_eq_nbcAlphaCount`: Generalized Whitney's Broken Cycle
  Theorem and independence of `nbcAlphaCount` from the edge ordering.
* `Papers.arxiv_2409_12404.eval_neg_one_cycleAssigningPoly`: alternating evaluation
  $(-1)^{|V(G)|} P(G, \alpha; -1) = \text{nbcAlphaTotalCount } G\,\alpha$.
* `Papers.arxiv_2409_12404.IsProperColoring`,
  `Papers.arxiv_2409_12404.properColoringCount`,
  `Papers.arxiv_2409_12404.properColoringCount_eq_eval_cycleAssigningPoly_zero`,
  `Papers.arxiv_2409_12404.cycleAssigningPoly_zero_eq_sum_nbcCount`: specialization to
  $\alpha = 0$ and Whitney's classical Broken Cycle Theorem.

## Source correspondence

Source file: `Manuscript.tex` (`arXiv:2409.12404`):

* Definition 4.1 (lines 718--725): `IsAlphaCompatibleCycle`, `IsBrokenAlphaCycle`,
  `IsNBCAlphaSpanning`, `nbcAlphaCount`, `nbcAlphaTotalCount`, `IsNBCAlphaSpanning.isForest`.
* Theorem 4.2 (Generalized Whitney's Broken Cycle Theorem, lines 727--742, 828--856):
  `unsignedCoeff`, `cycleAssigningPoly_eq_sum_nbcAlphaCount`, `unsignedCoeff_eq_nbcAlphaCount`,
  `nbcAlphaCount_eq_of_linearOrder`, `cycleAssigningPoly_eq_sum_unsignedCoeff`.
* Lemma 4.3 and Figure 1 (lines 745--826): `ThetaGraph`,
  `ThetaGraph.inducedAssigning_cycle₁_eq_zero`,
  `isAlphaCompatibleSubgraph_addEdge_of_brokenCycle_of_isAdmissibleFor`,
  `isAlphaCompatibleSubgraph_addEdge_of_brokenCycle`.
* Corollary 4.4 (lines 859--861): `eval_neg_one_cycleAssigningPoly`.
* Theorem 4.5 (Whitney's Broken Cycle Theorem, lines 863--866): `IsProperColoring`,
  `properColoringCount`, `properColoringCount_eq_eval_cycleAssigningPoly_zero`,
  `cycleAssigningPoly_eq_cycleAssigningPoly_zero_of_isAlphaCompatible`,
  `cycleAssigningPoly_zero_eq_sum_nbcCount`, `properColoringCount_eq_sum_nbcCount`.
-/

public section

namespace Papers.arxiv_2409_12404

open Graph Set Polynomial Matroid
open scoped Graph BigOperators Matroid

universe u v

/-! ### Broken Compatible Cycles and NBC Spanning Subgraphs -/

section BrokenCycles

variable {V : Type u} {E : Type v} {G H B : Graph V E}

/-- A cycle subgraph `C` of `G` is `α`-compatible if `α C = 0`. -/
def IsAlphaCompatibleCycle (G : Graph V E) (α : Assigning G) (C : CycleSubgraph G) : Prop :=
  α C = 0

lemma isAlphaCompatibleCycle_def (G : Graph V E) (α : Assigning G) (C : CycleSubgraph G) :
    IsAlphaCompatibleCycle G α C ↔ α C = 0 := by rfl

@[simp, grind =] lemma isAlphaCompatibleCycle_iff (G : Graph V E) (α : Assigning G)
    (C : CycleSubgraph G) : IsAlphaCompatibleCycle G α C ↔ α C = 0 := by rfl

/-- Given a linear order on `E`, a subgraph `B` of `G` is a broken `α`-compatible cycle if `B` is
obtained from an `α`-compatible cycle `C` of `G` by deleting its greatest edge `e_C`. -/
def IsBrokenAlphaCycle (G : Graph V E) [LinearOrder E] (α : Assigning G) (B : Graph V E) : Prop :=
  ∃ (C : CycleSubgraph G) (e_C : E), α C = 0 ∧ IsGreatest E(C.1) e_C ∧ B = C.1.deleteEdges {e_C}

lemma isBrokenAlphaCycle_def (G : Graph V E) [LinearOrder E] (α : Assigning G) (B : Graph V E) :
    IsBrokenAlphaCycle G α B ↔
      ∃ (C : CycleSubgraph G) (e_C : E),
        α C = 0 ∧ IsGreatest E(C.1) e_C ∧ B = C.1.deleteEdges {e_C} := by rfl

@[simp, grind =] lemma isBrokenAlphaCycle_iff (G : Graph V E) [LinearOrder E] (α : Assigning G)
    (B : Graph V E) :
    IsBrokenAlphaCycle G α B ↔
      ∃ (C : CycleSubgraph G) (e_C : E),
        α C = 0 ∧ IsGreatest E(C.1) e_C ∧ B = C.1.deleteEdges {e_C} := by rfl

lemma IsBrokenAlphaCycle.le [LinearOrder E] {α : Assigning G}
    (hB : IsBrokenAlphaCycle G α B) : B ≤ G := by
  obtain ⟨C, _, _, _, rfl⟩ := hB
  exact deleteEdges_le.trans C.2.le

lemma IsBrokenAlphaCycle.finite_edgeSet [LinearOrder E] {α : Assigning G}
    (hB : IsBrokenAlphaCycle G α B) : E(B).Finite := by
  obtain ⟨C, _, _, _, rfl⟩ := hB
  exact C.2.finite_edgeSet.sdiff

private noncomputable def maxCycleEdge [LinearOrder E] (C : CycleSubgraph G) : E :=
  C.2.finite_edgeSet.toFinset.max' (C.2.finite_edgeSet.toFinset_nonempty.mpr C.2.edgeSet_nonempty)

private lemma maxCycleEdge_isGreatest [LinearOrder E] (C : CycleSubgraph G) :
    IsGreatest E(C.1) (maxCycleEdge C) := by
  have hne := C.2.finite_edgeSet.toFinset_nonempty.mpr C.2.edgeSet_nonempty
  simpa [maxCycleEdge, C.2.finite_edgeSet.coe_toFinset] using
    Finset.isGreatest_max' C.2.finite_edgeSet.toFinset hne

private lemma isBrokenAlphaCycle_iff_exists_maxCycleEdge [LinearOrder E] (α : Assigning G)
    (B : Graph V E) :
    IsBrokenAlphaCycle G α B ↔
      ∃ C : CycleSubgraph G, α C = 0 ∧ B = C.1.deleteEdges {maxCycleEdge C} := by
  constructor
  · rintro ⟨C, e_C, hα, hmax, rfl⟩
    exact ⟨C, hα, by rw [hmax.unique (maxCycleEdge_isGreatest C)]⟩
  · rintro ⟨C, hα, rfl⟩
    exact ⟨C, maxCycleEdge C, hα, maxCycleEdge_isGreatest C, rfl⟩

/-- A subgraph `H` of `G` is an NBC `α`-compatible spanning subgraph if `H` is an `α`-compatible
spanning subgraph of `G` and contains no broken `α`-compatible cycle `B ≤ H`. -/
def IsNBCAlphaSpanning (G : Graph V E) [LinearOrder E] (α : Assigning G) (H : Graph V E) : Prop :=
  IsAlphaCompatibleSpanning G α H ∧ ∀ B : Graph V E, IsBrokenAlphaCycle G α B → ¬ B ≤ H

lemma isNBCAlphaSpanning_def (G : Graph V E) [LinearOrder E] (α : Assigning G) (H : Graph V E) :
    IsNBCAlphaSpanning G α H ↔
      IsAlphaCompatibleSpanning G α H ∧ ∀ B : Graph V E, IsBrokenAlphaCycle G α B → ¬ B ≤ H := by
  rfl

@[simp, grind =] lemma isNBCAlphaSpanning_iff (G : Graph V E) [LinearOrder E] (α : Assigning G)
    (H : Graph V E) :
    IsNBCAlphaSpanning G α H ↔
      IsAlphaCompatibleSpanning G α H ∧ ∀ B : Graph V E, IsBrokenAlphaCycle G α B → ¬ B ≤ H := by
  rfl

lemma IsNBCAlphaSpanning.isAlphaCompatibleSpanning [LinearOrder E] {α : Assigning G}
    (hH : IsNBCAlphaSpanning G α H) : IsAlphaCompatibleSpanning G α H :=
  (isNBCAlphaSpanning_def G α H).mp hH |>.1

lemma IsNBCAlphaSpanning.isSpanningSubgraph [LinearOrder E] {α : Assigning G}
    (hH : IsNBCAlphaSpanning G α H) : H ≤s G :=
  (isAlphaCompatibleSpanning_iff.mp hH.isAlphaCompatibleSpanning).1

lemma IsNBCAlphaSpanning.le [LinearOrder E] {α : Assigning G}
    (hH : IsNBCAlphaSpanning G α H) : H ≤ G :=
  hH.isSpanningSubgraph.le

private lemma cycleSubgraph_of_walk_isCycle {u : V} (hu : u ∈ V(G)) {p : G.Walk u u}
    (hp : p.IsCycle) :
    ∃ C : CycleSubgraph G, E(C.1) = {e | e ∈ p.edges} ∧
      V(C.1) = {v ∈ V(G) | ∃ e ∈ p.edges, G.Inc e v} := by
  have hCirc : G.cycleMatroid.IsCircuit {e | e ∈ p.edges} :=
    G.cycleMatroid_isCircuit_iff.mpr ⟨u, hu, p, hp, rfl⟩
  let C : CycleSubgraph G := (cycleSubgraphCircuitEquiv G).symm ⟨_, hCirc⟩
  have hE : E(C.1) = {e | e ∈ p.edges} := cycleSubgraphCircuitEquiv_symm_apply G ⟨_, hCirc⟩
  exact ⟨C, hE, by rw [C.2.vertexSet_eq_inc, hE]; rfl⟩

/-- Every NBC `α`-compatible spanning subgraph of `G` contains no cycles, hence is a forest. -/
theorem IsNBCAlphaSpanning.isForest [LinearOrder E] {α : Assigning G}
    (hH : IsNBCAlphaSpanning G α H) : H.IsForest := by
  rw [isForest_def]
  intro u p hp
  have hHG : H ≤ G := hH.le
  let q : G.Walk u u := p.mapLe hHG
  have hq : q.IsCycle := (Walk.isCycle_mapLe hHG p).mpr hp
  have hpos : 0 < q.length :=
    Nat.pos_of_ne_zero fun hz ↦ hq.not_nil (Walk.length_eq_zero_iff.mp hz)
  have hu : u ∈ V(G) := q.support_subset_vertexSet_of_pos hpos u q.start_mem_support
  obtain ⟨C, hCE, hCV⟩ := cycleSubgraph_of_walk_isCycle hu hq
  have hCH : C.1 ≤ H := by
    refine (Compatible.of_le_le C.2.le hHG).le_iff.mpr ⟨?_, ?_⟩
    · intro v hv
      rw [hCV] at hv
      rcases hv with ⟨_, e, heq, hinc⟩
      rw [Walk.edges_mapLe_eq_edges] at heq
      exact ((hHG.inc_congr (p.edges_subset_edgeSet heq)).mpr hinc).vertex_mem
    · intro e heC
      rw [hCE, Walk.edges_mapLe_eq_edges] at heC
      exact p.edges_subset_edgeSet heC
  have hαC : α C = 0 := (isAlphaCompatibleSpanning_iff.mp hH.isAlphaCompatibleSpanning).2 C hCH
  let e_C := maxCycleEdge C
  have hB : IsBrokenAlphaCycle G α (C.1.deleteEdges {e_C}) :=
    ⟨C, e_C, hαC, maxCycleEdge_isGreatest C, rfl⟩
  exact ((isNBCAlphaSpanning_def G α H).mp hH).2 _ hB (deleteEdges_le.trans hCH)

lemma IsNBCAlphaSpanning.ncard_edgeSet_add_componentCount [Finite V(G)] [LinearOrder E]
    {α : Assigning G} (hH : IsNBCAlphaSpanning G α H) :
    E(H).ncard + H.componentCount = V(G).ncard := by
  have hspan := hH.isSpanningSubgraph
  have _ : Finite V(H) := hspan.vertexSet_eq.symm ▸ ‹Finite V(G)›
  rw [← hspan.vertexSet_eq]
  exact hH.isForest.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount.symm

lemma IsNBCAlphaSpanning.ncard_edgeSet_le_graphRank [Finite V(G)] [LinearOrder E]
    {α : Assigning G} (hH : IsNBCAlphaSpanning G α H) : E(H).ncard ≤ graphRank G := by
  have h1 := hH.ncard_edgeSet_add_componentCount
  have h2 := componentCount_le_of_isSpanningSubgraph hH.isSpanningSubgraph
  rw [graphRank_def]; omega

lemma IsNBCAlphaSpanning.componentCount_eq [Finite V(G)] [LinearOrder E] {α : Assigning G}
    (hH : IsNBCAlphaSpanning G α H) : H.componentCount = V(G).ncard - E(H).ncard := by
  have h1 := hH.ncard_edgeSet_add_componentCount; omega

/-- Number of NBC `α`-compatible spanning subgraphs of `G` with exactly `i` edges. -/
noncomputable def nbcAlphaCount (G : Graph V E) [LinearOrder E] (α : Assigning G) (i : ℕ) : ℕ :=
  {H : Graph V E | IsNBCAlphaSpanning G α H ∧ E(H).ncard = i}.ncard

lemma nbcAlphaCount_def (G : Graph V E) [LinearOrder E] (α : Assigning G) (i : ℕ) :
    nbcAlphaCount G α i = {H : Graph V E | IsNBCAlphaSpanning G α H ∧ E(H).ncard = i}.ncard := by
  rfl

/-- Total number of NBC `α`-compatible spanning subgraphs of `G`. -/
noncomputable def nbcAlphaTotalCount (G : Graph V E) [LinearOrder E] (α : Assigning G) : ℕ :=
  {H : Graph V E | IsNBCAlphaSpanning G α H}.ncard

lemma nbcAlphaTotalCount_def (G : Graph V E) [LinearOrder E] (α : Assigning G) :
    nbcAlphaTotalCount G α = {H : Graph V E | IsNBCAlphaSpanning G α H}.ncard := by rfl

private lemma ncard_filter_spanning_eq (α : Assigning G) (P : Graph V E → Prop)
    [Fintype {H : Graph V E // IsAlphaCompatibleSpanning G α H}]
    [DecidablePred fun H : {H : Graph V E // IsAlphaCompatibleSpanning G α H} ↦ P H.1]
    (hP : ∀ H, P H → IsAlphaCompatibleSpanning G α H) :
    {H : Graph V E | P H}.ncard =
      (Finset.univ.filter (fun H : {H : Graph V E // IsAlphaCompatibleSpanning G α H} ↦
        P H.1)).card := by
  have heqv : {H : Graph V E | P H} ≃
      Finset.univ.filter (fun H : {H : Graph V E // IsAlphaCompatibleSpanning G α H} ↦
        P H.1) :=
    { toFun := fun H ↦ ⟨⟨H.1, hP H.1 H.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.2⟩⟩
      invFun := fun H ↦ ⟨H.1.1, (Finset.mem_filter.mp H.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma nbcAlphaCount_eq_card_filter [LinearOrder E] (α : Assigning G) (i : ℕ)
    [Fintype {H : Graph V E // IsAlphaCompatibleSpanning G α H}]
    [DecidablePred fun H : {H : Graph V E // IsAlphaCompatibleSpanning G α H} ↦
      IsNBCAlphaSpanning G α H.1 ∧ E(H.1).ncard = i] :
    nbcAlphaCount G α i =
      (Finset.univ.filter (fun H : {H : Graph V E // IsAlphaCompatibleSpanning G α H} ↦
        IsNBCAlphaSpanning G α H.1 ∧ E(H.1).ncard = i)).card := by
  rw [nbcAlphaCount_def]
  exact ncard_filter_spanning_eq α _ fun _ h ↦ h.1.isAlphaCompatibleSpanning

lemma nbcAlphaTotalCount_eq_sum_nbcAlphaCount (G : Graph V E) [Finite V(G)] [Finite E(G)]
    [LinearOrder E] (α : Assigning G) :
    nbcAlphaTotalCount G α = ∑ i ∈ Finset.range (graphRank G + 1), nbcAlphaCount G α i := by
  classical
  have _ : Fintype {H : Graph V E // IsAlphaCompatibleSpanning G α H} := Fintype.ofFinite _
  let S_nbc : Finset {H : Graph V E // IsAlphaCompatibleSpanning G α H} :=
    Finset.univ.filter (fun H ↦ IsNBCAlphaSpanning G α H.1)
  have htot : nbcAlphaTotalCount G α = S_nbc.card := by
    rw [nbcAlphaTotalCount_def]
    exact ncard_filter_spanning_eq α _ fun _ h ↦ h.isAlphaCompatibleSpanning
  have hcnt : ∀ i : ℕ, nbcAlphaCount G α i =
      (S_nbc.filter (fun H ↦ E(H.1).ncard = i)).card := fun i ↦ by
    rw [nbcAlphaCount_eq_card_filter α i]
    refine congrArg Finset.card ?_
    ext H; simp [S_nbc, and_assoc]
  rw [htot]
  simp_rw [hcnt]
  rw [← Finset.card_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun H hHi hHj ↦
    hij ((Finset.mem_filter.mp hHi).2.symm.trans (Finset.mem_filter.mp hHj).2)]
  refine congrArg Finset.card (Finset.ext fun H ↦ ?_)
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, S_nbc]
  exact ⟨fun h ↦ ⟨E(H.1).ncard, Nat.lt_succ_of_le h.2.ncard_edgeSet_le_graphRank, h, rfl⟩,
    fun ⟨_, _, h, _⟩ ↦ h⟩

/-- Unsigned coefficient `w_i(G, α) = (-1)^i * coeff_{k^{|V(G)|-i}} P(G, α; k)` of
`cycleAssigningPoly G α`, defined independently of any edge ordering on `E`. -/
noncomputable def unsignedCoeff (G : Graph V E) (α : Assigning G) (i : ℕ) : ℕ :=
  Int.toNat ((-1 : ℤ) ^ i * (cycleAssigningPoly G α).coeff (V(G).ncard - i))

lemma unsignedCoeff_def (G : Graph V E) (α : Assigning G) (i : ℕ) :
    unsignedCoeff G α i =
      Int.toNat ((-1 : ℤ) ^ i * (cycleAssigningPoly G α).coeff (V(G).ncard - i)) := by
  rfl

end BrokenCycles

/-! ### Oriented Theta-Graph Lemma (Figure 1) -/

section ThetaGraphLemma

variable {V : Type u} {E : Type v}

private noncomputable def walkStepSign (G : Graph V E) (D : G.Orientation) (e : E) (x z : V)
    (he : e ∈ E(G)) : ℤ := by
  classical
  exact if (D.tail ⟨e, he⟩).1 = x ∧ (D.head ⟨e, he⟩).1 = z then 1 else -1

private noncomputable def walkChain (G : Graph V E) (D : G.Orientation) :
    {x y : V} → G.Walk x y → E(G) → ℤ
  | _, _, .nil => 0
  | x, _, .cons (y := z) e h p =>
      (fun f ↦ by
        classical
        exact if f = ⟨e, h.edge_mem⟩ then walkStepSign G D e x z h.edge_mem else 0) +
        walkChain G D p

private lemma walkChain_apply_of_notMem {G : Graph V E} (D : G.Orientation) {x y : V}
    (p : G.Walk x y) {f : E(G)} (hf : f.1 ∉ p.edges) : walkChain G D p f = 0 := by
  induction p with
  | nil => rfl
  | @cons x z y e h r ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hf
    have hne : f ≠ ⟨e, h.edge_mem⟩ := fun hfe ↦ hf.1 (congrArg Subtype.val hfe)
    simp [walkChain, hne, ih hf.2]

private lemma walkChain_mem_signs_of_isTrail {G : Graph V E} (D : G.Orientation) {x y : V}
    {p : G.Walk x y} (hp : p.IsTrail) {f : E(G)} (hf : f.1 ∈ p.edges) :
    walkChain G D p f = 1 ∨ walkChain G D p f = -1 := by
  classical
  induction p with
  | nil => simp at hf
  | @cons x z y e h r ih =>
    have hnodup_ed : (e :: r.edges).Nodup := Walk.edges_cons e h r ▸ (Walk.isTrail_def _).mp hp
    have hnodup := List.nodup_cons.mp hnodup_ed
    rw [Walk.edges_cons] at hf
    rcases List.mem_cons.mp hf with hfe | hfr
    · have hf_eq : f = ⟨e, h.edge_mem⟩ := Subtype.ext hfe
      subst hf_eq
      have hr0 : walkChain G D r ⟨e, h.edge_mem⟩ = 0 := walkChain_apply_of_notMem D r hnodup.1
      have hval : walkChain G D (.cons e h r) ⟨e, h.edge_mem⟩ =
          walkStepSign G D e x z h.edge_mem := by
        simp [walkChain, hr0]
      rw [hval]; simp only [walkStepSign]; split_ifs <;> simp
    · have hne : f ≠ ⟨e, h.edge_mem⟩ := fun hfe ↦ hnodup.1 (by simpa [hfe] using hfr)
      have hval : walkChain G D (.cons e h r) f = walkChain G D r f := by simp [walkChain, hne]
      rw [hval]; exact ih ((Walk.isTrail_def r).mpr hnodup.2) hfr

private lemma hasFiniteSupport_walkChain {G : Graph V E} (D : G.Orientation) {x y : V}
    (p : G.Walk x y) : Function.HasFiniteSupport (walkChain G D p) := by
  classical
  refine (p.edges.toFinset.finite_toSet.preimage Subtype.val_injective.injOn).subset fun f hf ↦ ?_
  simp only [mem_preimage, Finset.mem_coe, List.mem_toFinset]
  exact by_contra fun hnot ↦ hf (walkChain_apply_of_notMem D p hnot)

private lemma walkChain_append {G : Graph V E} (D : G.Orientation) {x y z : V}
    (p : G.Walk x y) (q : G.Walk y z) :
    walkChain G D (p.append q) = walkChain G D p + walkChain G D q := by
  induction p with
  | nil => simp [walkChain]
  | @cons a b c e h r ih =>
    rw [Walk.cons_append, walkChain, walkChain, ih, add_assoc]

private lemma walkStepSign_symm_of_ne {G : Graph V E} (D : G.Orientation) {e : E} {x y : V}
    (h : G.IsLink e x y) (hne : x ≠ y) :
    walkStepSign G D e y x h.edge_mem = - walkStepSign G D e x y h.edge_mem := by
  classical
  simp only [walkStepSign]
  rcases (D.isLink ⟨e, h.edge_mem⟩).eq_and_eq_or_eq_and_eq h with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
    simp [ht, hh, hne, hne.symm]

private lemma walkChain_reverse_of_isPath {G : Graph V E} (D : G.Orientation) {x y : V}
    {p : G.Walk x y} (hp : p.IsPath) : walkChain G D p.reverse = - walkChain G D p := by
  induction p with
  | nil => simp [walkChain]
  | @cons a b c e h r ih =>
    have hnotLoop : a ≠ b := fun hab ↦ by
      have hl : G.IsLoopAt e a := isLink_self_iff.mp (hab ▸ h)
      exact hp.not_isLoopAt_of_mem_edges (by simp) a hl
    rw [Walk.reverse_cons, walkChain_append, ih ((Walk.isPath_cons e h r).mp hp).1]
    have htoWalk : walkChain G D h.symm.toWalk =
        - walkChain G D (.cons e h (.nil : G.Walk b b)) := by
      funext f; classical
      rw [IsLink.toWalk_eq_cons]
      simp only [walkChain, Pi.add_apply, Pi.zero_apply, add_zero, Pi.neg_apply]
      split_ifs <;> [exact walkStepSign_symm_of_ne D h hnotLoop; rfl]
    rw [htoWalk]; funext f; simp only [walkChain, Pi.add_apply, Pi.neg_apply, add_zero]; ring

private lemma sum_incidenceEntry_mul_walkChain [DecidableEq V] {G : Graph V E} (D : G.Orientation)
    {x y : V} (p : G.Walk x y) (v : V(G)) :
    (∑ᶠ f : E(G), incidenceEntry G D v f * walkChain G D p f) =
      (if v.1 = y then 1 else 0) - (if v.1 = x then 1 else 0) := by
  classical
  induction p with
  | nil => simp [walkChain]
  | @cons x z y e h r ih =>
    let e₀ : E(G) := ⟨e, h.edge_mem⟩
    let s : E(G) → ℤ := fun f ↦ if f = e₀ then walkStepSign G D e x z h.edge_mem else 0
    have hfs₁ : Function.HasFiniteSupport (fun f : E(G) ↦ incidenceEntry G D v f * s f) :=
      (finite_singleton e₀).subset fun f hf ↦ by_contra fun hne ↦
        hf (by simp [s, show f ≠ e₀ from by simpa using hne])
    have hfs₂ : Function.HasFiniteSupport
        (fun f : E(G) ↦ incidenceEntry G D v f * walkChain G D r f) :=
      (hasFiniteSupport_walkChain D r).subset fun f hf h0 ↦ hf (by simp [h0])
    have hwc : walkChain G D (.cons e h r) = s + walkChain G D r := by
      funext f; simp [walkChain, s, e₀]
    have hadd : (∑ᶠ f : E(G), incidenceEntry G D v f * walkChain G D (.cons e h r) f) =
        (∑ᶠ f : E(G), incidenceEntry G D v f * s f) +
          ∑ᶠ f : E(G), incidenceEntry G D v f * walkChain G D r f := by
      rw [hwc]; simp_rw [Pi.add_apply, mul_add]; exact finsum_add_distrib hfs₁ hfs₂
    have hsingle : (∑ᶠ f : E(G), incidenceEntry G D v f * s f) =
        incidenceEntry G D v e₀ * walkStepSign G D e x z h.edge_mem := by
      rw [finsum_eq_single _ e₀ fun f hne ↦ by simp [s, hne]]; simp [s]
    have hstep : incidenceEntry G D v e₀ * walkStepSign G D e x z h.edge_mem =
        (if v.1 = z then 1 else 0) - (if v.1 = x then 1 else 0) := by
      rw [incidenceEntry_def, walkStepSign]
      rcases (D.isLink e₀).eq_and_eq_or_eq_and_eq h with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · have ht' : D.tail e₀ = ⟨x, h.left_mem⟩ := Subtype.ext ht
        have hh' : D.head e₀ = ⟨z, h.right_mem⟩ := Subtype.ext hh
        simp only [e₀] at ht hh
        simp only [ht, hh, ht', hh', and_self, ↓reduceIte, mul_one, Subtype.ext_iff]
      · by_cases hsame : (D.tail e₀).1 = x ∧ (D.head e₀).1 = z
        · have hxz : x = z := hsame.1.symm.trans ht
          subst hxz
          simp only [show D.head e₀ = D.tail e₀ from Subtype.ext (hh.trans ht.symm), sub_self,
            zero_mul]
        · simp only [e₀] at ht hh
          have hns : ¬ (z = x ∧ x = z) := by rwa [ht, hh] at hsame
          have ht' : D.tail e₀ = ⟨z, h.right_mem⟩ := Subtype.ext ht
          have hh' : D.head e₀ = ⟨x, h.left_mem⟩ := Subtype.ext hh
          simp only [ht, hh, ht', hh', hns, ↓reduceIte, mul_neg, mul_one, neg_sub,
            Subtype.ext_iff]
    rw [hadd, hsingle, hstep, ih]; ring

private lemma walkChain_eq_or_eq_neg_cycleChain {G : Graph V E} (D : G.Orientation) {u : V}
    {p : G.Walk u u} (hp : p.IsCycle) (C : CycleSubgraph G) (hE : E(C.1) = {e | e ∈ p.edges}) :
    walkChain G D p = cycleChain G D C ∨ walkChain G D p = - cycleChain G D C := by
  classical
  refine eq_or_eq_neg_cycleChain D C (fun e ↦ ?_) (fun e he ↦ ?_) fun v ↦ ?_
  · rw [hE]
    refine ⟨fun hnot ↦ walkChain_apply_of_notMem D p hnot, fun h0 ↦ by_contra fun he_mem ↦ ?_⟩
    rw [mem_ofPred_eq, not_not] at he_mem
    rcases walkChain_mem_signs_of_isTrail D hp.isTrail he_mem with h1 | h1 <;>
      rw [h1] at h0 <;> exact absurd h0 (by decide)
  · rw [hE] at he; exact walkChain_mem_signs_of_isTrail D hp.isTrail he
  · rw [sum_incidenceEntry_mul_walkChain, sub_self]

/-- Oriented theta-graph decomposition of Figure 1 (`\label{Fg1}`): three internally disjoint and
edge-disjoint paths `path₁ : u → v`, `path₂ : v → u`, `path₃ : u → v` between distinct vertices
`u ≠ v` in `G`, forming three cycle subgraphs `C = path₁ ∪ path₂`, `C₁ = path₁ ∪ path₃.reverse`,
and `C₂ = path₂ ∪ path₃`. -/
@[ext]
structure ThetaGraph (G : Graph V E) (u v : V) where
  /-- The two branch vertices are distinct. -/
  ne : u ≠ v
  /-- First path `P₁` from `u` to `v`. -/
  path₁ : G.Walk u v
  /-- Second path `P₂` from `v` to `u`. -/
  path₂ : G.Walk v u
  /-- Third path `P₃` from `u` to `v`. -/
  path₃ : G.Walk u v
  /-- `path₁` is a simple path. -/
  isPath₁ : path₁.IsPath
  /-- `path₂` is a simple path. -/
  isPath₂ : path₂.IsPath
  /-- `path₃` is a simple path. -/
  isPath₃ : path₃.IsPath
  /-- `path₁` and `path₂.reverse` share no internal vertices. -/
  internallyDisjoint₁₂ : path₁.InternallyDisjoint path₂.reverse
  /-- `path₁` and `path₃` share no internal vertices. -/
  internallyDisjoint₁₃ : path₁.InternallyDisjoint path₃
  /-- `path₂.reverse` and `path₃` share no internal vertices. -/
  internallyDisjoint₂₃ : path₂.reverse.InternallyDisjoint path₃
  /-- `path₁` and `path₂` are edge-disjoint. -/
  edges_disjoint₁₂ : path₁.edges.Disjoint path₂.edges
  /-- `path₁` and `path₃` are edge-disjoint. -/
  edges_disjoint₁₃ : path₁.edges.Disjoint path₃.edges
  /-- `path₂` and `path₃` are edge-disjoint. -/
  edges_disjoint₂₃ : path₂.edges.Disjoint path₃.edges

namespace ThetaGraph

lemma length_path₁_pos {G : Graph V E} {u v : V} (T : ThetaGraph G u v) : 0 < T.path₁.length :=
  Nat.pos_of_ne_zero fun h0 ↦ T.ne (Walk.eq_of_length_eq_zero h0)

lemma u_mem {G : Graph V E} {u v : V} (T : ThetaGraph G u v) : u ∈ V(G) :=
  T.path₁.support_subset_vertexSet_of_pos T.length_path₁_pos u T.path₁.start_mem_support

lemma v_mem {G : Graph V E} {u v : V} (T : ThetaGraph G u v) : v ∈ V(G) :=
  T.path₁.support_subset_vertexSet_of_pos T.length_path₁_pos v T.path₁.end_mem_support

private lemma tail_disjoint_of_internallyDisjoint {G : Graph V E} {u v : V}
    {p : G.Walk u v} {q : G.Walk v u} (hp : p.IsPath) (hq : q.IsPath)
    (hid : p.InternallyDisjoint q.reverse) : p.support.tail.Disjoint q.support.tail := by
  rw [Walk.internallyDisjoint_def] at hid
  intro w hw_p hw_q
  have hw_p' : w ∈ p.support := List.mem_of_mem_tail hw_p
  have hw_q' : w ∈ q.reverse.support := by
    rw [Walk.support_reverse, List.mem_reverse]; exact List.mem_of_mem_tail hw_q
  rcases hid w hw_p' hw_q' with rfl | rfl
  · have hnodup : (w :: p.support.tail).Nodup := by
      rw [Walk.cons_tail_support]; exact hp.support_nodup
    exact (List.nodup_cons.mp hnodup).1 hw_p
  · have hnodup : (w :: q.support.tail).Nodup := by
      rw [Walk.cons_tail_support]; exact hq.support_nodup
    exact (List.nodup_cons.mp hnodup).1 hw_q

lemma isCycle_append₁₂ {G : Graph V E} {u v : V} (T : ThetaGraph G u v) :
    (T.path₁.append T.path₂).IsCycle :=
  T.isPath₁.isCycle_append T.isPath₂
    (tail_disjoint_of_internallyDisjoint T.isPath₁ T.isPath₂ T.internallyDisjoint₁₂)
    T.edges_disjoint₁₂ (Or.inl T.length_path₁_pos)

lemma isCycle_append₁₃ {G : Graph V E} {u v : V} (T : ThetaGraph G u v) :
    (T.path₁.append T.path₃.reverse).IsCycle := by
  refine T.isPath₁.isCycle_append ((Walk.isPath_reverse T.path₃).mpr T.isPath₃) ?_ ?_
    (Or.inl T.length_path₁_pos)
  · refine tail_disjoint_of_internallyDisjoint T.isPath₁
      ((Walk.isPath_reverse T.path₃).mpr T.isPath₃) ?_
    simpa [Walk.reverse_reverse] using T.internallyDisjoint₁₃
  · simpa [Walk.edges_reverse] using T.edges_disjoint₁₃

lemma isCycle_append₂₃ {G : Graph V E} {u v : V} (T : ThetaGraph G u v) :
    (T.path₂.append T.path₃).IsCycle := by
  refine T.isPath₂.isCycle_append T.isPath₃ ?_ T.edges_disjoint₂₃ ?_
  · refine tail_disjoint_of_internallyDisjoint T.isPath₂ T.isPath₃ ?_
    rw [Walk.internallyDisjoint_def]; intro w hw₂ hw₃
    have hw₂' : w ∈ T.path₂.reverse.support := by
      rw [Walk.support_reverse, List.mem_reverse]; exact hw₂
    have hw₃' : w ∈ T.path₃.support := by
      rw [Walk.support_reverse, List.mem_reverse] at hw₃; exact hw₃
    exact or_comm.mp ((Walk.internallyDisjoint_def.mp T.internallyDisjoint₂₃) w hw₂' hw₃')
  · right; exact Nat.pos_of_ne_zero fun h0 ↦ T.ne (Walk.eq_of_length_eq_zero h0)

/-- The cycle `C = P₁ ∪ P₂` of a theta-graph `T`. -/
noncomputable def cycle {G : Graph V E} {u v : V} (T : ThetaGraph G u v) : CycleSubgraph G :=
  (cycleSubgraphCircuitEquiv G).symm
    ⟨{e | e ∈ (T.path₁.append T.path₂).edges},
      G.cycleMatroid_isCircuit_iff.mpr
        ⟨u, T.u_mem, T.path₁.append T.path₂, T.isCycle_append₁₂, rfl⟩⟩

/-- The cycle `C₁ = P₁ ∪ P₃.reverse` of a theta-graph `T`. -/
noncomputable def cycle₁ {G : Graph V E} {u v : V} (T : ThetaGraph G u v) : CycleSubgraph G :=
  (cycleSubgraphCircuitEquiv G).symm
    ⟨{e | e ∈ (T.path₁.append T.path₃.reverse).edges},
      G.cycleMatroid_isCircuit_iff.mpr
        ⟨u, T.u_mem, T.path₁.append T.path₃.reverse, T.isCycle_append₁₃, rfl⟩⟩

/-- The cycle `C₂ = P₂ ∪ P₃` of a theta-graph `T`. -/
noncomputable def cycle₂ {G : Graph V E} {u v : V} (T : ThetaGraph G u v) : CycleSubgraph G :=
  (cycleSubgraphCircuitEquiv G).symm
    ⟨{e | e ∈ (T.path₂.append T.path₃).edges},
      G.cycleMatroid_isCircuit_iff.mpr
        ⟨v, T.v_mem, T.path₂.append T.path₃, T.isCycle_append₂₃, rfl⟩⟩

@[simp] lemma edgeSet_cycle {G : Graph V E} {u v : V} (T : ThetaGraph G u v) :
    E(T.cycle.1) = {e | e ∈ (T.path₁.append T.path₂).edges} :=
  cycleSubgraphCircuitEquiv_symm_apply G _

@[simp] lemma edgeSet_cycle₁ {G : Graph V E} {u v : V} (T : ThetaGraph G u v) :
    E(T.cycle₁.1) = {e | e ∈ (T.path₁.append T.path₃.reverse).edges} :=
  cycleSubgraphCircuitEquiv_symm_apply G _

@[simp] lemma edgeSet_cycle₂ {G : Graph V E} {u v : V} (T : ThetaGraph G u v) :
    E(T.cycle₂.1) = {e | e ∈ (T.path₂.append T.path₃).edges} :=
  cycleSubgraphCircuitEquiv_symm_apply G _

/-- **Figure 1 Chain Identity**: in an oriented theta-graph, signed primitive cycle chains of
`T.cycle₁`, `T.cycle`, and `T.cycle₂` satisfy `s₁ • η₁ = s • η - s₂ • η₂` for signs
`s₁, s, s₂ ∈ {1, -1}`. -/
theorem exists_signs_cycleChain {G : Graph V E} {u v : V} (T : ThetaGraph G u v)
    (D : G.Orientation) :
    ∃ s₁ s s₂ : ℤ, (s₁ = 1 ∨ s₁ = -1) ∧ (s = 1 ∨ s = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      s₁ • cycleChain G D T.cycle₁ =
        s • cycleChain G D T.cycle - s₂ • cycleChain G D T.cycle₂ := by
  have h12 := walkChain_eq_or_eq_neg_cycleChain D T.isCycle_append₁₂ T.cycle T.edgeSet_cycle
  have h13 := walkChain_eq_or_eq_neg_cycleChain D T.isCycle_append₁₃ T.cycle₁ T.edgeSet_cycle₁
  have h23 := walkChain_eq_or_eq_neg_cycleChain D T.isCycle_append₂₃ T.cycle₂ T.edgeSet_cycle₂
  have hid : walkChain G D (T.path₁.append T.path₃.reverse) =
      walkChain G D (T.path₁.append T.path₂) - walkChain G D (T.path₂.append T.path₃) := by
    rw [walkChain_append, walkChain_append, walkChain_append,
      walkChain_reverse_of_isPath D T.isPath₃]
    funext e; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  have hsgn : ∀ {w : E(G) → ℤ} {C : CycleSubgraph G},
      w = cycleChain G D C ∨ w = - cycleChain G D C →
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ s • cycleChain G D C = w := by
    rintro w C (rfl | rfl)
    · exact ⟨1, .inl rfl, one_smul _ _⟩
    · exact ⟨-1, .inr rfl, neg_one_smul _ _⟩
  obtain ⟨s₁, hs₁, h₁⟩ := hsgn h13
  obtain ⟨s, hs, h₀⟩ := hsgn h12
  obtain ⟨s₂, hs₂, h₂⟩ := hsgn h23
  exact ⟨s₁, s, s₂, hs₁, hs, hs₂, by rw [h₁, h₀, h₂, hid]⟩

/-- **Figure 1 Oriented Theta-Graph Lemma** (`\label{Fg1}`): for any `D : G.Orientation`,
Abelian group `A`, and `f : E(G) → A`, if `inducedAssigning G D f` vanishes on `T.cycle` and
`T.cycle₂`, then it also vanishes on `T.cycle₁`. -/
theorem inducedAssigning_cycle₁_eq_zero {G : Graph V E} {u v : V} (T : ThetaGraph G u v)
    {A : Type*} [AddCommGroup A] (D : G.Orientation) (f : E(G) → A)
    (hC : inducedAssigning G D f T.cycle = 0) (hC₂ : inducedAssigning G D f T.cycle₂ = 0) :
    inducedAssigning G D f T.cycle₁ = 0 := by
  obtain ⟨s₁, s, s₂, hs₁, hs, hs₂, heq⟩ := T.exists_signs_cycleChain D
  have hzero : ∀ (C : CycleSubgraph G) (k : ℤ),
      inducedAssigning G D f C = 0 → (k = 1 ∨ k = -1) →
        (∑ᶠ e : E(G), (k • cycleChain G D C) e • f e) = 0 := by
    intro C k hC0 hk
    rw [finsum_smul_eq_zero_iff_inducedAssigning_eq_zero]
    · exact hC0
    · rcases hk with rfl | rfl <;> [exact .inl (one_smul _ _); exact .inr (neg_one_smul _ _)]
  have hfs : Function.HasFiniteSupport (fun e : E(G) ↦ (s • cycleChain G D T.cycle) e • f e) :=
    (hasFiniteSupport_cycleChain G D T.cycle).subset fun e he h0 ↦ he (by simp [h0])
  have hfs₂ : Function.HasFiniteSupport
      (fun e : E(G) ↦ (s₂ • cycleChain G D T.cycle₂) e • f e) :=
    (hasFiniteSupport_cycleChain G D T.cycle₂).subset fun e he h0 ↦ he (by simp [h0])
  have hsum1 : (∑ᶠ e : E(G), (s₁ • cycleChain G D T.cycle₁) e • f e) = 0 := by
    rw [heq]
    have hpt :
        (fun e : E(G) ↦ (s • cycleChain G D T.cycle - s₂ • cycleChain G D T.cycle₂) e • f e) =
        (fun e : E(G) ↦ (s • cycleChain G D T.cycle) e • f e -
          (s₂ • cycleChain G D T.cycle₂) e • f e) := by funext e; simp [sub_smul]
    rw [hpt, finsum_sub_distrib hfs hfs₂, hzero T.cycle s hC hs, hzero T.cycle₂ s₂ hC₂ hs₂,
      sub_zero]
  rw [← finsum_smul_eq_zero_iff_inducedAssigning_eq_zero (η := s₁ • cycleChain G D T.cycle₁)]
  · exact hsum1
  · rcases hs₁ with rfl | rfl <;> [exact .inl (one_smul _ _); exact .inr (neg_one_smul _ _)]

/-- Non-vacuity witness for `ThetaGraph` on the three-edge multigraph `banana false true Set.univ`
over `Fin 3`. -/
theorem exists_thetaGraph_banana_fin_three :
    ∃ (G : Graph Bool (Fin 3)) (u v : Bool), Nonempty (ThetaGraph G u v) := by
  let G : Graph Bool (Fin 3) := Graph.banana false true Set.univ
  have h0 : G.IsLink 0 false true := by simp [G]
  have h1 : G.IsLink 1 true false := by simp [G]
  have h2 : G.IsLink 2 false true := by simp [G]
  refine ⟨G, false, true, ⟨{
    ne := Bool.false_ne_true
    path₁ := h0.toWalk
    path₂ := h1.toWalk
    path₃ := h2.toWalk
    isPath₁ := by simp
    isPath₂ := by simp
    isPath₃ := by simp
    internallyDisjoint₁₂ := by
      rw [Walk.internallyDisjoint_def]; exact fun w _ _ ↦ (Bool.eq_false_or_eq_true w).symm
    internallyDisjoint₁₃ := by
      rw [Walk.internallyDisjoint_def]; exact fun w _ _ ↦ (Bool.eq_false_or_eq_true w).symm
    internallyDisjoint₂₃ := by
      rw [Walk.internallyDisjoint_def]; exact fun w _ _ ↦ (Bool.eq_false_or_eq_true w).symm
    edges_disjoint₁₂ := by simp [IsLink.edges_toWalk]
    edges_disjoint₁₃ := by simp [IsLink.edges_toWalk]
    edges_disjoint₂₃ := by simp [IsLink.edges_toWalk]
  }⟩⟩

end ThetaGraph

end ThetaGraphLemma

/-! ### No-Broken-Circuit Compatibility Lemma -/

section NoBrokenCircuitLemma

variable {V : Type u} {E : Type v}

private lemma exists_fundamentalCycle_of_isSpanningForest {G H T : Graph V E}
    (hHG : H ≤ G) (hTH : T.IsSpanningForest H) {g : E} (hgH : g ∈ E(H)) (hgT : g ∉ E(T)) :
    ∃ C_g : CycleSubgraph G, C_g.1 ≤ H ∧ g ∈ E(C_g.1) ∧ E(C_g.1) \ {g} ⊆ E(T) := by
  obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet hgH
  by_cases hEq : x = y
  · subst hEq
    have hl : G.IsLoopAt g x := (isLink_self_iff.mp hxy).mono hHG
    refine ⟨loopCycleSubgraph hl, (Compatible.of_le_le (loopCycleSubgraph hl).2.le hHG).le_iff.mpr
      ?_, by simp, by simp⟩
    rw [vertexSet_loopCycleSubgraph, edgeSet_loopCycleSubgraph]
    exact ⟨singleton_subset_iff.mpr hxy.left_mem, singleton_subset_iff.mpr hgH⟩
  · obtain ⟨p, hp⟩ := (hTH.reachable_iff.mpr hxy.reachable).exists_isPath
    let q : H.Walk x y := p.mapLe hTH.le
    have hg_not_q : g ∉ q.edges := fun hmem ↦
      hgT (p.edges_subset_edgeSet ((Walk.edges_mapLe_eq_edges hTH.le p) ▸ hmem))
    let wH : H.Walk y y := Walk.cons g hxy.symm q
    have hwH : wH.IsCycle :=
      (Walk.cons_isCycle_iff g hxy.symm q).mpr ⟨(Walk.isPath_mapLe hTH.le p).mpr hp, hg_not_q⟩
    obtain ⟨C_g, hCE, hCV⟩ := cycleSubgraph_of_walk_isCycle (hHG.vertexSet_mono hxy.right_mem)
      ((Walk.isCycle_mapLe hHG wH).mpr hwH)
    have hwG_edges : {e | e ∈ (wH.mapLe hHG).edges} = insert g {e | e ∈ p.edges} := by
      ext e; simp [wH, q, Walk.edges_mapLe_eq_edges, Walk.edges_cons]
    have hCsubH : E(C_g.1) ⊆ E(H) := by
      rw [hCE, hwG_edges]
      rintro e (rfl | hep)
      · exact hgH
      · exact hTH.le.edgeSet_mono (p.edges_subset_edgeSet hep)
    refine ⟨C_g, (Compatible.of_le_le C_g.2.le hHG).le_iff.mpr ⟨fun v hv ↦ ?_, hCsubH⟩,
      by rw [hCE, hwG_edges]; exact mem_insert g _, fun e ⟨he, hne⟩ ↦ ?_⟩
    · rw [hCV] at hv; rcases hv with ⟨_, e, hew, hinc⟩
      exact ((hHG.inc_congr (hCsubH (hCE ▸ hew))).mpr hinc).vertex_mem
    · rw [hCE, hwG_edges] at he
      exact he.elim (fun h ↦ (hne h).elim) fun hep ↦ p.edges_subset_edgeSet hep

private lemma isForest_restrict_edgeSet_of_isForest {G T : Graph V E}
    (hTG : T ≤ G) (hTF : T.IsForest) : (G.restrict E(T)).IsForest := by
  rw [isForest_def]; intro u p hp
  have hle : T ≤ G.restrict E(T) :=
    ⟨hTG.vertexSet_mono, fun _ _ _ hxy ↦ ⟨hxy.edge_mem, hxy.mono hTG⟩⟩
  have hpT : ∀ e, e ∈ p.edges → e ∈ E(T) := fun _ he ↦ (p.edges_subset_edgeSet he).2
  exact isForest_def.mp hTF (p.transfer hle hpT) ((Walk.isCycle_transfer hle p hpT).mpr hp)

/-- **No-Broken-Circuit Compatibility Lemma** (`\label{No-Broken-Circuit}`), `D`-admissible form:
if `α` is `D`-admissible over any Abelian group `A` and `H` is an `α`-compatible subgraph
containing the broken cycle `C - e_C` of an `α`-compatible cycle `C`, then `addEdge G H e_C` is
still an `α`-compatible subgraph (the source hypothesis `e_C ∉ E(H)` is redundant since
`addEdge G H e_C = H` when `e_C ∈ E(H)`). -/
theorem isAlphaCompatibleSubgraph_addEdge_of_brokenCycle_of_isAdmissibleFor
    {A : Type*} [AddCommGroup A] {G : Graph V E} [Finite E(G)] [LinearOrder E]
    {D : G.Orientation} {α : Assigning G} (hα : IsAdmissibleFor G D A α)
    {H : Graph V E} (hH : IsAlphaCompatibleSubgraph G α H)
    {C : CycleSubgraph G} {e_C : E} (hCcompat : α C = 0) (hmax : IsGreatest E(C.1) e_C)
    (hB : C.1.deleteEdges {e_C} ≤ H) :
    IsAlphaCompatibleSubgraph G α (addEdge G H e_C) := by
  classical
  obtain ⟨f, rfl⟩ := (isAdmissibleFor_iff G D A α).mp hα
  obtain ⟨hHG, hHcompat⟩ := isAlphaCompatibleSubgraph_iff.mp hH
  obtain ⟨u, w, heuw⟩ := G.exists_isLink_of_mem_edgeSet (C.2.le.edgeSet_mono hmax.1)
  have heuwC : C.1.IsLink e_C u w := (C.2.le.isLink_iff hmax.1).mpr heuw
  have hEadd : E(addEdge G H e_C) = insert e_C E(H) := edgeSet_addEdge_of_isLink hHG heuw
    (hB.vertexSet_mono (vertexSet_deleteEdges C.1 {e_C} ▸ heuwC.left_mem))
    (hB.vertexSet_mono (vertexSet_deleteEdges C.1 {e_C} ▸ heuwC.right_mem))
  refine isAlphaCompatibleSubgraph_iff.mpr ⟨addEdge_le hHG e_C, fun C' hC' ↦ ?_⟩
  by_cases heC'_mem : e_C ∈ E(C'.1)
  · obtain ⟨T, hTH⟩ := H.exists_isSpanningForest
    have hTG : T ≤ G := hTH.le.trans hHG
    have _ : Fintype E(G) := Fintype.ofFinite E(G)
    let S_rem : Finset E(G) := Finset.univ.filter (fun g : E(G) ↦ g.1 ∈ E(H) ∧ g.1 ∉ E(T))
    have hC_g_ex : ∀ g : S_rem,
        ∃ C_g : CycleSubgraph G, C_g.1 ≤ H ∧ g.1.1 ∈ E(C_g.1) ∧ E(C_g.1) \ {g.1.1} ⊆ E(T) :=
      fun g ↦ let hg := (Finset.mem_filter.mp g.2).2
        exists_fundamentalCycle_of_isSpanningForest hHG hTH hg.1 hg.2
    choose C_g hC_g using hC_g_ex
    let e₀ : E(G) := ⟨e_C, C.2.le.edgeSet_mono hmax.1⟩
    let k : ℤ := cycleChain G D C' e₀ * cycleChain G D C e₀
    let η₀ : E(G) → ℤ := cycleChain G D C' - k • cycleChain G D C
    have he₀_sq : cycleChain G D C e₀ * cycleChain G D C e₀ = 1 := by
      rcases cycleChain_mem_signs (D := D) (C := C) (e := e₀) hmax.1 with h1 | h1 <;> simp [h1]
    have hη₀_e₀ : η₀ e₀ = 0 := by
      simp only [η₀, k, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc cycleChain G D C' e₀ - cycleChain G D C' e₀ * cycleChain G D C e₀ * cycleChain G D C e₀
          = cycleChain G D C' e₀ * (1 - cycleChain G D C e₀ * cycleChain G D C e₀) := by ring
        _ = 0 := by rw [he₀_sq, sub_self, mul_zero]
    have hη₀_notH : ∀ e : E(G), e.1 ∉ E(H) → η₀ e = 0 := fun e henot ↦ by
      by_cases hee₀ : e = e₀
      · exact hee₀ ▸ hη₀_e₀
      · have hene : e.1 ≠ e_C := fun h ↦ hee₀ (Subtype.ext h)
        have h1 : e.1 ∉ E(C'.1) := fun hm ↦
          henot ((hEadd ▸ hC'.edgeSet_mono hm).resolve_left hene)
        have h2 : e.1 ∉ E(C.1) := fun hm ↦
          henot (hB.edgeSet_mono (by rw [edgeSet_deleteEdges]; exact ⟨hm, hene⟩))
        simp [η₀, cycleChain_apply_of_notMem h1, cycleChain_apply_of_notMem h2]
    let term : S_rem → E(G) → ℤ :=
      fun g ↦ (η₀ g.1 * cycleChain G D (C_g g) g.1) • cycleChain G D (C_g g)
    let η' : E(G) → ℤ := η₀ - ∑ g : S_rem, term g
    have hη'_notT : ∀ e : E(G), e.1 ∉ E(T) → η' e = 0 := fun e henotT ↦ by
      simp only [η', Pi.sub_apply, Finset.sum_apply]
      by_cases heH : e.1 ∈ E(H)
      · have heS : e ∈ S_rem := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heH, henotT⟩
        have hsum_single : (∑ g : S_rem, term g e) = term ⟨e, heS⟩ e :=
          Finset.sum_eq_single_of_mem (⟨e, heS⟩ : S_rem) (Finset.mem_univ _) fun g _ hge ↦ by
            simp only [term, Pi.smul_apply, smul_eq_mul, mul_eq_zero]; right
            exact cycleChain_apply_of_notMem fun hmem ↦
              henotT ((hC_g g).2.2 ⟨hmem, fun hEq ↦ hge (Subtype.ext (Subtype.ext hEq.symm))⟩)
        have hsq : cycleChain G D (C_g ⟨e, heS⟩) e * cycleChain G D (C_g ⟨e, heS⟩) e = 1 := by
          rcases cycleChain_mem_signs (D := D) (C := C_g ⟨e, heS⟩) (e := e)
            (hC_g ⟨e, heS⟩).2.1 with h1 | h1 <;> simp [h1]
        rw [hsum_single]; simp only [term, Pi.smul_apply, smul_eq_mul]
        calc η₀ e - η₀ e * cycleChain G D (C_g ⟨e, heS⟩) e * cycleChain G D (C_g ⟨e, heS⟩) e
            = η₀ e * (1 - cycleChain G D (C_g ⟨e, heS⟩) e *
                cycleChain G D (C_g ⟨e, heS⟩) e) := by ring
          _ = 0 := by rw [hsq, sub_self, mul_zero]
      · have hz : ∀ g ∈ (Finset.univ : Finset S_rem), term g e = 0 := fun g _ ↦ by
          simp only [term, Pi.smul_apply, smul_eq_mul, mul_eq_zero]; right
          exact cycleChain_apply_of_notMem fun hmem ↦ heH ((hC_g g).1.edgeSet_mono hmem)
        rw [Finset.sum_eq_zero hz, hη₀_notH e heH, sub_zero]
    have hker_η' : ∀ v : V(G), (∑ᶠ e : E(G), incidenceEntry G D v e * η' e) = 0 := fun v ↦ by
      have h1 := sum_incidenceEntry_mul_cycleChain G D C' v
      have h2 := sum_incidenceEntry_mul_cycleChain G D C v
      rw [finsum_eq_sum_of_fintype] at h1 h2 ⊢
      have hker_η₀ : (∑ e : E(G), incidenceEntry G D v e * η₀ e) = 0 := by
        simp only [η₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ k, ← Finset.mul_sum, h1, h2,
          mul_zero, sub_zero]
      have hker_term : ∀ g ∈ (Finset.univ : Finset S_rem),
          (∑ e : E(G), incidenceEntry G D v e * term g e) = 0 := fun g _ ↦ by
        have hcc := sum_incidenceEntry_mul_cycleChain G D (C_g g) v
        rw [finsum_eq_sum_of_fintype] at hcc
        simp only [term, Pi.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (incidenceEntry G D v _) (η₀ g.1 * _), ← Finset.mul_sum, hcc,
          mul_zero]
      simp only [η', Pi.sub_apply, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum]
      rw [Finset.sum_comm, hker_η₀, Finset.sum_eq_zero hker_term, sub_zero]
    have hη'_zero : η' = 0 := eq_zero_of_ker_incidenceEntry_of_isForest D hTG.edgeSet_mono
      ((Set.toFinite E(G)).subset hTG.edgeSet_mono)
      (isForest_restrict_edgeSet_of_isForest hTG hTH.isForest) hη'_notT hker_η'
    have hC'_eq : cycleChain G D C' = k • cycleChain G D C + ∑ g : S_rem, term g := by
      rw [← sub_eq_zero.mp hη'_zero]; funext e; simp [η₀]
    rw [inducedAssigning_eq_zero_iff, finsum_eq_sum_of_fintype, hC'_eq]
    have hsumC : (∑ e : E(G), cycleChain G D C e • f e) = 0 := by
      rw [← finsum_eq_sum_of_fintype, ← inducedAssigning_eq_zero_iff]; exact hCcompat
    have hsum_term : ∀ g ∈ (Finset.univ : Finset S_rem), (∑ e : E(G), term g e • f e) = 0 :=
      fun g _ ↦ by
        have hCg0 : (∑ e : E(G), cycleChain G D (C_g g) e • f e) = 0 := by
          rw [← finsum_eq_sum_of_fintype, ← inducedAssigning_eq_zero_iff]
          exact hHcompat (C_g g) (hC_g g).1
        simp only [term, Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [← Finset.smul_sum, ← Finset.smul_sum, hCg0, smul_zero, smul_zero]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, add_smul,
      Finset.sum_add_distrib, Finset.sum_smul, mul_smul]
    rw [← Finset.smul_sum, hsumC, smul_zero, Finset.sum_comm, Finset.sum_eq_zero hsum_term,
      add_zero]
  · refine hHcompat C' ((Compatible.of_le_le C'.2.le hHG).le_iff.mpr
      ⟨fun v hv ↦ by simpa using hC'.vertexSet_mono hv, fun e he_mem ↦
        (hEadd ▸ hC'.edgeSet_mono he_mem).resolve_left fun heq ↦ heC'_mem (heq ▸ he_mem)⟩)

/-- **No-Broken-Circuit Compatibility Lemma** (`\label{No-Broken-Circuit}`): if `α` is an
admissible assigning of `G` and `H` is an `α`-compatible subgraph containing the broken cycle
`C - e_C` of an `α`-compatible cycle `C`, then `addEdge G H e_C` is `α`-compatible (the
source hypothesis `e_C ∉ E(H)` is redundant since `addEdge G H e_C = H` when `e_C ∈ E(H)`). -/
theorem isAlphaCompatibleSubgraph_addEdge_of_brokenCycle
    {G : Graph V E} [Finite E(G)] [LinearOrder E]
    {α : Assigning G} (hα : IsAdmissible G α) {H : Graph V E}
    (hH : IsAlphaCompatibleSubgraph G α H) {C : CycleSubgraph G} {e_C : E}
    (hCcompat : α C = 0) (hmax : IsGreatest E(C.1) e_C)
    (hB : C.1.deleteEdges {e_C} ≤ H) :
    IsAlphaCompatibleSubgraph G α (addEdge G H e_C) := by
  obtain ⟨D, A, _, _, hfor⟩ := isAdmissible_def G α |>.mp hα
  exact isAlphaCompatibleSubgraph_addEdge_of_brokenCycle_of_isAdmissibleFor
    hfor hH hCcompat hmax hB

end NoBrokenCircuitLemma

/-! ### Generalized Whitney's Broken Cycle Theorem and Evaluation at `-1` -/

section GeneralizedBrokenCycle

variable {V : Type u} {E : Type v}

private noncomputable def brokenKey [LinearOrder E] (B : Graph V E) : WithBot E := by
  classical
  exact if h : E(B).Finite ∧ E(B).Nonempty then
    ↑(h.1.toFinset.max' (h.1.toFinset_nonempty.mpr h.2))
  else ⊥

private lemma brokenKey_eq_bot_of_empty [LinearOrder E] {B : Graph V E} (hE : E(B) = ∅) :
    brokenKey B = ⊥ := by
  classical
  simp [brokenKey, hE]

private lemma brokenKey_eq_coe_of_nonempty [LinearOrder E] {B : Graph V E}
    (hfin : E(B).Finite) (hne : E(B).Nonempty) :
    ∃ e_B ∈ E(B), brokenKey B = ↑e_B ∧ IsGreatest E(B) e_B := by
  classical
  let s := hfin.toFinset
  have hsne : s.Nonempty := hfin.toFinset_nonempty.mpr hne
  refine ⟨s.max' hsne, (hfin.mem_toFinset).mp (Finset.max'_mem s hsne), ?_, ?_⟩
  · simp [brokenKey, hfin, hne, s]
  · have hcoe : (s : Set E) = E(B) := hfin.coe_toFinset
    rw [← hcoe]
    exact Finset.isGreatest_max' s hsne

private lemma addEdge_deleteEdges_self {G H : Graph V E} (hHG : H ≤s G) {e : E}
    {u w : V} (he : G.IsLink e u w) (heH : e ∉ E(H)) :
    (addEdge G H e).deleteEdges {e} = H := by
  have hle : addEdge G H e ≤ G := addEdge_le hHG.le e
  refine (Compatible.of_le_le (deleteEdges_le.trans hle) hHG.le).ext ?_ ?_
  · rw [vertexSet_deleteEdges, vertexSet_addEdge, hHG.vertexSet_eq]
  · rw [edgeSet_deleteEdges,
      edgeSet_addEdge_of_isLink hHG.le he (hHG.vertexSet_eq ▸ he.left_mem)
        (hHG.vertexSet_eq ▸ he.right_mem),
      insert_sdiff_self_of_notMem heH]

private lemma deleteEdges_addEdge_self {G H : Graph V E} (hHG : H ≤s G) {e : E}
    {u w : V} (he : G.IsLink e u w) (heH : e ∈ E(H)) :
    addEdge G (H.deleteEdges {e}) e = H := by
  have hdel_le : H.deleteEdges {e} ≤ G := deleteEdges_le.trans hHG.le
  refine (Compatible.of_le_le (addEdge_le hdel_le e) hHG.le).ext ?_ ?_
  · rw [vertexSet_addEdge, vertexSet_deleteEdges, hHG.vertexSet_eq]
  · have hu : u ∈ V(H.deleteEdges {e}) :=
      vertexSet_deleteEdges H {e} ▸ (hHG.vertexSet_eq ▸ he.left_mem)
    have hw : w ∈ V(H.deleteEdges {e}) :=
      vertexSet_deleteEdges H {e} ▸ (hHG.vertexSet_eq ▸ he.right_mem)
    rw [edgeSet_addEdge_of_isLink hdel_le he hu hw, edgeSet_deleteEdges, insert_sdiff_singleton,
      insert_eq_of_mem heH]

private lemma not_isBridge_of_cycleSubgraph_le {G H : Graph V E} (hHG : H ≤ G)
    {C : CycleSubgraph G} (hCH : C.1 ≤ H) {e : E} (heC : e ∈ E(C.1)) :
    ¬ H.IsBridge e := by
  obtain ⟨u, _, p, hp, hpE⟩ :=
    G.cycleMatroid_isCircuit_iff.mp (isCycleSubgraph_iff_isCircuit.mp C.2).1
  have hp_sub : ∀ f, f ∈ p.edges → f ∈ E(H) := fun f hf ↦ hCH.edgeSet_mono (hpE ▸ hf)
  let q : H.Walk u u := p.transfer hHG hp_sub
  have hq : q.IsCycle := (Walk.isCycle_transfer hHG p hp_sub).mpr hp
  have heq : e ∈ q.edges := by
    rw [Walk.edges_transfer]
    change e ∈ {e | e ∈ p.edges}
    rw [hpE]
    exact heC
  exact fun hb ↦ hb.notMem_edges_of_isCycle hq heq

/-- **Generalized Whitney's Broken Cycle Theorem** (`\label{Generalized-Broken-Circuit-Theorem}`):
for any finite multigraph `G`, linear order on `E`, and admissible assigning `α`,
`P(G, α; X) = ∑ i = 0..r(G), (-1)^i * nbcAlphaCount G α i * X^(|V(G)| - i)`. -/
theorem cycleAssigningPoly_eq_sum_nbcAlphaCount
    (G : Graph V E) [Finite V(G)] [Finite E(G)] [LinearOrder E]
    {α : Assigning G} (hα : IsAdmissible G α) :
    cycleAssigningPoly G α =
      ∑ i ∈ Finset.range (graphRank G + 1),
        (-1 : Polynomial ℤ) ^ i * (nbcAlphaCount G α i : Polynomial ℤ) *
          Polynomial.X ^ (V(G).ncard - i) := by
  classical
  have _ : Fintype {H : Graph V E // IsAlphaCompatibleSpanning G α H} := Fintype.ofFinite _
  let term : {H : Graph V E // IsAlphaCompatibleSpanning G α H} → Polynomial ℤ :=
    fun H ↦ (-1 : Polynomial ℤ) ^ E(H.1).ncard * Polynomial.X ^ H.1.componentCount
  have hpoly : cycleAssigningPoly G α = ∑ H, term H := by
    rw [cycleAssigningPoly_def, finsum_eq_sum_of_fintype]
  have hBfin : ({B : Graph V E | IsBrokenAlphaCycle G α B}).Finite := by
    refine ((Set.finite_univ (α := CycleSubgraph G)).image
      fun C : CycleSubgraph G ↦ C.1.deleteEdges {maxCycleEdge C}).subset fun B hB ↦ ?_
    obtain ⟨C, _, hB'⟩ := (isBrokenAlphaCycle_iff_exists_maxCycleEdge α B).mp hB
    exact ⟨C, Set.mem_univ C, hB'.symm⟩
  let Bfin : Finset (Graph V E) := hBfin.toFinset
  let r : Graph V E → Graph V E → Prop := fun B₁ B₂ ↦ brokenKey B₁ ≤ brokenKey B₂
  let L : List (Graph V E) := Bfin.toList.mergeSort (fun B₁ B₂ ↦ decide (r B₁ B₂))
  have hLmem : ∀ B : Graph V E, B ∈ L ↔ IsBrokenAlphaCycle G α B := fun B ↦ by
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, hBfin.mem_toFinset, mem_ofPred_eq]
  have hLpair : L.Pairwise r := by
    have _ : Std.Total r := ⟨fun a b ↦ le_total (brokenKey a) (brokenKey b)⟩
    have _ : IsTrans (Graph V E) r := ⟨fun _ _ _ h1 h2 ↦ le_trans h1 h2⟩
    simpa [r] using List.pairwise_mergeSort' r Bfin.toList
  have hLmono : ∀ ⦃i j : Fin L.length⦄, i ≤ j → brokenKey L[i] ≤ brokenKey L[j] :=
    fun i j hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      (List.pairwise_iff_getElem.mp hLpair) i.1 j.1 i.2 j.2 hlt
  let n : ℕ := L.length
  let S_nbc : Finset {H : Graph V E // IsAlphaCompatibleSpanning G α H} :=
    Finset.univ.filter (fun H ↦ IsNBCAlphaSpanning G α H.1)
  let S : Fin n → Finset {H : Graph V E // IsAlphaCompatibleSpanning G α H} := fun i ↦
    Finset.univ.filter (fun H ↦ L[i] ≤ H.1 ∧ ∀ j : Fin n, j < i → ¬ L[j] ≤ H.1)
  have hpart_cover : Finset.univ = S_nbc ∪ (Finset.univ.biUnion S) := by
    ext H
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      true_and, true_iff, S_nbc, S]
    by_cases hnbc : IsNBCAlphaSpanning G α H.1
    · exact Or.inl hnbc
    · right
      have hex : ∃ i : Fin n, L[i] ≤ H.1 := by
        by_contra hall; push Not at hall
        refine hnbc ⟨H.2, fun B hB hBH ↦ ?_⟩
        obtain ⟨k, hk, hBk⟩ := List.mem_iff_getElem.mp ((hLmem B).mpr hB)
        exact hall ⟨k, hk⟩ (hBk ▸ hBH)
      let I : Finset (Fin n) := Finset.univ.filter (fun i ↦ L[i] ≤ H.1)
      have hIne : I.Nonempty :=
        let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      exact ⟨I.min' hIne, (Finset.mem_filter.mp (I.min'_mem hIne)).2, fun j hj hLj ↦
        (Finset.min'_le I j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLj⟩)).not_gt hj⟩
  have hdisj_nbc : Disjoint S_nbc (Finset.univ.biUnion S) := by
    refine Finset.disjoint_left.mpr fun H h1 h2 ↦ ?_
    obtain ⟨i, -, hHi⟩ := Finset.mem_biUnion.mp h2
    exact (Finset.mem_filter.mp h1).2.2 L[i] ((hLmem L[i]).mp (List.getElem_mem i.2))
      (Finset.mem_filter.mp hHi).2.1
  have hdisj_S : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
      i ≠ j → Disjoint (S i) (S j) := fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun H hHi hHj ↦
    (lt_or_gt_of_ne hij).elim (fun h ↦ (Finset.mem_filter.mp hHj).2.2 i h
      (Finset.mem_filter.mp hHi).2.1) fun h ↦ (Finset.mem_filter.mp hHi).2.2 j h
      (Finset.mem_filter.mp hHj).2.1
  have hS_zero : ∀ i : Fin n, (∑ H ∈ S i, term H) = 0 := by
    intro i
    have hBi : IsBrokenAlphaCycle G α L[i] := (hLmem L[i]).mp (List.getElem_mem i.2)
    have hBi_fin := hBi.finite_edgeSet
    have hBi_le := hBi.le
    obtain ⟨C_i, e_i, hC_i_compat, hmax_i, hB_i_eq⟩ := hBi
    have he_i_not_mem : ∀ ⦃j : Fin n⦄, j < i → e_i ∉ E(L[j]) := by
      intro j hji he_j
      have hBj : IsBrokenAlphaCycle G α L[j] := (hLmem L[j]).mp (List.getElem_mem j.2)
      obtain ⟨e_Bj, -, hkey_j, hmax_Bj⟩ :=
        brokenKey_eq_coe_of_nonempty hBj.finite_edgeSet ⟨e_i, he_j⟩
      have hkey_le : brokenKey L[j] ≤ brokenKey L[i] := hLmono (le_of_lt hji)
      rw [hkey_j] at hkey_le
      have hEi_ne : E(L[i]).Nonempty := by
        by_contra hEmp; rw [not_nonempty_iff_eq_empty] at hEmp
        rw [brokenKey_eq_bot_of_empty hEmp] at hkey_le
        exact not_le_of_gt (WithBot.bot_lt_coe e_Bj) hkey_le
      obtain ⟨e_Bi, he_Bi_mem, hkey_i, -⟩ := brokenKey_eq_coe_of_nonempty hBi_fin hEi_ne
      rw [hkey_i, WithBot.coe_le_coe] at hkey_le
      have hmem : e_Bi ∈ E(C_i.1) ∧ e_Bi ≠ e_i := by
        rwa [hB_i_eq, edgeSet_deleteEdges] at he_Bi_mem
      exact absurd (lt_of_le_of_lt (le_trans (hmax_Bj.2 he_j) hkey_le)
        (lt_of_le_of_ne (hmax_i.2 hmem.1) hmem.2)) (lt_irrefl _)
    let S_out := (S i).filter (fun H ↦ e_i ∉ E(H.1))
    let S_in := (S i).filter (fun H ↦ e_i ∈ E(H.1))
    have hsplit : (∑ H ∈ S i, term H) = (∑ H ∈ S_out, term H) + (∑ H ∈ S_in, term H) := by
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not (S i) (fun H ↦ e_i ∈ E(H.1)) term).symm
    obtain ⟨_, _, he_i_link⟩ := G.exists_isLink_of_mem_edgeSet (C_i.2.le.edgeSet_mono hmax_i.1)
    have hadd_mem : ∀ H ∈ S_out,
        ∃ hadd : IsAlphaCompatibleSpanning G α (addEdge G H.1 e_i),
          (⟨addEdge G H.1 e_i, hadd⟩ :
            {H : Graph V E // IsAlphaCompatibleSpanning G α H}) ∈ S_in := by
      intro H hHout
      obtain ⟨hHSi, _⟩ := Finset.mem_filter.mp hHout
      obtain ⟨_, hLiH, hnotPrev⟩ := Finset.mem_filter.mp hHSi
      have hHspan : H.1 ≤s G := (isAlphaCompatibleSpanning_iff.mp H.2).1
      have hcompat_sub := isAlphaCompatibleSubgraph_addEdge_of_brokenCycle hα
        (isAlphaCompatibleSubgraph_iff.mpr ⟨hHspan.le, (isAlphaCompatibleSpanning_iff.mp H.2).2⟩)
        hC_i_compat hmax_i (hB_i_eq ▸ hLiH)
      have hadd_span : addEdge G H.1 e_i ≤s G :=
        ⟨addEdge_le hHspan.le e_i, by rw [vertexSet_addEdge, hHspan.vertexSet_eq]⟩
      have hEadd : E(addEdge G H.1 e_i) = insert e_i E(H.1) :=
        edgeSet_addEdge_of_isLink hHspan.le he_i_link
          (hHspan.vertexSet_eq ▸ he_i_link.left_mem) (hHspan.vertexSet_eq ▸ he_i_link.right_mem)
      refine ⟨isAlphaCompatibleSpanning_iff.mpr
          ⟨hadd_span, (isAlphaCompatibleSubgraph_iff.mp hcompat_sub).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hLiH.trans (le_addEdge hHspan.le e_i), fun j hj hLj ↦ ?_⟩,
          hEadd ▸ mem_insert e_i E(H.1)⟩⟩
      have hBj : IsBrokenAlphaCycle G α L[j] := (hLmem L[j]).mp (List.getElem_mem j.2)
      exact hnotPrev j hj ((Compatible.of_le_le hBj.le hHspan.le).le_iff.mpr
        ⟨by simpa [hHspan.vertexSet_eq] using hLj.vertexSet_mono, fun f hf ↦
          (hEadd ▸ hLj.edgeSet_mono hf).resolve_left fun hfe ↦ he_i_not_mem hj (hfe ▸ hf)⟩)
    have hdel_mem : ∀ H ∈ S_in,
        ∃ hdel : IsAlphaCompatibleSpanning G α (H.1.deleteEdges {e_i}),
          (⟨H.1.deleteEdges {e_i}, hdel⟩ :
            {H : Graph V E // IsAlphaCompatibleSpanning G α H}) ∈ S_out := by
      intro H hHin
      obtain ⟨_, hLiH, hnotPrev⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hHin).1
      have hHspan : H.1 ≤s G := (isAlphaCompatibleSpanning_iff.mp H.2).1
      have hdel_span : H.1.deleteEdges {e_i} ≤s G :=
        ⟨deleteEdges_le.trans hHspan.le, by rw [vertexSet_deleteEdges, hHspan.vertexSet_eq]⟩
      refine ⟨isAlphaCompatibleSpanning_iff.mpr ⟨hdel_span, fun C hC ↦
          (isAlphaCompatibleSpanning_iff.mp H.2).2 C (hC.trans deleteEdges_le)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Compatible.of_le_le hBi_le hdel_span.le).le_iff.mpr
            ⟨by simpa [hdel_span.vertexSet_eq] using hLiH.vertexSet_mono, fun f hf ↦ ?_⟩,
          fun j hj hLj ↦ hnotPrev j hj (hLj.trans deleteEdges_le)⟩,
          by rw [edgeSet_deleteEdges]; exact fun hmem ↦ hmem.2 rfl⟩⟩
      rw [edgeSet_deleteEdges]
      refine ⟨hLiH.edgeSet_mono hf, fun hfe ↦ ?_⟩
      rw [hB_i_eq, edgeSet_deleteEdges] at hf; exact hf.2 hfe
    let eqv : S_out ≃ S_in :=
      { toFun := fun ⟨H, hH⟩ ↦ ⟨⟨addEdge G H.1 e_i, (hadd_mem H hH).choose⟩,
          (hadd_mem H hH).choose_spec⟩
        invFun := fun ⟨H, hH⟩ ↦ ⟨⟨H.1.deleteEdges {e_i}, (hdel_mem H hH).choose⟩,
          (hdel_mem H hH).choose_spec⟩
        left_inv := fun ⟨H, hH⟩ ↦ Subtype.ext <| Subtype.ext <|
          addEdge_deleteEdges_self (isAlphaCompatibleSpanning_iff.mp H.2).1 he_i_link
            (Finset.mem_filter.mp hH).2
        right_inv := fun ⟨H, hH⟩ ↦ Subtype.ext <| Subtype.ext <|
          deleteEdges_addEdge_self (isAlphaCompatibleSpanning_iff.mp H.2).1 he_i_link
            (Finset.mem_filter.mp hH).2 }
    have hSin_eq : (∑ H ∈ S_in, term H) = ∑ H : S_out, term (eqv H).1 := by
      rw [← Finset.sum_coe_sort S_in, Fintype.sum_equiv eqv.symm
        (fun H : S_in ↦ term H.1) (fun H : S_out ↦ term (eqv H).1) (fun _ ↦ by simp)]
    rw [hsplit, ← Finset.sum_coe_sort S_out term, hSin_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun H _ ↦ ?_
    have hHspan : H.1.1 ≤s G := (isAlphaCompatibleSpanning_iff.mp H.1.2).1
    have henot : e_i ∉ E(H.1.1) := (Finset.mem_filter.mp H.2).2
    have hLiH : L[i] ≤ H.1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp H.2).1).2.1
    have hEadd : E(addEdge G H.1.1 e_i) = insert e_i E(H.1.1) :=
      edgeSet_addEdge_of_isLink hHspan.le he_i_link
        (hHspan.vertexSet_eq ▸ he_i_link.left_mem) (hHspan.vertexSet_eq ▸ he_i_link.right_mem)
    have hcard_add : E((eqv H).1.1).ncard = E(H.1.1).ncard + 1 := by
      change E(addEdge G H.1.1 e_i).ncard = E(H.1.1).ncard + 1
      rw [hEadd, ncard_insert_of_notMem henot ((Set.toFinite E(G)).subset hHspan.le.edgeSet_mono)]
    have hC_i_le : C_i.1 ≤ (eqv H).1.1 := by
      change C_i.1 ≤ addEdge G H.1.1 e_i
      refine (Compatible.of_le_le C_i.2.le (addEdge_le hHspan.le e_i)).le_iff.mpr
        ⟨by rw [vertexSet_addEdge, hHspan.vertexSet_eq]; exact C_i.2.le.vertexSet_mono,
         fun e heC ↦ by
           rw [hEadd]
           by_cases hee : e = e_i
           · subst hee; exact mem_insert e _
           · right; apply hLiH.edgeSet_mono; rw [hB_i_eq, edgeSet_deleteEdges]; exact ⟨heC, hee⟩⟩
    have hcomp_eq : (eqv H).1.1.componentCount = H.1.1.componentCount := by
      have hdel := componentCount_deleteEdges_of_not_isBridge
        (not_isBridge_of_cycleSubgraph_le (addEdge_le hHspan.le e_i) hC_i_le hmax_i.1)
      change (addEdge G H.1.1 e_i).componentCount = H.1.1.componentCount
      rw [← hdel, addEdge_deleteEdges_self hHspan he_i_link henot]
    change term H.1 + term (eqv H).1 = 0
    simp only [term, hcard_add, hcomp_eq, pow_succ]; ring
  have hSnbc_eq : (∑ H ∈ S_nbc, term H) =
      ∑ H ∈ S_nbc, (-1 : Polynomial ℤ) ^ E(H.1).ncard *
        Polynomial.X ^ (V(G).ncard - E(H.1).ncard) :=
    Finset.sum_congr rfl fun H hH ↦ by
      simp only [term, (Finset.mem_filter.mp hH).2.componentCount_eq]
  rw [hpoly, hpart_cover, Finset.sum_union hdisj_nbc, Finset.sum_biUnion hdisj_S,
    Finset.sum_eq_zero (fun i _ ↦ hS_zero i), add_zero, hSnbc_eq,
    ← Finset.sum_fiberwise_of_maps_to
      (g := fun H : {H : Graph V E // IsAlphaCompatibleSpanning G α H} ↦ E(H.1).ncard)
      (t := Finset.range (graphRank G + 1)) (fun H hH ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.mem_filter.mp hH).2.ncard_edgeSet_le_graphRank)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcard : (S_nbc.filter (fun H ↦ E(H.1).ncard = i)).card = nbcAlphaCount G α i := by
    rw [nbcAlphaCount_eq_card_filter α i]
    refine congrArg Finset.card ?_; ext H; simp [S_nbc, and_assoc]
  have hfib : (∑ H ∈ S_nbc with E(H.1).ncard = i,
        (-1 : Polynomial ℤ) ^ E(H.1).ncard * Polynomial.X ^ (V(G).ncard - E(H.1).ncard)) =
      ∑ _H ∈ S_nbc with E(_H.1).ncard = i,
        (-1 : Polynomial ℤ) ^ i * Polynomial.X ^ (V(G).ncard - i) :=
    Finset.sum_congr rfl fun H hH ↦ by rw [(Finset.mem_filter.mp hH).2]
  rw [hfib, Finset.sum_const, nsmul_eq_mul, hcard]; ring

/-- For `i ≤ graphRank G`, `(nbcAlphaCount G α i : ℤ)` equals the signed coefficient
`(-1)^i * (cycleAssigningPoly G α).coeff (V(G).ncard - i)`. -/
theorem int_nbcAlphaCount_eq_neg_one_pow_mul_coeff
    (G : Graph V E) [Finite V(G)] [Finite E(G)] [LinearOrder E]
    {α : Assigning G} (hα : IsAdmissible G α) {i : ℕ} (hi : i ≤ graphRank G) :
    (nbcAlphaCount G α i : ℤ) =
      (-1 : ℤ) ^ i * (cycleAssigningPoly G α).coeff (V(G).ncard - i) := by
  rw [cycleAssigningPoly_eq_sum_nbcAlphaCount G hα, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (graphRank G + 1),
      ((-1 : Polynomial ℤ) ^ j * (nbcAlphaCount G α j : Polynomial ℤ) *
        Polynomial.X ^ (V(G).ncard - j)).coeff (V(G).ncard - i) =
      if j = i then (-1 : ℤ) ^ i * (nbcAlphaCount G α i : ℤ) else 0 := by
    intro j hj
    have hj_le : j ≤ graphRank G := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hr_le : graphRank G ≤ V(G).ncard := by rw [graphRank_def]; exact Nat.sub_le _ _
    have hC : (-1 : Polynomial ℤ) ^ j * (nbcAlphaCount G α j : Polynomial ℤ) =
        Polynomial.C ((-1 : ℤ) ^ j * (nbcAlphaCount G α j : ℤ)) := by simp
    rw [hC, Polynomial.coeff_C_mul_X_pow]
    have hsub_iff : V(G).ncard - i = V(G).ncard - j ↔ j = i := by omega
    simp only [hsub_iff]
    split_ifs with hji <;> [subst hji; skip] <;> rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hi_mem : i ∈ Finset.range (graphRank G + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  simp only [hi_mem, ↓reduceIte]
  calc (nbcAlphaCount G α i : ℤ)
      = ((-1 : ℤ) ^ i * (-1 : ℤ) ^ i) * (nbcAlphaCount G α i : ℤ) := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
    _ = (-1 : ℤ) ^ i * ((-1 : ℤ) ^ i * (nbcAlphaCount G α i : ℤ)) := by ring

/-- For `i ≤ graphRank G`, `(unsignedCoeff G α i : ℤ)` equals
`(-1)^i * (cycleAssigningPoly G α).coeff (V(G).ncard - i)`. -/
theorem unsignedCoeff_cast_eq
    (G : Graph V E) [Finite V(G)] [Finite E(G)] {α : Assigning G} (hα : IsAdmissible G α)
    {i : ℕ} (hi : i ≤ graphRank G) :
    (unsignedCoeff G α i : ℤ) =
      (-1 : ℤ) ^ i * (cycleAssigningPoly G α).coeff (V(G).ncard - i) := by
  classical
  let _ : LinearOrder E := linearOrderOfSTO WellOrderingRel
  have h := int_nbcAlphaCount_eq_neg_one_pow_mul_coeff G hα hi
  rw [unsignedCoeff_def, ← h, Int.toNat_natCast]

/-- For `i ≤ graphRank G` and any linear order on `E`,
`unsignedCoeff G α i = nbcAlphaCount G α i`. -/
theorem unsignedCoeff_eq_nbcAlphaCount
    (G : Graph V E) [Finite V(G)] [Finite E(G)] [LinearOrder E]
    {α : Assigning G} (hα : IsAdmissible G α) {i : ℕ} (hi : i ≤ graphRank G) :
    unsignedCoeff G α i = nbcAlphaCount G α i := by
  have h1 := int_nbcAlphaCount_eq_neg_one_pow_mul_coeff G hα hi
  rw [unsignedCoeff_def, ← h1, Int.toNat_natCast]

/-- Order-independence of `nbcAlphaCount`: for any two linear orders `o₁`, `o₂` on `E` and
`i ≤ graphRank G`, the numbers of NBC `α`-compatible spanning subgraphs with `i` edges agree. -/
theorem nbcAlphaCount_eq_of_linearOrder
    (G : Graph V E) [Finite V(G)] [Finite E(G)] (o₁ o₂ : LinearOrder E)
    {α : Assigning G} (hα : IsAdmissible G α) {i : ℕ} (hi : i ≤ graphRank G) :
    @nbcAlphaCount _ _ G o₁ α i = @nbcAlphaCount _ _ G o₂ α i := by
  rw [← @unsignedCoeff_eq_nbcAlphaCount _ _ G _ _ o₁ α hα i hi,
    ← @unsignedCoeff_eq_nbcAlphaCount _ _ G _ _ o₂ α hα i hi]

/-- Polynomial expansion in terms of the order-independent `unsignedCoeff G α i`. -/
theorem cycleAssigningPoly_eq_sum_unsignedCoeff
    (G : Graph V E) [Finite V(G)] [Finite E(G)] {α : Assigning G} (hα : IsAdmissible G α) :
    cycleAssigningPoly G α =
      ∑ i ∈ Finset.range (graphRank G + 1),
        (-1 : Polynomial ℤ) ^ i * (unsignedCoeff G α i : Polynomial ℤ) *
          Polynomial.X ^ (V(G).ncard - i) := by
  classical
  let _ : LinearOrder E := linearOrderOfSTO WellOrderingRel
  rw [cycleAssigningPoly_eq_sum_nbcAlphaCount G hα]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [unsignedCoeff_eq_nbcAlphaCount G hα (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- **Evaluation at `-1`** (`\label{Value-1}`):
`(-1)^|V(G)| * P(G, α; -1) = nbcAlphaTotalCount G α`. -/
theorem eval_neg_one_cycleAssigningPoly
    (G : Graph V E) [Finite V(G)] [Finite E(G)] [LinearOrder E]
    {α : Assigning G} (hα : IsAdmissible G α) :
    (-1 : ℤ) ^ V(G).ncard * (cycleAssigningPoly G α).eval (-1) =
      (nbcAlphaTotalCount G α : ℤ) := by
  rw [cycleAssigningPoly_eq_sum_nbcAlphaCount G hα, nbcAlphaTotalCount_eq_sum_nbcAlphaCount G α,
    ← Polynomial.coe_evalRingHom, map_sum (Polynomial.evalRingHom (-1 : ℤ)), Finset.mul_sum,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ graphRank G := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hr_le : graphRank G ≤ V(G).ncard := by rw [graphRank_def]; exact Nat.sub_le _ _
  simp only [Polynomial.coe_evalRingHom, map_mul, map_pow, map_neg, map_one, map_natCast,
    Polynomial.eval_X]
  calc (-1 : ℤ) ^ V(G).ncard *
        ((-1 : ℤ) ^ i * (nbcAlphaCount G α i : ℤ) * (-1 : ℤ) ^ (V(G).ncard - i))
      = (-1 : ℤ) ^ V(G).ncard * ((-1 : ℤ) ^ i * (-1 : ℤ) ^ (V(G).ncard - i)) *
          (nbcAlphaCount G α i : ℤ) := by ring
    _ = (-1 : ℤ) ^ (2 * V(G).ncard) * (nbcAlphaCount G α i : ℤ) := by
        rw [← pow_add, ← pow_add,
          show V(G).ncard + (i + (V(G).ncard - i)) = 2 * V(G).ncard by omega]
    _ = (nbcAlphaCount G α i : ℤ) := by rw [pow_mul]; norm_num

end GeneralizedBrokenCycle

/-! ### Specialization to $\alpha \equiv 0$ and Whitney's Broken Cycle Theorem -/

section WhitneyBrokenCycle

variable {V : Type u} {E : Type v}

/-- A vertex coloring `c : V(G) → Fin k` is proper if `c u ≠ c v` along every link
`G.IsLink e u v`. -/
def IsProperColoring (G : Graph V E) (k : ℕ) (c : V(G) → Fin k) : Prop :=
  ∀ e : E, ∀ u v : V, (h : G.IsLink e u v) → c ⟨u, h.left_mem⟩ ≠ c ⟨v, h.right_mem⟩

lemma isProperColoring_def (G : Graph V E) (k : ℕ) (c : V(G) → Fin k) :
    IsProperColoring G k c ↔
      ∀ e : E, ∀ u v : V, (h : G.IsLink e u v) → c ⟨u, h.left_mem⟩ ≠ c ⟨v, h.right_mem⟩ := by
  rfl

@[simp, grind =] lemma isProperColoring_iff (G : Graph V E) (k : ℕ) (c : V(G) → Fin k) :
    IsProperColoring G k c ↔
      ∀ e : E, ∀ u v : V, (h : G.IsLink e u v) → c ⟨u, h.left_mem⟩ ≠ c ⟨v, h.right_mem⟩ := by
  rfl

/-- Number of proper `k`-vertex colorings of `G`. -/
noncomputable def properColoringCount (G : Graph V E) (k : ℕ) : ℕ :=
  {c : V(G) → Fin k | IsProperColoring G k c}.ncard

lemma properColoringCount_def (G : Graph V E) (k : ℕ) :
    properColoringCount G k = {c : V(G) → Fin k | IsProperColoring G k c}.ncard := by rfl

/-- When `G` is `α`-compatible (`∀ C, α C = 0`), `P(G, α; k)` coincides with `P(G, 0; k)`. -/
theorem cycleAssigningPoly_eq_cycleAssigningPoly_zero_of_isAlphaCompatible
    (G : Graph V E) {α : Assigning G} (hα : IsAlphaCompatible G α) :
    cycleAssigningPoly G α = cycleAssigningPoly G 0 := by
  have hzero : α = 0 := funext fun C ↦ (isAlphaCompatible_iff G α).mp hα C
  rw [hzero]

private lemma eq_of_reachable_restrict_of_bad {G : Graph V E} {k : ℕ}
    {S : Finset E(G)} {c : V(G) → Fin k}
    (hc : ∀ e ∈ S, ∃ u v : V, ∃ h : G.IsLink e.1 u v, c ⟨u, h.left_mem⟩ = c ⟨v, h.right_mem⟩)
    ⦃x y : V⦄ (hx : x ∈ V(G.restrict (Subtype.val '' (S : Set E(G)))))
    (hy : y ∈ V(G.restrict (Subtype.val '' (S : Set E(G)))))
    (hr : (G.restrict (Subtype.val '' (S : Set E(G)))).Reachable x y) :
    c ⟨x, vertexSet_restrict G _ ▸ hx⟩ = c ⟨y, vertexSet_restrict G _ ▸ hy⟩ := by
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr
  clear hr
  induction p with
  | nil => rfl
  | @cons a b z e h r ih =>
    have hstep : c ⟨a, vertexSet_restrict G _ ▸ h.left_mem⟩ =
        c ⟨b, vertexSet_restrict G _ ▸ h.right_mem⟩ := by
      rw [restrict_isLink] at h
      obtain ⟨⟨e', he'S, he'eq⟩, hab⟩ := h
      obtain ⟨u, v, huv, heq⟩ := hc e' he'S
      rcases hab.eq_and_eq_or_eq_and_eq (he'eq ▸ huv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact heq
      · exact heq.symm
    exact hstep.trans (ih h.right_mem hy)

/-- **Chromatic Polynomial Identification**: on any finite multigraph `G` and `k : ℕ`, the
number of proper `k`-colorings equals `(cycleAssigningPoly G 0).eval (k : ℤ)`. -/
theorem properColoringCount_eq_eval_cycleAssigningPoly_zero
    (G : Graph V E) [Finite V(G)] [Finite E(G)] (k : ℕ) :
    (properColoringCount G k : ℤ) = (cycleAssigningPoly G 0).eval (k : ℤ) := by
  classical
  have _ : Fintype V(G) := Fintype.ofFinite V(G)
  have _ : Fintype E(G) := Fintype.ofFinite E(G)
  let bad (e : E(G)) (c : V(G) → Fin k) : Prop :=
    ∃ u v : V, ∃ h : G.IsLink e.1 u v, c ⟨u, h.left_mem⟩ = c ⟨v, h.right_mem⟩
  have hprop_iff : ∀ c : V(G) → Fin k, IsProperColoring G k c ↔ ∀ e : E(G), ¬ bad e c :=
    fun c ↦ ⟨fun h e ⟨u, v, huv, heq⟩ ↦ (isProperColoring_iff G k c).mp h e.1 u v huv heq,
      fun h ↦ (isProperColoring_iff G k c).mpr fun e u v huv heq ↦
        h ⟨e, huv.edge_mem⟩ ⟨u, v, huv, heq⟩⟩
  have hcount_lhs : (properColoringCount G k : ℤ) =
      ∑ c : V(G) → Fin k, ∏ e : E(G), (1 + (if bad e c then (-1 : ℤ) else 0)) := by
    rw [properColoringCount_def, show {c : V(G) → Fin k | IsProperColoring G k c}.ncard =
        (Finset.univ.filter (fun c : V(G) → Fin k ↦ IsProperColoring G k c)).card from by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hc : IsProperColoring G k c
    · simp only [hc, ↓reduceIte, Nat.cast_one]
      exact (Finset.prod_eq_one fun e _ ↦ by simp [(hprop_iff c).mp hc e]).symm
    · simp only [hc, ↓reduceIte, Nat.cast_zero]
      obtain ⟨e₀, he₀⟩ : ∃ e : E(G), bad e c := by
        by_contra hall; push Not at hall; exact hc ((hprop_iff c).mpr hall)
      exact (Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [he₀])).symm
  have hprod_exp : ∀ c : V(G) → Fin k,
      (∏ e : E(G), (1 + (if bad e c then (-1 : ℤ) else 0))) =
        ∑ S : Finset E(G), (-1 : ℤ) ^ S.card * ∏ e ∈ S, (if bad e c then (1 : ℤ) else 0) :=
    fun c ↦ by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun e _ ↦ by split_ifs <;> ring
  rw [hcount_lhs]; simp_rw [hprod_exp]; rw [Finset.sum_comm]
  have hS_card : ∀ S : Finset E(G),
      (∑ c : V(G) → Fin k, (-1 : ℤ) ^ S.card * ∏ e ∈ S, (if bad e c then (1 : ℤ) else 0)) =
        (-1 : ℤ) ^ S.card *
          (k : ℤ) ^ (G.restrict (Subtype.val '' (S : Set E(G)))).componentCount := by
    intro S; rw [← Finset.mul_sum]; congr 1
    let H_S := G.restrict (Subtype.val '' (S : Set E(G)))
    have hV_S : V(H_S) = V(G) := vertexSet_restrict G _
    have hprod_ind : ∀ c : V(G) → Fin k,
        (∏ e ∈ S, (if bad e c then (1 : ℤ) else 0)) =
          if (∀ e ∈ S, bad e c) then (1 : ℤ) else 0 := fun c ↦ by
      by_cases hall : ∀ e ∈ S, bad e c
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hall).elim]
        exact Finset.prod_eq_one fun e he ↦ ite_eq_left_iff.mpr fun hn' ↦ (hn' (hall e he)).elim
      · rw [ite_eq_right_iff.mpr fun h ↦ (hall h).elim]
        push Not at hall; obtain ⟨e₀, he₀, hn⟩ := hall
        exact Finset.prod_eq_zero he₀ (ite_eq_right_iff.mpr fun h ↦ (hn h).elim)
    simp_rw [hprod_ind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Nat.cast_pow]
    congr 1
    let eqv : {c : V(G) → Fin k // ∀ e ∈ S, bad e c} ≃ (H_S.ConnectedComponent → Fin k) :=
      { toFun := fun ⟨c, _⟩ D ↦
          let x := Classical.choose D.property.nonempty
          c ⟨x, hV_S ▸ D.property.le.vertexSet_mono (Classical.choose_spec D.property.nonempty)⟩
        invFun := fun g ↦
          ⟨fun v ↦ g (H_S.connectedComponentOf v.1 (by rw [hV_S]; exact v.2)), fun e heS ↦ by
            obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet e.2
            have hlink : H_S.IsLink e.1 u v := by
              rw [restrict_isLink]; exact ⟨⟨e, heS, rfl⟩, huv⟩
            exact ⟨u, v, huv, congrArg g
              ((H_S.connectedComponentOf_eq_connectedComponentOf_iff _ _).mpr hlink.reachable)⟩⟩
        left_inv := fun ⟨c, hc⟩ ↦ by
          ext1; funext v
          have hvH : v.1 ∈ V(H_S) := by rw [hV_S]; exact v.2
          let D := H_S.connectedComponentOf v.1 hvH
          have hmem := Classical.choose_spec D.property.nonempty
          exact (eq_of_reachable_restrict_of_bad hc hvH (D.property.le.vertexSet_mono hmem)
            ((H_S.mem_vertexSet_connectedComponentOf_iff hvH).mp hmem)).symm
        right_inv := fun g ↦ funext fun D ↦ by
          have hmem := Classical.choose_spec D.property.nonempty
          exact congrArg g (D.eq_connectedComponentOf hmem).symm }
    have hV_HS : Finite V(H_S) := hV_S.symm ▸ ‹Finite V(G)›
    have _ : Fintype H_S.ConnectedComponent := Fintype.ofFinite _
    rw [show (Finset.univ.filter (fun c : V(G) → Fin k ↦ ∀ e ∈ S, bad e c)).card =
        Fintype.card {c : V(G) → Fin k // ∀ e ∈ S, bad e c} from by rw [Fintype.card_subtype],
      Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, ← H_S.componentCount_def]
  rw [Finset.sum_congr rfl fun S _ ↦ hS_card S, cycleAssigningPoly_eq_finsum_edgeSubset]
  let S_type := {S : Set E // S ⊆ E(G) ∧
    IsAlphaCompatible (G.restrict S) (restrictAssigning restrict_le (0 : Assigning G))}
  let eqvS : Finset E(G) ≃ S_type :=
    { toFun := fun S ↦ ⟨Subtype.val '' (S : Set E(G)), Subtype.coe_image_subset E(G) _,
        (isAlphaCompatible_iff _ _).mpr fun _ ↦ by rw [restrictAssigning_apply]; rfl⟩
      invFun := fun S ↦ ((Set.toFinite E(G)).subset S.2.1).toFinset.preimage Subtype.val
        Subtype.val_injective.injOn
      left_inv := fun S ↦ by ext e; simp
      right_inv := fun S ↦ by
        ext1; ext e
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_preimage, Set.Finite.mem_toFinset]
        exact ⟨fun ⟨x, hx, hxe⟩ ↦ hxe ▸ hx, fun he ↦ ⟨⟨e, S.2.1 he⟩, he, rfl⟩⟩ }
  have _ : Finite S_type := Finite.of_equiv (Finset E(G)) eqvS
  have _ : Fintype S_type := Fintype.ofFinite S_type
  rw [finsum_eq_sum_of_fintype, ← Polynomial.coe_evalRingHom,
    map_sum (Polynomial.evalRingHom (k : ℤ))]
  refine Fintype.sum_equiv eqvS _ _ fun S ↦ ?_
  have hncard : (eqvS S).1.ncard = S.card := by
    change (Subtype.val '' (S : Set E(G))).ncard = S.card
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  simp [Polynomial.coe_evalRingHom, hncard]; rfl

/-- **Whitney's Broken Cycle Theorem** (`\label{Broken-Cycle}`, Whitney 1932), polynomial form:
specializing `cycleAssigningPoly_eq_sum_nbcAlphaCount` to `α = 0` gives the alternating
broken-cycle expansion of the chromatic polynomial `P(G; k) = P(G, 0; k)`. -/
theorem cycleAssigningPoly_zero_eq_sum_nbcCount
    (G : Graph V E) [Finite V(G)] [Finite E(G)] [LinearOrder E] :
    cycleAssigningPoly G 0 =
      ∑ i ∈ Finset.range (graphRank G + 1),
        (-1 : Polynomial ℤ) ^ i * (nbcAlphaCount G 0 i : Polynomial ℤ) *
          Polynomial.X ^ (V(G).ncard - i) :=
  cycleAssigningPoly_eq_sum_nbcAlphaCount G IsAdmissible.zero

/-- **Whitney's Broken Cycle Theorem** (`\label{Broken-Cycle}`, Whitney 1932), coloring-count
form: `(properColoringCount G k : ℤ) = ∑ i = 0..r(G), (-1)^i * nbcAlphaCount G 0 i *
k^(|V(G)| - i)`. -/
theorem properColoringCount_eq_sum_nbcCount
    (G : Graph V E) [Finite V(G)] [Finite E(G)] [LinearOrder E] (k : ℕ) :
    (properColoringCount G k : ℤ) =
      ∑ i ∈ Finset.range (graphRank G + 1),
        (-1 : ℤ) ^ i * (nbcAlphaCount G 0 i : ℤ) * (k : ℤ) ^ (V(G).ncard - i) := by
  rw [properColoringCount_eq_eval_cycleAssigningPoly_zero,
    cycleAssigningPoly_zero_eq_sum_nbcCount,
    ← Polynomial.coe_evalRingHom, map_sum (Polynomial.evalRingHom (k : ℤ))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Polynomial.coe_evalRingHom]

end WhitneyBrokenCycle

end Papers.arxiv_2409_12404
