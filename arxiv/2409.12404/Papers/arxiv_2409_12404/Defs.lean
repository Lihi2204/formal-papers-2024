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

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Graph.Eulerian
public import TauCeti.Combinatorics.Graph.Orientation.Subgraph

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Ring

/-!
# Foundational Definitions for Cycle-Assigning Polynomials and Group Colorings

This module formalizes the foundational multigraph carriers, cycle assignings, compatible
subgraphs, cycle-assigning and tension-assigning polynomials, Abelian group colorings, signed
incidence entries, signed cycle chains, and admissible assignings from `arXiv:2409.12404` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_12404.IsCycleSubgraph`, `Papers.arxiv_2409_12404.CycleSubgraph`,
  `Papers.arxiv_2409_12404.isCycleSubgraph_iff_isCircuit`,
  `Papers.arxiv_2409_12404.cycleSubgraphCircuitEquiv`: connected `2`-regular subgraphs and their
  equivalence with circuits of `Graph.cycleMatroid`.
* `Papers.arxiv_2409_12404.Assigning`, `Papers.arxiv_2409_12404.restrictAssigning`,
  `Papers.arxiv_2409_12404.deleteEdgeAssigning`,
  `Papers.arxiv_2409_12404.contractEdgeAssigning`: `{0, 1}`-valued assignings on cycles and
  their subgraph, deletion, and contraction restrictions.
* `Papers.arxiv_2409_12404.IsAlphaCompatible`,
  `Papers.arxiv_2409_12404.IsAlphaCompatibleSubgraph`,
  `Papers.arxiv_2409_12404.IsAlphaCompatibleSpanning`: compatible graphs, subgraphs, and
  spanning subgraphs.
* `Papers.arxiv_2409_12404.graphRank`, `Papers.arxiv_2409_12404.cycleAssigningPoly`,
  `Papers.arxiv_2409_12404.tensionAssigningPoly`,
  `Papers.arxiv_2409_12404.cycleAssigningPoly_eq_X_pow_mul_tensionAssigningPoly`: the
  cycle-assigning polynomial $P(G, \alpha; k)$, the assigning polynomial $\tau(G, \alpha; k)$, and
  the divisor identity $P(G, \alpha; k) = k^{c(G)} \tau(G, \alpha; k)$.
* `Papers.arxiv_2409_12404.IsGroupColoring`, `Papers.arxiv_2409_12404.groupColoringCount`,
  `Papers.arxiv_2409_12404.IsGroupColorable`: Abelian group $(A, f)$-colorings and orientation
  invariance of $A$-colorability.
* `Papers.arxiv_2409_12404.incidenceEntry`, `Papers.arxiv_2409_12404.cycleChain`,
  `Papers.arxiv_2409_12404.inducedAssigning`, `Papers.arxiv_2409_12404.IsAdmissibleFor`,
  `Papers.arxiv_2409_12404.IsAdmissible`: signed incidence matrix entries, signed primitive
  cycle chains (with kernel orthogonality and uniqueness up to scalar multiple), induced
  assignings $\alpha_{D, f}$, and admissibility.

## Source correspondence

Source file: `Manuscript.tex` (`arXiv:2409.12404`):

* Section 1 (lines 252--296): `IsGroupColoring`, `groupColoringCount`, `IsGroupColorable`,
  `IsCycleSubgraph`, `CycleSubgraph`, `Assigning`, `restrictAssigning`, `IsAlphaCompatible`,
  `IsAlphaCompatibleSubgraph`, `IsAlphaCompatibleSpanning`, `graphRank`, `cycleAssigningPoly`,
  `tensionAssigningPoly`, `cycleAssigningPoly_eq_X_pow_mul_tensionAssigningPoly`.
* Section 2 and primitive cycle chains (lines 300--387, 551--558): `loopCycleSubgraph`,
  `addEdge`, `deleteEdgeAssigning`, `contractEdgeAssigning`, `incidenceEntry`, `cycleChain`,
  `inducedAssigning`, `IsAdmissibleFor`, `IsAdmissible`.
-/

public section

namespace Papers.arxiv_2409_12404

open Graph Set Polynomial Matroid
open scoped Graph BigOperators Matroid

universe u v

/-! ### Cycle Subgraphs and Equivalence with Graphic Matroid Circuits -/

section CycleSubgraphs

variable {V : Type u} {E : Type v} {G H C C₁ C₂ : Graph V E}

/-- A subgraph `C` of a multigraph `G` is a cycle subgraph if `C ≤ G`, `C` is connected, `V(C)`
and `E(C)` are finite, and every vertex of `C` has valency `2` in `C` (counting loops twice). -/
def IsCycleSubgraph (G C : Graph V E) : Prop :=
  C ≤ G ∧ C.Connected ∧ V(C).Finite ∧ E(C).Finite ∧ ∀ v ∈ V(C), C.degree v = 2

lemma isCycleSubgraph_def :
    IsCycleSubgraph G C ↔
      C ≤ G ∧ C.Connected ∧ V(C).Finite ∧ E(C).Finite ∧ ∀ v ∈ V(C), C.degree v = 2 := by rfl

/-- On a finite multigraph `G`, `IsCycleSubgraph G C` reduces to `C ≤ G`, `C.Connected`, and
degree `2` at every vertex of `C`. -/
@[simp] lemma isCycleSubgraph_iff_of_finite [Finite V(G)] [Finite E(G)] :
    IsCycleSubgraph G C ↔ C ≤ G ∧ C.Connected ∧ ∀ v ∈ V(C), C.degree v = 2 := by
  rw [isCycleSubgraph_def]
  exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.2.2⟩, fun ⟨hle, hconn, hdeg⟩ ↦
    ⟨hle, hconn, (Set.toFinite V(G)).subset hle.vertexSet_mono,
      (Set.toFinite E(G)).subset hle.edgeSet_mono, hdeg⟩⟩

lemma IsCycleSubgraph.le (h : IsCycleSubgraph G C) : C ≤ G := (isCycleSubgraph_def.mp h).1
lemma IsCycleSubgraph.connected (h : IsCycleSubgraph G C) : C.Connected :=
  (isCycleSubgraph_def.mp h).2.1
lemma IsCycleSubgraph.finite_vertexSet (h : IsCycleSubgraph G C) : V(C).Finite :=
  (isCycleSubgraph_def.mp h).2.2.1
lemma IsCycleSubgraph.finite_edgeSet (h : IsCycleSubgraph G C) : E(C).Finite :=
  (isCycleSubgraph_def.mp h).2.2.2.1
lemma IsCycleSubgraph.degree_eq_two (h : IsCycleSubgraph G C) {v : V} (hv : v ∈ V(C)) :
    C.degree v = 2 := (isCycleSubgraph_def.mp h).2.2.2.2 v hv

private lemma IsCycleSubgraph.inc_of_mem_vertexSet (h : IsCycleSubgraph G C) {v : V}
    (hv : v ∈ V(C)) : ∃ e ∈ E(C), C.Inc e v := by
  have _ : Finite E(C) := h.finite_edgeSet.to_subtype
  have hne : C.incidenceSet v ≠ ∅ := fun hemp ↦ by
    have h0 := (C.degree_eq_zero_iff (C.finite_incidenceSet v)).mpr hemp
    have h2 := h.degree_eq_two hv; omega
  obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hne
  exact ⟨e, he.edge_mem, he⟩

/-- Every cycle subgraph has at least one edge. -/
lemma IsCycleSubgraph.edgeSet_nonempty (h : IsCycleSubgraph G C) : E(C).Nonempty := by
  obtain ⟨_, hv⟩ := h.connected.nonempty
  obtain ⟨e, he, -⟩ := h.inc_of_mem_vertexSet hv
  exact ⟨e, he⟩

/-- The vertex set of a cycle subgraph `C` of `G` consists precisely of the vertices of `G`
incident in `G` with some edge of `C`. -/
lemma IsCycleSubgraph.vertexSet_eq_inc (h : IsCycleSubgraph G C) :
    V(C) = {v ∈ V(G) | ∃ e ∈ E(C), G.Inc e v} := by
  ext v; simp only [mem_ofPred_eq]
  refine ⟨fun hv ↦ ?_, fun ⟨_, e, heC, hinc⟩ ↦ ((h.le.inc_congr heC).mpr hinc).vertex_mem⟩
  obtain ⟨e, heC, hinc⟩ := h.inc_of_mem_vertexSet hv
  exact ⟨h.le.vertexSet_mono hv, e, heC, hinc.mono h.le⟩

private lemma induce_restrict_inc_le (G : Graph V E) (S : Set E) :
    (G.restrict S).induce {v ∈ V(G) | ∃ e ∈ S, G.Inc e v} ≤ G :=
  (induce_le fun _ hv ↦ by simpa using hv.1).trans restrict_le

private lemma edgeSet_induce_restrict_inc {S : Set E} (hS : S ⊆ E(G)) :
    E((G.restrict S).induce {v ∈ V(G) | ∃ e ∈ S, G.Inc e v}) = S := by
  ext e; simp only [edgeSet_induce, restrict_isLink, mem_ofPred_eq]
  refine ⟨fun ⟨_, _, ⟨heS, _⟩, _, _⟩ ↦ heS, fun heS ↦ ?_⟩
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (hS heS)
  exact ⟨x, y, ⟨heS, hxy⟩, ⟨hxy.left_mem, e, heS, hxy.inc_left⟩,
    ⟨hxy.right_mem, e, heS, hxy.inc_right⟩⟩

/-- Two cycle subgraphs of `G` with the same edge set are equal. -/
lemma IsCycleSubgraph.ext_edgeSet (h₁ : IsCycleSubgraph G C₁) (h₂ : IsCycleSubgraph G C₂)
    (hE : E(C₁) = E(C₂)) : C₁ = C₂ :=
  (Compatible.of_le_le h₁.le h₂.le).ext (by rw [h₁.vertexSet_eq_inc, h₂.vertexSet_eq_inc, hE]) hE

private lemma support_tail_eq_support_of_closed_ne_nil {u : V} {p : G.Walk u u} (hp : p ≠ .nil) :
    {v | v ∈ p.support.tail} = {v | v ∈ p.support} := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons _ _ r =>
    ext v; simp only [Walk.support_cons, List.tail_cons, mem_ofPred_eq, List.mem_cons]
    exact ⟨Or.inr, fun h ↦ h.elim (fun hvu ↦ hvu ▸ r.end_mem_support) id⟩

private lemma isCycleSubgraph_walkGraph_of_isCycle {u : V} (hu : u ∈ V(G)) {p : G.Walk u u}
    (hp : p.IsCycle) : IsCycleSubgraph G (G.walkGraph p) := by
  classical
  let K := G.walkGraph p
  have hKG : K ≤ G := p.walkGraph_le hu
  have hKV : V(K) = (p.support.toFinset : Set V) := by ext; simp [K]
  have hKE : E(K) = (p.edges.toFinset : Set E) := by ext; simp [K]
  have hfinV : V(K).Finite := hKV ▸ p.support.toFinset.finite_toSet
  have hfinE : E(K).Finite := hKE ▸ p.edges.toFinset.finite_toSet
  have _ : Finite V(K) := hfinV.to_subtype
  have _ : Finite E(K) := hfinE.to_subtype
  obtain ⟨hp_ne, hp_ed_nodup, hp_tail_nodup⟩ := (Walk.isCycle_def p).mp hp
  have hpK_mem : ∀ e, e ∈ p.edges → e ∈ E(K) := fun e he ↦ (p.mem_edgeSet_walkGraph e).mpr he
  let q : K.Walk u u := p.transfer hKG hpK_mem
  have huK : u ∈ V(K) := by simp [K, p.start_mem_support]
  have hq_eul : q.IsEulerianTrail := (Walk.isEulerianTrail_def q).mpr
    ⟨(Walk.isTrail_def q).mpr (by simpa [q, Walk.edges_transfer] using hp_ed_nodup),
      fun e he ↦ by simpa [q, Walk.edges_transfer, K, p.mem_edgeSet_walkGraph] using he⟩
  have hKeven : K.IsEven :=
    (K.hasEulerianCircuit_iff.mp (K.hasEulerianCircuit_def.mpr ⟨u, huK, q, hq_eul⟩)).2.2
  have hEcard : E(K).ncard = p.length := by
    rw [hKE, ncard_coe_finset, List.toFinset_card_of_nodup hp_ed_nodup, p.length_edges]
  have hsupp_eq : (p.support.toFinset : Set V) = (p.support.tail.toFinset : Set V) := by
    ext v; simpa using (Set.ext_iff.mp (support_tail_eq_support_of_closed_ne_nil hp_ne) v).symm
  have hVcard : V(K).ncard = p.length := by
    rw [hKV, hsupp_eq, ncard_coe_finset, List.toFinset_card_of_nodup hp_tail_nodup,
      List.length_tail, p.length_support]; omega
  have hdeg_ge : ∀ v ∈ V(K), 2 ≤ K.degree v := fun v hv ↦ by
    obtain ⟨m, hm⟩ := (K.isEven_iff_forall_even_degree.mp hKeven) v hv
    have hne0 : K.degree v ≠ 0 := fun h0 ↦ by
      have hemp := (K.degree_eq_zero_iff (K.finite_incidenceSet v)).mp h0
      have hv_supp : v ∈ p.support := by simpa [K] using hv
      obtain ⟨e, he_ed, hincG⟩ : ∃ e ∈ p.edges, G.Inc e v := by
        cases p with
        | nil => exact (hp_ne rfl).elim
        | @cons _ z _ e hlink r =>
          have hmem_of_ne : ∀ {a b : V} (w : G.Walk a b),
              v ∈ w.support → v ≠ b → ∃ f ∈ w.edges, G.Inc f v := by
            intro a b w hw hvb
            induction w with
            | nil => simp only [Walk.support_nil, List.mem_singleton] at hw; exact (hvb hw).elim
            | @cons x z' y f hf s ih =>
              rw [Walk.support_cons, List.mem_cons] at hw
              rcases hw with rfl | hvs
              · exact ⟨f, by simp, hf.inc_left⟩
              · obtain ⟨g, hg, hinc⟩ := ih hvs hvb
                exact ⟨g, by simp [hg], hinc⟩
          by_cases hvu : v = u
          · exact ⟨e, by simp, hvu ▸ hlink.inc_left⟩
          · rw [Walk.support_cons, List.mem_cons] at hv_supp
            rcases hv_supp with rfl | hvr
            · exact (hvu rfl).elim
            · obtain ⟨f, hf, hinc⟩ := hmem_of_ne r hvr hvu
              exact ⟨f, by simp [hf], hinc⟩
      obtain ⟨w, hew⟩ := hincG
      have hfK : K.Inc e v := ⟨w, (Walk.walkGraph_isLink _ _ _ _).mpr ⟨hew, he_ed⟩⟩
      exact notMem_empty e (hemp ▸ (K.mem_incidenceSet v e).mpr hfK)
    omega
  refine ⟨hKG, p.connected_walkGraph, hfinV, hfinE, fun v hv ↦ ?_⟩
  have hsum := K.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
  have hsum2 : ∑ _x ∈ (toFinite V(K)).toFinset, 2 = 2 * V(K).ncard := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm, ← ncard_coe_finset, Finite.coe_toFinset]
  rw [hEcard, ← hVcard, ← hsum2] at hsum
  by_contra hne2
  exact absurd hsum (ne_of_gt (Finset.sum_lt_sum
    (fun x hx ↦ hdeg_ge x ((Finite.mem_toFinset _).mp hx))
    ⟨v, (Finite.mem_toFinset _).mpr hv, lt_of_le_of_ne (hdeg_ge v hv) (Ne.symm hne2)⟩))

/-- **Cycle Subgraph--Circuit Equivalence**: `C` is a cycle subgraph of `G` if and only if `E(C)`
is a circuit of `G.cycleMatroid` and `C` is reconstructed from `E(C)` on its incident vertices. -/
theorem isCycleSubgraph_iff_isCircuit :
    IsCycleSubgraph G C ↔
      G.cycleMatroid.IsCircuit E(C) ∧
        C = (G.restrict E(C)).induce {v ∈ V(G) | ∃ e ∈ E(C), G.Inc e v} := by
  classical
  refine ⟨fun hC ↦ ?_, fun ⟨hCirc, hCeq⟩ ↦ ?_⟩
  · have hCrec : C = (G.restrict E(C)).induce {v ∈ V(G) | ∃ e ∈ E(C), G.Inc e v} :=
      (Compatible.of_le_le hC.le (induce_restrict_inc_le G E(C))).ext
        (by rw [hC.vertexSet_eq_inc]; simp) (edgeSet_induce_restrict_inc hC.le.edgeSet_mono).symm
    have _ : Finite V(C) := hC.finite_vertexSet.to_subtype
    have _ : Finite E(C) := hC.finite_edgeSet.to_subtype
    have hEven : C.IsEven :=
      C.isEven_iff_forall_even_degree.mpr fun v hv ↦ hC.degree_eq_two hv ▸ even_two
    obtain ⟨u, hu, p, hp⟩ := C.hasEulerianCircuit_def.mp
      (C.hasEulerianCircuit_iff.mpr ⟨hC.connected.nonempty, hC.connected.isActiveConnected, hEven⟩)
    have hpE : {e | e ∈ p.edges} = E(C) := ((Walk.isEulerianTrail_iff_setOf_mem_edges_eq p).mp hp).2
    have hp_mem : E(C) ⊆ {e | e ∈ p.edges} := ((Walk.isEulerianTrail_def p).mp hp).2
    have hp_ne : p ≠ .nil := by
      intro hp0; subst hp0
      obtain ⟨e, he⟩ := hC.edgeSet_nonempty
      simpa using hp_mem he
    have hp_nodup_ed : p.edges.Nodup :=
      (Walk.isTrail_def p).mp ((Walk.isEulerianTrail_def p).mp hp).1
    have hEcard : E(C).ncard = p.length := by
      have heq : (p.edges.toFinset : Set E) = E(C) := by ext e; simp [← hpE]
      rw [← heq, ncard_coe_finset, List.toFinset_card_of_nodup hp_nodup_ed, p.length_edges]
    have hsum := C.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
    have hsumV : ∑ x ∈ (toFinite V(C)).toFinset, C.degree x = 2 * V(C).ncard := by
      rw [Finset.sum_congr rfl fun x hx ↦ hC.degree_eq_two ((Finite.mem_toFinset _).mp hx),
        Finset.sum_const, smul_eq_mul, mul_comm, ← ncard_coe_finset, Finite.coe_toFinset]
    have hVE : V(C).ncard = p.length := by omega
    have hsupp_V : {v | v ∈ p.support.tail} = V(C) := by
      rw [support_tail_eq_support_of_closed_ne_nil hp_ne]
      refine Subset.antisymm (fun v hv ↦ p.support_subset_vertexSet hu v hv) fun v hv ↦ ?_
      obtain ⟨e, heC, _, hew⟩ := hC.inc_of_mem_vertexSet hv
      exact p.mem_support_of_isLink_of_mem_edges hew (hp_mem heC)
    have hcard_tail : p.support.tail.dedup.length = p.support.tail.length := by
      rw [← List.card_toFinset]
      have hcoe : (p.support.tail.toFinset : Set V) = V(C) := by
        ext v; simpa using Set.ext_iff.mp hsupp_V v
      rw [← ncard_coe_finset, hcoe, hVE, List.length_tail, p.length_support]; omega
    have htail_nodup : p.support.tail.Nodup :=
      (List.dedup_sublist p.support.tail).eq_of_length hcard_tail ▸
        List.nodup_dedup p.support.tail
    have hp_cyc : p.IsCycle := (Walk.isCycle_def p).mpr ⟨hp_ne, hp_nodup_ed, htail_nodup⟩
    exact ⟨G.cycleMatroid_isCircuit_iff.mpr ⟨u, hC.le.vertexSet_mono hu, p.mapLe hC.le,
      (Walk.isCycle_mapLe hC.le p).mpr hp_cyc, by simpa [Walk.edges_mapLe_eq_edges] using hpE⟩,
      hCrec⟩
  · obtain ⟨u, hu, p, hp, hpE⟩ := G.cycleMatroid_isCircuit_iff.mp hCirc
    have hKp : IsCycleSubgraph G (G.walkGraph p) := isCycleSubgraph_walkGraph_of_isCycle hu hp
    have hKE : E(G.walkGraph p) = E(C) := by rw [p.edgeSet_walkGraph, hpE]
    have hCE : E(C) ⊆ E(G) := G.cycleMatroid_ground ▸ hCirc.subset_ground
    have hKC : G.walkGraph p = C := by
      rw [hCeq]
      exact (Compatible.of_le_le hKp.le (induce_restrict_inc_le G E(C))).ext
        (by rw [hKp.vertexSet_eq_inc, hKE]; simp) (by rw [hKE, edgeSet_induce_restrict_inc hCE])
    exact hKC ▸ hKp

/-- The type $\mathcal{C}(G)$ of cycle subgraphs of a multigraph `G`. -/
@[expose] def CycleSubgraph (G : Graph V E) : Type (max u v) :=
  {C : Graph V E // IsCycleSubgraph G C}

@[ext] lemma CycleSubgraph.ext {C₁ C₂ : CycleSubgraph G} (h : C₁.1 = C₂.1) : C₁ = C₂ :=
  Subtype.ext h

lemma CycleSubgraph.ext_edgeSet {C₁ C₂ : CycleSubgraph G} (h : E(C₁.1) = E(C₂.1)) : C₁ = C₂ :=
  Subtype.ext (C₁.2.ext_edgeSet C₂.2 h)

/-- Canonical bijection between cycle subgraphs `CycleSubgraph G` and circuits of
`G.cycleMatroid`, sending each cycle subgraph `C` to its edge set `E(C)`. -/
noncomputable def cycleSubgraphCircuitEquiv (G : Graph V E) :
    CycleSubgraph G ≃ {S : Set E // G.cycleMatroid.IsCircuit S} where
  toFun C := ⟨E(C.1), (isCycleSubgraph_iff_isCircuit.mp C.2).1⟩
  invFun S := ⟨(G.restrict S.1).induce {v ∈ V(G) | ∃ e ∈ S.1, G.Inc e v}, by
    have hE := edgeSet_induce_restrict_inc (G.cycleMatroid_ground ▸ S.2.subset_ground)
    exact isCycleSubgraph_iff_isCircuit.mpr ⟨by rw [hE]; exact S.2, by simp only [hE]⟩⟩
  left_inv C := Subtype.ext (isCycleSubgraph_iff_isCircuit.mp C.2).2.symm
  right_inv S := Subtype.ext
    (edgeSet_induce_restrict_inc (G.cycleMatroid_ground ▸ S.2.subset_ground))

@[simp, grind =] lemma cycleSubgraphCircuitEquiv_apply (G : Graph V E) (C : CycleSubgraph G) :
    (cycleSubgraphCircuitEquiv G C : Set E) = E(C.1) := by rfl

@[simp, grind =] lemma cycleSubgraphCircuitEquiv_symm_apply (G : Graph V E)
    (S : {S : Set E // G.cycleMatroid.IsCircuit S}) :
    E(((cycleSubgraphCircuitEquiv G).symm S).1) = S.1 :=
  edgeSet_induce_restrict_inc (G.cycleMatroid_ground ▸ S.2.subset_ground)

/-- A multigraph with finitely many edges has finitely many cycle subgraphs. -/
instance instFiniteCycleSubgraph [Finite E(G)] : Finite (CycleSubgraph G) := by
  have hfin : ({S : Set E | G.cycleMatroid.IsCircuit S}).Finite :=
    (Set.toFinite E(G)).powerset.subset fun _ hS ↦
      G.cycleMatroid_ground ▸ (mem_ofPred.mp hS).subset_ground
  have _ : Finite {S : Set E | G.cycleMatroid.IsCircuit S} := hfin.to_subtype
  exact Finite.of_equiv _ ((Equiv.subtypeEquivRight fun _ ↦ mem_ofPred).trans
    (cycleSubgraphCircuitEquiv G).symm)

/-- For `C ≤ H ≤ G`, `C` is a cycle subgraph of `G` if and only if `C` is a cycle subgraph of
`H`. -/
lemma IsCycleSubgraph.mono_of_le (hHG : H ≤ G) (hCH : C ≤ H) :
    IsCycleSubgraph G C ↔ IsCycleSubgraph H C := by
  simp only [isCycleSubgraph_def]
  exact ⟨fun ⟨_, hc, hV, hE, hd⟩ ↦ ⟨hCH, hc, hV, hE, hd⟩,
    fun ⟨_, hc, hV, hE, hd⟩ ↦ ⟨hCH.trans hHG, hc, hV, hE, hd⟩⟩

/-- Push a cycle subgraph along a subgraph inclusion `H ≤ G`. -/
def CycleSubgraph.ofSubgraph (hHG : H ≤ G) (C : CycleSubgraph H) : CycleSubgraph G :=
  ⟨C.1, (IsCycleSubgraph.mono_of_le hHG C.2.le).mpr C.2⟩

@[simp, grind =] lemma CycleSubgraph.coe_ofSubgraph (hHG : H ≤ G) (C : CycleSubgraph H) :
    (CycleSubgraph.ofSubgraph hHG C).1 = C.1 := by rfl

/-- Cycle subgraph `Graph.bouquet v {e}` associated to a loop `G.IsLoopAt e v`. -/
def loopCycleSubgraph {e : E} {v : V} (h : G.IsLoopAt e v) : CycleSubgraph G :=
  ⟨Graph.bouquet v {e}, isCycleSubgraph_def.mpr
    ⟨⟨by rw [vertexSet_bouquet, singleton_subset_iff]; exact h.vertex_mem,
      fun f x y hf ↦ by
        rw [bouquet_isLink, mem_singleton_iff] at hf
        rcases hf with ⟨hfe, hxv, hyv⟩; subst hfe; subst hxv; subst hyv
        exact isLink_self_iff.mpr h⟩,
     connected_of_vertexSet_eq_singleton (vertexSet_bouquet v {e}),
     by simp, by simp,
     fun u hu ↦ by
       rcases mem_singleton_iff.mp (vertexSet_bouquet v {e} ▸ hu) with rfl
       rw [degree_bouquet u (finite_singleton e), ncard_singleton]⟩⟩

lemma loopCycleSubgraph_def {e : E} {v : V} (h : G.IsLoopAt e v) :
    (loopCycleSubgraph h).1 = Graph.bouquet v {e} := by rfl

@[simp, grind =] lemma edgeSet_loopCycleSubgraph {e : E} {v : V} (h : G.IsLoopAt e v) :
    E((loopCycleSubgraph h).1) = {e} := by rw [loopCycleSubgraph_def]; simp

@[simp, grind =] lemma vertexSet_loopCycleSubgraph {e : E} {v : V} (h : G.IsLoopAt e v) :
    V((loopCycleSubgraph h).1) = {v} := by rw [loopCycleSubgraph_def]; simp

/-- Add an edge `e` of `G` to a subgraph `H` on vertex set `V(H)`. -/
def addEdge (G H : Graph V E) (e : E) : Graph V E :=
  (G.restrict (insert e E(H))).induce V(H)

lemma addEdge_def (G H : Graph V E) (e : E) :
    addEdge G H e = (G.restrict (insert e E(H))).induce V(H) := by rfl

@[simp, grind =] lemma vertexSet_addEdge (G H : Graph V E) (e : E) :
    V(addEdge G H e) = V(H) := by simp [addEdge_def]

lemma addEdge_le (hHG : H ≤ G) (e : E) : addEdge G H e ≤ G :=
  addEdge_def G H e ▸ (induce_le (by simpa using hHG.vertexSet_mono)).trans restrict_le

lemma le_addEdge (hHG : H ≤ G) (e : E) : H ≤ addEdge G H e :=
  ⟨by simp, fun _ _ _ hf ↦ by
    simp only [addEdge_def, induce_isLink, restrict_isLink, mem_insert_iff]
    exact ⟨⟨Or.inr hf.edge_mem, hf.mono hHG⟩, hf.left_mem, hf.right_mem⟩⟩

/-- When `H ≤ G` contains both endpoints of `G.IsLink e u w`, `E(addEdge G H e) = insert e E(H)`. -/
lemma edgeSet_addEdge_of_isLink (hHG : H ≤ G) {e : E} {u w : V} (he : G.IsLink e u w)
    (hu : u ∈ V(H)) (hw : w ∈ V(H)) : E(addEdge G H e) = insert e E(H) := by
  ext f; simp only [addEdge_def, edgeSet_induce, restrict_isLink, mem_insert_iff, mem_ofPred_eq]
  refine ⟨fun ⟨_, _, ⟨hf, _⟩, _, _⟩ ↦ hf, fun hf ↦ ?_⟩
  rcases hf with rfl | hfH
  · exact ⟨u, w, ⟨Or.inl rfl, he⟩, hu, hw⟩
  · obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet hfH
    exact ⟨x, y, ⟨Or.inr hfH, hxy.mono hHG⟩, hxy.left_mem, hxy.right_mem⟩

/-- For a spanning subgraph `H ≤s G`, `addEdge G H e = G.restrict (insert e E(H))`. -/
lemma addEdge_eq_restrict_of_isSpanningSubgraph (hHG : H ≤s G) (e : E) :
    addEdge G H e = G.restrict (insert e E(H)) := by
  rw [addEdge_def, hHG.vertexSet_eq, ← vertexSet_restrict G (insert e E(H)), induce_vertexSet]

end CycleSubgraphs

/-! ### Cycle Assignings, Subgraph/Minor Assignings, Compatibility, and Polynomials -/

section AssigningsAndPolynomials

variable {V : Type u} {E : Type v} {G H : Graph V E}

/-- An assigning of a multigraph `G` is a `{0, 1}`-valued map on `CycleSubgraph G`. -/
abbrev Assigning (G : Graph V E) : Type (max u v) := CycleSubgraph G → Fin 2

/-- Restrict an assigning `α` of `G` along a subgraph inclusion `H ≤ G`. -/
def restrictAssigning (hHG : H ≤ G) (α : Assigning G) : Assigning H :=
  fun C ↦ α (CycleSubgraph.ofSubgraph hHG C)

lemma restrictAssigning_def (hHG : H ≤ G) (α : Assigning G) :
    restrictAssigning hHG α = fun C ↦ α (CycleSubgraph.ofSubgraph hHG C) := by rfl

@[simp, grind =] lemma restrictAssigning_apply (hHG : H ≤ G) (α : Assigning G)
    (C : CycleSubgraph H) : restrictAssigning hHG α C = α (CycleSubgraph.ofSubgraph hHG C) := by
  rfl

/-- Induced assigning $\alpha_{G - e}$ on the edge-deletion minor `G.deleteEdges {e}`. -/
def deleteEdgeAssigning (G : Graph V E) (e : E) (α : Assigning G) :
    Assigning (G.deleteEdges {e}) :=
  restrictAssigning Graph.deleteEdges_le α

lemma deleteEdgeAssigning_def (G : Graph V E) (e : E) (α : Assigning G) :
    deleteEdgeAssigning G e α = restrictAssigning Graph.deleteEdges_le α := by rfl

@[simp, grind =] lemma deleteEdgeAssigning_apply (G : Graph V E) (e : E) (α : Assigning G)
    (C : CycleSubgraph (G.deleteEdges {e})) :
    deleteEdgeAssigning G e α C = α (CycleSubgraph.ofSubgraph Graph.deleteEdges_le C) := by rfl

private lemma isCircuit_insert_of_contract_not_isCircuit {e : E}
    (C' : CycleSubgraph (G.contractEdges {e})) (hnot : ¬ G.cycleMatroid.IsCircuit E(C'.1)) :
    G.cycleMatroid.IsCircuit (insert e E(C'.1)) := by
  have hC' : (G.cycleMatroid ／ {e}).IsCircuit E(C'.1) :=
    G.cycleMatroid_contractEdges {e} ▸ (isCycleSubgraph_iff_isCircuit.mp C'.2).1
  obtain ⟨C₀, hC₀, hsub₁, hsub₂⟩ := hC'.exists_subset_isCircuit_of_contract
  suffices hEq : C₀ = insert e E(C'.1) from hEq ▸ hC₀
  refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · exact (hsub₂ hx).elim (mem_insert_of_mem e) fun hxe ↦
      mem_singleton_iff.mp hxe ▸ mem_insert e E(C'.1)
  · rcases mem_insert_iff.mp hx with hxe | hxS
    · rw [hxe]
      by_contra heC₀
      have hC₀_eq : C₀ = E(C'.1) := Subset.antisymm
        (fun z hz ↦ (hsub₂ hz).resolve_right fun hze ↦ heC₀ (mem_singleton_iff.mp hze ▸ hz)) hsub₁
      exact hnot (hC₀_eq ▸ hC₀)
    · exact hsub₁ hxS

/-- Induced assigning $\alpha_{G / e}$ on the edge-contraction minor `G.contractEdges {e}`, sending
each cycle `C'` of `G / {e}` to `α C` where `E(C) = E(C')` (if `E(C')` is already a circuit of `G`)
or `E(C) = insert e E(C')` (when `C'` arises by contracting `e` inside a cycle `C` containing `e`).
-/
noncomputable def contractEdgeAssigning (G : Graph V E) (e : E) (α : Assigning G) :
    Assigning (G.contractEdges {e}) := by
  classical
  exact fun C' ↦
    if hS : G.cycleMatroid.IsCircuit E(C'.1) then
      α ((cycleSubgraphCircuitEquiv G).symm ⟨E(C'.1), hS⟩)
    else
      α ((cycleSubgraphCircuitEquiv G).symm
        ⟨insert e E(C'.1), isCircuit_insert_of_contract_not_isCircuit C' hS⟩)

/-- When `E(C'.1)` is already a circuit of `G.cycleMatroid`, `contractEdgeAssigning` evaluates `α`
on the cycle of `G` with edge set `E(C'.1)`. -/
@[simp] theorem contractEdgeAssigning_of_isCircuit {e : E} {α : Assigning G}
    {C' : CycleSubgraph (G.contractEdges {e})} (hS : G.cycleMatroid.IsCircuit E(C'.1)) :
    contractEdgeAssigning G e α C' =
      α ((cycleSubgraphCircuitEquiv G).symm ⟨E(C'.1), hS⟩) := by
  classical
  simp only [contractEdgeAssigning, dite_eq_left_of_eq_true (eq_true hS)]

/-- When `insert e E(C'.1)` is a circuit of `G.cycleMatroid`, `contractEdgeAssigning` evaluates `α`
on the cycle of `G` with edge set `insert e E(C'.1)`. -/
@[simp] theorem contractEdgeAssigning_of_insert_isCircuit {e : E} {α : Assigning G}
    {C' : CycleSubgraph (G.contractEdges {e})}
    (hSe : G.cycleMatroid.IsCircuit (insert e E(C'.1))) :
    contractEdgeAssigning G e α C' =
      α ((cycleSubgraphCircuitEquiv G).symm ⟨insert e E(C'.1), hSe⟩) := by
  classical
  have he_not : e ∉ E(C'.1) := fun heC' ↦
    (G.edgeSet_contractEdges {e} ▸ C'.2.le.edgeSet_mono heC').2 (mem_singleton e)
  have hnotS : ¬ G.cycleMatroid.IsCircuit E(C'.1) := fun hS ↦
    he_not ((hS.eq_of_subset_isCircuit hSe (subset_insert e _)) ▸ mem_insert e _)
  simp only [contractEdgeAssigning, dite_eq_right_of_eq_false (eq_false hnotS)]

/-- For a cycle `C` of `G` not containing `e` whose edge set equals `E(C'.1)` in `G / {e}`,
`contractEdgeAssigning G e α C' = α C`. -/
theorem contractEdgeAssigning_eq_of_edgeSet_eq {e : E} {α : Assigning G}
    {C : CycleSubgraph G} {C' : CycleSubgraph (G.contractEdges {e})} (hE : E(C'.1) = E(C.1)) :
    contractEdgeAssigning G e α C' = α C := by
  rw [contractEdgeAssigning_of_isCircuit (hE ▸ (isCycleSubgraph_iff_isCircuit.mp C.2).1)]
  exact congrArg α (CycleSubgraph.ext_edgeSet (by simp [hE]))

/-- For a cycle `C` of `G` with `e ∈ E(C)` and `E(C'.1) = E(C) \ {e}` in `G / {e}`,
`contractEdgeAssigning G e α C' = α C`. -/
theorem contractEdgeAssigning_eq_of_edgeSet_eq_sdiff {e : E} {α : Assigning G}
    {C : CycleSubgraph G} {C' : CycleSubgraph (G.contractEdges {e})}
    (he : e ∈ E(C.1)) (hE : E(C'.1) = E(C.1) \ {e}) :
    contractEdgeAssigning G e α C' = α C := by
  have hins : insert e E(C'.1) = E(C.1) := by rw [hE, insert_sdiff_singleton, insert_eq_of_mem he]
  rw [contractEdgeAssigning_of_insert_isCircuit (hins ▸ (isCycleSubgraph_iff_isCircuit.mp C.2).1)]
  exact congrArg α (CycleSubgraph.ext_edgeSet (by simp [hins]))

/-- When `e` is a loop of `G`, every circuit of `G / {e}` is already a circuit of `G`. -/
lemma isCircuit_of_contract_isLoopAt {e : E} {v : V} (hl : G.IsLoopAt e v)
    (C' : CycleSubgraph (G.contractEdges {e})) : G.cycleMatroid.IsCircuit E(C'.1) := by
  by_contra hnot
  have hSe := isCircuit_insert_of_contract_not_isCircuit C' hnot
  have heLoop : G.cycleMatroid.IsCircuit {e} :=
    singleton_isCircuit.mpr (G.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨v, hl⟩)
  have hEq := heLoop.eq_of_subset_isCircuit hSe (singleton_subset_iff.mpr (mem_insert e _))
  obtain ⟨f, hf⟩ := C'.2.edgeSet_nonempty
  have hfe : f = e := mem_singleton_iff.mp (hEq.symm ▸ mem_insert_of_mem e hf)
  exact (G.edgeSet_contractEdges {e} ▸ C'.2.le.edgeSet_mono hf).2 (mem_singleton_iff.mpr hfe)

/-- A multigraph `G` is `α`-compatible if `α C = 0` for every cycle subgraph `C` of `G`. -/
def IsAlphaCompatible (G : Graph V E) (α : Assigning G) : Prop := ∀ C : CycleSubgraph G, α C = 0

lemma isAlphaCompatible_def (G : Graph V E) (α : Assigning G) :
    IsAlphaCompatible G α ↔ ∀ C : CycleSubgraph G, α C = 0 := by rfl

@[simp, grind =] lemma isAlphaCompatible_iff (G : Graph V E) (α : Assigning G) :
    IsAlphaCompatible G α ↔ ∀ C : CycleSubgraph G, α C = 0 := by rfl

/-- A subgraph `H` of `G` is an `α`-compatible subgraph if `H ≤ G` and the restricted assigning
`restrictAssigning hHG α` vanishes on all cycles of `H`. -/
def IsAlphaCompatibleSubgraph (G : Graph V E) (α : Assigning G) (H : Graph V E) : Prop :=
  ∃ hHG : H ≤ G, IsAlphaCompatible H (restrictAssigning hHG α)

lemma isAlphaCompatibleSubgraph_def (G : Graph V E) (α : Assigning G) (H : Graph V E) :
    IsAlphaCompatibleSubgraph G α H ↔
      ∃ hHG : H ≤ G, IsAlphaCompatible H (restrictAssigning hHG α) := by rfl

@[simp, grind =] lemma isAlphaCompatibleSubgraph_iff {α : Assigning G} :
    IsAlphaCompatibleSubgraph G α H ↔ H ≤ G ∧ ∀ C : CycleSubgraph G, C.1 ≤ H → α C = 0 := by
  rw [isAlphaCompatibleSubgraph_def]
  refine ⟨fun ⟨hHG, hcompat⟩ ↦ ⟨hHG, fun C hCH ↦ ?_⟩, fun ⟨hHG, hall⟩ ↦ ⟨hHG, ?_⟩⟩
  · let CH : CycleSubgraph H := ⟨C.1, (IsCycleSubgraph.mono_of_le hHG hCH).mp C.2⟩
    simpa [show CycleSubgraph.ofSubgraph hHG CH = C from Subtype.ext rfl] using
      (isAlphaCompatible_iff _ _).mp hcompat CH
  · exact (isAlphaCompatible_iff _ _).mpr fun C ↦ hall (CycleSubgraph.ofSubgraph hHG C) C.2.le

/-- A subgraph `H` of `G` is an `α`-compatible spanning subgraph if `H ≤s G` and `H` is an
`α`-compatible subgraph of `G`. -/
def IsAlphaCompatibleSpanning (G : Graph V E) (α : Assigning G) (H : Graph V E) : Prop :=
  H ≤s G ∧ IsAlphaCompatibleSubgraph G α H

lemma isAlphaCompatibleSpanning_def (G : Graph V E) (α : Assigning G) (H : Graph V E) :
    IsAlphaCompatibleSpanning G α H ↔ H ≤s G ∧ IsAlphaCompatibleSubgraph G α H := by rfl

@[simp, grind =] lemma isAlphaCompatibleSpanning_iff {α : Assigning G} :
    IsAlphaCompatibleSpanning G α H ↔ H ≤s G ∧ ∀ C : CycleSubgraph G, C.1 ≤ H → α C = 0 := by
  rw [isAlphaCompatibleSpanning_def, isAlphaCompatibleSubgraph_iff]
  exact ⟨fun ⟨hs, _, hc⟩ ↦ ⟨hs, hc⟩, fun ⟨hs, hc⟩ ↦ ⟨hs, hs.le, hc⟩⟩

private lemma eq_restrict_edgeSet_of_isSpanningSubgraph (hHG : H ≤s G) : H = G.restrict E(H) :=
  (Compatible.of_le_le hHG.le restrict_le).ext (by simp [hHG.vertexSet_eq])
    (by rw [edgeSet_restrict, inter_eq_right.mpr hHG.le.edgeSet_mono])

/-- Bijection between `α`-compatible spanning subgraphs of `G` and `α`-compatible edge subsets
`S ⊆ E(G)` via `H ↦ E(H)` and `S ↦ G.restrict S`. -/
def alphaCompatibleSpanningEquiv (G : Graph V E) (α : Assigning G) :
    {H : Graph V E // IsAlphaCompatibleSpanning G α H} ≃
      {S : Set E // S ⊆ E(G) ∧ IsAlphaCompatible (G.restrict S) (restrictAssigning restrict_le α)}
    where
  toFun H := ⟨E(H.1), (isAlphaCompatibleSpanning_iff.mp H.2).1.le.edgeSet_mono, by
    obtain ⟨hs, hc⟩ := isAlphaCompatibleSpanning_iff.mp H.2
    have hEq := eq_restrict_edgeSet_of_isSpanningSubgraph hs
    exact (isAlphaCompatible_iff _ _).mpr fun C ↦
      hc (CycleSubgraph.ofSubgraph restrict_le C) (C.2.le.trans hEq.ge)⟩
  invFun S := ⟨G.restrict S.1, isAlphaCompatibleSpanning_iff.mpr
    ⟨G.restrict_isSpanningSubgraph S.1, fun C hCS ↦ by
      let CS : CycleSubgraph (G.restrict S.1) :=
        ⟨C.1, (IsCycleSubgraph.mono_of_le restrict_le hCS).mp C.2⟩
      simpa [show CycleSubgraph.ofSubgraph restrict_le CS = C from Subtype.ext rfl] using
        (isAlphaCompatible_iff _ _).mp S.2.2 CS⟩⟩
  left_inv H := Subtype.ext
    (eq_restrict_edgeSet_of_isSpanningSubgraph (isAlphaCompatibleSpanning_iff.mp H.2).1).symm
  right_inv S := Subtype.ext (by dsimp only; rw [edgeSet_restrict, inter_eq_right.mpr S.2.1])

@[simp, grind =] lemma alphaCompatibleSpanningEquiv_apply (G : Graph V E) (α : Assigning G)
    (H : {H : Graph V E // IsAlphaCompatibleSpanning G α H}) :
    (alphaCompatibleSpanningEquiv G α H : Set E) = E(H.1) := by rfl

@[simp, grind =] lemma alphaCompatibleSpanningEquiv_symm_apply (G : Graph V E) (α : Assigning G)
    (S : {S : Set E // S ⊆ E(G) ∧
      IsAlphaCompatible (G.restrict S) (restrictAssigning restrict_le α)}) :
    ((alphaCompatibleSpanningEquiv G α).symm S : Graph V E) = G.restrict S.1 := by rfl

/-- On an edge-finite multigraph, there are finitely many `α`-compatible spanning subgraphs. -/
instance instFiniteAlphaCompatibleSpanning [Finite E(G)] {α : Assigning G} :
    Finite {H : Graph V E // IsAlphaCompatibleSpanning G α H} := by
  have hfin : ({S : Set E | S ⊆ E(G) ∧
      IsAlphaCompatible (G.restrict S) (restrictAssigning restrict_le α)}).Finite :=
    (Set.toFinite E(G)).powerset.subset fun _ hS ↦ (mem_ofPred.mp hS).1
  have _ : Finite {S : Set E | S ⊆ E(G) ∧
      IsAlphaCompatible (G.restrict S) (restrictAssigning restrict_le α)} := hfin.to_subtype
  exact Finite.of_equiv _ ((Equiv.subtypeEquivRight fun _ ↦ mem_ofPred).trans
    (alphaCompatibleSpanningEquiv G α).symm)

/-- The graphic rank $r(G) = |V(G)| - c(G)$ of a multigraph `G`. -/
noncomputable def graphRank (G : Graph V E) : ℕ := V(G).ncard - G.componentCount

lemma graphRank_def (G : Graph V E) : graphRank G = V(G).ncard - G.componentCount := by rfl

@[simp, grind =] lemma graphRank_eq_cycleMatroid_rank (G : Graph V E) [Finite V(G)] :
    graphRank G = G.cycleMatroid.rank := by rw [graphRank_def, G.cycleMatroid_rank_eq]

/-- The cycle-assigning polynomial $P(G, \alpha; X) = \sum_H (-1)^{|E(H)|} X^{c(H)}$ of `G`
summed over all `α`-compatible spanning subgraphs `H` of `G`. -/
noncomputable def cycleAssigningPoly (G : Graph V E) (α : Assigning G) : Polynomial ℤ :=
  ∑ᶠ H : {H : Graph V E // IsAlphaCompatibleSpanning G α H},
    (-1 : Polynomial ℤ) ^ E(H.1).ncard * Polynomial.X ^ H.1.componentCount

lemma cycleAssigningPoly_def (G : Graph V E) (α : Assigning G) :
    cycleAssigningPoly G α =
      ∑ᶠ H : {H : Graph V E // IsAlphaCompatibleSpanning G α H},
        (-1 : Polynomial ℤ) ^ E(H.1).ncard * Polynomial.X ^ H.1.componentCount := by rfl

/-- Edge-subset expansion of `cycleAssigningPoly G α` over `S ⊆ E(G)` such that `G.restrict S` is
`α`-compatible. -/
theorem cycleAssigningPoly_eq_finsum_edgeSubset (G : Graph V E) (α : Assigning G) :
    cycleAssigningPoly G α =
      ∑ᶠ S : {S : Set E // S ⊆ E(G) ∧
          IsAlphaCompatible (G.restrict S) (restrictAssigning restrict_le α)},
        (-1 : Polynomial ℤ) ^ S.1.ncard * Polynomial.X ^ (G.restrict S.1).componentCount := by
  rw [cycleAssigningPoly_def, ← finsum_comp_equiv (alphaCompatibleSpanningEquiv G α).symm]
  exact finsum_congr fun S ↦ by simp [inter_eq_right.mpr S.2.1]

/-- The $\alpha$-assigning (tension-assigning) polynomial
$\tau(G, \alpha; X) = \sum_H (-1)^{|E(H)|} X^{r(G) - (|V(G)| - c(H))}$ of `G`. -/
noncomputable def tensionAssigningPoly (G : Graph V E) (α : Assigning G) : Polynomial ℤ :=
  ∑ᶠ H : {H : Graph V E // IsAlphaCompatibleSpanning G α H},
    (-1 : Polynomial ℤ) ^ E(H.1).ncard *
      Polynomial.X ^ (graphRank G - (V(G).ncard - H.1.componentCount))

lemma tensionAssigningPoly_def (G : Graph V E) (α : Assigning G) :
    tensionAssigningPoly G α =
      ∑ᶠ H : {H : Graph V E // IsAlphaCompatibleSpanning G α H},
        (-1 : Polynomial ℤ) ^ E(H.1).ncard *
          Polynomial.X ^ (graphRank G - (V(G).ncard - H.1.componentCount)) := by rfl

/-- Edge-subset expansion of `tensionAssigningPoly G α` over `S ⊆ E(G)` such that `G.restrict S` is
`α`-compatible. -/
theorem tensionAssigningPoly_eq_finsum_edgeSubset (G : Graph V E) (α : Assigning G) :
    tensionAssigningPoly G α =
      ∑ᶠ S : {S : Set E // S ⊆ E(G) ∧
          IsAlphaCompatible (G.restrict S) (restrictAssigning restrict_le α)},
        (-1 : Polynomial ℤ) ^ S.1.ncard *
          Polynomial.X ^ (graphRank G - (V(G).ncard - (G.restrict S.1).componentCount)) := by
  rw [tensionAssigningPoly_def, ← finsum_comp_equiv (alphaCompatibleSpanningEquiv G α).symm]
  exact finsum_congr fun S ↦ by simp [inter_eq_right.mpr S.2.1]

lemma componentCount_le_of_isSpanningSubgraph [Finite V(G)] (hHG : H ≤s G) :
    G.componentCount ≤ H.componentCount := by
  have _ : Finite V(H) := hHG.vertexSet_eq.symm ▸ ‹Finite V(G)›
  rw [G.componentCount_def, H.componentCount_def]
  refine Nat.card_le_card_of_surjective (ConnectedComponent.mapOfLE hHG.le) fun D ↦ ?_
  obtain ⟨x, hxD⟩ := D.property.nonempty
  have hxG : x ∈ V(G) := D.property.le.vertexSet_mono hxD
  have hxH : x ∈ V(H) := hHG.vertexSet_eq.symm ▸ hxG
  exact ⟨H.connectedComponentOf x hxH, by
    rw [ConnectedComponent.mapOfLE_connectedComponentOf hHG.le hxH,
      ← D.eq_connectedComponentOf hxD]⟩

lemma componentCount_le_ncard_vertexSet_of_isSpanningSubgraph [Finite V(G)] (hHG : H ≤s G) :
    H.componentCount ≤ V(G).ncard := by
  have _ : Finite V(H) := hHG.vertexSet_eq.symm ▸ ‹Finite V(G)›
  simpa [hHG.vertexSet_eq] using H.componentCount_le_ncard_vertexSet

lemma graphRank_sub_of_isSpanningSubgraph [Finite V(G)] (hHG : H ≤s G) :
    graphRank G - (V(G).ncard - H.componentCount) = H.componentCount - G.componentCount := by
  have h₁ := componentCount_le_of_isSpanningSubgraph hHG
  have h₂ := componentCount_le_ncard_vertexSet_of_isSpanningSubgraph hHG
  rw [graphRank_def]; omega

/-- **Divisor Identity**: for any vertex-finite multigraph `G` and assigning `α`,
`cycleAssigningPoly G α = X ^ G.componentCount * tensionAssigningPoly G α`. -/
theorem cycleAssigningPoly_eq_X_pow_mul_tensionAssigningPoly (G : Graph V E) [Finite V(G)]
    (α : Assigning G) :
    cycleAssigningPoly G α = Polynomial.X ^ G.componentCount * tensionAssigningPoly G α := by
  rw [cycleAssigningPoly_def, tensionAssigningPoly_def, mul_finsum]
  refine finsum_congr fun H ↦ ?_
  have hs := (isAlphaCompatibleSpanning_iff.mp H.2).1
  rw [graphRank_sub_of_isSpanningSubgraph hs, mul_left_comm, ← pow_add,
    Nat.add_sub_of_le (componentCount_le_of_isSpanningSubgraph hs)]

end AssigningsAndPolynomials

/-! ### Group Colorings, Signed Incidence Entries, Cycle Chains, and Admissibility -/

section GroupColoringsAndAdmissibility

variable {V : Type u} {E : Type v}

/-- A vertex coloring `c : V(G) → A` is an `(A, f)`-coloring of `G` under orientation `D` if
`c (D.head e) - c (D.tail e) ≠ f e` for every edge `e : E(G)`. -/
def IsGroupColoring {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation)
    (f : E(G) → A) (c : V(G) → A) : Prop :=
  ∀ e : E(G), c (D.head e) - c (D.tail e) ≠ f e

lemma isGroupColoring_def {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation)
    (f : E(G) → A) (c : V(G) → A) :
    IsGroupColoring G D f c ↔ ∀ e : E(G), c (D.head e) - c (D.tail e) ≠ f e := by rfl

@[simp, grind =] lemma isGroupColoring_iff {A : Type*} [AddCommGroup A] (G : Graph V E)
    (D : G.Orientation) (f : E(G) → A) (c : V(G) → A) :
    IsGroupColoring G D f c ↔ ∀ e : E(G), c (D.head e) - c (D.tail e) ≠ f e := by rfl

/-- Number $P(D(G), f; A)$ of `(A, f)`-colorings of `G` under orientation `D`. -/
noncomputable def groupColoringCount {A : Type*} [AddCommGroup A] (G : Graph V E)
    (D : G.Orientation) (f : E(G) → A) : ℕ :=
  {c : V(G) → A | IsGroupColoring G D f c}.ncard

lemma groupColoringCount_def {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation)
    (f : E(G) → A) :
    groupColoringCount G D f = {c : V(G) → A | IsGroupColoring G D f c}.ncard := by rfl

/-- `G` is `A`-colorable under orientation `D` if an `(A, f)`-coloring exists for every
`f : E(G) → A`. -/
def IsGroupColorable (G : Graph V E) (D : G.Orientation) (A : Type*) [AddCommGroup A] : Prop :=
  ∀ f : E(G) → A, ∃ c : V(G) → A, IsGroupColoring G D f c

lemma isGroupColorable_def (G : Graph V E) (D : G.Orientation) (A : Type*) [AddCommGroup A] :
    IsGroupColorable G D A ↔ ∀ f : E(G) → A, ∃ c : V(G) → A, IsGroupColoring G D f c := by rfl

@[simp, grind =] lemma isGroupColorable_iff (G : Graph V E) (D : G.Orientation) (A : Type*)
    [AddCommGroup A] :
    IsGroupColorable G D A ↔ ∀ f : E(G) → A, ∃ c : V(G) → A, IsGroupColoring G D f c := by rfl

/-- Relative edge sign `±1` comparing two orientations `D` and `D'` of `G` (`1` where `D` and `D'`
agree, `-1` where `D'` reverses `D`). -/
noncomputable def orientationSign {G : Graph V E} (D D' : G.Orientation) (e : E(G)) : ℤ := by
  classical
  exact if D.tail e = D'.tail e ∧ D.head e = D'.head e then 1 else -1

private lemma orientationSign_mul_self {G : Graph V E} (D D' : G.Orientation) (e : E(G)) :
    orientationSign D D' e * orientationSign D D' e = 1 := by
  classical
  simp only [orientationSign]; split_ifs <;> norm_num

private lemma orientationSign_head_sub_tail {A : Type*} [AddCommGroup A] {G : Graph V E}
    (D D' : G.Orientation) (c : V(G) → A) (e : E(G)) :
    c (D'.head e) - c (D'.tail e) = orientationSign D D' e • (c (D.head e) - c (D.tail e)) := by
  classical
  simp only [orientationSign]
  split_ifs with h
  · rw [← h.1, ← h.2, one_smul]
  · rcases D.tail_eq_and_head_eq_or_tail_eq_and_head_eq D' e with h' | h'
    · exact (h h').elim
    · rw [← h'.1, ← h'.2, neg_one_smul, neg_sub]

lemma isGroupColoring_orientationSign_iff {A : Type*} [AddCommGroup A] {G : Graph V E}
    (D D' : G.Orientation) (f : E(G) → A) (c : V(G) → A) :
    IsGroupColoring G D' (fun e ↦ orientationSign D D' e • f e) c ↔ IsGroupColoring G D f c := by
  simp only [isGroupColoring_iff]
  refine forall_congr' fun e ↦ not_congr ?_
  rw [orientationSign_head_sub_tail D D' c e]
  refine ⟨fun h ↦ ?_, congrArg (orientationSign D D' e • ·)⟩
  simpa only [smul_smul, orientationSign_mul_self, one_smul] using
    congrArg (orientationSign D D' e • ·) h

/-- `A`-colorability of `G` is independent of the chosen orientation `D`. -/
theorem isGroupColorable_iff_of_orientation {A : Type*} [AddCommGroup A] {G : Graph V E}
    (D D' : G.Orientation) : IsGroupColorable G D A ↔ IsGroupColorable G D' A := by
  have haux : ∀ (O₁ O₂ : G.Orientation), IsGroupColorable G O₁ A → IsGroupColorable G O₂ A := by
    intro O₁ O₂ h f
    obtain ⟨c, hc⟩ := h (fun e ↦ orientationSign O₂ O₁ e • f e)
    exact ⟨c, (isGroupColoring_orientationSign_iff O₂ O₁ f c).mp hc⟩
  exact ⟨haux D D', haux D' D⟩

/-- Signed incidence entry $m_{v, D(e)} \in \{0, \pm 1\}$ of `D(G)`: `1` at the head of a link,
`-1` at the tail of a link, and `0` on loops or non-incident vertices. -/
noncomputable def incidenceEntry (G : Graph V E) (D : G.Orientation) (v : V(G)) (e : E(G)) : ℤ := by
  classical
  exact (if v = D.head e then 1 else 0) - (if v = D.tail e then 1 else 0)

lemma incidenceEntry_def (G : Graph V E) [DecidableEq V(G)] (D : G.Orientation) (v : V(G))
    (e : E(G)) :
    incidenceEntry G D v e =
      (if v = D.head e then 1 else 0) - (if v = D.tail e then 1 else 0) := by
  simp only [incidenceEntry]; congr!

/-- Three-branch characterization of `incidenceEntry`: `0` on loops, `1` at `D.head e`, `-1` at
`D.tail e`, and `0` elsewhere. -/
theorem incidenceEntry_eq_cases (G : Graph V E) [DecidableEq V(G)] (D : G.Orientation) (v : V(G))
    (e : E(G)) :
    incidenceEntry G D v e =
      if D.tail e = D.head e then 0
      else if v = D.head e then 1
      else if v = D.tail e then -1 else 0 := by
  rw [incidenceEntry_def]
  by_cases hth : D.tail e = D.head e
  · simp [hth]
  · by_cases hvh : v = D.head e
    · subst hvh; simp [hth, Ne.symm hth]
    · by_cases hvt : v = D.tail e
      · subst hvt; simp [hth]
      · simp [hth, hvh, hvt]

lemma incidenceEntry_of_isLoopAt {G : Graph V E} (D : G.Orientation) (v : V(G))
    {e : E(G)} {x : V} (hl : G.IsLoopAt e.1 x) : incidenceEntry G D v e = 0 := by
  classical
  have hx : (D.tail e).1 = x := by
    rcases (D.tail_inc e).eq_or_eq_of_isLink (isLink_self_iff.mpr hl) with h | h <;> exact h
  have hth : D.tail e = D.head e := (D.tail_eq_head_iff_isLoopAt e).mpr (hx ▸ hl)
  rw [incidenceEntry_def, hth, sub_self]

lemma incidenceEntry_orientationSign {G : Graph V E} (D D' : G.Orientation) (v : V(G))
    (e : E(G)) :
    incidenceEntry G D' v e = orientationSign D D' e * incidenceEntry G D v e := by
  classical
  rw [incidenceEntry_def, incidenceEntry_def]
  rcases D.tail_eq_and_head_eq_or_tail_eq_and_head_eq D' e with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · have hs : orientationSign D D' e = 1 := by simp [orientationSign, ht, hh]
    rw [hs, ← ht, ← hh, one_mul]
  · by_cases hsame : D.tail e = D'.tail e ∧ D.head e = D'.head e
    · have hs : orientationSign D D' e = 1 := by simp [orientationSign, hsame]
      rw [hs, ← hsame.1, ← hsame.2, one_mul]
    · have hs : orientationSign D D' e = -1 := by simp [orientationSign, hsame]
      rw [hs, ← ht, ← hh]; ring

/-- Coboundary evaluation: summing `incidenceEntry G D v e • c v` over `v : V(G)` recovers
`c (D.head e) - c (D.tail e)`. -/
theorem finsum_incidenceEntry_smul {A : Type*} [AddCommGroup A] (G : Graph V E)
    (D : G.Orientation) (c : V(G) → A) (e : E(G)) :
    (∑ᶠ v : V(G), incidenceEntry G D v e • c v) = c (D.head e) - c (D.tail e) := by
  classical
  let s : Finset V(G) := {D.head e, D.tail e}
  rw [finsum_eq_sum_of_support_subset _ (s := s) fun v hv ↦ by
    simp only [s, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    by_contra hnot; push Not at hnot
    exact hv (by simp [incidenceEntry_def, hnot.1, hnot.2])]
  by_cases hth : D.head e = D.tail e
  · simp [s, hth, incidenceEntry_def]
  · rw [Finset.sum_pair hth]
    simp [incidenceEntry_def, hth, Ne.symm hth, sub_eq_add_neg]

private noncomputable def walkStepSign {G : Graph V E} (D : G.Orientation) (e : E) (x z : V)
    (he : e ∈ E(G)) : ℤ := by
  classical
  exact if (D.tail ⟨e, he⟩).1 = x ∧ (D.head ⟨e, he⟩).1 = z then 1 else -1

private noncomputable def walkChain (G : Graph V E) (D : G.Orientation) :
    {x y : V} → G.Walk x y → E(G) → ℤ
  | _, _, .nil => 0
  | x, _, .cons (y := z) e h p =>
      (fun f ↦ by
        classical
        exact if f = ⟨e, h.edge_mem⟩ then walkStepSign D e x z h.edge_mem else 0) +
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
          walkStepSign D e x z h.edge_mem := by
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

private lemma sum_incidenceEntry_mul_walkChain [DecidableEq V] {G : Graph V E} (D : G.Orientation)
    {x y : V} (p : G.Walk x y) (v : V(G)) :
    (∑ᶠ f : E(G), incidenceEntry G D v f * walkChain G D p f) =
      (if v.1 = y then 1 else 0) - (if v.1 = x then 1 else 0) := by
  classical
  induction p with
  | nil => simp [walkChain]
  | @cons x z y e h r ih =>
    let e₀ : E(G) := ⟨e, h.edge_mem⟩
    let s : E(G) → ℤ := fun f ↦ if f = e₀ then walkStepSign D e x z h.edge_mem else 0
    have hfs₁ : Function.HasFiniteSupport (fun f : E(G) ↦ incidenceEntry G D v f * s f) :=
      (finite_singleton e₀).subset fun f hf ↦ by
        by_contra hne
        have hne' : f ≠ e₀ := by simpa using hne
        exact hf (by simp [s, hne'])
    have hfs₂ : Function.HasFiniteSupport
        (fun f : E(G) ↦ incidenceEntry G D v f * walkChain G D r f) :=
      (hasFiniteSupport_walkChain D r).subset fun f hf h0 ↦ hf (by simp [h0])
    have hwc : walkChain G D (.cons e h r) = s + walkChain G D r := by
      funext f; simp [walkChain, s, e₀]
    have hadd : (∑ᶠ f : E(G), incidenceEntry G D v f * walkChain G D (.cons e h r) f) =
        (∑ᶠ f : E(G), incidenceEntry G D v f * s f) +
          ∑ᶠ f : E(G), incidenceEntry G D v f * walkChain G D r f := by
      rw [hwc]
      simp_rw [Pi.add_apply, mul_add]
      exact finsum_add_distrib hfs₁ hfs₂
    have hsingle : (∑ᶠ f : E(G), incidenceEntry G D v f * s f) =
        incidenceEntry G D v e₀ * walkStepSign D e x z h.edge_mem := by
      rw [finsum_eq_single _ e₀ fun f hne ↦ by simp [s, hne]]
      simp [s]
    have hstep : incidenceEntry G D v e₀ * walkStepSign D e x z h.edge_mem =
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
          have hth : D.head e₀ = D.tail e₀ := Subtype.ext (hh.trans ht.symm)
          simp only [hth, sub_self, zero_mul]
        · simp only [e₀] at ht hh
          have hns : ¬ (z = x ∧ x = z) := by rwa [ht, hh] at hsame
          have ht' : D.tail e₀ = ⟨z, h.right_mem⟩ := Subtype.ext ht
          have hh' : D.head e₀ = ⟨x, h.left_mem⟩ := Subtype.ext hh
          simp only [ht, hh, ht', hh', hns, ↓reduceIte, mul_neg, mul_one, neg_sub,
            Subtype.ext_iff]
    rw [hadd, hsingle, hstep, ih]; ring

/-- Signed primitive cycle chain $\eta_{D(C)} : E(G) \to \mathbb{Z}$ associated to an orientation
`D` of `G` and a cycle subgraph `C : CycleSubgraph G`, taking values `±1` on `E(C)` according to
consistency with a chosen cycle traversal and `0` outside `E(C)`. -/
noncomputable def cycleChain (G : Graph V E) (D : G.Orientation) (C : CycleSubgraph G) :
    E(G) → ℤ :=
  let hex := G.cycleMatroid_isCircuit_iff.mp (isCycleSubgraph_iff_isCircuit.mp C.2).1
  walkChain G D hex.choose_spec.2.choose

private lemma cycleChain_spec {G : Graph V E} (D : G.Orientation) (C : CycleSubgraph G) :
    ∃ (u : V) (_ : u ∈ V(G)) (p : G.Walk u u),
      p.IsCycle ∧ {e | e ∈ p.edges} = E(C.1) ∧ cycleChain G D C = walkChain G D p :=
  let hex := G.cycleMatroid_isCircuit_iff.mp (isCycleSubgraph_iff_isCircuit.mp C.2).1
  ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.choose,
    hex.choose_spec.2.choose_spec.1, hex.choose_spec.2.choose_spec.2, rfl⟩

/-- Outside `E(C.1)`, `cycleChain G D C` vanishes. -/
@[simp, grind =] theorem cycleChain_apply_of_notMem {G : Graph V E} {D : G.Orientation}
    {C : CycleSubgraph G} {e : E(G)} (h : e.1 ∉ E(C.1)) : cycleChain G D C e = 0 := by
  obtain ⟨_, _, p, _, hpE, hEq⟩ := cycleChain_spec D C
  exact hEq ▸ walkChain_apply_of_notMem D p (by rwa [← hpE] at h)

/-- On every edge `e.1 ∈ E(C.1)`, `cycleChain G D C e` equals `1` or `-1`. -/
theorem cycleChain_mem_signs {G : Graph V E} {D : G.Orientation} {C : CycleSubgraph G}
    {e : E(G)} (h : e.1 ∈ E(C.1)) : cycleChain G D C e = 1 ∨ cycleChain G D C e = -1 := by
  obtain ⟨_, _, p, hp, hpE, hEq⟩ := cycleChain_spec D C
  exact hEq ▸ walkChain_mem_signs_of_isTrail D hp.isTrail (by rwa [← hpE] at h)

@[simp] theorem cycleChain_ne_zero_iff {G : Graph V E} {D : G.Orientation} {C : CycleSubgraph G}
    {e : E(G)} : cycleChain G D C e ≠ 0 ↔ e.1 ∈ E(C.1) :=
  ⟨fun hne ↦ by_contra fun hnot ↦ hne (cycleChain_apply_of_notMem hnot),
    fun h ↦ (cycleChain_mem_signs (D := D) h).elim (by simp +contextual) (by simp +contextual)⟩

/-- The edge support of `cycleChain G D C` in `E` is exactly `E(C.1)`. -/
@[simp] theorem support_cycleChain (G : Graph V E) (D : G.Orientation) (C : CycleSubgraph G) :
    Subtype.val '' Function.support (cycleChain G D C) = E(C.1) := by
  ext e; simp only [mem_image, Function.mem_support, cycleChain_ne_zero_iff]
  exact ⟨fun ⟨x, hx, hxe⟩ ↦ hxe ▸ hx, fun h ↦ ⟨⟨e, C.2.le.edgeSet_mono h⟩, h, rfl⟩⟩

lemma hasFiniteSupport_cycleChain (G : Graph V E) (D : G.Orientation) (C : CycleSubgraph G) :
    Function.HasFiniteSupport (cycleChain G D C) := by
  obtain ⟨_, _, p, _, _, hEq⟩ := cycleChain_spec D C
  exact hEq ▸ hasFiniteSupport_walkChain D p

/-- On a loop cycle `loopCycleSubgraph h`, `cycleChain` evaluates to `1` at the loop edge. -/
@[simp] theorem cycleChain_loopCycleSubgraph_self {G : Graph V E} (D : G.Orientation) {e : E}
    {v : V} (h : G.IsLoopAt e v) :
    cycleChain G D (loopCycleSubgraph h) ⟨e, h.edge_mem⟩ = 1 := by
  classical
  obtain ⟨u, _, p, hp, hpE, hEq⟩ := cycleChain_spec D (loopCycleSubgraph h)
  rw [edgeSet_loopCycleSubgraph] at hpE
  obtain ⟨hp_ne, hp_nodup, _⟩ := (Walk.isCycle_def p).mp hp
  cases p with
  | nil => exact (hp_ne rfl).elim
  | @cons _ w _ f hf r =>
    have hfe : f = e := mem_singleton_iff.mp (hpE ▸ by simp)
    subst hfe
    cases r with
    | nil =>
      have huv : u = v := by
        rcases hf.inc_left.eq_or_eq_of_isLink (isLink_self_iff.mpr h) with h1 | h1 <;> exact h1
      subst huv
      have htv : (D.tail ⟨f, h.edge_mem⟩).1 = u := by
        rcases (D.tail_inc ⟨f, h.edge_mem⟩).eq_or_eq_of_isLink (isLink_self_iff.mpr h) with
          h1 | h1 <;> exact h1
      have hhv : (D.head ⟨f, h.edge_mem⟩).1 = u := by
        rcases (D.head_inc ⟨f, h.edge_mem⟩).eq_or_eq_of_isLink (isLink_self_iff.mpr h) with
          h1 | h1 <;> exact h1
      rw [hEq]; simp [walkChain, walkStepSign, htv, hhv]
    | cons g _ _ =>
      have hge : g = f := mem_singleton_iff.mp (hpE ▸ by simp)
      subst hge
      rw [Walk.edges_cons, Walk.edges_cons] at hp_nodup
      exact absurd List.mem_cons_self (List.nodup_cons.mp hp_nodup).1

/-- **Kirchhoff Flow Orthogonality**: `cycleChain G D C` lies in the kernel of the signed incidence
matrix `incidenceEntry G D` at every vertex `v : V(G)`. -/
theorem sum_incidenceEntry_mul_cycleChain (G : Graph V E) (D : G.Orientation)
    (C : CycleSubgraph G) (v : V(G)) :
    (∑ᶠ e : E(G), incidenceEntry G D v e * cycleChain G D C e) = 0 := by
  classical
  obtain ⟨_, _, p, _, _, hEq⟩ := cycleChain_spec D C
  rw [hEq, sum_incidenceEntry_mul_walkChain, sub_self]

/-- Any integer chain supported on a finite forest `F ⊆ E(G)` in the kernel of `incidenceEntry`
is identically zero. -/
theorem eq_zero_of_ker_incidenceEntry_of_isForest {G : Graph V E} (D : G.Orientation)
    {F : Set E} (hFE : F ⊆ E(G)) (hFfin : F.Finite) (hF : (G.restrict F).IsForest)
    {η : E(G) → ℤ} (hsupp : ∀ e : E(G), e.1 ∉ F → η e = 0)
    (hker : ∀ v : V(G), (∑ᶠ e : E(G), incidenceEntry G D v e * η e) = 0) : η = 0 := by
  classical
  by_contra hne0
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : E(G), η e₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne0 (funext hall)
  let S : Set E := Subtype.val '' Function.support η
  have hSF : S ⊆ F := fun _ ⟨e, he, hEq⟩ ↦ hEq ▸ by_contra fun hnot ↦ he (hsupp e hnot)
  have hSE : S ⊆ E(G) := hSF.trans hFE
  have hSfin : S.Finite := hFfin.subset hSF
  let W : Set V := {v ∈ V(G) | ∃ e ∈ S, G.Inc e v}
  have hWfin : W.Finite := by
    have _ : Finite ↑S := hSfin.to_subtype
    refine (finite_iUnion fun e : ↑S ↦
      ({(D.tail ⟨e.1, hSE e.2⟩).1, (D.head ⟨e.1, hSE e.2⟩).1} : Set V).toFinite).subset ?_
    rintro v ⟨-, e, heS, hinc⟩
    refine mem_iUnion.mpr ⟨⟨e, heS⟩, ?_⟩
    rcases hinc.eq_or_eq_of_isLink (D.isLink ⟨e, hSE heS⟩) with h | h <;> simp [h]
  let H : Graph V E := (G.restrict S).induce W
  have hHG : H ≤ G := induce_restrict_inc_le G S
  have hEH : E(H) = S := edgeSet_induce_restrict_inc hSE
  have hHF : H.IsForest :=
    (hF.anti (G.restrict_mono_right hSF)).anti (induce_le fun _ hv ↦ by simpa using hv.1)
  have he₀H : e₀.1 ∈ E(H) := by rw [hEH]; exact ⟨e₀, he₀, rfl⟩
  obtain ⟨u₀, w₀, huw₀⟩ := H.exists_isLink_of_mem_edgeSet he₀H
  let T : Graph V E := (H.connectedComponentOf u₀ huw₀.left_mem).1
  have hTH : T ≤c H := (H.connectedComponentOf u₀ huw₀.left_mem).property.isClosedSubgraph
  have hTG : T ≤ G := hTH.le.trans hHG
  have hTtree : T.IsTree := T.isTree_def.mpr
    ⟨(H.connectedComponentOf u₀ huw₀.left_mem).property.connected, hHF.anti hTH.le⟩
  have _ : Finite V(T) := (hWfin.subset hTH.le.vertexSet_mono).to_subtype
  have hu₀T : u₀ ∈ V(T) := H.mem_vertexSet_connectedComponentOf_self huw₀.left_mem
  have huw₀T : T.IsLink e₀.1 u₀ w₀ := (hTH.isLink_congr hu₀T).mpr huw₀
  have hcard2 : 2 ≤ V(T).ncard := one_lt_ncard_iff_nontrivial.mpr
    ⟨u₀, hu₀T, w₀, huw₀T.right_mem, fun hEq ↦ hTtree.loopless.not_isLoopAt e₀.1 u₀ (hEq ▸ huw₀T)⟩
  obtain ⟨x, _, -, hxLeaf, -⟩ := hTtree.exists_ne_isLeaf hcard2
  obtain ⟨⟨e₁, he₁Inc, he₁Uniq⟩, -⟩ := isLeaf_iff_existsUnique_inc_and_not_isLoopAt.mp hxLeaf
  have hxG : x ∈ V(G) := hTG.vertexSet_mono hxLeaf.vertex_mem
  have he₁S : e₁ ∈ S := hEH ▸ hTH.le.edgeSet_mono he₁Inc.edge_mem
  let e₁G : E(G) := ⟨e₁, hSE he₁S⟩
  have he₁_nz : η e₁G ≠ 0 := by
    rcases he₁S with ⟨e', he'nz, he'eq⟩
    exact (Subtype.ext he'eq : e' = e₁G) ▸ he'nz
  have hzero_single : (∑ᶠ e : E(G), incidenceEntry G D ⟨x, hxG⟩ e * η e) =
      incidenceEntry G D ⟨x, hxG⟩ e₁G * η e₁G := by
    refine finsum_eq_single _ e₁G fun e hne ↦ ?_
    by_cases heS : e.1 ∈ S
    · have hnotIncT : ¬ T.Inc e.1 x := fun hincT ↦ hne (Subtype.ext (he₁Uniq e.1 hincT))
      have hnotIncH : ¬ H.Inc e.1 x := (hTH.inc_congr hxLeaf.vertex_mem).not.mp hnotIncT
      have hnotIncG : ¬ G.Inc e.1 x := (hHG.inc_congr (hEH.symm ▸ heS)).not.mp hnotIncH
      have hnh : (⟨x, hxG⟩ : V(G)) ≠ D.head e := fun hh ↦
        hnotIncG (by rw [show x = (D.head e).1 from congrArg Subtype.val hh]; exact D.head_inc e)
      have hnt : (⟨x, hxG⟩ : V(G)) ≠ D.tail e := fun ht ↦
        hnotIncG (by rw [show x = (D.tail e).1 from congrArg Subtype.val ht]; exact D.tail_inc e)
      simp [incidenceEntry_def, hnh, hnt]
    · simp [show η e = 0 from by_contra fun hnz ↦ heS ⟨e, hnz, rfl⟩]
  have hprod0 : incidenceEntry G D ⟨x, hxG⟩ e₁G * η e₁G = 0 := by
    rw [← hzero_single, hker ⟨x, hxG⟩]
  have hinc_nz : incidenceEntry G D ⟨x, hxG⟩ e₁G ≠ 0 := by
    have hnotLoopG : ¬ G.IsLoopAt e₁ (D.tail e₁G).1 := fun hl ↦ by
      have hx_eq : (D.tail e₁G).1 = x := by
        rcases (he₁Inc.mono hTG).eq_or_eq_of_isLink (isLink_self_iff.mpr hl) with h | h <;>
          exact h.symm
      exact hTtree.loopless.not_isLoopAt e₁ x
        ((hTG.isLoopAt_congr he₁Inc.edge_mem).mpr (hx_eq ▸ hl))
    have hth_ne : D.tail e₁G ≠ D.head e₁G := (D.tail_eq_head_iff_isLoopAt e₁G).not.mpr hnotLoopG
    rw [incidenceEntry_eq_cases]
    rcases (he₁Inc.mono hTG).eq_or_eq_of_isLink (D.isLink e₁G) with hxt | hxh
    · have hxt' : (⟨x, hxG⟩ : V(G)) = D.tail e₁G := Subtype.ext hxt
      split_ifs <;> simp_all
    · have hxh' : (⟨x, hxG⟩ : V(G)) = D.head e₁G := Subtype.ext hxh
      split_ifs <;> simp_all
  exact he₁_nz ((mul_eq_zero.mp hprod0).resolve_left hinc_nz)

/-- **Uniqueness of Primitive Cycle Chains**: any integer chain `η : E(G) → ℤ` supported in
`E(C.1)` and orthogonal to every row of `incidenceEntry G D` is an integer multiple of
`cycleChain G D C`. -/
theorem exists_zsmul_cycleChain_of_ker_incidenceEntry {G : Graph V E} (D : G.Orientation)
    (C : CycleSubgraph G) {η : E(G) → ℤ} (hsupp : ∀ e : E(G), e.1 ∉ E(C.1) → η e = 0)
    (hker : ∀ v : V(G), (∑ᶠ e : E(G), incidenceEntry G D v e * η e) = 0) :
    ∃ k : ℤ, η = k • cycleChain G D C := by
  obtain ⟨e₀, he₀C⟩ := C.2.edgeSet_nonempty
  let e₀G : E(G) := ⟨e₀, C.2.le.edgeSet_mono he₀C⟩
  let s₀ : ℤ := cycleChain G D C e₀G
  have hs₀_sq : s₀ * s₀ = 1 := by
    rcases cycleChain_mem_signs (D := D) (e := e₀G) he₀C with h | h <;> simp [s₀, h]
  let k : ℤ := s₀ * η e₀G
  refine ⟨k, sub_eq_zero.mp ?_⟩
  have hCirc : G.cycleMatroid.IsCircuit E(C.1) := (isCycleSubgraph_iff_isCircuit.mp C.2).1
  obtain ⟨hFE, hFforest⟩ := G.cycleMatroid_indep_iff.mp (hCirc.sdiff_singleton_indep he₀C)
  have hFfin : (E(C.1) \ {e₀}).Finite := C.2.finite_edgeSet.sdiff
  have hη_fs : Function.HasFiniteSupport η :=
    (C.2.finite_edgeSet.preimage Subtype.val_injective.injOn).subset
      fun e he ↦ by_contra fun hnot ↦ he (hsupp e hnot)
  refine eq_zero_of_ker_incidenceEntry_of_isForest D hFE hFfin hFforest (fun e he ↦ ?_) fun v ↦ ?_
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases heC : e.1 ∈ E(C.1)
    · have hee₀ : e = e₀G := Subtype.ext (by_contra fun hne ↦ he ⟨heC, hne⟩)
      subst hee₀
      change η e₀G - (s₀ * η e₀G) * s₀ = 0
      calc η e₀G - (s₀ * η e₀G) * s₀ = η e₀G * (1 - s₀ * s₀) := by ring
        _ = 0 := by rw [hs₀_sq, sub_self, mul_zero]
    · simp [hsupp e heC, cycleChain_apply_of_notMem heC]
  · have hfs₁ : Function.HasFiniteSupport (fun e : E(G) ↦ incidenceEntry G D v e * η e) :=
      hη_fs.subset fun e he h0 ↦ he (by simp [h0])
    have hfs₂ : Function.HasFiniteSupport
        (fun e : E(G) ↦ incidenceEntry G D v e * (k * cycleChain G D C e)) :=
      (hasFiniteSupport_cycleChain G D C).subset fun e he h0 ↦ he (by simp [h0])
    have hsub : (∑ᶠ e : E(G), incidenceEntry G D v e * (η - k • cycleChain G D C) e) =
        (∑ᶠ e : E(G), incidenceEntry G D v e * η e) -
          k * ∑ᶠ e : E(G), incidenceEntry G D v e * cycleChain G D C e := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
      rw [finsum_sub_distrib hfs₁ hfs₂, mul_finsum]
      congr 1; exact finsum_congr fun e ↦ by ring
    rw [hsub, hker v, sum_incidenceEntry_mul_cycleChain, mul_zero, sub_zero]

/-- Any `{0, ±1}`-valued chain in `ker(incidenceEntry G D)` with support equal to `E(C.1)` equals
`cycleChain G D C` or `-cycleChain G D C`. -/
theorem eq_or_eq_neg_cycleChain {G : Graph V E} (D : G.Orientation) (C : CycleSubgraph G)
    {η : E(G) → ℤ} (hsupp : ∀ e : E(G), e.1 ∉ E(C.1) ↔ η e = 0)
    (hsigns : ∀ e : E(G), e.1 ∈ E(C.1) → η e = 1 ∨ η e = -1)
    (hker : ∀ v : V(G), (∑ᶠ e : E(G), incidenceEntry G D v e * η e) = 0) :
    η = cycleChain G D C ∨ η = -cycleChain G D C := by
  obtain ⟨k, rfl⟩ :=
    exists_zsmul_cycleChain_of_ker_incidenceEntry D C (fun e h ↦ (hsupp e).mp h) hker
  obtain ⟨e₀, he₀⟩ := C.2.edgeSet_nonempty
  let e₀G : E(G) := ⟨e₀, C.2.le.edgeSet_mono he₀⟩
  have h1 := hsigns e₀G he₀
  have h2 := cycleChain_mem_signs (D := D) (e := e₀G) he₀
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  have hk : k = 1 ∨ k = -1 := by rcases h2 with hc | hc <;> rw [hc] at h1 <;> omega
  exact hk.elim (fun hk1 ↦ .inl (hk1 ▸ one_smul _ _)) fun hkm1 ↦ .inr (hkm1 ▸ neg_one_smul _ _)

/-- Induced assigning $\alpha_{D, f}$ on `CycleSubgraph G` determined by `f : E(G) → A`: `0` when
$\sum_{e \in E(G)} \eta_{D(C)}(e) f(e) = 0$ and `1` otherwise. -/
noncomputable def inducedAssigning {A : Type*} [AddCommGroup A] (G : Graph V E)
    (D : G.Orientation) (f : E(G) → A) : Assigning G := by
  classical
  exact fun C ↦ if (∑ᶠ e : E(G), cycleChain G D C e • f e) = 0 then 0 else 1

lemma inducedAssigning_def {A : Type*} [AddCommGroup A] [DecidableEq A] (G : Graph V E)
    (D : G.Orientation) (f : E(G) → A) :
    inducedAssigning G D f =
      fun C ↦ if (∑ᶠ e : E(G), cycleChain G D C e • f e) = 0 then 0 else 1 := by
  funext C; simp only [inducedAssigning]; congr!

@[simp, grind =] theorem inducedAssigning_eq_zero_iff {A : Type*} [AddCommGroup A] {G : Graph V E}
    {D : G.Orientation} {f : E(G) → A} {C : CycleSubgraph G} :
    inducedAssigning G D f C = 0 ↔ (∑ᶠ e : E(G), cycleChain G D C e • f e) = 0 := by
  classical
  simp only [inducedAssigning]; split_ifs with h <;> simp [h]

@[simp, grind =] theorem inducedAssigning_eq_one_iff {A : Type*} [AddCommGroup A] {G : Graph V E}
    {D : G.Orientation} {f : E(G) → A} {C : CycleSubgraph G} :
    inducedAssigning G D f C = 1 ↔ (∑ᶠ e : E(G), cycleChain G D C e • f e) ≠ 0 := by
  classical
  simp only [inducedAssigning]; split_ifs with h <;> simp [h]

@[simp] theorem inducedAssigning_zero {A : Type*} [AddCommGroup A] (G : Graph V E)
    (D : G.Orientation) : inducedAssigning G D (0 : E(G) → A) = 0 := by
  funext C; simp

private lemma fin2_eq_of_eq_zero_iff {a b : Fin 2} (h : a = 0 ↔ b = 0) : a = b := by
  have ha := a.2; have hb := b.2
  simp only [Fin.ext_iff, Fin.val_zero] at h ⊢; omega

/-- Direction-independence of $\alpha_{D, f}$: reversing the chosen cycle traversal (`±η`) does
not change whether the signed cycle sum vanishes. -/
theorem finsum_smul_eq_zero_iff_inducedAssigning_eq_zero {A : Type*} [AddCommGroup A]
    {G : Graph V E} {D : G.Orientation} {f : E(G) → A} {C : CycleSubgraph G} {η : E(G) → ℤ}
    (hη : η = cycleChain G D C ∨ η = -cycleChain G D C) :
    (∑ᶠ e : E(G), η e • f e) = 0 ↔ inducedAssigning G D f C = 0 := by
  rcases hη with rfl | rfl
  · exact inducedAssigning_eq_zero_iff.symm
  · simp only [Pi.neg_apply, neg_smul, finsum_neg_distrib, neg_eq_zero,
      inducedAssigning_eq_zero_iff]

lemma inducedAssigning_orientationSign {A : Type*} [AddCommGroup A] {G : Graph V E}
    (D D' : G.Orientation) (f : E(G) → A) :
    inducedAssigning G D' (fun e ↦ orientationSign D D' e • f e) = inducedAssigning G D f := by
  classical
  funext C
  have hη : (fun e ↦ orientationSign D D' e * cycleChain G D' C e) = cycleChain G D C ∨
      (fun e ↦ orientationSign D D' e * cycleChain G D' C e) = -cycleChain G D C := by
    refine eq_or_eq_neg_cycleChain D C (fun e ↦ ?_) (fun e he ↦ ?_) fun v ↦ ?_
    · refine ⟨fun hnot ↦ by simp [cycleChain_apply_of_notMem hnot], fun h0 ↦ ?_⟩
      by_contra heC
      have hs : orientationSign D D' e ≠ 0 := by simp only [orientationSign]; split_ifs <;> decide
      exact (cycleChain_ne_zero_iff.mpr heC) ((mul_eq_zero.mp h0).resolve_left hs)
    · simp only [orientationSign]
      rcases cycleChain_mem_signs (D := D') he with hc | hc <;> split_ifs <;> simp [hc]
    · have hrew : ∀ e : E(G),
          incidenceEntry G D v e * (orientationSign D D' e * cycleChain G D' C e) =
            incidenceEntry G D' v e * cycleChain G D' C e := fun e ↦ by
        rw [incidenceEntry_orientationSign D D' v e]; ring
      simp_rw [hrew]; exact sum_incidenceEntry_mul_cycleChain G D' C v
  refine fin2_eq_of_eq_zero_iff ?_
  rw [inducedAssigning_eq_zero_iff, ← finsum_smul_eq_zero_iff_inducedAssigning_eq_zero hη]
  exact eq_iff_eq_cancel_right.mpr (finsum_congr fun e ↦ by rw [smul_smul, mul_comm])

/-- An assigning `α` of `G` is `D`-admissible over a specific Abelian group `A` if
`α = inducedAssigning G D f` for some `f : E(G) → A`. -/
def IsAdmissibleFor (G : Graph V E) (D : G.Orientation) (A : Type*) [AddCommGroup A]
    (α : Assigning G) : Prop :=
  ∃ f : E(G) → A, inducedAssigning G D f = α

lemma isAdmissibleFor_def (G : Graph V E) (D : G.Orientation) (A : Type*) [AddCommGroup A]
    (α : Assigning G) :
    IsAdmissibleFor G D A α ↔ ∃ f : E(G) → A, inducedAssigning G D f = α := by rfl

@[simp, grind =] lemma isAdmissibleFor_iff (G : Graph V E) (D : G.Orientation) (A : Type*)
    [AddCommGroup A] (α : Assigning G) :
    IsAdmissibleFor G D A α ↔ ∃ f : E(G) → A, inducedAssigning G D f = α := by rfl

/-- Admissibility over `A` is independent of the reference orientation `D` of `G`. -/
theorem isAdmissibleFor_iff_of_orientation {A : Type*} [AddCommGroup A] {G : Graph V E}
    (D D' : G.Orientation) {α : Assigning G} :
    IsAdmissibleFor G D A α ↔ IsAdmissibleFor G D' A α :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨fun e ↦ orientationSign D D' e • f e,
      by rw [inducedAssigning_orientationSign, hf]⟩,
   fun ⟨f, hf⟩ ↦ ⟨fun e ↦ orientationSign D' D e • f e,
      by rw [inducedAssigning_orientationSign, hf]⟩⟩

/-- An assigning `α` of `G` is admissible if `α` is induced by some orientation `D` and mapping
`f : E(G) → A` into a finite Abelian group `A`. -/
def IsAdmissible (G : Graph V E) (α : Assigning G) : Prop :=
  ∃ (D : G.Orientation) (A : Type v) (_ : AddCommGroup A) (_ : Finite A),
    IsAdmissibleFor G D A α

lemma isAdmissible_def (G : Graph V E) (α : Assigning G) :
    IsAdmissible G α ↔
      ∃ (D : G.Orientation) (A : Type v) (_ : AddCommGroup A) (_ : Finite A),
        IsAdmissibleFor G D A α := by rfl

/-- Universe-polymorphic admissibility constructor: for any finite Abelian group `A : Type*` on an
edge-finite multigraph `G`, `inducedAssigning G D f` is admissible (`IsAdmissible G`). -/
theorem IsAdmissible.of_inducedAssigning {A : Type*} [AddCommGroup A] [Finite A]
    {G : Graph V E} [Finite E(G)] (D : G.Orientation) (f : E(G) → A) :
    IsAdmissible G (inducedAssigning G D f) := by
  classical
  cases nonempty_fintype E(G)
  let φ : (E(G) → ℤ) →+ A :=
    AddMonoidHom.mk' (fun z ↦ ∑ e : E(G), z e • f e) fun _ _ ↦ by
      simp [add_smul, Finset.sum_add_distrib]
  let Q : Type v := (E(G) → ℤ) ⧸ φ.ker
  have hQfin : Finite Q := Finite.of_injective _ (QuotientAddGroup.kerLift_injective φ)
  let f' : E(G) → Q := fun e ↦ QuotientAddGroup.mk (Pi.single e 1)
  refine ⟨D, Q, inferInstance, hQfin, isAdmissibleFor_iff _ _ _ _ |>.mpr ⟨f', funext fun C ↦ ?_⟩⟩
  have hsum : ∀ z : E(G) → ℤ,
      QuotientAddGroup.kerLift φ (∑ e : E(G), z e • f' e) = ∑ e : E(G), z e • f e := fun z ↦ by
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_zsmul, QuotientAddGroup.kerLift_mk]
    simp [φ, Pi.single_apply]
  refine fin2_eq_of_eq_zero_iff ?_
  rw [inducedAssigning_eq_zero_iff, inducedAssigning_eq_zero_iff,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact ⟨fun h0 ↦ by rw [← hsum, h0, map_zero],
    fun h0 ↦ (QuotientAddGroup.kerLift_injective φ) (by rw [hsum, h0, map_zero])⟩

/-- The identically zero assigning `0 : Assigning G` is admissible on every edge-finite multigraph
`G`. -/
theorem IsAdmissible.zero {G : Graph V E} [Finite E(G)] : IsAdmissible G 0 := by
  simpa using IsAdmissible.of_inducedAssigning (Orientation.ofEdgeEnds G) (0 : E(G) → Fin 2)

end GroupColoringsAndAdmissibility

end Papers.arxiv_2409_12404
