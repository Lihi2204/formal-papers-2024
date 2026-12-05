module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Farr, Kerri Morgan, "Graph
   polynomials: some questions on the edge", arXiv:2406.15746, https://arxiv.org/abs/2406.15746v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.Graph.Union

/-!
# Definitions and Notation for Graph Polynomials and Partial Colourings

This module formalizes Section 2 (`Definitions and notation`) of Graham
Farr and Kerri Morgan, *Graph polynomials: some questions on the edge* (`arXiv:2406.15746v1`), in
Lean with standard axioms.

We develop:

1. **Edge-subset vertex, component, rank, and duality invariants on multigraphs (`Graph α β`)**:
   the incident-vertex set `Graph.incidentVertices` ($V(X)$), incident-vertex count `Graph.nu`
   ($\nu(X) = |V(X)|$), isolated-free component count `Graph.kappa` ($\kappa(X)$), the component
   relation $k(X) = \kappa(X) + |V| - \nu(X)$, the graphic-matroid rank identity
   $\rho(X) = \nu(X) - \kappa(X) = |V| - k(X)$, the real set-function dual `Graph.dualSetFun`
   ($r^*(X) = |X| + r(E \setminus X) - r(E) + r(\emptyset)$) and its involution and bond-matroid
   rank specialization, the component-count characterization of coloops/bridges, null graphs
   (`Graph.IsNullGraph`), and isomorphism-invariant graph functions
   (`Graph.IsGraphInvariant` and `SimpleGraph.IsGraphInvariant`).
2. **Partial $\Lambda$-assignments, colour classes, chromons, partial colourings, and extensions**:
   partial colour assignments `PartialAssignment V Λ` (and `PartialColorAssignment V q`),
   bijections with `V → Option Λ` (`PartialAssignment.toOptionEquiv`) and pairwise-disjoint colour
   class tuples (`PartialAssignment.equivDisjointTuple`), monochromatic connected components /
   chromons (`SimpleGraph.Chromon`), proper colour classes (`SimpleGraph.IsProperColorClass`),
   partial colourings (`SimpleGraph.IsPartialColoring`) and their induced-subgraph colouring
   equivalence (`SimpleGraph.partialColoringWithDomEquiv`), the extension partial order
   (`PartialAssignment.Extends`), and total assignments (`PartialAssignment.IsTotal` and
   `PartialAssignment.totalEquiv`).
3. **Concrete non-vacuity and sharpness witnesses** on the three-vertex path multigraph and the
   complete simple graph $K_3$ (including a proper partial $2$-colouring of $K_3$ with no total
   proper $2$-colouring extension).

## Main declarations

* `Graph.incidentVertices`, `Graph.nu`, `Graph.kappa`: incident-vertex set $V(X)$, count $\nu(X)$,
  and non-isolated component count $\kappa(X)$ for an edge subset $X$ of `G : Graph α β`.
* `Graph.componentCount_restrict_add_nu`, `Graph.componentCount_restrict_eq_kappa_add_sub`,
  `Graph.kappa_le_nu`, `Graph.cycleMatroid_rk_eq_nu_sub_kappa`: component and graphic-rank
  identities connecting $k(X)$, $\kappa(X)$, $\nu(X)$, and $\rho(X)$.
* `Graph.dualSetFun`, `Graph.dualSetFun_empty`, `Graph.dualSetFun_dualSetFun`,
  `Graph.dualSetFun_cycleMatroid_rk_eq_bondMatroid_rk`: dual set functions and Whitney dual rank.
* `Graph.isColoop_cycleMatroid_iff_componentCount_lt`, `Graph.IsNullGraph`,
  `Graph.IsGraphInvariant`, `SimpleGraph.IsGraphInvariant`: coloop characterization, null graphs,
  and graph invariants.
* `PartialAssignment`, `PartialColorAssignment`, `PartialAssignment.toOptionEquiv`,
  `PartialAssignment.colorClass`, `PartialAssignment.equivDisjointTuple`: partial assignments,
  colour classes, and tuple representation.
* `SimpleGraph.Chromon`, `SimpleGraph.Chromon.verts`, `SimpleGraph.IsProperColorClass`,
  `SimpleGraph.IsPartialColoring`, `SimpleGraph.isPartialColoring_iff_adj_ne`,
  `SimpleGraph.partialColoringWithDomEquiv`: chromons and partial colourings.
* `PartialAssignment.Extends`, `PartialAssignment.IsTotal`, `PartialAssignment.totalEquiv`:
  extension order and total assignments.

## Source correspondence

Source file: `gph-polys-qns-on-edge-v3.1.tex`
(Section 2, lines 247–329):

* Edge-subset invariants $V(X)$, $\nu(X)$, $k(X)$, $\kappa(X)$, and $\rho(X)$ (lines 250–260):
  `Graph.incidentVertices`, `Graph.nu`, `Graph.kappa`, `Graph.componentCount_restrict_add_nu`,
  `Graph.componentCount_restrict_eq_kappa_add_sub`, `Graph.kappa_le_nu`,
  `Graph.cycleMatroid_rk_eq_ncard_vertexSet_sub_componentCount`,
  `Graph.cycleMatroid_rk_eq_nu_sub_kappa`.
* Dual set function $r^*$ and cographic rank $\rho^*$ (lines 261–264):
  `Graph.dualSetFun`, `Graph.dualSetFun_empty`, `Graph.dualSetFun_dualSetFun`,
  `Graph.dualSetFun_cycleMatroid_rk_eq_bondMatroid_rk`.
* Coloop/bridge criterion, null graphs, and graph invariants (lines 275–292):
  `Graph.isColoop_cycleMatroid_iff_componentCount_lt`, `Graph.IsNullGraph`,
  `Graph.IsGraphInvariant`, `SimpleGraph.IsGraphInvariant`.
* Partial $\Lambda$-assignments, colour classes, and disjoint-tuple correspondence (lines 298–318):
  `PartialAssignment`, `PartialColorAssignment`, `PartialAssignment.toOptionEquiv`,
  `PartialAssignment.empty`, `PartialAssignment.total`, `PartialAssignment.uncoloredVerts`,
  `PartialAssignment.colorClass`, `PartialAssignment.equivDisjointTuple`.
* Chromons, proper colour classes, and partial colourings (lines 310–323):
  `SimpleGraph.Chromon`, `SimpleGraph.Chromon.verts`, `SimpleGraph.IsProperColorClass`,
  `SimpleGraph.IsPartialColoring`, `SimpleGraph.isPartialColoring_iff_adj_ne`,
  `SimpleGraph.partialColoringWithDomEquiv`.
* Extensions and total assignments (lines 325–328):
  `PartialAssignment.Extends`, `PartialAssignment.le_iff_extends`,
  `PartialAssignment.le_iff_forall_colorClass_subset`, `PartialAssignment.IsTotal`,
  `PartialAssignment.totalEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_15746

open Set Function Graph SimpleGraph
open scoped Graph Matroid

universe u v w

/-! ### 1. Edge-Subset Invariants, Set-Function Duality, Null Graphs, and Graph Invariants -/


section EdgeSubsetInvariants

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The set $V(X)$ of actual vertices of `G` incident with at least one edge in `X`. -/
def Graph.incidentVertices (G : Graph α β) (X : Set β) : Set α :=
  {v ∈ V(G) | ∃ e ∈ X, G.Inc e v}

/-- Unfolding characterization of `Graph.incidentVertices`. -/
theorem Graph.incidentVertices_def (G : Graph α β) (X : Set β) :
    (Graph.incidentVertices G) X = {v ∈ V(G) | ∃ e ∈ X, G.Inc e v} := rfl

/-- Membership characterization of `G.incidentVertices X`. -/
@[simp, grind =]
theorem Graph.mem_incidentVertices_iff {X : Set β} {v : α} :
    v ∈ (Graph.incidentVertices G) X ↔ v ∈ V(G) ∧ ∃ e ∈ X, G.Inc e v := Iff.rfl

/-- Unqualified incidence characterization of `G.incidentVertices X`, using `Inc.vertex_mem`. -/
theorem Graph.mem_incidentVertices_iff_exists_inc {X : Set β} {v : α} :
    v ∈ (Graph.incidentVertices G) X ↔ ∃ e ∈ X, G.Inc e v :=
  ⟨fun h ↦ h.2, fun ⟨e, heX, hinc⟩ ↦ ⟨hinc.vertex_mem, e, heX, hinc⟩⟩

/-- Every vertex in `G.incidentVertices X` belongs to `V(G)`. -/
@[simp]
theorem Graph.incidentVertices_subset_vertexSet (G : Graph α β) (X : Set β) :
    (Graph.incidentVertices G) X ⊆ V(G) := fun _ hv ↦ hv.1

/-- The empty edge set is incident with no vertices. -/
@[simp]
theorem Graph.incidentVertices_empty (G : Graph α β) : (Graph.incidentVertices G) ∅ = ∅ := by
  ext v
  simp

/-- Intersecting `X` with `E(G)` does not change `G.incidentVertices X`. -/
@[simp]
theorem Graph.incidentVertices_inter_edgeSet (G : Graph α β) (X : Set β) :
    (Graph.incidentVertices G) (X ∩ E(G)) = (Graph.incidentVertices G) X := by
  ext v
  simp only [mem_incidentVertices_iff, mem_inter_iff]
  exact ⟨fun ⟨hv, e, ⟨heX, _⟩, hinc⟩ ↦ ⟨hv, e, heX, hinc⟩,
    fun ⟨hv, e, heX, hinc⟩ ↦ ⟨hv, e, ⟨heX, hinc.edge_mem⟩, hinc⟩⟩

/-- `Graph.incidentVertices` commutes with binary set union. -/
@[simp]
theorem Graph.incidentVertices_union (G : Graph α β) (X Y : Set β) :
    (Graph.incidentVertices G) (X ∪ Y) = (Graph.incidentVertices G) X ∪ (Graph.incidentVertices
    G) Y := by
  ext v
  simp only [mem_incidentVertices_iff_exists_inc, mem_union]
  exact ⟨fun ⟨e, heXY, hinc⟩ ↦ heXY.elim (fun h ↦ Or.inl ⟨e, h, hinc⟩)
    (fun h ↦ Or.inr ⟨e, h, hinc⟩),
    fun h ↦ h.elim (fun ⟨e, heX, hinc⟩ ↦ ⟨e, Or.inl heX, hinc⟩)
      (fun ⟨e, heY, hinc⟩ ↦ ⟨e, Or.inr heY, hinc⟩)⟩

/-- Monotonicity of `Graph.incidentVertices` with respect to edge-set inclusion. -/
theorem Graph.incidentVertices_mono (G : Graph α β) {X Y : Set β} (hXY : X ⊆ Y) :
    (Graph.incidentVertices G) X ⊆ (Graph.incidentVertices G) Y :=
  fun _ ⟨hv, e, heX, hinc⟩ ↦ ⟨hv, e, hXY heX, hinc⟩

/-- For an edge `e` linking `u` and `v` in `G`, `G.incidentVertices {e} = {u, v}`. -/
theorem Graph.incidentVertices_singleton_of_isLink {e : β} {u v : α} (h : G.IsLink e u v) :
    (Graph.incidentVertices G) {e} = {u, v} := by
  ext w
  simp only [mem_incidentVertices_iff_exists_inc, mem_singleton_iff, exists_eq_left,
    mem_insert_iff]
  refine ⟨fun hw ↦ hw.eq_or_eq_of_isLink h, ?_⟩
  rintro (rfl | rfl)
  · exact h.inc_left
  · exact h.inc_right

/-- The number $\nu(X) = |V(X)|$ of vertices of `G` incident with at least one edge in `X`. -/
noncomputable def Graph.nu (G : Graph α β) (X : Set β) : ℕ :=
  ((Graph.incidentVertices G) X).ncard

/-- Unfolding characterization of `Graph.nu`. -/
theorem Graph.nu_def (G : Graph α β) (X : Set β) :
    (Graph.nu G) X = ((Graph.incidentVertices G) X).ncard := rfl

/-- On the empty edge set, `G.nu ∅ = 0`. -/
@[simp]
theorem Graph.nu_empty (G : Graph α β) : (Graph.nu G) ∅ = 0 := by
  simp [nu_def]

/-- When `V(G)` is finite, `G.nu X ≤ V(G).ncard` for every `X : Set β`. -/
theorem Graph.nu_le_ncard_vertexSet [Finite V(G)] (X : Set β) :
    (Graph.nu G) X ≤ V(G).ncard :=
  ncard_le_ncard ((Graph.incidentVertices_subset_vertexSet G) X) (Set.toFinite V(G))

/-- When `V(G)` is finite, `G.nu` is monotone in `X`. -/
theorem Graph.nu_mono [Finite V(G)] {X Y : Set β} (hXY : X ⊆ Y) :
    (Graph.nu G) X ≤ (Graph.nu G) Y :=
  ncard_le_ncard ((Graph.incidentVertices_mono G) hXY)
    ((Set.toFinite V(G)).subset ((Graph.incidentVertices_subset_vertexSet G) Y))

/-- The number $\kappa(X)$ of connected components of the isolated-free subgraph $(V(X), X)$,
modeled as `((G.restrict X).induce ((Graph.incidentVertices G) X)).componentCount`. -/
noncomputable def Graph.kappa (G : Graph α β) (X : Set β) : ℕ :=
  ((G.restrict X).induce ((Graph.incidentVertices G) X)).componentCount

/-- Unfolding characterization of `Graph.kappa`. -/
theorem Graph.kappa_def (G : Graph α β) (X : Set β) :
    (Graph.kappa G) X = ((G.restrict X).induce ((Graph.incidentVertices G) X)).componentCount := rfl

/-- On the empty edge set, `G.kappa ∅ = 0`. -/
@[simp]
theorem Graph.kappa_empty (G : Graph α β) : (Graph.kappa G) ∅ = 0 := by
  have hfin : Finite V(((G.restrict (∅ : Set β)).induce ((Graph.incidentVertices G) ∅))) := by
    rw [vertexSet_induce, incidentVertices_empty]
    infer_instance
  rw [kappa_def]
  exact componentCount_eq_zero_iff.mpr (by simp)

/-- Additive component-count relation between $(V, X)$ and $(V(X), X)$: for `X ⊆ E(G)` on a
finite-vertex multigraph `G`, $k(X) + \nu(X) = \kappa(X) + |V(G)|$. -/
theorem Graph.componentCount_restrict_add_nu [Finite V(G)] {X : Set β} (hX : X ⊆ E(G)) :
    (G.restrict X).componentCount + (Graph.nu G) X = (Graph.kappa G) X + V(G).ncard := by
  classical
  let H : Graph α β := G.restrict X
  let S : Set α := (Graph.incidentVertices G) X
  let H₀ : Graph α β := H.induce S
  have hSV : S ⊆ V(G) := (Graph.incidentVertices_subset_vertexSet G) X
  have hH₀_le : H₀ ≤ H := H.induce_le (by simpa [H] using hSV)
  have hEX : E(H) = X := by simp [H, inter_eq_right.mpr hX]
  have hlink_mem : ∀ {e : β} {a b : α}, H.IsLink e a b → a ∈ S ∧ b ∈ S := by
    intro e a b hab
    have heX : e ∈ X := hEX ▸ hab.edge_mem
    have habG : G.IsLink e a b := restrict_le.isLink_mono hab
    exact ⟨⟨habG.left_mem, e, heX, habG.inc_left⟩, ⟨habG.right_mem, e, heX, habG.inc_right⟩⟩
  have hreach_S : ∀ {a b : α}, a ∈ S → (H₀.Reachable a b ↔ H.Reachable a b) := by
    intro a b haS
    refine ⟨Reachable.mono hH₀_le, fun hr ↦ ?_⟩
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr; clear hr
    induction p with
    | nil => exact Reachable.refl haS
    | @cons x y z e he p' ih =>
      obtain ⟨hxS, hyS⟩ := hlink_mem he
      have he₀ : H₀.IsLink e x y := by simpa [H₀] using ⟨he, hxS, hyS⟩
      exact he₀.reachable.trans (ih hyS)
  have hreach_notS : ∀ {a b : α}, a ∈ V(G) → a ∉ S → (H.Reachable a b ↔ b = a) := by
    intro a b haV haS
    refine ⟨fun hr ↦ ?_, ?_⟩
    · obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr; clear hr
      cases p with
      | nil => rfl
      | cons e he _ => exact (haS (hlink_mem he).1).elim
    · rintro rfl
      exact Reachable.refl (by simpa [H] using haV)
  let φ : H₀.toSimpleGraph.ConnectedComponent ⊕ ↑(V(G) \ S) →
      H.toSimpleGraph.ConnectedComponent
    | Sum.inl C => C.map (toSimpleGraphHomOfLE hH₀_le)
    | Sum.inr z => H.toSimpleGraph.connectedComponentMk ⟨z.1, z.2.1⟩
  have hinj : Injective φ := by
    rintro (C₁ | z₁) (C₂ | z₂) hφ
    · induction C₁ using SimpleGraph.ConnectedComponent.ind with | h u => ?_
      induction C₂ using SimpleGraph.ConnectedComponent.ind with | h w => ?_
      have huw : H.Reachable u.1 w.1 :=
        (map_toSimpleGraphHomOfLE_connectedComponentMk_eq_map_iff hH₀_le).mp hφ
      exact congrArg Sum.inl
        (toSimpleGraph_connectedComponentMk_eq_iff.mpr ((hreach_S u.2).mpr huw))
    · induction C₁ using SimpleGraph.ConnectedComponent.ind with | h u => ?_
      have huz : H.Reachable u.1 z₂.1 :=
        (map_toSimpleGraphHomOfLE_connectedComponentMk_eq_iff hH₀_le).mp hφ
      have heq : u.1 = z₂.1 := (hreach_notS z₂.2.1 z₂.2.2).mp huz.symm
      exact (z₂.2.2 (heq ▸ u.2)).elim
    · induction C₂ using SimpleGraph.ConnectedComponent.ind with | h w => ?_
      have hwz : H.Reachable w.1 z₁.1 :=
        (map_toSimpleGraphHomOfLE_connectedComponentMk_eq_iff hH₀_le).mp hφ.symm
      have heq : w.1 = z₁.1 := (hreach_notS z₁.2.1 z₁.2.2).mp hwz.symm
      exact (z₁.2.2 (heq ▸ w.2)).elim
    · have hz : H.Reachable z₁.1 z₂.1 := toSimpleGraph_connectedComponentMk_eq_iff.mp hφ
      exact congrArg Sum.inr (Subtype.ext ((hreach_notS z₁.2.1 z₁.2.2).mp hz).symm)
  have hsurj : Surjective φ := by
    intro D
    induction D using SimpleGraph.ConnectedComponent.ind with | h v => ?_
    by_cases hvS : v.1 ∈ S
    · refine ⟨Sum.inl (H₀.toSimpleGraph.connectedComponentMk ⟨v.1, hvS⟩), ?_⟩
      exact (map_toSimpleGraphHomOfLE_connectedComponentMk_eq_iff hH₀_le).mpr (Reachable.refl v.2)
    · exact ⟨Sum.inr ⟨v.1, v.2, hvS⟩, rfl⟩
  have hVfin : V(G).Finite := Set.toFinite V(G)
  have hSfin : Finite V(H₀) := (hVfin.subset hSV).to_subtype
  have hCfin : Finite H₀.toSimpleGraph.ConnectedComponent :=
    Finite.of_equiv _ H₀.connectedComponentEquiv
  have hIfin : Finite ↑(V(G) \ S) := hVfin.sdiff.to_subtype
  have hcard : H.componentCount = H₀.componentCount + (V(G) \ S).ncard := by
    rw [componentCount_eq_natCard_toSimpleGraph, componentCount_eq_natCard_toSimpleGraph,
      ← Nat.card_coe_set_eq (V(G) \ S), ← Nat.card_sum]
    exact Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩).symm
  have hsplit : (V(G) \ S).ncard + S.ncard = V(G).ncard :=
    ncard_sdiff_add_ncard_of_subset hSV hVfin
  rw [nu_def, kappa_def]
  change H.componentCount + S.ncard = H₀.componentCount + V(G).ncard
  omega

/-- Subtracted component-count identity $k(X) = \kappa(X) + |V(G)| - \nu(X)$ for `X ⊆ E(G)` on a
finite-vertex multigraph `G` (guarded by `Graph.nu_le_ncard_vertexSet (G := G) X`). -/
theorem Graph.componentCount_restrict_eq_kappa_add_sub [Finite V(G)] {X : Set β} (hX : X ⊆ E(G)) :
    (G.restrict X).componentCount = (Graph.kappa G) X + V(G).ncard - (Graph.nu G) X := by
  have hadd := Graph.componentCount_restrict_add_nu hX
  have hle := Graph.nu_le_ncard_vertexSet (G := G) X
  omega

/-- For `X ⊆ E(G)` on a finite-vertex multigraph `G`, the isolated-free component count satisfies
`(Graph.kappa G) X ≤ (Graph.nu G) X`. -/
theorem Graph.kappa_le_nu [Finite V(G)] {X : Set β} (hX : X ⊆ E(G)) :
    (Graph.kappa G) X ≤ (Graph.nu G) X := by
  have _ : Finite V(G.restrict X) := by rw [vertexSet_restrict]; infer_instance
  have hle : (G.restrict X).componentCount ≤ V(G).ncard := by
    simpa [vertexSet_restrict] using (G.restrict X).componentCount_le_ncard_vertexSet
  have hadd := Graph.componentCount_restrict_add_nu hX
  omega

/-- Graphic-matroid subset rank in terms of $|V(G)|$ and $k(X)$: for `X ⊆ E(G)` on a
finite-vertex multigraph `G`, $\rho(X) = |V(G)| - k(X)$. -/
theorem Graph.cycleMatroid_rk_eq_ncard_vertexSet_sub_componentCount [Finite V(G)] {X : Set β}
    (hX : X ⊆ E(G)) :
    G.cycleMatroid.rk X = V(G).ncard - (G.restrict X).componentCount := by
  have _ : Finite V(G.restrict X) := by rw [vertexSet_restrict]; infer_instance
  have hres := (G.restrict X).cycleMatroid_rank_eq
  rw [vertexSet_restrict, G.cycleMatroid_restrict hX, ← Matroid.rk_ground,
    Matroid.restrict_ground_eq, Matroid.restrict_rk_eq _ Subset.rfl] at hres
  exact hres

/-- Graphic-matroid subset rank formula in terms of $\nu(X)$ and $\kappa(X)$: for `X ⊆ E(G)` on a
finite-vertex multigraph `G`, $\rho(X) = \nu(X) - \kappa(X)$. -/
theorem Graph.cycleMatroid_rk_eq_nu_sub_kappa [Finite V(G)] {X : Set β} (hX : X ⊆ E(G)) :
    G.cycleMatroid.rk X = (Graph.nu G) X - (Graph.kappa G) X := by
  have _ : Finite V(G.restrict X) := by rw [vertexSet_restrict]; infer_instance
  have hle : (G.restrict X).componentCount ≤ V(G).ncard := by
    simpa [vertexSet_restrict] using (G.restrict X).componentCount_le_ncard_vertexSet
  have hadd := Graph.componentCount_restrict_add_nu hX
  rw [Graph.cycleMatroid_rk_eq_ncard_vertexSet_sub_componentCount hX]
  omega

end EdgeSubsetInvariants

/-! ### 2. Dual of a Set Function and Bond-Matroid Rank -/

section DualSetFun

variable {α : Type u} {β : Type v}

/-- The dual $r^* : 2^E \to \mathbb{R}$ of a real-valued set function $r$ with respect to an
ambient ground set `E`, defined by $r^*(X) = |X| + r(E \setminus X) - r(E) + r(\emptyset)$. -/
noncomputable def Graph.dualSetFun (E : Set β) (r : Set β → ℝ) (X : Set β) : ℝ :=
  (X.ncard : ℝ) + r (E \ X) - r E + r ∅

/-- Unfolding characterization of `Graph.dualSetFun`. -/
theorem Graph.dualSetFun_def (E : Set β) (r : Set β → ℝ) (X : Set β) :
    dualSetFun E r X = (X.ncard : ℝ) + r (E \ X) - r E + r ∅ := rfl

/-- Evaluating `dualSetFun E r` at `∅` recovers `r ∅`. -/
@[simp]
theorem Graph.dualSetFun_empty (E : Set β) (r : Set β → ℝ) :
    dualSetFun E r ∅ = r ∅ := by
  simp [dualSetFun_def]

/-- Involution property $(r^*)^*(X) = r(X)$ of `Graph.dualSetFun` on subsets `X ⊆ E` of a finite
set `E`. -/
theorem Graph.dualSetFun_dualSetFun {E : Set β} [Finite E] {r : Set β → ℝ} {X : Set β} (hX : X
    ⊆ E) :
    dualSetFun E (dualSetFun E r) X = r X := by
  have hEfin : E.Finite := Set.toFinite E
  have hcard : (E \ X).ncard + X.ncard = E.ncard := ncard_sdiff_add_ncard_of_subset hX hEfin
  have hcardR : ((E \ X).ncard : ℝ) + (X.ncard : ℝ) = (E.ncard : ℝ) := by exact_mod_cast hcard
  have hsdiff : E \ (E \ X) = X := sdiff_sdiff_cancel_left hX
  rw [dualSetFun_def, dualSetFun_empty, dualSetFun_def E r (E \ X), dualSetFun_def E r E,
    hsdiff, Set.sdiff_self]
  linarith

/-- When `G` has finitely many edges and `X ⊆ E(G)`, the set-function dual of the graphic rank
function `Y ↦ (G.cycleMatroid.rk Y : ℝ)` on `E(G)` evaluates to `(G.bondMatroid.rk X : ℝ)`. -/
theorem Graph.dualSetFun_cycleMatroid_rk_eq_bondMatroid_rk {G : Graph α β} [Finite E(G)] {X : Set β}
    (hX : X ⊆ E(G)) :
    dualSetFun E(G) (fun Y ↦ (G.cycleMatroid.rk Y : ℝ)) X = (G.bondMatroid.rk X : ℝ) := by
  have hdual : G.cycleMatroid✶.rk X + G.cycleMatroid.rank =
      G.cycleMatroid.rk (G.cycleMatroid.E \ X) + X.ncard :=
    G.cycleMatroid.dual_rk_add_rank (by rwa [G.cycleMatroid_ground])
  rw [← G.bondMatroid_def, ← G.cycleMatroid.rk_ground, G.cycleMatroid_ground] at hdual
  have hdualR : (G.bondMatroid.rk X : ℝ) + (G.cycleMatroid.rk E(G) : ℝ) =
      (G.cycleMatroid.rk (E(G) \ X) : ℝ) + (X.ncard : ℝ) := by
    exact_mod_cast hdual
  rw [dualSetFun_def, G.cycleMatroid.rk_empty, Nat.cast_zero]
  linarith

end DualSetFun

/-! ### 3. Coloops, Null Graphs, and Multigraph Invariants -/

section ColoopNullInvariant

variable {α : Type u} {β : Type v} {γ : Type w} {G : Graph α β}

/-- Component-count characterization of coloops (bridges) on a finite-vertex multigraph: `e` is a
coloop of `G.cycleMatroid` if and only if `e ∈ E(G)` and deleting `e` strictly increases the
number of connected components of `G`. -/
theorem Graph.isColoop_cycleMatroid_iff_componentCount_lt [Finite V(G)] {e : β} :
    G.cycleMatroid.IsColoop e ↔
      e ∈ E(G) ∧ G.componentCount < (G.deleteEdges {e}).componentCount := by
  rw [G.cycleMatroid_isColoop_iff]
  refine ⟨fun hb ↦ ⟨hb.mem_edgeSet, ?_⟩, fun ⟨_, hlt⟩ ↦ ?_⟩
  · rw [hb.componentCount_deleteEdges]
    omega
  · by_contra hnb
    rw [componentCount_deleteEdges_of_not_isBridge hnb] at hlt
    exact lt_irrefl _ hlt

/-- A multigraph `G` is a null graph if its edge set is empty (`E(G) = ∅`). -/
def Graph.IsNullGraph (G : Graph α β) : Prop := E(G) = ∅

/-- Unfolding characterization of `Graph.IsNullGraph`. -/
theorem Graph.isNullGraph_def (G : Graph α β) : (Graph.IsNullGraph G) ↔ E(G) = ∅ := Iff.rfl

/-- Simp characterization of `Graph.IsNullGraph`. -/
@[simp, grind =]
theorem Graph.isNullGraph_iff : (Graph.IsNullGraph G) ↔ E(G) = ∅ := Iff.rfl

/-- Every edgeless multigraph `Graph.noEdge V β` is a null graph. -/
theorem Graph.isNullGraph_noEdge (V : Set α) : Graph.IsNullGraph (Graph.noEdge V β) := by
  simp

/-- The empty multigraph `⊥` is a null graph. -/
theorem Graph.isNullGraph_bot : Graph.IsNullGraph (⊥ : Graph α β) := by
  simp

/-- Every null graph equals `Graph.noEdge V(G) β`. -/
theorem Graph.IsNullGraph.eq_noEdge (h : (Graph.IsNullGraph G)) : G = Graph.noEdge V(G) β := by
  refine Graph.ext rfl fun e u v ↦ ?_
  simp only [noEdge_isLink, iff_false]
  exact fun hlink ↦ by
    have he : e ∈ E(G) := hlink.edge_mem
    rw [isNullGraph_iff.mp h] at he
    exact he

end ColoopNullInvariant

/-- A function `F : Graph α β → γ` is a multigraph invariant if isomorphic multigraphs have equal
values under `F`. -/
def Graph.IsGraphInvariant {α : Type u} {β : Type v} {γ : Type w} (F : Graph α β → γ) : Prop :=
  ∀ ⦃G H : Graph α β⦄, Nonempty (G.Iso H) → F G = F H

/-- Unfolding characterization of `Graph.IsGraphInvariant`. -/
theorem Graph.isGraphInvariant_def {α : Type u} {β : Type v} {γ : Type w}
    (F : Graph α β → γ) :
    Graph.IsGraphInvariant F ↔ ∀ ⦃G H : Graph α β⦄, Nonempty (G.Iso H) → F G = F H := Iff.rfl

/-- Applying a multigraph invariant across an explicit isomorphism `G.Iso H`. -/
theorem Graph.IsGraphInvariant.apply_of_iso {α : Type u} {β : Type v} {γ : Type w}
    {F : Graph α β → γ} (hF : Graph.IsGraphInvariant F) {G H : Graph α β} (e : G.Iso H) :
    F G = F H :=
  hF ⟨e⟩

/-- A function `F : SimpleGraph V → γ` is a simple-graph invariant if isomorphic simple graphs have
equal values under `F`. -/
def SimpleGraph.IsGraphInvariant {V : Type u} {γ : Type w} (F : SimpleGraph V → γ) : Prop :=
  ∀ ⦃G H : SimpleGraph V⦄, Nonempty (G ≃g H) → F G = F H

/-- Unfolding characterization of `SimpleGraph.IsGraphInvariant`. -/
theorem SimpleGraph.isGraphInvariant_def {V : Type u} {γ : Type w} (F : SimpleGraph V → γ) :
    SimpleGraph.IsGraphInvariant F ↔ ∀ ⦃G H : SimpleGraph V⦄, Nonempty (G ≃g H) → F G = F H :=
  Iff.rfl

/-- Applying a simple-graph invariant across an explicit isomorphism `G ≃g H`. -/
theorem SimpleGraph.IsGraphInvariant.apply_of_iso {V : Type u} {γ : Type w}
    {F : SimpleGraph V → γ} (hF : SimpleGraph.IsGraphInvariant F) {G H : SimpleGraph V}
    (e : G ≃g H) : F G = F H :=
  hF ⟨e⟩


/-! ### 4. Partial $\Lambda$-Assignments, Colour Classes, Extensions, and Total Assignments -/

/-- A partial $\Lambda$-assignment on a vertex type `V`: a subset `dom : Set V` of coloured
vertices together with an assignment `assign : dom → Λ`. -/
@[ext]
structure PartialAssignment (V : Type u) (Λ : Type v) where
  /-- The domain `W ⊆ V` of vertices coloured by the partial assignment. -/
  dom : Set V
  /-- The colour assigned to each vertex in `dom`. -/
  assign : dom → Λ

/-- A partial $q$-assignment on `V`, assigning colours in `Fin q` to a subset of `V`. -/
abbrev PartialColorAssignment (V : Type u) (q : ℕ) := PartialAssignment V (Fin q)

namespace PartialAssignment

section Basic

variable {V : Type u} {Λ : Type v}

/-- Extensionality of `PartialAssignment` via domain equality and pointwise equality on `dom`. -/
theorem ext_assign {f g : PartialAssignment V Λ} (hdom : f.dom = g.dom)
    (hassign : ∀ (v : V) (hv : v ∈ f.dom), f.assign ⟨v, hv⟩ = g.assign ⟨v, hdom ▸ hv⟩) :
    f = g := by
  rcases f with ⟨df, af⟩
  rcases g with ⟨dg, ag⟩
  dsimp at hdom hassign
  subst hdom
  congr
  funext ⟨v, hv⟩
  exact hassign v hv

private theorem dite_isSome_get (o : Option Λ) :
    @dite (Option Λ) (o.isSome = true) (Classical.propDecidable (o.isSome = true))
      (fun h ↦ some (o.get h)) (fun _ ↦ none) = o := by
  cases o <;> simp

/-- Canonical equivalence between `PartialAssignment V Λ` and `V → Option Λ`, mapping coloured
vertices `v ∈ f.dom` to `some (f.assign ⟨v, hv⟩)` and uncoloured vertices to `none`. -/
noncomputable def toOptionEquiv (V : Type u) (Λ : Type v) :
    PartialAssignment V Λ ≃ (V → Option Λ) where
  toFun f v :=
    @dite (Option Λ) (v ∈ f.dom) (Classical.propDecidable (v ∈ f.dom))
      (fun hv ↦ some (f.assign ⟨v, hv⟩)) (fun _ ↦ none)
  invFun φ :=
    { dom := {v : V | (φ v).isSome}
      assign := fun v ↦ (φ v.1).get v.2 }
  left_inv f := by
    symm
    refine ext_assign ?_ fun v hv ↦ ?_
    · ext w
      by_cases hw : w ∈ f.dom <;> simp [hw]
    · simp [hv]
  right_inv φ := by
    funext v
    exact dite_isSome_get (φ v)

/-- Pointwise unfolding of `PartialAssignment.toOptionEquiv`. -/
theorem toOptionEquiv_apply (f : PartialAssignment V Λ) (v : V) :
    toOptionEquiv V Λ f v =
      @dite (Option Λ) (v ∈ f.dom) (Classical.propDecidable (v ∈ f.dom))
        (fun hv ↦ some (f.assign ⟨v, hv⟩)) (fun _ ↦ none) := rfl

/-- On `v ∈ f.dom`, `toOptionEquiv V Λ f v` evaluates to `some (f.assign ⟨v, hv⟩)`. -/
@[simp]
theorem toOptionEquiv_apply_of_mem {f : PartialAssignment V Λ} {v : V} (hv : v ∈ f.dom) :
    toOptionEquiv V Λ f v = some (f.assign ⟨v, hv⟩) := by
  simp [toOptionEquiv_apply, hv]

/-- Outside `f.dom`, `toOptionEquiv V Λ f v` evaluates to `none`. -/
@[simp]
theorem toOptionEquiv_apply_of_notMem {f : PartialAssignment V Λ} {v : V} (hv : v ∉ f.dom) :
    toOptionEquiv V Λ f v = none := by
  simp [toOptionEquiv_apply, hv]

/-- Unfolding characterization of `(toOptionEquiv V Λ).symm`. -/
theorem toOptionEquiv_symm_apply (φ : V → Option Λ) :
    (toOptionEquiv V Λ).symm φ = ⟨{v : V | (φ v).isSome}, fun v ↦ (φ v.1).get v.2⟩ := rfl

/-- The domain of `(toOptionEquiv V Λ).symm φ` is `{v | (φ v).isSome}`. -/
@[simp]
theorem dom_toOptionEquiv_symm (φ : V → Option Λ) :
    ((toOptionEquiv V Λ).symm φ).dom = {v : V | (φ v).isSome} := rfl

/-- The colour assigned by `(toOptionEquiv V Λ).symm φ` at `v` is `(φ v.1).get v.2`. -/
@[simp]
theorem assign_toOptionEquiv_symm (φ : V → Option Λ)
    (v : ((toOptionEquiv V Λ).symm φ).dom) :
    ((toOptionEquiv V Λ).symm φ).assign v = (φ v.1).get v.2 := rfl

/-- When both `V` and `Λ` are finite, `PartialAssignment V Λ` is finite. -/
instance instFinite [Finite V] [Finite Λ] : Finite (PartialAssignment V Λ) :=
  Finite.of_equiv (V → Option Λ) (toOptionEquiv V Λ).symm

/-- The empty partial assignment with `dom = ∅`. -/
def empty : PartialAssignment V Λ where
  dom := ∅
  assign v := v.2.elim

/-- Unfolding characterization of `PartialAssignment.empty`. -/
theorem empty_def : (empty : PartialAssignment V Λ) = ⟨∅, fun v ↦ v.2.elim⟩ := rfl

/-- `PartialAssignment V Λ` is inhabited by `PartialAssignment.empty`. -/
instance instInhabited : Inhabited (PartialAssignment V Λ) := ⟨empty⟩

/-- The domain of `PartialAssignment.empty` is `∅`. -/
@[simp, grind =]
theorem dom_empty : (empty : PartialAssignment V Λ).dom = ∅ := rfl

/-- The total $\Lambda$-assignment induced by an everywhere-defined function `f : V → Λ`. -/
def total (f : V → Λ) : PartialAssignment V Λ where
  dom := Set.univ
  assign v := f v.1

/-- Unfolding characterization of `PartialAssignment.total`. -/
theorem total_def (f : V → Λ) : total f = ⟨Set.univ, fun v ↦ f v.1⟩ := rfl

/-- The domain of `PartialAssignment.total f` is `Set.univ`. -/
@[simp, grind =]
theorem dom_total (f : V → Λ) : (total f).dom = Set.univ := rfl

/-- Evaluating `(PartialAssignment.total f).assign` returns `f v.1`. -/
@[simp, grind =]
theorem assign_total (f : V → Λ) (v : (total f).dom) : (total f).assign v = f v.1 := rfl

/-- `PartialAssignment.total` is injective. -/
theorem total_injective : Injective (total : (V → Λ) → PartialAssignment V Λ) := by
  intro f g hfg
  funext v
  have hv := congrArg (fun p : PartialAssignment V Λ ↦ toOptionEquiv V Λ p v) hfg
  have hvf : toOptionEquiv V Λ (total f) v = some (f v) := toOptionEquiv_apply_of_mem (mem_univ v)
  have hvg : toOptionEquiv V Λ (total g) v = some (g v) := toOptionEquiv_apply_of_mem (mem_univ v)
  exact Option.some_injective Λ (hvf.symm.trans (hv.trans hvg))

/-- The set $V \setminus \mathrm{dom}\,f$ of vertices left uncoloured by `f`. -/
def uncoloredVerts (f : PartialAssignment V Λ) : Set V :=
  Set.univ \ f.dom

/-- Unfolding characterization of `PartialAssignment.uncoloredVerts`. -/
theorem uncoloredVerts_def (f : PartialAssignment V Λ) :
    f.uncoloredVerts = Set.univ \ f.dom := rfl

/-- A vertex belongs to `f.uncoloredVerts` if and only if it does not lie in `f.dom`. -/
@[simp, grind =]
theorem mem_uncoloredVerts_iff {f : PartialAssignment V Λ} {v : V} :
    v ∈ f.uncoloredVerts ↔ v ∉ f.dom := by
  simp [uncoloredVerts_def]

/-- Under `PartialAssignment.empty`, every vertex is uncoloured. -/
@[simp]
theorem uncoloredVerts_empty : (empty : PartialAssignment V Λ).uncoloredVerts = Set.univ := by
  ext v
  simp

/-- Under `PartialAssignment.total g`, no vertex is uncoloured. -/
@[simp]
theorem uncoloredVerts_total (g : V → Λ) : (total g).uncoloredVerts = ∅ := by
  ext v
  simp

/-- The coloured domain and uncoloured vertex set of `f` are disjoint. -/
theorem disjoint_dom_uncoloredVerts (f : PartialAssignment V Λ) :
    Disjoint f.dom f.uncoloredVerts :=
  disjoint_left.mpr fun _ hv hnv ↦ (mem_uncoloredVerts_iff.mp hnv) hv

/-- The coloured and uncoloured vertices of `f` partition `Set.univ`. -/
@[simp]
theorem dom_union_uncoloredVerts (f : PartialAssignment V Λ) :
    f.dom ∪ f.uncoloredVerts = Set.univ := by
  ext v
  by_cases hv : v ∈ f.dom <;> simp [hv]

end Basic

/-! ### 5. Colour Classes and Disjoint-Tuple Correspondence -/

section ColorClasses

variable {V : Type u} {Λ : Type v}

/-- The colour class $C_f(c) = f^{-1}(c)$ of a colour `c : Λ` under a partial assignment `f`. -/
def colorClass (f : PartialAssignment V Λ) (c : Λ) : Set V :=
  {v : V | ∃ hv : v ∈ f.dom, f.assign ⟨v, hv⟩ = c}

/-- Unfolding characterization of `PartialAssignment.colorClass`. -/
theorem colorClass_def (f : PartialAssignment V Λ) (c : Λ) :
    f.colorClass c = {v : V | ∃ hv : v ∈ f.dom, f.assign ⟨v, hv⟩ = c} := rfl

/-- Membership characterization of `f.colorClass c`. -/
@[simp, grind =]
theorem mem_colorClass_iff {f : PartialAssignment V Λ} {c : Λ} {v : V} :
    v ∈ f.colorClass c ↔ ∃ hv : v ∈ f.dom, f.assign ⟨v, hv⟩ = c := Iff.rfl

/-- Every colour class of `f` is contained in `f.dom`. -/
theorem colorClass_subset_dom (f : PartialAssignment V Λ) (c : Λ) :
    f.colorClass c ⊆ f.dom :=
  fun _ ⟨hv, _⟩ ↦ hv

/-- Every colour class of `PartialAssignment.empty` is empty. -/
@[simp]
theorem colorClass_empty (c : Λ) : (empty : PartialAssignment V Λ).colorClass c = ∅ := by
  ext v
  simp

/-- The colour class of `c` under `PartialAssignment.total g` is the preimage `g ⁻¹' {c}`. -/
@[simp]
theorem colorClass_total (g : V → Λ) (c : Λ) : (total g).colorClass c = g ⁻¹' {c} := by
  ext v
  simp [total]

/-- Distinct colours have disjoint colour classes under any partial assignment `f`. -/
theorem pairwise_disjoint_colorClass (f : PartialAssignment V Λ) :
    Pairwise (Disjoint on f.colorClass) := by
  intro c₁ c₂ hne
  refine disjoint_left.mpr ?_
  rintro v ⟨hv₁, hc₁⟩ ⟨_, hc₂⟩
  exact hne (hc₁.symm.trans hc₂)

/-- The union of all colour classes of `f` equals `f.dom`. -/
@[simp]
theorem iUnion_colorClass_eq_dom (f : PartialAssignment V Λ) :
    (⋃ c : Λ, f.colorClass c) = f.dom := by
  ext v
  simp only [mem_iUnion, mem_colorClass_iff]
  exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨f.assign ⟨v, hv⟩, hv, rfl⟩⟩

/-- Canonical bijection between partial $\Lambda$-assignments on `V` and $\Lambda$-indexed tuples
of pairwise disjoint subsets of `V`, sending `f` to `f.colorClass`. -/
noncomputable def equivDisjointTuple (V : Type u) (Λ : Type v) :
    PartialAssignment V Λ ≃ {C : Λ → Set V // Pairwise (Disjoint on C)} where
  toFun f := ⟨f.colorClass, f.pairwise_disjoint_colorClass⟩
  invFun C :=
    { dom := ⋃ c : Λ, C.1 c
      assign := fun v ↦ (mem_iUnion.mp v.2).choose }
  left_inv f := by
    refine ext_assign (f.iUnion_colorClass_eq_dom) fun v hv ↦ ?_
    dsimp
    have hspec : v ∈ f.colorClass (mem_iUnion.mp hv).choose := (mem_iUnion.mp hv).choose_spec
    obtain ⟨hv', hassign⟩ := mem_colorClass_iff.mp hspec
    exact hassign.symm
  right_inv C := by
    apply Subtype.ext
    funext c
    ext v
    simp only [mem_colorClass_iff]
    constructor
    · rintro ⟨hv, rfl⟩
      exact (mem_iUnion.mp hv).choose_spec
    · intro hvC
      have hv : v ∈ ⋃ i : Λ, C.1 i := mem_iUnion.mpr ⟨c, hvC⟩
      refine ⟨hv, by_contra fun hne ↦ ?_⟩
      exact disjoint_left.mp (C.2 hne) (mem_iUnion.mp hv).choose_spec hvC

/-- Evaluating `equivDisjointTuple V Λ f` at `c` yields `f.colorClass c`. -/
@[simp]
theorem coe_equivDisjointTuple_apply (f : PartialAssignment V Λ) (c : Λ) :
    (equivDisjointTuple V Λ f).1 c = f.colorClass c := rfl

/-- The domain of `(equivDisjointTuple V Λ).symm C` is `⋃ c, C.1 c`. -/
@[simp]
theorem dom_equivDisjointTuple_symm (C : {C : Λ → Set V // Pairwise (Disjoint on C)}) :
    ((equivDisjointTuple V Λ).symm C).dom = ⋃ c : Λ, C.1 c := rfl

/-- The colour class of `c` under `(equivDisjointTuple V Λ).symm C` equals `C.1 c`. -/
@[simp]
theorem colorClass_equivDisjointTuple_symm (C : {C : Λ → Set V // Pairwise (Disjoint on C)})
    (c : Λ) : ((equivDisjointTuple V Λ).symm C).colorClass c = C.1 c := by
  change (equivDisjointTuple V Λ ((equivDisjointTuple V Λ).symm C)).1 c = C.1 c
  rw [Equiv.apply_symm_apply]

end ColorClasses

/-! ### 6. Extensions and Total Assignments -/

section Extensions

variable {V : Type u} {Λ : Type v}

/-- `f.Extends g` means that `g` is an extension of `f` ($f \subseteq g$): `f.dom ⊆ g.dom` and
`g.assign` agrees with `f.assign` on `f.dom`. -/
def Extends (f g : PartialAssignment V Λ) : Prop :=
  ∃ h : f.dom ⊆ g.dom, ∀ v : f.dom, g.assign ⟨v.1, h v.2⟩ = f.assign v

/-- Unfolding characterization of `PartialAssignment.Extends`. -/
theorem extends_def (f g : PartialAssignment V Λ) :
    f.Extends g ↔ ∃ h : f.dom ⊆ g.dom, ∀ v : f.dom, g.assign ⟨v.1, h v.2⟩ = f.assign v :=
  Iff.rfl

/-- Partial order on `PartialAssignment V Λ` given by extension (`f ≤ g ↔ f.Extends g`). -/
instance instPartialOrder : PartialOrder (PartialAssignment V Λ) where
  le f g := f.Extends g
  le_refl f := ⟨Subset.rfl, fun _ ↦ rfl⟩
  le_trans f g k := by
    rintro ⟨hfg, hag⟩ ⟨hgk, hak⟩
    exact ⟨hfg.trans hgk, fun v ↦ (hak ⟨v.1, hfg v.2⟩).trans (hag v)⟩
  le_antisymm f g := by
    rintro ⟨hfg, hag⟩ ⟨hgf, _⟩
    exact ext_assign (Subset.antisymm hfg hgf) fun v hv ↦ (hag ⟨v, hv⟩).symm

/-- Order characterization: `f ≤ g` if and only if `f.Extends g`. -/
theorem le_iff_extends {f g : PartialAssignment V Λ} :
    f ≤ g ↔ f.Extends g := Iff.rfl

/-- If `f ≤ g`, then `f.dom ⊆ g.dom`. -/
theorem dom_subset_of_le {f g : PartialAssignment V Λ} (h : f ≤ g) :
    f.dom ⊆ g.dom := h.1

/-- Colour-class characterization of the extension order: `f ≤ g` holds if and only if every colour
class of `f` is contained in the corresponding colour class of `g`. -/
theorem le_iff_forall_colorClass_subset {f g : PartialAssignment V Λ} :
    f ≤ g ↔ ∀ c : Λ, f.colorClass c ⊆ g.colorClass c := by
  refine ⟨fun ⟨hsub, hag⟩ c v ⟨hv, hfv⟩ ↦ ⟨hsub hv, (hag ⟨v, hv⟩).trans hfv⟩, fun h ↦ ?_⟩
  have hsub : f.dom ⊆ g.dom := fun v hv ↦
    (h (f.assign ⟨v, hv⟩) ⟨hv, rfl⟩).1
  exact ⟨hsub, fun v ↦ (h (f.assign v) ⟨v.2, rfl⟩).2⟩

/-- The empty partial assignment is extended by every partial assignment. -/
@[simp]
theorem empty_le (f : PartialAssignment V Λ) : (empty : PartialAssignment V Λ) ≤ f :=
  ⟨empty_subset _, fun v ↦ v.2.elim⟩

/-- A partial assignment `f` is total if every vertex of `V` is coloured (`f.dom = Set.univ`). -/
def IsTotal (f : PartialAssignment V Λ) : Prop := f.dom = Set.univ

/-- Unfolding characterization of `PartialAssignment.IsTotal`. -/
theorem isTotal_def (f : PartialAssignment V Λ) : f.IsTotal ↔ f.dom = Set.univ := Iff.rfl

/-- Simp characterization of `PartialAssignment.IsTotal`. -/
@[simp, grind =]
theorem isTotal_iff {f : PartialAssignment V Λ} : f.IsTotal ↔ f.dom = Set.univ := Iff.rfl

/-- Every assignment `PartialAssignment.total g` is total. -/
theorem isTotal_total (g : V → Λ) : (total g).IsTotal := rfl

/-- Equivalence between total partial assignments `{f : PartialAssignment V Λ // f.IsTotal}` and
total functions `V → Λ`. -/
def totalEquiv : {f : PartialAssignment V Λ // f.IsTotal} ≃ (V → Λ) where
  toFun f v := f.1.assign ⟨v, f.2.symm ▸ mem_univ v⟩
  invFun g := ⟨total g, isTotal_total g⟩
  left_inv := by
    rintro ⟨⟨dom, assign⟩, hdom⟩
    dsimp [IsTotal] at hdom
    subst hdom
    rfl
  right_inv _ := rfl

/-- Evaluating `PartialAssignment.totalEquiv f` at `v : V`. -/
@[simp]
theorem totalEquiv_apply (f : {f : PartialAssignment V Λ // f.IsTotal}) (v : V) :
    totalEquiv f v = f.1.assign ⟨v, f.2.symm ▸ mem_univ v⟩ := rfl

/-- The underlying partial assignment of `totalEquiv.symm g` is `total g`. -/
@[simp]
theorem coe_totalEquiv_symm (g : V → Λ) :
    (totalEquiv.symm g).1 = total g := rfl

end Extensions

end PartialAssignment

/-! ### 7. Chromons and Partial Colourings on Simple Graphs -/


section ChromonsAndPartialColorings

variable {V : Type u} {Λ : Type v}

/-- A chromon (monochromatic connected component) of `(G, f)` is a pair `⟨c, K⟩` consisting of a
colour `c : Λ` and a connected component `K` of the subgraph `G.induce (f.colorClass c)` induced
by the colour class of `c`. -/
def SimpleGraph.Chromon (G : SimpleGraph V) (f : PartialAssignment V Λ) : Type (max u v) :=
  Σ c : Λ, (G.induce (f.colorClass c)).ConnectedComponent


/-- When both `V` and `Λ` are finite, `(G, f)` has finitely many chromons. -/
instance SimpleGraph.Chromon.instFinite [Finite V] [Finite Λ] {G : SimpleGraph V} {f :
    PartialAssignment V Λ} :
    Finite ((SimpleGraph.Chromon G) f) := by
  unfold Chromon
  have _ : ∀ c : Λ, Finite (G.induce (f.colorClass c)).ConnectedComponent := fun c ↦
    Finite.of_surjective (G.induce (f.colorClass c)).connectedComponentMk
      fun K ↦ K.ind fun v ↦ ⟨v, rfl⟩
  infer_instance

/-- The set of ambient vertices belonging to a chromon `K : G.Chromon f`. -/
def SimpleGraph.Chromon.verts {G : SimpleGraph V} {f : PartialAssignment V Λ} (K :
    (SimpleGraph.Chromon G) f) : Set V :=
  Subtype.val '' (K.2.supp : Set ↑(f.colorClass K.1))

/-- Unfolding characterization of `SimpleGraph.Chromon.verts`. -/
theorem SimpleGraph.Chromon.verts_def {G : SimpleGraph V} {f : PartialAssignment V Λ} (K :
    (SimpleGraph.Chromon G) f) :
    K.verts = Subtype.val '' (K.2.supp : Set ↑(f.colorClass K.1)) := rfl

/-- Membership characterization of `K.verts`. -/
@[simp, grind =]
theorem SimpleGraph.Chromon.mem_verts_iff {G : SimpleGraph V} {f : PartialAssignment V Λ} (K :
    (SimpleGraph.Chromon G) f) {v : V} :
    v ∈ K.verts ↔ ∃ hv : v ∈ f.colorClass K.1, (⟨v, hv⟩ : ↑(f.colorClass K.1)) ∈ K.2.supp := by
  rw [verts_def, Subtype.coe_image]
  rfl

/-- Every chromon has a nonempty vertex set. -/
theorem SimpleGraph.Chromon.verts_nonempty {G : SimpleGraph V} {f : PartialAssignment V Λ} (K :
    (SimpleGraph.Chromon G) f) :
    K.verts.Nonempty :=
  K.2.nonempty_supp.image Subtype.val

/-- The vertex set of a chromon `K` is contained in its colour class `f.colorClass K.1`. -/
theorem SimpleGraph.Chromon.verts_subset_colorClass {G : SimpleGraph V} {f : PartialAssignment V Λ}
    (K : (SimpleGraph.Chromon G) f) : K.verts ⊆ f.colorClass K.1 := by
  rintro _ ⟨x, _, rfl⟩
  exact x.2

/-- The vertex set of a chromon `K` is contained in `f.dom`. -/
theorem SimpleGraph.Chromon.verts_subset_dom {G : SimpleGraph V} {f : PartialAssignment V Λ} (K
    : (SimpleGraph.Chromon G) f) :
    K.verts ⊆ f.dom :=
  K.verts_subset_colorClass.trans (f.colorClass_subset_dom K.1)

/-- Distinct chromons of `(G, f)` have disjoint vertex sets. -/
theorem SimpleGraph.Chromon.disjoint_verts_of_ne {G : SimpleGraph V} {f : PartialAssignment V Λ}
    {K L : (SimpleGraph.Chromon G) f} (hKL : K ≠ L) : Disjoint K.verts L.verts := by
  refine Set.disjoint_left.mpr fun v hvK hvL ↦ hKL ?_
  rcases K with ⟨cK, compK⟩
  rcases L with ⟨cL, compL⟩
  obtain ⟨hvCK, hsuppK⟩ := (mem_verts_iff ⟨cK, compK⟩).mp hvK
  obtain ⟨hvCL, hsuppL⟩ := (mem_verts_iff ⟨cL, compL⟩).mp hvL
  have hc : cK = cL := by_contra fun hne ↦
    Set.disjoint_left.mp (f.pairwise_disjoint_colorClass hne) hvCK hvCL
  subst hc
  exact congrArg (Sigma.mk cK) (ConnectedComponent.eq_of_common_vertex hsuppK hsuppL)

/-- The union of vertex sets over all chromons of `(G, f)` equals `f.dom`. -/
@[simp]
theorem SimpleGraph.Chromon.iUnion_verts_eq_dom (G : SimpleGraph V) (f : PartialAssignment V Λ) :
    (⋃ K : (SimpleGraph.Chromon G) f, K.verts) = f.dom := by
  refine Subset.antisymm (iUnion_subset fun K ↦ K.verts_subset_dom) fun v hv ↦ ?_
  let c : Λ := f.assign ⟨v, hv⟩
  have hvc : v ∈ f.colorClass c := ⟨hv, rfl⟩
  let K : (SimpleGraph.Chromon G) f := ⟨c, (G.induce (f.colorClass c)).connectedComponentMk ⟨v,
    hvc⟩⟩
  exact mem_iUnion.mpr ⟨K, (mem_verts_iff K).mpr ⟨hvc, ConnectedComponent.connectedComponentMk_mem⟩⟩


/-- A vertex subset `S : Set V` is a proper colour class in `G` if it is a stable (independent)
set in `G`, i.e., no two vertices of `S` are adjacent in `G`. -/
def SimpleGraph.IsProperColorClass (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsIndepSet S

/-- Unfolding characterization of `SimpleGraph.IsProperColorClass`. -/
theorem SimpleGraph.isProperColorClass_def (G : SimpleGraph V) (S : Set V) :
    (SimpleGraph.IsProperColorClass G) S ↔ G.IsIndepSet S := Iff.rfl

/-- Simp characterization of `SimpleGraph.IsProperColorClass`. -/
@[simp, grind =]
theorem SimpleGraph.isProperColorClass_iff {G : SimpleGraph V} {S : Set V} :
    (SimpleGraph.IsProperColorClass G) S ↔ G.IsIndepSet S := Iff.rfl

/-- A partial $\Lambda$-assignment `f` is a partial colouring of `G` if every colour class
`f.colorClass c` is a proper colour class (stable set) in `G`. -/
def SimpleGraph.IsPartialColoring (G : SimpleGraph V) (f : PartialAssignment V Λ) : Prop :=
  ∀ c : Λ, (SimpleGraph.IsProperColorClass G) (f.colorClass c)

/-- Unfolding characterization of `SimpleGraph.IsPartialColoring`. -/
theorem SimpleGraph.isPartialColoring_def (G : SimpleGraph V) (f : PartialAssignment V Λ) :
    (SimpleGraph.IsPartialColoring G) f ↔ ∀ c : Λ, (SimpleGraph.IsProperColorClass G)
    (f.colorClass c) := Iff.rfl

/-- The empty partial assignment is a partial colouring of every simple graph. -/
@[simp]
theorem SimpleGraph.isPartialColoring_empty (G : SimpleGraph V) :
    (SimpleGraph.IsPartialColoring G) (PartialAssignment.empty : PartialAssignment V Λ) :=
  fun c ↦ by simp [IsProperColorClass]

/-- Edgewise characterization of `SimpleGraph.IsPartialColoring`: `f` is a partial colouring of `G`
if and only if no two adjacent coloured vertices receive the same colour. -/
theorem SimpleGraph.isPartialColoring_iff_adj_ne {G : SimpleGraph V} {f : PartialAssignment V Λ} :
    (SimpleGraph.IsPartialColoring G) f ↔
      ∀ ⦃u v : V⦄, G.Adj u v → ∀ hu : u ∈ f.dom, ∀ hv : v ∈ f.dom,
        f.assign ⟨u, hu⟩ ≠ f.assign ⟨v, hv⟩ := by
  rw [isPartialColoring_def]
  constructor
  · intro hf u v hadj hu hv heq
    exact hf (f.assign ⟨u, hu⟩) ⟨hu, rfl⟩ ⟨hv, heq.symm⟩ hadj.ne hadj
  · intro h c u ⟨hu, hcu⟩ v ⟨hv, hcv⟩ _ hadj
    exact h hadj hu hv (hcu.trans hcv.symm)

/-- Restriction anti-monotonicity: if `g` is a partial colouring of `G` and `f ≤ g`, then `f` is
also a partial colouring of `G`. -/
theorem SimpleGraph.IsPartialColoring.of_le {G : SimpleGraph V} {f g : PartialAssignment V Λ}
    (hg : (SimpleGraph.IsPartialColoring G) g) (hfg : f ≤ g) : (SimpleGraph.IsPartialColoring
    G) f := fun c ↦
  Set.Pairwise.mono (PartialAssignment.le_iff_forall_colorClass_subset.mp hfg c) (hg c)

/-- Canonical bijection between partial $\Lambda$-colourings of `G` with domain `C` and proper
$\Lambda$-colourings of the induced subgraph `G.induce C`. -/
def SimpleGraph.partialColoringWithDomEquiv (G : SimpleGraph V) (C : Set V) (Λ : Type v) :
    {f : PartialAssignment V Λ // f.dom = C ∧ (SimpleGraph.IsPartialColoring G) f} ≃
      (G.induce C).Coloring Λ where
  toFun f :=
    Coloring.mk (fun x ↦ f.1.assign ⟨x.1, f.2.1.symm ▸ x.2⟩) fun {x y} hadj ↦
      SimpleGraph.isPartialColoring_iff_adj_ne.mp f.2.2 (comap_adj.mp hadj)
        (f.2.1.symm ▸ x.2) (f.2.1.symm ▸ y.2)
  invFun col :=
    ⟨{ dom := C, assign := col }, rfl,
      SimpleGraph.isPartialColoring_iff_adj_ne.mpr fun _ _ hadj hu hv ↦
        col.valid (v := ⟨_, hu⟩) (w := ⟨_, hv⟩) (comap_adj.mpr hadj)⟩
  left_inv := by
    rintro ⟨⟨dom, assign⟩, hdom, _⟩
    dsimp at hdom
    subst hdom
    rfl
  right_inv _ := rfl

/-- Evaluating `partialColoringWithDomEquiv G C Λ f` at `x : C`. -/
@[simp]
theorem SimpleGraph.partialColoringWithDomEquiv_apply (G : SimpleGraph V) (C : Set V) (Λ : Type v)
    (f : {f : PartialAssignment V Λ // f.dom = C ∧ (SimpleGraph.IsPartialColoring G) f}) (x : C) :
    partialColoringWithDomEquiv G C Λ f x = f.1.assign ⟨x.1, f.2.1.symm ▸ x.2⟩ := rfl

/-- The domain of `((partialColoringWithDomEquiv G C Λ).symm col).1` is `C`. -/
@[simp]
theorem SimpleGraph.dom_partialColoringWithDomEquiv_symm (G : SimpleGraph V) (C : Set V) (Λ :
    Type v)
    (col : (G.induce C).Coloring Λ) :
    ((partialColoringWithDomEquiv G C Λ).symm col).1.dom = C := rfl

/-- Evaluating `((partialColoringWithDomEquiv G C Λ).symm col).1.assign` at `x : C`. -/
@[simp]
theorem SimpleGraph.assign_partialColoringWithDomEquiv_symm (G : SimpleGraph V) (C : Set V) (Λ
    : Type v)
    (col : (G.induce C).Coloring Λ) (x : C) :
    ((partialColoringWithDomEquiv G C Λ).symm col).1.assign x = col x := rfl

end ChromonsAndPartialColorings


/-! ### 8. Concrete Non-Vacuity and Sharpness Sanity Checks -/


/-- Concrete multigraph sanity check on the $3$-vertex path $P_3$ (`V = univ` on `Fin 3`, two edges
on `Fin 2` joining `0-1` and `1-2`): for the single-edge subset `X = {0}`, $\nu(X) = 2$,
$\kappa(X) = 1$, $k(X) = 2$, $\rho(X) = 1$, edge `0` is a coloop of the cycle matroid, and $P_3$
is not a null graph. -/
theorem Graph.exists_path3_invariants_check :
    ∃ (G : Graph (Fin 3) (Fin 2)),
      V(G).ncard = 3 ∧ E(G).ncard = 2 ∧ ¬ (Graph.IsNullGraph G) ∧
        (Graph.nu G) {(0 : Fin 2)} = 2 ∧ (Graph.kappa G) {(0 : Fin 2)} = 1 ∧
        (G.restrict {(0 : Fin 2)}).componentCount = 2 ∧
        G.cycleMatroid.rk {(0 : Fin 2)} = 1 ∧ G.cycleMatroid.IsColoop (0 : Fin 2) := by
  let G₁ : Graph (Fin 3) (Fin 2) := Graph.banana 0 1 {0}
  let G₂ : Graph (Fin 3) (Fin 2) := Graph.banana 1 2 {1}
  have hcomp : G₁.Compatible G₂ := fun e he₁ he₂ ↦ by
    simp only [G₁, G₂, edgeSet_banana, mem_singleton_iff] at he₁ he₂
    exact absurd (he₁.symm.trans he₂) (by decide)
  let G : Graph (Fin 3) (Fin 2) := hcomp.union
  have hVG : V(G) = Set.univ := by
    ext x
    fin_cases x <;> simp [G, G₁, G₂]
  have hEG : E(G) = Set.univ := by
    ext e
    fin_cases e <;> simp [G, G₁, G₂]
  have hVcard : V(G).ncard = 3 := by
    rw [hVG, ncard_univ, Nat.card_fin]
  have hEcard : E(G).ncard = 2 := by
    rw [hEG, ncard_univ, Nat.card_fin]
  have hbanana : ∀ (e₀ : Fin 2) (u v : Fin 3), G.IsLink e₀ u v →
      (∀ x y, G.IsLink e₀ x y ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) →
      (G.restrict {e₀}).induce ((Graph.incidentVertices G) {e₀}) = Graph.banana u v {e₀} := by
    intro e₀ u v hlink hiff
    have hinc : (Graph.incidentVertices G) {e₀} = {u, v} :=
    Graph.incidentVertices_singleton_of_isLink hlink
    refine Graph.ext (by simp [hinc]) fun e x y ↦ ?_
    simp only [induce_isLink, restrict_isLink, hinc, mem_singleton_iff, mem_insert_iff,
      banana_isLink]
    refine ⟨fun ⟨⟨rfl, hxy⟩, _⟩ ↦ ⟨rfl, (hiff x y).mp hxy⟩, fun ⟨rfl, hxy⟩ ↦ ?_⟩
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨rfl, hlink⟩, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨⟨rfl, hlink.symm⟩, Or.inr rfl, Or.inl rfl⟩
  have hlink0 : G.IsLink 0 0 1 := hcomp.union_isLink.mpr (Or.inl (by simp [G₁]))
  have hlink1 : G.IsLink 1 1 2 := hcomp.union_isLink.mpr (Or.inr (by simp [G₂]))
  have hinc0 : (Graph.incidentVertices G) {(0 : Fin 2)} = {0, 1} :=
    Graph.incidentVertices_singleton_of_isLink hlink0
  have hnu : (Graph.nu G) {(0 : Fin 2)} = 2 := by rw [nu_def, hinc0, ncard_pair (by decide)]
  have hind0 : (G.restrict {(0 : Fin 2)}).induce ((Graph.incidentVertices G) {(0 : Fin 2)}) = G₁ :=
    hbanana 0 0 1 hlink0 fun x y ↦ by simp [G, G₁, G₂]
  have hkappa : (Graph.kappa G) {(0 : Fin 2)} = 1 := by
    rw [kappa_def, hind0]; exact componentCount_banana (singleton_nonempty (0 : Fin 2))
  have hXsub : ({(0 : Fin 2)} : Set (Fin 2)) ⊆ E(G) := by simp [hEG]
  have hkX : (G.restrict {(0 : Fin 2)}).componentCount = 2 := by
    rw [Graph.componentCount_restrict_eq_kappa_add_sub hXsub, hkappa, hVcard, hnu]
  have hrk : G.cycleMatroid.rk {(0 : Fin 2)} = 1 := by
    rw [Graph.cycleMatroid_rk_eq_nu_sub_kappa hXsub, hnu, hkappa]
  have hGconn : G.Connected := by
    refine connected_iff_forall_reachable.mpr ⟨⟨0, by simp [hVG]⟩, fun x y _ _ ↦ ?_⟩
    have h01 : G.Reachable 0 1 := hlink0.reachable
    have h12 : G.Reachable 1 2 := hlink1.reachable
    fin_cases x <;> fin_cases y
    · exact Reachable.refl (by simp [hVG])
    · exact h01
    · exact h01.trans h12
    · exact h01.symm
    · exact Reachable.refl (by simp [hVG])
    · exact h12
    · exact (h01.trans h12).symm
    · exact h12.symm
    · exact Reachable.refl (by simp [hVG])
  have hdel0_eq : G.deleteEdges {(0 : Fin 2)} = G.restrict {(1 : Fin 2)} := by
    refine Graph.ext (by simp) fun e x y ↦ ?_
    simp only [deleteEdges_isLink, restrict_isLink, mem_singleton_iff]
    refine ⟨fun ⟨hxy, he0⟩ ↦ ⟨?_, hxy⟩, fun ⟨he1, hxy⟩ ↦ ⟨hxy, by subst he1; decide⟩⟩
    fin_cases e
    · exact absurd rfl he0
    · rfl
  have hnu1 : (Graph.nu G) {(1 : Fin 2)} = 2 := by
    rw [nu_def, Graph.incidentVertices_singleton_of_isLink hlink1, ncard_pair (by decide)]
  have hind1 : (G.restrict {(1 : Fin 2)}).induce ((Graph.incidentVertices G) {(1 : Fin 2)}) = G₂ :=
    hbanana 1 1 2 hlink1 fun x y ↦ by simp [G, G₁, G₂]
  have hkappa1 : (Graph.kappa G) {(1 : Fin 2)} = 1 := by
    rw [kappa_def, hind1]; exact componentCount_banana (singleton_nonempty (1 : Fin 2))
  have hkdel0 : (G.deleteEdges {(0 : Fin 2)}).componentCount = 2 := by
    rw [hdel0_eq, Graph.componentCount_restrict_eq_kappa_add_sub (by simp [hEG]),
      hkappa1, hVcard, hnu1]
  have hcoloop : G.cycleMatroid.IsColoop (0 : Fin 2) := by
    rw [Graph.isColoop_cycleMatroid_iff_componentCount_lt]
    exact ⟨by simp [hEG], by rw [componentCount_eq_one_iff.mpr hGconn, hkdel0]; omega⟩
  refine ⟨G, hVcard, hEcard, ?_, hnu, hkappa, hkX, hrk, hcoloop⟩
  rw [isNullGraph_iff, hEG]
  exact univ_nonempty.ne_empty



/-- Concrete partial-colouring benchmark on $K_3 = \mathrm{completeGraph}\,(\mathrm{Fin}\,3)$:
colouring vertices `0` and `1` with distinct colours in `Fin 2` while leaving `2` uncoloured yields
a proper partial $2$-colouring of $K_3$ with exactly `2` chromons that admits no extension to a
total proper $2$-colouring of $K_3$ (illustrating Section 2, lines 321–323). -/
theorem SimpleGraph.exists_partialColoring_completeGraph3_not_extendable :
    ∃ f : PartialColorAssignment (Fin 3) 2,
      f.dom = {0, 1} ∧ f.uncoloredVerts = {2} ∧
        (SimpleGraph.IsPartialColoring (completeGraph (Fin 3))) f ∧
        Nat.card ((SimpleGraph.Chromon (completeGraph (Fin 3))) f) = 2 ∧
        ¬ ∃ g : PartialColorAssignment (Fin 3) 2,
          f ≤ g ∧ g.IsTotal ∧ (SimpleGraph.IsPartialColoring (completeGraph (Fin 3))) g := by
  let f : PartialColorAssignment (Fin 3) 2 :=
    { dom := {0, 1}
      assign := fun v ↦ if v.1 = 0 then 0 else 1 }
  have huncol : f.uncoloredVerts = {2} := by
    ext x
    fin_cases x <;> simp [f, PartialAssignment.mem_uncoloredVerts_iff]
  have hpcol : (SimpleGraph.IsPartialColoring (completeGraph (Fin 3))) f := by
    rw [isPartialColoring_iff_adj_ne]
    intro u v hadj hu hv
    have huv : u ≠ v := hadj
    simp only [f, mem_insert_iff, mem_singleton_iff] at hu hv ⊢
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · simp
    · simp
    · exact (huv rfl).elim
  have hC0 : f.colorClass 0 = {0} := by
    ext x
    fin_cases x <;> simp [f, PartialAssignment.mem_colorClass_iff]
  have hC1 : f.colorClass 1 = {1} := by
    ext x
    fin_cases x <;> simp [f, PartialAssignment.mem_colorClass_iff]
  have hchrom : Nat.card ((SimpleGraph.Chromon (completeGraph (Fin 3))) f) = 2 := by
    let G := completeGraph (Fin 3)
    have hcard0 : Nat.card (G.induce (f.colorClass 0)).ConnectedComponent = 1 := by
      have _ : Unique ↑(f.colorClass 0) := by rw [hC0]; infer_instance
      have hconn : (G.induce (f.colorClass 0)).Connected := .of_subsingleton
      exact card_connectedComponent_eq_one_iff.mpr hconn
    have hcard1 : Nat.card (G.induce (f.colorClass 1)).ConnectedComponent = 1 := by
      have _ : Unique ↑(f.colorClass 1) := by rw [hC1]; infer_instance
      have hconn : (G.induce (f.colorClass 1)).Connected := .of_subsingleton
      exact card_connectedComponent_eq_one_iff.mpr hconn
    unfold Chromon
    let e : (Σ c : Fin 2, (G.induce (f.colorClass c)).ConnectedComponent) ≃
        (G.induce (f.colorClass 0)).ConnectedComponent ⊕
          (G.induce (f.colorClass 1)).ConnectedComponent :=
      { toFun := fun
          | ⟨⟨0, _⟩, K⟩ => Sum.inl K
          | ⟨⟨1, _⟩, K⟩ => Sum.inr K
        invFun := Sum.elim (fun K ↦ ⟨0, K⟩) (fun K ↦ ⟨1, K⟩)
        left_inv := fun
          | ⟨⟨0, _⟩, _⟩ => rfl
          | ⟨⟨1, _⟩, _⟩ => rfl
        right_inv := fun
          | Sum.inl _ => rfl
          | Sum.inr _ => rfl }
    rw [Nat.card_congr e, Nat.card_sum, hcard0, hcard1]
  have hnoext : ¬ ∃ g : PartialColorAssignment (Fin 3) 2,
      f ≤ g ∧ g.IsTotal ∧ (SimpleGraph.IsPartialColoring (completeGraph (Fin 3))) g := by
    rintro ⟨g, _, htot, hgcol⟩
    let col : (completeGraph (Fin 3)).Coloring (Fin 2) :=
      Coloring.mk (PartialAssignment.totalEquiv ⟨g, htot⟩) fun {u v} hadj ↦
        isPartialColoring_iff_adj_ne.mp hgcol hadj
          (htot.symm ▸ mem_univ u) (htot.symm ▸ mem_univ v)
    have hlt : Nat.card (Fin 3) ≤ 2 :=
      Colorable.card_le_of_pairwise_adj ⟨col⟩ id fun _ _ hne ↦ hne
    rw [Nat.card_fin] at hlt
    omega
  exact ⟨f, rfl, huncol, hpcol, hchrom, hnoext⟩


end arxiv_2406_15746

end Papers
