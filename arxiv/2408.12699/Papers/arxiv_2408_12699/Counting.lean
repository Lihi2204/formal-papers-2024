module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Silberger, "Eulerian Directed
   Multigraphs", arXiv:2408.12699v1, https://arxiv.org/abs/2408.12699. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.DirectedBest
public import PaperLib.Combinatorics.MatrixTree.EulerianTrails
public import PaperLib.Combinatorics.MatrixTree.TreeGradient
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2408_12699.Defs
public import Papers.arxiv_2408_12699.EulerianCharacterization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Counting Eulerian Circuits in Two-Way and Directed Multigraphs

Formalizes Section 3 ("Counting") of Donald Silberger, *Eulerian Directed Multigraphs*
(`arXiv:2408.12699v1`), under standard Lean axioms on `DirectedMultigraph V E`, `Graph V E`,
and `SimpleGraph V`.

## Main declarations

- `eulerianCircuitCount`, `rootedEulerianCircuitCount`, `totalClosedEulerianCount`,
  `MultidigraphIso.eulerianCircuitCount_eq`, `MultidigraphIso.rootedEulerianCircuitCount_eq`:
  unrooted, vertex-rooted, and total closed Eulerian circuit counts $f(\Gamma)$ and invariance.
- `inflateSimpleGraph`, `twoWaySimpleGraph`, `twoWayInflatedSimpleGraph`,
  `twoWayInflatedSimpleGraphIsoTwoWay`: inflation $G^\mu$ and $\overline{G}, \overline{G^\mu}$.
- `card_isInArborescence_twoWayInflatedSimpleGraph_of_isTree`,
  `eulerianCircuitCount_twoWayInflatedSimpleGraph_of_isTree`,
  `rootedEulerianCircuitCount_twoWayInflatedSimpleGraph_of_isTree`,
  `eulerianCircuitCount_twoWaySimpleGraph_of_isTree`,
  `rootedEulerianCircuitCount_twoWaySimpleGraph_of_isTree`: exact BEST formulas on arbitrary
  finite trees $G$ (Question Five and the weighted tree Problem).
- `postGraph`, `asteriskGraph`, `circuitGraph`, `completeGraph`: exact counts for $P_n$,
  $P_n^\mu$ (Question One), $A_n$, $A_n^\mu$ (Question Two), $C_n$, and $K_n$, with witnesses
  for the $P_n$ and $K_n$ observations.
- `maxEulerianCircuitCount`, `maxRootedEulerianCircuitCount`,
  `eulerianCircuitCount_le_maxEulerianCircuitCount`,
  `exists_canonical_eq_maxEulerianCircuitCount`,
  `not_polynomial_growth_maxEulerianCircuitCount`: attainment and superpolynomial growth of
  $f^*(n)$.

## Source correspondence

- Sec. 3, $f(\Gamma)$: `eulerianCircuitCount`, `rootedEulerianCircuitCount`,
  `totalClosedEulerianCount`, `rootedEulerianCircuitCount_eq_outDegree_mul`,
  `totalClosedEulerianCount_eq_card_mul`.
- Sec. 3, $G^\mu$ and $\overline{G^\mu}$: `inflateSimpleGraph`, `twoWaySimpleGraph`,
  `twoWayInflatedSimpleGraph`, `twoWayInflatedSimpleGraphIsoTwoWay`,
  `twoWaySimpleGraphIsoTwoWayOfSimpleGraph`.
- Sec. 3, $P_n$ and Question One ($P_n^\mu$): `postGraph`,
  `eulerianCircuitCount_twoWay_postGraph`, `rootedEulerianCircuitCount_twoWay_postGraph_zero`,
  `rootedEulerianCircuitCount_twoWay_postGraph_internal`,
  `totalClosedEulerianCount_twoWay_postGraph`, `counterexample_postGraph_three_count`,
  `eulerianCircuitCount_twoWayInflated_postGraph`,
  `rootedEulerianCircuitCount_twoWayInflated_postGraph_zero`.
- Sec. 3, $A_n$ and Question Two ($A_n^\mu$): `asteriskGraph`,
  `eulerianCircuitCount_twoWay_asteriskGraph`,
  `rootedEulerianCircuitCount_twoWay_asteriskGraph_zero`,
  `eulerianCircuitCount_twoWayInflated_asteriskGraph`,
  `rootedEulerianCircuitCount_twoWayInflated_asteriskGraph_zero`.
- Sec. 3, $C_n$ and $\mathtt{K}_n$: `circuitGraph`, `twoWayCycleIsoBidirectedCycle`,
  `eulerianCircuitCount_twoWay_circuitGraph`, `rootedEulerianCircuitCount_twoWay_circuitGraph`,
  `completeGraph`, `twoWayCompleteIsoCompleteLooplessDigraph`,
  `eulerianCircuitCount_twoWay_completeGraph`, `rootedEulerianCircuitCount_twoWay_completeGraph`,
  `completeGraph_two_rootedCount_eq`, `completeGraph_three_rootedCount_eq`,
  `counterexample_completeGraph_four_count`.
- Sec. 3, Question Five and tree problem:
  `card_isInArborescence_twoWayInflatedSimpleGraph_of_isTree`,
  `eulerianCircuitCount_twoWayInflatedSimpleGraph_of_isTree`,
  `rootedEulerianCircuitCount_twoWayInflatedSimpleGraph_of_isTree`,
  `eulerianCircuitCount_twoWaySimpleGraph_of_isTree`,
  `rootedEulerianCircuitCount_twoWaySimpleGraph_of_isTree`.
- Sec. 3, $f^*(n)$: `maxEulerianCircuitCount`, `maxRootedEulerianCircuitCount`,
  `eulerianCircuitCount_le_maxEulerianCircuitCount`,
  `exists_canonical_eq_maxEulerianCircuitCount`,
  `rootedEulerianCircuitCount_le_maxRootedEulerianCircuitCount`,
  `exists_canonical_eq_maxRootedEulerianCircuitCount`,
  `completeGraph_le_maxEulerianCircuitCount`, `not_polynomial_growth_maxEulerianCircuitCount`.
-/

public section

open scoped BigOperators Graph

namespace Papers.arxiv_2408_12699

/-! ### Circuit-Counting Functions and Isomorphism Invariance -/

section CircuitCounting

variable {V E V' E' : Type*}

/-- Unrooted Eulerian circuit count of a finite multidigraph `Γ`. -/
@[expose] def eulerianCircuitCount (Γ : DirectedMultigraph V E) [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] : ℕ := Fintype.card Γ.EulerianCircuit

/-- Definitional expansion of `eulerianCircuitCount`. -/
theorem eulerianCircuitCount_def (Γ : DirectedMultigraph V E) [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] :
    eulerianCircuitCount Γ = Fintype.card Γ.EulerianCircuit := rfl

/-- Vertex-rooted closed Eulerian trail count of `Γ` at base vertex `r`. -/
@[expose] def rootedEulerianCircuitCount (Γ : DirectedMultigraph V E) [Fintype E]
    [DecidableEq V] [DecidableEq E] (r : V) : ℕ := Fintype.card (Γ.EulerianTrail r r)

/-- Definitional expansion of `rootedEulerianCircuitCount`. -/
theorem rootedEulerianCircuitCount_def (Γ : DirectedMultigraph V E) [Fintype E]
    [DecidableEq V] [DecidableEq E] (r : V) :
    rootedEulerianCircuitCount Γ r = Fintype.card (Γ.EulerianTrail r r) := rfl

/-- Total number of vertex-rooted closed Eulerian trails across all base vertices of `Γ`. -/
@[expose] def totalClosedEulerianCount (Γ : DirectedMultigraph V E) [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] : ℕ := Fintype.card Γ.ClosedEulerianTrail

/-- Definitional expansion of `totalClosedEulerianCount`. -/
theorem totalClosedEulerianCount_def (Γ : DirectedMultigraph V E) [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] :
    totalClosedEulerianCount Γ = Fintype.card Γ.ClosedEulerianTrail := rfl

/-- When `E` is nonempty,
`rootedEulerianCircuitCount Γ r = outDegree Γ r * eulerianCircuitCount Γ`. -/
theorem rootedEulerianCircuitCount_eq_outDegree_mul (Γ : DirectedMultigraph V E) [Fintype V]
    [Fintype E] [DecidableEq V] [DecidableEq E] [Nonempty E] (r : V) :
    rootedEulerianCircuitCount Γ r = outDegree Γ r * eulerianCircuitCount Γ := by
  rw [outDegree_def]; exact Γ.card_eulerianTrail_eq_outdeg_mul r

/-- Summing `rootedEulerianCircuitCount Γ r` over `r` gives `totalClosedEulerianCount Γ`. -/
theorem sum_rootedEulerianCircuitCount_eq_totalClosedEulerianCount (Γ : DirectedMultigraph V E)
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] :
    ∑ r : V, rootedEulerianCircuitCount Γ r = totalClosedEulerianCount Γ :=
  (Fintype.card_sigma (α := fun v : V ↦ Γ.EulerianTrail v v)).symm

/-- When `E` is nonempty, `totalClosedEulerianCount Γ = Fintype.card E * eulerianCircuitCount Γ`. -/
theorem totalClosedEulerianCount_eq_card_mul (Γ : DirectedMultigraph V E) [Fintype V]
    [Fintype E] [DecidableEq V] [DecidableEq E] [Nonempty E] :
    totalClosedEulerianCount Γ = Fintype.card E * eulerianCircuitCount Γ := by
  rw [← sum_rootedEulerianCircuitCount_eq_totalClosedEulerianCount]
  exact Γ.sum_card_eulerianTrail_eq_card_mul

private theorem isWalkEdgeList_map_of_iso {Γ : DirectedMultigraph V E}
    {Δ : DirectedMultigraph V' E'} (Φ : MultidigraphIso Γ Δ) :
    ∀ {s t : V} {l : List E}, Γ.IsWalkEdgeList s t l →
      Δ.IsWalkEdgeList (Φ.vertexEquiv s) (Φ.vertexEquiv t) (l.map Φ.edgeEquiv)
  | _, _, [], h => by simp only [DirectedMultigraph.isWalkEdgeList_nil] at h; subst h; simp
  | _, _, [e], h => by
    simp only [DirectedMultigraph.isWalkEdgeList_cons] at h
    refine ⟨by rw [Φ.map_src, h.1], List.isChain_singleton _, ?_⟩
    simp only [List.map_nil, List.getLast_singleton]
    rw [Φ.map_tgt]; simpa using congrArg Φ.vertexEquiv h.2.2
  | _, _, e₁ :: e₂ :: es, h => by
    simp only [DirectedMultigraph.isWalkEdgeList_cons] at h
    have hcc := List.isChain_cons_cons.mp h.2.1
    have ih := isWalkEdgeList_map_of_iso Φ (by
      rw [DirectedMultigraph.isWalkEdgeList_cons]; exact ⟨hcc.1.symm, hcc.2, h.2.2⟩)
    simp only [List.map_cons, DirectedMultigraph.isWalkEdgeList_cons] at ih ⊢
    refine ⟨by rw [Φ.map_src, h.1], List.isChain_cons_cons.mpr ⟨?_, ih.2.1⟩, ih.2.2⟩
    rw [Φ.map_tgt, Φ.map_src, hcc.1]

private theorem closedEulerianTrail_ext {Γ : DirectedMultigraph V E}
    {c₁ c₂ : Γ.ClosedEulerianTrail} (hv : c₁.1 = c₂.1)
    (hl : c₁.2.walk.edgeList = c₂.2.walk.edgeList) : c₁ = c₂ := by
  rcases c₁ with ⟨v₁, t₁⟩; rcases c₂ with ⟨v₂, t₂⟩; dsimp at hv; subst hv
  have ht : t₁ = t₂ := DirectedMultigraph.EulerianTrail.edgeList_injective hl; subst ht; rfl

private def mapEulerianTrail {Γ : DirectedMultigraph V E} {Δ : DirectedMultigraph V' E'}
    (Φ : MultidigraphIso Γ Δ) {s t : V} (c : Γ.EulerianTrail s t) :
    Δ.EulerianTrail (Φ.vertexEquiv s) (Φ.vertexEquiv t) :=
  DirectedMultigraph.EulerianTrail.ofEdgeList ((DirectedMultigraph.Walk.edgeList c.walk).map
    Φ.edgeEquiv) (isWalkEdgeList_map_of_iso Φ (DirectedMultigraph.Walk.isWalkEdgeList c.walk))
    (c.isEulerian.1.map Φ.edgeEquiv.injective)
    (fun e' ↦ List.mem_map.mpr ⟨Φ.edgeEquiv.symm e', c.isEulerian.2 _, by simp⟩)

@[simp] private theorem mapEulerianTrail_edgeList {Γ : DirectedMultigraph V E}
    {Δ : DirectedMultigraph V' E'} (Φ : MultidigraphIso Γ Δ) {s t : V} (c : Γ.EulerianTrail s t) :
    (mapEulerianTrail Φ c).walk.edgeList = c.walk.edgeList.map Φ.edgeEquiv := by
  simp [mapEulerianTrail]

private def mapEulerianTrailSymm {Γ : DirectedMultigraph V E} {Δ : DirectedMultigraph V' E'}
    (Φ : MultidigraphIso Γ Δ) {s' t' : V'} (c' : Δ.EulerianTrail s' t') :
    Γ.EulerianTrail (Φ.vertexEquiv.symm s') (Φ.vertexEquiv.symm t') :=
  mapEulerianTrail
    { vertexEquiv := Φ.vertexEquiv.symm, edgeEquiv := Φ.edgeEquiv.symm,
      map_src := fun _ ↦ Φ.vertexEquiv.injective (by simp [← Φ.map_src]),
      map_tgt := fun _ ↦ Φ.vertexEquiv.injective (by simp [← Φ.map_tgt]) } c'

@[simp] private theorem mapEulerianTrailSymm_edgeList {Γ : DirectedMultigraph V E}
    {Δ : DirectedMultigraph V' E'} (Φ : MultidigraphIso Γ Δ) {s' t' : V'}
    (c' : Δ.EulerianTrail s' t') :
    (mapEulerianTrailSymm Φ c').walk.edgeList = c'.walk.edgeList.map Φ.edgeEquiv.symm := by
  simp [mapEulerianTrailSymm]

/-- Pushforward bijection on Eulerian trails induced by a multidigraph isomorphism. -/
def MultidigraphIso.eulerianTrailEquiv {Γ : DirectedMultigraph V E}
    {Δ : DirectedMultigraph V' E'} (Φ : MultidigraphIso Γ Δ) (s t : V) :
    Γ.EulerianTrail s t ≃ Δ.EulerianTrail (Φ.vertexEquiv s) (Φ.vertexEquiv t) where
  toFun := mapEulerianTrail Φ
  invFun c' := DirectedMultigraph.EulerianTrail.ofEdgeList
    ((DirectedMultigraph.Walk.edgeList c'.walk).map Φ.edgeEquiv.symm)
    (by simpa using DirectedMultigraph.Walk.isWalkEdgeList (mapEulerianTrailSymm Φ c').walk)
    (c'.isEulerian.1.map Φ.edgeEquiv.symm.injective)
    (fun e ↦ List.mem_map.mpr ⟨Φ.edgeEquiv e, c'.isEulerian.2 _, by simp⟩)
  left_inv _ := DirectedMultigraph.EulerianTrail.edgeList_injective (by simp [List.map_map])
  right_inv _ := DirectedMultigraph.EulerianTrail.edgeList_injective (by simp [List.map_map])

/-- Pushforward bijection on closed Eulerian trails induced by a multidigraph isomorphism. -/
def MultidigraphIso.closedEulerianTrailEquiv {Γ : DirectedMultigraph V E}
    {Δ : DirectedMultigraph V' E'} (Φ : MultidigraphIso Γ Δ) :
    Γ.ClosedEulerianTrail ≃ Δ.ClosedEulerianTrail where
  toFun c := ⟨Φ.vertexEquiv c.1, mapEulerianTrail Φ c.2⟩
  invFun c' := ⟨Φ.vertexEquiv.symm c'.1, mapEulerianTrailSymm Φ c'.2⟩
  left_inv := fun ⟨v, _⟩ ↦ closedEulerianTrail_ext (Φ.vertexEquiv.symm_apply_apply v)
    (by simp [List.map_map])
  right_inv := fun ⟨v', _⟩ ↦ closedEulerianTrail_ext (Φ.vertexEquiv.apply_symm_apply v')
    (by simp [List.map_map])

/-- Pushforward bijection on unrooted Eulerian circuits induced by a multidigraph isomorphism. -/
def MultidigraphIso.eulerianCircuitEquiv {Γ : DirectedMultigraph V E}
    {Δ : DirectedMultigraph V' E'} (Φ : MultidigraphIso Γ Δ) :
    Γ.EulerianCircuit ≃ Δ.EulerianCircuit where
  toFun := Quotient.map Φ.closedEulerianTrailEquiv fun c₁ c₂ hrel ↦ by
    change (mapEulerianTrail Φ c₁.2).walk.edgeList ~r (mapEulerianTrail Φ c₂.2).walk.edgeList
    rw [mapEulerianTrail_edgeList, mapEulerianTrail_edgeList]; exact hrel.map Φ.edgeEquiv
  invFun := Quotient.map Φ.closedEulerianTrailEquiv.symm fun c₁ c₂ hrel ↦ by
    change (mapEulerianTrailSymm Φ c₁.2).walk.edgeList ~r
      (mapEulerianTrailSymm Φ c₂.2).walk.edgeList
    rw [mapEulerianTrailSymm_edgeList, mapEulerianTrailSymm_edgeList]
    exact hrel.map Φ.edgeEquiv.symm
  left_inv := Quotient.ind fun c ↦ by dsimp; rw [Φ.closedEulerianTrailEquiv.symm_apply_apply]
  right_inv := Quotient.ind fun c' ↦ by dsimp; rw [Φ.closedEulerianTrailEquiv.apply_symm_apply]

/-- Multidigraph isomorphisms preserve `eulerianCircuitCount`. -/
theorem MultidigraphIso.eulerianCircuitCount_eq [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
    {Γ : DirectedMultigraph V E} {Δ : DirectedMultigraph V' E'} (Φ : MultidigraphIso Γ Δ) :
    eulerianCircuitCount Γ = eulerianCircuitCount Δ := Fintype.card_congr Φ.eulerianCircuitEquiv

/-- Multidigraph isomorphisms preserve `rootedEulerianCircuitCount`. -/
theorem MultidigraphIso.rootedEulerianCircuitCount_eq [Fintype E] [DecidableEq V] [DecidableEq E]
    [Fintype E'] [DecidableEq V'] [DecidableEq E'] {Γ : DirectedMultigraph V E}
    {Δ : DirectedMultigraph V' E'} (Φ : MultidigraphIso Γ Δ) (r : V) :
    rootedEulerianCircuitCount Γ r = rootedEulerianCircuitCount Δ (Φ.vertexEquiv r) :=
  Fintype.card_congr (Φ.eulerianTrailEquiv r r)

/-- Multidigraph isomorphisms preserve `totalClosedEulerianCount`. -/
theorem MultidigraphIso.totalClosedEulerianCount_eq [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
    {Γ : DirectedMultigraph V E} {Δ : DirectedMultigraph V' E'} (Φ : MultidigraphIso Γ Δ) :
    totalClosedEulerianCount Γ = totalClosedEulerianCount Δ :=
  Fintype.card_congr Φ.closedEulerianTrailEquiv

/-- Multidigraph isomorphisms preserve `outDegree`. -/
theorem MultidigraphIso.outDegree_eq [Fintype E] [DecidableEq V] [Fintype E'] [DecidableEq V']
    {Γ : DirectedMultigraph V E} {Δ : DirectedMultigraph V' E'} (Φ : MultidigraphIso Γ Δ)
    (v : V) : outDegree Δ (Φ.vertexEquiv v) = outDegree Γ v := by
  rw [outDegree_def, outDegree_def, DirectedMultigraph.outdeg_def, DirectedMultigraph.outdeg_def]
  refine Finset.card_bij (fun e _ ↦ Φ.edgeEquiv.symm e) (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ Φ.edgeEquiv.symm.injective h) (fun e he ↦ ⟨Φ.edgeEquiv e, ?_, by simp⟩)
  · rw [DirectedMultigraph.mem_outEdges] at he ⊢
    exact Φ.vertexEquiv.injective (by rw [← Φ.map_src, Φ.edgeEquiv.apply_symm_apply, he])
  · rw [DirectedMultigraph.mem_outEdges] at he ⊢; rw [Φ.map_src, he]

/-- Multidigraph isomorphisms preserve `totalDegree`. -/
theorem MultidigraphIso.totalDegree_eq [Fintype V] [Fintype E] [DecidableEq V]
    [Fintype V'] [Fintype E'] [DecidableEq V'] {Γ : DirectedMultigraph V E}
    {Δ : DirectedMultigraph V' E'} (Φ : MultidigraphIso Γ Δ) :
    totalDegree Γ = totalDegree Δ := by
  rw [totalDegree_eq_two_mul_card, totalDegree_eq_two_mul_card, Fintype.card_congr Φ.edgeEquiv]

end CircuitCounting

/-! ### Simple Graph Multiplicity Inflation and Two-Way Multidigraph Models -/

section SimpleAndInflated

variable {V : Type*}

/-- Undirected multigraph $G^\mu$ replacing each simple edge `e` of `G` with `μ e` parallel
edges. -/
def inflateSimpleGraph (G : SimpleGraph V) (μ : Sym2 V → ℕ) :
    Graph V (Σ e : G.edgeSet, Fin (μ e.1)) where
  vertexSet := Set.univ; edgeSet := Set.univ; IsLink a x y := a.1.1 = s(x, y)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨h, _⟩ | ⟨h, _⟩; exacts [Or.inl h, Or.inr h]
  edge_mem_iff_exists_isLink a := by
    obtain ⟨⟨e, _⟩, _⟩ := a
    induction e using Sym2.ind with | _ x y => exact ⟨fun _ ↦ ⟨x, y, rfl⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- Direct vertex-`V` model of $\overline{G^\mu}$. -/
@[expose] def twoWayInflatedSimpleGraph (G : SimpleGraph V) (μ : Sym2 V → ℕ) :
    DirectedMultigraph V (Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2))) where
  src a := a.1.1.1; tgt a := a.1.1.2

/-- Definitional expansion of `twoWayInflatedSimpleGraph`. -/
theorem twoWayInflatedSimpleGraph_def (G : SimpleGraph V) (μ : Sym2 V → ℕ) :
    twoWayInflatedSimpleGraph G μ = { src := fun a ↦ a.1.1.1, tgt := fun a ↦ a.1.1.2 } := rfl

@[simp, grind =] theorem twoWayInflatedSimpleGraph_src (G : SimpleGraph V) (μ : Sym2 V → ℕ)
    (a : Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2))) :
    (twoWayInflatedSimpleGraph G μ).src a = a.1.1.1 := rfl

@[simp, grind =] theorem twoWayInflatedSimpleGraph_tgt (G : SimpleGraph V) (μ : Sym2 V → ℕ)
    (a : Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2))) :
    (twoWayInflatedSimpleGraph G μ).tgt a = a.1.1.2 := rfl

/-- Direct vertex-`V` model of $\overline{G}$. -/
@[expose] def twoWaySimpleGraph (G : SimpleGraph V) :
    DirectedMultigraph V {p : V × V // G.Adj p.1 p.2} where
  src p := p.1.1; tgt p := p.1.2

/-- Definitional expansion of `twoWaySimpleGraph`. -/
theorem twoWaySimpleGraph_def (G : SimpleGraph V) :
    twoWaySimpleGraph G = { src := fun p ↦ p.1.1, tgt := fun p ↦ p.1.2 } := rfl

@[simp, grind =] theorem twoWaySimpleGraph_src (G : SimpleGraph V)
    (p : {p : V × V // G.Adj p.1 p.2}) : (twoWaySimpleGraph G).src p = p.1.1 := rfl

@[simp, grind =] theorem twoWaySimpleGraph_tgt (G : SimpleGraph V)
    (p : {p : V × V // G.Adj p.1 p.2}) : (twoWaySimpleGraph G).tgt p = p.1.2 := rfl

/-- Canonical isomorphism identifying `twoWayInflatedSimpleGraph G μ` with
`twoWay (inflateSimpleGraph G μ)`. -/
def twoWayInflatedSimpleGraphIsoTwoWay (G : SimpleGraph V) (μ : Sym2 V → ℕ) :
    MultidigraphIso (twoWayInflatedSimpleGraph G μ) (twoWay (inflateSimpleGraph G μ)) where
  vertexEquiv :=
    { toFun := fun v ↦ ⟨v, trivial⟩, invFun := Subtype.val,
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  edgeEquiv :=
    { toFun := fun a ↦ ⟨⟨a.1.1.1, trivial⟩, ⟨a.1.1.2, trivial⟩,
        ⟨⟨⟨s(a.1.1.1, a.1.1.2), G.mem_edgeSet.mpr a.1.2⟩, a.2⟩, rfl⟩⟩
      invFun := fun ⟨⟨x, _⟩, ⟨y, _⟩, ⟨⟨⟨e, he⟩, k⟩, hlink⟩⟩ ↦ by
        change e = s(x, y) at hlink
        exact ⟨⟨(x, y), by rw [← G.mem_edgeSet, ← hlink]; exact he⟩, k.cast (congrArg μ hlink)⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := by
        rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨⟨⟨e, he⟩, k⟩, hlink⟩⟩
        have heq : e = s(x, y) := hlink; subst heq; rfl }
  map_src _ := by rw [twoWay_src]; rfl
  map_tgt _ := by rw [twoWay_tgt]; rfl

/-- Canonical isomorphism identifying `twoWaySimpleGraph G` with
`twoWayInflatedSimpleGraph G (fun _ ↦ 1)`. -/
def twoWaySimpleGraphIsoInflatedOne (G : SimpleGraph V) :
    MultidigraphIso (twoWaySimpleGraph G) (twoWayInflatedSimpleGraph G (fun _ ↦ 1)) where
  vertexEquiv := Equiv.refl V
  edgeEquiv :=
    { toFun := fun p ↦ ⟨p, 0⟩, invFun := fun a ↦ a.1, left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨_, k⟩ ↦ Sigma.ext rfl (heq_of_eq (Fin.eq_zero k).symm) }
  map_src _ := rfl; map_tgt _ := rfl

/-- Canonical isomorphism identifying `twoWaySimpleGraph G` with
`twoWay (Graph.ofSimpleGraph G)`. -/
def twoWaySimpleGraphIsoTwoWayOfSimpleGraph (G : SimpleGraph V) :
    MultidigraphIso (twoWaySimpleGraph G) (twoWay (Graph.ofSimpleGraph G)) where
  vertexEquiv :=
    { toFun := fun v ↦ ⟨v, trivial⟩, invFun := Subtype.val,
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  edgeEquiv :=
    { toFun := fun p ↦
        ⟨⟨p.1.1, trivial⟩, ⟨p.1.2, trivial⟩, ⟨s(p.1.1, p.1.2), rfl, G.mem_edgeSet.mpr p.2⟩⟩
      invFun := fun ⟨⟨x, _⟩, ⟨y, _⟩, ⟨e, he1, he2⟩⟩ ↦
        ⟨(x, y), by rw [← G.mem_edgeSet, ← he1]; exact he2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨e, he1, _⟩⟩ ↦ by subst he1; rfl }
  map_src _ := by rw [twoWay_src]; rfl
  map_tgt _ := by rw [twoWay_tgt]; rfl

/-- In `twoWayInflatedSimpleGraph G μ`, `(twoWayInflatedSimpleGraph G μ).outdeg v =
∑ u ∈ G.neighborFinset v, μ s(v, u)`. -/
theorem outdeg_twoWayInflatedSimpleGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Sym2 V → ℕ) (v : V) :
    (twoWayInflatedSimpleGraph G μ).outdeg v = ∑ u ∈ G.neighborFinset v, μ s(v, u) := by
  classical
  rw [DirectedMultigraph.outdeg_def, DirectedMultigraph.outEdges_def, ← Fintype.card_subtype]
  let e : {a : Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2)) //
      (twoWayInflatedSimpleGraph G μ).src a = v} ≃ Σ u : G.neighborFinset v, Fin (μ s(v, u.1)) :=
    { toFun := fun ⟨⟨⟨⟨x, y⟩, hxy⟩, k⟩, hx⟩ ↦
        have hx' : x = v := by rw [twoWayInflatedSimpleGraph_src] at hx; exact hx
        ⟨⟨y, (G.mem_neighborFinset v y).mpr (hx' ▸ hxy)⟩, k.cast (congrArg (fun a ↦ μ s(a, y)) hx')⟩
      invFun := fun ⟨⟨u, hu⟩, k⟩ ↦ ⟨⟨⟨(v, u), (G.mem_neighborFinset v u).mp hu⟩, k⟩, rfl⟩
      left_inv := by rintro ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, rfl⟩; rfl
      right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]; simp only [Fintype.card_fin]
  exact Finset.sum_coe_sort (G.neighborFinset v) (fun u ↦ μ s(v, u))

/-- In `twoWayInflatedSimpleGraph G μ`, `(twoWayInflatedSimpleGraph G μ).indeg v =
∑ u ∈ G.neighborFinset v, μ s(v, u)`. -/
theorem indeg_twoWayInflatedSimpleGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Sym2 V → ℕ) (v : V) :
    (twoWayInflatedSimpleGraph G μ).indeg v = ∑ u ∈ G.neighborFinset v, μ s(v, u) := by
  classical
  rw [DirectedMultigraph.indeg_def, DirectedMultigraph.inEdges_def, ← Fintype.card_subtype]
  let e : {a : Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2)) //
      (twoWayInflatedSimpleGraph G μ).tgt a = v} ≃ Σ u : G.neighborFinset v, Fin (μ s(v, u.1)) :=
    { toFun := fun ⟨⟨⟨⟨x, y⟩, hxy⟩, k⟩, hy⟩ ↦
        have hy' : y = v := by rw [twoWayInflatedSimpleGraph_tgt] at hy; exact hy
        ⟨⟨x, (G.mem_neighborFinset v x).mpr (hy' ▸ hxy).symm⟩,
          k.cast ((congrArg (fun b ↦ μ s(x, b)) hy').trans (congrArg μ Sym2.eq_swap))⟩
      invFun := fun ⟨⟨u, hu⟩, k⟩ ↦
        ⟨⟨⟨(u, v), ((G.mem_neighborFinset v u).mp hu).symm⟩, k.cast (by rw [Sym2.eq_swap])⟩, rfl⟩
      left_inv := by rintro ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, rfl⟩; rfl
      right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]; simp only [Fintype.card_fin]
  exact Finset.sum_coe_sort (G.neighborFinset v) (fun u ↦ μ s(v, u))

/-- Every finite `twoWayInflatedSimpleGraph G μ` is degree-balanced. -/
theorem isBalanced_twoWayInflatedSimpleGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Sym2 V → ℕ) :
    (twoWayInflatedSimpleGraph G μ).IsBalanced :=
  fun v ↦ by rw [indeg_twoWayInflatedSimpleGraph, outdeg_twoWayInflatedSimpleGraph]

/-- In `twoWaySimpleGraph G`, `(twoWaySimpleGraph G).outdeg v = G.degree v`. -/
theorem outdeg_twoWaySimpleGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (twoWaySimpleGraph G).outdeg v = G.degree v := by
  have heq := (twoWaySimpleGraphIsoInflatedOne G).outDegree_eq v
  change outDegree (twoWayInflatedSimpleGraph G (fun _ ↦ 1)) v =
    outDegree (twoWaySimpleGraph G) v at heq
  rw [outDegree_def, outDegree_def, outdeg_twoWayInflatedSimpleGraph] at heq
  simpa [SimpleGraph.card_neighborFinset_eq_degree] using heq.symm

/-- In `twoWaySimpleGraph G`, `(twoWaySimpleGraph G).indeg v = G.degree v`. -/
theorem indeg_twoWaySimpleGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (twoWaySimpleGraph G).indeg v = G.degree v := by
  classical
  rw [DirectedMultigraph.indeg_def, DirectedMultigraph.inEdges_def, ← Fintype.card_subtype]
  let e : {p : {p : V × V // G.Adj p.1 p.2} // (twoWaySimpleGraph G).tgt p = v} ≃
      G.neighborFinset v :=
    { toFun := fun ⟨⟨⟨x, y⟩, hxy⟩, hy⟩ ↦
        have hy' : y = v := by rw [twoWaySimpleGraph_tgt] at hy; exact hy
        ⟨x, (G.mem_neighborFinset v x).mpr (hy' ▸ hxy).symm⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨⟨(u, v), ((G.mem_neighborFinset v u).mp hu).symm⟩, rfl⟩
      left_inv := by rintro ⟨⟨⟨_, _⟩, _⟩, rfl⟩; rfl
      right_inv := by rintro ⟨_, _⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, SimpleGraph.degree]

/-- Every finite `twoWaySimpleGraph G` is degree-balanced. -/
theorem isBalanced_twoWaySimpleGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (twoWaySimpleGraph G).IsBalanced :=
  fun v ↦ by rw [indeg_twoWaySimpleGraph, outdeg_twoWaySimpleGraph]

/-- `twoWay (Graph.ofSimpleGraph G)` and `twoWaySimpleGraph G` have the same unrooted Eulerian
circuit count. -/
theorem eulerianCircuitCount_twoWay_ofSimpleGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype (TwoWayEdge (Graph.ofSimpleGraph G))]
    [Fintype {p : V × V // G.Adj p.1 p.2}] [DecidableEq (TwoWayEdge (Graph.ofSimpleGraph G))]
    [DecidableEq {p : V × V // G.Adj p.1 p.2}] :
    eulerianCircuitCount (twoWay (Graph.ofSimpleGraph G)) =
      eulerianCircuitCount (twoWaySimpleGraph G) :=
  (twoWaySimpleGraphIsoTwoWayOfSimpleGraph G).eulerianCircuitCount_eq.symm

/-- `twoWay (inflateSimpleGraph G μ)` and `twoWayInflatedSimpleGraph G μ` have the same unrooted
Eulerian circuit count. -/
theorem eulerianCircuitCount_twoWay_inflateSimpleGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (μ : Sym2 V → ℕ) [Fintype V(inflateSimpleGraph G μ)]
    [Fintype (TwoWayEdge (inflateSimpleGraph G μ))]
    [Fintype (Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2)))]
    [DecidableEq V(inflateSimpleGraph G μ)] [DecidableEq (TwoWayEdge (inflateSimpleGraph G μ))]
    [DecidableEq (Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2)))] :
    eulerianCircuitCount (twoWay (inflateSimpleGraph G μ)) =
      eulerianCircuitCount (twoWayInflatedSimpleGraph G μ) :=
  (twoWayInflatedSimpleGraphIsoTwoWay G μ).eulerianCircuitCount_eq.symm

end SimpleAndInflated

/-! ### Arbitrary Trees and Inflated Trees (Question Five & Weighted Tree Problem) -/

section TreeCounting

variable {V : Type*}

private def directedWalkToSimpleGraphWalk {G : SimpleGraph V} {μ : Sym2 V → ℕ}
    {T : Finset (Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2)))} :
    ∀ {u v : V}, (twoWayInflatedSimpleGraph G μ).DirectedWalk T u v → G.Walk u v
  | _, _, .nil _ => .nil
  | _, _, .cons e _ hs ht w => .cons (by rw [← hs, ← ht]; exact e.1.2)
      (directedWalkToSimpleGraphWalk w)

private theorem directedWalk_mem_support_reach {G : SimpleGraph V} {μ : Sym2 V → ℕ}
    {T : Finset (Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2)))} :
    ∀ {a b : V} (w : (twoWayInflatedSimpleGraph G μ).DirectedWalk T a b) {z : V},
      z ∈ (directedWalkToSimpleGraphWalk w).support → z = a ∨ Relation.TransGen (fun x y ↦
        ∃ e ∈ T, (twoWayInflatedSimpleGraph G μ).src e = x ∧
          (twoWayInflatedSimpleGraph G μ).tgt e = y) a z
  | _, _, .nil _, _, hz => by
    simp only [directedWalkToSimpleGraphWalk, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hz; exact Or.inl hz
  | _, _, .cons e he hs ht w', _, hz => by
    simp only [directedWalkToSimpleGraphWalk, SimpleGraph.Walk.support_cons,
      List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Or.inl rfl
    · rcases directedWalk_mem_support_reach w' hz with rfl | htr
      exacts [Or.inr (Relation.TransGen.single ⟨e, he, hs, ht⟩),
        Or.inr (Relation.TransGen.head ⟨e, he, hs, ht⟩ htr)]

private theorem directedWalk_isPath_of_no_cycle {G : SimpleGraph V} {μ : Sym2 V → ℕ}
    {T : Finset (Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2)))}
    (hnocyc : ∀ z : V, ¬ Relation.TransGen (fun x y ↦ ∃ e ∈ T,
      (twoWayInflatedSimpleGraph G μ).src e = x ∧ (twoWayInflatedSimpleGraph G μ).tgt e = y) z z) :
    ∀ {u b : V} (w : (twoWayInflatedSimpleGraph G μ).DirectedWalk T u b),
      (directedWalkToSimpleGraphWalk w).IsPath
  | _, _, .nil _ => by simp [directedWalkToSimpleGraphWalk]
  | _, _, .cons e he hs ht w' => by
    simp only [directedWalkToSimpleGraphWalk]
    refine (SimpleGraph.Walk.cons_isPath_iff _ _).mpr
      ⟨directedWalk_isPath_of_no_cycle hnocyc w', fun hx ↦ ?_⟩
    rcases directedWalk_mem_support_reach w' hx with rfl | htr
    exacts [hnocyc _ (Relation.TransGen.single ⟨e, he, hs, ht⟩),
      hnocyc _ (Relation.TransGen.head ⟨e, he, hs, ht⟩ htr)]

private theorem isInArborescence_tgt_outEdge_eq_treeParent [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) {μ : Sym2 V → ℕ} {r : V}
    {T : Finset (Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2)))}
    (hT : (twoWayInflatedSimpleGraph G μ).IsInArborescence r T) {v : V} (hv : v ≠ r) :
    (twoWayInflatedSimpleGraph G μ).tgt (hT.outEdge hv) = hG.treeParent r v := by
  obtain ⟨w⟩ :=
    ((twoWayInflatedSimpleGraph G μ).reachesIn_iff_nonempty_directedWalk T v r).mp (hT.2.2 v)
  have hnocyc := ((twoWayInflatedSimpleGraph G μ).isInArborescence_iff_no_cycle r T).mp hT |>.2.2
  have hw_eq : directedWalkToSimpleGraphWalk w = hG.uniquePath v r :=
    hG.uniquePath_eq_of_isPath (directedWalk_isPath_of_no_cycle hnocyc w)
  cases w with
  | nil => exact absurd rfl hv
  | @cons _ y _ e he hs ht _ =>
    have hy_tgt : y = (twoWayInflatedSimpleGraph G μ).tgt (hT.outEdge hv) := by
      rw [← hT.eq_outEdge_of_mem hv he hs, ht]
    have hsnd : y = (hG.uniquePath v r).snd := by rw [← hw_eq]; simp [directedWalkToSimpleGraphWalk]
    have hadj_snd : G.Adj ((hG.uniquePath v r).snd) v :=
      ((hG.uniquePath v r).adj_snd (SimpleGraph.Walk.not_nil_of_ne hv)).symm
    have hsnd_mem : (hG.uniquePath v r).snd ∈ (hG.uniquePath r v).support := by
      rw [← hG.uniquePath_reverse v r, SimpleGraph.Walk.support_reverse, List.mem_reverse]
      exact (hG.uniquePath v r).getVert_mem_support 1
    rw [← hy_tgt, hsnd, (hG.treeParent_eq_iff hv).mpr ⟨hadj_snd, hsnd_mem⟩]

private theorem reachesIn_mkEdge_image [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) (μ : Sym2 V → ℕ) (r : V)
    (ψ : ∀ v : {v : V // v ≠ r}, Fin (μ s(v.1, hG.treeParent r v.1))) :
    ∀ (d : ℕ) (w : V), G.vertexLength r w = d →
      (twoWayInflatedSimpleGraph G μ).ReachesIn (Finset.univ.image fun u : {v : V // v ≠ r} ↦
        (⟨⟨(u.1, hG.treeParent r u.1), (hG.adj_treeParent u.2).symm⟩, ψ u⟩ :
          Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2)))) w r
  | 0, w, hw => by rw [(hG.vertexLength_eq_zero_iff).mp hw]
  | d + 1, w, hw => by
    classical
    have hne : w ≠ r := by rintro rfl; rw [SimpleGraph.vertexLength_self] at hw; omega
    have hlen : G.vertexLength r (hG.treeParent r w) = d := by
      have := hG.vertexLength_treeParent_add_one hne; omega
    have hstep : (twoWayInflatedSimpleGraph G μ).ReachesIn
        (Finset.univ.image fun u : {v : V // v ≠ r} ↦
          (⟨⟨(u.1, hG.treeParent r u.1), (hG.adj_treeParent u.2).symm⟩, ψ u⟩ :
            Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2)))) w
        (hG.treeParent r w) := by
      simpa [twoWayInflatedSimpleGraph] using
        DirectedMultigraph.ReachesIn.single (G := twoWayInflatedSimpleGraph G μ)
          (Finset.mem_image_of_mem (fun u : {v : V // v ≠ r} ↦
            (⟨⟨(u.1, hG.treeParent r u.1), (hG.adj_treeParent u.2).symm⟩, ψ u⟩ :
              Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2))))
            (Finset.mem_univ ⟨w, hne⟩))
    exact hstep.trans (reachesIn_mkEdge_image hG μ r ψ d (hG.treeParent r w) hlen)

/-- Canonical equivalence between `r`-rooted in-arborescences of `twoWayInflatedSimpleGraph G μ`
on a finite tree `G` and choices of one parallel edge `Fin (μ s(v, hG.treeParent r v))` for each
non-root vertex `v ≠ r`. -/
noncomputable def isInArborescenceEquivTreeParentChoice [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (μ : Sym2 V → ℕ) (r : V) :
    {T : Finset (Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2))) //
        (twoWayInflatedSimpleGraph G μ).IsInArborescence r T} ≃
      (∀ v : {v : V // v ≠ r}, Fin (μ s(v.1, hG.treeParent r v.1))) := by
  classical
  let Δ := twoWayInflatedSimpleGraph G μ
  let mkEdge : ∀ v : {v : V // v ≠ r}, Fin (μ s(v.1, hG.treeParent r v.1)) →
      Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2)) :=
    fun v k ↦ ⟨⟨(v.1, hG.treeParent r v.1), (hG.adj_treeParent v.2).symm⟩, k⟩
  have hcast : ∀ (v : {v : V // v ≠ r})
      (e₀ : Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2)))
      (hs : Δ.src e₀ = v.1) (ht : Δ.tgt e₀ = hG.treeParent r v.1),
      mkEdge v (e₀.2.cast (by
        rw [twoWayInflatedSimpleGraph_src] at hs; rw [twoWayInflatedSimpleGraph_tgt] at ht
        rw [hs, ht])) = e₀ := by
    rintro v ⟨⟨⟨_, _⟩, _⟩, _⟩ hs ht
    rw [twoWayInflatedSimpleGraph_src] at hs; rw [twoWayInflatedSimpleGraph_tgt] at ht
    subst hs ht; rfl
  have mkEdge_isInArb : ∀ ψ : (∀ v : {v : V // v ≠ r}, Fin (μ s(v.1, hG.treeParent r v.1))),
      Δ.IsInArborescence r (Finset.univ.image fun u ↦ mkEdge u (ψ u)) :=
    fun ψ ↦ ⟨fun e he ↦ by rcases Finset.mem_image.mp he with ⟨u, -, rfl⟩; exact u.2,
      fun v hv ↦ ⟨mkEdge ⟨v, hv⟩ (ψ ⟨v, hv⟩),
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩, fun e ⟨heT, hsrc⟩ ↦ by
          rcases Finset.mem_image.mp heT with ⟨w, -, rfl⟩
          have hwv : w = ⟨v, hv⟩ := Subtype.ext hsrc; subst hwv; rfl⟩,
      fun v ↦ reachesIn_mkEdge_image hG μ r ψ _ v rfl⟩
  refine
    { toFun := fun ⟨T, hT⟩ v ↦ (hT.outEdge v.2).2.cast (by
        have hs := hT.src_outEdge v.2
        have ht := isInArborescence_tgt_outEdge_eq_treeParent hG hT v.2
        rw [twoWayInflatedSimpleGraph_src] at hs; rw [twoWayInflatedSimpleGraph_tgt] at ht
        rw [hs, ht])
      invFun := fun ψ ↦ ⟨Finset.univ.image (fun v ↦ mkEdge v (ψ v)), mkEdge_isInArb ψ⟩
      left_inv := fun ⟨T, hT⟩ ↦ Subtype.ext (by
        ext e; constructor
        · intro he; rcases Finset.mem_image.mp he with ⟨v, -, rfl⟩
          rw [hcast v (hT.outEdge v.2) (hT.src_outEdge v.2)
            (isInArborescence_tgt_outEdge_eq_treeParent hG hT v.2)]
          exact hT.outEdge_mem v.2
        · intro he; have hv : Δ.src e ≠ r := hT.1 e he
          refine Finset.mem_image.mpr ⟨⟨Δ.src e, hv⟩, Finset.mem_univ _, ?_⟩
          rw [hcast ⟨Δ.src e, hv⟩ (hT.outEdge hv) (hT.src_outEdge hv)
            (isInArborescence_tgt_outEdge_eq_treeParent hG hT hv)]
          exact (hT.eq_outEdge_of_mem hv he rfl).symm)
      right_inv := fun ψ ↦ funext fun v ↦ Fin.ext (by
        have hmem : mkEdge v (ψ v) ∈ Finset.univ.image (fun u ↦ mkEdge u (ψ u)) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        simpa using congrArg (fun a ↦ a.2.1)
          ((mkEdge_isInArb ψ).eq_outEdge_of_mem v.2 hmem rfl).symm) }

/-- Number of `r`-rooted in-arborescences of `twoWayInflatedSimpleGraph G μ` for any finite tree
`G` equals `∏ e ∈ G.edgeFinset, μ e`. -/
theorem card_isInArborescence_twoWayInflatedSimpleGraph_of_isTree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (μ : Sym2 V → ℕ) (r : V) :
    Fintype.card {T : Finset (Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2))) //
        (twoWayInflatedSimpleGraph G μ).IsInArborescence r T} = ∏ e ∈ G.edgeFinset, μ e := by
  classical
  rw [Fintype.card_congr (isInArborescenceEquivTreeParentChoice hG μ r), Fintype.card_pi]
  simp only [Fintype.card_fin]
  have heq : (∏ v : {v : V // v ≠ r}, μ s(v.1, hG.treeParent r v.1)) = ∏ e : G.edgeSet, μ e.1 :=
    Fintype.prod_equiv (SimpleGraph.treeEdgeEquivNeRoot hG r) _ _ fun v ↦ by
      rw [SimpleGraph.treeEdgeEquivNeRoot_apply_coe]
  rw [heq, ← Finset.prod_coe_sort G.edgeFinset μ]
  exact Fintype.prod_equiv (Equiv.subtypeEquivRight (fun _ ↦ SimpleGraph.mem_edgeFinset.symm))
    _ _ (fun _ ↦ rfl)

/-- For any finite tree `G` on `V` (`|V| ≥ 2`) and positive edge multiplicities `μ`, the unrooted
Eulerian circuit count of $\overline{G^\mu}$ equals
`∏ e ∈ G.edgeFinset, μ e * ∏ v : V, ((∑ u ∈ G.neighborFinset v, μ s(v, u)) - 1)!`. -/
theorem eulerianCircuitCount_twoWayInflatedSimpleGraph_of_isTree [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    (μ : Sym2 V → ℕ) (hμ : ∀ e ∈ G.edgeSet, 0 < μ e) :
    eulerianCircuitCount (twoWayInflatedSimpleGraph G μ) = (∏ e ∈ G.edgeFinset, μ e) *
      ∏ v : V, ((∑ u ∈ G.neighborFinset v, μ s(v, u)) - 1).factorial := by
  classical
  obtain ⟨r⟩ := hG.connected.nonempty
  have hact : ∀ v : V, (twoWayInflatedSimpleGraph G μ).IsActive v := fun v ↦ by
    obtain ⟨w, hw⟩ := exists_ne v; obtain ⟨p⟩ := hG.connected v w
    cases p with
    | nil => exact absurd rfl hw
    | @cons _ u _ hadj _ =>
      exact ⟨⟨⟨(v, u), hadj⟩, ⟨0, hμ s(v, u) (G.mem_edgeSet.mpr hadj)⟩⟩, Or.inl rfl⟩
  rw [eulerianCircuitCount_def, (twoWayInflatedSimpleGraph G μ).card_eulerianCircuit_eq_best
      (isBalanced_twoWayInflatedSimpleGraph G μ) hact r,
    card_isInArborescence_twoWayInflatedSimpleGraph_of_isTree hG μ r]
  congr 1; exact Finset.prod_congr rfl fun v _ ↦ by rw [outdeg_twoWayInflatedSimpleGraph]

/-- Vertex-rooted form of `eulerianCircuitCount_twoWayInflatedSimpleGraph_of_isTree`. -/
theorem rootedEulerianCircuitCount_twoWayInflatedSimpleGraph_of_isTree [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    (μ : Sym2 V → ℕ) (hμ : ∀ e ∈ G.edgeSet, 0 < μ e) (r : V) :
    rootedEulerianCircuitCount (twoWayInflatedSimpleGraph G μ) r =
      (∑ u ∈ G.neighborFinset r, μ s(r, u)) * (∏ e ∈ G.edgeFinset, μ e) *
        ∏ v : V, ((∑ u ∈ G.neighborFinset v, μ s(v, u)) - 1).factorial := by
  classical
  obtain ⟨w, hw⟩ := exists_ne r; obtain ⟨p⟩ := hG.connected r w
  have hne : Nonempty (Σ p : {p : V × V // G.Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2))) := by
    cases p with
    | nil => exact absurd rfl hw
    | @cons _ u _ hadj _ => exact ⟨⟨⟨(r, u), hadj⟩, ⟨0, hμ s(r, u) (G.mem_edgeSet.mpr hadj)⟩⟩⟩
  rw [rootedEulerianCircuitCount_eq_outDegree_mul, outDegree_def, outdeg_twoWayInflatedSimpleGraph,
    eulerianCircuitCount_twoWayInflatedSimpleGraph_of_isTree hG μ hμ, Nat.mul_assoc]

/-- For an arbitrary finite tree `G` on `V` (`|V| ≥ 2`),
`eulerianCircuitCount (twoWaySimpleGraph G) = ∏ v : V, (G.degree v - 1).factorial`. -/
theorem eulerianCircuitCount_twoWaySimpleGraph_of_isTree [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) :
    eulerianCircuitCount (twoWaySimpleGraph G) = ∏ v : V, (G.degree v - 1).factorial := by
  rw [(twoWaySimpleGraphIsoInflatedOne G).eulerianCircuitCount_eq,
    eulerianCircuitCount_twoWayInflatedSimpleGraph_of_isTree hG (fun _ ↦ 1) (fun _ _ ↦ Nat.one_pos)]
  simp [SimpleGraph.card_neighborFinset_eq_degree]

/-- For an arbitrary finite tree `G` on `V` (`|V| ≥ 2`) and base vertex `r`,
`rootedEulerianCircuitCount (twoWaySimpleGraph G) r = G.degree r * ∏ v : V, (G.degree v - 1)!`. -/
theorem rootedEulerianCircuitCount_twoWaySimpleGraph_of_isTree [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (r : V) :
    rootedEulerianCircuitCount (twoWaySimpleGraph G) r =
      G.degree r * ∏ v : V, (G.degree v - 1).factorial := by
  have heq := (twoWaySimpleGraphIsoInflatedOne G).rootedEulerianCircuitCount_eq r
  change rootedEulerianCircuitCount (twoWaySimpleGraph G) r =
    rootedEulerianCircuitCount (twoWayInflatedSimpleGraph G (fun _ ↦ 1)) r at heq
  rw [heq, rootedEulerianCircuitCount_twoWayInflatedSimpleGraph_of_isTree hG (fun _ ↦ 1)
    (fun _ _ ↦ Nat.one_pos) r]
  simp [SimpleGraph.card_neighborFinset_eq_degree]

end TreeCounting

/-! ### The $n$-Post $P_n$ and Question One ($P_n^\mu$) -/

section PostGraph

/-- The $n$-post simple graph $P_n$ on `Fin n`, i.e. `SimpleGraph.pathGraph n`. -/
abbrev postGraph (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.pathGraph n

private theorem neighborFinset_postGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (postGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
  ext v; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Fin.ext (by have : 0 + 1 = v.1 := h1; dsimp; omega))
      (fun h2 ↦ by have : v.1 + 1 = 0 := h2; omega), fun hv ↦ hv ▸ Or.inl rfl⟩

private theorem neighborFinset_postGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (postGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
  ext v; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by have : (n - 1) + 1 = v.1 := h1; have := v.2; omega)
      (fun h2 ↦ Fin.ext (by have : v.1 + 1 = n - 1 := h2; dsimp; omega)),
    fun hv ↦ hv ▸ Or.inr (by dsimp; omega)⟩

private theorem neighborFinset_postGraph_internal {n : ℕ} {i : Fin n}
    (h0 : 0 < i.1) (hn : i.1 + 1 < n) :
    (postGraph n).neighborFinset i = {⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩} := by
  ext v; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (h | h); exacts [Or.inr (Fin.ext h.symm), Or.inl (Fin.ext (by dsimp; omega))],
    by rintro (rfl | rfl); exacts [Or.inr (by dsimp; omega), Or.inl rfl]⟩

private theorem degree_postGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (postGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [SimpleGraph.degree, neighborFinset_postGraph_zero hn, Finset.card_singleton]

private theorem degree_postGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (postGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [SimpleGraph.degree, neighborFinset_postGraph_last hn, Finset.card_singleton]

private theorem degree_postGraph_internal {n : ℕ} {i : Fin n} (h0 : 0 < i.1) (hn : i.1 + 1 < n) :
    (postGraph n).degree i = 2 := by
  rw [SimpleGraph.degree, neighborFinset_postGraph_internal h0 hn,
    Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]

private theorem degree_postGraph_eq_one_or_two {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (postGraph n).degree i = 1 ∨ (postGraph n).degree i = 2 := by
  rcases Nat.eq_zero_or_pos i.1 with h0 | h0
  · exact Or.inl ((Fin.ext h0 : i = ⟨0, by omega⟩) ▸ degree_postGraph_zero hn)
  · by_cases hlast : i.1 + 1 < n
    · exact Or.inr (degree_postGraph_internal h0 hlast)
    · exact Or.inl ((Fin.ext (by have := i.2; dsimp; omega) :
        i = ⟨n - 1, by omega⟩) ▸ degree_postGraph_last hn)

/-- For $n \ge 2$, $\overline{P_n}$ has `1` unrooted Eulerian circuit. -/
theorem eulerianCircuitCount_twoWay_postGraph {n : ℕ} (hn : 2 ≤ n) :
    eulerianCircuitCount (twoWaySimpleGraph (postGraph n)) = 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have htree : (postGraph n).IsTree := SimpleGraph.isTree_pathGraph.mpr (by omega)
  rw [eulerianCircuitCount_twoWaySimpleGraph_of_isTree htree]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rcases degree_postGraph_eq_one_or_two hn i with h | h <;> simp [h]

private theorem rooted_postGraph_eq_degree {n : ℕ} (hn : 2 ≤ n) (r : Fin n) :
    rootedEulerianCircuitCount (twoWaySimpleGraph (postGraph n)) r = (postGraph n).degree r := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have htree : (postGraph n).IsTree := SimpleGraph.isTree_pathGraph.mpr (by omega)
  rw [rootedEulerianCircuitCount_twoWaySimpleGraph_of_isTree htree,
    ← eulerianCircuitCount_twoWaySimpleGraph_of_isTree htree,
    eulerianCircuitCount_twoWay_postGraph hn, mul_one]

/-- For $n \ge 2$, $\overline{P_n}$ has `1` closed Eulerian trail rooted at `0`. -/
theorem rootedEulerianCircuitCount_twoWay_postGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    rootedEulerianCircuitCount (twoWaySimpleGraph (postGraph n)) ⟨0, by omega⟩ = 1 := by
  rw [rooted_postGraph_eq_degree hn, degree_postGraph_zero hn]

/-- For $n \ge 2$, $\overline{P_n}$ has `1` closed Eulerian trail rooted at `n - 1`. -/
theorem rootedEulerianCircuitCount_twoWay_postGraph_last {n : ℕ} (hn : 2 ≤ n) :
    rootedEulerianCircuitCount (twoWaySimpleGraph (postGraph n)) ⟨n - 1, by omega⟩ = 1 := by
  rw [rooted_postGraph_eq_degree hn, degree_postGraph_last hn]

/-- For any internal vertex `0 < i < n - 1` of $P_n$, $\overline{P_n}$ has `2` closed Eulerian
trails rooted at `i`. -/
theorem rootedEulerianCircuitCount_twoWay_postGraph_internal {n : ℕ} (hn : 2 ≤ n) {i : Fin n}
    (h0 : 0 < i.1) (hlast : i.1 + 1 < n) :
    rootedEulerianCircuitCount (twoWaySimpleGraph (postGraph n)) i = 2 := by
  rw [rooted_postGraph_eq_degree hn, degree_postGraph_internal h0 hlast]

/-- Sum of closed Eulerian trails of $\overline{P_n}$ rooted at `0` and `n - 1` equals `2`. -/
theorem rootedEulerianCircuitCount_twoWay_postGraph_endpoints_sum {n : ℕ} (hn : 2 ≤ n) :
    rootedEulerianCircuitCount (twoWaySimpleGraph (postGraph n)) ⟨0, by omega⟩ +
      rootedEulerianCircuitCount (twoWaySimpleGraph (postGraph n)) ⟨n - 1, by omega⟩ = 2 := by
  rw [rootedEulerianCircuitCount_twoWay_postGraph_zero hn,
    rootedEulerianCircuitCount_twoWay_postGraph_last hn]

/-- For $n \ge 2$, `totalClosedEulerianCount (twoWaySimpleGraph (postGraph n)) = 2 * (n - 1)`. -/
theorem totalClosedEulerianCount_twoWay_postGraph {n : ℕ} (hn : 2 ≤ n) :
    totalClosedEulerianCount (twoWaySimpleGraph (postGraph n)) = 2 * (n - 1) := by
  have htree : (postGraph n).IsTree := SimpleGraph.isTree_pathGraph.mpr (by omega)
  have hne : Nonempty {p : Fin n × Fin n // (postGraph n).Adj p.1 p.2} :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)⟩⟩
  rw [totalClosedEulerianCount_eq_card_mul, eulerianCircuitCount_twoWay_postGraph hn, mul_one]
  have hcard : Fintype.card {p : Fin n × Fin n // (postGraph n).Adj p.1 p.2} =
      2 * (postGraph n).edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    simp_rw [← outdeg_twoWaySimpleGraph (postGraph n)]
    exact ((twoWaySimpleGraph (postGraph n)).sum_outdeg_eq_card).symm
  have htree_card := htree.card_edgeFinset; rw [Fintype.card_fin] at htree_card; omega

/-- Concrete $n = 3$ witness for the $n$-post observation. -/
theorem counterexample_postGraph_three_count :
    eulerianCircuitCount (twoWaySimpleGraph (postGraph 3)) = 1 ∧
    rootedEulerianCircuitCount (twoWaySimpleGraph (postGraph 3)) 0 = 1 ∧
    totalClosedEulerianCount (twoWaySimpleGraph (postGraph 3)) = 4 ∧
    rootedEulerianCircuitCount (twoWaySimpleGraph (postGraph 3)) 1 = 2 ∧
    rootedEulerianCircuitCount (twoWaySimpleGraph (postGraph 3)) 0 +
      rootedEulerianCircuitCount (twoWaySimpleGraph (postGraph 3)) 2 = 2 := by
  refine ⟨eulerianCircuitCount_twoWay_postGraph (by omega),
    rootedEulerianCircuitCount_twoWay_postGraph_zero (by omega), ?_, ?_, ?_⟩
  · simpa using totalClosedEulerianCount_twoWay_postGraph (n := 3) (by omega)
  · exact rootedEulerianCircuitCount_twoWay_postGraph_internal (n := 3) (by omega)
      (i := 1) (by decide) (by decide)
  · simpa using rootedEulerianCircuitCount_twoWay_postGraph_endpoints_sum (n := 3) (by omega)

private theorem prod_edgeFinset_postGraph {n : ℕ} (hn : 2 ≤ n) (μ : Sym2 (Fin n) → ℕ) :
    ∏ e ∈ (postGraph n).edgeFinset, μ e =
      ∏ i : Fin (n - 1), μ s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩) := by
  classical
  let f : Fin (n - 1) → Sym2 (Fin n) := fun i ↦ s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)
  symm
  refine Finset.prod_bij (fun (i : Fin (n - 1)) _ ↦ f i) (fun i _ ↦ by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]
      exact Or.inl rfl)
    (fun (i : Fin (n - 1)) _ (j : Fin (n - 1)) _ hij ↦ by
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by simpa [f] using congrArg Fin.val h1)
      · have ha := congrArg Fin.val h1; have hb := congrArg Fin.val h2; dsimp [f] at ha hb; omega)
    (fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
      rcases he with h | h
      · exact ⟨⟨u.1, by have := v.2; omega⟩, Finset.mem_univ _, by
          dsimp only [f]; rw [show (⟨u.1, by have := v.2; omega⟩ : Fin n) = u from Fin.ext rfl,
            show (⟨u.1 + 1, by have := v.2; omega⟩ : Fin n) = v from Fin.ext h]⟩
      · exact ⟨⟨v.1, by have := u.2; omega⟩, Finset.mem_univ _, by
          dsimp only [f]; rw [show (⟨v.1, by have := u.2; omega⟩ : Fin n) = v from Fin.ext rfl,
            show (⟨v.1 + 1, by have := u.2; omega⟩ : Fin n) = u from Fin.ext h, Sym2.eq_swap]⟩)
    (fun _ _ ↦ rfl)

/-- Exact unrooted Eulerian circuit count of $\overline{P_n^\mu}$ for $n \ge 2$ and positive
edge multiplicities `μ`. -/
theorem eulerianCircuitCount_twoWayInflated_postGraph {n : ℕ} (hn : 2 ≤ n)
    (μ : Sym2 (Fin n) → ℕ) (hμ : ∀ e ∈ (postGraph n).edgeSet, 0 < μ e) :
    eulerianCircuitCount (twoWayInflatedSimpleGraph (postGraph n) μ) =
      (∏ i : Fin (n - 1), μ s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)) *
        (μ s(⟨0, by omega⟩, ⟨1, by omega⟩) - 1).factorial *
        (μ s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) - 1).factorial *
        ∏ i : {i : Fin n // 0 < i.1 ∧ i.1 + 1 < n},
          (μ s(⟨i.1.1 - 1, by omega⟩, i.1) +
            μ s(i.1, ⟨i.1.1 + 1, by omega⟩) - 1).factorial := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [eulerianCircuitCount_twoWayInflatedSimpleGraph_of_isTree
      (SimpleGraph.isTree_pathGraph.mpr (by omega)) μ hμ, prod_edgeFinset_postGraph hn μ]
  let p0 : Fin n := ⟨0, by omega⟩; let plast : Fin n := ⟨n - 1, by omega⟩
  let g : Fin n → ℕ := fun v ↦ ((∑ u ∈ (postGraph n).neighborFinset v, μ s(v, u)) - 1).factorial
  have hne0 : p0 ≠ plast := fun h ↦ by have := congrArg Fin.val h; dsimp [p0, plast] at this; omega
  have hsplit : ∏ v : Fin n, g v =
      g p0 * g plast * ∏ v ∈ (Finset.univ.erase p0).erase plast, g v := by
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ p0),
      ← Finset.mul_prod_erase (Finset.univ.erase p0) g
        (Finset.mem_erase.mpr ⟨hne0.symm, Finset.mem_univ _⟩)]; ring
  change _ = _ at hsplit; dsimp only [g] at hsplit
  rw [hsplit, neighborFinset_postGraph_zero hn, neighborFinset_postGraph_last hn,
    Finset.sum_singleton, Finset.sum_singleton,
    show s(plast, ⟨n - 2, by omega⟩) = s(⟨n - 2, by omega⟩, plast) from Sym2.eq_swap]
  have hmid : (∏ v ∈ (Finset.univ.erase p0).erase plast,
        ((∑ u ∈ (postGraph n).neighborFinset v, μ s(v, u)) - 1).factorial) =
      ∏ i : {i : Fin n // 0 < i.1 ∧ i.1 + 1 < n},
        (μ s(⟨i.1.1 - 1, by omega⟩, i.1) +
          μ s(i.1, ⟨i.1.1 + 1, by omega⟩) - 1).factorial :=
    Finset.prod_bij (fun (v : Fin n) hv ↦ ⟨v, by
        rw [Finset.mem_erase, Finset.mem_erase] at hv
        have := v.2; exact ⟨Nat.pos_of_ne_zero (fun h ↦ hv.2.1 (Fin.ext h)),
          by have hne : v.1 ≠ n - 1 := fun h ↦ hv.1 (Fin.ext h); omega⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun i _ ↦ ⟨i.1, Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; dsimp [plast] at this; have := i.2; omega,
        Finset.mem_erase.mpr ⟨fun h ↦ by
          have := congrArg Fin.val h; dsimp [p0] at this; have := i.2; omega,
          Finset.mem_univ _⟩⟩, Subtype.ext rfl⟩)
      (fun v hv ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hv
        have hv0 : 0 < v.1 := Nat.pos_of_ne_zero fun h ↦ hv.2.1 (Fin.ext h)
        have hvlast : v.1 + 1 < n := by
          have := v.2; have hne : v.1 ≠ n - 1 := fun h ↦ hv.1 (Fin.ext h); omega
        rw [neighborFinset_postGraph_internal hv0 hvlast, Finset.sum_pair
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega), Sym2.eq_swap (a := v)])
  rw [hmid]; ring

/-- Exact `0`-rooted closed Eulerian trail count of $\overline{P_n^\mu}$ for $n \ge 2$ and
positive edge multiplicities `μ`. -/
theorem rootedEulerianCircuitCount_twoWayInflated_postGraph_zero {n : ℕ} (hn : 2 ≤ n)
    (μ : Sym2 (Fin n) → ℕ) (hμ : ∀ e ∈ (postGraph n).edgeSet, 0 < μ e) :
    rootedEulerianCircuitCount (twoWayInflatedSimpleGraph (postGraph n) μ) ⟨0, by omega⟩ =
      (∏ i : Fin (n - 1), μ s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)) *
        (μ s(⟨0, by omega⟩, ⟨1, by omega⟩)).factorial *
        (μ s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) - 1).factorial *
        ∏ i : {i : Fin n // 0 < i.1 ∧ i.1 + 1 < n},
          (μ s(⟨i.1.1 - 1, by omega⟩, i.1) +
            μ s(i.1, ⟨i.1.1 + 1, by omega⟩) - 1).factorial := by
  have hmem : s((⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩) ∈ (postGraph n).edgeSet :=
    (postGraph n).mem_edgeSet.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
  have hne : Nonempty
      (Σ p : {p : Fin n × Fin n // (postGraph n).Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2))) :=
    ⟨⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)⟩, ⟨0, hμ _ hmem⟩⟩⟩
  rw [rootedEulerianCircuitCount_eq_outDegree_mul, outDegree_def,
    outdeg_twoWayInflatedSimpleGraph, neighborFinset_postGraph_zero hn, Finset.sum_singleton,
    eulerianCircuitCount_twoWayInflated_postGraph hn μ hμ]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hμ _ hmem).ne'
  have hfac : μ s(⟨0, by omega⟩, ⟨1, by omega⟩) *
      (μ s(⟨0, by omega⟩, ⟨1, by omega⟩) - 1).factorial =
      (μ s(⟨0, by omega⟩, ⟨1, by omega⟩)).factorial := by
    rw [hk, Nat.succ_sub_one, Nat.factorial_succ]
  rw [← hfac]; ring

end PostGraph

/-! ### The $n$-Asterisk $A_n$ and Question Two ($A_n^\mu$) -/

section AsteriskGraph

/-- The $n$-asterisk simple graph $A_n$ on `Fin n` with edges `0 — i` for `i ≠ 0`. -/
@[expose] def asteriskGraph (n : ℕ) : SimpleGraph (Fin n) :=
  if hn : 0 < n then SimpleGraph.starGraph ⟨0, hn⟩ else ⊥

/-- Characterization of `asteriskGraph n` as `SimpleGraph.starGraph ⟨0, hn⟩` when `0 < n`. -/
theorem asteriskGraph_pos {n : ℕ} (hn : 0 < n) :
    asteriskGraph n = SimpleGraph.starGraph ⟨0, hn⟩ := by simp [asteriskGraph, hn]

/-- Adjacency characterization for `asteriskGraph n`. -/
@[simp, grind =] theorem asteriskGraph_adj {n : ℕ} {u v : Fin n} :
    (asteriskGraph n).Adj u v ↔ u ≠ v ∧ (u.1 = 0 ∨ v.1 = 0) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by subst h; exact u.elim0
  rw [asteriskGraph_pos hn, SimpleGraph.starGraph_adj, Fin.ext_iff, Fin.ext_iff]

/-- Decidable adjacency on `asteriskGraph n`. -/
instance instDecidableRelAsteriskGraphAdj (n : ℕ) : DecidableRel (asteriskGraph n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ asteriskGraph_adj

private theorem isTree_asteriskGraph {n : ℕ} (hn : 1 ≤ n) : (asteriskGraph n).IsTree := by
  rw [asteriskGraph_pos hn]
  exact SimpleGraph.isTree_starGraph _

private theorem neighborFinset_asteriskGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    (asteriskGraph n).neighborFinset ⟨0, hn⟩ = Finset.univ.erase ⟨0, hn⟩ := by
  ext v; simp [Fin.ext_iff, eq_comm]

private theorem neighborFinset_asteriskGraph_leaf {n : ℕ} (hn : 1 ≤ n) {v : Fin n} (hv : v.1 ≠ 0) :
    (asteriskGraph n).neighborFinset v = {⟨0, hn⟩} := by
  ext u; simp only [SimpleGraph.mem_neighborFinset, asteriskGraph_adj, Finset.mem_singleton]
  exact ⟨by rintro ⟨_, h | h⟩; exacts [absurd h hv, Fin.ext h],
    fun h ↦ h ▸ ⟨fun h' ↦ hv (congrArg Fin.val h'), Or.inr rfl⟩⟩

private theorem degree_asteriskGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    (asteriskGraph n).degree ⟨0, hn⟩ = n - 1 := by
  rw [SimpleGraph.degree, neighborFinset_asteriskGraph_zero hn,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

private theorem degree_asteriskGraph_of_ne_zero {n : ℕ} {v : Fin n} (hv : v.1 ≠ 0) :
    (asteriskGraph n).degree v = 1 := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact v.elim0)
  rw [SimpleGraph.degree, neighborFinset_asteriskGraph_leaf hn hv, Finset.card_singleton]

/-- For $n \ge 2$, $\overline{A_n}$ has `(n - 2).factorial` unrooted Eulerian circuits. -/
theorem eulerianCircuitCount_twoWay_asteriskGraph {n : ℕ} (hn : 2 ≤ n) :
    eulerianCircuitCount (twoWaySimpleGraph (asteriskGraph n)) = (n - 2).factorial := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [eulerianCircuitCount_twoWaySimpleGraph_of_isTree (isTree_asteriskGraph (by omega)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
    degree_asteriskGraph_zero (by omega)]
  have hrest : ∏ v ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
      ((asteriskGraph n).degree v - 1).factorial = 1 :=
    Finset.prod_eq_one fun v hv ↦ by
      rw [degree_asteriskGraph_of_ne_zero (fun h ↦ (Finset.mem_erase.mp hv).1 (Fin.ext h))]; simp
  rw [hrest, mul_one]; rfl

/-- For $n \ge 2$, $\overline{A_n}$ has `(n - 1).factorial` `0`-rooted closed Eulerian trails. -/
theorem rootedEulerianCircuitCount_twoWay_asteriskGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    rootedEulerianCircuitCount (twoWaySimpleGraph (asteriskGraph n)) ⟨0, by omega⟩ =
      (n - 1).factorial := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have htree := isTree_asteriskGraph (n := n) (by omega)
  rw [rootedEulerianCircuitCount_twoWaySimpleGraph_of_isTree htree,
    degree_asteriskGraph_zero (by omega), ← eulerianCircuitCount_twoWaySimpleGraph_of_isTree htree,
    eulerianCircuitCount_twoWay_asteriskGraph hn]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n - 1 ≠ 0 by omega)
  rw [show n - 2 = n - 1 - 1 by omega, hk, Nat.succ_sub_one, Nat.factorial_succ]

/-- For $n \ge 2$ and any leaf `v ≠ 0`, $\overline{A_n}$ has `(n - 2).factorial` closed Eulerian
trails rooted at `v`. -/
theorem rootedEulerianCircuitCount_twoWay_asteriskGraph_leaf {n : ℕ} (hn : 2 ≤ n) {v : Fin n}
    (hv : v.1 ≠ 0) :
    rootedEulerianCircuitCount (twoWaySimpleGraph (asteriskGraph n)) v = (n - 2).factorial := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have htree := isTree_asteriskGraph (n := n) (by omega)
  rw [rootedEulerianCircuitCount_twoWaySimpleGraph_of_isTree htree,
    degree_asteriskGraph_of_ne_zero hv, ← eulerianCircuitCount_twoWaySimpleGraph_of_isTree htree,
    eulerianCircuitCount_twoWay_asteriskGraph hn, one_mul]

private theorem sum_erase_zero_asteriskGraph {n : ℕ} (hn : 2 ≤ n) (μ : Sym2 (Fin n) → ℕ) :
    ∑ u ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), μ s(⟨0, by omega⟩, u) =
      ∑ v : {v : Fin n // v.1 ≠ 0}, μ s(⟨0, by omega⟩, v.1) :=
  Finset.sum_bij (fun u hu ↦ ⟨u, fun h ↦ (Finset.mem_erase.mp hu).1 (Fin.ext h)⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun v _ ↦ ⟨v.1, Finset.mem_erase.mpr ⟨fun h ↦ v.2 (congrArg Fin.val h),
      Finset.mem_univ _⟩, Subtype.ext rfl⟩) (fun _ _ ↦ rfl)

private theorem prod_edgeFinset_asteriskGraph {n : ℕ} (hn : 2 ≤ n) (μ : Sym2 (Fin n) → ℕ) :
    ∏ e ∈ (asteriskGraph n).edgeFinset, μ e =
      ∏ v : {v : Fin n // v.1 ≠ 0}, μ s(⟨0, by omega⟩, v.1) := by
  classical
  let z : Fin n := ⟨0, by omega⟩; symm
  refine Finset.prod_bij (fun (v : {v : Fin n // v.1 ≠ 0}) _ ↦ s(z, v.1))
    (fun v _ ↦ by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, asteriskGraph_adj]
      exact ⟨fun h ↦ v.2 (congrArg Fin.val h).symm, Or.inl rfl⟩)
    (fun (u : {v : Fin n // v.1 ≠ 0}) _ (v : {v : Fin n // v.1 ≠ 0}) _ huv ↦ by
      rcases Sym2.eq_iff.mp huv with ⟨_, h2⟩ | ⟨h1, _⟩
      exacts [Subtype.ext h2, absurd (congrArg Fin.val h1).symm v.2])
    (fun e he ↦ by
      induction e using Sym2.ind with | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, asteriskGraph_adj] at he
      rcases he with ⟨hne, hx | hy⟩
      · exact ⟨⟨y, fun h ↦ hne (Fin.ext (hx.trans h.symm))⟩, Finset.mem_univ _,
          by rw [show z = x from Fin.ext hx.symm]⟩
      · exact ⟨⟨x, fun h ↦ hne (Fin.ext (h.trans hy.symm))⟩, Finset.mem_univ _,
          by rw [show z = y from Fin.ext hy.symm, Sym2.eq_swap]⟩)
    (fun _ _ ↦ rfl)

private theorem mul_prod_pred_factorial {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) :
    (∏ i ∈ s, f i) * (∏ i ∈ s, (f i - 1).factorial) = ∏ i ∈ s, (f i).factorial := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hf i hi).ne'
  rw [hk, Nat.succ_sub_one, Nat.factorial_succ]

/-- Exact unrooted Eulerian circuit count of $\overline{A_n^\mu}$ for $n \ge 2$ and positive
edge multiplicities `μ`. -/
theorem eulerianCircuitCount_twoWayInflated_asteriskGraph {n : ℕ} (hn : 2 ≤ n)
    (μ : Sym2 (Fin n) → ℕ) (hμ : ∀ e ∈ (asteriskGraph n).edgeSet, 0 < μ e) :
    eulerianCircuitCount (twoWayInflatedSimpleGraph (asteriskGraph n) μ) =
      ((∑ v : {v : Fin n // v.1 ≠ 0}, μ s(⟨0, by omega⟩, v.1)) - 1).factorial *
        ∏ v : {v : Fin n // v.1 ≠ 0}, (μ s(⟨0, by omega⟩, v.1)).factorial := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [eulerianCircuitCount_twoWayInflatedSimpleGraph_of_isTree
      (isTree_asteriskGraph (by omega)) μ hμ, prod_edgeFinset_asteriskGraph hn μ,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
    neighborFinset_asteriskGraph_zero (by omega), sum_erase_zero_asteriskGraph hn μ]
  have hprod_leaves : (∏ v ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
        ((∑ u ∈ (asteriskGraph n).neighborFinset v, μ s(v, u)) - 1).factorial) =
      ∏ v : {v : Fin n // v.1 ≠ 0}, (μ s(⟨0, by omega⟩, v.1) - 1).factorial :=
    Finset.prod_bij (fun u hu ↦ ⟨u, fun h ↦ (Finset.mem_erase.mp hu).1 (Fin.ext h)⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun v _ ↦ ⟨v.1, Finset.mem_erase.mpr ⟨fun h ↦ v.2 (congrArg Fin.val h),
        Finset.mem_univ _⟩, Subtype.ext rfl⟩)
      (fun u hu ↦ by
        rw [neighborFinset_asteriskGraph_leaf (by omega)
          (fun h ↦ (Finset.mem_erase.mp hu).1 (Fin.ext h)), Finset.sum_singleton, Sym2.eq_swap])
  have hpos : ∀ v ∈ (Finset.univ : Finset {v : Fin n // v.1 ≠ 0}),
      0 < μ s(⟨0, by omega⟩, v.1) := fun v _ ↦
    hμ _ (asteriskGraph_adj.mpr ⟨fun h ↦ v.2 (congrArg Fin.val h).symm, Or.inl rfl⟩)
  rw [hprod_leaves, ← mul_prod_pred_factorial _ _ hpos]; ring

/-- Exact `0`-rooted closed Eulerian trail count of $\overline{A_n^\mu}$ for $n \ge 2$ and
positive edge multiplicities `μ`. -/
theorem rootedEulerianCircuitCount_twoWayInflated_asteriskGraph_zero {n : ℕ} (hn : 2 ≤ n)
    (μ : Sym2 (Fin n) → ℕ) (hμ : ∀ e ∈ (asteriskGraph n).edgeSet, 0 < μ e) :
    rootedEulerianCircuitCount (twoWayInflatedSimpleGraph (asteriskGraph n) μ) ⟨0, by omega⟩ =
      (∑ v : {v : Fin n // v.1 ≠ 0}, μ s(⟨0, by omega⟩, v.1)).factorial *
        ∏ v : {v : Fin n // v.1 ≠ 0}, (μ s(⟨0, by omega⟩, v.1)).factorial := by
  have hadj01 : (asteriskGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    asteriskGraph_adj.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Or.inl rfl⟩
  have hne : Nonempty
      (Σ p : {p : Fin n × Fin n // (asteriskGraph n).Adj p.1 p.2}, Fin (μ s(p.1.1, p.1.2))) :=
    ⟨⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), hadj01⟩, ⟨0, hμ _ hadj01⟩⟩⟩
  rw [rootedEulerianCircuitCount_eq_outDegree_mul, outDegree_def,
    outdeg_twoWayInflatedSimpleGraph, neighborFinset_asteriskGraph_zero (by omega),
    eulerianCircuitCount_twoWayInflated_asteriskGraph hn μ hμ,
    sum_erase_zero_asteriskGraph hn μ, ← mul_assoc]
  have hsum_pos : 0 < ∑ v : {v : Fin n // v.1 ≠ 0}, μ s(⟨0, by omega⟩, v.1) :=
    Finset.sum_pos (fun v _ ↦ hμ _ (asteriskGraph_adj.mpr
      ⟨fun h ↦ v.2 (congrArg Fin.val h).symm, Or.inl rfl⟩))
      ⟨⟨⟨1, by omega⟩, by dsimp; omega⟩, Finset.mem_univ _⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hsum_pos.ne'
  rw [hk, Nat.succ_sub_one, Nat.factorial_succ]

end AsteriskGraph

/-! ### The $n$-Circuit $C_n$ and the Complete Graph $\mathtt{K}_n$ -/

section CycleAndComplete

/-- The $n$-circuit simple graph $C_n$ on `Fin n`, i.e. `SimpleGraph.cycleGraph n`. -/
abbrev circuitGraph (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.cycleGraph n

private theorem circuitGraph_adj_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) {u v : Fin n} :
    (circuitGraph n).Adj u v ↔ v - u = 1 ∨ u - v = 1 := by
  rw [circuitGraph, SimpleGraph.cycleGraph_adj', or_comm, Fin.ext_iff, Fin.ext_iff]
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)]

private theorem circuitGraph_sub_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u v : Fin n)
    (h1 : v - u = 1) : u - v ≠ 1 := by
  intro h2; let φ := ZMod.finEquiv n
  have h0 : (2 : ZMod n) = 0 := by
    calc (2 : ZMod n) = 1 + 1 := one_add_one_eq_two.symm
      _ = (φ v - φ u) + (φ u - φ v) := by rw [← map_sub, h1, map_one, ← map_sub, h2, map_one]
      _ = 0 := by ring
  have h2val : (2 : ZMod n).val = 2 := by
    rw [show (2 : ZMod n) = ((2 : ℕ) : ZMod n) from rfl, ZMod.val_natCast_of_lt (by omega)]
  have hval := congrArg ZMod.val h0; rw [h2val, ZMod.val_zero] at hval; omega

private def twoWayCycleIsoBidirectedCycleAux (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    MultidigraphIso (twoWaySimpleGraph (circuitGraph n))
      (DirectedMultigraph.bidirectedCycle n) where
  vertexEquiv := (ZMod.finEquiv n).toEquiv
  edgeEquiv :=
    let φ := ZMod.finEquiv n
    have hsucc : ∀ z : ZMod n, φ.symm (z + 1) - φ.symm z = 1 := fun z ↦
      φ.injective (by rw [map_sub, φ.apply_symm_apply, φ.apply_symm_apply, map_one]; ring)
    { toFun := fun ⟨⟨u, v⟩, _⟩ ↦ if v - u = 1 then (false, φ u) else (true, φ v)
      invFun := fun ⟨b, z⟩ ↦
        if b then ⟨(φ.symm (z + 1), φ.symm z), (circuitGraph_adj_iff hn).mpr (Or.inr (hsucc z))⟩
        else ⟨(φ.symm z, φ.symm (z + 1)), (circuitGraph_adj_iff hn).mpr (Or.inl (hsucc z))⟩
      left_inv := fun ⟨⟨u, v⟩, huv⟩ ↦ by
        rcases (circuitGraph_adj_iff hn).mp huv with h1 | h2
        · have hv : φ v = φ u + 1 := eq_add_of_sub_eq' (by rw [← map_sub, h1, map_one])
          simp only [h1, ↓reduceIte]
          exact Subtype.ext (Prod.ext (φ.symm_apply_apply u) (φ.injective (by simp [hv])))
        · have hne : ¬ (v - u = 1) := fun h1 ↦ circuitGraph_sub_ne hn u v h1 h2
          have hu : φ u = φ v + 1 := eq_add_of_sub_eq' (by rw [← map_sub, h2, map_one])
          simp only [hne, ↓reduceIte]
          exact Subtype.ext (Prod.ext (φ.injective (by simp [hu])) (φ.symm_apply_apply v))
      right_inv := fun ⟨b, z⟩ ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, hsucc z, φ.apply_symm_apply]
        · have hne : ¬ (φ.symm z - φ.symm (z + 1) = 1) :=
            fun h1 ↦ circuitGraph_sub_ne hn _ _ h1 (hsucc z)
          simp only [↓reduceIte, hne, φ.apply_symm_apply] }
  map_src := fun ⟨⟨u, v⟩, huv⟩ ↦ by
    let φ := ZMod.finEquiv n; rw [DirectedMultigraph.bidirectedCycle_def]
    dsimp only [Equiv.coe_fn_mk, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
      twoWaySimpleGraph_src]
    by_cases h : v - u = 1
    · simp only [h, ↓reduceIte]; rfl
    · have hsub : φ u - φ v = 1 := by
        rw [← map_sub, ((circuitGraph_adj_iff hn).mp huv).resolve_left h, map_one]
      simp only [h, ↓reduceIte]; exact (eq_add_of_sub_eq' hsub).symm
  map_tgt := fun ⟨⟨u, v⟩, huv⟩ ↦ by
    let φ := ZMod.finEquiv n; rw [DirectedMultigraph.bidirectedCycle_def]
    dsimp only [Equiv.coe_fn_mk, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
      twoWaySimpleGraph_tgt]
    by_cases h : v - u = 1
    · have hsub : φ v - φ u = 1 := by rw [← map_sub, h, map_one]
      simp only [h, ↓reduceIte]; exact (eq_add_of_sub_eq' hsub).symm
    · simp only [h, ↓reduceIte]

/-- Canonical multidigraph isomorphism identifying `twoWaySimpleGraph (circuitGraph n)` with
`DirectedMultigraph.bidirectedCycle n` for $n \ge 3$. -/
def twoWayCycleIsoBidirectedCycle (n : ℕ) (hn : 3 ≤ n) :
    MultidigraphIso (twoWaySimpleGraph (circuitGraph n))
      (DirectedMultigraph.bidirectedCycle n) :=
  have : NeZero n := ⟨by omega⟩; twoWayCycleIsoBidirectedCycleAux n hn

/-- For $n \ge 3$, $\overline{C_n}$ has `n` unrooted Eulerian circuits. -/
theorem eulerianCircuitCount_twoWay_circuitGraph {n : ℕ} (hn : 3 ≤ n) :
    eulerianCircuitCount (twoWaySimpleGraph (circuitGraph n)) = n := by
  have : NeZero n := ⟨by omega⟩
  rw [(twoWayCycleIsoBidirectedCycle n hn).eulerianCircuitCount_eq, eulerianCircuitCount_def,
    DirectedMultigraph.card_eulerianCircuit_bidirectedCycle n]

/-- For $n \ge 3$ and any `r : Fin n`, $\overline{C_n}$ has `2 * n` closed Eulerian trails
rooted at `r`. -/
theorem rootedEulerianCircuitCount_twoWay_circuitGraph {n : ℕ} (hn : 3 ≤ n) (r : Fin n) :
    rootedEulerianCircuitCount (twoWaySimpleGraph (circuitGraph n)) r = 2 * n := by
  have : NeZero n := ⟨by omega⟩
  rw [(twoWayCycleIsoBidirectedCycle n hn).rootedEulerianCircuitCount_eq r,
    rootedEulerianCircuitCount_def, DirectedMultigraph.card_eulerianTrail_self_bidirectedCycle n _]

/-- For $n \ge 3$, `totalClosedEulerianCount (twoWaySimpleGraph (circuitGraph n)) = 2 * n ^ 2`. -/
theorem totalClosedEulerianCount_twoWay_circuitGraph {n : ℕ} (hn : 3 ≤ n) :
    totalClosedEulerianCount (twoWaySimpleGraph (circuitGraph n)) = 2 * n ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [← sum_rootedEulerianCircuitCount_eq_totalClosedEulerianCount]
  simp_rw [rootedEulerianCircuitCount_twoWay_circuitGraph hn]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- The complete simple graph $\mathtt{K}_n$ on `Fin n`. -/
abbrev completeGraph (n : ℕ) : SimpleGraph (Fin n) := ⊤

/-- Canonical multidigraph isomorphism identifying `twoWaySimpleGraph (completeGraph n)` with
`DirectedMultigraph.completeLooplessDigraph (Fin n)`. -/
def twoWayCompleteIsoCompleteLooplessDigraph (n : ℕ) :
    MultidigraphIso (twoWaySimpleGraph (completeGraph n))
      (DirectedMultigraph.completeLooplessDigraph (Fin n)) where
  vertexEquiv := Equiv.refl (Fin n)
  edgeEquiv := Equiv.subtypeEquivRight fun _ ↦ SimpleGraph.top_adj _ _
  map_src _ := by simp
  map_tgt _ := by simp

/-- For $n \ge 2$, $\overline{\mathtt{K}_n}$ has `n ^ (n - 2) * (n - 2).factorial ^ n` unrooted
Eulerian circuits. -/
theorem eulerianCircuitCount_twoWay_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    eulerianCircuitCount (twoWaySimpleGraph (completeGraph n)) =
      n ^ (n - 2) * (n - 2).factorial ^ n := by
  rw [(twoWayCompleteIsoCompleteLooplessDigraph n).eulerianCircuitCount_eq,
    eulerianCircuitCount_def,
    DirectedMultigraph.card_eulerianCircuit_completeLooplessDigraph (by simpa using hn),
    Fintype.card_fin]

/-- For $n \ge 2$ and `r : Fin n`, $\overline{\mathtt{K}_n}$ has
`(n - 1) * n ^ (n - 2) * (n - 2).factorial ^ n` closed Eulerian trails rooted at `r`. -/
theorem rootedEulerianCircuitCount_twoWay_completeGraph {n : ℕ} (hn : 2 ≤ n) (r : Fin n) :
    rootedEulerianCircuitCount (twoWaySimpleGraph (completeGraph n)) r =
      (n - 1) * n ^ (n - 2) * (n - 2).factorial ^ n := by
  have heq := (twoWayCompleteIsoCompleteLooplessDigraph n).rootedEulerianCircuitCount_eq r
  change rootedEulerianCircuitCount (twoWaySimpleGraph (completeGraph n)) r =
    rootedEulerianCircuitCount (DirectedMultigraph.completeLooplessDigraph (Fin n)) r at heq
  rw [heq, rootedEulerianCircuitCount_def,
    DirectedMultigraph.card_eulerianTrail_self_completeLooplessDigraph (by simpa using hn) r,
    Fintype.card_fin]

/-- Factored BEST form: `(n - 1).factorial * (n - 2).factorial ^ (n - 1) * n ^ (n - 2)`. -/
theorem rootedEulerianCircuitCount_completeGraph_eq_factorial_form {n : ℕ} (hn : 2 ≤ n)
    (r : Fin n) :
    rootedEulerianCircuitCount (twoWaySimpleGraph (completeGraph n)) r =
      (n - 1).factorial * (n - 2).factorial ^ (n - 1) * n ^ (n - 2) := by
  rw [rootedEulerianCircuitCount_twoWay_completeGraph hn r,
    show (n - 1).factorial = (n - 1) * (n - 2).factorial from
      (Nat.mul_factorial_pred (by omega)).symm,
    show (n - 2).factorial ^ n = (n - 2).factorial * (n - 2).factorial ^ (n - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
  ring

/-- For $n \ge 2$,
`totalClosedEulerianCount (twoWaySimpleGraph (completeGraph n)) =
  n * (n - 1) * n ^ (n - 2) * (n - 2).factorial ^ n`. -/
theorem totalClosedEulerianCount_twoWay_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    totalClosedEulerianCount (twoWaySimpleGraph (completeGraph n)) =
      n * (n - 1) * n ^ (n - 2) * (n - 2).factorial ^ n := by
  rw [← sum_rootedEulerianCircuitCount_eq_totalClosedEulerianCount]
  simp_rw [rootedEulerianCircuitCount_twoWay_completeGraph hn]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- Agreement at $n = 2$: `0`-rooted trail count of $\overline{\mathtt{K}_2}$ is `1! * 2^0`. -/
theorem completeGraph_two_rootedCount_eq :
    rootedEulerianCircuitCount (twoWaySimpleGraph (completeGraph 2)) 0 =
      (2 - 1).factorial * 2 ^ (2 - 2) := by
  rw [rootedEulerianCircuitCount_twoWay_completeGraph (by omega)]; norm_num

/-- Agreement at $n = 3$: `0`-rooted trail count of $\overline{\mathtt{K}_3}$ is `2! * 3^1`. -/
theorem completeGraph_three_rootedCount_eq :
    rootedEulerianCircuitCount (twoWaySimpleGraph (completeGraph 3)) 0 =
      (3 - 1).factorial * 3 ^ (3 - 2) := by
  rw [rootedEulerianCircuitCount_twoWay_completeGraph (by omega)]; norm_num

/-- Discrepancy witness at $n = 4$: `(4 - 1)! * 4 ^ (4 - 2) = 96`, whereas $\overline{\mathtt{K}_4}$
has `256` unrooted Eulerian circuits, `768` `0`-rooted closed trails, and `3072` total trails. -/
theorem counterexample_completeGraph_four_count :
    (4 - 1).factorial * 4 ^ (4 - 2) = 96 ∧
    eulerianCircuitCount (twoWaySimpleGraph (completeGraph 4)) = 256 ∧
    rootedEulerianCircuitCount (twoWaySimpleGraph (completeGraph 4)) 0 = 768 ∧
    totalClosedEulerianCount (twoWaySimpleGraph (completeGraph 4)) = 3072 :=
  ⟨by norm_num, by rw [eulerianCircuitCount_twoWay_completeGraph (by omega)]; norm_num,
    by rw [rootedEulerianCircuitCount_twoWay_completeGraph (by omega)]; norm_num,
    by rw [totalClosedEulerianCount_twoWay_completeGraph (by omega)]; norm_num⟩

end CycleAndComplete

/-! ### The Extremal Function $f^*(n)$ and Superpolynomial Growth -/

section ExtremalCount

/-- Upper bound `n * n.choose 2 / 2` on directed edge counts on `Fin n` under
$\mathtt{T}(\Gamma) \le n \binom{n}{2}$. -/
@[expose] def maxEdgeBound (n : ℕ) : ℕ := n * n.choose 2 / 2

/-- Definitional expansion of `maxEdgeBound`. -/
theorem maxEdgeBound_def (n : ℕ) : maxEdgeBound n = n * n.choose 2 / 2 := rfl

/-- Canonical finite representation of multidigraphs on `Fin n` with total degree at most
$n \binom{n}{2}$. -/
@[ext] structure CanonicalBoundedMultidigraph (n : ℕ) where
  /-- Cardinality index bounded by `maxEdgeBound n`. -/
  numEdges : Fin (maxEdgeBound n + 1)
  /-- Source map on `Fin numEdges.1`. -/
  src : Fin numEdges.1 → Fin n
  /-- Target map on `Fin numEdges.1`. -/
  tgt : Fin numEdges.1 → Fin n
  /-- Total degree bound $2m \le n \binom{n}{2}$. -/
  totalDeg_le : 2 * numEdges.1 ≤ n * n.choose 2

/-- Underlying `DirectedMultigraph` of a `CanonicalBoundedMultidigraph`. -/
@[expose] def CanonicalBoundedMultidigraph.toMultidigraph {n : ℕ}
    (X : CanonicalBoundedMultidigraph n) : DirectedMultigraph (Fin n) (Fin X.numEdges.1) where
  src := X.src; tgt := X.tgt

/-- `Fintype` instance on `CanonicalBoundedMultidigraph n`. -/
instance instFintypeCanonicalBoundedMultidigraph (n : ℕ) :
    Fintype (CanonicalBoundedMultidigraph n) :=
  Fintype.ofEquiv (Σ m : Fin (maxEdgeBound n + 1),
      { _p : (Fin m.1 → Fin n) × (Fin m.1 → Fin n) // 2 * m.1 ≤ n * n.choose 2 })
    { toFun := fun Y ↦ ⟨Y.1, Y.2.1.1, Y.2.1.2, Y.2.2⟩,
      invFun := fun X ↦ ⟨X.numEdges, ⟨(X.src, X.tgt), X.totalDeg_le⟩⟩,
      left_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl, right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

/-- `Nonempty` instance on `CanonicalBoundedMultidigraph n` (via the zero-edge multidigraph). -/
instance instNonemptyCanonicalBoundedMultidigraph (n : ℕ) :
    Nonempty (CanonicalBoundedMultidigraph n) :=
  ⟨⟨0, fun e ↦ e.elim0, fun e ↦ e.elim0, by simp⟩⟩

/-- Extremal unrooted Eulerian circuit count $f^*(n) = \max\{f(\Gamma) : V_\Gamma = V(n),\,
\mathtt{T}(\Gamma) \le n \binom{n}{2}\}$. -/
@[expose] def maxEulerianCircuitCount (n : ℕ) : ℕ := Finset.univ.sup' Finset.univ_nonempty
  (fun X : CanonicalBoundedMultidigraph n ↦ eulerianCircuitCount X.toMultidigraph)

/-- Definitional expansion of `maxEulerianCircuitCount`. -/
theorem maxEulerianCircuitCount_def (n : ℕ) :
    maxEulerianCircuitCount n = Finset.univ.sup' Finset.univ_nonempty
      (fun X : CanonicalBoundedMultidigraph n ↦ eulerianCircuitCount X.toMultidigraph) := rfl

/-- Extremal `0`-rooted closed Eulerian trail count $f_0^*(n)$ on `Fin n` ($n \ge 1$) subject to
$\mathtt{T}(\Gamma) \le n \binom{n}{2}$. -/
@[expose] def maxRootedEulerianCircuitCount (n : ℕ) (hn : 1 ≤ n) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun X : CanonicalBoundedMultidigraph n ↦ rootedEulerianCircuitCount X.toMultidigraph ⟨0, hn⟩)

/-- Definitional expansion of `maxRootedEulerianCircuitCount`. -/
theorem maxRootedEulerianCircuitCount_def (n : ℕ) (hn : 1 ≤ n) :
    maxRootedEulerianCircuitCount n hn = Finset.univ.sup' Finset.univ_nonempty
      (fun X : CanonicalBoundedMultidigraph n ↦
        rootedEulerianCircuitCount X.toMultidigraph ⟨0, hn⟩) := rfl

private theorem exists_canonical_iso_of_totalDegree_le {n : ℕ} {E : Type*} [Fintype E]
    (Γ : DirectedMultigraph (Fin n) E) (hdeg : totalDegree Γ ≤ n * n.choose 2) :
    ∃ (X : CanonicalBoundedMultidigraph n) (Φ : MultidigraphIso Γ X.toMultidigraph),
      Φ.vertexEquiv = Equiv.refl (Fin n) := by
  rw [totalDegree_eq_two_mul_card] at hdeg
  have hm : Fintype.card E < maxEdgeBound n + 1 := by rw [maxEdgeBound_def]; omega
  let e : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  exact ⟨⟨⟨Fintype.card E, hm⟩, fun i ↦ Γ.src (e.symm i), fun i ↦ Γ.tgt (e.symm i), hdeg⟩,
    { vertexEquiv := Equiv.refl (Fin n), edgeEquiv := e,
      map_src := fun a ↦ by simp [CanonicalBoundedMultidigraph.toMultidigraph],
      map_tgt := fun a ↦ by simp [CanonicalBoundedMultidigraph.toMultidigraph] }, rfl⟩

/-- Universal upper bound for $f^*(n)$. -/
theorem eulerianCircuitCount_le_maxEulerianCircuitCount {n : ℕ} {E : Type*} [Fintype E]
    [DecidableEq E] (Γ : DirectedMultigraph (Fin n) E) (hdeg : totalDegree Γ ≤ n * n.choose 2) :
    eulerianCircuitCount Γ ≤ maxEulerianCircuitCount n := by
  obtain ⟨X, Φ, -⟩ := exists_canonical_iso_of_totalDegree_le Γ hdeg
  rw [Φ.eulerianCircuitCount_eq, maxEulerianCircuitCount_def]
  exact Finset.le_sup' (fun Y : CanonicalBoundedMultidigraph n ↦
    eulerianCircuitCount Y.toMultidigraph) (Finset.mem_univ X)

/-- Attainment of $f^*(n)$ on a canonical multidigraph on `Fin n`. -/
theorem exists_canonical_eq_maxEulerianCircuitCount (n : ℕ) :
    ∃ (m : ℕ) (Γ : DirectedMultigraph (Fin n) (Fin m)),
      totalDegree Γ ≤ n * n.choose 2 ∧ eulerianCircuitCount Γ = maxEulerianCircuitCount n := by
  obtain ⟨X, -, hX⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun Y : CanonicalBoundedMultidigraph n ↦ eulerianCircuitCount Y.toMultidigraph)
  exact ⟨X.numEdges.1, X.toMultidigraph, by
    rw [totalDegree_eq_two_mul_card, Fintype.card_fin]; exact X.totalDeg_le, hX.symm⟩

/-- Universal upper bound for $f_0^*(n)$ ($n \ge 1$). -/
theorem rootedEulerianCircuitCount_le_maxRootedEulerianCircuitCount {n : ℕ} (hn : 1 ≤ n)
    {E : Type*} [Fintype E] [DecidableEq E] (Γ : DirectedMultigraph (Fin n) E)
    (hdeg : totalDegree Γ ≤ n * n.choose 2) :
    rootedEulerianCircuitCount Γ ⟨0, hn⟩ ≤ maxRootedEulerianCircuitCount n hn := by
  obtain ⟨X, Φ, hΦ⟩ := exists_canonical_iso_of_totalDegree_le Γ hdeg
  rw [Φ.rootedEulerianCircuitCount_eq ⟨0, hn⟩, hΦ, Equiv.refl_apply,
    maxRootedEulerianCircuitCount_def]
  exact Finset.le_sup' (fun Y : CanonicalBoundedMultidigraph n ↦
    rootedEulerianCircuitCount Y.toMultidigraph ⟨0, hn⟩) (Finset.mem_univ X)

/-- Attainment of $f_0^*(n)$ ($n \ge 1$) on a canonical multidigraph on `Fin n`. -/
theorem exists_canonical_eq_maxRootedEulerianCircuitCount (n : ℕ) (hn : 1 ≤ n) :
    ∃ (m : ℕ) (Γ : DirectedMultigraph (Fin n) (Fin m)),
      totalDegree Γ ≤ n * n.choose 2 ∧
        rootedEulerianCircuitCount Γ ⟨0, hn⟩ = maxRootedEulerianCircuitCount n hn := by
  obtain ⟨X, -, hX⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun Y : CanonicalBoundedMultidigraph n ↦
      rootedEulerianCircuitCount Y.toMultidigraph ⟨0, hn⟩)
  exact ⟨X.numEdges.1, X.toMultidigraph, by
    rw [totalDegree_eq_two_mul_card, Fintype.card_fin]; exact X.totalDeg_le, hX.symm⟩

private theorem totalDegree_twoWay_completeGraph_le {n : ℕ} (hn : 4 ≤ n) :
    totalDegree (twoWaySimpleGraph (completeGraph n)) ≤ n * n.choose 2 := by
  have hsum : totalDegree (twoWaySimpleGraph (completeGraph n)) = 2 * (n * (n - 1)) := by
    rw [totalDegree_eq_two_mul_card,
      Fintype.card_congr (twoWayCompleteIsoCompleteLooplessDigraph n).edgeEquiv]
    have hsum_out := (DirectedMultigraph.completeLooplessDigraph (Fin n)).sum_outdeg_eq_card
    simp only [DirectedMultigraph.outdeg_completeLooplessDigraph, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_out
    rw [← hsum_out]
  have heven : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    exacts [⟨k * (n - 1), by rw [hk]; ring⟩, ⟨n * k, by rw [show n - 1 = 2 * k by omega]; ring⟩]
  rw [hsum, ← Nat.mul_div_cancel' heven, ← Nat.choose_two_right, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hn

/-- For $n \ge 4$, $\overline{\mathtt{K}_n}$ satisfies $\mathtt{T}(\overline{\mathtt{K}_n}) \le
n \binom{n}{2}$, giving `n ^ (n - 2) * (n - 2).factorial ^ n ≤ maxEulerianCircuitCount n`. -/
theorem completeGraph_le_maxEulerianCircuitCount {n : ℕ} (hn : 4 ≤ n) :
    n ^ (n - 2) * (n - 2).factorial ^ n ≤ maxEulerianCircuitCount n := by
  rw [← eulerianCircuitCount_twoWay_completeGraph (by omega)]
  exact eulerianCircuitCount_le_maxEulerianCircuitCount _ (totalDegree_twoWay_completeGraph_le hn)

/-- For $n \ge 4$, `(n - 1) * n ^ (n - 2) * (n - 2).factorial ^ n ≤
maxRootedEulerianCircuitCount n _`. -/
theorem completeGraph_le_maxRootedEulerianCircuitCount {n : ℕ} (hn : 4 ≤ n) :
    (n - 1) * n ^ (n - 2) * (n - 2).factorial ^ n ≤
      maxRootedEulerianCircuitCount n (by omega) := by
  rw [← rootedEulerianCircuitCount_twoWay_completeGraph (by omega) ⟨0, by omega⟩]
  exact rootedEulerianCircuitCount_le_maxRootedEulerianCircuitCount (by omega) _
    (totalDegree_twoWay_completeGraph_le hn)

/-- The extremal function $f^*(n)$ grows superpolynomially in $n$: for every `C` and `d`, there
exists `n ≥ 4` with `C * n ^ d < maxEulerianCircuitCount n`. -/
theorem not_polynomial_growth_maxEulerianCircuitCount (C d : ℕ) :
    ∃ n : ℕ, 4 ≤ n ∧ C * n ^ d < maxEulerianCircuitCount n := by
  let n := max (d + 3) (C + 4)
  have hn4 : 4 ≤ n := le_trans (by omega) (le_max_right _ _)
  have hnd : d + 1 ≤ n - 2 := by have : d + 3 ≤ n := le_max_left _ _; omega
  have hnC : C < n := by have : C + 4 ≤ n := le_max_right _ _; omega
  have hmul : C * n ^ d < n ^ (d + 1) := by
    rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right hnC (Nat.pow_pos (by omega))
  have hle : n ^ (n - 2) ≤ n ^ (n - 2) * (n - 2).factorial ^ n :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.factorial_pos _))
  exact ⟨n, hn4, lt_of_lt_of_le (hmul.trans_le (Nat.pow_le_pow_right (by omega) hnd))
    (hle.trans (completeGraph_le_maxEulerianCircuitCount hn4))⟩

end ExtremalCount

/-! ### Joint Section 3 Non-Vacuity Benchmark -/

section NonVacuityBenchmark

/-- Joint intended-domain benchmark on `Fin 4` inhabiting the exact counts of $P_4$, $A_4$,
$C_4$, $K_4$, and the extremal bound $f_0^*(4)$. -/
theorem benchmark_section3_nonvacuity :
    eulerianCircuitCount (twoWaySimpleGraph (postGraph 4)) = 1 ∧
    rootedEulerianCircuitCount (twoWaySimpleGraph (postGraph 4)) 0 = 1 ∧
    totalClosedEulerianCount (twoWaySimpleGraph (postGraph 4)) = 6 ∧
    rootedEulerianCircuitCount (twoWaySimpleGraph (asteriskGraph 4)) 0 = 6 ∧
    rootedEulerianCircuitCount (twoWaySimpleGraph (circuitGraph 4)) 0 = 8 ∧
    eulerianCircuitCount (twoWaySimpleGraph (completeGraph 4)) = 256 ∧
    rootedEulerianCircuitCount (twoWaySimpleGraph (completeGraph 4)) 0 = 768 ∧
    768 ≤ maxRootedEulerianCircuitCount 4 (by omega) :=
  ⟨eulerianCircuitCount_twoWay_postGraph (by omega),
    rootedEulerianCircuitCount_twoWay_postGraph_zero (by omega),
    by simpa using totalClosedEulerianCount_twoWay_postGraph (n := 4) (by omega),
    by rw [show (0 : Fin 4) = ⟨0, by omega⟩ from rfl,
        rootedEulerianCircuitCount_twoWay_asteriskGraph_zero (n := 4) (by omega)]; norm_num,
    by simpa using rootedEulerianCircuitCount_twoWay_circuitGraph (n := 4) (by omega) 0,
    by rw [eulerianCircuitCount_twoWay_completeGraph (by omega)]; norm_num,
    by rw [rootedEulerianCircuitCount_twoWay_completeGraph (by omega)]; norm_num,
    by simpa using completeGraph_le_maxRootedEulerianCircuitCount (n := 4) (by omega)⟩

end NonVacuityBenchmark

end Papers.arxiv_2408_12699
