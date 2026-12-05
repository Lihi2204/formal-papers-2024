module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Jajcay, Jorik Jooken, István
   Porupsánszki, "On Vertex-Girth-Regular Graphs: (Non-)Existence, Bounds and Enumeration",
   arXiv:2408.14557 (v1), https://arxiv.org/abs/2408.14557, DOI: https://doi.org/10.37236/13333.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14557.Prop1

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Exhaustive Generation Algorithm, Pruning Soundness, and Computational Bounds

Section 6 (`\label{sec:generationAlgo}`, Algorithms 1–2, Proposition 3) and Section 7
computational minimum-order bounds of `arXiv:2408.14557v1` under standard Lean axioms.

## Main declarations

- **Subgraph monotonicity & valid edges**: `simpleCycleOfLe`, `vertexCyclesOfLength_mono`,
  `vertexCycleCount_mono`, `degree_mono`, `egirth_anti`, `isValidCandidateEdge`,
  `validEdgesToBeAdded`, `mem_validEdgesToBeAdded_of_le_isVGRWith`.
- **Degree-deficit, forced-edge & isomorphism pruning**: `incidentCandidateCount`, `vertexSlack`,
  `nonneg_vertexSlack_of_le_isVGRWith`, `not_exists_supergraph_of_degree_deficit`,
  `mem_edgeSet_of_vertexSlack_eq_zero`, `exists_iso_supergraph_of_iso`.
- **Proposition 3**: `maxNeighborCyc`, `minNeighborCyc`, `prop3PruneCond`,
  `prop3_pruning_sound`, `prop3_pruning_min_sound`.
- **Moore tree initialization, Algorithms 1–2 & Section 7 bounds**: `initialMooreSubgraph`,
  `exists_iso_initialMooreSubgraph_le_of_isVGRWith`, `recursivelyAddEdges`,
  `generateAllVertexGirthRegularGraphs`, `isVGRWith_of_mem_recursivelyAddEdges`,
  `mem_recursivelyAddEdges_of_le_isVGRWith`, `isVGRWith_of_mem_generateAllVertexGirthRegularGraphs`,
  `exists_iso_mem_generateAllVertexGirthRegularGraphs`, `le_vgrMinOrder_of_generate_eq_nil`,
  `vgrMinOrder_le_of_generate_ne_nil`.

## Source correspondence & errata

Corresponds to `main.tex` (`arXiv:2408.14557v1`), Section 6
(lines 721–794) and Section 7 (line 799). In Proposition 3 (lines 786–790), `max(λ - cyc)` equals
`λ - min(cyc)` rather than `λ - max(cyc)`; both literal `max` (`prop3_pruning_sound`) and
strengthened `min` (`prop3_pruning_min_sound`) rules hold and are proved below.
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_14557

open SimpleGraph

private lemma degree_congr {V : Type*} {G : SimpleGraph V} (v : V)
    (f₁ f₂ : Fintype (G.neighborSet v)) : @G.degree V v f₁ = @G.degree V v f₂ := by
  have hf : f₁ = f₂ := Subsingleton.elim _ _; subst hf; rfl

private lemma fromEdgeSet_singleton_le {V : Type*} {H : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ H.edgeSet) : SimpleGraph.fromEdgeSet {e} ≤ H := fun _ _ hxy ↦ by
  rw [fromEdgeSet_adj, Set.mem_singleton_iff] at hxy
  exact (mem_edgeSet (G := H)).mp (hxy.1 ▸ he)

private lemma edgeSet_le_mono {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H) :
    G.edgeSet ⊆ H.edgeSet := fun e he ↦ by
  induction e using Sym2.ind with | _ _ _ => exact hle he

/-! ### 1. Subgraph Monotonicity and Candidate Valid Edges -/
section MonotonicityAndValidEdges

/-- Embedding of unoriented simple cycles along a subgraph inclusion `G ≤ G'`. -/
@[expose] def simpleCycleOfLe {V : Type*} {G G' : SimpleGraph V} (hle : G ≤ G') :
    SimpleCycle G ↪ SimpleCycle G' where
  toFun γ := ⟨γ.edges, by
    obtain ⟨u, c, hc, hmem⟩ := γ.isSimpleCycleEdgeSet
    exact ⟨u, c.mapLe hle, hc.mapLe hle, fun e ↦ by simpa [Walk.edges_mapLe_eq_edges] using hmem e⟩⟩
  inj' _ _ h := SimpleCycle.ext (by simpa using congrArg SimpleCycle.edges h)

/-- Edge set of a cycle embedded via `simpleCycleOfLe` equals the original edge set. -/
@[simp, grind =] theorem simpleCycleOfLe_edges {V : Type*} {G G' : SimpleGraph V}
    (hle : G ≤ G') (γ : SimpleCycle G) : (simpleCycleOfLe hle γ).edges = γ.edges := rfl

/-- Length of a cycle embedded via `simpleCycleOfLe` equals the original cycle length. -/
@[simp, grind =] theorem simpleCycleOfLe_length {V : Type*} {G G' : SimpleGraph V}
    (hle : G ≤ G') (γ : SimpleCycle G) : (simpleCycleOfLe hle γ).length = γ.length := rfl

/-- Every `g`-cycle of `G` through `u` embeds into `vertexCyclesOfLength G' g u` when `G ≤ G'`. -/
theorem vertexCyclesOfLength_mono {V : Type*} [Fintype V] {G G' : SimpleGraph V}
    (hle : G ≤ G') (g : ℕ) (u : V) :
    (vertexCyclesOfLength G g u).map (simpleCycleOfLe hle) ⊆ vertexCyclesOfLength G' g u := by
  intro γ' hγ'; obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp hγ'
  obtain ⟨hlen, e, he, hue⟩ := (mem_vertexCyclesOfLength G g u γ).mp hγ
  exact (mem_vertexCyclesOfLength G' g u _).mpr ⟨hlen, e, he, hue⟩

/-- Monotonicity of `vertexCycleCount` under subgraph inclusion `G ≤ G'`. -/
theorem vertexCycleCount_mono {V : Type*} [Fintype V] {G G' : SimpleGraph V}
    (hle : G ≤ G') (g : ℕ) (u : V) : vertexCycleCount G g u ≤ vertexCycleCount G' g u := by
  rw [vertexCycleCount_def, vertexCycleCount_def, ← Finset.card_map (simpleCycleOfLe hle)]
  exact Finset.card_le_card (vertexCyclesOfLength_mono hle g u)

/-- Monotonicity of vertex degrees under subgraph inclusion `G ≤ G'`. -/
theorem degree_mono {V : Type*} {G G' : SimpleGraph V} [G.LocallyFinite] [G'.LocallyFinite]
    (hle : G ≤ G') (u : V) : G.degree u ≤ G'.degree u := SimpleGraph.degree_le_of_le hle

/-- Antitonicity of extended girth under subgraph inclusion `G ≤ G'`. -/
theorem egirth_anti {V : Type*} {G G' : SimpleGraph V} (hle : G ≤ G') :
    G'.egirth ≤ G.egirth := SimpleGraph.egirth_anti hle

/-- Candidate edge validity: `e` is a non-edge, non-loop whose addition keeps girth `≥ g`,
degrees `≤ k`, and vertex `g`-cycle counts `≤ lam`. -/
def isValidCandidateEdge {v : ℕ} (k g lam : ℕ) (G : SimpleGraph (Fin v))
    (e : Sym2 (Fin v)) : Prop := by
  classical
  exact ¬ e.IsDiag ∧ e ∉ G.edgeSet ∧ let G₁ := G ⊔ SimpleGraph.fromEdgeSet {e}
    (g : ℕ∞) ≤ G₁.egirth ∧ (∀ w : Fin v, G₁.degree w ≤ k) ∧
      (∀ w : Fin v, vertexCycleCount G₁ g w ≤ lam)

/-- Characterization of `isValidCandidateEdge` independent of `LocallyFinite`. -/
theorem isValidCandidateEdge_iff {v : ℕ} (k g lam : ℕ) (G : SimpleGraph (Fin v))
    (e : Sym2 (Fin v)) :
    isValidCandidateEdge k g lam G e ↔ ¬ e.IsDiag ∧ e ∉ G.edgeSet ∧
      let G₁ := G ⊔ SimpleGraph.fromEdgeSet {e}
      (g : ℕ∞) ≤ G₁.egirth ∧ (∀ [G₁.LocallyFinite] (w : Fin v), G₁.degree w ≤ k) ∧
        (∀ w : Fin v, vertexCycleCount G₁ g w ≤ lam) := by
  classical rw [isValidCandidateEdge]
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, @fun _ w ↦ by convert h4 w, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, fun w ↦ by convert @h4 (fun _ ↦ Fintype.ofFinite _) w,
      h5⟩⟩

/-- Finite set of valid candidate edges that can be added to `G`. -/
noncomputable def validEdgesToBeAdded (v k g lam : ℕ) (G : SimpleGraph (Fin v)) :
    Finset (Sym2 (Fin v)) := by
  classical exact Finset.univ.filter fun e ↦ isValidCandidateEdge k g lam G e

/-- Definitional characterization of `validEdgesToBeAdded` under a decidable predicate. -/
theorem validEdgesToBeAdded_def (v k g lam : ℕ) (G : SimpleGraph (Fin v))
    [DecidablePred (isValidCandidateEdge k g lam G)] :
    validEdgesToBeAdded v k g lam G = Finset.univ.filter (isValidCandidateEdge k g lam G) := by
  classical ext e; simp [validEdgesToBeAdded]

/-- Membership characterization for `validEdgesToBeAdded`. -/
@[simp, grind =] theorem mem_validEdgesToBeAdded (v k g lam : ℕ) (G : SimpleGraph (Fin v))
    (e : Sym2 (Fin v)) :
    e ∈ validEdgesToBeAdded v k g lam G ↔ isValidCandidateEdge k g lam G e := by
  classical simp [validEdgesToBeAdded]

/-- Soundness of valid-edge pruning: every `e ∈ H.edgeSet \ G.edgeSet` for a `vgr(v, k, g, lam)`
supergraph `H ≥ G` lies in `validEdgesToBeAdded v k g lam G`. -/
theorem mem_validEdgesToBeAdded_of_le_isVGRWith {v k g lam : ℕ} {G H : SimpleGraph (Fin v)}
    (hle : G ≤ H) (hH : IsVGRWith H v k g lam) {e : Sym2 (Fin v)}
    (heH : e ∈ H.edgeSet) (heG : e ∉ G.edgeSet) : e ∈ validEdgesToBeAdded v k g lam G := by
  classical
  rw [mem_validEdgesToBeAdded, isValidCandidateEdge_iff]
  have hG1 : G ⊔ SimpleGraph.fromEdgeSet {e} ≤ H := sup_le hle (fromEdgeSet_singleton_le heH)
  exact ⟨H.not_isDiag_of_mem_edgeSet heH, heG, hH.egirth_eq ▸ egirth_anti hG1,
    @fun _ w ↦ (degree_mono hG1 w).trans (hH.isRegularOfDegree w).le,
    fun w ↦ (vertexCycleCount_mono hG1 g w).trans (hH.vertexCycleCount_eq w).le⟩

end MonotonicityAndValidEdges

/-! ### 2. Degree-Deficit Pruning, Forced Edges, and Isomorphism Pruning -/
section DegreeDeficitAndIsomorphism

/-- Number of candidate edges in `validEdges` incident with vertex `u`. -/
@[expose] def incidentCandidateCount {v : ℕ} (validEdges : Finset (Sym2 (Fin v)))
    (u : Fin v) : ℕ := (validEdges.filter fun e ↦ u ∈ e).card

/-- Definitional unfolding of `incidentCandidateCount`. -/
theorem incidentCandidateCount_def {v : ℕ} (validEdges : Finset (Sym2 (Fin v))) (u : Fin v) :
    incidentCandidateCount validEdges u = (validEdges.filter fun e ↦ u ∈ e).card := rfl

/-- Branching heuristic slack: available incident candidates minus degree deficit `k - degree u`. -/
@[expose] def vertexSlack {v : ℕ} (k : ℕ) (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (validEdges : Finset (Sym2 (Fin v))) (u : Fin v) : ℤ :=
  (incidentCandidateCount validEdges u : ℤ) - ((k : ℤ) - (G.degree u : ℤ))

/-- Definitional unfolding of `vertexSlack`. -/
theorem vertexSlack_def {v : ℕ} (k : ℕ) (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (validEdges : Finset (Sym2 (Fin v))) (u : Fin v) :
    vertexSlack k G validEdges u =
      (incidentCandidateCount validEdges u : ℤ) - ((k : ℤ) - (G.degree u : ℤ)) := rfl

private lemma incident_sdiff_subset {v : ℕ} {G H : SimpleGraph (Fin v)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {validEdges : Finset (Sym2 (Fin v))}
    (hvalid : ∀ e ∈ H.edgeSet, e ∉ G.edgeSet → e ∈ validEdges) (u : Fin v) :
    H.incidenceFinset u \ G.incidenceFinset u ⊆ validEdges.filter fun e ↦ u ∈ e := fun e he ↦ by
  rw [Finset.mem_sdiff, mem_incidenceFinset, mem_incidenceFinset] at he
  exact Finset.mem_filter.mpr ⟨hvalid e he.1.1 fun heG ↦ he.2 ⟨heG, he.1.2⟩, he.1.2⟩

private lemma card_sdiff_incidenceFinset {v k : ℕ} {G H : SimpleGraph (Fin v)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hle : G ≤ H) {u : Fin v} (hdegH : H.degree u = k) :
    (H.incidenceFinset u \ G.incidenceFinset u).card = k - G.degree u := by
  have hsub : G.incidenceFinset u ⊆ H.incidenceFinset u := fun e he ↦ by
    rw [mem_incidenceFinset] at he ⊢; exact ⟨edgeSet_le_mono hle he.1, he.2⟩
  rw [Finset.card_sdiff_of_subset hsub, card_incidenceFinset_eq_degree,
    card_incidenceFinset_eq_degree, hdegH]

/-- Degree-deficit soundness: if `G ≤ H` is `vgr(v, k, g, lam)` and `validEdges` covers
`H.edgeSet \ G.edgeSet`, then `k - G.degree u ≤ incidentCandidateCount validEdges u` and
`0 ≤ vertexSlack k G validEdges u`. -/
theorem nonneg_vertexSlack_of_le_isVGRWith {v k g lam : ℕ} {G H : SimpleGraph (Fin v)}
    [DecidableRel G.Adj] {validEdges : Finset (Sym2 (Fin v))} (hle : G ≤ H)
    (hH : IsVGRWith H v k g lam) (hvalid : ∀ e ∈ H.edgeSet, e ∉ G.edgeSet → e ∈ validEdges)
    (u : Fin v) :
    k - G.degree u ≤ incidentCandidateCount validEdges u ∧ 0 ≤ vertexSlack k G validEdges u := by
  classical
  have hdegH : H.degree u = k := by
    rw [degree_congr (G := H) u _ (Subtype.fintype _)]; exact hH.isRegularOfDegree u
  have hle_deg : G.degree u ≤ k := hdegH ▸ degree_mono hle u
  have hcard : k - G.degree u ≤ incidentCandidateCount validEdges u := by
    rw [incidentCandidateCount_def, ← card_sdiff_incidenceFinset hle hdegH]
    exact Finset.card_le_card (incident_sdiff_subset hvalid u)
  exact ⟨hcard, by rw [vertexSlack_def]; omega⟩

/-- Degree-deficit pruning soundness: if some `u` has `G.degree u < k` and fewer than
`k - G.degree u` incident candidates, no `vgr(v, k, g, lam)` supergraph `H ≥ G` exists. -/
theorem not_exists_supergraph_of_degree_deficit {v k g lam : ℕ} {G : SimpleGraph (Fin v)}
    [DecidableRel G.Adj] {validEdges : Finset (Sym2 (Fin v))}
    (hdef : ∃ u : Fin v, G.degree u < k ∧ incidentCandidateCount validEdges u < k - G.degree u) :
    ¬ ∃ H : SimpleGraph (Fin v),
      G ≤ H ∧ IsVGRWith H v k g lam ∧ (∀ e ∈ H.edgeSet, e ∉ G.edgeSet → e ∈ validEdges) := by
  rintro ⟨H, hle, hH, hvalid⟩; obtain ⟨u, _, hlt⟩ := hdef
  exact hlt.not_ge (nonneg_vertexSlack_of_le_isVGRWith hle hH hvalid u).1

/-- Forced-edge corollary: when `vertexSlack k G validEdges u = 0`, every incident candidate edge
in `validEdges` lies in `H.edgeSet` for every `vgr(v, k, g, lam)` supergraph `H ≥ G`. -/
theorem mem_edgeSet_of_vertexSlack_eq_zero {v k g lam : ℕ} {G H : SimpleGraph (Fin v)}
    [DecidableRel G.Adj] {validEdges : Finset (Sym2 (Fin v))} (hle : G ≤ H)
    (hH : IsVGRWith H v k g lam) (hvalid : ∀ e ∈ H.edgeSet, e ∉ G.edgeSet → e ∈ validEdges)
    {u : Fin v} (hslack : vertexSlack k G validEdges u = 0)
    {e : Sym2 (Fin v)} (he : e ∈ validEdges) (hue : u ∈ e) : e ∈ H.edgeSet := by
  classical
  have hdegH : H.degree u = k := by
    rw [degree_congr (G := H) u _ (Subtype.fintype _)]; exact hH.isRegularOfDegree u
  have hle_deg : G.degree u ≤ k := hdegH ▸ degree_mono hle u
  rw [vertexSlack_def, incidentCandidateCount_def] at hslack
  have heq := Finset.eq_of_subset_of_card_le (incident_sdiff_subset hvalid u) (by
    rw [card_sdiff_incidenceFinset hle hdegH]; omega)
  exact ((mem_incidenceFinset).mp (Finset.mem_sdiff.mp
    (heq ▸ Finset.mem_filter.mpr ⟨he, hue⟩)).1).1

/-- Isomorphism-pruning soundness: transporting `H₁ ≥ G₁` along `φ : G₁ ≃g G₂` yields
an isomorphic `vgr(v, k, g, lam)` supergraph `H₂ ≥ G₂`. -/
theorem exists_iso_supergraph_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ H₁ : SimpleGraph V} {G₂ : SimpleGraph W} {v k g lam : ℕ}
    (φ : G₁ ≃g G₂) (hle : G₁ ≤ H₁) (hH₁ : IsVGRWith H₁ v k g lam) :
    ∃ H₂ : SimpleGraph W, G₂ ≤ H₂ ∧ Nonempty (H₁ ≃g H₂) ∧ IsVGRWith H₂ v k g lam := by
  refine ⟨H₁.map φ.toEquiv.toEmbedding, fun x y hxy ↦ ?_, ⟨Iso.map φ.toEquiv H₁⟩,
    (iso_isVGRWith_iff (Iso.map φ.toEquiv H₁)).mp hH₁⟩
  rw [SimpleGraph.map_adj]
  exact ⟨φ.symm x, φ.symm y, hle (φ.symm.map_adj_iff.mpr hxy),
    φ.apply_symm_apply x, φ.apply_symm_apply y⟩

end DegreeDeficitAndIsomorphism

/-! ### 3. Proposition 3 Pruning Rules -/
section Proposition3

/-- Maximum girth-cycle count among neighbors of `u` in `G`. -/
@[expose] noncomputable def maxNeighborCyc {V : Type*} (G : SimpleGraph V) [Fintype V]
    [G.LocallyFinite] (g : ℕ) (u : V) : ℕ :=
  (G.neighborFinset u).sup fun u' ↦ vertexCycleCount G g u'

/-- Definitional unfolding of `maxNeighborCyc`. -/
theorem maxNeighborCyc_def {V : Type*} (G : SimpleGraph V) [Fintype V] [G.LocallyFinite]
    (g : ℕ) (u : V) :
    maxNeighborCyc G g u = (G.neighborFinset u).sup fun u' ↦ vertexCycleCount G g u' := rfl

/-- Minimum girth-cycle count among neighbors of `u` in `G` (or `0` if `u` is isolated). -/
@[expose] noncomputable def minNeighborCyc {V : Type*} (G : SimpleGraph V) [Fintype V]
    [G.LocallyFinite] (g : ℕ) (u : V) : ℕ :=
  if h : (G.neighborFinset u).Nonempty then
    (G.neighborFinset u).inf' h fun u' ↦ vertexCycleCount G g u' else 0

/-- Definitional unfolding of `minNeighborCyc`. -/
theorem minNeighborCyc_def {V : Type*} (G : SimpleGraph V) [Fintype V] [G.LocallyFinite]
    (g : ℕ) (u : V) :
    minNeighborCyc G g u = if h : (G.neighborFinset u).Nonempty then
      (G.neighborFinset u).inf' h fun u' ↦ vertexCycleCount G g u' else 0 := rfl

private lemma le_maxNeighborCyc {V : Type*} {G : SimpleGraph V} [Fintype V] [G.LocallyFinite]
    {g : ℕ} {u u' : V} (hu' : u' ∈ G.neighborFinset u) :
    vertexCycleCount G g u' ≤ maxNeighborCyc G g u :=
  Finset.le_sup (f := fun x ↦ vertexCycleCount G g x) hu'

private lemma prop3_double_counting {V : Type*} [Fintype V] [DecidableEq V] {G G' : SimpleGraph V}
    [G.LocallyFinite] {v k g lam : ℕ} (hle : G ≤ G') (hG' : IsVGRWith G' v k g lam)
    {u : V} (hdeg : G.degree u = k) :
    (2 * (lam - vertexCycleCount G g u) ≤
      ∑ u' ∈ G.neighborFinset u, (lam - vertexCycleCount G g u')) ∧
    (∀ uStar ∈ G.neighborFinset u, lam - vertexCycleCount G g u ≤
      ∑ u' ∈ (G.neighborFinset u).erase uStar, (lam - vertexCycleCount G g u')) := by
  classical
  let newCyc : V → Finset (SimpleCycle G') := fun w ↦
    vertexCyclesOfLength G' g w \ (vertexCyclesOfLength G g w).map (simpleCycleOfLe hle)
  have hcard_new : ∀ w : V, (newCyc w).card = lam - vertexCycleCount G g w := fun w ↦ by
    rw [Finset.card_sdiff_of_subset (vertexCyclesOfLength_mono hle g w), Finset.card_map,
      ← vertexCycleCount_def, ← vertexCycleCount_def, hG'.vertexCycleCount_eq w]
  have hdegG' : G'.degree u = k := by
    rw [degree_congr (G := G') u _ (Subtype.fintype _)]; exact hG'.isRegularOfDegree u
  have hnb_eq : G.neighborFinset u = G'.neighborFinset u := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ (mem_neighborFinset G' u x).mpr (hle ((mem_neighborFinset G u x).mp hx)))
    (by rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hdeg, hdegG'])
  have hS_card : ∀ γ ∈ newCyc u,
      2 = ((G.neighborFinset u).filter fun u' ↦ s(u, u') ∈ γ.edges).card := fun γ hγ ↦ by
    rw [← γ.card_edges_incident_of_mem
      ((mem_vertexCyclesOfLength G' g u γ).mp (Finset.mem_sdiff.mp hγ).1).2]; symm
    refine Finset.card_bij (fun u' _ ↦ s(u, u')) (fun _ hu' ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hu').2, Sym2.mem_mk_left u _⟩) (fun u₁ hu₁ _ _ heq ↦ ?_)
      (fun e he ↦ ?_)
    · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exfalso; rw [Finset.mem_filter, mem_neighborFinset] at hu₁
        exact G.loopless.irrefl u (h2 ▸ hu₁.1)
    · rw [Finset.mem_filter] at he; induction e using Sym2.ind with | _ x y =>
        have hadj : G'.Adj x y := (mem_edgeSet (G := G')).mp (γ.edges_subset_edgeSet he.1)
        rcases Sym2.mem_iff.mp he.2 with rfl | rfl
        · exact ⟨y, Finset.mem_filter.mpr ⟨hnb_eq ▸ (mem_neighborFinset G' u y).mpr hadj,
            he.1⟩, rfl⟩
        · exact ⟨x, Finset.mem_filter.mpr ⟨hnb_eq ▸ (mem_neighborFinset G' u x).mpr hadj.symm,
            Sym2.eq_swap ▸ he.1⟩, Sym2.eq_swap⟩
  have hmem_nbr : ∀ γ ∈ newCyc u, ∀ u' ∈ G.neighborFinset u, s(u, u') ∈ γ.edges →
      γ ∈ newCyc u' := fun γ hγ u' _ he ↦ by
    rw [Finset.mem_sdiff] at hγ ⊢
    refine ⟨(mem_vertexCyclesOfLength G' g u' γ).mpr ⟨((mem_vertexCyclesOfLength G' g u γ).mp
        hγ.1).1, s(u, u'), he, Sym2.mem_mk_right u u'⟩, fun hm ↦ hγ.2 ?_⟩
    obtain ⟨γ₀, hγ₀, rfl⟩ := Finset.mem_map.mp hm
    obtain ⟨e₀, he₀, hu₀⟩ := ((mem_vertexCyclesOfLength G' g u _).mp hγ.1).2
    exact Finset.mem_map.mpr ⟨γ₀, (mem_vertexCyclesOfLength G g u γ₀).mpr
      ⟨((mem_vertexCyclesOfLength G g u' γ₀).mp hγ₀).1, e₀, he₀, hu₀⟩, rfl⟩
  refine ⟨?_, fun uStar _ ↦ ?_⟩
  · calc 2 * (lam - vertexCycleCount G g u)
        = ∑ γ ∈ newCyc u, ((G.neighborFinset u).filter fun u' ↦ s(u, u') ∈ γ.edges).card := by
          rw [← Finset.sum_congr rfl hS_card, Finset.sum_const, smul_eq_mul, mul_comm, hcard_new u]
      _ ≤ ∑ γ ∈ newCyc u, ∑ u' ∈ G.neighborFinset u, (if γ ∈ newCyc u' then 1 else 0) :=
          Finset.sum_le_sum fun γ hγ ↦ by
            rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
            exact Finset.sum_le_sum_of_subset fun u' hu' ↦ Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hu').1,
                hmem_nbr γ hγ u' (Finset.mem_filter.mp hu').1 (Finset.mem_filter.mp hu').2⟩
      _ = ∑ u' ∈ G.neighborFinset u, ∑ γ ∈ newCyc u, (if γ ∈ newCyc u' then 1 else 0) :=
          Finset.sum_comm
      _ ≤ ∑ u' ∈ G.neighborFinset u, (lam - vertexCycleCount G g u') :=
          Finset.sum_le_sum fun u' _ ↦ by
            rw [← hcard_new u', ← Finset.card_filter]
            exact Finset.card_le_card fun _ h ↦ (Finset.mem_filter.mp h).2
  · have hcov : newCyc u ⊆ ((G.neighborFinset u).erase uStar).biUnion newCyc := fun γ hγ ↦ by
      have h2 := (hS_card γ hγ).symm
      have := Finset.pred_card_le_card_erase
        (s := (G.neighborFinset u).filter fun u' ↦ s(u, u') ∈ γ.edges) (a := uStar)
      obtain ⟨u', hu'⟩ := Finset.card_pos.mp (by omega :
        1 ≤ (((G.neighborFinset u).filter fun u' ↦ s(u, u') ∈ γ.edges).erase uStar).card)
      rw [Finset.mem_erase, Finset.mem_filter] at hu'
      exact Finset.mem_biUnion.mpr ⟨u', Finset.mem_erase.mpr ⟨hu'.1, hu'.2.1⟩,
        hmem_nbr γ hγ u' hu'.2.1 hu'.2.2⟩
    rw [← hcard_new u]
    exact (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun u' _ ↦ (hcard_new u').le))

private lemma prop3_cond1_ge {V : Type*} [Fintype V] {G G' : SimpleGraph V} [G.LocallyFinite]
    {v k g lam : ℕ} (hle : G ≤ G') (hG' : IsVGRWith G' v k g lam) {u : V} (hdeg : G.degree u = k) :
    ((k : ℤ) - 2) * (lam : ℤ) + 2 * (vertexCycleCount G g u : ℤ) -
      (∑ u' ∈ G.neighborFinset u, (vertexCycleCount G g u' : ℤ)) ≥ 0 := by
  classical
  have hcyc_le : ∀ w : V, vertexCycleCount G g w ≤ lam := fun w ↦
    (vertexCycleCount_mono hle g w).trans (hG'.vertexCycleCount_eq w).le
  have h2 := Int.ofNat_le.mpr (prop3_double_counting hle hG' hdeg).1
  have hsum_cast : (∑ u' ∈ G.neighborFinset u, ((lam - vertexCycleCount G g u' : ℕ) : ℤ)) =
      (k : ℤ) * (lam : ℤ) - ∑ u' ∈ G.neighborFinset u, (vertexCycleCount G g u' : ℤ) := by
    rw [Finset.sum_congr rfl fun u' _ ↦ Nat.cast_sub (hcyc_le u'), Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, hdeg]
  rw [Nat.cast_mul, Nat.cast_sub (hcyc_le u), Nat.cast_sum, hsum_cast] at h2
  push_cast at h2; linarith

/-- Predicate asserting that degree-`k` vertex `u` triggers Proposition 3 pruning. -/
@[expose] def prop3PruneCond {V : Type*} (k g lam : ℕ) (G : SimpleGraph V) [Fintype V]
    [G.LocallyFinite] (u : V) : Prop :=
  ((k : ℤ) - 2) * (lam : ℤ) + 2 * (vertexCycleCount G g u : ℤ) -
      (∑ u' ∈ G.neighborFinset u, (vertexCycleCount G g u' : ℤ)) < 0 ∨
    ((2 - (k : ℤ)) * (lam : ℤ) + (∑ u' ∈ G.neighborFinset u, (vertexCycleCount G g u' : ℤ)) -
        2 * (maxNeighborCyc G g u : ℤ) ≥ 0 ∧
      ((k : ℤ) - 2) * (lam : ℤ) + (vertexCycleCount G g u : ℤ) -
        (∑ u' ∈ G.neighborFinset u, (vertexCycleCount G g u' : ℤ)) +
        (maxNeighborCyc G g u : ℤ) < 0)

/-- Characterization of `prop3PruneCond`. -/
@[simp, grind =] theorem prop3PruneCond_iff {V : Type*} (k g lam : ℕ) (G : SimpleGraph V)
    [Fintype V] [G.LocallyFinite] (u : V) :
    prop3PruneCond k g lam G u ↔
      ((k : ℤ) - 2) * (lam : ℤ) + 2 * (vertexCycleCount G g u : ℤ) -
          (∑ u' ∈ G.neighborFinset u, (vertexCycleCount G g u' : ℤ)) < 0 ∨
        ((2 - (k : ℤ)) * (lam : ℤ) + (∑ u' ∈ G.neighborFinset u, (vertexCycleCount G g u' : ℤ)) -
            2 * (maxNeighborCyc G g u : ℤ) ≥ 0 ∧
          ((k : ℤ) - 2) * (lam : ℤ) + (vertexCycleCount G g u : ℤ) -
            (∑ u' ∈ G.neighborFinset u, (vertexCycleCount G g u' : ℤ)) +
            (maxNeighborCyc G g u : ℤ) < 0) := Iff.rfl

/-- **Proposition 3 (literal `max` pruning soundness)**: if `u` has degree `k` in `G` and satisfies
`prop3PruneCond`, then `G` embeds into no `vgr(v, k, g, lam)`-graph. -/
theorem prop3_pruning_sound {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {v k g lam : ℕ} {u : V} (hdeg : G.degree u = k) (hcond : prop3PruneCond k g lam G u) :
    ¬ ∃ G' : SimpleGraph V, G ≤ G' ∧ IsVGRWith G' v k g lam := by
  rintro ⟨G', hle, hG'⟩
  have hk2 := hG'.two_le_degree; have hg3 := hG'.three_le_girth
  have hcyc_le : ∀ w : V, vertexCycleCount G g w ≤ lam := fun w ↦
    (vertexCycleCount_mono hle g w).trans (hG'.vertexCycleCount_eq w).le
  have hnb_card : (G.neighborFinset u).card = k := by rw [card_neighborFinset_eq_degree, hdeg]
  have hdc1 := prop3_cond1_ge hle hG' hdeg
  rcases hcond with h1 | ⟨h2a, h2b⟩
  · omega
  · set M := maxNeighborCyc G g u
    set S : ℤ := ∑ u' ∈ G.neighborFinset u, (vertexCycleCount G g u' : ℤ)
    have hM_le : M ≤ lam := Finset.sup_le fun u' _ ↦ hcyc_le u'
    have hS_le : S ≤ (k : ℤ) * (M : ℤ) :=
      (Finset.sum_le_sum fun u' hu' ↦ Int.ofNat_le.mpr (le_maxNeighborCyc hu')).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hnb_card])
    rcases lt_or_eq_of_le hk2 with hk3 | rfl
    · have hprod : ((k : ℤ) - 2) * ((lam : ℤ) - (M : ℤ)) ≤ 0 := by linarith
      have hM_eq : (M : ℤ) = (lam : ℤ) := by nlinarith
      rw [hM_eq] at hS_le h2b; linarith
    · have hS_eq : S = 2 * (M : ℤ) := by push_cast at h2a hS_le; linarith
      have hall_eq : ∀ u' ∈ G.neighborFinset u, vertexCycleCount G g u' = M := fun u' hu' ↦ by
        by_contra hlt
        have hlt_s := Finset.sum_lt_sum (f := fun x ↦ (vertexCycleCount G g x : ℤ))
          (g := fun _ ↦ (M : ℤ)) (fun x hx ↦ Int.ofNat_le.mpr (le_maxNeighborCyc hx))
          ⟨u', hu', Int.ofNat_lt.mpr (lt_of_le_of_ne (le_maxNeighborCyc hu') hlt)⟩
        rw [Finset.sum_const, nsmul_eq_mul, hnb_card] at hlt_s; omega
      have hlam_le : lam ≤ 1 := (prop1_le_nc hG').trans (nc_two_left (by omega)).le
      have hM1 : M = 1 := by omega
      have hcyc0 : vertexCycleCount G g u = 0 := by omega
      obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u).card)
      obtain ⟨γ, hγ⟩ := Finset.card_pos.mp (show 0 < (vertexCyclesOfLength G g u₁).card by
        rw [← vertexCycleCount_def, (hall_eq u₁ hu₁).trans hM1]; omega)
      classical
      have hdeg1 : G'.degree u₁ = 2 := by
        rw [degree_congr (G := G') u₁ _ (Subtype.fintype _)]; exact hG'.isRegularOfDegree u₁
      have hinc_eq : γ.edges.filter (u₁ ∈ ·) = G'.incidenceFinset u₁ :=
        Finset.eq_of_subset_of_card_le (fun e he ↦ by
          rw [Finset.mem_filter] at he
          exact mem_incidenceFinset.mpr ⟨edgeSet_le_mono hle (γ.edges_subset_edgeSet he.1), he.2⟩)
          (by
            rw [card_incidenceFinset_eq_degree, hdeg1,
              γ.card_edges_incident_of_mem ((mem_vertexCyclesOfLength G g u₁ γ).mp hγ).2])
      have he_mem : s(u₁, u) ∈ γ.edges := (Finset.mem_filter.mp (hinc_eq ▸
        mem_incidenceFinset.mpr ⟨(mem_edgeSet (G := G')).mpr
          (hle ((mem_neighborFinset G u u₁).mp hu₁).symm), Sym2.mem_mk_left u₁ u⟩)).1
      have hpos := Finset.card_pos.mpr ⟨γ, (mem_vertexCyclesOfLength G g u γ).mpr
        ⟨((mem_vertexCyclesOfLength G g u₁ γ).mp hγ).1, s(u₁, u), he_mem, Sym2.mem_mk_right u₁ u⟩⟩
      rw [← vertexCycleCount_def, hcyc0] at hpos; exact Nat.lt_irrefl 0 hpos

/-- **Proposition 3 (strengthened `min` pruning soundness)**: replacing `maxNeighborCyc` with
`minNeighborCyc` in Condition 2 of Proposition 3 yields a sound pruning rule. -/
theorem prop3_pruning_min_sound {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {v k g lam : ℕ} {u : V} (hdeg : G.degree u = k)
    (hcond :
      (((k : ℤ) - 2) * (lam : ℤ) + 2 * (vertexCycleCount G g u : ℤ) -
          (∑ u' ∈ G.neighborFinset u, (vertexCycleCount G g u' : ℤ)) < 0) ∨
        ((2 - (k : ℤ)) * (lam : ℤ) +
            (∑ u' ∈ G.neighborFinset u, (vertexCycleCount G g u' : ℤ)) -
            2 * (minNeighborCyc G g u : ℤ) ≥ 0 ∧
          ((k : ℤ) - 2) * (lam : ℤ) + (vertexCycleCount G g u : ℤ) -
            (∑ u' ∈ G.neighborFinset u, (vertexCycleCount G g u' : ℤ)) +
            (minNeighborCyc G g u : ℤ) < 0)) :
    ¬ ∃ G' : SimpleGraph V, G ≤ G' ∧ IsVGRWith G' v k g lam := by
  classical
  rintro ⟨G', hle, hG'⟩
  have hdc1 := prop3_cond1_ge hle hG' hdeg
  rcases hcond with h1 | ⟨_, h2b⟩
  · omega
  · have hcyc_le : ∀ w : V, vertexCycleCount G g w ≤ lam := fun w ↦
      (vertexCycleCount_mono hle g w).trans (hG'.vertexCycleCount_eq w).le
    have hne : (G.neighborFinset u).Nonempty := Finset.card_pos.mp (by
      have := hG'.two_le_degree; rw [card_neighborFinset_eq_degree, hdeg]; omega)
    obtain ⟨uStar, huStar, huStar_eq⟩ := Finset.exists_mem_eq_inf' hne (vertexCycleCount G g)
    rw [show (G.neighborFinset u).inf' hne (vertexCycleCount G g) = minNeighborCyc G g u by
      rw [minNeighborCyc_def]; simp only [hne, ↓reduceDIte]] at huStar_eq
    have hadd := Finset.add_sum_erase (G.neighborFinset u)
      (fun u' ↦ ((lam - vertexCycleCount G g u' : ℕ) : ℤ)) huStar
    have hle2 := Int.ofNat_le.mpr ((prop3_double_counting hle hG' hdeg).2 uStar huStar)
    have hfull : (∑ u' ∈ G.neighborFinset u, ((lam - vertexCycleCount G g u' : ℕ) : ℤ)) =
        (k : ℤ) * (lam : ℤ) - ∑ u' ∈ G.neighborFinset u, (vertexCycleCount G g u' : ℤ) := by
      rw [Finset.sum_congr rfl fun u' _ ↦ Nat.cast_sub (hcyc_le u'), Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, hdeg]
    rw [Nat.cast_sub (hcyc_le u), Nat.cast_sum] at hle2
    rw [Nat.cast_sub (hcyc_le uStar), ← huStar_eq, hfull] at hadd; linarith

end Proposition3

/-! ### 4. Moore Tree Initialization, Algorithms 1–2, and Section 7 Bounds -/
section MooreTreeAndAlgorithm

private abbrev OddMooreVert (k t : ℕ) : Type :=
  Unit ⊕ (Fin k × Σ d : Fin t, (Fin d.1 → Fin (k - 1)))

private abbrev EvenMooreVert (k h : ℕ) : Type :=
  Bool × Σ d : Fin h, (Fin d.1 → Fin (k - 1))

private def oddParent {k t : ℕ} : OddMooreVert k t → OddMooreVert k t
  | .inl () => .inl ()
  | .inr (_, ⟨⟨0, _⟩, _⟩) => .inl ()
  | .inr (i, ⟨⟨d + 1, hd⟩, f⟩) => .inr (i, ⟨⟨d, by omega⟩, fun j ↦ f j.castSucc⟩)

private def evenParent {k h : ℕ} : EvenMooreVert k h → EvenMooreVert k h
  | ⟨b, ⟨⟨0, _⟩, _⟩⟩ => ⟨!b, ⟨⟨0, ‹_›⟩, fun i ↦ Fin.elim0 i⟩⟩
  | ⟨b, ⟨⟨d + 1, hd⟩, f⟩⟩ => ⟨b, ⟨⟨d, by omega⟩, fun j ↦ f j.castSucc⟩⟩

private def oddMooreGraph (k t : ℕ) : SimpleGraph (OddMooreVert k t) where
  Adj x y := x ≠ y ∧ (oddParent x = y ∨ oddParent y = x)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def evenMooreGraph (k h : ℕ) : SimpleGraph (EvenMooreVert k h) where
  Adj x y := x ≠ y ∧ (evenParent x = y ∨ evenParent y = x)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma card_oddMooreVert (k t : ℕ) :
    Fintype.card (OddMooreVert k t) = mooreBoundOdd k t := by
  simp only [OddMooreVert, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_sigma, Fintype.card_fun, Fin.sum_univ_eq_sum_range,
    mooreBoundOdd_def]

private lemma card_evenMooreVert (k h : ℕ) :
    Fintype.card (EvenMooreVert k h) = mooreBoundEven k h := by
  simp only [EvenMooreVert, Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma,
    Fintype.card_fin, Fintype.card_fun, Fin.sum_univ_eq_sum_range, mooreBoundEven_def]

private noncomputable def embedGraphOnFin {α : Type} [Fintype α] {v : ℕ}
    (T : SimpleGraph α) (hcard : Fintype.card α ≤ v) : SimpleGraph (Fin v) :=
  let ι : α → Fin v := fun x ↦ Fin.castLE hcard (Fintype.equivFin α x)
  { Adj := fun a b ↦ ∃ x y : α, ι x = a ∧ ι y = b ∧ T.Adj x y
    symm := ⟨fun _ _ ⟨x, y, hx, hy, hxy⟩ ↦ ⟨y, x, hy, hx, hxy.symm⟩⟩
    loopless := ⟨fun _ ⟨x, y, hx, hy, hxy⟩ ↦ T.ne_of_adj hxy ((Fintype.equivFin α).injective
      (Fin.ext (by have := congrArg Fin.val (hx.trans hy.symm); simpa [ι] using this)))⟩ }

/-- Initial `(k, g)` Moore tree with `v - mooreBound k g` isolated vertices on `Fin v` (or `⊥`
outside the valid parameter regime `2 ≤ k`, `3 ≤ g`, `mooreBound k g ≤ v`). -/
noncomputable def initialMooreSubgraph (v k g : ℕ) : SimpleGraph (Fin v) :=
  if h : 2 ≤ k ∧ 3 ≤ g ∧ mooreBound k g ≤ v then
    if ho : Odd g then embedGraphOnFin (oddMooreGraph k ((g - 1) / 2))
      (by rw [card_oddMooreVert, ← mooreBound_of_odd k ho]; exact h.2.2)
    else embedGraphOnFin (evenMooreGraph k (g / 2))
      (by rw [card_evenMooreVert, ← mooreBound_of_even k (Nat.not_odd_iff_even.mp ho)]; exact h.2.2)
  else ⊥

private lemma embedGraphOnFin_le_comap {α : Type} [Fintype α] {v : ℕ}
    {T : SimpleGraph α} {H : SimpleGraph (Fin v)} (hcard : Fintype.card α ≤ v)
    {f : α → Fin v} (hf_inj : Function.Injective f)
    (hf_adj : ∀ x y, T.Adj x y → H.Adj (f x) (f y)) :
    ∃ σ : Equiv.Perm (Fin v), embedGraphOnFin T hcard ≤ H.comap σ := by
  classical
  let ι : α → Fin v := fun x ↦ Fin.castLE hcard (Fintype.equivFin α x)
  have hι : Function.Injective ι := (Fin.castLE_injective hcard).comp (Fintype.equivFin α).injective
  let e : Set.range ι ≃ Set.range f :=
    (Equiv.ofInjective ι hι).symm.trans (Equiv.ofInjective f hf_inj)
  refine ⟨e.extendSubtype, fun a b ⟨x, y, hx, hy, hxy⟩ ↦ ?_⟩
  have hσ : ∀ z : α, e.extendSubtype (ι z) = f z := fun z ↦ by
    rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨z, rfl⟩]; simp [e]
  rw [comap_adj, ← hx, ← hy, hσ x, hσ y]; exact hf_adj x y hxy

private noncomputable def mooreNbrEquiv {v k : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree k) (y p : Fin v) (hyp : H.Adj y p) :
    Fin (k - 1) ≃ (H.neighborFinset y).erase p :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Finset.card_erase_of_mem ((mem_neighborFinset H y p).mpr hyp),
      card_neighborFinset_eq_degree, hreg y, Fintype.card_fin])

private noncomputable def mooreStep {v k : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree k) (root s₀ : Fin v) :
    ∀ d : ℕ, (Fin d → Fin (k - 1)) → Fin v
  | 0, _ => s₀
  | d + 1, f =>
      let y := mooreStep H hreg root s₀ d (fun j ↦ f j.castSucc)
      if h : ∃ p : Fin v, H.Adj y p ∧ H.edist root p < H.edist root y then
        (mooreNbrEquiv H hreg y (Classical.choose h) (Classical.choose_spec h).1
          (f (Fin.last d))).1
      else y

private lemma exists_pred_of_edist_succ {V : Type*} {H : SimpleGraph V} {root y : V} {d : ℕ}
    (hedy : H.edist root y = ((d + 1 : ℕ) : ℕ∞)) :
    ∃ p : V, H.Adj y p ∧ H.edist root p < H.edist root y := by
  obtain ⟨p0, _, hlen0⟩ := exists_path_of_edist_eq hedy
  obtain ⟨_, hadj0, hed0⟩ := pred_mem_of_edist_eq (Nat.succ_pos d) hlen0 hedy
  exact ⟨p0.penultimate, hadj0.symm, by rw [hed0, hedy]; exact Nat.cast_lt.mpr (by omega)⟩

private lemma mooreStep_succ_eq {v k : ℕ} {H : SimpleGraph (Fin v)} [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree k) (root s₀ : Fin v) {d : ℕ} (f : Fin (d + 1) → Fin (k - 1))
    (hex : ∃ p : Fin v, H.Adj (mooreStep H hreg root s₀ d (fun j ↦ f j.castSucc)) p ∧
      H.edist root p < H.edist root (mooreStep H hreg root s₀ d (fun j ↦ f j.castSucc))) :
    mooreStep H hreg root s₀ (d + 1) f =
      (mooreNbrEquiv H hreg _ (Classical.choose hex) (Classical.choose_spec hex).1
        (f (Fin.last d))).1 := by dsimp only [mooreStep]; simp only [hex, ↓reduceDIte]

private lemma mooreStep_spec {v k g : ℕ} {H : SimpleGraph (Fin v)} [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree k) (hg : H.egirth = (g : ℕ∞)) {root s₀ : Fin v}
    (hroot : H.Adj root s₀) :
    ∀ d : ℕ, 2 * d + 1 < g → ∀ f : Fin d → Fin (k - 1),
      H.edist root (mooreStep H hreg root s₀ d f) = ((d + 1 : ℕ) : ℕ∞) ∧
      H.edist s₀ (mooreStep H hreg root s₀ d f) = (d : ℕ∞) := by
  classical intro d; induction d with
  | zero => intro _ _; simpa [mooreStep] using edist_eq_one_iff_adj.mpr hroot
  | succ d ih =>
    intro hg_succ f
    let y := mooreStep H hreg root s₀ d (fun j ↦ f j.castSucc)
    obtain ⟨hedy, hedsy⟩ := ih (by omega) (fun j ↦ f j.castSucc)
    have hex := exists_pred_of_edist_succ hedy
    set w := mooreStep H hreg root s₀ (d + 1) f
    have hw_mem : w ∈ (H.neighborFinset y).erase (Classical.choose hex) := by
      dsimp only [w]; rw [mooreStep_succ_eq hreg root s₀ f hex]; exact Subtype.coe_prop _
    rw [Finset.mem_erase, mem_neighborFinset] at hw_mem
    have hedw : H.edist root w = ((d + 2 : ℕ) : ℕ∞) := by
      refine le_antisymm ?_ (by
        by_contra! hlt
        exact hw_mem.1 (unique_pred_of_lt_succ_edist hedy (Classical.choose_spec hex).1
          hw_mem.2 (hedy ▸ (Classical.choose_spec hex).2) hlt hg hg_succ))
      have ht := H.edist_triangle (u := root) (v := y) (w := w)
      rw [hedy, edist_eq_one_iff_adj.mpr hw_mem.2] at ht; exact ht.trans_eq (by norm_cast)
    refine ⟨hedw, le_antisymm ?_ ?_⟩
    · have ht := H.edist_triangle (u := s₀) (v := y) (w := w)
      rw [hedsy, edist_eq_one_iff_adj.mpr hw_mem.2] at ht; exact ht.trans_eq (by norm_cast)
    · have ht := H.edist_triangle (u := root) (v := s₀) (w := w)
      rw [hedw, edist_eq_one_iff_adj.mpr hroot] at ht
      cases h : H.edist s₀ w with
      | top => exact le_top
      | coe m =>
        rw [h] at ht; have := Nat.cast_le.mp (ht.trans_eq (Nat.cast_add 1 m).symm)
        exact Nat.cast_le.mpr (by omega)

private lemma mooreStep_adj {v k g : ℕ} {H : SimpleGraph (Fin v)} [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree k) (hg : H.egirth = (g : ℕ∞)) {root s₀ : Fin v}
    (hroot : H.Adj root s₀) {d : ℕ} (hd : 2 * d + 1 < g) (f : Fin (d + 1) → Fin (k - 1)) :
    H.Adj (mooreStep H hreg root s₀ d (fun j ↦ f j.castSucc))
      (mooreStep H hreg root s₀ (d + 1) f) := by
  have hex := exists_pred_of_edist_succ
    ((mooreStep_spec hreg hg hroot d hd (fun j ↦ f j.castSucc)).1)
  rw [mooreStep_succ_eq hreg root s₀ f hex]
  exact (mem_neighborFinset H _ _).mp (Finset.erase_subset _ _ (Subtype.coe_prop _))

private lemma mooreStep_inj {v k g : ℕ} {H : SimpleGraph (Fin v)} [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree k) (hg : H.egirth = (g : ℕ∞)) {root s₀ : Fin v}
    (hroot : H.Adj root s₀) :
    ∀ d : ℕ, 2 * d + 1 < g → ∀ f₁ f₂ : Fin d → Fin (k - 1),
      mooreStep H hreg root s₀ d f₁ = mooreStep H hreg root s₀ d f₂ → f₁ = f₂ := by
  intro d; induction d with
  | zero => intro _ _ _ _; exact Subsingleton.elim _ _
  | succ d ih =>
    intro hg_lt f₁ f₂ heq
    let f₁' : Fin d → Fin (k - 1) := fun j ↦ f₁ j.castSucc
    let f₂' : Fin d → Fin (k - 1) := fun j ↦ f₂ j.castSucc
    have hsp1 := mooreStep_spec hreg hg hroot (d + 1) hg_lt f₁
    obtain ⟨p₁, hp₁, hpl₁⟩ :=
      exists_path_of_edist_eq (mooreStep_spec hreg hg hroot d (by omega) f₁').2
    obtain ⟨p₂, hp₂, hpl₂⟩ :=
      exists_path_of_edist_eq (mooreStep_spec hreg hg hroot d (by omega) f₂').2
    have hpe := congrArg Walk.penultimate (eq_of_isPath_of_add_lt
      (isPath_concat_of_edist_eq hp₁ (mooreStep_adj hreg hg hroot (by omega) f₁) (by omega) hsp1.2)
      (isPath_concat_of_edist_eq hp₂ (heq ▸ mooreStep_adj hreg hg hroot (by omega) f₂)
        (by omega) hsp1.2) hg (by rw [Walk.length_concat, Walk.length_concat, hpl₁, hpl₂]; omega))
    have hy : mooreStep H hreg root s₀ d f₁' = mooreStep H hreg root s₀ d f₂' := by
      simpa [Walk.penultimate_concat] using hpe
    have hex₁ := exists_pred_of_edist_succ ((mooreStep_spec hreg hg hroot d (by omega) f₁').1)
    have hex₂ := exists_pred_of_edist_succ ((mooreStep_spec hreg hg hroot d (by omega) f₂').1)
    have heq' : ∀ (a : Fin v) (ha : ∃ p, H.Adj a p ∧ H.edist root p < H.edist root a)
        (b : Fin v) (hb : ∃ p, H.Adj b p ∧ H.edist root p < H.edist root b) (_ : a = b)
        (c : Fin (k - 1)),
        (mooreNbrEquiv H hreg a (Classical.choose ha) (Classical.choose_spec ha).1 c).1 =
        (mooreNbrEquiv H hreg b (Classical.choose hb) (Classical.choose_spec hb).1 c).1 := by
      rintro a ha _ hb rfl c; rfl
    rw [mooreStep_succ_eq hreg root s₀ f₁ hex₁, mooreStep_succ_eq hreg root s₀ f₂ hex₂,
      heq' _ hex₂ _ hex₁ hy.symm] at heq
    have hlast := (mooreNbrEquiv _ _ _ _ _).injective (Subtype.ext heq)
    have hf' := ih (by omega) f₁' f₂' hy
    funext j; exact Fin.lastCases hlast (fun j' ↦ congrFun hf' j') j

private lemma exists_oddMoore_hom {v k g : ℕ} {H : SimpleGraph (Fin v)} [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree k) (hg : H.egirth = (g : ℕ∞)) (hodd : Odd g) (hg3 : 3 ≤ g)
    [Nonempty (Fin v)] :
    ∃ f : OddMooreVert k ((g - 1) / 2) → Fin v, Function.Injective f ∧
      ∀ x y, (oddMooreGraph k ((g - 1) / 2)).Adj x y → H.Adj (f x) (f y) := by
  let t := (g - 1) / 2; have ht : 2 * t + 1 = g := by obtain ⟨m, rfl⟩ := hodd; omega
  obtain ⟨u₀⟩ := ‹Nonempty (Fin v)›
  let φ₀ : Fin k ≃ H.neighborFinset u₀ := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, card_neighborFinset_eq_degree, hreg u₀, Fintype.card_fin])
  have hs₀ : ∀ i : Fin k, H.Adj u₀ (φ₀ i).1 := fun i ↦ (mem_neighborFinset H u₀ _).mp (φ₀ i).2
  let f : OddMooreVert k t → Fin v
    | .inl () => u₀
    | .inr (i, ⟨d, g⟩) => mooreStep H hreg u₀ (φ₀ i).1 d.1 g
  have hed := fun (i : Fin k) (d : Fin t) (g : Fin d.1 → Fin (k - 1)) ↦
    mooreStep_spec hreg hg (hs₀ i) d.1 (by omega) g
  have hpar : ∀ z : OddMooreVert k t, oddParent z ≠ z → H.Adj (f z) (f (oddParent z)) := by
    rintro (⟨⟩ | ⟨i, ⟨⟨d, _⟩, g⟩⟩) hne
    · exact absurd rfl hne
    · cases d with
      | zero => exact (hs₀ i).symm
      | succ d => exact (mooreStep_adj hreg hg (hs₀ i) (by omega) g).symm
  refine ⟨f, fun x y heq ↦ ?_, fun x y ⟨hne, hxy⟩ ↦ hxy.elim
    (fun h ↦ h ▸ hpar x (fun hp ↦ hne (hp.symm.trans h)))
    (fun h ↦ (h ▸ hpar y (fun hp ↦ hne (h.symm.trans hp))).symm)⟩
  rcases x with ⟨⟩ | ⟨i₁, ⟨d₁, g₁⟩⟩ <;> rcases y with ⟨⟩ | ⟨i₂, ⟨d₂, g₂⟩⟩
  · rfl
  · have h := (hed i₂ d₂ g₂).1; simp only [f, ← heq, SimpleGraph.edist_self] at h
    exact absurd (Nat.cast_injective h.symm) (by omega)
  · have h := (hed i₁ d₁ g₁).1; simp only [f, heq, SimpleGraph.edist_self] at h
    exact absurd (Nat.cast_injective h.symm) (by omega)
  · simp only [f] at heq
    have h1 := (hed i₁ d₁ g₁).1; rw [heq, (hed i₂ d₂ g₂).1] at h1
    obtain rfl : d₁ = d₂ := Fin.ext (by have := Nat.cast_injective h1; omega)
    obtain ⟨p₁, hp₁, hpl₁⟩ := exists_path_of_edist_eq (hed i₁ d₁ g₁).2
    obtain ⟨p₂, hp₂, hpl₂⟩ := exists_path_of_edist_eq (heq ▸ (hed i₂ d₁ g₂).2)
    have hnot : ∀ {s w} (p : H.Walk s w), p.length = d₁.1 →
        H.edist u₀ w = ((d₁.1 + 1 : ℕ) : ℕ∞) → u₀ ∉ p.support := fun p hpl hew hm ↦ by
      have hdrop := congrArg Walk.length (p.take_spec hm); rw [Walk.length_append] at hdrop
      have := Nat.cast_le.mp (hew ▸ (p.dropUntil u₀ hm).edist_le); omega
    have hq := eq_of_isPath_of_add_lt
      ((Walk.cons_isPath_iff (hs₀ i₁) p₁).mpr ⟨hp₁, hnot p₁ hpl₁ (hed i₁ d₁ g₁).1⟩)
      ((Walk.cons_isPath_iff (hs₀ i₂) p₂).mpr ⟨hp₂, hnot p₂ hpl₂ (heq ▸ (hed i₂ d₁ g₂).1)⟩)
      hg (by simp [Walk.length_cons, hpl₁, hpl₂]; omega)
    obtain rfl : i₁ = i₂ := φ₀.injective (Subtype.ext (by
      simpa [Walk.getVert_cons_succ, Walk.getVert_zero] using
        congrArg (fun q : H.Walk u₀ _ ↦ q.getVert 1) hq))
    exact congrArg (fun g' ↦ Sum.inr (i₁, (⟨d₁, g'⟩ : Σ d : Fin t, Fin d.1 → Fin (k - 1))))
      (mooreStep_inj hreg hg (hs₀ i₁) d₁.1 (by omega) g₁ g₂ heq)

private lemma exists_evenMoore_hom {v k g : ℕ} {H : SimpleGraph (Fin v)} [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree k) (hg : H.egirth = (g : ℕ∞)) (hk : 2 ≤ k) (heven : Even g)
    (hg3 : 3 ≤ g) [Nonempty (Fin v)] :
    ∃ f : EvenMooreVert k (g / 2) → Fin v, Function.Injective f ∧
      ∀ x y, (evenMooreGraph k (g / 2)).Adj x y → H.Adj (f x) (f y) := by
  let h := g / 2; have hh : 2 * h = g := by obtain ⟨m, rfl⟩ := heven; omega
  obtain ⟨u₀⟩ := ‹Nonempty (Fin v)›
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree, hreg u₀]; omega :
    0 < (H.neighborFinset u₀).card)
  have hadj01 : H.Adj u₀ u₁ := (mem_neighborFinset H u₀ u₁).mp hu₁
  let f : EvenMooreVert k h → Fin v
    | (false, ⟨d, g⟩) => mooreStep H hreg u₁ u₀ d.1 g
    | (true, ⟨d, g⟩) => mooreStep H hreg u₀ u₁ d.1 g
  have hsF := fun (d : Fin h) (g : Fin d.1 → Fin (k - 1)) ↦
    mooreStep_spec hreg hg hadj01.symm d.1 (by omega) g
  have hsT := fun (d : Fin h) (g : Fin d.1 → Fin (k - 1)) ↦
    mooreStep_spec hreg hg hadj01 d.1 (by omega) g
  have hpar : ∀ z : EvenMooreVert k h, evenParent z ≠ z → H.Adj (f z) (f (evenParent z)) := by
    rintro ⟨b, ⟨⟨d, _⟩, g⟩⟩ _
    cases d with
    | zero => cases b <;> [exact hadj01; exact hadj01.symm]
    | succ d => cases b <;> [exact (mooreStep_adj hreg hg hadj01.symm (by omega) g).symm;
        exact (mooreStep_adj hreg hg hadj01 (by omega) g).symm]
  refine ⟨f, fun x y heq ↦ ?_, fun x y ⟨hne, hxy⟩ ↦ hxy.elim
    (fun h ↦ h ▸ hpar x (fun hp ↦ hne (hp.symm.trans h)))
    (fun h ↦ (h ▸ hpar y (fun hp ↦ hne (h.symm.trans hp))).symm)⟩
  rcases x with ⟨b₁, ⟨d₁, g₁⟩⟩; rcases y with ⟨b₂, ⟨d₂, g₂⟩⟩
  have sameSide : ∀ (r s : Fin v) (_ : H.Adj r s) {d₁ d₂ : Fin h}
      {g₁ : Fin d₁.1 → Fin (k - 1)} {g₂ : Fin d₂.1 → Fin (k - 1)},
      mooreStep H hreg r s d₁.1 g₁ = mooreStep H hreg r s d₂.1 g₂ →
      (⟨d₁, g₁⟩ : Σ d : Fin h, (Fin d.1 → Fin (k - 1))) = ⟨d₂, g₂⟩ := by
    intro r s hrs d₁ d₂ g₁ g₂ hq
    have e1 := (mooreStep_spec hreg hg hrs d₁.1 (by omega) g₁).2
    rw [hq, (mooreStep_spec hreg hg hrs d₂.1 (by omega) g₂).2] at e1
    obtain rfl : d₁ = d₂ := Fin.ext (Nat.cast_injective e1).symm
    obtain rfl : g₁ = g₂ := mooreStep_inj hreg hg hrs d₁.1 (by omega) g₁ g₂ hq; rfl
  cases b₁ <;> cases b₂ <;> simp only [f] at heq
  · exact Prod.ext rfl (sameSide u₁ u₀ hadj01.symm heq)
  · have e0 := (hsF d₁ g₁).2; have e1 := (hsF d₁ g₁).1
    rw [heq, (hsT d₂ g₂).1] at e0; rw [heq, (hsT d₂ g₂).2] at e1
    have h0 := Nat.cast_injective e0; have h1 := Nat.cast_injective e1; omega
  · have e0 := (hsT d₁ g₁).1; have e1 := (hsT d₁ g₁).2
    rw [heq, (hsF d₂ g₂).2] at e0; rw [heq, (hsF d₂ g₂).1] at e1
    have h0 := Nat.cast_injective e0; have h1 := Nat.cast_injective e1; omega
  · exact Prod.ext rfl (sameSide u₀ u₁ hadj01 heq)

/-- **Moore tree initialization soundness**: every `vgr(v, k, g, lam)`-graph `H` on `Fin v`
satisfies `mooreBound k g ≤ v` and embeds `initialMooreSubgraph v k g` up to permutation. -/
theorem exists_iso_initialMooreSubgraph_le_of_isVGRWith {v k g lam : ℕ}
    {H : SimpleGraph (Fin v)} (hH : IsVGRWith H v k g lam) :
    mooreBound k g ≤ v ∧ ∃ σ : Equiv.Perm (Fin v), initialMooreSubgraph v k g ≤ H.comap σ := by
  classical
  have hk2 := hH.two_le_degree; have hg3 := hH.three_le_girth; have hm := hH.mooreBound_le_order
  have : Nonempty (Fin v) := hH.nonempty
  refine ⟨hm, ?_⟩
  by_cases ho : Odd g
  · obtain ⟨f, hfi, hfa⟩ := exists_oddMoore_hom hH.isRegularOfDegree hH.egirth_eq ho hg3
    simpa only [initialMooreSubgraph, hk2, hg3, hm, ho, ↓reduceDIte, and_self] using
      embedGraphOnFin_le_comap _ hfi hfa
  · obtain ⟨f, hfi, hfa⟩ := exists_evenMoore_hom hH.isRegularOfDegree hH.egirth_eq hk2
      (Nat.not_odd_iff_even.mp ho) hg3
    simpa only [initialMooreSubgraph, hk2, hg3, hm, ho, ↓reduceDIte, not_false_eq_true,
      and_self] using embedGraphOnFin_le_comap _ hfi hfa

private lemma choose_inc_nonempty {v k g lam : ℕ} {G : SimpleGraph (Fin v)} [DecidableRel G.Adj]
    {validEdges : Finset (Sym2 (Fin v))}
    (hp : ¬ ((∃ u : Fin v, G.degree u < k ∧ incidentCandidateCount validEdges u < k - G.degree u)
      ∨ ∃ u : Fin v, G.degree u = k ∧ prop3PruneCond k g lam G u))
    {u : Fin v} (hu : G.degree u < k) : (validEdges.filter fun e ↦ u ∈ e).Nonempty := by
  by_contra hnot
  have hc : incidentCandidateCount validEdges u = 0 := by
    rw [incidentCandidateCount_def, Finset.not_nonempty_iff_eq_empty.mp hnot, Finset.card_empty]
  exact hp (.inl ⟨u, hu, by rw [hc]; omega⟩)

private lemma eq_of_le_of_two_mul_card_edges {v k g lam : ℕ} {G H : SimpleGraph (Fin v)}
    [DecidableRel G.Adj] (hle : G ≤ H) (hH : IsVGRWith H v k g lam)
    (h2e : 2 * G.edgeFinset.card = v * k) : G = H := by
  classical
  have hs := SimpleGraph.sum_degrees_eq_twice_card_edges H
  have hreg : ∀ u : Fin v, H.degree u = k := hH.isRegularOfDegree
  simp only [hreg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have hsub : G.edgeFinset ⊆ H.edgeFinset := fun e he ↦ by
    rw [mem_edgeFinset] at he ⊢; exact edgeSet_le_mono hle he
  exact SimpleGraph.edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le hsub (by omega))

private noncomputable def propDec (p : Prop) : Decidable p := Classical.propDecidable p

private noncomputable def cFilter {α : Type*} (p : α → Prop) (s : Finset α) : Finset α :=
  @Finset.filter α p (fun _ ↦ propDec _) s

private lemma cFilter_subset {α : Type*} (p : α → Prop) (s : Finset α) : cFilter p s ⊆ s :=
  @Finset.filter_subset α p (fun _ ↦ propDec _) s

private lemma mem_cFilter {α : Type*} {p : α → Prop} {s : Finset α} {x : α} :
    x ∈ cFilter p s ↔ x ∈ s ∧ p x := @Finset.mem_filter α p (fun _ ↦ propDec _) s x

/-- Algorithm 1 (`recursivelyAddEdges`, `main.tex:726-751`): total terminating recursive edge
addition from `G` using candidate pool `validEdges`, degree-deficit pruning, Proposition 3
pruning, and minimum-slack branching. -/
noncomputable def recursivelyAddEdges (v k g lam : ℕ) (G : SimpleGraph (Fin v))
    [DecidableRel G.Adj] (validEdges : Finset (Sym2 (Fin v))) : List (SimpleGraph (Fin v)) :=
  @dite _ ((∃ u : Fin v, G.degree u < k ∧ incidentCandidateCount validEdges u < k - G.degree u) ∨
      (∃ u : Fin v, G.degree u = k ∧ prop3PruneCond k g lam G u)) (propDec _)
    (fun _ ↦ [])
    (fun hp ↦ if 2 * G.edgeFinset.card = v * k then
        @ite _ (IsVGRWith G v k g lam) (propDec _) [G] []
      else
        let underDeg := Finset.univ.filter fun u : Fin v ↦ G.degree u < k
        if hne : underDeg.Nonempty then
          let hex := Finset.exists_mem_eq_inf' hne (vertexSlack k G validEdges)
          have hinc : (validEdges.filter fun e ↦ Classical.choose hex ∈ e).Nonempty :=
            choose_inc_nonempty hp (Finset.mem_filter.mp (Classical.choose_spec hex).1).2
          let e := Classical.choose hinc
          let G' := G ⊔ SimpleGraph.fromEdgeSet {e}
          let newValid := cFilter (fun e' ↦ isValidCandidateEdge k g lam G' e') (validEdges.erase e)
          @recursivelyAddEdges v k g lam G' (Classical.decRel _) newValid ++
            recursivelyAddEdges v k g lam G (validEdges.erase e)
        else [])
termination_by validEdges.card
decreasing_by
  · exact (Finset.card_le_card (cFilter_subset _ _)).trans_lt
      (Finset.card_erase_lt_of_mem (Finset.mem_filter.mp (Classical.choose_spec hinc)).1)
  · exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mp (Classical.choose_spec hinc)).1

/-- Algorithm 2 (`generateAllVertexGirthRegularGraphs`, `main.tex:753-768`): initializes the
`(k, g)` Moore tree with isolated vertices and runs `recursivelyAddEdges`. -/
noncomputable def generateAllVertexGirthRegularGraphs (v k g lam : ℕ) :
    List (SimpleGraph (Fin v)) :=
  if 2 ≤ k ∧ 3 ≤ g ∧ mooreBound k g ≤ v then
    let G := initialMooreSubgraph v k g
    @recursivelyAddEdges v k g lam G (Classical.decRel _) (validEdgesToBeAdded v k g lam G)
  else []

/-- Soundness of Algorithm 1: every emitted graph is a `vgr(v, k, g, lam)` supergraph of `G`. -/
theorem isVGRWith_of_mem_recursivelyAddEdges {v k g lam : ℕ} {G : SimpleGraph (Fin v)}
    [DecidableRel G.Adj] {validEdges : Finset (Sym2 (Fin v))} {H : SimpleGraph (Fin v)}
    (hmem : H ∈ recursivelyAddEdges v k g lam G validEdges) :
    IsVGRWith H v k g lam ∧ G ≤ H := by
  suffices h : ∀ n (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
      (validEdges : Finset (Sym2 (Fin v))), validEdges.card = n →
      H ∈ recursivelyAddEdges v k g lam G validEdges → IsVGRWith H v k g lam ∧ G ≤ H from
    h validEdges.card G validEdges rfl hmem
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro G inst validEdges hcard hmem
  rw [recursivelyAddEdges] at hmem; split_ifs at hmem with hp h2e hvgr
  · cases hmem
  · rw [List.mem_singleton] at hmem; subst hmem; exact ⟨hvgr, le_rfl⟩
  · cases hmem
  · dsimp only at hmem; split_ifs at hmem with hne
    · rw [List.mem_append] at hmem
      let hex := Finset.exists_mem_eq_inf' hne (vertexSlack k G validEdges)
      have hinc := choose_inc_nonempty hp (Finset.mem_filter.mp (Classical.choose_spec hex).1).2
      have he := (Finset.mem_filter.mp (Classical.choose_spec hinc)).1
      rcases hmem with hL | hR
      · obtain ⟨hH, hle⟩ := @ih _ (hcard ▸ (Finset.card_le_card (cFilter_subset _ _)).trans_lt
          (Finset.card_erase_lt_of_mem he)) _ (Classical.decRel _) _ rfl hL
        exact ⟨hH, le_sup_left.trans hle⟩
      · exact @ih _ (hcard ▸ Finset.card_erase_lt_of_mem he) _ inst _ rfl hR
    · cases hmem

/-- Exhaustiveness of Algorithm 1: every `vgr(v, k, g, lam)` supergraph `H ≥ G` using
`validEdges` is output by `recursivelyAddEdges`. -/
theorem mem_recursivelyAddEdges_of_le_isVGRWith {v k g lam : ℕ} {G H : SimpleGraph (Fin v)}
    [DecidableRel G.Adj] {validEdges : Finset (Sym2 (Fin v))}
    (hle : G ≤ H) (hH : IsVGRWith H v k g lam)
    (hvalid : ∀ e ∈ H.edgeSet, e ∉ G.edgeSet → e ∈ validEdges) :
    H ∈ recursivelyAddEdges v k g lam G validEdges := by
  suffices h : ∀ n (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
      (validEdges : Finset (Sym2 (Fin v))), validEdges.card = n → G ≤ H →
      (∀ e ∈ H.edgeSet, e ∉ G.edgeSet → e ∈ validEdges) →
      H ∈ recursivelyAddEdges v k g lam G validEdges from
    h validEdges.card G validEdges rfl hle hvalid
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro G inst validEdges hcard hle hvalid
  rw [recursivelyAddEdges]; split_ifs with hp h2e hvgr
  · rcases hp with ⟨u, hlt, hcnt⟩ | ⟨u, hdeg, hprop3⟩
    · exact False.elim (not_exists_supergraph_of_degree_deficit ⟨u, hlt, hcnt⟩ ⟨H, hle, hH, hvalid⟩)
    · exact False.elim (prop3_pruning_sound hdeg hprop3 ⟨H, hle, hH⟩)
  · obtain rfl := eq_of_le_of_two_mul_card_edges hle hH h2e; simp
  · exact False.elim (hvgr ((eq_of_le_of_two_mul_card_edges hle hH h2e) ▸ hH))
  · dsimp only; split_ifs with hne
    · rw [List.mem_append]
      let hex := Finset.exists_mem_eq_inf' hne (vertexSlack k G validEdges)
      have hinc := choose_inc_nonempty hp (Finset.mem_filter.mp (Classical.choose_spec hex).1).2
      let e := Classical.choose hinc
      have he : e ∈ validEdges := (Finset.mem_filter.mp (Classical.choose_spec hinc)).1
      by_cases heH : e ∈ H.edgeSet
      · left; let G' := G ⊔ SimpleGraph.fromEdgeSet {e}
        have hle' : G' ≤ H := sup_le hle (fromEdgeSet_singleton_le heH)
        refine @ih _ (hcard ▸ (Finset.card_le_card (cFilter_subset _ _)).trans_lt
          (Finset.card_erase_lt_of_mem he)) G' (Classical.decRel _) _ rfl hle' fun e' he' he'G' ↦ ?_
        have he'ne : e' ≠ e := fun h ↦ he'G' (by
          change e' = e at h; rw [h]; exact edgeSet_le_mono le_sup_right (by
            rw [edgeSet_fromEdgeSet]; exact ⟨Set.mem_singleton e, H.not_isDiag_of_mem_edgeSet heH⟩))
        exact mem_cFilter.mpr ⟨Finset.mem_erase.mpr ⟨he'ne, hvalid e' he' fun hm ↦
          he'G' (edgeSet_le_mono le_sup_left hm)⟩,
          (mem_validEdgesToBeAdded v k g lam G' e').mp
            (mem_validEdgesToBeAdded_of_le_isVGRWith hle' hH he' he'G')⟩
      · right; exact @ih _ (hcard ▸ Finset.card_erase_lt_of_mem he) G inst _ rfl hle
          fun e' he' he'G ↦ Finset.mem_erase.mpr ⟨fun h ↦ heH (by
            change e' = e at h; rwa [← h]), hvalid e' he' he'G⟩
    · exfalso
      have hhall : ∀ u : Fin v, G.degree u = k := fun u ↦ by
        have hle_deg : G.degree u ≤ k := by
          classical
          rw [degree_congr (G := G) u _ (Subtype.fintype _)]
          exact (degree_mono hle u).trans (hH.isRegularOfDegree u).le
        have hge_deg : ¬ G.degree u < k := fun hlt ↦
          hne ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩⟩
        omega
      have hs := SimpleGraph.sum_degrees_eq_twice_card_edges G
      simp only [hhall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
      exact h2e hs.symm

/-- Soundness of Algorithm 2: every emitted graph is a `vgr(v, k, g, lam)`-graph. -/
theorem isVGRWith_of_mem_generateAllVertexGirthRegularGraphs {v k g lam : ℕ}
    {H : SimpleGraph (Fin v)} (hmem : H ∈ generateAllVertexGirthRegularGraphs v k g lam) :
    IsVGRWith H v k g lam := by
  classical rw [generateAllVertexGirthRegularGraphs] at hmem; split_ifs at hmem
  · exact (@isVGRWith_of_mem_recursivelyAddEdges v k g lam _ (Classical.decRel _) _ _ hmem).1
  · cases hmem

/-- Exhaustiveness of Algorithm 2: every `vgr(v, k, g, lam)`-graph `H` on `Fin v` has an
isomorphic representative in `generateAllVertexGirthRegularGraphs v k g lam`. -/
theorem exists_iso_mem_generateAllVertexGirthRegularGraphs {v k g lam : ℕ}
    {H : SimpleGraph (Fin v)} (hH : IsVGRWith H v k g lam) :
    ∃ H' ∈ generateAllVertexGirthRegularGraphs v k g lam, Nonempty (H' ≃g H) := by
  classical
  obtain ⟨hm, σ, hle⟩ := exists_iso_initialMooreSubgraph_le_of_isVGRWith hH
  let H' := H.comap σ
  have hH' : IsVGRWith H' v k g lam := (iso_isVGRWith_iff (Iso.comap σ H)).mpr hH
  refine ⟨H', ?_, ⟨Iso.comap σ H⟩⟩
  rw [generateAllVertexGirthRegularGraphs]; split_ifs with hc
  · exact @mem_recursivelyAddEdges_of_le_isVGRWith v k g lam _ H' (Classical.decRel _) _ hle hH'
      fun e heH heG ↦ mem_validEdgesToBeAdded_of_le_isVGRWith hle hH' heH heG
  · exact absurd ⟨hH.two_le_degree, hH.three_le_girth, hm⟩ hc

/-- Section 7 lower bound (`main.tex:799`): if `generateAllVertexGirthRegularGraphs` produces no
graphs on `v' < v` vertices, then `v ≤ n(k, g, lam)`. -/
theorem le_vgrMinOrder_of_generate_eq_nil {v k g lam : ℕ}
    (h : ∀ v' < v, generateAllVertexGirthRegularGraphs v' k g lam = []) :
    (v : ℕ∞) ≤ vgrMinOrder k g lam := by
  rw [le_vgrMinOrder_iff]; rintro v' ⟨H, hH⟩
  obtain ⟨H', hmem, _⟩ := exists_iso_mem_generateAllVertexGirthRegularGraphs hH
  exact Nat.cast_le.mpr (Nat.le_of_not_lt fun hlt ↦ by rw [h v' hlt] at hmem; cases hmem)

/-- Section 7 upper bound (`main.tex:799`): if `generateAllVertexGirthRegularGraphs v k g lam`
emits at least one graph, then `n(k, g, lam) ≤ v`. -/
theorem vgrMinOrder_le_of_generate_ne_nil {v k g lam : ℕ}
    (h : generateAllVertexGirthRegularGraphs v k g lam ≠ []) : vgrMinOrder k g lam ≤ v := by
  cases hL : generateAllVertexGirthRegularGraphs v k g lam with
  | nil => exact absurd hL h
  | cons H _ =>
    exact (isVGRWith_of_mem_generateAllVertexGirthRegularGraphs
      (hL ▸ List.mem_cons_self)).vgrMinOrder_le

end MooreTreeAndAlgorithm

end Papers.arxiv_2408_14557
