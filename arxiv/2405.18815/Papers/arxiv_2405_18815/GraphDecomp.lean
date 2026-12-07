module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dev Chheda, Ram Goel, Eddie Qiao, "Number
   of Independent Sets in Regular and Irregular Graphs: A 31 Year Journey", arXiv:2405.18815
   (v2), https://arxiv.org/abs/2405.18815. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18815.BoundFunctionals
public import PaperLib.Combinatorics.SimpleGraph.IndependenceRecurrence
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Graph Decompositions, Vertex-Deletion Recurrences, and BFS Distance Layers

Structural graph decompositions for `arXiv:2405.18815v2`: isomorphism invariance and
connected-component factorizations of partition sums and product functionals, vertex-deletion
recurrences, neighborhood-deletion degree inequalities, and the connected-bipartite BFS distance
layer decomposition around a root vertex $w$.

## Main declarations

- **Isomorphism invariance & component factorizations**: `merrifieldSimmonsIndex_congr_iso`,
  `aeval_independencePolynomial_congr_iso`, `biweightedIndepSum_congr_iso`,
  `indepFinsetsEquivPiConnectedComponent`, `merrifieldSimmonsIndex_eq_prod_connectedComponent`,
  `aeval_independencePolynomial_eq_prod_connectedComponent`,
  `biweightedIndepSum_eq_prod_connectedComponent`, `sahUpperProd_eq_prod_connectedComponent`,
  `sahUpperWithIso_eq_prod_connectedComponent`, `bigraphUpperProd_eq_prod_connectedComponent`,
  `bigraphUpperWithIso_eq_prod_connectedComponent`, `sahLowerProd_eq_prod_connectedComponent`.
- **Vertex-deletion recurrences**:
  `aeval_independencePolynomial_eq_deleteVertex_add_mul_deleteClosedNeighborhood`,
  `merrifieldSimmonsIndex_eq_deleteVertex_add_deleteClosedNeighborhood`,
  `biweightedIndepSum_eq_deleteVertex_add_mul_deleteClosedNeighborhood`.
- **Deletion degree relations**: `deleteVertex_neighborSet_card`,
  `deleteClosedNeighborhood_neighborSet_card_le`,
  `deleteClosedNeighborhood_neighborSet_card_lt_iff`.
- **Connected-bipartite BFS distance layers**: `distLayer`, `fwdDegree`, `bwdDegree`,
  `dist_mod_two_eq_zero_iff`, `dist_adj_eq_succ_or`, `fwdDegree_add_bwdDegree_eq_degree`,
  `ne_iff_one_le_dist`, `notMem_closedNeighborSet_iff_two_le_dist`,
  `edgeMinDist`, `layerEdgeFinset`, `tailEdgeFinset`, `layerAdjPairs`, `layerDeadVertices`,
  `bigraphUpperWithIso_eq_layer_prod`, `bigraphUpperWithIso_deleteVertex_eq_layer_prod`,
  `bigraphUpperWithIso_deleteClosedNeighborhood_eq_layer_prod`, `bigraphUpperWithIso_layer_le_iff`.

## Source correspondence

- `main.tex:364-445`: connected-component reduction, vertex-deletion recurrence
  $i(G) = i(G - w) + i(G - w - N(w))$, BFS layers $V_k$, edge layers $E_k$, dead-vertex sets
  $I_1, I_2$, forward degrees $d_u^+$, and layer factorizations of $j(G)$, $j(G - w)$, and
  $j(G - w - N(w))$.
- `main.tex:461-484`: degree drop under vertex and closed-neighborhood deletion.

## Formalization Notes

- `main.tex:413` omits the exponent $1 / (d_u d_v)$ in the displayed expansion of $j(G)$
  (inconsistent with `main.tex:354`; refuted on $K_{1,2}$ by
  `errata_main_tex_413_counterexample` in `MainTheorems.lean`).
- `main.tex:414` omits `- 1` on $d_v$ ($v \in V_1$) in the $E_2$ product for $j(G - w)$, and
  `main.tex:435` still omits `- 1` on $d_v$ inside the base $i(K_{d_u, d_v})$ of its $E_2$ term
  (repaired at `main.tex:442`; both are refuted on $P_4$ with $w = 1$ by
  `errata_main_tex_414_435_counterexample` in `MainTheorems.lean`).
- `main.tex:415` places the `+` superscript on $d_u$ ($u \in V_3$) instead of $d_v$ ($v \in V_2$)
  and omits `+` in the denominator $d_u d_v$ (repaired at `main.tex:435, 442` for $u \in V_2$;
  refuted on $P_6$ with $w = 1$ by `errata_main_tex_415_counterexample` in `MainTheorems.lean`).
- Our formalized identities (`bigraphUpperWithIso_eq_layer_prod`,
  `bigraphUpperWithIso_deleteVertex_eq_layer_prod`,
  `bigraphUpperWithIso_deleteClosedNeighborhood_eq_layer_prod`, and
  `bigraphUpperWithIso_layer_le_iff`) implement the sharp repaired formulas matching
  `main.tex:354` and `main.tex:442`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_18815

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Isomorphism Invariance and Connected-Component Factorizations -/

section ComponentFactorizations

variable {V W : Type*}

/-- Graph isomorphisms preserve the Merrifield–Simmons index `i(G)`. -/
lemma merrifieldSimmonsIndex_congr_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.merrifieldSimmonsIndex = H.merrifieldSimmonsIndex :=
  e.merrifieldSimmonsIndex_eq

/-- Graph isomorphisms preserve real evaluations of the independence polynomial. -/
lemma aeval_independencePolynomial_congr_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (lam : ℝ) :
    Polynomial.aeval lam G.independencePolynomial =
      Polynomial.aeval lam H.independencePolynomial := by
  rw [e.independencePolynomial_eq]

private lemma indepFinsets_eq_filter_powerset {U : Type*} [Fintype U] (H : SimpleGraph U)
    [DecidablePred fun I : Finset U ↦ H.IsIndepSet (I : Set U)] :
    (Finset.univ : Finset U).powerset.filter (fun I : Finset U ↦ H.IsIndepSet (I : Set U)) =
      H.indepFinsets := by
  ext I; simp

/-- Graph isomorphisms matching vertex parts preserve the biweighted independent-set sum. -/
lemma biweightedIndepSum_congr_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {A B : Set V} {A' B' : Set W}
    (hA : ∀ v : V, v ∈ A ↔ e v ∈ A') (hB : ∀ v : V, v ∈ B ↔ e v ∈ B') (lam mu : ℝ) :
    biweightedIndepSum G A B lam mu = biweightedIndepSum H A' B' lam mu := by
  classical
  rw [biweightedIndepSum_def, biweightedIndepSum_def,
    indepFinsets_eq_filter_powerset, indepFinsets_eq_filter_powerset]
  let f : V ↪ W := e.toEquiv.toEmbedding
  refine Finset.sum_bij (fun I _ ↦ I.map f) ?_ ?_ ?_ ?_
  · intro I hI
    refine (H.mem_indepFinsets _).mpr fun x hx y hy hxy hadj ↦ ?_
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, f] at hx hy
    rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
    exact (G.mem_indepFinsets I).mp hI ha hb (fun h ↦ hxy (congrArg e h)) (e.map_adj_iff.mp hadj)
  · exact fun _ _ _ _ h ↦ Finset.map_injective f h
  · intro J hJ
    refine ⟨J.map e.symm.toEquiv.toEmbedding, (G.mem_indepFinsets _).mpr ?_, ?_⟩
    · intro a ha b hb hab hadj
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
      rcases ha with ⟨x, hx, rfl⟩; rcases hb with ⟨y, hy, rfl⟩
      exact (H.mem_indepFinsets J).mp hJ hx hy (fun h ↦ hab (congrArg e.symm h))
        (e.symm.map_adj_iff.mp hadj)
    · ext w; simp only [Finset.mem_map, f, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨a, ⟨y, hy, hya⟩, haw⟩ ↦ haw ▸ hya ▸ (e.apply_symm_apply y).symm ▸ hy,
        fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
  · intro I _
    have hcard : ∀ (S : Set V) (S' : Set W), (∀ v : V, v ∈ S ↔ e v ∈ S') →
        ((I.map f).filter (· ∈ S')).card = (I.filter (· ∈ S)).card := fun S S' hS ↦ by
      rw [← Finset.card_map f]; congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_map, f, RelIso.coe_fn_toEquiv,
        Equiv.coe_toEmbedding]
      exact ⟨fun ⟨⟨v, hv, hvx⟩, hx⟩ ↦ ⟨v, ⟨hv, (hS v).mpr (hvx ▸ hx)⟩, hvx⟩,
        fun ⟨v, ⟨hv, hvS⟩, hvx⟩ ↦ ⟨⟨v, hv, hvx⟩, hvx ▸ (hS v).mp hvS⟩⟩
    rw [hcard A A' hA, hcard B B' hB]

/-- A bipartition of `G` restricts to a bipartition of each connected component graph. -/
lemma isBipartiteWith_toSimpleGraph {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (C : G.ConnectedComponent) :
    C.toSimpleGraph.IsBipartiteWith (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) where
  disjoint := Set.disjoint_left.mpr fun _ hxA hxB ↦ Set.disjoint_left.mp hbip.disjoint hxA hxB
  mem_of_adj _ _ hadj := hbip.mem_of_adj ((C.toSimpleGraph_adj _ _).mp hadj)

/-- Preimages of a covering pair of sets cover any subtype. -/
lemma preimage_val_union_eq_univ {A B : Set V} (hcov : A ∪ B = Set.univ) (P : V → Prop) :
    (Subtype.val ⁻¹' A : Set {x : V // P x}) ∪ (Subtype.val ⁻¹' B) = Set.univ := by
  ext x; simpa [Set.mem_union] using (hcov ▸ Set.mem_univ x.1 : x.1 ∈ A ∪ B)

private lemma pairwiseDisjoint_map_component (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    (g : G.ConnectedComponent → Finset V) (hg : ∀ C v, v ∈ g C → v ∈ C) :
    ((Finset.univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent).PairwiseDisjoint g :=
  fun C₁ _ C₂ _ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
    hne (ConnectedComponent.eq_of_common_vertex (hg C₁ v hv₁) (hg C₂ v hv₂))

/-- Bijection between independent sets of `G` and componentwise families of independent sets. -/
noncomputable def indepFinsetsEquivPiConnectedComponent (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    {I : Finset V // G.IsIndepSet (I : Set V)} ≃
      ∀ C : G.ConnectedComponent, {s : Finset C // C.toSimpleGraph.IsIndepSet (s : Set C)} where
  toFun I C := ⟨I.1.preimage Subtype.val Subtype.val_injective.injOn, by
    intro x hx y hy hxy hadj; simp only [Finset.mem_coe, Finset.mem_preimage] at hx hy
    exact I.2 hx hy (fun h ↦ hxy (Subtype.ext h)) ((C.toSimpleGraph_adj x.2 y.2).mp hadj)⟩
  invFun f :=
    ⟨Finset.univ.disjiUnion (fun C ↦ (f C).1.map ⟨Subtype.val, Subtype.val_injective⟩)
        (pairwiseDisjoint_map_component G _ fun C v hv ↦ by
          rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact x.2),
      by
        intro u hu v hv huv hadj
        rw [Finset.mem_coe, Finset.mem_disjiUnion] at hu hv
        rcases hu with ⟨C₁, _, hu⟩; rcases hv with ⟨C₂, _, hv⟩
        rcases Finset.mem_map.mp hu with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_map.mp hv with ⟨x₂, hx₂, rfl⟩
        have hC : C₁ = C₂ := ConnectedComponent.eq_of_common_vertex
          (C₁.mem_supp_of_adj_mem_supp x₁.2 hadj) x₂.2
        subst hC
        exact (f C₁).2 hx₁ hx₂ (fun h ↦ huv (congrArg Subtype.val h))
          ((C₁.toSimpleGraph_adj x₁.2 x₂.2).mpr hadj)⟩
  left_inv I := Subtype.ext <| by
    dsimp only; ext v
    rw [Finset.mem_disjiUnion]
    refine ⟨?_, fun hvI ↦ ⟨G.connectedComponentMk v, Finset.mem_univ _, Finset.mem_map.mpr
      ⟨⟨v, ConnectedComponent.connectedComponentMk_mem⟩, Finset.mem_preimage.mpr hvI, rfl⟩⟩⟩
    rintro ⟨C, _, hv⟩
    rcases Finset.mem_map.mp hv with ⟨x, hx, rfl⟩
    exact Finset.mem_preimage.mp hx
  right_inv f := funext fun C ↦ Subtype.ext <| by
    dsimp only; ext ⟨v, hv⟩
    rw [Finset.mem_preimage, Finset.mem_disjiUnion]
    refine ⟨?_, fun hvC ↦ ⟨C, Finset.mem_univ _, Finset.mem_map.mpr ⟨⟨v, hv⟩, hvC, rfl⟩⟩⟩
    rintro ⟨C', _, hv'⟩
    rcases Finset.mem_map.mp hv' with ⟨x, hx, hxv⟩
    change x.1 = v at hxv
    have hC : C' = C := ConnectedComponent.eq_of_common_vertex x.2 (hxv ▸ hv)
    subst hC
    have hxeq : x = ⟨v, hv⟩ := Subtype.ext hxv
    exact hxeq ▸ hx

lemma indepFinsetsEquivPiConnectedComponent_apply (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] (I : {I : Finset V // G.IsIndepSet (I : Set V)})
    (C : G.ConnectedComponent) :
    (indepFinsetsEquivPiConnectedComponent G I C).1 =
      I.1.preimage Subtype.val Subtype.val_injective.injOn := by rfl

private lemma sum_indepSubtype_eq_sum_indepFinsets {U : Type*} [Fintype U] (H : SimpleGraph U)
    [Fintype {I : Finset U // H.IsIndepSet (I : Set U)}] (f : Finset U → ℝ) :
    (∑ I : {I : Finset U // H.IsIndepSet (I : Set U)}, f I.1) = ∑ I ∈ H.indepFinsets, f I := by
  classical
  rw [← Finset.sum_coe_sort H.indepFinsets]
  exact Fintype.sum_equiv
    { toFun := fun (I : {I : Finset U // H.IsIndepSet (I : Set U)}) ↦
        ⟨I.1, (H.mem_indepFinsets I.1).mpr I.2⟩
      invFun := fun (I : H.indepFinsets) ↦ ⟨I.1, (H.mem_indepFinsets I.1).mp I.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl } _ _ fun _ ↦ rfl

private lemma card_filter_indepFinsetsEquivPiConnectedComponent (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] (I : {I : Finset V // G.IsIndepSet (I : Set V)}) (S : Set V)
    [DecidablePred (· ∈ S)]
    [∀ C : G.ConnectedComponent, DecidablePred (· ∈ (Subtype.val ⁻¹' S : Set C))] :
    (I.1.filter (· ∈ S)).card =
      ∑ C : G.ConnectedComponent,
        ((indepFinsetsEquivPiConnectedComponent G I C).1.filter (· ∈ Subtype.val ⁻¹' S)).card := by
  let f := indepFinsetsEquivPiConnectedComponent G I
  have heq : I.1 = ((indepFinsetsEquivPiConnectedComponent G).symm f).1 :=
    congrArg Subtype.val ((indepFinsetsEquivPiConnectedComponent G).left_inv I).symm
  have hfilt : I.1.filter (· ∈ S) =
      Finset.univ.disjiUnion
        (fun C ↦ ((f C).1.filter (· ∈ Subtype.val ⁻¹' S)).map ⟨Subtype.val, Subtype.val_injective⟩)
        (pairwiseDisjoint_map_component G _ fun C v hv ↦ by
          rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact x.2) := by
    rw [heq]; ext v
    dsimp only [indepFinsetsEquivPiConnectedComponent, Equiv.coe_fn_symm_mk]
    rw [Finset.mem_filter, Finset.mem_disjiUnion, Finset.mem_disjiUnion]
    constructor
    · rintro ⟨⟨C, hC, hv⟩, hvS⟩
      rcases Finset.mem_map.mp hv with ⟨x, hx, rfl⟩
      exact ⟨C, hC, Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hvS⟩, rfl⟩⟩
    · rintro ⟨C, hC, hv⟩
      rcases Finset.mem_map.mp hv with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hx, hxS⟩
      exact ⟨⟨C, hC, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩, hxS⟩
  rw [hfilt, Finset.card_disjiUnion]
  exact Finset.sum_congr rfl fun C _ ↦ Finset.card_map _

/-- Evaluating the independence polynomial factors multiplicatively over connected components. -/
theorem aeval_independencePolynomial_eq_prod_connectedComponent [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C] (lam : ℝ) :
    Polynomial.aeval lam G.independencePolynomial =
      ∏ C : G.ConnectedComponent, Polynomial.aeval lam C.toSimpleGraph.independencePolynomial := by
  classical
  simp_rw [aeval_independencePolynomial_eq_sum_indepFinsets,
    ← sum_indepSubtype_eq_sum_indepFinsets]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (indepFinsetsEquivPiConnectedComponent G) _ _ fun I ↦ ?_
  have hcard : I.1.card =
      ∑ C : G.ConnectedComponent, (indepFinsetsEquivPiConnectedComponent G I C).1.card := by
    simpa [Finset.filter_true] using
      card_filter_indepFinsetsEquivPiConnectedComponent G I Set.univ
  rw [hcard, ← Finset.prod_pow_eq_pow_sum]

/-- The Merrifield–Simmons index factors multiplicatively over connected components. -/
theorem merrifieldSimmonsIndex_eq_prod_connectedComponent [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C] :
    G.merrifieldSimmonsIndex =
      ∏ C : G.ConnectedComponent, C.toSimpleGraph.merrifieldSimmonsIndex := by
  have h := aeval_independencePolynomial_eq_prod_connectedComponent G 1
  simp only [aeval_one_independencePolynomial] at h
  exact_mod_cast h

/-- The biweighted independent-set sum factors multiplicatively over connected components. -/
theorem biweightedIndepSum_eq_prod_connectedComponent [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C]
    (A B : Set V) (lam mu : ℝ) :
    biweightedIndepSum G A B lam mu =
      ∏ C : G.ConnectedComponent,
        biweightedIndepSum C.toSimpleGraph (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu := by
  classical
  simp_rw [biweightedIndepSum_def, indepFinsets_eq_filter_powerset,
    ← sum_indepSubtype_eq_sum_indepFinsets]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (indepFinsetsEquivPiConnectedComponent G) _ _ fun I ↦ ?_
  rw [card_filter_indepFinsetsEquivPiConnectedComponent G I A,
    card_filter_indepFinsetsEquivPiConnectedComponent G I B,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]

/-- Number of isolated vertices in `S` splits additively over connected components. -/
lemma isolatedCountIn_eq_sum_connectedComponent [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C] (S : Set V) :
    isolatedCountIn G S =
      ∑ C : G.ConnectedComponent, isolatedCountIn C.toSimpleGraph (Subtype.val ⁻¹' S) := by
  classical
  rw [isolatedCountIn_def, Finset.card_filter]
  trans ∑ p : Σ C : G.ConnectedComponent, C,
      if G.neighborSet p.2.1 = ∅ ∧ p.2.1 ∈ S then 1 else 0
  · exact Fintype.sum_equiv G.verticesEquivSigmaConnectedComponent _ _ fun _ ↦ rfl
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [isolatedCountIn_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hiff : C.toSimpleGraph.neighborSet x = ∅ ↔ G.neighborSet x.1 = ∅ := by
    simp only [Set.eq_empty_iff_forall_notMem, mem_neighborSet]
    exact ⟨fun h z hz ↦ h ⟨z, C.mem_supp_of_adj_mem_supp x.2 hz⟩ hz, fun h y hy ↦ h y.1 hy⟩
  simp [hiff]

private lemma bigraphPairFactor_preimage_val (A B : Set V) (lam mu : ℝ) (du dv : ℕ)
    {P : V → Prop} (x y : {v : V // P v}) :
    bigraphPairFactor (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu du dv x y =
      bigraphPairFactor A B lam mu du dv x.1 y.1 := by
  by_cases hxA : x.1 ∈ A <;> by_cases hyB : y.1 ∈ B <;>
    by_cases hyA : y.1 ∈ A <;> by_cases hxB : x.1 ∈ B <;>
    simp [bigraphPairFactor_def, hxA, hyB, hyA, hxB]

private lemma prod_edgeFinset_eq_prod_connectedComponent (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [Fintype G.edgeSet]
    [∀ C : G.ConnectedComponent, Fintype C.toSimpleGraph.edgeSet]
    {f : Sym2 V → ℝ} {g : ∀ C : G.ConnectedComponent, Sym2 C → ℝ}
    (hfg : ∀ (C : G.ConnectedComponent) (e : Sym2 C),
      e ∈ C.toSimpleGraph.edgeSet → g C e = f (Sym2.map Subtype.val e)) :
    (∏ e ∈ G.edgeFinset, f e) =
      ∏ C : G.ConnectedComponent, ∏ e ∈ C.toSimpleGraph.edgeFinset, g C e := by
  classical
  rw [← Finset.prod_sigma (Finset.univ : Finset G.ConnectedComponent)
    (fun C ↦ C.toSimpleGraph.edgeFinset) (fun p ↦ g p.1 p.2)]
  refine (Finset.prod_bij (fun p _ ↦ Sym2.map Subtype.val p.2) ?_ ?_ ?_ ?_).symm
  · rintro ⟨C, e⟩ hp; rw [Finset.mem_sigma] at hp
    induction e with | h x y =>
    exact G.mem_edgeFinset.mpr ((C.toSimpleGraph_adj x.2 y.2).mp
      (C.toSimpleGraph.mem_edgeFinset.mp hp.2))
  · rintro ⟨C₁, e₁⟩ _ ⟨C₂, e₂⟩ _ heq
    induction e₁ with | h x₁ y₁ => induction e₂ with | h x₂ y₂ =>
    simp only [Sym2.map_mk, Sym2.eq_iff] at heq
    have hC : C₁ = C₂ := by
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ConnectedComponent.eq_of_common_vertex x₁.2 (h1 ▸ x₂.2)
      · exact ConnectedComponent.eq_of_common_vertex x₁.2 (h1 ▸ y₂.2)
    subst hC
    have hsub : s(x₁, y₁) = s(x₂, y₂) := Sym2.eq_iff.mpr <| by
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    simp [hsub]
  · intro e he; induction e with | h u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    let C := G.connectedComponentMk u
    have hu : u ∈ C := ConnectedComponent.connectedComponentMk_mem
    have hv : v ∈ C := C.mem_supp_of_adj_mem_supp hu hadj
    exact ⟨⟨C, s(⟨u, hu⟩, ⟨v, hv⟩)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      C.toSimpleGraph.mem_edgeFinset.mpr ((C.toSimpleGraph_adj hu hv).mpr hadj)⟩, rfl⟩
  · rintro ⟨C, e⟩ hp; rw [Finset.mem_sigma] at hp
    exact hfg C e (C.toSimpleGraph.mem_edgeFinset.mp hp.2)

/-- The Sah upper-bound edge product factors multiplicatively over connected components. -/
theorem sahUpperProd_eq_prod_connectedComponent [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C] (lam : ℝ) :
    sahUpperProd G lam = ∏ C : G.ConnectedComponent, sahUpperProd C.toSimpleGraph lam := by
  classical
  rw [sahUpperProd_def]; simp_rw [sahUpperProd_def]
  refine prod_edgeFinset_eq_prod_connectedComponent G fun C e _ ↦ ?_
  induction e with | h x y =>
  simp only [Sym2.map_mk, Sym2.lift_mk]
  rw [natCard_neighborSet_toSimpleGraph C x, natCard_neighborSet_toSimpleGraph C y]

/-- The Sah upper-bound functional `j(G)` factors multiplicatively over connected components. -/
theorem sahUpperWithIso_eq_prod_connectedComponent [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C] :
    sahUpperWithIso G = ∏ C : G.ConnectedComponent, sahUpperWithIso C.toSimpleGraph := by
  simp_rw [sahUpperWithIso_def]
  rw [isolatedCount_eq_sum_connectedComponent G, ← Finset.prod_pow_eq_pow_sum,
    sahUpperProd_eq_prod_connectedComponent G 1, ← Finset.prod_mul_distrib]

/-- The biweighted bigraph edge product factors multiplicatively over connected components. -/
theorem bigraphUpperProd_eq_prod_connectedComponent [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C]
    (A B : Set V) (lam mu : ℝ) :
    bigraphUpperProd G A B lam mu =
      ∏ C : G.ConnectedComponent,
        bigraphUpperProd C.toSimpleGraph (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu := by
  classical
  rw [bigraphUpperProd_def]; simp_rw [bigraphUpperProd_def]
  refine prod_edgeFinset_eq_prod_connectedComponent G fun C e _ ↦ ?_
  induction e with | h x y =>
  simp only [Sym2.map_mk, Sym2.lift_mk]
  rw [natCard_neighborSet_toSimpleGraph C x, natCard_neighborSet_toSimpleGraph C y,
    bigraphPairFactor_preimage_val]

/-- The full bigraph upper-bound functional factors multiplicatively over connected components. -/
theorem bigraphUpperWithIso_eq_prod_connectedComponent [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C]
    (A B : Set V) (lam mu : ℝ) :
    bigraphUpperWithIso G A B lam mu =
      ∏ C : G.ConnectedComponent,
        bigraphUpperWithIso C.toSimpleGraph (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu := by
  simp_rw [bigraphUpperWithIso_def]
  rw [isolatedCountIn_eq_sum_connectedComponent G A, isolatedCountIn_eq_sum_connectedComponent G B,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    bigraphUpperProd_eq_prod_connectedComponent G A B lam mu]
  simp_rw [← Finset.prod_mul_distrib]

/-- The Sah lower-bound product factors multiplicatively over connected components. -/
theorem sahLowerProd_eq_prod_connectedComponent [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C] (lam : ℝ) :
    sahLowerProd G lam = ∏ C : G.ConnectedComponent, sahLowerProd C.toSimpleGraph lam := by
  rw [sahLowerProd_def]; simp_rw [sahLowerProd_def]
  trans ∏ p : Σ C : G.ConnectedComponent, C,
      (((Nat.card (G.neighborSet p.2.1) : ℝ) + 1) * lam + 1) ^
        (1 / ((Nat.card (G.neighborSet p.2.1) : ℝ) + 1))
  · exact Fintype.prod_equiv G.verticesEquivSigmaConnectedComponent _ _ fun _ ↦ rfl
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun C _ ↦ Finset.prod_congr rfl fun x _ ↦ by
    rw [natCard_neighborSet_toSimpleGraph C x]

end ComponentFactorizations

/-! ### 2. Vertex-Deletion Recurrences -/

section VertexDeletionRecurrences

variable {V : Type*}

/-- Vertex-deletion recurrence for real evaluations of the independence polynomial. -/
theorem aeval_independencePolynomial_eq_deleteVertex_add_mul_deleteClosedNeighborhood
    [Fintype V] (G : SimpleGraph V) (w : V) [Fintype {x : V // x ≠ w}]
    [Fintype {x : V // x ∉ G.closedNeighborSet w}] (lam : ℝ) :
    Polynomial.aeval lam G.independencePolynomial =
      Polynomial.aeval lam (G.deleteVertex w).independencePolynomial +
        lam * Polynomial.aeval lam (G.deleteClosedNeighborhood w).independencePolynomial := by
  rw [independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighborhood G w,
    map_add, map_mul, Polynomial.aeval_X]

/-- Vertex-deletion recurrence for the Merrifield–Simmons index. -/
theorem merrifieldSimmonsIndex_eq_deleteVertex_add_deleteClosedNeighborhood
    [Fintype V] (G : SimpleGraph V) (w : V) [Fintype {x : V // x ≠ w}]
    [Fintype {x : V // x ∉ G.closedNeighborSet w}] :
    G.merrifieldSimmonsIndex =
      (G.deleteVertex w).merrifieldSimmonsIndex +
        (G.deleteClosedNeighborhood w).merrifieldSimmonsIndex := by
  have h := aeval_independencePolynomial_eq_deleteVertex_add_mul_deleteClosedNeighborhood G w 1
  simp only [aeval_one_independencePolynomial, one_mul] at h; exact_mod_cast h

/-- A bipartition of `G` induces a bipartition of `G.deleteVertex w`. -/
lemma isBipartiteWith_deleteVertex {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (w : V) :
    (G.deleteVertex w).IsBipartiteWith (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) where
  disjoint := Set.disjoint_left.mpr fun _ hxA hxB ↦ Set.disjoint_left.mp hbip.disjoint hxA hxB
  mem_of_adj _ _ hadj := hbip.mem_of_adj ((G.deleteVertex_adj w _ _).mp hadj)

/-- A bipartition of `G` induces a bipartition of `G.deleteClosedNeighborhood w`. -/
lemma isBipartiteWith_deleteClosedNeighborhood {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (w : V) :
    (G.deleteClosedNeighborhood w).IsBipartiteWith (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) where
  disjoint := Set.disjoint_left.mpr fun _ hxA hxB ↦ Set.disjoint_left.mp hbip.disjoint hxA hxB
  mem_of_adj _ _ hadj := hbip.mem_of_adj ((G.deleteClosedNeighborhood_adj w _ _).mp hadj)

/-- Vertex-deletion recurrence for the biweighted independent-set partition function when `w ∈ A`.
-/
theorem biweightedIndepSum_eq_deleteVertex_add_mul_deleteClosedNeighborhood
    [Fintype V] (G : SimpleGraph V) (w : V) [Fintype {x : V // x ≠ w}]
    [Fintype {x : V // x ∉ G.closedNeighborSet w}] {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hw : w ∈ A) (lam mu : ℝ) :
    biweightedIndepSum G A B lam mu =
      biweightedIndepSum (G.deleteVertex w) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu +
        lam * biweightedIndepSum (G.deleteClosedNeighborhood w)
          (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu := by
  classical
  have hwB : w ∉ B := Set.disjoint_left.mp hbip.disjoint hw
  simp_rw [biweightedIndepSum_def, indepFinsets_eq_filter_powerset]
  rw [← Finset.sum_filter_add_sum_filter_not G.indepFinsets (fun I ↦ w ∉ I), Finset.mul_sum]
  let fNe : {x : V // x ≠ w} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let fCl : {x : V // x ∉ G.closedNeighborSet w} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  congr 1
  · refine (Finset.sum_bij (fun J _ ↦ J.map fNe) ?_ ?_ ?_ ?_).symm
    · intro J hJ
      refine Finset.mem_filter.mpr ⟨(G.mem_indepFinsets _).mpr fun a ha b hb hab hadj ↦ ?_,
        by simp [fNe]⟩
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, fNe] at ha hb
      rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
      exact (G.deleteVertex w).mem_indepFinsets J |>.mp hJ ha' hb'
        (fun h ↦ hab (congrArg Subtype.val h)) hadj
    · exact fun _ _ _ _ h ↦ Finset.map_injective fNe h
    · intro I hI; rcases Finset.mem_filter.mp hI with ⟨hI, hwI⟩
      refine ⟨I.preimage fNe fNe.injective.injOn, (G.deleteVertex w).mem_indepFinsets _ |>.mpr ?_,
        ?_⟩
      · intro x hx y hy hxy hadj; simp only [Finset.mem_coe, Finset.mem_preimage, fNe] at hx hy
        exact (G.mem_indepFinsets I).mp hI hx hy (fun h ↦ hxy (Subtype.ext h)) hadj
      · ext x; simp only [Finset.mem_map, Finset.mem_preimage, fNe, Function.Embedding.coeFn_mk,
          Subtype.exists]
        exact ⟨fun ⟨_, _, hx, rfl⟩ ↦ hx, fun hx ↦ ⟨x, fun h ↦ hwI (h ▸ hx), hx, rfl⟩⟩
    · intro J _
      have hc : ∀ S : Set V,
          ((J.map fNe).filter (· ∈ S)).card = (J.filter (· ∈ Subtype.val ⁻¹' S)).card :=
        fun S ↦ by rw [← Finset.card_map fNe]; congr 1; ext x; simp [fNe]
      rw [hc A, hc B]
  · refine (Finset.sum_bij (fun K _ ↦ insert w (K.map fCl)) ?_ ?_ ?_ ?_).symm
    · intro K hK
      refine Finset.mem_filter.mpr ⟨(G.mem_indepFinsets _).mpr fun a ha b hb hab hadj ↦ ?_,
        by simp⟩
      simp only [Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe, fCl] at ha hb
      rcases ha with haw | ⟨a', ha', rfl⟩ <;> rcases hb with hbw | ⟨b', hb', rfl⟩
      · exact hab (haw.trans hbw.symm)
      · exact b'.2 ((G.mem_closedNeighborSet w b'.1).mpr (Or.inr (haw ▸ hadj)))
      · exact a'.2 ((G.mem_closedNeighborSet w a'.1).mpr (Or.inr (hbw ▸ hadj.symm)))
      · exact (G.deleteClosedNeighborhood w).mem_indepFinsets K |>.mp hK ha' hb'
          (fun h ↦ hab (congrArg Subtype.val h)) hadj
    · intro K₁ _ K₂ _ heq
      have hsub : ∀ K : Finset {x : V // x ∉ G.closedNeighborSet w},
          (insert w (K.map fCl)).preimage fCl fCl.injective.injOn = K := fun K ↦ by
        ext x; simp only [Finset.mem_preimage, Finset.mem_insert, Finset.mem_map, fCl,
          Function.Embedding.coeFn_mk]
        refine ⟨?_, fun hx ↦ Or.inr ⟨x, hx, rfl⟩⟩
        rintro (hx | ⟨y, hy, hyx⟩)
        · exact False.elim (x.2 ((G.mem_closedNeighborSet w x.1).mpr (Or.inl hx)))
        · exact (Subtype.ext hyx) ▸ hy
      rw [← hsub K₁, ← hsub K₂, heq]
    · intro I hI; rcases Finset.mem_filter.mp hI with ⟨hI, hwI⟩
      have hwI' : w ∈ I := not_not.mp hwI
      refine ⟨I.preimage fCl fCl.injective.injOn,
        (G.deleteClosedNeighborhood w).mem_indepFinsets _ |>.mpr ?_, ?_⟩
      · intro x hx y hy hxy hadj; simp only [Finset.mem_coe, Finset.mem_preimage, fCl] at hx hy
        exact (G.mem_indepFinsets I).mp hI hx hy (fun h ↦ hxy (Subtype.ext h)) hadj
      · ext x; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, fCl,
          Function.Embedding.coeFn_mk, Subtype.exists, mem_closedNeighborSet, not_or]
        refine ⟨fun h ↦ h.elim (fun h ↦ h ▸ hwI') fun ⟨_, _, hx, heq⟩ ↦ heq ▸ hx, fun hx ↦ ?_⟩
        by_cases hxw : x = w
        · exact Or.inl hxw
        · exact Or.inr ⟨x, ⟨hxw, fun hadj ↦
            (G.mem_indepFinsets I).mp hI hwI' hx (Ne.symm hxw) hadj⟩, hx, rfl⟩
    · intro K _
      have hwA : w ∉ (K.filter (· ∈ Subtype.val ⁻¹' A)).map fCl := by
        simp only [Finset.mem_map, fCl, Function.Embedding.coeFn_mk, not_exists, not_and]
        exact fun x _ hx ↦ x.2 (by rw [show x.1 = w from hx]; exact G.self_mem_closedNeighborSet w)
      have hA_set : (insert w (K.map fCl)).filter (· ∈ A) =
          insert w ((K.filter (· ∈ Subtype.val ⁻¹' A)).map fCl) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_map, fCl,
          Function.Embedding.coeFn_mk, Set.mem_preimage]
        refine ⟨fun ⟨hx, hxA⟩ ↦ ?_, fun hx ↦ ?_⟩
        · rcases hx with rfl | ⟨a, ha, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨a, ⟨ha, hxA⟩, rfl⟩
        · rcases hx with rfl | ⟨a, ⟨ha, haA⟩, rfl⟩
          · exact ⟨Or.inl rfl, hw⟩
          · exact ⟨Or.inr ⟨a, ha, rfl⟩, haA⟩
      have hB_set : (insert w (K.map fCl)).filter (· ∈ B) =
          (K.filter (· ∈ Subtype.val ⁻¹' B)).map fCl := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_map, fCl,
          Function.Embedding.coeFn_mk, Set.mem_preimage]
        refine ⟨fun ⟨hx, hxB⟩ ↦ ?_, fun ⟨a, ⟨ha, haB⟩, hax⟩ ↦ ⟨Or.inr ⟨a, ha, hax⟩, hax ▸ haB⟩⟩
        rcases hx with rfl | ⟨a, ha, rfl⟩
        · exact False.elim (hwB hxB)
        · exact ⟨a, ⟨ha, hxB⟩, rfl⟩
      rw [hA_set, hB_set, Finset.card_insert_of_notMem hwA, Finset.card_map, Finset.card_map,
        pow_succ']; ring

end VertexDeletionRecurrences

/-! ### 3. General-Graph Deletion Degree Relations -/

section DeletionDegrees

variable {V : Type*}

private lemma image_neighborSet_deleteVertex (G : SimpleGraph V) (w : V)
    (u : {x : V // x ≠ w}) :
    Subtype.val '' (G.deleteVertex w).neighborSet u = G.neighborSet u.1 \ {w} := by
  ext y; simp only [Set.mem_image, mem_neighborSet, deleteVertex_adj, Subtype.exists,
    exists_and_right, exists_eq_right, Set.mem_sdiff, Set.mem_singleton_iff]; tauto

/-- Deleting `w` decreases the degree of neighbors of `w` by `1` and preserves all other degrees.
-/
theorem deleteVertex_neighborSet_card (G : SimpleGraph V) (w : V)
    (u : {x : V // x ≠ w}) [Decidable (G.Adj w u.1)] :
    Nat.card ((G.deleteVertex w).neighborSet u) =
      if G.Adj w u.1 then Nat.card (G.neighborSet u.1) - 1
      else Nat.card (G.neighborSet u.1) := by
  change Set.ncard ((G.deleteVertex w).neighborSet u) = _
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, image_neighborSet_deleteVertex]
  change Set.ncard (G.neighborSet u.1 \ {w}) =
    if G.Adj w u.1 then Set.ncard (G.neighborSet u.1) - 1 else Set.ncard (G.neighborSet u.1)
  split_ifs with hadj
  · exact Set.ncard_sdiff_singleton_of_mem (G.adj_comm w u.1 |>.mp hadj)
  · rw [Set.sdiff_singleton_eq_self fun h ↦ hadj (G.adj_comm u.1 w |>.mp h)]

private lemma image_neighborSet_deleteClosedNeighborhood (G : SimpleGraph V) (w : V)
    (u : {x : V // x ∉ G.closedNeighborSet w}) :
    Subtype.val '' (G.deleteClosedNeighborhood w).neighborSet u =
      G.neighborSet u.1 \ G.neighborSet w := by
  ext y; simp only [Set.mem_image, mem_neighborSet, deleteClosedNeighborhood_adj, Subtype.exists,
    exists_and_right, exists_eq_right, Set.mem_sdiff]
  refine ⟨fun ⟨hy, hadj⟩ ↦ ⟨hadj, fun hwy ↦ hy ((G.mem_closedNeighborSet w y).mpr (Or.inr hwy))⟩,
    fun ⟨hadj, hwy⟩ ↦ ⟨fun hcl ↦ ?_, hadj⟩⟩
  rcases (G.mem_closedNeighborSet w y).mp hcl with hyw | hwy'
  · exact u.2 ((G.mem_closedNeighborSet w u.1).mpr (Or.inr (hyw ▸ hadj.symm)))
  · exact hwy hwy'

/-- Deleting `N[w]` never increases the degree of any surviving vertex. -/
theorem deleteClosedNeighborhood_neighborSet_card_le [Finite V] (G : SimpleGraph V) (w : V)
    (u : {x : V // x ∉ G.closedNeighborSet w}) :
    Nat.card ((G.deleteClosedNeighborhood w).neighborSet u) ≤ Nat.card (G.neighborSet u.1) := by
  change Set.ncard ((G.deleteClosedNeighborhood w).neighborSet u) ≤ Set.ncard (G.neighborSet u.1)
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
    image_neighborSet_deleteClosedNeighborhood]
  exact Set.ncard_le_ncard Set.sdiff_subset (G.neighborSet u.1).toFinite

/-- Deleting `N[w]` strictly drops the degree of `u` iff `u` shares a neighbor with `w`. -/
theorem deleteClosedNeighborhood_neighborSet_card_lt_iff [Finite V] (G : SimpleGraph V) (w : V)
    (u : {x : V // x ∉ G.closedNeighborSet w}) :
    Nat.card ((G.deleteClosedNeighborhood w).neighborSet u) < Nat.card (G.neighborSet u.1) ↔
      ∃ y : V, G.Adj u.1 y ∧ G.Adj w y := by
  change Set.ncard ((G.deleteClosedNeighborhood w).neighborSet u) <
      Set.ncard (G.neighborSet u.1) ↔ _
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
    image_neighborSet_deleteClosedNeighborhood]
  constructor
  · intro hlt; by_contra hnot
    have heq : G.neighborSet u.1 \ G.neighborSet w = G.neighborSet u.1 := by
      ext y; simp only [Set.mem_sdiff, mem_neighborSet, and_iff_left_iff_imp]
      exact fun huy hwy ↦ hnot ⟨y, huy, hwy⟩
    exact lt_irrefl _ (heq ▸ hlt)
  · rintro ⟨y, huy, hwy⟩
    refine Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun hsub ↦ ?_⟩ (G.neighborSet u.1).toFinite
    exact (hsub huy).2 hwy

end DeletionDegrees

/-! ### 4. Connected-Bipartite BFS Distance Layers -/

section BipartiteBFSLayers

variable {V : Type*}

/-- Distance layer $V_k = \{u \in V \mid \mathrm{dist}(w, u) = k\}$ from root `w`. -/
noncomputable def distLayer [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun u ↦ G.dist w u = k

lemma distLayer_def [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) :
    distLayer G w k = by classical exact Finset.univ.filter fun u ↦ G.dist w u = k := by rfl

@[simp]
lemma mem_distLayer [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) (u : V) :
    u ∈ distLayer G w k ↔ G.dist w u = k := by classical simp [distLayer_def]

lemma mem_distLayer_one_iff [Fintype V] (G : SimpleGraph V) (w v : V) :
    v ∈ distLayer G w 1 ↔ G.Adj w v := by
  rw [mem_distLayer, SimpleGraph.dist_eq_one_iff_adj]

/-- Forward degree $d_u^+$: number of neighbors `z` of `u` with `G.dist w z = G.dist w u + 1`. -/
noncomputable def fwdDegree [Fintype V] (G : SimpleGraph V) (w u : V) : ℕ := by
  classical exact (Finset.univ.filter fun z ↦ G.Adj u z ∧ G.dist w z = G.dist w u + 1).card

lemma fwdDegree_def [Fintype V] (G : SimpleGraph V) (w u : V) :
    fwdDegree G w u = by
      classical
      exact (Finset.univ.filter fun z ↦ G.Adj u z ∧ G.dist w z = G.dist w u + 1).card := by rfl

/-- Backward degree $d_u^-$: number of neighbors `v` of `u` with `G.dist w v + 1 = G.dist w u`. -/
noncomputable def bwdDegree [Fintype V] (G : SimpleGraph V) (w u : V) : ℕ := by
  classical exact (Finset.univ.filter fun v ↦ G.Adj u v ∧ G.dist w v + 1 = G.dist w u).card

lemma bwdDegree_def [Fintype V] (G : SimpleGraph V) (w u : V) :
    bwdDegree G w u = by
      classical
      exact (Finset.univ.filter fun v ↦ G.Adj u v ∧ G.dist w v + 1 = G.dist w u).card := by rfl

private lemma walk_parity_mem_parts {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) :
    ∀ {x y : V} (p : G.Walk x y),
      (x ∈ A → (p.length % 2 = 0 → y ∈ A) ∧ (p.length % 2 = 1 → y ∈ B)) ∧
      (x ∈ B → (p.length % 2 = 0 → y ∈ B) ∧ (p.length % 2 = 1 → y ∈ A)) := by
  intro x y p; induction p with
  | nil => exact ⟨fun hx ↦ ⟨fun _ ↦ hx, by simp⟩, fun hx ↦ ⟨fun _ ↦ hx, by simp⟩⟩
  | @cons x z y hadj q ih =>
    refine ⟨fun hxA ↦ ?_, fun hxB ↦ ?_⟩
    · have hq := ih.2 (hbip.mem_of_mem_adj hxA hadj); rw [Walk.length_cons]
      exact ⟨fun h0 ↦ hq.2 (by omega), fun h1 ↦ hq.1 (by omega)⟩
    · have hq := ih.1 (hbip.mem_of_mem_adj' hxB hadj.symm); rw [Walk.length_cons]
      exact ⟨fun h0 ↦ hq.2 (by omega), fun h1 ↦ hq.1 (by omega)⟩

/-- In a connected bipartite graph with `w ∈ A`, distance from `w` is even iff `u ∈ A`. -/
theorem dist_mod_two_eq_zero_iff {G : SimpleGraph V} (hconn : G.Connected) {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A) (u : V) :
    G.dist w u % 2 = 0 ↔ u ∈ A := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w u
  have hwp := (walk_parity_mem_parts hbip p).1 hw; rw [← hp]
  exact ⟨hwp.1, fun huA ↦ by_contra fun _ ↦
    Set.disjoint_left.mp hbip.disjoint huA (hwp.2 (by omega))⟩

/-- In a connected bipartite graph with `w ∈ A`, distance from `w` is odd iff `u ∈ B`. -/
theorem dist_mod_two_eq_one_iff {G : SimpleGraph V} (hconn : G.Connected) {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A) (u : V) :
    G.dist w u % 2 = 1 ↔ u ∈ B := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w u
  have hwp := (walk_parity_mem_parts hbip p).1 hw; rw [← hp]
  exact ⟨hwp.2, fun huB ↦ by_contra fun _ ↦
    Set.disjoint_left.mp hbip.disjoint (hwp.1 (by omega)) huB⟩

/-- In a connected bipartite graph with `w ∈ A`, every vertex lies in `A` or `B`. -/
lemma mem_or_mem_of_connected_isBipartiteWith {G : SimpleGraph V} (hconn : G.Connected)
    {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A) (u : V) :
    u ∈ A ∨ u ∈ B := by
  rcases Nat.mod_two_eq_zero_or_one (G.dist w u) with h0 | h1
  · exact Or.inl ((dist_mod_two_eq_zero_iff hconn hbip hw u).mp h0)
  · exact Or.inr ((dist_mod_two_eq_one_iff hconn hbip hw u).mp h1)

/-- Adjacent vertices in a connected bipartite graph differ in distance from `w` by exactly `1`. -/
theorem dist_adj_eq_succ_or {G : SimpleGraph V} (hconn : G.Connected) {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {w u v : V} (hw : w ∈ A) (hadj : G.Adj u v) :
    G.dist w v = G.dist w u + 1 ∨ G.dist w u = G.dist w v + 1 := by
  have hmod : G.dist w u % 2 ≠ G.dist w v % 2 := by
    rcases hbip.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [(dist_mod_two_eq_zero_iff hconn hbip hw u).mpr hu,
        (dist_mod_two_eq_one_iff hconn hbip hw v).mpr hv]; decide
    · rw [(dist_mod_two_eq_one_iff hconn hbip hw u).mpr hu,
        (dist_mod_two_eq_zero_iff hconn hbip hw v).mpr hv]; decide
  rcases SimpleGraph.Adj.diff_dist_adj hadj with heq | hsucc | _
  · exact False.elim (hmod (congrArg (· % 2) heq.symm))
  · exact Or.inl hsucc
  · right; omega

/-- In a connected bipartite graph,
`fwdDegree G w u + bwdDegree G w u = Nat.card (G.neighborSet u)`. -/
lemma fwdDegree_add_bwdDegree_eq_natCard_neighborSet [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A)
    (u : V) : fwdDegree G w u + bwdDegree G w u = Nat.card (G.neighborSet u) := by
  classical
  rw [fwdDegree_def, bwdDegree_def]
  have hcard : Nat.card (G.neighborSet u) = (Finset.univ.filter fun z : V ↦ G.Adj u z).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  rw [hcard, ← Finset.card_union_of_disjoint]
  · congr 1; ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hadj ↦ ?_⟩
    rcases dist_adj_eq_succ_or hconn hbip hw hadj with h1 | h2
    · exact Or.inl ⟨hadj, h1⟩
    · exact Or.inr ⟨hadj, h2.symm⟩
  · rw [Finset.disjoint_filter]; intro z _ h1 h2; omega

/-- In a connected bipartite graph, `fwdDegree G w u + bwdDegree G w u = G.degree u`. -/
theorem fwdDegree_add_bwdDegree_eq_degree [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A)
    (u : V) : fwdDegree G w u + bwdDegree G w u = G.degree u := by
  rw [fwdDegree_add_bwdDegree_eq_natCard_neighborSet hconn hbip hw u,
    Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

/-- Every vertex at distance at least `1` from `w` has at least one backward neighbor. -/
lemma one_le_bwdDegree_of_one_le_dist [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {w u : V} (hu : 1 ≤ G.dist w u) : 1 ≤ bwdDegree G w u := by
  classical
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w u
  have hp_pos : 0 < p.reverse.length := by rw [Walk.length_reverse, hp]; omega
  cases hrev : p.reverse with
  | nil => rw [hrev] at hp_pos; simp at hp_pos
  | @cons _ z _ hadj q =>
    have hq_len : q.length + 1 = G.dist w u := by
      have hlen : (Walk.cons hadj q).length = G.dist w u := by rw [← hrev, Walk.length_reverse, hp]
      simpa using hlen
    have hdist_le : G.dist w z ≤ q.length := by
      rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le q
    have htri : G.dist w u ≤ G.dist w z + 1 :=
      hconn.dist_triangle.trans_eq (by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm])
    rw [bwdDegree_def]
    exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hadj, by omega⟩⟩)

/-- Every vertex at distance `1` from `w` has unique backward neighbor `w`, so `bwdDegree = 1`. -/
lemma bwdDegree_eq_one_of_dist_eq_one [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {w v : V} (hv : G.dist w v = 1) : bwdDegree G w v = 1 := by
  classical
  rw [bwdDegree_def]
  have hset : Finset.univ.filter (fun z : V ↦ G.Adj v z ∧ G.dist w z + 1 = G.dist w v) = {w} := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hv]
    refine ⟨fun ⟨_, hz⟩ ↦ (hconn.dist_eq_zero_iff.mp (by omega)).symm, ?_⟩
    rintro rfl; exact ⟨(SimpleGraph.dist_eq_one_iff_adj.mp hv).symm, by simp⟩
  rw [hset, Finset.card_singleton]

/-- For `v ∈ V_1`, `fwdDegree G w v = Nat.card (G.neighborSet v) - 1`. -/
lemma fwdDegree_eq_natCard_neighborSet_sub_one_of_dist_eq_one [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w v : V} (hw : w ∈ A)
    (hv : G.dist w v = 1) : fwdDegree G w v = Nat.card (G.neighborSet v) - 1 := by
  have hsum := fwdDegree_add_bwdDegree_eq_natCard_neighborSet hconn hbip hw v
  rw [bwdDegree_eq_one_of_dist_eq_one hconn hv] at hsum; omega

/-- In a connected graph, `u ≠ w` iff `1 ≤ G.dist w u`. -/
lemma ne_iff_one_le_dist {G : SimpleGraph V} (hconn : G.Connected) (w u : V) :
    u ≠ w ↔ 1 ≤ G.dist w u := by simp [Nat.one_le_iff_ne_zero, hconn.dist_eq_zero_iff, eq_comm]

/-- In a connected graph, `u ∉ G.closedNeighborSet w` iff `2 ≤ G.dist w u`. -/
lemma notMem_closedNeighborSet_iff_two_le_dist {G : SimpleGraph V} (hconn : G.Connected)
    (w u : V) : u ∉ G.closedNeighborSet w ↔ 2 ≤ G.dist w u := by
  rw [mem_closedNeighborSet, not_or]
  refine ⟨fun ⟨hne, hnadj⟩ ↦ hconn.one_lt_dist_of_ne_of_not_adj (Ne.symm hne) hnadj, fun hge ↦ ?_⟩
  refine ⟨fun h ↦ by simp [h] at hge, fun hadj ↦ ?_⟩
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hge; omega

/-- In `G - w`, any vertex `v ∈ V_1` has `Nat.card ((G.deleteVertex w).neighborSet v) = d_v - 1`.
-/
lemma natCard_neighborSet_deleteVertex_of_dist_eq_one (G : SimpleGraph V) (w : V)
    (v : {x : V // x ≠ w}) (hv : G.dist w v.1 = 1) :
    Nat.card ((G.deleteVertex w).neighborSet v) = Nat.card (G.neighborSet v.1) - 1 := by
  classical
  have hadj : G.Adj w v.1 := SimpleGraph.dist_eq_one_iff_adj.mp hv
  rw [deleteVertex_neighborSet_card]; split_ifs; rfl

/-- In `G - w`, any vertex `u` with `2 ≤ G.dist w u` retains its `G`-degree. -/
lemma natCard_neighborSet_deleteVertex_of_two_le_dist (G : SimpleGraph V) (w : V)
    (u : {x : V // x ≠ w}) (hu : 2 ≤ G.dist w u.1) :
    Nat.card ((G.deleteVertex w).neighborSet u) = Nat.card (G.neighborSet u.1) := by
  classical
  have hnadj : ¬ G.Adj w u.1 := fun hadj ↦ by
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hu; omega
  rw [deleteVertex_neighborSet_card]; split_ifs; rfl

/-- Degree version of `natCard_neighborSet_deleteVertex_of_dist_eq_one`. -/
lemma degree_deleteVertex_of_dist_eq_one (G : SimpleGraph V) [G.LocallyFinite]
    (w : V) [(G.deleteVertex w).LocallyFinite] (v : {x : V // x ≠ w}) (hv : G.dist w v.1 = 1) :
    (G.deleteVertex w).degree v = G.degree v.1 - 1 := by
  rw [← (G.deleteVertex w).card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    natCard_neighborSet_deleteVertex_of_dist_eq_one G w v hv, Nat.card_eq_fintype_card,
    G.card_neighborSet_eq_degree]

/-- Degree version of `natCard_neighborSet_deleteVertex_of_two_le_dist`. -/
lemma degree_deleteVertex_of_two_le_dist (G : SimpleGraph V) [G.LocallyFinite]
    (w : V) [(G.deleteVertex w).LocallyFinite] (u : {x : V // x ≠ w})
    (hu : 2 ≤ G.dist w u.1) : (G.deleteVertex w).degree u = G.degree u.1 := by
  rw [← (G.deleteVertex w).card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    natCard_neighborSet_deleteVertex_of_two_le_dist G w u hu, Nat.card_eq_fintype_card,
    G.card_neighborSet_eq_degree]

/-- In `G - w - N(w)`, any vertex `u ∈ V_2` has `Nat.card` degree equal to `fwdDegree G w u.1`. -/
lemma natCard_neighborSet_deleteClosedNeighborhood_of_dist_eq_two [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B)
    {w : V} (hw : w ∈ A) (u : {x : V // x ∉ G.closedNeighborSet w}) (hu : G.dist w u.1 = 2) :
    Nat.card ((G.deleteClosedNeighborhood w).neighborSet u) = fwdDegree G w u.1 := by
  classical
  rw [fwdDegree_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborSet,
      deleteClosedNeighborhood_adj] at hx ⊢
    refine ⟨hx, ?_⟩
    rcases dist_adj_eq_succ_or hconn hbip hw hx with h1 | h2
    · exact h1
    · have hle : 2 ≤ G.dist w x.1 := (notMem_closedNeighborSet_iff_two_le_dist hconn w x.1).mp x.2
      omega
  · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact ⟨⟨z, (notMem_closedNeighborSet_iff_two_le_dist hconn w z).mpr (by omega)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩, rfl⟩

/-- In `G - w - N(w)`, any vertex `u` with `3 ≤ G.dist w u` retains its `G`-degree. -/
lemma natCard_neighborSet_deleteClosedNeighborhood_of_three_le_dist {G : SimpleGraph V}
    (hconn : G.Connected) (w : V) (u : {x : V // x ∉ G.closedNeighborSet w})
    (hu : 3 ≤ G.dist w u.1) :
    Nat.card ((G.deleteClosedNeighborhood w).neighborSet u) = Nat.card (G.neighborSet u.1) := by
  have h1 : ∀ z : V, G.Adj u.1 z → z ∉ G.closedNeighborSet w := fun z hadj ↦ by
    rw [notMem_closedNeighborSet_iff_two_le_dist hconn]
    have htri : G.dist w u.1 ≤ G.dist w z + G.dist z u.1 := hconn.dist_triangle
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm] at htri; omega
  exact Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, hx⟩, invFun := fun ⟨z, hz⟩ ↦ ⟨⟨z, h1 z hz⟩, hz⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Degree version of `natCard_neighborSet_deleteClosedNeighborhood_of_dist_eq_two`. -/
lemma degree_deleteClosedNeighborhood_of_dist_eq_two [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A)
    [(G.deleteClosedNeighborhood w).LocallyFinite]
    (u : {x : V // x ∉ G.closedNeighborSet w}) (hu : G.dist w u.1 = 2) :
    (G.deleteClosedNeighborhood w).degree u = fwdDegree G w u.1 := by
  rw [← (G.deleteClosedNeighborhood w).card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    natCard_neighborSet_deleteClosedNeighborhood_of_dist_eq_two hconn hbip hw u hu]

/-- Degree version of `natCard_neighborSet_deleteClosedNeighborhood_of_three_le_dist`. -/
lemma degree_deleteClosedNeighborhood_of_three_le_dist {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (w : V) [(G.deleteClosedNeighborhood w).LocallyFinite]
    (u : {x : V // x ∉ G.closedNeighborSet w}) (hu : 3 ≤ G.dist w u.1) :
    (G.deleteClosedNeighborhood w).degree u = G.degree u.1 := by
  rw [← (G.deleteClosedNeighborhood w).card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    natCard_neighborSet_deleteClosedNeighborhood_of_three_le_dist hconn w u hu,
    Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

/-- Subset $I_k = \{u \in V_k \mid d_u^+ = 0\}$. -/
noncomputable def layerDeadVertices [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) :
    Finset V := (distLayer G w k).filter fun u ↦ fwdDegree G w u = 0

lemma layerDeadVertices_def [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) :
    layerDeadVertices G w k = (distLayer G w k).filter fun u ↦ fwdDegree G w u = 0 := by rfl

@[simp]
lemma mem_layerDeadVertices [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) (u : V) :
    u ∈ layerDeadVertices G w k ↔ G.dist w u = k ∧ fwdDegree G w u = 0 := by
  simp [layerDeadVertices_def]

lemma layerDeadVertices_one_eq_filter_degree [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A) :
    layerDeadVertices G w 1 = (distLayer G w 1).filter fun v ↦ G.degree v = 1 := by
  ext v; simp only [mem_layerDeadVertices, Finset.mem_filter, mem_distLayer]
  refine and_congr_right fun hv ↦ ?_
  have hsum := fwdDegree_add_bwdDegree_eq_degree hconn hbip hw v
  rw [bwdDegree_eq_one_of_dist_eq_one hconn hv] at hsum; omega

/-- On a connected graph with at least two vertices, `isolatedCountIn G S = 0`. -/
lemma isolatedCountIn_eq_zero_of_connected_nontrivial [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) (S : Set V) : isolatedCountIn G S = 0 := by
  classical
  rw [isolatedCountIn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ h; obtain ⟨u, hadj⟩ := hconn.preconnected.exists_adj_of_nontrivial v
  have hmem : u ∈ G.neighborSet v := hadj; rw [h.1] at hmem; exact hmem

private lemma neighborSet_eq_empty_iff_natCard_eq_zero {U : Type*} [Finite U] (H : SimpleGraph U)
    (x : U) : H.neighborSet x = ∅ ↔ Nat.card (H.neighborSet x) = 0 := by
  classical
  let _ : Fintype (H.neighborSet x) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
  exact ⟨fun h ↦ ⟨fun y ↦ by rw [h] at y; exact y.2⟩,
    fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ h.false ⟨y, hy⟩⟩

/-- Isolated-vertex counts of `G - w` in the two bipartition parts: `0` in `A` and `|I_1|` in
`B`. -/
lemma isolatedCountIn_deleteVertex_eq [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A)
    [Fintype {x : V // x ≠ w}] :
    isolatedCountIn (G.deleteVertex w) (Subtype.val ⁻¹' A) = 0 ∧
      isolatedCountIn (G.deleteVertex w) (Subtype.val ⁻¹' B) =
        (layerDeadVertices G w 1).card := by
  classical
  have hiso : ∀ x : {x : V // x ≠ w},
      (G.deleteVertex w).neighborSet x = ∅ ↔ x.1 ∈ layerDeadVertices G w 1 := fun x ↦ by
    rw [neighborSet_eq_empty_iff_natCard_eq_zero, mem_layerDeadVertices]
    have hge1 : 1 ≤ G.dist w x.1 := (ne_iff_one_le_dist hconn w x.1).mp x.2
    rcases eq_or_lt_of_le hge1 with h1 | hgt1
    · rw [natCard_neighborSet_deleteVertex_of_dist_eq_one G w x h1.symm,
        fwdDegree_eq_natCard_neighborSet_sub_one_of_dist_eq_one hconn hbip hw h1.symm]
      exact ⟨fun h ↦ ⟨h1.symm, h⟩, fun h ↦ h.2⟩
    · rw [natCard_neighborSet_deleteVertex_of_two_le_dist G w x hgt1]
      have hsum := fwdDegree_add_bwdDegree_eq_natCard_neighborSet hconn hbip hw x.1
      have hb : 1 ≤ bwdDegree G w x.1 := one_le_bwdDegree_of_one_le_dist hconn (by omega)
      exact ⟨fun _ ↦ False.elim (by omega), fun _ ↦ False.elim (by omega)⟩
  refine ⟨?_, ?_⟩
  · rw [isolatedCountIn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx; have hx1 := ((mem_layerDeadVertices _ _ _ _).mp ((hiso x).mp hx.1)).1
    exact Set.disjoint_left.mp hbip.disjoint hx.2
      ((dist_mod_two_eq_one_iff hconn hbip hw x.1).mp (by omega))
  · rw [isolatedCountIn_def]
    refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ (hiso x).mp (Finset.mem_filter.mp hx).2.1)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun v hv ↦ ?_
    have hv1 := (mem_layerDeadVertices _ _ _ _).mp hv |>.1
    have hvne : v ≠ w := (ne_iff_one_le_dist hconn w v).mpr (by omega)
    exact ⟨⟨v, hvne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiso ⟨v, hvne⟩).mpr hv,
      (dist_mod_two_eq_one_iff hconn hbip hw v).mp (by omega)⟩, rfl⟩

/-- Total isolated vertex count of `G - w` equals `|(distLayer G w 1).filter (degree = 1)|`. -/
theorem isolatedCount_deleteVertex [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A)
    [Fintype {x : V // x ≠ w}] :
    isolatedCount (G.deleteVertex w) = ((distLayer G w 1).filter fun v ↦ G.degree v = 1).card := by
  have hcov : A ∪ B = Set.univ := by
    ext u; simpa [Set.mem_union] using mem_or_mem_of_connected_isBipartiteWith hconn hbip hw u
  have heq := isolatedCountIn_deleteVertex_eq hconn hbip hw
  rw [← isolatedCountIn_add_isolatedCountIn (G.deleteVertex w)
      (isBipartiteWith_deleteVertex hbip w).disjoint (preimage_val_union_eq_univ hcov _),
    heq.1, heq.2, zero_add, layerDeadVertices_one_eq_filter_degree hconn hbip hw]

/-- Isolated-vertex counts of `G - w - N(w)` in the two bipartition parts: `|I_2|` in `A` and
`0` in `B`. -/
lemma isolatedCountIn_deleteClosedNeighborhood_eq [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A)
    [Fintype {x : V // x ∉ G.closedNeighborSet w}] :
    isolatedCountIn (G.deleteClosedNeighborhood w) (Subtype.val ⁻¹' A) =
        (layerDeadVertices G w 2).card ∧
      isolatedCountIn (G.deleteClosedNeighborhood w) (Subtype.val ⁻¹' B) = 0 := by
  classical
  have hiso : ∀ x : {x : V // x ∉ G.closedNeighborSet w},
      (G.deleteClosedNeighborhood w).neighborSet x = ∅ ↔ x.1 ∈ layerDeadVertices G w 2 := fun x ↦ by
    rw [neighborSet_eq_empty_iff_natCard_eq_zero, mem_layerDeadVertices]
    have hge2 : 2 ≤ G.dist w x.1 := (notMem_closedNeighborSet_iff_two_le_dist hconn w x.1).mp x.2
    rcases eq_or_lt_of_le hge2 with h2 | hgt2
    · rw [natCard_neighborSet_deleteClosedNeighborhood_of_dist_eq_two hconn hbip hw x h2.symm]
      exact ⟨fun h ↦ ⟨h2.symm, h⟩, fun h ↦ h.2⟩
    · rw [natCard_neighborSet_deleteClosedNeighborhood_of_three_le_dist hconn w x hgt2]
      have hsum := fwdDegree_add_bwdDegree_eq_natCard_neighborSet hconn hbip hw x.1
      have hb : 1 ≤ bwdDegree G w x.1 := one_le_bwdDegree_of_one_le_dist hconn (by omega)
      exact ⟨fun _ ↦ False.elim (by omega), fun _ ↦ False.elim (by omega)⟩
  refine ⟨?_, ?_⟩
  · rw [isolatedCountIn_def]
    refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ (hiso x).mp (Finset.mem_filter.mp hx).2.1)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun u hu ↦ ?_
    have hu2 := (mem_layerDeadVertices _ _ _ _).mp hu |>.1
    have hucl : u ∉ G.closedNeighborSet w :=
      (notMem_closedNeighborSet_iff_two_le_dist hconn w u).mpr (by omega)
    exact ⟨⟨u, hucl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiso ⟨u, hucl⟩).mpr hu,
      (dist_mod_two_eq_zero_iff hconn hbip hw u).mp (by omega)⟩, rfl⟩
  · rw [isolatedCountIn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx; have hx2 := ((mem_layerDeadVertices _ _ _ _).mp ((hiso x).mp hx.1)).1
    exact Set.disjoint_left.mp hbip.disjoint
      ((dist_mod_two_eq_zero_iff hconn hbip hw x.1).mp (by omega)) hx.2

/-- Total isolated vertex count of `G - w - N(w)` equals `|I_2|`. -/
theorem isolatedCount_deleteClosedNeighborhood [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A)
    [Fintype {x : V // x ∉ G.closedNeighborSet w}] :
    isolatedCount (G.deleteClosedNeighborhood w) = (layerDeadVertices G w 2).card := by
  have hcov : A ∪ B = Set.univ := by
    ext u; simpa [Set.mem_union] using mem_or_mem_of_connected_isBipartiteWith hconn hbip hw u
  have heq := isolatedCountIn_deleteClosedNeighborhood_eq hconn hbip hw
  rw [← isolatedCountIn_add_isolatedCountIn (G.deleteClosedNeighborhood w)
      (isBipartiteWith_deleteClosedNeighborhood hbip w).disjoint
      (preimage_val_union_eq_univ hcov _),
    heq.1, heq.2, add_zero]

/-- Minimum distance from root `w` across the two endpoints of an edge `e : Sym2 V`. -/
noncomputable def edgeMinDist (G : SimpleGraph V) (w : V) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v ↦ min (G.dist w u) (G.dist w v), fun _ _ ↦ min_comm _ _⟩

lemma edgeMinDist_def (G : SimpleGraph V) (w : V) :
    edgeMinDist G w =
      Sym2.lift ⟨fun u v ↦ min (G.dist w u) (G.dist w v), fun _ _ ↦ min_comm _ _⟩ := by rfl

@[simp]
lemma edgeMinDist_mk (G : SimpleGraph V) (w u v : V) :
    edgeMinDist G w s(u, v) = min (G.dist w u) (G.dist w v) := by rfl

/-- Edge layer $E_k$ consisting of edges between $V_{k-1}$ and $V_k$. -/
noncomputable def layerEdgeFinset [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) :
    Finset (Sym2 V) := by classical exact G.edgeFinset.filter fun e ↦ edgeMinDist G w e + 1 = k

lemma layerEdgeFinset_def [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) :
    layerEdgeFinset G w k =
      by classical exact G.edgeFinset.filter fun e ↦ edgeMinDist G w e + 1 = k := by rfl

@[simp]
lemma mem_layerEdgeFinset [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) (e : Sym2 V) :
    e ∈ layerEdgeFinset G w k ↔ e ∈ G.edgeSet ∧ edgeMinDist G w e + 1 = k := by
  classical simp [layerEdgeFinset_def]

/-- Tail edge set $E_{\ge k}$ consisting of edges with `k ≤ edgeMinDist + 1`. -/
noncomputable def tailEdgeFinset [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) :
    Finset (Sym2 V) := by classical exact G.edgeFinset.filter fun e ↦ k ≤ edgeMinDist G w e + 1

lemma tailEdgeFinset_def [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) :
    tailEdgeFinset G w k =
      by classical exact G.edgeFinset.filter fun e ↦ k ≤ edgeMinDist G w e + 1 := by rfl

@[simp]
lemma mem_tailEdgeFinset [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) (e : Sym2 V) :
    e ∈ tailEdgeFinset G w k ↔ e ∈ G.edgeSet ∧ k ≤ edgeMinDist G w e + 1 := by
  classical simp [tailEdgeFinset_def]

/-- Directed pairs `(u, v)` with `u ∈ V_j`, `v ∈ V_k`, and `G.Adj u v`. -/
noncomputable def layerAdjPairs [Fintype V] (G : SimpleGraph V) (w : V) (j k : ℕ) :
    Finset (V × V) := by
  classical exact (distLayer G w j ×ˢ distLayer G w k).filter fun p ↦ G.Adj p.1 p.2

lemma layerAdjPairs_def [Fintype V] (G : SimpleGraph V) (w : V) (j k : ℕ) :
    layerAdjPairs G w j k = by
      classical exact (distLayer G w j ×ˢ distLayer G w k).filter fun p ↦ G.Adj p.1 p.2 := by rfl

@[simp]
lemma mem_layerAdjPairs [Fintype V] (G : SimpleGraph V) (w : V) (j k : ℕ) (p : V × V) :
    p ∈ layerAdjPairs G w j k ↔ G.dist w p.1 = j ∧ G.dist w p.2 = k ∧ G.Adj p.1 p.2 := by
  classical simp [layerAdjPairs_def, and_assoc]

/-- Undirected edge weight appearing in `bigraphUpperProd`. -/
noncomputable def bigraphEdgeWeight (G : SimpleGraph V) (A B : Set V)
    (lam mu : ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ bigraphPairFactor A B lam mu
      (Nat.card (G.neighborSet u)) (Nat.card (G.neighborSet v)) u v,
    fun u v ↦ bigraphPairFactor_symm A B lam mu _ _ u v⟩

lemma bigraphEdgeWeight_def (G : SimpleGraph V) (A B : Set V) (lam mu : ℝ) :
    bigraphEdgeWeight G A B lam mu = Sym2.lift
      ⟨fun u v ↦ bigraphPairFactor A B lam mu
        (Nat.card (G.neighborSet u)) (Nat.card (G.neighborSet v)) u v,
      fun u v ↦ bigraphPairFactor_symm A B lam mu _ _ u v⟩ := by rfl

lemma bigraphEdgeWeight_pos (G : SimpleGraph V) (A B : Set V) {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (e : Sym2 V) :
    0 < bigraphEdgeWeight G A B lam mu e := by
  induction e with | h u v => exact bigraphPairFactor_pos A B hlam hmu _ _ u v

lemma bigraphUpperProd_eq_prod_edgeWeight [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (A B : Set V) (lam mu : ℝ) :
    bigraphUpperProd G A B lam mu = ∏ e ∈ G.edgeFinset, bigraphEdgeWeight G A B lam mu e := by
  classical
  rw [bigraphUpperProd_def]
  exact Finset.prod_congr (by ext e; simp) fun _ _ ↦ rfl

private lemma bigraphPairFactor_of_mem_parts {A B : Set V} (hdisj : Disjoint A B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) (du dv : ℕ) (lam mu : ℝ) :
    bigraphPairFactor A B lam mu du dv u v =
      ((1 + lam) ^ dv + (1 + mu) ^ du - 1) ^ (1 / ((du : ℝ) * (dv : ℝ))) := by
  classical
  have hnot : ¬ (v ∈ A ∧ u ∈ B) := fun h ↦ Set.disjoint_left.mp hdisj h.1 hv
  simp only [bigraphPairFactor_def, hu, hv, hnot, and_self, not_false_eq_true, ↓reduceIte]

private lemma bigraphEdgeWeight_of_mem_parts {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {u v : V} (hu : u ∈ A) (hv : v ∈ B) (lam mu : ℝ) :
    bigraphEdgeWeight G A B lam mu s(u, v) =
      ((1 + lam) ^ Nat.card (G.neighborSet v) +
        (1 + mu) ^ Nat.card (G.neighborSet u) - 1) ^
        (1 / ((Nat.card (G.neighborSet u) : ℝ) * (Nat.card (G.neighborSet v) : ℝ))) :=
  bigraphPairFactor_of_mem_parts hbip.disjoint hu hv _ _ lam mu

private lemma prod_tailEdgeFinset_split [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ)
    (f : Sym2 V → ℝ) :
    ∏ e ∈ tailEdgeFinset G w k, f e =
      (∏ e ∈ layerEdgeFinset G w k, f e) * (∏ e ∈ tailEdgeFinset G w (k + 1), f e) := by
  classical
  have hd : Disjoint (layerEdgeFinset G w k) (tailEdgeFinset G w (k + 1)) := by
    rw [Finset.disjoint_left]; intro e he₁ he₂
    rw [mem_layerEdgeFinset] at he₁; rw [mem_tailEdgeFinset] at he₂; omega
  rw [← Finset.prod_union hd]; congr 1; ext e
  simp only [Finset.mem_union, mem_layerEdgeFinset, mem_tailEdgeFinset]
  exact ⟨fun ⟨he, hle⟩ ↦ by
      rcases eq_or_lt_of_le hle with h1 | h2
      · exact Or.inl ⟨he, h1.symm⟩
      · exact Or.inr ⟨he, h2⟩,
    fun h ↦ by rcases h with ⟨he, h1⟩ | ⟨he, h2⟩ <;> exact ⟨he, by omega⟩⟩

private lemma prod_layerEdgeFinset_one [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A) (lam mu : ℝ) :
    (∏ e ∈ layerEdgeFinset G w 1, bigraphEdgeWeight G A B lam mu e) =
      ∏ v ∈ distLayer G w 1,
        ((1 + lam) ^ Nat.card (G.neighborSet v) + (1 + mu) ^ Nat.card (G.neighborSet w) - 1) ^
          (1 / ((Nat.card (G.neighborSet w) : ℝ) * (Nat.card (G.neighborSet v) : ℝ))) := by
  classical
  refine (Finset.prod_bij (fun v _ ↦ s(w, v)) ?_ ?_ ?_ ?_).symm
  · intro v hv; rw [mem_distLayer_one_iff] at hv
    exact (mem_layerEdgeFinset G w 1 _).mpr ⟨hv, by simp [SimpleGraph.dist_eq_one_iff_adj.mpr hv]⟩
  · intro a₁ ha₁ a₂ _ heq; rw [mem_distLayer] at ha₁; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨_, h'⟩
    · exact h
    · exfalso; rw [← h'] at ha₁; simp at ha₁
  · intro e he; rw [mem_layerEdgeFinset] at he; induction e with | h u v =>
    have hadj : G.Adj u v := he.1
    have hmin : min (G.dist w u) (G.dist w v) = 0 := by simpa using he.2
    rcases min_eq_iff.mp hmin with ⟨hu0, _⟩ | ⟨hv0, _⟩
    · obtain rfl := hconn.dist_eq_zero_iff.mp hu0
      exact ⟨v, (mem_distLayer_one_iff G w v).mpr hadj, rfl⟩
    · obtain rfl := hconn.dist_eq_zero_iff.mp hv0
      exact ⟨u, (mem_distLayer_one_iff G w u).mpr hadj.symm, Sym2.eq_swap⟩
  · intro v hv; have hv1 : G.dist w v = 1 := (mem_distLayer G w 1 v).mp hv
    exact (bigraphEdgeWeight_of_mem_parts hbip hw
      ((dist_mod_two_eq_one_iff hconn hbip hw v).mp (by omega)) lam mu).symm

private lemma prod_layerEdgeFinset_eq_layerAdjPairs [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A)
    {m j k : ℕ} (hjk : (j = m + 1 ∧ k = m) ∨ (j = m ∧ k = m + 1)) (f : Sym2 V → ℝ) :
    (∏ e ∈ layerEdgeFinset G w (m + 1), f e) =
      ∏ p ∈ layerAdjPairs G w j k, f s(p.1, p.2) := by
  classical
  refine (Finset.prod_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro p hp; rw [mem_layerAdjPairs] at hp; rw [mem_layerEdgeFinset]
    refine ⟨hp.2.2, ?_⟩
    rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hp.1, hp.2.1]
  · intro p₁ hp₁ p₂ hp₂ heq; rw [mem_layerAdjPairs] at hp₁ hp₂; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exfalso; have := hp₁.1; rw [h1, hp₂.2.1] at this; omega
  · intro e he; rw [mem_layerEdgeFinset] at he; induction e with | h u v =>
    have hadj : G.Adj u v := he.1
    have hmin : min (G.dist w u) (G.dist w v) = m := by simpa using he.2
    rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases dist_adj_eq_succ_or hconn hbip hw hadj with h1 | h2
      · exact ⟨(v, u), (mem_layerAdjPairs G w _ _ _).mpr
          ⟨by dsimp; omega, by dsimp; omega, hadj.symm⟩, Sym2.eq_swap⟩
      · exact ⟨(u, v), (mem_layerAdjPairs G w _ _ _).mpr
          ⟨by dsimp; omega, by dsimp; omega, hadj⟩, rfl⟩
    · rcases dist_adj_eq_succ_or hconn hbip hw hadj with h1 | h2
      · exact ⟨(u, v), (mem_layerAdjPairs G w _ _ _).mpr
          ⟨by dsimp; omega, by dsimp; omega, hadj⟩, rfl⟩
      · exact ⟨(v, u), (mem_layerAdjPairs G w _ _ _).mpr
          ⟨by dsimp; omega, by dsimp; omega, hadj.symm⟩, Sym2.eq_swap⟩

/-- Layer decomposition of `bigraphUpperProd G A B lam mu` over $E_1$, $E_2$, and $E_{\ge 3}$. -/
theorem bigraphUpperProd_eq_layer_prod [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A) (lam mu : ℝ) :
    bigraphUpperProd G A B lam mu =
      (∏ v ∈ distLayer G w 1,
        ((1 + lam) ^ Nat.card (G.neighborSet v) + (1 + mu) ^ Nat.card (G.neighborSet w) - 1) ^
          (1 / ((Nat.card (G.neighborSet w) : ℝ) * (Nat.card (G.neighborSet v) : ℝ)))) *
      (∏ p ∈ layerAdjPairs G w 2 1,
        ((1 + lam) ^ Nat.card (G.neighborSet p.2) +
            (1 + mu) ^ Nat.card (G.neighborSet p.1) - 1) ^
          (1 / ((Nat.card (G.neighborSet p.1) : ℝ) *
            (Nat.card (G.neighborSet p.2) : ℝ)))) *
      (∏ e ∈ tailEdgeFinset G w 3, bigraphEdgeWeight G A B lam mu e) := by
  classical
  have hG : G.edgeFinset = tailEdgeFinset G w 1 := by ext e; simp [mem_tailEdgeFinset]
  rw [bigraphUpperProd_eq_prod_edgeWeight, hG, prod_tailEdgeFinset_split G w 1,
    prod_tailEdgeFinset_split G w 2, prod_layerEdgeFinset_one hconn hbip hw,
    prod_layerEdgeFinset_eq_layerAdjPairs hconn hbip hw (Or.inl ⟨rfl, rfl⟩), mul_assoc]
  congr 2; refine Finset.prod_congr rfl fun p hp ↦ ?_; rw [mem_layerAdjPairs] at hp
  exact bigraphEdgeWeight_of_mem_parts hbip
    ((dist_mod_two_eq_zero_iff hconn hbip hw p.1).mp (by omega))
    ((dist_mod_two_eq_one_iff hconn hbip hw p.2).mp (by omega)) lam mu

/-- Layer decomposition of `bigraphUpperWithIso G A B lam mu` when `V` is nontrivial. -/
theorem bigraphUpperWithIso_eq_layer_prod [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A)
    (lam mu : ℝ) :
    bigraphUpperWithIso G A B lam mu =
      (∏ v ∈ distLayer G w 1,
        ((1 + lam) ^ Nat.card (G.neighborSet v) + (1 + mu) ^ Nat.card (G.neighborSet w) - 1) ^
          (1 / ((Nat.card (G.neighborSet w) : ℝ) * (Nat.card (G.neighborSet v) : ℝ)))) *
      (∏ p ∈ layerAdjPairs G w 2 1,
        ((1 + lam) ^ Nat.card (G.neighborSet p.2) +
            (1 + mu) ^ Nat.card (G.neighborSet p.1) - 1) ^
          (1 / ((Nat.card (G.neighborSet p.1) : ℝ) *
            (Nat.card (G.neighborSet p.2) : ℝ)))) *
      (∏ e ∈ tailEdgeFinset G w 3, bigraphEdgeWeight G A B lam mu e) := by
  rw [bigraphUpperWithIso_def, isolatedCountIn_eq_zero_of_connected_nontrivial hconn A,
    isolatedCountIn_eq_zero_of_connected_nontrivial hconn B, pow_zero, pow_zero, mul_one,
    one_mul, bigraphUpperProd_eq_layer_prod hconn hbip hw lam mu]

/-- Splitting of $E_{\ge 3}$ into $E_3$ and $E_{\ge 4}$. -/
lemma prod_tailEdgeFinset_three_eq [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A) (lam mu : ℝ) :
    (∏ e ∈ tailEdgeFinset G w 3, bigraphEdgeWeight G A B lam mu e) =
      (∏ p ∈ layerAdjPairs G w 2 3,
        ((1 + lam) ^ Nat.card (G.neighborSet p.2) +
            (1 + mu) ^ Nat.card (G.neighborSet p.1) - 1) ^
          (1 / ((Nat.card (G.neighborSet p.1) : ℝ) *
            (Nat.card (G.neighborSet p.2) : ℝ)))) *
      (∏ e ∈ tailEdgeFinset G w 4, bigraphEdgeWeight G A B lam mu e) := by
  rw [prod_tailEdgeFinset_split G w 3,
    prod_layerEdgeFinset_eq_layerAdjPairs hconn hbip hw (Or.inr ⟨rfl, rfl⟩)]
  congr 1; refine Finset.prod_congr rfl fun p hp ↦ ?_; rw [mem_layerAdjPairs] at hp
  exact bigraphEdgeWeight_of_mem_parts hbip
    ((dist_mod_two_eq_zero_iff hconn hbip hw p.1).mp (by omega))
    ((dist_mod_two_eq_one_iff hconn hbip hw p.2).mp (by omega)) lam mu

private lemma bigraphUpperProd_subgraph_layer_split [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A)
    {P : V → Prop} [Fintype {x : V // P x}] (H : SimpleGraph {x : V // P x}) (k : ℕ)
    (hk : ∀ x : V, P x ↔ k ≤ G.dist w x)
    (hadj : ∀ x y : {x : V // P x}, H.Adj x y ↔ G.Adj x.1 y.1)
    (d : V → ℕ) (hd : ∀ z : {x : V // P x}, Nat.card (H.neighborSet z) = d z.1)
    (hd_tail : ∀ u : V, k + 1 ≤ G.dist w u → d u = Nat.card (G.neighborSet u))
    {j₁ j₂ : ℕ} (hjk : (j₁ = k + 1 ∧ j₂ = k) ∨ (j₁ = k ∧ j₂ = k + 1))
    (hj₁ : j₁ % 2 = 0) (hj₂ : j₂ % 2 = 1) (lam mu : ℝ) :
    bigraphUpperProd H (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu =
      (∏ p ∈ layerAdjPairs G w j₁ j₂,
        ((1 + lam) ^ d p.2 + (1 + mu) ^ d p.1 - 1) ^ (1 / ((d p.1 : ℝ) * (d p.2 : ℝ)))) *
      (∏ e ∈ tailEdgeFinset G w (k + 2), bigraphEdgeWeight G A B lam mu e) := by
  classical
  rw [bigraphUpperProd_def]
  let g : Sym2 V → ℝ := Sym2.lift
    ⟨fun u v ↦ bigraphPairFactor A B lam mu (d u) (d v) u v,
      fun u v ↦ bigraphPairFactor_symm A B lam mu _ _ u v⟩
  let emb : {x : V // P x} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hprod : (∏ e ∈ H.edgeFinset, Sym2.lift ⟨fun u v ↦ bigraphPairFactor (Subtype.val ⁻¹' A)
      (Subtype.val ⁻¹' B) lam mu (Nat.card (H.neighborSet u)) (Nat.card (H.neighborSet v)) u v,
      fun u v ↦ bigraphPairFactor_symm _ _ lam mu _ _ u v⟩ e) =
      ∏ e ∈ tailEdgeFinset G w (k + 1), g e := by
    refine Finset.prod_bij (fun e _ ↦ Sym2.map emb e) ?_ ?_ ?_ ?_
    · intro e he; rw [H.mem_edgeFinset] at he; induction e with | h x y =>
      have hx := (hk x.1).mp x.2; have hy := (hk y.1).mp y.2
      exact (mem_tailEdgeFinset G w (k + 1) _).mpr ⟨(hadj x y).mp he, by simp [emb]; omega⟩
    · exact fun _ _ _ _ heq ↦ (Sym2.map.injective Subtype.val_injective) heq
    · intro e he; rw [mem_tailEdgeFinset] at he; induction e with | h u v =>
      have hmin : k ≤ min (G.dist w u) (G.dist w v) := by simpa using he.2
      have hu : P u := (hk u).mpr (by omega); have hv : P v := (hk v).mpr (by omega)
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), H.mem_edgeFinset.mpr ((hadj _ _).mpr he.1), rfl⟩
    · intro e _; induction e with | h x y =>
      simp only [Sym2.lift_mk, Sym2.map_mk, g, bigraphPairFactor_preimage_val, hd x, hd y]; rfl
  rw [hprod, prod_tailEdgeFinset_split G w (k + 1) g,
    prod_layerEdgeFinset_eq_layerAdjPairs hconn hbip hw hjk g]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_; rw [mem_layerAdjPairs] at hp
    exact bigraphPairFactor_of_mem_parts hbip.disjoint
      ((dist_mod_two_eq_zero_iff hconn hbip hw p.1).mp (hp.1 ▸ hj₁))
      ((dist_mod_two_eq_one_iff hconn hbip hw p.2).mp (hp.2.1 ▸ hj₂)) _ _ lam mu
  · refine Finset.prod_congr rfl fun e he ↦ ?_; rw [mem_tailEdgeFinset] at he
    induction e with | h u v =>
    have hmin : k + 1 ≤ min (G.dist w u) (G.dist w v) := by simpa using he.2
    simp [g, bigraphEdgeWeight_def, hd_tail u (by omega), hd_tail v (by omega)]

/-- Layer decomposition of `bigraphUpperWithIso (G.deleteVertex w)` over $I_1$, $E_2$, and
$E_{\ge 3}$. -/
theorem bigraphUpperWithIso_deleteVertex_eq_layer_prod [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A)
    [Fintype {x : V // x ≠ w}] (lam mu : ℝ) :
    bigraphUpperWithIso (G.deleteVertex w) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu =
      (1 + mu) ^ (layerDeadVertices G w 1).card *
      (∏ p ∈ layerAdjPairs G w 2 1,
        ((1 + lam) ^ (Nat.card (G.neighborSet p.2) - 1) +
            (1 + mu) ^ Nat.card (G.neighborSet p.1) - 1) ^
          (1 / ((Nat.card (G.neighborSet p.1) : ℝ) *
            ((Nat.card (G.neighborSet p.2) - 1 : ℕ) : ℝ)))) *
      (∏ e ∈ tailEdgeFinset G w 3, bigraphEdgeWeight G A B lam mu e) := by
  have hiso := isolatedCountIn_deleteVertex_eq hconn hbip hw
  let d : V → ℕ := fun u ↦
    if G.dist w u = 1 then Nat.card (G.neighborSet u) - 1 else Nat.card (G.neighborSet u)
  have hsub := bigraphUpperProd_subgraph_layer_split hconn hbip hw (G.deleteVertex w) 1
    (ne_iff_one_le_dist hconn w) (G.deleteVertex_adj w) d
    (fun z ↦ by
      dsimp only [d]; have hge : 1 ≤ G.dist w z.1 := (ne_iff_one_le_dist hconn w z.1).mp z.2
      split_ifs with h1
      · exact natCard_neighborSet_deleteVertex_of_dist_eq_one G w z h1
      · exact natCard_neighborSet_deleteVertex_of_two_le_dist G w z (by omega))
    (fun u hu ↦ by
      dsimp only [d]
      split_ifs
      · omega
      · rfl)
    (Or.inl ⟨rfl, rfl⟩) rfl rfl lam mu
  rw [bigraphUpperWithIso_def, hiso.1, hiso.2, pow_zero, one_mul, hsub, mul_assoc]
  congr 2; refine Finset.prod_congr rfl fun p hp ↦ ?_; rw [mem_layerAdjPairs] at hp
  simp [d, hp.1, hp.2.1]

/-- Layer decomposition of `bigraphUpperWithIso (G.deleteClosedNeighborhood w)` over $I_2$,
$E_3$, and $E_{\ge 4}$. -/
theorem bigraphUpperWithIso_deleteClosedNeighborhood_eq_layer_prod [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A)
    [Fintype {x : V // x ∉ G.closedNeighborSet w}] (lam mu : ℝ) :
    bigraphUpperWithIso (G.deleteClosedNeighborhood w)
        (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu =
      (1 + lam) ^ (layerDeadVertices G w 2).card *
      (∏ p ∈ layerAdjPairs G w 2 3,
        ((1 + lam) ^ Nat.card (G.neighborSet p.2) +
            (1 + mu) ^ fwdDegree G w p.1 - 1) ^
          (1 / ((fwdDegree G w p.1 : ℝ) *
            (Nat.card (G.neighborSet p.2) : ℝ)))) *
      (∏ e ∈ tailEdgeFinset G w 4, bigraphEdgeWeight G A B lam mu e) := by
  have hiso := isolatedCountIn_deleteClosedNeighborhood_eq hconn hbip hw
  let d : V → ℕ := fun u ↦ if G.dist w u = 2 then fwdDegree G w u else Nat.card (G.neighborSet u)
  have hsub := bigraphUpperProd_subgraph_layer_split hconn hbip hw (G.deleteClosedNeighborhood w) 2
    (notMem_closedNeighborSet_iff_two_le_dist hconn w) (G.deleteClosedNeighborhood_adj w) d
    (fun z ↦ by
      dsimp only [d]
      have hge : 2 ≤ G.dist w z.1 := (notMem_closedNeighborSet_iff_two_le_dist hconn w z.1).mp z.2
      split_ifs with h2
      · exact natCard_neighborSet_deleteClosedNeighborhood_of_dist_eq_two hconn hbip hw z h2
      · exact natCard_neighborSet_deleteClosedNeighborhood_of_three_le_dist hconn w z (by omega))
    (fun u hu ↦ by
      dsimp only [d]
      split_ifs
      · omega
      · rfl)
    (Or.inr ⟨rfl, rfl⟩) rfl rfl lam mu
  rw [bigraphUpperWithIso_def, hiso.1, hiso.2, pow_zero, mul_one, hsub, mul_assoc]
  congr 2; refine Finset.prod_congr rfl fun p hp ↦ ?_; rw [mem_layerAdjPairs] at hp
  simp [d, hp.1, hp.2.1]

/-- Exact cancellation reducing the inductive bigraph inequality at vertex `w` to layers `≤ 3`. -/
theorem bigraphUpperWithIso_layer_le_iff [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A)
    [Fintype {x : V // x ≠ w}] [Fintype {x : V // x ∉ G.closedNeighborSet w}]
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    bigraphUpperWithIso (G.deleteVertex w) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu +
        lam * bigraphUpperWithIso (G.deleteClosedNeighborhood w)
          (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu ≤
        bigraphUpperWithIso G A B lam mu ↔
      (1 + mu) ^ (layerDeadVertices G w 1).card *
        (∏ p ∈ layerAdjPairs G w 2 1,
          ((1 + lam) ^ (Nat.card (G.neighborSet p.2) - 1) +
              (1 + mu) ^ Nat.card (G.neighborSet p.1) - 1) ^
            (1 / ((Nat.card (G.neighborSet p.1) : ℝ) *
              ((Nat.card (G.neighborSet p.2) - 1 : ℕ) : ℝ)))) +
        lam * (1 + lam) ^ (layerDeadVertices G w 2).card *
          (∏ p ∈ layerAdjPairs G w 2 3,
            (((1 + lam) ^ Nat.card (G.neighborSet p.2) +
                (1 + mu) ^ fwdDegree G w p.1 - 1) ^
              (1 / ((fwdDegree G w p.1 : ℝ) * (Nat.card (G.neighborSet p.2) : ℝ)))) /
            (((1 + lam) ^ Nat.card (G.neighborSet p.2) +
                (1 + mu) ^ Nat.card (G.neighborSet p.1) - 1) ^
              (1 / ((Nat.card (G.neighborSet p.1) : ℝ) *
                (Nat.card (G.neighborSet p.2) : ℝ))))) ≤
        (∏ v ∈ distLayer G w 1,
          ((1 + lam) ^ Nat.card (G.neighborSet v) + (1 + mu) ^ Nat.card (G.neighborSet w) - 1) ^
            (1 / ((Nat.card (G.neighborSet w) : ℝ) * (Nat.card (G.neighborSet v) : ℝ)))) *
        (∏ p ∈ layerAdjPairs G w 2 1,
          ((1 + lam) ^ Nat.card (G.neighborSet p.2) +
              (1 + mu) ^ Nat.card (G.neighborSet p.1) - 1) ^
            (1 / ((Nat.card (G.neighborSet p.1) : ℝ) *
              (Nat.card (G.neighborSet p.2) : ℝ)))) := by
  let P3 : ℝ := ∏ p ∈ layerAdjPairs G w 2 3,
    ((1 + lam) ^ Nat.card (G.neighborSet p.2) + (1 + mu) ^ Nat.card (G.neighborSet p.1) - 1) ^
      (1 / ((Nat.card (G.neighborSet p.1) : ℝ) * (Nat.card (G.neighborSet p.2) : ℝ)))
  let Pge3 : ℝ := ∏ e ∈ tailEdgeFinset G w 3, bigraphEdgeWeight G A B lam mu e
  let Pge4 : ℝ := ∏ e ∈ tailEdgeFinset G w 4, bigraphEdgeWeight G A B lam mu e
  have hPge3_pos : 0 < Pge3 := Finset.prod_pos fun e _ ↦ bigraphEdgeWeight_pos G A B hlam hmu e
  have hP3_pos : 0 < P3 := Finset.prod_pos fun p _ ↦
    Real.rpow_pos_of_pos (by
      have h1 : 1 ≤ (1 + lam) ^ Nat.card (G.neighborSet p.2) := one_le_pow₀ (by linarith)
      have h2 : 1 ≤ (1 + mu) ^ Nat.card (G.neighborSet p.1) := one_le_pow₀ (by linarith)
      linarith) _
  have hsplit : Pge3 = P3 * Pge4 := prod_tailEdgeFinset_three_eq hconn hbip hw lam mu
  rw [bigraphUpperWithIso_deleteVertex_eq_layer_prod hconn hbip hw lam mu,
    bigraphUpperWithIso_deleteClosedNeighborhood_eq_layer_prod hconn hbip hw lam mu,
    bigraphUpperWithIso_eq_layer_prod hconn hbip hw lam mu]
  have hcancel : ∀ a b : ℝ, a * Pge3 ≤ b * Pge3 ↔ a ≤ b := fun a b ↦
    ⟨fun h ↦ le_of_mul_le_mul_right h hPge3_pos,
      fun h ↦ mul_le_mul_of_nonneg_right h hPge3_pos.le⟩
  conv_rhs => rw [← hcancel _ _, add_mul]
  have hdiv :
      (∏ p ∈ layerAdjPairs G w 2 3,
        (((1 + lam) ^ Nat.card (G.neighborSet p.2) + (1 + mu) ^ fwdDegree G w p.1 - 1) ^
          (1 / ((fwdDegree G w p.1 : ℝ) * (Nat.card (G.neighborSet p.2) : ℝ)))) /
        (((1 + lam) ^ Nat.card (G.neighborSet p.2) +
            (1 + mu) ^ Nat.card (G.neighborSet p.1) - 1) ^
          (1 / ((Nat.card (G.neighborSet p.1) : ℝ) *
            (Nat.card (G.neighborSet p.2) : ℝ))))) * Pge3 =
      (∏ p ∈ layerAdjPairs G w 2 3,
        ((1 + lam) ^ Nat.card (G.neighborSet p.2) + (1 + mu) ^ fwdDegree G w p.1 - 1) ^
          (1 / ((fwdDegree G w p.1 : ℝ) * (Nat.card (G.neighborSet p.2) : ℝ)))) * Pge4 := by
    rw [Finset.prod_div_distrib, hsplit]
    change (_ / P3) * (P3 * Pge4) = _
    field_simp [hP3_pos.ne']
  have hterm2 :
      (lam * (1 + lam) ^ (layerDeadVertices G w 2).card *
        (∏ p ∈ layerAdjPairs G w 2 3,
          (((1 + lam) ^ Nat.card (G.neighborSet p.2) + (1 + mu) ^ fwdDegree G w p.1 - 1) ^
            (1 / ((fwdDegree G w p.1 : ℝ) * (Nat.card (G.neighborSet p.2) : ℝ)))) /
          (((1 + lam) ^ Nat.card (G.neighborSet p.2) +
              (1 + mu) ^ Nat.card (G.neighborSet p.1) - 1) ^
            (1 / ((Nat.card (G.neighborSet p.1) : ℝ) *
              (Nat.card (G.neighborSet p.2) : ℝ)))))) * Pge3 =
      lam * ((1 + lam) ^ (layerDeadVertices G w 2).card *
        (∏ p ∈ layerAdjPairs G w 2 3,
          ((1 + lam) ^ Nat.card (G.neighborSet p.2) + (1 + mu) ^ fwdDegree G w p.1 - 1) ^
            (1 / ((fwdDegree G w p.1 : ℝ) * (Nat.card (G.neighborSet p.2) : ℝ)))) * Pge4) := by
    calc _ = lam * (1 + lam) ^ (layerDeadVertices G w 2).card *
          ((∏ p ∈ layerAdjPairs G w 2 3, _) * Pge3) := by ring
      _ = _ := by rw [hdiv]; ring
  conv_rhs => rw [hterm2]

end BipartiteBFSLayers

end Papers.arxiv_2405_18815
