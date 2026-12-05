module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Distel, Kevin Hendrey, Nikolai Karol,
   David R. Wood, Jung Hon Yip, "Treewidth 2 in the Planar Graph Product Structure Theorem",
   arXiv:2411.00343 (arXiv:2411.00343v3), https://arxiv.org/abs/2411.00343v3, DOI:
   https://doi.org/10.46298/dmtcs.14785. Original paper copyright (c) 2025 Marc Distel, Kevin
   Hendrey, Nikolai Karol, David R. Wood, Jung Hon Yip, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarProductStructure
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarTriangleForest
public import Papers.arxiv_2411_00343.MatchingApex

import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card

/-!
# Planar and $2$-Apex Strong-Product Upper Bounds of Treewidth $2$

This module formalizes the Planar Graph Product Structure baseline and the upper-bound theorems of
`arXiv:2411.00343v3`:

1. **Classical Planar Graph Product Structure Theorem**: every finite topologically planar graph
   `G` is contained in `H ⊠ P` with `H.treewidth ≤ 6`, `H ⊠ P ⊠ K_2` with `H.treewidth ≤ 4`, and
   `H ⊠ P ⊠ K_3` with `H.treewidth ≤ 3`, for a path graph `P`.
2. **Planar triangle-forest vertex partition**: every topologically planar graph admits a binary
   vertex partition into two induced triangle-forests.
3. **Triangle-forest matching contraction to a forest**: proved under standard Lean axioms
   (`propext`, `Classical.choice`, `Quot.sound`) by strong induction on `|V(G)|`, every finite
   triangle-forest `G` admits a matching `M` such that `G / M` is acyclic.
4. **Planar matching contraction into two induced forests**: every finite topologically planar
   graph `G` admits a matching `M` such that `G / M` partitions into two induced forests.
5. **$2$-apex and $k$-apex strong-product decompositions into apex-forests**: every finite
   $2$-apex graph is contained in `H₁ ⊠ H₂ ⊠ K_2` for finite apex-forests `H₁, H₂`, and more
   generally every finite $k$-apex graph is contained in `H₁ ⊠ H₂ ⊠ K_{max(k, 2)}`.
6. **Treewidth-$2$ product structure for planar graphs**: every finite topologically planar graph
   is contained in `H₁ ⊠ H₂ ⊠ K_2` for finite graphs `H₁, H₂` of treewidth at most `2`, together
   with the strict generalization witness showing $K_6$ is $2$-apex but non-planar.

`planar_graph_product_structure`, `triangleForest_exists_matching_contractMatching_isAcyclic`, and
`isKApex_two_completeGraph_fin6` are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`); the new upper-bound results additionally rely on the planar
triangle-forest vertex-partition `megatheorem`
`SimpleGraph.IsWagnerPlanar.exists_partition_isTriangleForest` in
`PaperLib.Combinatorics.StructuralDecomposition.PlanarTriangleForest` (provable via Wagner 1937,
Tutte 1956, Harary–Nash-Williams 1965, Thomassen 1983, and Thomas–Yu 1994; distinct from
Thomassen 1995's partition into a $1$-degenerate forest and a $2$-degenerate induced subgraph).

## Source correspondence

* Section 1 (`main.tex:124-145`):
  - `\label{PGPST}` (Theorem 1, `main.tex:124-132`): `planar_graph_product_structure_a`,
    `planar_graph_product_structure_b`, `planar_graph_product_structure_c`,
    `planar_graph_product_structure`.
  - `\label{Planar222}` (Theorem 2, `main.tex:140-143`):
    `planar_contained_strongProd_treewidth_le_two`.
* Section 3 (`\label{Proofs}`, `main.tex:188-226`):
  - `\label{PlanarPartition}` (Lemma 4, `main.tex:188-191`):
    `planar_exists_partition_isTriangleForest`.
  - `\label{PSeudoForestMatching}` (Lemma 5, `main.tex:195-204`):
    `triangleForest_exists_matching_contractMatching_isAcyclic`.
  - `\label{PlanarMatching}` (Corollary 1, `main.tex:209-212`):
    `planar_exists_matching_partition_isAcyclic`.
  - `\label{Apex}` (Theorem 6 & Remark, `main.tex:216-225`):
    `twoApex_contained_strongProd_apexForest`, `kApex_contained_strongProd_apexForest`,
    `isKApex_two_completeGraph_fin6`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_00343

open SimpleGraph

universe u

/-! ### Classical Planar Graph Product Structure Theorem -/

/-- Every finite topologically planar graph `G` is contained in `H ⊠ P` for some finite graph `H`
of treewidth at most `6` and some path graph `P`. -/
theorem planar_graph_product_structure_a {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) :
    ∃ (W U : Type u) (_ : Finite W) (_ : Finite U) (H : SimpleGraph W) (P : SimpleGraph U),
      H.treewidth ≤ 6 ∧ P.IsPathGraph ∧ (G ⊑ H ⊠ P) := by
  obtain ⟨W, hW, H, U, hU, P, htw, hP, hcont⟩ :=
    hG.exists_strongProd_isPathGraph_treewidth_le_six
  exact ⟨W, U, hW, hU, H, P, htw, hP, hcont⟩

/-- Every finite topologically planar graph `G` is contained in `H ⊠ P ⊠ completeGraph (Fin 2)`
for some finite graph `H` of treewidth at most `4` and some path graph `P`. -/
theorem planar_graph_product_structure_b {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) :
    ∃ (W U : Type u) (_ : Finite W) (_ : Finite U) (H : SimpleGraph W) (P : SimpleGraph U),
      H.treewidth ≤ 4 ∧ P.IsPathGraph ∧ (G ⊑ H ⊠ P ⊠ completeGraph (Fin 2)) := by
  obtain ⟨W, hW, H, U, hU, P, htw, hP, hcont⟩ :=
    hG.exists_strongProd_isPathGraph_completeGraph_two_treewidth_le_four
  exact ⟨W, U, hW, hU, H, P, htw, hP, hcont⟩

/-- Every finite topologically planar graph `G` is contained in `H ⊠ P ⊠ completeGraph (Fin 3)`
for some finite graph `H` of treewidth at most `3` and some path graph `P`. -/
theorem planar_graph_product_structure_c {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) :
    ∃ (W U : Type u) (_ : Finite W) (_ : Finite U) (H : SimpleGraph W) (P : SimpleGraph U),
      H.treewidth ≤ 3 ∧ P.IsPathGraph ∧ (G ⊑ H ⊠ P ⊠ completeGraph (Fin 3)) := by
  obtain ⟨W, hW, H, U, hU, P, htw, hP, hcont⟩ :=
    hG.exists_strongProd_isPathGraph_completeGraph_three_treewidth_le_three
  exact ⟨W, U, hW, hU, H, P, htw, hP, hcont⟩

/-- Bundled Planar Graph Product Structure Theorem for finite topologically planar graphs: bounds
of treewidth `6` in `H ⊠ P`, treewidth `4` in `H ⊠ P ⊠ K_2`, and treewidth `3` in
`H ⊠ P ⊠ K_3` with a path graph `P`. -/
theorem planar_graph_product_structure {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) :
    (∃ (W U : Type u) (_ : Finite W) (_ : Finite U) (H : SimpleGraph W) (P : SimpleGraph U),
      H.treewidth ≤ 6 ∧ P.IsPathGraph ∧ (G ⊑ H ⊠ P)) ∧
    (∃ (W U : Type u) (_ : Finite W) (_ : Finite U) (H : SimpleGraph W) (P : SimpleGraph U),
      H.treewidth ≤ 4 ∧ P.IsPathGraph ∧ (G ⊑ H ⊠ P ⊠ completeGraph (Fin 2))) ∧
    (∃ (W U : Type u) (_ : Finite W) (_ : Finite U) (H : SimpleGraph W) (P : SimpleGraph U),
      H.treewidth ≤ 3 ∧ P.IsPathGraph ∧ (G ⊑ H ⊠ P ⊠ completeGraph (Fin 3))) :=
  ⟨planar_graph_product_structure_a hG, planar_graph_product_structure_b hG,
    planar_graph_product_structure_c hG⟩

/-! ### Planar Partition into Induced Triangle-Forests -/

/-- Every topologically planar graph admits a binary vertex partition into two induced
triangle-forests. -/
theorem planar_exists_partition_isTriangleForest {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) :
    ∃ V₁ V₂ : Set V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
      (G.induce V₁).IsTriangleForest ∧ (G.induce V₂).IsTriangleForest :=
  hG.exists_partition_isTriangleForest

/-! ### Triangle-Forest Matching Contraction to a Forest -/

private lemma isAcyclic_of_card_le_two {W : Type*} [Finite W] (H : SimpleGraph W)
    (hW : Nat.card W ≤ 2) : H.IsAcyclic := by
  have := Fintype.ofFinite W
  intro u c hc
  have hge : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hlen_tail : c.support.tail.length = c.length := by
    have hsup : c.support.length = c.length + 1 := c.length_support
    simp [hsup]
  have hle_card : c.support.tail.length ≤ Fintype.card W := hnodup.length_le_card
  have hcard_eq : Fintype.card W = Nat.card W := (Nat.card_eq_fintype_card (α := W)).symm
  omega

private lemma natCard_compl_lt_of_mem {V : Type*} [Finite V] {S : Set V} {v : V} (hv : v ∈ S) :
    Nat.card ↥Sᶜ < Nat.card V := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite ↥Sᶜ
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
    fun hsurj ↦ by obtain ⟨⟨x, hx⟩, rfl⟩ := hsurj v; exact hx hv

private lemma isAcyclic_of_subsingleton_neighbors {W : Type*} {H : SimpleGraph W} {r : W}
    (hdeg : ∀ w₁ w₂ : W, H.Adj r w₁ → H.Adj r w₂ → w₁ = w₂)
    (hcompl : (H.induce ({r}ᶜ : Set W)).IsAcyclic) : H.IsAcyclic := by
  classical
  intro u c hc
  by_cases hr : r ∈ c.support
  · let c₀ : H.Walk r r := c.rotate r hr
    have hc₀ : c₀.IsCycle := (Walk.isCycle_rotate hr).mpr hc
    match c₀, hc₀ with
    | .nil, hc₀ => exact hc₀.ne_nil rfl
    | .cons (v := w₁) hadj₁ p, hc₀ =>
      obtain ⟨_, hnot_mem⟩ := (Walk.cons_isCycle_iff p hadj₁).mp hc₀
      have hfirst : ∀ {x : W} (q : H.Walk r x), r ≠ x →
          ∃ w₂ : W, H.Adj r w₂ ∧ s(r, w₂) ∈ q.edges := by
        rintro x (_ | ⟨hadj₂, _⟩) hne
        · exact False.elim (hne rfl)
        · exact ⟨_, hadj₂, by simp⟩
      obtain ⟨w₂, hadj₂, hmem_rev⟩ := hfirst p.reverse (H.ne_of_adj hadj₁)
      have hw_eq : w₁ = w₂ := hdeg w₁ w₂ hadj₁ hadj₂
      rw [← hw_eq] at hmem_rev
      have hmem : s(r, w₁) ∈ p.edges := by simpa [Walk.edges_reverse] using hmem_rev
      exact hnot_mem hmem
  · have hmem : ∀ x ∈ c.support, x ∈ ({r}ᶜ : Set W) := fun x hx hxr ↦
      hr (Set.mem_singleton_iff.mp hxr ▸ hx)
    let c' := c.induce ({r}ᶜ : Set W) hmem
    have hmap : c'.map (Embedding.induce ({r}ᶜ : Set W)).toHom = c := Walk.map_induce c hmem
    exact hcompl c' (Walk.IsCycle.of_map (hmap.symm ▸ hc))

private lemma walk_support_subset_of_no_cross {W : Type*} {H : SimpleGraph W} {W₁ W₂ : Set W}
    (hcov : W₁ ∪ W₂ = Set.univ) (hnocross : ∀ x ∈ W₁, ∀ y ∈ W₂, ¬ H.Adj x y) :
    ∀ {a b : W} (q : H.Walk a b), a ∈ W₁ → ∀ z ∈ q.support, z ∈ W₁
  | a, _, .nil, ha, z, hz => by
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ ha
  | a, _, .cons (v := a') hadj q, ha, z, hz => by
    have ha' : a' ∈ W₁ := by
      have huniv : a' ∈ W₁ ∪ W₂ := hcov.symm ▸ Set.mem_univ a'
      exact huniv.resolve_right fun ha'₂ ↦ hnocross a ha a' ha'₂ hadj
    simp only [Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun hza ↦ hza ▸ ha) (walk_support_subset_of_no_cross hcov hnocross q ha' z)

private lemma isAcyclic_of_partition_no_cross {W : Type*} {H : SimpleGraph W} {W₁ W₂ : Set W}
    (hcov : W₁ ∪ W₂ = Set.univ) (hF₁ : (H.induce W₁).IsAcyclic) (hF₂ : (H.induce W₂).IsAcyclic)
    (hnocross : ∀ x ∈ W₁, ∀ y ∈ W₂, ¬ H.Adj x y) : H.IsAcyclic := by
  intro u c hc
  rcases (hcov.symm ▸ Set.mem_univ u : u ∈ W₁ ∪ W₂) with hu₁ | hu₂
  · have hmem : ∀ z ∈ c.support, z ∈ W₁ :=
      walk_support_subset_of_no_cross hcov hnocross c hu₁
    let c' := c.induce W₁ hmem
    have hmap : c'.map (Embedding.induce W₁).toHom = c := Walk.map_induce c hmem
    exact hF₁ c' (Walk.IsCycle.of_map (hmap.symm ▸ hc))
  · have hcov' : W₂ ∪ W₁ = Set.univ := Set.union_comm W₁ W₂ ▸ hcov
    have hnocross' : ∀ x ∈ W₂, ∀ y ∈ W₁, ¬ H.Adj x y := fun x hx y hy hxy ↦
      hnocross y hy x hx hxy.symm
    have hmem : ∀ z ∈ c.support, z ∈ W₂ :=
      walk_support_subset_of_no_cross hcov' hnocross' c hu₂
    let c' := c.induce W₂ hmem
    have hmap : c'.map (Embedding.induce W₂).toHom = c := Walk.map_induce c hmem
    exact hF₂ c' (Walk.IsCycle.of_map (hmap.symm ▸ hc))

private lemma isAcyclic_induce_image_contractMatching {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) {U : Set V}
    (hsat : ∀ ⦃x y : V⦄, M.Adj x y → x ∈ U → y ∈ U)
    {M' : (G.induce U).Subgraph} (hM' : M'.IsMatching)
    (hadj_iff : ∀ a b : ↥U, M'.Adj a b ↔ M.Adj a.1 b.1)
    (hAcyc' : (contractMatching (G.induce U) M' hM').IsAcyclic) :
    ((contractMatching G M hM).induce (Quotient.mk (matchingSetoid M hM) '' U)).IsAcyclic := by
  classical
  let s := matchingSetoid M hM
  let s' := matchingSetoid M' hM'
  let W : Set (Quotient s) := Quotient.mk s '' U
  have hrel : ∀ a b : ↥U, s'.r a b ↔ s.r a.1 b.1 := fun a b ↦ by
    simp only [matchingSetoid_rel_iff, Subtype.ext_iff, hadj_iff]
  let ψ : Quotient s' → ↥W :=
    Quotient.lift (fun a : ↥U ↦ ⟨Quotient.mk s a.1, ⟨a.1, a.2, rfl⟩⟩) fun a b hab ↦
      Subtype.ext (Quotient.sound ((hrel a b).mp hab))
  have hψ_inj : Function.Injective ψ := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with | h a =>
    induction q₂ using Quotient.inductionOn with | h b =>
    exact Quotient.sound ((hrel a b).mpr (Quotient.exact (congrArg Subtype.val hq)))
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨Quotient.mk s' ⟨x, hx⟩, rfl⟩
  let e : Quotient s' ≃ ↥W := Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  refine isAcyclic_of_isContained ⟨⟨⟨e.symm, ?_⟩, e.symm.injective⟩⟩ hAcyc'
  intro w₁ w₂ hadj
  obtain ⟨q₁, rfl⟩ := e.surjective w₁
  obtain ⟨q₂, rfl⟩ := e.surjective w₂
  simp only [Equiv.symm_apply_apply]
  induction q₁ using Quotient.inductionOn with | h a =>
  induction q₂ using Quotient.inductionOn with | h b =>
  change (contractMatching G M hM).Adj (Quotient.mk s a.1) (Quotient.mk s b.1) at hadj
  obtain ⟨hne, hnM, x, y, hxy, hxa, hyb⟩ := contractMatching_adj_mk_iff.mp hadj
  have hxU : x ∈ U := hxa.elim (fun h ↦ h ▸ a.2) (fun h ↦ hsat h.symm a.2)
  have hyU : y ∈ U := hyb.elim (fun h ↦ h ▸ b.2) (fun h ↦ hsat h.symm b.2)
  refine contractMatching_adj_mk_iff.mpr ⟨Subtype.coe_ne_coe.mp hne,
    fun h ↦ hnM ((hadj_iff a b).mp h), ⟨x, hxU⟩, ⟨y, hyU⟩, hxy, ?_, ?_⟩
  · exact hxa.imp Subtype.ext fun h ↦ (hadj_iff ⟨x, hxU⟩ a).mpr h
  · exact hyb.imp Subtype.ext fun h ↦ (hadj_iff ⟨y, hyU⟩ b).mpr h

private lemma isMatching_bot {V : Type*} (G : SimpleGraph V) :
    (⊥ : G.Subgraph).IsMatching :=
  fun _ hv ↦ False.elim hv

private lemma exists_matching_of_card_le_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : Nat.card V ≤ 3) :
    ∃ (M : G.Subgraph) (hM : M.IsMatching), (contractMatching G M hM).IsAcyclic := by
  classical
  by_cases hAcyc : G.IsAcyclic
  · refine ⟨⊥, isMatching_bot G, ?_⟩
    let s := matchingSetoid (⊥ : G.Subgraph) (isMatching_bot G)
    let φ : Quotient s → V := Quotient.lift id fun x y hxy ↦
      (matchingSetoid_rel_iff.mp hxy).elim id fun hbot ↦ False.elim hbot
    have hφ_inj : Function.Injective φ := by
      intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with | h a =>
      induction q₂ using Quotient.inductionOn with | h b =>
      exact matchingQuotient_mk_eq_iff.mpr (Or.inl hq)
    refine isAcyclic_of_isContained ⟨⟨⟨φ, ?_⟩, hφ_inj⟩⟩ hAcyc
    intro c₁ c₂ hadj
    obtain ⟨_, x, y, hxy, rfl, rfl⟩ := contractMatching_adj_iff.mp hadj
    exact hxy
  · have hex_edge : ∃ u v : V, G.Adj u v := by
      by_contra! hno
      apply hAcyc
      intro u c hc
      match c, hc with
      | .nil, hc => exact hc.ne_nil rfl
      | .cons hadj _, _ => exact hno _ _ hadj
    obtain ⟨u, v, huv⟩ := hex_edge
    let M : G.Subgraph := G.subgraphOfAdj huv
    have hM : M.IsMatching := Subgraph.IsMatching.subgraphOfAdj huv
    refine ⟨M, hM, isAcyclic_of_card_le_two _ ?_⟩
    let s := matchingSetoid M hM
    have huv_ne : u ≠ v := G.ne_of_adj huv
    have hmk_eq : Quotient.mk s u = Quotient.mk s v :=
      matchingQuotient_mk_eq_iff.mpr (Or.inr (by simp [M]))
    have hlt : Nat.card ↥({v}ᶜ : Set V) < Nat.card V :=
      natCard_compl_lt_of_mem (Set.mem_singleton v)
    have hsurj : Function.Surjective (fun x : ↥({v}ᶜ : Set V) ↦ Quotient.mk s x.1) := by
      intro q
      induction q using Quotient.inductionOn with | h x =>
      by_cases hxv : x = v
      · exact ⟨⟨u, huv_ne⟩, hxv ▸ hmk_eq⟩
      · exact ⟨⟨x, hxv⟩, rfl⟩
    exact (Nat.card_le_card_of_surjective _ hsurj).trans (by omega)

private lemma exists_matching_of_collapsed_set {V : Type*} {G : SimpleGraph V} {S : Set V}
    {v₀ : V} {L₀ : G.Subgraph} (hL₀ : L₀.IsMatching) (hL₀_verts : L₀.verts ⊆ S)
    (hS : ∀ x : V, x ∈ S ↔ (x = v₀ ∨ L₀.Adj x v₀))
    (hcut : ∀ ⦃s₁ s₂ u₁ u₂ : V⦄,
      s₁ ∈ S → s₂ ∈ S → u₁ ∈ Sᶜ → u₂ ∈ Sᶜ → G.Adj s₁ u₁ → G.Adj s₂ u₂ → u₁ = u₂)
    {M' : (G.induce Sᶜ).Subgraph} (hM' : M'.IsMatching)
    (hAcyc' : (contractMatching (G.induce Sᶜ) M' hM').IsAcyclic) :
    ∃ (M : G.Subgraph) (hM : M.IsMatching), (contractMatching G M hM).IsAcyclic := by
  let L' : G.Subgraph := M'.map (Embedding.induce Sᶜ).toHom
  have hL'_verts : L'.verts ⊆ Sᶜ := by rintro _ ⟨a, _, rfl⟩; exact a.2
  have hsup_disj : Disjoint L₀.support L'.support :=
    disjoint_compl_right.mono (L₀.support_subset_verts.trans hL₀_verts)
      (L'.support_subset_verts.trans hL'_verts)
  let M : G.Subgraph := L₀ ⊔ L'
  have hM : M.IsMatching := hL₀.sup (hM'.map _ Subtype.val_injective) hsup_disj
  let s := matchingSetoid M hM
  let r : Quotient s := Quotient.mk s v₀
  have hv₀S : v₀ ∈ S := (hS v₀).mpr (Or.inl rfl)
  have hmem_S_iff : ∀ x : V, x ∈ S ↔ Quotient.mk s x = r := by
    intro x
    rw [matchingQuotient_mk_eq_iff]
    refine ⟨fun hx ↦ (hS x).mp hx |>.imp id Or.inl, ?_⟩
    rintro (rfl | hxM)
    · exact hv₀S
    · rcases hxM with hx₀ | hx'
      · exact (hS x).mpr (Or.inr hx₀)
      · exact False.elim ((hL'_verts (L'.edge_vert hx'.symm)) hv₀S)
  have hsat : ∀ ⦃x y : V⦄, M.Adj x y → x ∈ Sᶜ → y ∈ Sᶜ := by
    intro x y hxy hx hyS
    have hxr : Quotient.mk s x = r :=
      (matchingQuotient_mk_eq_iff.mpr (Or.inr hxy)).trans ((hmem_S_iff y).mp hyS)
    exact hx ((hmem_S_iff x).mpr hxr)
  have hadj_iff : ∀ a b : ↥Sᶜ, M'.Adj a b ↔ M.Adj a.1 b.1 := fun a b ↦ by
    refine ⟨fun h ↦ Or.inr ⟨a, b, h, rfl, rfl⟩, ?_⟩
    rintro (hab₀ | ⟨a', b', hab, ha, hb⟩)
    · exact False.elim (a.2 (hL₀_verts (L₀.edge_vert hab₀)))
    · rwa [Subtype.ext ha, Subtype.ext hb] at hab
  refine ⟨M, hM, isAcyclic_of_subsingleton_neighbors (r := r) ?_ ?_⟩
  · intro c₁ c₂ hc₁ hc₂
    obtain ⟨hne₁, a₁, b₁, hab₁, ha₁, hb₁⟩ := contractMatching_adj_iff.mp hc₁
    obtain ⟨hne₂, a₂, b₂, hab₂, ha₂, hb₂⟩ := contractMatching_adj_iff.mp hc₂
    have ha₁S : a₁ ∈ S := (hmem_S_iff a₁).mpr ha₁
    have ha₂S : a₂ ∈ S := (hmem_S_iff a₂).mpr ha₂
    have hb₁U : b₁ ∈ Sᶜ := fun hbS ↦ hne₁ (((hmem_S_iff b₁).mp hbS).symm.trans hb₁)
    have hb₂U : b₂ ∈ Sᶜ := fun hbS ↦ hne₂ (((hmem_S_iff b₂).mp hbS).symm.trans hb₂)
    have hb_eq : b₁ = b₂ := hcut ha₁S ha₂S hb₁U hb₂U hab₁ hab₂
    exact hb₁.symm.trans (hb_eq ▸ hb₂)
  · have hset_eq : ({r}ᶜ : Set (Quotient s)) = Quotient.mk s '' Sᶜ := by
      ext c
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_image]
      induction c using Quotient.inductionOn with | h x =>
      exact ⟨fun hne ↦ ⟨x, fun hxS ↦ hne ((hmem_S_iff x).mp hxS), rfl⟩,
        fun ⟨y, hyU, hyx⟩ hxr ↦ hyU ((hmem_S_iff y).mpr (hyx.trans hxr))⟩
    rw [hset_eq]
    exact isAcyclic_induce_image_contractMatching hM hsat hM' hadj_iff hAcyc'

private lemma maxPath_start_neighbor_eq {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTriangleForest) {a b c y : V} {hab : G.Adj a b} {hbc : G.Adj b c}
    {q : G.Walk c y} (hp : (Walk.cons hab (Walk.cons hbc q)).IsPath)
    (hmax : ∀ {u w : V} (r : G.Walk u w), r.IsPath →
      r.length ≤ (Walk.cons hab (Walk.cons hbc q)).length)
    {z : V} (haz : G.Adj a z) : z = b ∨ z = c := by
  classical
  let p : G.Walk a y := .cons hab (.cons hbc q)
  have hz_mem : z ∈ p.support := by
    by_contra hz_not
    have hr : (Walk.cons haz.symm p).IsPath := (Walk.cons_isPath_iff haz.symm p).mpr ⟨hp, hz_not⟩
    have hle := hmax (Walk.cons haz.symm p) hr
    simp [p] at hle
  obtain ⟨hp₁, ha_not⟩ := (Walk.cons_isPath_iff hab (.cons hbc q)).mp hp
  obtain ⟨hq, hb_not⟩ := (Walk.cons_isPath_iff hbc q).mp hp₁
  have hza : z ≠ a := (G.ne_of_adj haz).symm
  simp only [p, Walk.support_cons, List.mem_cons] at hz_mem
  rcases hz_mem with rfl | rfl | hz_q
  · exact False.elim (hza rfl)
  · exact Or.inl rfl
  · let q₀ : G.Walk c z := q.takeUntil z hz_q
    have hq₀_sub : q₀.support ⊆ q.support := Walk.support_takeUntil_subset_support q hz_q
    have hq₀_path : q₀.IsPath := hq.takeUntil hz_q
    have hb_not₀ : b ∉ q₀.support := fun h ↦ hb_not (hq₀_sub h)
    have ha_not₀ : a ∉ (Walk.cons hbc q₀).support := by
      simp only [Walk.support_cons, List.mem_cons, not_or]
      exact ⟨G.ne_of_adj hab, fun h ↦ ha_not (List.mem_cons_of_mem b (hq₀_sub h))⟩
    let p_az : G.Walk a z := .cons hab (.cons hbc q₀)
    have hp_az : p_az.IsPath :=
      (Walk.cons_isPath_iff hab _).mpr ⟨(Walk.cons_isPath_iff hbc q₀).mpr ⟨hq₀_path, hb_not₀⟩,
        ha_not₀⟩
    have hnot_edge : s(z, a) ∉ p_az.edges := by
      simp only [p_az, Walk.edges_cons, List.mem_cons, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro heq
        have hzb : z = b := by
          rcases Sym2.eq_iff.mp heq with ⟨hza', _⟩ | ⟨hzb, _⟩
          · exact False.elim (hza hza')
          · exact hzb
        exact hb_not (hzb ▸ hz_q)
      · intro heq
        have ha_mem : a ∈ s(b, c) := heq ▸ Sym2.mem_mk_right z a
        rcases Sym2.mem_iff.mp ha_mem with rfl | rfl
        · exact G.ne_of_adj hab rfl
        · exact ha_not (List.mem_cons_of_mem b q.start_mem_support)
      · intro hmem
        have ha_mem : a ∈ q₀.support := Walk.snd_mem_support_of_mem_edges q₀ hmem
        exact ha_not (List.mem_cons_of_mem b (hq₀_sub ha_mem))
    let cyc : G.Walk z z := .cons haz.symm p_az
    have hcyc : cyc.IsCycle := (Walk.cons_isCycle_iff p_az haz.symm).mpr ⟨hp_az, hnot_edge⟩
    have hlen : cyc.length = 3 := isTriangleForest_iff.mp hG cyc hcyc
    have hq₀_zero : q₀.length = 0 := by
      simp only [cyc, p_az, Walk.length_cons] at hlen
      omega
    exact Or.inr (Walk.eq_of_length_eq_zero hq₀_zero).symm

private lemma triangleForest_matching_aux :
    ∀ (n : ℕ) {V : Type*} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → G.IsTriangleForest →
      ∃ (M : G.Subgraph) (hM : M.IsMatching), (contractMatching G M hM).IsAcyclic := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hn hG
    classical
    by_cases hn3 : n ≤ 3
    · exact exists_matching_of_card_le_three (hn ▸ hn3)
    · push Not at hn3
      have hVpos : 0 < Nat.card V := by omega
      have : Nonempty V := Nat.card_pos_iff.mp hVpos |>.1
      by_cases hconn : G.Connected
      · by_cases hdeg1 : ∃ v : V, (G.neighborSet v).ncard ≤ 1
        · obtain ⟨v, hv⟩ := hdeg1
          let S : Set V := {v}
          have hlt : Nat.card ↥Sᶜ < n := hn ▸ natCard_compl_lt_of_mem (Set.mem_singleton v)
          obtain ⟨M', hM', hAcyc'⟩ := ih (Nat.card ↥Sᶜ) hlt rfl (hG.induce Sᶜ)
          have hsub : ∀ x₁ x₂ : V, G.Adj v x₁ → G.Adj v x₂ → x₁ = x₂ :=
            fun x₁ x₂ h₁ h₂ ↦ (Set.ncard_le_one_iff (Set.toFinite _)).mp hv h₁ h₂
          refine exists_matching_of_collapsed_set (S := S) (v₀ := v) (L₀ := ⊥)
            (isMatching_bot G) (by simp) (fun x ↦ by simp [S]) ?_ hM' hAcyc'
          intro s₁ s₂ u₁ u₂ hs₁ hs₂ _ _ hadj₁ hadj₂
          rw [Set.mem_singleton_iff.mp hs₁] at hadj₁
          rw [Set.mem_singleton_iff.mp hs₂] at hadj₂
          exact hsub u₁ u₂ hadj₁ hadj₂
        · push Not at hdeg1
          have := Fintype.ofFinite V
          let P : ℕ → Prop := fun k ↦ ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧ p.length = k
          have hP_zero : P 0 := by
            obtain ⟨v₀⟩ := ‹Nonempty V›
            exact ⟨v₀, v₀, .nil, Walk.IsPath.nil, rfl⟩
          have hP_bdd : ∀ k, P k → k ≤ n := by
            rintro k ⟨x, y, p, hp, rfl⟩
            have hsup := p.length_support
            have hle : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
            have hcard : Fintype.card V = n :=
              (Nat.card_eq_fintype_card (α := V)).symm.trans hn
            omega
          let k := Nat.findGreatest P n
          have hkP : P k := Nat.findGreatest_spec (Nat.zero_le n) hP_zero
          obtain ⟨x₀, y, p, hp, hplen⟩ := hkP
          have hmax_k : ∀ {u w : V} (r : G.Walk u w), r.IsPath → r.length ≤ k := fun r hr ↦
            Nat.le_findGreatest (hP_bdd r.length ⟨_, _, r, hr, rfl⟩) ⟨_, _, r, hr, rfl⟩
          have hk_ge_two : 2 ≤ p.length := by
            match p, hp, hplen with
            | .nil, _, hplen =>
              have hne : (G.neighborSet x₀).Nonempty :=
                Set.nonempty_of_ncard_ne_zero (by have := hdeg1 x₀; omega)
              obtain ⟨z, hxz⟩ := hne
              have hxz' : G.Adj x₀ z := (G.mem_neighborSet x₀ z).mp hxz
              have hr : (Walk.cons hxz' .nil).IsPath :=
                (Walk.cons_isPath_iff hxz' .nil).mpr ⟨Walk.IsPath.nil, by simp [G.ne_of_adj hxz']⟩
              have hle := hmax_k (Walk.cons hxz' .nil) hr
              simp only [Walk.length_cons, Walk.length_nil] at hle hplen
              omega
            | .cons (v := x₁) h01 .nil, hp, hplen =>
              have hnot_sub : ¬ G.neighborSet x₀ ⊆ {x₁} := by
                intro hsub
                have hle1 : (G.neighborSet x₀).ncard ≤ ({x₁} : Set V).ncard :=
                  Set.ncard_le_ncard hsub
                have := hdeg1 x₀
                simp only [Set.ncard_singleton] at hle1
                omega
              obtain ⟨z, hxz, hzx₁⟩ := Set.not_subset.mp hnot_sub
              rw [Set.mem_singleton_iff] at hzx₁
              have hxz' : G.Adj x₀ z := (G.mem_neighborSet x₀ z).mp hxz
              have hzx₀ : z ≠ x₀ := (G.ne_of_adj hxz').symm
              have hr : (Walk.cons hxz'.symm (.cons h01 .nil)).IsPath :=
                (Walk.cons_isPath_iff hxz'.symm _).mpr ⟨hp, by simp [hzx₀, hzx₁]⟩
              have hle := hmax_k (Walk.cons hxz'.symm (.cons h01 .nil)) hr
              simp only [Walk.length_cons, Walk.length_nil] at hle hplen
              omega
            | .cons _ (.cons _ _), _, _ => simp
          match p, hp, hplen, hk_ge_two with
          | .cons (v := x₁) h01 (.cons (v := x₂) h12 q), hp, hplen, _ =>
            have hmax : ∀ {u w : V} (r : G.Walk u w), r.IsPath →
                r.length ≤ (Walk.cons h01 (Walk.cons h12 q)).length :=
              fun r hr ↦ hplen ▸ hmax_k r hr
            have hsub₀ : ∀ z : V, G.Adj x₀ z → z = x₁ ∨ z = x₂ :=
              fun z hxz ↦ maxPath_start_neighbor_eq hG hp hmax hxz
            have h02 : G.Adj x₀ x₂ := by
              by_contra hn02
              have hle1 : G.neighborSet x₀ ⊆ {x₁} := fun z hxz ↦
                (hsub₀ z hxz).elim Set.mem_singleton_of_eq fun hzx₂ ↦
                  False.elim (hn02 (hzx₂ ▸ hxz))
              have hcard1 : (G.neighborSet x₀).ncard ≤ ({x₁} : Set V).ncard :=
                Set.ncard_le_ncard hle1
              have := hdeg1 x₀
              simp only [Set.ncard_singleton] at hcard1
              omega
            obtain ⟨hp₁, hx₀_not⟩ := (Walk.cons_isPath_iff h01 (.cons h12 q)).mp hp
            obtain ⟨hq, hx₁_not⟩ := (Walk.cons_isPath_iff h12 q).mp hp₁
            have hx₀_not_q : x₀ ∉ q.support := fun h ↦ hx₀_not (List.mem_cons_of_mem x₁ h)
            let p' : G.Walk x₁ y := .cons h01.symm (.cons h02 q)
            have hp' : p'.IsPath := by
              refine (Walk.cons_isPath_iff h01.symm (.cons h02 q)).mpr ⟨?_, ?_⟩
              · exact (Walk.cons_isPath_iff h02 q).mpr ⟨hq, hx₀_not_q⟩
              · simp only [Walk.support_cons, List.mem_cons, not_or]
                exact ⟨(G.ne_of_adj h01).symm, hx₁_not⟩
            have hmax' : ∀ {u w : V} (r : G.Walk u w), r.IsPath → r.length ≤ p'.length :=
              fun r hr ↦ hmax r hr
            have hsub₁ : ∀ z : V, G.Adj x₁ z → z = x₀ ∨ z = x₂ :=
              fun z hxz ↦ maxPath_start_neighbor_eq hG hp' hmax' hxz
            let S : Set V := {x₀, x₁}
            have hlt : Nat.card ↥Sᶜ < n := hn ▸ natCard_compl_lt_of_mem (Set.mem_insert x₀ {x₁})
            obtain ⟨M', hM', hAcyc'⟩ := ih (Nat.card ↥Sᶜ) hlt rfl (hG.induce Sᶜ)
            let L₀ : G.Subgraph := G.subgraphOfAdj h01
            have hL₀ : L₀.IsMatching := Subgraph.IsMatching.subgraphOfAdj h01
            have hL₀_verts : L₀.verts ⊆ S := by simp [L₀, S]
            have hS_char : ∀ x : V, x ∈ S ↔ (x = x₀ ∨ L₀.Adj x x₀) := by
              intro x
              simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, L₀, subgraphOfAdj_adj,
                Sym2.eq_iff]
              refine ⟨?_, ?_⟩
              · rintro (hx | hx)
                · exact Or.inl hx
                · exact Or.inr (Or.inr ⟨trivial, hx.symm⟩)
              · rintro (hx | ⟨_, h⟩ | ⟨_, hx⟩)
                · exact Or.inl hx
                · exact False.elim (G.ne_of_adj h01 h.symm)
                · exact Or.inr hx.symm
            refine exists_matching_of_collapsed_set hL₀ hL₀_verts hS_char ?_ hM' hAcyc'
            intro s₁ s₂ u₁ u₂ hs₁ hs₂ hu₁ hu₂ hadj₁ hadj₂
            have hu_eq : ∀ {s u : V}, s ∈ S → u ∈ Sᶜ → G.Adj s u → u = x₂ := by
              rintro s u (hs | hs) hu hadj
              · rw [hs] at hadj
                exact (hsub₀ u hadj).resolve_left fun hux₁ ↦
                  hu (hux₁ ▸ Set.mem_insert_of_mem x₀ (Set.mem_singleton x₁))
              · rw [Set.mem_singleton_iff.mp hs] at hadj
                exact (hsub₁ u hadj).resolve_left fun hux₀ ↦
                  hu (hux₀ ▸ Set.mem_insert x₀ {x₁})
            exact (hu_eq hs₁ hu₁ hadj₁).trans (hu_eq hs₂ hu₂ hadj₂).symm
      · obtain ⟨v₀⟩ := ‹Nonempty V›
        let V₁ : Set V := {x : V | G.Reachable v₀ x}
        let V₂ : Set V := V₁ᶜ
        have hv₀₁ : v₀ ∈ V₁ := Reachable.refl v₀
        have hV₂_ne : V₂.Nonempty := by
          by_contra h_empty
          rw [Set.not_nonempty_iff_eq_empty] at h_empty
          have hall : ∀ x : V, G.Reachable v₀ x := fun x ↦ by
            by_contra hx
            exact Set.notMem_empty x (h_empty ▸ hx)
          exact hconn ⟨fun x y ↦ (hall x).symm.trans (hall y)⟩
        obtain ⟨w₀, hw₀⟩ := hV₂_ne
        have hlt₁ : Nat.card ↥V₁ < n := by
          have := natCard_compl_lt_of_mem (S := V₂) hw₀
          rwa [compl_compl, hn] at this
        have hlt₂ : Nat.card ↥V₂ < n := hn ▸ natCard_compl_lt_of_mem hv₀₁
        obtain ⟨M₁, hM₁, hF₁⟩ := ih (Nat.card ↥V₁) hlt₁ rfl (hG.induce V₁)
        obtain ⟨M₂, hM₂, hF₂⟩ := ih (Nat.card ↥V₂) hlt₂ rfl (hG.induce V₂)
        let L₁ : G.Subgraph := M₁.map (Embedding.induce V₁).toHom
        let L₂ : G.Subgraph := M₂.map (Embedding.induce V₂).toHom
        have hL₁_verts : L₁.verts ⊆ V₁ := by rintro _ ⟨a, _, rfl⟩; exact a.2
        have hL₂_verts : L₂.verts ⊆ V₂ := by rintro _ ⟨a, _, rfl⟩; exact a.2
        have hdisj : Disjoint V₁ V₂ := disjoint_compl_right
        have hcov : V₁ ∪ V₂ = Set.univ := Set.union_compl_self V₁
        have hsup_disj : Disjoint L₁.support L₂.support :=
          hdisj.mono (L₁.support_subset_verts.trans hL₁_verts)
            (L₂.support_subset_verts.trans hL₂_verts)
        let M : G.Subgraph := L₁ ⊔ L₂
        have hM : M.IsMatching :=
          (hM₁.map _ Subtype.val_injective).sup (hM₂.map _ Subtype.val_injective) hsup_disj
        let s := matchingSetoid M hM
        have hsat₁ : ∀ ⦃x y : V⦄, M.Adj x y → x ∈ V₁ → y ∈ V₁ := by
          rintro x y (⟨a, b, _, rfl, rfl⟩ | ⟨a, _, _, rfl, _⟩) hx₁
          · exact b.2
          · exact False.elim (a.2 hx₁)
        have hsat₂ : ∀ ⦃x y : V⦄, M.Adj x y → x ∈ V₂ → y ∈ V₂ := by
          rintro x y (⟨a, _, _, rfl, _⟩ | ⟨a, b, _, rfl, rfl⟩) hx₂
          · exact False.elim (hx₂ a.2)
          · exact b.2
        have hadj₁ : ∀ a b : ↥V₁, M₁.Adj a b ↔ M.Adj a.1 b.1 := fun a b ↦ by
          refine ⟨fun h ↦ Or.inl ⟨a, b, h, rfl, rfl⟩, ?_⟩
          rintro (⟨a', b', hab, ha, hb⟩ | ⟨a', _, _, ha, _⟩)
          · rwa [Subtype.ext ha, Subtype.ext hb] at hab
          · have ha_eq : a'.1 = a.1 := ha
            exact False.elim (a'.2 (ha_eq.symm ▸ a.2))
        have hadj₂ : ∀ a b : ↥V₂, M₂.Adj a b ↔ M.Adj a.1 b.1 := fun a b ↦ by
          refine ⟨fun h ↦ Or.inr ⟨a, b, h, rfl, rfl⟩, ?_⟩
          rintro (⟨a', _, _, ha, _⟩ | ⟨a', b', hab, ha, hb⟩)
          · have ha_eq : a'.1 = a.1 := ha
            exact False.elim (a.2 (ha_eq ▸ a'.2))
          · rwa [Subtype.ext ha, Subtype.ext hb] at hab
        have hWcov : Quotient.mk s '' V₁ ∪ Quotient.mk s '' V₂ = Set.univ := by
          ext c
          simp only [Set.mem_union, Set.mem_univ, iff_true]
          induction c using Quotient.inductionOn with | h x =>
          exact (hcov.symm ▸ Set.mem_univ x : x ∈ V₁ ∪ V₂).imp
            (fun hx₁ ↦ ⟨x, hx₁, rfl⟩) (fun hx₂ ↦ ⟨x, hx₂, rfl⟩)
        refine ⟨M, hM, isAcyclic_of_partition_no_cross hWcov
          (isAcyclic_induce_image_contractMatching hM hsat₁ hM₁ hadj₁ hF₁)
          (isAcyclic_induce_image_contractMatching hM hsat₂ hM₂ hadj₂ hF₂) ?_⟩
        rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hadj
        obtain ⟨_, x, y, hxy, hxu₁, hyu₂⟩ := contractMatching_adj_iff.mp hadj
        have hxV₁ : x ∈ V₁ :=
          (matchingQuotient_mk_eq_iff.mp hxu₁.symm).elim (fun h ↦ h ▸ hu₁) fun h ↦ hsat₁ h hu₁
        have hyV₂ : y ∈ V₂ :=
          (matchingQuotient_mk_eq_iff.mp hyu₂.symm).elim (fun h ↦ h ▸ hu₂) fun h ↦ hsat₂ h hu₂
        exact hyV₂ (hxV₁.trans hxy.reachable)

/-- Every finite triangle-forest `G` has a matching `M` whose contraction `G / M` is a forest
(`IsAcyclic`). -/
theorem triangleForest_exists_matching_contractMatching_isAcyclic {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsTriangleForest) :
    ∃ (M : G.Subgraph) (hM : M.IsMatching), (contractMatching G M hM).IsAcyclic :=
  triangleForest_matching_aux (Nat.card V) rfl hG

/-! ### Planar Matching Contraction into Two Induced Forests -/

/-- Every finite topologically planar graph `G` has a matching `M` such that `G / M` admits a
binary vertex partition into two induced forests. -/
theorem planar_exists_matching_partition_isAcyclic {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) :
    ∃ (M : G.Subgraph) (hM : M.IsMatching)
      (W₁ W₂ : Set (Quotient (matchingSetoid M hM))),
      Disjoint W₁ W₂ ∧ W₁ ∪ W₂ = Set.univ ∧
        ((contractMatching G M hM).induce W₁).IsAcyclic ∧
        ((contractMatching G M hM).induce W₂).IsAcyclic := by
  obtain ⟨V₁, V₂, hdisj, hcov, hTF₁, hTF₂⟩ := planar_exists_partition_isTriangleForest hG
  obtain ⟨M₁, hM₁, hF₁⟩ := triangleForest_exists_matching_contractMatching_isAcyclic hTF₁
  obtain ⟨M₂, hM₂, hF₂⟩ := triangleForest_exists_matching_contractMatching_isAcyclic hTF₂
  exact exists_contractMatching_partition_isAcyclic G V₁ V₂ hdisj hcov M₁ hM₁ hF₁ M₂ hM₂ hF₂

/-! ### $2$-Apex, $k$-Apex, and Planar Strong-Product Decompositions -/

private lemma isContained_strongProd_left {A B C : Type*} {G₁ : SimpleGraph A}
    {G₂ : SimpleGraph B} (h : G₁ ⊑ G₂) (K : SimpleGraph C) :
    G₁ ⊠ K ⊑ G₂ ⊠ K := by
  obtain ⟨f⟩ := h
  refine ⟨⟨⟨Prod.map f id, ?_⟩, f.injective.prodMap Function.injective_id⟩⟩
  intro x y hadj
  obtain ⟨hne, h1, h2⟩ := strongProd_adj.mp hadj
  exact strongProd_adj.mpr ⟨(f.injective.prodMap Function.injective_id).ne hne,
    h1.imp (congrArg f) f.toHom.map_adj, h2⟩

/-- Every finite `2`-apex graph `G` is contained in `H₁ ⊠ H₂ ⊠ completeGraph (Fin 2)` for some
finite apex-forests `H₁` and `H₂`. -/
theorem twoApex_contained_strongProd_apexForest {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : IsKApex G 2) :
    ∃ (W₁ W₂ : Type u) (_ : Finite W₁) (_ : Finite W₂)
      (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂),
      IsApexForest H₁ ∧ IsApexForest H₂ ∧
        (G ⊑ H₁ ⊠ H₂ ⊠ completeGraph (Fin 2)) := by
  classical
  obtain ⟨A, hAfin, hAcard, hAplan⟩ := isKApex_iff.mp hG
  have : Fintype ↥A := hAfin.fintype
  have hcard_le : Fintype.card ↥A ≤ Fintype.card (Fin 2) := by
    have heq : A.ncard = Fintype.card ↥A := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [Fintype.card_fin, ← heq]
    exact hAcard
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  let Gext : SimpleGraph (↥Aᶜ ⊕ ULift.{u} (Fin 2)) :=
    { Adj := fun u w ↦ match u, w with
        | .inl x, .inl y => G.Adj x.1 y.1
        | .inl _, .inr _ => True
        | .inr _, .inl _ => True
        | .inr i, .inr j => i ≠ j
      symm := ⟨fun u w h ↦ by
        cases u <;> cases w
        · exact h.symm
        · trivial
        · trivial
        · exact h.symm⟩
      loopless := ⟨fun u h ↦ by
        cases u with
        | inl x => exact G.loopless.irrefl x.1 h
        | inr _ => exact h rfl⟩ }
  let emb : V → ↥Aᶜ ⊕ ULift.{u} (Fin 2) := fun v ↦
    if hv : v ∈ A then .inr (ULift.up (ι ⟨v, hv⟩)) else .inl ⟨v, hv⟩
  have hemb_inj : Function.Injective emb := by
    intro v w hvw
    dsimp only [emb] at hvw
    by_cases hv : v ∈ A <;> by_cases hw : w ∈ A <;> simp only [hv, hw, ↓reduceDIte] at hvw
    · exact congrArg Subtype.val (ι.injective (ULift.up.inj (_root_.Sum.inr.inj hvw)))
    · exact nomatch hvw
    · exact nomatch hvw
    · exact congrArg Subtype.val (_root_.Sum.inl.inj hvw)
  have hG_cont : G ⊑ Gext := by
    refine ⟨⟨⟨emb, ?_⟩, hemb_inj⟩⟩
    intro v w hadj
    have hvw : v ≠ w := G.ne_of_adj hadj
    dsimp only [emb]
    by_cases hv : v ∈ A <;> by_cases hw : w ∈ A <;> simp only [hv, hw, ↓reduceDIte, Gext]
    · exact ULift.up_injective.ne (ι.injective.ne (Subtype.coe_ne_coe.mp hvw))
    · exact hadj
  let a : ↥Aᶜ ⊕ ULift.{u} (Fin 2) := .inr (ULift.up 0)
  let b : ↥Aᶜ ⊕ ULift.{u} (Fin 2) := .inr (ULift.up 1)
  have hab : Gext.Adj a b := fun h ↦ by cases h
  let U : Set (↥Aᶜ ⊕ ULift.{u} (Fin 2)) := ({a, b}ᶜ : Set (↥Aᶜ ⊕ ULift.{u} (Fin 2)))
  have hnot_inr : ∀ j : ULift.{u} (Fin 2), _root_.Sum.inr j ∉ U := by
    rintro ⟨j⟩ hjU
    apply hjU
    have hj_lt : j.val < 2 := j.isLt
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact Set.mem_insert a {b}
    · exact Set.mem_insert_of_mem a (Set.mem_singleton b)
  let e_ind : Gext.induce U ≃g G.induce Aᶜ :=
    { toFun := fun u ↦ match u with
        | ⟨.inl x, _⟩ => x
        | ⟨.inr j, hj⟩ => False.elim (hnot_inr j hj)
      invFun := fun x ↦ ⟨.inl x, by
        rintro (h | h)
        · exact nomatch h
        · exact nomatch h⟩
      left_inv := fun ⟨u, hu⟩ ↦ by
        cases u with
        | inl _ => rfl
        | inr j => exact False.elim (hnot_inr j hu)
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨u, hu⟩ ⟨w, hw⟩
        cases u with
        | inr j => exact False.elim (hnot_inr j hu)
        | inl x =>
          cases w with
          | inr j => exact False.elim (hnot_inr j hw)
          | inl y => exact Iff.rfl }
  have hG'_plan : (Gext.induce U).IsTopologicallyPlanar :=
    e_ind.isTopologicallyPlanar_iff.mpr hAplan
  obtain ⟨M', hM', W₁, W₂, hWdisj, hWcov, hF₁, hF₂⟩ :=
    planar_exists_matching_partition_isAcyclic hG'_plan
  obtain ⟨M, hM, hGM_cone⟩ := exists_contractMatching_contained_coneGraph_of_adj hab M' hM'
  let H₁ := coneGraph ((contractMatching (Gext.induce U) M' hM').induce W₁)
  let H₂ := coneGraph ((contractMatching (Gext.induce U) M' hM').induce W₂)
  have hcone_prod : coneGraph (contractMatching (Gext.induce U) M' hM') ⊑ H₁ ⊠ H₂ :=
    coneGraph_contained_strongProd _ W₁ W₂ hWdisj hWcov
  have hcont_all : G ⊑ H₁ ⊠ H₂ ⊠ completeGraph (Fin 2) :=
    hG_cont.trans ((contained_contractMatching_strongProd_completeGraph_two Gext M hM).trans
      (isContained_strongProd_left (hGM_cone.trans hcone_prod) (completeGraph (Fin 2))))
  exact ⟨Option ↥W₁, Option ↥W₂, inferInstance, inferInstance, H₁, H₂,
    coneGraph_isApexForest_of_isAcyclic hF₁, coneGraph_isApexForest_of_isAcyclic hF₂, hcont_all⟩

/-- Every finite `k`-apex graph `G` is contained in
`H₁ ⊠ H₂ ⊠ completeGraph (Fin (max k 2))` for some finite apex-forests `H₁` and `H₂`. -/
theorem kApex_contained_strongProd_apexForest {V : Type u} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hG : IsKApex G k) :
    ∃ (W₁ W₂ : Type u) (_ : Finite W₁) (_ : Finite W₂)
      (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂),
      IsApexForest H₁ ∧ IsApexForest H₂ ∧
        (G ⊑ H₁ ⊠ H₂ ⊠ completeGraph (Fin (max k 2))) := by
  classical
  obtain ⟨A, hAfin, hAcard, hAplan⟩ := isKApex_iff.mp hG
  let m : ℕ := max k 2
  have : Fintype ↥A := hAfin.fintype
  have hcard_le : Fintype.card ↥A ≤ Fintype.card (Fin m) := by
    have heq : A.ncard = Fintype.card ↥A := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hkm : k ≤ m := le_max_left k 2
    rw [Fintype.card_fin]
    omega
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  obtain ⟨M', hM', W₁, W₂, hWdisj, hWcov, hF₁, hF₂⟩ :=
    planar_exists_matching_partition_isAcyclic hAplan
  let s' := matchingSetoid M' hM'
  let π : ↥Aᶜ → Quotient s' := Quotient.mk s'
  have h2m : 2 ≤ m := le_max_right k 2
  let side : ↥Aᶜ → Fin m := fun x ↦
    Fin.castLE h2m (if x = Quotient.out (π x) then 0 else 1)
  let φ : V → Option (Quotient s') × Fin m := fun v ↦
    if hv : v ∈ A then (none, ι ⟨v, hv⟩) else (some (π ⟨v, hv⟩), side ⟨v, hv⟩)
  have hφ_inj : Function.Injective φ := by
    intro v w hvw
    dsimp only [φ] at hvw
    by_cases hv : v ∈ A <;> by_cases hw : w ∈ A <;> simp only [hv, hw, ↓reduceDIte] at hvw
    · exact congrArg Subtype.val (ι.injective (congrArg Prod.snd hvw))
    · exact False.elim (Option.some_ne_none _ (congrArg Prod.fst hvw).symm)
    · exact False.elim (Option.some_ne_none _ (congrArg Prod.fst hvw))
    · let xv : ↥Aᶜ := ⟨v, hv⟩
      let xw : ↥Aᶜ := ⟨w, hw⟩
      have hπ : π xv = π xw := Option.some.inj (congrArg Prod.fst hvw)
      have hside : (if xv = Quotient.out (π xv) then (0 : Fin 2) else 1) =
          if xw = Quotient.out (π xw) then 0 else 1 :=
        Fin.castLE_injective h2m (congrArg Prod.snd hvw)
      have hout : Quotient.out (π xv) = Quotient.out (π xw) := congrArg Quotient.out hπ
      have hxv_eq : xv = xw := by
        by_cases h1 : xv = Quotient.out (π xv) <;> by_cases h2 : xw = Quotient.out (π xw)
        · exact h1.trans (hout.trans h2.symm)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2] at hside
          exact nomatch hside
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at hside
          exact nomatch hside
        · have hxr : π xv = π (Quotient.out (π xv)) := (Quotient.out_eq (π xv)).symm
          have hyr : π xw = π (Quotient.out (π xv)) := hπ.symm.trans hxr
          have hMx : M'.Adj xv (Quotient.out (π xv)) :=
            (matchingQuotient_mk_eq_iff.mp hxr).resolve_left h1
          have hMy : M'.Adj xw (Quotient.out (π xv)) :=
            (matchingQuotient_mk_eq_iff.mp hyr).resolve_left (hout ▸ h2)
          exact hM'.eq_of_adj_right hMx hMy
      exact congrArg Subtype.val hxv_eq
  have hG_cone :
      G ⊑ coneGraph (contractMatching (G.induce Aᶜ) M' hM') ⊠ completeGraph (Fin m) := by
    refine ⟨⟨⟨φ, ?_⟩, hφ_inj⟩⟩
    intro v w hadj
    refine strongProd_adj.mpr ⟨hφ_inj.ne (G.ne_of_adj hadj), ?_, eq_or_ne (φ v).2 (φ w).2⟩
    have hfst : ∀ x : V, (φ x).1 = if hx : x ∈ A then none else some (π ⟨x, hx⟩) := fun x ↦ by
      dsimp only [φ]
      split_ifs <;> rfl
    rw [hfst v, hfst w]
    split_ifs with hv hw hw
    · exact Or.inl rfl
    · exact Or.inr (coneGraph_adj_none_some _ _)
    · exact Or.inr (coneGraph_adj_some_none _ _)
    · by_cases hπ : π ⟨v, hv⟩ = π ⟨w, hw⟩
      · exact Or.inl (congrArg Option.some hπ)
      · exact Or.inr ((coneGraph_adj_some_some _ _ _).mpr
          (contractMatching_adj_iff.mpr ⟨hπ, ⟨v, hv⟩, ⟨w, hw⟩, hadj, rfl, rfl⟩))
  let H₁ := coneGraph ((contractMatching (G.induce Aᶜ) M' hM').induce W₁)
  let H₂ := coneGraph ((contractMatching (G.induce Aᶜ) M' hM').induce W₂)
  have hcone_prod : coneGraph (contractMatching (G.induce Aᶜ) M' hM') ⊑ H₁ ⊠ H₂ :=
    coneGraph_contained_strongProd _ W₁ W₂ hWdisj hWcov
  exact ⟨Option ↥W₁, Option ↥W₂, inferInstance, inferInstance, H₁, H₂,
    coneGraph_isApexForest_of_isAcyclic hF₁, coneGraph_isApexForest_of_isAcyclic hF₂,
    hG_cone.trans (isContained_strongProd_left hcone_prod (completeGraph (Fin m)))⟩

/-- Every finite topologically planar graph `G` is contained in
`H₁ ⊠ H₂ ⊠ completeGraph (Fin 2)` for some finite graphs `H₁` and `H₂` of treewidth at most
`2`. -/
theorem planar_contained_strongProd_treewidth_le_two {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) :
    ∃ (W₁ W₂ : Type u) (_ : Finite W₁) (_ : Finite W₂)
      (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂),
      H₁.treewidth ≤ 2 ∧ H₂.treewidth ≤ 2 ∧
        (G ⊑ H₁ ⊠ H₂ ⊠ completeGraph (Fin 2)) := by
  obtain ⟨W₁, W₂, hW₁, hW₂, H₁, H₂, hAF₁, hAF₂, hcont⟩ :=
    twoApex_contained_strongProd_apexForest
      ((IsTopologicallyPlanar.isKApex_zero hG).mono (by omega))
  exact ⟨W₁, W₂, hW₁, hW₂, H₁, H₂, hAF₁.treewidth_le_two, hAF₂.treewidth_le_two, hcont⟩

/-- The complete graph $K_6$ on `Fin 6` is `2`-apex (deleting `{4, 5}` leaves $K_4$, which is
topologically planar) yet is not topologically planar. -/
theorem isKApex_two_completeGraph_fin6 :
    IsKApex (completeGraph (Fin 6)) 2 ∧ ¬ (completeGraph (Fin 6)).IsTopologicallyPlanar := by
  refine ⟨?_, fun h ↦
    not_isWagnerPlanar_completeGraph_of_five_le (by omega : 5 ≤ 6)
      (isTopologicallyPlanar_iff_isWagnerPlanar.mp h)⟩
  let A : Set (Fin 6) := {4, 5}
  refine isKApex_iff.mpr ⟨A, Set.toFinite A, (Set.ncard_insert_le _ _).trans (by simp), ?_⟩
  have hcard : Nat.card ↥Aᶜ ≤ 4 := by
    let f : ↥Aᶜ → Fin 4 := fun x ↦ ⟨x.1.val, by
      have hx := x.2
      have hlt := x.1.isLt
      simp only [A, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.ext_iff] at hx
      omega⟩
    have hf_inj : Function.Injective f := fun x y hxy ↦ by
      have hval : (f x).val = (f y).val := congrArg Fin.val hxy
      exact Subtype.ext (Fin.ext hval)
    simpa using Nat.card_le_card_of_injective f hf_inj
  exact (isStraightLinePlanar_of_card_le_four _ hcard).isTopologicallyPlanar

end Papers.arxiv_2411_00343
