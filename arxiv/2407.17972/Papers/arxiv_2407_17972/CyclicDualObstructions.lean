/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Meike Weiß and Alice C. Niemeyer, "Strong Embeddings of 3-Connected Cubic Planar Graphs on
Surfaces of non-negative Euler Characteristic", arXiv:2407.17972 (Discrete Mathematics &
Theoretical Computer Science, vol. 28:3, 2026, dmtcs:16872, DOI: 10.46298/dmtcs.16872),
https://arxiv.org/abs/2407.17972. Original paper copyright (c) 2024-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SurfaceEmbedding.CyclicConnectivity
public import PaperLib.Combinatorics.SurfaceEmbedding.FourCliqueBound
public import Papers.arxiv_2407_17972.ReembeddingDefs
public import Papers.arxiv_2407_17972.TargetInvariants

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Cyclic Connectivity Dual Obstructions and Four-Clique Bounds

This module proves the dual-graph obstruction theorems and four-clique upper bound from Section 4
of `arXiv:2407.17972` under standard Lean axioms:

1. **Dual cycles as primal edge-cuts**: every simple cycle in `dualGraph M` corresponds bijectively
   to a primal edge boundary `G.paEdgeBdy U` (`exists_paEdgeBdy_eq_of_dual_isCycle`).
2. **Projective-plane obstructions**: if `G` is bipartite (`not_isStrongProjective_of_isBipartite`)
   or cyclically `4`-edge connected with at least `5` vertices
   (`not_isStrongProjective_of_isCyclicallyEdgeConnected_four`), then `dualGraph M` contains no
   strong projective-plane target subgraph ($K_4$).
3. **Torus and Klein-bottle obstructions**: if `G` is cyclically `5`-edge connected with at least
   `5` vertices, every 4-cycle in `dualGraph M` has a dual chord
   (`dualGraph_adj_diag_of_fourCycle`), excluding all strong torus and strong Klein-bottle target
   subgraphs (`not_isStrongTorus_of_isCyclicallyEdgeConnected_five`,
   `not_isStrongKleinBottle_of_isCyclicallyEdgeConnected_five`).
4. **Toroidal existence from a 4-bond**: if `G` is cyclically `4`-edge connected but not
   cyclically `5`-edge connected, a `4`-bond yields a twisted subgraph satisfying
   `Subgraph.IsStrongK2m _ 2` (`exists_isStrongK2m_two_of_cyclically_four_not_five`).
5. **Four-clique upper bound**: `Nat.card M.Face = Nat.card V / 2 + 2` and the bound
   `Nat.card {H : (dualGraph M).Subgraph // Subgraph.IsStrongProjective H} ≤ Nat.card V / 2 - 1`
   (`natCard_isStrongProjective_le_of_cubic`).

## Main declarations

* `Papers.«arxiv-2407.17972».exists_paEdgeBdy_eq_of_dual_isCycle`
* `Papers.«arxiv-2407.17972».not_isStrongProjective_of_isBipartite_cubic`
* `Papers.«arxiv-2407.17972».not_isStrongProjective_of_isCyclicallyEdgeConnected_four`
* `Papers.«arxiv-2407.17972».dualGraph_adj_diag_of_fourCycle`
* `Papers.«arxiv-2407.17972».not_isStrongTorus_of_isCyclicallyEdgeConnected_five`
* `Papers.«arxiv-2407.17972».not_isStrongKleinBottle_of_isCyclicallyEdgeConnected_five`
* `Papers.«arxiv-2407.17972».exists_isStrongK2m_two_of_cyclically_four_not_five`
* `Papers.«arxiv-2407.17972».exists_isStrongTorus_of_cyclically_four_not_five`
* `Papers.«arxiv-2407.17972».two_mul_natCard_face_eq_add_four_of_cubic`
* `Papers.«arxiv-2407.17972».natCard_face_eq_div_two_add_two_of_cubic`
* `Papers.«arxiv-2407.17972».natCard_isStrongProjective_le_of_cubic`

## Source correspondence

* `main_final.tex`: Section 4 (`L520-562`), Corollaries 21 and 22.
-/

public section

namespace Papers.arxiv_2407_17972

open SimpleGraph Equiv Equiv.Perm

/-! ### 1. Dual Cycles, Primal Edge-Boundaries, and Dual Degrees -/

private lemma dualRotMap_faceOf_dualDartBij_eq_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (d₁ d₂ : G.Dart) :
    (dualRotMap hM h3).faceOf (dualDartBij hM h3 d₁) =
      (dualRotMap hM h3).faceOf (dualDartBij hM h3 d₂) ↔ d₁.fst = d₂.fst := by
  rw [RotationMap.faceOf_eq_iff, dualRotMap_facePerm_eq, Equiv.Perm.sameCycle_permCongr,
    M.sameCycle_rot_iff]

private lemma walk_mem_iff_of_edges_disjoint_paEdgeBdy {V : Type*} {G : SimpleGraph V}
    {U : Set V} {a b : V} (p : G.Walk a b)
    (hdisj : ∀ e ∈ p.edges, e ∉ G.paEdgeBdy U) : a ∈ U ↔ b ∈ U := by
  induction p with
  | nil => exact Iff.rfl
  | @cons x y z hxy q ih =>
    have hxy_n : s(x, y) ∉ G.paEdgeBdy U := hdisj s(x, y) (by simp)
    have hstep : x ∈ U ↔ y ∈ U := by
      by_contra hnot
      apply hxy_n
      rw [mem_edgeBoundary_pair]
      refine ⟨hxy, ?_⟩
      by_cases hx : x ∈ U
      · exact Or.inl ⟨hx, fun hy ↦ hnot ⟨fun _ ↦ hy, fun _ ↦ hx⟩⟩
      · exact Or.inr ⟨by by_contra hy; exact hnot ⟨fun h ↦ (hx h).elim, fun h ↦ (hy h).elim⟩, hx⟩
    exact hstep.trans (ih fun e he ↦ hdisj e (by simp [he]))

private lemma exists_paEdgeBdy_eq_of_dual_even_aux {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (E : Set (Sym2 M.Face)) [DecidablePred (· ∈ E)] [Fintype M.Face] [DecidableEq M.Face]
    [DecidableRel (dualGraph M).Adj]
    (hc : vertexBoundaryMap (dualGraph M)
      (fun e : (dualGraph M).edgeSet ↦ if e.1 ∈ E then (1 : ZMod 2) else 0) = 0) :
    ∃ U : Set V,
      (∀ d : G.Dart, d.edge ∈ G.paEdgeBdy U ↔ s(M.faceOf d, M.faceOf d.symm) ∈ E) := by
  have _ : Fintype V := Fintype.ofFinite V
  have hconn : G.Connected := h3.connected (by decide)
  have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦
    let ⟨w, _, _, hadj, _⟩ :=
      RotationMap.exists_two_neighbors_of_twoConnected (isVertexConnected_two_of_three h3)
        (by have := h3.four_le_natCard_of_three; omega) v
    ⟨w, hadj⟩
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨w₀, hw₀⟩ := hnoiso v₀
  have _ : Nonempty G.Dart := ⟨⟨(v₀, w₀), hw₀⟩⟩
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Nonempty (dualGraph M).Dart := ⟨dualDartBij hM h3 ⟨(v₀, w₀), hw₀⟩⟩
  have hconnD : (dualGraph M).Connected := dualGraph_connected M hconn
  have hsD : (dualRotMap hM h3).IsSpherical := dualRotMap_isSpherical hM h3
  obtain ⟨U_face, hU_face⟩ := hsD.exists_faceSet_boundary_eq hconnD hc
  let dartAt : V → G.Dart := fun v ↦ ⟨(v, (hnoiso v).choose), (hnoiso v).choose_spec⟩
  let U : Set V :=
    {v : V | (dualRotMap hM h3).faceOf (dualDartBij hM h3 (dartAt v)) ∈ U_face}
  refine ⟨U, fun d ↦ ?_⟩
  have hmem_iff : ∀ d' : G.Dart, d'.fst ∈ U ↔
      (dualRotMap hM h3).faceOf (dualDartBij hM h3 d') ∈ U_face := fun d' ↦ by
    change (dualRotMap hM h3).faceOf (dualDartBij hM h3 (dartAt d'.fst)) ∈ U_face ↔ _
    rw [← (dualRotMap_faceOf_dualDartBij_eq_iff hM h3 (dartAt d'.fst) d').mpr rfl]
  have hspec := hU_face (dualDartBij hM h3 d)
  have hedge : (dualDartBij hM h3 d).edge = s(M.faceOf d, M.faceOf d.symm) :=
    dualDartBij_edge hM h3 d
  have h1_iff : (if (dualDartBij hM h3 d).edge ∈ E then (1 : ZMod 2) else 0) = 1 ↔
      s(M.faceOf d, M.faceOf d.symm) ∈ E := by
    rw [hedge]; by_cases h : s(M.faceOf d, M.faceOf d.symm) ∈ E <;> simp [h]
  rw [h1_iff, ← dualDartBij_symm_dart, ← hmem_iff d, ← hmem_iff d.symm] at hspec
  rw [hspec, show d.edge = s(d.fst, d.snd) from rfl, mem_edgeBoundary_pair]
  simp only [d.adj, true_and, Set.mem_compl_iff, Dart.fst_symm]
  change (d.fst ∈ U ∧ d.snd ∉ U ∨ d.snd ∈ U ∧ d.fst ∉ U) ↔ (d.fst ∈ U ↔ d.snd ∉ U)
  tauto

/-- Every simple cycle `w` in `dualGraph M` corresponds to a proper nonempty primal edge-cut
`G.paEdgeBdy U` whose boundary edges are the exact primal duals of `w.edges`, with
`(G.paEdgeBdy U).ncard = w.length`. -/
theorem exists_paEdgeBdy_eq_of_dual_isCycle {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    {f₀ : M.Face} {w : (dualGraph M).Walk f₀ f₀} (hw : w.IsCycle) :
    ∃ U : Set V, U.Nonempty ∧ Uᶜ.Nonempty ∧ (G.paEdgeBdy U).ncard = w.length ∧
      ∀ d : G.Dart, d.edge ∈ G.paEdgeBdy U ↔ s(M.faceOf d, M.faceOf d.symm) ∈ w.edges := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Fintype M.Face := Fintype.ofFinite M.Face
  have hnd : w.edges.Nodup := hw.isTrail.edges_nodup
  have hc : vertexBoundaryMap (dualGraph M)
      (fun e : (dualGraph M).edgeSet ↦ if e.1 ∈ w.edges then (1 : ZMod 2) else 0) = 0 := by
    have hpar := vertexBoundaryMap_walkEdgeParity w
    convert hpar using 2
    ext e
    rw [walkEdgeParity_of_edges_nodup w hnd e.1]
    split_ifs <;> rfl
  obtain ⟨U, hU⟩ := exists_paEdgeBdy_eq_of_dual_even_aux hM h3 {e | e ∈ w.edges} hc
  have hU_iff : ∀ d : G.Dart,
      d.edge ∈ G.paEdgeBdy U ↔ s(M.faceOf d, M.faceOf d.symm) ∈ w.edges := fun d ↦ hU d
  have hU_card : (G.paEdgeBdy U).ncard = w.length := by
    let E_primal : Set (Sym2 V) := G.paEdgeBdy U
    have hbij : (fun e : G.edgeSet ↦ (dualEdgeBij hM h3 e).1) ''
        {e : G.edgeSet | e.1 ∈ E_primal} = (w.edges.toFinset : Set (Sym2 M.Face)) := by
      ext e'
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
      constructor
      · rintro ⟨e, heU, rfl⟩
        let d := chooseDart e
        have heq : e = ⟨d.edge, d.edge_mem⟩ := Subtype.ext (chooseDart_edge e).symm
        rw [heq, dualEdgeBij_apply_dart]
        rw [heq] at heU
        exact (hU_iff d).mp heU
      · intro he'
        have he'_edge : e' ∈ (dualGraph M).edgeSet := w.edges_subset_edgeSet he'
        let e := (dualEdgeBij hM h3).symm ⟨e', he'_edge⟩
        have he_eq : (dualEdgeBij hM h3 e).1 = e' :=
          congrArg Subtype.val ((dualEdgeBij hM h3).apply_symm_apply _)
        refine ⟨e, ?_, he_eq⟩
        let d := chooseDart e
        have heq : e = ⟨d.edge, d.edge_mem⟩ := Subtype.ext (chooseDart_edge e).symm
        rw [heq] at he_eq ⊢
        rw [dualEdgeBij_apply_dart] at he_eq
        exact (hU_iff d).mpr (he_eq ▸ he')
    have hval : Subtype.val '' {e : G.edgeSet | e.1 ∈ E_primal} = E_primal := by
      ext e
      constructor
      · rintro ⟨⟨e, _⟩, he, rfl⟩; exact he
      · intro he; exact ⟨⟨e, paEdgeBdy_subset_edgeSet G U he⟩, he, rfl⟩
    have hinj : Function.Injective (fun e : G.edgeSet ↦ (dualEdgeBij hM h3 e).1) :=
      Subtype.val_injective.comp (dualEdgeBij hM h3).injective
    calc (G.paEdgeBdy U).ncard
        = (Subtype.val '' {e : G.edgeSet | e.1 ∈ E_primal}).ncard := by rw [hval]
      _ = {e : G.edgeSet | e.1 ∈ E_primal}.ncard :=
          Set.ncard_image_of_injective _ Subtype.val_injective
      _ = ((fun e : G.edgeSet ↦ (dualEdgeBij hM h3 e).1) ''
            {e : G.edgeSet | e.1 ∈ E_primal}).ncard :=
          (Set.ncard_image_of_injective _ hinj).symm
      _ = (w.edges.toFinset : Set (Sym2 M.Face)).ncard := by rw [hbij]
      _ = w.edges.toFinset.card := Set.ncard_coe_finset _
      _ = w.length := by rw [List.toFinset_card_of_nodup hnd, Walk.length_edges]
  have hne_bd : (G.paEdgeBdy U).Nonempty := by
    have hpos : 0 < (G.paEdgeBdy U).ncard := by
      rw [hU_card]; have := hw.three_le_length; omega
    exact (Set.ncard_pos (Set.toFinite _)).mp hpos
  obtain ⟨e, he⟩ := hne_bd
  induction e using Sym2.ind with | _ x y =>
  obtain ⟨_, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ := mem_edgeBoundary_pair.mp he
  · exact ⟨U, ⟨x, hx⟩, ⟨y, hy⟩, hU_card, hU_iff⟩
  · exact ⟨U, ⟨y, hy⟩, ⟨x, hx⟩, hU_card, hU_iff⟩

/-- For any simple cycle `w` in `dualGraph M` and any face `f ∉ w.support`, we may choose the
primal cut `U` of `w` to be disjoint from every vertex on face `f`. -/
theorem exists_paEdgeBdy_disjoint_face_of_dual_isCycle {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    {f₀ : M.Face} {w : (dualGraph M).Walk f₀ f₀} (hw : w.IsCycle)
    {f : M.Face} (hf : f ∉ w.support) :
    ∃ U : Set V, U.Nonempty ∧ Uᶜ.Nonempty ∧ (G.paEdgeBdy U).ncard = w.length ∧
      (∀ d : G.Dart, d.edge ∈ G.paEdgeBdy U ↔ s(M.faceOf d, M.faceOf d.symm) ∈ w.edges) ∧
      (∀ v : V, M.inFace f v → v ∉ U) := by
  classical
  obtain ⟨U, hU, hUc, hcard, hU_iff⟩ := exists_paEdgeBdy_eq_of_dual_isCycle hM h3 hw
  induction f using Quotient.inductionOn with | _ d₀ =>
  have hdisj : ∀ e ∈ (M.faceCycle d₀).edges, e ∉ G.paEdgeBdy U := by
    intro e he heU
    rw [M.mem_faceCycle_edges_iff] at he
    obtain ⟨d, hd, rfl⟩ := he
    have hmem : s(M.faceOf d, M.faceOf d.symm) ∈ w.edges := (hU_iff d).mp heU
    have hsupp : M.faceOf d ∈ w.support :=
      Walk.fst_mem_support_of_mem_edges w (by simpa [hd] using hmem)
    rw [hd] at hsupp
    exact hf hsupp
  have hconst : ∀ v : V, M.inFace (M.faceOf d₀) v → (v ∈ U ↔ d₀.fst ∈ U) := fun v hv ↦ by
    have hv_supp : v ∈ (M.faceCycle d₀).support := (M.mem_faceCycle_support_iff d₀ v).mpr hv
    set q := (M.faceCycle d₀).takeUntil v hv_supp
    have hq_edges : ∀ e ∈ q.edges, e ∉ G.paEdgeBdy U := fun e he ↦
      hdisj e (Walk.edges_takeUntil_subset_edges (M.faceCycle d₀) hv_supp he)
    exact (walk_mem_iff_of_edges_disjoint_paEdgeBdy q hq_edges).symm
  by_cases hd₀ : d₀.fst ∈ U
  · refine ⟨Uᶜ, hUc, by simpa [compl_compl] using hU,
      by simpa [paEdgeBdy_compl] using hcard,
      fun d ↦ by simpa [paEdgeBdy_compl] using hU_iff d, fun v hv hvc ↦ ?_⟩
    exact hvc ((hconst v hv).mpr hd₀)
  · refine ⟨U, hU, hUc, hcard, hU_iff, fun v hv hvU ↦ ?_⟩
    exact hd₀ ((hconst v hv).mp hvU)

private lemma isCycle_triangle {W : Type*} {K : SimpleGraph W} {a b c : W}
    (hab : K.Adj a b) (hbc : K.Adj b c) (hca : K.Adj c a) :
    (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨⟨?_⟩, by simp, ?_⟩
  · simp [hab.ne, hab.ne.symm, hbc.ne, hca.ne.symm]
  · simp [hbc.ne, hab.ne.symm, hca.ne]

private lemma paEdgeBdy_dual_cycle_of_three_verts {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    {a b c : M.Face} (hab : (dualGraph M).Adj a b) (hbc : (dualGraph M).Adj b c)
    (hca : (dualGraph M).Adj c a) :
    ∃ U : Set V, U.Nonempty ∧ Uᶜ.Nonempty ∧ (G.paEdgeBdy U).ncard = 3 ∧
      ∀ d : G.Dart, d.edge ∈ G.paEdgeBdy U ↔
        s(M.faceOf d, M.faceOf d.symm) = s(a, b) ∨
        s(M.faceOf d, M.faceOf d.symm) = s(b, c) ∨
        s(M.faceOf d, M.faceOf d.symm) = s(c, a) := by
  let w : (dualGraph M).Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))
  have hw : w.IsCycle := isCycle_triangle hab hbc hca
  obtain ⟨U, hU, hUc, hcard, hiff⟩ := exists_paEdgeBdy_eq_of_dual_isCycle hM h3 hw
  refine ⟨U, hU, hUc, by simpa [w] using hcard, fun d ↦ ?_⟩
  rw [hiff d]
  simp [w]

private lemma dual_triangle_cut_disjoint_face {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    {a b c f : M.Face} (hab : (dualGraph M).Adj a b) (hbc : (dualGraph M).Adj b c)
    (hca : (dualGraph M).Adj c a) (hfa : f ≠ a) (hfb : f ≠ b) (hfc : f ≠ c) :
    ∃ U : Set V, U.Nonempty ∧ Uᶜ.Nonempty ∧ (G.paEdgeBdy U).ncard = 3 ∧
      (∀ d : G.Dart, d.edge ∈ G.paEdgeBdy U ↔
        s(M.faceOf d, M.faceOf d.symm) = s(a, b) ∨
        s(M.faceOf d, M.faceOf d.symm) = s(b, c) ∨
        s(M.faceOf d, M.faceOf d.symm) = s(c, a)) ∧
      (∀ v : V, M.inFace f v → v ∉ U) := by
  let w : (dualGraph M).Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))
  have hw : w.IsCycle := isCycle_triangle hab hbc hca
  have hnf : f ∉ w.support := by simp [w, hfa, hfb, hfc]
  obtain ⟨U, hU, hUc, hcard, hiff, hdisj⟩ :=
    exists_paEdgeBdy_disjoint_face_of_dual_isCycle hM h3 hw hnf
  refine ⟨U, hU, hUc, by simpa [w] using hcard, fun d ↦ ?_, hdisj⟩
  rw [hiff d]
  simp [w]

/-! ### 2. Projective-Plane Obstructions ($K_4$-Freeness of `dualGraph M`) -/

private lemma fin4_eq_or_eq_of_ne {i j k l x : Fin 4} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) (hkl : k ≠ l)
    (hxi : x ≠ i) (hxj : x ≠ j) : x = k ∨ x = l := by
  have hcard : ({i, j, k, l} : Finset (Fin 4)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hkl]
    · simp [hkj.symm, hlj.symm]
    · simp [hij, hki.symm, hli.symm]
  have huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard)
  have hx : x ∈ ({i, j, k, l} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact (hxi rfl).elim
  · exact (hxj rfl).elim
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma dualGraph_k4_edge_crosses_cuts {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    {f : Fin 4 → M.Face} (hf : ∀ i j : Fin 4, i ≠ j → (dualGraph M).Adj (f i) (f j)) :
    ∃ W : Fin 4 → Set V,
      (∀ i : Fin 4, (W i).Nonempty ∧ (W i)ᶜ.Nonempty ∧ (G.paEdgeBdy (W i)).ncard = 3) ∧
      Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧
      ∀ ⦃k l : Fin 4⦄, k ≠ l → ∃ u ∈ W k, ∃ v ∈ W l, G.Adj u v := by
  let other3 : Fin 4 → Fin 4 × Fin 4 × Fin 4
    | 0 => (1, 2, 3) | 1 => (0, 2, 3) | 2 => (0, 1, 3) | 3 => (0, 1, 2)
  have hother_ne : ∀ i : Fin 4,
      let (a, b, c) := other3 i
      a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a := by
    intro i; fin_cases i <;> decide
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    by_contra hne'; exact (hf x y hne').ne hxy
  have hcut : ∀ i : Fin 4, ∃ U : Set V,
      U.Nonempty ∧ Uᶜ.Nonempty ∧ (G.paEdgeBdy U).ncard = 3 ∧
      (∀ d : G.Dart, d.edge ∈ G.paEdgeBdy U ↔
        let (a, b, c) := other3 i
        s(M.faceOf d, M.faceOf d.symm) = s(f a, f b) ∨
        s(M.faceOf d, M.faceOf d.symm) = s(f b, f c) ∨
        s(M.faceOf d, M.faceOf d.symm) = s(f c, f a)) ∧
      (∀ v : V, M.inFace (f i) v → v ∉ U) := by
    intro i
    have hne := hother_ne i
    rcases htri : other3 i with ⟨a, b, c⟩
    rw [htri] at hne
    obtain ⟨hai, hbi, hci, hab, hbc, hca⟩ := hne
    exact dual_triangle_cut_disjoint_face hM h3
      (hf a b hab) (hf b c hbc) (hf c a hca)
      (hf_inj.ne hai.symm) (hf_inj.ne hbi.symm) (hf_inj.ne hci.symm)
  let W : Fin 4 → Set V := fun i ↦ (hcut i).choose
  have hW_spec : ∀ i : Fin 4,
      (W i).Nonempty ∧ (W i)ᶜ.Nonempty ∧ (G.paEdgeBdy (W i)).ncard = 3 ∧
      (∀ d : G.Dart, d.edge ∈ G.paEdgeBdy (W i) ↔
        let (a, b, c) := other3 i
        s(M.faceOf d, M.faceOf d.symm) = s(f a, f b) ∨
        s(M.faceOf d, M.faceOf d.symm) = s(f b, f c) ∨
        s(M.faceOf d, M.faceOf d.symm) = s(f c, f a)) ∧
      (∀ v : V, M.inFace (f i) v → v ∉ W i) := fun i ↦ (hcut i).choose_spec
  have hmem_pair_iff : ∀ {i : Fin 4} {d : G.Dart}, d.edge ∈ G.paEdgeBdy (W i) ↔
      ∃ x y : Fin 4, x ≠ y ∧ x ≠ i ∧ y ≠ i ∧
        s(M.faceOf d, M.faceOf d.symm) = s(f x, f y) := by
    intro i d
    rw [(hW_spec i).2.2.2.1 d]
    have htri : ∀ x y : Fin 4, x ≠ y → x ≠ i → y ≠ i →
        let (a, b, c) := other3 i
        s(f x, f y) = s(f a, f b) ∨ s(f x, f y) = s(f b, f c) ∨
          s(f x, f y) = s(f c, f a) := by
      intro x y hxy hxi hyi
      fin_cases i <;> fin_cases x <;> fin_cases y <;> dsimp [other3] <;>
        first
          | exact absurd rfl hxy | exact absurd rfl hxi | exact absurd rfl hyi
          | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
          | exact Or.inl Sym2.eq_swap | exact Or.inr (Or.inl Sym2.eq_swap)
          | exact Or.inr (Or.inr Sym2.eq_swap)
    constructor
    · fin_cases i <;> dsimp [other3]
      · rintro (h | h | h)
        · exact ⟨1, 2, by decide, by decide, by decide, h⟩
        · exact ⟨2, 3, by decide, by decide, by decide, h⟩
        · exact ⟨3, 1, by decide, by decide, by decide, h⟩
      · rintro (h | h | h)
        · exact ⟨0, 2, by decide, by decide, by decide, h⟩
        · exact ⟨2, 3, by decide, by decide, by decide, h⟩
        · exact ⟨3, 0, by decide, by decide, by decide, h⟩
      · rintro (h | h | h)
        · exact ⟨0, 1, by decide, by decide, by decide, h⟩
        · exact ⟨1, 3, by decide, by decide, by decide, h⟩
        · exact ⟨3, 0, by decide, by decide, by decide, h⟩
      · rintro (h | h | h)
        · exact ⟨0, 1, by decide, by decide, by decide, h⟩
        · exact ⟨1, 2, by decide, by decide, by decide, h⟩
        · exact ⟨2, 0, by decide, by decide, by decide, h⟩
    · rintro ⟨x, y, hxy, hxi, hyi, heq⟩
      have hor := htri x y hxy hxi hyi
      rcases hother : other3 i with ⟨a, b, c⟩
      rw [hother] at hor
      dsimp only at hor ⊢
      rcases hor with h | h | h
      · exact Or.inl (heq.trans h)
      · exact Or.inr (Or.inl (heq.trans h))
      · exact Or.inr (Or.inr (heq.trans h))
  have hcomp_pair : ∀ k l : Fin 4, k ≠ l →
      ∃ i j : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> first
      | exact absurd rfl hkl
      | exact ⟨2, 3, by decide⟩ | exact ⟨1, 3, by decide⟩ | exact ⟨1, 2, by decide⟩
      | exact ⟨0, 3, by decide⟩ | exact ⟨0, 2, by decide⟩ | exact ⟨0, 1, by decide⟩
  have hdisj : Pairwise (fun i j ↦ Disjoint (W i) (W j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro v hvi hvj
    obtain ⟨k, l, hkl, hki, hkj, hli, hlj⟩ := hcomp_pair i j hij
    obtain ⟨_, d₀, hd1, hd2⟩ := (dualGraph_adj_iff M).mp (hf k l hkl)
    have hd₀ : s(M.faceOf d₀, M.faceOf d₀.symm) = s(f k, f l) := by rw [hd1, hd2]
    have hd_eq_d0 : ∀ d : G.Dart, d.fst ∈ W i → d.fst ∈ W j →
        (d.snd ∉ W i ∨ d.snd ∉ W j) → d.edge = d₀.edge := by
      intro d hxi hxj hny
      have hnot_face : ∀ {m : Fin 4}, m = i ∨ m = j →
          ¬ (M.faceOf d = f m ∨ M.faceOf d.symm = f m) := by
        intro m hm hor
        have hin : M.inFace (f m) d.fst := by
          rcases hor with h1 | h2
          · exact ⟨d, h1, rfl⟩
          · exact h2 ▸ M.inFace_of_snd
        rcases hm with rfl | rfl
        · exact (hW_spec m).2.2.2.2 d.fst hin hxi
        · exact (hW_spec m).2.2.2.2 d.fst hin hxj
      have hfrom_bdy : ∀ {p : Fin 4}, d.edge ∈ G.paEdgeBdy (W p) →
          (p = i ∨ p = j) → d.edge = d₀.edge := by
        intro p hbd _
        obtain ⟨a, b, hab, hap, hbp, heq⟩ := hmem_pair_iff.mp hbd
        have hnot_eq : ∀ {m : Fin 4}, m = i ∨ m = j → a ≠ m ∧ b ≠ m := by
          intro m hm
          constructor <;> intro hm' <;> apply hnot_face hm
          · have hmemf : f m ∈ s(M.faceOf d, M.faceOf d.symm) := by rw [heq, ← hm']; simp
            simpa [Sym2.mem_iff, eq_comm] using hmemf
          · have hmemf : f m ∈ s(M.faceOf d, M.faceOf d.symm) := by rw [heq, ← hm']; simp
            simpa [Sym2.mem_iff, eq_comm] using hmemf
        have ha_ne := hnot_eq (Or.inl rfl)
        have hb_ne := hnot_eq (Or.inr rfl)
        have ha_kl := fin4_eq_or_eq_of_ne hij hki hkj hli hlj hkl ha_ne.1 hb_ne.1
        have hb_kl := fin4_eq_or_eq_of_ne hij hki hkj hli hlj hkl ha_ne.2 hb_ne.2
        have hpair : s(f a, f b) = s(f k, f l) := by
          rcases ha_kl with rfl | rfl <;> rcases hb_kl with rfl | rfl
          · exact (hab rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hab rfl).elim
        rcases Sym2.eq_iff.mp (heq.trans (hpair.trans hd₀.symm)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hM.edge_eq_of_faceOf_eq h3 h1 h2
        · simpa [Dart.edge_symm] using
            hM.edge_eq_of_faceOf_eq h3 h1 (by simpa using h2)
      rcases hny with hnyi | hnyj
      · exact hfrom_bdy (mem_edgeBoundary_pair.mpr ⟨d.adj, Or.inl ⟨hxi, hnyi⟩⟩) (Or.inl rfl)
      · exact hfrom_bdy (mem_edgeBoundary_pair.mpr ⟨d.adj, Or.inl ⟨hxj, hnyj⟩⟩) (Or.inr rfl)
    have hsub : G.paEdgeBdy (W i ∩ W j) ⊆ {d₀.edge} := by
      intro e he
      induction e using Sym2.ind with | _ x y =>
      obtain ⟨hxy, ⟨⟨hxi, hxj⟩, hny⟩ | ⟨⟨hyi, hyj⟩, hnx⟩⟩ := mem_edgeBoundary_pair.mp he
      · let d : G.Dart := ⟨(x, y), hxy⟩
        have hny' : d.snd ∉ W i ∨ d.snd ∉ W j := by
          by_contra! hall; exact hny ⟨hall.1, hall.2⟩
        exact Set.mem_singleton_iff.mpr (hd_eq_d0 d hxi hxj hny')
      · let d : G.Dart := ⟨(y, x), hxy.symm⟩
        have hnx' : d.snd ∉ W i ∨ d.snd ∉ W j := by
          by_contra! hall; exact hnx ⟨hall.1, hall.2⟩
        exact Set.mem_singleton_iff.mpr (Sym2.eq_swap.trans (hd_eq_d0 d hyi hyj hnx'))
    have hcard_le : (G.paEdgeBdy (W i ∩ W j)).ncard ≤ 1 := by
      have := Set.ncard_le_ncard hsub (Set.finite_singleton d₀.edge)
      simpa using this
    have hne : (W i ∩ W j).Nonempty := ⟨v, hvi, hvj⟩
    have hne_c : (W i ∩ W j)ᶜ.Nonempty := by
      obtain ⟨z, hz⟩ := (hW_spec i).2.1
      exact ⟨z, fun h ↦ hz h.1⟩
    have hge3 := three_le_ncard_paEdgeBdy_of_isVertexConnected_three h3 hne hne_c
    omega
  refine ⟨W, fun i ↦ ⟨(hW_spec i).1, (hW_spec i).2.1, (hW_spec i).2.2.1⟩, hdisj, ?_⟩
  intro k l hkl
  obtain ⟨i, j, hij, hik, hil, hjk, hjl⟩ := hcomp_pair k l hkl
  obtain ⟨_, d, hd1, hd2⟩ := (dualGraph_adj_iff M).mp (hf i j hij)
  have hbd_k : d.edge ∈ G.paEdgeBdy (W k) :=
    hmem_pair_iff.mpr ⟨i, j, hij, hik, hjk, by rw [hd1, hd2]⟩
  have hbd_l : d.edge ∈ G.paEdgeBdy (W l) :=
    hmem_pair_iff.mpr ⟨i, j, hij, hil, hjl, by rw [hd1, hd2]⟩
  obtain ⟨_, ⟨hxk, hyk⟩ | ⟨hyk, hxk⟩⟩ := mem_edgeBoundary_pair.mp hbd_k
  · obtain ⟨_, ⟨hxl, hyl⟩ | ⟨hyl, hxl⟩⟩ := mem_edgeBoundary_pair.mp hbd_l
    · exact False.elim (Set.disjoint_left.mp (hdisj hkl) hxk hxl)
    · exact ⟨d.fst, hxk, d.snd, hyl, d.adj⟩
  · obtain ⟨_, ⟨hxl, hyl⟩ | ⟨hyl, hxl⟩⟩ := mem_edgeBoundary_pair.mp hbd_l
    · exact ⟨d.snd, hyk, d.fst, hxl, d.adj.symm⟩
    · exact False.elim (Set.disjoint_left.mp (hdisj hkl) hyk hyl)

/-- **Corollary 1 (part 1a)**: If `G` is a finite bipartite 3-connected cubic planar graph, then its
dual graph `dualGraph M` contains no strong projective-plane target subgraph ($K_4$). -/
theorem not_isStrongProjective_of_isBipartite_cubic {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) (h3 : G.IsVertexConnected 3)
    {M : RotationMap G} (hM : M.IsSpherical) (hbip : G.IsBipartite)
    (H : (dualGraph M).Subgraph) : ¬ Subgraph.IsStrongProjective H := by
  intro hP
  rw [Subgraph.isStrongProjective_iff] at hP
  obtain ⟨e⟩ := hP
  let f : Fin 4 → M.Face := fun i ↦ (e.symm i).1
  have hf : ∀ i j : Fin 4, i ≠ j → (dualGraph M).Adj (f i) (f j) := fun i j hij ↦
    H.adj_sub (e.symm.map_rel_iff.mpr hij)
  obtain ⟨W, hW, hdisj, hcross⟩ := dualGraph_k4_edge_crosses_cuts hM h3 hf
  obtain ⟨c⟩ := hbip
  let col : V → Bool := fun v ↦ decide (c v = 0)
  have hcol : ∀ {u v : V}, G.Adj u v → col u ≠ col v := by
    intro u v huv heq
    have hne := c.valid huv
    have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases h01 (c u) with hu | hu <;> rcases h01 (c v) with hv | hv <;>
      simp [col, hu, hv] at heq hne
  let b : Fin 4 → Bool := fun i ↦
    (exists_bool_eq_of_bipartite_cubic_paEdgeBdy_three hcubic hcol (hW i).2.2).choose
  have hb_spec : ∀ (i : Fin 4) ⦃u v : V⦄, u ∈ W i → v ∉ W i → G.Adj u v → col u = b i :=
    fun i ↦ (exists_bool_eq_of_bipartite_cubic_paEdgeBdy_three hcubic hcol (hW i).2.2).choose_spec
  have hbinj : Function.Injective b := by
    intro k l hkl
    by_contra hne
    obtain ⟨u, huk, v, hvl, huv⟩ := hcross hne
    have hnu : u ∉ W l := Set.disjoint_left.mp (hdisj hne) huk
    have hnv : v ∉ W k := Set.disjoint_left.mp (hdisj (Ne.symm hne)) hvl
    exact hcol huv ((hb_spec k huk hnv huv).trans (hkl.trans (hb_spec l hvl hnu huv.symm).symm))
  have hcard := Fintype.card_le_of_injective b hbinj
  simp at hcard

private lemma dual_triangle_singleton_of_isCyclicallyEdgeConnected_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) (h4 : G.IsCyclicallyEdgeConnected 4)
    {M : RotationMap G} (hM : M.IsSpherical) {a b c : M.Face}
    (hab : (dualGraph M).Adj a b) (hbc : (dualGraph M).Adj b c)
    (hca : (dualGraph M).Adj c a) :
    ∃ v : V, ∀ d : G.Dart, (d.fst = v ∨ d.snd = v) ↔
      s(M.faceOf d, M.faceOf d.symm) = s(a, b) ∨
      s(M.faceOf d, M.faceOf d.symm) = s(b, c) ∨
      s(M.faceOf d, M.faceOf d.symm) = s(c, a) := by
  obtain ⟨U, hU, hUc, hcard, hiff⟩ := paEdgeBdy_dual_cycle_of_three_verts hM h3 hab hbc hca
  have hmem_sing : ∀ (v : V) (d : G.Dart),
      d.edge ∈ G.paEdgeBdy ({v} : Set V) ↔ d.fst = v ∨ d.snd = v := by
    intro v d
    rw [show d.edge = s(d.fst, d.snd) from rfl, mem_edgeBoundary_pair]
    simp only [d.adj, true_and, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.imp And.left And.left, ?_⟩
    rintro (h | h)
    · exact Or.inl ⟨h, fun h2 ↦ d.fst_ne_snd (h.trans h2.symm)⟩
    · exact Or.inr ⟨h, fun h1 ↦ d.fst_ne_snd (h1.trans h.symm)⟩
  rcases not_hasCycleInSet_or_compl_of_isCyclicallyEdgeConnected h4
      (by omega : (G.paEdgeBdy U).ncard < 4) with hU_acyc | hUc_acyc
  · have h1 := ncard_eq_one_of_cubic_of_not_hasCycleInSet_of_paEdgeBdy_le_three
      hcubic hU hU_acyc (by omega)
    obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp h1
    exact ⟨v, fun d ↦ (hmem_sing v d).symm.trans (hiff d)⟩
  · have h1 := ncard_eq_one_of_cubic_of_not_hasCycleInSet_of_paEdgeBdy_le_three
      hcubic hUc hUc_acyc (by rw [paEdgeBdy_compl]; omega)
    obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp h1
    refine ⟨v, fun d ↦ (hmem_sing v d).symm.trans ?_⟩
    rw [← hv, paEdgeBdy_compl]
    exact hiff d

private lemma dualGraph_not_fourClique_of_cyclically_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) (h4 : G.IsCyclicallyEdgeConnected 4) (hV : 5 ≤ Nat.card V)
    {M : RotationMap G} (hM : M.IsSpherical) {f : Fin 4 → M.Face}
    (hf : ∀ i j : Fin 4, i ≠ j → (dualGraph M).Adj (f i) (f j)) : False := by
  classical
  obtain ⟨W, hW, hdisj, hcross⟩ := dualGraph_k4_edge_crosses_cuts hM h3 hf
  have hW_sing : ∀ i : Fin 4, ∃ w : V, W i = {w} := fun i ↦ by
    have hlt : (G.paEdgeBdy (W i)).ncard < 4 := by rw [(hW i).2.2]; decide
    rcases not_hasCycleInSet_or_compl_of_isCyclicallyEdgeConnected h4 hlt with h1 | h2
    · exact Set.ncard_eq_one.mp
        (ncard_eq_one_of_cubic_of_not_hasCycleInSet_of_paEdgeBdy_le_three hcubic (hW i).1 h1
          (by rw [(hW i).2.2]))
    · exfalso
      have hc1 : (W i)ᶜ.ncard = 1 :=
        ncard_eq_one_of_cubic_of_not_hasCycleInSet_of_paEdgeBdy_le_three hcubic (hW i).2.1 h2
          (by rw [paEdgeBdy_compl, (hW i).2.2])
      obtain ⟨j₁, j₂, hj1i, hj2i, hj12⟩ :
          ∃ j₁ j₂ : Fin 4, j₁ ≠ i ∧ j₂ ≠ i ∧ j₁ ≠ j₂ := by
        fin_cases i
        · exact ⟨1, 2, by decide⟩
        · exact ⟨0, 2, by decide⟩
        · exact ⟨0, 1, by decide⟩
        · exact ⟨0, 1, by decide⟩
      obtain ⟨u₁, hu₁⟩ := (hW j₁).1
      obtain ⟨u₂, hu₂⟩ := (hW j₂).1
      have hu1c : u₁ ∈ (W i)ᶜ := Set.disjoint_left.mp (hdisj hj1i) hu₁
      have hu2c : u₂ ∈ (W i)ᶜ := Set.disjoint_left.mp (hdisj hj2i) hu₂
      have hune : u₁ ≠ u₂ := fun heq ↦ Set.disjoint_left.mp (hdisj hj12) hu₁ (heq ▸ hu₂)
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hc1
      rw [hz] at hu1c hu2c
      exact hune (hu1c.trans hu2c.symm)
  let w : Fin 4 → V := fun i ↦ (hW_sing i).choose
  have hw_eq : ∀ i : Fin 4, W i = {w i} := fun i ↦ (hW_sing i).choose_spec
  have hw_inj : Function.Injective w := fun i j hij ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne)
      (by rw [hw_eq i]; rfl) (by rw [hw_eq j, ← hij]; rfl)
  have hw_adj : ∀ {i j : Fin 4}, i ≠ j → G.Adj (w i) (w j) := fun hij ↦ by
    obtain ⟨u, hu, v, hv, hadj⟩ := hcross hij
    rw [hw_eq _] at hu
    rw [hw_eq _] at hv
    simp only [Set.mem_singleton_iff] at hu hv
    rwa [← hu, ← hv]
  let S : Finset V := Finset.univ.image w
  have hS_closed : ∀ ⦃u v : V⦄, u ∈ S → G.Adj u v → v ∈ S := by
    intro u v hu huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    have hsub : (Finset.univ.erase i).image w ⊆ G.neighborFinset (w i) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact (G.mem_neighborFinset _ _).mpr (hw_adj (Finset.ne_of_mem_erase hj).symm)
    have hcard_eq : ((Finset.univ.erase i).image w).card = (G.neighborFinset (w i)).card := by
      rw [Finset.card_image_of_injective _ hw_inj,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
        G.card_neighborFinset_eq_degree, hcubic.degree_eq (w i)]
    have heq : (Finset.univ.erase i).image w = G.neighborFinset (w i) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hvN : v ∈ (Finset.univ.erase i).image w := heq ▸ (G.mem_neighborFinset _ _).mpr huv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvN
    exact Finset.mem_image_of_mem w (Finset.mem_univ j)
  have hbd_emp : G.paEdgeBdy (S : Set V) = ∅ := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Set.mem_empty_iff_false, iff_false]
    intro he
    obtain ⟨hxy, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ := mem_edgeBoundary_pair.mp he
    · exact hy (hS_closed hx hxy)
    · exact hx (hS_closed hy hxy.symm)
  have hS_univ : (S : Set V) = Set.univ := by
    by_contra hne
    have hne_c : (S : Set V)ᶜ.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ hne (Set.compl_empty_iff.mp h)
    have hne_S : (S : Set V).Nonempty := ⟨w 0, Finset.mem_image_of_mem w (Finset.mem_univ 0)⟩
    have hge3 := three_le_ncard_paEdgeBdy_of_isVertexConnected_three h3 hne_S hne_c
    rw [hbd_emp, Set.ncard_empty] at hge3
    omega
  have hle4 : Fintype.card V ≤ 4 := by
    have hc := congrArg Set.ncard hS_univ
    rw [Set.ncard_coe_finset, Set.ncard_univ, Nat.card_eq_fintype_card] at hc
    have himg : S.card ≤ 4 := by
      dsimp only [S]
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin 4))) (f := w)
    omega
  rw [Nat.card_eq_fintype_card] at hV
  omega

/-- **Corollary 1 (part 1b)**: If `G` is a finite cyclically `4`-edge connected 3-connected cubic
planar graph with at least `5` vertices, then `dualGraph M` contains no strong projective-plane
target subgraph ($K_4$). -/
theorem not_isStrongProjective_of_isCyclicallyEdgeConnected_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) (h4 : G.IsCyclicallyEdgeConnected 4) (hV : 5 ≤ Nat.card V)
    {M : RotationMap G} (hM : M.IsSpherical) (H : (dualGraph M).Subgraph) :
    ¬ Subgraph.IsStrongProjective H := by
  intro hP
  rw [Subgraph.isStrongProjective_iff] at hP
  obtain ⟨e⟩ := hP
  exact dualGraph_not_fourClique_of_cyclically_four hcubic h3 h4 hV hM
    (fun i j hij ↦ H.adj_sub (e.symm.map_rel_iff.mpr hij))

/-! ### 3. Torus and Klein-Bottle Obstructions under Cyclic `5`-Edge Connectivity -/

private lemma rot_pow_three_eq_of_degree_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : RotationMap G) {u : V} (hdeg : G.degree u = 3)
    (d : G.Dart) (hd : d.fst = u) :
    M.rot d ≠ d ∧ M.rot (M.rot d) ≠ d ∧ M.rot (M.rot d) ≠ M.rot d ∧
      M.rot (M.rot (M.rot d)) = d := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let Du := {d' : G.Dart // d'.fst = u}
  let e : Du ≃ G.neighborFinset u :=
    { toFun := fun d' ↦ ⟨d'.1.snd, (G.mem_neighborFinset u d'.1.snd).mpr (by
        have hadj := d'.1.adj; rw [d'.2] at hadj; exact hadj)⟩
      invFun := fun w ↦ ⟨⟨(u, w.1), (G.mem_neighborFinset u w.1).mp w.2⟩, rfl⟩
      left_inv := fun ⟨d', hd'⟩ ↦ Subtype.ext (Dart.ext _ _ (Prod.ext hd'.symm rfl))
      right_inv := fun _ ↦ rfl }
  have hcard3 : Fintype.card Du = 3 := by
    rw [Fintype.card_congr e, Fintype.card_coe, G.card_neighborFinset_eq_degree, hdeg]
  have h_ne1 : M.rot d ≠ d := by
    intro h1
    have hz : ∀ k : ℤ, (M.rot ^ k) d = d := by
      intro k
      induction k using Int.induction_on with
      | zero => rfl
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + n by ring, zpow_add, zpow_one, Perm.mul_apply, ih, h1]
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih]
        exact M.rot.injective (by simpa using h1.symm)
    have hsub : ∀ x : Du, x = ⟨d, hd⟩ := fun x ↦ by
      obtain ⟨k, hk⟩ := M.sameCycle_rot (hd.trans x.2.symm)
      exact Subtype.ext (hk.symm.trans (hz k))
    have hle1 : Fintype.card Du ≤ 1 := by
      rw [Fintype.card_le_one_iff_subsingleton]; exact ⟨fun a b ↦ (hsub a).trans (hsub b).symm⟩
    omega
  have h_ne2 : M.rot (M.rot d) ≠ d := by
    intro h2
    have hz : ∀ k : ℤ, (M.rot ^ k) d = d ∨ (M.rot ^ k) d = M.rot d := by
      intro k
      induction k using Int.induction_on with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + n by ring, zpow_add, zpow_one, Perm.mul_apply]
        rcases ih with h | h
        · exact Or.inr (congrArg M.rot h)
        · exact Or.inl (by rw [h, h2])
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        rcases ih with h | h
        · exact Or.inr (by rw [h]; exact M.rot.injective (by simpa using h2.symm))
        · exact Or.inl (by rw [h]; simp)
    have hsub : Finset.univ ⊆ ({⟨d, hd⟩, ⟨M.rot d, (M.fst_rot d).trans hd⟩} : Finset Du) := by
      intro x _
      obtain ⟨k, hk⟩ := M.sameCycle_rot (hd.trans x.2.symm)
      rcases hz k with h | h
      · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext (hk.symm.trans h)))
      · exact Finset.mem_insert_of_mem
          (Finset.mem_singleton.mpr (Subtype.ext (hk.symm.trans h)))
    have hle2 : Fintype.card Du ≤ 2 :=
      (Finset.card_le_card hsub).trans (Finset.card_le_two)
    omega
  have h_ne12 : M.rot (M.rot d) ≠ M.rot d := M.rot.injective.ne h_ne1
  let x₀ : Du := ⟨d, hd⟩
  let x₁ : Du := ⟨M.rot d, (M.fst_rot d).trans hd⟩
  let x₂ : Du := ⟨M.rot (M.rot d), (M.fst_rot _).trans ((M.fst_rot d).trans hd)⟩
  let x₃ : Du := ⟨M.rot (M.rot (M.rot d)),
    (M.fst_rot _).trans ((M.fst_rot _).trans ((M.fst_rot d).trans hd))⟩
  have hS_card : ({x₀, x₁, x₂} : Finset Du).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · intro h
      rw [Finset.mem_singleton, Subtype.ext_iff] at h
      exact h_ne12 h.symm
    · intro h
      rw [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff] at h
      rcases h with h | h
      · exact h_ne1 h.symm
      · exact h_ne2 h.symm
  have huniv : ({x₀, x₁, x₂} : Finset Du) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hS_card, hcard3])
  have hx₃ : x₃ ∈ ({x₀, x₁, x₂} : Finset Du) := huniv ▸ Finset.mem_univ x₃
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx₃
  refine ⟨h_ne1, h_ne2, h_ne12, ?_⟩
  rcases hx₃ with h | h | h
  · exact congrArg Subtype.val h
  · exfalso; exact h_ne2 (M.rot.injective (congrArg Subtype.val h))
  · exfalso; exact h_ne12 (M.rot.injective (congrArg Subtype.val h))

private lemma fourCycle_adj_diag_aux {W : Type*} {K : SimpleGraph W} {a b c d x y z : W}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) (hac : a ≠ c) (hbd : b ≠ d)
    (hyz : y ≠ z) (hK : K.Adj y z)
    (h1 : s(x, y) = s(a, b) ∨ s(x, y) = s(b, c) ∨ s(x, y) = s(c, d) ∨ s(x, y) = s(d, a))
    (h2 : s(x, z) = s(a, b) ∨ s(x, z) = s(b, c) ∨ s(x, z) = s(c, d) ∨ s(x, z) = s(d, a)) :
    K.Adj a c ∨ K.Adj b d := by
  have hx : (x = a ∨ x = c) ∨ (x = b ∨ x = d) := by
    rcases h1 with h | h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hnb_ac : x = a ∨ x = c → ∀ w, (s(x, w) = s(a, b) ∨ s(x, w) = s(b, c) ∨
      s(x, w) = s(c, d) ∨ s(x, w) = s(d, a)) → w = b ∨ w = d := by
    rintro (rfl | rfl) w hw <;>
      rcases hw with hw | hw | hw | hw <;>
      rcases Sym2.eq_iff.mp hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
      simp_all [hab.symm, hbc.symm, hcd.symm, hda.symm, hac.symm, hbd.symm]
  have hnb_bd : x = b ∨ x = d → ∀ w, (s(x, w) = s(a, b) ∨ s(x, w) = s(b, c) ∨
      s(x, w) = s(c, d) ∨ s(x, w) = s(d, a)) → w = a ∨ w = c := by
    rintro (rfl | rfl) w hw <;>
      rcases hw with hw | hw | hw | hw <;>
      rcases Sym2.eq_iff.mp hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
      simp_all [hab.symm, hbc.symm, hcd.symm, hda.symm, hac.symm, hbd.symm]
  rcases hx with hacx | hbdx
  · rcases hnb_ac hacx y h1 with rfl | rfl <;> rcases hnb_ac hacx z h2 with rfl | rfl
    · exact (hyz rfl).elim
    · exact Or.inr hK
    · exact Or.inr hK.symm
    · exact (hyz rfl).elim
  · rcases hnb_bd hbdx y h1 with rfl | rfl <;> rcases hnb_bd hbdx z h2 with rfl | rfl
    · exact (hyz rfl).elim
    · exact Or.inl hK
    · exact Or.inl hK.symm
    · exact (hyz rfl).elim

/-- In a finite cyclically `5`-edge connected 3-connected cubic spherical graph, every 4-cycle
`(a, b, c, d)` in `dualGraph M` possesses at least one diagonal edge in `dualGraph M`. -/
theorem dualGraph_adj_diag_of_fourCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) (h3 : G.IsVertexConnected 3)
    (h5 : G.IsCyclicallyEdgeConnected 5) {M : RotationMap G} (hM : M.IsSpherical)
    {a b c d : M.Face} (hab : (dualGraph M).Adj a b) (hbc : (dualGraph M).Adj b c)
    (hcd : (dualGraph M).Adj c d) (hda : (dualGraph M).Adj d a) (hac : a ≠ c) (hbd : b ≠ d) :
    (dualGraph M).Adj a c ∨ (dualGraph M).Adj b d := by
  let w : (dualGraph M).Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  have hw : w.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [w], ?_⟩
    · simp [w, hab.ne, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hda.ne.symm, hac, hac.symm, hbd]
    · simp [w, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hac.symm, hbd]
  obtain ⟨U, hU, hUc, hUcard, hUiff⟩ := exists_paEdgeBdy_eq_of_dual_isCycle hM h3 hw
  have hlt5 : (G.paEdgeBdy U).ncard < 5 := by simp [w] at hUcard; omega
  have hS : ∃ S : Set V, S.Nonempty ∧ ¬ G.HasCycleInSet S ∧ (G.paEdgeBdy S).ncard = 4 ∧
      ∀ x : G.Dart, x.edge ∈ G.paEdgeBdy S ↔ s(M.faceOf x, M.faceOf x.symm) ∈ w.edges := by
    rcases not_hasCycleInSet_or_compl_of_isCyclicallyEdgeConnected h5 hlt5 with h1 | h2
    · exact ⟨U, hU, h1, by simpa [w] using hUcard, hUiff⟩
    · exact ⟨Uᶜ, hUc, h2, by simpa [w, paEdgeBdy_compl] using hUcard,
        fun x ↦ by simpa [paEdgeBdy_compl] using hUiff x⟩
  obtain ⟨S, hS_ne, hS_acyc, hS_card, hS_iff⟩ := hS
  obtain ⟨hS2, u, huS, v, hvS, huv_ne, huv⟩ :=
    ncard_eq_two_and_exists_adj_of_cubic_of_not_hasCycleInSet_of_paEdgeBdy_eq_four
      hcubic hS_ne hS_acyc hS_card
  have hS_eq : S = {u, v} := (Set.eq_of_subset_of_ncard_le
    (fun z hz ↦ by rcases hz with rfl | rfl <;> assumption)
    (by rw [hS2, Set.ncard_pair huv_ne]) (Set.toFinite S)).symm
  let d₀ : G.Dart := ⟨(u, v), huv⟩
  let d₁ := M.rot d₀
  let d₂ := M.rot d₁
  obtain ⟨h10, h20, h21, h30⟩ := rot_pow_three_eq_of_degree_three M (hcubic.degree_eq u) d₀ rfl
  have hd1_fst : d₁.fst = u := M.fst_rot d₀
  have hd2_fst : d₂.fst = u := (M.fst_rot d₁).trans hd1_fst
  have hd1_snd : d₁.snd ∉ S := by
    rw [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h)
    · exact d₁.fst_ne_snd (hd1_fst.trans h.symm)
    · exact h10 (Dart.ext _ _ (Prod.ext hd1_fst h))
  have hd2_snd : d₂.snd ∉ S := by
    rw [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h)
    · exact d₂.fst_ne_snd (hd2_fst.trans h.symm)
    · exact h20 (Dart.ext _ _ (Prod.ext hd2_fst h))
  have hbd1 : d₁.edge ∈ G.paEdgeBdy S :=
    mem_edgeBoundary_pair.mpr ⟨d₁.adj, Or.inl ⟨hd1_fst ▸ huS, hd1_snd⟩⟩
  have hbd2 : d₂.edge ∈ G.paEdgeBdy S :=
    mem_edgeBoundary_pair.mpr ⟨d₂.adj, Or.inl ⟨hd2_fst ▸ huS, hd2_snd⟩⟩
  let fL := M.faceOf d₀
  let fR := M.faceOf d₀.symm
  let fu := M.faceOf d₁.symm
  have hf1 : M.faceOf d₁ = fR := M.faceOf_rot_symm d₀
  have hf2 : M.faceOf d₂ = fu := M.faceOf_rot_symm d₁
  have hf2s : M.faceOf d₂.symm = fL := by
    have h := M.faceOf_rot_symm d₂
    change M.faceOf (M.rot d₂) = M.faceOf d₂.symm at h
    rw [h30] at h
    exact h.symm
  have hmem1 : s(fu, fR) ∈ w.edges := by
    rw [← hf1, Sym2.eq_swap]; exact (hS_iff d₁).mp hbd1
  have hmem2 : s(fu, fL) ∈ w.edges := by
    rw [← hf2, ← hf2s]; exact (hS_iff d₂).mp hbd2
  have hneLR : fL ≠ fR := hM.faceOf_ne_faceOf_symm h3 d₀
  have hadjLR : (dualGraph M).Adj fL fR := ⟨hneLR, d₀, rfl, rfl⟩
  simp only [w, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    at hmem1 hmem2
  exact fourCycle_adj_diag_aux hab.ne hbc.ne hcd.ne hda.ne hac hbd hneLR.symm hadjLR.symm
    hmem1 hmem2

/-- In a finite cyclically `5`-edge connected 3-connected cubic planar graph with at least `5`
vertices, `dualGraph M` contains no strong-$K_{2,m}$ subgraph for any `m ≥ 2`. -/
theorem not_isStrongK2m_of_isCyclicallyEdgeConnected_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) (h5 : G.IsCyclicallyEdgeConnected 5) (hV : 5 ≤ Nat.card V)
    {M : RotationMap G} (hM : M.IsSpherical) (H : (dualGraph M).Subgraph)
    {m : ℕ} (hm : 2 ≤ m) : ¬ Subgraph.IsStrongK2m H m := by
  rintro ⟨e, h_inl, h_inr⟩
  let w₀ : M.Face := (e.symm (.inl 0)).1
  let w₁ : M.Face := (e.symm (.inl 1)).1
  have hnw : ¬ (dualGraph M).Adj w₀ w₁ := h_inl
  have hadj_inr : ∀ {i j : Fin m}, i ≠ j →
      (dualGraph M).Adj (e.symm (.inr i)).1 (e.symm (.inr j)).1 := by
    intro i j hij
    let u := (e.symm (.inr i)).1
    let v := (e.symm (.inr j)).1
    have hwu₀ : (dualGraph M).Adj w₀ u := H.adj_sub (e.symm.map_rel_iff.mpr (by simp))
    have huw₁ : (dualGraph M).Adj u w₁ := H.adj_sub (e.symm.map_rel_iff.mpr (by simp))
    have hw₁v : (dualGraph M).Adj w₁ v := H.adj_sub (e.symm.map_rel_iff.mpr (by simp))
    have hvw₀ : (dualGraph M).Adj v w₀ := H.adj_sub (e.symm.map_rel_iff.mpr (by simp))
    have hw01 : w₀ ≠ w₁ := Subtype.coe_ne_coe.mpr (e.symm.injective.ne (by simp))
    have huv : u ≠ v := Subtype.coe_ne_coe.mpr (e.symm.injective.ne (by simp [hij]))
    exact (dualGraph_adj_diag_of_fourCycle hcubic h3 h5 hM
      hwu₀ huw₁ hw₁v hvw₀ hw01 huv).resolve_left hnw
  by_cases hm2 : m = 2
  · subst hm2
    exact h_inr rfl 0 1 (by decide) (hadj_inr (by decide))
  · have hm3 : 3 ≤ m := by omega
    have h0k : ∀ k : Fin m, (dualGraph M).Adj w₀ (e.symm (.inr k)).1 := fun k ↦
      H.adj_sub (e.symm.map_rel_iff.mpr (by simp))
    let f : Fin 4 → M.Face
      | 0 => w₀
      | 1 => (e.symm (.inr ⟨0, by omega⟩)).1
      | 2 => (e.symm (.inr ⟨1, by omega⟩)).1
      | 3 => (e.symm (.inr ⟨2, by omega⟩)).1
    refine dualGraph_not_fourClique_of_cyclically_four hcubic h3 (h5.mono (by decide)) hV hM
      (f := f) fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij ⊢ <;>
      first
        | exact absurd rfl hij
        | exact h0k _
        | exact (h0k _).symm
        | exact hadj_inr (by simp [Fin.ext_iff])

private lemma not_iso_completeTripartiteGraph_222_aux {W : Type*} {K : SimpleGraph W}
    (hnoK5 : ¬ IsMinor (completeGraph (Fin 5)) K)
    (f : Fin 2 ⊕ Fin 2 ⊕ Fin 2 → W) (hinj : Function.Injective f)
    (hadj : ∀ x y, (completeTripartiteGraph 2 2 2).Adj x y → K.Adj (f x) (f y))
    (hdiag : K.Adj (f (.inl 0)) (f (.inl 1))) : False := by
  apply hnoK5
  let B : Fin 5 → Set W
    | 0 => {f (.inl 0)}
    | 1 => {f (.inl 1)}
    | 2 => {f (.inr (.inl 1))}
    | 3 => {f (.inr (.inr 0))}
    | 4 => {f (.inr (.inl 0)), f (.inr (.inr 1))}
  have hB4_adj : K.Adj (f (.inr (.inl 0))) (f (.inr (.inr 1))) := hadj _ _ trivial
  refine ⟨B, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun {i j} hij ↦ ?_⟩
  · fin_cases i <;> simp [B]
  · fin_cases i
    · rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨_, rfl⟩⟩⟩
    · rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨_, rfl⟩⟩⟩
    · rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨_, rfl⟩⟩⟩
    · rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨_, rfl⟩⟩⟩
    · refine (connected_iff _).mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨_, Or.inl rfl⟩⟩⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Reachable.refl _
      · exact Adj.reachable (show (K.induce (B 4)).Adj _ _ from hB4_adj)
      · exact Adj.reachable (show (K.induce (B 4)).Adj _ _ from hB4_adj.symm)
      · exact Reachable.refl _
  · fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> first
      | exact absurd rfl hij
      | simp [B, Set.disjoint_left, hinj.ne]
  · fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> first
      | exact absurd rfl hij
      | exact ⟨_, rfl, _, rfl, hdiag⟩
      | exact ⟨_, rfl, _, rfl, hdiag.symm⟩
      | exact ⟨_, rfl, _, rfl, hadj _ _ trivial⟩
      | exact ⟨_, Or.inl rfl, _, rfl, hadj _ _ trivial⟩
      | exact ⟨_, Or.inr rfl, _, rfl, hadj _ _ trivial⟩
      | exact ⟨_, rfl, _, Or.inl rfl, hadj _ _ trivial⟩
      | exact ⟨_, rfl, _, Or.inr rfl, hadj _ _ trivial⟩

private theorem not_iso_completeTripartiteGraph_222_of_isCyclicallyEdgeConnected_five
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (h3 : G.IsVertexConnected 3)
    (h5 : G.IsCyclicallyEdgeConnected 5) {M : RotationMap G} (hM : M.IsSpherical)
    (H : (dualGraph M).Subgraph) :
    IsEmpty (H.coe ≃g completeTripartiteGraph 2 2 2) := by
  refine ⟨fun e ↦ ?_⟩
  let g : Fin 2 ⊕ Fin 2 ⊕ Fin 2 → M.Face := fun x ↦ (e.symm x).1
  have hginj : Function.Injective g := Subtype.coe_injective.comp e.symm.injective
  have hgadj : ∀ x y, (completeTripartiteGraph 2 2 2).Adj x y →
      (dualGraph M).Adj (g x) (g y) := fun x y h ↦ H.adj_sub (e.symm.map_rel_iff.mpr h)
  have h4 := dualGraph_adj_diag_of_fourCycle hcubic h3 h5 hM
    (hgadj (.inl 0) (.inr (.inl 0)) trivial)
    (hgadj (.inr (.inl 0)) (.inl 1) trivial)
    (hgadj (.inl 1) (.inr (.inl 1)) trivial)
    (hgadj (.inr (.inl 1)) (.inl 0) trivial)
    (hginj.ne (by decide)) (hginj.ne (by decide))
  have hnoK5 := (isWagnerPlanar_dualGraph hM h3).not_isMinor_completeGraph_fin5
  rcases h4 with ha | hb
  · exact not_iso_completeTripartiteGraph_222_aux hnoK5 g hginj hgadj ha
  · let swap12 : Fin 2 ⊕ Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 ⊕ Fin 2
      | .inl a => .inr (.inl a)
      | .inr (.inl b) => .inl b
      | .inr (.inr c) => .inr (.inr c)
    have hswap_inj : Function.Injective swap12 := fun x y h ↦ by
      rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> cases h <;> rfl
    have hswap_adj : ∀ x y, (completeTripartiteGraph 2 2 2).Adj x y →
        (completeTripartiteGraph 2 2 2).Adj (swap12 x) (swap12 y) := by
      intro x y h
      rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> simp [swap12] at h ⊢
    exact not_iso_completeTripartiteGraph_222_aux hnoK5 (g ∘ swap12)
      (hginj.comp hswap_inj) (fun x y h ↦ hgadj _ _ (hswap_adj x y h)) hb

private theorem not_iso_kleinA6_of_isCyclicallyEdgeConnected_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) (h5 : G.IsCyclicallyEdgeConnected 5) (hV : 5 ≤ Nat.card V)
    {M : RotationMap G} (hM : M.IsSpherical) (H : (dualGraph M).Subgraph) :
    IsEmpty (H.coe ≃g kleinA6) := by
  refine ⟨fun e ↦ ?_⟩
  have h4 := h5.mono (by decide : 4 ≤ 5)
  let v : Fin 6 → M.Face := fun i ↦ (e.symm i).1
  have hadj : ∀ i j : Fin 6, kleinA6.Adj i j → (dualGraph M).Adj (v i) (v j) :=
    fun i j hij ↦ H.adj_sub (e.symm.map_rel_iff.mpr hij)
  have h23 : ¬ (dualGraph M).Adj (v 2) (v 3) := by
    intro h23
    let f : Fin 4 → M.Face := fun i ↦ v ⟨i.1, by omega⟩
    refine dualGraph_not_fourClique_of_cyclically_four hcubic h3 h4 hV hM (f := f) fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij ⊢ <;> first
      | exact absurd rfl hij
      | exact h23 | exact h23.symm
      | exact hadj _ _ (by decide)
  have hdiag : ∀ {i j : Fin 6}, (i = 0 ∨ i = 1) → (j = 4 ∨ j = 5) →
      (dualGraph M).Adj (v i) (v j) := by
    rintro i j (rfl | rfl) (rfl | rfl) <;>
      exact (dualGraph_adj_diag_of_fourCycle hcubic h3 h5 hM
        (hadj _ _ (by decide)) (hadj _ _ (by decide))
        (hadj _ _ (by decide)) (hadj _ _ (by decide))
        (Subtype.coe_ne_coe.mpr (e.symm.injective.ne (by decide)))
        (Subtype.coe_ne_coe.mpr (e.symm.injective.ne (by decide)))).resolve_left h23
  let f : Fin 4 → M.Face := ![v 0, v 1, v 4, v 5]
  refine dualGraph_not_fourClique_of_cyclically_four hcubic h3 h4 hV hM (f := f) fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp [f] at hij ⊢ <;> first
    | exact absurd rfl hij
    | exact hdiag (Or.inl rfl) (Or.inl rfl) | exact (hdiag (Or.inl rfl) (Or.inl rfl)).symm
    | exact hdiag (Or.inl rfl) (Or.inr rfl) | exact (hdiag (Or.inl rfl) (Or.inr rfl)).symm
    | exact hdiag (Or.inr rfl) (Or.inl rfl) | exact (hdiag (Or.inr rfl) (Or.inl rfl)).symm
    | exact hdiag (Or.inr rfl) (Or.inr rfl) | exact (hdiag (Or.inr rfl) (Or.inr rfl)).symm
    | exact hadj _ _ (by decide)

/-- **Corollary 1 (part 2a)**: If `G` is a finite cyclically `5`-edge connected 3-connected cubic
planar graph with at least `5` vertices, then `dualGraph M` contains no strong torus target
subgraph. -/
theorem not_isStrongTorus_of_isCyclicallyEdgeConnected_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) (h5 : G.IsCyclicallyEdgeConnected 5) (hV : 5 ≤ Nat.card V)
    {M : RotationMap G} (hM : M.IsSpherical) (H : (dualGraph M).Subgraph) :
    ¬ Subgraph.IsStrongTorus H := by
  rw [Subgraph.isStrongTorus_iff]
  rintro (h222 | ⟨m, hm, hk⟩)
  · obtain ⟨e⟩ := h222
    exact (not_iso_completeTripartiteGraph_222_of_isCyclicallyEdgeConnected_five
      hcubic h3 h5 hM H).false e
  · exact not_isStrongK2m_of_isCyclicallyEdgeConnected_five hcubic h3 h5 hV hM H (by omega) hk

/-- **Corollary 1 (part 2b)**: If `G` is a finite cyclically `5`-edge connected 3-connected cubic
planar graph with at least `5` vertices, then `dualGraph M` contains no strong Klein-bottle
target subgraph. -/
theorem not_isStrongKleinBottle_of_isCyclicallyEdgeConnected_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) (h5 : G.IsCyclicallyEdgeConnected 5) (hV : 5 ≤ Nat.card V)
    {M : RotationMap G} (hM : M.IsSpherical) (H : (dualGraph M).Subgraph) :
    ¬ Subgraph.IsStrongKleinBottle H := by
  have h4 := h5.mono (by decide : 4 ≤ 5)
  rw [Subgraph.isStrongKleinBottle_iff]
  rintro (h3i | h5i | h6i | ⟨m, hm, hk⟩)
  · obtain ⟨e⟩ := h3i
    exact dualGraph_not_fourClique_of_cyclically_four hcubic h3 h4 hV hM
      (f := fun i : Fin 4 ↦ (e.symm ⟨i.1, by omega⟩).1) fun i j hij ↦
        H.adj_sub (e.symm.map_rel_iff.mpr
          ⟨by simpa [Fin.ext_iff] using hij, Or.inl ⟨i.isLt, j.isLt⟩⟩)
  · obtain ⟨e⟩ := h5i
    exact dualGraph_not_fourClique_of_cyclically_four hcubic h3 h4 hV hM
      (f := fun i : Fin 4 ↦ (e.symm ⟨i.1, by omega⟩).1) fun i j hij ↦
        H.adj_sub (e.symm.map_rel_iff.mpr
          ⟨by simpa [Fin.ext_iff] using hij, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩⟩)
  · obtain ⟨e⟩ := h6i
    exact (not_iso_kleinA6_of_isCyclicallyEdgeConnected_five hcubic h3 h5 hV hM H).false e
  · exact not_isStrongK2m_of_isCyclicallyEdgeConnected_five hcubic h3 h5 hV hM H (by omega) hk

/-! ### 4. Toroidal Existence under Cyclic `4`- but Not `5`-Edge Connectivity -/

private lemma iso_k22_of_two_regular_card_four {W : Type*} [Fintype W] {K : SimpleGraph W}
    [DecidableRel K.Adj] (hcard : Fintype.card W = 4) (hreg : ∀ w : W, K.degree w = 2) :
    Nonempty (K ≃g completeBipartiteGraph (Fin 2) (Fin 2)) := by
  classical
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
  have hcx0 : (K.neighborFinset x₀).card = 2 := by rw [K.card_neighborFinset_eq_degree, hreg x₀]
  obtain ⟨y₀, y₁, hy01, hNx0⟩ := Finset.card_eq_two.mp hcx0
  have hx0y0 : K.Adj x₀ y₀ := (K.mem_neighborFinset x₀ y₀).mp (hNx0 ▸ by simp)
  have hx0y1 : K.Adj x₀ y₁ := (K.mem_neighborFinset x₀ y₁).mp (hNx0 ▸ by simp)
  have hcard3 : ({x₀, y₀, y₁} : Finset W).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hx0y0.ne, hx0y1.ne]), Finset.card_pair hy01]
  obtain ⟨x₁, _, hx1⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {x₀, y₀, y₁}) (t := Finset.univ) (by rw [Finset.card_univ, hcard, hcard3]; decide)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx1
  obtain ⟨hx10, hx1y0n, hx1y1n⟩ := hx1
  have hcard4 : ({x₀, y₀, y₁, x₁} : Finset W).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hx0y0.ne, hx0y1.ne, Ne.symm hx10]),
      Finset.card_insert_of_notMem (by simp [hy01, Ne.symm hx1y0n]),
      Finset.card_pair (Ne.symm hx1y1n)]
  have huniv : ({x₀, y₀, y₁, x₁} : Finset W) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard4, hcard])
  have hx1x0 : ¬ K.Adj x₁ x₀ := fun h ↦
    hx10 ((by simpa [hNx0] using (K.mem_neighborFinset x₀ x₁).mpr h.symm : x₁ = y₀ ∨ x₁ = y₁).elim
      (fun he ↦ absurd he hx1y0n) (fun he ↦ absurd he hx1y1n))
  have hNx1_sub : K.neighborFinset x₁ ⊆ ({y₀, y₁} : Finset W) := fun z hz ↦ by
    have hadj := (K.mem_neighborFinset x₁ z).mp hz
    have hzm : z ∈ ({x₀, y₀, y₁, x₁} : Finset W) := huniv ▸ Finset.mem_univ z
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzm ⊢
    rcases hzm with rfl | rfl | rfl | rfl
    · exact (hx1x0 hadj).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hadj.ne rfl).elim
  have hNx1_eq : K.neighborFinset x₁ = ({y₀, y₁} : Finset W) :=
    Finset.eq_of_subset_of_card_le hNx1_sub
      (by rw [K.card_neighborFinset_eq_degree, hreg x₁, Finset.card_pair hy01])
  have hx1y0 : K.Adj x₁ y₀ := (K.mem_neighborFinset x₁ y₀).mp (hNx1_eq ▸ by simp)
  have hx1y1 : K.Adj x₁ y₁ := (K.mem_neighborFinset x₁ y₁).mp (hNx1_eq ▸ by simp)
  have hNy0_eq : ({x₀, x₁} : Finset W) = K.neighborFinset y₀ :=
    Finset.eq_of_subset_of_card_le (fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h <;> rw [h, K.mem_neighborFinset]
      · exact hx0y0.symm
      · exact hx1y0.symm)
      (by rw [K.card_neighborFinset_eq_degree, hreg y₀, Finset.card_pair (Ne.symm hx10)])
  have hy01_nadj : ¬ K.Adj y₀ y₁ := fun h ↦ by
    have hmem : y₁ ∈ ({x₀, x₁} : Finset W) := hNy0_eq ▸ (K.mem_neighborFinset y₀ y₁).mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.elim (fun h1 ↦ hx0y1.ne h1.symm) (fun h1 ↦ hx1y1n h1.symm)
  have hx0x1 : ¬ K.Adj x₀ x₁ := fun h ↦ hx1x0 h.symm
  have hy10_nadj : ¬ K.Adj y₁ y₀ := fun h ↦ hy01_nadj h.symm
  let f : Fin 2 ⊕ Fin 2 → W
    | .inl 0 => x₀ | .inl 1 => x₁ | .inr 0 => y₀ | .inr 1 => y₁
  have hfinj : Function.Injective f := fun a b hab ↦ by
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp only [f] at hab ⊢
    all_goals first
      | exact absurd hab hx10 | exact absurd hab.symm hx10
      | exact absurd hab hx0y0.ne | exact absurd hab.symm hx0y0.ne
      | exact absurd hab hx0y1.ne | exact absurd hab.symm hx0y1.ne
      | exact absurd hab hx1y0n | exact absurd hab.symm hx1y0n
      | exact absurd hab hx1y1n | exact absurd hab.symm hx1y1n
      | exact absurd hab hy01 | exact absurd hab.symm hy01
  let e₀ : completeBipartiteGraph (Fin 2) (Fin 2) ≃g K :=
    { toEquiv := Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [hcard]⟩)
      map_rel_iff' := fun {a b} ↦ by
        rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [f, hx0y0, hx0y0.symm, hx0y1, hx0y1.symm, hx1y0, hx1y0.symm,
            hx1y1, hx1y1.symm, hx1x0, hx0x1, hy01_nadj, hy10_nadj] }
  exact ⟨e₀.symm⟩

private lemma not_dualGraph_adj_diag_of_fourCycle_paEdgeBdy {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) (h4 : G.IsCyclicallyEdgeConnected 4)
    {M : RotationMap G} (hM : M.IsSpherical) {U : Set V}
    (hUcyc : G.HasCycleInSet U) (hUccyc : G.HasCycleInSet Uᶜ)
    (hUconn : (G.induce U).Connected) (hUcconn : (G.induce Uᶜ).Connected)
    {a b c d : M.Face} (hac : a ≠ c) (hbd : b ≠ d)
    (h1 : (twistedSubgraph hM h3 (G.paEdgeBdy U)).Adj a b)
    (h2 : (twistedSubgraph hM h3 (G.paEdgeBdy U)).Adj b c)
    (h3' : (twistedSubgraph hM h3 (G.paEdgeBdy U)).Adj c d)
    (h4' : (twistedSubgraph hM h3 (G.paEdgeBdy U)).Adj d a)
    (hnac : ¬ (twistedSubgraph hM h3 (G.paEdgeBdy U)).Adj a c) :
    ¬ (dualGraph M).Adj a c := by
  classical
  let H := twistedSubgraph hM h3 (G.paEdgeBdy U)
  intro hadj
  obtain ⟨_, d₀, hd0_a, hd0_c⟩ := (dualGraph_adj_iff M).mp hadj
  have hd0_nbd : d₀.edge ∉ G.paEdgeBdy U := fun hmem ↦
    hnac (hd0_a ▸ hd0_c ▸ (twistedSubgraph_adj_dart_iff hM h3 (G.paEdgeBdy U) d₀).mpr hmem)
  have hd0_same : d₀.fst ∈ U ↔ d₀.snd ∈ U := by
    by_contra hnot
    apply hd0_nbd
    rw [show d₀.edge = s(d₀.fst, d₀.snd) from rfl, mem_edgeBoundary_pair]
    refine ⟨d₀.adj, ?_⟩
    by_cases hf : d₀.fst ∈ U
    · exact Or.inl ⟨hf, fun hs ↦ hnot ⟨fun _ ↦ hs, fun _ ↦ hf⟩⟩
    · exact Or.inr ⟨by by_contra hs; exact hnot ⟨fun h ↦ (hf h).elim, fun h ↦ (hs h).elim⟩, hf⟩
  have hside : ∀ {S : Set V}, G.HasCycleInSet S → (G.induce S).Connected →
      G.paEdgeBdy S = G.paEdgeBdy U → d₀.fst ∈ S → d₀.snd ∈ S → False := by
    intro S hScyc hSconn hbdS hd0_f hd0_s
    obtain ⟨v₁, hv1⟩ := dual_triangle_singleton_of_isCyclicallyEdgeConnected_four hcubic h3 h4 hM
      hadj (H.adj_sub h2.symm) (H.adj_sub h1).symm
    obtain ⟨v₂, hv2⟩ := dual_triangle_singleton_of_isCyclicallyEdgeConnected_four hcubic h3 h4 hM
      hadj (H.adj_sub h3') (H.adj_sub h4')
    have hv12 : v₁ ≠ v₂ := by
      rintro rfl
      obtain ⟨_, dy, hdy_c, hdy_b⟩ := (dualGraph_adj_iff M).mp (H.adj_sub h2.symm)
      have hm2 := (hv2 dy).mp ((hv1 dy).mpr (Or.inr (Or.inl (by rw [hdy_c, hdy_b]))))
      rw [hdy_c, hdy_b] at hm2
      rcases hm2 with h' | h' | h' <;> rcases Sym2.eq_iff.mp h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
        first
          | exact hac h1'.symm | exact hbd h2'
          | exact h1.ne h2'.symm | exact h3'.ne h1'
    have hd0_ac : s(a, c) = s(M.faceOf d₀, M.faceOf d₀.symm) := by rw [hd0_a, hd0_c]
    have hv1_d0 : v₁ = d₀.fst ∨ v₁ = d₀.snd := by
      simpa [eq_comm] using (hv1 d₀).mpr (Or.inl hd0_ac.symm)
    have hv2_d0 : v₂ = d₀.fst ∨ v₂ = d₀.snd := by
      simpa [eq_comm] using (hv2 d₀).mpr (Or.inl hd0_ac.symm)
    have hd0_pair : d₀.fst ∈ ({v₁, v₂} : Set V) ∧ d₀.snd ∈ ({v₁, v₂} : Set V) := by
      rcases hv1_d0 with h' | h' <;> rcases hv2_d0 with h'' | h'' <;>
        simp_all [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hv1S : v₁ ∈ S := hv1_d0.elim (· ▸ hd0_f) (· ▸ hd0_s)
    have hv2S : v₂ ∈ S := hv2_d0.elim (· ▸ hd0_f) (· ▸ hd0_s)
    have hclosed : ∀ ⦃w z : V⦄, w ∈ ({v₁, v₂} : Set V) → z ∈ S → G.Adj w z →
        z ∈ ({v₁, v₂} : Set V) := fun w z hw hz hadj_wz ↦ by
      let d : G.Dart := ⟨(w, z), hadj_wz⟩
      have hfrom_pair : s(M.faceOf d, M.faceOf d.symm) = s(a, c) →
          z ∈ ({v₁, v₂} : Set V) := fun hpair ↦ by
        have hedge : d.edge = d₀.edge := by
          rcases Sym2.eq_iff.mp (hpair.trans hd0_ac) with ⟨h', h''⟩ | ⟨h', h''⟩
          · exact hM.edge_eq_of_faceOf_eq h3 h' h''
          · simpa [Dart.edge_symm] using hM.edge_eq_of_faceOf_eq h3 h' (by simpa using h'')
        have hmem : z ∈ s(d₀.fst, d₀.snd) := by
          rw [← show d₀.edge = s(d₀.fst, d₀.snd) from rfl, ← hedge]; simp [d]
        exact (Sym2.mem_iff.mp hmem).elim (fun e ↦ e ▸ hd0_pair.1) (fun e ↦ e ▸ hd0_pair.2)
      have hnot_H : ∀ {x y : M.Face}, H.Adj x y → w ∈ S →
          s(M.faceOf d, M.faceOf d.symm) = s(x, y) → False := fun hxy hwS hpair ↦ by
        have hadjH : H.Adj (M.faceOf d) (M.faceOf d.symm) := by
          rcases Sym2.eq_iff.mp hpair with ⟨h', h''⟩ | ⟨h', h''⟩
          · rwa [h', h'']
          · exact h'.symm ▸ h''.symm ▸ hxy.symm
        have hbd_d : d.edge ∈ G.paEdgeBdy S :=
          hbdS ▸ (twistedSubgraph_adj_dart_iff hM h3 (G.paEdgeBdy U) d).mp hadjH
        obtain ⟨_, ⟨_, hnz⟩ | ⟨_, hnw⟩⟩ :=
          mem_edgeBoundary_pair.mp (show s(w, z) ∈ G.paEdgeBdy S from hbd_d)
        · exact hnz hz
        · exact hnw hwS
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with hw1 | hw2
      · rcases (hv1 d).mp (Or.inl hw1) with hp | hp | hp
        · exact hfrom_pair hp
        · exact (hnot_H h2.symm (hw1 ▸ hv1S) hp).elim
        · exact (hnot_H h1.symm (hw1 ▸ hv1S) hp).elim
      · rcases (hv2 d).mp (Or.inl hw2) with hp | hp | hp
        · exact hfrom_pair hp
        · exact (hnot_H h3' (hw2 ▸ hv2S) hp).elim
        · exact (hnot_H h4' (hw2 ▸ hv2S) hp).elim
    have hS_sub : S ⊆ ({v₁, v₂} : Set V) := fun z hz ↦ by
      obtain ⟨p⟩ := hSconn ⟨v₁, hv1S⟩ ⟨z, hz⟩
      have hwalk : ∀ {x y : S} (q : (G.induce S).Walk x y),
          x.1 ∈ ({v₁, v₂} : Set V) → y.1 ∈ ({v₁, v₂} : Set V) := fun q ↦ by
        induction q with
        | nil => exact id
        | @cons _ b' _ _ _ ih => exact fun ha' ↦ ih (hclosed ha' b'.2 ‹_›)
      exact hwalk p (Or.inl rfl)
    have hle2 : S.ncard ≤ 2 :=
      (Set.ncard_le_ncard hS_sub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))
    obtain ⟨u, p, hp⟩ := hScyc
    have hlen : p.support.tail.length = p.length := by simp [p.length_support]
    have hge3 : 3 ≤ S.ncard := by
      have h3p := hp.three_le_length
      have hle_card : p.support.tail.length ≤ Fintype.card S := hp.support_nodup.length_le_card
      rw [Set.fintypeCard_eq_ncard S] at hle_card
      omega
    omega
  by_cases hfst : d₀.fst ∈ U
  · exact hside hUcyc hUconn rfl hfst (hd0_same.mp hfst)
  · exact hside hUccyc hUcconn (paEdgeBdy_compl G U) hfst (mt hd0_same.mpr hfst)

/-- **Corollary 1 (part 3a)**: If a finite 3-connected cubic planar graph `G` is cyclically
`4`-edge connected but not cyclically `5`-edge connected, then `G` admits a `4`-edge cut
`T ⊆ G.edgeSet` whose dual twisted subgraph satisfies `Subgraph.IsStrongK2m _ 2`. -/
theorem exists_isStrongK2m_two_of_cyclically_four_not_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) (h4 : G.IsCyclicallyEdgeConnected 4)
    (hnot5 : ¬ G.IsCyclicallyEdgeConnected 5) {M : RotationMap G} (hM : M.IsSpherical) :
    ∃ T : Set (Sym2 V), T ⊆ G.edgeSet ∧ Subgraph.IsStrongK2m (twistedSubgraph hM h3 T) 2 := by
  classical
  obtain ⟨U, hUcard, hUcyc, hUccyc, hUconn, hUcconn⟩ :=
    exists_four_bond_of_cyclically_four_not_five h3 h4 hnot5
  let T : Set (Sym2 V) := G.paEdgeBdy U
  let H := twistedSubgraph hM h3 T
  have _ : Finite M.Face := Quotient.finite _
  have _ : Fintype M.Face := Fintype.ofFinite M.Face
  have _ : Fintype H.verts := Fintype.ofFinite H.verts
  have hT_sub : T ⊆ G.edgeSet := paEdgeBdy_subset_edgeSet G U
  have horient : (EmbeddingScheme.reembed M T).IsOrientable := by
    rw [EmbeddingScheme.isOrientable_iff_forall_closed_walkSign]
    have hws : ∀ {a b : V} (p : G.Walk a b),
        (EmbeddingScheme.reembed M T).walkSign p = (decide (a ∈ U) == decide (b ∈ U)) := by
      intro a b p
      induction p with
      | nil => simp
      | @cons x y z hxy q ih =>
        rw [EmbeddingScheme.walkSign_cons, ih]
        by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
        · have hnt : s(x, y) ∉ T := fun hm ↦ by
            obtain ⟨_, ⟨_, h'⟩ | ⟨_, h'⟩⟩ := mem_edgeBoundary_pair.mp hm <;> contradiction
          simp [(EmbeddingScheme.reembed_sig_eq_true_iff M T ⟨(x, y), hxy⟩).mpr hnt, hx, hy]
        · have ht : s(x, y) ∈ T := mem_edgeBoundary_pair.mpr ⟨hxy, Or.inl ⟨hx, hy⟩⟩
          cases decide (z ∈ U) <;>
            simp [(EmbeddingScheme.reembed_sig_eq_false_iff M T ⟨(x, y), hxy⟩).mpr ht, hx, hy]
        · have ht : s(x, y) ∈ T := mem_edgeBoundary_pair.mpr ⟨hxy, Or.inr ⟨hy, hx⟩⟩
          cases decide (z ∈ U) <;>
            simp [(EmbeddingScheme.reembed_sig_eq_false_iff M T ⟨(x, y), hxy⟩).mpr ht, hx, hy]
        · have hnt : s(x, y) ∉ T := fun hm ↦ by
            obtain ⟨_, ⟨h', _⟩ | ⟨h', _⟩⟩ := mem_edgeBoundary_pair.mp hm <;> contradiction
          simp [(EmbeddingScheme.reembed_sig_eq_true_iff M T ⟨(x, y), hxy⟩).mpr hnt, hx, hy]
    intro u p; simp [hws p]
  have heven : ∀ f : H.verts, Even (H.coe.degree f) := fun f ↦ by
    convert (reembed_isOrientable_iff_even_degree hM h3 T).mp horient f
  have hH_edges : H.coe.edgeFinset.card = 4 := by
    have hmap : Sym2.map (Subtype.val : H.verts → M.Face) '' H.coe.edgeSet = H.edgeSet := by
      ext e; induction e using Sym2.ind with | _ x y =>
      constructor
      · rintro ⟨e₀, he0, heEq⟩
        induction e₀ using Sym2.ind with | _ a b =>
        change s(a.1, b.1) = s(x, y) at heEq
        rw [Sym2.eq_iff] at heEq
        rcases heEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact he0; exact Sym2.eq_swap ▸ (he0 : H.Adj a.1 b.1)]
      · intro he
        rw [Subgraph.mem_edgeSet] at he
        exact ⟨s(⟨x, H.edge_vert he⟩, ⟨y, H.edge_vert he.symm⟩), he, rfl⟩
    have hbij : (fun e : G.edgeSet ↦ (dualEdgeBij hM h3 e).1) ''
        {e : G.edgeSet | e.1 ∈ T} = dualTwistedEdges hM h3 T := by
      ext e'; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
      · rintro ⟨e, heT, rfl⟩
        let d := chooseDart e
        have heq : e = ⟨d.edge, d.edge_mem⟩ := Subtype.ext (chooseDart_edge e).symm
        rw [heq] at heT ⊢; rw [dualEdgeBij_apply_dart]
        exact (mem_dualTwistedEdges_dart_iff hM h3 T d).mpr heT
      · rintro ⟨d, hdT, rfl⟩
        exact ⟨⟨d.edge, d.edge_mem⟩, hdT, by rw [dualEdgeBij_apply_dart]; rfl⟩
    have hval : Subtype.val '' {e : G.edgeSet | e.1 ∈ T} = T := by
      ext e; exact ⟨fun ⟨⟨_, _⟩, he, rfl⟩ ↦ he, fun he ↦ ⟨⟨e, hT_sub he⟩, he, rfl⟩⟩
    have hinj1 : Function.Injective (Sym2.map (Subtype.val : H.verts → M.Face)) := fun e₁ e₂ he ↦ by
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      change s(a₁.1, b₁.1) = s(a₂.1, b₂.1) at he
      rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Subtype.ext h1, Subtype.ext h2]
      · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
    have hinj2 : Function.Injective (fun e : G.edgeSet ↦ (dualEdgeBij hM h3 e).1) :=
      Subtype.val_injective.comp (dualEdgeBij hM h3).injective
    have hT_ncard : {e : G.edgeSet | e.1 ∈ T}.ncard = T.ncard := by
      conv_rhs => rw [← hval]
      exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    calc H.coe.edgeFinset.card
        = Fintype.card H.coe.edgeSet := H.coe.edgeFinset_card
      _ = H.coe.edgeSet.ncard := Set.fintypeCard_eq_ncard _
      _ = (Sym2.map (Subtype.val : H.verts → M.Face) '' H.coe.edgeSet).ncard :=
          (Set.ncard_image_of_injective _ hinj1).symm
      _ = H.edgeSet.ncard := by rw [hmap]
      _ = (dualTwistedEdges hM h3 T).ncard := by rw [twistedSubgraph_edgeSet]
      _ = {e : G.edgeSet | e.1 ∈ T}.ncard := by
          rw [← hbij, Set.ncard_image_of_injective _ hinj2]
      _ = T.ncard := hT_ncard
      _ = 4 := hUcard
  have hge2 : ∀ f : H.verts, 2 ≤ H.coe.degree f := fun f ↦ by
    obtain ⟨w, hw⟩ := twistedSubgraph_no_isolated hM h3 T f
    have hpos : 0 < H.coe.degree f := by
      rw [← H.coe.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨w, (H.coe.mem_neighborFinset f w).mpr hw⟩
    obtain ⟨k, hk⟩ := heven f; omega
  have hsum : ∑ f : H.verts, H.coe.degree f = 8 := by
    have hse := H.coe.sum_degrees_eq_twice_card_edges; rw [hH_edges] at hse; convert hse
  have hne_verts : Nonempty H.verts := by
    by_contra hemp
    have : IsEmpty H.verts := not_nonempty_iff.mp hemp
    have hsum0 : ∑ f : H.verts, H.coe.degree f = 0 := by simp
    omega
  have hle4 : Fintype.card H.verts ≤ 4 := by
    have h2 : ∑ _f : H.verts, 2 ≤ ∑ f : H.verts, H.coe.degree f :=
      Finset.sum_le_sum fun f _ ↦ hge2 f
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2; omega
  have hlt_verts : ∀ f : H.verts, H.coe.degree f < Fintype.card H.verts := fun f ↦ by
    convert H.coe.degree_lt_card_verts f
  have hcard4 : Fintype.card H.verts = 4 := by
    obtain ⟨f₀⟩ := hne_verts
    have h3le : 3 ≤ Fintype.card H.verts := by have := hge2 f₀; have := hlt_verts f₀; omega
    by_cases h3v : Fintype.card H.verts = 3
    · have hsum6 : ∑ f : H.verts, H.coe.degree f = 6 := by
        have hdeg2 : ∀ f : H.verts, H.coe.degree f = 2 := fun f ↦ by
          have := hge2 f; have := hlt_verts f; omega
        simp [hdeg2, h3v]
      omega
    · omega
  have hreg2 : ∀ f : H.verts, H.coe.degree f = 2 := fun f ↦ by
    obtain ⟨k, hk⟩ := heven f; have := hge2 f; have := hlt_verts f; omega
  obtain ⟨e⟩ := iso_k22_of_two_regular_card_four hcard4 (fun f ↦ by convert hreg2 f)
  let x₀ := e.symm (.inl 0)
  let x₁ := e.symm (.inl 1)
  let y₀ := e.symm (.inr 0)
  let y₁ := e.symm (.inr 1)
  have hx0y0 : H.Adj x₀.1 y₀.1 := e.symm.map_rel_iff.mpr (by simp)
  have hy0x1 : H.Adj y₀.1 x₁.1 := e.symm.map_rel_iff.mpr (by simp)
  have hx1y1 : H.Adj x₁.1 y₁.1 := e.symm.map_rel_iff.mpr (by simp)
  have hy1x0 : H.Adj y₁.1 x₀.1 := e.symm.map_rel_iff.mpr (by simp)
  have hx01 : x₀.1 ≠ x₁.1 := Subtype.coe_ne_coe.mpr (e.symm.injective.ne (by decide))
  have hy01 : y₀.1 ≠ y₁.1 := Subtype.coe_ne_coe.mpr (e.symm.injective.ne (by decide))
  have hnx : ¬ H.Adj x₀.1 x₁.1 := fun h ↦ by
    have : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inl 0) (.inl 1) :=
      e.symm.map_rel_iff.mp h
    simp at this
  have hny : ¬ H.Adj y₀.1 y₁.1 := fun h ↦ by
    have : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inr 0) (.inr 1) :=
      e.symm.map_rel_iff.mp h
    simp at this
  have hDx : ¬ (dualGraph M).Adj x₀.1 x₁.1 :=
    not_dualGraph_adj_diag_of_fourCycle_paEdgeBdy hcubic h3 h4 hM hUcyc hUccyc hUconn hUcconn
      hx01 hy01 hx0y0 hy0x1 hx1y1 hy1x0 hnx
  have hDy : ¬ (dualGraph M).Adj y₀.1 y₁.1 :=
    not_dualGraph_adj_diag_of_fourCycle_paEdgeBdy hcubic h3 h4 hM hUcyc hUccyc hUconn hUcconn
      hy01 hx01.symm hy0x1 hx1y1 hy1x0 hx0y0 hny
  refine ⟨T, hT_sub, e, hDx, fun _ a b hab hadj ↦ ?_⟩
  fin_cases a <;> fin_cases b
  · exact hab rfl
  · exact hDy hadj
  · exact hDy hadj.symm
  · exact hab rfl

/-- **Corollary 1 (part 3b)**: If a finite 3-connected cubic planar graph `G` is cyclically
`4`-edge connected but not cyclically `5`-edge connected, then `dualGraph M` contains a strong
torus target subgraph. -/
theorem exists_isStrongTorus_of_cyclically_four_not_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) (h4 : G.IsCyclicallyEdgeConnected 4)
    (hnot5 : ¬ G.IsCyclicallyEdgeConnected 5) {M : RotationMap G} (hM : M.IsSpherical) :
    ∃ H : (dualGraph M).Subgraph, Subgraph.IsStrongTorus H := by
  obtain ⟨T, _, hK22⟩ := exists_isStrongK2m_two_of_cyclically_four_not_five hcubic h3 h4 hnot5 hM
  exact ⟨_, (Subgraph.isStrongTorus_iff _).mpr (Or.inr ⟨1, le_rfl, hK22⟩)⟩

/-! ### 5. Four-Clique Upper Bound for Strong Projective-Plane Subgraphs -/

/-- For any spherical rotation map `M` on a finite 3-connected cubic graph `G`,
`2 * Nat.card M.Face = Nat.card V + 4`. -/
theorem two_mul_natCard_face_eq_add_four_of_cubic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) {M : RotationMap G} (hM : M.IsSpherical) :
    2 * Nat.card M.Face = Nat.card V + 4 := by
  classical
  have hdeg : ∑ v : V, G.degree v = 2 * Nat.card G.edgeSet := by
    rw [G.sum_degrees_eq_twice_card_edges, G.edgeFinset_card, Nat.card_eq_fintype_card]
  have hsum : ∑ v : V, G.degree v = 3 * Nat.card V := by
    simp [hcubic.degree_eq, mul_comm, Nat.card_eq_fintype_card]
  have heuler := spherical_euler_formula hM h3
  omega

/-- For any spherical rotation map `M` on a finite 3-connected cubic graph `G`,
`Nat.card M.Face = Nat.card V / 2 + 2`. -/
theorem natCard_face_eq_div_two_add_two_of_cubic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) {M : RotationMap G} (hM : M.IsSpherical) :
    Nat.card M.Face = Nat.card V / 2 + 2 := by
  have h := two_mul_natCard_face_eq_add_four_of_cubic hcubic h3 hM
  omega

/-- **Corollary 2**: For any spherical rotation map `M` on a finite 3-connected cubic graph `G`,
`dualGraph M` contains at most `Nat.card V / 2 - 1` strong projective-plane target subgraphs
($K_4$). -/
theorem natCard_isStrongProjective_le_of_cubic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) {M : RotationMap G} (hM : M.IsSpherical) :
    Nat.card {H : (dualGraph M).Subgraph // Subgraph.IsStrongProjective H} ≤
      Nat.card V / 2 - 1 := by
  classical
  have _ : Finite M.Face := Quotient.finite _
  have _ : Fintype M.Face := Fintype.ofFinite M.Face
  let C4 : Finset (Finset M.Face) :=
    Finset.univ.filter fun s : Finset M.Face ↦ s.card = 4 ∧ (dualGraph M).IsClique (s : Set M.Face)
  let φ : {H : (dualGraph M).Subgraph // Subgraph.IsStrongProjective H} → C4 := fun H ↦
    ⟨H.1.verts.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      obtain ⟨e⟩ := H.2
      have hcard : H.1.verts.toFinset.card = 4 := by
        rw [Set.toFinset_card, Fintype.card_congr e.toEquiv, Fintype.card_fin]
      refine ⟨hcard, fun x hx y hy hne ↦ ?_⟩
      simp only [Finset.mem_coe, Set.mem_toFinset] at hx hy
      have hne' : (⟨x, hx⟩ : H.1.verts) ≠ ⟨y, hy⟩ := fun h ↦ hne (congrArg Subtype.val h)
      exact H.1.adj_sub (e.map_rel_iff.mp (e.injective.ne hne'))⟩⟩
  have hφ_inj : Function.Injective φ := fun H₁ H₂ hEq ↦ by
    have hverts : H₁.1.verts = H₂.1.verts := by
      simpa only [Set.ext_iff, ← Set.mem_toFinset] using
        fun x ↦ Finset.ext_iff.mp (congrArg Subtype.val hEq) x
    obtain ⟨e₁⟩ := H₁.2
    obtain ⟨e₂⟩ := H₂.2
    refine Subtype.ext (Subgraph.ext hverts (funext fun u ↦ funext fun v ↦ propext ?_))
    constructor
    · intro huv
      have hne' : (⟨u, hverts ▸ H₁.1.edge_vert huv⟩ : H₂.1.verts) ≠
          ⟨v, hverts ▸ H₁.1.edge_vert huv.symm⟩ := fun h ↦ huv.ne (congrArg Subtype.val h)
      exact e₂.map_rel_iff.mp (e₂.injective.ne hne')
    · intro huv
      have hne' : (⟨u, hverts.symm ▸ H₂.1.edge_vert huv⟩ : H₁.1.verts) ≠
          ⟨v, hverts.symm ▸ H₂.1.edge_vert huv.symm⟩ := fun h ↦ huv.ne (congrArg Subtype.val h)
      exact e₁.map_rel_iff.mp (e₁.injective.ne hne')
  have hle_C4 :
      Nat.card {H : (dualGraph M).Subgraph // Subgraph.IsStrongProjective H} ≤ C4.card := by
    calc Nat.card {H : (dualGraph M).Subgraph // Subgraph.IsStrongProjective H}
        ≤ Nat.card C4 := Nat.card_le_card_of_injective φ hφ_inj
      _ = C4.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hV4 : 4 ≤ Nat.card V := h3.four_le_natCard_of_three
  have hF_eq : Nat.card M.Face = Nat.card V / 2 + 2 :=
    natCard_face_eq_div_two_add_two_of_cubic hcubic h3 hM
  have hF3 : 3 ≤ Fintype.card M.Face := by rw [← Nat.card_eq_fintype_card, hF_eq]; omega
  have hbound := card_fourClique_le_sub_three_of_isWagnerPlanar hF3
    (isWagnerPlanar_dualGraph hM h3)
  rw [← Nat.card_eq_fintype_card, hF_eq] at hbound
  exact hle_C4.trans (hbound.trans (by omega))

end Papers.arxiv_2407_17972
