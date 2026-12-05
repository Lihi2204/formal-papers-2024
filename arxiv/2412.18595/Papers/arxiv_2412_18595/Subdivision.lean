module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Bazargani, Therese Biedl, Prosenjit
   Bose, Anil Maheshwari, Babak Miraftab, "The basis number of 1-planar graphs",
   arXiv:2412.18595, https://arxiv.org/abs/2412.18595. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18595/README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import Papers.arxiv_2412_18595.EdgeReplacement

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# Parallel Edge Duplication and Edge Subdivision Invariance

This module formalizes parallel edge duplication (Corollary 3.5) and edge subdivision invariance
with exact charge preservation (Lemma 3.6) for `arXiv:2412.18595v1` (*The basis number of 1-planar
graphs*, Section 3) under standard Lean axioms:

* **Parallel edge duplication (Corollary 3.5)**: `twoParallelEdges`,
  `multigraphBasisNumber_twoParallelEdges`, `augmentedMultigraphBasisNumber_twoParallelEdges`, and
  `multigraphBasisNumber_multigraphAddEdge_le_max_two`.
* **Edge subdivision invariance & charge preservation (Lemma 3.6)**: `subdivideMultigraphEdge`,
  `subdivideMultigraphCycleEquiv`,
  `exists_isMultigraphCycleBasis_subdivideMultigraphEdge_charge_eq`,
  `multigraphBasisNumber_subdivideMultigraphEdge`, `subdivideEdgeIso`,
  `exists_isCycleBasis_subdivideEdge_charge_eq`, `basisNumber_subdivideEdge`,
  `iteratedSubdivideEdge`, `basisNumber_iteratedSubdivideEdge`, and
  `subdivideEdgeIsoOfDegreeTwo`.

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 3):

* Corollary 3.5 (L622–627): `twoParallelEdges`, `multigraphBasisNumber_twoParallelEdges`,
  `augmentedMultigraphBasisNumber_twoParallelEdges`,
  `multigraphBasisNumber_multigraphAddEdge_le_max_two`.
* `\label{subdivide}` / `\label{lem:subdivide}` (Lemma 3.6, L632–648): `subdivideMultigraphEdge`,
  `subdivideMultigraphCycleEquiv`,
  `exists_isMultigraphCycleBasis_subdivideMultigraphEdge_charge_eq`,
  `multigraphBasisNumber_subdivideMultigraphEdge`, `subdivideEdgeIso`,
  `exists_isCycleBasis_subdivideEdge_charge_eq`, `basisNumber_subdivideEdge`,
  `iteratedSubdivideEdge`, `basisNumber_iteratedSubdivideEdge`, and
  `subdivideEdgeIsoOfDegreeTwo`.

-/

public section

open Set Function
open scoped Graph Sym2

namespace Papers.arxiv_2412_18595

private lemma zmod2_eq_one_of_ne_zero' {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

/-! ### 1. Parallel Edge Duplication (Corollary 3.5) -/

section ParallelEdgeDuplication

/-- The digon multigraph consisting of two parallel edges (`false` and `true`) between two distinct
vertices (`false` and `true`). -/
@[expose]
def twoParallelEdges : Graph Bool Bool := Graph.banana false true Set.univ

private lemma twoParallelEdges_vertexSet : V(twoParallelEdges) = Set.univ := by
  ext x; cases x <;> simp [twoParallelEdges]

private lemma twoParallelEdges_isLink (e x y : Bool) :
    twoParallelEdges.IsLink e x y ↔ (x = false ∧ y = true) ∨ (x = true ∧ y = false) := by
  simp [twoParallelEdges]

private lemma twoParallelEdges_isNonloopAt (e x : Bool) : twoParallelEdges.IsNonloopAt e x := by
  cases x
  · exact ⟨true, Bool.false_ne_true.symm,
      (twoParallelEdges_isLink e false true).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨false, Bool.false_ne_true,
      (twoParallelEdges_isLink e true false).mpr (Or.inr ⟨rfl, rfl⟩)⟩

private lemma mem_cycleSpace_twoParallelEdges_iff (c : E(twoParallelEdges) → ZMod 2) :
    c ∈ multigraphCycleSpace twoParallelEdges ↔
      c ⟨false, by simp [twoParallelEdges]⟩ = c ⟨true, by simp [twoParallelEdges]⟩ := by
  classical
  let e0 : E(twoParallelEdges) := ⟨false, by simp [twoParallelEdges]⟩
  let e1 : E(twoParallelEdges) := ⟨true, by simp [twoParallelEdges]⟩
  let _ : Fintype E(twoParallelEdges) := Fintype.ofFinite _
  have huniv : (Finset.univ : Finset E(twoParallelEdges)) = {e0, e1} := by
    ext ⟨b, _⟩; cases b <;> simp [e0, e1]
  have hne : e0 ≠ e1 := fun h ↦ Bool.false_ne_true (congrArg Subtype.val h)
  have hbnd : ∀ v : V(twoParallelEdges),
      multigraphBoundary twoParallelEdges c v = c e0 + c e1 := fun v ↦ by
    rw [multigraphBoundary_apply, huniv, Finset.sum_pair hne]; simp [twoParallelEdges_isNonloopAt]
  rw [mem_multigraphCycleSpace_iff, funext_iff]
  constructor
  · intro h
    have h0 := h ⟨false, by simp [twoParallelEdges]⟩
    rw [hbnd, Pi.zero_apply] at h0
    exact CharTwo.add_eq_zero.mp h0
  · intro h v; rw [hbnd, h, Pi.zero_apply, CharTwo.add_self_eq_zero]

private def twoParallelEdgesCycle : multigraphCycleSpace twoParallelEdges :=
  ⟨fun _ ↦ 1, (mem_cycleSpace_twoParallelEdges_iff _).mpr rfl⟩

private lemma twoParallelEdgesCycle_basis :
    IsMultigraphCycleBasis twoParallelEdges {twoParallelEdgesCycle} := by
  refine ⟨?_, ?_⟩
  · rw [linearIndependent_iff']
    intro s g hsum i hi
    have hi_eq : i = ⟨twoParallelEdgesCycle, Finset.mem_singleton_self _⟩ :=
      Subtype.ext (Finset.mem_singleton.mp i.2)
    have hs : s = {⟨twoParallelEdgesCycle, Finset.mem_singleton_self _⟩} := by
      ext j; simp only [Finset.mem_singleton]
      exact ⟨fun _ ↦ Subtype.ext (Finset.mem_singleton.mp j.2), fun h ↦ h ▸ hi_eq ▸ hi⟩
    rw [hs, Finset.sum_singleton] at hsum
    simpa [twoParallelEdgesCycle, hi_eq] using
      congrFun (congrArg Subtype.val hsum) ⟨false, by simp [twoParallelEdges]⟩
  · rw [eq_top_iff]; intro c _
    have hce : c = c.1 ⟨false, by simp [twoParallelEdges]⟩ • twoParallelEdgesCycle := by
      ext ⟨b, _⟩; cases b
      · simp [twoParallelEdgesCycle]
      · simpa [twoParallelEdgesCycle] using ((mem_cycleSpace_twoParallelEdges_iff c.1).mp c.2).symm
    rw [hce]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_singleton_self _))

/-- The two-parallel-edge multigraph has `multigraphBasisNumber twoParallelEdges = 1`. -/
theorem multigraphBasisNumber_twoParallelEdges :
    multigraphBasisNumber twoParallelEdges = 1 := by
  have hle : multigraphBasisNumber twoParallelEdges ≤ 1 := by
    refine multigraphBasisNumber_le_of_isMultigraphKBasis ⟨twoParallelEdgesCycle_basis, fun f ↦ ?_⟩
    classical
    rw [multigraphCharge_def]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hge : 1 ≤ multigraphBasisNumber twoParallelEdges := by
    by_contra hlt
    have h0 : multigraphBasisNumber twoParallelEdges = 0 := by omega
    obtain ⟨B, hB⟩ := exists_isMultigraphKBasis_multigraphBasisNumber twoParallelEdges
    rw [h0] at hB
    have hB0 : ∀ c ∈ B, c = 0 := fun c hc ↦ by
      ext f; by_contra hne
      have hpos : 0 < multigraphCharge B f := by
        classical
        rw [multigraphCharge_def, Finset.card_pos]
        exact ⟨c, Finset.mem_filter.mpr ⟨hc, hne⟩⟩
      have := hB.2 f; omega
    have hzero : twoParallelEdgesCycle = 0 :=
      Submodule.span_induction (p := fun c _ ↦ c = 0)
        (fun c hc ↦ hB0 c hc) rfl (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
        (fun _ _ _ h1 ↦ by simp [h1]) (by rw [hB.1.2]; trivial)
    exact one_ne_zero (congrFun (congrArg Subtype.val hzero) ⟨false, by simp [twoParallelEdges]⟩)
  omega

/-- Exact $\ell$-augmented basis number of two parallel edges:
`augmentedMultigraphBasisNumber twoParallelEdges false true ℓ = 1 + (ℓ + 1) / 2`. -/
theorem augmentedMultigraphBasisNumber_twoParallelEdges (ℓ : ℕ) :
    augmentedMultigraphBasisNumber twoParallelEdges false true ℓ = 1 + (ℓ + 1) / 2 := by
  classical
  let e0 : E(twoParallelEdges) := ⟨false, by simp [twoParallelEdges]⟩
  let e1 : E(twoParallelEdges) := ⟨true, by simp [twoParallelEdges]⟩
  have hle : augmentedMultigraphBasisNumber twoParallelEdges false true ℓ ≤ 1 + (ℓ + 1) / 2 := by
    let p0 : twoParallelEdges.Walk false true :=
      Graph.Walk.cons false
        ((twoParallelEdges_isLink false false true).mpr (Or.inl ⟨rfl, rfl⟩)) .nil
    let p1 : twoParallelEdges.Walk false true :=
      Graph.Walk.cons true
        ((twoParallelEdges_isLink true false true).mpr (Or.inl ⟨rfl, rfl⟩)) .nil
    have hp0 : p0.IsPath := by rw [Graph.Walk.isPath_def]; simp [p0]
    have hp1 : p1.IsPath := by rw [Graph.Walk.isPath_def]; simp [p1]
    let P : Fin ℓ → twoParallelEdges.Walk false true := fun i ↦ if i.1 < (ℓ + 1) / 2 then p0 else p1
    have hP : ∀ i, (P i).IsPath := fun i ↦ by dsimp [P]; split_ifs <;> assumption
    refine augmentedMultigraphBasisNumber_le_of_isAugmented
      (isAugmentedMultigraphKBasis_iff.mpr ⟨twoParallelEdgesCycle_basis, hP, ?_⟩)
    intro ⟨b, hb⟩
    have hchB : multigraphCharge {twoParallelEdgesCycle} ⟨b, hb⟩ = 1 := by
      rw [multigraphCharge_def, Finset.filter_singleton]
      simp [twoParallelEdgesCycle]
    rw [hchB, multigraphPathFamilyCharge_eq_card_mem_edges hP ⟨b, hb⟩]
    dsimp only
    cases b
    · have hsub : (Finset.univ.filter fun i : Fin ℓ ↦ false ∈ (P i).edges).image Fin.val ⊆
          Finset.range ((ℓ + 1) / 2) := by
        intro n hn; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
        rw [Finset.mem_range]; by_contra hge
        have hmem := (Finset.mem_filter.mp hi).2
        simp only [P, hge, ↓reduceIte, p1, Graph.Walk.edges_cons, Graph.Walk.edges_nil,
          List.mem_singleton, Bool.false_eq_true] at hmem
      have hcard : (Finset.univ.filter fun i : Fin ℓ ↦ false ∈ (P i).edges).card ≤ (ℓ + 1) / 2 := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      omega
    · have hge_of : ∀ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ true ∈ (P i).edges),
          ¬ i.1 < (ℓ + 1) / 2 := fun i hi hlt ↦ by
        have hmem := (Finset.mem_filter.mp hi).2
        simp only [P, hlt, ↓reduceIte, p0, Graph.Walk.edges_cons, Graph.Walk.edges_nil,
          List.mem_singleton, Bool.true_eq_false] at hmem
      have hsub : (Finset.univ.filter fun i : Fin ℓ ↦ true ∈ (P i).edges).image
          (fun i : Fin ℓ ↦ i.1 - (ℓ + 1) / 2) ⊆ Finset.range ((ℓ + 1) / 2) := by
        intro n hn; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
        rw [Finset.mem_range]; have := hge_of i hi; omega
      have hinj : Set.InjOn (fun i : Fin ℓ ↦ i.1 - (ℓ + 1) / 2)
          ((Finset.univ.filter fun i : Fin ℓ ↦ true ∈ (P i).edges) : Set (Fin ℓ)) := by
        intro i hi j hj hEq
        dsimp only at hEq
        have := hge_of i hi; have := hge_of j hj
        exact Fin.ext (by omega)
      have hcard : (Finset.univ.filter fun i : Fin ℓ ↦ true ∈ (P i).edges).card ≤ (ℓ + 1) / 2 := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      omega
  have hge : 1 + (ℓ + 1) / 2 ≤ augmentedMultigraphBasisNumber twoParallelEdges false true ℓ := by
    have hreach : twoParallelEdges.Reachable false true :=
      Graph.IsLink.reachable (e := false)
        ((twoParallelEdges_isLink false false true).mpr (Or.inl ⟨rfl, rfl⟩))
    obtain ⟨B, P, haug⟩ :=
      exists_isAugmentedMultigraphKBasis_augmentedMultigraphBasisNumber hreach ℓ
    obtain ⟨hB, hP, hch⟩ := isAugmentedMultigraphKBasis_iff.mp haug
    have hcyc_mem : twoParallelEdgesCycle ∈ B := by
      by_contra hnot
      have hB0 : ∀ c ∈ B, c = 0 := fun c hc ↦ by
        ext ⟨b, _⟩
        have hEq := (mem_cycleSpace_twoParallelEdges_iff c.1).mp c.2
        by_cases h0 : c.1 e0 = 0
        · cases b <;> [exact h0; exact hEq.symm.trans h0]
        · have h1 : c.1 e0 = 1 := zmod2_eq_one_of_ne_zero' h0
          exfalso; apply hnot
          have hc_eq : c = twoParallelEdgesCycle := by
            ext ⟨b', _⟩; cases b' <;> [exact h1; exact hEq.symm.trans h1]
          exact hc_eq ▸ hc
      have hzero : twoParallelEdgesCycle = 0 :=
        Submodule.span_induction (p := fun c _ ↦ c = 0)
          (fun c hc ↦ hB0 c hc) rfl (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
          (fun _ _ _ h1 ↦ by simp [h1]) (by rw [hB.2]; trivial)
      exact one_ne_zero (congrFun (congrArg Subtype.val hzero) e0)
    have hB_ge : ∀ f : E(twoParallelEdges), 1 ≤ multigraphCharge B f := fun f ↦ by
      rw [multigraphCharge_def]
      exact Finset.card_pos.mpr ⟨twoParallelEdgesCycle,
        Finset.mem_filter.mpr ⟨hcyc_mem, by simp [twoParallelEdgesCycle]⟩⟩
    have hP_sum : ℓ ≤ multigraphPathFamilyCharge P e0 + multigraphPathFamilyCharge P e1 := by
      rw [multigraphPathFamilyCharge_eq_card_mem_edges hP e0,
        multigraphPathFamilyCharge_eq_card_mem_edges hP e1]
      have hcov : (Finset.univ : Finset (Fin ℓ)) ⊆
          (Finset.univ.filter fun i : Fin ℓ ↦ false ∈ (P i).edges) ∪
            (Finset.univ.filter fun i : Fin ℓ ↦ true ∈ (P i).edges) := by
        intro i _; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        cases hp : P i with
        | cons e _ _ =>
          cases e
          · exact Or.inl ⟨Finset.mem_univ _, by simp⟩
          · exact Or.inr ⟨Finset.mem_univ _, by simp⟩
      calc ℓ = (Finset.univ : Finset (Fin ℓ)).card := by simp
        _ ≤ _ := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have := hch e0; have := hch e1; have := hB_ge e0; have := hB_ge e1; omega
  omega

/-- Parallel edge duplication: if `G` already has an edge `e` linking `u` and `v`, then adding a
parallel copy `multigraphAddEdge G u v` satisfies
`multigraphBasisNumber (multigraphAddEdge G u v) ≤ max (multigraphBasisNumber G) 2`. -/
theorem multigraphBasisNumber_multigraphAddEdge_le_max_two {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {e : β} {u v : α} (hlink : G.IsLink e u v) :
    multigraphBasisNumber (multigraphAddEdge G u v) ≤ max (multigraphBasisNumber G) 2 := by
  classical
  by_cases huv : u = v
  · subst huv
    let G' := multigraphAddEdge G u u
    let H := (G'.deleteEdges {Sum.inr ()}).induce V(G)
    have hle : H ≤ G' :=
      ((G'.deleteEdges {Sum.inr ()}).induce_le subset_union_left).trans Graph.deleteEdges_le
    have hVH : V(H) = V(G) := Graph.vertexSet_induce _ _
    have _ : Finite V(H) := by rw [hVH]; infer_instance
    have _ : Finite E(H) := (Set.toFinite E(G')).subset hle.edgeSet_mono
    have hEH : E(H) = Sum.inl '' E(G) := by
      ext x; cases x with
      | inl g =>
        simp only [H, G', Graph.edgeSet_induce, Graph.deleteEdges_isLink, mem_singleton_iff,
          mem_image, Sum.inl.injEq, exists_eq_right]
        exact ⟨fun ⟨_, _, ⟨h, _⟩, _, _⟩ ↦
            ((multigraphAddEdge_isLink_inl G u u g _ _).mp h).edge_mem,
          fun hg ↦ let ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet hg
            ⟨a, b, ⟨hab, Sum.inl_ne_inr⟩, hab.left_mem, hab.right_mem⟩⟩
      | inr u₀ => cases u₀; simp [H, Graph.edgeSet_induce]
    let eMap : E(G) → E(H) := fun g ↦ ⟨Sum.inl g.1, hEH.symm.subset (mem_image_of_mem _ g.2)⟩
    have hiso : Graph.Iso G H :=
      { vertexEquiv :=
          { toFun := fun x ↦ ⟨x.1, hVH.symm.subset x.2⟩, invFun := fun x ↦ ⟨x.1, hVH.subset x.2⟩,
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        edgeEquiv := Equiv.ofBijective eMap
          ⟨fun _ _ h ↦ Subtype.ext (Sum.inl_injective (Subtype.ext_iff.mp h)), fun g' ↦ by
            obtain ⟨f, hf, hEq⟩ := hEH.subset g'.2; exact ⟨⟨f, hf⟩, Subtype.ext hEq⟩⟩
        map_isLink_iff := fun g x y ↦ by
          change H.IsLink (eMap g).1 x.1 y.1 ↔ G.IsLink g.1 x.1 y.1
          simp [eMap, H, G', Graph.induce_isLink, x.2, y.2] }
    obtain ⟨B, hB⟩ := exists_isMultigraphKBasis_multigraphBasisNumber H
    let eLoop : E(G') := ⟨Sum.inr (), Or.inr rfl⟩
    let cLoop : multigraphCycleSpace G' :=
      ⟨Pi.single eLoop 1, by
        rw [mem_multigraphCycleSpace_iff]; ext w
        rw [multigraphBoundary_single_eq G' (show G'.IsLink eLoop.1 u u from Or.inl ⟨rfl, rfl⟩) w,
          Pi.zero_apply, CharTwo.add_self_eq_zero]⟩
    let ι := multigraphCycleSpaceMapLe hle
    let S : Finset (multigraphCycleSpace G') := insert cLoop (B.image ι)
    have hspan : Submodule.span (ZMod 2) (S : Set (multigraphCycleSpace G')) = ⊤ := by
      rw [eq_top_iff]; intro d _
      let d₀ : multigraphCycleSpace G' := d - d.1 eLoop • cLoop
      have hd₀_mem : ∀ x : E(G'), x.1 ∉ E(H) → d₀.1 x = 0 := fun x hxH ↦ by
        have hx : x = eLoop := Subtype.ext <| by
          have hx' : x.1 ∈ (Sum.inl '' E(G)) ∪ {Sum.inr ()} := x.2
          rw [← hEH] at hx'
          exact mem_singleton_iff.mp (hx'.resolve_left hxH)
        rw [hx]; simp [d₀, cLoop]
      have hc_mem : (fun x : E(H) ↦ d₀.1 ⟨x.1, hle.edgeSet_mono x.2⟩) ∈ multigraphCycleSpace H := by
        let _ : Fintype E(H) := Fintype.ofFinite E(H)
        let _ : Fintype E(G') := Fintype.ofFinite E(G')
        rw [mem_multigraphCycleSpace_iff]; ext w
        rw [multigraphBoundary_apply, Pi.zero_apply]
        have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E(G'))
          (fun x : E(G') ↦ x.1 ∈ E(H))
          (fun x : E(G') ↦ if G'.IsNonloopAt x.1 w.1 then d₀.1 x else 0)
        have hzero : (∑ x ∈ Finset.univ.filter (fun x : E(G') ↦ x.1 ∉ E(H)),
            if G'.IsNonloopAt x.1 w.1 then d₀.1 x else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by simp [hd₀_mem x (Finset.mem_filter.mp hx).2]
        have hbij : (∑ x : E(H), if H.IsNonloopAt x.1 w.1 then
              d₀.1 ⟨x.1, hle.edgeSet_mono x.2⟩ else 0) =
            ∑ x ∈ Finset.univ.filter (fun x : E(G') ↦ x.1 ∈ E(H)),
              if G'.IsNonloopAt x.1 w.1 then d₀.1 x else 0 :=
          Finset.sum_bij (fun x _ ↦ ⟨x.1, hle.edgeSet_mono x.2⟩)
            (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
            (fun _ _ _ _ h ↦ by ext1; simpa using congrArg (fun z ↦ z.1) h)
            (fun x hx ↦ ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
            (fun x _ ↦ if_congr (hle.isNonloopAt_congr x.2) rfl rfl)
        calc (∑ x : E(H), if H.IsNonloopAt x.1 w.1 then d₀.1 ⟨x.1, hle.edgeSet_mono x.2⟩ else 0)
            = (∑ x ∈ Finset.univ.filter (fun x : E(G') ↦ x.1 ∈ E(H)),
                if G'.IsNonloopAt x.1 w.1 then d₀.1 x else 0) +
              (∑ x ∈ Finset.univ.filter (fun x : E(G') ↦ x.1 ∉ E(H)),
                if G'.IsNonloopAt x.1 w.1 then d₀.1 x else 0) := by rw [hbij, hzero, add_zero]
          _ = ∑ x : E(G'), if G'.IsNonloopAt x.1 w.1 then d₀.1 x else 0 := hsplit
          _ = multigraphBoundary G' d₀.1 ⟨w.1, hle.vertexSet_mono w.2⟩ :=
                (multigraphBoundary_apply G' d₀.1 ⟨w.1, hle.vertexSet_mono w.2⟩).symm
          _ = 0 := by rw [(mem_multigraphCycleSpace_iff G' d₀.1).mp d₀.2, Pi.zero_apply]
      have hιc : ι ⟨_, hc_mem⟩ = d₀ := by
        ext x; by_cases hx : x.1 ∈ E(H) <;> simp [ι, hx, hd₀_mem x]
      have hd₀_span : d₀ ∈ Submodule.span (ZMod 2) (S : Set _) := by
        have hmap : d₀ ∈ Submodule.span (ZMod 2) ((B.image ι : Finset _) : Set _) := by
          rw [← hιc, Finset.coe_image, ← Submodule.map_span]
          exact Submodule.mem_map_of_mem (by rw [hB.1.2]; trivial)
        exact Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hmap
      have hloop_span : d.1 eLoop • cLoop ∈ Submodule.span (ZMod 2) (S : Set _) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_insert_self _ _))
      simpa [d₀] using add_mem hd₀_span hloop_span
    have hch : ∀ x : E(G'), multigraphCharge S x ≤ max (multigraphBasisNumber G) 2 := by
      intro x; by_cases hx : x = eLoop
      · subst hx
        have h0 : multigraphCharge (B.image ι) eLoop = 0 :=
          multigraphCharge_image_mapLe_eq_zero_of_notMem hle B eLoop (by rw [hEH]; simp [eLoop])
        have hins : multigraphCharge S eLoop ≤ multigraphCharge (B.image ι) eLoop + 1 := by
          rw [multigraphCharge_def, multigraphCharge_def, Finset.filter_insert]
          split_ifs
          · exact Finset.card_insert_le _ _
          · exact Nat.le_succ _
        omega
      · have hxH : x.1 ∈ E(H) := by
          have hx' : x.1 ∈ (Sum.inl '' E(G)) ∪ {Sum.inr ()} := x.2
          rw [← hEH] at hx'
          exact hx'.resolve_right fun hs ↦ hx (Subtype.ext (mem_singleton_iff.mp hs))
        have hc0 : cLoop.1 x = 0 := by simp [cLoop, Pi.single_eq_of_ne hx]
        have heq : multigraphCharge S x = multigraphCharge (B.image ι) x := by
          rw [multigraphCharge_def, multigraphCharge_def, Finset.filter_insert]
          simp [hc0]
        rw [heq]
        have hleH := (multigraphCharge_image_mapLe_le_of_mem hle B x hxH).trans (hB.2 ⟨x.1, hxH⟩)
        rw [← multigraphBasisNumber_congr hiso] at hleH
        exact hleH.trans (le_max_left _ _)
    obtain ⟨B', _, hB'⟩ := exists_isMultigraphKBasis_subset hspan hch
    exact multigraphBasisNumber_le_of_isMultigraphKBasis hB'
  · let M := replaceMultigraphEdge G e u v twoParallelEdges false true
    have hVM : V(M) = Sum.inl '' V(G) := by
      ext x
      simp only [M, vertexSet_replaceMultigraphEdge, twoParallelEdges_vertexSet, mem_union,
        mem_image, mem_univ, true_and, or_iff_left_iff_imp]
      rintro ⟨b, rfl⟩; cases b
      · rw [replaceEmbedRight_left]; exact ⟨u, hlink.left_mem, rfl⟩
      · rw [replaceEmbedRight_right u v Bool.false_ne_true]; exact ⟨v, hlink.right_mem, rfl⟩
    have hVG' : V(multigraphAddEdge G u v) = V(G) :=
      vertexSet_multigraphAddEdge_of_mem hlink.left_mem hlink.right_mem
    let vMap : V(multigraphAddEdge G u v) → V(M) := fun x ↦
      ⟨Sum.inl x.1, hVM.symm.subset (mem_image_of_mem _ (hVG'.subset x.2))⟩
    let eMap : E(multigraphAddEdge G u v) → E(M) := fun d ↦
      match d with
      | ⟨.inl g, hd⟩ =>
          if hge : g = e then ⟨Sum.inr false, Or.inr ⟨false, trivial, rfl⟩⟩
          else
            have hgG : g ∈ E(G) := by
              have h' := hd; rw [edgeSet_multigraphAddEdge] at h'
              rcases h' with ⟨_, hg', hEq⟩ | hEq
              · exact Sum.inl_injective hEq ▸ hg'
              · exact nomatch mem_singleton_iff.mp hEq
            ⟨Sum.inl g, Or.inl ⟨g, ⟨hgG, hge⟩, rfl⟩⟩
      | ⟨.inr (), _⟩ => ⟨Sum.inr true, Or.inr ⟨true, trivial, rfl⟩⟩
    have heMap_bij : Bijective eMap := by
      constructor
      · rintro ⟨g₁ | u₁, _⟩ ⟨g₂ | u₂, _⟩ hEq
        · by_cases h1e : g₁ = e <;> by_cases h2e : g₂ = e
          · exact Subtype.ext (congrArg Sum.inl (h1e.trans h2e.symm))
          · simp only [eMap, h1e, h2e, ↓reduceDIte] at hEq; exact nomatch Subtype.ext_iff.mp hEq
          · simp only [eMap, h1e, h2e, ↓reduceDIte] at hEq; exact nomatch Subtype.ext_iff.mp hEq
          · simp only [eMap, h1e, h2e, ↓reduceDIte] at hEq
            exact Subtype.ext (congrArg Sum.inl (Sum.inl_injective (Subtype.ext_iff.mp hEq)))
        · cases u₂; by_cases h1e : g₁ = e
          · simp only [eMap, h1e, ↓reduceDIte] at hEq
            exact nomatch Sum.inr_injective (Subtype.ext_iff.mp hEq)
          · simp only [eMap, h1e, ↓reduceDIte] at hEq; exact nomatch Subtype.ext_iff.mp hEq
        · cases u₁; by_cases h2e : g₂ = e
          · simp only [eMap, h2e, ↓reduceDIte] at hEq
            exact nomatch Sum.inr_injective (Subtype.ext_iff.mp hEq)
          · simp only [eMap, h2e, ↓reduceDIte] at hEq; exact nomatch Subtype.ext_iff.mp hEq
        · cases u₁; cases u₂; rfl
      · rintro ⟨g | b, hm⟩
        · have hg : g ∈ E(G) ∧ g ≠ e := by
            have h' := hm; rw [edgeSet_replaceMultigraphEdge] at h'
            rcases h' with ⟨_, hg', hEq⟩ | ⟨_, _, hEq⟩
            · exact Sum.inl_injective hEq ▸ hg'
            · exact nomatch hEq
          exact ⟨⟨Sum.inl g, Or.inl (mem_image_of_mem _ hg.1)⟩, by simp [eMap, hg.2]⟩
        · cases b
          · exact ⟨⟨Sum.inl e, Or.inl (mem_image_of_mem _ hlink.edge_mem)⟩, by simp [eMap]⟩
          · exact ⟨⟨Sum.inr (), Or.inr rfl⟩, rfl⟩
    have hiso : Graph.Iso (multigraphAddEdge G u v) M :=
      { vertexEquiv := Equiv.ofBijective vMap
          ⟨fun _ _ h ↦ Subtype.ext (Sum.inl_injective (Subtype.ext_iff.mp h)), fun y ↦ by
            obtain ⟨a, ha, hEq⟩ := hVM.subset y.2
            exact ⟨⟨a, hVG'.symm.subset ha⟩, Subtype.ext hEq⟩⟩
        edgeEquiv := Equiv.ofBijective eMap heMap_bij
        map_isLink_iff := fun d x y ↦ by
          change M.IsLink (eMap d).1 (Sum.inl x.1) (Sum.inl y.1) ↔
            (multigraphAddEdge G u v).IsLink d.1 x.1 y.1
          have hpair : ∀ b : Bool,
              (∃ p q : Bool, twoParallelEdges.IsLink b p q ∧
                replaceEmbedRight u v false true p = Sum.inl x.1 ∧
                replaceEmbedRight u v false true q = Sum.inl y.1) ↔
              (x.1 = u ∧ y.1 = v) ∨ (x.1 = v ∧ y.1 = u) := fun b ↦
            ⟨fun ⟨p, q, hpq, hp, hq⟩ ↦ by
              rcases (twoParallelEdges_isLink b p q).mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [replaceEmbedRight_left] at hp
                rw [replaceEmbedRight_right u v Bool.false_ne_true] at hq
                exact Or.inl ⟨(Sum.inl_injective hp).symm, (Sum.inl_injective hq).symm⟩
              · rw [replaceEmbedRight_right u v Bool.false_ne_true] at hp
                rw [replaceEmbedRight_left] at hq
                exact Or.inr ⟨(Sum.inl_injective hp).symm, (Sum.inl_injective hq).symm⟩,
             fun h ↦ h.elim
              (fun ⟨hx, hy⟩ ↦ ⟨false, true,
                (twoParallelEdges_isLink b false true).mpr (Or.inl ⟨rfl, rfl⟩),
                by rw [replaceEmbedRight_left, hx],
                by rw [replaceEmbedRight_right u v Bool.false_ne_true, hy]⟩)
              (fun ⟨hx, hy⟩ ↦ ⟨true, false,
                (twoParallelEdges_isLink b true false).mpr (Or.inr ⟨rfl, rfl⟩),
                by rw [replaceEmbedRight_right u v Bool.false_ne_true, hx],
                by rw [replaceEmbedRight_left, hy]⟩)⟩
          rcases d with ⟨g | u₀, _⟩
          · by_cases hge : g = e
            · subst hge; simp only [eMap, ↓reduceDIte, multigraphAddEdge_isLink_inl]
              change (∃ p q : Bool, twoParallelEdges.IsLink false p q ∧ _ ∧ _) ↔ G.IsLink g x.1 y.1
              rw [hpair false]
              exact ⟨fun h ↦ h.elim (fun ⟨hx, hy⟩ ↦ by rw [hx, hy]; exact hlink)
                  (fun ⟨hx, hy⟩ ↦ by rw [hx, hy]; exact hlink.symm),
                fun hxy ↦ (hlink.eq_and_eq_or_eq_and_eq hxy).imp
                  (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩)⟩
            · simp only [eMap, hge, ↓reduceDIte, multigraphAddEdge_isLink_inl]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨hge, h⟩⟩
          · cases u₀; simp only [eMap, multigraphAddEdge_isLink_inr]
            exact hpair true }
    obtain ⟨BG, hBG⟩ := exists_isMultigraphKBasis_multigraphBasisNumber G
    have hreach : twoParallelEdges.Reachable false true :=
      Graph.IsLink.reachable (e := false)
        ((twoParallelEdges_isLink false false true).mpr (Or.inl ⟨rfl, rfl⟩))
    have hbound := multigraphBasisNumber_replaceMultigraphEdge_le hlink huv hreach
      Bool.false_ne_true hBG
    rw [augmentedMultigraphBasisNumber_twoParallelEdges] at hbound
    rw [multigraphBasisNumber_congr hiso]
    have := hBG.2 ⟨e, hlink.edge_mem⟩
    exact hbound.trans (by omega)

end ParallelEdgeDuplication

/-! ### 2. Edge Subdivision Invariance and Exact Charge Preservation (Lemma 3.6) -/

section EdgeSubdivision

variable {α β : Type*}

/-- Multigraph obtained from `G` by subdividing edge `e` (with endpoints `u, v`) with a new vertex
`Sum.inr ()`, replacing `e` by `Sum.inr false` (linking `u` and `Sum.inr ()`) and `Sum.inr true`
(linking `Sum.inr ()` and `v`). -/
@[expose]
def subdivideMultigraphEdge (G : Graph α β) (e : β) (u v : α) :
    Graph (α ⊕ Unit) (β ⊕ Bool) where
  vertexSet := (Sum.inl '' (V(G) ∪ {u, v})) ∪ {Sum.inr ()}
  edgeSet := (Sum.inl '' (E(G) \ {e})) ∪ {Sum.inr false, Sum.inr true}
  IsLink
    | .inl g, .inl a, .inl b => g ≠ e ∧ G.IsLink g a b
    | .inl _, _, _ => False
    | .inr false, x, y => (x = Sum.inl u ∧ y = Sum.inr ()) ∨ (x = Sum.inr () ∧ y = Sum.inl u)
    | .inr true, x, y => (x = Sum.inr () ∧ y = Sum.inl v) ∨ (x = Sum.inl v ∧ y = Sum.inr ())
  isLink_symm
    | .inl _, _ =>
        ⟨by rintro (_ | _) (_ | _) h <;> first | exact False.elim h | exact ⟨h.1, h.2.symm⟩⟩
    | .inr false, _ =>
        ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
    | .inr true, _ =>
        ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink
    | .inl _, .inl _, .inl _, .inl _, .inl _, h1, h2 =>
        (h1.2.left_eq_or_eq h2.2).imp (congrArg Sum.inl) (congrArg Sum.inl)
    | .inl _, .inl _, .inl _, .inr _, _, _, h2 => False.elim h2
    | .inl _, .inl _, .inl _, .inl _, .inr _, _, h2 => False.elim h2
    | .inl _, .inl _, .inr _, _, _, h1, _ => False.elim h1
    | .inl _, .inr _, _, _, _, h1, _ => False.elim h1
    | .inr false, _, _, _, _, h1, h2 => by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    | .inr true, _, _, _, _, h1, h2 => by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink
    | .inl g => by
        simp only [mem_union, mem_image, mem_sdiff, mem_singleton_iff, Sum.inl.injEq,
          exists_eq_right, mem_insert_iff, reduceCtorEq, or_self, or_false]
        constructor
        · rintro ⟨hg, hge⟩
          obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet hg
          exact ⟨Sum.inl a, Sum.inl b, hge, hab⟩
        · rintro ⟨_ | a, _ | b, h⟩
          · exact ⟨h.2.edge_mem, h.1⟩
          · exact False.elim h
          · exact False.elim h
          · exact False.elim h
    | .inr false =>
        ⟨fun _ ↦ ⟨Sum.inl u, Sum.inr (), Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Or.inr (Or.inl rfl)⟩
    | .inr true =>
        ⟨fun _ ↦ ⟨Sum.inr (), Sum.inl v, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Or.inr (Or.inr rfl)⟩
  left_mem_of_isLink
    | .inl _, .inl _, .inl _, h => Or.inl ⟨_, Or.inl h.2.left_mem, rfl⟩
    | .inl _, .inl _, .inr _, h => False.elim h
    | .inl _, .inr _, _, h => False.elim h
    | .inr false, _, _, h => h.elim (fun ⟨hx, _⟩ ↦ hx ▸ Or.inl ⟨u, Or.inr (Or.inl rfl), rfl⟩)
        (fun ⟨hx, _⟩ ↦ hx ▸ Or.inr rfl)
    | .inr true, _, _, h => h.elim (fun ⟨hx, _⟩ ↦ hx ▸ Or.inr rfl)
        (fun ⟨hx, _⟩ ↦ hx ▸ Or.inl ⟨v, Or.inr (Or.inr rfl), rfl⟩)

@[simp]
theorem vertexSet_subdivideMultigraphEdge (G : Graph α β) (e : β) (u v : α) :
    V(subdivideMultigraphEdge G e u v) = (Sum.inl '' (V(G) ∪ {u, v})) ∪ {Sum.inr ()} := rfl

theorem vertexSet_subdivideMultigraphEdge_of_mem {G : Graph α β} {e : β} {u v : α}
    (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    V(subdivideMultigraphEdge G e u v) = (Sum.inl '' V(G)) ∪ {Sum.inr ()} := by
  have hU : V(G) ∪ {u, v} = V(G) :=
    union_eq_left.mpr fun _ hx ↦ by rcases hx with rfl | rfl <;> assumption
  rw [vertexSet_subdivideMultigraphEdge, hU]

@[simp]
theorem edgeSet_subdivideMultigraphEdge (G : Graph α β) (e : β) (u v : α) :
    E(subdivideMultigraphEdge G e u v) =
      (Sum.inl '' (E(G) \ {e})) ∪ {Sum.inr false, Sum.inr true} := rfl

/-- Finiteness of `V(subdivideMultigraphEdge G e u v)`. -/
instance instFiniteVertexSetSubdivideMultigraphEdge (G : Graph α β) [Finite V(G)]
    (e : β) (u v : α) : Finite V(subdivideMultigraphEdge G e u v) := by
  rw [vertexSet_subdivideMultigraphEdge]
  exact ((((Set.toFinite V(G)).union (Set.toFinite {u, v})).image _).union
    (Set.toFinite {Sum.inr ()})).to_subtype

/-- Finiteness of `E(subdivideMultigraphEdge G e u v)`. -/
instance instFiniteEdgeSetSubdivideMultigraphEdge (G : Graph α β) [Finite E(G)]
    (e : β) (u v : α) : Finite E(subdivideMultigraphEdge G e u v) := by
  rw [edgeSet_subdivideMultigraphEdge]
  exact ((((Set.toFinite E(G)).subset sdiff_subset).image _).union
    (Set.toFinite {Sum.inr false, Sum.inr true})).to_subtype

private lemma subdivideEdge_inl_spec {G : Graph α β} {e : β} {u v : α} {g : β}
    (h : Sum.inl g ∈ E(subdivideMultigraphEdge G e u v)) : g ∈ E(G) ∧ g ≠ e := by
  rw [edgeSet_subdivideMultigraphEdge] at h
  rcases h with ⟨_, hg, hEq⟩ | hEq | hEq
  · exact Sum.inl_injective hEq ▸ hg
  · exact nomatch hEq
  · exact nomatch hEq

private lemma subdivideMultigraphEdge_isNonloopAt_inl (G : Graph α β) (e : β) (u v : α)
    (g : β) (x : α ⊕ Unit) :
    (subdivideMultigraphEdge G e u v).IsNonloopAt (Sum.inl g) x ↔
      ∃ a : α, x = Sum.inl a ∧ g ≠ e ∧ G.IsNonloopAt g a := by
  constructor
  · rintro ⟨y, hyx, hlink⟩
    cases x with
    | inl a =>
      cases y with
      | inl b => exact ⟨a, rfl, hlink.1, b, fun hba ↦ hyx (congrArg Sum.inl hba), hlink.2⟩
      | inr _ => exact False.elim hlink
    | inr _ => exact False.elim hlink
  · rintro ⟨a, rfl, hge, b, hba, hab⟩
    exact ⟨Sum.inl b, fun h ↦ hba (Sum.inl_injective h), hge, hab⟩

private lemma subdivideMultigraphEdge_isNonloopAt_inr_false (G : Graph α β) (e : β) (u v : α)
    (x : α ⊕ Unit) :
    (subdivideMultigraphEdge G e u v).IsNonloopAt (Sum.inr false) x ↔
      x = Sum.inl u ∨ x = Sum.inr () := by
  constructor
  · rintro ⟨_, _, (⟨hx, _⟩ | ⟨hx, _⟩)⟩
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (rfl | rfl)
    · exact ⟨Sum.inr (), Sum.inr_ne_inl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨Sum.inl u, Sum.inl_ne_inr, Or.inr ⟨rfl, rfl⟩⟩

private lemma subdivideMultigraphEdge_isNonloopAt_inr_true (G : Graph α β) (e : β) (u v : α)
    (x : α ⊕ Unit) :
    (subdivideMultigraphEdge G e u v).IsNonloopAt (Sum.inr true) x ↔
      x = Sum.inr () ∨ x = Sum.inl v := by
  constructor
  · rintro ⟨_, _, (⟨hx, _⟩ | ⟨hx, _⟩)⟩
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (rfl | rfl)
    · exact ⟨Sum.inl v, Sum.inl_ne_inr, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨Sum.inr (), Sum.inr_ne_inl, Or.inr ⟨rfl, rfl⟩⟩

private lemma subdivideMultigraphEdge_vertex_inl_mem {G : Graph α β} {e : β} {u v a : α}
    (hlink : G.IsLink e u v) (ha : Sum.inl a ∈ V(subdivideMultigraphEdge G e u v)) :
    a ∈ V(G) := by
  rw [vertexSet_subdivideMultigraphEdge_of_mem hlink.left_mem hlink.right_mem] at ha
  rcases ha with ⟨_, ha', hEq⟩ | hEq
  · exact Sum.inl_injective hEq ▸ ha'
  · exact nomatch mem_singleton_iff.mp hEq

private lemma multigraphBoundary_subdivideMultigraphEdge_inr {G : Graph α β} [Finite E(G)]
    {e : β} {u v : α} (d : E(subdivideMultigraphEdge G e u v) → ZMod 2) :
    let G' := subdivideMultigraphEdge G e u v
    multigraphBoundary G' d ⟨Sum.inr (), Or.inr rfl⟩ =
      d ⟨Sum.inr false, Or.inr (Or.inl rfl)⟩ + d ⟨Sum.inr true, Or.inr (Or.inr rfl)⟩ := by
  classical
  intro G'
  let _ : Fintype E(G') := Fintype.ofFinite E(G')
  let eF : E(G') := ⟨Sum.inr false, Or.inr (Or.inl rfl)⟩
  let eT : E(G') := ⟨Sum.inr true, Or.inr (Or.inr rfl)⟩
  rw [multigraphBoundary_apply,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E(G'))
      (fun f : E(G') ↦ f.1.isLeft)]
  have hRset : (Finset.univ.filter fun f : E(G') ↦ ¬ f.1.isLeft) = {eF, eT} := by
    ext ⟨g | b, _⟩
    · simp [eF, eT, Subtype.ext_iff]
    · cases b <;> simp [eF, eT, Subtype.ext_iff]
  have hFTne : eF ≠ eT := fun h ↦ Bool.false_ne_true (Sum.inr_injective (congrArg Subtype.val h))
  have hL0 : (∑ f ∈ Finset.univ.filter (fun f : E(G') ↦ f.1.isLeft),
      if G'.IsNonloopAt f.1 (Sum.inr ()) then d f else 0) = 0 :=
    Finset.sum_eq_zero fun f hf ↦ by
      rcases f with ⟨g | _, _⟩
      · have hnot : ¬ G'.IsNonloopAt (Sum.inl g) (Sum.inr ()) := by
          rw [subdivideMultigraphEdge_isNonloopAt_inl]; rintro ⟨_, hEq, _⟩; exact nomatch hEq
        simp [hnot]
      · simp at hf
  have hF : G'.IsNonloopAt eF.1 (Sum.inr ()) :=
    (subdivideMultigraphEdge_isNonloopAt_inr_false G e u v _).mpr (Or.inr rfl)
  have hT : G'.IsNonloopAt eT.1 (Sum.inr ()) :=
    (subdivideMultigraphEdge_isNonloopAt_inr_true G e u v _).mpr (Or.inl rfl)
  rw [hRset, Finset.sum_pair hFTne]
  simp only [hL0, zero_add, hF, hT, ↓reduceIte]
  rfl

private lemma multigraphBoundary_subdivideMultigraphEdge_inl {G : Graph α β} [Finite E(G)]
    [DecidableEq α] [DecidableEq β] {e : β} {u v : α} (hlink : G.IsLink e u v)
    (d : E(subdivideMultigraphEdge G e u v) → ZMod 2) (a : V(G)) :
    multigraphBoundary (subdivideMultigraphEdge G e u v) d
        ⟨Sum.inl a.1, Or.inl ⟨a.1, Or.inl a.2, rfl⟩⟩ =
      multigraphBoundary G (fun g : E(G) ↦
        if hge : g.1 ≠ e then d ⟨Sum.inl g.1, Or.inl ⟨g.1, ⟨g.2, hge⟩, rfl⟩⟩
        else d ⟨Sum.inr false, Or.inr (Or.inl rfl)⟩) a +
      (if a.1 = v then
        d ⟨Sum.inr false, Or.inr (Or.inl rfl)⟩ + d ⟨Sum.inr true, Or.inr (Or.inr rfl)⟩
      else 0) := by
  classical
  let G' := subdivideMultigraphEdge G e u v
  let eF : E(G') := ⟨Sum.inr false, Or.inr (Or.inl rfl)⟩
  let eT : E(G') := ⟨Sum.inr true, Or.inr (Or.inr rfl)⟩
  let cG : E(G) → ZMod 2 := fun g ↦
    if hge : g.1 ≠ e then d ⟨Sum.inl g.1, Or.inl ⟨g.1, ⟨g.2, hge⟩, rfl⟩⟩ else d eF
  change multigraphBoundary G' d ⟨Sum.inl a.1, Or.inl ⟨a.1, Or.inl a.2, rfl⟩⟩ =
    multigraphBoundary G cG a + (if a.1 = v then d eF + d eT else 0)
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  let _ : Fintype E(G') := Fintype.ofFinite E(G')
  let eG : E(G) := ⟨e, hlink.edge_mem⟩
  rw [multigraphBoundary_apply,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E(G'))
      (fun f : E(G') ↦ f.1.isLeft)]
  have hRset : (Finset.univ.filter fun f : E(G') ↦ ¬ f.1.isLeft) = {eF, eT} := by
    ext ⟨g | b, _⟩
    · simp [eF, eT, Subtype.ext_iff]
    · cases b <;> simp [eF, eT, Subtype.ext_iff]
  have hFTne : eF ≠ eT := fun h ↦ Bool.false_ne_true (Sum.inr_injective (congrArg Subtype.val h))
  rw [hRset, Finset.sum_pair hFTne]
  have hL : (∑ f ∈ Finset.univ.filter (fun f : E(G') ↦ f.1.isLeft),
      if G'.IsNonloopAt f.1 (Sum.inl a.1) then d f else 0) =
      ∑ g ∈ Finset.univ.filter (fun g : E(G) ↦ g.1 ≠ e),
        if G.IsNonloopAt g.1 a.1 then cG g else 0 := by
    refine Finset.sum_bij (fun f hf ↦
      match f with
      | ⟨.inl g, hfm⟩ => ⟨g, (subdivideEdge_inl_spec hfm).1⟩
      | ⟨.inr _, _⟩ => absurd (Finset.mem_filter.mp hf).2 (by simp))
      (fun f hf ↦ by
        rcases f with ⟨g | _, hfm⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (subdivideEdge_inl_spec hfm).2⟩
        · exact absurd (Finset.mem_filter.mp hf).2 (by simp))
      (fun f₁ hf₁ f₂ hf₂ hEq ↦ by
        rcases f₁ with ⟨g₁ | _, _⟩ <;> rcases f₂ with ⟨g₂ | _, _⟩
        · exact Subtype.ext (congrArg Sum.inl (congrArg (fun z : E(G) ↦ z.1) hEq))
        · exact absurd (Finset.mem_filter.mp hf₂).2 (by simp)
        · exact absurd (Finset.mem_filter.mp hf₁).2 (by simp)
        · exact absurd (Finset.mem_filter.mp hf₁).2 (by simp))
      (fun g hg ↦ ⟨⟨Sum.inl g.1, Or.inl ⟨g.1, ⟨g.2, (Finset.mem_filter.mp hg).2⟩, rfl⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun f hf ↦ by
        rcases f with ⟨g | _, hfm⟩
        · have hg := subdivideEdge_inl_spec hfm
          have hiff : G'.IsNonloopAt (Sum.inl g) (Sum.inl a.1) ↔ G.IsNonloopAt g a.1 := by
            rw [subdivideMultigraphEdge_isNonloopAt_inl]
            exact ⟨fun ⟨_, hEq, _, hnl⟩ ↦ Sum.inl_injective hEq ▸ hnl,
              fun hnl ↦ ⟨a.1, rfl, hg.2, hnl⟩⟩
          have hval : d ⟨Sum.inl g, hfm⟩ = cG ⟨g, hg.1⟩ := by simp [cG, hg.2]
          exact if_congr hiff hval rfl
        · exact absurd (Finset.mem_filter.mp hf).2 (by simp))
  have hG_split : multigraphBoundary G cG a =
      (∑ g ∈ Finset.univ.filter (fun g : E(G) ↦ g.1 ≠ e),
        if G.IsNonloopAt g.1 a.1 then cG g else 0) +
      (if G.IsNonloopAt e a.1 then d eF else 0) := by
    rw [multigraphBoundary_apply,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E(G)) (fun g : E(G) ↦ g.1 ≠ e)]
    congr 1
    have hsing : (Finset.univ.filter fun g : E(G) ↦ ¬ g.1 ≠ e) = {eG} := by
      ext g; simp [eG, Subtype.ext_iff]
    rw [hsing, Finset.sum_singleton]
    simp [cG, eG]
  have hF_iff : G'.IsNonloopAt eF.1 (Sum.inl a.1) ↔ a.1 = u := by
    rw [subdivideMultigraphEdge_isNonloopAt_inr_false]; simp
  have hT_iff : G'.IsNonloopAt eT.1 (Sum.inl a.1) ↔ a.1 = v := by
    rw [subdivideMultigraphEdge_isNonloopAt_inr_true]; simp
  have hE_iff : G.IsNonloopAt e a.1 ↔ (a.1 = u ∨ a.1 = v) ∧ u ≠ v := by
    constructor
    · intro hnl
      refine ⟨hnl.inc.eq_or_eq_of_isLink hlink, fun huv ↦ ?_⟩
      subst huv
      exact (Graph.isLink_self_iff.mp hlink).not_isNonloopAt a.1 hnl
    · rintro ⟨h | h, huv⟩
      · exact h ▸ ⟨v, huv.symm, hlink⟩
      · exact h ▸ ⟨u, huv, hlink.symm⟩
  rw [hL, hG_split, if_congr hF_iff rfl rfl, if_congr hT_iff rfl rfl, if_congr hE_iff rfl rfl]
  by_cases huv : u = v <;> by_cases hau : a.1 = u <;> by_cases hav : a.1 = v
  · simp [huv, hau]
  · exact False.elim (hav (hau.trans huv))
  · exact False.elim (hau (hav.trans huv.symm))
  · simp [huv, hav]
  · exact False.elim (huv (hau.symm.trans hav))
  · simp [huv, hau]
  · simp only [huv, hav, ↓reduceIte, ne_eq, not_false_eq_true, and_true, or_true]
    have hvu : v ≠ u := Ne.symm huv
    simp only [hvu, ↓reduceIte, zero_add]
    rw [add_assoc, ← add_assoc (d eF) (d eF) (d eT), CharTwo.add_self_eq_zero, zero_add]
  · simp [huv, hau, hav]

/-- Canonical `ZMod 2`-linear isomorphism between `multigraphCycleSpace G` and
`multigraphCycleSpace (subdivideMultigraphEdge G e u v)`, replacing every occurrence of `e` with
both subdivision edges `Sum.inr false` and `Sum.inr true` (valid even when `e` is a loop `u = v`).
-/
noncomputable def subdivideMultigraphCycleEquiv {G : Graph α β} [Finite E(G)]
    {e : β} {u v : α} (hlink : G.IsLink e u v) :
    multigraphCycleSpace G ≃ₗ[ZMod 2] multigraphCycleSpace (subdivideMultigraphEdge G e u v) := by
  classical
  let G' := subdivideMultigraphEdge G e u v
  let eG : E(G) := ⟨e, hlink.edge_mem⟩
  let eF : E(G') := ⟨Sum.inr false, Or.inr (Or.inl rfl)⟩
  let eT : E(G') := ⟨Sum.inr true, Or.inr (Or.inr rfl)⟩
  let toFun : multigraphCycleSpace G → multigraphCycleSpace G' := fun c ↦
    let d : E(G') → ZMod 2 := fun f ↦
      match f with
      | ⟨.inl g, hfm⟩ => c.1 ⟨g, (subdivideEdge_inl_spec hfm).1⟩
      | ⟨.inr _, _⟩ => c.1 eG
    ⟨d, by
      rw [mem_multigraphCycleSpace_iff]; ext ⟨x, hx⟩
      rw [Pi.zero_apply]
      cases x with
      | inr u₀ =>
        cases u₀
        have hxEq : (⟨Sum.inr (), hx⟩ : V(G')) = ⟨Sum.inr (), Or.inr rfl⟩ := rfl
        rw [hxEq, multigraphBoundary_subdivideMultigraphEdge_inr d]
        exact CharTwo.add_self_eq_zero _
      | inl a =>
        have ha : a ∈ V(G) := subdivideMultigraphEdge_vertex_inl_mem hlink hx
        have hxEq : (⟨Sum.inl a, hx⟩ : V(G')) = ⟨Sum.inl a, Or.inl ⟨a, Or.inl ha, rfl⟩⟩ := rfl
        rw [hxEq, multigraphBoundary_subdivideMultigraphEdge_inl hlink d ⟨a, ha⟩]
        have hcG_eq : (fun g : E(G) ↦
            if hge : g.1 ≠ e then d ⟨Sum.inl g.1, Or.inl ⟨g.1, ⟨g.2, hge⟩, rfl⟩⟩
            else d ⟨Sum.inr false, Or.inr (Or.inl rfl)⟩) = c.1 := by
          funext g; by_cases hge : g.1 ≠ e
          · simp [d, hge]
          · have hg : g = eG := Subtype.ext (not_not.mp hge)
            simp [d, hg]
        have hFT : d ⟨Sum.inr false, Or.inr (Or.inl rfl)⟩ +
            d ⟨Sum.inr true, Or.inr (Or.inr rfl)⟩ = 0 := CharTwo.add_self_eq_zero _
        rw [hcG_eq, hFT]
        simp only [ite_self, add_zero]
        rw [(mem_multigraphCycleSpace_iff G c.1).mp c.2, Pi.zero_apply]⟩
  let invFun : multigraphCycleSpace G' → multigraphCycleSpace G := fun d ↦
    let c : E(G) → ZMod 2 := fun g ↦
      if hge : g.1 ≠ e then d.1 ⟨Sum.inl g.1, Or.inl ⟨g.1, ⟨g.2, hge⟩, rfl⟩⟩ else d.1 eF
    ⟨c, by
      have hFT : d.1 ⟨Sum.inr false, Or.inr (Or.inl rfl)⟩ +
          d.1 ⟨Sum.inr true, Or.inr (Or.inr rfl)⟩ = 0 := by
        have h0 : multigraphBoundary G' d.1 ⟨Sum.inr (), Or.inr rfl⟩ = 0 := by
          rw [(mem_multigraphCycleSpace_iff G' d.1).mp d.2, Pi.zero_apply]
        exact (multigraphBoundary_subdivideMultigraphEdge_inr d.1).symm.trans h0
      rw [mem_multigraphCycleSpace_iff]; ext a
      have h0 : multigraphBoundary G' d.1 ⟨Sum.inl a.1, Or.inl ⟨a.1, Or.inl a.2, rfl⟩⟩ = 0 := by
        rw [(mem_multigraphCycleSpace_iff G' d.1).mp d.2, Pi.zero_apply]
      have hbd := multigraphBoundary_subdivideMultigraphEdge_inl hlink d.1 a
      rw [hFT] at hbd
      simp only [ite_self, add_zero] at hbd
      rw [Pi.zero_apply]
      exact hbd.symm.trans h0⟩
  exact
    { toFun := toFun
      invFun := invFun
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun f ↦ by
        rcases f with ⟨_ | _, _⟩ <;> rfl
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun f ↦ by
        rcases f with ⟨_ | _, _⟩ <;> rfl
      left_inv := fun c ↦ Subtype.ext <| funext fun g ↦ by
        by_cases hge : g.1 ≠ e
        · simp [toFun, invFun, hge]
        · have hg : g = eG := Subtype.ext (not_not.mp hge)
          subst hg
          simp [toFun, invFun, eF, eG]
      right_inv := fun d ↦ Subtype.ext <| funext fun f ↦ by
        have hFT : d.1 eF = d.1 eT := by
          have h0 : multigraphBoundary G' d.1 ⟨Sum.inr (), Or.inr rfl⟩ = 0 := by
            rw [(mem_multigraphCycleSpace_iff G' d.1).mp d.2, Pi.zero_apply]
          exact CharTwo.add_eq_zero.mp
            ((multigraphBoundary_subdivideMultigraphEdge_inr d.1).symm.trans h0)
        rcases f with ⟨g | b, hfm⟩
        · simp [toFun, invFun, (subdivideEdge_inl_spec hfm).2]
        · cases b
          · simp [toFun, invFun, eG, eF]
          · simpa [toFun, invFun, eG, eF, eT] using hFT }

/-- Transporting a multigraph cycle basis across any `ZMod 2`-linear equivalence of cycle spaces. -/
private lemma isMultigraphCycleBasis_map_linearEquiv {α₁ β₁ α₂ β₂ : Type*}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} [Finite E(G₁)] [Finite E(G₂)]
    (eL : multigraphCycleSpace G₁ ≃ₗ[ZMod 2] multigraphCycleSpace G₂)
    {B : Finset (multigraphCycleSpace G₁)} (hB : IsMultigraphCycleBasis G₁ B) :
    IsMultigraphCycleBasis G₂ (B.map eL.toEquiv.toEmbedding) := by
  let B' := B.map eL.toEquiv.toEmbedding
  have hcoe : (B' : Set (multigraphCycleSpace G₂)) = eL '' (B : Set _) := by
    ext x; simp [B', LinearEquiv.coe_toEquiv]
  refine ⟨?_, ?_⟩
  · have hli := hB.1.map' eL.toLinearMap eL.ker
    let eqv : ↥B' ≃ ↥B :=
      { toFun := fun x ↦ ⟨eL.symm x.1, by
          have hx := x.2
          simp only [B', Finset.mem_map, Equiv.toEmbedding_apply,
            LinearEquiv.coe_toEquiv] at hx
          obtain ⟨y, hy, hyEq⟩ := hx
          rw [← hyEq, eL.symm_apply_apply]
          exact hy⟩
        invFun := fun y ↦ ⟨eL y.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩
        left_inv := fun x ↦ Subtype.ext (eL.apply_symm_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eL.symm_apply_apply y.1) }
    have hcomp : ((↑) : ↥B' → multigraphCycleSpace G₂) =
        (eL.toLinearMap ∘ ((↑) : ↥B → multigraphCycleSpace G₁)) ∘ eqv := by
      funext x; exact (eL.apply_symm_apply x.1).symm
    rw [hcomp]
    exact hli.comp eqv eqv.injective
  · rw [hcoe]
    exact (span_image_linearEquiv_eq_top eL (B : Set _)).mpr hB.2

/-- Multigraph exact charge preservation under edge subdivision: for any cycle basis `B` of `G`,
the image `B'` under `subdivideMultigraphCycleEquiv` is a cycle basis of
`subdivideMultigraphEdge G e u v` preserving the exact charge of every unchanged edge
`g ∈ E(G) \ {e}` and assigning both new subdivision edges `Sum.inr false` and `Sum.inr true` the
exact charge of `e` in `B`. -/
theorem exists_isMultigraphCycleBasis_subdivideMultigraphEdge_charge_eq {G : Graph α β}
    [Finite E(G)] {e : β} {u v : α} (hlink : G.IsLink e u v)
    (B : Finset (multigraphCycleSpace G)) (hB : IsMultigraphCycleBasis G B) :
    let G' := subdivideMultigraphEdge G e u v
    ∃ B' : Finset (multigraphCycleSpace G'),
      IsMultigraphCycleBasis G' B' ∧
      (∀ (g : E(G)) (hge : g.1 ≠ e),
        multigraphCharge B' ⟨Sum.inl g.1, Or.inl ⟨g.1, ⟨g.2, hge⟩, rfl⟩⟩ =
          multigraphCharge B g) ∧
      multigraphCharge B' ⟨Sum.inr false, Or.inr (Or.inl rfl)⟩ =
        multigraphCharge B ⟨e, hlink.edge_mem⟩ ∧
      multigraphCharge B' ⟨Sum.inr true, Or.inr (Or.inr rfl)⟩ =
        multigraphCharge B ⟨e, hlink.edge_mem⟩ := by
  classical
  intro G'
  let eL := subdivideMultigraphCycleEquiv hlink
  let B' : Finset (multigraphCycleSpace G') := B.map eL.toEquiv.toEmbedding
  have hB'_basis : IsMultigraphCycleBasis G' B' :=
    isMultigraphCycleBasis_map_linearEquiv eL hB
  have hcharge_eq : ∀ (f : E(G')) (g : E(G)), (∀ c : multigraphCycleSpace G, (eL c).1 f = c.1 g) →
      multigraphCharge B' f = multigraphCharge B g := by
    intro f g hval
    rw [multigraphCharge_def, multigraphCharge_def]
    refine Finset.card_bij (fun c _ ↦ eL.symm c)
      (fun c hc ↦ by
        obtain ⟨hcB', hne⟩ := Finset.mem_filter.mp hc
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hcB'
        have hyEq : eL.symm (eL.toEquiv.toEmbedding y) = y := eL.symm_apply_apply y
        refine Finset.mem_filter.mpr ⟨hyEq.symm ▸ hy, ?_⟩
        rw [hyEq, ← hval y]
        exact hne)
      (fun _ _ _ _ h ↦ eL.symm.injective h)
      (fun y hy ↦ by
        obtain ⟨hyB, hne⟩ := Finset.mem_filter.mp hy
        refine ⟨eL y, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨y, hyB, rfl⟩, ?_⟩,
          eL.symm_apply_apply y⟩
        rwa [hval y])
  refine ⟨B', hB'_basis, fun g hge ↦ hcharge_eq _ g (fun _ ↦ rfl),
    hcharge_eq _ ⟨e, hlink.edge_mem⟩ (fun _ ↦ rfl),
    hcharge_eq _ ⟨e, hlink.edge_mem⟩ (fun _ ↦ rfl)⟩

/-- Multigraph basis-number invariance under edge subdivision: subdividing any edge `e` (even a
loop) of a finite multigraph `G` leaves the basis number unchanged,
`multigraphBasisNumber (subdivideMultigraphEdge G e u v) = multigraphBasisNumber G`. -/
theorem multigraphBasisNumber_subdivideMultigraphEdge {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {e : β} {u v : α} (hlink : G.IsLink e u v) :
    multigraphBasisNumber (subdivideMultigraphEdge G e u v) = multigraphBasisNumber G := by
  classical
  let G' := subdivideMultigraphEdge G e u v
  have hle : multigraphBasisNumber G' ≤ multigraphBasisNumber G := by
    obtain ⟨B, hB⟩ := exists_isMultigraphKBasis_multigraphBasisNumber G
    obtain ⟨B', hB'_basis, hch_inl, hch_f, hch_t⟩ :=
      exists_isMultigraphCycleBasis_subdivideMultigraphEdge_charge_eq hlink B hB.1
    refine multigraphBasisNumber_le_of_isMultigraphKBasis ⟨hB'_basis, fun f ↦ ?_⟩
    rcases f with ⟨g | b, hfm⟩
    · have hg := subdivideEdge_inl_spec hfm
      rw [show (⟨Sum.inl g, hfm⟩ : E(G')) = ⟨Sum.inl g, Or.inl ⟨g, ⟨hg.1, hg.2⟩, rfl⟩⟩ from rfl,
        hch_inl ⟨g, hg.1⟩ hg.2]
      exact hB.2 ⟨g, hg.1⟩
    · cases b
      · rw [show (⟨Sum.inr false, hfm⟩ : E(G')) = ⟨Sum.inr false, Or.inr (Or.inl rfl)⟩ from rfl,
          hch_f]
        exact hB.2 ⟨e, hlink.edge_mem⟩
      · rw [show (⟨Sum.inr true, hfm⟩ : E(G')) = ⟨Sum.inr true, Or.inr (Or.inr rfl)⟩ from rfl,
          hch_t]
        exact hB.2 ⟨e, hlink.edge_mem⟩
  have hge : multigraphBasisNumber G ≤ multigraphBasisNumber G' := by
    obtain ⟨B', hB'⟩ := exists_isMultigraphKBasis_multigraphBasisNumber G'
    let eL := subdivideMultigraphCycleEquiv hlink
    let B : Finset (multigraphCycleSpace G) := B'.map eL.symm.toEquiv.toEmbedding
    have hB_map : B.map eL.toEquiv.toEmbedding = B' := by
      ext c; simp only [B, Finset.mem_map, Equiv.toEmbedding_apply, LinearEquiv.coe_toEquiv]
      exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rwa [eL.apply_symm_apply],
        fun hc ↦ ⟨eL.symm c, ⟨c, hc, rfl⟩, eL.apply_symm_apply c⟩⟩
    have hB_basis : IsMultigraphCycleBasis G B :=
      isMultigraphCycleBasis_map_linearEquiv eL.symm hB'.1
    have hcharge_eq : ∀ (g : E(G)) (f : E(G')),
        (∀ c : multigraphCycleSpace G, (eL c).1 f = c.1 g) →
        multigraphCharge B g = multigraphCharge B' f := by
      intro g f hval
      rw [multigraphCharge_def, multigraphCharge_def]
      refine Finset.card_bij (fun c _ ↦ eL c)
        (fun c hc ↦ by
          obtain ⟨hcB, hne⟩ := Finset.mem_filter.mp hc
          have hcB' : eL c ∈ B' := by rw [← hB_map]; exact Finset.mem_map.mpr ⟨c, hcB, rfl⟩
          exact Finset.mem_filter.mpr ⟨hcB', by rwa [hval c]⟩)
        (fun _ _ _ _ h ↦ eL.injective h)
        (fun y hy ↦ by
          obtain ⟨hyB', hne⟩ := Finset.mem_filter.mp hy
          refine ⟨eL.symm y, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨y, hyB', rfl⟩, ?_⟩,
            eL.apply_symm_apply y⟩
          have h1 := hval (eL.symm y)
          rw [eL.apply_symm_apply] at h1
          rwa [← h1])
    refine multigraphBasisNumber_le_of_isMultigraphKBasis ⟨hB_basis, fun g ↦ ?_⟩
    by_cases hge' : g.1 = e
    · have hg : g = ⟨e, hlink.edge_mem⟩ := Subtype.ext hge'
      rw [hg, hcharge_eq ⟨e, hlink.edge_mem⟩ ⟨Sum.inr false, Or.inr (Or.inl rfl)⟩ (fun _ ↦ rfl)]
      exact hB'.2 ⟨Sum.inr false, Or.inr (Or.inl rfl)⟩
    · rw [hcharge_eq g ⟨Sum.inl g.1, Or.inl ⟨g.1, ⟨g.2, hge'⟩, rfl⟩⟩ (fun _ ↦ rfl)]
      exact hB'.2 ⟨Sum.inl g.1, Or.inl ⟨g.1, ⟨g.2, hge'⟩, rfl⟩⟩
  exact le_antisymm hle hge

/-- Canonical multigraph isomorphism identifying `subdivideMultigraphEdge (Graph.ofSimpleGraph G)
s(u, v) u v` with `Graph.ofSimpleGraph (G.subdivideEdge s(u, v))` whenever `u ≠ v`. -/
noncomputable def subdivideEdgeIso {V : Type*} (G : SimpleGraph V) {u v : V} (huv : u ≠ v) :
    Graph.Iso
      (subdivideMultigraphEdge (Graph.ofSimpleGraph G) s(u, v) u v)
      (Graph.ofSimpleGraph (G.subdivideEdge s(u, v))) := by
  classical
  let M := subdivideMultigraphEdge (Graph.ofSimpleGraph G) s(u, v) u v
  let S := G.subdivideEdge s(u, v)
  have hVM : V(M) = Set.univ := by
    ext x
    simp only [M, vertexSet_subdivideMultigraphEdge, mem_union, mem_image, mem_univ,
      mem_singleton_iff, iff_true]
    cases x with
    | inl a => exact Or.inl ⟨a, Or.inl trivial, rfl⟩
    | inr u₀ => cases u₀; exact Or.inr rfl
  let mapEdge : E(M) → E(Graph.ofSimpleGraph S) := fun d ↦
    match d with
    | ⟨.inl g, hdm⟩ =>
        ⟨Sym2.map Sum.inl g, by
          have hg := subdivideEdge_inl_spec hdm
          induction g using Sym2.ind with | _ a b =>
          exact (G.subdivideEdge_adj_inl_inl s(u, v) a b).mpr ⟨hg.1, hg.2⟩⟩
    | ⟨.inr false, _⟩ => ⟨s(Sum.inl u, Sum.inr ()),
        (G.subdivideEdge_adj_inl_inr s(u, v) u ()).mpr (Sym2.mem_mk_left u v)⟩
    | ⟨.inr true, _⟩ => ⟨s(Sum.inr (), Sum.inl v),
        (G.subdivideEdge_adj_inr_inl s(u, v) () v).mpr (Sym2.mem_mk_right u v)⟩
  have hinj : Injective mapEdge := by
    rintro ⟨g₁ | b₁, hm₁⟩ ⟨g₂ | b₂, hm₂⟩ hEq
    · exact Subtype.ext (congrArg Sum.inl
        (Sym2.map.injective Sum.inl_injective (Subtype.ext_iff.mp hEq)))
    · exfalso; have hsym : Sym2.map Sum.inl g₁ = (mapEdge ⟨Sum.inr b₂, hm₂⟩).1 :=
        Subtype.ext_iff.mp hEq
      induction g₁ using Sym2.ind with | _ a₁ b₁ =>
      cases b₂ <;>
        (rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2)
    · exfalso; have hsym : (mapEdge ⟨Sum.inr b₁, hm₁⟩).1 = Sym2.map Sum.inl g₂ :=
        Subtype.ext_iff.mp hEq
      induction g₂ using Sym2.ind with | _ a₂ b₂ =>
      cases b₁ <;>
        (rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2)
    · cases b₁ <;> cases b₂
      · rfl
      · exfalso; have hsym : s(Sum.inl u, Sum.inr ()) = s(Sum.inr (), Sum.inl v) :=
          Subtype.ext_iff.mp hEq
        rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact nomatch h1
        · exact huv (Sum.inl_injective h1)
      · exfalso; have hsym : s(Sum.inr (), Sum.inl v) = s(Sum.inl u, Sum.inr ()) :=
          Subtype.ext_iff.mp hEq
        rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact nomatch h1
        · exact huv (Sum.inl_injective h2).symm
      · rfl
  have hsurj : Surjective mapEdge := by
    rintro ⟨e', he'⟩
    induction e' using Sym2.ind with | _ x y =>
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        obtain ⟨hab, hne⟩ := (G.subdivideEdge_adj_inl_inl s(u, v) a b).mp he'
        exact ⟨⟨Sum.inl s(a, b), Or.inl ⟨s(a, b), ⟨hab, hne⟩, rfl⟩⟩, rfl⟩
      | inr u₀ =>
        cases u₀
        rcases Sym2.mem_iff.mp ((G.subdivideEdge_adj_inl_inr s(u, v) a ()).mp he') with
          rfl | rfl
        · exact ⟨⟨Sum.inr false, Or.inr (Or.inl rfl)⟩, rfl⟩
        · exact ⟨⟨Sum.inr true, Or.inr (Or.inr rfl)⟩, Subtype.ext Sym2.eq_swap⟩
    | inr u₀ =>
      cases u₀
      cases y with
      | inl b =>
        rcases Sym2.mem_iff.mp ((G.subdivideEdge_adj_inr_inl s(u, v) () b).mp he') with
          rfl | rfl
        · exact ⟨⟨Sum.inr false, Or.inr (Or.inl rfl)⟩, Subtype.ext Sym2.eq_swap⟩
        · exact ⟨⟨Sum.inr true, Or.inr (Or.inr rfl)⟩, rfl⟩
      | inr u₁ => cases u₁; exact (G.subdivideEdge_adj_inr_inr s(u, v) () () he').elim
  refine
    { vertexEquiv :=
        { toFun := fun x ↦ ⟨x.1, trivial⟩, invFun := fun x ↦ ⟨x.1, hVM.symm.subset trivial⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      edgeEquiv := Equiv.ofBijective mapEdge ⟨hinj, hsurj⟩
      map_isLink_iff := fun d x y ↦ by
        change (Graph.ofSimpleGraph S).IsLink (mapEdge d).1 x.1 y.1 ↔ M.IsLink d.1 x.1 y.1
        rw [Graph.ofSimpleGraph_isLink]
        rcases d with ⟨g | b, hdm⟩
        · have hg := subdivideEdge_inl_spec hdm
          induction g using Sym2.ind with | _ a b =>
          change (s(Sum.inl a, Sum.inl b) = s(x.1, y.1) ∧ _) ↔
            M.IsLink (Sum.inl s(a, b)) x.1 y.1
          constructor
          · rintro ⟨hsym, _⟩
            rcases Sym2.eq_iff.mp hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · rw [← hx, ← hy]; exact ⟨hg.2, rfl, hg.1⟩
            · rw [← hx, ← hy]; exact ⟨hg.2, Sym2.eq_swap, hg.1⟩
          · rcases x with ⟨_ | x₁, _⟩ <;> rcases y with ⟨_ | y₁, _⟩
            · rintro ⟨_, hsym, _⟩
              refine ⟨?_, (mapEdge ⟨Sum.inl s(a, b), hdm⟩).2⟩
              rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
            · intro h; exact False.elim h
            · intro h; exact False.elim h
            · intro h; exact False.elim h
        · cases b
          · simp only [mapEdge, Sym2.eq_iff]
            exact ⟨fun ⟨h, _⟩ ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)
                (fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩),
              fun h ↦ ⟨h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)
                (fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩), (mapEdge ⟨Sum.inr false, hdm⟩).2⟩⟩
          · simp only [mapEdge, Sym2.eq_iff]
            exact ⟨fun ⟨h, _⟩ ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)
                (fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩),
              fun h ↦ ⟨h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)
                (fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩), (mapEdge ⟨Sum.inr true, hdm⟩).2⟩⟩ }

/-- Subdividing an edge `s(u, v)` of a finite simple graph `G` maps any cycle basis `B` of `G`
to a cycle basis `B'` of `G.subdivideEdge s(u, v)` preserving the exact charge on every unchanged
edge and assigning both new edges `s(Sum.inl u, Sum.inr ())` and `s(Sum.inr (), Sum.inl v)` the
exact charge of `s(u, v)` in `B`. -/
theorem exists_isCycleBasis_subdivideEdge_charge_eq {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {u v : V} (huv : G.Adj u v)
    (B : Finset G.cycleSpace) (hB : IsCycleBasis G B) :
    let G' := G.subdivideEdge s(u, v)
    ∀ [Fintype G'.edgeSet],
      ∃ B' : Finset G'.cycleSpace,
        IsCycleBasis G' B' ∧
        (∀ (e : G.edgeFinset) (he' : Sym2.map Sum.inl e.1 ∈ G'.edgeFinset),
          edgeCharge B' ⟨Sym2.map Sum.inl e.1, he'⟩ = edgeCharge B e) ∧
        edgeCharge B' ⟨s(Sum.inl u, Sum.inr ()), G'.mem_edgeFinset.mpr
            ((G.subdivideEdge_adj_inl_inr s(u, v) u ()).mpr (Sym2.mem_mk_left u v))⟩ =
          edgeCharge B ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩ ∧
        edgeCharge B' ⟨s(Sum.inr (), Sum.inl v), G'.mem_edgeFinset.mpr
            ((G.subdivideEdge_adj_inr_inl s(u, v) () v).mpr (Sym2.mem_mk_right u v))⟩ =
          edgeCharge B ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩ := by
  classical
  intro G' _
  have hlink : (Graph.ofSimpleGraph G).IsLink s(u, v) u v :=
    (Graph.ofSimpleGraph_isLink G s(u, v) u v).mpr ⟨rfl, huv⟩
  let B₀ := B.map (cycleSpaceOfSimpleGraphEquiv G).toEquiv.toEmbedding
  have hB₀ : IsMultigraphCycleBasis (Graph.ofSimpleGraph G) B₀ :=
    ((isKBasis_iff_isMultigraphKBasis_ofSimpleGraph G B.card B).mp
      ⟨hB, fun _ ↦ Finset.card_filter_le _ _⟩).1
  obtain ⟨B₁, hB₁_basis, hch_inl, hch_f, hch_t⟩ :=
    exists_isMultigraphCycleBasis_subdivideMultigraphEdge_charge_eq hlink B₀ hB₀
  let hiso := subdivideEdgeIso G huv.ne
  let B₂ := B₁.map (multigraphCycleSpaceIsoEquiv hiso).toEquiv.toEmbedding
  have hB₂_basis : IsMultigraphCycleBasis (Graph.ofSimpleGraph G') B₂ :=
    (isMultigraphCycleBasis_map_isoEquiv_iff hiso B₁).mpr hB₁_basis
  let L := cycleSpaceOfSimpleGraphEquiv G'
  let B' : Finset G'.cycleSpace := B₂.map L.symm.toEquiv.toEmbedding
  have hB'_map : B'.map L.toEquiv.toEmbedding = B₂ := by
    ext c; simp only [B', Finset.mem_map, Equiv.toEmbedding_apply, LinearEquiv.coe_toEquiv]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rwa [L.apply_symm_apply],
      fun hc ↦ ⟨L.symm c, ⟨c, hc, rfl⟩, L.apply_symm_apply c⟩⟩
  have hB'_basis : IsCycleBasis G' B' :=
    ((isKBasis_iff_isMultigraphKBasis_ofSimpleGraph G' B₂.card B').mpr
      (hB'_map.symm ▸ ⟨hB₂_basis, fun _ ↦ Finset.card_filter_le _ _⟩)).1
  refine ⟨B', hB'_basis, fun e he' ↦ ?_, ?_, ?_⟩
  · have hne : e.1 ≠ s(u, v) := by
      have he'' := G'.mem_edgeFinset.mp he'
      rcases e with ⟨e₀, _⟩
      induction e₀ using Sym2.ind with | _ a b =>
      exact ((G.subdivideEdge_adj_inl_inl s(u, v) a b).mp he'').2
    have hch1 : edgeCharge B' ⟨Sym2.map Sum.inl e.1, he'⟩ =
        multigraphCharge B₂ ⟨Sym2.map Sum.inl e.1, G'.mem_edgeFinset.mp he'⟩ := by
      rw [← multigraphCharge_map_cycleSpaceOfSimpleGraphEquiv G' B' ⟨Sym2.map Sum.inl e.1, he'⟩,
        hB'_map]
    let d₀ : E(subdivideMultigraphEdge (Graph.ofSimpleGraph G) s(u, v) u v) :=
      ⟨Sum.inl e.1, Or.inl ⟨e.1, ⟨G.mem_edgeFinset.mp e.2, hne⟩, rfl⟩⟩
    have hch2 : multigraphCharge B₂ (hiso.edgeEquiv d₀) = multigraphCharge B₁ d₀ :=
      multigraphCharge_map_isoEquiv hiso B₁ d₀
    have hd₀_eq : hiso.edgeEquiv d₀ = ⟨Sym2.map Sum.inl e.1, G'.mem_edgeFinset.mp he'⟩ := rfl
    rw [hch1, ← hd₀_eq, hch2, hch_inl ⟨e.1, G.mem_edgeFinset.mp e.2⟩ hne]
    exact multigraphCharge_map_cycleSpaceOfSimpleGraphEquiv G B e
  · have hm : G'.Adj (Sum.inl u) (Sum.inr ()) :=
      (G.subdivideEdge_adj_inl_inr s(u, v) u ()).mpr (Sym2.mem_mk_left u v)
    have hch1 : edgeCharge B' ⟨s(Sum.inl u, Sum.inr ()), G'.mem_edgeFinset.mpr hm⟩ =
        multigraphCharge B₂ ⟨s(Sum.inl u, Sum.inr ()), hm⟩ := by
      rw [← multigraphCharge_map_cycleSpaceOfSimpleGraphEquiv G' B'
        ⟨s(Sum.inl u, Sum.inr ()), G'.mem_edgeFinset.mpr hm⟩, hB'_map]
    let d₀ : E(subdivideMultigraphEdge (Graph.ofSimpleGraph G) s(u, v) u v) :=
      ⟨Sum.inr false, Or.inr (Or.inl rfl)⟩
    have hch2 : multigraphCharge B₂ (hiso.edgeEquiv d₀) = multigraphCharge B₁ d₀ :=
      multigraphCharge_map_isoEquiv hiso B₁ d₀
    have hd₀_eq : hiso.edgeEquiv d₀ = ⟨s(Sum.inl u, Sum.inr ()), hm⟩ := rfl
    rw [hch1, ← hd₀_eq, hch2, hch_f]
    exact multigraphCharge_map_cycleSpaceOfSimpleGraphEquiv G B ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
  · have hm : G'.Adj (Sum.inr ()) (Sum.inl v) :=
      (G.subdivideEdge_adj_inr_inl s(u, v) () v).mpr (Sym2.mem_mk_right u v)
    have hch1 : edgeCharge B' ⟨s(Sum.inr (), Sum.inl v), G'.mem_edgeFinset.mpr hm⟩ =
        multigraphCharge B₂ ⟨s(Sum.inr (), Sum.inl v), hm⟩ := by
      rw [← multigraphCharge_map_cycleSpaceOfSimpleGraphEquiv G' B'
        ⟨s(Sum.inr (), Sum.inl v), G'.mem_edgeFinset.mpr hm⟩, hB'_map]
    let d₀ : E(subdivideMultigraphEdge (Graph.ofSimpleGraph G) s(u, v) u v) :=
      ⟨Sum.inr true, Or.inr (Or.inr rfl)⟩
    have hch2 : multigraphCharge B₂ (hiso.edgeEquiv d₀) = multigraphCharge B₁ d₀ :=
      multigraphCharge_map_isoEquiv hiso B₁ d₀
    have hd₀_eq : hiso.edgeEquiv d₀ = ⟨s(Sum.inr (), Sum.inl v), hm⟩ := rfl
    rw [hch1, ← hd₀_eq, hch2, hch_t]
    exact multigraphCharge_map_cycleSpaceOfSimpleGraphEquiv G B ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩

/-- Basis-number invariance under subdividing a single edge of a finite simple graph:
`basisNumber (G.subdivideEdge s(u, v)) = basisNumber G` whenever `G.Adj u v`. -/
theorem basisNumber_subdivideEdge {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) :
    basisNumber (G.subdivideEdge s(u, v)) = basisNumber G := by
  have hiso := subdivideEdgeIso G huv.ne
  rw [basisNumber_eq_multigraphBasisNumber_ofSimpleGraph (G.subdivideEdge s(u, v)),
    ← multigraphBasisNumber_congr hiso,
    multigraphBasisNumber_subdivideMultigraphEdge
      ((Graph.ofSimpleGraph_isLink G s(u, v) u v).mpr ⟨rfl, huv⟩),
    ← basisNumber_eq_multigraphBasisNumber_ofSimpleGraph G]

/-- Simple graph obtained from `G` by subdividing edge `s(u, v)` with `k` internal vertices
`Fin k` (replacing `s(u, v)` by a path `u - 0 - 1 - ... - (k-1) - v` when `0 < k`, and leaving
`G` unchanged on `V ⊕ Fin 0 ≃ V` when `k = 0`). -/
@[expose]
def iteratedSubdivideEdge {V : Type*} (G : SimpleGraph V) (u v : V) (k : ℕ) :
    SimpleGraph (V ⊕ Fin k) where
  Adj
    | .inl a, .inl b => (k = 0 ∨ s(a, b) ≠ s(u, v)) ∧ G.Adj a b
    | .inl a, .inr i => (i.1 = 0 ∧ a = u) ∨ (i.1 + 1 = k ∧ a = v)
    | .inr i, .inl b => (i.1 = 0 ∧ b = u) ∨ (i.1 + 1 = k ∧ b = v)
    | .inr i, .inr j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨by
    rintro (a | i) (b | j) h
    · exact ⟨h.1.imp_right fun hne h' ↦ hne (Sym2.eq_swap.trans h'), h.2.symm⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (a | i) h
    · exact h.2.ne rfl
    · rcases h with h | h <;> omega⟩

/-- Basis-number invariance under `k`-fold subdivision of an edge `s(u, v)` of a finite simple
graph `G`: `basisNumber (iteratedSubdivideEdge G u v k) = basisNumber G`. -/
theorem basisNumber_iteratedSubdivideEdge {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) (k : ℕ) :
    basisNumber (iteratedSubdivideEdge G u v k) = basisNumber G := by
  induction k with
  | zero =>
    let e : (V ⊕ Fin 0) ≃ V := Equiv.sumEmpty V (Fin 0)
    refine basisNumber_congr
      { toEquiv := e
        map_rel_iff' := by
          rintro (a | i) (b | j)
          · simp [iteratedSubdivideEdge, e]
          · exact Fin.elim0 j
          · exact Fin.elim0 i
          · exact Fin.elim0 i }
  | succ k ih =>
    let lastLeft : V ⊕ Fin k :=
      match k with
      | 0 => Sum.inl u
      | k' + 1 => Sum.inr ⟨k', Nat.lt_succ_self k'⟩
    have hadj_last : (iteratedSubdivideEdge G u v k).Adj lastLeft (Sum.inl v) := by
      cases k with
      | zero => exact ⟨Or.inl rfl, huv⟩
      | succ k' => exact Or.inr ⟨rfl, rfl⟩
    let eV : (V ⊕ Fin (k + 1)) ≃ ((V ⊕ Fin k) ⊕ Unit) :=
      { toFun
          | .inl a => Sum.inl (Sum.inl a)
          | .inr i => if h : i.1 < k then Sum.inl (Sum.inr ⟨i.1, h⟩) else Sum.inr ()
        invFun
          | .inl (.inl a) => Sum.inl a
          | .inl (.inr j) => Sum.inr ⟨j.1, Nat.lt_succ_of_lt j.2⟩
          | .inr () => Sum.inr ⟨k, Nat.lt_succ_self k⟩
        left_inv := fun x ↦ by
          rcases x with a | ⟨i, hi⟩
          · rfl
          · by_cases h : i < k
            · simp [h]
            · have hik : i = k := by omega
              subst hik; simp
        right_inv := fun x ↦ by
          rcases x with (a | ⟨j, hj⟩) | ⟨⟩
          · rfl
          · simp [hj]
          · simp }
    have hiso : iteratedSubdivideEdge G u v (k + 1) ≃g
        (iteratedSubdivideEdge G u v k).subdivideEdge s(lastLeft, Sum.inl v) :=
      { toEquiv := eV
        map_rel_iff' := fun {x y} ↦ by
          rcases x with a | ⟨i, hi⟩ <;> rcases y with b | ⟨j, hj⟩
          · -- inl a, inl b
            cases k with
            | zero =>
              simp only [eV, Equiv.coe_fn_mk, SimpleGraph.subdivideEdge_adj_inl_inl,
                iteratedSubdivideEdge, lastLeft, Nat.succ_ne_zero, false_or, true_or, true_and]
              constructor
              · rintro ⟨hab, hne⟩
                exact ⟨fun h ↦ hne (congrArg (Sym2.map Sum.inl) h), hab⟩
              · rintro ⟨hne, hab⟩
                exact ⟨hab, fun h ↦ hne (Sym2.map.injective Sum.inl_injective h)⟩
            | succ k' =>
              simp only [eV, Equiv.coe_fn_mk, SimpleGraph.subdivideEdge_adj_inl_inl,
                iteratedSubdivideEdge, lastLeft, Nat.succ_ne_zero, false_or]
              constructor
              · rintro ⟨⟨hne, hab⟩, _⟩; exact ⟨hne, hab⟩
              · rintro ⟨hne, hab⟩
                refine ⟨⟨hne, hab⟩, fun h ↦ ?_⟩
                rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact nomatch h1
                · exact nomatch h2
          · -- inl a, inr j
            by_cases hjk : j < k
            · simp only [eV, Equiv.coe_fn_mk, hjk, ↓reduceDIte,
                SimpleGraph.subdivideEdge_adj_inl_inl, iteratedSubdivideEdge]
              cases k with
              | zero => omega
              | succ k' =>
                constructor
                · rintro ⟨(⟨hj0, rfl⟩ | ⟨hjk', rfl⟩), hne⟩
                  · exact Or.inl ⟨hj0, rfl⟩
                  · exfalso; apply hne
                    have hjeq : (⟨j, hjk⟩ : Fin (k' + 1)) = ⟨k', Nat.lt_succ_self k'⟩ := by
                      apply Fin.ext; dsimp only; omega
                    rw [hjeq]; exact Sym2.eq_swap
                · rintro (⟨hj0, rfl⟩ | ⟨hjk', rfl⟩)
                  · refine ⟨Or.inl ⟨hj0, rfl⟩, fun h ↦ ?_⟩
                    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact nomatch h1
                    · exact huv.ne (Sum.inl_injective h1)
                  · omega
            · have hjk_eq : j = k := by omega
              simp only [eV, Equiv.coe_fn_mk, hjk, ↓reduceDIte,
                SimpleGraph.subdivideEdge_adj_inl_inr, Sym2.mem_iff]
              cases k with
              | zero => simp [iteratedSubdivideEdge, lastLeft, hjk_eq]
              | succ k' => simp [iteratedSubdivideEdge, lastLeft, hjk_eq]
          · -- inr i, inl b
            by_cases hik : i < k
            · simp only [eV, Equiv.coe_fn_mk, hik, ↓reduceDIte,
                SimpleGraph.subdivideEdge_adj_inl_inl, iteratedSubdivideEdge]
              cases k with
              | zero => omega
              | succ k' =>
                constructor
                · rintro ⟨(⟨hi0, rfl⟩ | ⟨hik', rfl⟩), hne⟩
                  · exact Or.inl ⟨hi0, rfl⟩
                  · exfalso; apply hne
                    have hieq : (⟨i, hik⟩ : Fin (k' + 1)) = ⟨k', Nat.lt_succ_self k'⟩ := by
                      apply Fin.ext; dsimp only; omega
                    rw [hieq]
                · rintro (⟨hi0, rfl⟩ | ⟨hik', rfl⟩)
                  · refine ⟨Or.inl ⟨hi0, rfl⟩, fun h ↦ ?_⟩
                    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
                    · exact huv.ne (Sum.inl_injective h2)
                    · exact nomatch h2
                  · omega
            · have hik_eq : i = k := by omega
              simp only [eV, Equiv.coe_fn_mk, hik, ↓reduceDIte,
                SimpleGraph.subdivideEdge_adj_inr_inl, Sym2.mem_iff]
              cases k with
              | zero => simp [iteratedSubdivideEdge, lastLeft, hik_eq]
              | succ k' => simp [iteratedSubdivideEdge, lastLeft, hik_eq]
          · -- inr i, inr j
            by_cases hik : i < k <;> by_cases hjk : j < k
            · simp only [eV, Equiv.coe_fn_mk, hik, hjk, ↓reduceDIte,
                SimpleGraph.subdivideEdge_adj_inl_inl, iteratedSubdivideEdge]
              constructor
              · exact fun h ↦ h.1
              · intro h
                refine ⟨h, fun hEq ↦ ?_⟩
                rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact nomatch h2
                · exact nomatch h1
            · have hjk_eq : j = k := by omega
              simp only [eV, Equiv.coe_fn_mk, hik, hjk, ↓reduceDIte,
                SimpleGraph.subdivideEdge_adj_inl_inr, Sym2.mem_iff]
              cases k with
              | zero => omega
              | succ k' =>
                simp only [iteratedSubdivideEdge, lastLeft, Sum.inr.injEq, reduceCtorEq, or_false,
                  Fin.ext_iff]
                omega
            · have hik_eq : i = k := by omega
              simp only [eV, Equiv.coe_fn_mk, hik, hjk, ↓reduceDIte,
                SimpleGraph.subdivideEdge_adj_inr_inl, Sym2.mem_iff]
              cases k with
              | zero => omega
              | succ k' =>
                simp only [iteratedSubdivideEdge, lastLeft, Sum.inr.injEq, reduceCtorEq, or_false,
                  Fin.ext_iff]
                omega
            · have hik_eq : i = k := by omega
              have hjk_eq : j = k := by omega
              simp only [eV, Equiv.coe_fn_mk, hik, hjk, ↓reduceDIte]
              refine ⟨fun h ↦ absurd h (SimpleGraph.subdivideEdge_adj_inr_inr _ _ _ _),
                fun h ↦ False.elim ?_⟩
              change i + 1 = j ∨ j + 1 = i at h
              omega }
    rw [basisNumber_congr hiso, basisNumber_subdivideEdge hadj_last, ih]

/-- Recognizing a simple graph `G'` containing a degree-`2` vertex `w` whose two neighbors `u, v`
are non-adjacent in `G'` as isomorphic to `G.subdivideEdge s(u', v')`, where `G` is obtained from
`G' - w` by adding the edge `s(u', v')`. -/
noncomputable def subdivideEdgeIsoOfDegreeTwo {V : Type*} (G' : SimpleGraph V)
    {w u v : V} (hnuv : ¬ G'.Adj u v)
    (hdeg : ∀ x : V, G'.Adj w x ↔ x = u ∨ x = v) :
    let u' : {x : V // x ≠ w} := ⟨u, fun h ↦ G'.loopless.irrefl w ((hdeg w).mpr (Or.inl h.symm))⟩
    let v' : {x : V // x ≠ w} := ⟨v, fun h ↦ G'.loopless.irrefl w ((hdeg w).mpr (Or.inr h.symm))⟩
    let G : SimpleGraph {x : V // x ≠ w} :=
      G'.induce {x : V | x ≠ w} ⊔ SimpleGraph.fromEdgeSet {s(u', v')}
    G' ≃g G.subdivideEdge s(u', v') := by
  classical
  intro u' v' G
  let eV : V ≃ ({x : V // x ≠ w} ⊕ Unit) :=
    { toFun := fun x ↦ if hx : x = w then Sum.inr () else Sum.inl ⟨x, hx⟩
      invFun
        | .inl y => y.1
        | .inr () => w
      left_inv := fun x ↦ by by_cases hx : x = w <;> simp [hx]
      right_inv := fun y ↦ by
        rcases y with ⟨x, hx⟩ | ⟨⟩
        · simp [hx]
        · simp }
  refine
    { toEquiv := eV
      map_rel_iff' := fun {x y} ↦ by
        by_cases hxw : x = w <;> by_cases hyw : y = w
        · subst hxw; subst hyw
          simp [eV]
        · subst hxw
          simp only [eV, Equiv.coe_fn_mk, ↓reduceDIte, hyw, SimpleGraph.subdivideEdge_adj_inr_inl,
            Sym2.mem_iff, Subtype.ext_iff, u', v', hdeg y]
        · subst hyw
          simp only [eV, Equiv.coe_fn_mk, hxw, ↓reduceDIte, SimpleGraph.subdivideEdge_adj_inl_inr,
            Sym2.mem_iff, Subtype.ext_iff, u', v']
          rw [SimpleGraph.adj_comm, hdeg x]
        · simp only [eV, Equiv.coe_fn_mk, hxw, hyw, ↓reduceDIte,
            SimpleGraph.subdivideEdge_adj_inl_inl, G, SimpleGraph.sup_adj, SimpleGraph.induce_adj,
            SimpleGraph.fromEdgeSet_adj, mem_singleton_iff]
          constructor
          · rintro ⟨hadj | ⟨hEq, _⟩, hne⟩
            · exact hadj
            · exact (hne hEq).elim
          · intro hxy
            refine ⟨Or.inl hxy, fun hEq ↦ ?_⟩
            rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hx' : x = u := congrArg Subtype.val h1
              have hy' : y = v := congrArg Subtype.val h2
              exact hnuv (hx' ▸ hy' ▸ hxy)
            · have hx' : x = v := congrArg Subtype.val h1
              have hy' : y = u := congrArg Subtype.val h2
              exact hnuv (hx' ▸ hy' ▸ hxy.symm) }

end EdgeSubdivision

end Papers.arxiv_2412_18595
