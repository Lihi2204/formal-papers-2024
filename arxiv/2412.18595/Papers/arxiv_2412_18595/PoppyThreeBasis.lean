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

public import Papers.arxiv_2412_18595.CrossingOrientation

import PaperLib.Combinatorics.Graph.Degree
import PaperLib.Combinatorics.Graph.Eulerian
import PaperLib.Combinatorics.NowhereZeroFlow.Reconfiguration
import TauCeti.Combinatorics.Graph.Orientation.Indegree

/-!
# Balanced Skirt Orientations and `3`-Bases for Poppy, Full-Crossing, and Optimal `1`-Planar Graphs

This module formalizes balanced skirt orientations, the Eulerian crossing-incidence orientation for
full-crossing `1`-plane drawings, the `3`-basis theorem for poppy `1`-plane drawings with balanced
skirt orientations (both `2`-connected and general via block decomposition), and its consequences
for full-crossing, optimal, and near-independent-skirt `1`-planar graphs for `arXiv:2412.18595v1`
(*The basis number of 1-planar graphs*, Section 4.2 and Section 4.3.3) under standard Lean axioms:

* **Balanced skirt orientations & Lemma 4.10 (`\label{lem:goodOrientation}`)**:
  `IsBalancedSkirtOrientation`, `IsBalancedSkirtOrientation.isOneOneTwoTwoAssignment`,
  `subsingleton_or_pair_crossings_of_skeleton_edge`, and
  `exists_balancedSkirtOrientation_fullCrossing`.
* **Theorem 4.16 (`\label{thm:poppy}`)**:
  `IsPoppyOnePlaneDrawing.basisNumber_le_three_of_balancedSkirtOrientation_of_isVertexConnected_two`
  and unconditional `IsPoppyOnePlaneDrawing.basisNumber_le_three_of_balancedSkirtOrientation`.
* **Theorem 4.11 (`\label{thm:localmax}`) & Corollary 4.12 (`\label{optimal}`)**:
  `IsFullCrossingOnePlaneDrawing.basisNumber_le_three_of_isVertexConnected_two`,
  `IsFullCrossingOnePlaneDrawing.basisNumber_le_three`,
  `IsFullCrossingOnePlanar.basisNumber_le_three_of_isVertexConnected_two`,
  `IsFullCrossingOnePlanar.basisNumber_le_three`, and `IsOptimalOnePlanar.basisNumber_le_three`.
* **Definition 4.17 & Theorem 4.18 (`\label{inc_cross_cell}`)**:
  `HasNearIndependentSkirtWalks`, `exists_balancedSkirtOrientation_of_nearIndependentSkirtWalks`,
  and `IsPoppyOnePlaneDrawing.basisNumber_le_three_of_nearIndependentSkirtWalks`.

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 4.2
L1060–1109, L1197–1236, and Section 4.3.3 L1623–1633).

-/

public section

namespace Papers.arxiv_2412_18595

open Complex Function Metric Set SimpleGraph Topology
open scoped Graph Sym2 unitInterval

/-! ### 1. Balanced Skirt Orientations and Lemma 4.10 (`\label{lem:goodOrientation}`) -/

section BalancedOrientations

variable {V : Type*}

/-- A skeleton orientation `O` is a **balanced skirt orientation** for a poppy `1`-plane drawing
`(hD, P)` if every skirt walk `(P x).skirt i` is coherently oriented by `O` and at every crossing
`x`, exactly `2` of the `4` skirt walks are oriented clockwise (hence the other `2` are oriented
counter-clockwise). -/
def IsBalancedSkirtOrientation {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    (P : ∀ x : Crossing G ν γ, CrossingPoppy hD x) (O : SkeletonOrientation G ν γ) : Prop :=
  (∀ (x : Crossing G ν γ) (i : Fin 4), (P x).IsCoherentlyOrientedSkirt O i) ∧
    ∀ (x : Crossing G ν γ) [DecidablePred ((P x).IsClockwiseSkirt O)],
      (Finset.univ.filter ((P x).IsClockwiseSkirt O)).card = 2

/-- Under `IsBalancedSkirtOrientation P O`, assigning weight `1` to clockwise skirts and weight `2`
to counter-clockwise skirts yields an `IsOneOneTwoTwoAssignment` at every crossing `x`. -/
theorem IsBalancedSkirtOrientation.isOneOneTwoTwoAssignment {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {P : ∀ x : Crossing G ν γ, CrossingPoppy hD x} {O : SkeletonOrientation G ν γ}
    (hBal : IsBalancedSkirtOrientation P O) (x : Crossing G ν γ)
    [DecidablePred ((P x).IsClockwiseSkirt O)] :
    IsOneOneTwoTwoAssignment (fun i : Fin 4 ↦ if (P x).IsClockwiseSkirt O i then 1 else 2) :=
  isOneOneTwoTwoAssignment_of_card_filter_eq_two ((P x).IsClockwiseSkirt O) (hBal.2 x)

/-- In a finite poppy `1`-plane drawing, any skeleton edge `e` belongs to the surrounding cycle of
**at most two** crossings. -/
theorem subsingleton_or_pair_crossings_of_skeleton_edge [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} (P : ∀ x : Crossing G ν γ, CrossingPoppy hD x)
    {e : Sym2 V} (he : e ∈ (skeleton G ν γ).edgeSet) :
    {x : Crossing G ν γ | e ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle}.ncard ≤ 2 := by
  classical
  let S : Set (Crossing G ν γ) :=
    {x : Crossing G ν γ | e ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle}
  change S.ncard ≤ 2
  by_cases hemp : S = ∅
  · rw [hemp, Set.ncard_empty]; exact Nat.zero_le 2
  · obtain ⟨x₀, hx₀⟩ : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    induction e using Sym2.ind with | _ a b =>
    have hab : (skeleton G ν γ).Adj a b := he
    have hnb : ¬ (skeleton G ν γ).IsBridge s(a, b) := by
      intro hbr
      have heC : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet (P x₀).surroundingCycle := hx₀
      have hC := (P x₀).isSimpleCycle_surroundingCycle
      obtain ⟨P₁, P₂, _, _, _, _, hcovE, hdisjE⟩ := hC.split_at
        (ChenYuPlanar.mem_of_mem_cycleEdgeSet heC).1
        (ChenYuPlanar.mem_of_mem_cycleEdgeSet heC).2 hab.ne
      rcases (hcovE s(a, b)).mp heC with h1 | h2
      · exact (SimpleGraph.isBridge_iff.mp hbr)
          ⟨P₂.toDeleteEdges {s(a, b)} fun f hf hm ↦
            hdisjE _ h1 ((Set.mem_singleton_iff.mp hm) ▸ hf)⟩
      · exact (SimpleGraph.isBridge_iff.mp hbr)
          ⟨P₁.toDeleteEdges {s(a, b)} fun f hf hm ↦
            hdisjE _ ((Set.mem_singleton_iff.mp hm) ▸ hf) h2⟩
    obtain ⟨f₁, f₂, _, _, hinc⟩ := hD.isPlanarDrawing_skeleton.cycle_edge_faces hab hnb
    have hinj : Injective (skeletonFaceOfCrossing hD) :=
      IsPoppyOnePlaneDrawing.skeletonFaceOfCrossing_injective (fun x ↦ ⟨P x⟩)
    have himg : skeletonFaceOfCrossing hD '' S ⊆ ({f₁, f₂} : Set _) := by
      rintro _ ⟨x, hx, rfl⟩
      have hne := ((P x).edgeInterior_inter_frontier_skeletonFaceOfCrossing_iff he).mpr hx
      exact (hinc (skeletonFaceOfCrossing hD x)).mp hne
    rw [← Set.ncard_image_of_injective S hinj]
    have hpair_le : ({f₁, f₂} : Set (PlanarFace (skeleton G ν γ) ν (skeletonArc γ))).ncard ≤ 2 :=
      (Set.ncard_insert_le f₁ {f₂}).trans (by rw [Set.ncard_singleton])
    exact (Set.ncard_le_ncard himg (Set.toFinite _)).trans hpair_le

private lemma length_one_skirt_edges {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) (h1 : ∀ i : Fin 4, (P.skirt i).length = 1)
    (i : Fin 4) :
    ∃ hab : (skeleton G ν γ).Adj (P.u i) (P.u (i + 1)),
      P.skirt i = Walk.cons hab Walk.nil ∧
      (P.skirt i).edges = [s(P.u i, P.u (i + 1))] := by
  suffices ∀ {u v : V} (W : (skeleton G ν γ).Walk u v), W.length = 1 →
      ∃ hab : (skeleton G ν γ).Adj u v, W = Walk.cons hab Walk.nil ∧ W.edges = [s(u, v)] from
    this (P.skirt i) (h1 i)
  rintro u v W hlen
  cases W with
  | nil => simp at hlen
  | cons hab rest =>
    cases rest with
    | nil => exact ⟨hab, rfl, by simp⟩
    | cons _ _ => simp at hlen

/-- Every finite full-crossing `1`-plane drawing admits a balanced orientation of `skeleton G ν γ`
(`2` clockwise and `2` counter-clockwise surrounding edges at every crossing). -/
theorem exists_balancedSkirtOrientation_fullCrossing [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} (P : ∀ x : Crossing G ν γ, CrossingPoppy hD x)
    (hFull : ∀ (x : Crossing G ν γ) (i : Fin 4), ((P x).skirt i).length = 1) :
    ∃ O : SkeletonOrientation G ν γ, IsBalancedSkirtOrientation P O := by
  classical
  cases nonempty_fintype V
  let _ : Fintype (Crossing G ν γ) := Fintype.ofFinite _
  let H := skeleton G ν γ
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  let crossOf : H.edgeSet → Finset (Crossing G ν γ) := fun e ↦
    Finset.univ.filter fun x ↦ e.1 ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle
  have hcard_le2 : ∀ e : H.edgeSet, (crossOf e).card ≤ 2 := fun e ↦ by
    have hset : (crossOf e : Set (Crossing G ν γ)) =
        {x | e.1 ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle} := by ext x; simp [crossOf]
    rw [← Set.ncard_coe_finset, hset]
    exact subsingleton_or_pair_crossings_of_skeleton_edge P e.2
  let ActiveEdge := {e : H.edgeSet // (crossOf e).Nonempty}
  let _ : Fintype ActiveEdge := Fintype.ofFinite _
  let Vert := Crossing G ν γ ⊕ Unit
  let linkEnds : ActiveEdge → Sym2 Vert := fun ⟨e, hne⟩ ↦
    if h1 : (crossOf e).card = 1 then
      s(Sum.inl (Finset.card_eq_one.mp h1).choose, Sum.inr ())
    else
      have h2 : (crossOf e).card = 2 := by
        have hpos : 0 < (crossOf e).card := Finset.card_pos.mpr hne
        have hle := hcard_le2 e; omega
      let p := Finset.card_eq_two.mp h2
      s(Sum.inl p.choose, Sum.inl p.choose_spec.choose)
  have hlink_mem_iff : ∀ (ae : ActiveEdge) (x : Crossing G ν γ),
      Sum.inl x ∈ linkEnds ae ↔ x ∈ crossOf ae.1 := by
    rintro ⟨e, hne⟩ x; dsimp only [linkEnds]
    by_cases h1 : (crossOf e).card = 1
    · rw [dite_eq_left h1]
      have hs := (Finset.card_eq_one.mp h1).choose_spec
      change Sum.inl x ∈ s(Sum.inl (Finset.card_eq_one.mp h1).choose, Sum.inr ()) ↔ x ∈ crossOf e
      conv_rhs => rw [hs]
      simp
    · rw [dite_eq_right h1]
      have h2 : (crossOf e).card = 2 := by
        have hpos : 0 < (crossOf e).card := Finset.card_pos.mpr hne
        have hle := hcard_le2 e; omega
      have hs := (Finset.card_eq_two.mp h2).choose_spec.choose_spec.2
      change Sum.inl x ∈
        s(Sum.inl (Finset.card_eq_two.mp h2).choose,
          Sum.inl (Finset.card_eq_two.mp h2).choose_spec.choose) ↔ x ∈ crossOf e
      conv_rhs => rw [hs]
      simp only [Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq]
  have hlink_not_diag : ∀ ae : ActiveEdge, ¬ (linkEnds ae).IsDiag := by
    rintro ⟨e, hne⟩; dsimp only [linkEnds]
    by_cases h1 : (crossOf e).card = 1
    · rw [dite_eq_left h1, Sym2.mk_isDiag_iff]; simp
    · rw [dite_eq_right h1, Sym2.mk_isDiag_iff]
      have h2 : (crossOf e).card = 2 := by
        have hpos : 0 < (crossOf e).card := Finset.card_pos.mpr hne
        have hle := hcard_le2 e; omega
      intro hEq
      exact (Finset.card_eq_two.mp h2).choose_spec.choose_spec.1 (Sum.inl.inj hEq)
  let D : Graph Vert ActiveEdge :=
    { vertexSet := Set.univ
      edgeSet := Set.univ
      IsLink := fun ae u v ↦ s(u, v) = linkEnds ae
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ Sym2.eq_swap.trans h⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h1 h2 ↦ by
        rcases Sym2.eq_iff.mp (h1.trans h2.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      edge_mem_iff_exists_isLink := fun ae ↦
        ⟨fun _ ↦ ⟨(Quot.out (linkEnds ae)).1, (Quot.out (linkEnds ae)).2,
          Sym2.mk_fst_out_snd_out (linkEnds ae)⟩,
        fun _ ↦ trivial⟩
      left_mem_of_isLink := fun _ _ _ _ ↦ trivial }
  let _ : D.Loopless := ⟨fun ae v hloop ↦ hlink_not_diag ae (by
    change s(v, v) = linkEnds ae at hloop
    rw [← hloop, Sym2.mk_isDiag_iff])⟩
  let _ : Fintype V(D) := Fintype.ofFinite _
  let _ : Fintype E(D) := Fintype.ofFinite _
  have hdeg_inl : ∀ x : Crossing G ν γ, D.degree (Sum.inl x) = 4 := by
    intro x
    rw [D.degree_eq_incidenceCount, Graph.incidenceCount_def,
      show D.incidenceSet (Sum.inl x) = {ae : ActiveEdge | x ∈ crossOf ae.1} from by
        ext ae; simp only [Graph.mem_incidenceSet, Set.mem_ofPred_eq, ← hlink_mem_iff]
        refine ⟨fun ⟨v, h⟩ ↦ ?_, fun hmem ↦ ?_⟩
        · change s(Sum.inl x, v) = linkEnds ae at h; rw [← h]; exact Sym2.mem_mk_left _ _
        · obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp hmem; exact ⟨v, hv.symm⟩]
    let φ : Fin 4 → {ae : ActiveEdge | x ∈ crossOf ae.1} := fun i ↦
      let hab := (length_one_skirt_edges (P x) (hFull x) i).choose
      let hedges_i := (length_one_skirt_edges (P x) (hFull x) i).choose_spec.2
      have heC : s((P x).u i, (P x).u (i + 1)) ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle :=
        ((P x).mem_cycleEdgeSet_surroundingCycle_iff _).mpr
          ⟨i, hedges_i ▸ List.mem_singleton_self _⟩
      have hx_mem : x ∈ crossOf ⟨s((P x).u i, (P x).u (i + 1)), hab⟩ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heC⟩
      ⟨⟨⟨s((P x).u i, (P x).u (i + 1)), hab⟩, ⟨x, hx_mem⟩⟩, hx_mem⟩
    have hbij : Bijective φ := by
      refine ⟨fun i j hij ↦ ?_, fun ⟨⟨⟨e, he⟩, _⟩, hx_in⟩ ↦ ?_⟩
      · have hEq : s((P x).u i, (P x).u (i + 1)) = s((P x).u j, (P x).u (j + 1)) :=
          congrArg (fun z ↦ z.1.1.1) hij
        by_contra hne
        have hi : s((P x).u i, (P x).u (i + 1)) ∈ ((P x).skirt i).edges := by
          rw [(length_one_skirt_edges (P x) (hFull x) i).choose_spec.2]; simp
        have hj : s((P x).u j, (P x).u (j + 1)) ∈ ((P x).skirt j).edges := by
          rw [(length_one_skirt_edges (P x) (hFull x) j).choose_spec.2]; simp
        exact (P x).disjoint_edges_skirt hne hi (hEq ▸ hj)
      · have heC : e ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle :=
          (Finset.mem_filter.mp hx_in).2
        obtain ⟨i, hei⟩ := ((P x).mem_cycleEdgeSet_surroundingCycle_iff e).mp heC
        obtain ⟨_, _, hedges_i⟩ := length_one_skirt_edges (P x) (hFull x) i
        rw [hedges_i, List.mem_singleton] at hei
        exact ⟨i, Subtype.ext (Subtype.ext (Subtype.ext hei.symm))⟩
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm.trans (Nat.card_fin 4)
  have hEven_D : D.IsEven := by
    rw [Graph.isEven_iff_forall_even_degree]
    rintro (x | ⟨⟩) _
    · rw [hdeg_inl x]; exact ⟨2, rfl⟩
    · by_contra hodd
      have hodd' : Odd (D.degree (Sum.inr ())) := Nat.not_even_iff_odd.mp hodd
      have hfilt : (Finset.univ.filter fun v : V(D) ↦ Odd (D.degree v.1)) =
          {⟨Sum.inr (), trivial⟩} := by
        ext ⟨v, _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Subtype.ext_iff]
        rcases v with x | ⟨⟩
        · rw [hdeg_inl x]; simp only [reduceCtorEq, iff_false, Nat.not_odd_iff_even]; exact ⟨2, rfl⟩
        · exact ⟨fun _ ↦ rfl, fun _ ↦ hodd'⟩
      have heven_card := D.even_card_odd_degree
      rw [hfilt, Finset.card_singleton] at heven_card
      exact (by decide : ¬ Even 1) heven_card
  obtain ⟨oD, hoD⟩ := hEven_D.exists_eulerian_orientation
  have hoD_out : ∀ x : Crossing G ν γ, oD.outdegree ⟨Sum.inl x, trivial⟩ = 2 := by
    intro x
    have heq := (Graph.Orientation.isEulerian_iff_indegree_eq_outdegree oD).mp hoD
      ⟨Sum.inl x, trivial⟩
    have hsum := oD.indegree_add_outdegree_eq_degree ⟨Sum.inl x, trivial⟩
    rw [hdeg_inl x] at hsum; omega
  let chooseHead : Sym2 V → V := fun e ↦
    let a := (Quot.out e).1; let b := (Quot.out e).2
    if he : e ∈ H.edgeSet then
      have hab_eq : s(a, b) = e := Sym2.mk_fst_out_snd_out e
      have hab : H.Adj a b := by rw [← SimpleGraph.mem_edgeSet, hab_eq]; exact he
      if hact : (crossOf ⟨e, he⟩).Nonempty then
        let ae : E(D) := ⟨⟨⟨e, he⟩, hact⟩, trivial⟩
        match (oD.tail ae).1, (oD.head ae).1 with
        | Sum.inl x, _ =>
          if hx : e ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle then
            if (P x).edgeSphericalWinding hab (hab_eq.symm ▸ hx) < 0 then b else a
          else b
        | Sum.inr (), Sum.inl y =>
          if hy : e ∈ ChenYuPlanar.cycleEdgeSet (P y).surroundingCycle then
            if 0 < (P y).edgeSphericalWinding hab (hab_eq.symm ▸ hy) then b else a
          else b
        | Sum.inr (), Sum.inr () => b
      else b
    else a
  have hHead_mem : ∀ e ∈ H.edgeSet, chooseHead e ∈ e := by
    intro e he
    let a := (Quot.out e).1; let b := (Quot.out e).2
    have ha : a ∈ e := Sym2.mk_fst_out_snd_out e ▸ Sym2.mem_mk_left a b
    have hb : b ∈ e := Sym2.mk_fst_out_snd_out e ▸ Sym2.mem_mk_right a b
    dsimp only [chooseHead]; rw [dite_eq_left he]
    split_ifs with hact
    · generalize (oD.tail ⟨⟨⟨e, he⟩, hact⟩, trivial⟩).1 = tv
      generalize (oD.head ⟨⟨⟨e, he⟩, hact⟩, trivial⟩).1 = hv
      rcases tv with x | ⟨⟩ <;> rcases hv with y | ⟨⟩ <;> dsimp only
      · split_ifs <;> assumption
      · split_ifs <;> assumption
      · split_ifs <;> assumption
      · exact hb
    · exact hb
  let O : SkeletonOrientation G ν γ := orientationOfSym2Head chooseHead hHead_mem
  have hcoh : ∀ (x : Crossing G ν γ) (i : Fin 4), (P x).IsCoherentlyOrientedSkirt O i := by
    intro x i
    obtain ⟨hab, hsk_eq, _⟩ := length_one_skirt_edges (P x) (hFull x) i
    rw [CrossingPoppy.isCoherentlyOrientedSkirt_def, hsk_eq,
      isWalkDirectedForward_iff_darts, isWalkDirectedBackward_iff_darts]
    rcases isEdgeDirected_or_symm O hab with hdir | hdir
    · left; intro d hd; simp only [Walk.darts_cons, Walk.darts_nil, List.mem_singleton] at hd
      subst hd; exact hdir
    · right; intro d hd; simp only [Walk.darts_cons, Walk.darts_nil, List.mem_singleton] at hd
      subst hd; exact hdir
  have hcw_iff_tail : ∀ (x : Crossing G ν γ) (i : Fin 4),
      let hab := (length_one_skirt_edges (P x) (hFull x) i).choose
      let e_val := s((P x).u i, (P x).u (i + 1))
      let hedges_i := (length_one_skirt_edges (P x) (hFull x) i).choose_spec.2
      have heC : e_val ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle :=
        ((P x).mem_cycleEdgeSet_surroundingCycle_iff _).mpr
          ⟨i, hedges_i ▸ List.mem_singleton_self _⟩
      have hx_in : x ∈ crossOf ⟨e_val, hab⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heC⟩
      let ae : E(D) := ⟨⟨⟨e_val, hab⟩, ⟨x, hx_in⟩⟩, trivial⟩
      (P x).IsClockwiseSkirt O i ↔ oD.tail ae = ⟨Sum.inl x, trivial⟩ := by
    intro x i
    obtain ⟨hab, _, hedges_i⟩ := length_one_skirt_edges (P x) (hFull x) i
    let e_val := s((P x).u i, (P x).u (i + 1))
    have heC : e_val ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle :=
      ((P x).mem_cycleEdgeSet_surroundingCycle_iff _).mpr ⟨i, hedges_i ▸ List.mem_singleton_self _⟩
    have hx_in : x ∈ crossOf ⟨e_val, hab⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heC⟩
    let hact : (crossOf ⟨e_val, hab⟩).Nonempty := ⟨x, hx_in⟩
    let ae : E(D) := ⟨⟨⟨e_val, hab⟩, hact⟩, trivial⟩
    let a := (Quot.out e_val).1; let b := (Quot.out e_val).2
    have hab_eq : s(a, b) = e_val := Sym2.mk_fst_out_snd_out e_val
    have hab_ab : H.Adj a b := by rw [← SimpleGraph.mem_edgeSet, hab_eq]; exact hab
    have hlink_ae : s((oD.tail ae).1, (oD.head ae).1) = linkEnds ae.1 := oD.isLink ae
    have hx_mem_ends : Sum.inl x ∈ s((oD.tail ae).1, (oD.head ae).1) := by
      rw [hlink_ae]; exact (hlink_mem_iff ae.1 x).mpr hx_in
    have hch_ab : chooseHead s(a, b) = chooseHead e_val := congrArg chooseHead hab_eq
    have hch_ba : chooseHead s(b, a) = chooseHead e_val :=
      congrArg chooseHead (Sym2.eq_swap.trans hab_eq)
    have hcw_char : ∀ (z : Crossing G ν γ) (j : Fin 4)
        (hz_C : e_val ∈ ChenYuPlanar.cycleEdgeSet (P z).surroundingCycle),
        e_val ∈ ((P z).skirt j).edges →
        ((P z).IsClockwiseSkirt O j ↔
          (chooseHead e_val = b ∧ (P z).edgeSphericalWinding hab_ab (hab_eq.symm ▸ hz_C) < 0) ∨
          (chooseHead e_val = a ∧ 0 < (P z).edgeSphericalWinding hab_ab (hab_eq.symm ▸ hz_C))) := by
      intro z j hz_C hej
      obtain ⟨d, hd, hd_eq⟩ := exists_mem_darts_of_mem_edges ((P z).skirt j) hej
      have hd_C : s(d.fst, d.snd) ∈ ChenYuPlanar.cycleEdgeSet (P z).surroundingCycle :=
        hd_eq.symm ▸ hz_C
      rw [(P z).isClockwiseSkirt_iff_dart (hcoh z j) hd hd_C]
      have hd_ab : s(d.fst, d.snd) = s(a, b) := hd_eq.trans hab_eq.symm
      rcases Sym2.eq_iff.mp hd_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases d with ⟨⟨u₁, v₁⟩, hadj⟩; dsimp only at h1 h2; subst h1; subst h2
        have hw_eq : (P z).edgeSphericalWinding hadj hd_C =
            (P z).edgeSphericalWinding hab_ab (hab_eq.symm ▸ hz_C) := rfl
        rw [hw_eq, isEdgeDirected_orientationOfSym2Head_iff,
          isEdgeDirected_orientationOfSym2Head_iff]
        dsimp only; rw [hch_ab, hch_ba]
      · rcases d with ⟨⟨u₁, v₁⟩, hadj⟩; dsimp only at h1 h2; subst h1; subst h2
        have hw_eq : (P z).edgeSphericalWinding hadj hd_C =
            - (P z).edgeSphericalWinding hab_ab (hab_eq.symm ▸ hz_C) :=
          (P z).edgeSphericalWinding_symm hab_ab (hab_eq.symm ▸ hz_C)
        rw [hw_eq, isEdgeDirected_orientationOfSym2Head_iff,
          isEdgeDirected_orientationOfSym2Head_iff]
        dsimp only; rw [hch_ab, hch_ba]
        constructor <;> rintro (⟨hch, hw⟩ | ⟨hch, hw⟩)
        exacts [Or.inr ⟨hch, by omega⟩, Or.inl ⟨hch, by omega⟩,
          Or.inr ⟨hch, by omega⟩, Or.inl ⟨hch, by omega⟩]
    have hne_ab : a ≠ b := hab_ab.ne
    have hcw_x := hcw_char x i heC (hedges_i ▸ List.mem_singleton_self _)
    have hchoose_eq : chooseHead e_val =
        match (oD.tail ae).1, (oD.head ae).1 with
        | Sum.inl z, _ =>
          if hz : e_val ∈ ChenYuPlanar.cycleEdgeSet (P z).surroundingCycle then
            if (P z).edgeSphericalWinding hab_ab (hab_eq.symm ▸ hz) < 0 then b else a
          else b
        | Sum.inr (), Sum.inl y =>
          if hy : e_val ∈ ChenYuPlanar.cycleEdgeSet (P y).surroundingCycle then
            if 0 < (P y).edgeSphericalWinding hab_ab (hab_eq.symm ▸ hy) then b else a
          else b
        | Sum.inr (), Sum.inr () => b := by
      have he_mem : e_val ∈ H.edgeSet := hab
      dsimp only [chooseHead, a, b]; rw [dite_eq_left he_mem, dite_eq_left hact]
    rcases Sym2.mem_iff.mp hx_mem_ends with htail_eq | hhead_eq
    · have htail_sub : oD.tail ae = ⟨Sum.inl x, trivial⟩ := Subtype.ext htail_eq.symm
      change _ ↔ oD.tail ae = ⟨Sum.inl x, trivial⟩
      rw [htail_sub]; simp only [iff_true]; rw [hcw_x, hchoose_eq, ← htail_eq]; dsimp only
      rw [dite_eq_left heC]
      have hnz := (P x).edgeSphericalWinding_ne_zero hab_ab (hab_eq.symm ▸ heC)
      by_cases hneg : (P x).edgeSphericalWinding hab_ab (hab_eq.symm ▸ heC) < 0
      · rw [ite_eq_left hneg]; exact Or.inl ⟨rfl, hneg⟩
      · rw [ite_eq_right hneg]; exact Or.inr ⟨rfl, by omega⟩
    · have hne_th : (oD.tail ae).1 ≠ (oD.head ae).1 := fun hEq ↦
        hlink_not_diag ae.1 (hlink_ae ▸ hEq ▸ (Sym2.mk_isDiag_iff).mpr rfl)
      have hnot_tail : oD.tail ae ≠ ⟨Sum.inl x, trivial⟩ := fun hEq ↦
        hne_th ((congrArg Subtype.val hEq).trans hhead_eq)
      change _ ↔ oD.tail ae = ⟨Sum.inl x, trivial⟩
      simp only [hnot_tail, iff_false]; rw [hcw_x, hchoose_eq, ← hhead_eq]
      rcases htv : (oD.tail ae).1 with z | ⟨⟩
      · have hzx : z ≠ x := fun hEq ↦ hne_th (htv.trans (hEq ▸ hhead_eq))
        have hz_in : z ∈ crossOf ae.1.1 := by
          rw [← hlink_mem_iff, ← hlink_ae, htv]; exact Sym2.mem_mk_left _ _
        have hzC : e_val ∈ ChenYuPlanar.cycleEdgeSet (P z).surroundingCycle :=
          (Finset.mem_filter.mp hz_in).2
        dsimp only; rw [dite_eq_left hzC]
        have hopp := CrossingPoppy.edgeSphericalWinding_eq_neg_of_ne hzx (P z) (P x) hab_ab
          (hab_eq.symm ▸ hzC) (hab_eq.symm ▸ heC)
        have hnz := (P x).edgeSphericalWinding_ne_zero hab_ab (hab_eq.symm ▸ heC)
        by_cases hneg_z : (P z).edgeSphericalWinding hab_ab (hab_eq.symm ▸ hzC) < 0
        · rw [ite_eq_left hneg_z]
          rintro (⟨_, hneg_x⟩ | ⟨hba, _⟩); exacts [by omega, hne_ab hba.symm]
        · rw [ite_eq_right hneg_z]
          rintro (⟨hab_eq', _⟩ | ⟨_, hpos_x⟩); exacts [hne_ab hab_eq', by omega]
      · dsimp only; rw [dite_eq_left heC]
        have hnz := (P x).edgeSphericalWinding_ne_zero hab_ab (hab_eq.symm ▸ heC)
        by_cases hpos_x : 0 < (P x).edgeSphericalWinding hab_ab (hab_eq.symm ▸ heC)
        · rw [ite_eq_left hpos_x]
          rintro (⟨_, hneg_x⟩ | ⟨hba, _⟩); exacts [by omega, hne_ab hba.symm]
        · rw [ite_eq_right hpos_x]
          rintro (⟨hab_eq', _⟩ | ⟨_, hpos_x'⟩); exacts [hne_ab hab_eq', by omega]
  refine ⟨O, hcoh, fun x _ ↦ ?_⟩
  have hout_eq := hoD_out x
  rw [Graph.Orientation.outdegree_def] at hout_eq
  rw [← hout_eq]
  let edgeOfIdx : Fin 4 → E(D) := fun i ↦
    let hab := (length_one_skirt_edges (P x) (hFull x) i).choose
    let hedges_i := (length_one_skirt_edges (P x) (hFull x) i).choose_spec.2
    have heC : s((P x).u i, (P x).u (i + 1)) ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle :=
      ((P x).mem_cycleEdgeSet_surroundingCycle_iff _).mpr
        ⟨i, hedges_i ▸ List.mem_singleton_self _⟩
    have hx_in : x ∈ crossOf ⟨s((P x).u i, (P x).u (i + 1)), hab⟩ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heC⟩
    ⟨⟨⟨s((P x).u i, (P x).u (i + 1)), hab⟩, ⟨x, hx_in⟩⟩, trivial⟩
  refine Finset.card_bij (fun i _ ↦ edgeOfIdx i)
    (fun i hi ↦ ?_) (fun i _ j _ hEq ↦ ?_) (fun ae hae ↦ ?_)
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, (hcw_iff_tail x i).mp hi.2⟩
  · have hval : s((P x).u i, (P x).u (i + 1)) = s((P x).u j, (P x).u (j + 1)) :=
      congrArg (fun z : E(D) ↦ z.1.1.1) hEq
    by_contra hne
    have hi' : s((P x).u i, (P x).u (i + 1)) ∈ ((P x).skirt i).edges := by
      rw [(length_one_skirt_edges (P x) (hFull x) i).choose_spec.2]; simp
    have hj' : s((P x).u j, (P x).u (j + 1)) ∈ ((P x).skirt j).edges := by
      rw [(length_one_skirt_edges (P x) (hFull x) j).choose_spec.2]; simp
    exact (P x).disjoint_edges_skirt hne hi' (hval ▸ hj')
  · have htail : oD.tail ae = ⟨Sum.inl x, trivial⟩ := (Finset.mem_filter.mp hae).2
    have hlink_ae : s((oD.tail ae).1, (oD.head ae).1) = linkEnds ae.1 := oD.isLink ae
    have hx_in : x ∈ crossOf ae.1.1 := by
      rw [← hlink_mem_iff, ← hlink_ae, htail]; exact Sym2.mem_mk_left _ _
    have heC : ae.1.1.1 ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle :=
      (Finset.mem_filter.mp hx_in).2
    obtain ⟨i, hei⟩ := ((P x).mem_cycleEdgeSet_surroundingCycle_iff ae.1.1.1).mp heC
    obtain ⟨_, _, hedges_i⟩ := length_one_skirt_edges (P x) (hFull x) i
    rw [hedges_i, List.mem_singleton] at hei
    have hae_eq : edgeOfIdx i = ae := Subtype.ext (Subtype.ext (Subtype.ext hei.symm))
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcw_iff_tail x i).mpr ?_⟩, hae_eq⟩
    change oD.tail (edgeOfIdx i) = ⟨Sum.inl x, trivial⟩
    rw [hae_eq]; exact htail

end BalancedOrientations

/-! ### 2. Theorem 4.16 (`\label{thm:poppy}`): `3`-Bases for Poppy Drawings with Balanced Skirts -/

section PoppyThreeBasis

variable {V : Type*}

private lemma edgeCharge_union_le [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (A B : Finset G.cycleSpace) (e : G.edgeFinset) :
    edgeCharge (A ∪ B) e ≤ edgeCharge A e + edgeCharge B e := by
  classical
  rw [edgeCharge_def, edgeCharge_def, edgeCharge_def, Finset.filter_union]
  exact Finset.card_union_le _ _

private lemma edgeCharge_biUnion_le {ι : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (S : Finset ι) (F : ι → Finset G.cycleSpace) (e : G.edgeFinset) :
    edgeCharge (S.biUnion F) e ≤ ∑ i ∈ S, edgeCharge (F i) e := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty, Finset.sum_empty, edgeCharge_def, Finset.filter_empty,
      Finset.card_empty]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (edgeCharge_union_le (F a) (s.biUnion F) e).trans (Nat.add_le_add_left ih _)

private lemma poppySubgraph_adj_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) {a b : V} :
    P.poppySubgraph.Adj a b ↔
      (s(a, b) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle ∨ s(a, b) ∈ x.1) ∧ a ≠ b :=
  SimpleGraph.fromEdgeSet_adj _

private lemma not_isBridge_of_isVertexConnected_two [Finite V] {H : SimpleGraph V}
    (h2 : H.IsVertexConnected 2) {e : Sym2 V} (he : e ∈ H.edgeSet) : ¬ H.IsBridge e := by
  intro hbr
  induction e using Sym2.ind with | _ a b =>
  obtain ⟨c, hc, hmem⟩ := h2.exists_isCycle_mem_edges a he
  exact (SimpleGraph.isBridge_iff_forall_cycle_notMem he).mp hbr c hc hmem

private lemma faceBoundaryCycle_skeletonFaceOfCrossing_eq [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    [Fintype (skeleton G ν γ).edgeSet] (h2_sk : (skeleton G ν γ).IsVertexConnected 2) :
    faceBoundaryCycle hD.isPlanarDrawing_skeleton (skeletonFaceOfCrossing hD x) =
      P.surroundingCycleElement := by
  classical
  ext e
  rw [faceBoundaryCycle_val, P.surroundingCycleElement_apply]
  have he_sk : e.1 ∈ (skeleton G ν γ).edgeSet := (skeleton G ν γ).mem_edgeFinset.mp e.2
  have hnb : ¬ (skeleton G ν γ).IsBridge e.1 := not_isBridge_of_isVertexConnected_two h2_sk he_sk
  by_cases heC : e.1 ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle
  · rw [ite_eq_left heC]
    exact (faceBoundaryChain_apply_eq_one_iff hD.isPlanarDrawing_skeleton _ e).mpr
      ⟨hnb, (P.edgeInterior_inter_frontier_skeletonFaceOfCrossing_iff he_sk).mpr heC⟩
  · rw [ite_eq_right heC]
    by_contra hne0
    have hinc := ((faceBoundaryChain_apply_ne_zero_iff hD.isPlanarDrawing_skeleton _ e).mp hne0).2
    exact heC ((P.edgeInterior_inter_frontier_skeletonFaceOfCrossing_iff he_sk).mp hinc)

/-- `2`-Connected case of the poppy `3`-basis theorem: every finite `2`-vertex-connected poppy
`1`-plane drawing admitting a balanced skirt orientation has `basisNumber G ≤ 3`. -/
theorem
    IsPoppyOnePlaneDrawing.basisNumber_le_three_of_balancedSkirtOrientation_of_isVertexConnected_two
    [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} (P : ∀ x : Crossing G ν γ, CrossingPoppy hD x)
    {O : SkeletonOrientation G ν γ} (hBal : IsBalancedSkirtOrientation P O)
    (h2 : G.IsVertexConnected 2) : basisNumber G ≤ 3 := by
  classical
  cases nonempty_fintype V
  let _ : Fintype (Crossing G ν γ) := Fintype.ofFinite _
  let H := skeleton G ν γ
  have hD_sk : H.IsPlanarDrawing ν (skeletonArc γ) := hD.isPlanarDrawing_skeleton
  have h2_sk : H.IsVertexConnected 2 :=
    IsPoppyOnePlaneDrawing.isVertexConnected_two_skeleton (fun x ↦ ⟨P x⟩) h2
  have _ : Finite (PlanarFace H ν (skeletonArc γ)) := hD_sk.finite_connectedComponents_compl
  let _ : Fintype (PlanarFace H ν (skeletonArc γ)) := Fintype.ofFinite _
  let B_sk : Finset H.cycleSpace := facialBasis hD_sk
  have hB_sk_span : Submodule.span (ZMod 2) (B_sk : Set H.cycleSpace) = ⊤ :=
    (isKBasis_two_facialBasis hD_sk).1.1.2
  let w : Crossing G ν γ → Fin 4 → ℕ :=
    fun x i ↦ if (P x).IsClockwiseSkirt O i then 1 else 2
  have hw_1122 : ∀ x : Crossing G ν γ, IsOneOneTwoTwoAssignment (w x) :=
    fun x ↦ hBal.isOneOneTwoTwoAssignment x
  choose B_pop hB_pop_basis hB_pop_skirt hB_pop_all using
    fun x : Crossing G ν γ ↦ (P x).exists_cycleBasis_of_skirt_weights (hw_1122 x)
  let M : Finset G.cycleSpace := mergedCrossingBases P B_sk B_pop
  have hM_span : Submodule.span (ZMod 2) (M : Set G.cycleSpace) = ⊤ :=
    span_mergedCrossingBases_of_poppies P hB_sk_span fun x ↦ (hB_pop_basis x).2
  have hinj_face : Injective (skeletonFaceOfCrossing hD) :=
    IsPoppyOnePlaneDrawing.skeletonFaceOfCrossing_injective (fun x ↦ ⟨P x⟩)
  have hM_charge : ∀ e : G.edgeFinset, edgeCharge M e ≤ 3 := by
    intro e
    let surr : Finset H.cycleSpace :=
      Finset.univ.image fun x : Crossing G ν γ ↦ (P x).surroundingCycleElement
    let M_sk : Finset G.cycleSpace :=
      (B_sk \ surr).image (cycleSpaceMapLe (skeleton_le (G := G) (ν := ν) (γ := γ)))
    let M_pop : Crossing G ν γ → Finset G.cycleSpace :=
      fun x ↦ (B_pop x).image (cycleSpaceMapLe (P x).poppySubgraph_le)
    have hM_le : edgeCharge M e ≤
        edgeCharge M_sk e + ∑ x : Crossing G ν γ, edgeCharge (M_pop x) e := by
      have hM_eq : M ⊆ M_sk ∪ Finset.univ.biUnion M_pop := by
        intro c hc
        rcases (mem_mergedCrossingBases_iff P B_sk B_pop c).mp hc with
          ⟨c_sk, hc_sk, hnot, rfl⟩ | ⟨x, d, hdB, rfl⟩
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c_sk, ?_, rfl⟩)
          refine Finset.mem_sdiff.mpr ⟨hc_sk, ?_⟩
          intro hmem
          obtain ⟨x, _, hEq⟩ := Finset.mem_image.mp hmem
          exact hnot x hEq.symm
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_image.mpr ⟨d, hdB, rfl⟩⟩)
      exact (edgeCharge_mono hM_eq e).trans
        ((edgeCharge_union_le M_sk _ e).trans
          (Nat.add_le_add_left (edgeCharge_biUnion_le Finset.univ M_pop e) _))
    by_cases he_sk : e.1 ∈ H.edgeFinset
    · have heH : e.1 ∈ H.edgeSet := H.mem_edgeFinset.mp he_sk
      have hnot_cr : ¬ IsCrossedEdge G ν γ e.1 := (mem_edgeSet_skeleton_iff.mp heH).2
      have hnb : ¬ H.IsBridge e.1 := not_isBridge_of_isVertexConnected_two h2_sk heH
      induction hEq_e : e.1 using Sym2.ind with | _ a b =>
      have hab : H.Adj a b := by rw [← SimpleGraph.mem_edgeSet, ← hEq_e]; exact heH
      have hnb_ab : ¬ H.IsBridge s(a, b) := hEq_e ▸ hnb
      obtain ⟨f₁, f₂, hf₁₂, _, hinc⟩ := hD_sk.cycle_edge_faces hab hnb_ab
      have hpop_zero_of_not_surr : ∀ x : Crossing G ν γ,
          e.1 ∉ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle →
          edgeCharge (M_pop x) e = 0 := by
        intro x hnotC
        have hnot_pop : e.1 ∉ (P x).poppySubgraph.edgeFinset := by
          intro hmem_pop
          have hmem_edge : e.1 ∈ (P x).poppySubgraph.edgeSet :=
            (P x).poppySubgraph.mem_edgeFinset.mp hmem_pop
          rw [hEq_e] at hmem_edge
          change (P x).poppySubgraph.Adj a b at hmem_edge
          rw [poppySubgraph_adj_iff] at hmem_edge
          rcases hmem_edge.1 with hC | hx_e
          · exact hnotC (hEq_e ▸ hC)
          · obtain ⟨e', hx_eq⟩ := Sym2.mem_iff_exists.mp hx_e
            exact hnot_cr (hEq_e ▸ ⟨e', hx_eq ▸ x.2⟩)
        exact edgeCharge_image_cycleSpaceMapLe_eq_zero_of_notMem (P x).poppySubgraph_le _ e hnot_pop
      have hface_mem_pair : ∀ x : Crossing G ν γ,
          e.1 ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle →
          skeletonFaceOfCrossing hD x = f₁ ∨ skeletonFaceOfCrossing hD x = f₂ := by
        intro x heC
        have hne := ((P x).edgeInterior_inter_frontier_skeletonFaceOfCrossing_iff heH).mpr heC
        rw [hEq_e] at hne
        exact (hinc (skeletonFaceOfCrossing hD x)).mp hne
      let nonCrossFaces : Finset (PlanarFace H ν (skeletonArc γ)) :=
        ({f₁, f₂} : Finset _).filter fun f ↦ ∀ x : Crossing G ν γ, f ≠ skeletonFaceOfCrossing hD x
      have hM_sk_le : edgeCharge M_sk e ≤ nonCrossFaces.card := by
        rw [edgeCharge_image_cycleSpaceMapLe_eq_of_mem skeleton_le _ e he_sk, edgeCharge_def]
        have hsub : ((B_sk \ surr).filter fun c ↦ c.1 ⟨e.1, he_sk⟩ ≠ 0) ⊆
            nonCrossFaces.image (faceBoundaryCycle hD_sk) := by
          intro c hc
          obtain ⟨hc_diff, hne0⟩ := Finset.mem_filter.mp hc
          obtain ⟨hc_Bsk, hc_not_surr⟩ := Finset.mem_sdiff.mp hc_diff
          obtain ⟨f, _, rfl⟩ := (mem_facialBasis_iff hD_sk).mp hc_Bsk
          rw [faceBoundaryCycle_val] at hne0
          have hf_inc := ((faceBoundaryChain_apply_ne_zero_iff hD_sk f ⟨e.1, he_sk⟩).mp hne0).2
          rw [hEq_e] at hf_inc
          have hf_pair : f ∈ ({f₁, f₂} : Finset _) := by
            rcases (hinc f).mp hf_inc with rfl | rfl <;> simp
          have hf_not_cr : ∀ x : Crossing G ν γ, f ≠ skeletonFaceOfCrossing hD x := by
            intro x hfx
            apply hc_not_surr
            refine Finset.mem_image.mpr ⟨x, Finset.mem_univ _, ?_⟩
            rw [hfx]
            exact (faceBoundaryCycle_skeletonFaceOfCrossing_eq (P x) h2_sk).symm
          exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf_pair, hf_not_cr⟩, rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      let crossSet : Finset (Crossing G ν γ) :=
        Finset.univ.filter fun x ↦ e.1 ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle
      have hsum_pop : (∑ x : Crossing G ν γ, edgeCharge (M_pop x) e) =
          ∑ x ∈ crossSet, edgeCharge (M_pop x) e := by
        rw [← Finset.sum_subset (Finset.subset_univ crossSet)]
        intro x _ hx_not
        exact hpop_zero_of_not_surr x fun hc ↦
          hx_not (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hc⟩)
      have hcard_crossSet : crossSet.card ≤ 2 := by
        have himg_sub : crossSet.image (skeletonFaceOfCrossing hD) ⊆ ({f₁, f₂} : Finset _) := by
          intro f hf
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hf
          rcases hface_mem_pair x (Finset.mem_filter.mp hx).2 with h | h <;> simp [h]
        calc crossSet.card = (crossSet.image (skeletonFaceOfCrossing hD)).card :=
              (Finset.card_image_of_injective crossSet hinj_face).symm
          _ ≤ ({f₁, f₂} : Finset _).card := Finset.card_le_card himg_sub
          _ ≤ 2 := Finset.card_le_two
      have hpop_le_skirt : ∀ (x : Crossing G ν γ) (i : Fin 4),
          e.1 ∈ ((P x).skirt i).edges → edgeCharge (M_pop x) e ≤ w x i := by
        intro x i hei
        have he_pop : e.1 ∈ (P x).poppySubgraph.edgeFinset := by
          rw [(P x).poppySubgraph.mem_edgeFinset, hEq_e]
          change (P x).poppySubgraph.Adj a b
          rw [poppySubgraph_adj_iff]
          exact ⟨Or.inl (hEq_e ▸ ((P x).mem_cycleEdgeSet_surroundingCycle_iff _).mpr ⟨i, hei⟩),
            hab.ne⟩
        rw [edgeCharge_image_cycleSpaceMapLe_eq_of_mem (P x).poppySubgraph_le _ e he_pop]
        exact hB_pop_skirt x i ⟨e.1, he_pop⟩ hei
      have hcard_cases : crossSet.card = 0 ∨ crossSet.card = 1 ∨ crossSet.card = 2 := by omega
      rcases hcard_cases with hc0 | hc1 | hc2
      · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hsum_pop
        have hnc_le2 : nonCrossFaces.card ≤ 2 :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans Finset.card_le_two
        omega
      · obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hc1
        have hx₀_mem : x₀ ∈ crossSet := hx₀_eq ▸ Finset.mem_singleton_self x₀
        have heC₀ : e.1 ∈ ChenYuPlanar.cycleEdgeSet (P x₀).surroundingCycle :=
          (Finset.mem_filter.mp hx₀_mem).2
        obtain ⟨i₀, hei₀⟩ := ((P x₀).mem_cycleEdgeSet_surroundingCycle_iff e.1).mp heC₀
        have hw_le2 : w x₀ i₀ ≤ 2 := by dsimp only [w]; split_ifs <;> omega
        have hpop0 : edgeCharge (M_pop x₀) e ≤ 2 := (hpop_le_skirt x₀ i₀ hei₀).trans hw_le2
        have hnc_le1 : nonCrossFaces.card ≤ 1 := by
          have hss : nonCrossFaces ⊂ ({f₁, f₂} : Finset _) := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun hEq ↦ ?_⟩
            have hf_mem : skeletonFaceOfCrossing hD x₀ ∈ ({f₁, f₂} : Finset _) := by
              rcases hface_mem_pair x₀ heC₀ with h | h <;> simp [h]
            have hmem_nc : skeletonFaceOfCrossing hD x₀ ∈ nonCrossFaces := hEq ▸ hf_mem
            exact (Finset.mem_filter.mp hmem_nc).2 x₀ rfl
          have hlt := Finset.card_lt_card hss
          have hle2 : ({f₁, f₂} : Finset _).card ≤ 2 := Finset.card_le_two
          omega
        rw [hx₀_eq, Finset.sum_singleton] at hsum_pop; omega
      · obtain ⟨x₁, x₂, hx₁₂, hpair_eq⟩ := Finset.card_eq_two.mp hc2
        have hx₁_mem : x₁ ∈ crossSet := hpair_eq ▸ Finset.mem_insert_self _ _
        have hx₂_mem : x₂ ∈ crossSet :=
          hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have heC₁ : e.1 ∈ ChenYuPlanar.cycleEdgeSet (P x₁).surroundingCycle :=
          (Finset.mem_filter.mp hx₁_mem).2
        have heC₂ : e.1 ∈ ChenYuPlanar.cycleEdgeSet (P x₂).surroundingCycle :=
          (Finset.mem_filter.mp hx₂_mem).2
        obtain ⟨i₁, hei₁⟩ := ((P x₁).mem_cycleEdgeSet_surroundingCycle_iff e.1).mp heC₁
        obtain ⟨i₂, hei₂⟩ := ((P x₂).mem_cycleEdgeSet_surroundingCycle_iff e.1).mp heC₂
        have hnc_emp : nonCrossFaces = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro f hf
          obtain ⟨hf_pair, hf_not⟩ := Finset.mem_filter.mp hf
          have himg_eq : ({x₁, x₂} : Finset _).image (skeletonFaceOfCrossing hD) = {f₁, f₂} := by
            refine Finset.eq_of_subset_of_card_le (fun g hg ↦ ?_) ?_
            · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
              rcases Finset.mem_insert.mp hx with rfl | hx2
              · rcases hface_mem_pair x heC₁ with h | h <;> simp [h]
              · rw [Finset.mem_singleton.mp hx2]
                rcases hface_mem_pair x₂ heC₂ with h | h <;> simp [h]
            · rw [Finset.card_image_of_injective _ hinj_face, Finset.card_pair hx₁₂,
                Finset.card_pair hf₁₂]
          rw [← himg_eq] at hf_pair
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf_pair
          exact hf_not x rfl
        have hnc0 : nonCrossFaces.card = 0 := by rw [hnc_emp]; rfl
        have hopp_cw : (P x₁).IsClockwiseSkirt O i₁ ↔ ¬ (P x₂).IsClockwiseSkirt O i₂ := by
          rw [CrossingPoppy.isClockwiseSkirt_iff_isCounterClockwiseSkirt_of_shared_edge
            hx₁₂ (P x₁) (P x₂) (hBal.1 x₁ i₁) (hBal.1 x₂ i₂) hei₁ hei₂]
          exact ⟨fun hccw hcw ↦
              (P x₂).not_isClockwiseSkirt_and_isCounterClockwiseSkirt O i₂ ⟨hcw, hccw⟩,
            fun hncw ↦ ((P x₂).isClockwiseSkirt_or_isCounterClockwiseSkirt
              (hBal.1 x₂ i₂)).resolve_left hncw⟩
        have hw_sum : w x₁ i₁ + w x₂ i₂ = 3 := by
          dsimp only [w]
          by_cases h1 : (P x₁).IsClockwiseSkirt O i₁
          · simp [h1, hopp_cw.mp h1]
          · simp [h1, not_not.mp (hopp_cw.not.mp h1)]
        have h1_le := hpop_le_skirt x₁ i₁ hei₁
        have h2_le := hpop_le_skirt x₂ i₂ hei₂
        rw [hpair_eq, Finset.sum_pair hx₁₂] at hsum_pop; omega
    · have hM_sk_0 : edgeCharge M_sk e = 0 :=
        edgeCharge_image_cycleSpaceMapLe_eq_zero_of_notMem skeleton_le _ e he_sk
      have heG : e.1 ∈ G.edgeSet := G.mem_edgeFinset.mp e.2
      have hcr : IsCrossedEdge G ν γ e.1 := by
        by_contra hncr
        exact he_sk (H.mem_edgeFinset.mpr (mem_edgeSet_skeleton_iff.mpr ⟨heG, hncr⟩))
      obtain ⟨e', hp⟩ := hcr
      let x₀ : Crossing G ν γ := ⟨s(e.1, e'), hp⟩
      have hpop_other_0 : ∀ x : Crossing G ν γ, x ≠ x₀ → edgeCharge (M_pop x) e = 0 := by
        intro x hxx₀
        have hnot_pop : e.1 ∉ (P x).poppySubgraph.edgeFinset := by
          intro hmem_pop
          have hmem_edge : e.1 ∈ (P x).poppySubgraph.edgeSet :=
            (P x).poppySubgraph.mem_edgeFinset.mp hmem_pop
          rcases e with ⟨e_val, _⟩
          induction e_val using Sym2.ind with | _ a b =>
          change (P x).poppySubgraph.Adj a b at hmem_edge
          rw [poppySubgraph_adj_iff] at hmem_edge
          rcases hmem_edge.1 with hC | hx_e
          · exact ((P x).isSimpleCycle_surroundingCycle.adj_of_mem_cycleEdgeSet hC).2 ⟨e', hp⟩
          · exact hxx₀ (crossing_eq_of_mem hD hx_e (Sym2.mem_mk_left _ _))
        exact edgeCharge_image_cycleSpaceMapLe_eq_zero_of_notMem (P x).poppySubgraph_le _ e hnot_pop
      have hsum_single : (∑ x : Crossing G ν γ, edgeCharge (M_pop x) e) =
          edgeCharge (M_pop x₀) e :=
        Finset.sum_eq_single x₀ (fun x _ hne ↦ hpop_other_0 x hne)
          (fun hnot ↦ (hnot (Finset.mem_univ x₀)).elim)
      have he_pop0 : e.1 ∈ (P x₀).poppySubgraph.edgeFinset := by
        rw [(P x₀).poppySubgraph.mem_edgeFinset]
        rcases e with ⟨e_val, _⟩
        induction e_val using Sym2.ind with | _ a b =>
        change (P x₀).poppySubgraph.Adj a b
        rw [poppySubgraph_adj_iff]
        exact ⟨Or.inr (Sym2.mem_mk_left _ _), (show G.Adj a b from heG).ne⟩
      have hpop0_le3 : edgeCharge (M_pop x₀) e ≤ 3 := by
        rw [edgeCharge_image_cycleSpaceMapLe_eq_of_mem (P x₀).poppySubgraph_le _ e he_pop0]
        exact hB_pop_all x₀ ⟨e.1, he_pop0⟩
      omega
  obtain ⟨B, _, hKB⟩ := exists_isKBasis_subset hM_span hM_charge
  exact basisNumber_le_iff_exists_isKBasis.mpr ⟨B, hKB⟩

private lemma exists_isBlock_of_isCycle_local [Finite V] {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) :
    ∃ B : Set V, G.IsBlock B ∧ ∀ x ∈ p.support, x ∈ B := by
  cases p with
  | nil => exact (hp.not_nil SimpleGraph.Walk.Nil.nil).elim
  | @cons _ w _ h q =>
    have hq : q.IsPath := SimpleGraph.Walk.IsPath.mk' hp.support_nodup
    have hconn_pair : (G.induce ({u, w} : Set V)).Connected := G.induce_pair_connected_of_adj h
    have hcut_pair : ∀ v, ¬ (G.induce ({u, w} : Set V)).IsCutVertex v :=
      G.not_isCutVertex_induce_pair u w
    have hconn_union : (G.induce (({u, w} : Set V) ∪ {y | y ∈ q.support})).Connected :=
      G.induce_union_connected hconn_pair.preconnected q.connected_induce_support.preconnected
        ⟨w, Or.inr rfl, q.start_mem_support⟩
    have hcut_union : ∀ v, ¬ (G.induce (({u, w} : Set V) ∪ {y | y ∈ q.support})).IsCutVertex v :=
      hq.not_isCutVertex_induce_union_support hconn_pair hcut_pair (Or.inr rfl) (Or.inl rfl)
    obtain ⟨B, hB, hsub⟩ := G.exists_isBlock_superset hconn_union hcut_union
    refine ⟨B, hB, fun x hx ↦ hsub ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxq
    exacts [Or.inl (Or.inl rfl), Or.inr hxq]

private lemma surroundingCycle_subset_block_of_crossed_edge [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    {B : Set V} (hB : G.IsBlock B) {a b : V} (haB : a ∈ B) (hbB : b ∈ B) (hx_ab : s(a, b) ∈ x.1) :
    ∀ v ∈ P.surroundingCycle, v ∈ B := by
  have hab : G.Adj a b := IsCrossedEdge.mem_edgeSet
    (let ⟨e', hx_eq⟩ := Sym2.mem_iff_exists.mp hx_ab; ⟨e', hx_eq ▸ x.2⟩)
  have hmem_x' : s(a, b) ∈ s(s(P.u 0, P.u 2), s(P.u 1, P.u 3)) := P.crossing_eq ▸ hx_ab
  have hab_C : a ∈ P.surroundingCycle ∧ b ∈ P.surroundingCycle := by
    rcases Sym2.mem_iff.mp hmem_x' with h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ P.u_mem_surroundingCycle 0, h2 ▸ P.u_mem_surroundingCycle 2⟩
    · exact ⟨h1 ▸ P.u_mem_surroundingCycle 2, h2 ▸ P.u_mem_surroundingCycle 0⟩
    · exact ⟨h1 ▸ P.u_mem_surroundingCycle 1, h2 ▸ P.u_mem_surroundingCycle 3⟩
    · exact ⟨h1 ▸ P.u_mem_surroundingCycle 3, h2 ▸ P.u_mem_surroundingCycle 1⟩
  obtain ⟨P₁, P₂, hP₁_path, hP₂_path, _, hcovV, _, _⟩ :=
    P.isSimpleCycle_surroundingCycle.split_at hab_C.1 hab_C.2 hab.ne
  have hpath_in_B : ∀ (p : (skeleton G ν γ).Walk a b), p.IsPath → ∀ v ∈ p.support, v ∈ B := by
    intro p hp v hv
    have hpG : (p.reverse.map (SimpleGraph.Hom.ofLE skeleton_le)).IsPath := hp.reverse.mapLe _
    have hnot_ab : s(a, b) ∉ (p.reverse.map (SimpleGraph.Hom.ofLE skeleton_le)).edges := by
      intro hm
      rw [Walk.edges_map, Walk.edges_reverse] at hm
      obtain ⟨e', he', hEq⟩ := List.mem_map.mp hm
      have he'' : e' ∈ p.edges := List.mem_reverse.mp he'
      have hEq' : e' = s(a, b) := by
        induction e' using Sym2.ind with | _ u v =>
        simpa [SimpleGraph.Hom.ofLE] using hEq
      have hsk_adj : (skeleton G ν γ).Adj a b := p.edges_subset_edgeSet (hEq' ▸ he'')
      obtain ⟨f', hx_eq⟩ := Sym2.mem_iff_exists.mp hx_ab
      exact hsk_adj.2 ⟨f', hx_eq ▸ x.2⟩
    let cyc : G.Walk a a := Walk.cons hab (p.reverse.mapLe skeleton_le)
    have hcyc : cyc.IsCycle := by
      refine Walk.IsCycle.mk (.mk (.mk ?_) (by simp [cyc])) ?_
      · rw [Walk.edges_cons, List.nodup_cons]
        exact ⟨hnot_ab, hpG.edges_nodup⟩
      · simpa [cyc] using hpG.support_nodup
    obtain ⟨C, hC, hsubC⟩ := exists_isBlock_of_isCycle_local cyc hcyc
    have haC : a ∈ C := hsubC a (Walk.start_mem_support cyc)
    have hbC : b ∈ C := hsubC b (List.mem_cons_of_mem _ (Walk.start_mem_support _))
    rw [hB.eq_of_adj_mem hC hab haB hbB haC hbC]
    refine hsubC v (List.mem_cons_of_mem _ ?_)
    change v ∈ (p.reverse.map (SimpleGraph.Hom.ofLE skeleton_le)).support
    rw [Walk.support_map, Walk.support_reverse, List.mem_map]
    exact ⟨v, List.mem_reverse.mpr hv, rfl⟩
  intro v hv
  exact ((hcovV v).mp hv).elim (hpath_in_B P₁ hP₁_path v) (hpath_in_B P₂ hP₂_path v)

private lemma crossing_induce_of_isBlock [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    (P : ∀ x : Crossing G ν γ, CrossingPoppy hD x) {B : Set V} (hB : G.IsBlock B)
    (xB : Crossing (G.induce B) (ν ∘ Subtype.val) (fun _ _ h ↦ γ h)) :
    ∃ x : Crossing G ν γ,
      x.1 = Sym2.map (Sym2.map Subtype.val) xB.1 ∧ ∀ v ∈ (P x).surroundingCycle, v ∈ B := by
  obtain ⟨u₁, v₁, u₂, v₂, h₁, h₂, hxB_eq, hne, z, hz⟩ := xB.2
  have hne' : s(u₁.1, v₁.1) ≠ s(u₂.1, v₂.1) := fun hEq ↦
    hne (Sym2.map.injective Subtype.val_injective (by simpa using hEq))
  have hx_cr : G.EdgePairCrosses ν γ s(s(u₁.1, v₁.1), s(u₂.1, v₂.1)) :=
    ⟨u₁.1, v₁.1, u₂.1, v₂.1, h₁, h₂, rfl, hne', z, hz⟩
  let x : Crossing G ν γ := ⟨s(s(u₁.1, v₁.1), s(u₂.1, v₂.1)), hx_cr⟩
  refine ⟨x, ?_, surroundingCycle_subset_block_of_crossed_edge (P x) hB u₁.2 v₁.2
    (Sym2.mem_mk_left _ _)⟩
  rw [hxB_eq]; rfl

private lemma skirtCycleList_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {u : Fin 4 → V} (skirt : ∀ i : Fin 4, G.Walk (u i) (u (i + 1))) :
    skirtCycleList (fun i ↦ (skirt i).map f) = (skirtCycleList skirt).map f := by
  have hdrop : ∀ {a b : V} (p : G.Walk a b),
      (p.map f).support.dropLast = p.support.dropLast.map f := fun p ↦ by
    induction p with
    | nil => rfl
    | cons _ q ih =>
      rw [Walk.support_map, Walk.support_cons]
      have hne : q.support ≠ [] := Walk.support_ne_nil q
      have hne' : q.support.map f ≠ [] := by simp [hne]
      rw [List.map_cons, List.dropLast_cons_of_ne_nil hne', List.dropLast_cons_of_ne_nil hne,
        List.map_cons, ← Walk.support_map, ih]
  simp only [skirtCycleList_def, hdrop, List.map_append]

private lemma isWalkDirectedForward_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (O₁ : (Graph.ofSimpleGraph G).Orientation)
    (O₂ : (Graph.ofSimpleGraph H).Orientation)
    (hf : ∀ ⦃a b : V⦄ (hab : G.Adj a b),
      IsEdgeDirected O₁ hab ↔ IsEdgeDirected O₂ (f.map_adj hab))
    {u v : V} (p : G.Walk u v) :
    IsWalkDirectedForward O₁ p ↔ IsWalkDirectedForward O₂ (p.map f) := by
  rw [isWalkDirectedForward_iff_darts, isWalkDirectedForward_iff_darts, Walk.darts_map]
  constructor
  · intro h d hd
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
    exact (hf d₀.adj).mp (h d₀ hd₀)
  · intro h d hd
    exact (hf d.adj).mpr (h (f.mapDart d) (List.mem_map_of_mem hd))

private lemma isWalkDirectedBackward_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (O₁ : (Graph.ofSimpleGraph G).Orientation)
    (O₂ : (Graph.ofSimpleGraph H).Orientation)
    (hf : ∀ ⦃a b : V⦄ (hab : G.Adj a b),
      IsEdgeDirected O₁ hab ↔ IsEdgeDirected O₂ (f.map_adj hab))
    {u v : V} (p : G.Walk u v) :
    IsWalkDirectedBackward O₁ p ↔ IsWalkDirectedBackward O₂ (p.map f) := by
  rw [isWalkDirectedBackward_iff_darts, isWalkDirectedBackward_iff_darts, Walk.darts_map]
  constructor
  · intro h d hd
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
    exact (hf d₀.adj.symm).mp (h d₀ hd₀)
  · intro h d hd
    exact (hf d.adj.symm).mpr (h (f.mapDart d) (List.mem_map_of_mem hd))

private lemma walk_transfer_subtype_map {V : Type*} {B : Set V} {G₁ : SimpleGraph B}
    {G₂ : SimpleGraph V} (hG : ∀ ⦃a b : B⦄, G₁.Adj a b ↔ G₂.Adj a.1 b.1) :
    ∀ {u v : V} (p : G₂.Walk u v) (_hp : ∀ z ∈ p.support, z ∈ B) (hu : u ∈ B) (hv : v ∈ B),
      ∃ q : G₁.Walk ⟨u, hu⟩ ⟨v, hv⟩,
        q.map (⟨Subtype.val, fun h ↦ hG.mp h⟩ : G₁ →g G₂) = p
  | _, _, .nil, _, _, _ => ⟨Walk.nil, rfl⟩
  | _, _, .cons (v := w) hab tail, hp, hu, hv => by
    have hw : w ∈ B := hp w (List.mem_cons_of_mem _ tail.start_mem_support)
    obtain ⟨q', hq'⟩ := walk_transfer_subtype_map hG tail
      (fun z hz ↦ hp z (List.mem_cons_of_mem _ hz)) hw hv
    exact ⟨Walk.cons (hG.mpr hab) q', by simp [hq']⟩

private lemma induce_balancedSkirtOrientation_of_isBlock [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    (P : ∀ x : Crossing G ν γ, CrossingPoppy hD x) {O : SkeletonOrientation G ν γ}
    (hBal : IsBalancedSkirtOrientation P O) {B : Set V} (hB : G.IsBlock B) :
    ∃ (P_B : ∀ xB : Crossing (G.induce B) (ν ∘ Subtype.val) (fun _ _ h ↦ γ h),
        CrossingPoppy (hD.induce B) xB)
      (O_B : SkeletonOrientation (G.induce B) (ν ∘ Subtype.val) (fun _ _ h ↦ γ h)),
      IsBalancedSkirtOrientation P_B O_B := by
  classical
  let GB := G.induce B; let νB : B → ℂ := ν ∘ Subtype.val
  let γB : ∀ ⦃u v : B⦄, GB.Adj u v → _root_.Path (νB u) (νB v) := fun _ _ h ↦ γ h
  let hD_B : IsOnePlaneDrawing GB νB γB := hD.induce B
  let H := skeleton G ν γ; let HB := skeleton GB νB γB
  have hB_crossing_iff : ∀ {a b : B}, GB.Adj a b →
      (IsCrossedEdge GB νB γB s(a, b) ↔ IsCrossedEdge G ν γ s(a.1, b.1)) := by
    intro a b hab
    refine ⟨?_, ?_⟩
    · rintro ⟨e', c, d, c', d', hcd, hcd', hp, hne, z, hz⟩
      exact ⟨Sym2.map Subtype.val e', c.1, d.1, c'.1, d'.1, hcd, hcd', by
        simpa using congrArg (Sym2.map (Sym2.map Subtype.val)) hp,
        fun hEq ↦ hne (Sym2.map.injective Subtype.val_injective hEq), z, hz⟩
    · intro hcr
      obtain ⟨e', hx_eq⟩ := hcr
      let x : Crossing G ν γ := ⟨s(s(a.1, b.1), e'), hx_eq⟩
      have hsub_B := surroundingCycle_subset_block_of_crossed_edge (P x) hB a.2 b.2
        (Sym2.mem_mk_left _ _)
      have he'_B : ∀ v ∈ e', v ∈ B := by
        intro v hv
        have hmem_x' : v ∈ crossingEndpoints x.1 := ⟨e', Sym2.mem_mk_right _ _, hv⟩
        rw [(P x).crossing_eq] at hmem_x'
        obtain ⟨f, hf, hvf⟩ := hmem_x'
        rcases Sym2.mem_iff.mp hf with rfl | rfl <;> rcases Sym2.mem_iff.mp hvf with rfl | rfl
        exacts [hsub_B _ ((P x).u_mem_surroundingCycle 0),
          hsub_B _ ((P x).u_mem_surroundingCycle 2),
          hsub_B _ ((P x).u_mem_surroundingCycle 1),
          hsub_B _ ((P x).u_mem_surroundingCycle 3)]
      have he'_set : e' ∈ G.edgeSet :=
        IsCrossedEdge.mem_edgeSet ⟨s(a.1, b.1), by rwa [Sym2.eq_swap]⟩
      obtain ⟨u', v', u₁', v₁', h1, h2, hp, hne, z, hz⟩ := hx_eq
      induction e' using Sym2.ind with | _ c d =>
      have hcB : c ∈ B := he'_B c (Sym2.mem_mk_left _ _)
      have hdB : d ∈ B := he'_B d (Sym2.mem_mk_right _ _)
      have hcdB : GB.Adj ⟨c, hcB⟩ ⟨d, hdB⟩ := he'_set
      have hneB : s(a, b) ≠ s(⟨c, hcB⟩, ⟨d, hdB⟩) := fun hEq ↦ by
        rcases Sym2.eq_iff.mp hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · have h_eq : s(u', v') = s(u₁', v₁') := by
            rw [← h₁, ← h₂]; exact congrArg (Sym2.map Subtype.val) hEq
          exact hne h_eq
        · have h_eq : s(u₁', v₁') = s(u', v') := by
            rw [← h₁, ← h₂]; exact congrArg (Sym2.map Subtype.val) hEq
          exact hne h_eq.symm
      refine ⟨s(⟨c, hcB⟩, ⟨d, hdB⟩), a, b, ⟨c, hcB⟩, ⟨d, hdB⟩, hab, hcdB, rfl, hneB, z, ?_⟩
      rcases Sym2.eq_iff.mp hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rwa [hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h1 hab h₁.symm,
          hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h2 hcdB h₂.symm] at hz
      · rw [inter_comm] at hz
        rwa [hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h2 hab h₁.symm,
          hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h1 hcdB h₂.symm] at hz
  have hsk_adj_iff : ∀ ⦃a b : B⦄, HB.Adj a b ↔ H.Adj a.1 b.1 := fun {a b} ↦
    ⟨fun h ↦ ⟨h.1, (hB_crossing_iff h.1).not.mp h.2⟩,
      fun h ↦ ⟨h.1, (hB_crossing_iff h.1).not.mpr h.2⟩⟩
  let φ_sk : HB →g H := ⟨Subtype.val, fun h ↦ hsk_adj_iff.mp h⟩
  have hwalk_pack : ∀ (xB : Crossing GB νB γB),
      let x := (crossing_induce_of_isBlock P hB xB).choose
      have hsub := (crossing_induce_of_isBlock P hB xB).choose_spec.2
      ∃ (P_xB : CrossingPoppy hD_B xB)
        (hu : ∀ i : Fin 4, P_xB.u i = ⟨(P x).u i, hsub _ ((P x).u_mem_surroundingCycle i)⟩),
        crossingPoint hD_B xB = crossingPoint hD x ∧
        P_xB.surroundingCycle.map Subtype.val = (P x).surroundingCycle ∧
        (∀ i : Fin 4, ((P_xB.skirt i).map φ_sk).copy
          (congrArg Subtype.val (hu i)) (congrArg Subtype.val (hu (i + 1))) = (P x).skirt i) := by
    intro xB
    let x := (crossing_induce_of_isBlock P hB xB).choose
    have hx_spec := (crossing_induce_of_isBlock P hB xB).choose_spec
    have hx_eq_map : x.1 = Sym2.map (Sym2.map Subtype.val) xB.1 := hx_spec.1
    have hsub_B := hx_spec.2
    have hcp_eq : crossingPoint hD_B xB = crossingPoint hD x := by
      obtain ⟨u₁, v₁, u₂, v₂, h₁, h₂, hxB_eq, _, _⟩ := xB.2
      have hx_eqG : x.1 = s(s(u₁.1, v₁.1), s(u₂.1, v₂.1)) := by
        rw [hx_eq_map, hxB_eq]; rfl
      have hmG := crossingPoint_mem_inter hD x h₁ h₂ hx_eqG
      exact ((hD_B.existsUnique_crossingPoint xB.2).choose_spec.2 (crossingPoint hD x)
        fun a b c d hab hcd heq ↦ by
          rcases Sym2.eq_iff.mp (hxB_eq.symm.trans heq) with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · change crossingPoint hD x ∈
              (γ hab '' Ioo (0 : I) 1) ∩ (γ hcd '' Ioo (0 : I) 1)
            rwa [← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h₁ hab
                (congrArg (Sym2.map Subtype.val) h3),
              ← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h₂ hcd
                (congrArg (Sym2.map Subtype.val) h4)]
          · change crossingPoint hD x ∈
              (γ hab '' Ioo (0 : I) 1) ∩ (γ hcd '' Ioo (0 : I) 1)
            rw [← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h₁ hcd
                (congrArg (Sym2.map Subtype.val) h3),
              ← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h₂ hab
                (congrArg (Sym2.map Subtype.val) h4), inter_comm]
            exact hmG).symm
    have hPx_in_B : ∀ i : Fin 4, (P x).u i ∈ B := fun i ↦
      hsub_B _ ((P x).u_mem_surroundingCycle i)
    let uB : Fin 4 → B := fun i ↦ ⟨(P x).u i, hPx_in_B i⟩
    have huB_inj : Injective uB := fun i j h ↦ (P x).u_inj (congrArg Subtype.val h)
    have hxB_eq_u : xB.1 = s(s(uB 0, uB 2), s(uB 1, uB 3)) := by
      apply Sym2.map.injective (Sym2.map.injective Subtype.val_injective)
      rw [← hx_eq_map, (P x).crossing_eq]; rfl
    have hwalk_B : ∀ i : Fin 4,
        ∀ z ∈ ((P x).skirt i).support, z ∈ B := fun i z hz ↦
      hsub_B z (((P x).mem_surroundingCycle_iff z).mpr ⟨i, hz⟩)
    choose skirtB hskirtB_map using fun i : Fin 4 ↦
      walk_transfer_subtype_map hsk_adj_iff ((P x).skirt i) (hwalk_B i)
        (hPx_in_B i) (hPx_in_B (i + 1))
    have hsurr_map : (skirtCycleList skirtB).map Subtype.val = (P x).surroundingCycle := by
      have h1 := skirtCycleList_map φ_sk skirtB
      have h2 : skirtCycleList (fun i ↦ (skirtB i).map φ_sk) = (P x).surroundingCycle := by
        have hfun : (fun i ↦ (skirtB i).map φ_sk) = (P x).skirt := funext hskirtB_map
        rw [hfun]; rfl
      exact h1.symm.trans h2
    have hΓ_eq : ChenYuPlanar.cycleCurve νB (skeletonArc γB) (skirtCycleList skirtB) =
        ChenYuPlanar.cycleCurve ν (skeletonArc γ) (P x).surroundingCycle := by
      have hlen : (P x).surroundingCycle.length = (skirtCycleList skirtB).length := by
        rw [← hsurr_map, List.length_map]
      ext z; rw [ChenYuPlanar.mem_cycleCurve_iff, ChenYuPlanar.mem_cycleCurve_iff]
      refine ⟨fun ⟨a, b, hab, ⟨k, hk, hEq⟩, hz⟩ ↦ ?_, fun ⟨a, b, hab, ⟨k, hk, hEq⟩, hz⟩ ↦ ?_⟩
      · refine ⟨a.1, b.1, hsk_adj_iff.mp hab, ⟨k, hlen ▸ hk, ?_⟩, hz⟩
        simpa [← hsurr_map, List.getElem_map, hlen] using congrArg (Sym2.map Subtype.val) hEq
      · let aB_v := (skirtCycleList skirtB)[k]'(hlen.symm ▸ hk)
        let bB_v := (skirtCycleList skirtB)[(k + 1) % (skirtCycleList skirtB).length]'(Nat.mod_lt _
          (by rw [← hlen]; exact (P x).isSimpleCycle_surroundingCycle.length_pos))
        have he_sub : s(a, b) = s(aB_v.1, bB_v.1) := by
          simpa [aB_v, bB_v, ← hsurr_map, List.getElem_map, hlen] using hEq
        have hadjB : HB.Adj aB_v bB_v := by
          rcases Sym2.eq_iff.mp he_sub with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hsk_adj_iff.mpr hab, hsk_adj_iff.mpr hab.symm]
        have hz_eq : z ∈ range (skeletonArc γB hadjB) := by
          rcases Sym2.eq_iff.mp he_sub with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hz
          · rwa [← hD_B.isPlanarDrawing_skeleton.range_symm hadjB]
        exact ⟨aB_v, bB_v, hadjB, ⟨k, hlen.symm ▸ hk, rfl⟩, hz_eq⟩
    refine ⟨{
      u := uB, u_inj := huB_inj, adj_02 := (P x).adj_02, adj_13 := (P x).adj_13,
      crossing_eq := hxB_eq_u, skirt := skirtB,
      skirt_isPath := fun i ↦ by
        rw [Walk.isPath_def, ← List.nodup_map_iff Subtype.val_injective]
        change (List.map φ_sk (skirtB i).support).Nodup
        rw [← Walk.support_map]
        exact ((hskirtB_map i).symm ▸ ((P x).skirt_isPath i).support_nodup),
      nodup_surroundingCycle := by
        rw [← List.nodup_map_iff Subtype.val_injective, hsurr_map]
        exact (P x).nodup_surroundingCycle,
      vertex_notMem_region := fun w hw ↦ by
        rw [hΓ_eq, hcp_eq] at hw
        exact (P x).vertex_notMem_region w.1 hw,
      edge_disjoint_region := fun a b hab hnot_xB ↦ by
        rw [hΓ_eq, hcp_eq]
        refine (P x).edge_disjoint_region hab fun hmem_x ↦ hnot_xB ?_
        rw [hx_eq_map] at hmem_x
        obtain ⟨e', he', hEq⟩ := Sym2.mem_map.mp hmem_x
        have hEq' : Sym2.map Subtype.val e' = Sym2.map Subtype.val s(a, b) := hEq
        exact (Sym2.map.injective Subtype.val_injective hEq') ▸ he' },
      fun _ ↦ rfl, hcp_eq, hsurr_map, fun i ↦ by simpa using hskirtB_map i⟩
  let P_B : ∀ xB : Crossing GB νB γB, CrossingPoppy hD_B xB := fun xB ↦ (hwalk_pack xB).choose
  let chooseHeadB : Sym2 B → B := fun eB ↦
    if heB : eB ∈ HB.edgeSet then
      let a := (Quot.out eB).1; let b := (Quot.out eB).2
      have hab_eq : s(a, b) = eB := Sym2.mk_fst_out_snd_out eB
      have hab : HB.Adj a b := by rw [← SimpleGraph.mem_edgeSet, hab_eq]; exact heB
      if IsEdgeDirected O (hsk_adj_iff.mp hab) then b else a
    else (Quot.out eB).1
  have hHeadB_mem : ∀ eB ∈ HB.edgeSet, chooseHeadB eB ∈ eB := fun eB heB ↦ by
    let a := (Quot.out eB).1; let b := (Quot.out eB).2
    have ha : a ∈ eB := Sym2.mk_fst_out_snd_out eB ▸ Sym2.mem_mk_left a b
    have hb : b ∈ eB := Sym2.mk_fst_out_snd_out eB ▸ Sym2.mem_mk_right a b
    dsimp only [chooseHeadB]; rw [dite_eq_left heB]
    split_ifs <;> assumption
  let O_B : SkeletonOrientation GB νB γB := orientationOfSym2Head chooseHeadB hHeadB_mem
  have hO_compat : ∀ ⦃a b : B⦄ (hab : HB.Adj a b),
      IsEdgeDirected O_B hab ↔ IsEdgeDirected O (hsk_adj_iff.mp hab) := fun a b hab ↦ by
    rw [isEdgeDirected_orientationOfSym2Head_iff]
    let p := (Quot.out s(a, b)).1; let q := (Quot.out s(a, b)).2
    have hpq_eq : s(p, q) = s(a, b) := Sym2.mk_fst_out_snd_out s(a, b)
    have hab_mem : s(a, b) ∈ HB.edgeSet := hab
    dsimp only [chooseHeadB]; rw [dite_eq_left hab_mem]
    have hcast_O : ∀ {u v u' v' : V} (hu : u = u') (hv : v = v')
        (huv : H.Adj u v) (huv' : H.Adj u' v'),
        IsEdgeDirected O huv' ↔ IsEdgeDirected O huv := fun hu hv _ _ ↦ by
      subst hu; subst hv; rfl
    have hpq : HB.Adj p q := by rw [← SimpleGraph.mem_edgeSet, hpq_eq]; exact hab_mem
    rcases Sym2.eq_iff.mp hpq_eq with ⟨hpa, hqb⟩ | ⟨hpb, hqa⟩
    · have hdir_eq : IsEdgeDirected O (hsk_adj_iff.mp hpq) ↔
          IsEdgeDirected O (hsk_adj_iff.mp hab) :=
        (hcast_O (congrArg Subtype.val hpa) (congrArg Subtype.val hqb) _ _).symm
      split_ifs with hd
      · refine ⟨fun _ ↦ hdir_eq.mp hd, fun _ ↦ hqb⟩
      · refine ⟨fun h ↦ (hab.ne (hpa.symm.trans h)).elim, fun h ↦ (hd (hdir_eq.mpr h)).elim⟩
    · have hdir_eq : IsEdgeDirected O (hsk_adj_iff.mp hpq) ↔
          IsEdgeDirected O (hsk_adj_iff.mp hab).symm :=
        (hcast_O (congrArg Subtype.val hpb) (congrArg Subtype.val hqa) _ _).symm
      split_ifs with hd
      · refine ⟨fun h ↦ (hab.ne (hqa.symm.trans h)).elim, fun h ↦ ?_⟩
        exact (not_isEdgeDirected_and_symm O (hsk_adj_iff.mp hab) ⟨h, hdir_eq.mp hd⟩).elim
      · refine ⟨fun _ ↦ ?_, fun _ ↦ hpb⟩
        exact (isEdgeDirected_or_symm O (hsk_adj_iff.mp hab)).resolve_right
          fun hsym ↦ hd (hdir_eq.mpr hsym)
  have hcw_iff : ∀ (xB : Crossing GB νB γB) (i : Fin 4),
      let x := (crossing_induce_of_isBlock P hB xB).choose
      (P_B xB).IsCoherentlyOrientedSkirt O_B i ∧
        ((P_B xB).IsClockwiseSkirt O_B i ↔ (P x).IsClockwiseSkirt O i) := by
    intro xB i
    obtain ⟨hu_eq, hcp_eq, hsurr_map, hskirtB_map⟩ := (hwalk_pack xB).choose_spec
    let x := (crossing_induce_of_isBlock P hB xB).choose
    have hdarts_eq : ((P_B xB).skirt i).darts.map φ_sk.mapDart = ((P x).skirt i).darts := by
      rw [← Walk.darts_map, ← Walk.darts_copy (((P_B xB).skirt i).map φ_sk)
        (congrArg Subtype.val (hu_eq i)) (congrArg Subtype.val (hu_eq (i + 1))), hskirtB_map i]
    have hfwd_iff : IsWalkDirectedForward O_B ((P_B xB).skirt i) ↔
        IsWalkDirectedForward O ((P x).skirt i) := by
      have h1 := isWalkDirectedForward_map φ_sk O_B O (fun _ _ h ↦ hO_compat h) ((P_B xB).skirt i)
      rw [h1, isWalkDirectedForward_iff_darts, isWalkDirectedForward_iff_darts,
        Walk.darts_map, hdarts_eq]
    have hbwd_iff : IsWalkDirectedBackward O_B ((P_B xB).skirt i) ↔
        IsWalkDirectedBackward O ((P x).skirt i) := by
      have h1 := isWalkDirectedBackward_map φ_sk O_B O (fun _ _ h ↦ hO_compat h) ((P_B xB).skirt i)
      rw [h1, isWalkDirectedBackward_iff_darts, isWalkDirectedBackward_iff_darts,
        Walk.darts_map, hdarts_eq]
    have hcohB : (P_B xB).IsCoherentlyOrientedSkirt O_B i := by
      rw [CrossingPoppy.isCoherentlyOrientedSkirt_def, hfwd_iff, hbwd_iff]
      have h := hBal.1 x i
      rwa [CrossingPoppy.isCoherentlyOrientedSkirt_def] at h
    refine ⟨hcohB, ?_⟩
    have hneB : ((P_B xB).skirt i).darts ≠ [] := fun hnil ↦ by
      have hlen : ((P_B xB).skirt i).darts.length = 0 := by rw [hnil]; rfl
      rw [Walk.length_darts] at hlen; have := (P_B xB).one_le_length_skirt i; omega
    let dB := ((P_B xB).skirt i).darts.head hneB
    have hdB : dB ∈ ((P_B xB).skirt i).darts := List.head_mem hneB
    have heB : s(dB.fst, dB.snd) ∈ ChenYuPlanar.cycleEdgeSet (P_B xB).surroundingCycle :=
      ((P_B xB).mem_cycleEdgeSet_surroundingCycle_iff _).mpr
        ⟨i, Walk.edges_eq_map_darts _ ▸ List.mem_map_of_mem hdB⟩
    let d : H.Dart := φ_sk.mapDart dB
    have hdG : d ∈ ((P x).skirt i).darts := hdarts_eq ▸ List.mem_map_of_mem hdB
    have heG : s(d.fst, d.snd) ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle :=
      ((P x).mem_cycleEdgeSet_surroundingCycle_iff _).mpr
        ⟨i, Walk.edges_eq_map_darts _ ▸ List.mem_map_of_mem hdG⟩
    have hw_eq : (P_B xB).edgeSphericalWinding dB.adj heB =
        (P x).edgeSphericalWinding d.adj heG :=
      CrossingPoppy.edgeSphericalWinding_congr_of_pullback (P_B xB) (P x)
        Subtype.val_injective (fun _ ↦ rfl) (fun _ _ h ↦ hsk_adj_iff.mp h)
        (fun _ _ _ ↦ rfl) hcp_eq hsurr_map dB.adj heB heG
    rw [(P_B xB).isClockwiseSkirt_iff_dart hcohB hdB heB,
      (P x).isClockwiseSkirt_iff_dart (hBal.1 x i) hdG heG,
      hw_eq, hO_compat dB.adj, hO_compat dB.adj.symm]
    rfl
  refine ⟨P_B, O_B, fun xB i ↦ (hcw_iff xB i).1, fun xB _ ↦ ?_⟩
  let x := (crossing_induce_of_isBlock P hB xB).choose
  have hfilt : (Finset.univ.filter ((P_B xB).IsClockwiseSkirt O_B)) =
      Finset.univ.filter ((P x).IsClockwiseSkirt O) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hcw_iff xB i).2
  rw [hfilt]; exact hBal.2 x

/-- Every finite poppy `1`-plane drawing admitting a balanced skirt orientation has
`basisNumber G ≤ 3` (with no connectivity assumption on `G`, reduced to `2`-connected blocks via
block decomposition). -/
theorem IsPoppyOnePlaneDrawing.basisNumber_le_three_of_balancedSkirtOrientation [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} (P : ∀ x : Crossing G ν γ, CrossingPoppy hD x)
    {O : SkeletonOrientation G ν γ} (hBal : IsBalancedSkirtOrientation P O) :
    basisNumber G ≤ 3 := by
  classical
  cases nonempty_fintype V
  let blocks : Finset (Finset V) :=
    Finset.univ.filter fun B : Finset V ↦ G.IsBlock (B : Set V)
  rw [basisNumber_eq_sup_isBlock_finset G blocks fun B ↦ by
    simp [blocks]]
  refine Finset.sup_le fun B hB_mem ↦ ?_
  have hB : G.IsBlock (B : Set V) := (Finset.mem_filter.mp hB_mem).2
  by_cases h3 : 3 ≤ Nat.card (B : Set V)
  · have h2B : (G.induce (B : Set V)).IsVertexConnected 2 :=
      hB.isVertexConnected_two (by rw [Set.encard_coe_eq_coe_finsetCard]; simpa using h3)
    obtain ⟨P_B, O_B, hBal_B⟩ := induce_balancedSkirtOrientation_of_isBlock P hBal hB
    open IsPoppyOnePlaneDrawing in
    exact basisNumber_le_three_of_balancedSkirtOrientation_of_isVertexConnected_two P_B hBal_B h2B
  · have hacyc : (G.induce (B : Set V)).IsAcyclic :=
      SimpleGraph.IsAcyclic.of_card_le_two (by
        rw [ENat.card_eq_coe_natCard]
        exact_mod_cast (by omega : Nat.card (B : Set V) ≤ 2))
    rw [basisNumber_eq_zero_iff_isAcyclic.mpr hacyc]
    exact Nat.zero_le 3

end PoppyThreeBasis

/-! ### 3. Theorem 4.11 (`\label{thm:localmax}`) and Corollary 4.12 (`\label{optimal}`) -/

section FullCrossingAndOptimal

variable {V : Type*}

/-- Every finite `2`-vertex-connected full-crossing `1`-plane drawing has `basisNumber G ≤ 3`. -/
theorem IsFullCrossingOnePlaneDrawing.basisNumber_le_three_of_isVertexConnected_two [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hFull : IsFullCrossingOnePlaneDrawing G ν γ) (h2 : G.IsVertexConnected 2) :
    basisNumber G ≤ 3 := by
  classical
  obtain ⟨hD, hFx⟩ := hFull
  choose P hP_len using hFx
  obtain ⟨O, hBal⟩ := exists_balancedSkirtOrientation_fullCrossing P hP_len
  open IsPoppyOnePlaneDrawing in
  exact basisNumber_le_three_of_balancedSkirtOrientation_of_isVertexConnected_two P hBal h2

/-- Every finite full-crossing `1`-plane drawing has `basisNumber G ≤ 3`. -/
theorem IsFullCrossingOnePlaneDrawing.basisNumber_le_three [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hFull : IsFullCrossingOnePlaneDrawing G ν γ) :
    basisNumber G ≤ 3 := by
  classical
  obtain ⟨hD, hFx⟩ := hFull
  choose P hP_len using hFx
  obtain ⟨O, hBal⟩ := exists_balancedSkirtOrientation_fullCrossing P hP_len
  exact IsPoppyOnePlaneDrawing.basisNumber_le_three_of_balancedSkirtOrientation P hBal

/-- Every finite `2`-vertex-connected full-crossing `1`-planar graph has `basisNumber G ≤ 3`. -/
theorem IsFullCrossingOnePlanar.basisNumber_le_three_of_isVertexConnected_two [Finite V]
    {G : SimpleGraph V} (hFull : IsFullCrossingOnePlanar G) (h2 : G.IsVertexConnected 2) :
    basisNumber G ≤ 3 := by
  obtain ⟨_, _, hD⟩ := hFull
  exact hD.basisNumber_le_three_of_isVertexConnected_two h2

/-- Every finite full-crossing `1`-planar graph has `basisNumber G ≤ 3`. -/
theorem IsFullCrossingOnePlanar.basisNumber_le_three [Finite V] {G : SimpleGraph V}
    (hFull : IsFullCrossingOnePlanar G) : basisNumber G ≤ 3 := by
  obtain ⟨_, _, hD⟩ := hFull
  exact hD.basisNumber_le_three

/-- Every finite optimal `1`-planar graph has `basisNumber G ≤ 3`. -/
theorem IsOptimalOnePlanar.basisNumber_le_three [Finite V] {G : SimpleGraph V}
    (hOpt : IsOptimalOnePlanar G) : basisNumber G ≤ 3 :=
  hOpt.isFullCrossingOnePlanar.basisNumber_le_three_of_isVertexConnected_two
    hOpt.isVertexConnected_two

end FullCrossingAndOptimal

/-! ### 4. Definition 4.17 and Theorem 4.18 (`\label{inc_cross_cell}`): Near-Independent Skirts -/

section NearIndependentSkirts

variable {V : Type*}

/-- A poppy `1`-plane drawing `(hD, P)` has **near-independent skirt walks** (generalizing
NIC-planarity) if for every pair of distinct crossings `x ≠ y` and every pair `i, j : Fin 4`, the
skirt walks `(P x).skirt i` and `(P y).skirt j` share at most one vertex
(`u, v ∈ support → u = v`). -/
def HasNearIndependentSkirtWalks {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    (P : ∀ x : Crossing G ν γ, CrossingPoppy hD x) : Prop :=
  ∀ ⦃x y : Crossing G ν γ⦄, x ≠ y → ∀ (i j : Fin 4) ⦃u v : V⦄,
    u ∈ ((P x).skirt i).support → u ∈ ((P y).skirt j).support →
    v ∈ ((P x).skirt i).support → v ∈ ((P y).skirt j).support → u = v

/-- Definitional expansion of `HasNearIndependentSkirtWalks`. -/
theorem hasNearIndependentSkirtWalks_def {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    (P : ∀ x : Crossing G ν γ, CrossingPoppy hD x) :
    HasNearIndependentSkirtWalks P ↔
      (∀ ⦃x y : Crossing G ν γ⦄, x ≠ y → ∀ (i j : Fin 4) ⦃u v : V⦄,
        u ∈ ((P x).skirt i).support → u ∈ ((P y).skirt j).support →
        v ∈ ((P x).skirt i).support → v ∈ ((P y).skirt j).support → u = v) := Iff.rfl

private lemma edge_disjoint_skirts_of_nearIndependent {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {P : ∀ x : Crossing G ν γ, CrossingPoppy hD x} (hNIS : HasNearIndependentSkirtWalks P)
    {x y : Crossing G ν γ} {i j : Fin 4} {e : Sym2 V}
    (hei : e ∈ ((P x).skirt i).edges) (hej : e ∈ ((P y).skirt j).edges) :
    x = y ∧ i = j := by
  have hxy : x = y := by
    by_contra hne
    induction e using Sym2.ind with | _ u v =>
    have hadj : (skeleton G ν γ).Adj u v := ((P x).skirt i).edges_subset_edgeSet hei
    exact hadj.ne (hNIS hne i j
      (((P x).skirt i).fst_mem_support_of_mem_edges hei)
      (((P y).skirt j).fst_mem_support_of_mem_edges hej)
      (((P x).skirt i).snd_mem_support_of_mem_edges hei)
      (((P y).skirt j).snd_mem_support_of_mem_edges hej))
  subst hxy
  refine ⟨rfl, ?_⟩
  by_contra hij
  exact (P x).disjoint_edges_skirt hij hei hej

/-- Under `HasNearIndependentSkirtWalks P`, every edge appears on at most one `(x, i)` skirt walk,
so `P` admits a balanced skirt orientation by orienting `(P x).skirt 0, 1` clockwise and
`(P x).skirt 2, 3` counter-clockwise independently at each crossing `x`. -/
theorem exists_balancedSkirtOrientation_of_nearIndependentSkirtWalks {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    (P : ∀ x : Crossing G ν γ, CrossingPoppy hD x)
    (hNIS : HasNearIndependentSkirtWalks P) :
    ∃ O : SkeletonOrientation G ν γ, IsBalancedSkirtOrientation P O := by
  classical
  let H := skeleton G ν γ
  let senseFor : Fin 4 → ℤ := fun i ↦ if i.val < 2 then -1 else 1
  let chooseHead : Sym2 V → V := fun e ↦
    let a := (Quot.out e).1; let b := (Quot.out e).2
    if he : e ∈ H.edgeSet then
      have hab_eq : s(a, b) = e := Sym2.mk_fst_out_snd_out e
      have hab : H.Adj a b := by rw [← SimpleGraph.mem_edgeSet, hab_eq]; exact he
      if hex : ∃ (x : Crossing G ν γ) (i : Fin 4), e ∈ ((P x).skirt i).edges then
        let x := hex.choose; let i := hex.choose_spec.choose
        have heC : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle :=
          hab_eq ▸ ((P x).mem_cycleEdgeSet_surroundingCycle_iff e).mpr
            ⟨i, hex.choose_spec.choose_spec⟩
        if 0 < senseFor i * (P x).edgeSphericalWinding hab heC then b else a
      else b
    else a
  have hHead_mem : ∀ e ∈ H.edgeSet, chooseHead e ∈ e := fun e he ↦ by
    let a := (Quot.out e).1; let b := (Quot.out e).2
    have ha : a ∈ e := Sym2.mk_fst_out_snd_out e ▸ Sym2.mem_mk_left a b
    have hb : b ∈ e := Sym2.mk_fst_out_snd_out e ▸ Sym2.mem_mk_right a b
    dsimp only [chooseHead]; rw [dite_eq_left he]
    split_ifs <;> assumption
  let O : SkeletonOrientation G ν γ := orientationOfSym2Head chooseHead hHead_mem
  have hwind_eq : ∀ {x : Crossing G ν γ} {a b u v : V} (hab : H.Adj a b) (huv : H.Adj u v)
      (heab : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle)
      (heuv : s(u, v) ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle),
      a = u → b = v → (P x).edgeSphericalWinding hab heab = (P x).edgeSphericalWinding huv heuv :=
    fun _ _ _ _ h1 h2 ↦ by subst h1; subst h2; rfl
  have hwind_swap : ∀ {x : Crossing G ν γ} {a b u v : V} (hab : H.Adj a b) (huv : H.Adj u v)
      (heab : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle)
      (heuv : s(u, v) ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle),
      a = v → b = u →
        (P x).edgeSphericalWinding hab heab = -(P x).edgeSphericalWinding huv heuv := by
    intro x a b u v hab huv heab heuv h1 h2
    subst h1; subst h2; exact (P x).edgeSphericalWinding_symm huv heuv
  have hdart_sense : ∀ (x : Crossing G ν γ) (i : Fin 4) (d : H.Dart)
      (hd : d ∈ ((P x).skirt i).darts),
      IsEdgeDirected O d.adj ↔
        0 < senseFor i * (P x).edgeSphericalWinding d.adj
          (((P x).mem_cycleEdgeSet_surroundingCycle_iff _).mpr
            ⟨i, Walk.edges_eq_map_darts _ ▸ List.mem_map_of_mem hd⟩) := by
    intro x i d hd
    have he_sk : s(d.fst, d.snd) ∈ ((P x).skirt i).edges :=
      Walk.edges_eq_map_darts _ ▸ List.mem_map_of_mem hd
    have he_H : s(d.fst, d.snd) ∈ H.edgeSet := d.adj
    let e := s(d.fst, d.snd)
    let a := (Quot.out e).1; let b := (Quot.out e).2
    have hab_eq : s(a, b) = e := Sym2.mk_fst_out_snd_out e
    have hab : H.Adj a b := by rw [← SimpleGraph.mem_edgeSet, hab_eq]; exact he_H
    have hex : ∃ (y : Crossing G ν γ) (j : Fin 4), e ∈ ((P y).skirt j).edges := ⟨x, i, he_sk⟩
    have hx_eq : hex.choose = x := (edge_disjoint_skirts_of_nearIndependent hNIS
      hex.choose_spec.choose_spec he_sk).1
    have hi_eq : hex.choose_spec.choose = i := (edge_disjoint_skirts_of_nearIndependent hNIS
      hex.choose_spec.choose_spec he_sk).2
    have hch_eq : chooseHead e =
        if 0 < senseFor i * (P x).edgeSphericalWinding hab
            (hab_eq ▸ ((P x).mem_cycleEdgeSet_surroundingCycle_iff e).mpr ⟨i, he_sk⟩) then
          b else a := by
      dsimp only [chooseHead]; rw [dite_eq_left he_H, dite_eq_left hex]
      have hcond : ∀ (y : Crossing G ν γ) (j : Fin 4)
          (hyC : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet (P y).surroundingCycle)
          (hxC : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle),
          y = x → j = i →
            (if 0 < senseFor j * (P y).edgeSphericalWinding hab hyC then b else a) =
              (if 0 < senseFor i * (P x).edgeSphericalWinding hab hxC then b else a) :=
        fun _ _ _ _ hy hj ↦ by subst hy; subst hj; rfl
      exact hcond _ _ _ _ hx_eq hi_eq
    rw [isEdgeDirected_orientationOfSym2Head_iff]
    change chooseHead e = d.snd ↔ _
    rw [hch_eq]
    have heC_d : s(d.fst, d.snd) ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle :=
      ((P x).mem_cycleEdgeSet_surroundingCycle_iff _).mpr ⟨i, he_sk⟩
    have heC_ab : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle :=
      hab_eq ▸ heC_d
    have hnz : senseFor i * (P x).edgeSphericalWinding d.adj heC_d ≠ 0 := by
      have hw := (P x).edgeSphericalWinding_ne_zero d.adj heC_d
      have hs : senseFor i = -1 ∨ senseFor i = 1 := by
        dsimp only [senseFor]; split_ifs <;> simp
      rcases hs with h | h <;> rw [h] <;> omega
    rcases Sym2.eq_iff.mp hab_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hwind_eq hab d.adj heC_ab heC_d h1 h2]
      split_ifs with hpos
      · exact ⟨fun _ ↦ hpos, fun _ ↦ h2⟩
      · exact ⟨fun hba ↦ (d.adj.ne (h1.symm.trans hba)).elim, fun h ↦ (hpos h).elim⟩
    · rw [hwind_swap hab d.adj heC_ab heC_d h1 h2, mul_neg]
      split_ifs with hpos
      · exact ⟨fun hba ↦ (d.adj.ne (h2.symm.trans hba)).elim, fun h ↦ by omega⟩
      · exact ⟨fun _ ↦ by omega, fun _ ↦ h1⟩
  have hcoh : ∀ (x : Crossing G ν γ) (i : Fin 4), (P x).IsCoherentlyOrientedSkirt O i := by
    intro x i
    rw [CrossingPoppy.isCoherentlyOrientedSkirt_def,
      isWalkDirectedForward_iff_darts, isWalkDirectedBackward_iff_darts]
    have hsi : 0 < senseFor i * (P x).skirtSphericalWinding i ∨
        senseFor i * (P x).skirtSphericalWinding i < 0 := by
      have hw := (P x).skirtSphericalWinding_ne_zero i
      have hs : senseFor i = -1 ∨ senseFor i = 1 := by
        dsimp only [senseFor]; split_ifs <;> simp
      rcases hs with h | h <;> rw [h] <;> omega
    rcases hsi with hpos | hneg
    · left; intro d hd
      have heC : s(d.fst, d.snd) ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle :=
        ((P x).mem_cycleEdgeSet_surroundingCycle_iff _).mpr
          ⟨i, Walk.edges_eq_map_darts _ ▸ List.mem_map_of_mem hd⟩
      rw [hdart_sense x i d hd, ← (P x).skirtSphericalWinding_eq_edgeSphericalWinding hd heC]
      exact hpos
    · right; intro d hd
      have heC : s(d.fst, d.snd) ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle :=
        ((P x).mem_cycleEdgeSet_surroundingCycle_iff _).mpr
          ⟨i, Walk.edges_eq_map_darts _ ▸ List.mem_map_of_mem hd⟩
      by_contra hnot
      have hdir : IsEdgeDirected O d.adj := (isEdgeDirected_or_symm O d.adj).resolve_right hnot
      rw [hdart_sense x i d hd,
        ← (P x).skirtSphericalWinding_eq_edgeSphericalWinding hd heC] at hdir
      omega
  have hcw_iff : ∀ (x : Crossing G ν γ) (i : Fin 4),
      (P x).IsClockwiseSkirt O i ↔ i.val < 2 := by
    intro x i
    have hne : ((P x).skirt i).darts ≠ [] := fun hnil ↦ by
      have hlen : ((P x).skirt i).darts.length = 0 := by rw [hnil]; rfl
      rw [Walk.length_darts] at hlen; have := (P x).one_le_length_skirt i; omega
    let d := ((P x).skirt i).darts.head hne
    have hd : d ∈ ((P x).skirt i).darts := List.head_mem hne
    have heC : s(d.fst, d.snd) ∈ ChenYuPlanar.cycleEdgeSet (P x).surroundingCycle :=
      ((P x).mem_cycleEdgeSet_surroundingCycle_iff _).mpr
        ⟨i, Walk.edges_eq_map_darts _ ▸ List.mem_map_of_mem hd⟩
    rw [(P x).isClockwiseSkirt_iff_dart (hcoh x i) hd heC]
    have hdir_iff := hdart_sense x i d hd
    have hnot_both := not_isEdgeDirected_and_symm O d.adj
    have h_or := isEdgeDirected_or_symm O d.adj
    dsimp only [senseFor] at hdir_iff
    by_cases hi2 : i.val < 2
    · rw [ite_eq_left hi2, neg_one_mul] at hdir_iff
      simp only [hi2, iff_true]
      rcases lt_or_gt_of_ne ((P x).edgeSphericalWinding_ne_zero d.adj heC) with hneg | hpos
      · left; exact ⟨hdir_iff.mpr (by omega), hneg⟩
      · right; refine ⟨h_or.resolve_left fun hf ↦ ?_, hpos⟩
        have := hdir_iff.mp hf; omega
    · rw [ite_eq_right hi2, one_mul] at hdir_iff
      simp only [hi2, iff_false]
      rintro (⟨hf, hneg⟩ | ⟨hb, hpos⟩)
      · have := hdir_iff.mp hf; omega
      · exact hnot_both ⟨hdir_iff.mpr hpos, hb⟩
  refine ⟨O, hcoh, fun x _ ↦ ?_⟩
  have hfilt : Finset.univ.filter ((P x).IsClockwiseSkirt O) = ({0, 1} : Finset (Fin 4)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hcw_iff x i]
    fin_cases i <;> decide
  rw [hfilt]; decide

/-- Every finite poppy `1`-plane drawing with near-independent skirt walks satisfies
`basisNumber G ≤ 3`. -/
theorem IsPoppyOnePlaneDrawing.basisNumber_le_three_of_nearIndependentSkirtWalks [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} (P : ∀ x : Crossing G ν γ, CrossingPoppy hD x)
    (hNIS : HasNearIndependentSkirtWalks P) :
    basisNumber G ≤ 3 := by
  obtain ⟨O, hBal⟩ := exists_balancedSkirtOrientation_of_nearIndependentSkirtWalks P hNIS
  exact IsPoppyOnePlaneDrawing.basisNumber_le_three_of_balancedSkirtOrientation P hBal

end NearIndependentSkirts

end Papers.arxiv_2412_18595
