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

public import Papers.arxiv_2412_18595.PoppyDefs

import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Topology.Path.Arc
import Papers.arxiv_2412_18595.MacLanePlanarity

/-!
# Optimal $1$-Planar Full Crossings, Poppy Skeletons, and Locally Maximal Definitions

This module proves that every $1$-plane drawing of an optimal $1$-planar graph is a full-crossing
$1$-plane drawing, establishes connectivity and $2$-vertex-connectivity of poppy skeletons, and
defines locally maximal $1$-plane drawings and locally maximal $1$-planar graphs for
`arXiv:2412.18595v1` (*The basis number of 1-planar graphs*, Section 4.1 and Section 4.3.2) under
standard Lean axioms:

* **Optimal $1$-planar graphs are full-crossing**: `frontier_faceSet_subset_of_edgeInterior_subset`,
  `IsOptimalOnePlanar.isFullCrossingOnePlaneDrawing`, `IsOptimalOnePlanar.isFullCrossingOnePlanar`,
  and `IsOptimalOnePlanar.isPoppyOnePlanar`.
* **Poppy skeleton connectivity & locally maximal definitions**:
  `IsPoppyOnePlaneDrawing.connected_skeleton`, `IsPoppyOnePlanar.exists_connected_skeleton`,
  `IsPoppyOnePlaneDrawing.isVertexConnected_two_skeleton`,
  `IsOptimalOnePlanar.isVertexConnected_two_skeleton`, `IsLocallyMaximalOnePlaneDrawing`, and
  `IsLocallyMaximalOnePlanar`.

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 4.1
L780–834 and Section 4.3.2 L1252–1259).
-/

@[expose] public section

namespace Papers.arxiv_2412_18595

open Complex Function Metric Set SimpleGraph Topology
open scoped unitInterval

/-! ### 2. Optimal $1$-Planar Graphs Are Full-Crossing -/

section OptimalFullCrossing

variable {V : Type*}

/-- Every finite $2$-vertex-connected simple graph is connected and bridgeless. -/
private lemma connected_and_not_isBridge_of_isVertexConnected_two [Finite V] {H : SimpleGraph V}
    (h2 : H.IsVertexConnected 2) : H.Connected ∧ ∀ e ∈ H.edgeSet, ¬ H.IsBridge e := by
  refine ⟨h2.connected (by decide), fun e he hbr ↦ ?_⟩
  induction e using Sym2.ind with | _ a b =>
  obtain ⟨c, hc, hmem⟩ := h2.exists_isCycle_mem_edges a he
  exact (SimpleGraph.isBridge_iff_forall_cycle_notMem he).mp hbr c hc hmem

/-- On any finite planar triangulation `P` (`2`-connected with `|E(P)| + 6 = 3|V(P)|`), every face
`f` has a triangular boundary cycle consisting of `2` radial edges from one crossing `x_f` and `1`
skeleton edge `s(a_f, b_f)`. -/
private lemma optimal_cell_boundary_triangle [Finite V] {G : SimpleGraph V}
    (hOpt : IsOptimalOnePlanar G) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    ∀ f : Cell hD,
      ∃ (x_f : Crossing G ν γ) (a_f b_f : V)
        (_ : (planarizationGraph G ν γ).Adj (Sum.inr x_f) (Sum.inl a_f))
        (_ : (planarizationGraph G ν γ).Adj (Sum.inr x_f) (Sum.inl b_f))
        (_ : (skeleton G ν γ).Adj a_f b_f),
        ∀ e : Sym2 (V ⊕ Crossing G ν γ), e ∈ (planarizationGraph G ν γ).edgeSet →
          ((edgeInterior (planarizationArc hD) e ∩ frontier (cellSet hD f)).Nonempty ↔
            e = s(Sum.inr x_f, Sum.inl a_f) ∨ e = s(Sum.inr x_f, Sum.inl b_f) ∨
              e = s(Sum.inl a_f, Sum.inl b_f)) := by
  classical
  let P := planarizationGraph G ν γ
  let νP := planarizationVertex hD
  let γP := planarizationArc hD
  have hDP : P.IsPlanarDrawing νP γP := hD.isPlanarDrawing_planarization
  let DP := P.planarDrawingSet νP γP
  have hDP_closed : IsClosed DP := isCompact_planarDrawingSet.isClosed
  obtain ⟨hP_conn, hP_br⟩ := connected_and_not_isBridge_of_isVertexConnected_two
    (hOpt.isVertexConnected_two_planarization hD)
  have h7 := hOpt.seven_le_card; have hk := hOpt.ncard_crossingPairs_add_two hD
  have hE_tight : P.edgeSet.ncard + 6 = 3 * Nat.card (V ⊕ Crossing G ν γ) :=
    hOpt.ncard_edgeSet_planarizationGraph_tight hD
  have hV_sum : Nat.card (V ⊕ Crossing G ν γ) = Nat.card V + (crossingPairs G ν γ).ncard := by
    rw [Nat.card_sum]; exact congrArg (Nat.card V + ·) (Nat.card_coe_set_eq (crossingPairs G ν γ))
  have _ : Finite (Cell hD) := hDP.finite_connectedComponents_compl
  have hEuler : Nat.card (V ⊕ Crossing G ν γ) + Nat.card (Cell hD) = P.edgeSet.ncard + 2 := by
    have hE := hDP.euler_formula
    have hc : Nat.card P.ConnectedComponent = 1 :=
      SimpleGraph.card_connectedComponent_eq_one_iff.mpr hP_conn
    change Nat.card (V ⊕ Crossing G ν γ) + Nat.card (Cell hD) =
      P.edgeSet.ncard + 1 + Nat.card P.ConnectedComponent at hE
    omega
  have hF_card : Nat.card (Cell hD) = 4 * (crossingPairs G ν γ).ncard := by omega
  let _ : Fintype (Cell hD) := Fintype.ofFinite _
  let _ : Fintype P.edgeSet := Fintype.ofFinite _
  let Inc : Cell hD → P.edgeSet → Prop :=
    fun f e ↦ (edgeInterior γP e.1 ∩ frontier (cellSet hD f)).Nonempty
  let degF : Cell hD → ℕ := fun f ↦ (Finset.univ.filter fun e : P.edgeSet ↦ Inc f e).card
  have hedge_deg : ∀ e : P.edgeSet, (Finset.univ.filter fun f : Cell hD ↦ Inc f e).card = 2 := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | _ p q =>
    obtain ⟨f₁, f₂, hne, _, hinc⟩ := hDP.cycle_edge_faces he (hP_br s(p, q) he)
    have hset : (Finset.univ.filter fun f : Cell hD ↦ Inc f ⟨s(p, q), he⟩) = {f₁, f₂} := by
      ext f; simpa [Inc] using hinc f
    rw [hset, Finset.card_pair hne]
  have hface_cycle : ∀ f : Cell hD,
      ∃ (p₀ : V ⊕ Crossing G ν γ) (c : P.Walk p₀ p₀),
        c.IsCycle ∧ (∀ e ∈ c.edges, ∃ he : e ∈ P.edgeSet, Inc f ⟨e, he⟩) ∧ c.length ≤ degF f := by
    intro f
    let Ef : Set (Sym2 (V ⊕ Crossing G ν γ)) := {e | ∃ he : e ∈ P.edgeSet, Inc f ⟨e, he⟩}
    let H : SimpleGraph (V ⊕ Crossing G ν γ) := P.deleteEdges (P.edgeSet \ Ef)
    have hH_le : H ≤ P := deleteEdges_le _
    have hH_edges : H.edgeSet = Ef := by
      rw [edgeSet_deleteEdges]; exact sdiff_sdiff_eq_self fun _ ⟨he, _⟩ ↦ he
    let γH : ∀ ⦃a b⦄, H.Adj a b → _root_.Path (νP a) (νP b) := fun _ _ h' ↦ γP (hH_le h')
    have hDH : H.IsPlanarDrawing νP γH := hDP.mono hH_le
    have hfr_sub : frontier (cellSet hD f) ⊆ H.planarDrawingSet νP γH := by
      intro z hz
      have hzD := frontier_faceSet_subset hDP_closed f hz
      rw [mem_planarDrawingSet_iff] at hzD ⊢
      rcases hzD with hv | ⟨a, b, hab, hz_ab⟩
      · exact Or.inl hv
      · by_cases hza : z = νP a
        · exact Or.inl ⟨a, hza.symm⟩
        · by_cases hzb : z = νP b
          · exact Or.inl ⟨b, hzb.symm⟩
          · have hzioo : z ∈ γP hab '' Ioo (0 : I) 1 := by
              rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hDP.injective_arc hab)]
              exact ⟨hz_ab, fun hm ↦ hm.elim hza hzb⟩
            have hH_adj : H.Adj a b := by
              change s(a, b) ∈ H.edgeSet; rw [hH_edges]
              exact ⟨hab, ⟨z, (hDP.edgeInterior_mk hab).symm ▸ hzioo, hz⟩⟩
            exact Or.inr ⟨a, b, hH_adj, hz_ab⟩
    have hH_not_acyc : ¬ H.IsAcyclic := fun hacyc ↦ by
      have := hDH.euler_formula; have := hacyc.ncard_edgeSet_add_card_connectedComponent
      have hFH_sub : Subsingleton (ConnectedComponents ↥(H.planarDrawingSet νP γH)ᶜ) :=
        (Nat.card_eq_one_iff_unique.mp (by omega)).1
      obtain ⟨f', hf'⟩ : ∃ f' : Cell hD, f' ≠ f :=
        have : Nontrivial (Cell hD) := by
          rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]; omega
        exists_ne f
      obtain ⟨z₁, hz₁⟩ := nonempty_faceSet f; obtain ⟨z₂, hz₂⟩ := nonempty_faceSet f'
      have hcompl : DPᶜ ⊆ (H.planarDrawingSet νP γH)ᶜ :=
        compl_subset_compl.mpr (planarDrawingSet_mono hH_le)
      have hz₁H := hcompl (faceSet_subset_compl f hz₁)
      have hz₂H := hcompl (faceSet_subset_compl f' hz₂)
      have hz₂_in : z₂ ∈ connectedComponentIn (H.planarDrawingSet νP γH)ᶜ z₁ :=
        ((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hz₁H hz₂H).mp
          (Subsingleton.elim _ _)) ▸ mem_connectedComponentIn hz₂H
      have hz₂_f : z₂ ∈ cellSet hD f :=
        isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
          (isOpen_faceSet hDP_closed f) ⟨z₁, mem_connectedComponentIn hz₁H, hz₁⟩
          (fun z ⟨hzcl, hzcomp⟩ ↦ by
            rw [closure_eq_self_union_frontier] at hzcl
            exact hzcl.elim id fun hzfr ↦
              (connectedComponentIn_subset _ _ hzcomp (hfr_sub hzfr)).elim) hz₂_in
      obtain ⟨xf, _, _, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f
      obtain ⟨xf', _, _, hf'eq⟩ := exists_faceSet_eq_connectedComponentIn f'
      change z₂ ∈ faceSet DP f at hz₂_f; change z₂ ∈ faceSet DP f' at hz₂
      rw [hfeq] at hz₂_f; rw [hf'eq] at hz₂
      exact hf' (faceSet_injective (by
        rw [hfeq, hf'eq]
        exact (connectedComponentIn_eq hz₂).trans (connectedComponentIn_eq hz₂_f).symm))
    obtain ⟨p₀, cH, hcH⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hH_not_acyc
    let cP : P.Walk p₀ p₀ := cH.map (SimpleGraph.Hom.ofLE hH_le)
    have hcP : cP.IsCycle := Walk.IsCycle.map (f := SimpleGraph.Hom.ofLE hH_le) (fun _ _ h ↦ h) hcH
    have hcP_edges : ∀ e ∈ cP.edges, ∃ he : e ∈ P.edgeSet, Inc f ⟨e, he⟩ := fun e he ↦ by
      rw [Walk.edges_map, List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
      have : Sym2.map (SimpleGraph.Hom.ofLE hH_le) e' = e' := by simp
      rw [this]
      have hmem : e' ∈ Ef := hH_edges ▸ cH.edges_subset_edgeSet he'
      exact hmem
    refine ⟨p₀, cP, hcP, hcP_edges, ?_⟩
    rw [← Walk.length_edges, ← List.toFinset_card_of_nodup hcP.edges_nodup]
    refine (Finset.card_le_card (t := (Finset.univ.filter fun e : P.edgeSet ↦ Inc f e).image
      Subtype.val) fun e he ↦ ?_).trans Finset.card_image_le
    obtain ⟨heP, hinc⟩ := hcP_edges e (List.mem_toFinset.mp he)
    exact Finset.mem_image.mpr ⟨⟨e, heP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, rfl⟩
  have hdouble : ∑ f : Cell hD, degF f = 2 * P.edgeSet.ncard := by
    have hcomm : ∑ f : Cell hD, degF f =
        ∑ e : P.edgeSet, (Finset.univ.filter fun f : Cell hD ↦ Inc f e).card := by
      simp only [degF, Finset.card_filter]; exact Finset.sum_comm
    rw [hcomm]; simp only [hedge_deg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hdeg_ge3 : ∀ f : Cell hD, 3 ≤ degF f := fun f ↦
    let ⟨_, _, hc, _, hle⟩ := hface_cycle f; hc.three_le_length.trans hle
  have hdeg_eq3 : ∀ f : Cell hD, degF f = 3 := by
    have hsum_eq : ∑ f : Cell hD, degF f = ∑ _f : Cell hD, 3 := by
      rw [hdouble, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      omega
    intro f; refine le_antisymm (by_contra fun hgt ↦ ?_) (hdeg_ge3 f)
    have := Finset.sum_lt_sum (fun g _ ↦ hdeg_ge3 g) ⟨f, Finset.mem_univ f, by omega⟩; omega
  let isRad : P.edgeSet → Prop := fun e ↦ e.1 ∈ (radialPlanarizationGraph G ν γ).edgeSet
  let degRad : Cell hD → ℕ :=
    fun f ↦ (Finset.univ.filter fun e : P.edgeSet ↦ Inc f e ∧ isRad e).card
  have hface_tri : ∀ f : Cell hD,
      ∃ (p q r : V ⊕ Crossing G ν γ),
        p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ P.Adj p q ∧ P.Adj q r ∧ P.Adj p r ∧
        (∀ e : P.edgeSet, Inc f e ↔ e.1 = s(p, q) ∨ e.1 = s(q, r) ∨ e.1 = s(p, r)) := by
    intro f
    obtain ⟨p, c, hc, hc_inc, hc_le⟩ := hface_cycle f
    have hclen : c.length = 3 := le_antisymm (hc_le.trans (hdeg_eq3 f).le) hc.three_le_length
    cases c with | nil => simp at hclen | @cons _ q _ hpq c1 =>
    cases c1 with | nil => simp at hclen | @cons _ r _ hqr c2 =>
    cases c2 with | nil => simp at hclen | @cons _ _ _ hrp c3 =>
    cases c3 with | cons _ _ => simp at hclen | nil =>
    have h3 : ({⟨s(p, q), hpq⟩, ⟨s(q, r), hqr⟩, ⟨s(p, r), hrp.symm⟩} : Finset P.edgeSet) =
        Finset.univ.filter fun e : P.edgeSet ↦ Inc f e := by
      refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases he with rfl | rfl | rfl
        · exact (hc_inc s(p, q) (by simp)).2
        · exact (hc_inc s(q, r) (by simp)).2
        · simpa only [Sym2.eq_swap] using (hc_inc s(r, p) (by simp)).2
      · change degF f ≤ _
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton,
          hdeg_eq3 f]
        · simp [Subtype.ext_iff, hpq.ne.symm, hqr.ne]
        · simp [Subtype.ext_iff, hpq.ne, hqr.ne, hrp.ne.symm]
    exact ⟨p, q, r, hpq.ne, hqr.ne, hrp.ne.symm, hpq, hqr, hrp.symm, fun e ↦ by
      have := Finset.ext_iff.mp h3 e; simpa [Subtype.ext_iff] using this.symm⟩
  have hdegRad_le2 : ∀ f : Cell hD, degRad f ≤ 2 := by
    intro f; obtain ⟨p, q, r, _, _, _, hpq, hqr, hpr, hiff⟩ := hface_tri f
    have hsub : Finset.univ.filter (fun e : P.edgeSet ↦ Inc f e ∧ isRad e) ⊂
        Finset.univ.filter (fun e : P.edgeSet ↦ Inc f e) := by
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩,
          fun hEq ↦ ?_⟩
      have hall : ∀ e : P.edgeSet, Inc f e → isRad e := fun e he ↦
        (Finset.mem_filter.mp (hEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)).2.2
      have h1 := hall ⟨s(p, q), hpq⟩ ((hiff _).mpr (Or.inl rfl))
      have h2 := hall ⟨s(q, r), hqr⟩ ((hiff _).mpr (Or.inr (Or.inl rfl)))
      have h3 := hall ⟨s(p, r), hpr⟩ ((hiff _).mpr (Or.inr (Or.inr rfl)))
      rcases p with _ | _ <;> rcases q with _ | _ <;> rcases r with _ | _ <;>
        simp [isRad, SimpleGraph.mem_edgeSet] at h1 h2 h3
    have := Finset.card_lt_card hsub; have := hdeg_eq3 f; dsimp only [degF, degRad] at *; omega
  have hdegRad_eq2 : ∀ f : Cell hD, degRad f = 2 := by
    have hdouble_rad : ∑ f : Cell hD, degRad f =
        2 * (radialPlanarizationGraph G ν γ).edgeSet.ncard := by
      have h1 : ∀ f : Cell hD, degRad f =
          ∑ e ∈ Finset.univ.filter (fun e : P.edgeSet ↦ isRad e), if Inc f e then 1 else 0 :=
        fun f ↦ by
          have hflt : Finset.univ.filter (fun e : P.edgeSet ↦ Inc f e ∧ isRad e) =
              (Finset.univ.filter (fun e : P.edgeSet ↦ isRad e)).filter (fun e ↦ Inc f e) := by
            ext e; simp [and_comm]
          dsimp only [degRad]; rw [hflt, Finset.card_filter]
      have hrad_card : (Finset.univ.filter fun e : P.edgeSet ↦ isRad e).card =
          (radialPlanarizationGraph G ν γ).edgeSet.ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_congr (fun e _ ↦ e.1)
          (fun _ he ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          fun e he ↦ ⟨⟨e, SimpleGraph.edgeSet_mono radialPlanarizationGraph_le he⟩,
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩), rfl⟩
      simp_rw [h1]; rw [Finset.sum_comm]
      have h2 := Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ.filter (fun e : P.edgeSet ↦
        isRad e)) ↦
          (Finset.card_filter (fun f : Cell hD ↦ Inc f e) Finset.univ).symm.trans (hedge_deg e)
      rw [h2, Finset.sum_const, smul_eq_mul, hrad_card, mul_comm]
    have hsum_eq : ∑ f : Cell hD, degRad f = ∑ _f : Cell hD, 2 := by
      rw [hdouble_rad, ncard_edgeSet_radialPlanarizationGraph hD.isGoodDrawing, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hF_card]; ring
    intro f; by_contra hne
    have := Finset.sum_lt_sum (fun g _ ↦ hdegRad_le2 g)
      ⟨f, Finset.mem_univ f, lt_of_le_of_ne (hdegRad_le2 f) hne⟩; omega
  intro f; obtain ⟨p, q, r, hpq_ne, hqr_ne, hpr_ne, hpq, hqr, hpr, hiff⟩ := hface_tri f
  have hrad_cnt : (if isRad ⟨s(p, q), hpq⟩ then 1 else 0) +
      (if isRad ⟨s(q, r), hqr⟩ then 1 else 0) + (if isRad ⟨s(p, r), hpr⟩ then 1 else 0) = 2 := by
    have hEq_fin : Finset.univ.filter (fun e : P.edgeSet ↦ Inc f e) =
        {⟨s(p, q), hpq⟩, ⟨s(q, r), hqr⟩, ⟨s(p, r), hpr⟩} := by
      ext e; simpa [Subtype.ext_iff] using hiff e
    have hflt : Finset.univ.filter (fun e : P.edgeSet ↦ Inc f e ∧ isRad e) =
        (Finset.univ.filter (fun e : P.edgeSet ↦ Inc f e)).filter (fun e ↦ isRad e) := by
      ext e; simp
    have h1 : degRad f =
        ∑ e ∈ ({⟨s(p, q), hpq⟩, ⟨s(q, r), hqr⟩, ⟨s(p, r), hpr⟩} : Finset P.edgeSet),
          if isRad e then 1 else 0 := by
      dsimp only [degRad]; rw [hflt, hEq_fin, Finset.card_filter]
    rw [hdegRad_eq2 f, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at h1
    · omega
    · simp [Subtype.ext_iff, hpq_ne.symm, hqr_ne]
    · simp [Subtype.ext_iff, hpq_ne, hqr_ne, hpr_ne]
  rcases p with u | x <;> rcases q with v | y <;> rcases r with w | z
  · simp [isRad, SimpleGraph.mem_edgeSet] at hrad_cnt
  · refine ⟨z, u, v, hpr.symm, hqr.symm, hpq, fun e he ↦ ?_⟩
    change Inc f ⟨e, he⟩ ↔ _; rw [hiff ⟨e, he⟩]
    simp only [Sym2.eq_swap (a := Sum.inl u) (b := Sum.inr z),
      Sym2.eq_swap (a := Sum.inl v) (b := Sum.inr z)]; tauto
  · refine ⟨y, u, w, hpq.symm, hqr, hpr, fun e he ↦ ?_⟩
    change Inc f ⟨e, he⟩ ↔ _; rw [hiff ⟨e, he⟩]
    simp only [Sym2.eq_swap (a := Sum.inl u) (b := Sum.inr y)]
  · exact (planarizationGraph_adj_inr_inr hqr).elim
  · refine ⟨x, v, w, hpq, hpr, hqr, fun e he ↦ ?_⟩
    change Inc f ⟨e, he⟩ ↔ _; rw [hiff ⟨e, he⟩]; tauto
  · exact (planarizationGraph_adj_inr_inr hpr).elim
  · exact (planarizationGraph_adj_inr_inr hpq).elim
  · exact (planarizationGraph_adj_inr_inr hpq).elim

private lemma isPreconnected_openHalfAxis (i : Fin 4) :
    IsPreconnected (match i with
      | 0 => {w : Metric.ball (0 : ℂ) 1 | 0 < (w : ℂ).re ∧ (w : ℂ).im = 0}
      | 1 => {w : Metric.ball (0 : ℂ) 1 | (w : ℂ).re = 0 ∧ 0 < (w : ℂ).im}
      | 2 => {w : Metric.ball (0 : ℂ) 1 | (w : ℂ).re < 0 ∧ (w : ℂ).im = 0}
      | 3 => {w : Metric.ball (0 : ℂ) 1 | (w : ℂ).re = 0 ∧ (w : ℂ).im < 0}) := by
  rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image]
  have hEq : ((↑) '' (match i with
      | 0 => {w : Metric.ball (0 : ℂ) 1 | 0 < (w : ℂ).re ∧ (w : ℂ).im = 0}
      | 1 => {w : Metric.ball (0 : ℂ) 1 | (w : ℂ).re = 0 ∧ 0 < (w : ℂ).im}
      | 2 => {w : Metric.ball (0 : ℂ) 1 | (w : ℂ).re < 0 ∧ (w : ℂ).im = 0}
      | 3 => {w : Metric.ball (0 : ℂ) 1 | (w : ℂ).re = 0 ∧ (w : ℂ).im < 0}) : Set ℂ) =
      Metric.ball (0 : ℂ) 1 ∩ match i with
        | 0 => {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.im = 0}
        | 1 => {z : ℂ | z.re = 0} ∩ {z : ℂ | 0 < z.im}
        | 2 => {z : ℂ | z.re < 0} ∩ {z : ℂ | z.im = 0}
        | 3 => {z : ℂ | z.re = 0} ∩ {z : ℂ | z.im < 0} := by
    ext z; fin_cases i <;> simp [and_assoc, and_comm]
  rw [hEq]
  refine ((convex_ball (0 : ℂ) 1).inter ?_).isPreconnected
  fin_cases i
  · exact (convex_halfSpace_gt Complex.reLm.isLinear 0).inter (LinearMap.ker Complex.imLm).convex
  · exact (LinearMap.ker Complex.reLm).convex.inter (convex_halfSpace_gt Complex.imLm.isLinear 0)
  · exact (convex_halfSpace_lt Complex.reLm.isLinear 0).inter (LinearMap.ker Complex.imLm).convex
  · exact (LinearMap.ker Complex.reLm).convex.inter (convex_halfSpace_lt Complex.imLm.isLinear 0)

/-- Any point in the open interior of a radial half-arc `crossingHalfArc hD c y hcy` lies in
`γ hv'.1 '' Ioo 0 1` for the unique crossed partner `v'` of `c` at `y`. -/
private lemma mem_crossed_image_Ioo_of_mem_crossingHalfArc {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    {c : V} {y : Crossing G ν γ} (hcy : c ∈ crossingEndpoints y.1) {s : I}
    (hs : s ∈ Ioo (0 : I) 1) :
    let hv' := (existsUnique_crossing_partner_vertex hD.isGoodDrawing y hcy).choose_spec.1
    crossingHalfArc hD c y hcy s ∈ γ hv'.1 '' Ioo (0 : I) 1 := by
  intro hv'
  rw [crossingHalfArc_def]
  set t' := (hD.exists_crossing_param y hv'.1 hv'.2).choose
  have ht' := (hD.exists_crossing_param y hv'.1 hv'.2).choose_spec.1
  have h0' : ((0 : I) : ℝ) = 0 := rfl
  have hs1 : (0 : ℝ) < (s : ℝ) := Subtype.mk_lt_mk.mp hs.1
  have hs2 : (s : ℝ) < 1 := Subtype.mk_lt_mk.mp hs.2
  have ht1 : (0 : ℝ) < (t' : ℝ) := Subtype.mk_lt_mk.mp ht'.1
  have ht2 : (t' : ℝ) < 1 := Subtype.mk_lt_mk.mp ht'.2
  refine ⟨Icc.convexComb 0 t' s, ⟨?_, ?_⟩, rfl⟩
  · change (0 : ℝ) < _
    simp only [Icc.coe_convexComb, h0', mul_zero, zero_add]; exact mul_pos hs1 ht1
  · change _ < (1 : ℝ)
    simp only [Icc.coe_convexComb, h0', mul_zero, zero_add]; nlinarith

/-- First-hitting-time lemma: if a continuous curve `curve : ℝ → ℂ` starts inside `faceSet D f` at
`0` and hits the closed set `D` at `b > 0`, then its first hitting time `t₀ ∈ (0, b]` lands in
`D ∩ frontier (faceSet D f)`. -/
private lemma exists_first_hit_frontier {D : Set ℂ} (hD_closed : IsClosed D)
    {f : ConnectedComponents ↥Dᶜ} {curve : ℝ → ℂ} (hcont : Continuous curve) {b : ℝ} (hb : 0 < b)
    (h0 : curve 0 ∈ faceSet D f) (hbD : curve b ∈ D) :
    ∃ t₀ ∈ Ioc (0 : ℝ) b, curve t₀ ∈ D ∧ curve t₀ ∈ frontier (faceSet D f) := by
  let Tset : Set ℝ := {t ∈ Icc 0 b | curve t ∈ D}
  have hT_ne : Tset.Nonempty := ⟨b, ⟨hb.le, le_rfl⟩, hbD⟩
  have hT_bdd : BddBelow Tset := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₀ := sInf Tset
  have ht₀_mem : t₀ ∈ Tset := (isClosed_Icc.inter (hD_closed.preimage hcont)).csInf_mem hT_ne hT_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0' ↦
    faceSet_subset_compl f h0 (h0' ▸ ht₀_mem.2)
  refine ⟨t₀, ⟨ht₀_pos, ht₀_mem.1.2⟩, ht₀_mem.2, _root_.mem_closure_iff.mpr fun W hW hmemW ↦ ?_,
    fun hint ↦ faceSet_subset_compl f (interior_subset hint) ht₀_mem.2⟩
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (hW.preimage hcont) t₀ hmemW
  let t₁ := max 0 (t₀ - min (δ / 2) (t₀ / 2))
  have ht₁_lt : t₁ < t₀ := max_lt ht₀_pos (by linarith [lt_min (half_pos hδ) (half_pos ht₀_pos)])
  have ht₁_dist : dist t₁ t₀ < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt)]
    linarith [le_max_right (0 : ℝ) (t₀ - min (δ / 2) (t₀ / 2)), min_le_left (δ / 2) (t₀ / 2)]
  have hsub_compl : curve '' Ico 0 t₀ ⊆ Dᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hsD
    exact not_le_of_gt hs.2 (csInf_le hT_bdd ⟨⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩, hsD⟩)
  obtain ⟨xf, _, _, hf_eq⟩ := exists_faceSet_eq_connectedComponentIn f
  have h0' : curve 0 ∈ connectedComponentIn Dᶜ xf := hf_eq ▸ h0
  have hcc : connectedComponentIn Dᶜ xf = connectedComponentIn Dᶜ (curve 0) :=
    connectedComponentIn_eq h0'
  exact ⟨curve t₁, hδ_sub ht₁_dist, by
    rw [hf_eq, hcc]
    exact (isPreconnected_Ico.image curve hcont.continuousOn).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, ht₀_pos⟩, rfl⟩ hsub_compl ⟨t₁, ⟨le_max_left _ _, ht₁_lt⟩, rfl⟩⟩

/-- In an isolated chart around `x`, the four open half-axes lie in the open interiors of the four
radial half-arcs incident to `Sum.inr x` in cyclic order around `x`, each meeting the frontier of
its two adjacent quadrant cells, and every point of `C.U \ {crossingPoint hD x}` on the drawing
trace lies in one of the four radial half-arc interiors. -/
private lemma exists_localCrossingAxes_ordering [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (x : Crossing G ν γ) :
    ∃ (C : LocalCrossingChart hD x) (u : Fin 4 → V) (_ : Injective u)
      (_ : G.Adj (u 0) (u 2)) (_ : G.Adj (u 1) (u 3)),
      x.1 = s(s(u 0, u 2), s(u 1, u 3)) ∧
      (∀ i : Fin 4, u i ∈ crossingEndpoints x.1) ∧
      (∀ z ∈ C.U, z ≠ crossingPoint hD x →
        z ∈ (planarizationGraph G ν γ).planarDrawingSet
          (planarizationVertex hD) (planarizationArc hD) →
        ∃ i : Fin 4, z ∈ edgeInterior (planarizationArc hD) s(Sum.inr x, Sum.inl (u i))) ∧
      (∀ i : Fin 4,
        (edgeInterior (planarizationArc hD) s(Sum.inr x, Sum.inl (u i)) ∩
          frontier (cellSet hD (C.quadrantCell i))).Nonempty ∧
        (edgeInterior (planarizationArc hD) s(Sum.inr x, Sum.inl (u i)) ∩
          frontier (cellSet hD (C.quadrantCell (i - 1)))).Nonempty) := by
  obtain ⟨u₀, u₂, u₁, u₃, h02, h13, hx_eq, hne, _⟩ := x.2
  have hz_inter := crossingPoint_mem_inter hD x h02 h13 hx_eq
  let K : Set ℂ := range ν ∪
    ⋃ (a : V) (b : V) (hab : G.Adj a b) (_ : s(a, b) ≠ s(u₀, u₂) ∧ s(a, b) ≠ s(u₁, u₃)),
      range (γ hab)
  have hK_cpt : IsCompact K := (Set.finite_range ν).isCompact.union <|
    isCompact_iUnion fun _ ↦ isCompact_iUnion fun _ ↦
      isCompact_iUnion fun hab ↦ isCompact_iUnion fun _ ↦ isCompact_range (γ hab).continuous
  have hz_notK : crossingPoint hD x ∉ K := by
    rintro (⟨w, hw⟩ | hm)
    · exact crossingPoint_ne_vertex hD x w hw.symm
    · simp only [mem_iUnion] at hm; obtain ⟨a, b, hab, ⟨hne1, hne2⟩, hzab⟩ := hm
      have hz_ioo : crossingPoint hD x ∈ γ hab '' Ioo (0 : I) 1 := by
        rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.isGoodDrawing.injective_arc hab)]
        exact ⟨hzab, fun hm' ↦ hm'.elim (crossingPoint_ne_vertex hD x a)
          (crossingPoint_ne_vertex hD x b)⟩
      exact Set.eq_empty_iff_forall_notMem.mp
        (hD.isSimpleDrawing.2.2 hab h02 h13 hne1 hne2 hne) _ ⟨⟨hz_ioo, hz_inter.1⟩, hz_inter.2⟩
  obtain ⟨U, hU_open, hzU, φ, hU_sub, h0, him, hre⟩ :=
    (hD.arcsCrossAt h02 h13 hne hz_inter).shrunk hK_cpt.isClosed.isOpen_compl hz_notK
  let C : LocalCrossingChart hD x :=
    { u₀ := u₀, u₂ := u₂, u₁ := u₁, u₃ := u₃, adj_02 := h02, adj_13 := h13,
      crossing_eq := hx_eq, U := U, isOpen_U := hU_open, mem_U := hzU, φ := φ,
      map_crossingPoint := h0, mem_range_02_iff := him, mem_range_13_iff := hre,
      mem_drawingSet_iff := fun z ↦ by
        rw [hD.planarDrawingSet_planarization, mem_planarDrawingSet_iff, ← him z, ← hre z]
        refine ⟨?_, fun h ↦ h.elim (fun hz1 ↦ Or.inr ⟨u₀, u₂, h02, hz1⟩)
          (fun hz2 ↦ Or.inr ⟨u₁, u₃, h13, hz2⟩)⟩
        rintro (⟨w, hw⟩ | ⟨a, b, hab, hzab⟩)
        · exact (hU_sub z.2 (Or.inl ⟨w, hw⟩)).elim
        · by_cases he1 : s(a, b) = s(u₀, u₂)
          · left; rcases Sym2.eq_iff.mp he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hzab, (hD.isGoodDrawing.range_symm h02) ▸ hzab]
          · by_cases he2 : s(a, b) = s(u₁, u₃)
            · right; rcases Sym2.eq_iff.mp he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [hzab, (hD.isGoodDrawing.range_symm h13) ▸ hzab]
            · exact (hU_sub z.2 (Or.inr <| mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b,
                mem_iUnion.mpr ⟨hab, mem_iUnion.mpr ⟨⟨he1, he2⟩, hzab⟩⟩⟩⟩)).elim }
  have hDP := hD.isPlanarDrawing_planarization
  have hx02 : s(u₀, u₂) ∈ x.1 := hx_eq ▸ Sym2.mem_mk_left _ _
  have hx13 : s(u₁, u₃) ∈ x.1 := hx_eq ▸ Sym2.mem_mk_right _ _
  have h0_end : u₀ ∈ crossingEndpoints x.1 := ⟨s(u₀, u₂), hx02, Sym2.mem_mk_left _ _⟩
  have h2_end : u₂ ∈ crossingEndpoints x.1 := ⟨s(u₀, u₂), hx02, Sym2.mem_mk_right _ _⟩
  have h1_end : u₁ ∈ crossingEndpoints x.1 := ⟨s(u₁, u₃), hx13, Sym2.mem_mk_left _ _⟩
  have h3_end : u₃ ∈ crossingEndpoints x.1 := ⟨s(u₁, u₃), hx13, Sym2.mem_mk_right _ _⟩
  have hne_pair : u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₀ ≠ u₃ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
    have hdisj := hD.isGoodDrawing.disjoint_of_edgePairCrosses (hx_eq ▸ x.2)
    have hne' : ∀ {a b : V}, a ∈ s(u₀, u₂) → b ∈ s(u₁, u₃) → a ≠ b :=
      fun ha hb hEq ↦ hdisj _ ⟨ha, hEq ▸ hb⟩
    exact ⟨hne' (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _), h02.ne,
      hne' (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _),
      (hne' (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)).symm, h13.ne,
      hne' (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)⟩
  have hsplit_edge : ∀ {a b : V} (hab : G.Adj a b) (_ : s(a, b) ∈ x.1) {z : ℂ},
      z ∈ U → z ≠ crossingPoint hD x → z ∈ range (γ hab) →
      z ∈ edgeInterior (planarizationArc hD) s(Sum.inr x, Sum.inl a) ∨
        z ∈ edgeInterior (planarizationArc hD) s(Sum.inr x, Sum.inl b) := by
    intro a b hab hmem z hzU hzx hzrng
    have hz_notV : ∀ w : V, z ≠ ν w := fun w h ↦ hU_sub hzU (Or.inl ⟨w, h.symm⟩)
    have hnot_v : ∀ r : V ⊕ Crossing G ν γ, z ≠ planarizationVertex hD r := by
      rintro (w | y) hEq
      · exact hz_notV w hEq
      · by_cases hyx : y = x
        · exact hzx (hyx ▸ hEq)
        · obtain ⟨c, d, c', d', hcd, hcd', hy_eq, _, _⟩ := y.2
          have hnot1 : s(c, d) ≠ s(u₀, u₂) ∧ s(c, d) ≠ s(u₁, u₃) :=
            ⟨fun h ↦ hyx (crossing_eq_of_mem hD (hy_eq ▸ Sym2.mem_mk_left _ _) (h ▸ hx02)),
              fun h ↦ hyx (crossing_eq_of_mem hD (hy_eq ▸ Sym2.mem_mk_left _ _) (h ▸ hx13))⟩
          have hzy : z = crossingPoint hD y := hEq
          exact hU_sub hzU (Or.inr <| mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨hcd,
            mem_iUnion.mpr ⟨hnot1, image_subset_range _ _
              (hzy ▸ crossingPoint_mem_inter hD y hcd hcd' hy_eq).1⟩⟩⟩⟩)
    have hz_DP : z ∈ (planarizationGraph G ν γ).planarDrawingSet
        (planarizationVertex hD) (planarizationArc hD) := by
      rw [hD.planarDrawingSet_planarization, mem_planarDrawingSet_iff]
      exact Or.inr ⟨a, b, hab, hzrng⟩
    rw [mem_planarDrawingSet_iff] at hz_DP
    rcases hz_DP with ⟨r, hr⟩ | ⟨p, q, hpq, hzp⟩
    · exact (hnot_v r hr.symm).elim
    · have hzioo_pq : z ∈ edgeInterior (planarizationArc hD) s(p, q) := by
        rw [hDP.edgeInterior_mk hpq,
          ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hDP.injective_arc hpq)]
        exact ⟨hzp, fun hm ↦ hm.elim (hnot_v p) (hnot_v q)⟩
      have hioo_ab : z ∈ γ hab '' Ioo (0 : I) 1 := by
        rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.isGoodDrawing.injective_arc hab)]
        exact ⟨hzrng, fun hm ↦ hm.elim (hz_notV a) (hz_notV b)⟩
      have hrad_case : ∀ {c : V} {y : Crossing G ν γ} (hcy : c ∈ crossingEndpoints y.1),
          z ∈ edgeInterior (planarizationArc hD) s(Sum.inl c, Sum.inr y) →
          z ∈ edgeInterior (planarizationArc hD) s(Sum.inr x, Sum.inl a) ∨
            z ∈ edgeInterior (planarizationArc hD) s(Sum.inr x, Sum.inl b) := by
        intro c y hcy hzc
        let v' := (existsUnique_crossing_partner_vertex hD.isGoodDrawing y hcy).choose
        have hv' := (existsUnique_crossing_partner_vertex hD.isGoodDrawing y hcy).choose_spec.1
        have hz_cv' : z ∈ γ hv'.1 '' Ioo (0 : I) 1 := by
          rw [hDP.edgeInterior_mk (u := Sum.inl c) (v := Sum.inr y) hcy] at hzc
          obtain ⟨s, hs, rfl⟩ := hzc; exact mem_crossed_image_Ioo_of_mem_crossingHalfArc hD hcy hs
        by_cases heq_e : s(c, v') = s(a, b)
        · have hyx : y = x := crossing_eq_of_mem hD hv'.2 (heq_e ▸ hmem); subst hyx
          have hca : c = a ∨ c = b := by
            have := Sym2.mem_mk_left c v'; rwa [heq_e, Sym2.mem_iff] at this
          rcases hca with rfl | rfl <;> [left; right] <;> rwa [Sym2.eq_swap]
        · obtain ⟨e₂, hx₂⟩ := Sym2.mem_iff_exists.mp hmem
          have huniq := hD.existsUnique_partner_and_point ⟨e₂, hx₂ ▸ x.2⟩
          have hp_z : (s(c, v'), z) = huniq.choose := huniq.choose_spec.2 _
            ⟨⟨a, b, c, v', hab, hv'.1, rfl, Ne.symm heq_e, z, hioo_ab, hz_cv'⟩,
              fun a₁ b₁ a₂ b₂ h₁ h₂ e₁ e₂' ↦ by
                dsimp only at e₂'
                rw [← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq hab h₁ e₁,
                  ← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq hv'.1 h₂ e₂']
                exact ⟨hioo_ab, hz_cv'⟩⟩
          have hp_x : (e₂, crossingPoint hD x) = huniq.choose := huniq.choose_spec.2 _
            ⟨hx₂ ▸ x.2, fun a₁ b₁ a₂ b₂ h₁ h₂ e₁ e₂' ↦ by
              dsimp only at e₂'
              exact crossingPoint_mem_inter hD x h₁ h₂ (hx₂.trans (by rw [e₁, e₂']))⟩
          exact (hzx (congrArg Prod.snd (hp_z.trans hp_x.symm))).elim
      rcases p with c | y <;> rcases q with d | y'
      · have hsk_cd : (skeleton G ν γ).Adj c d := hpq
        rw [hDP.edgeInterior_mk (u := Sum.inl c) (v := Sum.inl d) hpq] at hzioo_pq
        change z ∈ γ hsk_cd.1 '' Ioo (0 : I) 1 at hzioo_pq
        have hne_cd : s(c, d) ≠ s(a, b) := fun hEq ↦
          let ⟨e₂, hx₂⟩ := Sym2.mem_iff_exists.mp hmem; hsk_cd.2 ⟨e₂, hEq ▸ hx₂ ▸ x.2⟩
        exact (hsk_cd.2
          ⟨s(a, b), c, d, a, b, hsk_cd.1, hab, rfl, hne_cd, z, hzioo_pq, hioo_ab⟩).elim
      · exact hrad_case hpq hzioo_pq
      · rw [Sym2.eq_swap] at hzioo_pq; exact hrad_case hpq hzioo_pq
      · exact hpq.elim
  have haxis_conn : ∀ (S : Set (Metric.ball (0 : ℂ) 1)) (_ : IsPreconnected S)
      {a b : V} (hab : G.Adj a b) (_ : s(a, b) ∈ x.1)
      (ha : a ∈ crossingEndpoints x.1) (hb : b ∈ crossingEndpoints x.1)
      (_ : ∀ w ∈ S, (C.φ.symm w : ℂ) ≠ crossingPoint hD x ∧ (C.φ.symm w : ℂ) ∈ range (γ hab)),
      ((Subtype.val ∘ C.φ.symm) '' S ⊆
          edgeInterior (planarizationArc hD) s(Sum.inr x, Sum.inl a)) ∨
        ((Subtype.val ∘ C.φ.symm) '' S ⊆
          edgeInterior (planarizationArc hD) s(Sum.inr x, Sum.inl b)) := by
    intro S hS a b hab hmem ha hb hS_sub
    have haP : (planarizationGraph G ν γ).Adj (Sum.inr x) (Sum.inl a) := ha
    have hbP : (planarizationGraph G ν γ).Adj (Sum.inr x) (Sum.inl b) := hb
    have hcl : ∀ {c : V} (hc : (planarizationGraph G ν γ).Adj (Sum.inr x) (Sum.inl c)),
        edgeInterior (planarizationArc hD) s(Sum.inr x, Sum.inl c) =
          range (planarizationArc hD hc) \ {crossingPoint hD x, ν c} := fun hc ↦ by
      rw [hDP.edgeInterior_mk hc,
        ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hDP.injective_arc hc)]; rfl
    let T := (Subtype.val ∘ C.φ.symm) '' S
    have hT_cov : T ⊆ range (planarizationArc hD haP) ∪ range (planarizationArc hD hbP) := by
      rintro _ ⟨w, hw, rfl⟩
      rcases hsplit_edge hab hmem (C.φ.symm w).2 (hS_sub w hw).1 (hS_sub w hw).2 with h1 | h2
      · exact Or.inl ((hcl haP ▸ h1).1)
      · exact Or.inr ((hcl hbP ▸ h2).1)
    have hT_disj : T ∩ (range (planarizationArc hD haP) ∩ range (planarizationArc hD hbP)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨⟨w, hw, rfl⟩, hz1, hz2⟩
      have hne_ab : s(Sum.inr x, Sum.inl a) ≠ s(Sum.inr x, Sum.inl b) := fun hEq ↦ by
        rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
        · exact hab.ne (Sum.inl.inj h)
        · exact Sum.inr_ne_inl h
      obtain ⟨h1 | h1, _⟩ := hDP.endpoints_of_mem_inter_range haP hbP hne_ab hz1 hz2
      · exact (hS_sub w hw).1 h1
      · exact hU_sub (C.φ.symm w).2 (Or.inl ⟨a, h1.symm⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp
      (hS.image _ (continuous_subtype_val.comp C.φ.symm.continuous).continuousOn)
      (range (planarizationArc hD haP)) (range (planarizationArc hD hbP))
      (isCompact_range (planarizationArc hD haP).continuous).isClosed
      (isCompact_range (planarizationArc hD hbP).continuous).isClosed
      hT_cov hT_disj with hsub1 | hsub2
    · left; rintro _ ⟨w, hw, rfl⟩; rw [hcl haP]
      exact ⟨hsub1 ⟨w, hw, rfl⟩, fun hm ↦ hm.elim (hS_sub w hw).1
        fun h ↦ hU_sub (C.φ.symm w).2 (Or.inl ⟨a, h.symm⟩)⟩
    · right; rintro _ ⟨w, hw, rfl⟩; rw [hcl hbP]
      exact ⟨hsub2 ⟨w, hw, rfl⟩, fun hm ↦ hm.elim (hS_sub w hw).1
        fun h ↦ hU_sub (C.φ.symm w).2 (Or.inl ⟨b, h.symm⟩)⟩
  let ax : Fin 4 → Set (Metric.ball (0 : ℂ) 1) := fun i ↦ match i with
    | 0 => {w | 0 < (w : ℂ).re ∧ (w : ℂ).im = 0}
    | 1 => {w | (w : ℂ).re = 0 ∧ 0 < (w : ℂ).im}
    | 2 => {w | (w : ℂ).re < 0 ∧ (w : ℂ).im = 0}
    | 3 => {w | (w : ℂ).re = 0 ∧ (w : ℂ).im < 0}
  have h0_ne_0 : ∀ {w : Metric.ball (0 : ℂ) 1}, (w : ℂ) ≠ 0 →
      (C.φ.symm w : ℂ) ≠ crossingPoint hD x := fun {w} hw0 hEq ↦ by
    have hsub : C.φ.symm w = ⟨crossingPoint hD x, C.mem_U⟩ := Subtype.ext hEq
    exact hw0 (by rw [(C.φ.symm_apply_eq).mp hsub]; exact C.map_crossingPoint)
  have hpair_of_axes : ∀ {p q : V} (hpq : G.Adj p q) (_ : s(p, q) ∈ x.1)
      (_ : p ∈ crossingEndpoints x.1) (_ : q ∈ crossingEndpoints x.1) (i₀ i₂ : Fin 4)
      (_ : ∀ w ∈ ax i₀, (C.φ.symm w : ℂ) ≠ crossingPoint hD x ∧ (C.φ.symm w : ℂ) ∈ range (γ hpq))
      (_ : ∀ w ∈ ax i₂, (C.φ.symm w : ℂ) ≠ crossingPoint hD x ∧ (C.φ.symm w : ℂ) ∈ range (γ hpq))
      (_ : ∀ z : U, (z : ℂ) ≠ crossingPoint hD x → (z : ℂ) ∈ range (γ hpq) →
        C.φ z ∈ ax i₀ ∨ C.φ z ∈ ax i₂),
      ∃ a c : V, (a = p ∧ c = q ∨ a = q ∧ c = p) ∧
        (Subtype.val ∘ C.φ.symm) '' ax i₀ ⊆
          edgeInterior (planarizationArc hD) s(Sum.inr x, Sum.inl a) ∧
        (Subtype.val ∘ C.φ.symm) '' ax i₂ ⊆
          edgeInterior (planarizationArc hD) s(Sum.inr x, Sum.inl c) := by
    intro p q hpq hmem hp hq i₀ i₂ h0sub h2sub hcov_u
    have hcov : ∀ {a : V} (ha : a ∈ crossingEndpoints x.1), (a = p ∨ a = q) →
        ∃ w ∈ ax i₀ ∪ ax i₂, (C.φ.symm w : ℂ) ∈
          edgeInterior (planarizationArc hD) s(Sum.inr x, Sum.inl a) := by
      intro a ha ha_mem
      have haP : (planarizationGraph G ν γ).Adj (Sum.inr x) (Sum.inl a) := ha
      let α := planarizationArc hD haP
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU_open.preimage α.continuous) 0
        (by change α 0 ∈ U; rw [α.source]; exact hzU)
      let s : I := ⟨min (δ / 2) (1 / 2), le_min (by linarith) (by norm_num),
        (min_le_right _ _).trans (by norm_num)⟩
      have hs_ioo : s ∈ Ioo (0 : I) 1 := ⟨Subtype.mk_lt_mk.mpr (lt_min (by linarith) (by norm_num)),
        Subtype.mk_lt_mk.mpr ((min_le_right _ _).trans_lt (by norm_num))⟩
      have hzU' : α s ∈ U := hball (by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, show ((0 : I) : ℝ) = 0 from rfl,
          sub_zero, abs_of_pos (Subtype.mk_lt_mk.mp hs_ioo.1)]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ))
      have hz_int : α s ∈ edgeInterior (planarizationArc hD) s(Sum.inr x, Sum.inl a) := by
        rw [hDP.edgeInterior_mk haP]; exact ⟨s, hs_ioo, rfl⟩
      have hz_ne_x : α s ≠ crossingPoint hD x := fun h ↦ by
        have h' := hDP.edgeInterior_mk haP ▸ hz_int
        rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hDP.injective_arc haP)] at h'
        exact h'.2 (Or.inl h)
      have hz_rng : α s ∈ range (γ hpq) := by
        have hmem_half : (crossingHalfArc hD a x ha).symm s ∈ range (crossingHalfArc hD a x ha) :=
          ⟨unitInterval.symm s, rfl⟩
        obtain ⟨r, hr⟩ := hmem_half
        set v' := (existsUnique_crossing_partner_vertex hD.isGoodDrawing x ha).choose
        set hv' := (existsUnique_crossing_partner_vertex hD.isGoodDrawing x ha).choose_spec.1
        have heq_e : s(a, v') = s(p, q) := by
          rcases ha_mem with rfl | rfl
          · have hv_eq : v' = q :=
              (existsUnique_crossing_partner_vertex hD.isGoodDrawing x ha).unique hv' ⟨hpq, hmem⟩
            rw [hv_eq]
          · have hv_eq : v' = p :=
              (existsUnique_crossing_partner_vertex hD.isGoodDrawing x ha).unique hv'
                ⟨hpq.symm, Sym2.eq_swap ▸ hmem⟩
            rw [hv_eq, Sym2.eq_swap]
        have hsub_r : range (γ hv'.1) = range (γ hpq) := by
          rcases Sym2.eq_iff.mp heq_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · subst h1 h2; rfl
          · subst h1 h2; exact hD.isGoodDrawing.range_symm hpq
        change (crossingHalfArc hD a x ha).symm s ∈ range (γ hpq)
        rw [← hr, ← hsub_r, crossingHalfArc_def]; exact mem_range_self _
      exact ⟨C.φ ⟨α s, hzU'⟩, hcov_u ⟨α s, hzU'⟩ hz_ne_x hz_rng, by simpa using hz_int⟩
    have hdisj_pq : Disjoint (edgeInterior (planarizationArc hD) s(Sum.inr x, Sum.inl p))
        (edgeInterior (planarizationArc hD) s(Sum.inr x, Sum.inl q)) := by
      have hpP : (planarizationGraph G ν γ).Adj (Sum.inr x) (Sum.inl p) := hp
      have hqP : (planarizationGraph G ν γ).Adj (Sum.inr x) (Sum.inl q) := hq
      rw [hDP.edgeInterior_mk hpP, hDP.edgeInterior_mk hqP]
      exact hDP.disjoint_image_Ioo hpP hqP fun hEq ↦ by
        rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
        · exact hpq.ne (Sum.inl.inj h)
        · exact Sum.inr_ne_inl h
    rcases haxis_conn (ax i₀) (isPreconnected_openHalfAxis i₀) hpq hmem hp hq h0sub with
      h0p | h0q <;>
      rcases haxis_conn (ax i₂) (isPreconnected_openHalfAxis i₂) hpq hmem hp hq h2sub with h2p | h2q
    · obtain ⟨w, hw | hw, hin⟩ := hcov hq (Or.inr rfl)
      · exact (Set.disjoint_left.mp hdisj_pq (h0p ⟨w, hw, rfl⟩) hin).elim
      · exact (Set.disjoint_left.mp hdisj_pq (h2p ⟨w, hw, rfl⟩) hin).elim
    · exact ⟨p, q, Or.inl ⟨rfl, rfl⟩, h0p, h2q⟩
    · exact ⟨q, p, Or.inr ⟨rfl, rfl⟩, h0q, h2p⟩
    · obtain ⟨w, hw | hw, hin⟩ := hcov hp (Or.inl rfl)
      · exact (Set.disjoint_left.mp hdisj_pq hin (h0q ⟨w, hw, rfl⟩)).elim
      · exact (Set.disjoint_left.mp hdisj_pq hin (h2q ⟨w, hw, rfl⟩)).elim
  obtain ⟨a, c, hac_or, ha_sub, hc_sub⟩ := hpair_of_axes h02 hx02 h0_end h2_end 0 2
    (fun w hw ↦ ⟨h0_ne_0 (fun h ↦ by simp [ax, h] at hw),
      (C.mem_range_02_iff (C.φ.symm w)).mpr (by rw [C.φ.apply_symm_apply]; exact hw.2)⟩)
    (fun w hw ↦ ⟨h0_ne_0 (fun h ↦ by simp [ax, h] at hw),
      (C.mem_range_02_iff (C.φ.symm w)).mpr (by rw [C.φ.apply_symm_apply]; exact hw.2)⟩)
    (fun z hzx hz02 ↦ by
      have him0 := (C.mem_range_02_iff z).mp hz02
      have hre_ne : (C.φ z : ℂ).re ≠ 0 := fun hre0 ↦ hzx (congrArg Subtype.val
        (C.φ.injective (Subtype.ext ((Complex.ext hre0 him0).trans C.map_crossingPoint.symm))))
      exact (lt_or_gt_of_ne hre_ne).elim (fun h ↦ Or.inr ⟨h, him0⟩) (fun h ↦ Or.inl ⟨h, him0⟩))
  obtain ⟨b, d, hbd_or, hb_sub, hd_sub⟩ := hpair_of_axes h13 hx13 h1_end h3_end 1 3
    (fun w hw ↦ ⟨h0_ne_0 (fun h ↦ by simp [ax, h] at hw),
      (C.mem_range_13_iff (C.φ.symm w)).mpr (by rw [C.φ.apply_symm_apply]; exact hw.1)⟩)
    (fun w hw ↦ ⟨h0_ne_0 (fun h ↦ by simp [ax, h] at hw),
      (C.mem_range_13_iff (C.φ.symm w)).mpr (by rw [C.φ.apply_symm_apply]; exact hw.1)⟩)
    (fun z hzx hz13 ↦ by
      have hre0 := (C.mem_range_13_iff z).mp hz13
      have him_ne : (C.φ z : ℂ).im ≠ 0 := fun him0 ↦ hzx (congrArg Subtype.val
        (C.φ.injective (Subtype.ext ((Complex.ext hre0 him0).trans C.map_crossingPoint.symm))))
      exact (lt_or_gt_of_ne him_ne).elim (fun h ↦ Or.inr ⟨hre0, h⟩) (fun h ↦ Or.inl ⟨hre0, h⟩))
  let u : Fin 4 → V := fun i ↦ match i with | 0 => a | 1 => b | 2 => c | 3 => d
  have hu_inj : Injective u := by
    obtain ⟨h01, h02', h03, h12, h13', h23⟩ := hne_pair
    intro i j hEq
    rcases hac_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hbd_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      fin_cases i <;> fin_cases j <;> dsimp only [u] at hEq <;> (try rfl) <;> exfalso <;> first
        | exact h01 hEq | exact h01 hEq.symm | exact h02' hEq | exact h02' hEq.symm
        | exact h03 hEq | exact h03 hEq.symm | exact h12 hEq | exact h12 hEq.symm
        | exact h13' hEq | exact h13' hEq.symm | exact h23 hEq | exact h23 hEq.symm
  have hu02 : G.Adj (u 0) (u 2) := by
    rcases hac_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [h02, h02.symm]
  have hu13 : G.Adj (u 1) (u 3) := by
    rcases hbd_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [h13, h13.symm]
  have hu_eq : x.1 = s(s(u 0, u 2), s(u 1, u 3)) := by
    rcases hac_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hbd_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx_eq
    · dsimp only [u]; rw [hx_eq, Sym2.eq_swap (a := d)]
    · dsimp only [u]; rw [hx_eq, Sym2.eq_swap (a := c)]
    · dsimp only [u]; rw [hx_eq, Sym2.eq_swap (a := c), Sym2.eq_swap (a := d)]
  have hu_end : ∀ i : Fin 4, u i ∈ crossingEndpoints x.1 := fun i ↦ by
    rcases hac_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hbd_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      fin_cases i <;> assumption
  have hU_rad : ∀ z ∈ C.U, z ≠ crossingPoint hD x →
      z ∈ (planarizationGraph G ν γ).planarDrawingSet
        (planarizationVertex hD) (planarizationArc hD) →
      ∃ i : Fin 4, z ∈ edgeInterior (planarizationArc hD) s(Sum.inr x, Sum.inl (u i)) := by
    intro z hzU' hzx hzDP
    rcases (C.mem_drawingSet_iff ⟨z, hzU'⟩).mp hzDP with him0 | hre0
    · rcases hsplit_edge hu02 (hu_eq ▸ Sym2.mem_mk_left _ _) hzU' hzx (by
        have hz02 := (C.mem_range_02_iff ⟨z, hzU'⟩).mpr him0
        rcases hac_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hz02, (hD.isGoodDrawing.range_symm h02) ▸ hz02]) with h0 | h2
      · exact ⟨0, h0⟩
      · exact ⟨2, h2⟩
    · rcases hsplit_edge hu13 (hu_eq ▸ Sym2.mem_mk_right _ _) hzU' hzx (by
        have hz13 := (C.mem_range_13_iff ⟨z, hzU'⟩).mpr hre0
        rcases hbd_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hz13, (hD.isGoodDrawing.range_symm h13) ▸ hz13]) with h1 | h3
      · exact ⟨1, h1⟩
      · exact ⟨3, h3⟩
  have hsq_lt : ∀ {x₁ y₁ : ℝ}, x₁ ^ 2 + y₁ ^ 2 < 1 → (⟨x₁, y₁⟩ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    intro x₁ y₁ h; rw [Metric.mem_ball, dist_zero_right]; by_contra! hge
    have h1 : 1 ≤ ‖(⟨x₁, y₁⟩ : ℂ)‖ ^ 2 := by nlinarith
    rw [Complex.sq_norm, Complex.normSq_apply] at h1; linarith
  let wPos : Fin 4 → Metric.ball (0 : ℂ) 1 := fun i ↦ match i with
    | 0 => ⟨⟨1 / 2, 0⟩, hsq_lt (by norm_num)⟩ | 1 => ⟨⟨0, 1 / 2⟩, hsq_lt (by norm_num)⟩
    | 2 => ⟨⟨-(1 / 2), 0⟩, hsq_lt (by norm_num)⟩ | 3 => ⟨⟨0, -(1 / 2)⟩, hsq_lt (by norm_num)⟩
  have hwPos_mem_int : ∀ i : Fin 4, (C.φ.symm (wPos i) : ℂ) ∈
      edgeInterior (planarizationArc hD) s(Sum.inr x, Sum.inl (u i)) := fun i ↦ by
    fin_cases i
    · exact ha_sub ⟨wPos 0, by simp [wPos, ax], rfl⟩
    · exact hb_sub ⟨wPos 1, by simp [wPos, ax], rfl⟩
    · exact hc_sub ⟨wPos 2, by simp [wPos, ax], rfl⟩
    · exact hd_sub ⟨wPos 3, by simp [wPos, ax], rfl⟩
  have hwPos_frontier : ∀ (i j : Fin 4), (j = i ∨ j = i - 1) →
      (C.φ.symm (wPos i) : ℂ) ∈ frontier (cellSet hD (C.quadrantCell j)) := by
    intro i j hj
    refine ⟨_root_.mem_closure_iff.mpr fun W hW hmemW ↦ ?_, fun hint ↦
      faceSet_subset_compl (C.quadrantCell j) (interior_subset hint)
        ((C.mem_drawingSet_iff (C.φ.symm (wPos i))).mpr (by
          rw [C.φ.apply_symm_apply]; fin_cases i <;> simp [wPos]))⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
      ((hW.preimage continuous_subtype_val).preimage C.φ.symm.continuous) (wPos i) hmemW
    let δ : ℝ := min (ε / 2) (1 / 4)
    have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
    have hmk : ∀ (k : Fin 4) (x₁ y₁ : ℝ) (_ : x₁ ^ 2 + y₁ ^ 2 < 1),
        (x₁ - (wPos k : ℂ).re) ^ 2 + (y₁ - (wPos k : ℂ).im) ^ 2 = δ ^ 2 →
        (⟨⟨x₁, y₁⟩, hsq_lt ‹_›⟩ : Metric.ball (0 : ℂ) 1) ∈ crossingBallQuadrant j →
        ∃ wNear : Metric.ball (0 : ℂ) 1,
          wNear ∈ crossingBallQuadrant j ∧ dist wNear (wPos k) < ε := by
      intro k x₁ y₁ h1 hsq_eq h3
      refine ⟨⟨⟨x₁, y₁⟩, hsq_lt h1⟩, h3, ?_⟩
      rw [Subtype.dist_eq, dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
      change Real.sqrt ((x₁ - (wPos k : ℂ).re) * (x₁ - (wPos k : ℂ).re) +
        (y₁ - (wPos k : ℂ).im) * (y₁ - (wPos k : ℂ).im)) < ε
      rw [← sq, ← sq, hsq_eq, Real.sqrt_sq hδ0.le]; exact hδ_lt
    have hnear_ex : ∃ wNear : Metric.ball (0 : ℂ) 1,
        wNear ∈ crossingBallQuadrant j ∧ dist wNear (wPos i) < ε := by
      rcases hj with rfl | rfl
      · fin_cases j
        · exact hmk 0 (1 / 2) δ (by nlinarith) (by simp [wPos]) ⟨by norm_num, hδ0⟩
        · exact hmk 1 (-δ) (1 / 2) (by nlinarith) (by simp [wPos]) ⟨by linarith, by norm_num⟩
        · exact hmk 2 (-(1 / 2)) (-δ) (by nlinarith) (by simp [wPos]) ⟨by norm_num, by linarith⟩
        · exact hmk 3 δ (-(1 / 2)) (by nlinarith) (by simp [wPos]) ⟨hδ0, by norm_num⟩
      · fin_cases i
        · exact hmk 0 (1 / 2) (-δ) (by nlinarith) (by simp [wPos]) ⟨by norm_num, by linarith⟩
        · exact hmk 1 δ (1 / 2) (by nlinarith) (by simp [wPos]) ⟨hδ0, by norm_num⟩
        · exact hmk 2 (-(1 / 2)) δ (by nlinarith) (by simp [wPos]) ⟨by norm_num, hδ0⟩
        · exact hmk 3 (-δ) (-(1 / 2)) (by nlinarith) (by simp [wPos]) ⟨by linarith, by norm_num⟩
    obtain ⟨wNear, hwNear_q, hwNear_dist⟩ := hnear_ex
    exact ⟨(C.φ.symm wNear : ℂ), hball hwNear_dist,
      (C.quadrant_subset_and_incident j).1 ⟨wNear, hwNear_q, rfl⟩⟩
  refine ⟨C, u, hu_inj, hu02, hu13, hu_eq, hu_end, hU_rad, fun i ↦
    ⟨⟨(C.φ.symm (wPos i) : ℂ), hwPos_mem_int i, hwPos_frontier i i (Or.inl rfl)⟩,
     ⟨(C.φ.symm (wPos i) : ℂ), hwPos_mem_int i, hwPos_frontier i (i - 1) (Or.inr rfl)⟩⟩⟩

/-- In a finite planar drawing of a connected graph with `≥ 2` vertices, if the open edge interiors
meeting `frontier (faceSet DP f)` are contained in a closed subset `Δ ⊆ DP`, then the entire
frontier `frontier (faceSet DP f)` is contained in `Δ`. -/
theorem frontier_faceSet_subset_of_edgeInterior_subset [Finite V] {H : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (hDH : H.IsPlanarDrawing ν γ) (hconn : H.Connected) (hcard : 2 ≤ Nat.card V)
    {f : ConnectedComponents ↥(H.planarDrawingSet ν γ)ᶜ} {Δ : Set ℂ} (hΔ_closed : IsClosed Δ)
    (hEdge : ∀ ⦃a b : V⦄ (hab : H.Adj a b),
      (edgeInterior γ s(a, b) ∩ frontier (faceSet (H.planarDrawingSet ν γ) f)).Nonempty →
      range (γ hab) ⊆ Δ) :
    frontier (faceSet (H.planarDrawingSet ν γ) f) ⊆ Δ := by
  let D := H.planarDrawingSet ν γ
  have hD_closed : IsClosed D := isCompact_planarDrawingSet.isClosed
  intro z hz_fr; by_contra hz_notΔ
  have hzD : z ∈ D := frontier_faceSet_subset hD_closed f hz_fr
  have hz_vert : ∃ v : V, z = ν v := by
    rw [mem_planarDrawingSet_iff] at hzD
    rcases hzD with ⟨v, rfl⟩ | ⟨a, b, hab, hzab⟩
    · exact ⟨v, rfl⟩
    · by_cases hza : z = ν a
      · exact ⟨a, hza⟩
      · by_cases hzb : z = ν b
        · exact ⟨b, hzb⟩
        · have hzioo : z ∈ edgeInterior γ s(a, b) := by
            rw [hDH.edgeInterior_mk hab,
              ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hDH.injective_arc hab)]
            exact ⟨hzab, fun hm ↦ hm.elim hza hzb⟩
          exact (hz_notΔ (hEdge hab ⟨z, hzioo, hz_fr⟩ hzab)).elim
  obtain ⟨v, rfl⟩ := hz_vert
  obtain ⟨w₀, hvw₀⟩ : ∃ w₀ : V, H.Adj v w₀ := by
    have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hwv⟩ := exists_ne v; obtain ⟨p⟩ := hconn.preconnected v w
    cases p with | nil => exact (hwv rfl).elim | cons h _ => exact ⟨_, h⟩
  let Kbad : Set ℂ := Δ ∪ ν '' {w : V | w ≠ v}
  have hv_notK : ν v ∉ Kbad := by
    rintro (h | ⟨w, hw, hEq⟩); exacts [hz_notΔ h, hw (hDH.injective_vertex hEq)]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (hΔ_closed.union ((Set.toFinite _).image ν).isClosed).isOpen_compl (ν v) hv_notK
  obtain ⟨y, hy_ball, hy_f⟩ := _root_.mem_closure_iff.mp hz_fr.1
    (Metric.ball (ν v) r) Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hy_ne : y ≠ ν v := fun hEq ↦ faceSet_subset_compl f hy_f
    (hEq ▸ mem_planarDrawingSet_iff.mpr (Or.inl ⟨v, rfl⟩))
  let ρ : ℝ := ‖y - ν v‖
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne)
  have hρ_lt : ρ < r := by simpa [ρ, Metric.mem_ball, dist_eq_norm] using hy_ball
  have hw₀_ge : r ≤ ‖ν w₀ - ν v‖ := by
    by_contra! hlt; exact hball (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
      (Or.inr ⟨w₀, hvw₀.ne.symm, rfl⟩)
  obtain ⟨t_p, -, ht_p⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1)
    (show Continuous fun t : I ↦ ‖γ hvw₀ t - ν v‖ by fun_prop).continuousOn
    (⟨by simp; linarith, by simp; linarith⟩ : ρ ∈ Icc ‖γ hvw₀ 0 - ν v‖ ‖γ hvw₀ 1 - ν v‖)
  let p := γ hvw₀ t_p
  let u_vec : ℂ := (p - ν v) / (y - ν v)
  have hu_norm : ‖u_vec‖ = 1 := by
    have hp_norm : ‖p - ν v‖ = ρ := ht_p
    rw [norm_div, hp_norm, div_self hρ_pos.ne']
  let θ_p : ℝ :=
    if 0 < Complex.arg u_vec then Complex.arg u_vec else Complex.arg u_vec + 2 * Real.pi
  have hθ_pos : 0 < θ_p := by
    dsimp only [θ_p]; split_ifs with h; exacts [h, by linarith [Complex.neg_pi_lt_arg u_vec]]
  let arc : ℝ → ℂ := fun θ ↦ ν v + (y - ν v) * Complex.exp ((θ : ℂ) * Complex.I)
  have harc_p : arc θ_p = p := by
    have hexp_raw : Complex.exp ((Complex.arg u_vec : ℂ) * Complex.I) = u_vec := by
      simpa [hu_norm] using Complex.norm_mul_exp_arg_mul_I u_vec
    have hexp : Complex.exp ((θ_p : ℂ) * Complex.I) = u_vec := by
      dsimp only [θ_p]; split_ifs
      · exact hexp_raw
      · push_cast; rw [add_mul, Complex.exp_add, show ((2 : ℂ) * Real.pi) * Complex.I =
          2 * Real.pi * Complex.I by ring, Complex.exp_two_pi_mul_I, mul_one]; exact hexp_raw
    dsimp only [arc]; rw [hexp, mul_div_cancel₀ _ (sub_ne_zero.mpr hy_ne), add_sub_cancel]
  have harc_norm : ∀ θ : ℝ, ‖arc θ - ν v‖ = ρ := fun θ ↦ by
    simp only [arc, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ρ]
  obtain ⟨θ₀, -, hqD, hq_fr⟩ := exists_first_hit_frontier hD_closed (by fun_prop : Continuous arc)
    hθ_pos (by simpa [arc] using hy_f)
    (harc_p ▸ mem_planarDrawingSet_iff.mpr (Or.inr ⟨v, w₀, hvw₀, mem_range_self t_p⟩))
  have hq_notK : arc θ₀ ∉ Kbad :=
    hball (by rw [Metric.mem_ball, dist_eq_norm, harc_norm]; exact hρ_lt)
  have hq_notV : ∀ w : V, arc θ₀ ≠ ν w := fun w hEq ↦ by
    by_cases hwv : w = v
    · have := harc_norm θ₀; rw [hEq, hwv, sub_self, norm_zero] at this; linarith
    · exact hq_notK (Or.inr ⟨w, hwv, hEq.symm⟩)
  rw [mem_planarDrawingSet_iff] at hqD
  rcases hqD with ⟨w, hw⟩ | ⟨a, b, hab, hqab⟩
  · exact hq_notV w hw.symm
  · have hq_ioo : arc θ₀ ∈ edgeInterior γ s(a, b) := by
      rw [hDH.edgeInterior_mk hab,
        ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hDH.injective_arc hab)]
      exact ⟨hqab, fun hm ↦ hm.elim (hq_notV a) (hq_notV b)⟩
    exact hq_notK (Or.inl (hEdge hab ⟨arc θ₀, hq_ioo, hq_fr⟩ hqab))

/-- Every $1$-plane drawing of an optimal $1$-planar graph is a **full-crossing $1$-plane drawing**.
-/
theorem IsOptimalOnePlanar.isFullCrossingOnePlaneDrawing [Finite V] {G : SimpleGraph V}
    (hOpt : IsOptimalOnePlanar G) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    IsFullCrossingOnePlaneDrawing G ν γ := by
  classical
  refine ⟨hD, fun x ↦ ?_⟩
  have htri := optimal_cell_boundary_triangle hOpt hD
  obtain ⟨C, u, hu_inj, h02, h13, hx_eq, hu_end, hU_rad, hax_fr⟩ :=
    exists_localCrossingAxes_ordering hD x
  let P := planarizationGraph G ν γ; let νP := planarizationVertex hD; let γP := planarizationArc hD
  have hDP : P.IsPlanarDrawing νP γP := hD.isPlanarDrawing_planarization
  let DP := P.planarDrawingSet νP γP
  have hDP_closed : IsClosed DP := isCompact_planarDrawingSet.isClosed
  obtain ⟨hP_conn, hP_br⟩ := connected_and_not_isBridge_of_isVertexConnected_two
    (hOpt.isVertexConnected_two_planarization hD)
  have hP_card2 : 2 ≤ Nat.card (V ⊕ Crossing G ν γ) := by
    have := hOpt.seven_le_card; rw [Nat.card_sum]; omega
  have hq_tri : ∀ i : Fin 4, (skeleton G ν γ).Adj (u i) (u (i + 1)) ∧
      ∀ e : Sym2 (V ⊕ Crossing G ν γ), e ∈ P.edgeSet →
        ((edgeInterior γP e ∩ frontier (cellSet hD (C.quadrantCell i))).Nonempty ↔
          e = s(Sum.inr x, Sum.inl (u i)) ∨ e = s(Sum.inr x, Sum.inl (u (i + 1))) ∨
            e = s(Sum.inl (u i), Sum.inl (u (i + 1)))) := by
    intro i
    obtain ⟨x_f, a_f, b_f, _, _, hab_f, hiff_f⟩ := htri (C.quadrantCell i)
    have hparse : ∀ {w : V},
        (s(Sum.inr x, Sum.inl w) = s(Sum.inr x_f, Sum.inl a_f) ∨
          s(Sum.inr x, Sum.inl w) = s(Sum.inr x_f, Sum.inl b_f) ∨
          s(Sum.inr x, Sum.inl w) = s(Sum.inl a_f, Sum.inl b_f)) →
        x = x_f ∧ (w = a_f ∨ w = b_f) := fun h ↦ by
      rcases h with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact ⟨Sum.inr.inj h1, Or.inl (Sum.inl.inj h2)⟩
      · exact (Sum.inr_ne_inl h1).elim
      · exact ⟨Sum.inr.inj h1, Or.inr (Sum.inl.inj h2)⟩
      · exact (Sum.inr_ne_inl h1).elim
      · exact (Sum.inr_ne_inl h1).elim
      · exact (Sum.inr_ne_inl h1).elim
    obtain ⟨rfl, hi_ab⟩ := hparse ((hiff_f _ (hu_end i)).mp (hax_fr i).1)
    have hfr_i1 : (edgeInterior γP s(Sum.inr x, Sum.inl (u (i + 1))) ∩
        frontier (cellSet hD (C.quadrantCell i))).Nonempty := by
      have h := (hax_fr (i + 1)).2; rwa [show (i + 1) - 1 = i by fin_cases i <;> decide] at h
    obtain ⟨_, hi1_ab⟩ := hparse ((hiff_f _ (hu_end (i + 1))).mp hfr_i1)
    have hne_uu : u i ≠ u (i + 1) := hu_inj.ne (by fin_cases i <;> decide)
    rcases hi_ab with rfl | rfl <;> rcases hi1_ab with hEq | hEq
    · exact (hne_uu hEq.symm).elim
    · rw [← hEq] at hab_f hiff_f; exact ⟨hab_f, hiff_f⟩
    · rw [← hEq] at hab_f hiff_f
      exact ⟨hab_f.symm, fun e he ↦ by
        rw [hiff_f e he, Sym2.eq_swap (a := Sum.inl (u (i + 1)))]; tauto⟩
    · exact (hne_uu hEq.symm).elim
  let skirt : ∀ i : Fin 4, (skeleton G ν γ).Walk (u i) (u (i + 1)) := fun i ↦
    Walk.cons (hq_tri i).1 Walk.nil
  have hskirt_list : skirtCycleList skirt = [u 0, u 1, u 2, u 3] := by
    rw [skirtCycleList_def]; simp [skirt]
  have hnodup : (skirtCycleList skirt).Nodup := by
    rw [hskirt_list]; simp [hu_inj.ne (by decide : (0 : Fin 4) ≠ 1),
      hu_inj.ne (by decide : (0 : Fin 4) ≠ 2), hu_inj.ne (by decide : (0 : Fin 4) ≠ 3),
      hu_inj.ne (by decide : (1 : Fin 4) ≠ 2), hu_inj.ne (by decide : (1 : Fin 4) ≠ 3),
      hu_inj.ne (by decide : (2 : Fin 4) ≠ 3)]
  let Γ := ChenYuPlanar.cycleCurve ν (skeletonArc γ) (skirtCycleList skirt)
  let S_x : Set ℂ := {crossingPoint hD x} ∪
    (⋃ i : Fin 4, edgeInterior γP s(Sum.inr x, Sum.inl (u i))) ∪
    (⋃ i : Fin 4, cellSet hD (C.quadrantCell i))
  have hΓ_eq : Γ = ⋃ i : Fin 4, range (γ (hq_tri i).1.1) := by
    ext z; simp only [Γ, ChenYuPlanar.mem_cycleCurve_iff, mem_iUnion, hskirt_list]
    constructor
    · rintro ⟨a, b, hab, ⟨idx, hidx, heq⟩, hz⟩
      have hidx4 : idx < 4 := by simpa using hidx
      have heq' : s(a, b) = s(u ⟨idx, hidx4⟩, u (⟨idx, hidx4⟩ + 1)) := by
        interval_cases idx <;> simpa using heq
      refine ⟨⟨idx, hidx4⟩, ?_⟩
      rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hz
      · rwa [← hD.isGoodDrawing.range_symm (hq_tri ⟨idx, hidx4⟩).1.1]
    · rintro ⟨i, hz⟩
      exact ⟨u i, u (i + 1), (hq_tri i).1, ⟨i.val, by simp, by fin_cases i <;> simp⟩, hz⟩
  have hSx_disj_Γ : Disjoint S_x Γ := Set.disjoint_left.mpr fun z hzS hzΓ ↦ by
    rw [hΓ_eq, mem_iUnion] at hzΓ; obtain ⟨j, hzj⟩ := hzΓ
    have hΓ_in_DP : z ∈ DP := mem_planarDrawingSet_iff.mpr
      (Or.inr ⟨Sum.inl (u j), Sum.inl (u (j + 1)), (hq_tri j).1, hzj⟩)
    rcases hzS with (rfl | hz_rad) | hz_cell
    · exact crossingPoint_notMem_skeleton_planarDrawingSet hD x
        (mem_planarDrawingSet_iff.mpr (Or.inr ⟨u j, u (j + 1), (hq_tri j).1, hzj⟩))
    · rw [mem_iUnion] at hz_rad; obtain ⟨i, hzi⟩ := hz_rad
      have hiP : P.Adj (Sum.inr x) (Sum.inl (u i)) := hu_end i
      have hjP : P.Adj (Sum.inl (u j)) (Sum.inl (u (j + 1))) := (hq_tri j).1
      have hne_e : s(Sum.inr x, Sum.inl (u i)) ≠ s(Sum.inl (u j), Sum.inl (u (j + 1))) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inr_ne_inl h1
      rw [hDP.edgeInterior_mk hiP] at hzi
      exact Set.disjoint_left.mp (hDP.disjoint_image_Ioo_range_of_ne hiP hjP hne_e) hzi hzj
    · rw [mem_iUnion] at hz_cell; obtain ⟨i, hzi⟩ := hz_cell
      exact faceSet_subset_compl (C.quadrantCell i) hzi hΓ_in_DP
  have hSx_open : IsOpen S_x := isOpen_iff_forall_mem_open.mpr fun z hz ↦ by
    rcases hz with (rfl | hz_rad) | hz_cell
    · refine ⟨C.U, fun w hwU ↦ ?_, C.isOpen_U, C.mem_U⟩
      by_cases hwx : w = crossingPoint hD x
      · exact Or.inl (Or.inl hwx)
      · by_cases hwD : w ∈ DP
        · obtain ⟨i, hi⟩ := hU_rad w hwU hwx hwD; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hi⟩))
        · have hne_axes := mt (C.mem_drawingSet_iff ⟨w, hwU⟩).mpr hwD; push Not at hne_axes
          have ⟨i, hi⟩ : ∃ i : Fin 4, C.φ ⟨w, hwU⟩ ∈ crossingBallQuadrant i := by
            rcases lt_or_gt_of_ne hne_axes.2 with hre | hre <;>
              rcases lt_or_gt_of_ne hne_axes.1 with him | him
            exacts [⟨2, hre, him⟩, ⟨1, hre, him⟩, ⟨3, hre, him⟩, ⟨0, hre, him⟩]
          exact Or.inr (mem_iUnion.mpr ⟨i, (C.quadrant_subset_and_incident i).1
            ⟨C.φ ⟨w, hwU⟩, hi, by simp⟩⟩)
    · rw [mem_iUnion] at hz_rad; obtain ⟨i, hzi⟩ := hz_rad
      have hiP : P.Adj (Sum.inr x) (Sum.inl (u i)) := hu_end i
      let P' := P.deleteEdges {s(Sum.inr x, Sum.inl (u i))}
      let γP' : ∀ ⦃a b⦄, P'.Adj a b → _root_.Path (νP a) (νP b) :=
        fun _ _ h ↦ γP (deleteEdges_le _ h)
      let K_other := P'.planarDrawingSet νP γP'
      have hz_notK : z ∉ K_other := fun hzK ↦ by
        rw [mem_planarDrawingSet_iff] at hzK; rw [hDP.edgeInterior_mk hiP] at hzi
        rcases hzK with ⟨r, rfl⟩ | ⟨a, b, hab, hzab⟩
        · exact hDP.vertex_notMem_image_Ioo hiP r hzi
        · exact Set.disjoint_left.mp (hDP.disjoint_image_Ioo_range_of_ne hiP (deleteEdges_le _ hab)
            (Ne.symm (deleteEdges_adj.mp hab).2)) hzi hzab
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
        isCompact_planarDrawingSet.isClosed.isOpen_compl z hz_notK
      have hDP_diff_K : ∀ w ∈ Metric.ball z r, w ∈ DP →
          w ∈ edgeInterior γP s(Sum.inr x, Sum.inl (u i)) := fun w hw hwD ↦ by
        have hw_notK : w ∉ K_other := hball hw
        rw [mem_planarDrawingSet_iff] at hwD
        rcases hwD with ⟨v, rfl⟩ | ⟨a, b, hab, hwab⟩
        · exact (hw_notK (mem_planarDrawingSet_iff.mpr (Or.inl ⟨v, rfl⟩))).elim
        · by_cases heq_e : s(a, b) = s(Sum.inr x, Sum.inl (u i))
          · rw [hDP.edgeInterior_mk hiP,
              ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hDP.injective_arc hiP)]
            refine ⟨?_, fun hm ↦ hm.elim
              (fun h ↦ hw_notK (h ▸ mem_planarDrawingSet_iff.mpr (Or.inl ⟨Sum.inr x, rfl⟩)))
              (fun h ↦ hw_notK (h ▸ mem_planarDrawingSet_iff.mpr (Or.inl ⟨Sum.inl (u i), rfl⟩)))⟩
            rcases Sym2.eq_iff.mp heq_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hwab
            · rwa [← hDP.range_symm hiP]
          · exact (hw_notK (mem_planarDrawingSet_iff.mpr
              (Or.inr ⟨a, b, deleteEdges_adj.mpr ⟨hab, heq_e⟩, hwab⟩))).elim
      refine ⟨Metric.ball z r, fun w hw ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
      by_cases hwD : w ∈ DP
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hDP_diff_K w hw hwD⟩))
      · let f_w : Cell hD := ConnectedComponents.mk ⟨w, hwD⟩
        have hw_in_fw : w ∈ cellSet hD f_w := by
          change w ∈ faceSet DP f_w; rw [faceSet_mk hwD]; exact mem_connectedComponentIn hwD
        let seg : ℝ → ℂ := fun t ↦ w + (t : ℂ) * (z - w)
        obtain ⟨t₀, ht₀, ht₀D, hz₀_fr⟩ := exists_first_hit_frontier hDP_closed
          (by fun_prop : Continuous seg) one_pos (by simpa [seg] using hw_in_fw) (by
            have : seg 1 = z := by simp [seg]
            rw [this]; rw [hDP.edgeInterior_mk hiP] at hzi
            exact mem_planarDrawingSet_iff.mpr (Or.inr ⟨_, _, hiP, image_subset_range _ _ hzi⟩))
        have hseg_t₀_ball : seg t₀ ∈ Metric.ball z r := by
          rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
          have hEq : seg t₀ - z = ((1 - t₀ : ℝ) : ℂ) * (w - z) := by
            dsimp only [seg]; push_cast; ring
          rw [hEq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr ht₀.2)]
          calc (1 - t₀) * ‖w - z‖ ≤ 1 * ‖w - z‖ :=
                mul_le_mul_of_nonneg_right (by linarith [ht₀.1]) (norm_nonneg _)
            _ < r := by linarith
        have hq_ne : C.quadrantCell i ≠ C.quadrantCell (i - 1) := fun hEq ↦ by
          have hdisj := ((hq_tri (i - 1)).2 _ (hu_end (i + 1))).mp
            (hEq ▸ ((hq_tri i).2 _ (hu_end (i + 1))).mpr (Or.inr (Or.inl rfl)))
          rw [show (i - 1) + 1 = i by fin_cases i <;> decide] at hdisj
          rcases hdisj with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact hu_inj.ne (by fin_cases i <;> decide) (Sum.inl.inj h2)
          · exact Sum.inr_ne_inl h1
          · exact hu_inj.ne (by fin_cases i <;> decide) (Sum.inl.inj h2)
          · exact Sum.inr_ne_inl h1
          · exact Sum.inr_ne_inl h1
          · exact Sum.inr_ne_inl h1
        obtain ⟨f₁, f₂, _, _, hinc⟩ := hDP.cycle_edge_faces hiP (hP_br _ hiP)
        have hf_i := (hinc _).mp (hax_fr i).1; have hf_im1 := (hinc _).mp (hax_fr i).2
        have hf_w := (hinc f_w).mp ⟨seg t₀, hDP_diff_K _ hseg_t₀_ball ht₀D, hz₀_fr⟩
        have hfw_eq : f_w = C.quadrantCell i ∨ f_w = C.quadrantCell (i - 1) := by
          rcases hf_i with h1 | h1 <;> rcases hf_im1 with h2 | h2
          · exact (hq_ne (h1.trans h2.symm)).elim
          · rcases hf_w with hw' | hw' <;> [left; right] <;> simp [hw', h1, h2]
          · rcases hf_w with hw' | hw' <;> [right; left] <;> simp [hw', h1, h2]
          · exact (hq_ne (h1.trans h2.symm)).elim
        rcases hfw_eq with hEq | hEq
        · exact Or.inr (mem_iUnion.mpr ⟨i, hEq ▸ hw_in_fw⟩)
        · exact Or.inr (mem_iUnion.mpr ⟨i - 1, hEq ▸ hw_in_fw⟩)
    · rw [mem_iUnion] at hz_cell; obtain ⟨i, hzi⟩ := hz_cell
      exact ⟨cellSet hD (C.quadrantCell i), fun w hw ↦ Or.inr (mem_iUnion.mpr ⟨i, hw⟩),
        isOpen_faceSet hDP_closed (C.quadrantCell i), hzi⟩
  have hcl_Sx : closure S_x ⊆ S_x ∪ Γ := by
    have hrad_sub : ∀ (j : Fin 4) (hjP : P.Adj (Sum.inr x) (Sum.inl (u j))),
        range (γP hjP) ⊆ S_x ∪ Γ := fun j hjP z hz ↦ by
      by_cases hzx : z = crossingPoint hD x
      · exact Or.inl (Or.inl (Or.inl hzx))
      · by_cases hzu : z = ν (u j)
        · exact Or.inr (hΓ_eq ▸ mem_iUnion.mpr ⟨j, hzu ▸ (γ (hq_tri j).1.1).source_mem_range⟩)
        · refine Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, ?_⟩)))
          rw [hDP.edgeInterior_mk hjP,
            ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hDP.injective_arc hjP)]
          exact ⟨hz, fun hm ↦ hm.elim hzx hzu⟩
    have hcl_cell : ∀ i : Fin 4, frontier (cellSet hD (C.quadrantCell i)) ⊆ S_x ∪ Γ := fun i ↦ by
      have hiP : P.Adj (Sum.inr x) (Sum.inl (u i)) := hu_end i
      have hi1P : P.Adj (Sum.inr x) (Sum.inl (u (i + 1))) := hu_end (i + 1)
      have hskP : P.Adj (Sum.inl (u i)) (Sum.inl (u (i + 1))) := (hq_tri i).1
      let Δ_i : Set ℂ := range (γP hiP) ∪ range (γP hi1P) ∪ range (γP hskP)
      have hΔ_closed : IsClosed Δ_i :=
        ((isCompact_range (γP hiP).continuous).union
          (isCompact_range (γP hi1P).continuous)).isClosed.union
          (isCompact_range (γP hskP).continuous).isClosed
      refine (frontier_faceSet_subset_of_edgeInterior_subset hDP hP_conn hP_card2 hΔ_closed
        fun a b hab hne ↦ ?_).trans (union_subset (union_subset (hrad_sub i hiP)
          (hrad_sub (i + 1) hi1P)) fun _ hz ↦ Or.inr (hΓ_eq ▸ mem_iUnion.mpr ⟨i, hz⟩))
      rcases ((hq_tri i).2 s(a, b) hab).mp hne with h | h | h
      · intro z hz; refine Or.inl (Or.inl ?_)
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hz, (hDP.range_symm hiP) ▸ hz]
      · intro z hz; refine Or.inl (Or.inr ?_)
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hz, (hDP.range_symm hi1P) ▸ hz]
      · intro z hz; refine Or.inr ?_
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hz, (hDP.range_symm hskP) ▸ hz]
    dsimp only [S_x]
    rw [closure_union, closure_union, closure_singleton, closure_iUnion_of_finite,
      closure_iUnion_of_finite]
    refine union_subset
      (union_subset (fun _ h ↦ Or.inl (Or.inl (Or.inl h))) (iUnion_subset fun i ↦ by
        have hiP : P.Adj (Sum.inr x) (Sum.inl (u i)) := hu_end i
        exact (closure_minimal (hDP.edgeInterior_mk hiP ▸ image_subset_range _ _)
          (isCompact_range (γP hiP).continuous).isClosed).trans (hrad_sub i hiP)))
      (iUnion_subset fun i ↦ by
        rw [closure_eq_self_union_frontier]
        exact union_subset (fun _ hz ↦ Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hz⟩))) (hcl_cell i))
  have hWx_sub_Sx : connectedComponentIn Γᶜ (crossingPoint hD x) ⊆ S_x :=
    isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hSx_open
      ⟨crossingPoint hD x, mem_connectedComponentIn (Set.disjoint_left.mp hSx_disj_Γ
        (Or.inl (Or.inl rfl))), Or.inl (Or.inl rfl)⟩
      fun _ ⟨hzcl, hzW⟩ ↦ (hcl_Sx hzcl).resolve_right (connectedComponentIn_subset _ _ hzW)
  refine ⟨{
    u := u, u_inj := hu_inj, adj_02 := h02, adj_13 := h13, crossing_eq := hx_eq, skirt := skirt,
    skirt_isPath := fun i ↦ Walk.IsPath.cons Walk.IsPath.nil (by
      simpa using hu_inj.ne (by fin_cases i <;> decide)),
    nodup_surroundingCycle := hnodup,
    vertex_notMem_region := fun w hw ↦ by
      rcases hWx_sub_Sx hw with (h | hrad) | hcell
      · exact crossingPoint_ne_vertex hD x w (mem_singleton_iff.mp h).symm
      · rw [mem_iUnion] at hrad; obtain ⟨i, hi⟩ := hrad
        have hiP : P.Adj (Sum.inr x) (Sum.inl (u i)) := hu_end i
        rw [hDP.edgeInterior_mk hiP] at hi; exact hDP.vertex_notMem_image_Ioo hiP (Sum.inl w) hi
      · rw [mem_iUnion] at hcell; obtain ⟨i, hi⟩ := hcell
        exact faceSet_subset_compl (C.quadrantCell i) hi
          (mem_planarDrawingSet_iff.mpr (Or.inl ⟨Sum.inl w, rfl⟩))
    edge_disjoint_region := fun a b hab hnot_x ↦ Set.disjoint_left.mpr fun z hzioo hzW ↦ by
      have hzDP : z ∈ DP := by
        change z ∈ P.planarDrawingSet νP γP
        rw [hD.planarDrawingSet_planarization, mem_planarDrawingSet_iff]
        exact Or.inr ⟨a, b, hab, image_subset_range _ _ hzioo⟩
      rcases hWx_sub_Sx hzW with (rfl | hrad) | hcell
      · have hz_inter := crossingPoint_mem_inter hD x h02 h13 hx_eq
        have hne1 : s(a, b) ≠ s(u 0, u 2) := fun h ↦ hnot_x (hx_eq ▸ h ▸ Sym2.mem_mk_left _ _)
        have hne2 : s(a, b) ≠ s(u 1, u 3) := fun h ↦ hnot_x (hx_eq ▸ h ▸ Sym2.mem_mk_right _ _)
        have hne12 : s(u 0, u 2) ≠ s(u 1, u 3) := fun h ↦ by
          have := Sym2.mem_mk_left (u 0) (u 2); rw [h, Sym2.mem_iff] at this
          exact this.elim (hu_inj.ne (by decide)) (hu_inj.ne (by decide))
        exact Set.eq_empty_iff_forall_notMem.mp
          (hD.isSimpleDrawing.2.2 hab h02 h13 hne1 hne2 hne12) _ ⟨⟨hzioo, hz_inter.1⟩, hz_inter.2⟩
      · rw [mem_iUnion] at hrad; obtain ⟨i, hi⟩ := hrad
        have hiP : P.Adj (Sum.inr x) (Sum.inl (u i)) := hu_end i
        rw [hDP.edgeInterior_mk hiP] at hi; obtain ⟨s, hs, rfl⟩ := hi
        let v' := (existsUnique_crossing_partner_vertex hD.isGoodDrawing x (hu_end i)).choose
        have hv' :=
          (existsUnique_crossing_partner_vertex hD.isGoodDrawing x (hu_end i)).choose_spec.1
        have hsy_ioo : unitInterval.symm s ∈ Ioo (0 : I) 1 :=
          ⟨Subtype.mk_lt_mk.mpr (sub_pos.mpr (Subtype.mk_lt_mk.mp hs.2)),
            Subtype.mk_lt_mk.mpr (sub_lt_self _ (Subtype.mk_lt_mk.mp hs.1))⟩
        have hz_cv' : planarizationArc hD hiP s ∈ γ hv'.1 '' Ioo (0 : I) 1 :=
          mem_crossed_image_Ioo_of_mem_crossingHalfArc hD (hu_end i) hsy_ioo
        have hne_ab_cv : s(a, b) ≠ s(u i, v') := fun hEq ↦ hnot_x (hEq ▸ hv'.2)
        have hcross_pair : G.EdgePairCrosses ν γ s(s(u i, v'), s(a, b)) :=
          ⟨u i, v', a, b, hv'.1, hab, rfl, Ne.symm hne_ab_cv, _, hz_cv', hzioo⟩
        have hy_eq : (⟨s(s(u i, v'), s(a, b)), hcross_pair⟩ : Crossing G ν γ) = x :=
          crossing_eq_of_mem hD (Sym2.mem_mk_left _ _) hv'.2
        exact hnot_x (hy_eq ▸ Sym2.mem_mk_right _ _)
      · rw [mem_iUnion] at hcell; obtain ⟨i, hi⟩ := hcell
        exact faceSet_subset_compl (C.quadrantCell i) hi hzDP },
    fun _ ↦ rfl⟩

/-- Every optimal $1$-planar graph is full-crossing $1$-planar. -/
theorem IsOptimalOnePlanar.isFullCrossingOnePlanar [Finite V] {G : SimpleGraph V}
    (hOpt : IsOptimalOnePlanar G) : IsFullCrossingOnePlanar G := by
  obtain ⟨ν, γ, hD⟩ := hOpt.isOnePlanar
  exact ⟨ν, γ, hOpt.isFullCrossingOnePlaneDrawing hD⟩

/-- Every optimal $1$-planar graph is poppy $1$-planar. -/
theorem IsOptimalOnePlanar.isPoppyOnePlanar [Finite V] {G : SimpleGraph V}
    (hOpt : IsOptimalOnePlanar G) : IsPoppyOnePlanar G :=
  hOpt.isFullCrossingOnePlanar.isPoppyOnePlanar

end OptimalFullCrossing

/-! ### 3. Skeleton Connectivity and Locally Maximal Redrawing -/

section SkeletonConnectivity

variable {V : Type*}

/-- Every connected poppy $1$-plane drawing has a connected skeleton. -/
theorem IsPoppyOnePlaneDrawing.connected_skeleton {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} (hP : ∀ x : Crossing G ν γ, IsPoppyCrossing hD x)
    (hconn : G.Connected) : (skeleton G ν γ).Connected := by
  have hstep : ∀ ⦃a b : V⦄, G.Adj a b → (skeleton G ν γ).Reachable a b := by
    intro a b hab
    by_cases hc : IsCrossedEdge G ν γ s(a, b)
    · obtain ⟨e', hp⟩ := hc
      let x : Crossing G ν γ := ⟨s(s(a, b), e'), hp⟩
      obtain ⟨P⟩ := hP x
      have hcyc := P.isSimpleCycle_surroundingCycle
      have hmem_x : s(a, b) ∈ x.1 := Sym2.mem_mk_left _ _
      rw [P.crossing_eq, Sym2.mem_iff] at hmem_x
      have hab_C : a ∈ P.surroundingCycle ∧ b ∈ P.surroundingCycle := by
        rcases hmem_x with h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ P.u_mem_surroundingCycle 0, h2 ▸ P.u_mem_surroundingCycle 2⟩
        · exact ⟨h1 ▸ P.u_mem_surroundingCycle 2, h2 ▸ P.u_mem_surroundingCycle 0⟩
        · exact ⟨h1 ▸ P.u_mem_surroundingCycle 1, h2 ▸ P.u_mem_surroundingCycle 3⟩
        · exact ⟨h1 ▸ P.u_mem_surroundingCycle 3, h2 ▸ P.u_mem_surroundingCycle 1⟩
      obtain ⟨p₁, _, _, _, _, _, _, _⟩ := hcyc.split_at hab_C.1 hab_C.2 hab.ne
      exact ⟨p₁⟩
    · exact SimpleGraph.Adj.reachable ⟨hab, hc⟩
  have : Nonempty V := hconn.nonempty
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨w⟩ := hconn.preconnected u v
  induction w with
  | nil => exact .rfl
  | cons hab _ ih => exact (hstep hab).trans ih

/-- Every connected poppy $1$-planar graph admits a $1$-plane drawing with a connected skeleton. -/
theorem IsPoppyOnePlanar.exists_connected_skeleton {G : SimpleGraph V}
    (hP : IsPoppyOnePlanar G) (hconn : G.Connected) :
    ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      IsPoppyOnePlaneDrawing G ν γ ∧ (skeleton G ν γ).Connected := by
  obtain ⟨ν, γ, hD, hPop⟩ := hP
  exact ⟨ν, γ, ⟨hD, hPop⟩, IsPoppyOnePlaneDrawing.connected_skeleton hPop hconn⟩

/-- Every $2$-vertex-connected poppy $1$-plane drawing has a $2$-vertex-connected skeleton. -/
theorem IsPoppyOnePlaneDrawing.isVertexConnected_two_skeleton {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} (hP : ∀ x : Crossing G ν γ, IsPoppyCrossing hD x)
    (h2 : G.IsVertexConnected 2) : (skeleton G ν γ).IsVertexConnected 2 := by
  rw [isVertexConnected_iff] at h2 ⊢
  refine ⟨h2.1, fun {S} hS ↦ ?_⟩
  have hsub : S.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hS)
  have hstep : ∀ ⦃a b : V⦄ (ha : a ∈ Sᶜ) (hb : b ∈ Sᶜ), G.Adj a b →
      ((skeleton G ν γ).induce Sᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb hab
    by_cases hc : IsCrossedEdge G ν γ s(a, b)
    · obtain ⟨e', hp⟩ := hc
      let x : Crossing G ν γ := ⟨s(s(a, b), e'), hp⟩
      obtain ⟨P⟩ := hP x
      have hcyc := P.isSimpleCycle_surroundingCycle
      have hmem_x : s(a, b) ∈ x.1 := Sym2.mem_mk_left _ _
      rw [P.crossing_eq, Sym2.mem_iff] at hmem_x
      have hab_C : a ∈ P.surroundingCycle ∧ b ∈ P.surroundingCycle := by
        rcases hmem_x with h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ P.u_mem_surroundingCycle 0, h2 ▸ P.u_mem_surroundingCycle 2⟩
        · exact ⟨h1 ▸ P.u_mem_surroundingCycle 2, h2 ▸ P.u_mem_surroundingCycle 0⟩
        · exact ⟨h1 ▸ P.u_mem_surroundingCycle 1, h2 ▸ P.u_mem_surroundingCycle 3⟩
        · exact ⟨h1 ▸ P.u_mem_surroundingCycle 3, h2 ▸ P.u_mem_surroundingCycle 1⟩
      obtain ⟨p₁, p₂, _, _, hdisjV, _, _, _⟩ := hcyc.split_at hab_C.1 hab_C.2 hab.ne
      by_cases hp1 : ∀ z ∈ p₁.support, z ∈ Sᶜ
      · exact ⟨p₁.induce Sᶜ hp1⟩
      · push Not at hp1
        obtain ⟨z₀, hz₀_supp, hz₀_S⟩ := hp1
        have hp2 : ∀ z ∈ p₂.support, z ∈ Sᶜ := by
          intro z hz_supp hz_S
          have hzz₀ : z = z₀ := hsub hz_S (not_not.mp hz₀_S)
          subst hzz₀
          rcases hdisjV z hz₀_supp hz_supp with rfl | rfl
          · exact ha hz_S
          · exact hb hz_S
        exact ⟨p₂.induce Sᶜ hp2⟩
    · exact SimpleGraph.Adj.reachable ⟨hab, hc⟩
  intro u v
  obtain ⟨w⟩ := h2.2 hS u v
  induction w with
  | nil => exact .rfl
  | @cons a b c hab _ ih => exact (hstep a.2 b.2 hab).trans ih

/-- In every $1$-plane drawing of an optimal $1$-planar graph, the skeleton is $2$-vertex-connected.
-/
theorem IsOptimalOnePlanar.isVertexConnected_two_skeleton [Finite V] {G : SimpleGraph V}
    (hOpt : IsOptimalOnePlanar G) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    (skeleton G ν γ).IsVertexConnected 2 :=
  IsPoppyOnePlaneDrawing.isVertexConnected_two_skeleton
    (hOpt.isFullCrossingOnePlaneDrawing hD).isPoppyOnePlaneDrawing.2
    hOpt.isVertexConnected_two

/-- A $1$-plane drawing `(ν, γ)` of `G` is **locally maximal** if for every pair of crossing edges
`s(u, v)` and `s(w, y)`, the four endpoints `u, v, w, y` induce a $K_4$ in `G` (equivalently all
four cross-pairs `u w, u y, v w, v y` are adjacent in `G`). -/
def IsLocallyMaximalOnePlaneDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  IsOnePlaneDrawing G ν γ ∧
    ∀ ⦃u v w y : V⦄, G.Adj u v → G.Adj w y → G.EdgePairCrosses ν γ s(s(u, v), s(w, y)) →
      G.Adj u w ∧ G.Adj u y ∧ G.Adj v w ∧ G.Adj v y

/-- Definitional expansion of `IsLocallyMaximalOnePlaneDrawing`. -/
theorem isLocallyMaximalOnePlaneDrawing_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    IsLocallyMaximalOnePlaneDrawing G ν γ = (IsOnePlaneDrawing G ν γ ∧
      ∀ ⦃u v w y : V⦄, G.Adj u v → G.Adj w y → G.EdgePairCrosses ν γ s(s(u, v), s(w, y)) →
        G.Adj u w ∧ G.Adj u y ∧ G.Adj v w ∧ G.Adj v y) := rfl

@[simp, grind =]
theorem isLocallyMaximalOnePlaneDrawing_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    IsLocallyMaximalOnePlaneDrawing G ν γ ↔ IsOnePlaneDrawing G ν γ ∧
      ∀ ⦃u v w y : V⦄, G.Adj u v → G.Adj w y → G.EdgePairCrosses ν γ s(s(u, v), s(w, y)) →
        G.Adj u w ∧ G.Adj u y ∧ G.Adj v w ∧ G.Adj v y := Iff.rfl

/-- A simple graph `G` is **locally maximal $1$-planar** if it admits a locally maximal $1$-plane
drawing. -/
def IsLocallyMaximalOnePlanar (G : SimpleGraph V) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    IsLocallyMaximalOnePlaneDrawing G ν γ

/-- Definitional expansion of `IsLocallyMaximalOnePlanar`. -/
theorem isLocallyMaximalOnePlanar_def (G : SimpleGraph V) :
    IsLocallyMaximalOnePlanar G =
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        IsLocallyMaximalOnePlaneDrawing G ν γ := rfl

@[simp, grind =]
theorem isLocallyMaximalOnePlanar_iff {G : SimpleGraph V} :
    IsLocallyMaximalOnePlanar G ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        IsLocallyMaximalOnePlaneDrawing G ν γ := Iff.rfl

/-- Every locally maximal $1$-planar graph is $1$-planar. -/
theorem IsLocallyMaximalOnePlanar.isOnePlanar {G : SimpleGraph V}
    (h : IsLocallyMaximalOnePlanar G) : IsOnePlanar G :=
  let ⟨ν, γ, hD, _⟩ := h; ⟨ν, γ, hD⟩


end SkeletonConnectivity

end Papers.arxiv_2412_18595
