module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17820.ConstrainedClaims

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Global Neighborhood-Partition Bounds and Claim 4.7 Counterexample

Section 4 global vertex/edge-counting bounds of Xu and Zhou (`arXiv:2406.17820`, lines 754–799)
for a `DCC₁`-free graph `G` (under standard Lean axioms):

* Five-part partition of `Y = Finset.univ \ insert u X` into `partY0`, `partY0Prime`, `partY1`,
  `partY2Prime`, and `partY2`, vertex-count decomposition `card_eq_one_add_parts`, and
  `crossEdgeCount_partX0Star_eq`.
* Global cross-edge bound `\eqref{ex0y12}`
  (`crossEdgeCount_partX0Prime_partX1_partX2Center_partY_le`) and its sharp `-1` refinement
  (`crossEdgeCount_partX0Prime_partX1_partX2Center_partY_add_one_le`).
* Global inequalities `\eqref{eq1}` (`crossEdgeCount_partX0Star_partY0_ge`), `\eqref{ex0y0}`
  (`two_mul_partX0Star_add_three_mul_partY0_le`), and the `-1` slack bound
  (`part_eq1_slack_of_partX0Prime_nonempty`).
* Explicit 6-vertex `DCC₁`-free counterexample (`claim47CounterexampleGraph`,
  `exists_not_hasDCC1_claim47_counterexample`) showing Claim 4.7 requires the
  sibling `v' ∈ X₁` exception on `N_Y(v₀) \ {w}`.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph
open scoped Matrix

/-! ### 1. Five-Part `Y`-Partition, Vertex Count, and `e(X₀*, Y) = e(X₀*, Y₀)` -/

section YPartitionGlobal

private lemma crossEdgeCount_sdiff_subset_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C : Finset V) (hC : C ⊆ B)
    (hzero : ∀ w ∈ B \ C, ∀ v ∈ A, ¬ G.Adj v w) :
    crossEdgeCount G A B = crossEdgeCount G A C := by
  have h0 : crossEdgeCount G A (B \ C) = 0 := (crossEdgeCount_eq_sum_degIn_right G _ _).trans <|
    Finset.sum_eq_zero fun w hw ↦ degIn_eq_zero_iff.mpr fun v hv hvw ↦ hzero w hw v hv hvw.symm
  conv_lhs => rw [← Finset.sdiff_union_of_subset hC,
    crossEdgeCount_union_right G _ disjoint_sdiff_self_left, h0, zero_add]

private lemma crossEdgeCount_biUnion_left {V ι : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset ι) (f : ι → Finset V)
    (hs : Set.PairwiseDisjoint (s : Set ι) f) (T : Finset V) :
    crossEdgeCount G (s.biUnion f) T = ∑ i ∈ s, crossEdgeCount G (f i) T := by
  classical simp_rw [crossEdgeCount_eq_sum_degIn_left]; exact Finset.sum_biUnion hs

private lemma mem_partX2PendantTwo_of_adj_partY2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) {u w a : V}
    (hw : w ∈ partY2 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)))
    (ha : a ∈ G.neighborFinset u) (haw : G.Adj a w) :
    a ∈ partX2PendantTwo G (G.neighborFinset u) := by
  obtain ⟨hwY, v, hvP2, hvw⟩ := mem_partY2_iff.mp hw
  obtain ⟨c, hcC, v', hv'P2, hne, _, hfc, _, _⟩ := exists_other_pendant_of_mem_partX2PendantTwo
    (isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u) hvP2
  have hvc : G.Adj v c := (Finset.mem_filter.mp (hfc ▸ Finset.mem_insert_self v {v'})).2.symm
  have hv'c : G.Adj v' c :=
    (Finset.mem_filter.mp (hfc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))).2.symm
  rcases Finset.mem_insert.mp (filter_adj_subset_of_mem_partX2PendantTwo hDCC1 hvP2 hv'P2 hne
      ⟨c, hcC, hvc, hv'c⟩ hwY hvw (Finset.mem_filter.mpr ⟨ha, haw.symm⟩)) with rfl | ha'
  exacts [hvP2, (Finset.mem_singleton.mp ha') ▸ hv'P2]

/-- Pairwise disjointness of the five `Y`-parts `partY0`, `partY0Prime`, `partY1`, `partY2Prime`,
and `partY2` when `G` is `DCC₁`-free. -/
theorem disjoint_partY_five {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (u : V) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    Disjoint (partY0 G X Y) (partY0Prime G X Y) ∧ Disjoint (partY0 G X Y) (partY1 G X Y) ∧
    Disjoint (partY0 G X Y) (partY2Prime G X Y) ∧ Disjoint (partY0 G X Y) (partY2 G X Y) ∧
    Disjoint (partY0Prime G X Y) (partY1 G X Y) ∧
    Disjoint (partY0Prime G X Y) (partY2Prime G X Y) ∧
    Disjoint (partY0Prime G X Y) (partY2 G X Y) ∧ Disjoint (partY1 G X Y) (partY2Prime G X Y) ∧
    Disjoint (partY1 G X Y) (partY2 G X Y) ∧ Disjoint (partY2Prime G X Y) (partY2 G X Y) := by
  intro X Y; obtain ⟨d12, d12p, d22p⟩ := disjoint_partY hDCC1 u
  have h0p : ∀ {S : Finset V}, S ⊆ partY1 G X Y ∪ partY2 G X Y ∪ partY2Prime G X Y →
      Disjoint (partY0Prime G X Y) S := fun hS ↦ Finset.disjoint_left.mpr fun _ hp h ↦
    (Finset.mem_sdiff.mp (partY0Prime_subset_sdiff hp)).2 (hS h)
  refine ⟨Finset.disjoint_left.mpr fun _ h0 h ↦ (mem_partY0_iff.mp h0).2.2.2.2 h,
    Finset.disjoint_left.mpr fun _ h0 h ↦ (mem_partY0_iff.mp h0).2.1 h,
    Finset.disjoint_left.mpr fun _ h0 h ↦ (mem_partY0_iff.mp h0).2.2.2.1 h,
    Finset.disjoint_left.mpr fun _ h0 h ↦ (mem_partY0_iff.mp h0).2.2.1 h,
    h0p (Finset.subset_union_left.trans Finset.subset_union_left), h0p Finset.subset_union_right,
    h0p (Finset.subset_union_right.trans Finset.subset_union_left), d12p, d12, d22p.symm⟩

/-- `Y` decomposes as the union of `partY0`, `partY0Prime`, `partY1`, `partY2Prime`, and
`partY2`. -/
theorem partY_union_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) :
    partY0 G X Y ∪ partY0Prime G X Y ∪ partY1 G X Y ∪ partY2Prime G X Y ∪ partY2 G X Y = Y := by
  ext w; simp only [Finset.mem_union, mem_partY0_iff]
  refine ⟨fun h ↦ ?_, fun hw ↦ by tauto⟩
  rcases h with (((h | h) | h) | h) | h
  exacts [h.1, (Finset.mem_sdiff.mp (partY0Prime_subset_sdiff h)).1,
    partY1_subset h, partY2Prime_subset h, partY2_subset h]

/-- Cardinality decomposition of `Y` across `partY0`, `partY0Prime`, `partY1`, `partY2Prime`, and
`partY2`. -/
theorem card_partY_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (u : V) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    Y.card = (partY0 G X Y).card + (partY0Prime G X Y).card + (partY1 G X Y).card +
      (partY2Prime G X Y).card + (partY2 G X Y).card := by
  intro X Y
  obtain ⟨d00p, d01, d02p, d02, d0p1, d0p2p, d0p2, d12p, d12, d2p2⟩ := disjoint_partY_five hDCC1 u
  conv_lhs => rw [← partY_union_eq G X Y]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d02, d0p2⟩, d12⟩, d2p2⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨d02p, d0p2p⟩, d12p⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d01, d0p1⟩),
    Finset.card_union_of_disjoint d00p]

/-- Global vertex-count identity across all `X`-parts and `Y`-parts. -/
theorem card_eq_one_add_parts {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (u : V) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    Fintype.card V = 1 + (partX0Star G X Y).card + (partX0Prime G X Y).card +
      (partX1 G X).card + (partX2 G X).card + (partX3 G X).card + (partY0 G X Y).card +
      (partY0Prime G X Y).card + (partY1 G X Y).card + (partY2Prime G X Y).card +
      (partY2 G X Y).card := by
  intro X Y
  rw [show Fintype.card V = (insert u X ∪ Y).card by
      rw [Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ],
    Finset.card_union_of_disjoint Finset.disjoint_sdiff,
    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
    card_eq_sum_card_partX G X, card_partX0_eq G X Y, card_partY_eq hDCC1 u]
  dsimp only [X, Y]; omega

/-- Every neighbor in `Y` of `partX0Star G X Y` lies in `partY0 G X Y`. -/
theorem crossEdgeCount_partX0Star_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (u : V) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    crossEdgeCount G (partX0Star G X Y) Y =
      crossEdgeCount G (partX0Star G X Y) (partY0 G X Y) := by
  intro X Y
  refine crossEdgeCount_sdiff_subset_eq G _ Y (partY0 G X Y) partY0_subset fun w hw x hx hxw ↦ ?_
  obtain ⟨hwY, hw_not0⟩ := Finset.mem_sdiff.mp hw
  obtain ⟨hx0, hx_not0p⟩ := mem_partX0Star_iff.mp hx; have hxX := (mem_partX0_iff.mp hx0).1
  have hmem := partY_union_eq G X Y ▸ hwY; simp only [Finset.mem_union] at hmem
  rcases hmem with (((hw0 | hw0p) | hw1) | hw2p) | hw2
  · exact hw_not0 hw0
  · obtain ⟨hx_deg, _⟩ := degIn_X_eq_one_of_mem_partY0Prime hDCC1 hw0p
    obtain ⟨_, x', hx', hx'w⟩ := mem_partY0Prime_iff_adj_partX0Prime.mp hw0p
    rw [degIn_apply] at hx_deg
    exact hx_not0p (Finset.card_le_one.mp hx_deg.le x (Finset.mem_filter.mpr ⟨hxX, hxw.symm⟩) x'
      (Finset.mem_filter.mpr ⟨(mem_partX0_iff.mp (partX0Prime_subset_partX0 hx')).1, hx'w.symm⟩) ▸
      hx')
  · obtain ⟨_, v, hv1, hvw⟩ := mem_partY1_iff.mp hw1
    exact hx_not0p (mem_partX0Prime_iff.mpr
      ⟨v, Finset.mem_union_left _ hv1, mem_partXOf_iff.mpr ⟨hx0, w, hwY, hvw, hxw⟩⟩)
  · obtain ⟨_, c, hcC, hcw⟩ := mem_partY2Prime_iff.mp hw2p
    exact hx_not0p (mem_partX0Prime_iff.mpr
      ⟨c, Finset.mem_union_right _ hcC, mem_partXOf_iff.mpr ⟨hx0, w, hwY, hcw, hxw⟩⟩)
  · exact (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp
      (mem_partX2PendantTwo_of_adj_partY2 hDCC1 hw2 hxX hxw)).1).2.1 hx0

end YPartitionGlobal

/-! ### 2. Global Cross-Edge Bound `\eqref{ex0y12}` and Sharp `-1` Refinement -/

section GlobalEx0Y12

private def compX1 {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Finset (Finset V) := (partX1 G X).image fun v ↦ insert v (X.filter (G.Adj v))

private lemma mem_compX1_self_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X P : Finset V} (hP : P ∈ compX1 G X) :
    (∀ w ∈ P, w ∈ partX1 G X ∧ insert w (X.filter (G.Adj w)) = P) ∧
      ∃ v ∈ partX1 G X, ∃ v' ∈ partX1 G X, G.Adj v v' ∧ P = {v, v'} := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨v', ⟨hv'X, hvv'⟩, _⟩ := existsUnique_adj_of_mem_partX1 hv
  obtain ⟨hv'1, hfv, hfv'⟩ := mem_partX1_of_mem_partX1_adj hv hv'X hvv'
  have hPeq : insert v (X.filter (G.Adj v)) = {v, v'} := by rw [hfv]
  refine ⟨fun w hw ↦ ?_, v, hv, v', hv'1, hvv', hPeq⟩
  rcases Finset.mem_insert.mp (hPeq ▸ hw) with rfl | hw'
  · exact ⟨hv, rfl⟩
  · rw [Finset.mem_singleton.mp hw']; exact ⟨hv'1, by rw [hfv', Finset.pair_comm v' v, hPeq]⟩

private lemma pairwiseDisjoint_compX1 {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) :
    Set.PairwiseDisjoint (compX1 G X : Set (Finset V)) id := fun _ h₁ _ h₂ hne ↦
  Finset.disjoint_left.mpr fun w hw1 hw2 ↦ hne <|
    ((mem_compX1_self_eq h₁).1 w hw1).2.symm.trans ((mem_compX1_self_eq h₂).1 w hw2).2

private lemma biUnion_compX1_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) : (compX1 G X).biUnion id = partX1 G X := by
  ext w; simp only [Finset.mem_biUnion, id_eq]
  exact ⟨fun ⟨P, hP, hw⟩ ↦ ((mem_compX1_self_eq hP).1 w hw).1, fun hw ↦ ⟨insert w
    (X.filter (G.Adj w)), Finset.mem_image.mpr ⟨w, hw, rfl⟩, Finset.mem_insert_self _ _⟩⟩

private lemma exists_ordered_pair_of_mem_compX1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) {u : V} {P : Finset V}
    (hP : P ∈ compX1 G (G.neighborFinset u)) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    ∃ v ∈ partX1 G X, ∃ v' ∈ partX1 G X, G.Adj v v' ∧ P = {v, v'} ∧
      partXOf G X Y v' ⊆ partXOf G X Y v ∧ P.biUnion (partXOf G X Y) = partXOf G X Y v := by
  intro X Y; obtain ⟨_, v₀, hv₀, v₁, hv₁, h01, hPeq⟩ := mem_compX1_self_eq hP
  have hbi : ∀ a b : V, partXOf G X Y b ⊆ partXOf G X Y a →
      ({a, b} : Finset V).biUnion (partXOf G X Y) = partXOf G X Y a := fun a b hsub ↦ by
    ext z; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨_, hc, hz⟩ ↦ hc.elim (· ▸ hz) (fun h ↦ hsub (h ▸ hz)), fun hz ↦ ⟨a, .inl rfl, hz⟩⟩
  rcases partXOf_subset_or_subset_of_mem_partX1 hDCC1 hv₀ hv₁ h01 with hsub | hsub
  · exact ⟨v₁, hv₁, v₀, hv₀, h01.symm, hPeq.trans (Finset.pair_comm v₀ v₁), hsub,
      (hPeq.trans (Finset.pair_comm v₀ v₁)) ▸ hbi v₁ v₀ hsub⟩
  · exact ⟨v₀, hv₀, v₁, hv₁, h01, hPeq, hsub, hPeq ▸ hbi v₀ v₁ hsub⟩

private lemma partX0_disjoint_partX1 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} : Disjoint (partX0 G X) (partX1 G X) := Finset.disjoint_left.mpr fun _ h0 h1 ↦
  by have := (mem_partX0_iff.mp h0).2; have := (mem_partX1_iff.mp h1).2.1; omega
private lemma partX0_disjoint_partX2Center {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} : Disjoint (partX0 G X) (partX2Center G X) :=
  Finset.disjoint_left.mpr fun _ h0 h2 ↦ (mem_partX2_iff.mp (mem_partX2Center_iff.mp h2).1).2.1 h0
private lemma partX1_disjoint_partX2Center {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} : Disjoint (partX1 G X) (partX2Center G X) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (mem_partX2_iff.mp (mem_partX2Center_iff.mp h2).1).2.2.1 h1

private lemma disjoint_partXOf_compX1 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (u : V) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    Set.PairwiseDisjoint (compX1 G X : Set (Finset V)) (fun P ↦ P.biUnion (partXOf G X Y)) := by
  intro X Y P₁ hP₁ P₂ hP₂ hne
  obtain ⟨v₁, hv₁, _, _, _, hPeq₁, _, hbi₁⟩ := exists_ordered_pair_of_mem_compX1 hDCC1 hP₁
  obtain ⟨v₂, hv₂, _, _, _, hPeq₂, _, hbi₂⟩ := exists_ordered_pair_of_mem_compX1 hDCC1 hP₂
  have hdisj := pairwiseDisjoint_compX1 G X hP₁ hP₂ hne
  have hv₁_mem : v₁ ∈ P₁ := hPeq₁ ▸ Finset.mem_insert_self _ _
  have hv₂_mem : v₂ ∈ P₂ := hPeq₂ ▸ Finset.mem_insert_self _ _
  have hnadj : ¬ G.Adj v₁ v₂ := fun hadj ↦ Finset.disjoint_left.mp hdisj
    (((mem_compX1_self_eq hP₁).1 v₁ hv₁_mem).2 ▸ Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨(mem_partX1_iff.mp hv₂).1, hadj⟩)) hv₂_mem
  dsimp only [Function.onFun, X, Y] at hbi₁ hbi₂ ⊢; rw [hbi₁, hbi₂]
  exact disjoint_partXOf_of_not_adj hDCC1 (Finset.mem_union_left _ hv₁)
    (Finset.mem_union_left _ hv₂) (fun h ↦ Finset.disjoint_left.mp hdisj hv₁_mem (h ▸ hv₂_mem))
    hnadj

private lemma partX0Prime_partition_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (u : V) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    partX0Prime G X Y =
        (compX1 G X).biUnion (fun P ↦ P.biUnion (partXOf G X Y)) ∪
          (partX2Center G X).biUnion (partXOf G X Y) ∧
      (partX0Prime G X Y).card =
        (∑ P ∈ compX1 G X, (P.biUnion (partXOf G X Y)).card) +
          ∑ c ∈ partX2Center G X, (partXOf G X Y c).card ∧
      Disjoint ((compX1 G X).biUnion fun P ↦ P.biUnion (partXOf G X Y))
        ((partX2Center G X).biUnion (partXOf G X Y)) ∧
      Set.PairwiseDisjoint (partX2Center G X : Set V) (partXOf G X Y) := by
  intro X Y
  have h2pd : Set.PairwiseDisjoint (partX2Center G X : Set V) (partXOf G X Y) :=
    fun _ hc₁ _ hc₂ hne ↦ disjoint_partXOf_of_not_adj hDCC1 (Finset.mem_union_right _ hc₁)
      (Finset.mem_union_right _ hc₂) hne
      (not_adj_of_mem_partX2Center (isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u) hc₁ hc₂)
  have hEq : partX0Prime G X Y = (compX1 G X).biUnion (fun P ↦ P.biUnion (partXOf G X Y)) ∪
      (partX2Center G X).biUnion (partXOf G X Y) := by
    ext z; simp only [mem_partX0Prime_iff, Finset.mem_union, Finset.mem_biUnion]
    refine ⟨fun ⟨v, hv, hz⟩ ↦ hv.elim (fun hv1 ↦ ?_) (fun hv2 ↦ .inr ⟨v, hv2, hz⟩),
      fun h ↦ h.elim (fun ⟨P, hP, v, hvP, hz⟩ ↦
        ⟨v, .inl ((mem_compX1_self_eq hP).1 v hvP).1, hz⟩) fun ⟨c, hc, hz⟩ ↦ ⟨c, .inr hc, hz⟩⟩
    obtain ⟨P, hP, hvP⟩ := Finset.mem_biUnion.mp (biUnion_compX1_eq G X ▸ hv1)
    exact .inl ⟨P, hP, v, hvP, hz⟩
  have hdisjU : Disjoint ((compX1 G X).biUnion fun P ↦ P.biUnion (partXOf G X Y))
      ((partX2Center G X).biUnion (partXOf G X Y)) := Finset.disjoint_left.mpr fun _ hL hR ↦ by
    obtain ⟨P, hP, h1⟩ := Finset.mem_biUnion.mp hL; obtain ⟨c, hc, h2⟩ := Finset.mem_biUnion.mp hR
    obtain ⟨v, hv, _, _, _, _, _, hbi⟩ := exists_ordered_pair_of_mem_compX1 hDCC1 hP
    have hnadj : ¬ G.Adj v c := fun hvc ↦ Finset.disjoint_left.mp partX1_disjoint_partX2Center
      (mem_partX1_of_mem_partX1_adj hv (mem_partX2_iff.mp (mem_partX2Center_iff.mp hc).1).1 hvc).1
      hc
    let hdisj := disjoint_partXOf_of_not_adj hDCC1 (Finset.mem_union_left _ hv)
      (Finset.mem_union_right _ hc)
      (fun h ↦ Finset.disjoint_left.mp partX1_disjoint_partX2Center (h ▸ hv) hc) hnadj
    rw [show P.biUnion (partXOf G X Y) = partXOf G X Y v from hbi] at h1
    exact Finset.disjoint_left.mp hdisj h1 h2
  refine ⟨hEq, ?_, hdisjU, h2pd⟩
  rw [hEq, Finset.card_union_of_disjoint hdisjU,
    Finset.card_biUnion (disjoint_partXOf_compX1 hDCC1 u), Finset.card_biUnion h2pd]

private def compY1 {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (Y P : Finset V) :
    Finset V := Y.filter fun w ↦ ∃ v ∈ P, G.Adj v w

private lemma compY1_pair_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (v v' : V) :
    compY1 G Y {v, v'} = Y.filter (G.Adj v) ∪ Y.filter (G.Adj v') := by
  ext w; simp only [compY1, Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨fun ⟨hw, x, hx, hxw⟩ ↦ hx.elim (fun h ↦ .inl ⟨hw, h ▸ hxw⟩) (fun h ↦ .inr ⟨hw, h ▸ hxw⟩),
    fun h ↦ h.elim (fun ⟨hw, hvw⟩ ↦ ⟨hw, v, .inl rfl, hvw⟩)
      (fun ⟨hw, hv'w⟩ ↦ ⟨hw, v', .inr rfl, hv'w⟩)⟩

private lemma sum_card_compY1_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (u : V) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    ∑ P ∈ compX1 G X, (compY1 G Y P).card ≤ (partY1 G X Y).card := by
  intro X Y
  have hdisj : Set.PairwiseDisjoint (compX1 G X : Set (Finset V)) (compY1 G Y) :=
    fun P₁ hP₁ P₂ hP₂ hne ↦ Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      obtain ⟨_, v₁, hv₁, v₁', hv₁', hv₁₁', hPeq₁⟩ := mem_compX1_self_eq hP₁
      obtain ⟨hwY, x₁, hx₁, hx₁w⟩ := Finset.mem_filter.mp hw₁
      obtain ⟨_, x₂, hx₂, hx₂w⟩ := Finset.mem_filter.mp hw₂
      have hx₂_part := ((mem_compX1_self_eq hP₂).1 x₂ hx₂).1
      have hsub : X.filter (G.Adj w) \ {v₁, v₁'} ⊆ partX0 G X := by
        rcases Finset.mem_insert.mp (hPeq₁ ▸ hx₁) with rfl | hx₁'
        · exact filter_adj_sdiff_subset_partX0_of_mem_partX1 hDCC1 hv₁ hv₁' hv₁₁' hwY hx₁w
        · rw [Finset.mem_singleton.mp hx₁'] at hx₁w; rw [Finset.pair_comm v₁ v₁']
          exact filter_adj_sdiff_subset_partX0_of_mem_partX1 hDCC1 hv₁' hv₁ hv₁₁'.symm hwY hx₁w
      have hx₂_in : x₂ ∈ ({v₁, v₁'} : Finset V) := by_contra fun hx₂_not ↦
        Finset.disjoint_left.mp partX0_disjoint_partX1 (hsub (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨(mem_partX1_iff.mp hx₂_part).1, hx₂w.symm⟩, hx₂_not⟩)) hx₂_part
      exact Finset.disjoint_left.mp (pairwiseDisjoint_compX1 G X hP₁ hP₂ hne)
        (hPeq₁ ▸ hx₂_in) hx₂
  rw [← Finset.card_biUnion hdisj]; refine Finset.card_le_card fun w hw ↦ ?_
  obtain ⟨P, hP, hwP⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨hwY, v, hvP, hvw⟩ := Finset.mem_filter.mp hwP
  exact mem_partY1_iff.mpr ⟨hwY, v, ((mem_compX1_self_eq hP).1 v hvP).1, hvw⟩

private lemma crossEdgeCount_compX1_partY1_union_partY2Prime_eq {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) {u : V}
    {P : Finset V} (hP : P ∈ compX1 G (G.neighborFinset u)) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    crossEdgeCount G P (partY1 G X Y ∪ partY2Prime G X Y) +
        crossEdgeCount G (P.biUnion (partXOf G X Y)) (partY1 G X Y ∪ partY2Prime G X Y) =
      crossEdgeCount G (P ∪ P.biUnion (partXOf G X Y)) (partY1 G X Y) := by
  intro X Y
  obtain ⟨v, hv, v', hv', hvv', _, _, hbi⟩ := exists_ordered_pair_of_mem_compX1 hDCC1 hP
  have hdisj : Disjoint P (P.biUnion (partXOf G X Y)) := Finset.disjoint_left.mpr fun w hwP hwB ↦
    let ⟨_, _, hwx⟩ := Finset.mem_biUnion.mp hwB
    Finset.disjoint_left.mp partX0_disjoint_partX1 (partXOf_subset_partX0 hwx)
      ((mem_compX1_self_eq hP).1 w hwP).1
  rw [← crossEdgeCount_union_left G hdisj]
  refine crossEdgeCount_sdiff_subset_eq G _ _ _ Finset.subset_union_left fun z hz a ha haz ↦ ?_
  obtain ⟨hzU, hz_not1⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨hzY, c, hcC, hcz⟩ :=
    mem_partY2Prime_iff.mp ((Finset.mem_union.mp hzU).elim (absurd · hz_not1) id)
  rcases Finset.mem_union.mp ha with haP | haX
  · exact hz_not1 (mem_partY1_iff.mpr ⟨hzY, a, ((mem_compX1_self_eq hP).1 a haP).1, haz⟩)
  · rw [hbi] at haX; obtain ⟨_, w, hwY, hvw, haw⟩ := mem_partXOf_iff.mp haX
    have hsub := (filter_adj_subset_of_mem_partXOf_partX1 hDCC1 hv (mem_partX1_iff.mp hv').1 hvv'
      haX hwY hvw haw hzY haz
      (fun h ↦ hz_not1 (mem_partY1_iff.mpr ⟨hzY, v, hv, h ▸ hvw⟩))).2.2 hz_not1
    have hca : c = a := Finset.mem_singleton.mp (hsub (Finset.mem_filter.mpr
      ⟨(mem_partX2_iff.mp (mem_partX2Center_iff.mp hcC).1).1, hcz.symm⟩))
    exact Finset.disjoint_left.mp partX0_disjoint_partX2Center
      (partXOf_subset_partX0 haX) (hca ▸ hcC)

private lemma crossEdgeCount_compX1_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) {u : V} {P : Finset V}
    (hP : P ∈ compX1 G (G.neighborFinset u)) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    crossEdgeCount G (P ∪ P.biUnion (partXOf G X Y)) (partY1 G X Y) ≤
      2 * (compY1 G Y P).card + (P.biUnion (partXOf G X Y)).card := by
  intro X Y
  obtain ⟨v, hv, v', hv', hvv', hPeq, _, hbi⟩ := exists_ordered_pair_of_mem_compX1 hDCC1 hP
  have hle := crossEdgeCount_pair_partXOf_partY1_le hDCC1 hv hv' hvv'
  dsimp only [X, Y] at hle ⊢; rwa [← hbi, ← compY1_pair_eq, ← hPeq] at hle

private lemma sum_degIn_partX2Center_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected) {u : V}
    (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    ∑ c ∈ partX2Center G X, degIn G Y c = (partY2Prime G X Y).card := by
  intro X Y; rw [← crossEdgeCount_eq_sum_degIn_left]
  have hEq := crossEdgeCount_partX2Center_eq hDCC1 hconn hcut
  dsimp only [X, Y] at hEq ⊢; exact hEq.1.trans hEq.2

private lemma crossEdgeCount_partX0Prime_union_split {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    {u : V} (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    crossEdgeCount G (partX0Prime G X Y ∪ partX1 G X ∪ partX2Center G X) Y =
      (partY0Prime G X Y).card +
        (∑ P ∈ compX1 G X, crossEdgeCount G (P ∪ P.biUnion (partXOf G X Y)) (partY1 G X Y)) +
        ((partY2Prime G X Y).card + ∑ c ∈ partX2Center G X,
          crossEdgeCount G (partXOf G X Y c) (partY1 G X Y ∪ partY2Prime G X Y)) := by
  intro X Y
  let A := partX0Prime G X Y ∪ partX1 G X ∪ partX2Center G X
  let C := partY0Prime G X Y ∪ (partY1 G X Y ∪ partY2Prime G X Y)
  have hC : C ⊆ Y := Finset.union_subset (partY0Prime_subset_sdiff.trans Finset.sdiff_subset)
    (Finset.union_subset partY1_subset partY2Prime_subset)
  have hzero : ∀ w ∈ Y \ C, ∀ a ∈ A, ¬ G.Adj a w := fun w hw a ha haw ↦ by
    obtain ⟨hwY, hwC⟩ := Finset.mem_sdiff.mp hw; simp only [C, Finset.mem_union, not_or] at hwC
    have hmem := partY_union_eq G X Y ▸ hwY; simp only [Finset.mem_union] at hmem
    dsimp only [A] at ha
    rcases hmem with (((hw0 | hw0p) | hw1) | hw2p) | hw2
    · obtain ⟨_, hnot1, hnot2, hnot2p, hnot0p⟩ := mem_partY0_iff.mp hw0
      rcases Finset.mem_union.mp ha with ha0p1 | ha2c
      · exact (Finset.mem_union.mp ha0p1).elim
          (fun ha0p ↦ hnot0p (mem_partY0Prime_iff_adj_partX0Prime.mpr ⟨Finset.mem_sdiff.mpr
            ⟨hwY, by simp [Finset.mem_union, hnot1, hnot2, hnot2p]⟩, a, ha0p, haw⟩))
          fun ha1 ↦ hnot1 (mem_partY1_iff.mpr ⟨hwY, a, ha1, haw⟩)
      · exact hnot2p (mem_partY2Prime_iff.mpr ⟨hwY, a, ha2c, haw⟩)
    · exact hwC.1 hw0p
    · exact hwC.2.1 hw1
    · exact hwC.2.2 hw2p
    · have haX : a ∈ X := (Finset.mem_union.mp ha).elim (fun h ↦ (Finset.mem_union.mp h).elim
          (fun h0p ↦ (mem_partX0_iff.mp (partX0Prime_subset_partX0 h0p)).1)
          fun h1 ↦ (mem_partX1_iff.mp h1).1)
        fun hc ↦ (mem_partX2_iff.mp (mem_partX2Center_iff.mp hc).1).1
      have ha2 := mem_partX2PendantTwo_iff.mp
        (mem_partX2PendantTwo_of_adj_partY2 hDCC1 hw2 haX haw)
      exact (Finset.mem_union.mp ha).elim (fun h ↦ (Finset.mem_union.mp h).elim
        (fun h0p ↦ (mem_partX2_iff.mp ha2.1).2.1 (partX0Prime_subset_partX0 h0p))
        fun h1 ↦ (mem_partX2_iff.mp ha2.1).2.2.1 h1) ha2.2.1
  obtain ⟨_, _, _, _, d0p1, d0p2p, _, _, _, _⟩ := disjoint_partY_five hDCC1 u
  have hy0p : crossEdgeCount G A (partY0Prime G X Y) = (partY0Prime G X Y).card := by
    rw [crossEdgeCount_eq_sum_degIn_right]
    refine (Finset.sum_congr (g := fun _ ↦ 1) rfl fun w hw ↦ ?_).trans (by simp)
    obtain ⟨hdegX, hdeg0p⟩ := degIn_X_eq_one_of_mem_partY0Prime hDCC1 hw
    have hlo := degIn_mono G (show partX0Prime G X Y ⊆ A from
      Finset.subset_union_left.trans Finset.subset_union_left) w
    have hhi := degIn_mono G (show A ⊆ X from Finset.union_subset (Finset.union_subset
      (fun _ ha ↦ (mem_partX0_iff.mp (partX0Prime_subset_partX0 ha)).1)
      (fun _ ha ↦ (mem_partX1_iff.mp ha).1))
      (fun _ ha ↦ (mem_partX2_iff.mp (mem_partX2Center_iff.mp ha).1).1)) w
    dsimp only [X, Y] at hdegX hdeg0p hlo hhi; omega
  let T := partY1 G X Y ∪ partY2Prime G X Y
  have hdisj01 : Disjoint (partX0Prime G X Y) (partX1 G X) := Finset.disjoint_left.mpr
    fun _ h0 h1 ↦ Finset.disjoint_left.mp partX0_disjoint_partX1 (partX0Prime_subset_partX0 h0) h1
  have hdisj01_2 : Disjoint (partX0Prime G X Y ∪ partX1 G X) (partX2Center G X) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun _ h0 h2 ↦
      Finset.disjoint_left.mp partX0_disjoint_partX2Center (partX0Prime_subset_partX0 h0) h2,
      partX1_disjoint_partX2Center⟩
  have hpart0 := partX0Prime_partition_eq hDCC1 u
  have hx1_bi : crossEdgeCount G (partX1 G X) T = ∑ P ∈ compX1 G X, crossEdgeCount G P T := by
    rw [← biUnion_compX1_eq G X, crossEdgeCount_biUnion_left G _ id (pairwiseDisjoint_compX1 G X)]
    simp only [id_eq]
  have hx0_bi : crossEdgeCount G (partX0Prime G X Y) T =
      (∑ P ∈ compX1 G X, crossEdgeCount G (P.biUnion (partXOf G X Y)) T) +
      ∑ c ∈ partX2Center G X, crossEdgeCount G (partXOf G X Y c) T := by
    conv_lhs => rw [hpart0.1]
    rw [crossEdgeCount_union_left G hpart0.2.2.1,
      crossEdgeCount_biUnion_left G _ _ (disjoint_partXOf_compX1 hDCC1 u),
      crossEdgeCount_biUnion_left G _ _ hpart0.2.2.2]
  have hx2c : crossEdgeCount G (partX2Center G X) T = (partY2Prime G X Y).card := by
    have h2eq := crossEdgeCount_partX2Center_eq hDCC1 hconn hcut; dsimp only [X, Y] at h2eq ⊢
    rw [← crossEdgeCount_sdiff_subset_eq G _ Y T
      (Finset.union_subset partY1_subset partY2Prime_subset) (fun w hw v hv hvw ↦
        (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _
          (mem_partY2Prime_iff.mpr ⟨(Finset.mem_sdiff.mp hw).1, v, hv, hvw⟩))), h2eq.1, h2eq.2]
  have hsum1 : ∑ P ∈ compX1 G X, (crossEdgeCount G P T +
      crossEdgeCount G (P.biUnion (partXOf G X Y)) T) =
      ∑ P ∈ compX1 G X, crossEdgeCount G (P ∪ P.biUnion (partXOf G X Y)) (partY1 G X Y) :=
    Finset.sum_congr rfl fun P hP ↦ crossEdgeCount_compX1_partY1_union_partY2Prime_eq hDCC1 hP
  rw [crossEdgeCount_sdiff_subset_eq G A Y C hC hzero,
    crossEdgeCount_union_right G A (Finset.disjoint_union_right.mpr ⟨d0p1, d0p2p⟩), hy0p]
  dsimp only [A]; rw [crossEdgeCount_union_left G hdisj01_2, crossEdgeCount_union_left G hdisj01]
  change (partY0Prime G X Y).card + (crossEdgeCount G (partX0Prime G X Y) T +
    crossEdgeCount G (partX1 G X) T + crossEdgeCount G (partX2Center G X) T) = _
  rw [hx0_bi, hx1_bi, hx2c, ← hsum1, Finset.sum_add_distrib]; dsimp only [T]; omega

/-- Global cross-edge bound `\eqref{ex0y12}`:
`e(X₀' ∪ X₁ ∪ X₂', Y) ≤ |X₀'| + |Y₀'| + 2 * |Y₁| + 2 * |Y₂'|`. -/
theorem crossEdgeCount_partX0Prime_partX1_partX2Center_partY_le {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G)
    (hconn : G.Connected) {u : V} (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    crossEdgeCount G (partX0Prime G X Y ∪ partX1 G X ∪ partX2Center G X) Y ≤
      (partX0Prime G X Y).card + (partY0Prime G X Y).card +
        2 * (partY1 G X Y).card + 2 * (partY2Prime G X Y).card := by
  intro X Y
  have h1 := Finset.sum_le_sum fun P (hP : P ∈ compX1 G X) ↦ crossEdgeCount_compX1_le hDCC1 hP
  have h2 := Finset.sum_le_sum fun c (hc : c ∈ partX2Center G X) ↦
    crossEdgeCount_partXOf_partY1_union_partY2Prime_le hDCC1 hc
  simp only [Finset.sum_add_distrib] at h1 h2; rw [← Finset.mul_sum] at h1
  have hY1 := sum_card_compY1_le hDCC1 u; have hY2p := sum_degIn_partX2Center_eq hDCC1 hconn hcut
  have hX0p := (partX0Prime_partition_eq hDCC1 u).2.1
  have hsp := crossEdgeCount_partX0Prime_union_split hDCC1 hconn hcut
  dsimp only [X, Y] at h1 h2 hY1 hY2p hX0p hsp ⊢; omega

/-- Sharp `-1` refinement of `\eqref{ex0y12}` when `X₀'.Nonempty` and adjacent vertices in `X₁`
have disjoint `Y`-neighborhoods (or `Y₁ = ∅`). -/
theorem crossEdgeCount_partX0Prime_partX1_partX2Center_partY_add_one_le {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G)
    (hconn : G.Connected) {u : V} (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0p : (partX0Prime G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).Nonempty)
    (hdisj : partY1 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅ ∨
      ∀ v ∈ partX1 G (G.neighborFinset u), ∀ v' ∈ partX1 G (G.neighborFinset u), G.Adj v v' →
        Disjoint ((Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v))
          ((Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v'))) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    crossEdgeCount G (partX0Prime G X Y ∪ partX1 G X ∪ partX2Center G X) Y + 1 ≤
      (partX0Prime G X Y).card + (partY0Prime G X Y).card +
        2 * (partY1 G X Y).card + 2 * (partY2Prime G X Y).card := by
  intro X Y
  have hY1 := sum_card_compY1_le hDCC1 u; have hY2p := sum_degIn_partX2Center_eq hDCC1 hconn hcut
  have hX0p_part := partX0Prime_partition_eq hDCC1 u
  have hsp := crossEdgeCount_partX0Prime_union_split hDCC1 hconn hcut; rw [hX0p_part.1] at hX0p
  by_cases hC : ∃ c ∈ partX2Center G X, (partXOf G X Y c).Nonempty
  · obtain ⟨c₀, hc₀, hne₀⟩ := hC
    have h1 := Finset.sum_le_sum fun P (hP : P ∈ compX1 G X) ↦ crossEdgeCount_compX1_le hDCC1 hP
    have h2_rest := Finset.sum_le_sum fun c (hc : c ∈ (partX2Center G X).erase c₀) ↦
      crossEdgeCount_partXOf_partY1_union_partY2Prime_le hDCC1 (Finset.mem_of_mem_erase hc)
    have h2_c₀ := crossEdgeCount_partXOf_partY1_union_partY2Prime_add_one_le hDCC1 hc₀ hne₀
    have h2_lhs := Finset.add_sum_erase (partX2Center G X)
      (fun c ↦ crossEdgeCount G (partXOf G X Y c) (partY1 G X Y ∪ partY2Prime G X Y)) hc₀
    have h2_rhs := Finset.add_sum_erase (partX2Center G X)
      (fun c ↦ (partXOf G X Y c).card + degIn G Y c) hc₀
    simp only [Finset.sum_add_distrib] at h1 h2_rest h2_rhs; rw [← Finset.mul_sum] at h1
    dsimp only [X, Y] at h1 h2_rest h2_c₀ h2_lhs h2_rhs hY1 hY2p hX0p_part hsp ⊢; omega
  · push Not at hC
    have hEmpty2 : (partX2Center G X).biUnion (partXOf G X Y) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦
        let ⟨c, hc, hzc⟩ := Finset.mem_biUnion.mp hz; Finset.notMem_empty z ((hC c hc) ▸ hzc)
    rw [hEmpty2, Finset.union_empty, Finset.biUnion_nonempty] at hX0p
    obtain ⟨P₀, hP₀, hneP₀⟩ := hX0p
    obtain ⟨v₀, hv₀, v₀', hv₀', hvv₀', hPeq₀, _, hbi₀⟩ :=
      exists_ordered_pair_of_mem_compX1 hDCC1 hP₀
    rw [hbi₀] at hneP₀
    have hY1_ne : partY1 G X Y ≠ ∅ := by
      obtain ⟨_, w₀, hw₀, hv₀w₀, _⟩ := mem_partXOf_iff.mp hneP₀.choose_spec
      exact Finset.ne_empty_of_mem (mem_partY1_iff.mpr ⟨hw₀, v₀, hv₀, hv₀w₀⟩)
    have h1_rest := Finset.sum_le_sum fun P (hP : P ∈ (compX1 G X).erase P₀) ↦
      crossEdgeCount_compX1_le hDCC1 (Finset.mem_of_mem_erase hP)
    have h1_P₀ : crossEdgeCount G (P₀ ∪ P₀.biUnion (partXOf G X Y)) (partY1 G X Y) + 1 ≤
        2 * (compY1 G Y P₀).card + (P₀.biUnion (partXOf G X Y)).card := by
      have ha := crossEdgeCount_pair_partXOf_partY1_add_one_le_of_disjoint hDCC1
        hv₀ hv₀' hvv₀' hneP₀ ((hdisj.resolve_left hY1_ne) v₀ hv₀ v₀' hv₀' hvv₀')
      dsimp only [X, Y] at ha ⊢; rwa [← hbi₀, ← compY1_pair_eq, ← hPeq₀] at ha
    have h2 := Finset.sum_le_sum fun c (hc : c ∈ partX2Center G X) ↦
      crossEdgeCount_partXOf_partY1_union_partY2Prime_le hDCC1 hc
    have h1_lhs := Finset.add_sum_erase (compX1 G X)
      (fun P ↦ crossEdgeCount G (P ∪ P.biUnion (partXOf G X Y)) (partY1 G X Y)) hP₀
    have h1_rhs := Finset.add_sum_erase (compX1 G X)
      (fun P ↦ 2 * (compY1 G Y P).card + (P.biUnion (partXOf G X Y)).card) hP₀
    simp only [Finset.sum_add_distrib] at h1_rest h1_rhs h2
    simp_rw [← Finset.mul_sum] at h1_rest h1_rhs
    dsimp only [X, Y] at h1_rest h1_P₀ h1_lhs h1_rhs h2 hY1 hY2p hX0p_part hsp ⊢; omega

end GlobalEx0Y12

/-! ### 3. Global Inequalities `\eqref{eq1}`, `\eqref{ex0y0}`, and `-1` Slack `\eqref{eq1}` -/

section GlobalEq1

private lemma crossEdgeCount_X_Y_split {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    {u : V} (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    crossEdgeCount G X Y = crossEdgeCount G (partX0Star G X Y) (partY0 G X Y) +
        crossEdgeCount G (partX0Prime G X Y ∪ partX1 G X ∪ partX2Center G X) Y +
        crossEdgeCount G (partX2 G X \ partX2Center G X) Y := by
  intro X Y
  let A₀ := partX0Star G X Y; let A₁ := partX0Prime G X Y ∪ partX1 G X ∪ partX2Center G X
  let A₂ := partX2 G X \ partX2Center G X; let A₃ := partX3 G X
  obtain ⟨d01, d03, d13, d2⟩ := disjoint_partX G X
  have hsubA₀ : A₀ ⊆ partX0 G X := fun _ h ↦ (mem_partX0Star_iff.mp h).1
  have hsubA₁ : A₁ ⊆ partX0 G X ∪ partX1 G X ∪ partX2 G X := fun _ h ↦
    (Finset.mem_union.mp h).elim (fun h01 ↦ Finset.mem_union_left _ <|
      (Finset.mem_union.mp h01).elim (fun h0p ↦ Finset.mem_union_left _
        (partX0Prime_subset_partX0 h0p)) (Finset.mem_union_right _))
      fun h2c ↦ Finset.mem_union_right _ (mem_partX2Center_iff.mp h2c).1
  have hA0_A1 : Disjoint A₀ A₁ := Finset.disjoint_left.mpr fun a h0 h1 ↦
    (Finset.mem_union.mp h1).elim (fun h01 ↦ (Finset.mem_union.mp h01).elim
      (Finset.disjoint_left.mp (disjoint_partX0Star_partX0Prime G X Y) h0)
      (Finset.disjoint_left.mp d01 (hsubA₀ h0))) fun h2c ↦ Finset.disjoint_left.mp d2
        (Finset.mem_union_left _ (Finset.mem_union_left _ (hsubA₀ h0)))
        (mem_partX2Center_iff.mp h2c).1
  have hA01_A2 : Disjoint (A₀ ∪ A₁) A₂ := Finset.disjoint_left.mpr fun a h01 h2 ↦
    (Finset.mem_union.mp h01).elim (fun h0 ↦ Finset.disjoint_left.mp d2
      (Finset.mem_union_left _ (Finset.mem_union_left _ (hsubA₀ h0))) (Finset.mem_sdiff.mp h2).1)
      fun h1 ↦ (Finset.mem_union.mp h1).elim (fun h0p1 ↦ Finset.disjoint_left.mp d2
        (Finset.mem_union_left _ ((Finset.mem_union.mp h0p1).elim
          (fun h ↦ Finset.mem_union_left _ (partX0Prime_subset_partX0 h))
          (Finset.mem_union_right _))) (Finset.mem_sdiff.mp h2).1) (Finset.mem_sdiff.mp h2).2
  have hA012_A3 : Disjoint (A₀ ∪ A₁ ∪ A₂) A₃ := Finset.disjoint_left.mpr fun a h012 h3 ↦
    (Finset.mem_union.mp h012).elim (fun h01 ↦ (Finset.mem_union.mp h01).elim
      (fun h0 ↦ Finset.disjoint_left.mp d03 (hsubA₀ h0) h3)
      fun h1 ↦ ((Finset.mem_union.mp (hsubA₁ h1)).elim (fun h ↦ (Finset.mem_union.mp h).elim
        (Finset.disjoint_left.mp d03 · h3) (Finset.disjoint_left.mp d13 · h3))
        fun h2 ↦ Finset.disjoint_left.mp d2 (Finset.mem_union_right _ h3) h2))
      fun h2 ↦ Finset.disjoint_left.mp d2 (Finset.mem_union_right _ h3) (Finset.mem_sdiff.mp h2).1
  have hXeq : A₀ ∪ A₁ ∪ A₂ ∪ A₃ = X := by
    rw [← partX_union_eq G X]; ext v
    simp only [A₀, A₁, A₂, A₃, Finset.mem_union, Finset.mem_sdiff, mem_partX0Star_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ((⟨hv0, _⟩ | ((hv0p | hv1) | hv2c)) | ⟨hv2, _⟩) | hv3
      exacts [.inl (.inl (.inl hv0)), .inl (.inl (.inl (partX0Prime_subset_partX0 hv0p))),
        .inl (.inl (.inr hv1)), .inl (.inr (mem_partX2Center_iff.mp hv2c).1),
        .inl (.inr hv2), .inr hv3]
    · rcases h with ((hv0 | hv1) | hv2) | hv3
      · exact if h0p : v ∈ partX0Prime G X Y then .inl (.inl (.inr (.inl (.inl h0p))))
          else .inl (.inl (.inl ⟨hv0, h0p⟩))
      · exact .inl (.inl (.inr (.inl (.inr hv1))))
      · exact if h2c : v ∈ partX2Center G X then .inl (.inl (.inr (.inr h2c)))
          else .inl (.inr ⟨hv2, h2c⟩)
      · exact .inr hv3
  have hx3 := crossEdgeCount_partX3_eq_zero hDCC1 hconn hcut
  have h0star := crossEdgeCount_partX0Star_eq hDCC1 u
  conv_lhs => rw [← hXeq]
  rw [crossEdgeCount_union_left G hA012_A3, crossEdgeCount_union_left G hA01_A2,
    crossEdgeCount_union_left G hA0_A1]
  dsimp only [A₀, A₁, A₂, A₃, X, Y] at hx3 h0star ⊢; rw [hx3, add_zero, h0star]

private lemma two_mul_inducedEdgeCount_partX {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (u : V) :
    let X := G.neighborFinset u
    2 * inducedEdgeCount G X = (partX1 G X).card + 2 * (partX2 G X).card -
      2 * (partX2Center G X).card + 2 * (partX3 G X).card := by
  intro X; have hP4 := isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u
  have hle := three_mul_card_partX2Center_le_card_partX2 hP4
  obtain ⟨m, hm⟩ := two_dvd_card_partX1 G X
  rw [inducedEdgeCount_eq_card_edgeFinset_induce, card_edgeFinset_induce_eq_partX hP4, hm]
  dsimp only [X] at hle ⊢; omega

/-- Global inequality `\eqref{eq1}`:
`2|X₀*| + |X₀'| + |X₁| + 2|X₂'| + 3|Y₀| + 2|Y₀'| + |Y₁| + |Y₂'| + |Y₂| ≤ e(X₀*, Y₀) + 6`. -/
theorem crossEdgeCount_partX0Star_partY0_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (h5 : 5 ≤ Fintype.card V)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (hxu : 0 < x u)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    2 * (partX0Star G X Y).card + (partX0Prime G X Y).card + (partX1 G X).card +
      2 * (partX2Center G X).card + 3 * (partY0 G X Y).card + 2 * (partY0Prime G X Y).card +
      (partY1 G X Y).card + (partY2Prime G X Y).card + (partY2 G X Y).card ≤
      crossEdgeCount G (partX0Star G X Y) (partY0 G X Y) + 6 := by
  intro X Y
  have hle := three_mul_card_partX2Center_le_card_partX2
    (isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u)
  have hspec_bd := three_mul_sub_three_le_neighborhood_bound h5 hspec hx_eig hxu hx_max
  have hn := card_eq_one_add_parts hDCC1 u; have hX := card_eq_sum_card_partX G X
  have hX0 := card_partX0_eq G X Y; have heX := two_mul_inducedEdgeCount_partX hDCC1 u
  have heXY := crossEdgeCount_X_Y_split hDCC1 hconn hcut
  have hmid := crossEdgeCount_partX0Prime_partX1_partX2Center_partY_le hDCC1 hconn hcut
  have hx2 := crossEdgeCount_partX2_sdiff_center_eq hDCC1 hconn hcut
  dsimp only [X, Y] at hle hspec_bd hn hX hX0 heX heXY hmid hx2 ⊢; omega

/-- Simplified global inequality `\eqref{ex0y0}`: `2|X₀*| + 3|Y₀| ≤ e(X₀*, Y₀) + 6`. -/
theorem two_mul_partX0Star_add_three_mul_partY0_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (h5 : 5 ≤ Fintype.card V)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (hxu : 0 < x u)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    2 * (partX0Star G X Y).card + 3 * (partY0 G X Y).card ≤
      crossEdgeCount G (partX0Star G X Y) (partY0 G X Y) + 6 := by
  intro X Y
  have h := crossEdgeCount_partX0Star_partY0_ge hDCC1 hconn h5 hspec hx_eig hxu hx_max hcut
  dsimp only [X, Y] at h ⊢; omega

/-- Sharp `-1` slack bound from `\eqref{eq1}` when `X₀* = ∅`, `X₀'.Nonempty`, and adjacent
vertices in `X₁` have disjoint `Y`-neighborhoods (or `Y₁ = ∅`). -/
theorem part_eq1_slack_of_partX0Prime_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (h5 : 5 ≤ Fintype.card V)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (hxu : 0 < x u)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0s : partX0Star G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hX0p : (partX0Prime G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).Nonempty)
    (hdisj : partY1 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅ ∨
      ∀ v ∈ partX1 G (G.neighborFinset u), ∀ v' ∈ partX1 G (G.neighborFinset u), G.Adj v v' →
        Disjoint ((Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v))
          ((Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v'))) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    (partX0Prime G X Y).card + (partX1 G X).card + 2 * (partX2Center G X).card +
      3 * (partY0 G X Y).card + 2 * (partY0Prime G X Y).card + (partY1 G X Y).card +
      (partY2Prime G X Y).card + (partY2 G X Y).card ≤ 5 := by
  intro X Y
  have hle := three_mul_card_partX2Center_le_card_partX2
    (isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u)
  have hspec_bd := three_mul_sub_three_le_neighborhood_bound h5 hspec hx_eig hxu hx_max
  have hn := card_eq_one_add_parts hDCC1 u; have hX := card_eq_sum_card_partX G X
  have hX0 := card_partX0_eq G X Y; have heX := two_mul_inducedEdgeCount_partX hDCC1 u
  have heXY := crossEdgeCount_X_Y_split hDCC1 hconn hcut
  have hmid := crossEdgeCount_partX0Prime_partX1_partX2Center_partY_add_one_le
    hDCC1 hconn hcut hX0p hdisj
  have hx2 := crossEdgeCount_partX2_sdiff_center_eq hDCC1 hconn hcut
  have h00 : crossEdgeCount G (partX0Star G X Y) (partY0 G X Y) = 0 := by
    dsimp only [X, Y]; rw [hX0s, crossEdgeCount_eq_sum_degIn_left]; simp
  have h0c : (partX0Star G X Y).card = 0 := by
    dsimp only [X, Y]; rw [hX0s, Finset.card_empty]
  dsimp only [X, Y] at hle hspec_bd hn hX hX0 heX heXY hmid hx2 h00 h0c ⊢; omega

end GlobalEq1

/-! ### 4. Claim 4.7 Counterexample -/

section Claim47Counterexample

/-- The 6-vertex graph on `Fin 6` (`0=u, 1=v, 2=v', 3=v₀, 4=w, 5=z`) with edges
`{01, 02, 03, 12, 14, 34, 35, 25}` witnessing that Claim 4.7 can fail to exclude
`v'` when `v ∈ X₁`. -/
def claim47CounterexampleGraph : SimpleGraph (Fin 6) where
  Adj a b :=
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
    (a = 1 ∧ (b = 2 ∨ b = 4)) ∨ (b = 1 ∧ (a = 2 ∨ a = 4)) ∨
    (a = 2 ∧ b = 5) ∨ (b = 2 ∧ a = 5) ∨
    (a = 3 ∧ (b = 4 ∨ b = 5)) ∨ (b = 3 ∧ (a = 4 ∨ a = 5))
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by rcases h with h | h | h | h | h | h | h | h <;> omega⟩

/-- Definitional unfolding of `claim47CounterexampleGraph`. -/
lemma claim47CounterexampleGraph_def :
    claim47CounterexampleGraph.Adj = fun a b : Fin 6 ↦
      (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
      (a = 1 ∧ (b = 2 ∨ b = 4)) ∨ (b = 1 ∧ (a = 2 ∨ a = 4)) ∨
      (a = 2 ∧ b = 5) ∨ (b = 2 ∧ a = 5) ∨
      (a = 3 ∧ (b = 4 ∨ b = 5)) ∨ (b = 3 ∧ (a = 4 ∨ a = 5)) := by rfl

/-- Adjacency characterization for `claim47CounterexampleGraph`. -/
@[simp, grind =]
lemma claim47CounterexampleGraph_adj (a b : Fin 6) :
    claim47CounterexampleGraph.Adj a b ↔
      (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
      (a = 1 ∧ (b = 2 ∨ b = 4)) ∨ (b = 1 ∧ (a = 2 ∨ a = 4)) ∨
      (a = 2 ∧ b = 5) ∨ (b = 2 ∧ a = 5) ∨
      (a = 3 ∧ (b = 4 ∨ b = 5)) ∨ (b = 3 ∧ (a = 4 ∨ a = 5)) := by
  rw [claim47CounterexampleGraph_def]

/-- Decidable adjacency on `claim47CounterexampleGraph`. -/
instance instDecidableRelClaim47CounterexampleGraphAdj :
    DecidableRel claim47CounterexampleGraph.Adj := fun a b ↦ decidable_of_iff
  ((a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
    (a = 1 ∧ (b = 2 ∨ b = 4)) ∨ (b = 1 ∧ (a = 2 ∨ a = 4)) ∨
    (a = 2 ∧ b = 5) ∨ (b = 2 ∧ a = 5) ∨ (a = 3 ∧ (b = 4 ∨ b = 5)) ∨ (b = 3 ∧ (a = 4 ∨ a = 5)))
  (claim47CounterexampleGraph_adj a b).symm

/-- **Claim 4.7 counterexample**: a 6-vertex connected `DCC₁`-free graph with no
cut vertex outside `u`, vertices `v, v' ∈ X₁` with `vv' ∈ E(G)`, `v₀ ∈ X_v`, `w, z ∈ N_Y(v₀)`,
`vw ∈ E(G)`, `z ≠ w`, yet `v' ∈ N_X(z) \ {v, v₀}`. -/
theorem exists_not_hasDCC1_claim47_counterexample :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (u v v' v₀ w z : V),
      let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
      ¬ HasDCC1 G ∧ G.Connected ∧ (∀ a ≠ u, ¬ IsCutVertex G a) ∧
        v ∈ partX1 G X ∧ v' ∈ partX1 G X ∧ G.Adj v v' ∧ v₀ ∈ partXOf G X Y v ∧
        w ∈ Y.filter (G.Adj v₀) ∧ z ∈ Y.filter (G.Adj v₀) ∧ G.Adj v w ∧ z ≠ w ∧
        v' ∈ X.filter (G.Adj z) \ {v, v₀} := by
  let G := claim47CounterexampleGraph
  have hndcc : ¬ HasDCC1 G := fun h ↦ by
    obtain ⟨_, c, hc⟩ := hasDCC1_iff.mp h; obtain ⟨v, hv⟩ := isDCC1_iff.mp hc
    obtain ⟨hcyc, _⟩ := isDCC1At_iff.mp hv
    obtain ⟨s, hs4, hs⟩ := (isDCC1At_iff_exists_finset_four_neighbors hcyc hv.mem_support).mp hv
    have hdeg : G.degree v ≤ 3 := by rw [← card_neighborFinset_eq_degree]; fin_cases v <;> decide
    have hle := (Finset.card_le_card (fun w hw ↦ (mem_neighborFinset _ _ _).mpr
      (hs w hw).2)).trans (card_neighborFinset_eq_degree G v).le; omega
  have hconn : G.Connected := by
    have h0 : ∀ x : Fin 6, G.Reachable 0 x := fun x ↦ by
      fin_cases x
      exacts [Reachable.refl 0, Adj.reachable (by decide), Adj.reachable (by decide),
        Adj.reachable (by decide),
        (Adj.reachable (by decide : G.Adj 0 1)).trans (Adj.reachable (by decide : G.Adj 1 4)),
        (Adj.reachable (by decide : G.Adj 0 2)).trans (Adj.reachable (by decide : G.Adj 2 5))]
    exact ⟨fun a b ↦ (h0 a).symm.trans (h0 b)⟩
  have hcut : ∀ a ≠ (0 : Fin 6), ¬ IsCutVertex G a := fun a ha hcut ↦ by
    obtain ⟨_, x, y, hxy⟩ := isCutVertex_iff.mp hcut
    have hreach : ∀ t : {k : Fin 6 | k ≠ a},
        (G.induce {k : Fin 6 | k ≠ a}).Reachable ⟨0, ha.symm⟩ t := fun ⟨t, ht⟩ ↦ by
      have hadj : ∀ x y hx hy, G.Adj x y →
          (G.induce {k : Fin 6 | k ≠ a}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
        fun _ _ _ _ h ↦ Adj.reachable (induce_adj.mpr h)
      fin_cases t
      exacts [Reachable.refl _, hadj 0 1 ha.symm ht (by decide), hadj 0 2 ha.symm ht (by decide),
        hadj 0 3 ha.symm ht (by decide),
        if h1 : a = 1 then (hadj 0 3 ha.symm (h1 ▸ by decide) (by decide)).trans
            (hadj 3 4 (h1 ▸ by decide) ht (by decide))
          else (hadj 0 1 ha.symm (Ne.symm h1) (by decide)).trans
            (hadj 1 4 (Ne.symm h1) ht (by decide)),
        if h2 : a = 2 then (hadj 0 3 ha.symm (h2 ▸ by decide) (by decide)).trans
            (hadj 3 5 (h2 ▸ by decide) ht (by decide))
          else (hadj 0 2 ha.symm (Ne.symm h2) (by decide)).trans
            (hadj 2 5 (Ne.symm h2) ht (by decide))]
    exact hxy ((hreach x).symm.trans (hreach y))
  have hX_eq : G.neighborFinset 0 = {1, 2, 3} := by
    ext w; rw [mem_neighborFinset]; fin_cases w <;> decide
  have hY_eq : Finset.univ \ insert 0 (G.neighborFinset 0) = {4, 5} := by
    rw [hX_eq]; ext w; fin_cases w <;> decide
  have hX1 : ∀ v : Fin 6, v = 1 ∨ v = 2 → v ∈ partX1 G (G.neighborFinset 0) := by
    rintro v (rfl | rfl) <;> (rw [hX_eq, mem_partX1_iff]; refine ⟨by decide,
      by rw [degIn_apply]; decide, fun w hw haw ↦ ?_⟩; rw [degIn_apply]; fin_cases w <;>
        first | exact absurd hw (by decide) | exact absurd haw (by decide) | decide)
  exact ⟨Fin 6, inferInstance, inferInstance, G, inferInstance, 0, 1, 2, 3, 4, 5, hndcc, hconn,
    hcut, hX1 1 (.inl rfl), hX1 2 (.inr rfl), by decide,
    (by rw [hY_eq, hX_eq, mem_partXOf_iff]; exact ⟨mem_partX0_iff.mpr
      ⟨by decide, by rw [degIn_apply]; decide⟩, 4, by decide, by decide, by decide⟩),
    by rw [hY_eq]; decide, by rw [hY_eq]; decide, by decide, by decide, by rw [hX_eq]; decide⟩
end Claim47Counterexample
end Papers.arxiv_2406_17820
end
