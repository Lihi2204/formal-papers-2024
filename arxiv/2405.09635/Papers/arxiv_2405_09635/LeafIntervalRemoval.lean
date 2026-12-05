module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Michael C.
   Wigal, "On the number of $P$-free set systems for tree posets $P$", arXiv:2405.09635 (v2),
   https://arxiv.org/abs/2405.09635, DOI: https://doi.org/10.1007/s11083-025-09697-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09635.TreeHasse

/-!
# Leaf-Interval Removal in Non-Chain Graded Tree Posets (Lemma 2.7)

This module formalizes Bukh's leaf-interval removal lemma (`\label{lem:boris_decomposition}`,
Lemma 2.7) from Subsection 2.1 of `arXiv:2405.09635v2` (*On the number of $P$-free set systems for
tree posets $P$* by József Balogh, Ramon I. Garcia, and Michael C. Wigal), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2405_09635.IsUpwardLeafBranch`: upward pendant interval branch `[v, b]` rooted at
  a leaf $v$ of `SimpleGraph.hasse P` and attaching cleanly to a branching vertex `u` covering `b`.
* `Papers.arxiv_2405_09635.leaf_removal_of_isUpwardLeafBranch`: removing `[v, b]` preserves
  order-connectedness, the tree-poset property, gradedness, height, extremal elements, and lifted
  maximal chains.
* `Papers.arxiv_2405_09635.exists_isUpwardLeafBranch_self_or_dual`: every non-chain finite tree
  poset possesses an upward leaf branch in $P$ or $P^{\mathrm{op}}$.
* `Papers.arxiv_2405_09635.exists_leaf_interval_removal`: Lemma 2.7.

## Source correspondence

* `PFree_Revision.tex` (`arXiv:2405.09635v2`):
  * `\label{lem:boris_decomposition}` (lines 237–239): `exists_leaf_interval_removal`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_09635

open Finset SimpleGraph

private lemma exists_covBy_le_of_lt {P : Type*} [PartialOrder P] [Finite P]
    {x y : P} (hxy : x < y) : ∃ z : P, x ⋖ z ∧ z ≤ y := by
  let hwf : WellFounded ((· < ·) : P → P → Prop) := Finite.to_wellFoundedLT
  let S : Set P := {z : P | x < z ∧ z ≤ y}
  have hne : S.Nonempty := ⟨y, hxy, le_rfl⟩
  refine ⟨hwf.min S hne, covBy_iff_lt_and_eq_or_eq.mpr ⟨(hwf.min_mem S hne).1, fun w hxw hwm ↦ ?_⟩,
    (hwf.min_mem S hne).2⟩
  exact (eq_or_lt_of_le hxw).elim (fun h ↦ Or.inl h.symm) fun hxlt ↦
    (eq_or_lt_of_le hwm).elim Or.inr fun hwlt ↦
      False.elim (hwf.not_lt_min S ⟨hxlt, hwlt.le.trans (hwf.min_mem S hne).2⟩ hwlt)

private lemma exists_ge_covBy_of_lt {P : Type*} [PartialOrder P] [Finite P]
    {x y : P} (hxy : x < y) : ∃ z : P, x ≤ z ∧ z ⋖ y :=
  let ⟨z, hyz, hzx⟩ := exists_covBy_le_of_lt (show OrderDual.toDual y < OrderDual.toDual x
    from hxy)
  ⟨OrderDual.ofDual z, hzx, toDual_covBy_toDual_iff.mp hyz⟩

private lemma exists_lt_of_not_min {P : Type*} [PartialOrder P] {x : P} (h : ¬ IsMin x) :
    ∃ z : P, z < x := by
  by_contra! hall
  exact h fun z hzx ↦ (eq_or_lt_of_le hzx).elim (fun e ↦ e ▸ le_rfl) fun l ↦ (hall z l).elim

private lemma exists_gt_of_not_max {P : Type*} [PartialOrder P] {x : P} (h : ¬ IsMax x) :
    ∃ z : P, x < z := exists_lt_of_not_min (P := Pᵒᵈ) h

private lemma image_subtype_isMaxChain {P : Type*} [PartialOrder P] [Finite P] {S : Set P}
    [Nonempty S] (hord : S.OrdConnected)
    (hext : ∀ x : S, (IsMin x → IsMin x.1) ∧ (IsMax x → IsMax x.1))
    {M : Set S} (hM : IsMaxChain (· ≤ ·) M) : IsMaxChain (· ≤ ·) (Subtype.val '' M) := by
  obtain ⟨a₀, b₀, w₀, ha₀, hb₀, hw₀, hsupp₀⟩ := exists_isUpwardHasseWalk_of_isMaxChain hM
  let hom : SimpleGraph.hasse S →g SimpleGraph.hasse P :=
    ⟨Subtype.val, fun h ↦ by
      rw [SimpleGraph.hasse_adj] at h ⊢
      exact h.imp (covBy_subtype_iff_of_ordConnected hord).mp
        (covBy_subtype_iff_of_ordConnected hord).mp⟩
  have hsupp₁ : {z : P | z ∈ (w₀.map hom).support} = Subtype.val '' M := by
    ext z; change z ∈ (w₀.map hom).support ↔ z ∈ Subtype.val '' M
    rw [SimpleGraph.Walk.support_map, List.mem_map, ← hsupp₀]; rfl
  exact hsupp₁ ▸ (hw₀.map_subtype hord hom (fun _ ↦ rfl)).isMaxChain_support
    ((hext a₀).1 ha₀) ((hext b₀).2 hb₀)

private lemma exists_dart_crossing {V : Type*} {G : SimpleGraph V} {I : Set V} :
    ∀ {x y : V} (w : G.Walk x y), x ∈ I → y ∉ I → ∃ d ∈ w.darts, d.fst ∈ I ∧ d.snd ∉ I
  | _, _, .nil, hx, hy => False.elim (hy hx)
  | x, _, .cons hadj w', hx, hy => by
    rename_i c
    by_cases hc : c ∈ I
    · obtain ⟨d, hd, h1, h2⟩ := exists_dart_crossing w' hc hy
      exact ⟨d, List.mem_cons_of_mem _ hd, h1, h2⟩
    · exact ⟨⟨(x, c), hadj⟩, List.mem_cons_self, hx, hc⟩

private lemma walk_mem_head_or_tail {V : Type*} {G : SimpleGraph V} {a b z : V} {w : G.Walk a b}
    (hz : z ∈ w.support) : z = a ∨ z ∈ w.support.tail := by cases w <;> simp_all

/-- Characterization of an upward pendant branch `[v, b]` attaching at `u` in `P`: `v ≤ b`,
`b ⋖ u`, `v` has degree `1` in `SimpleGraph.hasse P`, every Hasse edge leaving `[v, b]` is
`(b, u)`, and `u` covers another element `z₀ ∉ [v, b]`. -/
def IsUpwardLeafBranch {P : Type*} [PartialOrder P] (v b u : P) : Prop :=
  v ≤ b ∧ b ⋖ u ∧ Nat.card ((SimpleGraph.hasse P).neighborSet v) = 1 ∧
    (∀ x ∈ Set.Icc v b, ∀ y ∉ Set.Icc v b, (SimpleGraph.hasse P).Adj x y → x = b ∧ y = u) ∧
    ∃ z₀ ∉ Set.Icc v b, z₀ ⋖ u

/-- Definitional unfolding of `IsUpwardLeafBranch`. -/
theorem isUpwardLeafBranch_def {P : Type*} [PartialOrder P] (v b u : P) :
    IsUpwardLeafBranch v b u =
      (v ≤ b ∧ b ⋖ u ∧ Nat.card ((SimpleGraph.hasse P).neighborSet v) = 1 ∧
        (∀ x ∈ Set.Icc v b, ∀ y ∉ Set.Icc v b, (SimpleGraph.hasse P).Adj x y → x = b ∧ y = u) ∧
        ∃ z₀ ∉ Set.Icc v b, z₀ ⋖ u) := by
  rfl

/-- Removing an upward leaf branch `I = Set.Icc v b` from a finite graded tree poset `P` yields
an order-connected graded tree poset `Iᶜ` of the same height whose maximal chains lift to maximal
chains of `P`. -/
theorem leaf_removal_of_isUpwardLeafBranch {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) (hgrad : IsGradedPoset P) {v b u : P} (hB : IsUpwardLeafBranch v b u) :
    let I := Set.Icc v b
    IsMin v ∧ v ∈ I ∧ u ∉ I ∧ I.ncard ≤ posetHeight P - 1 ∧
      (Iᶜ : Set P).OrdConnected ∧ IsTreePoset (Iᶜ : Set P) ∧
      IsGradedPoset (Iᶜ : Set P) ∧ posetHeight (Iᶜ : Set P) = posetHeight P ∧
      (∀ x : (Iᶜ : Set P), (IsMin x → IsMin x.1) ∧ (IsMax x → IsMax x.1)) ∧
      (∀ M : Set (Iᶜ : Set P), IsMaxChain (· ≤ ·) M → IsMaxChain (· ≤ ·) (Subtype.val '' M)) := by
  obtain ⟨hvb, hbu, hdeg, hbnd, z₀, hz₀I, hz₀u⟩ := hB
  let I := Set.Icc v b
  have huI : u ∉ I := fun h ↦ h.2.not_gt hbu.lt
  have hv_min : IsMin v := (isMin_or_isMax_of_natCard_neighborSet_le_one hdeg.le).resolve_right
    fun hmax ↦ (lt_of_le_of_lt hvb hbu.lt).not_ge (hmax (hvb.trans hbu.lt.le))
  have hch_uI : IsChain (· ≤ ·) (insert u I) := fun x hx y hy hne ↦ by
    rcases Set.mem_insert_iff.mp hx with rfl | hxI <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hyI
    · exact absurd rfl hne
    · exact Or.inr (hyI.2.trans hbu.lt.le)
    · exact Or.inl (hxI.2.trans hbu.lt.le)
    · exact isChain_Icc_of_isTreePoset hP v b hxI hyI hne
  have hnc_I : I.ncard ≤ posetHeight P - 1 := by
    have hle := ncard_le_posetHeight_of_isChain hch_uI
    rw [Set.ncard_insert_of_notMem huI (Set.toFinite _)] at hle; omega
  have : Nonempty (Iᶜ : Set P) := ⟨⟨u, huI⟩⟩
  have hconn : ((SimpleGraph.hasse P).induce Iᶜ).Connected := by
    classical
    have hreach : ∀ t : (Iᶜ : Set P), ((SimpleGraph.hasse P).induce Iᶜ).Reachable ⟨u, huI⟩ t :=
        fun t ↦ by
      let p := (hP.existsUnique_path u t.1).choose
      have hp : p.IsPath := (hP.existsUnique_path u t.1).choose_spec.1
      have hsupp : ∀ z ∈ p.support, z ∈ Iᶜ := by
        cases hp_eq : p with
        | nil => simp [huI]
        | cons hadj p' =>
          have hnd : (SimpleGraph.Walk.cons hadj p').support.Nodup := hp_eq ▸ hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          intro z hz; rcases List.mem_cons.mp hz with rfl | hzp'
          · exact huI
          · intro hzI
            obtain ⟨d, hd, hd1, hd2⟩ := exists_dart_crossing (p'.dropUntil z hzp') hzI t.2
            exact hnd.1 (SimpleGraph.Walk.support_dropUntil_subset_support p' hzp'
              ((hbnd d.fst hd1 d.snd hd2 d.adj).2 ▸
                SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts _ hd))
      exact (p.induce Iᶜ hsupp).reachable
    exact SimpleGraph.Connected.mk fun x y ↦ (hreach x).symm.trans (hreach y)
  have hord := ordConnected_of_connected_induce_hasse hP hconn
  have htree := isTreePoset_of_connected_induce_hasse hP hconn
  have hext : ∀ x : (Iᶜ : Set P), (IsMin x → IsMin x.1) ∧ (IsMax x → IsMax x.1) := fun x ↦ by
    refine ⟨fun hmin ↦ ?_, fun hmax ↦ ?_⟩
    · by_contra hnot
      obtain ⟨w, _, hwx⟩ := exists_ge_covBy_of_lt (exists_lt_of_not_min hnot).choose_spec
      by_cases hwI : w ∈ I
      · have hxu : x.1 = u := (hbnd w hwI x.1 x.2 (SimpleGraph.hasse_adj.mpr (Or.inl hwx))).2
        have hlt : (⟨z₀, hz₀I⟩ : (Iᶜ : Set P)) < x := show z₀ < x.1 from hxu ▸ hz₀u.lt
        exact absurd (hmin hlt.le) hlt.not_ge
      · exact absurd (hmin (show (⟨w, hwI⟩ : (Iᶜ : Set P)) < x from hwx.lt).le) hwx.lt.not_ge
    · by_contra hnot
      obtain ⟨w, hxw, _⟩ := exists_covBy_le_of_lt (exists_gt_of_not_max hnot).choose_spec
      by_cases hwI : w ∈ I
      · obtain ⟨rfl, hxu⟩ := hbnd w hwI x.1 x.2 (SimpleGraph.hasse_adj.mpr (Or.inr hxw))
        exact lt_asymm hbu.lt (hxu ▸ hxw.lt)
      · exact absurd (hmax (show x < (⟨w, hwI⟩ : (Iᶜ : Set P)) from hxw.lt).le) hxw.lt.not_ge
  have hall_max : ∀ M : Set (Iᶜ : Set P), IsMaxChain (· ≤ ·) M → M.ncard = posetHeight P :=
      fun M hM ↦ by
    have hm := (isGradedPoset_iff_forall_isMaxChain_ncard.mp hgrad) _
      (image_subtype_isMaxChain hord hext hM)
    rwa [Set.ncard_image_of_injective M Subtype.val_injective] at hm
  have hheight : posetHeight (Iᶜ : Set P) = posetHeight P :=
    let ⟨_, hM, hMc⟩ := exists_isMaxChain_ncard_eq_posetHeight (Iᶜ : Set P)
    hMc.symm.trans (hall_max _ hM)
  exact ⟨hv_min, ⟨le_rfl, hvb⟩, huI, hnc_I, hord, htree,
    isGradedPoset_iff_forall_isMaxChain_ncard.mpr (hheight ▸ hall_max), hheight, hext,
    fun M hM ↦ image_subtype_isMaxChain hord hext hM⟩

private def IsPendantWalk {P : Type*} [PartialOrder P] {v w : P}
    (q : (SimpleGraph.hasse P).Walk v w) : Prop :=
  q.IsPath ∧ ¬ q.Nil ∧
    ∀ x ∈ q.support, x ≠ w → ∀ y : P, (SimpleGraph.hasse P).Adj x y → y ∈ q.support

private lemma isPendantWalk_prefix {P : Type*} [PartialOrder P] (hP : IsTreePoset P)
    {v u w : P} {q₁ : (SimpleGraph.hasse P).Walk v u} {q₂ : (SimpleGraph.hasse P).Walk u w}
    (hq : IsPendantWalk (q₁.append q₂)) (hnil : ¬ q₁.Nil) : IsPendantWalk q₁ := by
  classical
  have hnd := hq.1.support_nodup
  rw [SimpleGraph.Walk.support_append, List.nodup_append] at hnd
  refine ⟨hq.1.of_append_left, hnil, fun x hx hxu y hadj ↦ ?_⟩
  have hxw : x ≠ w := fun h ↦
    (walk_mem_head_or_tail (h ▸ q₂.end_mem_support)).elim hxu (hnd.2.2 x hx x · rfl)
  have hy_all := hq.2.2 x (SimpleGraph.Walk.support_subset_support_append_left q₁ q₂ hx) hxw y hadj
  refine (List.mem_append.mp (SimpleGraph.Walk.support_append q₁ q₂ ▸ hy_all)).elim id fun htl ↦ ?_
  have hy₂ : y ∈ q₂.support := List.mem_of_mem_tail htl
  have hx_not : x ∉ (q₂.takeUntil y hy₂).support := fun hx₂ ↦
    (walk_mem_head_or_tail (SimpleGraph.Walk.support_takeUntil_subset_support q₂ hy₂ hx₂)).elim
      hxu (hnd.2.2 x hx x · rfl)
  have hy_rev := hP.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
    ((hq.1.of_append_left.dropUntil hx).reverse) (hq.1.of_append_right.takeUntil hy₂) hadj hx_not
  exact SimpleGraph.Walk.support_dropUntil_subset_support q₁ hx
    (List.mem_reverse.mp (SimpleGraph.Walk.support_reverse _ ▸ hy_rev))

private lemma isPendantWalk_of_deg_le_two {P : Type*} [PartialOrder P] [Finite P]
    {v w : P} {q : (SimpleGraph.hasse P).Walk v w} (hq : q.IsPath) (hnil : ¬ q.Nil)
    (hv : Nat.card ((SimpleGraph.hasse P).neighborSet v) = 1)
    (hdeg : ∀ x ∈ q.support, x ≠ w → Nat.card ((SimpleGraph.hasse P).neighborSet x) ≤ 2) :
    IsPendantWalk q := by
  classical
  refine ⟨hq, hnil, fun x hx hxw y hadj ↦ ?_⟩; by_contra hy_not
  by_cases hxv : x = v
  · subst hxv
    have hsub : ({y, q.snd} : Set P) ⊆ (SimpleGraph.hasse P).neighborSet x := fun z hz ↦
      (Set.mem_insert_iff.mp hz).elim (· ▸ hadj)
        fun h ↦ (Set.mem_singleton_iff.mp h) ▸ q.adj_snd hnil
    have htwo : 2 ≤ ((SimpleGraph.hasse P).neighborSet x).ncard := by
      rw [← Set.ncard_pair (fun h : y = q.snd ↦ hy_not (h ▸ q.getVert_mem_support 1))]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Nat.card_coe_set_eq] at hv; omega
  · let q₁ := q.takeUntil x hx; let q₂ := q.dropUntil x hx
    have hnil₁ : ¬ q₁.Nil := fun hn ↦ hxv
      (List.mem_singleton.mp (SimpleGraph.Walk.nil_iff_support_eq.mp hn ▸ q₁.end_mem_support))
    have hnil₂ : ¬ q₂.Nil := fun hn ↦ hxw
      (List.mem_singleton.mp (SimpleGraph.Walk.nil_iff_support_eq.mp hn ▸ q₂.end_mem_support)).symm
    let n₁ := q₁.penultimate; let n₂ := q₂.snd
    have hn₁_supp : n₁ ∈ q₁.support := q₁.getVert_mem_support (q₁.length - 1)
    have hn₂_tl : n₂ ∈ q₂.support.tail := by
      cases hq₂ : q₂ with | nil => exact absurd (hq₂ ▸ .nil) hnil₂ | cons _ _ => simp [n₂, hq₂]
    have hnd := hq.support_nodup
    rw [← SimpleGraph.Walk.take_spec q hx, SimpleGraph.Walk.support_append,
      List.nodup_append] at hnd
    have hn₁₂ : n₁ ≠ n₂ := fun h ↦ hnd.2.2 n₁ hn₁_supp n₂ hn₂_tl h
    have hyn₁ : y ≠ n₁ := fun h ↦
      hy_not (h ▸ SimpleGraph.Walk.support_takeUntil_subset_support q hx hn₁_supp)
    have hyn₂ : y ≠ n₂ := fun h ↦ hy_not
      (h ▸ SimpleGraph.Walk.support_dropUntil_subset_support q hx (List.mem_of_mem_tail hn₂_tl))
    have hsub : ({y, n₁, n₂} : Set P) ⊆ (SimpleGraph.hasse P).neighborSet x := fun z hz ↦ by
      rcases Set.mem_insert_iff.mp hz with rfl | hz'
      · exact hadj
      · exact (Set.mem_insert_iff.mp hz').elim (· ▸ (q₁.adj_penultimate hnil₁).symm)
          fun h ↦ (Set.mem_singleton_iff.mp h) ▸ q₂.adj_snd hnil₂
    have hthree : 3 ≤ ((SimpleGraph.hasse P).neighborSet x).ncard := by
      have hc : ({y, n₁, n₂} : Set P).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hyn₁, hyn₂]) (Set.toFinite _),
          Set.ncard_pair hn₁₂]
      rw [← hc]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hd := hdeg x hx hxw; rw [Nat.card_coe_set_eq] at hd; omega

private lemma upwardBranch_of_isPendantWalk_upward {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) {v w z₀ : P} {q : (SimpleGraph.hasse P).Walk v w}
    (hq : IsPendantWalk q) (hup : IsUpwardHasseWalk q)
    (hz₀_ne : z₀ ≠ q.penultimate) (hz₀w : z₀ ⋖ w) : IsUpwardLeafBranch v q.penultimate w := by
  let b := q.penultimate
  have hb_supp : b ∈ {x : P | x ∈ q.support} := q.getVert_mem_support (q.length - 1)
  rw [hup.support_eq_Icc_of_isAcyclic hP.isAcyclic] at hb_supp
  have hbw : b ⋖ w := (SimpleGraph.hasse_adj.mp (q.adj_penultimate hq.2.1)).resolve_right
    fun hwb ↦ hb_supp.2.not_gt hwb.lt
  obtain ⟨w₁, hw₁⟩ := exists_isUpwardHasseWalk_of_le hb_supp.1
  have hq_eq : w₁.concat (SimpleGraph.hasse_adj.mpr (Or.inl hbw)) = q :=
    congrArg Subtype.val ((hP.isAcyclic.subsingleton_path v w).elim
      ⟨_, (hw₁.append ((isUpwardHasseWalk_cons _ _).mpr ⟨hbw, isUpwardHasseWalk_nil w⟩)).isPath⟩
      ⟨q, hq.1⟩)
  have hI_eq : {x : P | x ∈ q.support ∧ x ≠ w} = Set.Icc v b := by
    rw [← hw₁.support_eq_Icc_of_isAcyclic hP.isAcyclic, ← hq_eq]; ext x
    simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.support_concat, List.mem_append,
      List.mem_singleton]
    exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne, fun hx ↦ ⟨Or.inl hx, fun hxw ↦
      (hxw ▸ hw₁.isChain_support.1 hx).2.not_gt hbw.lt⟩⟩
  have hvw : v ≠ w := fun h ↦ by subst h; exact hq.2.1 (SimpleGraph.Walk.isPath_iff_nil.mp hq.1)
  have hdeg_v : Nat.card ((SimpleGraph.hasse P).neighborSet v) = 1 := by
    have heq : (SimpleGraph.hasse P).neighborSet v = {q.snd} := Set.ext fun y ↦
      ⟨fun hy ↦ hP.isAcyclic.eq_snd_of_adj_start hq.1 hy (hq.2.2 v q.start_mem_support hvw y hy),
        fun hy ↦ (Set.mem_singleton_iff.mp hy) ▸ q.adj_snd hq.2.1⟩
    rw [Nat.card_coe_set_eq, heq, Set.ncard_singleton]
  refine ⟨hb_supp.1, hbw, hdeg_v, fun x hx y hy hadj ↦ ?_, z₀, fun hz₀I ↦ ?_, hz₀w⟩
  · rw [← hI_eq] at hx hy
    have hyw : y = w := by by_contra hne; exact hy ⟨hq.2.2 x hx.1 hx.2 y hadj, hne⟩
    subst hyw; exact ⟨hP.isAcyclic.eq_penultimate_of_adj_end hq.1 hadj.symm hx.1, rfl⟩
  · rw [← hI_eq] at hz₀I
    exact hz₀_ne (hP.isAcyclic.eq_penultimate_of_adj_end hq.1
      (SimpleGraph.hasse_adj.mpr (Or.inr hz₀w)) hz₀I.1)

private lemma first_downward_turn {P : Type*} [PartialOrder P] :
    ∀ {v x₁ w : P} (hadj₀ : (SimpleGraph.hasse P).Adj v x₁)
      (q_tl : (SimpleGraph.hasse P).Walk x₁ w),
      v ⋖ x₁ → ¬ IsUpwardHasseWalk (.cons hadj₀ q_tl) →
      ∃ (u z₀ : P) (q₁ : (SimpleGraph.hasse P).Walk v u)
        (hadj_t : (SimpleGraph.hasse P).Adj u z₀) (q₂ : (SimpleGraph.hasse P).Walk z₀ w),
        ¬ q₁.Nil ∧ IsUpwardHasseWalk q₁ ∧ z₀ ⋖ u ∧
        SimpleGraph.Walk.cons hadj₀ q_tl = q₁.append (.cons hadj_t q₂)
  | _, _, _, hadj₀, .nil, hvx₁, hnot =>
    False.elim (hnot ((isUpwardHasseWalk_cons _ _).mpr ⟨hvx₁, isUpwardHasseWalk_nil _⟩))
  | v, x₁, w, hadj₀, .cons hadj₁ q_tl₂, hvx₁, hnot => by
    rename_i x₂
    rcases SimpleGraph.hasse_adj.mp hadj₁ with hx₁₂ | hx₂₁
    · obtain ⟨u, z₀, q₁', hadj_t, q₂, _, hup', hz₀u, heq⟩ :=
        first_downward_turn hadj₁ q_tl₂ hx₁₂
          (fun h ↦ hnot ((isUpwardHasseWalk_cons _ _).mpr ⟨hvx₁, h⟩))
      exact ⟨u, z₀, .cons hadj₀ q₁', hadj_t, q₂, by simp,
        (isUpwardHasseWalk_cons _ _).mpr ⟨hvx₁, hup'⟩, hz₀u, by simp [heq]⟩
    · exact ⟨x₁, x₂, .cons hadj₀ .nil, hadj₁, q_tl₂, by simp,
        (isUpwardHasseWalk_cons _ _).mpr ⟨hvx₁, isUpwardHasseWalk_nil _⟩, hx₂₁, rfl⟩

private lemma turn_up_of_first_up {R : Type*} [PartialOrder R] [Finite R] (hR : IsTreePoset R)
    {s x₁ t : R} {r : (SimpleGraph.hasse R).Walk s t}
    (hr : IsPendantWalk r) (hnr : ¬ IsUpwardHasseWalk r)
    (hadj₀ : (SimpleGraph.hasse R).Adj s x₁) (r_tl : (SimpleGraph.hasse R).Walk x₁ t)
    (heq_r : r = .cons hadj₀ r_tl) (hsx₁ : s ⋖ x₁) : ∃ a b u : R, IsUpwardLeafBranch a b u := by
  obtain ⟨u, z₀, q₁, hadj_t, q₂, hnil₁, hup₁, hz₀u, heq⟩ :=
    first_downward_turn hadj₀ r_tl hsx₁ (heq_r ▸ hnr)
  have hz₀_ne : z₀ ≠ q₁.penultimate := fun h ↦ by
    have hnd := hr.1.support_nodup
    rw [heq_r, heq, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
    exact hnd.2.2 z₀ (h ▸ q₁.getVert_mem_support (q₁.length - 1)) z₀ (by simp) rfl
  exact ⟨s, q₁.penultimate, u, upwardBranch_of_isPendantWalk_upward hR
    (isPendantWalk_prefix hR ((heq_r.trans heq) ▸ hr) hnil₁) hup₁ hz₀_ne hz₀u⟩

private lemma isPendantWalk_dual {P : Type*} [PartialOrder P] {v w : P}
    {q : (SimpleGraph.hasse P).Walk v w} (hq : IsPendantWalk q) :
    IsPendantWalk (q.map (SimpleGraph.hasseDualIso (α := P)).symm.toHom) := by
  let iso := (SimpleGraph.hasseDualIso (α := P)).symm
  refine ⟨SimpleGraph.Walk.IsPath.mk' (SimpleGraph.Walk.support_map _ _ ▸
      hq.1.support_nodup.map iso.injective),
    fun hnil ↦ hq.2.1 (SimpleGraph.Walk.length_eq_zero_iff.mp
      ((SimpleGraph.Walk.length_map _ _).symm.trans
        (SimpleGraph.Walk.length_eq_zero_iff.mpr hnil))),
    fun x hx hxw y hadj ↦ ?_⟩
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hx ⊢
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  exact ⟨OrderDual.ofDual y, hq.2.2 x₀ hx₀ (fun h ↦ hxw (congrArg iso.toHom h)) _
    ((SimpleGraph.hasseDualIso (α := P)).map_rel_iff.mpr hadj), rfl⟩

private lemma isUpwardHasseWalk_dual_iff_reverse {P : Type*} [PartialOrder P] :
    ∀ {v w : P} (q : (SimpleGraph.hasse P).Walk v w),
      IsUpwardHasseWalk (q.map (SimpleGraph.hasseDualIso (α := P)).symm.toHom) ↔
        IsUpwardHasseWalk q.reverse
  | _, _, .nil => by simp
  | v, w, .cons hadj q' => by
    rename_i x₁
    simp only [SimpleGraph.Walk.map_cons, isUpwardHasseWalk_cons, SimpleGraph.Walk.reverse_cons]
    have hstep : ((SimpleGraph.hasseDualIso (α := P)).symm.toHom v : Pᵒᵈ) ⋖
        (SimpleGraph.hasseDualIso (α := P)).symm.toHom x₁ ↔ x₁ ⋖ v := toDual_covBy_toDual_iff
    rw [hstep, isUpwardHasseWalk_dual_iff_reverse q']
    refine ⟨fun ⟨hx₁v, hrev⟩ ↦ hrev.append
        ((isUpwardHasseWalk_cons _ _).mpr ⟨hx₁v, isUpwardHasseWalk_nil _⟩), fun hall ↦ ?_⟩
    rw [isUpwardHasseWalk_def] at hall ⊢
    exact ⟨hall ⟨(x₁, v), hadj.symm⟩
        (SimpleGraph.Walk.darts_append _ _ ▸ List.mem_append_right _ List.mem_cons_self),
      fun d hd ↦ hall d (SimpleGraph.Walk.darts_append _ _ ▸ List.mem_append_left _ hd)⟩

private lemma upwardBranch_of_isPendantWalk_not_mono {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) {v w : P} {q : (SimpleGraph.hasse P).Walk v w}
    (hq : IsPendantWalk q) (hnot₁ : ¬ IsUpwardHasseWalk q)
    (hnot₂ : ¬ IsUpwardHasseWalk q.reverse) :
    (∃ a b u : P, IsUpwardLeafBranch a b u) ∨ (∃ a b u : Pᵒᵈ, IsUpwardLeafBranch a b u) := by
  cases hq_eq : q with
  | nil => exact absurd (hq_eq ▸ .nil) hq.2.1
  | @cons _ x₁ _ hadj₀ q_tl =>
    rcases SimpleGraph.hasse_adj.mp hadj₀ with hvx₁ | hx₁v
    · exact Or.inl (turn_up_of_first_up hP hq hnot₁ hadj₀ q_tl hq_eq hvx₁)
    · exact Or.inr (turn_up_of_first_up ((isTreePoset_dual_iff P).mpr hP)
        (isPendantWalk_dual hq) (fun h ↦ hnot₂ ((isUpwardHasseWalk_dual_iff_reverse q).mp h))
        ((SimpleGraph.hasseDualIso (α := P)).symm.map_rel_iff.mpr hadj₀)
        (q_tl.map (SimpleGraph.hasseDualIso (α := P)).symm.toHom)
        (by simp [hq_eq]) (toDual_covBy_toDual_iff.mpr hx₁v))

private lemma farthest_leaf {P : Type*} [PartialOrder P] [Finite P] (hP : IsTreePoset P)
    (r : P) (S : Set P) (hne : S.Nonempty) (hnr : ∀ x ∈ S, x ≠ r)
    (hclosed : ∀ x ∈ S, ∀ y : P, (hadj : (SimpleGraph.hasse P).Adj x y) →
      (hP.existsUnique_path r y).choose = ((hP.existsUnique_path r x).choose).concat hadj → y ∈ S) :
    ∃ v ∈ S, Nat.card ((SimpleGraph.hasse P).neighborSet v) = 1 := by
  classical
  let p (x : P) := (hP.existsUnique_path r x).choose
  have hp : ∀ x : P, (p x).IsPath := fun x ↦ (hP.existsUnique_path r x).choose_spec.1
  obtain ⟨v, hv_fin, hv_max⟩ :=
    Finset.exists_max_image S.toFinite.toFinset (fun x ↦ (p x).length)
      (S.toFinite.toFinset_nonempty.mpr hne)
  have hvS : v ∈ S := (Set.Finite.mem_toFinset _).mp hv_fin
  have hnil : ¬ (p v).Nil := fun hn ↦ hnr v hvS
    (List.mem_singleton.mp (SimpleGraph.Walk.nil_iff_support_eq.mp hn ▸ (p v).end_mem_support))
  have hall_nb : ∀ y : P, (SimpleGraph.hasse P).Adj v y → y = (p v).penultimate := fun y hadj ↦ by
    by_cases hy : y ∈ (p v).support
    · exact hP.isAcyclic.eq_penultimate_of_adj_end (hp v) hadj hy
    · have hcat : p y = (p v).concat hadj := hP.isAcyclic.path_concat (hp v) (hp y) hadj
        (hP.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hp y) (hp v) hadj.symm hy)
      have hle := hv_max y ((Set.Finite.mem_toFinset _).mpr (hclosed v hvS y hadj hcat))
      rw [hcat, SimpleGraph.Walk.length_concat] at hle; omega
  have heq : (SimpleGraph.hasse P).neighborSet v = {(p v).penultimate} := Set.ext fun y ↦
    ⟨hall_nb y, fun hy ↦ (Set.mem_singleton_iff.mp hy) ▸ ((p v).adj_penultimate hnil).symm⟩
  exact ⟨v, hvS, by rw [Nat.card_coe_set_eq, heq, Set.ncard_singleton]⟩

/-- Every finite tree poset $P$ that is not a chain possesses an upward leaf branch either in $P$
or in $P^{\mathrm{op}}$. -/
theorem exists_isUpwardLeafBranch_self_or_dual {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) (hnotchain : ¬ IsChain (· ≤ ·) (Set.univ : Set P)) :
    (∃ v b u : P, IsUpwardLeafBranch v b u) ∨ (∃ v b u : Pᵒᵈ, IsUpwardLeafBranch v b u) := by
  classical
  let T := SimpleGraph.hasse P
  have : Fintype P := Fintype.ofFinite P
  have : Nontrivial P := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnotchain Set.subsingleton_of_subsingleton.isChain
  by_cases hbranch : ∃ w₀ : P, 3 ≤ Nat.card (T.neighborSet w₀)
  · obtain ⟨r⟩ := hP.nonempty
    let p (x : P) := (hP.existsUnique_path r x).choose
    have hp : ∀ x : P, (p x).IsPath := fun x ↦ (hP.existsUnique_path r x).choose_spec.1
    have hp_uniq : ∀ (x : P) (q : T.Walk r x), q.IsPath → q = p x :=
      fun x q hq ↦ (hP.existsUnique_path r x).choose_spec.2 q hq
    let B : Set P := {x : P | 3 ≤ Nat.card (T.neighborSet x)}
    obtain ⟨w, hw_fin, hw_max⟩ := Finset.exists_max_image B.toFinite.toFinset (fun x ↦ (p x).length)
      (B.toFinite.toFinset_nonempty.mpr hbranch)
    have hnb_card : 3 ≤ (T.neighborSet w).ncard := by
      rw [← Nat.card_coe_set_eq]; exact (Set.Finite.mem_toFinset _).mp hw_fin
    let rem1 := T.neighborSet w \ {(p w).penultimate}
    have hrem1 : 2 ≤ rem1.ncard := by
      have := Set.ncard_le_ncard (fun z hz ↦ by simp [rem1, hz] :
        T.neighborSet w ⊆ insert (p w).penultimate rem1) (Set.toFinite _)
      have := Set.ncard_insert_le (p w).penultimate rem1; omega
    obtain ⟨z₁, hz₁⟩ : rem1.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨z₂, hz₂_diff⟩ : (rem1 \ {z₁}).Nonempty := Set.nonempty_of_ncard_ne_zero (by
      have := Set.ncard_le_ncard (fun z hz ↦ by simp [hz] :
        rem1 ⊆ insert z₁ (rem1 \ {z₁})) (Set.toFinite _)
      have := Set.ncard_insert_le z₁ (rem1 \ {z₁}); omega)
    have hz₂ : z₂ ∈ rem1 := hz₂_diff.1
    have hz₁₂ : z₁ ≠ z₂ := fun h ↦ hz₂_diff.2 (Set.mem_singleton_iff.mpr h.symm)
    obtain ⟨z₃, hz₃_nb, hz₃_ne⟩ : (T.neighborSet w \ {z₁, z₂}).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      have hle := Set.ncard_le_ncard hemp (Set.toFinite _); rw [Set.ncard_pair hz₁₂] at hle; omega
    have hz₃₁ : z₃ ≠ z₁ := fun h ↦ hz₃_ne (Set.mem_insert_iff.mpr (Or.inl h))
    have hz₃₂ : z₃ ≠ z₂ := fun h ↦ hz₃_ne (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr h))
    have mk_pend : ∀ z ∈ rem1,
        ∃ (v : P) (q : T.Walk v w), IsPendantWalk q ∧ q.penultimate = z := by
      rintro z ⟨hadj_wz, hzne⟩
      have hz_not_pw : z ∉ (p w).support := fun hz_pw ↦
        hzne (hP.isAcyclic.eq_penultimate_of_adj_end (hp w) hadj_wz hz_pw)
      have hpz : p z = (p w).concat hadj_wz := hP.isAcyclic.path_concat (hp w) (hp z) hadj_wz
        (hP.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hp z) (hp w)
          hadj_wz.symm hz_not_pw)
      let Sz : Set P := {x : P | z ∈ (p x).support}
      have hSz_nr : ∀ x ∈ Sz, x ≠ r := fun x hx hxr ↦ by
        rcases hxr.symm with rfl
        have hzr : z ∈ ({r} : Set P) := by
          simpa [Sz, (hp_uniq r .nil .nil).symm] using hx
        exact hz_not_pw (hzr ▸ (p w).start_mem_support)
      obtain ⟨v, hvSz, hv_deg⟩ := farthest_leaf hP r Sz ⟨z, (p z).end_mem_support⟩ hSz_nr
        fun x hx y _ hpy ↦ by
          dsimp only [Sz, p] at hx ⊢
          rw [Set.mem_ofPred_eq, hpy, SimpleGraph.Walk.support_concat]
          exact List.mem_append_left _ hx
      have hw_pv : w ∈ (p v).support := SimpleGraph.Walk.support_takeUntil_subset_support (p v) hvSz
        ((hp_uniq z _ ((hp v).takeUntil hvSz)) ▸ hpz ▸
          SimpleGraph.Walk.support_subset_support_concat (p w) _ (p w).end_mem_support)
      let d := (p v).dropUntil w hw_pv; let q := d.reverse
      have hpv_eq : (p w).append d = p v :=
        (hp_uniq w _ ((hp v).takeUntil hw_pv)) ▸ SimpleGraph.Walk.take_spec (p v) hw_pv
      have hz_d : z ∈ d.support := List.mem_of_mem_tail <|
        (List.mem_append.mp
          (SimpleGraph.Walk.support_append (p w) d ▸ hpv_eq.symm ▸ hvSz)).resolve_left hz_not_pw
      have hq_nil : ¬ q.Nil := fun hn ↦ hz_not_pw <|
        (List.mem_singleton.mp (SimpleGraph.Walk.nil_iff_support_eq.mp hn ▸
          (SimpleGraph.Walk.support_reverse d ▸ List.mem_reverse.mpr hz_d : z ∈ q.support))).trans
          (List.mem_singleton.mp
            (SimpleGraph.Walk.nil_iff_support_eq.mp hn ▸ q.end_mem_support)).symm ▸
          (p w).end_mem_support
      have hq_path : q.IsPath := ((hp v).dropUntil hw_pv).reverse
      have hdeg_le : ∀ x ∈ q.support, x ≠ w → Nat.card (T.neighborSet x) ≤ 2 := fun x hx hxw ↦ by
        by_contra! hgt
        have hx_d : x ∈ d.support := by simpa [q, SimpleGraph.Walk.support_reverse] using hx
        have hpx_cat : ((p w).append (d.takeUntil x hx_d)).append (d.dropUntil x hx_d) = p v := by
          rw [← SimpleGraph.Walk.append_assoc, SimpleGraph.Walk.take_spec d hx_d, hpv_eq]
        have hpx_eq : p x = (p w).append (d.takeUntil x hx_d) :=
          (hp_uniq x _ (hpx_cat ▸ (hp v)).of_append_left).symm
        have htk_nil : ¬ (d.takeUntil x hx_d).Nil := fun hn ↦ hxw (List.mem_singleton.mp
          (SimpleGraph.Walk.nil_iff_support_eq.mp hn ▸ (d.takeUntil x hx_d).end_mem_support))
        have htk_pos : 0 < (d.takeUntil x hx_d).length :=
          Nat.pos_of_ne_zero fun h0 ↦ htk_nil (SimpleGraph.Walk.length_eq_zero_iff.mp h0)
        have hle := hw_max x ((Set.Finite.mem_toFinset _).mpr hgt)
        rw [hpx_eq, SimpleGraph.Walk.length_append] at hle; omega
      exact ⟨v, q, isPendantWalk_of_deg_le_two hq_path hq_nil hv_deg hdeg_le,
        (hP.isAcyclic.eq_penultimate_of_adj_end hq_path hadj_wz
          (by simpa [q, SimpleGraph.Walk.support_reverse] using hz_d)).symm⟩
    obtain ⟨v₁, q₁, hq₁, hp₁⟩ := mk_pend z₁ hz₁; obtain ⟨v₂, q₂, hq₂, hp₂⟩ := mk_pend z₂ hz₂
    by_cases hm₁ : IsUpwardHasseWalk q₁ ∨ IsUpwardHasseWalk q₁.reverse
    · by_cases hm₂ : IsUpwardHasseWalk q₂ ∨ IsUpwardHasseWalk q₂.reverse
      · have use_up : ∀ {v : P} {q : T.Walk v w}, IsPendantWalk q → IsUpwardHasseWalk q →
            ∀ z : P, z ≠ q.penultimate → z ⋖ w → ∃ a b u : P, IsUpwardLeafBranch a b u :=
          fun hq hup z hzne hzw ↦ ⟨_, _, _, upwardBranch_of_isPendantWalk_upward hP hq hup hzne hzw⟩
        have use_dn : ∀ {v : P} {q : T.Walk v w}, IsPendantWalk q → IsUpwardHasseWalk q.reverse →
            ∀ z : P, z ≠ q.penultimate → w ⋖ z → ∃ a b u : Pᵒᵈ, IsUpwardLeafBranch a b u :=
          fun {v q} hq hrev z hzne hwz ↦ by
            let qd := q.map (SimpleGraph.hasseDualIso (α := P)).symm.toHom
            have hqd : IsPendantWalk qd := isPendantWalk_dual hq
            have hpen : qd.penultimate = OrderDual.toDual q.penultimate :=
              (((isTreePoset_dual_iff P).mpr hP).isAcyclic.eq_penultimate_of_adj_end hqd.1
                ((SimpleGraph.hasseDualIso (α := P)).symm.map_rel_iff.mpr
                  (q.adj_penultimate hq.2.1).symm)
                (SimpleGraph.Walk.support_map _ _ ▸ List.mem_map.mpr
                  ⟨q.penultimate, q.getVert_mem_support (q.length - 1), rfl⟩)).symm
            exact ⟨_, _, _, upwardBranch_of_isPendantWalk_upward ((isTreePoset_dual_iff P).mpr hP)
              hqd ((isUpwardHasseWalk_dual_iff_reverse q).mpr hrev)
              (fun h ↦ hzne (OrderDual.toDual.injective (h.trans hpen)))
              (toDual_covBy_toDual_iff.mpr hwz)⟩
        have cov_up : ∀ {v : P} {q : T.Walk v w}, IsPendantWalk q → IsUpwardHasseWalk q →
            q.penultimate ⋖ w := fun {v q} hq hup ↦
          (SimpleGraph.hasse_adj.mp (q.adj_penultimate hq.2.1)).resolve_right fun hwb ↦
            ((hup.support_eq_Icc_of_isAcyclic hP.isAcyclic ▸
              (q.getVert_mem_support (q.length - 1) : q.penultimate ∈ {t | t ∈ q.support}) :
              q.penultimate ∈ Set.Icc v w)).2.not_gt hwb.lt
        have cov_dn : ∀ {v : P} {q : T.Walk v w}, IsPendantWalk q → IsUpwardHasseWalk q.reverse →
            w ⋖ q.penultimate := fun {v q} hq hrev ↦
          (SimpleGraph.hasse_adj.mp (q.adj_penultimate hq.2.1)).resolve_left fun hbw ↦
            ((hrev.support_eq_Icc_of_isAcyclic hP.isAcyclic ▸
              (SimpleGraph.Walk.support_reverse q ▸
                List.mem_reverse.mpr (q.getVert_mem_support (q.length - 1)) :
                q.penultimate ∈ {t : P | t ∈ q.reverse.support}) :
              q.penultimate ∈ Set.Icc w v)).1.not_gt hbw.lt
        rcases hm₁ with hup₁ | hdn₁ <;> rcases hm₂ with hup₂ | hdn₂
        · exact Or.inl (use_up hq₁ hup₁ z₂ (hp₁ ▸ hz₁₂.symm) (hp₂ ▸ cov_up hq₂ hup₂))
        · rcases SimpleGraph.hasse_adj.mp hz₃_nb.symm with hz₃w | hwz₃
          · exact Or.inl (use_up hq₁ hup₁ z₃ (hp₁ ▸ hz₃₁) hz₃w)
          · exact Or.inr (use_dn hq₂ hdn₂ z₃ (hp₂ ▸ hz₃₂) hwz₃)
        · rcases SimpleGraph.hasse_adj.mp hz₃_nb.symm with hz₃w | hwz₃
          · exact Or.inl (use_up hq₂ hup₂ z₃ (hp₂ ▸ hz₃₂) hz₃w)
          · exact Or.inr (use_dn hq₁ hdn₁ z₃ (hp₁ ▸ hz₃₁) hwz₃)
        · exact Or.inr (use_dn hq₁ hdn₁ z₂ (hp₁ ▸ hz₁₂.symm) (hp₂ ▸ cov_dn hq₂ hdn₂))
      · push Not at hm₂; exact upwardBranch_of_isPendantWalk_not_mono hP hq₂ hm₂.1 hm₂.2
    · push Not at hm₁; exact upwardBranch_of_isPendantWalk_not_mono hP hq₁ hm₁.1 hm₁.2
  · push Not at hbranch
    have hdeg_all : ∀ x : P, Nat.card (T.neighborSet x) ≤ 2 := fun x ↦ by have := hbranch x; omega
    obtain ⟨r₀, w, hrw, hr₀_d, hw_d⟩ := hP.isTree.exists_ne_and_degree_eq_one
    have hcard_deg : ∀ u : P, T.degree u = 1 → Nat.card (T.neighborSet u) = 1 := fun u hu ↦ by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at hu; exact hu
    let q := (hP.existsUnique_path r₀ w).choose
    have hq_path : q.IsPath := (hP.existsUnique_path r₀ w).choose_spec.1
    have hq_nil : ¬ q.Nil := fun hn ↦ hrw
      (List.mem_singleton.mp (SimpleGraph.Walk.nil_iff_support_eq.mp hn ▸ q.end_mem_support)).symm
    have hq_pend : IsPendantWalk q :=
      isPendantWalk_of_deg_le_two hq_path hq_nil (hcard_deg r₀ hr₀_d) fun x _ _ ↦ hdeg_all x
    have hqr_pend : IsPendantWalk q.reverse :=
      isPendantWalk_of_deg_le_two hq_path.reverse
        (fun hn ↦ hq_nil (SimpleGraph.Walk.length_eq_zero_iff.mp
          ((SimpleGraph.Walk.length_reverse q).symm.trans
            (SimpleGraph.Walk.length_eq_zero_iff.mpr hn))))
        (hcard_deg w hw_d) fun x _ _ ↦ hdeg_all x
    have hsupp_univ : {z : P | z ∈ q.support} = Set.univ := Set.eq_univ_iff_forall.mpr fun z ↦ by
      by_contra hz_not
      obtain ⟨w_conn⟩ := hP.isTree.connected.preconnected r₀ z
      obtain ⟨d, _, hd1, hd2⟩ := exists_dart_crossing w_conn q.start_mem_support hz_not
      by_cases hdw : d.fst = w
      · have hd1' : d.fst ∈ q.reverse.support :=
          SimpleGraph.Walk.support_reverse q ▸ List.mem_reverse.mpr (hd1 : d.fst ∈ q.support)
        exact hd2 (by simpa [SimpleGraph.Walk.support_reverse] using
          hqr_pend.2.2 d.fst hd1' (hdw.trans_ne hrw.symm) d.snd d.adj)
      · exact hd2 (hq_pend.2.2 d.fst hd1 hdw d.snd d.adj)
    have hnot₁ : ¬ IsUpwardHasseWalk q := fun hup ↦ hnotchain (hsupp_univ ▸ hup.isChain_support.2)
    have hnot₂ : ¬ IsUpwardHasseWalk q.reverse := fun hrev ↦ by
      have hrev_supp : {z : P | z ∈ q.reverse.support} = Set.univ := by
        rw [← hsupp_univ]; ext z; simp [SimpleGraph.Walk.support_reverse]
      exact hnotchain (hrev_supp ▸ hrev.isChain_support.2)
    exact upwardBranch_of_isPendantWalk_not_mono hP hq_pend hnot₁ hnot₂

/-- Bukh's leaf-interval removal lemma: every non-chain finite graded tree poset $P$ of height $k$
contains a leaf $v$ of `SimpleGraph.hasse P` and an interval $I$ of cardinality at most $k - 1$
containing $v$ whose complement $P \setminus I$ is a graded tree poset of height $k$. -/
theorem exists_leaf_interval_removal {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) (hgrad : IsGradedPoset P)
    (hnotchain : ¬ IsChain (· ≤ ·) (Set.univ : Set P)) :
    ∃ (v : P) (I : Set P),
      Nat.card ((SimpleGraph.hasse P).neighborSet v) = 1 ∧ v ∈ I ∧
      (∃ a b : P, I = Set.Icc a b) ∧ I.ncard ≤ posetHeight P - 1 ∧
      IsTreePoset (Iᶜ : Set P) ∧ IsGradedPoset (Iᶜ : Set P) ∧
      posetHeight (Iᶜ : Set P) = posetHeight P := by
  rcases exists_isUpwardLeafBranch_self_or_dual hP hnotchain with ⟨v, b, u, hB⟩ | ⟨v, b, u, hB⟩
  · obtain ⟨_, hvI, _, hnc, _, htree, hgr, hht, _, _⟩ :=
      leaf_removal_of_isUpwardLeafBranch hP hgrad hB
    exact ⟨v, Set.Icc v b, hB.2.2.1, hvI, ⟨v, b, rfl⟩, hnc, htree, hgr, hht⟩
  · obtain ⟨_, hvI, _, hnc, _, htree, hgr, hht, _, _⟩ := leaf_removal_of_isUpwardLeafBranch
      ((isTreePoset_dual_iff P).mpr hP) ((isGradedPoset_dual_iff P).mpr hgrad) hB
    let v₀ : P := OrderDual.ofDual v; let b₀ : P := OrderDual.ofDual b
    let I : Set P := Set.Icc b₀ v₀
    have hdeg : Nat.card ((SimpleGraph.hasse P).neighborSet v₀) = 1 := hB.2.2.1 ▸ Nat.card_congr
      (Equiv.ofBijective (fun x : (SimpleGraph.hasse P).neighborSet v₀ ↦
          ⟨OrderDual.toDual x.1, (SimpleGraph.hasseDualIso (α := P)).symm.map_rel_iff.mpr x.2⟩)
        ⟨fun _ _ h ↦ Subtype.ext (OrderDual.toDual.injective
            (congrArg (Subtype.val : (SimpleGraph.hasse Pᵒᵈ).neighborSet v → Pᵒᵈ) h)),
          fun y ↦ ⟨⟨OrderDual.ofDual y.1,
            (SimpleGraph.hasseDualIso (α := P)).map_rel_iff.mpr y.2⟩, rfl⟩⟩)
    have hI_img : OrderDual.ofDual '' Set.Icc v b = I := Set.ext fun z ↦
      ⟨fun ⟨a, ha, hza⟩ ↦ hza ▸ ⟨ha.2, ha.1⟩, fun hz ↦ ⟨OrderDual.toDual z, ⟨hz.2, hz.1⟩, rfl⟩⟩
    have hnc' : I.ncard ≤ posetHeight P - 1 := by
      rw [← hI_img, Set.ncard_image_of_injective _ OrderDual.ofDual.injective, ← posetHeight_dual P]
      exact hnc
    let e : ((Set.Icc v b)ᶜ : Set Pᵒᵈ)ᵒᵈ ≃o (Iᶜ : Set P) :=
      { toFun := fun x ↦ ⟨OrderDual.ofDual (OrderDual.ofDual x).1, fun h ↦
          (OrderDual.ofDual x).2 ⟨h.2, h.1⟩⟩
        invFun := fun y ↦ OrderDual.toDual ⟨OrderDual.toDual y.1, fun h ↦ y.2 ⟨h.2, h.1⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    exact ⟨v₀, I, hdeg, ⟨hvI.2, hvI.1⟩, ⟨b₀, v₀, rfl⟩, hnc',
      (OrderIso.isTreePoset_iff e).mp ((isTreePoset_dual_iff _).mpr htree),
      (OrderIso.isGradedPoset_iff e).mp ((isGradedPoset_dual_iff _).mpr hgr),
      by rw [← OrderIso.posetHeight_eq e, posetHeight_dual, hht, posetHeight_dual]⟩

end Papers.arxiv_2405_09635
