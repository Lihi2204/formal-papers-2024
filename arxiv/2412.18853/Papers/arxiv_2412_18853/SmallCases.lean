module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Mei Lu, "Generalized Tur\'an
   problems for a matching and long cycles", arXiv:2412.18853, https://arxiv.org/abs/2412.18853.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2412_18853.Defs
public import Papers.arxiv_2412_18853.StarConstructions

import PaperLib.Combinatorics.ExtremalGraphTheory.DiracLongCycle
import PaperLib.Combinatorics.ExtremalGraphTheory.ExtremalSplitConnectivity
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

/-!
# Small-Cycle Cases, `gVal` Optimization, and `r = 2` Non-Uniqueness

Formalizes:
1. Exact `k = 2` (`a = 4`) case of Theorem 1.10
   (`genTuranNum_four_two`, `isExtremalGraph_st1Graph_two`).
2. The `a = 3` acyclic remark (`genTuranNum_three_two`, `isExtremalGraph_star_three_two`,
   `genTuranNum_three_ge_three`).
3. Algebraic maximization of `gVal k 2` over `T1 k s` and `T2 k s` (`max_sup'_gVal_two_eq`).
4. Explicit non-uniqueness witness for Lemma 3.1 / Corollary 1.8 at `r = 2`
   (`odd_r_two_nonuniqueness_witness`, `exists_odd_r_two_noniso_same_edges`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_18853

open SimpleGraph Finset

/-! ### Private Combinatorial Helpers -/

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]; obtain ⟨t, ht⟩ := Nat.even_mul_pred_self n; omega

private lemma card_cliqueFinset_two_eq_card_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.cliqueFinset 2).card = G.edgeFinset.card := by
  symm
  refine Finset.card_bij
    (fun e _ ↦ Sym2.lift ⟨fun u v ↦ ({u, v} : Finset V), fun _ _ ↦ Finset.pair_comm _ _⟩ e)
    (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun T hT ↦ ?_)
  · induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
      refine ⟨fun x hx y hy hxy ↦ ?_, Finset.card_pair he.ne⟩
      simp only [Sym2.lift_mk, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact he
      · exact he.symm
      · exact (hxy rfl).elim
  · induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he₁ he₂
        simp only [Sym2.lift_mk] at heq
        have hu₁ : u₁ ∈ ({u₂, v₂} : Finset V) := heq ▸ Finset.mem_insert_self u₁ {v₁}
        have hv₁ : v₁ ∈ ({u₂, v₂} : Finset V) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁
        rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl <;>
          first | exact (he₁.ne rfl).elim | rfl | exact Sym2.eq_swap
  · rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hT
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hT.2
    exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr (hT.1 (by simp) (by simp) huv), rfl⟩


private lemma sum_card_connectedComponent_supp {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C.supp] :
    ∑ C : G.ConnectedComponent, Fintype.card C.supp = Fintype.card V := by
  classical
  have hbi : (Finset.univ : Finset V) = Finset.univ.biUnion fun C : G.ConnectedComponent ↦
      Finset.univ.filter fun v : V ↦ G.connectedComponentMk v = C := by ext v; simp
  rw [← Finset.card_univ, hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [Fintype.card_subtype]; congr 1; ext v; simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
  · intro C₁ _ C₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)

private lemma connected_induce_supp {V : Type*} {G : SimpleGraph V} (C : G.ConnectedComponent) :
    (G.induce C.supp).Connected := by
  obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
  refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨v₀, hv₀⟩⟩ }
  have ha := a.2; have hb := b.2
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha hb
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (ha.trans hb.symm)
  exact ⟨p.induce C.supp fun z hz ↦
    SimpleGraph.ConnectedComponent.mem_supp_of_mem_walk_support a.2 hz⟩

/-! ### Section 2: Exact `k = 2` Case of Theorem 1.10 (`a = 4, r = 2`) -/

private lemma card_block_le_three_of_isLongCycleFree_four {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsLongCycleFree 4) {B : Set V} (hB : G.IsBlock B) :
    B.ncard ≤ 3 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype B := Fintype.ofFinite B
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  by_contra hgt
  have h3e : 3 ≤ B.encard := by
    rw [Set.encard_eq_coe_toFinset_card B, Set.toFinset_card]
    exact_mod_cast (show 3 ≤ Fintype.card B by omega)
  have h2conn : (G.induce B).IsVertexConnected 2 := hB.isVertexConnected_two h3e
  have hdeg2 : ∀ v : B, 2 ≤ (G.induce B).degree v := fun v ↦ by
    by_contra hlt
    by_cases h0 : (G.induce B).degree v = 0
    · obtain ⟨w, hvw⟩ : ∃ w : B, w ≠ v := by
        by_contra hno; push Not at hno
        have : Fintype.card B ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦
          (hno a).trans (hno b).symm
        omega
      obtain ⟨p⟩ := hB.connected v w
      cases p with
      | nil => exact hvw rfl
      | @cons _ u _ huv _ =>
        have hmem : u ∈ (G.induce B).neighborFinset v := by
          rw [SimpleGraph.mem_neighborFinset]; exact huv
        have hpos : 0 < (G.induce B).degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨u, hmem⟩
        omega
    · have hdeg1 : (G.induce B).degree v = 1 := by omega
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg1
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdeg1
      have huv : (G.induce B).Adj v u := by
        rw [← SimpleGraph.mem_neighborFinset, hu]; exact Finset.mem_singleton_self u
      obtain ⟨w, hwv, hwu⟩ : ∃ w : B, w ≠ v ∧ w ≠ u := by
        have hlt2 : ({v, u} : Finset B).card < (Finset.univ : Finset B).card := by
          rw [Finset.card_univ, Finset.card_pair huv.ne]; omega
        obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        exact ⟨w, hw.1, hw.2⟩
      refine hB.not_isCutVertex u (SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mpr
        ⟨v, w, huv.ne, hwu, hB.connected v w, fun p ↦ ?_⟩)
      cases p with
      | nil => exact (hwv rfl).elim
      | @cons _ y _ hvy _ =>
        have hyu : y = u := Finset.mem_singleton.mp
          (hu ▸ (by rw [SimpleGraph.mem_neighborFinset]; exact hvy))
        exact List.mem_cons_of_mem _ (hyu ▸ SimpleGraph.Walk.start_mem_support _)
  have hlt := SimpleGraph.IsLongCycleFree.min_card_two_mul_lt_of_isVertexConnected_two
    (hG.induce B) h2conn le_rfl hdeg2
  omega

private lemma exists_degree_eq_one_of_isTree {W : Type*} [Fintype W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (hnt : Nontrivial W) :
    ∃ u : W, T.degree u = 1 := by
  classical
  let S : Set ℕ := {m : ℕ | ∃ (u v : W) (p : T.Walk u v), p.IsPath ∧ p.length = m}
  have hne : S.Nonempty := by
    obtain ⟨u⟩ := hT.connected.nonempty
    exact ⟨0, u, u, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨Fintype.card W, ?_⟩; rintro m ⟨u, v, p, hp, rfl⟩
    have h1 := hp.support_nodup.length_le_card; have h2 := p.length_support; omega
  obtain ⟨u, v, p, hp, hlen⟩ := Nat.sSup_mem hne hbdd
  have hm_pos : 1 ≤ sSup S := by
    obtain ⟨a, b, hab⟩ := hnt; obtain ⟨q⟩ := hT.connected a b; let q' := q.toPath
    have hq'_pos : 1 ≤ q'.1.length := by
      cases hq : q'.1 with | nil => exact (hab rfl).elim | cons _ _ => simp
    exact le_trans hq'_pos (le_csSup hbdd ⟨a, b, q'.1, q'.2, rfl⟩)
  cases p with
  | nil => simp at hlen; omega
  | @cons _ w _ huw q =>
    refine ⟨u, ?_⟩; rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hne_sub : T.neighborFinset u = {w} := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      refine ⟨fun huz ↦ ?_, fun h ↦ h ▸ huw⟩
      by_contra hzw
      by_cases hz : z ∈ (SimpleGraph.Walk.cons huw q).support
      · have hzq : z ∈ q.support := (List.mem_cons.mp hz).resolve_left huz.ne.symm
        let r : T.Walk u z := SimpleGraph.Walk.cons huw (q.takeUntil z hzq)
        have hr_path : r.IsPath := SimpleGraph.Walk.IsPath.cons (hp.of_cons.takeUntil hzq)
          (fun hu_in ↦ (List.nodup_cons.mp hp.support_nodup).1
            (SimpleGraph.Walk.support_takeUntil_subset_support q hzq hu_in))
        let e1 : T.Walk u z := SimpleGraph.Walk.cons huz SimpleGraph.Walk.nil
        have he1_path : e1.IsPath :=
          SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huz.ne])
        have huniq : r = e1 := (hT.existsUnique_path u z).unique hr_path he1_path
        have hlen_eq : r.length = e1.length := congrArg SimpleGraph.Walk.length huniq
        have hqlen : 1 ≤ (q.takeUntil z hzq).length := by
          cases htu : q.takeUntil z hzq with | nil => exact (hzw rfl).elim | cons _ _ => simp
        simp only [r, e1, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen_eq
        omega
      · let p' : T.Walk z v := SimpleGraph.Walk.cons huz.symm (SimpleGraph.Walk.cons huw q)
        have hp' : p'.IsPath := SimpleGraph.Walk.IsPath.cons hp hz
        have hle := le_csSup hbdd ⟨z, v, p', hp', rfl⟩
        simp only [p', SimpleGraph.Walk.length_cons] at hle hlen; omega
    rw [hne_sub, Finset.card_singleton]

private lemma exists_leafBlock_of_cutVertex {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcut : Nonempty G.CutVertex) :
    ∃ (B : G.BlockVertex) (c : G.CutVertex),
      (c : V) ∈ (B : Set V) ∧ ∀ x ∈ (B : Set V), G.IsCutVertex x → x = c := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have htree : G.blockCutGraph.IsTree := SimpleGraph.blockCutGraph_isTree_iff.mpr hconn
  obtain ⟨c₀⟩ := hcut
  obtain ⟨B₁, _, hB₁, _, _, _, _⟩ := SimpleGraph.isCutVertex_iff_exists_isBlock_ne.mp c₀.2
  have hnt : Nontrivial G.BlockCutVertex := ⟨.inl ⟨B₁, hB₁⟩, .inr c₀, by simp⟩
  obtain ⟨u, hdeg⟩ := exists_degree_eq_one_of_isTree htree hnt
  cases u with
  | inr c =>
    obtain ⟨C₁, C₂, hC₁, hC₂, hCne, hcC₁, hcC₂⟩ :=
      SimpleGraph.isCutVertex_iff_exists_isBlock_ne.mp c.2
    have h1 : (.inl ⟨C₁, hC₁⟩ : G.BlockCutVertex) ∈ G.blockCutGraph.neighborFinset (.inr c) := by
      rw [SimpleGraph.mem_neighborFinset, G.blockCutGraph_adj_cutVertex_block]; exact hcC₁
    have h2 : (.inl ⟨C₂, hC₂⟩ : G.BlockCutVertex) ∈ G.blockCutGraph.neighborFinset (.inr c) := by
      rw [SimpleGraph.mem_neighborFinset, G.blockCutGraph_adj_cutVertex_block]; exact hcC₂
    have hne' : (.inl ⟨C₁, hC₁⟩ : G.BlockCutVertex) ≠ .inl ⟨C₂, hC₂⟩ :=
      fun h ↦ hCne (congrArg Subtype.val (Sum.inl.inj h))
    have h2le : 2 ≤ G.blockCutGraph.degree (.inr c) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      calc 2 = ({(.inl ⟨C₁, hC₁⟩ : G.BlockCutVertex), .inl ⟨C₂, hC₂⟩} : Finset _).card :=
          (Finset.card_pair hne').symm
        _ ≤ (G.blockCutGraph.neighborFinset (.inr c)).card :=
          Finset.card_le_card (by simp [Finset.insert_subset_iff, h1, h2])
    omega
  | inl B =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdeg
    have hadj : G.blockCutGraph.Adj (.inl B) w := by
      rw [← SimpleGraph.mem_neighborFinset, hw]; exact Finset.mem_singleton_self w
    cases w with
    | inl B' => exact (G.not_blockCutGraph_adj_block_block B B' hadj).elim
    | inr c =>
      refine ⟨B, c, (G.blockCutGraph_adj_block_cutVertex B c).mp hadj, fun x hxB hxcut ↦ ?_⟩
      have hxadj : G.blockCutGraph.Adj (.inl B) (.inr ⟨x, hxcut⟩) :=
        (G.blockCutGraph_adj_block_cutVertex B ⟨x, hxcut⟩).mpr hxB
      have hmem : (.inr ⟨x, hxcut⟩ : G.BlockCutVertex) = .inr c :=
        Finset.mem_singleton.mp (hw ▸ (by rw [SimpleGraph.mem_neighborFinset]; exact hxadj))
      exact congrArg Subtype.val (Sum.inr.inj hmem)

private lemma mem_compl_sdiff_of_isPath_to_cut {V : Type*} {G : SimpleGraph V} {B : Set V} {c : V}
    (hclosed : ∀ x ∈ B, x ≠ c → ∀ y, G.Adj x y → y ∈ B)
    {u : V} (p : G.Walk u c) (hp : p.IsPath) (hu : u ∉ B \ {c}) :
    ∀ z ∈ p.support, z ∉ B \ {c} := by
  suffices h : ∀ {a b : V} (q : G.Walk a b), b = c → q.IsPath → a ∉ B \ {c} →
      ∀ z ∈ q.support, z ∉ B \ {c} from h p rfl hp hu
  intro a b q
  induction q with
  | nil =>
    intro _ _ ha z hz
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
  | @cons x y _ hxy q' ih =>
    intro hbc hqp hx z hz
    have hnd := List.nodup_cons.mp hqp.support_nodup
    have hy : y ∉ B \ {c} := by
      rintro ⟨hyB, hyc⟩
      have hxB : x ∈ B := hclosed y hyB hyc x hxy.symm
      have hxc : x = c := by by_contra hne; exact hx ⟨hxB, hne⟩
      exact hnd.1 ((hxc.trans hbc.symm) ▸ SimpleGraph.Walk.end_mem_support q')
    rcases List.mem_cons.mp hz with rfl | hzq
    · exact hx
    · exact ih hbc hqp.of_cons hy z hzq

private lemma matchingNumber_induce_add_one_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} {a b : V} (ha : a ∉ S) (hb : b ∉ S) (hab : G.Adj a b) :
    (G.induce S).matchingNumber + 1 ≤ G.matchingNumber := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hne : a ≠ b := hab.ne
  obtain ⟨m, hm, hmax⟩ := (G.induce S).exists_isMatchOn_maxMatchedOn Finset.univ
  have hm_def := (SimpleGraph.isMatchOn_def (G.induce S) Finset.univ m).mp hm
  let m' : V → Option V := fun x ↦
    if x = a then some b else if x = b then some a
    else if hx : x ∈ S then (m ⟨x, hx⟩).map Subtype.val else none
  have hm' : G.IsMatchOn Finset.univ m' := by
    rw [SimpleGraph.isMatchOn_def]; refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · simp only [m'] at hxy; split_ifs at hxy with hxa hxb hxS
      · subst hxa; injection hxy with hy; subst hy
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩
      · subst hxb; injection hxy with hy; subst hy
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, hab.symm⟩
      · obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hxy
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, (hm_def.1 ⟨x, hxS⟩ y' hy').2.2⟩
    · simp only [m'] at hxy ⊢; split_ifs at hxy with hxa hxb hxS
      · subst hxa; injection hxy with hy; subst hy; simp [hne.symm]
      · subst hxb; injection hxy with hy; subst hy; simp
      · obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hxy
        have hya : y'.1 ≠ a := fun h ↦ ha (h ▸ y'.2)
        have hyb : y'.1 ≠ b := fun h ↦ hb (h ▸ y'.2)
        simp only [hya, hyb, y'.2, ite_false, dite_true, hm_def.2 ⟨x, hxS⟩ y' hy', Option.map_some]
  have hcard : matchedOn Finset.univ m + 2 ≤ matchedOn Finset.univ m' := by
    rw [SimpleGraph.matchedOn_def, SimpleGraph.matchedOn_def]
    let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let M0 : Finset V := (Finset.univ.filter fun x : S ↦ (m x).isSome).map emb
    have hdisj : Disjoint M0 ({a, b} : Finset V) := by
      rw [Finset.disjoint_left]; intro x hxM hxab
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxM
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxab
      rcases hxab with h | h
      · exact ha (h ▸ y.2)
      · exact hb (h ▸ y.2)
    have hsub : M0 ∪ {a, b} ⊆ Finset.univ.filter fun x : V ↦ (m' x).isSome := by
      intro x hx; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ x, ?_⟩
      rcases Finset.mem_union.mp hx with hxM | hxab
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hxM
        have hya : y.1 ≠ a := fun h ↦ ha (h ▸ y.2)
        have hyb : y.1 ≠ b := fun h ↦ hb (h ▸ y.2)
        change (m' y.1).isSome = true
        simp only [m', hya, hyb, y.2, ite_false, dite_true, Option.isSome_map]
        exact (Finset.mem_filter.mp hy).2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxab
        rcases hxab with rfl | rfl
        · simp [m']
        · simp [m', hne.symm]
    calc (Finset.univ.filter fun x : S ↦ (m x).isSome).card + 2
        = M0.card + ({a, b} : Finset V).card := by rw [Finset.card_map, Finset.card_pair hne]
      _ = (M0 ∪ {a, b}).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ.filter fun x : V ↦ (m' x).isSome).card := Finset.card_le_card hsub
  have hle := SimpleGraph.matchedOn_le_maxMatchedOn hm'
  rw [← two_mul_matchingNumber_eq_maxMatchedOn G] at hle
  rw [hmax, ← two_mul_matchingNumber_eq_maxMatchedOn (G.induce S)] at hcard; omega

private lemma sum_matchingNumber_connectedComponent_le {V : Type*} [Finite V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    ∑ C : G.ConnectedComponent, (G.induce C.supp).matchingNumber ≤ G.matchingNumber := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hex : ∀ C : G.ConnectedComponent, ∃ m : C.supp → Option C.supp,
      (G.induce C.supp).IsMatchOn Finset.univ m ∧
        matchedOn Finset.univ m = 2 * (G.induce C.supp).matchingNumber := fun C ↦ by
    obtain ⟨m, hm, hmax⟩ := (G.induce C.supp).exists_isMatchOn_maxMatchedOn Finset.univ
    exact ⟨m, hm, hmax.trans (two_mul_matchingNumber_eq_maxMatchedOn _).symm⟩
  choose mc hmc hcardc using hex
  have hmc_cast : ∀ {C₁ C₂ : G.ConnectedComponent} (h : C₁ = C₂) (v : V) (h1 : v ∈ C₁.supp)
      (h2 : v ∈ C₂.supp), (mc C₁ ⟨v, h1⟩).map Subtype.val = (mc C₂ ⟨v, h2⟩).map Subtype.val := by
    rintro C _ rfl _ _ _; rfl
  let m : V → Option V := fun v ↦
    (mc (G.connectedComponentMk v)
      ⟨v, by rw [SimpleGraph.ConnectedComponent.mem_supp_iff]⟩).map Subtype.val
  have hm : G.IsMatchOn Finset.univ m := by
    rw [SimpleGraph.isMatchOn_def]; refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hxy
      have h1 := ((SimpleGraph.isMatchOn_def _ _ _).mp (hmc (G.connectedComponentMk x))).1 _ _ hy'
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, h1.2.2⟩
    · obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hxy
      have h2 := ((SimpleGraph.isMatchOn_def _ _ _).mp (hmc (G.connectedComponentMk x))).2 _ _ hy'
      have hcomp : G.connectedComponentMk y'.1 = G.connectedComponentMk x := by
        have h := y'.2; rwa [SimpleGraph.ConnectedComponent.mem_supp_iff] at h
      dsimp only [m]
      rw [hmc_cast hcomp y'.1 (by rw [SimpleGraph.ConnectedComponent.mem_supp_iff]) y'.2,
        h2, Option.map_some]
  have hsum_eq : ∑ C : G.ConnectedComponent, 2 * (G.induce C.supp).matchingNumber ≤
      matchedOn Finset.univ m := by
    rw [SimpleGraph.matchedOn_def]
    let part (C : G.ConnectedComponent) : Finset V :=
      (Finset.univ.filter fun x : C.supp ↦ (mc C x).isSome).map ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj : ((Finset.univ : Finset G.ConnectedComponent) :
        Set G.ConnectedComponent).PairwiseDisjoint part := fun C₁ _ C₂ _ hne ↦ by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v hv₁ hv₂
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_map.mp hv₁
      obtain ⟨x₂, _, h2⟩ := Finset.mem_map.mp hv₂
      have hc1 : G.connectedComponentMk x₁.1 = C₁ := by
        have h := x₁.2; rwa [SimpleGraph.ConnectedComponent.mem_supp_iff] at h
      have hc2 : G.connectedComponentMk x₂.1 = C₂ := by
        have h := x₂.2; rwa [SimpleGraph.ConnectedComponent.mem_supp_iff] at h
      change x₂.1 = x₁.1 at h2; rw [h2] at hc2; exact hne (hc1.symm.trans hc2)
    have hsub : Finset.univ.biUnion part ⊆ Finset.univ.filter fun v : V ↦ (m v).isSome := by
      intro v hv; obtain ⟨C, _, hvC⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hvC
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hcomp : G.connectedComponentMk x.1 = C := by
        have h := x.2; rwa [SimpleGraph.ConnectedComponent.mem_supp_iff] at h
      change (m x.1).isSome = true
      dsimp only [m]
      rw [hmc_cast hcomp x.1 (by rw [SimpleGraph.ConnectedComponent.mem_supp_iff]) x.2,
        Option.isSome_map]
      exact (Finset.mem_filter.mp hx).2
    calc ∑ C : G.ConnectedComponent, 2 * (G.induce C.supp).matchingNumber
        = ∑ C : G.ConnectedComponent, (part C).card := Finset.sum_congr rfl fun C _ ↦ by
          rw [← hcardc C, SimpleGraph.matchedOn_def, Finset.card_map]
      _ = (Finset.univ.biUnion part).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ.filter fun v : V ↦ (m v).isSome).card := Finset.card_le_card hsub
  have hle := SimpleGraph.matchedOn_le_maxMatchedOn hm
  rw [← two_mul_matchingNumber_eq_maxMatchedOn G] at hle; rw [← Finset.mul_sum] at hsum_eq; omega

private lemma matchingNumber_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).matchingNumber ≤ G.matchingNumber :=
  SimpleGraph.matchingNumber_isContained
    ⟨{ toHom := (SimpleGraph.Embedding.induce S).toHom, injective' := Subtype.val_injective }⟩

private lemma edgeFinset_card_eq_induce_add_filter {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [Fintype S]
    [DecidableRel (G.induce S).Adj] [DecidablePred fun e : Sym2 V ↦ ∃ z ∉ S, z ∈ e] :
    G.edgeFinset.card =
      (G.induce S).edgeFinset.card + (G.edgeFinset.filter fun e ↦ ∃ z ∉ S, z ∈ e).card := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
    (p := fun e ↦ ∀ z ∈ e, z ∈ S)]
  congr 1
  · symm
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun e he ↦ ?_)
    · induction e using Sym2.ind with | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        change s(a.1, b.1) ∈ G.edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ S
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact ⟨he, fun z hz ↦ (Sym2.mem_iff.mp hz).elim (· ▸ a.2) (· ▸ b.2)⟩
    · induction e using Sym2.ind with | _ u v =>
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        exact ⟨s(⟨u, he.2 u (by simp)⟩, ⟨v, he.2 v (by simp)⟩),
          SimpleGraph.mem_edgeFinset.mpr he.1, rfl⟩
  · congr 1; ext e; simp only [Finset.mem_filter, not_forall]
    exact and_congr_right fun _ ↦ ⟨fun ⟨z, h1, h2⟩ ↦ ⟨z, h2, h1⟩, fun ⟨z, h1, h2⟩ ↦ ⟨z, h2, h1⟩⟩

private lemma connected_isLongCycleFree_four_bound :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.Connected → G.IsLongCycleFree 4 →
      (G.edgeFinset.card + 1 ≤ n + G.matchingNumber) ∧
      (G.edgeFinset.card + 2 ≤ n + G.matchingNumber ∨
        (n = 2 * G.matchingNumber + 1 ∧
          ∀ v : V, (G.induce ({v}ᶜ : Set V)).matchingNumber = G.matchingNumber)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ hn hconn hfree; classical
    by_cases hcut : Nonempty G.CutVertex
    · obtain ⟨B, c, hcB, hB_only⟩ := exists_leafBlock_of_cutVertex hconn hcut
      have hB_closed : ∀ x ∈ (B : Set V), x ≠ c.1 → ∀ y, G.Adj x y → y ∈ (B : Set V) := by
        intro x hxB hxc y hxy
        have hnotcut : ¬ G.IsCutVertex x := fun hx ↦ hxc (hB_only x hxB hx)
        obtain ⟨B', hB'blk, hpair⟩ := hxy.exists_isBlock_superset_pair
        have hB'eq : B' = (B : Set V) :=
          (SimpleGraph.not_isCutVertex_iff_existsUnique_isBlock_mem.mp hnotcut).unique
            ⟨hB'blk, hpair (by simp)⟩ ⟨B.2, hxB⟩
        exact hB'eq ▸ hpair (by simp)
      have hB_le3 : Fintype.card (B : Set V) ≤ 3 := by
        have h := card_block_le_three_of_isLongCycleFree_four hfree B.2
        rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card] at h
      have hB_nontriv : (B : Set V).Nontrivial :=
        B.2.nontrivial_of_not_isIsolated hcB c.2.not_isIsolated
      have hB_ge2 : 2 ≤ Fintype.card (B : Set V) := by
        obtain ⟨a, ha, b, hb, hab⟩ := hB_nontriv
        have hne : (⟨a, ha⟩ : (B : Set V)) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
        calc 2 = ({(⟨a, ha⟩ : (B : Set V)), ⟨b, hb⟩} : Finset _).card :=
            (Finset.card_pair hne).symm
          _ ≤ (Finset.univ : Finset (B : Set V)).card := Finset.card_le_univ _
      let S : Set V := ((B : Set V) \ {c.1})ᶜ
      let G' := G.induce S
      have hcS : c.1 ∈ S := by simp [S]
      have hG'_conn : G'.Connected :=
        { preconnected := fun a b ↦ by
            have hreach : ∀ x : S, G'.Reachable x ⟨c.1, hcS⟩ := fun x ↦ by
              obtain ⟨p⟩ := hconn x.1 c.1; let q := p.toPath
              exact ⟨q.1.induce S (mem_compl_sdiff_of_isPath_to_cut hB_closed q.1 q.2 x.2)⟩
            exact (hreach a).trans (hreach b).symm
          nonempty := ⟨⟨c.1, hcS⟩⟩ }
      have hG'_free : G'.IsLongCycleFree 4 := hfree.induce S
      by_cases hB2 : Fintype.card (B : Set V) = 2
      · obtain ⟨x, hxB, hxc⟩ : ∃ x ∈ (B : Set V), x ≠ c.1 := by
          obtain ⟨a, ha, b, hb, hab⟩ := hB_nontriv
          exact if hac : a = c.1 then ⟨b, hb, fun h ↦ hab (hac.trans h.symm)⟩ else ⟨a, ha, hac⟩
        have hB_eq : (B : Set V) = {c.1, x} :=
          (Set.eq_of_subset_of_ncard_le (fun z hz ↦ by
              rcases hz with rfl | rfl
              · exact hcB
              · exact hxB)
            (by rw [Set.ncard_pair hxc.symm, Set.ncard_eq_toFinset_card', Set.toFinset_card,
              hB2])).symm
        have hS_eq : S = ({x}ᶜ : Set V) := by
          ext z; simp only [S, hB_eq, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          exact ⟨fun hz hzx ↦ hz ⟨Or.inr hzx, hzx.symm ▸ hxc⟩, fun hz ⟨h1, h2⟩ ↦ h1.elim h2 hz⟩
        have hn' : Fintype.card S + 1 = n := by
          rw [← Set.toFinset_card, show S.toFinset = ({x}ᶜ : Set V).toFinset by ext z; simp [hS_eq],
            Set.toFinset_compl, Set.toFinset_singleton, Finset.card_compl, Finset.card_singleton,
              hn]
          have : 1 ≤ n := hn ▸ Fintype.card_pos_iff.mpr hconn.nonempty; omega
        have hcx : G.Adj c.1 x := by
          obtain ⟨w, hwB, hxw⟩ := B.2.exists_adj_of_mem_of_ne hxB hcB hxc
          rw [hB_eq] at hwB
          rcases hwB with rfl | rfl
          · exact hxw.symm
          · exact (hxw.ne rfl).elim
        have hedges : G.edgeFinset.card = G'.edgeFinset.card + 1 := by
          rw [edgeFinset_card_eq_induce_add_filter G S]
          have hfilt : (G.edgeFinset.filter fun e ↦ ∃ z ∉ S, z ∈ e) = {s(c.1, x)} := by
            ext e; induction e using Sym2.ind with | _ u v =>
              simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
                Finset.mem_singleton, hS_eq, Set.mem_compl_iff, Set.mem_singleton_iff, not_not,
                exists_eq_left, Sym2.mem_iff]
              constructor
              · rintro ⟨huv, rfl | rfl⟩
                · rcases hB_eq ▸ hB_closed x hxB hxc v huv with rfl | rfl
                  · exact Sym2.eq_swap
                  · exact (huv.ne rfl).elim
                · rcases hB_eq ▸ hB_closed x hxB hxc u huv.symm with rfl | rfl
                  · rfl
                  · exact (huv.ne rfl).elim
              · intro heq; rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨hcx, Or.inr rfl⟩
                · exact ⟨hcx.symm, Or.inl rfl⟩
          rw [hfilt, Finset.card_singleton]
        obtain ⟨ih1, ih2⟩ := ih (Fintype.card S) (by omega) G' rfl hG'_conn hG'_free
        have hmn_le : G'.matchingNumber ≤ G.matchingNumber := matchingNumber_induce_le G S
        refine ⟨by omega, Or.inl ?_⟩
        rcases ih2 with ih2L | ⟨_, ih2R⟩
        · omega
        · have hfc := ih2R ⟨c.1, hcS⟩
          let T : Set V := {z | z ∈ S ∧ z ≠ c.1}
          have hiso : G'.induce ({⟨c.1, hcS⟩}ᶜ : Set S) ≃g G.induce T :=
            { toFun := fun z ↦ ⟨z.1.1, z.1.2, fun h ↦ z.2 (Subtype.ext h)⟩
              invFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, fun h ↦ z.2.2 (congrArg Subtype.val h)⟩
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
          have hadd1 := matchingNumber_induce_add_one_le (G := G) (S := T) (a := c.1) (b := x)
            (by simp [T]) (fun h ↦ by have h1 := h.1; rw [hS_eq] at h1; exact h1 rfl) hcx
          rw [← hiso.matchingNumber_eq, hfc] at hadd1; omega
      · have hB3 : Fintype.card (B : Set V) = 3 := by omega
        obtain ⟨x, y, hxy_ne, hpair⟩ : ∃ x y : V, x ≠ y ∧ ((B : Set V) \ {c.1}) = {x, y} := by
          have hcard2 : (((B : Set V) \ {c.1}) : Set V).toFinset.card = 2 := by
            have heq_f : ((B : Set V) \ {c.1}).toFinset = (B : Set V).toFinset.erase c.1 := by
              ext z; simp [and_comm]
            rw [heq_f, Finset.card_erase_of_mem (Set.mem_toFinset.mpr hcB), Set.toFinset_card]
            omega
          obtain ⟨x, y, hne, heq⟩ := Finset.card_eq_two.mp hcard2
          refine ⟨x, y, hne, ?_⟩; ext z; rw [← Set.mem_toFinset, heq]; simp
        have hxB : x ∈ (B : Set V) := (hpair ▸ Set.mem_insert x {y}).1
        have hxc : x ≠ c.1 := (hpair ▸ Set.mem_insert x {y}).2
        have hyB : y ∈ (B : Set V) := (hpair ▸ Set.mem_insert_of_mem x (Set.mem_singleton y)).1
        have hyc : y ≠ c.1 := (hpair ▸ Set.mem_insert_of_mem x (Set.mem_singleton y)).2
        have hB_eq : (B : Set V) = {c.1, x, y} := by
          ext z; constructor
          · intro hz; by_cases hzc : z = c.1; · exact Or.inl hzc
            · rcases (hpair ▸ ⟨hz, hzc⟩ : z ∈ ({x, y} : Set V)) with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact hcB
            · exact hxB
            · exact hyB
        have hadj_all : G.Adj x y ∧ G.Adj c.1 x ∧ G.Adj c.1 y := by
          have hpair_adj : ∀ a b : (B : Set V), a ≠ b → (G.induce B).Adj a b := fun a b hab ↦ by
            by_contra hno
            have hlt2 : ({a,
              b} : Finset (B : Set V)).card < (Finset.univ : Finset (B : Set V)).card := by
              rw [Finset.card_univ, hB3, Finset.card_pair hab]; omega
            obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
            have had : a ≠ d := Ne.symm hd.1; have hbd : b ≠ d := Ne.symm hd.2
            refine B.2.not_isCutVertex d
              (SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mpr
                ⟨a, b, had, hbd, B.2.connected a b, fun p ↦ ?_⟩)
            cases p with
            | nil => exact (hab rfl).elim
            | @cons _ w _ haw _ =>
              have hbw : b ≠ w := fun h ↦ hno (h ▸ haw)
              have hw_eq : w = d := by
                by_contra hwd
                have h4 : ({a, b, d, w} : Finset (B : Set V)).card = 4 := by
                  rw [Finset.card_insert_of_notMem (by simp [hab, had, haw.ne]),
                    Finset.card_insert_of_notMem (by simp [hbd, hbw]),
                    Finset.card_pair (Ne.symm hwd)]
                have hle3 : ({a, b, d, w} : Finset (B : Set V)).card ≤ 3 :=
                  hB3 ▸ Finset.card_le_univ _
                omega
              exact List.mem_cons_of_mem _ (hw_eq ▸ SimpleGraph.Walk.start_mem_support _)
          exact ⟨hpair_adj ⟨x, hxB⟩ ⟨y, hyB⟩ (fun h ↦ hxy_ne (congrArg Subtype.val h)),
            hpair_adj ⟨c.1, hcB⟩ ⟨x, hxB⟩ (fun h ↦ hxc.symm (congrArg Subtype.val h)),
            hpair_adj ⟨c.1, hcB⟩ ⟨y, hyB⟩ (fun h ↦ hyc.symm (congrArg Subtype.val h))⟩
        have hS_eq : S = ({x, y}ᶜ : Set V) := by rw [← hpair]
        have hn' : Fintype.card S + 2 = n := by
          rw [← Set.toFinset_card, show S.toFinset = ({x, y}ᶜ : Set V).toFinset by
              ext z; simp [hS_eq],
            Set.toFinset_compl, Set.toFinset_insert, Set.toFinset_singleton,
            Finset.card_compl, Finset.card_pair hxy_ne, hn]
          have h2le : 2 ≤ n :=
            hn ▸ le_trans (Finset.card_pair hxy_ne).symm.le (Finset.card_le_univ _)
          omega
        have hedges : G.edgeFinset.card = G'.edgeFinset.card + 3 := by
          rw [edgeFinset_card_eq_induce_add_filter G S]
          let E3 : Finset (Sym2 V) := {s(x, y), s(c.1, x), s(c.1, y)}
          have hfilt : (G.edgeFinset.filter fun e ↦ ∃ z ∉ S, z ∈ e) = E3 := by
            ext e; induction e using Sym2.ind with | _ u v =>
              simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
                hS_eq, Set.mem_compl_iff, not_not, Set.mem_insert_iff, Set.mem_singleton_iff,
                Sym2.mem_iff, E3, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · have hstep : ∀ {p q : V}, G.Adj p q → (p = x ∨ p = y) →
                    s(p, q) = s(x, y) ∨ s(p, q) = s(c.1, x) ∨ s(p, q) = s(c.1, y) := by
                  intro p q hpq hp; rcases hp with rfl | rfl
                  · rcases hB_eq ▸ hB_closed p hxB hxc q hpq with rfl | rfl | rfl
                    · exact Or.inr (Or.inl Sym2.eq_swap)
                    · exact (hpq.ne rfl).elim
                    · exact Or.inl rfl
                  · rcases hB_eq ▸ hB_closed p hyB hyc q hpq with rfl | rfl | rfl
                    · exact Or.inr (Or.inr Sym2.eq_swap)
                    · exact Or.inl Sym2.eq_swap
                    · exact (hpq.ne rfl).elim
                rintro ⟨huv, z, hz, rfl | rfl⟩
                · exact hstep huv hz
                · simpa [Sym2.eq_swap] using hstep huv.symm hz
              · rintro (heq | heq | heq) <;> rw [Sym2.eq_iff] at heq <;>
                  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨hadj_all.1, _, Or.inl rfl, Or.inl rfl⟩
                · exact ⟨hadj_all.1.symm, _, Or.inl rfl, Or.inr rfl⟩
                · exact ⟨hadj_all.2.1, _, Or.inl rfl, Or.inr rfl⟩
                · exact ⟨hadj_all.2.1.symm, _, Or.inl rfl, Or.inl rfl⟩
                · exact ⟨hadj_all.2.2, _, Or.inr rfl, Or.inr rfl⟩
                · exact ⟨hadj_all.2.2.symm, _, Or.inr rfl, Or.inl rfl⟩
          have hE3_card : E3.card = 3 := by
            have h1 : s(x, y) ≠ s(c.1, x) := fun h ↦
              (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ hxc h1) (fun ⟨_, h2⟩ ↦ hyc h2)
            have h2 : s(x, y) ≠ s(c.1, y) := fun h ↦
              (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ hxc h1) (fun ⟨h1, _⟩ ↦ hxy_ne h1)
            have h3 : s(c.1, x) ≠ s(c.1, y) := fun h ↦
              (Sym2.eq_iff.mp h).elim (fun ⟨_, h2⟩ ↦ hxy_ne h2) (fun ⟨h1, _⟩ ↦ hyc h1.symm)
            rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
          rw [hfilt, hE3_card]
        have hadd1 : G'.matchingNumber + 1 ≤ G.matchingNumber :=
          matchingNumber_induce_add_one_le (G := G) (S := S) (a := x) (b := y)
            (by rw [hS_eq]; simp) (by rw [hS_eq]; simp) hadj_all.1
        obtain ⟨ih1, ih2⟩ := ih (Fintype.card S) (by omega) G' rfl hG'_conn hG'_free
        refine ⟨by omega, ?_⟩
        by_cases hstrict_m : G'.matchingNumber + 2 ≤ G.matchingNumber
        · exact Or.inl (by omega)
        · rcases ih2 with ih2L | ⟨ih2n, ih2R⟩
          · exact Or.inl (by omega)
          · right
            have hmeq : G.matchingNumber = G'.matchingNumber + 1 := by omega
            refine ⟨by omega, fun v ↦ le_antisymm (matchingNumber_induce_le G _) ?_⟩
            rw [hmeq]
            have hmemS : ∀ z : S, z.1 ≠ x ∧ z.1 ≠ y := fun z ↦
              ⟨fun h ↦ z.2 ⟨h ▸ hxB, h ▸ hxc⟩, fun h ↦ z.2 ⟨h ▸ hyB, h ▸ hyc⟩⟩
            have hlift : ∀ (w : S) (a b : ({v}ᶜ : Set V)),
                (∀ z : S, z ≠ w → z.1 ≠ v ∧ z.1 ≠ a.1 ∧ z.1 ≠ b.1) → G.Adj a.1 b.1 →
                G'.matchingNumber + 1 ≤ (G.induce ({v}ᶜ : Set V)).matchingNumber :=
              fun w a b hsep hab ↦ by
                let T : Set ({v}ᶜ : Set V) := {z | z.1 ∈ S ∧ z.1 ≠ w.1}
                have hiso : G'.induce ({w}ᶜ : Set S) ≃g (G.induce ({v}ᶜ : Set V)).induce T :=
                  { toFun := fun z ↦ ⟨⟨z.1.1, (hsep z.1 z.2).1⟩, z.1.2, fun h ↦ z.2 (Subtype.ext h)⟩
                    invFun := fun z ↦ ⟨⟨z.1.1, z.2.1⟩, fun h ↦ z.2.2 (congrArg Subtype.val h)⟩
                    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
                have haT : a ∉ T := fun ⟨haS, haw⟩ ↦
                  (hsep ⟨a.1, haS⟩ (fun h ↦ haw (congrArg Subtype.val h))).2.1 rfl
                have hbT : b ∉ T := fun ⟨hbS, hbw⟩ ↦
                  (hsep ⟨b.1, hbS⟩ (fun h ↦ hbw (congrArg Subtype.val h))).2.2 rfl
                have hstep := matchingNumber_induce_add_one_le (G := G.induce ({v}ᶜ : Set V))
                  (S := T) (a := a) (b := b) haT hbT hab
                rwa [← hiso.matchingNumber_eq, ih2R w] at hstep
            by_cases hvx : v = x
            · subst hvx
              exact hlift ⟨c.1, hcS⟩ ⟨c.1, hxc.symm⟩ ⟨y, hxy_ne.symm⟩
                (fun z hzw ↦ ⟨(hmemS z).1, fun h ↦ hzw (Subtype.ext h), (hmemS z).2⟩) hadj_all.2.2
            · by_cases hvy : v = y
              · subst hvy
                exact hlift ⟨c.1, hcS⟩ ⟨c.1, hyc.symm⟩ ⟨x, hxy_ne⟩
                  (fun z hzw ↦ ⟨(hmemS z).2, fun h ↦ hzw (Subtype.ext h), (hmemS z).1⟩)
                  hadj_all.2.1
              · have hvS : v ∈ S := by rw [hS_eq]; simp [hvx, hvy]
                exact hlift ⟨v, hvS⟩ ⟨x, Ne.symm hvx⟩ ⟨y, Ne.symm hvy⟩
                  (fun z hzw ↦ ⟨fun h ↦ hzw (Subtype.ext h), (hmemS z).1, (hmemS z).2⟩) hadj_all.1
    · have hnotcut : ∀ v : V, ¬ G.IsCutVertex v := fun v hv ↦ hcut ⟨⟨v, hv⟩⟩
      have huniv_blk : G.IsBlock Set.univ := by
        rw [SimpleGraph.isBlock_iff]
        let isoU : G.induce Set.univ ≃g G :=
          { toFun := Subtype.val, invFun := fun x ↦ ⟨x, trivial⟩,
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
        refine ⟨{ preconnected := fun a b ↦ (hconn a.1 b.1).map isoU.symm.toHom
                  nonempty := ⟨⟨hconn.nonempty.some, trivial⟩⟩ },
          fun v hv ↦
            hnotcut v.1 (SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mpr ?_),
          fun C _ _ hsub ↦ (Set.eq_univ_of_univ_subset hsub).symm⟩
        obtain ⟨a, b, hav, hbv, hr, hall⟩ :=
          SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hv
        refine ⟨a.1, b.1, fun h ↦ hav (Subtype.ext h), fun h ↦ hbv (Subtype.ext h),
          hr.map isoU.toHom, fun p ↦ ?_⟩
        have hmem := hall (p.map isoU.symm.toHom)
        suffices hmap : ∀ {x y : V} (q : G.Walk x y),
            v ∈ (q.map isoU.symm.toHom).support → v.1 ∈ q.support from hmap p hmem
        intro x y q; induction q with
        | nil => intro h; simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil,
            List.mem_singleton] at h ⊢; exact congrArg Subtype.val h
        | cons _ q' ihq =>
          intro h; rcases List.mem_cons.mp h with h1 | h2
          · exact (congrArg Subtype.val h1) ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ihq h2)
      have hn_le3 : n ≤ 3 := by
        have h := card_block_le_three_of_isLongCycleFree_four hfree huniv_blk
        rwa [Set.ncard_eq_toFinset_card', Set.toFinset_univ, Finset.card_univ, hn] at h
      have hn_pos : 1 ≤ n := hn ▸ Fintype.card_pos_iff.mpr hconn.nonempty
      have hedge_le : G.edgeFinset.card ≤ n.choose 2 := hn ▸ G.card_edgeFinset_le_card_choose_two
      have hm_le : 2 * G.matchingNumber ≤ n := by
        have := G.matchingNumber_le_card_div_two; rwa [Nat.card_eq_fintype_card, hn] at this
      have hm_pos_of_two : 2 ≤ n → 1 ≤ G.matchingNumber := fun h2 ↦ by
        obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
        obtain ⟨p⟩ := hconn a b
        cases p with
        | nil => exact (hab rfl).elim
        | @cons _ _ _ haw _ =>
          rw [SimpleGraph.matchingNumber_pos_iff]; intro hbot; rw [hbot] at haw; exact haw
      have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · have : (1 : ℕ).choose 2 = 0 := rfl
        refine ⟨by omega, Or.inr ⟨by omega, fun v ↦ ?_⟩⟩
        have := matchingNumber_induce_le G ({v}ᶜ : Set V); omega
      · have := hm_pos_of_two (by omega); have : (2 : ℕ).choose 2 = 1 := rfl
        exact ⟨by omega, Or.inl (by omega)⟩
      · have := hm_pos_of_two (by omega); have h3 : (3 : ℕ).choose 2 = 3 := rfl
        by_cases he2 : G.edgeFinset.card ≤ 2
        · exact ⟨by omega, Or.inl (by omega)⟩
        · have htop : ∀ a b : V, a ≠ b → G.Adj a b := by
            by_contra hno; push Not at hno; obtain ⟨a, b, hab, hnab⟩ := hno
            have hlt : G.edgeFinset.card < (⊤ : SimpleGraph V).edgeFinset.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨fun e he ↦ by
                  induction e using Sym2.ind with | _ u v =>
                    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢; exact he.ne,
                fun h ↦ by
                  have hm : s(a, b) ∈ G.edgeFinset := by
                    rw [h, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hab
                  exact hnab (SimpleGraph.mem_edgeFinset.mp hm)⟩)
            have htop_le : (⊤ : SimpleGraph V).edgeFinset.card ≤ 3 :=
              h3 ▸ hn ▸ (⊤ : SimpleGraph V).card_edgeFinset_le_card_choose_two
            omega
          refine ⟨by omega, Or.inr ⟨by omega, fun v ↦ le_antisymm
            (by have := matchingNumber_induce_le G ({v}ᶜ : Set V); omega) ?_⟩⟩
          have hcard2 : Fintype.card ({v}ᶜ : Set V) = 2 := by
            rw [← Set.toFinset_card, Set.toFinset_compl, Set.toFinset_singleton,
              Finset.card_compl, Finset.card_singleton, hn]
          obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card
            (by omega : 1 < Fintype.card ({v}ᶜ : Set V))
          have hm1 : G.matchingNumber = 1 := by omega
          rw [hm1, SimpleGraph.matchingNumber_pos_iff]; intro hbot
          have hadj : (G.induce ({v}ᶜ : Set V)).Adj a b :=
            htop a.1 b.1 (fun h ↦ hab (Subtype.ext h))
          rw [hbot] at hadj; exact hadj

private lemma card_cliqueFinset_two_le_of_isCycleMatchingFree_four {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ}
    (hG : IsCycleMatchingFree G 4 s) (hn : 2 * s + 2 ≤ Fintype.card V) :
    (G.cliqueFinset 2).card ≤ Fintype.card V + s - 2 := by
  classical
  have ⟨hfree, hmatch⟩ := isCycleMatchingFree_iff.mp hG
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hsum_v := sum_card_connectedComponent_supp G
  have hsum_e : (G.cliqueFinset 2).card =
      ∑ C : G.ConnectedComponent, (G.induce C.supp).edgeFinset.card := by
    rw [SimpleGraph.card_cliqueFinset_eq_sum_connectedComponent G (by omega)]
    exact Finset.sum_congr rfl fun C _ ↦ card_cliqueFinset_two_eq_card_edgeFinset _
  have hcomp_bound : ∀ C : G.ConnectedComponent,
      (G.induce C.supp).edgeFinset.card + 1 ≤
        Fintype.card C.supp + (G.induce C.supp).matchingNumber := fun C ↦
    (connected_isLongCycleFree_four_bound (Fintype.card C.supp) (G.induce C.supp) rfl
      (connected_induce_supp C) (hfree.induce C.supp)).1
  have hsum_m := sum_matchingNumber_connectedComponent_le G
  by_cases hcc : Fintype.card G.ConnectedComponent ≤ 1
  · have hconn : G.Connected :=
      { preconnected := fun u v ↦ SimpleGraph.ConnectedComponent.exact
          (Fintype.card_le_one_iff.mp hcc (G.connectedComponentMk u) (G.connectedComponentMk v))
        nonempty := Fintype.card_pos_iff.mp (by omega) }
    have h2 := (connected_isLongCycleFree_four_bound (Fintype.card V) G rfl hconn hfree).2
    rw [card_cliqueFinset_two_eq_card_edgeFinset]
    rcases h2 with h2L | ⟨h2n, _⟩ <;> omega
  · have htot : (G.cliqueFinset 2).card + Fintype.card G.ConnectedComponent ≤
        Fintype.card V + G.matchingNumber := by
      rw [hsum_e, ← hsum_v]
      calc (∑ C : G.ConnectedComponent, (G.induce C.supp).edgeFinset.card) +
            Fintype.card G.ConnectedComponent
          = ∑ C : G.ConnectedComponent, ((G.induce C.supp).edgeFinset.card + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
        _ ≤ ∑ C : G.ConnectedComponent,
            (Fintype.card C.supp + (G.induce C.supp).matchingNumber) :=
            Finset.sum_le_sum fun C _ ↦ hcomp_bound C
        _ = (∑ C : G.ConnectedComponent, Fintype.card C.supp) +
            ∑ C : G.ConnectedComponent, (G.induce C.supp).matchingNumber := Finset.sum_add_distrib
        _ ≤ (∑ C : G.ConnectedComponent, Fintype.card C.supp) + G.matchingNumber :=
            Nat.add_le_add_left hsum_m _
    omega

private lemma st1Graph_two_props {s n : ℕ} (hs : 1 ≤ s) (hn : 2 * s + 2 ≤ n) :
    Fintype.card (Fin (n - (s - 1) * (2 * 2 - 2)) ⊕ (Σ _ : Fin (s - 1), Fin (2 * 2 - 1 - 1))) = n ∧
    IsCycleMatchingFree (st1Graph n 2 s) 4 s ∧
    ((st1Graph n 2 s).cliqueFinset 2).card = n + s - 2 := by
  refine ⟨card_stGraph_verts (by omega), ?_, ?_⟩
  · rw [isCycleMatchingFree_def]
    exact ⟨isLongCycleFree_st1Graph (k := 2) le_rfl,
      by rw [matchingNumber_st1Graph (k := 2) le_rfl hs (by omega)]; omega⟩
  · have hz := card_cliqueFinset_st1Graph_two (n := n) (k := 2) (q := s) le_rfl (by omega)
    have hc2 : (2 : ℕ).choose 2 = 1 := rfl
    zify [show 2 ≤ n + s by omega, hs] at hz ⊢; rw [hc2] at hz; norm_num at hz ⊢; linarith

/-- Exact `k = 2` case of Theorem 1.10: `ex(n, {C_{≥ 4}, M_{s+1}}) = n + s - 2` for `s ≥ 1` and
`n ≥ 2 * s + 2`. -/
theorem genTuranNum_four_two {s : ℕ} (hs : 1 ≤ s) {n : ℕ} (hn : 2 * s + 2 ≤ n) :
    genTuranNum n 2 4 s = n + s - 2 := by
  obtain ⟨hst_verts, hst_free, hst_card⟩ := st1Graph_two_props hs hn
  apply le_antisymm
  · rw [genTuranNum_le_iff]; intro G _ hG
    simpa [Fintype.card_fin] using
      card_cliqueFinset_two_le_of_isCycleMatchingFree_four G hG (by simpa using hn)
  · have h := card_cliqueFinset_le_genTuranNum (r := 2) (st1Graph n 2 s) hst_free
    rwa [hst_verts, hst_card] at h

/-- `st1Graph n 2 s` is extremal for `ex(n, {C_{≥ 4}, M_{s+1}})` whenever `s ≥ 1` and
`n ≥ 2 * s + 2`. -/
theorem isExtremalGraph_st1Graph_two {s : ℕ} (hs : 1 ≤ s) {n : ℕ} (hn : 2 * s + 2 ≤ n) :
    IsExtremalGraph (st1Graph n 2 s) 2 4 s := by
  obtain ⟨hst_verts, hst_free, hst_card⟩ := st1Graph_two_props hs hn
  exact isExtremalGraph_iff.mpr ⟨hst_free, by rw [hst_verts, hst_card, genTuranNum_four_two hs hn]⟩

/-! ### Section 3: The `a = 3` (Acyclic) Remark -/

private lemma star_three_props {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    IsCycleMatchingFree (extremalSplitGraph n 3 1) 3 s ∧
    ((extremalSplitGraph n 3 1).cliqueFinset 2).card = n - 1 := by
  refine ⟨?_, ?_⟩
  · rw [isCycleMatchingFree_def]
    refine ⟨SimpleGraph.isLongCycleFree_extremalSplitGraph le_rfl (by omega), ?_⟩
    by_cases hn3 : 3 ≤ n
    · rw [SimpleGraph.matchingNumber_extremalSplitGraph (by omega) hn3]; omega
    · have hle := (extremalSplitGraph n 3 1).matchingNumber_le_card_div_two
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle; omega
  · by_cases hn2 : 2 ≤ n
    · rw [SimpleGraph.card_cliqueFinset_extremalSplitGraph (by omega) (by omega) (by omega),
        SimpleGraph.extremalCliqueCount_two]
      have : (3 - 1).choose 2 = 1 := rfl; omega
    · have hn1 : n = 1 := by omega
      subst hn1; rw [card_cliqueFinset_two_eq_card_edgeFinset]
      have hle := (extremalSplitGraph 1 3 1).card_edgeFinset_le_card_choose_two
      rw [Fintype.card_fin] at hle; have : (1 : ℕ).choose 2 = 0 := rfl; omega

/-- For `n ≥ 1` and `s ≥ 1`, `ex(n, K_2, {C_{≥ 3}, M_{s+1}}) = n - 1` (achieved by the star graph
`K_{1, n-1} = extremalSplitGraph n 3 1`). -/
theorem genTuranNum_three_two {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    genTuranNum n 2 3 s = n - 1 := by
  obtain ⟨hstar_free, hstar_card⟩ := star_three_props hn hs
  apply le_antisymm
  · rw [genTuranNum_le_iff]; intro G _ hG; classical
    have : Fintype G.ConnectedComponent := Fintype.ofFinite _
    have hfree : G.IsLongCycleFree 3 := (isCycleMatchingFree_iff.mp hG).1
    have hsum_e : (G.cliqueFinset 2).card =
        ∑ C : G.ConnectedComponent, (G.induce C.supp).edgeFinset.card := by
      rw [SimpleGraph.card_cliqueFinset_eq_sum_connectedComponent G (by omega)]
      exact Finset.sum_congr rfl fun C _ ↦ card_cliqueFinset_two_eq_card_edgeFinset _
    have hsum_v : ∑ C : G.ConnectedComponent, Fintype.card C.supp = n := by
      simpa [Fintype.card_fin] using sum_card_connectedComponent_supp G
    have htree : ∀ C : G.ConnectedComponent,
        (G.induce C.supp).edgeFinset.card + 1 = Fintype.card C.supp := fun C ↦
      SimpleGraph.IsTree.card_edgeFinset
        ⟨connected_induce_supp C, fun u c hc ↦ by
          have hlt := (SimpleGraph.isLongCycleFree_def _ 3).mp (hfree.induce C.supp) c hc
          have h3 := hc.three_le_length; omega⟩
    have hcc_pos : 1 ≤ Fintype.card G.ConnectedComponent :=
      Fintype.card_pos_iff.mpr ⟨G.connectedComponentMk ⟨0, by omega⟩⟩
    have hcc_sum : Fintype.card G.ConnectedComponent = ∑ _C : G.ConnectedComponent, 1 := by simp
    have htot : (G.cliqueFinset 2).card + Fintype.card G.ConnectedComponent = n :=
      calc (G.cliqueFinset 2).card + Fintype.card G.ConnectedComponent
          = (∑ C : G.ConnectedComponent, (G.induce C.supp).edgeFinset.card) +
              ∑ _C : G.ConnectedComponent, 1 := by rw [hsum_e, hcc_sum]
        _ = ∑ C : G.ConnectedComponent, ((G.induce C.supp).edgeFinset.card + 1) :=
            Finset.sum_add_distrib.symm
        _ = ∑ C : G.ConnectedComponent, Fintype.card C.supp :=
            Finset.sum_congr rfl fun C _ ↦ htree C
        _ = n := hsum_v
    omega
  · have h := card_cliqueFinset_le_genTuranNum (r := 2) (extremalSplitGraph n 3 1) hstar_free
    rwa [Fintype.card_fin, hstar_card] at h

/-- The star graph `extremalSplitGraph n 3 1` (isomorphic to `K_{1, n-1}`) is extremal for
`ex(n, K_2, {C_{≥ 3}, M_{s+1}})` whenever `n ≥ 1` and `s ≥ 1`. -/
theorem isExtremalGraph_star_three_two {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    IsExtremalGraph (extremalSplitGraph n 3 1) 2 3 s := by
  obtain ⟨hstar_free, hstar_card⟩ := star_three_props hn hs
  exact isExtremalGraph_iff.mpr
    ⟨hstar_free, by rw [Fintype.card_fin, genTuranNum_three_two hn hs]; exact hstar_card⟩

/-- For `r ≥ 3`, `ex(n, K_r, {C_{≥ 3}, M_{s+1}}) = 0` since any `K_r` contains a triangle. -/
theorem genTuranNum_three_ge_three {n r s : ℕ} (hr : 3 ≤ r) :
    genTuranNum n r 3 s = 0 := by
  apply Nat.eq_zero_of_le_zero; rw [genTuranNum_le_iff]; intro G _ hG
  apply Nat.le_zero.mpr; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro T hT
  rw [SimpleGraph.mem_cliqueFinset_iff] at hT
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq (s := T) (n := 3) (by rw [hT.2]; exact hr)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hScard
  have hclq := hT.1.subset (Finset.coe_subset.mpr hST)
  have h1 : G.Adj a b := hclq (by simp) (by simp) hab
  have h2 : G.Adj b c := hclq (by simp) (by simp) hbc
  have h3 : G.Adj c a := hclq (by simp) (by simp) hac.symm
  let cyc : G.Walk a a := .cons h1 (.cons h2 (.cons h3 .nil))
  have hcyc : cyc.IsCycle :=
    ⟨⟨⟨by simp [cyc, hab, hac, hbc, hab.symm, hac.symm]⟩, by simp [cyc]⟩,
      by simp [cyc, hbc, hab.symm, hac.symm]⟩
  have hlt := (SimpleGraph.isLongCycleFree_def G 3).mp (isCycleMatchingFree_iff.mp hG).1 cyc hcyc
  simp [cyc] at hlt

/-! ### Section 4: Pure Optimization and Algebraic Lemmas for Theorem 1.10 -/

/-- Exact closed form for `gVal k 2 x y z` when `k ≥ 2` and `1 ≤ z` (the `y`-term cancels). -/
theorem gVal_two_eq {k x y z : ℕ} (hk : 2 ≤ k) (hz : 1 ≤ z) :
    gVal k 2 x y z =
      -(k.choose 2 : ℤ) + 1 + ((k - 1 : ℕ) : ℤ) * (x : ℤ) +
        ((z.choose 2 : ℤ) - ((z - 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ)) := by
  rw [gVal_def, show 2 - 1 = 1 from rfl, Nat.choose_one_right]
  have h1 := two_mul_choose_two (2 * k - 1); have h2 := two_mul_choose_two (2 * k - 2)
  have h3 := two_mul_choose_two (k + 1); have h4 := two_mul_choose_two k
  rw [show 2 * k - 1 - 1 = 2 * k - 2 by omega] at h1
  rw [show 2 * k - 2 - 1 = 2 * k - 3 by omega] at h2
  simp only [Nat.add_sub_cancel] at h3
  have hk1 : 1 ≤ k := by omega
  have h2k1 : 1 ≤ 2 * k := by omega
  have h2k2 : 2 ≤ 2 * k := by omega
  have h2k3 : 3 ≤ 2 * k := by omega
  zify [hk1, h2k1, h2k2, h2k3, hz] at h1 h2 h3 h4 ⊢; nlinarith

/-- Simplified formula for `gVal k 2 x 0 1`. -/
theorem gVal_two_zero_one {k x : ℕ} (hk : 2 ≤ k) :
    gVal k 2 x 0 1 = -(k.choose 2 : ℤ) + 1 + ((k - 1 : ℕ) : ℤ) * (x : ℤ) := by
  rw [gVal_two_eq hk le_rfl]; simp

/-- For `1 ≤ z ≤ 2 * k - 2`, `gVal k 2 x y z ≤ gVal k 2 x 0 1`. -/
theorem gVal_two_le_zero_one {k x y z : ℕ} (hk : 2 ≤ k) (hz1 : 1 ≤ z) (hz2 : z ≤ 2 * k - 2) :
    gVal k 2 x y z ≤ gVal k 2 x 0 1 := by
  rw [gVal_two_eq hk hz1, gVal_two_zero_one hk]
  have hz := two_mul_choose_two z
  have hk1 : 1 ≤ k := by omega
  have h2k2 : 2 ≤ 2 * k := by omega
  zify [hz1, hk1, h2k2] at hz hz2 ⊢; nlinarith

/-- When `z = 2 * k - 1`, `gVal k 2 x y (2 * k - 1) = gVal k 2 (x + 1) 0 1`. -/
theorem gVal_two_max_z {k x y : ℕ} (hk : 2 ≤ k) :
    gVal k 2 x y (2 * k - 1) = gVal k 2 (x + 1) 0 1 := by
  rw [gVal_two_eq hk (by omega), gVal_two_zero_one hk, show 2 * k - 1 - 1 = 2 * k - 2 by omega]
  have hz := two_mul_choose_two (2 * k - 1)
  rw [show 2 * k - 1 - 1 = 2 * k - 2 by omega] at hz
  have hk1 : 1 ≤ k := by omega
  have h2k1 : 1 ≤ 2 * k := by omega
  have h2k2 : 2 ≤ 2 * k := by omega
  zify [hk1, h2k1, h2k2] at hz ⊢; nlinarith

private lemma div_mod_pos_props {k s : ℕ} (hk : 3 ≤ k) (hs : k - 1 ≤ s) :
    (s / (k - 1)) * (k - 1) + s % (k - 1) = s ∧ s % (k - 1) < k - 1 ∧ 1 ≤ s / (k - 1) := by
  have hdiv : (s / (k - 1)) * (k - 1) + s % (k - 1) = s := by
    simpa [Nat.mul_comm] using Nat.div_add_mod s (k - 1)
  have ht_lt : s % (k - 1) < k - 1 := Nat.mod_lt s (by omega)
  refine ⟨hdiv, ht_lt, ?_⟩
  by_contra hlt; have h0 : s / (k - 1) = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hlt)
  rw [h0, zero_mul, zero_add] at hdiv; omega

/-- Sharp upper bound for `gVal k 2` on `T1 k s` (`k ≥ 3`, `s ≥ k`). -/
theorem gVal_two_le_of_mem_T1 {k s : ℕ} (hk : 3 ≤ k) (hs : k ≤ s)
    {p : ℕ × ℕ × ℕ} (hp : p ∈ T1 k s) :
    gVal k 2 p.1 p.2.1 p.2.2 ≤
      -(k.choose 2 : ℤ) + ((k - 1 : ℕ) : ℤ) * ((s / (k - 1) - 1 : ℕ) : ℤ) +
        if 1 ≤ s % (k - 1) then 1 else 0 := by
  rcases p with ⟨x, y, z⟩; dsimp only
  obtain ⟨hz1, hz2, hsum⟩ := (mem_T1_iff hk).mp hp
  obtain ⟨hdiv, ht_lt, hq1⟩ := div_mod_pos_props hk (by omega : k - 1 ≤ s)
  set q := s / (k - 1); set t := s % (k - 1)
  have hstep : ∀ x', (k - 1) * x' + k ≤ s →
      gVal k 2 x' 0 1 ≤ -(k.choose 2 : ℤ) + ((k - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) +
        if 1 ≤ t then 1 else 0 := fun x' hx' ↦ by
    rw [gVal_two_zero_one (by omega)]
    split_ifs with ht1
    · have hxq : x' ≤ q - 1 := by
        by_contra hlt; have : (k - 1) * q ≤ (k - 1) * x' := Nat.mul_le_mul_left _ (by omega)
        have : q * (k - 1) = (k - 1) * q := mul_comm _ _; omega
      have hxz : (x' : ℤ) ≤ ((q - 1 : ℕ) : ℤ) := Int.ofNat_le.mpr hxq
      have hkn : (0 : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := Int.natCast_nonneg _; nlinarith
    · have ht0 : t = 0 := by omega
      have hq2 : 2 ≤ q := by
        by_contra hlt; have hq1' : q = 1 := by omega
        rw [hq1', one_mul, ht0, add_zero] at hdiv; omega
      have hxq : x' ≤ q - 2 := by
        by_contra hlt; have : (k - 1) * (q - 1) ≤ (k - 1) * x' := Nat.mul_le_mul_left _ (by omega)
        have hqmul : (k - 1) * (q - 1) + (k - 1) = q * (k - 1) := by
          have : q = (q - 1) + 1 := by omega
          calc (k - 1) * (q - 1) + (k - 1) = (q - 1 + 1) * (k - 1) := by ring
            _ = q * (k - 1) := by rw [← this]
        omega
      have hxz : (x' : ℤ) ≤ ((q - 2 : ℕ) : ℤ) := Int.ofNat_le.mpr hxq
      have hqsub : ((q - 1 : ℕ) : ℤ) = ((q - 2 : ℕ) : ℤ) + 1 := by omega
      have hk2 : (2 : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by omega
      nlinarith
  by_cases hz_top : z = 2 * k - 1
  · subst hz_top; rw [gVal_two_max_z (by omega)]
    rw [show (2 * k - 1 - 1) / 2 = k - 1 by omega] at hsum
    exact hstep (x + 1) (by rw [mul_add, mul_one]; omega)
  · exact le_trans (gVal_two_le_zero_one (by omega) hz1 (by omega)) (hstep x (by omega))

/-- Sharp upper bound for `gVal k 2 - 1` on `T2 k s` (`k ≥ 3`, `s ≥ k - 1`). -/
theorem gVal_two_sub_one_le_of_mem_T2 {k s : ℕ} (hk : 3 ≤ k) (hs : k - 1 ≤ s)
    {p : ℕ × ℕ × ℕ} (hp : p ∈ T2 k s) :
    gVal k 2 p.1 p.2.1 p.2.2 - ((k - 1).choose 0 : ℤ) ≤
      -(k.choose 2 : ℤ) + ((k - 1 : ℕ) : ℤ) * ((s / (k - 1) - 1 : ℕ) : ℤ) := by
  rcases p with ⟨x, y, z⟩; dsimp only
  obtain ⟨hz1, hz2, hsum⟩ := (mem_T2_iff hk).mp hp
  obtain ⟨hdiv, ht_lt, hq1⟩ := div_mod_pos_props hk hs
  set q := s / (k - 1); set t := s % (k - 1)
  have hstep : ∀ x', (k - 1) * x' + (k - 1) ≤ s →
      gVal k 2 x' 0 1 - ((k - 1).choose 0 : ℤ) ≤
        -(k.choose 2 : ℤ) + ((k - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) := fun x' hx' ↦ by
    rw [gVal_two_zero_one (by omega), Nat.choose_zero_right, Nat.cast_one]
    have hxq : x' ≤ q - 1 := by
      by_contra hlt; have : (k - 1) * q ≤ (k - 1) * x' := Nat.mul_le_mul_left _ (by omega)
      have : q * (k - 1) = (k - 1) * q := mul_comm _ _; omega
    have hxz : (x' : ℤ) ≤ ((q - 1 : ℕ) : ℤ) := Int.ofNat_le.mpr hxq
    have hkn : (0 : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := Int.natCast_nonneg _; nlinarith
  by_cases hz_top : z = 2 * k - 1
  · subst hz_top; rw [gVal_two_max_z (by omega)]
    rw [show (2 * k - 1 - 1) / 2 = k - 1 by omega] at hsum
    exact hstep (x + 1) (by rw [mul_add, mul_one]; omega)
  · have hle := gVal_two_le_zero_one (k := k) (x := x) (y := y) (z := z) (by omega) hz1 (by omega)
    have hst := hstep x (by omega); linarith

/-- Exact maximum over `T1 k s` and `T2 k s` for `r = 2`, `k ≥ 3`, `s ≥ k` (Section 4 reduction
from Theorem 1.9 to Theorem 1.10). -/
theorem max_sup'_gVal_two_eq {k s : ℕ} (hk : 3 ≤ k) (hs : k ≤ s) :
    max ((T1 k s).sup' (T1_nonempty hk hs) fun p ↦ gVal k 2 p.1 p.2.1 p.2.2)
      (((T2 k s).sup' (T2_nonempty (by omega) (by omega)) fun p ↦ gVal k 2 p.1 p.2.1 p.2.2) -
        ((k - 1).choose 0 : ℤ)) =
      -(k.choose 2 : ℤ) + ((k - 1 : ℕ) : ℤ) * ((s / (k - 1) - 1 : ℕ) : ℤ) +
        if 1 ≤ s % (k - 1) then 1 else 0 := by
  obtain ⟨hdiv, ht_lt, hq1⟩ := div_mod_pos_props hk (by omega : k - 1 ≤ s)
  set q := s / (k - 1); set t := s % (k - 1)
  have hqmul : (k - 1) * (q - 1) + (k - 1) = q * (k - 1) := by
    have hq' : q = (q - 1) + 1 := by omega
    calc (k - 1) * (q - 1) + (k - 1) = (q - 1 + 1) * (k - 1) := by ring
      _ = q * (k - 1) := by rw [← hq']
  apply le_antisymm
  · refine max_le (Finset.sup'_le _ _ fun p hp ↦ gVal_two_le_of_mem_T1 hk hs hp) ?_
    have h2 : (T2 k s).sup' (T2_nonempty (by omega) (by omega))
        (fun p ↦ gVal k 2 p.1 p.2.1 p.2.2) ≤
        -(k.choose 2 : ℤ) + ((k - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) + ((k - 1).choose 0 : ℤ) :=
      Finset.sup'_le _ _ fun p hp ↦ by
        have := gVal_two_sub_one_le_of_mem_T2 hk (by omega) hp; linarith
    split_ifs <;> linarith
  · split_ifs with ht1
    · refine le_trans ?_ (le_max_left _ _)
      have hmem : (q - 1, 0, 1) ∈ T1 k s := (mem_T1_iff hk).mpr ⟨le_rfl, by omega, by omega⟩
      have hle := Finset.le_sup' (f := fun p : ℕ × ℕ × ℕ ↦ gVal k 2 p.1 p.2.1 p.2.2) hmem
      rw [gVal_two_zero_one (by omega)] at hle; linarith
    · refine le_trans ?_ (le_max_right _ _)
      have hmem : (q - 1, 0, 1) ∈ T2 k s := (mem_T2_iff hk).mpr ⟨le_rfl, by omega, by omega⟩
      have hle := Finset.le_sup' (f := fun p : ℕ × ℕ × ℕ ↦ gVal k 2 p.1 p.2.1 p.2.2) hmem
      rw [gVal_two_zero_one (by omega)] at hle
      rw [Nat.choose_zero_right, Nat.cast_one]; linarith

/-! ### Section 5: Non-Uniqueness Counterexample for Lemma 3.1 / Corollary 1.8 (`r = 2`) -/

private lemma starSplitCliqueGraph_hub_isCutVertex {m a a₀ h : ℕ} {b : Fin h → ℕ}
    (ha₀ : 1 ≤ a₀) (hm : 2 ≤ m) (hh : 1 ≤ h) (hb : 2 ≤ b ⟨0, hh⟩) :
    (starSplitCliqueGraph m a a₀ b).IsCutVertex (Sum.inl ⟨0, by omega⟩) := by
  let G := starSplitCliqueGraph m a a₀ b
  let hub : Fin m ⊕ (Σ i : Fin h, Fin (b i - 1)) := Sum.inl ⟨0, by omega⟩
  let u : Fin m ⊕ (Σ i : Fin h, Fin (b i - 1)) := Sum.inl ⟨1, by omega⟩
  let w : Fin m ⊕ (Σ i : Fin h, Fin (b i - 1)) := Sum.inr ⟨⟨0, hh⟩, ⟨0, by omega⟩⟩
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  have huh : u ≠ hub := fun h' ↦ by have := congrArg Fin.val (Sum.inl.inj h'); simp at this
  have hwh : w ≠ hub := by simp [w, hub]
  have hadj1 : G.Adj u hub := by
    rw [starSplitCliqueGraph_adj_inl_inl, SimpleGraph.extremalSplitGraph_adj]
    exact ⟨fun h' ↦ huh (congrArg Sum.inl h'), Or.inr (Or.inl (by dsimp; omega))⟩
  have hadj2 : G.Adj hub w := by rw [starSplitCliqueGraph_adj_inl_inr]
  refine ⟨u, w, huh, hwh, (SimpleGraph.Adj.reachable hadj1).trans
    (SimpleGraph.Adj.reachable hadj2), fun p ↦ ?_⟩
  by_contra hnot
  suffices hall : ∀ {x y} (q : G.Walk x y), hub ∉ q.support →
      (∃ x', x = Sum.inl x') → ∃ y', y = Sum.inl y' by
    obtain ⟨y', hy'⟩ := hall p hnot ⟨⟨1, by omega⟩, rfl⟩; simp [w] at hy'
  intro x y q
  induction q with
  | nil => intro _ hx; exact hx
  | @cons x₁ x₂ _ hadj q' ih =>
    intro hnh ⟨x', hx'⟩; subst hx'
    have hx'0 : x'.1 ≠ 0 := fun h0 ↦
      hnh (by simp [show Sum.inl x' = hub from congrArg Sum.inl (Fin.ext h0)])
    have hx₂ : ∃ x₂', x₂ = Sum.inl x₂' := by
      cases x₂ with
      | inl x₂' => exact ⟨x₂', rfl⟩
      | inr _ => rw [starSplitCliqueGraph_adj_inl_inr] at hadj; exact (hx'0 hadj).elim
    exact ih (fun hmem ↦ hnh (List.mem_cons_of_mem _ hmem)) hx₂

/-- Explicit non-uniqueness witness for the odd-cycle edge theorem (`r = 2`, `k ≥ 2`,
`s ≥ 2 * k - 1`, `n ≥ 3 * k`): gluing one `K_{2k}` onto `extremalSplitGraph (n - (2k - 1))
(2k + 1) k` produces an `n`-vertex `{C_{≥ 2k+1}, M_{s+1}}`-free graph with the same number of
edges as `extremalSplitGraph n (2 * k + 1) k` that is not isomorphic to it (having a cut-vertex
while `extremalSplitGraph n (2 * k + 1) k` is 2-connected). -/
theorem odd_r_two_nonuniqueness_witness {k s n : ℕ} (hk : 2 ≤ k) (hs : 2 * k - 1 ≤ s)
    (hn : 3 * k ≤ n) :
    let G₂ := starSplitCliqueGraph (n - (2 * k - 1)) (2 * k + 1) k (fun _ : Fin 1 ↦ 2 * k)
    Fintype.card (Fin (n - (2 * k - 1)) ⊕ (Σ _ : Fin 1, Fin (2 * k - 1))) = n ∧
    IsCycleMatchingFree G₂ (2 * k + 1) s ∧
    (G₂.cliqueFinset 2).card = ((extremalSplitGraph n (2 * k + 1) k).cliqueFinset 2).card ∧
    ¬ Nonempty (G₂ ≃g extremalSplitGraph n (2 * k + 1) k) := by
  intro G₂; refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, one_mul]; omega
  · rw [isCycleMatchingFree_def]
    refine ⟨isLongCycleFree_starSplitCliqueGraph (by omega) (by omega) le_rfl
      (fun _ ↦ ⟨by omega, by omega⟩), ?_⟩
    have hm : G₂.matchingNumber ≤ (2 * k + 1) / 2 + ∑ _ : Fin 1, (2 * k - 1) / 2 :=
      matchingNumber_starSplitCliqueGraph_le (m := n - (2 * k - 1)) (a := 2 * k + 1)
        (a₀ := k) (b := fun _ : Fin 1 ↦ 2 * k) (by omega) (by omega) (by omega)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul] at hm
    omega
  · rw [card_cliqueFinset_starSplitCliqueGraph (by omega) (by omega) (by omega)
      (fun _ ↦ by omega) le_rfl,
      SimpleGraph.card_cliqueFinset_extremalSplitGraph (by omega) (by omega) (by omega),
      SimpleGraph.extremalCliqueCount_two, SimpleGraph.extremalCliqueCount_two]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul]
    rw [show 2 * k + 1 - k = k + 1 by omega]
    have hc := two_mul_choose_two (2 * k)
    have h1 : 2 * k - 1 ≤ n := by omega
    have h2 : k + 1 ≤ n - (2 * k - 1) := by omega
    have h3 : k + 1 ≤ n := by omega
    have h4 : 1 ≤ 2 * k := by omega
    zify [h1, h2, h3, h4] at hc ⊢; nlinarith
  · rintro ⟨e⟩
    have h2conn : (extremalSplitGraph n (2 * k + 1) k).IsVertexConnected 2 :=
      SimpleGraph.isVertexConnected_two_extremalSplitGraph hk (by omega) (by omega)
    have h2G₂ : G₂.IsVertexConnected 2 := (SimpleGraph.Iso.isVertexConnected_iff e).mp h2conn
    have hnocut := (SimpleGraph.isVertexConnected_two_iff.mp h2G₂).2.2
    exact hnocut (Sum.inl ⟨0, by omega⟩)
      (starSplitCliqueGraph_hub_isCutVertex (by omega) (by omega) le_rfl (by omega))

/-- Reindexed `Fin n` version of `odd_r_two_nonuniqueness_witness`: for `k ≥ 2`, `s ≥ 2 * k - 1`,
and `n ≥ 3 * k`, there exists a `{C_{≥ 2k+1}, M_{s+1}}`-free graph on `Fin n` with the same edge
count as `extremalSplitGraph n (2 * k + 1) k` that is not isomorphic to it. -/
theorem exists_odd_r_two_noniso_same_edges {k s n : ℕ} (hk : 2 ≤ k) (hs : 2 * k - 1 ≤ s)
    (hn : 3 * k ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsCycleMatchingFree G (2 * k + 1) s ∧
      (G.cliqueFinset 2).card = ((extremalSplitGraph n (2 * k + 1) k).cliqueFinset 2).card ∧
      ¬ Nonempty (G ≃g extremalSplitGraph n (2 * k + 1) k) := by
  obtain ⟨hcard, hfree, hedges, hnoniso⟩ := odd_r_two_nonuniqueness_witness hk hs hn
  let G₂ := starSplitCliqueGraph (n - (2 * k - 1)) (2 * k + 1) k (fun _ : Fin 1 ↦ 2 * k)
  let e : Fin n ≃ (Fin (n - (2 * k - 1)) ⊕ (Σ _ : Fin 1, Fin (2 * k - 1))) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let G : SimpleGraph (Fin n) := SimpleGraph.comap e G₂
  have instG : DecidableRel G.Adj := fun x y ↦ decidable_of_iff (G₂.Adj (e x) (e y)) Iff.rfl
  let iso : G ≃g G₂ := { toEquiv := e, map_rel_iff' := Iff.rfl }
  refine ⟨G, instG, (Iso.isCycleMatchingFree_iff iso).mpr hfree,
    (Iso.card_cliqueFinset_eq iso 2).trans hedges, fun ⟨f⟩ ↦ hnoniso ⟨iso.symm.trans f⟩⟩

end Papers.arxiv_2412_18853
