module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myungho Choi, Hojin Chu, Suh-Ryung Kim,
   "Competition-common enemy graphs of degree-bounded digraphs", arXiv:2405.13363,
   https://arxiv.org/abs/2405.13363. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Competition
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2405_13363.Defs

import Papers.arxiv_2405_13363.Preliminaries
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Minimal `(2, 2)`-Digraphs and Cycle-Boundary Bounds (`arXiv:2405.13363v1`, Section 4)

Existence, converse invariance, and local minimality properties of minimal acyclic
`(2, 2)`-degree-bounded digraphs realizing a given `(2, 2)`-CCE graph (Propositions 4.1–4.3),
absence of internal arcs on cycles in the CCE graph (Proposition 4.5), and external boundary
cardinality bounds around cycle components (Lemma 4.6) from Choi, Chu, and Kim,
*"Competition-common enemy graphs of degree-bounded digraphs"* (`arXiv:2405.13363v1`), inside
`namespace Papers.arxiv_2405_13363`, under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2405_13363
open SimpleGraph

section MinimalDigraphs

variable {V : Type*}

private lemma eraseArc_lt_of_adj {D : Digraph V} {u v : V} (h : D.Adj u v) :
    D.eraseArc u v < D := by
  refine lt_of_le_of_ne (D.eraseArc_le u v) fun heq ↦ ?_
  have hadj : (D.eraseArc u v).Adj u v := heq.symm ▸ h
  exact hadj.2 ⟨rfl, rfl⟩

private lemma arcCount_lt_of_lt [Fintype V] {D₁ D₂ : Digraph V} (hlt : D₁ < D₂) :
    D₁.arcCount < D₂.arcCount := by
  have hsub : D₁.arcSet ⊆ D₂.arcSet := fun _ hp ↦ hlt.le hp
  have hne : D₁.arcSet ≠ D₂.arcSet := by
    intro heq
    apply hlt.not_ge
    intro u v huv
    have : (u, v) ∈ D₁.arcSet := heq ▸ huv
    exact this
  rw [Digraph.arcCount_def, Digraph.arcCount_def]
  exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) (Set.toFinite _)

private lemma exists_pair_of_two_le_ncard {S : Set V} (hfin : S.Finite) (hle : 2 ≤ S.ncard) :
    ∃ a b : V, a ∈ S ∧ b ∈ S ∧ a ≠ b := by
  have hpos : 0 < S.ncard := by omega
  obtain ⟨a, ha⟩ := (Set.ncard_pos hfin).mp hpos
  have hdiff : (S \ {a}).ncard + 1 = S.ncard := Set.ncard_sdiff_singleton_add_one ha hfin
  have hpos' : 0 < (S \ {a}).ncard := by omega
  obtain ⟨b, hb⟩ := (Set.ncard_pos (hfin.subset Set.sdiff_subset)).mp hpos'
  exact ⟨a, b, ha, hb.1, fun hab ↦ hb.2 hab.symm⟩

private lemma fin_one_ne_zero {m : ℕ} [NeZero m] (hm : 2 ≤ m) : (1 : Fin m) ≠ 0 := fun h ↦ by
  have hv := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 1 < m)] at hv

private lemma fin_ne_add_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) (i : Fin m) : i ≠ i + 1 := fun h ↦
  fin_one_ne_zero hm (left_eq_add.mp h)

private lemma fin_pred_ne_succ {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : Fin m) :
    i - 1 ≠ i + 1 := by
  intro h
  have h1 : i = i + (1 + 1) := by
    calc
      i = i - 1 + 1 := (sub_add_cancel i 1).symm
      _ = i + 1 + 1 := by rw [h]
      _ = i + (1 + 1) := add_assoc i 1 1
  have hv := congrArg Fin.val (left_eq_add.mp h1)
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : 2 < m)] at hv

/-- Every finite `(2, 2)`-CCE graph admits a minimal acyclic `(2, 2)`-digraph realization
(`prop:existence_minimal`). -/
theorem exists_isMinimalBoundedCCE [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclicCCEGraph 2 2) : ∃ D : Digraph V, IsMinimalBoundedCCE G D := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨D₀, hD₀_acyc, hD₀_cce⟩ := isAcyclicCCEGraph_iff.mp hG
  have hex : ∃ n : ℕ, ∃ D : Digraph V,
      D.IsAcyclicDegreeBounded 2 2 ∧ D.cceGraph = G ∧ D.arcCount = n :=
    ⟨D₀.arcCount, D₀, hD₀_acyc, hD₀_cce, rfl⟩
  obtain ⟨D, hD_acyc, hD_cce, hD_cnt⟩ := Nat.find_spec hex
  refine ⟨D, isMinimalBoundedCCE_iff.mpr ⟨hD_acyc, hD_cce, fun D' hlt hcce ↦ ?_⟩⟩
  have hlt_cnt : D'.arcCount < Nat.find hex := by rw [← hD_cnt]; exact arcCount_lt_of_lt hlt
  exact Nat.find_min hex hlt_cnt ⟨D', hD_acyc.anti hlt.le, hcce, rfl⟩

/-- Converse invariance for properties of minimal `(2, 2)`-digraph realizations of `G`
(`prop:reverse_property_minimal`). -/
theorem forall_reverse_of_isMinimalBoundedCCE {G : SimpleGraph V} (P : Digraph V → Prop)
    (h : ∀ D : Digraph V, IsMinimalBoundedCCE G D → P D) :
    ∀ D : Digraph V, IsMinimalBoundedCCE G D → P D.reverse :=
  fun D hD ↦ h D.reverse (isMinimalBoundedCCE_reverse_iff.mpr hD)

private lemma minimal_ncard_inNeighborSet_eq_one {G : SimpleGraph V} {D : Digraph V}
    (hD : IsMinimalBoundedCCE G D) {v : V} (hv : (D.inNeighborSet v).ncard = 1) :
    (G.neighborSet v).ncard = 1 ∧
      ∀ y : V, D.Adj y v → ∃ v' ≠ v, G.Adj v v' ∧ D.Adj y v' := by
  have hdegD := hD.isAcyclicDegreeBounded.isDegreeBounded
  have hfin_in := hdegD.inNeighborSet_finite v
  obtain ⟨y₀, hy₀⟩ := (Set.ncard_pos hfin_in).mp (by omega)
  have hy₀_adj : D.Adj y₀ v := (Digraph.mem_inNeighborSet_iff).mp hy₀
  have huniq_in : ∀ p : V, D.Adj p v → p = y₀ := fun p hp ↦
    (Set.ncard_le_one_iff hfin_in).mp (by omega) ((Digraph.mem_inNeighborSet_iff).mpr hp) hy₀
  have hcce_eq := hD.cceGraph_eq
  have hnb_sub : G.neighborSet v ⊆ D.outNeighborSet y₀ \ {v} := by
    intro u hu
    have hu' : D.cceGraph.Adj v u := hcce_eq.symm ▸ hu
    obtain ⟨hne, _, p, hpv, hpu⟩ := (Digraph.cceGraph_adj D v u).mp hu'
    rw [huniq_in p hpv] at hpu
    exact ⟨(Digraph.mem_outNeighborSet_iff).mpr hpu, hne.symm⟩
  have hfin_out := hdegD.outNeighborSet_finite y₀
  have hdiff_le : (D.outNeighborSet y₀ \ {v}).ncard ≤ 1 := by
    have hmem : v ∈ D.outNeighborSet y₀ := (Digraph.mem_outNeighborSet_iff).mpr hy₀_adj
    have hadd := Set.ncard_sdiff_singleton_add_one hmem hfin_out
    have := hdegD.ncard_outNeighborSet_le y₀
    omega
  have hfin_nb : (G.neighborSet v).Finite :=
    (hfin_out.subset Set.sdiff_subset).subset hnb_sub
  have hnb_le : (G.neighborSet v).ncard ≤ 1 :=
    (Set.ncard_le_ncard hnb_sub (hfin_out.subset Set.sdiff_subset)).trans hdiff_le
  have hnb_pos : 0 < (G.neighborSet v).ncard := by
    by_contra hzero
    have hzero' : (G.neighborSet v).ncard = 0 := by omega
    have hno_adj : ∀ u : V, ¬ D.cceGraph.Adj v u := by
      intro u hu
      have humem : u ∈ G.neighborSet v := hcce_eq ▸ hu
      have hpos : 0 < (G.neighborSet v).ncard := (Set.ncard_pos hfin_nb).mpr ⟨u, humem⟩
      omega
    let D' := D.eraseArc y₀ v
    have hcce' : D'.cceGraph = G := by
      rw [← hcce_eq]
      apply le_antisymm (Digraph.cceGraph_mono (D.eraseArc_le y₀ v))
      intro a b hab
      obtain ⟨hne, ⟨x, hax, hbx⟩, ⟨z, hza, hzb⟩⟩ := (Digraph.cceGraph_adj D a b).mp hab
      refine (Digraph.cceGraph_adj D' a b).mpr ⟨hne, ⟨x, ⟨hax, ?_⟩, ⟨hbx, ?_⟩⟩,
        ⟨z, ⟨hza, ?_⟩, ⟨hzb, ?_⟩⟩⟩
      · rintro ⟨rfl, rfl⟩
        exact hne (huniq_in b hbx).symm
      · rintro ⟨rfl, rfl⟩
        exact hne (huniq_in a hax)
      · rintro ⟨rfl, rfl⟩
        exact hno_adj b hab
      · rintro ⟨rfl, rfl⟩
        exact hno_adj a hab.symm
    exact hD.ne_of_lt (eraseArc_lt_of_adj hy₀_adj) hcce'
  have hnb_eq : (G.neighborSet v).ncard = 1 := by omega
  refine ⟨hnb_eq, fun y hy ↦ ?_⟩
  obtain rfl : y = y₀ := huniq_in y hy
  obtain ⟨v', hv'⟩ := (Set.ncard_pos hfin_nb).mp (by omega)
  have hsub := hnb_sub hv'
  exact ⟨v', hsub.2, hv', (Digraph.mem_outNeighborSet_iff).mp hsub.1⟩

/-- If a vertex `v` has in-degree `1` in a minimal `(2, 2)`-digraph `D` of `G`, then `v` has
degree `1` in `G` and its unique predator has another prey adjacent to `v` in `G`
(`prop:minimal_property` (i), in-degree part). -/
theorem minimal_inDegree_eq_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Digraph V} (hD : IsMinimalBoundedCCE G D) {v : V} (hv : D.inDegree v = 1) :
    G.degree v = 1 ∧ ∀ y : V, D.Adj y v → ∃ v' ≠ v, G.Adj v v' ∧ D.Adj y v' := by
  rw [Digraph.inDegree_eq_ncard] at hv
  have h := minimal_ncard_inNeighborSet_eq_one hD hv
  rwa [SimpleGraph.ncard_neighborSet] at h

/-- If a vertex `v` has out-degree `1` in a minimal `(2, 2)`-digraph `D` of `G`, then `v` has
degree `1` in `G` and its unique prey has another predator adjacent to `v` in `G`
(`prop:minimal_property` (i), out-degree part). -/
theorem minimal_outDegree_eq_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Digraph V} (hD : IsMinimalBoundedCCE G D) {v : V} (hv : D.outDegree v = 1) :
    G.degree v = 1 ∧ ∀ y : V, D.Adj v y → ∃ v' ≠ v, G.Adj v v' ∧ D.Adj v' y := by
  have hrev := forall_reverse_of_isMinimalBoundedCCE
    (fun E ↦ E.inDegree v = 1 →
      G.degree v = 1 ∧ ∀ y : V, E.Adj y v → ∃ v' ≠ v, G.Adj v v' ∧ E.Adj y v')
    (fun _ hE hdeg ↦ minimal_inDegree_eq_one hE hdeg) D hD
  rw [Digraph.inDegree_reverse] at hrev
  simpa [Digraph.reverse_adj] using hrev hv

private lemma minimal_ncard_inNeighborSet_eq_two {G : SimpleGraph V} {D : Digraph V}
    (hD : IsMinimalBoundedCCE G D) {v w x : V} (hwv : D.Adj w v) (hxv : D.Adj x v)
    (hne : w ≠ x) : (G.neighborSet v).ncard = 2 ∨ G.Adj w x := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hdeg_ne, hnadj⟩
  have hdegD := hD.isAcyclicDegreeBounded.isDegreeBounded
  have hcce_eq := hD.cceGraph_eq
  have hfin_nb : (G.neighborSet v).Finite :=
    hcce_eq ▸ cceGraph_neighborSet_finite hdegD v
  have hnb_le2 : (G.neighborSet v).ncard ≤ 2 :=
    hcce_eq ▸ ncard_cceGraph_neighborSet_le_two hdegD v
  have hnb_le1 : (G.neighborSet v).ncard ≤ 1 := by omega
  have hin_pair : D.inNeighborSet v = {w, x} :=
    inNeighborSet_eq_pair_of_adj hdegD hwv hxv hne
  have herase : ∀ z : V, (z = w ∨ z = x) →
      (∀ b : V, G.Adj v b → ∃ y ≠ z, D.Adj y v ∧ D.Adj y b) → False := by
    intro z hzwx hpred_v
    have hzv : D.Adj z v := hzwx.elim (· ▸ hwv) (· ▸ hxv)
    let D' := D.eraseArc z v
    have hcce' : D'.cceGraph = G := by
      rw [← hcce_eq]
      apply le_antisymm (Digraph.cceGraph_mono (D.eraseArc_le z v))
      intro a b hab
      obtain ⟨hne_ab, ⟨q, haq, hbq⟩, ⟨r, hra, hrb⟩⟩ := (Digraph.cceGraph_adj D a b).mp hab
      have hnot_v : q ≠ v := by
        intro hqv
        rw [hqv] at haq hbq
        have ha : a ∈ D.inNeighborSet v := (Digraph.mem_inNeighborSet_iff).mpr haq
        have hb : b ∈ D.inNeighborSet v := (Digraph.mem_inNeighborSet_iff).mpr hbq
        rw [hin_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        have hwx : D.cceGraph.Adj w x := by
          refine (Digraph.cceGraph_adj D w x).mpr ⟨hne, ⟨v, hwv, hxv⟩, ?_⟩
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hne_ab
          · exact ⟨r, hra, hrb⟩
          · exact ⟨r, hrb, hra⟩
          · exact absurd rfl hne_ab
        exact hnadj (hcce_eq ▸ hwx)
      have hq_ne : ¬ (a = z ∧ q = v) ∧ ¬ (b = z ∧ q = v) :=
        ⟨fun h ↦ hnot_v h.2, fun h ↦ hnot_v h.2⟩
      refine (Digraph.cceGraph_adj D' a b).mpr ⟨hne_ab, ⟨q, ⟨haq, hq_ne.1⟩, ⟨hbq, hq_ne.2⟩⟩, ?_⟩
      by_cases hav : a = v
      · subst hav
        obtain ⟨y, hyz, hyv, hyb⟩ := hpred_v b (hcce_eq ▸ hab)
        exact ⟨y, ⟨hyv, fun h ↦ hyz h.1⟩, ⟨hyb, fun h ↦ hne_ab h.2.symm⟩⟩
      · by_cases hbv : b = v
        · subst hbv
          obtain ⟨y, hyz, hyv, hya⟩ := hpred_v a (hcce_eq ▸ hab.symm)
          exact ⟨y, ⟨hya, fun h ↦ hne_ab h.2⟩, ⟨hyv, fun h ↦ hyz h.1⟩⟩
        · exact ⟨r, ⟨hra, fun h ↦ hav h.2⟩, ⟨hrb, fun h ↦ hbv h.2⟩⟩
    exact hD.ne_of_lt (eraseArc_lt_of_adj hzv) hcce'
  by_cases hex : ∃ u : V, G.Adj v u
  · obtain ⟨u, hu⟩ := hex
    obtain ⟨_, _, y₀, hy₀v, hy₀u⟩ := (Digraph.cceGraph_adj D v u).mp (hcce_eq ▸ hu)
    by_cases hyw : y₀ = w
    · refine herase x (.inr rfl) fun b hb ↦ ⟨y₀, by rintro rfl; exact hne hyw.symm, hy₀v, ?_⟩
      have hbu : b = u := (Set.ncard_le_one_iff hfin_nb).mp hnb_le1 hb hu
      exact hbu ▸ hy₀u
    · refine herase w (.inl rfl) fun b hb ↦ ⟨y₀, hyw, hy₀v, ?_⟩
      have hbu : b = u := (Set.ncard_le_one_iff hfin_nb).mp hnb_le1 hb hu
      exact hbu ▸ hy₀u
  · exact herase w (.inl rfl) fun b hb ↦ False.elim (hex ⟨b, hb⟩)

/-- If a vertex `v` has two distinct predators `w, x` in a minimal `(2, 2)`-digraph `D` of `G`,
then either `v` has degree `2` in `G` or `w` and `x` are adjacent in `G`
(`prop:minimal_property` (ii), in-degree part). -/
theorem minimal_inDegree_eq_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Digraph V} (hD : IsMinimalBoundedCCE G D) {v w x : V} (hwv : D.Adj w v)
    (hxv : D.Adj x v) (hne : w ≠ x) : G.degree v = 2 ∨ G.Adj w x := by
  have h := minimal_ncard_inNeighborSet_eq_two hD hwv hxv hne
  rwa [SimpleGraph.ncard_neighborSet] at h

/-- If a vertex `v` has two distinct prey `w, x` in a minimal `(2, 2)`-digraph `D` of `G`, then
either `v` has degree `2` in `G` or `w` and `x` are adjacent in `G`
(`prop:minimal_property` (ii), out-degree part). -/
theorem minimal_outDegree_eq_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Digraph V} (hD : IsMinimalBoundedCCE G D) {v w x : V} (hvw : D.Adj v w)
    (hvx : D.Adj v x) (hne : w ≠ x) : G.degree v = 2 ∨ G.Adj w x := by
  have hrev := forall_reverse_of_isMinimalBoundedCCE
    (fun E ↦ E.Adj w v → E.Adj x v → G.degree v = 2 ∨ G.Adj w x)
    (fun _ hE hwv' hxv' ↦ minimal_inDegree_eq_two hE hwv' hxv' hne) D hD
  exact hrev hvw hvx

/-- In a minimal `(2, 2)`-digraph, any two distinct vertices have at most one common prey
(`prop:minimal_property` (iii), common prey). -/
theorem minimal_ncard_commonPreys_le_one {G : SimpleGraph V} {D : Digraph V}
    (hD : IsMinimalBoundedCCE G D) {u₁ u₂ : V} (hne : u₁ ≠ u₂) :
    (commonPreys D u₁ u₂).ncard ≤ 1 := by
  by_contra hnot
  have hle : 2 ≤ (commonPreys D u₁ u₂).ncard := by omega
  have hdegD := hD.isAcyclicDegreeBounded.isDegreeBounded
  have hfin : (commonPreys D u₁ u₂).Finite :=
    (hdegD.outNeighborSet_finite u₁).subset fun _ hx ↦ (mem_commonPreys_iff.mp hx).1
  obtain ⟨v₁, v₂, hv₁, hv₂, hnev⟩ := exists_pair_of_two_le_ncard hfin hle
  obtain ⟨hu1v1, hu2v1⟩ := mem_commonPreys_iff.mp hv₁
  obtain ⟨hu1v2, hu2v2⟩ := mem_commonPreys_iff.mp hv₂
  have hout1 : D.outNeighborSet u₁ = {v₁, v₂} :=
    outNeighborSet_eq_pair_of_adj hdegD hu1v1 hu1v2 hnev
  have hin1 : D.inNeighborSet v₁ = {u₁, u₂} :=
    inNeighborSet_eq_pair_of_adj hdegD hu1v1 hu2v1 hne
  let D' := D.eraseArc u₁ v₁
  have hcce' : D'.cceGraph = G := by
    rw [← hD.cceGraph_eq]
    apply le_antisymm (Digraph.cceGraph_mono (D.eraseArc_le u₁ v₁))
    intro a b hab
    obtain ⟨hne_ab, ⟨x, hax, hbx⟩, ⟨y, hya, hyb⟩⟩ := (Digraph.cceGraph_adj D a b).mp hab
    have hprey' : ∃ x' : V, D'.Adj a x' ∧ D'.Adj b x' := by
      by_cases hax_eq : a = u₁ ∧ x = v₁
      · rw [hax_eq.2] at hbx
        have hbin : b ∈ D.inNeighborSet v₁ := (Digraph.mem_inNeighborSet_iff).mpr hbx
        rw [hin1, Set.mem_insert_iff, Set.mem_singleton_iff] at hbin
        rcases hbin with hb | hb
        · exact absurd (hax_eq.1.trans hb.symm) hne_ab
        · rw [hax_eq.1, hb]
          exact ⟨v₂, ⟨hu1v2, fun h ↦ hnev h.2.symm⟩, ⟨hu2v2, fun h ↦ hne h.1.symm⟩⟩
      · by_cases hbx_eq : b = u₁ ∧ x = v₁
        · rw [hbx_eq.2] at hax
          have hain : a ∈ D.inNeighborSet v₁ := (Digraph.mem_inNeighborSet_iff).mpr hax
          rw [hin1, Set.mem_insert_iff, Set.mem_singleton_iff] at hain
          rcases hain with ha | ha
          · exact absurd (ha.trans hbx_eq.1.symm) hne_ab
          · rw [ha, hbx_eq.1]
            exact ⟨v₂, ⟨hu2v2, fun h ↦ hne h.1.symm⟩, ⟨hu1v2, fun h ↦ hnev h.2.symm⟩⟩
        · exact ⟨x, ⟨hax, hax_eq⟩, ⟨hbx, hbx_eq⟩⟩
    have hpred' : ∃ y' : V, D'.Adj y' a ∧ D'.Adj y' b := by
      by_cases hya_eq : y = u₁ ∧ a = v₁
      · rw [hya_eq.1] at hyb
        have hbout : b ∈ D.outNeighborSet u₁ := (Digraph.mem_outNeighborSet_iff).mpr hyb
        rw [hout1, Set.mem_insert_iff, Set.mem_singleton_iff] at hbout
        rcases hbout with hb | hb
        · exact absurd (hya_eq.2.trans hb.symm) hne_ab
        · rw [hya_eq.2, hb]
          exact ⟨u₂, ⟨hu2v1, fun h ↦ hne h.1.symm⟩, ⟨hu2v2, fun h ↦ hne h.1.symm⟩⟩
      · by_cases hyb_eq : y = u₁ ∧ b = v₁
        · rw [hyb_eq.1] at hya
          have haout : a ∈ D.outNeighborSet u₁ := (Digraph.mem_outNeighborSet_iff).mpr hya
          rw [hout1, Set.mem_insert_iff, Set.mem_singleton_iff] at haout
          rcases haout with ha | ha
          · exact absurd (ha.trans hyb_eq.2.symm) hne_ab
          · rw [ha, hyb_eq.2]
            exact ⟨u₂, ⟨hu2v2, fun h ↦ hne h.1.symm⟩, ⟨hu2v1, fun h ↦ hne h.1.symm⟩⟩
        · exact ⟨y, ⟨hya, hya_eq⟩, ⟨hyb, hyb_eq⟩⟩
    exact (Digraph.cceGraph_adj D' a b).mpr ⟨hne_ab, hprey', hpred'⟩
  exact hD.ne_of_lt (eraseArc_lt_of_adj hu1v1) hcce'

/-- In a minimal `(2, 2)`-digraph, any two distinct vertices have at most one common predator
(`prop:minimal_property` (iii), common predator). -/
theorem minimal_ncard_commonPreds_le_one {G : SimpleGraph V} {D : Digraph V}
    (hD : IsMinimalBoundedCCE G D) {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    (commonPreds D v₁ v₂).ncard ≤ 1 := by
  have hrev := forall_reverse_of_isMinimalBoundedCCE
    (fun E ↦ (commonPreys E v₁ v₂).ncard ≤ 1)
    (fun _ hE ↦ minimal_ncard_commonPreys_le_one hE hne) D hD
  simpa [commonPreys_reverse] using hrev

/-- Any two CCE-adjacent vertices in a minimal `(2, 2)`-digraph have a unique common prey
(Section 4 remark after `prop:minimal_property`). -/
theorem minimal_existsUnique_commonPrey_of_adj {G : SimpleGraph V} {D : Digraph V}
    (hD : IsMinimalBoundedCCE G D) {u₁ u₂ : V} (hadj : G.Adj u₁ u₂) :
    ∃! x : V, D.Adj u₁ x ∧ D.Adj u₂ x := by
  have hadj' : D.cceGraph.Adj u₁ u₂ := hD.cceGraph_eq.symm ▸ hadj
  obtain ⟨hne, ⟨x, h1, h2⟩, _⟩ := (Digraph.cceGraph_adj D u₁ u₂).mp hadj'
  have hfin : (commonPreys D u₁ u₂).Finite :=
    (hD.isAcyclicDegreeBounded.isDegreeBounded.outNeighborSet_finite u₁).subset
      fun _ hx ↦ (mem_commonPreys_iff.mp hx).1
  have hle := minimal_ncard_commonPreys_le_one hD hne
  refine ⟨x, ⟨h1, h2⟩, fun y hy ↦ (Set.ncard_le_one_iff hfin).mp hle
    (mem_commonPreys_iff.mpr hy) (mem_commonPreys_iff.mpr ⟨h1, h2⟩)⟩

/-- Any two CCE-adjacent vertices in a minimal `(2, 2)`-digraph have a unique common predator
(Section 4 remark after `prop:minimal_property`). -/
theorem minimal_existsUnique_commonPred_of_adj {G : SimpleGraph V} {D : Digraph V}
    (hD : IsMinimalBoundedCCE G D) {v₁ v₂ : V} (hadj : G.Adj v₁ v₂) :
    ∃! y : V, D.Adj y v₁ ∧ D.Adj y v₂ := by
  have hrev := forall_reverse_of_isMinimalBoundedCCE
    (fun E ↦ ∃! y : V, E.Adj v₁ y ∧ E.Adj v₂ y)
    (fun _ hE ↦ minimal_existsUnique_commonPrey_of_adj hE hadj) D hD
  simpa [Digraph.reverse_adj] using hrev

end MinimalDigraphs

section CycleArcsAndBoundary

variable {V : Type*}

private def finNat {m : ℕ} [NeZero m] (n : ℕ) : Fin m :=
  ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩

private lemma finNat_zero {m : ℕ} [NeZero m] : (finNat 0 : Fin m) = 0 :=
  Fin.ext (by simp [finNat])

private lemma finNat_succ {m : ℕ} [NeZero m] (hm : 2 ≤ m) (k : ℕ) :
    (finNat (k + 1) : Fin m) = finNat k + 1 :=
  Fin.ext (by simp [finNat, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m)])

private lemma finNat_val {m : ℕ} [NeZero m] (r : Fin m) : finNat r.val = r :=
  Fin.ext (by simp [finNat, Nat.mod_eq_of_lt r.isLt])

private def finMul {m : ℕ} [NeZero m] : ℕ → Fin m → Fin m
  | 0, _ => 0
  | k + 1, t => finMul k t + t

private lemma finMul_val {m : ℕ} [NeZero m] (n : ℕ) (t : Fin m) :
    (finMul n t).val = (n * t.val) % m := by
  induction n with
  | zero => simp [finMul]
  | succ k ih => simp [finMul, Fin.val_add, ih, Nat.add_mul, Nat.mod_add_mod]

private lemma finMul_self {m : ℕ} [NeZero m] (t : Fin m) : finMul m t = 0 :=
  Fin.ext (by simp [finMul_val])

private def cycleShiftCopy {D : Digraph V} {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (v : Copy (cycleGraph m) D.cceGraph) (s : Fin m) : Copy (cycleGraph m) D.cceGraph where
  toHom :=
    { toFun := fun k ↦ v (s + k)
      map_rel' := by
        intro a b hab
        apply v.toHom.map_adj
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | rfl
        · rw [← add_assoc]
          exact TauCeti.cycleGraph_adj_add_one hm (s + a)
        · rw [← add_assoc]
          exact (TauCeti.cycleGraph_adj_add_one hm (s + b)).symm }
  injective' := fun _ _ h ↦ add_left_cancel (v.injective h)

private def cycleRevCopy {D : Digraph V} {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (v : Copy (cycleGraph m) D.cceGraph) : Copy (cycleGraph m) D.cceGraph where
  toHom :=
    { toFun := fun k ↦ v (1 - k)
      map_rel' := by
        intro a b hab
        apply v.toHom.map_adj
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | rfl
        · rw [show (1 - a : Fin m) = (1 - (a + 1)) + 1 from by
            rw [sub_add_eq_sub_sub, sub_add_cancel]]
          exact (TauCeti.cycleGraph_adj_add_one hm (1 - (a + 1))).symm
        · rw [show (1 - b : Fin m) = (1 - (b + 1)) + 1 from by
            rw [sub_add_eq_sub_sub, sub_add_cancel]]
          exact TauCeti.cycleGraph_adj_add_one hm (1 - (b + 1)) }
  injective' := fun _ _ h ↦ sub_right_injective (v.injective h)

private def cycleToPathCopy {D : Digraph V} {m : ℕ}
    (v : Copy (cycleGraph m) D.cceGraph) : Copy (pathGraph m) D.cceGraph where
  toHom := ⟨v, fun h ↦ v.toHom.map_adj (pathGraph_le_cycleGraph h)⟩
  injective' := v.injective

private lemma cycle_shift_step {D : Digraph V} (hD : D.IsAcyclicDegreeBounded 2 2)
    {m : ℕ} [NeZero m] (hm4 : 4 ≤ m) (u : Copy (cycleGraph m) D.cceGraph)
    {t : Fin m} (ht2 : 2 ≤ t.val) (ht_le : t.val ≤ m - 2)
    (h0 : D.Adj (u t) (u 0)) (h1 : D.Adj (u t) (u 1)) :
    D.Adj (u (1 + t)) (u 1) ∧ D.Adj (u (1 + t)) (u 2) := by
  have hm3 : 3 ≤ m := by omega
  have h01 : (0 : Fin m) + 1 = 1 := zero_add 1
  have huniq := existsUnique_commonPred_of_cycleGraph hD.isDegreeBounded hm3 u 0
  rw [h01] at huniq
  have hpred0 : uniqueCommonPred D (u 0) (u 1) = u t :=
    uniqueCommonPred_eq huniq ⟨h0, h1⟩
  let p := cycleToPathCopy u
  have hp0 : p ⟨0, by omega⟩ = u 0 := congrArg u (Fin.ext (by simp))
  have hp1 : p ⟨1, by omega⟩ = u 1 :=
    congrArg u (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]))
  have hpt : p ⟨t.val, t.isLt⟩ = u t := congrArg u (Fin.ext rfl)
  have hpred_p : uniqueCommonPred D (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) = p ⟨t.val, t.isLt⟩ := by
    rw [hp0, hp1, hpt]; exact hpred0
  have hself := uniqueCommonPred_and_prey_eq_of_pathGraph_self hD.isDegreeBounded p (by omega)
    ht2 t.isLt hpred_p 1 (by omega)
  obtain ⟨_, hi2, hti, _, _, ha1, ha2, _, _⟩ := hself
  have hfin1 : p ⟨1, by omega⟩ = u 1 := hp1
  have hfin2 : p ⟨1 + 1, hi2⟩ = u 2 :=
    congrArg u (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 2 < m)]))
  have hfint : p ⟨t.val + 1, hti⟩ = u (1 + t) := by
    apply congrArg u
    apply Fin.ext
    rw [add_comm (1 : Fin m) t]
    simp [Fin.val_add, Nat.mod_eq_of_lt hti, Nat.mod_eq_of_lt (by omega : 1 < m)]
  rw [hfin1, hfint] at ha1
  rw [hfin2, hfint] at ha2
  exact ⟨ha1, ha2⟩

/-- In an acyclic `(2, 2)`-degree-bounded digraph `D`, there is no arc between any two vertices
lying on the same cycle in `D.cceGraph` (`prop:(2,2)`). -/
theorem not_adj_of_cycleGraph_copy {D : Digraph V} (hD : D.IsAcyclicDegreeBounded 2 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Copy (cycleGraph m) D.cceGraph) (i j : Fin m) :
    ¬ D.Adj (v i) (v j) := by
  intro hadj
  have hin := inNeighborSet_cycleGraph hD.isDegreeBounded hm v j
  have hmem : v i ∈ D.inNeighborSet (v j) := (Digraph.mem_inNeighborSet_iff).mpr hadj
  rw [hin, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hex : ∃ j₀ : Fin m, D.Adj (v i) (v j₀) ∧ D.Adj (v i) (v (j₀ + 1)) := by
    rcases hmem with hleft | hright
    · have hadj_p := adj_uniqueCommonPred_of_cceGraph_adj
        (cceGraph_adj_cycleGraph_succ hm v (j - 1))
      rw [sub_add_cancel] at hadj_p
      exact ⟨j - 1, hleft ▸ hadj_p.1, by rw [sub_add_cancel]; exact hleft ▸ hadj_p.2⟩
    · have hadj_p := adj_uniqueCommonPred_of_cceGraph_adj (cceGraph_adj_cycleGraph_succ hm v j)
      exact ⟨j, hright ▸ hadj_p.1, hright ▸ hadj_p.2⟩
  obtain ⟨j₀, hj0, hj1⟩ := hex
  let w := cycleShiftCopy hm v j₀
  let t₀ : Fin m := i - j₀
  have hwt0 : w t₀ = v i := congrArg v (add_sub_cancel j₀ i)
  have hw0 : w 0 = v j₀ := congrArg v (add_zero j₀)
  have hw1 : w 1 = v (j₀ + 1) := rfl
  have h0_adj : D.Adj (w t₀) (w 0) := by rw [hwt0, hw0]; exact hj0
  have h1_adj : D.Adj (w t₀) (w 1) := by rw [hwt0, hw1]; exact hj1
  have ht0_ne0 : t₀ ≠ 0 := fun h ↦ hD.isLoopless.not_adj_self (w 0) (h ▸ h0_adj)
  have ht0_ne1 : t₀ ≠ 1 := fun h ↦ hD.isLoopless.not_adj_self (w 1) (h ▸ h1_adj)
  have ht0_ge2 : 2 ≤ t₀.val := by
    have h0v : t₀.val ≠ 0 := fun h ↦ ht0_ne0 (Fin.ext h)
    have h1v : t₀.val ≠ 1 := fun h ↦
      ht0_ne1 (Fin.ext (by simp [h, Nat.mod_eq_of_lt (by omega : 1 < m)]))
    omega
  rcases eq_or_lt_of_le hm with rfl | hm4
  · have ht0_eq : t₀ = 2 := Fin.ext (by have := t₀.isLt; omega)
    rw [ht0_eq] at h0_adj h1_adj
    have hne01 : w 0 ≠ w 1 := w.injective.ne (fin_one_ne_zero (by omega)).symm
    have hout2 := outNeighborSet_eq_pair_of_adj hD.isDegreeBounded h0_adj h1_adj hne01
    have h12 : D.cceGraph.Adj (w 1) (w 2) :=
      cceGraph_adj_cycleGraph_succ le_rfl w 1
    have h02 : D.cceGraph.Adj (w 0) (w 2) :=
      (cceGraph_adj_cycleGraph_succ le_rfl w 2).symm
    obtain ⟨_, ⟨x12, h1x, h2x⟩, _⟩ := (Digraph.cceGraph_adj D (w 1) (w 2)).mp h12
    have hx12_mem : x12 ∈ D.outNeighborSet (w 2) := (Digraph.mem_outNeighborSet_iff).mpr h2x
    rw [hout2, Set.mem_insert_iff, Set.mem_singleton_iff] at hx12_mem
    have h10 : D.Adj (w 1) (w 0) := by
      rcases hx12_mem with rfl | rfl
      · exact h1x
      · exact False.elim (hD.isLoopless.not_adj_self (w 1) h1x)
    obtain ⟨_, ⟨x02, h0x, h2x'⟩, _⟩ := (Digraph.cceGraph_adj D (w 0) (w 2)).mp h02
    have hx02_mem : x02 ∈ D.outNeighborSet (w 2) := (Digraph.mem_outNeighborSet_iff).mpr h2x'
    rw [hout2, Set.mem_insert_iff, Set.mem_singleton_iff] at hx02_mem
    have h01 : D.Adj (w 0) (w 1) := by
      rcases hx02_mem with rfl | rfl
      · exact False.elim (hD.isLoopless.not_adj_self (w 0) h0x)
      · exact h0x
    exact hD.isAcyclic.isOriented.not_adj_symm h01 h10
  · have h11 : (1 : Fin m) + 1 = 2 := Fin.ext (by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m),
        Nat.mod_eq_of_lt (by omega : 2 < m)])
    have hstep : ∃ (u : Copy (cycleGraph m) D.cceGraph) (t : Fin m),
        2 ≤ t.val ∧ t.val ≤ m - 2 ∧ D.Adj (u t) (u 0) ∧ D.Adj (u t) (u 1) := by
      by_cases hlast : t₀.val ≤ m - 2
      · exact ⟨w, t₀, ht0_ge2, hlast, h0_adj, h1_adj⟩
      · have ht0_eq : t₀.val = m - 1 := by have := t₀.isLt; omega
        have hm_eq : m - 1 + 1 = m := by omega
        have ht0_neg : t₀ = -1 := eq_neg_of_add_eq_zero_left (Fin.ext (by
          simp only [Fin.val_add, Fin.val_zero, ht0_eq]
          rw [show (1 : Fin m).val = 1 from by simp [Nat.mod_eq_of_lt (by omega : 1 < m)],
            hm_eq, Nat.mod_self]))
        let u := cycleRevCopy hm w
        have hu0 : u 0 = w 1 := congrArg w (sub_zero 1)
        have hu1 : u 1 = w 0 := congrArg w (sub_self 1)
        have hu2 : u 2 = w (-1) := congrArg w (by
          rw [← h11, sub_add_eq_sub_sub, sub_self, zero_sub])
        have h2val : (2 : Fin m).val = 2 := by
          rw [← h11, Fin.val_add]
          simp [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : 2 < m)]
        refine ⟨u, 2, by rw [h2val], by rw [h2val]; omega, ?_, ?_⟩
        · rw [hu2, hu0, ← ht0_neg]; exact h1_adj
        · rw [hu2, hu1, ← ht0_neg]; exact h0_adj
    obtain ⟨u, t, ht2, ht_le, hu0, hu1⟩ := hstep
    have hall_nat : ∀ n : ℕ, D.Adj (u (finNat n + t)) (u (finNat n)) ∧
        D.Adj (u (finNat n + t)) (u (finNat n + 1)) := by
      intro n
      induction n with
      | zero => simpa [finNat_zero] using ⟨hu0, hu1⟩
      | succ k ih =>
        let u' := cycleShiftCopy hm u (finNat k)
        have ha : D.Adj (u' t) (u' 0) := by
          change D.Adj (u (finNat k + t)) (u (finNat k + 0))
          rw [add_zero]; exact ih.1
        have hb : D.Adj (u' t) (u' 1) := ih.2
        have hs := cycle_shift_step hD hm4 u' ht2 ht_le ha hb
        change D.Adj (u (finNat k + (1 + t))) (u (finNat k + 1)) ∧
          D.Adj (u (finNat k + (1 + t))) (u (finNat k + 2)) at hs
        have h1 : (finNat (k + 1) : Fin m) = finNat k + 1 := finNat_succ (by omega) k
        have h2 : (finNat (k + 1) : Fin m) + t = finNat k + (1 + t) := by rw [h1, add_assoc]
        have h3 : (finNat (k + 1) : Fin m) + 1 = finNat k + 2 := by rw [h1, add_assoc, h11]
        rw [h2, h3, h1]
        exact hs
    have hall : ∀ r : Fin m, D.Adj (u (r + t)) (u r) := fun r ↦ by
      simpa [finNat_val] using (hall_nat r.val).1
    have htrans : ∀ n : ℕ, 0 < n → Relation.TransGen D.Adj (u (finMul n t)) (u 0) := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simpa [finMul] using Relation.TransGen.single (hall 0)
        · change Relation.TransGen D.Adj (u (finMul k t + t)) (u 0)
          exact .head (hall (finMul k t)) (ih hk)
    have hcycle : Relation.TransGen D.Adj (u 0) (u 0) := by
      have hm_pos : 0 < m := by omega
      simpa [finMul_self] using htrans m hm_pos
    exact hD.isAcyclic.not_transGen_self (u 0) hcycle

private lemma outBoundary_cycleGraph_eq {D : Digraph V} (hD : D.IsAcyclicDegreeBounded 2 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Copy (cycleGraph m) D.cceGraph) :
    outBoundary D (Set.range v) =
      Set.range (fun i : Fin m ↦ uniqueCommonPrey D (v i) (v (i + 1))) := by
  ext x
  simp only [mem_outBoundary_iff, Set.mem_range]
  constructor
  · rintro ⟨_, y, ⟨i, rfl⟩, hxy⟩
    have hx_mem : x ∈ D.outNeighborSet (v i) := (Digraph.mem_outNeighborSet_iff).mpr hxy
    rw [outNeighborSet_cycleGraph hD.isDegreeBounded hm v i,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hx_mem
    rcases hx_mem with rfl | rfl
    · exact ⟨i - 1, by rw [sub_add_cancel]⟩
    · exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    have hadj := adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_cycleGraph_succ hm v i)
    refine ⟨?_, v i, ⟨i, rfl⟩, hadj.1⟩
    rintro ⟨j, hj⟩
    exact not_adj_of_cycleGraph_copy hD hm v i j (hj ▸ hadj.1)

private lemma inBoundary_cycleGraph_eq {D : Digraph V} (hD : D.IsAcyclicDegreeBounded 2 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Copy (cycleGraph m) D.cceGraph) :
    inBoundary D (Set.range v) =
      Set.range (fun i : Fin m ↦ uniqueCommonPred D (v i) (v (i + 1))) := by
  let vrev : Copy (cycleGraph m) D.reverse.cceGraph :=
    ⟨⟨v, fun h ↦ D.cceGraph_reverse.symm ▸ v.toHom.map_adj h⟩, v.injective⟩
  have h := outBoundary_cycleGraph_eq hD.reverse hm vrev
  simpa [outBoundary_reverse, uniqueCommonPrey_reverse, vrev] using h

/-- The external out-neighborhood of a length-`m` cycle in `D.cceGraph` has cardinality `m`
(`lem:cycle-char`). -/
theorem ncard_outBoundary_cycleGraph {D : Digraph V} (hD : D.IsAcyclicDegreeBounded 2 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Copy (cycleGraph m) D.cceGraph) :
    (outBoundary D (Set.range v)).ncard = m := by
  rw [outBoundary_cycleGraph_eq hD hm v]
  let f : Fin m → V := fun i ↦ uniqueCommonPrey D (v i) (v (i + 1))
  have hinj : Function.Injective f :=
    uniqueCommonPrey_injective_of_cycleGraph hD.isDegreeBounded hm v
  change (Set.range f).ncard = m
  rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ hinj, Set.ncard_univ,
    Nat.card_fin]

/-- The external in-neighborhood of a length-`m` cycle in `D.cceGraph` has cardinality `m`
(`lem:cycle-char`). -/
theorem ncard_inBoundary_cycleGraph {D : Digraph V} (hD : D.IsAcyclicDegreeBounded 2 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Copy (cycleGraph m) D.cceGraph) :
    (inBoundary D (Set.range v)).ncard = m := by
  rw [inBoundary_cycleGraph_eq hD hm v]
  let g : Fin m → V := fun i ↦ uniqueCommonPred D (v i) (v (i + 1))
  have hinj : Function.Injective g :=
    uniqueCommonPred_injective_of_cycleGraph hD.isDegreeBounded hm v
  change (Set.range g).ncard = m
  rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ hinj, Set.ncard_univ,
    Nat.card_fin]

private lemma ncard_sdiff_add_ncard_inter_eq {A B : Set V} (hA : A.Finite) :
    (A \ B).ncard + (A ∩ B).ncard = A.ncard := by
  have hun : (A \ B) ∪ (A ∩ B) = A := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hinter : (A \ B) ∩ (A ∩ B) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    tauto
  have h := Set.ncard_union_add_ncard_inter (A \ B) (A ∩ B) hA.sdiff (hA.inter_of_left B)
  rw [hun, hinter, Set.ncard_empty, add_zero] at h
  exact h.symm

/-- The union of the external out- and in-neighborhoods of a length-`m` cycle in `D.cceGraph` has
cardinality at least `m + 3` (`lem:cycle-char`). -/
theorem ncard_outBoundary_union_inBoundary_ge_of_cycleGraph {D : Digraph V}
    (hD : D.IsAcyclicDegreeBounded 2 2) {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (v : Copy (cycleGraph m) D.cceGraph) :
    m + 3 ≤ (outBoundary D (Set.range v) ∪ inBoundary D (Set.range v)).ncard := by
  by_contra hlt
  let O := outBoundary D (Set.range v)
  let I := inBoundary D (Set.range v)
  change ¬ m + 3 ≤ (O ∪ I).ncard at hlt
  let u : Fin m → V := fun i ↦ uniqueCommonPrey D (v i) (v (i + 1))
  let w : Fin m → V := fun i ↦ uniqueCommonPred D (v i) (v (i + 1))
  have hO_eq : O = Set.range u := outBoundary_cycleGraph_eq hD hm v
  have hI_eq : I = Set.range w := inBoundary_cycleGraph_eq hD hm v
  have hO_fin : O.Finite := by rw [hO_eq]; exact Set.finite_range u
  have hI_fin : I.Finite := by rw [hI_eq]; exact Set.finite_range w
  have hO_card : O.ncard = m := ncard_outBoundary_cycleGraph hD hm v
  have hI_card : I.ncard = m := ncard_inBoundary_cycleGraph hD hm v
  have hUI : (O ∪ I).ncard ≤ m + 2 := by omega
  have hinc := Set.ncard_union_add_ncard_inter O I hO_fin hI_fin
  have hdiff := ncard_sdiff_add_ncard_inter_eq (B := I) hO_fin
  have hOI_ge : 1 ≤ (O ∩ I).ncard := by omega
  have hdiff_le : (O \ I).ncard ≤ 2 := by omega
  have hu_inj : Function.Injective u :=
    uniqueCommonPrey_injective_of_cycleGraph hD.isDegreeBounded hm v
  have hstep : ∀ x ∈ O ∩ I, ∃ x' ∈ O ∩ I, Relation.TransGen D.Adj x x' := by
    intro x ⟨_, hxI⟩
    rw [hI_eq, Set.mem_range] at hxI
    obtain ⟨j, rfl⟩ := hxI
    have hpred := adj_uniqueCommonPred_of_cceGraph_adj (cceGraph_adj_cycleGraph_succ hm v j)
    have hprey_prev : D.Adj (v j) (u (j - 1)) :=
      (congrArg (fun z ↦ D.Adj z (u (j - 1))) (congrArg v (sub_add_cancel j 1))).mp
        (adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_cycleGraph_succ hm v (j - 1))).2
    have hprey_cur : D.Adj (v j) (u j) :=
      (adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_cycleGraph_succ hm v j)).1
    have hprey_next : D.Adj (v (j + 1)) (u (j + 1)) :=
      (adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_cycleGraph_succ hm v (j + 1))).1
    let S : Set V := {u (j - 1), u j, u (j + 1)}
    have hS_sub : S ⊆ O := by
      rintro y (rfl | rfl | rfl) <;> rw [hO_eq] <;> exact Set.mem_range_self _
    have hne1 : j - 1 ≠ j := by
      intro heq
      exact fin_ne_add_one (by omega) (j - 1) (by rw [sub_add_cancel]; exact heq)
    have hne2 : j - 1 ≠ j + 1 := fin_pred_ne_succ hm j
    have hne3 : j ≠ j + 1 := fin_ne_add_one (by omega) j
    have hS_card : S.ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hu_inj.ne hne1, hu_inj.ne hne2]) (Set.toFinite _),
        Set.ncard_pair (hu_inj.ne hne3)]
    have hnot_sub : ¬ S ⊆ O \ I := fun hsub ↦ by
      have := Set.ncard_le_ncard hsub hO_fin.sdiff
      omega
    obtain ⟨x', hx'S, hx'not⟩ := Set.not_subset.mp hnot_sub
    have hx'O : x' ∈ O := hS_sub hx'S
    have hx'I : x' ∈ I := by
      by_contra hnI
      exact hx'not ⟨hx'O, hnI⟩
    refine ⟨x', ⟨hx'O, hx'I⟩, ?_⟩
    rcases hx'S with rfl | rfl | rfl
    · exact .tail (.single hpred.1) hprey_prev
    · exact .tail (.single hpred.1) hprey_cur
    · exact .tail (.single hpred.2) hprey_next
  have hOI_ne : (O ∩ I).Nonempty := (Set.ncard_pos (hO_fin.inter_of_left I)).mp hOI_ge
  let T := ↥(O ∩ I)
  let R : T → T → Prop := fun a b ↦ Relation.TransGen D.Adj b.1 a.1
  have : IsTrans T R := ⟨fun _ _ _ hab hbc ↦ hbc.trans hab⟩
  have : Std.Irrefl R := ⟨fun a haa ↦ hD.isAcyclic.not_transGen_self a.1 haa⟩
  have : Finite T := (hO_fin.inter_of_left I).to_subtype
  have : Nonempty T := hOI_ne.to_subtype
  obtain ⟨xmin, -, hmin⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl R).has_min Set.univ Set.univ_nonempty
  obtain ⟨x', hx'OI, htrans⟩ := hstep xmin.1 xmin.2
  exact hmin ⟨x', hx'OI⟩ (Set.mem_univ _) htrans

/-- The intersection of the external out- and in-neighborhoods of a length-`m` cycle in `D.cceGraph`
has cardinality at most `m - 3` (`lem:cycle-char`). -/
theorem ncard_outBoundary_inter_inBoundary_le_of_cycleGraph {D : Digraph V}
    (hD : D.IsAcyclicDegreeBounded 2 2) {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (v : Copy (cycleGraph m) D.cceGraph) :
    (outBoundary D (Set.range v) ∩ inBoundary D (Set.range v)).ncard ≤ m - 3 := by
  let O := outBoundary D (Set.range v)
  let I := inBoundary D (Set.range v)
  change (O ∩ I).ncard ≤ m - 3
  have hO_fin : O.Finite := by
    change (outBoundary D (Set.range v)).Finite
    rw [outBoundary_cycleGraph_eq hD hm v]; exact Set.finite_range _
  have hI_fin : I.Finite := by
    change (inBoundary D (Set.range v)).Finite
    rw [inBoundary_cycleGraph_eq hD hm v]; exact Set.finite_range _
  have hinc := Set.ncard_union_add_ncard_inter O I hO_fin hI_fin
  have hO_card : O.ncard = m := ncard_outBoundary_cycleGraph hD hm v
  have hI_card : I.ncard = m := ncard_inBoundary_cycleGraph hD hm v
  have hUI : m + 3 ≤ (O ∪ I).ncard := ncard_outBoundary_union_inBoundary_ge_of_cycleGraph hD hm v
  omega

end CycleArcsAndBoundary

end Papers.arxiv_2405_13363
