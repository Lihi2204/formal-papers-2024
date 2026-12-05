module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Paluch, Mateusz Wasylkiewicz,
   "Clique-free t-matchings in degree-bounded graphs", arXiv:2405.00429 (v1),
   https://arxiv.org/abs/2405.00429v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00429.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Overlapping Forbidden Subgraphs for Restricted $t$-Matchings

This module formalizes the structural overlap lemmas, the classification of unproblematic and
problematic forbidden subgraphs, pairwise vertex-disjointness of problematic subgraphs, and the
weight-nonincreasing local edge-replacement procedure covering all unproblematic forbidden
subgraphs for the weighted bounded restricted $t$-matching problem ($t \ge 3$) from
Paluch and Wasylkiewicz (`arXiv:2405.00429v1`).

## Main declarations

- `Papers.arxiv_2405_00429.cliques_kt_overlap`: two distinct overlapping $K_{t+1}$ subgraphs in
  a $t$-bounded graph intersect in a $K_t$.
- `Papers.arxiv_2405_00429.cliques_ktt_overlap`,
  `Papers.arxiv_2405_00429.cliques_ktt_contains_sub_ktt`,
  `Papers.arxiv_2405_00429.cliques_ktt_overlap_cases`: two distinct overlapping $K_{t,t}$
  subgraphs ($t \ge 3$) intersect in either $K_{t-1,t-1}$ or $K_{t,t-1}$.
- `Papers.arxiv_2405_00429.cliques_kt_ktt_overlap`: an overlapping $K_{t+1}$ and $K_{t,t}$
  ($t \ge 3$) force $t = 3$, vertex inclusion $V(K_4) \subseteq V(K_{3,3})$, and intersection
  $K_{2,2}$.
- `Papers.arxiv_2405_00429.IsUnproblematicRestricted`,
  `Papers.arxiv_2405_00429.IsProblematicRestricted`: unproblematic and problematic forbidden
  subgraphs.
- `Papers.arxiv_2405_00429.cliques_disjoint_problematic`: distinct problematic forbidden
  subgraphs are pairwise vertex-disjoint.
- `Papers.arxiv_2405_00429.cliques_removing`: a co-$t$-matching missing an unproblematic
  forbidden subgraph can be modified without increasing weight to cover it while preserving all
  previously covered forbidden subgraphs.
- `Papers.arxiv_2405_00429.cliques_cover_all_of_cover_problematic`: iterated covering of all
  forbidden subgraphs starting from any co-$t$-matching covering the problematic ones.

## Source correspondence

`cliques.tex` (`arXiv:2405.00429v1`), Subsection 4.2:
- `lem:cliques-kt-description` (`cliques.tex:290-295`),
- `lem:cliques-ktt-description` (`cliques.tex:299-304`),
- `lem:cliques-kt-ktt-description` (`cliques.tex:308-313`),
- `def:cliques-unproblematic-kt` and `def:cliques-unproblematic-ktt` (`cliques.tex:323-344`),
- `lem:cliques-disjoint-problematic` (`cliques.tex:349-360`),
- `lem:cliques-removing` (`cliques.tex:365-376`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_00429

open SimpleGraph PaperLib.SimpleGraph Finset

section OverlapHelpers

variable {V : Type*} {G : SimpleGraph V}

private lemma card_inter_ge_of_subset_neighborFinset [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {t : ℕ} (hb : IsBoundedGraph G t) {v : V} {S₁ S₂ : Finset V}
    (h1 : S₁ ⊆ G.neighborFinset v) (h2 : S₂ ⊆ G.neighborFinset v)
    (hc1 : S₁.card = t) (hc2 : S₂.card = t) :
    t - 1 ≤ (S₁ ∩ S₂).card := by
  have hunion : (S₁ ∪ S₂).card ≤ t + 1 :=
    (Finset.card_le_card (Finset.union_subset h1 h2)).trans
      (by rw [G.card_neighborFinset_eq_degree]; exact (isBoundedGraph_iff G t).mp hb v)
  have hadd := Finset.card_union_add_card_inter S₁ S₂
  omega

private lemma exists_unique_insert_of_subset_card_succ [DecidableEq V] {S T : Finset V}
    (hsub : S ⊆ T) (hcard : T.card = S.card + 1) :
    ∃ u ∈ T, u ∉ S ∧ T = insert u S := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hsub]; omega)
  obtain ⟨huT, huS⟩ := Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)
  refine ⟨u, huT, huS, ?_⟩
  ext x
  simp only [Finset.mem_insert]
  refine ⟨fun hxT ↦ ?_, ?_⟩
  · by_cases hxS : x ∈ S
    · exact Or.inr hxS
    · left
      have hx : x ∈ T \ S := Finset.mem_sdiff.mpr ⟨hxT, hxS⟩
      rwa [hu, Finset.mem_singleton] at hx
  · rintro (rfl | hxS)
    · exact huT
    · exact hsub hxS

private lemma kt_adj_of_ne {t : ℕ} (H : G.EquipartiteSubgraph (t + 1) 1) {u v : V}
    (hu : u ∈ H.verts) (hv : v ∈ H.verts) (huv : u ≠ v) : G.Adj u v := by
  have ht : 1 ≤ t := by have := H.two_le; omega
  rw [← EquipartiteSubgraph.cliqueEquiv_apply_coe ht H] at hu hv
  exact (H.cliqueEquiv ht).2.isClique hu hv huv

private lemma kt_erase_subset_neighborFinset [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {t : ℕ} (H : G.EquipartiteSubgraph (t + 1) 1) {v : V} (hv : v ∈ H.verts) :
    H.verts.erase v ⊆ G.neighborFinset v := fun u hu ↦
  (G.mem_neighborFinset v u).mpr
    (kt_adj_of_ne H hv (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu).symm)

private lemma kt_mem_edges_iff [DecidableEq V] {t : ℕ} (H : G.EquipartiteSubgraph (t + 1) 1)
    {u v : V} : s(u, v) ∈ H.edges ↔ u ∈ H.verts ∧ v ∈ H.verts ∧ u ≠ v := by
  have ht : 1 ≤ t := by have := H.two_le; omega
  simpa [EquipartiteSubgraph.cliqueEquiv_apply_coe] using H.mem_edges_cliqueEquiv_iff ht u v

private lemma kt_ext_verts {t : ℕ} {H₁ H₂ : G.EquipartiteSubgraph (t + 1) 1}
    (h : H₁.verts = H₂.verts) : H₁ = H₂ := by
  have ht : 1 ≤ t := by have := H₁.two_le; omega
  exact (EquipartiteSubgraph.cliqueEquiv ht (G := G)).injective
    (Subtype.ext (by simpa [EquipartiteSubgraph.cliqueEquiv_apply_coe] using h))

private lemma ktt_classes_ne [DecidableEq V] {t : ℕ} {H : G.EquipartiteSubgraph 2 t}
    {A B : Finset V} (h : H.classes = {A, B}) : A ≠ B := by
  rintro rfl
  have hc := H.card_classes
  rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at hc
  omega

private lemma ktt_mem_left [DecidableEq V] {t : ℕ} {H : G.EquipartiteSubgraph 2 t}
    {A B : Finset V} (h : H.classes = {A, B}) : A ∈ H.classes := by
  rw [h]; exact Finset.mem_insert_self A {B}

private lemma ktt_mem_right [DecidableEq V] {t : ℕ} {H : G.EquipartiteSubgraph 2 t}
    {A B : Finset V} (h : H.classes = {A, B}) : B ∈ H.classes := by
  rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self B)

private lemma ktt_card_left [DecidableEq V] {t : ℕ} {H : G.EquipartiteSubgraph 2 t}
    {A B : Finset V} (h : H.classes = {A, B}) : A.card = t :=
  H.card_mem A (ktt_mem_left h)

private lemma ktt_card_right [DecidableEq V] {t : ℕ} {H : G.EquipartiteSubgraph 2 t}
    {A B : Finset V} (h : H.classes = {A, B}) : B.card = t :=
  H.card_mem B (ktt_mem_right h)

private lemma ktt_disjoint [DecidableEq V] {t : ℕ} {H : G.EquipartiteSubgraph 2 t}
    {A B : Finset V} (h : H.classes = {A, B}) : Disjoint A B :=
  H.pairwiseDisjoint (ktt_mem_left h) (ktt_mem_right h) (ktt_classes_ne h)

private lemma ktt_verts_eq [DecidableEq V] {t : ℕ} {H : G.EquipartiteSubgraph 2 t}
    {A B : Finset V} (h : H.classes = {A, B}) : H.verts = A ∪ B := by
  ext v
  simp only [EquipartiteSubgraph.mem_verts, h, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_union]
  exact ⟨fun ⟨_, hc, hv⟩ ↦ hc.elim (· ▸ Or.inl hv) (· ▸ Or.inr hv),
    fun hv ↦ hv.elim (fun hA ↦ ⟨A, Or.inl rfl, hA⟩) (fun hB ↦ ⟨B, Or.inr rfl, hB⟩)⟩

private lemma ktt_mem_edges_iff [DecidableEq V] {t : ℕ} {H : G.EquipartiteSubgraph 2 t}
    {A B : Finset V} (h : H.classes = {A, B}) {u v : V} :
    s(u, v) ∈ H.edges ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
  rw [EquipartiteSubgraph.mk_mem_edges]
  have hAB : A ≠ B := ktt_classes_ne h
  constructor
  · rintro ⟨c₁, hc₁, c₂, hc₂, hne, hu, hv⟩
    rw [h, Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact absurd rfl hne
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact ⟨A, ktt_mem_left h, B, ktt_mem_right h, hAB, hu, hv⟩
    · exact ⟨B, ktt_mem_right h, A, ktt_mem_left h, hAB.symm, hu, hv⟩

private lemma ktt_orient_of_mem_edges [DecidableEq V] {t : ℕ} {K : G.EquipartiteSubgraph 2 t}
    {u v : V} (hmem : s(u, v) ∈ K.edges) :
    ∃ X Y : Finset V, K.classes = {X, Y} ∧ u ∈ X ∧ v ∈ Y := by
  obtain ⟨C, D, _, hK⟩ := Finset.card_eq_two.mp K.card_classes
  rcases (ktt_mem_edges_iff hK).mp hmem with ⟨huC, hvD⟩ | ⟨huD, hvC⟩
  · exact ⟨C, D, hK, huC, hvD⟩
  · exact ⟨D, C, by rw [hK, Finset.pair_comm], huD, hvC⟩

private lemma ktt_right_subset_neighborFinset [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {t : ℕ} {H : G.EquipartiteSubgraph 2 t} {A B : Finset V} (h : H.classes = {A, B})
    {a : V} (ha : a ∈ A) : B ⊆ G.neighborFinset a := fun b hb ↦
  (G.mem_neighborFinset a b).mpr
    (H.adj_of_ne A (ktt_mem_left h) B (ktt_mem_right h) (ktt_classes_ne h) a ha b hb)

private lemma ktt_left_subset_neighborFinset [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {t : ℕ} {H : G.EquipartiteSubgraph 2 t} {A B : Finset V} (h : H.classes = {A, B})
    {b : V} (hb : b ∈ B) : A ⊆ G.neighborFinset b :=
  ktt_right_subset_neighborFinset (by rw [h, Finset.pair_comm]) hb

private def ktt_of_subsets [DecidableEq V] {t q : ℕ} {H : G.EquipartiteSubgraph 2 t}
    {A B A' B' : Finset V} (h : H.classes = {A, B}) (hq : 1 ≤ q)
    (hA'sub : A' ⊆ A) (hB'sub : B' ⊆ B) (hA'card : A'.card = q) (hB'card : B'.card = q) :
    G.EquipartiteSubgraph 2 q :=
  have hdisj' : Disjoint A' B' := (ktt_disjoint h).mono hA'sub hB'sub
  have hne' : A' ≠ B' := fun heq ↦ by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A'.card)
    exact Finset.disjoint_left.mp hdisj' hx (heq ▸ hx)
  mkEquipartiteSubgraph {A', B'} le_rfl hq (Finset.card_pair hne')
    (fun c hc ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> assumption)
    (fun c₁ hc₁ c₂ hc₂ hne u hu v hv ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
      rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
      · exact absurd rfl hne
      · exact H.adj_of_ne A (ktt_mem_left h) B (ktt_mem_right h) (ktt_classes_ne h)
          u (hA'sub hu) v (hB'sub hv)
      · exact H.adj_of_ne B (ktt_mem_right h) A (ktt_mem_left h) (ktt_classes_ne h).symm
          u (hB'sub hu) v (hA'sub hv)
      · exact absurd rfl hne)

private lemma ktt_disjoint_opp [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t)
    {H₁ H₂ : G.EquipartiteSubgraph 2 t} {A₁ B₁ A₂ B₂ : Finset V}
    (h1 : H₁.classes = {A₁, B₁}) (h2 : H₂.classes = {A₂, B₂})
    (hA : t - 1 ≤ (A₁ ∩ A₂).card) : Disjoint A₁ B₂ := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have hdisj_BA : Disjoint B₁ (A₁ ∩ A₂) :=
    (ktt_disjoint h1).symm.mono_right Finset.inter_subset_left
  have hcard : B₁.card + (A₁ ∩ A₂).card ≤ G.degree x := by
    rw [← Finset.card_union_of_disjoint hdisj_BA, ← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card (Finset.union_subset (ktt_right_subset_neighborFinset h1 hx1)
      (Finset.inter_subset_right.trans (ktt_left_subset_neighborFinset h2 hx2)))
  have hdeg := (isBoundedGraph_iff G t).mp hb x
  rw [ktt_card_right h1] at hcard
  omega

private lemma ktt_overlap_aligned [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t)
    {H₁ H₂ : G.EquipartiteSubgraph 2 t} {A₁ B₁ A₂ B₂ : Finset V}
    (h1 : H₁.classes = {A₁, B₁}) (h2 : H₂.classes = {A₂, B₂})
    (hA_ne : (A₁ ∩ A₂).Nonempty) :
    t - 1 ≤ (A₁ ∩ A₂).card ∧ t - 1 ≤ (B₁ ∩ B₂).card ∧
      Disjoint A₁ B₂ ∧ Disjoint B₁ A₂ ∧
      ∀ u v : V, s(u, v) ∈ H₁.edges ∩ H₂.edges ↔
        (u ∈ A₁ ∩ A₂ ∧ v ∈ B₁ ∩ B₂) ∨ (u ∈ B₁ ∩ B₂ ∧ v ∈ A₁ ∩ A₂) := by
  obtain ⟨v, hv⟩ := hA_ne
  obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
  have hB : t - 1 ≤ (B₁ ∩ B₂).card :=
    card_inter_ge_of_subset_neighborFinset hb
      (ktt_right_subset_neighborFinset h1 hv1) (ktt_right_subset_neighborFinset h2 hv2)
      (ktt_card_right h1) (ktt_card_right h2)
  obtain ⟨v', hv'⟩ := Finset.card_pos.mp (by omega : 0 < (B₁ ∩ B₂).card)
  obtain ⟨hv'1, hv'2⟩ := Finset.mem_inter.mp hv'
  have hA : t - 1 ≤ (A₁ ∩ A₂).card :=
    card_inter_ge_of_subset_neighborFinset hb
      (ktt_left_subset_neighborFinset h1 hv'1) (ktt_left_subset_neighborFinset h2 hv'2)
      (ktt_card_left h1) (ktt_card_left h2)
  have hdisjA1B2 : Disjoint A₁ B₂ := ktt_disjoint_opp ht hb h1 h2 hA
  have hdisjB1A2 : Disjoint B₁ A₂ :=
    ktt_disjoint_opp ht hb (by rw [h1, Finset.pair_comm]) (by rw [h2, Finset.pair_comm]) hB
  refine ⟨hA, hB, hdisjA1B2, hdisjB1A2, fun u v ↦ ?_⟩
  rw [Finset.mem_inter, ktt_mem_edges_iff h1, ktt_mem_edges_iff h2]
  constructor
  · rintro ⟨(⟨hu1, hv1⟩ | ⟨hu1, hv1⟩), (⟨hu2, hv2⟩ | ⟨hu2, hv2⟩)⟩
    · exact Or.inl ⟨Finset.mem_inter.mpr ⟨hu1, hu2⟩, Finset.mem_inter.mpr ⟨hv1, hv2⟩⟩
    · exact absurd hu2 (Finset.disjoint_left.mp hdisjA1B2 hu1)
    · exact absurd hu2 (Finset.disjoint_left.mp hdisjB1A2 hu1)
    · exact Or.inr ⟨Finset.mem_inter.mpr ⟨hu1, hu2⟩, Finset.mem_inter.mpr ⟨hv1, hv2⟩⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
      obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
      exact ⟨Or.inl ⟨hu1, hv1⟩, Or.inl ⟨hu2, hv2⟩⟩
    · obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
      obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
      exact ⟨Or.inr ⟨hu1, hv1⟩, Or.inr ⟨hu2, hv2⟩⟩

private lemma exists_le_of_sum_le {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {f g : α → ℝ} (hsum : ∑ x ∈ S, f x ≤ ∑ x ∈ S, g x) :
    ∃ x ∈ S, f x ≤ g x := by
  by_contra h
  push Not at h
  have hlt : ∑ x ∈ S, g x < ∑ x ∈ S, f x := Finset.sum_lt_sum_of_nonempty hS h
  linarith

private lemma sym2_mk_ne_of_ne {x y z : V} (hxy : x ≠ y) (hzy : z ≠ y) :
    s(x, z) ≠ s(y, z) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
  · exact hxy h'
  · exact hzy h'

private lemma sum_inter_add_sum_sdiff {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ) :
    (∑ x ∈ s ∩ t, f x) + (∑ x ∈ s \ t, f x) = ∑ x ∈ s, f x := by
  have h := Finset.sum_sdiff (f := f) (Finset.inter_subset_left : s ∩ t ⊆ s)
  rw [Finset.sdiff_inter_self_left] at h
  linarith

end OverlapHelpers

section OverlapLemmas

variable {V : Type*} {G : SimpleGraph V}

/-- Exact dichotomy for two distinct aligned `K_{t,t}` subgraphs: their intersection is either
`K_{t-1, t-1}` or `K_{t, t-1}` (with one matching color class equal and the other sharing `t - 1`
vertices). -/
theorem cliques_ktt_overlap_cases [DecidableEq V] {t : ℕ} {H₁ H₂ : G.EquipartiteSubgraph 2 t}
    (hne : H₁ ≠ H₂) {A₁ B₁ A₂ B₂ : Finset V}
    (h1 : H₁.classes = {A₁, B₁}) (h2 : H₂.classes = {A₂, B₂})
    (hA : t - 1 ≤ (A₁ ∩ A₂).card) (hB : t - 1 ≤ (B₁ ∩ B₂).card) :
    ((A₁ ∩ A₂).card = t - 1 ∧ (B₁ ∩ B₂).card = t - 1) ∨
      (A₁ = A₂ ∧ (B₁ ∩ B₂).card = t - 1) ∨
      ((A₁ ∩ A₂).card = t - 1 ∧ B₁ = B₂) := by
  have hAle : (A₁ ∩ A₂).card ≤ t :=
    (Finset.card_le_card Finset.inter_subset_left).trans (ktt_card_left h1).le
  have hBle : (B₁ ∩ B₂).card ≤ t :=
    (Finset.card_le_card Finset.inter_subset_left).trans (ktt_card_right h1).le
  have hA_eq : (A₁ ∩ A₂).card = t → A₁ = A₂ := fun hc ↦
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [ktt_card_left h1]; omega)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [ktt_card_left h2]; omega))
  have hB_eq : (B₁ ∩ B₂).card = t → B₁ = B₂ := fun hc ↦
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [ktt_card_right h1]; omega)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [ktt_card_right h2]; omega))
  by_cases hAc : (A₁ ∩ A₂).card = t <;> by_cases hBc : (B₁ ∩ B₂).card = t
  · exact absurd (EquipartiteSubgraph.ext (by rw [h1, h2, hA_eq hAc, hB_eq hBc])) hne
  · exact Or.inr (Or.inl ⟨hA_eq hAc, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, hB_eq hBc⟩)
  · exact Or.inl ⟨by omega, by omega⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Two distinct overlapping `(t + 1)`-cliques in a `t`-bounded graph intersect in a `t`-clique,
each containing a unique vertex outside the other. -/
theorem cliques_kt_overlap {t : ℕ} (hb : IsBoundedGraph G t)
    {H₁ H₂ : G.EquipartiteSubgraph (t + 1) 1} (hne : H₁ ≠ H₂)
    (hinter : (H₁.verts ∩ H₂.verts).Nonempty) :
    (H₁.verts ∩ H₂.verts).card = t ∧
      G.IsNClique t (H₁.verts ∩ H₂.verts) ∧
      ∃ u₁ ∈ H₁.verts, ∃ u₂ ∈ H₂.verts,
        u₁ ∉ H₂.verts ∧ u₂ ∉ H₁.verts ∧
        H₁.verts = insert u₁ (H₁.verts ∩ H₂.verts) ∧
        H₂.verts = insert u₂ (H₁.verts ∩ H₂.verts) := by
  obtain ⟨v, hv⟩ := hinter
  obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
  have hcard1 : H₁.verts.card = t + 1 := H₁.card_verts.trans (Nat.mul_one _)
  have hcard2 : H₂.verts.card = t + 1 := H₂.card_verts.trans (Nat.mul_one _)
  have hge : t - 1 ≤ (H₁.verts.erase v ∩ H₂.verts.erase v).card :=
    card_inter_ge_of_subset_neighborFinset hb
      (kt_erase_subset_neighborFinset H₁ hv1) (kt_erase_subset_neighborFinset H₂ hv2)
      (by rw [Finset.card_erase_of_mem hv1, hcard1]; omega)
      (by rw [Finset.card_erase_of_mem hv2, hcard2]; omega)
  have hins : H₁.verts ∩ H₂.verts = insert v (H₁.verts.erase v ∩ H₂.verts.erase v) := by
    ext x
    by_cases hxv : x = v
    · subst hxv; simp [hv1, hv2]
    · simp [hxv]
  have hcard_ge : t ≤ (H₁.verts ∩ H₂.verts).card := by
    rw [hins, Finset.card_insert_of_notMem (by simp)]
    have := H₁.two_le; omega
  have hcard_le : (H₁.verts ∩ H₂.verts).card ≤ t + 1 :=
    (Finset.card_le_card Finset.inter_subset_left).trans hcard1.le
  have hcard_ne : (H₁.verts ∩ H₂.verts).card ≠ t + 1 := fun heq ↦
    hne (kt_ext_verts
      ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))))
  have hcard : (H₁.verts ∩ H₂.verts).card = t := by omega
  have hclique : G.IsNClique t (H₁.verts ∩ H₂.verts) :=
    ⟨fun _ hx _ hy hxy ↦ kt_adj_of_ne H₁ (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hxy,
      hcard⟩
  obtain ⟨u₁, hu₁_mem, hu₁_not, hu₁_eq⟩ := exists_unique_insert_of_subset_card_succ
    (Finset.inter_subset_left : H₁.verts ∩ H₂.verts ⊆ H₁.verts) (by omega)
  obtain ⟨u₂, hu₂_mem, hu₂_not, hu₂_eq⟩ := exists_unique_insert_of_subset_card_succ
    (Finset.inter_subset_right : H₁.verts ∩ H₂.verts ⊆ H₂.verts) (by omega)
  exact ⟨hcard, hclique, u₁, hu₁_mem, u₂, hu₂_mem,
    fun h ↦ hu₁_not (Finset.mem_inter.mpr ⟨hu₁_mem, h⟩),
    fun h ↦ hu₂_not (Finset.mem_inter.mpr ⟨h, hu₂_mem⟩), hu₁_eq, hu₂_eq⟩

/-- Two overlapping `K_{t,t}` subgraphs in a `t`-bounded graph (`3 ≤ t`) have color classes aligned
up to swapping the two classes of `H₂`, with at least `t - 1` shared vertices on each side,
opposite classes disjoint, and common edges joining the two shared sides. -/
theorem cliques_ktt_overlap {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t)
    {H₁ H₂ : G.EquipartiteSubgraph 2 t} (hinter : (H₁.verts ∩ H₂.verts).Nonempty)
    {A₁ B₁ A₂ B₂ : Finset V} (h1 : H₁.classes = {A₁, B₁}) (h2 : H₂.classes = {A₂, B₂}) :
    (t - 1 ≤ (A₁ ∩ A₂).card ∧ t - 1 ≤ (B₁ ∩ B₂).card ∧
      Disjoint A₁ B₂ ∧ Disjoint B₁ A₂ ∧
      ∀ u v : V, s(u, v) ∈ H₁.edges ∩ H₂.edges ↔
        (u ∈ A₁ ∩ A₂ ∧ v ∈ B₁ ∩ B₂) ∨ (u ∈ B₁ ∩ B₂ ∧ v ∈ A₁ ∩ A₂)) ∨
    (t - 1 ≤ (A₁ ∩ B₂).card ∧ t - 1 ≤ (B₁ ∩ A₂).card ∧
      Disjoint A₁ A₂ ∧ Disjoint B₁ B₂ ∧
      ∀ u v : V, s(u, v) ∈ H₁.edges ∩ H₂.edges ↔
        (u ∈ A₁ ∩ B₂ ∧ v ∈ B₁ ∩ A₂) ∨ (u ∈ B₁ ∩ A₂ ∧ v ∈ A₁ ∩ B₂)) := by
  obtain ⟨v, hv⟩ := hinter
  obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
  rw [ktt_verts_eq h1, Finset.mem_union] at hv1
  rw [ktt_verts_eq h2, Finset.mem_union] at hv2
  have h1' : H₁.classes = {B₁, A₁} := by rw [h1, Finset.pair_comm]
  have h2' : H₂.classes = {B₂, A₂} := by rw [h2, Finset.pair_comm]
  rcases hv1 with hvA1 | hvB1 <;> rcases hv2 with hvA2 | hvB2
  · exact Or.inl (ktt_overlap_aligned ht hb h1 h2 ⟨v, Finset.mem_inter.mpr ⟨hvA1, hvA2⟩⟩)
  · exact Or.inr (ktt_overlap_aligned ht hb h1 h2' ⟨v, Finset.mem_inter.mpr ⟨hvA1, hvB2⟩⟩)
  · obtain ⟨hBA, hAB, hdisjB1B2, hdisjA1A2, hedges⟩ :=
      ktt_overlap_aligned ht hb h1' h2 ⟨v, Finset.mem_inter.mpr ⟨hvB1, hvA2⟩⟩
    exact Or.inr ⟨hAB, hBA, hdisjA1A2, hdisjB1B2, fun u v ↦ by rw [hedges u v, or_comm]⟩
  · obtain ⟨hB, hA, hdisjB1A2, hdisjA1B2, hedges⟩ :=
      ktt_overlap_aligned ht hb h1' h2' ⟨v, Finset.mem_inter.mpr ⟨hvB1, hvB2⟩⟩
    exact Or.inl ⟨hA, hB, hdisjA1B2, hdisjB1A2, fun u v ↦ by rw [hedges u v, or_comm]⟩

/-- Any two overlapping `K_{t,t}` subgraphs in a `t`-bounded graph (`3 ≤ t`) share a common
`K_{t-1, t-1}` subgraph. -/
theorem cliques_ktt_contains_sub_ktt {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t)
    {H₁ H₂ : G.EquipartiteSubgraph 2 t} (hinter : (H₁.verts ∩ H₂.verts).Nonempty) :
    ∃ K : G.EquipartiteSubgraph 2 (t - 1),
      K.verts ⊆ H₁.verts ∩ H₂.verts ∧ K.edges ⊆ H₁.edges ∩ H₂.edges := by
  obtain ⟨A₁, B₁, _, h1⟩ := Finset.card_eq_two.mp H₁.card_classes
  obtain ⟨A₂, B₂, _, h2⟩ := Finset.card_eq_two.mp H₂.card_classes
  have build : ∀ {X Y : Finset V}, H₂.classes = {X, Y} →
      t - 1 ≤ (A₁ ∩ X).card → t - 1 ≤ (B₁ ∩ Y).card →
      ∃ K : G.EquipartiteSubgraph 2 (t - 1),
        K.verts ⊆ H₁.verts ∩ H₂.verts ∧ K.edges ⊆ H₁.edges ∩ H₂.edges := by
    intro X Y h2' hAX hBY
    obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hAX
    obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hBY
    let K := ktt_of_subsets h1 (by omega)
      (hA'sub.trans Finset.inter_subset_left) (hB'sub.trans Finset.inter_subset_left)
      hA'card hB'card
    have hKclasses : K.classes = {A', B'} := rfl
    refine ⟨K, fun v hv ↦ ?_, fun e he ↦ ?_⟩
    · rw [ktt_verts_eq hKclasses, Finset.mem_union] at hv
      rw [Finset.mem_inter, ktt_verts_eq h1, ktt_verts_eq h2', Finset.mem_union, Finset.mem_union]
      rcases hv with hvA | hvB
      · obtain ⟨h1v, h2v⟩ := Finset.mem_inter.mp (hA'sub hvA)
        exact ⟨Or.inl h1v, Or.inl h2v⟩
      · obtain ⟨h1v, h2v⟩ := Finset.mem_inter.mp (hB'sub hvB)
        exact ⟨Or.inr h1v, Or.inr h2v⟩
    · induction e using Sym2.ind with
      | _ u v =>
        rw [ktt_mem_edges_iff hKclasses] at he
        rw [Finset.mem_inter, ktt_mem_edges_iff h1, ktt_mem_edges_iff h2']
        rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact ⟨Or.inl ⟨(Finset.mem_inter.mp (hA'sub hu)).1, (Finset.mem_inter.mp (hB'sub hv)).1⟩,
            Or.inl ⟨(Finset.mem_inter.mp (hA'sub hu)).2, (Finset.mem_inter.mp (hB'sub hv)).2⟩⟩
        · exact ⟨Or.inr ⟨(Finset.mem_inter.mp (hB'sub hu)).1, (Finset.mem_inter.mp (hA'sub hv)).1⟩,
            Or.inr ⟨(Finset.mem_inter.mp (hB'sub hu)).2, (Finset.mem_inter.mp (hA'sub hv)).2⟩⟩
  rcases cliques_ktt_overlap ht hb hinter h1 h2 with ⟨hA, hB, _⟩ | ⟨hA, hB, _⟩
  · exact build h2 hA hB
  · exact build (by rw [h2, Finset.pair_comm]) hA hB

/-- If a `K_{t+1}` subgraph and a `K_{t,t}` subgraph share a vertex in a `t`-bounded graph with
`3 ≤ t`, then `t = 3`, `H₁.verts ⊆ H₂.verts`, `H₁` meets each color class of `H₂` in exactly two
vertices, and `H₁ ∩ H₂` is the `K_{2,2}` subgraph induced between those two pairs. -/
theorem cliques_kt_ktt_overlap {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t)
    {H₁ : G.EquipartiteSubgraph (t + 1) 1} {H₂ : G.EquipartiteSubgraph 2 t}
    (hinter : (H₁.verts ∩ H₂.verts).Nonempty) :
    t = 3 ∧ H₁.verts ⊆ H₂.verts ∧
      ∀ A B : Finset V, H₂.classes = {A, B} →
        (H₁.verts ∩ A).card = 2 ∧ (H₁.verts ∩ B).card = 2 ∧
        (∀ u v : V, s(u, v) ∈ H₁.edges ∩ H₂.edges ↔
          (u ∈ H₁.verts ∩ A ∧ v ∈ H₁.verts ∩ B) ∨ (u ∈ H₁.verts ∩ B ∧ v ∈ H₁.verts ∩ A)) ∧
        ∃ K : G.EquipartiteSubgraph 2 2,
          K.classes = {H₁.verts ∩ A, H₁.verts ∩ B} ∧ K.edges = H₁.edges ∩ H₂.edges := by
  have h1card : H₁.verts.card = t + 1 := H₁.card_verts.trans (Nat.mul_one _)
  have hstep : ∀ {A B : Finset V}, H₂.classes = {A, B} → (H₁.verts ∩ A).Nonempty →
      t - 1 ≤ (H₁.verts ∩ B).card := by
    intro A B h2 ⟨v, hv⟩
    obtain ⟨hv1, hvA⟩ := Finset.mem_inter.mp hv
    have hge := card_inter_ge_of_subset_neighborFinset hb
      (kt_erase_subset_neighborFinset H₁ hv1) (ktt_right_subset_neighborFinset h2 hvA)
      (by rw [Finset.card_erase_of_mem hv1, h1card]; omega) (ktt_card_right h2)
    exact hge.trans (Finset.card_le_card
      (Finset.inter_subset_inter_right (Finset.erase_subset v H₁.verts)))
  have hpair : ∀ {A B : Finset V}, H₂.classes = {A, B} →
      t = 3 ∧ H₁.verts ⊆ H₂.verts ∧ (H₁.verts ∩ A).card = 2 ∧ (H₁.verts ∩ B).card = 2 := by
    intro A B h2
    obtain ⟨v, hv⟩ := hinter
    obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
    rw [ktt_verts_eq h2, Finset.mem_union] at hv2
    have h2' : H₂.classes = {B, A} := by rw [h2, Finset.pair_comm]
    have hboth : t - 1 ≤ (H₁.verts ∩ A).card ∧ t - 1 ≤ (H₁.verts ∩ B).card := by
      rcases hv2 with hvA | hvB
      · have hB := hstep h2 ⟨v, Finset.mem_inter.mpr ⟨hv1, hvA⟩⟩
        exact ⟨hstep h2' (Finset.card_pos.mp (by omega)), hB⟩
      · have hA := hstep h2' ⟨v, Finset.mem_inter.mpr ⟨hv1, hvB⟩⟩
        exact ⟨hA, hstep h2 (Finset.card_pos.mp (by omega))⟩
    have hcard_inter : (H₁.verts ∩ H₂.verts).card =
        (H₁.verts ∩ A).card + (H₁.verts ∩ B).card := by
      rw [← Finset.card_union_of_disjoint
        ((ktt_disjoint h2).mono Finset.inter_subset_right Finset.inter_subset_right),
        ← Finset.inter_union_distrib_left, ktt_verts_eq h2]
    have hle : (H₁.verts ∩ H₂.verts).card ≤ t + 1 :=
      (Finset.card_le_card Finset.inter_subset_left).trans h1card.le
    have hsub : H₁.verts ⊆ H₂.verts := by
      have heq : H₁.verts ∩ H₂.verts = H₁.verts :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact heq ▸ Finset.inter_subset_right
    exact ⟨by omega, hsub, by omega, by omega⟩
  obtain ⟨A₀, B₀, _, h2₀⟩ := Finset.card_eq_two.mp H₂.card_classes
  obtain ⟨ht3, hsub, _, _⟩ := hpair h2₀
  refine ⟨ht3, hsub, fun A B h2 ↦ ?_⟩
  obtain ⟨_, _, hA2, hB2⟩ := hpair h2
  have hedges : ∀ u v : V, s(u, v) ∈ H₁.edges ∩ H₂.edges ↔
      (u ∈ H₁.verts ∩ A ∧ v ∈ H₁.verts ∩ B) ∨ (u ∈ H₁.verts ∩ B ∧ v ∈ H₁.verts ∩ A) := by
    intro u v
    rw [Finset.mem_inter, kt_mem_edges_iff H₁, ktt_mem_edges_iff h2]
    constructor
    · rintro ⟨⟨hu, hv, _⟩, (⟨huA, hvB⟩ | ⟨huB, hvA⟩)⟩
      · exact Or.inl ⟨Finset.mem_inter.mpr ⟨hu, huA⟩, Finset.mem_inter.mpr ⟨hv, hvB⟩⟩
      · exact Or.inr ⟨Finset.mem_inter.mpr ⟨hu, huB⟩, Finset.mem_inter.mpr ⟨hv, hvA⟩⟩
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · obtain ⟨hu1, huA⟩ := Finset.mem_inter.mp hu
        obtain ⟨hv1, hvB⟩ := Finset.mem_inter.mp hv
        exact ⟨⟨hu1, hv1, fun h ↦ Finset.disjoint_left.mp (ktt_disjoint h2) huA (h ▸ hvB)⟩,
          Or.inl ⟨huA, hvB⟩⟩
      · obtain ⟨hu1, huB⟩ := Finset.mem_inter.mp hu
        obtain ⟨hv1, hvA⟩ := Finset.mem_inter.mp hv
        exact ⟨⟨hu1, hv1, fun h ↦ Finset.disjoint_right.mp (ktt_disjoint h2) huB (h ▸ hvA)⟩,
          Or.inr ⟨huB, hvA⟩⟩
  let K := ktt_of_subsets h2 (by decide) Finset.inter_subset_right Finset.inter_subset_right hA2 hB2
  have hKclasses : K.classes = {H₁.verts ∩ A, H₁.verts ∩ B} := rfl
  refine ⟨hA2, hB2, hedges, K, hKclasses, ?_⟩
  ext e
  induction e using Sym2.ind with
  | _ u v => rw [ktt_mem_edges_iff hKclasses, hedges u v]

end OverlapLemmas

section Problematic

variable {V : Type*}

/-- A forbidden subgraph `F` for the restricted `t`-matching problem is *unproblematic* under
edge weights `w` if:
- `F = .kt H` (`K_{t+1}`) shares a vertex with either a distinct `K_{t+1}` of weight at least
  `H.weight w`, or any `K_{t,t}`;
- `F = .ktt H` (`K_{t,t}`) shares a vertex with a distinct `K_{t,t}` of weight at least
  `H.weight w`. -/
def IsUnproblematicRestricted (G : SimpleGraph V) [DecidableEq V] (t : ℕ)
    (w : Sym2 V → ℝ) : ForbiddenRestricted G t → Prop
  | .kt H =>
      (∃ H' : G.EquipartiteSubgraph (t + 1) 1,
        H' ≠ H ∧ (H.verts ∩ H'.verts).Nonempty ∧ H.weight w ≤ H'.weight w) ∨
      (∃ H' : G.EquipartiteSubgraph 2 t, (H.verts ∩ H'.verts).Nonempty)
  | .ktt H =>
      ∃ H' : G.EquipartiteSubgraph 2 t,
        H' ≠ H ∧ (H.verts ∩ H'.verts).Nonempty ∧ H.weight w ≤ H'.weight w

/-- Characterization of `IsUnproblematicRestricted` on a forbidden `K_{t+1}`. -/
@[simp]
theorem isUnproblematicRestricted_kt_iff (G : SimpleGraph V) [DecidableEq V] (t : ℕ)
    (w : Sym2 V → ℝ) (H : G.EquipartiteSubgraph (t + 1) 1) :
    IsUnproblematicRestricted G t w (.kt H) ↔
      (∃ H' : G.EquipartiteSubgraph (t + 1) 1,
        H' ≠ H ∧ (H.verts ∩ H'.verts).Nonempty ∧ H.weight w ≤ H'.weight w) ∨
      (∃ H' : G.EquipartiteSubgraph 2 t, (H.verts ∩ H'.verts).Nonempty) := Iff.rfl

/-- Characterization of `IsUnproblematicRestricted` on a forbidden `K_{t,t}`. -/
@[simp]
theorem isUnproblematicRestricted_ktt_iff (G : SimpleGraph V) [DecidableEq V] (t : ℕ)
    (w : Sym2 V → ℝ) (H : G.EquipartiteSubgraph 2 t) :
    IsUnproblematicRestricted G t w (.ktt H) ↔
      ∃ H' : G.EquipartiteSubgraph 2 t,
        H' ≠ H ∧ (H.verts ∩ H'.verts).Nonempty ∧ H.weight w ≤ H'.weight w := Iff.rfl

/-- A forbidden subgraph `F` is *problematic* if it is not unproblematic. -/
def IsProblematicRestricted (G : SimpleGraph V) [DecidableEq V] (t : ℕ) (w : Sym2 V → ℝ)
    (F : ForbiddenRestricted G t) : Prop :=
  ¬ IsUnproblematicRestricted G t w F

/-- Definitional unfolding of `IsProblematicRestricted`. -/
theorem isProblematicRestricted_def (G : SimpleGraph V) [DecidableEq V] (t : ℕ) (w : Sym2 V → ℝ)
    (F : ForbiddenRestricted G t) :
    IsProblematicRestricted G t w F = ¬ IsUnproblematicRestricted G t w F := rfl

/-- Characterization of `IsProblematicRestricted`. -/
@[simp]
theorem isProblematicRestricted_iff (G : SimpleGraph V) [DecidableEq V] (t : ℕ) (w : Sym2 V → ℝ)
    (F : ForbiddenRestricted G t) :
    IsProblematicRestricted G t w F ↔ ¬ IsUnproblematicRestricted G t w F := Iff.rfl

/-- Any two distinct problematic forbidden subgraphs of `G` are vertex-disjoint. -/
theorem cliques_disjoint_problematic {G : SimpleGraph V} [DecidableEq V] {t : ℕ}
    {w : Sym2 V → ℝ} {F₁ F₂ : ForbiddenRestricted G t} (hne : F₁ ≠ F₂)
    (h₁ : IsProblematicRestricted G t w F₁) (h₂ : IsProblematicRestricted G t w F₂) :
    Disjoint F₁.verts F₂.verts := by
  by_contra hnot
  have hinter : (F₁.verts ∩ F₂.verts).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hnot
  cases F₁ with
  | kt H₁ =>
    cases F₂ with
    | kt H₂ =>
      have hH : H₁ ≠ H₂ := fun h ↦ hne (congrArg ForbiddenRestricted.kt h)
      rcases le_total (H₁.weight w) (H₂.weight w) with hle | hle
      · exact h₁ (Or.inl ⟨H₂, hH.symm, hinter, hle⟩)
      · exact h₂ (Or.inl ⟨H₁, hH, Finset.inter_comm H₁.verts H₂.verts ▸ hinter, hle⟩)
    | ktt H₂ => exact h₁ (Or.inr ⟨H₂, hinter⟩)
  | ktt H₁ =>
    cases F₂ with
    | kt H₂ => exact h₂ (Or.inr ⟨H₁, Finset.inter_comm H₁.verts H₂.verts ▸ hinter⟩)
    | ktt H₂ =>
      have hH : H₁ ≠ H₂ := fun h ↦ hne (congrArg ForbiddenRestricted.ktt h)
      rcases le_total (H₁.weight w) (H₂.weight w) with hle | hle
      · exact h₁ ⟨H₂, hH.symm, hinter, hle⟩
      · exact h₂ ⟨H₁, hH, Finset.inter_comm H₁.verts H₂.verts ▸ hinter, hle⟩

end Problematic

section Removing

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private lemma mem_of_notMem_uncovered_edges {t p q : ℕ} {M : Finset (Sym2 V)}
    (hM : G.IsCoTMatching t M) {H : G.EquipartiteSubgraph p q}
    (hdeg : (p - 1) * q = t) (huncov : ¬ (H.edges ∩ M).Nonempty)
    {v : V} (hv : v ∈ H.verts) {e : Sym2 V} (heG : e ∈ G.edgeFinset)
    (hve : v ∈ e) (heH : e ∉ H.edges) : e ∈ M := by
  have hsub : H.edges.filter (fun x ↦ v ∈ x) ⊆ (G.edgeFinset \ M).filter (fun x ↦ v ∈ x) := by
    intro x hx
    obtain ⟨hxH, hxv⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨H.edges_subset_edgeFinset hxH,
      fun hxM ↦ huncov ⟨x, Finset.mem_inter.mpr ⟨hxH, hxM⟩⟩⟩, hxv⟩
  have hcard1 : (H.edges.filter (fun x ↦ v ∈ x)).card = t := by rw [H.degree_in_edges hv, hdeg]
  have hcard2 : ((G.edgeFinset \ M).filter (fun x ↦ v ∈ x)).card ≤ t := by
    have hle := ((SimpleGraph.isTMatching_iff G t (G.edgeFinset \ M)).mp
      ((SimpleGraph.isCoTMatching_iff G t M).mp hM).2).2 v
    rwa [SimpleGraph.edgeDegree_def] at hle
  have heq : H.edges.filter (fun x ↦ v ∈ x) = (G.edgeFinset \ M).filter (fun x ↦ v ∈ x) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  by_contra heM
  have hmem : e ∈ (G.edgeFinset \ M).filter (fun x ↦ v ∈ x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heG, heM⟩, hve⟩
  rw [← heq] at hmem
  exact heH (Finset.mem_filter.mp hmem).1

private lemma kt_notMem_edges_of_ktt_vertex_and_outside {t : ℕ} (ht : 3 ≤ t)
    (hb : IsBoundedGraph G t) {H : G.EquipartiteSubgraph 2 t} {K : G.EquipartiteSubgraph (t + 1) 1}
    {v x : V} (hvH : v ∈ H.verts) (hxH : x ∉ H.verts) : s(v, x) ∉ K.edges := by
  intro heK
  have hvK : v ∈ K.verts := EquipartiteSubgraph.mem_verts_of_mem_edges heK (Sym2.mem_mk_left v x)
  have hxK : x ∈ K.verts := EquipartiteSubgraph.mem_verts_of_mem_edges heK (Sym2.mem_mk_right v x)
  exact hxH ((cliques_kt_ktt_overlap ht hb ⟨v, Finset.mem_inter.mpr ⟨hvK, hvH⟩⟩).2.1 hxK)

private lemma isCoTMatching_swap_two {t : ℕ} (hb : IsBoundedGraph G t)
    {M : Finset (Sym2 V)} (hM : G.IsCoTMatching t M) {a b c d : V}
    (hab : s(a, b) ∈ G.edgeFinset) (hcd : s(c, d) ∈ G.edgeFinset) :
    G.IsCoTMatching t (insert s(c, d) (insert s(a, b) ((M.erase s(a, d)).erase s(b, c)))) := by
  rw [SimpleGraph.isCoTMatching_iff_of_degree_le G ((isBoundedGraph_iff G t).mp hb)] at hM ⊢
  refine ⟨fun e he ↦ ?_, fun v hv ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_erase] at he
    rcases he with rfl | rfl | ⟨_, _, heM⟩
    · exact hcd
    · exact hab
    · exact hM.1 heM
  · rw [Nat.succ_le_iff, edgeDegree_pos_iff]
    by_cases hva : v = a
    · exact ⟨s(a, b), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        hva ▸ Sym2.mem_mk_left _ _⟩
    · by_cases hvb : v = b
      · exact ⟨s(a, b), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          hvb ▸ Sym2.mem_mk_right _ _⟩
      · by_cases hvc : v = c
        · exact ⟨s(c, d), Finset.mem_insert_self _ _, hvc ▸ Sym2.mem_mk_left _ _⟩
        · by_cases hvd : v = d
          · exact ⟨s(c, d), Finset.mem_insert_self _ _, hvd ▸ Sym2.mem_mk_right _ _⟩
          · obtain ⟨e, heM, hve⟩ := edgeDegree_pos_iff.mp (Nat.succ_le_iff.mp (hM.2 v hv))
            have hne1 : e ≠ s(a, d) := fun h ↦ by
              rcases Sym2.mem_iff.mp (h ▸ hve) with rfl | rfl <;> contradiction
            have hne2 : e ≠ s(b, c) := fun h ↦ by
              rcases Sym2.mem_iff.mp (h ▸ hve) with rfl | rfl <;> contradiction
            exact ⟨e, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, heM⟩⟩)), hve⟩

private lemma edgeSetWeight_swap_two_le {w : Sym2 V → ℝ} (hw_nn : IsNonnegWeight G w)
    {M : Finset (Sym2 V)} {a b c d : V}
    (hab : s(a, b) ∈ G.edgeFinset) (hcd : s(c, d) ∈ G.edgeFinset)
    (had : s(a, d) ∈ M) (hbc : s(b, c) ∈ M) (hne : s(a, d) ≠ s(b, c))
    (hweq : w s(a, b) + w s(c, d) = w s(a, d) + w s(b, c)) :
    SimpleGraph.edgeSetWeight w
        (insert s(c, d) (insert s(a, b) ((M.erase s(a, d)).erase s(b, c)))) ≤
      SimpleGraph.edgeSetWeight w M := by
  have hwab : 0 ≤ w s(a, b) :=
    (isNonnegWeight_iff G w).mp hw_nn _ (SimpleGraph.mem_edgeFinset.mp hab)
  have hwcd : 0 ≤ w s(c, d) :=
    (isNonnegWeight_iff G w).mp hw_nn _ (SimpleGraph.mem_edgeFinset.mp hcd)
  have h1 := edgeSetWeight_insert_le w (M := insert s(a, b) ((M.erase s(a, d)).erase s(b, c))) hwcd
  have h2 := edgeSetWeight_insert_le w (M := (M.erase s(a, d)).erase s(b, c)) hwab
  have h3 := edgeSetWeight_erase_of_mem w (Finset.mem_erase.mpr ⟨hne.symm, hbc⟩)
  have h4 := edgeSetWeight_erase_of_mem w had
  linarith

private lemma isCoTMatching_swap_one {t : ℕ} (hb : IsBoundedGraph G t)
    {M : Finset (Sym2 V)} (hM : G.IsCoTMatching t M) {u u' z : V}
    (huz : s(u, z) ∈ G.edgeFinset) {e_alt : Sym2 V} (he_alt : e_alt ∈ M)
    (he_ne : e_alt ≠ s(u', z)) (hu'_in : u' ∈ e_alt) :
    G.IsCoTMatching t (insert s(u, z) (M.erase s(u', z))) := by
  rw [SimpleGraph.isCoTMatching_iff_of_degree_le G ((isBoundedGraph_iff G t).mp hb)] at hM ⊢
  refine ⟨fun e he ↦ ?_, fun v hv ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_erase] at he
    rcases he with rfl | ⟨_, heM⟩
    · exact huz
    · exact hM.1 heM
  · rw [Nat.succ_le_iff, edgeDegree_pos_iff]
    by_cases hvu : v = u
    · exact ⟨s(u, z), Finset.mem_insert_self _ _, hvu ▸ Sym2.mem_mk_left _ _⟩
    · by_cases hvz : v = z
      · exact ⟨s(u, z), Finset.mem_insert_self _ _, hvz ▸ Sym2.mem_mk_right _ _⟩
      · by_cases hvu' : v = u'
        · exact ⟨e_alt, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he_ne, he_alt⟩),
            hvu' ▸ hu'_in⟩
        · obtain ⟨e, heM, hve⟩ := edgeDegree_pos_iff.mp (Nat.succ_le_iff.mp (hM.2 v hv))
          have hne : e ≠ s(u', z) := fun h ↦ by
            rcases Sym2.mem_iff.mp (h ▸ hve) with rfl | rfl <;> contradiction
          exact ⟨e, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, heM⟩), hve⟩

private lemma cliques_removing_kt_ktt_preserve (hb : IsBoundedGraph G 3)
    {H : G.EquipartiteSubgraph 4 1} {H' : G.EquipartiteSubgraph 2 3}
    {A B : Finset V} (hH' : H'.classes = {A, B})
    (hsub : H.verts ⊆ H'.verts) (hA2 : (H.verts ∩ A).card = 2)
    {v₁ v₂ u₁ u₂ : V} (hv₁H : v₁ ∈ H.verts) (hv₂H : v₂ ∈ H.verts) (hv₂B : v₂ ∈ B)
    (hu₁A : u₁ ∈ A) (hu₁H : u₁ ∉ H.verts) (hu₂B : u₂ ∈ B) (hu₂H : u₂ ∉ H.verts) :
    (∀ K : G.EquipartiteSubgraph 4 1, s(v₁, u₂) ∉ K.edges) ∧
    (∀ K : G.EquipartiteSubgraph 2 3, s(v₁, u₂) ∈ K.edges → s(v₁, v₂) ∈ K.edges) := by
  have hu12 : u₁ ≠ u₂ := fun h ↦ Finset.disjoint_left.mp (ktt_disjoint hH') hu₁A (h ▸ hu₂B)
  have hdeg_contra : ∀ y ∈ H.verts, y ∈ B → G.Adj y u₂ → False := by
    intro y hyH hyB hadj
    have hsub_all : insert u₁ (insert u₂ (H.verts.erase y)) ⊆ G.neighborFinset y :=
      Finset.insert_subset ((ktt_left_subset_neighborFinset hH' hyB) hu₁A)
        (Finset.insert_subset ((G.mem_neighborFinset y u₂).mpr hadj)
          (kt_erase_subset_neighborFinset H hyH))
    have hcard : (insert u₁ (insert u₂ (H.verts.erase y))).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hu12, hu₁H]),
        Finset.card_insert_of_notMem (fun h ↦ hu₂H (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hyH, H.card_verts]
    have hle : (insert u₁ (insert u₂ (H.verts.erase y))).card ≤ 4 :=
      (Finset.card_le_card hsub_all).trans
        (by rw [G.card_neighborFinset_eq_degree]; exact (isBoundedGraph_iff G 3).mp hb y)
    omega
  refine ⟨fun K hmem ↦ ?_, fun K hmem ↦ ?_⟩
  · obtain ⟨hv₁K, hu₂K, _⟩ := (kt_mem_edges_iff K).mp hmem
    have hKH : K ≠ H := fun h ↦ hu₂H (h ▸ hu₂K)
    have hcard3 : (K.verts ∩ H.verts).card = 3 :=
      (cliques_kt_overlap hb hKH ⟨v₁, Finset.mem_inter.mpr ⟨hv₁K, hv₁H⟩⟩).1
    have hnot_sub : ¬ K.verts ∩ H.verts ⊆ A := fun hsubA ↦ by
      have hle := Finset.card_le_card
        (fun x hx ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, hsubA hx⟩ :
          K.verts ∩ H.verts ⊆ H.verts ∩ A)
      omega
    obtain ⟨y, hyKH, hyA⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨hyK, hyH⟩ := Finset.mem_inter.mp hyKH
    have hyB : y ∈ B := (Finset.mem_union.mp (ktt_verts_eq hH' ▸ hsub hyH)).resolve_left hyA
    exact hdeg_contra y hyH hyB (kt_adj_of_ne K hyK hu₂K (fun h ↦ hu₂H (h ▸ hyH)))
  · obtain ⟨X, Y, hXY, hv₁X, hu₂Y⟩ := ktt_orient_of_mem_edges hmem
    have hHK_sub : H.verts ⊆ K.verts :=
      (cliques_kt_ktt_overlap (by omega) hb
        ⟨v₁, Finset.mem_inter.mpr ⟨hv₁H, ktt_verts_eq hXY ▸ Finset.mem_union_left Y hv₁X⟩⟩).2.1
    have hv₂Y : v₂ ∈ Y := by
      rcases Finset.mem_union.mp (ktt_verts_eq hXY ▸ hHK_sub hv₂H) with hv₂X | hv₂Y
      · exact absurd (K.adj_of_ne X (ktt_mem_left hXY) Y (ktt_mem_right hXY) (ktt_classes_ne hXY)
          v₂ hv₂X u₂ hu₂Y) (hdeg_contra v₂ hv₂H hv₂B)
      · exact hv₂Y
    exact (ktt_mem_edges_iff hXY).mpr (Or.inl ⟨hv₁X, hv₂Y⟩)

private lemma cliques_removing_kt_ktt {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t)
    {w : Sym2 V → ℝ} (hw_nn : IsNonnegWeight G w) (hw_ind : IsRestrictedVertexInduced G t w)
    {M : Finset (Sym2 V)} (hM : G.IsCoTMatching t M)
    {H : G.EquipartiteSubgraph (t + 1) 1} {H' : G.EquipartiteSubgraph 2 t}
    (hinter : (H.verts ∩ H'.verts).Nonempty) (huncov : ¬ (ForbiddenRestricted.kt H).IsCoveredBy M) :
    ∃ N : Finset (Sym2 V),
      G.IsCoTMatching t N ∧
      SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M ∧
      (ForbiddenRestricted.kt H).IsCoveredBy N ∧
      ∀ F' : ForbiddenRestricted G t, F'.IsCoveredBy M → F'.IsCoveredBy N := by
  obtain ⟨rfl, hsub, hAB⟩ := cliques_kt_ktt_overlap ht hb hinter
  obtain ⟨A, B, _, hH'⟩ := Finset.card_eq_two.mp H'.card_classes
  obtain ⟨hA2, hB2, _, _⟩ := hAB A B hH'
  have hdisj : Disjoint A B := ktt_disjoint hH'
  obtain ⟨u₁, hu₁A, hu₁_not, _⟩ := exists_unique_insert_of_subset_card_succ
    (Finset.inter_subset_right : H.verts ∩ A ⊆ A) (by rw [ktt_card_left hH', hA2])
  obtain ⟨u₂, hu₂B, hu₂_not, _⟩ := exists_unique_insert_of_subset_card_succ
    (Finset.inter_subset_right : H.verts ∩ B ⊆ B) (by rw [ktt_card_right hH', hB2])
  have hu₁H : u₁ ∉ H.verts := fun h ↦ hu₁_not (Finset.mem_inter.mpr ⟨h, hu₁A⟩)
  have hu₂H : u₂ ∉ H.verts := fun h ↦ hu₂_not (Finset.mem_inter.mpr ⟨h, hu₂B⟩)
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < (H.verts ∩ A).card)
  obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (by omega : 0 < (H.verts ∩ B).card)
  obtain ⟨hv₁H, hv₁A⟩ := Finset.mem_inter.mp hv₁
  obtain ⟨hv₂H, hv₂B⟩ := Finset.mem_inter.mp hv₂
  have h12_H : s(v₁, v₂) ∈ H.edges :=
    (kt_mem_edges_iff H).mpr ⟨hv₁H, hv₂H, fun h ↦ Finset.disjoint_left.mp hdisj hv₁A (h ▸ hv₂B)⟩
  have h12_G : s(v₁, v₂) ∈ G.edgeFinset := H.edges_subset_edgeFinset h12_H
  have hu12_H' : s(u₁, u₂) ∈ H'.edges := (ktt_mem_edges_iff hH').mpr (Or.inl ⟨hu₁A, hu₂B⟩)
  have hu12_G : s(u₁, u₂) ∈ G.edgeFinset := H'.edges_subset_edgeFinset hu12_H'
  have hv1u2_M : s(v₁, u₂) ∈ M :=
    mem_of_notMem_uncovered_edges hM (by decide) huncov hv₁H
      (H'.edges_subset_edgeFinset ((ktt_mem_edges_iff hH').mpr (Or.inl ⟨hv₁A, hu₂B⟩)))
      (Sym2.mem_mk_left v₁ u₂) (fun h ↦ hu₂H ((kt_mem_edges_iff H).mp h).2.1)
  have hv2u1_M : s(v₂, u₁) ∈ M :=
    mem_of_notMem_uncovered_edges hM (by decide) huncov hv₂H
      (H'.edges_subset_edgeFinset ((ktt_mem_edges_iff hH').mpr (Or.inr ⟨hv₂B, hu₁A⟩)))
      (Sym2.mem_mk_left v₂ u₁) (fun h ↦ hu₁H ((kt_mem_edges_iff H).mp h).2.1)
  have hne_rem : s(v₁, u₂) ≠ s(v₂, u₁) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨hv12, _⟩ | ⟨hv1u1, _⟩
    · exact Finset.disjoint_left.mp hdisj hv₁A (hv12 ▸ hv₂B)
    · exact hu₁H (hv1u1 ▸ hv₁H)
  let N := insert s(u₁, u₂) (insert s(v₁, v₂) ((M.erase s(v₁, u₂)).erase s(v₂, u₁)))
  obtain ⟨r, hr⟩ := (EquipartiteSubgraph.isVertexInduced_iff H' w).mp (hw_ind.2 H')
  have hweq : w s(v₁, v₂) + w s(u₁, u₂) = w s(v₁, u₂) + w s(v₂, u₁) := by
    have hpot := (H'.isPotential_iff_mem_edges w r).mp hr
    rw [hpot v₁ v₂ ((ktt_mem_edges_iff hH').mpr (Or.inl ⟨hv₁A, hv₂B⟩)),
      hpot u₁ u₂ hu12_H',
      hpot v₁ u₂ ((ktt_mem_edges_iff hH').mpr (Or.inl ⟨hv₁A, hu₂B⟩)),
      hpot v₂ u₁ ((ktt_mem_edges_iff hH').mpr (Or.inr ⟨hv₂B, hu₁A⟩))]
    linarith
  have hpres1 := cliques_removing_kt_ktt_preserve hb hH' hsub hA2
    hv₁H hv₂H hv₂B hu₁A hu₁H hu₂B hu₂H
  have hpres2 := cliques_removing_kt_ktt_preserve hb (by rw [hH', Finset.pair_comm]) hsub hB2
    hv₂H hv₁H hv₁A hu₂B hu₂H hu₁A hu₁H
  refine ⟨N, isCoTMatching_swap_two hb hM h12_G hu12_G,
    edgeSetWeight_swap_two_le hw_nn h12_G hu12_G hv1u2_M hv2u1_M hne_rem hweq,
    (ForbiddenRestricted.isCoveredBy_iff _ _).mpr
      ⟨s(v₁, v₂), h12_H, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩,
    fun F' hF' ↦ ?_⟩
  rw [ForbiddenRestricted.isCoveredBy_iff] at hF' ⊢
  obtain ⟨e, heF', heM⟩ := hF'
  by_cases he1 : e = s(v₁, u₂)
  · subst he1
    cases F' with
    | kt K => exact absurd heF' (hpres1.1 K)
    | ktt K =>
      exact ⟨s(v₁, v₂), hpres1.2 K heF', Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  · by_cases he2 : e = s(v₂, u₁)
    · subst he2
      cases F' with
      | kt K => exact absurd heF' (hpres2.1 K)
      | ktt K =>
        exact ⟨s(v₁, v₂),
          by rw [ForbiddenRestricted.edges_ktt, Sym2.eq_swap]; exact hpres2.2 K heF',
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    · exact ⟨e, heF', Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨he2, Finset.mem_erase.mpr ⟨he1, heM⟩⟩))⟩

private lemma cliques_removing_kt_kt {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t)
    {w : Sym2 V → ℝ} {M : Finset (Sym2 V)} (hM : G.IsCoTMatching t M)
    {H H' : G.EquipartiteSubgraph (t + 1) 1} (hne : H' ≠ H)
    (hinter : (H.verts ∩ H'.verts).Nonempty) (hw : H.weight w ≤ H'.weight w)
    (hnoktt : ∀ K : G.EquipartiteSubgraph 2 t, ¬ (H.verts ∩ K.verts).Nonempty)
    (huncov : ¬ (ForbiddenRestricted.kt H).IsCoveredBy M) :
    ∃ N : Finset (Sym2 V),
      G.IsCoTMatching t N ∧
      SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M ∧
      (ForbiddenRestricted.kt H).IsCoveredBy N ∧
      ∀ F' : ForbiddenRestricted G t, F'.IsCoveredBy M → F'.IsCoveredBy N := by
  set S := H.verts ∩ H'.verts
  obtain ⟨hScard, _, u, huH, u', hu'H', huH', hu'H, hHverts, hH'verts⟩ :=
    cliques_kt_overlap hb hne.symm hinter
  have hdiff_wt : ∀ (X Y : G.EquipartiteSubgraph (t + 1) 1) (a : V),
      a ∈ X.verts → a ∉ Y.verts → X.verts = insert a S → S = X.verts ∩ Y.verts →
      ∑ e ∈ X.edges \ Y.edges, w e = ∑ z ∈ S, w s(a, z) := by
    intro X Y a haX haY hXverts hSXY
    have haS : a ∉ S := fun h ↦ haY (Finset.mem_inter.mp (hSXY ▸ h)).2
    have hdiff : X.edges \ Y.edges = S.image fun z ↦ s(a, z) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Finset.mem_sdiff, Finset.mem_image, kt_mem_edges_iff]
        constructor
        · rintro ⟨⟨hxX, hyX, hxy⟩, hnotY⟩
          rw [hXverts, Finset.mem_insert] at hxX hyX
          rcases hxX with rfl | hxS <;> rcases hyX with rfl | hyS
          · exact absurd rfl hxy
          · exact ⟨y, hyS, rfl⟩
          · exact ⟨x, hxS, Sym2.eq_swap⟩
          · exact absurd ⟨(Finset.mem_inter.mp (hSXY ▸ hxS)).2,
              (Finset.mem_inter.mp (hSXY ▸ hyS)).2, hxy⟩ hnotY
        · rintro ⟨z, hzS, heq⟩
          have hzX : z ∈ X.verts := (Finset.mem_inter.mp (hSXY ▸ hzS)).1
          have haz : a ≠ z := fun h ↦ haS (h ▸ hzS)
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨⟨haX, hzX, haz⟩, fun h ↦ haY h.1⟩
          · exact ⟨⟨hzX, haX, haz.symm⟩, fun h ↦ haY h.2.1⟩
    have hinj : Set.InjOn (fun z : V ↦ s(a, z)) (S : Set V) := fun x _ y hy hxy ↦
      (Sym2.eq_iff.mp hxy).elim (·.2) (fun h ↦ absurd (h.1 ▸ hy) haS)
    rw [hdiff, Finset.sum_image hinj]
  have hwH : (∑ e ∈ H.edges ∩ H'.edges, w e) + ∑ z ∈ S, w s(u, z) = H.weight w := by
    rw [← hdiff_wt H H' u huH huH' hHverts rfl, EquipartiteSubgraph.weight_def,
      sum_inter_add_sum_sdiff]
  have hwH' : (∑ e ∈ H.edges ∩ H'.edges, w e) + ∑ z ∈ S, w s(u', z) = H'.weight w := by
    rw [← hdiff_wt H' H u' hu'H' hu'H hH'verts (Finset.inter_comm H.verts H'.verts),
      Finset.inter_comm H.edges H'.edges, EquipartiteSubgraph.weight_def,
      sum_inter_add_sum_sdiff]
  obtain ⟨z, hzS, hwz⟩ := exists_le_of_sum_le hinter (by linarith :
    ∑ z ∈ S, w s(u, z) ≤ ∑ z ∈ S, w s(u', z))
  have hzH : z ∈ H.verts := (Finset.mem_inter.mp hzS).1
  have hzH' : z ∈ H'.verts := (Finset.mem_inter.mp hzS).2
  have hu'z_ne : u' ≠ z := fun h ↦ hu'H (h ▸ hzH)
  have hu'S_M : ∀ x ∈ S, s(u', x) ∈ M := fun x hx ↦
    mem_of_notMem_uncovered_edges hM (by omega) huncov (Finset.mem_inter.mp hx).1
      (H'.edges_subset_edgeFinset ((kt_mem_edges_iff H').mpr
        ⟨hu'H', (Finset.mem_inter.mp hx).2, fun h ↦ hu'H (h ▸ (Finset.mem_inter.mp hx).1)⟩))
      (Sym2.mem_mk_right u' x) (fun h ↦ hu'H ((kt_mem_edges_iff H).mp h).1)
  have huz_H : s(u, z) ∈ H.edges :=
    (kt_mem_edges_iff H).mpr ⟨huH, hzH, fun h ↦ huH' (h ▸ hzH')⟩
  have huz_notM : s(u, z) ∉ M := fun h ↦ huncov ⟨s(u, z), Finset.mem_inter.mpr ⟨huz_H, h⟩⟩
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hzS, hScard]; omega : 0 < (S.erase z).card)
  have hx₀S : x₀ ∈ S := Finset.mem_of_mem_erase hx₀
  have he_alt_ne : s(u', x₀) ≠ s(u', z) := by
    rw [Sym2.eq_swap (a := u') (b := x₀), Sym2.eq_swap (a := u') (b := z)]
    exact sym2_mk_ne_of_ne (Finset.ne_of_mem_erase hx₀) hu'z_ne
  let N := insert s(u, z) (M.erase s(u', z))
  have hN_wt : SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M := by
    rw [edgeSetWeight_insert_of_notMem w (fun h ↦ huz_notM (Finset.mem_of_mem_erase h)),
      edgeSetWeight_erase_of_mem w (hu'S_M z hzS)]
    linarith
  refine ⟨N, isCoTMatching_swap_one hb hM (H.edges_subset_edgeFinset huz_H) (hu'S_M x₀ hx₀S)
      he_alt_ne (Sym2.mem_mk_left u' x₀), hN_wt,
    (ForbiddenRestricted.isCoveredBy_iff _ _).mpr ⟨s(u, z), huz_H, Finset.mem_insert_self _ _⟩,
    fun F' hF' ↦ ?_⟩
  rw [ForbiddenRestricted.isCoveredBy_iff] at hF' ⊢
  obtain ⟨e, heF', heM⟩ := hF'
  by_cases he : e = s(u', z)
  · subst he
    cases F' with
    | ktt K =>
      have hzK : z ∈ K.verts :=
        EquipartiteSubgraph.mem_verts_of_mem_edges heF' (Sym2.mem_mk_right u' z)
      exact absurd ⟨z, Finset.mem_inter.mpr ⟨hzH, hzK⟩⟩ (hnoktt K)
    | kt K =>
      obtain ⟨hu'K, hzK, _⟩ := (kt_mem_edges_iff K).mp heF'
      have hKH : K ≠ H := fun h ↦ hu'H (h ▸ hu'K)
      have hKHcard : (K.verts ∩ H.verts).card = t :=
        (cliques_kt_overlap hb hKH ⟨z, Finset.mem_inter.mpr ⟨hzK, hzH⟩⟩).1
      have hsub_ins : K.verts ∩ H.verts ⊆ insert u (K.verts ∩ S) := fun x hx ↦ by
        obtain ⟨hxK, hxH⟩ := Finset.mem_inter.mp hx
        rw [hHverts, Finset.mem_insert] at hxH
        rcases hxH with rfl | hxS
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxK, hxS⟩)
      have hKS_ge : t - 1 ≤ (K.verts ∩ S).card := by
        have hle := (Finset.card_le_card hsub_ins).trans (Finset.card_insert_le u (K.verts ∩ S))
        omega
      have hzKS : z ∈ K.verts ∩ S := Finset.mem_inter.mpr ⟨hzK, hzS⟩
      obtain ⟨x, hx⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hzKS]; omega : 0 < ((K.verts ∩ S).erase z).card)
      obtain ⟨hxK, hxS⟩ := Finset.mem_inter.mp (Finset.mem_of_mem_erase hx)
      have hxu' : u' ≠ x := fun h ↦ hu'H (h ▸ (Finset.mem_inter.mp hxS).1)
      have hne_e : s(u', x) ≠ s(u', z) := by
        rw [Sym2.eq_swap (a := u') (b := x), Sym2.eq_swap (a := u') (b := z)]
        exact sym2_mk_ne_of_ne (Finset.ne_of_mem_erase hx) hu'z_ne
      exact ⟨s(u', x), (kt_mem_edges_iff K).mpr ⟨hu'K, hxK, hxu'⟩,
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_e, hu'S_M x hxS⟩)⟩
  · exact ⟨e, heF', Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, heM⟩)⟩

private lemma cliques_removing_ktt_sub_preserve {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t)
    {H H' : G.EquipartiteSubgraph 2 t} {A₁ B₁ A₂ B₂ : Finset V}
    (h1 : H.classes = {A₁, B₁}) (h2 : H'.classes = {A₂, B₂})
    (hBc : (B₁ ∩ B₂).card = t - 1)
    {a a' b' v₁ v₂ : V} (hA1_eq : A₁ = insert a (A₁ ∩ A₂))
    (ha'_A2 : a' ∈ A₂) (ha'_notA1 : a' ∉ A₁)
    (hv₁ : v₁ ∈ A₁ ∩ A₂) (hv₂ : v₂ ∈ B₁ ∩ B₂)
    {K : G.EquipartiteSubgraph 2 t} (hmem : s(v₁, b') ∈ K.edges) :
    s(v₁, v₂) ∈ K.edges ∨ s(a', b') ∈ K.edges ∨
      ∃ x ∈ A₁ ∩ A₂, x ≠ v₁ ∧ s(x, b') ∈ K.edges := by
  obtain ⟨X, Y, hXY, hv₁X, hb'Y⟩ := ktt_orient_of_mem_edges hmem
  by_cases hv₂Y : v₂ ∈ Y
  · exact Or.inl ((ktt_mem_edges_iff hXY).mpr (Or.inl ⟨hv₁X, hv₂Y⟩))
  · have hv₁A1 : v₁ ∈ A₁ := (Finset.mem_inter.mp hv₁).1
    have hv₂B1 : v₂ ∈ B₁ := (Finset.mem_inter.mp hv₂).1
    have hinterHK : (H.verts ∩ K.verts).Nonempty :=
      ⟨v₁, Finset.mem_inter.mpr ⟨ktt_verts_eq h1 ▸ Finset.mem_union_left B₁ hv₁A1,
        ktt_verts_eq hXY ▸ Finset.mem_union_left Y hv₁X⟩⟩
    have haligned : t - 1 ≤ (A₁ ∩ X).card ∧ t - 1 ≤ (B₁ ∩ Y).card := by
      rcases cliques_ktt_overlap ht hb hinterHK h1 hXY with ⟨hAX, hBY, _⟩ | ⟨_, _, hdisjA1X, _⟩
      · exact ⟨hAX, hBY⟩
      · exact absurd hv₁X (Finset.disjoint_left.mp hdisjA1X hv₁A1)
    obtain ⟨hAX, hBY⟩ := haligned
    by_cases hex : ∃ x ∈ (A₁ ∩ A₂) ∩ X, x ≠ v₁
    · obtain ⟨x, hx, hxv₁⟩ := hex
      obtain ⟨hxA, hxX⟩ := Finset.mem_inter.mp hx
      exact Or.inr (Or.inr ⟨x, hxA, hxv₁, (ktt_mem_edges_iff hXY).mpr (Or.inl ⟨hxX, hb'Y⟩)⟩)
    · push Not at hex
      have hcard_le1 : ((A₁ ∩ A₂) ∩ X).card ≤ 1 :=
        (Finset.card_le_card (fun x hx ↦ Finset.mem_singleton.mpr (hex x hx))).trans (by simp)
      have hsubA1X : A₁ ∩ X ⊆ insert a ((A₁ ∩ A₂) ∩ X) := fun x hx ↦ by
        obtain ⟨hxA1, hxX⟩ := Finset.mem_inter.mp hx
        rw [hA1_eq, Finset.mem_insert] at hxA1
        rcases hxA1 with rfl | hxA
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxA, hxX⟩)
      have hA1X_le : (A₁ ∩ X).card ≤ 2 := by
        have hle := (Finset.card_le_card hsubA1X).trans (Finset.card_insert_le a _)
        omega
      have ht3 : t = 3 := by omega
      have hXdiff_pos : 0 < (X \ A₁).card := by
        have hEq : X \ A₁ = X \ (A₁ ∩ X) := by ext x; simp [Finset.mem_sdiff]
        rw [hEq, Finset.card_sdiff_of_subset Finset.inter_subset_right, ktt_card_left hXY]
        omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hXdiff_pos
      obtain ⟨hcX, hc_notA1⟩ := Finset.mem_sdiff.mp hc
      have hB1Y_eq : B₁ ∩ Y = B₁.erase v₂ := Finset.eq_of_subset_of_card_le
        (fun y hy ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ hv₂Y (h ▸ (Finset.mem_inter.mp hy).2), (Finset.mem_inter.mp hy).1⟩)
        (by rw [Finset.card_erase_of_mem hv₂B1, ktt_card_right h1]; omega)
      obtain ⟨v₂', hv₂'⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hv₂, hBc]; omega : 0 < ((B₁ ∩ B₂).erase v₂).card)
      obtain ⟨hv₂'B1, hv₂'B2⟩ := Finset.mem_inter.mp (Finset.mem_of_mem_erase hv₂')
      have hv₂'Y : v₂' ∈ Y := by
        have hmem_e : v₂' ∈ B₁.erase v₂ :=
          Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hv₂', hv₂'B1⟩
        rw [← hB1Y_eq] at hmem_e
        exact (Finset.mem_inter.mp hmem_e).2
      have hnb_eq : insert a' A₁ = G.neighborFinset v₂' := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset ((ktt_left_subset_neighborFinset h2 hv₂'B2) ha'_A2)
          (ktt_left_subset_neighborFinset h1 hv₂'B1))
        (by rw [G.card_neighborFinset_eq_degree, Finset.card_insert_of_notMem ha'_notA1,
            ktt_card_left h1]; exact (isBoundedGraph_iff G t).mp hb v₂')
      have hc_nb : c ∈ insert a' A₁ := hnb_eq ▸ (ktt_left_subset_neighborFinset hXY hv₂'Y) hcX
      have hca' : c = a' := (Finset.mem_insert.mp hc_nb).resolve_right hc_notA1
      exact Or.inr (Or.inl ((ktt_mem_edges_iff hXY).mpr (Or.inl ⟨hca' ▸ hcX, hb'Y⟩)))

private lemma cliques_removing_ktt_sub {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t)
    {w : Sym2 V → ℝ} (hw_nn : IsNonnegWeight G w) (hw_ind : IsRestrictedVertexInduced G t w)
    {M : Finset (Sym2 V)} (hM : G.IsCoTMatching t M)
    {H H' : G.EquipartiteSubgraph 2 t} {A₁ B₁ A₂ B₂ : Finset V}
    (h1 : H.classes = {A₁, B₁}) (h2 : H'.classes = {A₂, B₂})
    (hdisjA1B2 : Disjoint A₁ B₂) (hdisjB1A2 : Disjoint B₁ A₂)
    (hAc : (A₁ ∩ A₂).card = t - 1) (hBc : (B₁ ∩ B₂).card = t - 1)
    (huncov : ¬ (ForbiddenRestricted.ktt H).IsCoveredBy M) :
    ∃ N : Finset (Sym2 V),
      G.IsCoTMatching t N ∧
      SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M ∧
      (ForbiddenRestricted.ktt H).IsCoveredBy N ∧
      ∀ F' : ForbiddenRestricted G t, F'.IsCoveredBy M → F'.IsCoveredBy N := by
  obtain ⟨a, _, _, hA1_eq⟩ := exists_unique_insert_of_subset_card_succ
    (Finset.inter_subset_left : A₁ ∩ A₂ ⊆ A₁) (by rw [ktt_card_left h1, hAc]; omega)
  obtain ⟨b, _, _, hB1_eq⟩ := exists_unique_insert_of_subset_card_succ
    (Finset.inter_subset_left : B₁ ∩ B₂ ⊆ B₁) (by rw [ktt_card_right h1, hBc]; omega)
  obtain ⟨a', ha'_A2, ha'_notA, _⟩ := exists_unique_insert_of_subset_card_succ
    (Finset.inter_subset_right : A₁ ∩ A₂ ⊆ A₂) (by rw [ktt_card_left h2, hAc]; omega)
  obtain ⟨b', hb'_B2, hb'_notB, _⟩ := exists_unique_insert_of_subset_card_succ
    (Finset.inter_subset_right : B₁ ∩ B₂ ⊆ B₂) (by rw [ktt_card_right h2, hBc]; omega)
  have ha'_notA1 : a' ∉ A₁ := fun h ↦ ha'_notA (Finset.mem_inter.mpr ⟨h, ha'_A2⟩)
  have hb'_notB1 : b' ∉ B₁ := fun h ↦ hb'_notB (Finset.mem_inter.mpr ⟨h, hb'_B2⟩)
  have ha'_notH : a' ∉ H.verts := fun h ↦
    (Finset.mem_union.mp (ktt_verts_eq h1 ▸ h)).elim ha'_notA1
      (fun hB ↦ Finset.disjoint_left.mp hdisjB1A2 hB ha'_A2)
  have hb'_notH : b' ∉ H.verts := fun h ↦
    (Finset.mem_union.mp (ktt_verts_eq h1 ▸ h)).elim
      (fun hA ↦ Finset.disjoint_left.mp hdisjA1B2 hA hb'_B2) hb'_notB1
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < (A₁ ∩ A₂).card)
  obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (by omega : 0 < (B₁ ∩ B₂).card)
  obtain ⟨hv₁A1, hv₁A2⟩ := Finset.mem_inter.mp hv₁
  obtain ⟨hv₂B1, hv₂B2⟩ := Finset.mem_inter.mp hv₂
  have hA_b'_M : ∀ x ∈ A₁ ∩ A₂, s(x, b') ∈ M := fun x hx ↦
    mem_of_notMem_uncovered_edges hM (by omega) huncov
      (ktt_verts_eq h1 ▸ Finset.mem_union_left B₁ (Finset.mem_inter.mp hx).1)
      (H'.edges_subset_edgeFinset ((ktt_mem_edges_iff h2).mpr
        (Or.inl ⟨(Finset.mem_inter.mp hx).2, hb'_B2⟩)))
      (Sym2.mem_mk_left x b')
      (fun h ↦ hb'_notH (EquipartiteSubgraph.mem_verts_of_mem_edges h (Sym2.mem_mk_right x b')))
  have hB_a'_M : ∀ y ∈ B₁ ∩ B₂, s(y, a') ∈ M := fun y hy ↦
    mem_of_notMem_uncovered_edges hM (by omega) huncov
      (ktt_verts_eq h1 ▸ Finset.mem_union_right A₁ (Finset.mem_inter.mp hy).1)
      (H'.edges_subset_edgeFinset ((ktt_mem_edges_iff h2).mpr
        (Or.inr ⟨(Finset.mem_inter.mp hy).2, ha'_A2⟩)))
      (Sym2.mem_mk_left y a')
      (fun h ↦ ha'_notH (EquipartiteSubgraph.mem_verts_of_mem_edges h (Sym2.mem_mk_right y a')))
  have h12_H : s(v₁, v₂) ∈ H.edges := (ktt_mem_edges_iff h1).mpr (Or.inl ⟨hv₁A1, hv₂B1⟩)
  have h12_G : s(v₁, v₂) ∈ G.edgeFinset := H.edges_subset_edgeFinset h12_H
  have ha'b'_H' : s(a', b') ∈ H'.edges := (ktt_mem_edges_iff h2).mpr (Or.inl ⟨ha'_A2, hb'_B2⟩)
  have ha'b'_G : s(a', b') ∈ G.edgeFinset := H'.edges_subset_edgeFinset ha'b'_H'
  have hne_rem : s(v₁, b') ≠ s(v₂, a') := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨hv12, _⟩ | ⟨hv1a', _⟩
    · exact Finset.disjoint_left.mp (ktt_disjoint h1) hv₁A1 (hv12 ▸ hv₂B1)
    · exact ha'_notA1 (hv1a' ▸ hv₁A1)
  let N := insert s(a', b') (insert s(v₁, v₂) ((M.erase s(v₁, b')).erase s(v₂, a')))
  obtain ⟨r, hr⟩ := (EquipartiteSubgraph.isVertexInduced_iff H' w).mp (hw_ind.2 H')
  have hweq : w s(v₁, v₂) + w s(a', b') = w s(v₁, b') + w s(v₂, a') := by
    have hpot := (H'.isPotential_iff_mem_edges w r).mp hr
    rw [hpot v₁ v₂ ((ktt_mem_edges_iff h2).mpr (Or.inl ⟨hv₁A2, hv₂B2⟩)),
      hpot a' b' ha'b'_H',
      hpot v₁ b' ((ktt_mem_edges_iff h2).mpr (Or.inl ⟨hv₁A2, hb'_B2⟩)),
      hpot v₂ a' ((ktt_mem_edges_iff h2).mpr (Or.inr ⟨hv₂B2, ha'_A2⟩))]
    linarith
  refine ⟨N, isCoTMatching_swap_two hb hM h12_G ha'b'_G,
    edgeSetWeight_swap_two_le hw_nn h12_G ha'b'_G (hA_b'_M v₁ hv₁) (hB_a'_M v₂ hv₂) hne_rem hweq,
    (ForbiddenRestricted.isCoveredBy_iff _ _).mpr
      ⟨s(v₁, v₂), h12_H, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩,
    fun F' hF' ↦ ?_⟩
  rw [ForbiddenRestricted.isCoveredBy_iff] at hF' ⊢
  obtain ⟨e, heF', heM⟩ := hF'
  by_cases he1 : e = s(v₁, b')
  · subst he1
    cases F' with
    | kt K =>
      exact absurd heF' (kt_notMem_edges_of_ktt_vertex_and_outside ht hb
        (ktt_verts_eq h1 ▸ Finset.mem_union_left B₁ hv₁A1) hb'_notH)
    | ktt K =>
      rcases cliques_removing_ktt_sub_preserve ht hb h1 h2 hBc hA1_eq
          ha'_A2 ha'_notA1 hv₁ hv₂ heF' with h12K | habK | ⟨x, hxA, hxv₁, hxb'K⟩
      · exact ⟨s(v₁, v₂), h12K, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      · exact ⟨s(a', b'), habK, Finset.mem_insert_self _ _⟩
      · have hne1 : s(x, b') ≠ s(v₁, b') := sym2_mk_ne_of_ne hxv₁
          (fun h ↦ hb'_notH (h ▸ ktt_verts_eq h1 ▸ Finset.mem_union_left B₁ hv₁A1))
        have hne2 : s(x, b') ≠ s(v₂, a') := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, hb'a'⟩ | ⟨_, hb'v2⟩
          · exact Finset.disjoint_left.mp (ktt_disjoint h2) ha'_A2 (hb'a' ▸ hb'_B2)
          · exact hb'_notB1 (hb'v2 ▸ hv₂B1)
        exact ⟨s(x, b'), hxb'K, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hA_b'_M x hxA⟩⟩))⟩
  · by_cases he2 : e = s(v₂, a')
    · subst he2
      cases F' with
      | kt K =>
        exact absurd heF' (kt_notMem_edges_of_ktt_vertex_and_outside ht hb
          (ktt_verts_eq h1 ▸ Finset.mem_union_right A₁ hv₂B1) ha'_notH)
      | ktt K =>
        rcases cliques_removing_ktt_sub_preserve ht hb
            (by rw [h1, Finset.pair_comm]) (by rw [h2, Finset.pair_comm])
            hAc hB1_eq hb'_B2 hb'_notB1 hv₂ hv₁ heF' with
            h21K | hbaK | ⟨y, hyB, hyv₂, hya'K⟩
        · exact ⟨s(v₁, v₂), by rw [ForbiddenRestricted.edges_ktt, Sym2.eq_swap]; exact h21K,
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        · exact ⟨s(a', b'), by rw [ForbiddenRestricted.edges_ktt, Sym2.eq_swap]; exact hbaK,
            Finset.mem_insert_self _ _⟩
        · have hne1 : s(y, a') ≠ s(v₁, b') := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨_, ha'b'⟩ | ⟨_, ha'v1⟩
            · exact Finset.disjoint_left.mp (ktt_disjoint h2) ha'_A2 (ha'b' ▸ hb'_B2)
            · exact ha'_notA1 (ha'v1 ▸ hv₁A1)
          have hne2 : s(y, a') ≠ s(v₂, a') := sym2_mk_ne_of_ne hyv₂
            (fun h ↦ ha'_notH (h ▸ ktt_verts_eq h1 ▸ Finset.mem_union_right A₁ hv₂B1))
          exact ⟨s(y, a'), hya'K, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hB_a'_M y hyB⟩⟩))⟩
    · exact ⟨e, heF', Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨he2, Finset.mem_erase.mpr ⟨he1, heM⟩⟩))⟩

private lemma cliques_removing_ktt_shared_class {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t)
    {w : Sym2 V → ℝ} {M : Finset (Sym2 V)} (hM : G.IsCoTMatching t M)
    {H H' : G.EquipartiteSubgraph 2 t} {A B₁ B₂ : Finset V}
    (h1 : H.classes = {A, B₁}) (h2 : H'.classes = {A, B₂})
    (hBc : (B₁ ∩ B₂).card = t - 1) (hw : H.weight w ≤ H'.weight w)
    (huncov : ¬ (ForbiddenRestricted.ktt H).IsCoveredBy M) :
    ∃ N : Finset (Sym2 V),
      G.IsCoTMatching t N ∧
      SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M ∧
      (ForbiddenRestricted.ktt H).IsCoveredBy N ∧
      ∀ F' : ForbiddenRestricted G t, F'.IsCoveredBy M → F'.IsCoveredBy N := by
  obtain ⟨b, hbB₁, hb_notI, hB1_eq⟩ := exists_unique_insert_of_subset_card_succ
    (Finset.inter_subset_left : B₁ ∩ B₂ ⊆ B₁) (by rw [ktt_card_right h1, hBc]; omega)
  obtain ⟨b', hb'B₂, hb'_notI, hB2_eq⟩ := exists_unique_insert_of_subset_card_succ
    (Finset.inter_subset_right : B₁ ∩ B₂ ⊆ B₂) (by rw [ktt_card_right h2, hBc]; omega)
  have hb_notB₂ : b ∉ B₂ := fun h ↦ hb_notI (Finset.mem_inter.mpr ⟨hbB₁, h⟩)
  have hb'_notB₁ : b' ∉ B₁ := fun h ↦ hb'_notI (Finset.mem_inter.mpr ⟨h, hb'B₂⟩)
  have hb_notA : b ∉ A := Finset.disjoint_right.mp (ktt_disjoint h1) hbB₁
  have hb'_notA : b' ∉ A := Finset.disjoint_right.mp (ktt_disjoint h2) hb'B₂
  have hb'_notH : b' ∉ H.verts := fun h ↦
    (Finset.mem_union.mp (ktt_verts_eq h1 ▸ h)).elim hb'_notA hb'_notB₁
  have hdiff_wt : ∀ (X Y : G.EquipartiteSubgraph 2 t) (BX BY : Finset V) (c : V),
      X.classes = {A, BX} → Y.classes = {A, BY} →
      c ∈ BX → c ∉ BY → c ∉ A → BX = insert c (BX ∩ BY) →
      ∑ e ∈ X.edges \ Y.edges, w e = ∑ x ∈ A, w s(x, c) := by
    intro X Y BX BY c hX hY hcBX hcBY hcA hBXeq
    have hdiff : X.edges \ Y.edges = A.image fun x ↦ s(x, c) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_sdiff, Finset.mem_image, ktt_mem_edges_iff hX, ktt_mem_edges_iff hY]
        constructor
        · rintro ⟨(⟨huA, hvBX⟩ | ⟨huBX, hvA⟩), hnotY⟩
          · rw [hBXeq, Finset.mem_insert] at hvBX
            rcases hvBX with rfl | hvI
            · exact ⟨u, huA, rfl⟩
            · exact absurd (Or.inl ⟨huA, (Finset.mem_inter.mp hvI).2⟩) hnotY
          · rw [hBXeq, Finset.mem_insert] at huBX
            rcases huBX with rfl | huI
            · exact ⟨v, hvA, Sym2.eq_swap⟩
            · exact absurd (Or.inr ⟨(Finset.mem_inter.mp huI).2, hvA⟩) hnotY
        · rintro ⟨x, hxA, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inl ⟨hxA, hcBX⟩, fun h ↦ h.elim (fun p ↦ hcBY p.2) (fun p ↦ hcA p.2)⟩
          · exact ⟨Or.inr ⟨hcBX, hxA⟩, fun h ↦ h.elim (fun p ↦ hcA p.1) (fun p ↦ hcBY p.1)⟩
    have hinj : Set.InjOn (fun x : V ↦ s(x, c)) (A : Set V) := fun x _ y hy hxy ↦
      (Sym2.eq_iff.mp hxy).elim (·.1) (fun h ↦ absurd (h.2 ▸ hy) hcA)
    rw [hdiff, Finset.sum_image hinj]
  have hwH : (∑ e ∈ H.edges ∩ H'.edges, w e) + ∑ x ∈ A, w s(x, b) = H.weight w := by
    rw [← hdiff_wt H H' B₁ B₂ b h1 h2 hbB₁ hb_notB₂ hb_notA hB1_eq,
      EquipartiteSubgraph.weight_def, sum_inter_add_sum_sdiff]
  have hwH' : (∑ e ∈ H.edges ∩ H'.edges, w e) + ∑ x ∈ A, w s(x, b') = H'.weight w := by
    rw [← hdiff_wt H' H B₂ B₁ b' h2 h1 hb'B₂ hb'_notB₁ hb'_notA
        (by rw [Finset.inter_comm B₂ B₁]; exact hB2_eq),
      Finset.inter_comm H.edges H'.edges, EquipartiteSubgraph.weight_def,
      sum_inter_add_sum_sdiff]
  have hAne : A.Nonempty := Finset.card_pos.mp (by rw [ktt_card_left h1]; omega)
  obtain ⟨z, hzA, hwz⟩ := exists_le_of_sum_le hAne (by linarith :
    ∑ x ∈ A, w s(x, b) ≤ ∑ x ∈ A, w s(x, b'))
  have hAb'_M : ∀ x ∈ A, s(x, b') ∈ M := fun x hx ↦
    mem_of_notMem_uncovered_edges hM (by omega) huncov
      (ktt_verts_eq h1 ▸ Finset.mem_union_left B₁ hx)
      (H'.edges_subset_edgeFinset ((ktt_mem_edges_iff h2).mpr (Or.inl ⟨hx, hb'B₂⟩)))
      (Sym2.mem_mk_left x b')
      (fun h ↦ hb'_notH (EquipartiteSubgraph.mem_verts_of_mem_edges h (Sym2.mem_mk_right x b')))
  have hzb_H : s(z, b) ∈ H.edges := (ktt_mem_edges_iff h1).mpr (Or.inl ⟨hzA, hbB₁⟩)
  have hzb_notM : s(z, b) ∉ M := fun h ↦ huncov ⟨s(z, b), Finset.mem_inter.mpr ⟨hzb_H, h⟩⟩
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hzA, ktt_card_left h1]; omega : 0 < (A.erase z).card)
  have hx₀A : x₀ ∈ A := Finset.mem_of_mem_erase hx₀
  have he_alt_ne : s(x₀, b') ≠ s(z, b') :=
    sym2_mk_ne_of_ne (Finset.ne_of_mem_erase hx₀) (fun h ↦ hb'_notA (h ▸ hzA))
  let N := insert s(z, b) (M.erase s(z, b'))
  have hN_co : G.IsCoTMatching t N := by
    have h := isCoTMatching_swap_one (u := b) (u' := b') (z := z) hb hM
      (by rw [Sym2.eq_swap]; exact H.edges_subset_edgeFinset hzb_H) (hAb'_M x₀ hx₀A)
      (by rw [Sym2.eq_swap (a := b') (b := z)]; exact he_alt_ne) (Sym2.mem_mk_right x₀ b')
    simpa [N, Sym2.eq_swap (a := b) (b := z), Sym2.eq_swap (a := b') (b := z)] using h
  have hN_wt : SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M := by
    rw [edgeSetWeight_insert_of_notMem w (fun h ↦ hzb_notM (Finset.mem_of_mem_erase h)),
      edgeSetWeight_erase_of_mem w (hAb'_M z hzA)]
    linarith
  refine ⟨N, hN_co, hN_wt,
    (ForbiddenRestricted.isCoveredBy_iff _ _).mpr ⟨s(z, b), hzb_H, Finset.mem_insert_self _ _⟩,
    fun F' hF' ↦ ?_⟩
  rw [ForbiddenRestricted.isCoveredBy_iff] at hF' ⊢
  obtain ⟨e, heF', heM⟩ := hF'
  by_cases he : e = s(z, b')
  · subst he
    cases F' with
    | kt K =>
      exact absurd heF' (kt_notMem_edges_of_ktt_vertex_and_outside ht hb
        (ktt_verts_eq h1 ▸ Finset.mem_union_left B₁ hzA) hb'_notH)
    | ktt K =>
      obtain ⟨X, Y, hXY, hzX, hb'Y⟩ := ktt_orient_of_mem_edges heF'
      have hinterHK : (H.verts ∩ K.verts).Nonempty :=
        ⟨z, Finset.mem_inter.mpr ⟨ktt_verts_eq h1 ▸ Finset.mem_union_left B₁ hzA,
          ktt_verts_eq hXY ▸ Finset.mem_union_left Y hzX⟩⟩
      have hAX : t - 1 ≤ (A ∩ X).card := by
        rcases cliques_ktt_overlap ht hb hinterHK h1 hXY with ⟨hAX, _⟩ | ⟨_, _, hdisjAX, _⟩
        · exact hAX
        · exact absurd hzX (Finset.disjoint_left.mp hdisjAX hzA)
      have hzAX : z ∈ A ∩ X := Finset.mem_inter.mpr ⟨hzA, hzX⟩
      obtain ⟨x, hx⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hzAX]; omega : 0 < ((A ∩ X).erase z).card)
      obtain ⟨hxA, hxX⟩ := Finset.mem_inter.mp (Finset.mem_of_mem_erase hx)
      have hne_e : s(x, b') ≠ s(z, b') :=
        sym2_mk_ne_of_ne (Finset.ne_of_mem_erase hx) (fun h ↦ hb'_notA (h ▸ hzA))
      exact ⟨s(x, b'), (ktt_mem_edges_iff hXY).mpr (Or.inl ⟨hxX, hb'Y⟩),
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_e, hAb'_M x hxA⟩)⟩
  · exact ⟨e, heF', Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, heM⟩)⟩

/-- If a co-`t`-matching `M` fails to cover an unproblematic forbidden subgraph `F` in a
`t`-bounded graph (`3 ≤ t`) with nonnegative, restricted vertex-induced weights `w`, then there is
a co-`t`-matching `N` of weight at most `edgeSetWeight w M` that covers `F` as well as every
forbidden subgraph already covered by `M`. -/
theorem cliques_removing {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t) {w : Sym2 V → ℝ}
    (hw_nn : IsNonnegWeight G w) (hw_ind : IsRestrictedVertexInduced G t w)
    {M : Finset (Sym2 V)} (hM : G.IsCoTMatching t M)
    {F : ForbiddenRestricted G t} (hF : IsUnproblematicRestricted G t w F)
    (huncov : ¬ F.IsCoveredBy M) :
    ∃ N : Finset (Sym2 V),
      G.IsCoTMatching t N ∧
      SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M ∧
      F.IsCoveredBy N ∧
      ∀ F' : ForbiddenRestricted G t, F'.IsCoveredBy M → F'.IsCoveredBy N := by
  cases F with
  | kt H =>
    by_cases hktt : ∃ H' : G.EquipartiteSubgraph 2 t, (H.verts ∩ H'.verts).Nonempty
    · obtain ⟨H', hinter⟩ := hktt
      exact cliques_removing_kt_ktt ht hb hw_nn hw_ind hM hinter huncov
    · have hnoktt : ∀ K : G.EquipartiteSubgraph 2 t, ¬ (H.verts ∩ K.verts).Nonempty :=
        fun K h ↦ hktt ⟨K, h⟩
      rcases (isUnproblematicRestricted_kt_iff G t w H).mp hF with
        ⟨H', hne, hinter, hw⟩ | ⟨H', hinter⟩
      · exact cliques_removing_kt_kt ht hb hM hne hinter hw hnoktt huncov
      · exact absurd hinter (hnoktt H')
  | ktt H =>
    obtain ⟨H', hne, hinter, hw⟩ := (isUnproblematicRestricted_ktt_iff G t w H).mp hF
    obtain ⟨A₁, B₁, _, h1⟩ := Finset.card_eq_two.mp H.card_classes
    obtain ⟨A₂, B₂, _, h2⟩ := Finset.card_eq_two.mp H'.card_classes
    have handle : ∀ {X Y : Finset V}, H'.classes = {X, Y} →
        t - 1 ≤ (A₁ ∩ X).card → t - 1 ≤ (B₁ ∩ Y).card →
        Disjoint A₁ Y → Disjoint B₁ X →
        ∃ N : Finset (Sym2 V),
          G.IsCoTMatching t N ∧
          SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M ∧
          (ForbiddenRestricted.ktt H).IsCoveredBy N ∧
          ∀ F' : ForbiddenRestricted G t, F'.IsCoveredBy M → F'.IsCoveredBy N := by
      intro X Y h2' hAX hBY hdisj1 hdisj2
      rcases cliques_ktt_overlap_cases hne.symm h1 h2' hAX hBY with
        ⟨hAX', hBY'⟩ | ⟨rfl, hBY'⟩ | ⟨hAX', rfl⟩
      · exact cliques_removing_ktt_sub ht hb hw_nn hw_ind hM h1 h2' hdisj1 hdisj2 hAX' hBY' huncov
      · exact cliques_removing_ktt_shared_class ht hb hM h1 h2' hBY' hw huncov
      · exact cliques_removing_ktt_shared_class ht hb hM
          (by rw [h1, Finset.pair_comm]) (by rw [h2', Finset.pair_comm]) hAX' hw huncov
    rcases cliques_ktt_overlap ht hb hinter h1 h2 with
      ⟨hA, hB, hdisj1, hdisj2, _⟩ | ⟨hA, hB, hdisj1, hdisj2, _⟩
    · exact handle h2 hA hB hdisj1 hdisj2
    · exact handle (by rw [h2, Finset.pair_comm]) hA hB hdisj1 hdisj2

/-- Any co-`t`-matching covering every problematic forbidden subgraph of a `t`-bounded graph
(`3 ≤ t`) with nonnegative, restricted vertex-induced weights `w` can be transformed into a
covering co-`t`-matching of weight at most `edgeSetWeight w M`. -/
theorem cliques_cover_all_of_cover_problematic {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t)
    {w : Sym2 V → ℝ} (hw_nn : IsNonnegWeight G w) (hw_ind : IsRestrictedVertexInduced G t w)
    {M : Finset (Sym2 V)} (hM : G.IsCoTMatching t M)
    (hprob : ∀ F : ForbiddenRestricted G t, IsProblematicRestricted G t w F → F.IsCoveredBy M) :
    ∃ N : Finset (Sym2 V),
      G.IsCoveringCoTMatching t N ∧
      SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M := by
  classical
  have hmain : ∀ k : ℕ, ∀ M : Finset (Sym2 V),
      G.IsCoTMatching t M →
      (∀ F : ForbiddenRestricted G t, IsProblematicRestricted G t w F → F.IsCoveredBy M) →
      (Finset.univ.filter fun F : ForbiddenRestricted G t ↦ ¬ F.IsCoveredBy M).card ≤ k →
      ∃ N : Finset (Sym2 V),
        G.IsCoveringCoTMatching t N ∧
        SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M := by
    intro k
    induction k with
    | zero =>
      intro M hM _ hcard
      have hempty : (Finset.univ.filter fun F : ForbiddenRestricted G t ↦ ¬ F.IsCoveredBy M) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have hall : ∀ F : ForbiddenRestricted G t, F.IsCoveredBy M := fun F ↦ by
        by_contra hF
        have hmem : F ∈ Finset.univ.filter fun F : ForbiddenRestricted G t ↦ ¬ F.IsCoveredBy M :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ F, hF⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty F hmem
      exact ⟨M, (isCoveringCoTMatching_iff_forall_forbiddenRestricted (by omega) M).mpr ⟨hM, hall⟩,
        le_rfl⟩
    | succ k ih =>
      intro M hM hprob hcard
      set U := Finset.univ.filter fun F : ForbiddenRestricted G t ↦ ¬ F.IsCoveredBy M
      by_cases hU : U.Nonempty
      · obtain ⟨F, hFU⟩ := hU
        have huncov : ¬ F.IsCoveredBy M := (Finset.mem_filter.mp hFU).2
        have hunprob : IsUnproblematicRestricted G t w F := by
          by_contra hnot; exact huncov (hprob F hnot)
        obtain ⟨M₁, hM₁, hwt₁, hF₁, hpres₁⟩ :=
          cliques_removing ht hb hw_nn hw_ind hM hunprob huncov
        set U₁ := Finset.univ.filter fun F' : ForbiddenRestricted G t ↦ ¬ F'.IsCoveredBy M₁
        have hssub : U₁ ⊂ U := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨F, hFU, fun h ↦ (Finset.mem_filter.mp h).2 hF₁⟩
          · intro F' hF'
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ F',
              fun hcov ↦ (Finset.mem_filter.mp hF').2 (hpres₁ F' hcov)⟩
        have hcard₁ : U₁.card ≤ k := by
          have hlt : U₁.card < U.card := Finset.card_lt_card hssub
          omega
        obtain ⟨N, hN, hwt₂⟩ :=
          ih M₁ hM₁ (fun F' hP' ↦ hpres₁ F' (hprob F' hP')) hcard₁
        exact ⟨N, hN, hwt₂.trans hwt₁⟩
      · have hzero : U.card ≤ k := by
          have h0 : U.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hU)
          omega
        exact ih M hM hprob hzero
  exact hmain _ M hM hprob le_rfl

end Removing

end Papers.arxiv_2405_00429
