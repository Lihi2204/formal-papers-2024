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
# Overlap Structure and Unproblematic Covering for $K^p_q$ Subgraphs

This module formalizes the general $K^p_q$ overlap lemmas ($p \ge 3$), the problematic and
unproblematic classification, pairwise vertex-disjointness of problematic $K^p_q$ subgraphs, and
the unproblematic edge-replacement covering steps for the bounded $K^p_q$-free $t$-matching
problem ($t = (p - 1)q$) in Paluch and Wasylkiewicz (`arXiv:2405.00429v1`).

## Main declarations

- `Papers.arxiv_2405_00429.partite_card_sdiff_le_one`,
  `Papers.arxiv_2405_00429.partite_card_inter_ge`,
  `Papers.arxiv_2405_00429.partite_class_subset_same_class`,
  `Papers.arxiv_2405_00429.partite_overlap_one_class_diff`,
  `Papers.arxiv_2405_00429.partite_overlap_ge_three`.
- `Papers.arxiv_2405_00429.IsUnproblematicPartite`,
  `Papers.arxiv_2405_00429.IsProblematicPartite`,
  `Papers.arxiv_2405_00429.partite_disjoint_problematic`.
- `Papers.arxiv_2405_00429.partite_removing_of_one_class_diff`,
  `Papers.arxiv_2405_00429.partite_removing_unproblematic`,
  `Papers.arxiv_2405_00429.partite_extend_to_covering_of_step`,
  `Papers.arxiv_2405_00429.partite_extend_to_covering`.

## Source correspondence

`partite.tex` (`arXiv:2405.00429v1`, Subsection 5.1):
- `claim:partite-classes`, `lem:partite-description`, `def:partite-problematic`,
  `lem:partite-disjoint-problematic`, and the unproblematic covering step of `thm:partite`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_00429

open SimpleGraph PaperLib.SimpleGraph Finset

private lemma card_sdiff_eq_of_card_eq {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    (h : s₁.card = s₂.card) : (s₁ \ s₂).card = (s₂ \ s₁).card := by
  have h1 := Finset.card_sdiff_add_card_inter s₁ s₂
  have h2 := Finset.card_sdiff_add_card_inter s₂ s₁
  rw [Finset.inter_comm] at h2; omega

/-! ### 1. General $K^p_q$ Overlap Lemmas -/

section GeneralOverlap

variable {V : Type*} {G : SimpleGraph V} {p q : ℕ}

private lemma sdiff_class_subset_neighborFinset [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {H : G.EquipartiteSubgraph p q} {c : Finset V} (hc : c ∈ H.classes) {v : V} (hv : v ∈ c) :
    H.verts \ c ⊆ G.neighborFinset v := fun x hx ↦ by
  rw [Finset.mem_sdiff] at hx
  obtain ⟨c', hc', hxc'⟩ := EquipartiteSubgraph.mem_verts.mp hx.1
  exact (G.mem_neighborFinset v x).mpr
    (H.adj_of_ne c hc c' hc' (fun h ↦ hx.2 (h ▸ hxc')) v hv x hxc')

private lemma card_sdiff_class [DecidableEq V] {H : G.EquipartiteSubgraph p q}
    {c : Finset V} (hc : c ∈ H.classes) : (H.verts \ c).card = (p - 1) * q := by
  have hsub : c ⊆ H.verts := fun x hx ↦ EquipartiteSubgraph.mem_verts_of_mem hc hx
  rw [Finset.card_sdiff_of_subset hsub, H.card_verts, H.card_mem c hc,
    Nat.mul_sub_right_distrib, Nat.one_mul]

private lemma card_sdiff_class_sdiff_class_le_one [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hb : IsBoundedGraph G ((p - 1) * q)) {H₁ H₂ : G.EquipartiteSubgraph p q}
    {c₁ c₂ : Finset V} (hc₁ : c₁ ∈ H₁.classes) (hc₂ : c₂ ∈ H₂.classes)
    {v : V} (hv₁ : v ∈ c₁) (hv₂ : v ∈ c₂) :
    ((H₁.verts \ c₁) \ (H₂.verts \ c₂)).card ≤ 1 := by
  have hunion := Finset.union_subset (sdiff_class_subset_neighborFinset hc₁ hv₁)
    (sdiff_class_subset_neighborFinset hc₂ hv₂)
  have hle : ((H₁.verts \ c₁) ∪ (H₂.verts \ c₂)).card ≤ (p - 1) * q + 1 :=
    (Finset.card_le_card hunion).trans <|
      (G.card_neighborFinset_eq_degree v).le.trans ((isBoundedGraph_iff G ((p - 1) * q)).mp hb v)
  have h1 := Finset.card_union_add_card_inter (H₁.verts \ c₁) (H₂.verts \ c₂)
  have h2 := Finset.card_sdiff_add_card_inter (H₁.verts \ c₁) (H₂.verts \ c₂)
  rw [card_sdiff_class hc₁, card_sdiff_class hc₂] at h1; rw [card_sdiff_class hc₁] at h2; omega

/-- If `3 ≤ p` and `G` is `((p - 1) * q)`-bounded, then any two `K^p_q` subgraphs of `G` sharing
a vertex differ by at most one vertex: `(H₁.verts \ H₂.verts).card ≤ 1`. -/
theorem partite_card_sdiff_le_one [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hp : 3 ≤ p) (hb : IsBoundedGraph G ((p - 1) * q)) {H₁ H₂ : G.EquipartiteSubgraph p q}
    (hinter : (H₁.verts ∩ H₂.verts).Nonempty) :
    (H₁.verts \ H₂.verts).card ≤ 1 := by
  obtain ⟨v, hv⟩ := hinter
  obtain ⟨c₁, hc₁, hv₁⟩ := EquipartiteSubgraph.mem_verts.mp (Finset.mem_inter.mp hv).1
  obtain ⟨d₁, hd₁, hv₂⟩ := EquipartiteSubgraph.mem_verts.mp (Finset.mem_inter.mp hv).2
  have h1 : ((H₁.verts \ c₁) \ H₂.verts).card ≤ 1 :=
    (Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_sdiff] at hx ⊢; exact ⟨hx.1, fun h ↦ hx.2 h.1⟩).trans
      (card_sdiff_class_sdiff_class_le_one hb hc₁ hd₁ hv₁ hv₂)
  have hex : ∃ c₂ ∈ H₁.classes.erase c₁, c₂ ⊆ H₂.verts := by
    by_contra hnone; push Not at hnone
    have hcard : 1 < (H₁.classes.erase c₁).card := by
      rw [Finset.card_erase_of_mem hc₁, H₁.card_classes]; omega
    obtain ⟨c₂, hc₂', c₃, hc₃', hne23⟩ := Finset.one_lt_card.mp hcard
    obtain ⟨x₂, hx₂c, hx₂not⟩ := Finset.not_subset.mp (hnone c₂ hc₂')
    obtain ⟨x₃, hx₃c, hx₃not⟩ := Finset.not_subset.mp (hnone c₃ hc₃')
    have hmem : ∀ {c : Finset V} {x : V}, c ∈ H₁.classes.erase c₁ → x ∈ c → x ∉ H₂.verts →
        x ∈ (H₁.verts \ c₁) \ H₂.verts := fun hce hxc hxnot ↦ by
      have hc := Finset.mem_of_mem_erase hce
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨EquipartiteSubgraph.mem_verts_of_mem hc hxc,
        fun h ↦ Finset.ne_of_mem_erase hce (H₁.eq_of_mem_classes hc hc₁ hxc h)⟩, hxnot⟩
    have hne : x₂ ≠ x₃ := fun h ↦ Finset.disjoint_left.mp
      (H₁.pairwiseDisjoint (Finset.mem_of_mem_erase hc₂') (Finset.mem_of_mem_erase hc₃') hne23)
      hx₂c (h ▸ hx₃c)
    have h2 : 2 ≤ ((H₁.verts \ c₁) \ H₂.verts).card := by
      rw [← Finset.card_pair hne]
      exact Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hmem hc₂' hx₂c hx₂not
        · exact hmem hc₃' hx₃c hx₃not
    omega
  obtain ⟨c₂, hc₂', hc₂sub⟩ := hex
  have hc₂ := Finset.mem_of_mem_erase hc₂'
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [H₁.card_mem c₂ hc₂]; exact H₁.one_le)
  obtain ⟨d₂, hd₂, hu₂⟩ := EquipartiteSubgraph.mem_verts.mp (hc₂sub hu)
  refine (Finset.card_le_card fun x hx ↦ ?_).trans
    (card_sdiff_class_sdiff_class_le_one hb hc₂ hd₂ hu hu₂)
  simp only [Finset.mem_sdiff] at hx ⊢
  exact ⟨⟨hx.1, fun h ↦ hx.2 (hc₂sub h)⟩, fun h ↦ hx.2 h.1⟩

/-- Any two `K^p_q` subgraphs (`3 ≤ p`) of an `((p - 1) * q)`-bounded graph sharing a vertex
share at least `p * q - 1` vertices. -/
theorem partite_card_inter_ge [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hp : 3 ≤ p) (hb : IsBoundedGraph G ((p - 1) * q)) {H₁ H₂ : G.EquipartiteSubgraph p q}
    (hinter : (H₁.verts ∩ H₂.verts).Nonempty) :
    p * q - 1 ≤ (H₁.verts ∩ H₂.verts).card := by
  have := partite_card_sdiff_le_one hp hb hinter
  have hsum := Finset.card_sdiff_add_card_inter H₁.verts H₂.verts
  rw [H₁.card_verts] at hsum; omega

/-- For `3 ≤ q` in an `((p - 1) * q)`-bounded graph, if every vertex of a color class `c` of `H₁`
belongs to `H₂.verts`, then `c` is a color class of `H₂`. -/
theorem partite_class_subset_same_class [Fintype V] [DecidableRel G.Adj]
    (hq : 3 ≤ q) (hb : IsBoundedGraph G ((p - 1) * q)) {H₁ H₂ : G.EquipartiteSubgraph p q}
    {c : Finset V} (hc : c ∈ H₁.classes) (hsub : c ⊆ H₂.verts) :
    c ∈ H₂.classes := by
  classical
  have hcardc : c.card = q := H₁.card_mem c hc
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < c.card)
  obtain ⟨d₁, hd₁, hv₁d⟩ := EquipartiteSubgraph.mem_verts.mp (hsub hv₁)
  have hcsub : c ⊆ d₁ := fun v₂ hv₂ ↦ by
    by_contra hv₂not
    obtain ⟨d₂, hd₂, hv₂d⟩ := EquipartiteSubgraph.mem_verts.mp (hsub hv₂)
    have hd12 : d₁ ≠ d₂ := fun h ↦ hv₂not (h ▸ hv₂d)
    have hv12 : v₁ ≠ v₂ := fun h ↦ hv₂not (h ▸ hv₁d)
    have hcard3 : 0 < ((c.erase v₁).erase v₂).card := by
      have hv₂e := Finset.mem_erase.mpr ⟨hv12.symm, hv₂⟩
      rw [Finset.card_erase_of_mem hv₂e, Finset.card_erase_of_mem hv₁, hcardc]; omega
    obtain ⟨v₃, hv₃'⟩ := Finset.card_pos.mp hcard3
    have ⟨hv32, hv₃e⟩ := Finset.mem_erase.mp hv₃'
    have ⟨hv31, hv₃⟩ := Finset.mem_erase.mp hv₃e
    obtain ⟨d₃, hd₃, hv₃d⟩ := EquipartiteSubgraph.mem_verts.mp (hsub hv₃)
    have hcontra : ∀ {a x y : V}, a ∈ c → x ∈ c → y ∈ c → x ≠ y →
        G.Adj a x → G.Adj a y → False := fun {a x y} ha hx hy hxy hax hay ↦ by
      have hsubN : insert x (insert y (H₁.verts \ c)) ⊆ G.neighborFinset a := fun z hz ↦ by
        simp only [Finset.mem_insert] at hz
        rcases hz with rfl | rfl | hz
        · exact (G.mem_neighborFinset a z).mpr hax
        · exact (G.mem_neighborFinset a z).mpr hay
        · exact sdiff_class_subset_neighborFinset hc ha hz
      have hxnot : x ∉ insert y (H₁.verts \ c) := by
        simp [Finset.mem_insert, Finset.mem_sdiff, hxy, hx]
      have hynot : y ∉ H₁.verts \ c := fun h ↦ (Finset.mem_sdiff.mp h).2 hy
      have hle : (insert x (insert y (H₁.verts \ c))).card ≤ G.degree a := by
        rw [← G.card_neighborFinset_eq_degree a]; exact Finset.card_le_card hsubN
      rw [Finset.card_insert_of_notMem hxnot, Finset.card_insert_of_notMem hynot,
        card_sdiff_class hc] at hle
      have := (isBoundedGraph_iff G ((p - 1) * q)).mp hb a; omega
    by_cases hd13 : d₁ ≠ d₃
    · exact hcontra hv₁ hv₂ hv₃ hv32.symm (H₂.adj_of_ne d₁ hd₁ d₂ hd₂ hd12 v₁ hv₁d v₂ hv₂d)
        (H₂.adj_of_ne d₁ hd₁ d₃ hd₃ hd13 v₁ hv₁d v₃ hv₃d)
    · push Not at hd13
      exact hcontra hv₂ hv₁ hv₃ hv31.symm (H₂.adj_of_ne d₂ hd₂ d₁ hd₁ hd12.symm v₂ hv₂d v₁ hv₁d)
        (H₂.adj_of_ne d₂ hd₂ d₃ hd₃ (fun h ↦ hd12 (hd13.trans h.symm)) v₂ hv₂d v₃ hv₃d)
  exact (Finset.eq_of_subset_of_card_le hcsub (by rw [H₂.card_mem d₁ hd₁, hcardc])) ▸ hd₁

private lemma verts_sdiff_class_eq_biUnion [DecidableEq V] {H : G.EquipartiteSubgraph p q}
    {c : Finset V} (hc : c ∈ H.classes) : H.verts \ c = (H.classes.erase c).biUnion id := by
  ext x
  simp only [Finset.mem_sdiff, EquipartiteSubgraph.mem_verts, Finset.mem_biUnion,
    Finset.mem_erase, id_eq]
  exact ⟨fun ⟨⟨d, hd, hxd⟩, hxc⟩ ↦ ⟨d, ⟨fun h ↦ hxc (h ▸ hxd), hd⟩, hxd⟩,
    fun ⟨d, ⟨hne, hd⟩, hxd⟩ ↦ ⟨⟨d, hd, hxd⟩, fun hxc ↦ hne (H.eq_of_mem_classes hd hc hxd hxc)⟩⟩

private lemma edges_sdiff_of_one_class_diff [DecidableEq V] {A B : G.EquipartiteSubgraph p q}
    {u : V} {ca cb : Finset V} (hca : ca ∈ A.classes) (hcb : cb ∈ B.classes) (huca : u ∈ ca)
    (huB : u ∉ B.verts) (herA : A.classes.erase ca = A.classes ∩ B.classes)
    (herB : B.classes.erase cb = A.classes ∩ B.classes) (hcer : ca.erase u ⊆ cb) :
    A.edges \ B.edges = (A.verts \ ca).image (fun z ↦ s(u, z)) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨heA, heB⟩
      obtain ⟨d₁, hd₁, d₂, hd₂, hne12, hx, hy⟩ := EquipartiteSubgraph.mk_mem_edges.mp heA
      by_cases hxu : x = u
      · subst hxu
        exact ⟨y, ⟨EquipartiteSubgraph.mem_verts_of_mem hd₂ hy, fun h ↦ hne12
          ((A.eq_of_mem_classes hd₁ hca hx huca).trans (A.eq_of_mem_classes hca hd₂ h hy))⟩, rfl⟩
      · by_cases hyu : y = u
        · subst hyu
          exact ⟨x, ⟨EquipartiteSubgraph.mem_verts_of_mem hd₁ hx, fun h ↦ hne12
            ((A.eq_of_mem_classes hd₁ hca hx h).trans (A.eq_of_mem_classes hd₂ hca hy huca).symm)⟩,
            Sym2.eq_swap⟩
        · have hlift : ∀ {d : Finset V} {z : V}, d ∈ A.classes → z ∈ d → z ≠ u →
              ∃ d' ∈ B.classes, z ∈ d' ∧ (d' = cb ↔ d = ca) := fun {d z} hd hz hzu ↦ by
            by_cases hdc : d = ca
            · subst hdc
              exact ⟨cb, hcb, hcer (Finset.mem_erase.mpr ⟨hzu, hz⟩), ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
            · have hdB := (Finset.mem_inter.mp (herA ▸ Finset.mem_erase.mpr ⟨hdc, hd⟩)).2
              have hnecb := (Finset.mem_erase.mp (herB ▸ Finset.mem_inter.mpr ⟨hd, hdB⟩)).1
              exact ⟨d, hdB, hz, ⟨fun h ↦ absurd h hnecb, fun h ↦ absurd h hdc⟩⟩
          obtain ⟨d₁', hd₁', hx', hiff₁⟩ := hlift hd₁ hx hxu
          obtain ⟨d₂', hd₂', hy', hiff₂⟩ := hlift hd₂ hy hyu
          have hne' : d₁' ≠ d₂' := by
            rintro rfl
            by_cases hcb' : d₁' = cb
            · exact hne12 ((hiff₁.mp hcb').trans (hiff₂.mp hcb').symm)
            · have hd₁B := (Finset.mem_inter.mp (herA ▸ Finset.mem_erase.mpr
                ⟨fun h ↦ hcb' (hiff₁.mpr h), hd₁⟩)).2
              have hd₂B := (Finset.mem_inter.mp (herA ▸ Finset.mem_erase.mpr
                ⟨fun h ↦ hcb' (hiff₂.mpr h), hd₂⟩)).2
              exact hne12 ((B.eq_of_mem_classes hd₁B hd₁' hx hx').trans
                (B.eq_of_mem_classes hd₂B hd₁' hy hy').symm)
          exact absurd (EquipartiteSubgraph.mk_mem_edges.mpr
            ⟨d₁', hd₁', d₂', hd₂', hne', hx', hy'⟩) heB
    · rintro ⟨z, ⟨hzV, hzca⟩, heq⟩
      obtain ⟨d, hd, hzd⟩ := EquipartiteSubgraph.mem_verts.mp hzV
      refine ⟨heq ▸ EquipartiteSubgraph.mk_mem_edges.mpr
        ⟨ca, hca, d, hd, fun h ↦ hzca (h ▸ hzd), huca, hzd⟩, fun h ↦
        huB (EquipartiteSubgraph.mem_verts_of_mem_edges (heq.symm ▸ h) (Sym2.mem_mk_left u z))⟩

/-- Exact structural decomposition of two `K^p_q` subgraphs differing in one vertex and one color
class (`H₁ ∩ H₂ = I_{q-1} × K^{p-1}_q`), including the explicit symmetric-difference edge sets. -/
theorem partite_overlap_one_class_diff [DecidableEq V] {H₁ H₂ : G.EquipartiteSubgraph p q}
    (hv : (H₁.verts \ H₂.verts).card = 1) (hc : (H₁.classes ∩ H₂.classes).card = p - 1) :
    ∃ u₁ u₂ : V, ∃ c₁ c₂ : Finset V,
      H₁.verts \ H₂.verts = {u₁} ∧ H₂.verts \ H₁.verts = {u₂} ∧
      H₁.classes \ H₂.classes = {c₁} ∧ H₂.classes \ H₁.classes = {c₂} ∧
      c₁ ∈ H₁.classes ∧ c₂ ∈ H₂.classes ∧ u₁ ∈ c₁ ∧ u₂ ∈ c₂ ∧
      c₁.erase u₁ = c₂.erase u₂ ∧ H₁.verts \ c₁ = H₂.verts \ c₂ ∧
      H₁.edges \ H₂.edges = (H₁.verts \ c₁).image (fun z ↦ s(u₁, z)) ∧
      H₂.edges \ H₁.edges = (H₁.verts \ c₁).image (fun z ↦ s(u₂, z)) := by
  have hv₂ : (H₂.verts \ H₁.verts).card = 1 :=
    (card_sdiff_eq_of_card_eq (H₁.card_verts.trans H₂.card_verts.symm)).symm.trans hv
  obtain ⟨u₁, hu₁eq⟩ := Finset.card_eq_one.mp hv
  obtain ⟨u₂, hu₂eq⟩ := Finset.card_eq_one.mp hv₂
  have hc₁card : (H₁.classes \ H₂.classes).card = 1 := by
    have := Finset.card_sdiff_add_card_inter H₁.classes H₂.classes
    rw [H₁.card_classes] at this; have := H₁.two_le; omega
  have hc₂card : (H₂.classes \ H₁.classes).card = 1 :=
    (card_sdiff_eq_of_card_eq (H₁.card_classes.trans H₂.card_classes.symm)).symm.trans hc₁card
  obtain ⟨c₁, hc₁eq⟩ := Finset.card_eq_one.mp hc₁card
  obtain ⟨c₂, hc₂eq⟩ := Finset.card_eq_one.mp hc₂card
  have hc₁ : c₁ ∈ H₁.classes := (Finset.mem_sdiff.mp (hc₁eq ▸ Finset.mem_singleton_self c₁)).1
  have hc₂ : c₂ ∈ H₂.classes := (Finset.mem_sdiff.mp (hc₂eq ▸ Finset.mem_singleton_self c₂)).1
  have hu₁mem : u₁ ∈ H₁.verts \ H₂.verts := hu₁eq ▸ Finset.mem_singleton_self u₁
  have hu₂mem : u₂ ∈ H₂.verts \ H₁.verts := hu₂eq ▸ Finset.mem_singleton_self u₂
  have herase : ∀ {s₁ s₂ : Finset (Finset V)} {a : Finset V},
      s₁ \ s₂ = {a} → s₁.erase a = s₁ ∩ s₂ := fun {s₁ s₂ a} hdiff ↦ by
    have ha : a ∈ s₁ \ s₂ := hdiff ▸ Finset.mem_singleton_self a
    ext d; simp only [Finset.mem_erase, Finset.mem_inter]
    refine ⟨fun ⟨hne, hd⟩ ↦ ⟨hd, by_contra fun hnot ↦ hne (Finset.mem_singleton.mp
      (hdiff ▸ Finset.mem_sdiff.mpr ⟨hd, hnot⟩))⟩,
      fun ⟨hd₁, hd₂⟩ ↦ ⟨fun h ↦ (Finset.mem_sdiff.mp ha).2 (h ▸ hd₂), hd₁⟩⟩
  have herase₁ : H₁.classes.erase c₁ = H₁.classes ∩ H₂.classes := herase hc₁eq
  have herase₂ : H₂.classes.erase c₂ = H₁.classes ∩ H₂.classes := by
    rw [Finset.inter_comm]; exact herase hc₂eq
  have hmem_c : ∀ {A B : G.EquipartiteSubgraph p q} {u : V} {ca : Finset V},
      u ∈ A.verts \ B.verts → A.classes.erase ca = A.classes ∩ B.classes → u ∈ ca :=
    fun {A B u ca} hu her ↦ by
      obtain ⟨d, hd, hud⟩ := EquipartiteSubgraph.mem_verts.mp (Finset.mem_sdiff.mp hu).1
      by_contra hnot
      have hdne : d ≠ ca := fun h ↦ hnot (h ▸ hud)
      have hdB := (Finset.mem_inter.mp (her ▸ Finset.mem_erase.mpr ⟨hdne, hd⟩)).2
      exact (Finset.mem_sdiff.mp hu).2 (EquipartiteSubgraph.mem_verts_of_mem hdB hud)
  have hu₁c : u₁ ∈ c₁ := hmem_c hu₁mem herase₁
  have hu₂c : u₂ ∈ c₂ := hmem_c hu₂mem (by rw [herase₂, Finset.inter_comm])
  have hS : H₁.verts \ c₁ = H₂.verts \ c₂ := by
    rw [verts_sdiff_class_eq_biUnion hc₁, verts_sdiff_class_eq_biUnion hc₂, herase₁, herase₂]
  have hcerase_sub : ∀ {A B : G.EquipartiteSubgraph p q} {u₁ u₂ : V} {c₁ c₂ : Finset V},
      c₁ ∈ A.classes → A.verts \ B.verts = {u₁} → u₂ ∈ B.verts \ A.verts →
      A.verts \ c₁ = B.verts \ c₂ → c₁.erase u₁ ⊆ c₂.erase u₂ :=
    fun {A B u₁ u₂ c₁ c₂} hc₁ hu₁e hu₂m hSe x hx ↦ by
      have ⟨hxne, hxc₁⟩ := Finset.mem_erase.mp hx
      have hxA := EquipartiteSubgraph.mem_verts_of_mem hc₁ hxc₁
      have hxB : x ∈ B.verts := by_contra fun hnot ↦
        hxne (Finset.mem_singleton.mp (hu₁e ▸ Finset.mem_sdiff.mpr ⟨hxA, hnot⟩))
      have hxc₂ : x ∈ c₂ := by_contra fun hnot ↦
        (Finset.mem_sdiff.mp (hSe.symm ▸ Finset.mem_sdiff.mpr ⟨hxB, hnot⟩)).2 hxc₁
      exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_sdiff.mp hu₂m).2 (h ▸ hxA), hxc₂⟩
  have hcerase : c₁.erase u₁ = c₂.erase u₂ :=
    Finset.Subset.antisymm (hcerase_sub hc₁ hu₁eq hu₂mem hS) (hcerase_sub hc₂ hu₂eq hu₁mem hS.symm)
  refine ⟨u₁, u₂, c₁, c₂, hu₁eq, hu₂eq, hc₁eq, hc₂eq, hc₁, hc₂, hu₁c, hu₂c, hcerase, hS, ?_, ?_⟩
  · exact edges_sdiff_of_one_class_diff hc₁ hc₂ hu₁c (Finset.mem_sdiff.mp hu₁mem).2
      herase₁ herase₂ (hcerase.subset.trans (Finset.erase_subset u₂ c₂))
  · rw [hS]
    exact edges_sdiff_of_one_class_diff hc₂ hc₁ hu₂c (Finset.mem_sdiff.mp hu₂mem).2
      (by rw [herase₂, Finset.inter_comm]) (by rw [herase₁, Finset.inter_comm])
      (hcerase.symm.subset.trans (Finset.erase_subset u₁ c₁))

/-- For `3 ≤ p` and `3 ≤ q` in an `((p - 1) * q)`-bounded graph, any two distinct `K^p_q`
subgraphs sharing a vertex differ by exactly one vertex and one color class
(`H₁ ∩ H₂ = I_{q-1} × K^{p-1}_q`). -/
theorem partite_overlap_ge_three [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hb : IsBoundedGraph G ((p - 1) * q))
    {H₁ H₂ : G.EquipartiteSubgraph p q} (hne : H₁ ≠ H₂)
    (hinter : (H₁.verts ∩ H₂.verts).Nonempty) :
    (H₁.verts \ H₂.verts).card = 1 ∧ (H₂.verts \ H₁.verts).card = 1 ∧
      (H₁.classes ∩ H₂.classes).card = p - 1 ∧
      ∃ u₁ u₂ : V, ∃ c₁ c₂ : Finset V,
        H₁.verts \ H₂.verts = {u₁} ∧ H₂.verts \ H₁.verts = {u₂} ∧
        H₁.classes \ H₂.classes = {c₁} ∧ H₂.classes \ H₁.classes = {c₂} ∧
        c₁ ∈ H₁.classes ∧ c₂ ∈ H₂.classes ∧ u₁ ∈ c₁ ∧ u₂ ∈ c₂ ∧
        c₁.erase u₁ = c₂.erase u₂ ∧ H₁.verts \ c₁ = H₂.verts \ c₂ ∧
        H₁.edges \ H₂.edges = (H₁.verts \ c₁).image (fun z ↦ s(u₁, z)) ∧
        H₂.edges \ H₁.edges = (H₁.verts \ c₁).image (fun z ↦ s(u₂, z)) := by
  have hvle := partite_card_sdiff_le_one hp hb hinter
  have hvpos : 0 < (H₁.verts \ H₂.verts).card := by
    by_contra hzero
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp (by omega : (H₁.verts \ H₂.verts).card = 0))
    have hcsub : H₁.classes ⊆ H₂.classes := fun c hc ↦ partite_class_subset_same_class hq hb hc
      (fun x hx ↦ hsub (EquipartiteSubgraph.mem_verts_of_mem hc hx))
    exact hne (EquipartiteSubgraph.ext
      (Finset.eq_of_subset_of_card_le hcsub (by rw [H₁.card_classes, H₂.card_classes])))
  have hv1 : (H₁.verts \ H₂.verts).card = 1 := by omega
  have hv2 : (H₂.verts \ H₁.verts).card = 1 :=
    (card_sdiff_eq_of_card_eq (H₁.card_verts.trans H₂.card_verts.symm)).symm.trans hv1
  obtain ⟨u₁, hu₁eq⟩ := Finset.card_eq_one.mp hv1
  have hu₁mem : u₁ ∈ H₁.verts \ H₂.verts := hu₁eq ▸ Finset.mem_singleton_self u₁
  obtain ⟨c₁, hc₁, hu₁c⟩ := EquipartiteSubgraph.mem_verts.mp (Finset.mem_sdiff.mp hu₁mem).1
  have hinter_eq : H₁.classes ∩ H₂.classes = H₁.classes.erase c₁ := by
    ext c; simp only [Finset.mem_inter, Finset.mem_erase]
    refine ⟨fun ⟨hcH₁, hcH₂⟩ ↦ ⟨fun h ↦ (Finset.mem_sdiff.mp hu₁mem).2
      (EquipartiteSubgraph.mem_verts_of_mem (h ▸ hcH₂) hu₁c), hcH₁⟩,
      fun ⟨hcne, hcH₁⟩ ↦ ⟨hcH₁, partite_class_subset_same_class hq hb hcH₁ fun x hx ↦
        by_contra fun hnot ↦ hcne (H₁.eq_of_mem_classes hcH₁ hc₁ hx
          ((Finset.mem_singleton.mp (hu₁eq ▸ Finset.mem_sdiff.mpr
            ⟨EquipartiteSubgraph.mem_verts_of_mem hcH₁ hx, hnot⟩)) ▸ hu₁c))⟩⟩
  have hc_card : (H₁.classes ∩ H₂.classes).card = p - 1 := by
    rw [hinter_eq, Finset.card_erase_of_mem hc₁, H₁.card_classes]
  exact ⟨hv1, hv2, hc_card, partite_overlap_one_class_diff hv1 hc_card⟩

end GeneralOverlap

/-! ### 2. Problematic and Unproblematic $K^p_q$ Subgraphs -/

section Problematic

variable {V : Type*}

/-- A `K^p_q` subgraph `H` of `G` is unproblematic with respect to edge weights `w` if there
exists another `K^p_q` subgraph `H' ≠ H` sharing a vertex with `H` such that
`H.weight w ≤ H'.weight w`. -/
def IsUnproblematicPartite (G : SimpleGraph V) [DecidableEq V] {p q : ℕ} (w : Sym2 V → ℝ)
    (H : G.EquipartiteSubgraph p q) : Prop :=
  ∃ H' : G.EquipartiteSubgraph p q, H' ≠ H ∧ (H.verts ∩ H'.verts).Nonempty ∧
    H.weight w ≤ H'.weight w

/-- Definitional unfolding of `IsUnproblematicPartite`. -/
theorem isUnproblematicPartite_def (G : SimpleGraph V) [DecidableEq V] {p q : ℕ} (w : Sym2 V → ℝ)
    (H : G.EquipartiteSubgraph p q) :
    IsUnproblematicPartite G w H =
      (∃ H' : G.EquipartiteSubgraph p q, H' ≠ H ∧ (H.verts ∩ H'.verts).Nonempty ∧
        H.weight w ≤ H'.weight w) := rfl

/-- Characterization of `IsUnproblematicPartite`. -/
@[simp, grind =]
theorem isUnproblematicPartite_iff (G : SimpleGraph V) [DecidableEq V] {p q : ℕ} (w : Sym2 V → ℝ)
    (H : G.EquipartiteSubgraph p q) :
    IsUnproblematicPartite G w H ↔
      ∃ H' : G.EquipartiteSubgraph p q, H' ≠ H ∧ (H.verts ∩ H'.verts).Nonempty ∧
        H.weight w ≤ H'.weight w := Iff.rfl

/-- A `K^p_q` subgraph `H` of `G` is problematic with respect to `w` if it is not unproblematic. -/
def IsProblematicPartite (G : SimpleGraph V) [DecidableEq V] {p q : ℕ} (w : Sym2 V → ℝ)
    (H : G.EquipartiteSubgraph p q) : Prop :=
  ¬ IsUnproblematicPartite G w H

/-- Definitional unfolding of `IsProblematicPartite`. -/
theorem isProblematicPartite_def (G : SimpleGraph V) [DecidableEq V] {p q : ℕ} (w : Sym2 V → ℝ)
    (H : G.EquipartiteSubgraph p q) :
    IsProblematicPartite G w H = ¬ IsUnproblematicPartite G w H := rfl

/-- Characterization of `IsProblematicPartite`. -/
@[simp, grind =]
theorem isProblematicPartite_iff (G : SimpleGraph V) [DecidableEq V] {p q : ℕ} (w : Sym2 V → ℝ)
    (H : G.EquipartiteSubgraph p q) :
    IsProblematicPartite G w H ↔ ¬ IsUnproblematicPartite G w H := Iff.rfl

/-- Any two distinct problematic `K^p_q` subgraphs of `G` are vertex-disjoint. -/
theorem partite_disjoint_problematic {G : SimpleGraph V} [DecidableEq V] {p q : ℕ}
    {w : Sym2 V → ℝ} {H₁ H₂ : G.EquipartiteSubgraph p q} (hne : H₁ ≠ H₂)
    (h₁ : IsProblematicPartite G w H₁) (h₂ : IsProblematicPartite G w H₂) :
    Disjoint H₁.verts H₂.verts := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne_inter
  have hinter := Finset.nonempty_iff_ne_empty.mpr hne_inter
  rcases le_total (H₁.weight w) (H₂.weight w) with hle | hle
  · exact (isProblematicPartite_iff G w H₁).mp h₁
      ((isUnproblematicPartite_iff G w H₁).mpr ⟨H₂, hne.symm, hinter, hle⟩)
  · exact (isProblematicPartite_iff G w H₂).mp h₂ ((isUnproblematicPartite_iff G w H₂).mpr
      ⟨H₁, hne, Finset.inter_comm H₁.verts H₂.verts ▸ hinter, hle⟩)

end Problematic

/-! ### 5. Covering Unproblematic $K^p_q$ Subgraphs -/

section UnproblematicCovering

variable {V : Type*} {G : SimpleGraph V} {p q : ℕ}

/-- Single-step unproblematic covering lemma for `K^p_q` (`3 ≤ p`, `2 ≤ q`): if a co-`((p-1)*q)`-
matching `M` leaves `H` uncovered and `H` overlaps another `K^p_q` `H'` of weight at least
`H.weight w` in `I_{q-1} × K^{p-1}_q`, then swapping one edge `s(u', z) ∈ M` for `s(u, z) ∈ H.edges`
yields a co-`((p-1)*q)`-matching `N` of weight at most `M`'s that covers `H` and preserves coverage
of every `K^p_q` already covered by `M`. -/
theorem partite_removing_of_one_class_diff [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hp : 3 ≤ p) (hq : 2 ≤ q) (hb : IsBoundedGraph G ((p - 1) * q)) (w : Sym2 V → ℝ)
    {M : Finset (Sym2 V)} (hM : G.IsCoTMatching ((p - 1) * q) M)
    {H H' : G.EquipartiteSubgraph p q} (huncov : ¬ (H.edges ∩ M).Nonempty)
    (hwt : H.weight w ≤ H'.weight w)
    (hv : (H.verts \ H'.verts).card = 1) (hc : (H.classes ∩ H'.classes).card = p - 1) :
    ∃ N : Finset (Sym2 V),
      G.IsCoTMatching ((p - 1) * q) N ∧
      SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M ∧
      (H.edges ∩ N).Nonempty ∧
      ∀ H'' : G.EquipartiteSubgraph p q, (H''.edges ∩ M).Nonempty → (H''.edges ∩ N).Nonempty := by
  have ht_ge : 4 ≤ (p - 1) * q :=
    calc 4 = 2 * 2 := rfl
      _ ≤ (p - 1) * q := Nat.mul_le_mul (by omega) hq
  have hdisj : Disjoint H.edges M :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp huncov)
  obtain ⟨u, u', c, c', _, hu'_eq, _, _, hcH, hcH', huc, hu'c', _, hS_eq, hEdH, hEdH'⟩ :=
    partite_overlap_one_class_diff hv hc
  set S := H.verts \ c
  have hScard : S.card = (p - 1) * q := card_sdiff_class hcH
  have hu'_notH : u' ∉ H.verts := (Finset.mem_sdiff.mp (hu'_eq ▸ Finset.mem_singleton_self u')).2
  have hu_notS : u ∉ S := fun h ↦ (Finset.mem_sdiff.mp h).2 huc
  have hu'_notS : u' ∉ S := fun h ↦ hu'_notH (Finset.mem_sdiff.mp h).1
  have hM_iff := (SimpleGraph.isCoTMatching_iff_of_degree_le G
    ((isBoundedGraph_iff G ((p - 1) * q)).mp hb) M).mp hM
  have hsu'_mem_H' : ∀ z ∈ S, s(u', z) ∈ H'.edges := fun z hz ↦
    (Finset.mem_sdiff.mp (hEdH' ▸ Finset.mem_image_of_mem (fun z ↦ s(u', z)) hz)).1
  have hsu_mem_H : ∀ z ∈ S, s(u, z) ∈ H.edges := fun z hz ↦
    (Finset.mem_sdiff.mp (hEdH ▸ Finset.mem_image_of_mem (fun z ↦ s(u, z)) hz)).1
  have hsu'_mem_M : ∀ z ∈ S, s(u', z) ∈ M := fun z hz ↦ by
    have hnot_filt : s(u', z) ∉ H.edges.filter fun e ↦ z ∈ e := fun h ↦
      hu'_notH (H.mem_verts_of_mem_edges (Finset.mem_filter.mp h).1 (Sym2.mem_mk_left u' z))
    have hsubG : insert s(u', z) (H.edges.filter fun e ↦ z ∈ e) ⊆
        G.edgeFinset.filter fun e ↦ z ∈ e := fun e he ↦
      (Finset.mem_insert.mp he).elim
        (fun h ↦ h ▸ Finset.mem_filter.mpr
          ⟨H'.edges_subset_edgeFinset (hsu'_mem_H' z hz), Sym2.mem_mk_right u' z⟩)
        (fun h ↦ let ⟨heH, hze⟩ := Finset.mem_filter.mp h
          Finset.mem_filter.mpr ⟨H.edges_subset_edgeFinset heH, hze⟩)
    have hcard_lhs : (insert s(u', z) (H.edges.filter fun e ↦ z ∈ e)).card = (p - 1) * q + 1 := by
      rw [Finset.card_insert_of_notMem hnot_filt, H.degree_in_edges (Finset.mem_sdiff.mp hz).1]
    have hdeg_le : (G.edgeFinset.filter fun e ↦ z ∈ e).card ≤ (p - 1) * q + 1 := by
      rw [← SimpleGraph.edgeDegree_def, SimpleGraph.edgeDegree_edgeFinset]
      exact (isBoundedGraph_iff G ((p - 1) * q)).mp hb z
    have hfilt_eq : G.edgeFinset.filter (fun e ↦ z ∈ e) =
        insert s(u', z) (H.edges.filter fun e ↦ z ∈ e) :=
      (Finset.eq_of_subset_of_card_le hsubG (by omega)).symm
    have hdeg_eq : G.degree z = (p - 1) * q + 1 := by
      rw [← SimpleGraph.edgeDegree_edgeFinset, SimpleGraph.edgeDegree_def, hfilt_eq, hcard_lhs]
    obtain ⟨e, heM, hze⟩ := edgeDegree_pos_iff.mp
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (hM_iff.2 z hdeg_eq))
    have heG : e ∈ G.edgeFinset.filter fun e ↦ z ∈ e := Finset.mem_filter.mpr ⟨hM_iff.1 heM, hze⟩
    rw [hfilt_eq, Finset.mem_insert, Finset.mem_filter] at heG
    rcases heG with rfl | ⟨heH, _⟩
    · exact heM
    · exact absurd heM (Finset.disjoint_left.mp hdisj heH)
  have hinj : ∀ {a : V}, a ∉ S → Set.InjOn (fun z ↦ s(a, z)) S := fun ha x _ y hy heq ↦
    (Sym2.eq_iff.mp heq).elim (fun h ↦ h.2) (fun h ↦ absurd (h.1 ▸ (Finset.mem_coe.mp hy)) ha)
  have hsum_le : ∑ z ∈ S, w s(u, z) ≤ ∑ z ∈ S, w s(u', z) := by
    have hsplit : ∀ (E₁ E₂ : Finset (Sym2 V)),
        ∑ e ∈ E₁, w e = (∑ e ∈ E₁ \ E₂, w e) + ∑ e ∈ E₁ ∩ E₂, w e := fun E₁ E₂ ↦ by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter E₁ E₂), Finset.sdiff_union_inter]
    have h1 := hsplit H.edges H'.edges; have h2 := hsplit H'.edges H.edges
    rw [Finset.inter_comm H'.edges H.edges] at h2
    rw [EquipartiteSubgraph.weight_def, EquipartiteSubgraph.weight_def] at hwt
    rw [hEdH, Finset.sum_image (hinj hu_notS)] at h1
    rw [hEdH', Finset.sum_image (hinj hu'_notS)] at h2; linarith
  obtain ⟨z, hzS, hwz⟩ : ∃ z ∈ S, w s(u, z) ≤ w s(u', z) := by
    by_contra hlt; push Not at hlt
    have := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun z hz ↦ hlt z hz
    linarith
  let N : Finset (Sym2 V) := insert s(u, z) (M.erase s(u', z))
  have hsu'_M : s(u', z) ∈ M := hsu'_mem_M z hzS
  have hsu_notEr : s(u, z) ∉ M.erase s(u', z) := fun h ↦
    Finset.disjoint_left.mp hdisj (hsu_mem_H z hzS) (Finset.mem_of_mem_erase h)
  have h4u' : 4 ≤ SimpleGraph.edgeDegree M u' := by
    have hsub : S.image (fun y ↦ s(u', y)) ⊆ M.filter fun e ↦ u' ∈ e := fun e he ↦ by
      obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨hsu'_mem_M y hyS, Sym2.mem_mk_left u' y⟩
    have hle : (p - 1) * q ≤ SimpleGraph.edgeDegree M u' := by
      rw [SimpleGraph.edgeDegree_def, ← hScard, ← Finset.card_image_of_injOn (hinj hu'_notS)]
      exact Finset.card_le_card hsub
    exact ht_ge.trans hle
  have hNco : G.IsCoTMatching ((p - 1) * q) N := by
    rw [SimpleGraph.isCoTMatching_iff_of_degree_le G ((isBoundedGraph_iff G ((p - 1) * q)).mp hb)]
    refine ⟨fun e he ↦ (Finset.mem_insert.mp he).elim
      (fun h ↦ h ▸ H.edges_subset_edgeFinset (hsu_mem_H z hzS))
      (fun h ↦ hM_iff.1 (Finset.mem_of_mem_erase h)), fun v hvdeg ↦ ?_⟩
    by_cases hvz : v = z
    · subst hvz
      exact edgeDegree_pos_iff.mpr ⟨s(u, v), Finset.mem_insert_self _ _, Sym2.mem_mk_right u v⟩
    · have hmono : SimpleGraph.edgeDegree (M.erase s(u', z)) v ≤ SimpleGraph.edgeDegree N v :=
        edgeDegree_mono (Finset.subset_insert _ _) v
      have her := edgeDegree_erase_of_mem hsu'_M v
      by_cases hvu' : v = u'
      · subst hvu'; simp only [Sym2.mem_mk_left, ↓reduceIte] at her; omega
      · have hvnot : v ∉ s(u', z) := by
          rw [Sym2.mem_iff]; rintro (rfl | rfl) <;> [exact hvu' rfl; exact hvz rfl]
        simp only [hvnot, ↓reduceIte, Nat.sub_zero] at her
        have := hM_iff.2 v hvdeg; omega
  have hNwt : SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M := by
    rw [edgeSetWeight_insert_of_notMem w hsu_notEr, edgeSetWeight_erase_of_mem w hsu'_M]; linarith
  refine ⟨N, hNco, hNwt,
    ⟨s(u, z), Finset.mem_inter.mpr ⟨hsu_mem_H z hzS, Finset.mem_insert_self _ _⟩⟩,
    fun H'' ⟨e, he⟩ ↦ ?_⟩
  have ⟨heH'', heM⟩ := Finset.mem_inter.mp he
  by_cases heq : e = s(u', z)
  · subst heq
    obtain ⟨d'', hd'', hu'd''⟩ := EquipartiteSubgraph.mem_verts.mp
      (EquipartiteSubgraph.mem_verts_of_mem_edges heH'' (Sym2.mem_mk_left u' z))
    have hdiff1 : (S \ (H''.verts \ d'')).card ≤ 1 := by
      have := card_sdiff_class_sdiff_class_le_one hb hcH' hd'' hu'c' hu'd''
      rwa [← hS_eq] at this
    have hinter_card : 3 ≤ (S ∩ (H''.verts \ d'')).card := by
      have := Finset.card_sdiff_add_card_inter S (H''.verts \ d''); omega
    obtain ⟨z', hz'er⟩ := Finset.card_pos.mp
      (by have : (S ∩ (H''.verts \ d'')).card - 1 ≤ ((S ∩ (H''.verts \ d'')).erase z).card :=
            Finset.pred_card_le_card_erase
          omega : 0 < ((S ∩ (H''.verts \ d'')).erase z).card)
    have ⟨hz'ne, hz'in⟩ := Finset.mem_erase.mp hz'er
    have ⟨hz'S, hz'B⟩ := Finset.mem_inter.mp hz'in
    obtain ⟨d''', hd''', hz'd'''⟩ := EquipartiteSubgraph.mem_verts.mp (Finset.mem_sdiff.mp hz'B).1
    exact ⟨s(u', z'), Finset.mem_inter.mpr ⟨EquipartiteSubgraph.mk_mem_edges.mpr
      ⟨d'', hd'', d''', hd''', fun h ↦ (Finset.mem_sdiff.mp hz'B).2 (h ▸ hz'd'''), hu'd'', hz'd'''⟩,
      Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun h ↦ hz'ne (hinj hu'_notS hz'S hzS h), hsu'_mem_M z' hz'S⟩)⟩⟩
  · exact ⟨e, Finset.mem_inter.mpr ⟨heH'', Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨heq, heM⟩)⟩⟩

/-- Single-step unproblematic covering lemma for `q ≥ 3`: any co-`((p-1)*q)`-matching leaving an
unproblematic `K^p_q` `H` uncovered can be modified without increasing weight to cover `H` and
preserve all previously covered `K^p_q` subgraphs. -/
theorem partite_removing_unproblematic [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hb : IsBoundedGraph G ((p - 1) * q)) (w : Sym2 V → ℝ)
    {M : Finset (Sym2 V)} (hM : G.IsCoTMatching ((p - 1) * q) M)
    {H : G.EquipartiteSubgraph p q} (huncov : ¬ (H.edges ∩ M).Nonempty)
    (hunp : IsUnproblematicPartite G w H) :
    ∃ N : Finset (Sym2 V),
      G.IsCoTMatching ((p - 1) * q) N ∧
      SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M ∧
      (H.edges ∩ N).Nonempty ∧
      ∀ H'' : G.EquipartiteSubgraph p q, (H''.edges ∩ M).Nonempty → (H''.edges ∩ N).Nonempty := by
  obtain ⟨H', hne, hinter, hwt⟩ := (isUnproblematicPartite_iff G w H).mp hunp
  obtain ⟨hv1, _, hc1, _⟩ := partite_overlap_ge_three hp hq hb hne.symm hinter
  exact partite_removing_of_one_class_diff hp (by omega) hb w hM huncov hwt hv1 hc1

/-- Iterated covering lemma: if every uncovered `K^p_q` failing `P` can be covered in one
weight-nonincreasing step preserving already-covered `K^p_q` subgraphs, then any co-`t`-matching
covering all `H` satisfying `P H` extends to a `K^p_q`-covering co-`t`-matching without
increasing weight. -/
theorem partite_extend_to_covering_of_step [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {t : ℕ}
    (w : Sym2 V → ℝ) (P : G.EquipartiteSubgraph p q → Prop)
    (hstep : ∀ M : Finset (Sym2 V), G.IsCoTMatching t M →
      ∀ H : G.EquipartiteSubgraph p q, ¬ (H.edges ∩ M).Nonempty → ¬ P H →
      ∃ N : Finset (Sym2 V), G.IsCoTMatching t N ∧
        SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M ∧
        (H.edges ∩ N).Nonempty ∧
        ∀ H'' : G.EquipartiteSubgraph p q, (H''.edges ∩ M).Nonempty → (H''.edges ∩ N).Nonempty) :
    ∀ n : ℕ, ∀ M : Finset (Sym2 V), G.IsCoTMatching t M →
      (∀ H : G.EquipartiteSubgraph p q, P H → (H.edges ∩ M).Nonempty) →
      (Finset.univ.filter fun H : G.EquipartiteSubgraph p q ↦ ¬ (H.edges ∩ M).Nonempty).card ≤ n →
      ∃ N : Finset (Sym2 V), G.IsPartiteCoveringCoTMatching p q t N ∧
        SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M := by
  intro n
  induction n with
  | zero =>
    intro M hM _ hcard
    refine ⟨M, (SimpleGraph.isPartiteCoveringCoTMatching_iff G p q t M).mpr ⟨hM, fun H ↦ ?_⟩,
      le_rfl⟩
    by_contra hnot
    have hpos : 0 < (Finset.univ.filter fun H : G.EquipartiteSubgraph p q ↦
        ¬ (H.edges ∩ M).Nonempty).card := Finset.card_pos.mpr ⟨H, Finset.mem_filter.mpr
      ⟨Finset.mem_univ H, fun ⟨e, he⟩ ↦ hnot ⟨e, Finset.mem_inter.mp he⟩⟩⟩
    omega
  | succ n ih =>
    intro M hM hcovP hcard
    by_cases hall : ∀ H : G.EquipartiteSubgraph p q, (H.edges ∩ M).Nonempty
    · exact ⟨M, (SimpleGraph.isPartiteCoveringCoTMatching_iff G p q t M).mpr
        ⟨hM, fun H ↦ let ⟨e, he⟩ := hall H; ⟨e, Finset.mem_inter.mp he⟩⟩, le_rfl⟩
    · push Not at hall
      obtain ⟨H, hHemp⟩ := hall
      have hHuncov : ¬ (H.edges ∩ M).Nonempty := Finset.not_nonempty_iff_eq_empty.mpr hHemp
      obtain ⟨M₁, hM₁, hwt₁, hcovH, hpres⟩ :=
        hstep M hM H hHuncov (fun hP ↦ hHuncov (hcovP H hP))
      let uncov (M' : Finset (Sym2 V)) : Finset (G.EquipartiteSubgraph p q) :=
        Finset.univ.filter fun H' ↦ ¬ (H'.edges ∩ M').Nonempty
      have hsub : uncov M₁ ⊆ uncov M := fun H' hH' ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ H', fun h ↦ (Finset.mem_filter.mp hH').2 (hpres H' h)⟩
      have hlt : (uncov M₁).card < (uncov M).card :=
        Finset.card_lt_card <| (Finset.ssubset_iff_of_subset hsub).mpr
          ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ H, hHuncov⟩,
            fun h ↦ (Finset.mem_filter.mp h).2 hcovH⟩
      obtain ⟨N, hN, hwt₂⟩ :=
        ih M₁ hM₁ (fun H' hP ↦ hpres H' (hcovP H' hP)) (Nat.le_of_lt_succ (hlt.trans_le hcard))
      exact ⟨N, hN, hwt₂.trans hwt₁⟩

/-- For `3 ≤ p` and `3 ≤ q`, any co-`((p-1)*q)`-matching covering every problematic `K^p_q`
extends to a `K^p_q`-covering co-`((p-1)*q)`-matching of weight at most `edgeSetWeight w M`. -/
theorem partite_extend_to_covering [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hb : IsBoundedGraph G ((p - 1) * q)) (w : Sym2 V → ℝ)
    {M : Finset (Sym2 V)} (hM : G.IsCoTMatching ((p - 1) * q) M)
    (hprob : ∀ H : G.EquipartiteSubgraph p q,
      IsProblematicPartite G w H → (H.edges ∩ M).Nonempty) :
    ∃ N : Finset (Sym2 V),
      G.IsPartiteCoveringCoTMatching p q ((p - 1) * q) N ∧
      SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M :=
  partite_extend_to_covering_of_step w (IsProblematicPartite G w)
    (fun _ hM' H huncov hnotP ↦
      partite_removing_unproblematic hp hq hb w hM' huncov
        (not_not.mp ((isProblematicPartite_iff G w H).not.mp hnotP)))
    _ M hM hprob le_rfl

end UnproblematicCovering

end Papers.arxiv_2405_00429
