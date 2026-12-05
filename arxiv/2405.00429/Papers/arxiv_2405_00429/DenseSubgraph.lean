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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2405_00429.PartiteOverlap

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE

/-!
# Overlap Classification and Dense Subgraphs for $K^p_2$ ($q = 2$)

This module formalizes the $q = 2$ overlap classification, dense subgraphs and their cores,
complete characterization of $K^p_2$ subgraphs inside a dense set, extension of vertex-induced
potentials to dense subgraphs, the three-way dense edge-covering equivalence, and unproblematic
covering outside dense sets from Subsection 5.2 of Paluch and Wasylkiewicz (`arXiv:2405.00429v1`).

## Main declarations

- `Papers.arxiv_2405_00429.partite_two_overlap`,
  `Papers.arxiv_2405_00429.IsDenseSet`, `Papers.arxiv_2405_00429.denseCore`,
  `Papers.arxiv_2405_00429.adj_of_mem_denseCore`,
  `Papers.arxiv_2405_00429.denseCore_isClique`,
  `Papers.arxiv_2405_00429.mem_denseCore_iff_class_adj`,
  `Papers.arxiv_2405_00429.denseCore_eq_biUnion_adj_classes`,
  `Papers.arxiv_2405_00429.denseCore_even_and_four_le`,
  `Papers.arxiv_2405_00429.dense_verts_eq_of_inter_nonempty`,
  `Papers.arxiv_2405_00429.dense_disjoint_of_ne`.
- `Papers.arxiv_2405_00429.all_kpt_in_dense_subgraph`,
  `Papers.arxiv_2405_00429.mem_edges_exists_kpt_in_dense`,
  `Papers.arxiv_2405_00429.partite_dense_potential_eq`,
  `Papers.arxiv_2405_00429.partite_dense_potential`,
  `Papers.arxiv_2405_00429.partite_dense_isVertexInducedOn`,
  `Papers.arxiv_2405_00429.dense_weight_eq`,
  `Papers.arxiv_2405_00429.isUnproblematicPartite_of_dense`,
  `Papers.arxiv_2405_00429.dense_disjoint_problematic`,
  `Papers.arxiv_2405_00429.IsPerfectMatchingOn`,
  `Papers.arxiv_2405_00429.partite2_edges_tfae`.
- `Papers.arxiv_2405_00429.partite_two_removing_unproblematic`,
  `Papers.arxiv_2405_00429.partite_two_extend_to_covering`.

## Source correspondence

`partite.tex` (`arXiv:2405.00429v1`, Subsection 5.2):
- `lem:partite-2-description`, `def:partite-dense`, `lem:partite-core`, `lem:dense-disjoint`,
  `obs:all-kpt-in-dense-subgraph`, `lem:partite-dense-potential`, `lem:partite2-edges`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_00429

open SimpleGraph PaperLib.SimpleGraph Finset

section PrivateHelpers

variable {α : Type*}

private lemma not_mem_three_of_card_two {s : Finset α} {a b c : α} (hc : s.card = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∈ s) (hb : b ∈ s) (hc' : c ∈ s) : False := by
  classical
  have hsub : ({a, b, c} : Finset α) ⊆ s := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  have := Finset.card_le_card hsub; omega

variable [DecidableEq α]

private lemma card_sdiff_eq_of_card_eq {s₁ s₂ : Finset α} (h : s₁.card = s₂.card) :
    (s₁ \ s₂).card = (s₂ \ s₁).card := by
  have h1 := Finset.card_sdiff_add_card_inter s₁ s₂
  have h2 := Finset.card_sdiff_add_card_inter s₂ s₁
  rw [Finset.inter_comm] at h2; omega

private lemma eq_pair_of_card_two {s : Finset α} {a b : α} (hc : s.card = 2)
    (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) : s = {a, b} := by
  refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hc, Finset.card_pair hab])).symm
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

private lemma exists_other_of_card_two {s : Finset α} {a : α} (hc : s.card = 2) (ha : a ∈ s) :
    ∃ b ∈ s, b ≠ a ∧ s = {a, b} := by
  obtain ⟨b, hbeq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem ha, hc])
  have ⟨hba, hbs⟩ := Finset.mem_erase.mp (hbeq ▸ Finset.mem_singleton_self b)
  exact ⟨b, hbs, hba, eq_pair_of_card_two hc hba.symm ha hbs⟩

private lemma card_biUnion_of_card_two {F : Finset (Finset α)}
    (hpd : (F : Set (Finset α)).PairwiseDisjoint id) (h2 : ∀ c ∈ F, c.card = 2) :
    (F.biUnion id).card = F.card * 2 := by
  rw [Finset.card_biUnion hpd]
  have hsum : ∑ c ∈ F, (id c).card = ∑ _c ∈ F, 2 := Finset.sum_congr rfl fun c hc ↦ h2 c hc
  rw [hsum, Finset.sum_const, smul_eq_mul]

end PrivateHelpers

private lemma sdiff_class_subset_neighborFinset {V : Type*} {G : SimpleGraph V} {p q : ℕ}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {H : G.EquipartiteSubgraph p q}
    {c : Finset V} (hc : c ∈ H.classes) {v : V} (hv : v ∈ c) :
    H.verts \ c ⊆ G.neighborFinset v := fun x hx ↦ by
  rw [Finset.mem_sdiff] at hx
  obtain ⟨c', hc', hxc'⟩ := EquipartiteSubgraph.mem_verts.mp hx.1
  exact (G.mem_neighborFinset v x).mpr
    (H.adj_of_ne c hc c' hc' (fun h ↦ hx.2 (h ▸ hxc')) v hv x hxc')

/-! ### 3. Overlap Classification and Dense Subgraphs for $q = 2$ -/

section DenseSubgraphs

variable {V : Type*} {G : SimpleGraph V} {p : ℕ}

/-- For `3 ≤ p` in a `(2 * p - 2)`-bounded graph, two distinct overlapping `K^p_2` subgraphs
either differ in one vertex and one color class (`H₁ ∩ H₂ = I_1 × K^{p-1}_2`), or share the exact
same vertex set with at least two color classes of `H₁` inducing edges in `G`. -/
theorem partite_two_overlap [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2)) {H₁ H₂ : G.EquipartiteSubgraph p 2}
    (hne : H₁ ≠ H₂) (hinter : (H₁.verts ∩ H₂.verts).Nonempty) :
    ((H₁.verts \ H₂.verts).card = 1 ∧ (H₂.verts \ H₁.verts).card = 1 ∧
        (H₁.classes ∩ H₂.classes).card = p - 1) ∨
      (H₁.verts = H₂.verts ∧
        ∃ c₁ ∈ H₁.classes, ∃ c₂ ∈ H₁.classes, c₁ ≠ c₂ ∧
          (∃ u ∈ c₁, ∃ v ∈ c₁, G.Adj u v) ∧ (∃ u ∈ c₂, ∃ v ∈ c₂, G.Adj u v)) := by
  by_cases hveq : H₁.verts = H₂.verts
  · right
    refine ⟨hveq, ?_⟩
    have hc_not_sub : ¬ H₁.classes ⊆ H₂.classes := fun hsub ↦ hne (EquipartiteSubgraph.ext
      (Finset.eq_of_subset_of_card_le hsub (by rw [H₁.card_classes, H₂.card_classes])))
    obtain ⟨c₁, hc₁, hc₁not⟩ := Finset.not_subset.mp hc_not_sub
    obtain ⟨v₁, v₂, hv12, rfl⟩ := Finset.card_eq_two.mp (H₁.card_mem c₁ hc₁)
    have hv₁m : v₁ ∈ ({v₁, v₂} : Finset V) := by simp
    have hv₂m : v₂ ∈ ({v₁, v₂} : Finset V) := by simp
    obtain ⟨d₁, hd₁, hv₁d⟩ := EquipartiteSubgraph.mem_verts.mp
      (hveq ▸ EquipartiteSubgraph.mem_verts_of_mem hc₁ hv₁m)
    obtain ⟨d₂, hd₂, hv₂d⟩ := EquipartiteSubgraph.mem_verts.mp
      (hveq ▸ EquipartiteSubgraph.mem_verts_of_mem hc₁ hv₂m)
    have hd12 : d₁ ≠ d₂ := by
      rintro rfl
      exact hc₁not ((eq_pair_of_card_two (H₂.card_mem d₁ hd₁) hv12 hv₁d hv₂d).symm ▸ hd₁)
    obtain ⟨u, hud₁, huv₁, hd₁eq⟩ := exists_other_of_card_two (H₂.card_mem d₁ hd₁) hv₁d
    have huv₂ : u ≠ v₂ := fun h ↦
      Finset.disjoint_left.mp (H₂.pairwiseDisjoint hd₁ hd₂ hd12) hud₁ (h ▸ hv₂d)
    obtain ⟨c₂, hc₂, huc₂⟩ := EquipartiteSubgraph.mem_verts.mp
      (hveq.symm ▸ EquipartiteSubgraph.mem_verts_of_mem hd₁ hud₁)
    have hc12 : ({v₁, v₂} : Finset V) ≠ c₂ := fun h ↦ by
      rw [← h, Finset.mem_insert, Finset.mem_singleton] at huc₂
      rcases huc₂ with rfl | rfl <;> [exact huv₁ rfl; exact huv₂ rfl]
    obtain ⟨u', hu'c₂, hu'ne, _⟩ := exists_other_of_card_two (H₁.card_mem c₂ hc₂) huc₂
    obtain ⟨d', hd', hu'd'⟩ := EquipartiteSubgraph.mem_verts.mp
      (hveq ▸ EquipartiteSubgraph.mem_verts_of_mem hc₂ hu'c₂)
    have hd₁d' : d₁ ≠ d' := by
      rintro rfl; rw [hd₁eq, Finset.mem_insert, Finset.mem_singleton] at hu'd'
      rcases hu'd' with rfl | rfl
      · exact Finset.disjoint_left.mp (H₁.pairwiseDisjoint hc₁ hc₂ hc12) hv₁m hu'c₂
      · exact hu'ne rfl
    exact ⟨{v₁, v₂}, hc₁, c₂, hc₂, hc12,
      ⟨v₁, hv₁m, v₂, hv₂m, H₂.adj_of_ne d₁ hd₁ d₂ hd₂ hd12 v₁ hv₁d v₂ hv₂d⟩,
      ⟨u, huc₂, u', hu'c₂, H₂.adj_of_ne d₁ hd₁ d' hd' hd₁d' u hud₁ u' hu'd'⟩⟩
  · left
    have hb' : IsBoundedGraph G ((p - 1) * 2) := by rwa [show (p - 1) * 2 = 2 * p - 2 by omega]
    have hvle := partite_card_sdiff_le_one hp hb' hinter
    have hvpos : 0 < (H₁.verts \ H₂.verts).card := by
      by_contra hzero
      have hsub := Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp (by omega : (H₁.verts \ H₂.verts).card = 0))
      exact hveq (Finset.eq_of_subset_of_card_le hsub (by rw [H₁.card_verts, H₂.card_verts]))
    have hv1 : (H₁.verts \ H₂.verts).card = 1 := by omega
    have hv2 : (H₂.verts \ H₁.verts).card = 1 :=
      (card_sdiff_eq_of_card_eq (H₁.card_verts.trans H₂.card_verts.symm)).symm.trans hv1
    obtain ⟨x₁, hx₁eq⟩ := Finset.card_eq_one.mp hv1
    obtain ⟨x₂, hx₂eq⟩ := Finset.card_eq_one.mp hv2
    have hx₁mem : x₁ ∈ H₁.verts \ H₂.verts := hx₁eq ▸ Finset.mem_singleton_self x₁
    have hx₂mem : x₂ ∈ H₂.verts \ H₁.verts := hx₂eq ▸ Finset.mem_singleton_self x₂
    obtain ⟨c_p, hcp, hx₁cp⟩ := EquipartiteSubgraph.mem_verts.mp (Finset.mem_sdiff.mp hx₁mem).1
    obtain ⟨d_x, hdx, hx₂dx⟩ := EquipartiteSubgraph.mem_verts.mp (Finset.mem_sdiff.mp hx₂mem).1
    have hinter_eq : H₁.classes ∩ H₂.classes = H₁.classes.erase c_p := by
      ext c; simp only [Finset.mem_inter, Finset.mem_erase]
      refine ⟨fun ⟨hc₁, hc₂⟩ ↦ ⟨fun h ↦ (Finset.mem_sdiff.mp hx₁mem).2
        (EquipartiteSubgraph.mem_verts_of_mem (h ▸ hc₂) hx₁cp), hc₁⟩, fun ⟨hcne, hc₁⟩ ↦ ⟨hc₁, ?_⟩⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (H₁.card_mem c hc₁)
      have hmem₂ : ∀ {y : V}, y ∈ ({a, b} : Finset V) → y ∈ H₂.verts := fun hy ↦ by_contra fun h ↦
        hcne (H₁.eq_of_mem_classes hc₁ hcp hy ((Finset.mem_singleton.mp
          (hx₁eq ▸ Finset.mem_sdiff.mpr ⟨EquipartiteSubgraph.mem_verts_of_mem hc₁ hy, h⟩)) ▸ hx₁cp))
      obtain ⟨d_a, hda, hada⟩ := EquipartiteSubgraph.mem_verts.mp
        (hmem₂ (y := a) (by simp))
      obtain ⟨d_b, hdb, hbdb⟩ := EquipartiteSubgraph.mem_verts.mp
        (hmem₂ (y := b) (by simp))
      have hdab : d_a = d_b := by
        by_contra hneab
        have hadjab := H₂.adj_of_ne d_a hda d_b hdb hneab a hada b hbdb
        have hsame_dx : ∀ {y z : V} {d_y : Finset V}, y ∈ ({a, b} : Finset V) →
            z ∈ ({a, b} : Finset V) → y ≠ z → G.Adj y z →
            d_y ∈ H₂.classes → y ∈ d_y → d_y = d_x := fun {y z d_y} hy hz hyz hadj hdy hydy ↦ by
          have hsubN : H₁.verts.erase y ⊆ G.neighborFinset y := fun w hw ↦ by
            have ⟨hwy, hwV⟩ := Finset.mem_erase.mp hw
            rw [G.mem_neighborFinset]
            by_cases hwc : w ∈ ({a, b} : Finset V)
            · have hwz : w = z := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz hwc
                rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
                  rcases hwc with rfl | rfl <;> tauto
              exact hwz ▸ hadj
            · exact (G.mem_neighborFinset y w).mp
                (sdiff_class_subset_neighborFinset hc₁ hy (Finset.mem_sdiff.mpr ⟨hwV, hwc⟩))
          have hcard_er : (H₁.verts.erase y).card = 2 * p - 1 := by
            rw [Finset.card_erase_of_mem (EquipartiteSubgraph.mem_verts_of_mem hc₁ hy),
              H₁.card_verts]; omega
          have hdeg : (G.neighborFinset y).card ≤ 2 * p - 1 := by
            rw [G.card_neighborFinset_eq_degree y]
            have := (isBoundedGraph_iff G (2 * p - 2)).mp hb y; omega
          have hNeq : G.neighborFinset y = H₁.verts.erase y :=
            (Finset.eq_of_subset_of_card_le hsubN (by omega)).symm
          by_contra hne_dx
          have hx₂in := hNeq ▸ (G.mem_neighborFinset y x₂).mpr
            (H₂.adj_of_ne d_y hdy d_x hdx hne_dx y hydy x₂ hx₂dx)
          exact (Finset.mem_sdiff.mp hx₂mem).2 (Finset.mem_of_mem_erase hx₂in)
        exact hneab ((hsame_dx (by simp) (by simp) hab hadjab hda hada).trans
          (hsame_dx (by simp) (by simp) hab.symm hadjab.symm hdb hbdb).symm)
      subst hdab
      exact (eq_pair_of_card_two (H₂.card_mem d_a hda) hab hada hbdb).symm ▸ hda
    exact ⟨hv1, hv2, by rw [hinter_eq, Finset.card_erase_of_mem hcp, H₁.card_classes]⟩

/-- A `2 * p`-element vertex subset `A` of `G` is dense (`G[A]` is dense) if it spans at least
two distinct `K^p_2` subgraphs of `G`. -/
def IsDenseSet (G : SimpleGraph V) (p : ℕ) (A : Finset V) : Prop :=
  A.card = 2 * p ∧ ∃ H₁ H₂ : G.EquipartiteSubgraph p 2,
    H₁ ≠ H₂ ∧ H₁.verts = A ∧ H₂.verts = A

/-- Definitional unfolding of `IsDenseSet`. -/
theorem isDenseSet_def (G : SimpleGraph V) (p : ℕ) (A : Finset V) :
    IsDenseSet G p A = (A.card = 2 * p ∧ ∃ H₁ H₂ : G.EquipartiteSubgraph p 2,
      H₁ ≠ H₂ ∧ H₁.verts = A ∧ H₂.verts = A) := rfl

/-- Characterization of `IsDenseSet`. -/
@[simp, grind =]
theorem isDenseSet_iff (G : SimpleGraph V) (p : ℕ) (A : Finset V) :
    IsDenseSet G p A ↔ A.card = 2 * p ∧ ∃ H₁ H₂ : G.EquipartiteSubgraph p 2,
      H₁ ≠ H₂ ∧ H₁.verts = A ∧ H₂.verts = A := Iff.rfl

/-- The core of a vertex set `A` with respect to parameter `p`: the vertices `a ∈ A` whose
closed neighborhood lies in `A` and whose degree in `G` equals `2 * p - 1`. -/
def denseCore (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (p : ℕ) (A : Finset V) : Finset V :=
  A.filter fun a ↦ (∀ u, G.Adj a u → u ∈ A) ∧ G.degree a = 2 * p - 1

/-- Definitional unfolding of `denseCore`. -/
theorem denseCore_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (p : ℕ) (A : Finset V) :
    denseCore G p A = A.filter fun a ↦ (∀ u, G.Adj a u → u ∈ A) ∧ G.degree a = 2 * p - 1 := rfl

/-- Membership characterization for `denseCore`. -/
@[simp, grind =]
theorem mem_denseCore_iff [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {A : Finset V} {a : V} :
    a ∈ denseCore G p A ↔ a ∈ A ∧ (∀ u, G.Adj a u → u ∈ A) ∧ G.degree a = 2 * p - 1 := by
  rw [denseCore_def, Finset.mem_filter]

/-- The core `denseCore G p A` is a subset of `A`. -/
theorem denseCore_subset [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (A : Finset V) :
    denseCore G p A ⊆ A :=
  Finset.filter_subset _ A

/-- On a `2 * p`-vertex set `A`, every core vertex is adjacent in `G` to every other vertex
of `A`. -/
theorem adj_of_mem_denseCore [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {A : Finset V} (hcard : A.card = 2 * p) {a u : V}
    (ha : a ∈ denseCore G p A) (hu : u ∈ A) (hne : a ≠ u) : G.Adj a u := by
  obtain ⟨haA, hnbr, hdeg⟩ := mem_denseCore_iff.mp ha
  have hsub : G.neighborFinset a ⊆ A.erase a := fun x hx ↦
    have hadj := (G.mem_neighborFinset a x).mp hx
    Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, hnbr x hadj⟩
  have heq : G.neighborFinset a = A.erase a := Finset.eq_of_subset_of_card_le hsub <| by
    rw [Finset.card_erase_of_mem haA, hcard, G.card_neighborFinset_eq_degree a, hdeg]
  exact (G.mem_neighborFinset a u).mp (heq ▸ Finset.mem_erase.mpr ⟨hne.symm, hu⟩)

/-- On a `2 * p`-vertex set `A`, `denseCore G p A` induces a clique in `G`. -/
theorem denseCore_isClique [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {A : Finset V} (hcard : A.card = 2 * p) : G.IsClique (denseCore G p A : Set V) :=
  fun _ ha _ hb hne ↦ adj_of_mem_denseCore hcard ha (denseCore_subset A hb) hne

/-- In a `(2 * p - 2)`-bounded graph, a vertex `a` in a color class `c` of a `K^p_2` spanning `A`
lies in `denseCore G p A` if and only if `c` induces an edge in `G`. -/
theorem mem_denseCore_iff_class_adj [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hb : IsBoundedGraph G (2 * p - 2)) {A : Finset V} {H : G.EquipartiteSubgraph p 2}
    (hH : H.verts = A) {c : Finset V} (hc : c ∈ H.classes) {a : V} (ha : a ∈ c) :
    a ∈ denseCore G p A ↔ ∃ b ∈ c, G.Adj a b := by
  have hcardA : A.card = 2 * p := by rw [← hH, H.card_verts]; omega
  have htwo := H.two_le
  constructor
  · intro hacore
    obtain ⟨b, hbc, hba, _⟩ := exists_other_of_card_two (H.card_mem c hc) ha
    exact ⟨b, hbc, adj_of_mem_denseCore hcardA hacore
      (hH ▸ EquipartiteSubgraph.mem_verts_of_mem hc hbc) hba.symm⟩
  · rintro ⟨b, hbc, hadj⟩
    have haA : a ∈ A := hH ▸ EquipartiteSubgraph.mem_verts_of_mem hc ha
    have hceq := eq_pair_of_card_two (H.card_mem c hc) (G.ne_of_adj hadj) ha hbc
    have hsubN : A.erase a ⊆ G.neighborFinset a := fun x hx ↦ by
      have ⟨hxa, hxA⟩ := Finset.mem_erase.mp hx; rw [G.mem_neighborFinset]
      by_cases hxc : x ∈ c
      · rw [hceq, Finset.mem_insert, Finset.mem_singleton] at hxc
        rcases hxc with rfl | rfl <;> [exact absurd rfl hxa; exact hadj]
      · exact (G.mem_neighborFinset a x).mp
          (sdiff_class_subset_neighborFinset hc ha (Finset.mem_sdiff.mpr ⟨hH.symm ▸ hxA, hxc⟩))
    have hcard_er : (A.erase a).card = 2 * p - 1 := by rw [Finset.card_erase_of_mem haA, hcardA]
    have hdeg_le : (G.neighborFinset a).card ≤ 2 * p - 1 := by
      rw [G.card_neighborFinset_eq_degree a]
      have := (isBoundedGraph_iff G (2 * p - 2)).mp hb a; omega
    have hNeq : G.neighborFinset a = A.erase a :=
      (Finset.eq_of_subset_of_card_le hsubN (by omega)).symm
    refine mem_denseCore_iff.mpr ⟨haA, fun u hu ↦
      Finset.mem_of_mem_erase (hNeq ▸ (G.mem_neighborFinset a u).mpr hu), ?_⟩
    rw [← G.card_neighborFinset_eq_degree a, hNeq, hcard_er]

/-- In a `(2 * p - 2)`-bounded graph, `denseCore G p A` is the disjoint union of the color classes
of any spanning `K^p_2` that induce an edge in `G`. -/
theorem denseCore_eq_biUnion_adj_classes [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hb : IsBoundedGraph G (2 * p - 2)) {A : Finset V} {H : G.EquipartiteSubgraph p 2}
    (hH : H.verts = A) :
    denseCore G p A = (H.classes.filter fun c ↦ ∃ u ∈ c, ∃ v ∈ c, G.Adj u v).biUnion id := by
  ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
  constructor
  · intro hacore
    obtain ⟨c, hc, hac⟩ := EquipartiteSubgraph.mem_verts.mp (hH.symm ▸ denseCore_subset A hacore)
    obtain ⟨b, hbc, hadj⟩ := (mem_denseCore_iff_class_adj hb hH hc hac).mp hacore
    exact ⟨c, ⟨hc, a, hac, b, hbc, hadj⟩, hac⟩
  · rintro ⟨c, ⟨hc, u, huc, v, hvc, hadj⟩, hac⟩
    have hceq := eq_pair_of_card_two (H.card_mem c hc) (G.ne_of_adj hadj) huc hvc
    refine (mem_denseCore_iff_class_adj hb hH hc hac).mpr ?_
    rw [hceq, Finset.mem_insert, Finset.mem_singleton] at hac
    rcases hac with rfl | rfl <;> [exact ⟨v, hvc, hadj⟩; exact ⟨u, huc, hadj.symm⟩]

/-- The core of any dense set in a `(2 * p - 2)`-bounded graph (`3 ≤ p`) has even cardinality at
least four. -/
theorem denseCore_even_and_four_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2)) {A : Finset V} (hA : IsDenseSet G p A) :
    Even (denseCore G p A).card ∧ 4 ≤ (denseCore G p A).card := by
  obtain ⟨_, H₁, H₂, hne, hH₁, hH₂⟩ := (isDenseSet_iff G p A).mp hA
  let F := H₁.classes.filter fun c ↦ ∃ u ∈ c, ∃ v ∈ c, G.Adj u v
  have hcard : (denseCore G p A).card = F.card * 2 := by
    rw [denseCore_eq_biUnion_adj_classes hb hH₁]
    exact card_biUnion_of_card_two (H₁.pairwiseDisjoint.subset (Finset.filter_subset _ _))
      fun c hc ↦ H₁.card_mem c (Finset.mem_filter.mp hc).1
  have hinter : (H₁.verts ∩ H₂.verts).Nonempty := by
    rw [hH₁, hH₂, Finset.inter_self]; exact hH₁ ▸ H₁.verts_nonempty
  rcases partite_two_overlap hp hb hne hinter with
      ⟨hv1, _, _⟩ | ⟨_, c₁, hc₁, c₂, hc₂, hne12, h1, h2⟩
  · exfalso; rw [hH₁, hH₂, Finset.sdiff_self, Finset.card_empty] at hv1; omega
  · have hFge : 2 ≤ F.card := by
      rw [← Finset.card_pair hne12]
      exact Finset.card_le_card fun c hc ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hc₁, h1⟩
        · exact Finset.mem_filter.mpr ⟨hc₂, h2⟩
    exact ⟨⟨F.card, by omega⟩, by omega⟩

/-- Any `K^p_2` subgraph sharing a vertex with a dense set `A` has vertex set equal to `A`. -/
theorem dense_verts_eq_of_inter_nonempty [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2)) {A : Finset V} (hA : IsDenseSet G p A)
    {H : G.EquipartiteSubgraph p 2} (hinter : (H.verts ∩ A).Nonempty) :
    H.verts = A := by
  by_contra hneV
  obtain ⟨_, H₁, _, _, hH₁, _⟩ := (isDenseSet_iff G p A).mp hA
  have hneH : H ≠ H₁ := fun h ↦ hneV (by rw [h, hH₁])
  rcases partite_two_overlap hp hb hneH (hH₁.symm ▸ hinter) with ⟨hv1, hv2, _⟩ | ⟨heq, _⟩
  · rw [hH₁] at hv1 hv2
    obtain ⟨v, hveq⟩ := Finset.card_eq_one.mp hv1
    have hvmem : v ∈ H.verts \ A := hveq ▸ Finset.mem_singleton_self v
    obtain ⟨c, hc, hvc⟩ := EquipartiteSubgraph.mem_verts.mp (Finset.mem_sdiff.mp hvmem).1
    have hfour := (denseCore_even_and_four_le hp hb hA).2
    have hrem : denseCore G p A \ (H.verts \ c) ⊆ (A \ H.verts) ∪ c.erase v := fun x hx ↦ by
      have ⟨hxC, hxnot⟩ := Finset.mem_sdiff.mp hx
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
      by_cases hxH : x ∈ H.verts
      · exact Or.inr ⟨fun h ↦ (Finset.mem_sdiff.mp hvmem).2 (h ▸ denseCore_subset A hxC),
          by_contra fun h ↦ hxnot (Finset.mem_sdiff.mpr ⟨hxH, h⟩)⟩
      · exact Or.inl ⟨denseCore_subset A hxC, hxH⟩
    have hrem_card : (denseCore G p A \ (H.verts \ c)).card ≤ 2 :=
      (Finset.card_le_card hrem).trans <| (Finset.card_union_le _ _).trans <| by
        rw [hv2, Finset.card_erase_of_mem hvc, H.card_mem c hc]
    have hpos : 0 < (denseCore G p A ∩ (H.verts \ c)).card := by
      have := Finset.card_sdiff_add_card_inter (denseCore G p A) (H.verts \ c); omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    have ⟨haC, haS⟩ := Finset.mem_inter.mp ha
    have hadj := ((G.mem_neighborFinset v a).mp (sdiff_class_subset_neighborFinset hc hvc haS)).symm
    exact (Finset.mem_sdiff.mp hvmem).2 ((mem_denseCore_iff.mp haC).2.1 v hadj)
  · exact hneV (heq.trans hH₁)

/-- Any two distinct dense sets in a `(2 * p - 2)`-bounded graph (`3 ≤ p`) are disjoint. -/
theorem dense_disjoint_of_ne [Fintype V] [DecidableRel G.Adj]
    (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2)) {A₁ A₂ : Finset V}
    (hA₁ : IsDenseSet G p A₁) (hA₂ : IsDenseSet G p A₂) (hne : A₁ ≠ A₂) :
    Disjoint A₁ A₂ := by
  classical
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne_inter
  obtain ⟨_, H₁, _, _, hH₁, _⟩ := (isDenseSet_iff G p A₁).mp hA₁
  exact hne (hH₁.symm.trans (dense_verts_eq_of_inter_nonempty hp hb hA₂
    (hH₁.symm ▸ Finset.nonempty_iff_ne_empty.mpr hne_inter)))

end DenseSubgraphs

/-! ### 4. All $K^p_2$'s, Potentials, and Edge Coverings in Dense Subgraphs -/

section DenseStructure

variable {V : Type*} {G : SimpleGraph V} {p : ℕ}

private lemma mem_classes_of_disjoint_denseCore [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hb : IsBoundedGraph G (2 * p - 2)) {A : Finset V} {H₁ H₂ : G.EquipartiteSubgraph p 2}
    (hH₁ : H₁.verts = A) (hH₂ : H₂.verts = A) {c : Finset V} (hc : c ∈ H₁.classes)
    (hdisj : Disjoint c (denseCore G p A)) : c ∈ H₂.classes := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (H₁.card_mem c hc)
  have hnotadj : ¬ G.Adj a b := fun hadj ↦ Finset.disjoint_left.mp hdisj (by simp)
    ((mem_denseCore_iff_class_adj hb hH₁ hc (by simp)).mpr ⟨b, by simp, hadj⟩)
  obtain ⟨d_a, hda, hada⟩ := EquipartiteSubgraph.mem_verts.mp
    (hH₂.symm ▸ hH₁ ▸ EquipartiteSubgraph.mem_verts_of_mem hc (by simp : a ∈ ({a, b} : Finset V)))
  obtain ⟨d_b, hdb, hbdb⟩ := EquipartiteSubgraph.mem_verts.mp
    (hH₂.symm ▸ hH₁ ▸ EquipartiteSubgraph.mem_verts_of_mem hc (by simp : b ∈ ({a, b} : Finset V)))
  have hdeq : d_a = d_b := by_contra fun hne ↦
    hnotadj (H₂.adj_of_ne d_a hda d_b hdb hne a hada b hbdb)
  subst hdeq
  exact (eq_pair_of_card_two (H₂.card_mem d_a hda) hab hada hbdb).symm ▸ hda

private lemma coreClasses_biUnion_eq [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hb : IsBoundedGraph G (2 * p - 2)) {A : Finset V} {H : G.EquipartiteSubgraph p 2}
    (hH : H.verts = A) :
    (H.classes.filter fun c ↦ ¬ Disjoint c (denseCore G p A)).biUnion id = denseCore G p A := by
  conv_rhs => rw [denseCore_eq_biUnion_adj_classes hb hH]
  congr 1; ext c; simp only [Finset.mem_filter]
  refine and_congr_right fun hc ↦ ⟨fun hnd ↦ ?_, fun ⟨a, hac, b, hbc, hadj⟩ ↦ ?_⟩
  · obtain ⟨a, hac, hacore⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨b, hbc, hadj⟩ := (mem_denseCore_iff_class_adj hb hH hc hac).mp hacore
    exact ⟨a, hac, b, hbc, hadj⟩
  · exact Finset.not_disjoint_iff.mpr
      ⟨a, hac, (mem_denseCore_iff_class_adj hb hH hc hac).mpr ⟨b, hbc, hadj⟩⟩

/-- Description of all `K^p_2` subgraphs spanning `A`: every such `H` keeps the exact same
non-core color classes as any fixed spanning `H₀` together with an arbitrary partition of
`denseCore G p A` into disjoint 2-element subsets, and conversely every such pair partition
uniquely determines a spanning `K^p_2`. -/
theorem all_kpt_in_dense_subgraph [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hb : IsBoundedGraph G (2 * p - 2)) {A : Finset V} {H₀ : G.EquipartiteSubgraph p 2}
    (hH₀ : H₀.verts = A) :
    let C := denseCore G p A
    let nonCore := H₀.classes.filter fun c ↦ Disjoint c C
    (∀ H : G.EquipartiteSubgraph p 2, H.verts = A →
      ∃ P : Finset (Finset V), H.classes = nonCore ∪ P ∧ Disjoint nonCore P ∧
        (∀ c ∈ P, c.card = 2) ∧ (P : Set (Finset V)).PairwiseDisjoint id ∧
        P.biUnion id = C) ∧
    (∀ P : Finset (Finset V), (∀ c ∈ P, c.card = 2) →
      (P : Set (Finset V)).PairwiseDisjoint id → P.biUnion id = C →
      ∃! H : G.EquipartiteSubgraph p 2, H.verts = A ∧ H.classes = nonCore ∪ P) := by
  intro C nonCore
  have hcardA : A.card = 2 * p := by rw [← hH₀, H₀.card_verts]; omega
  constructor
  · intro H hH
    let P := H.classes.filter fun c ↦ ¬ Disjoint c C
    have hnonCore_eq : H.classes.filter (fun c ↦ Disjoint c C) = nonCore := by
      ext c; simp only [nonCore, Finset.mem_filter]
      exact ⟨fun ⟨hc, hd⟩ ↦ ⟨mem_classes_of_disjoint_denseCore hb hH hH₀ hc hd, hd⟩,
        fun ⟨hc, hd⟩ ↦ ⟨mem_classes_of_disjoint_denseCore hb hH₀ hH hc hd, hd⟩⟩
    refine ⟨P, ?_, ?_, fun c hc ↦ H.card_mem c (Finset.mem_filter.mp hc).1,
      H.pairwiseDisjoint.subset (Finset.filter_subset _ _), coreClasses_biUnion_eq hb hH⟩
    · rw [← hnonCore_eq]
      exact (Finset.filter_union_filter_not_eq (fun c ↦ Disjoint c C) H.classes).symm
    · rw [← hnonCore_eq]
      exact Finset.disjoint_filter_filter_not H.classes H.classes (fun c ↦ Disjoint c C)
  · intro P hPcard hPdisj hPunion
    let core₀ := H₀.classes.filter fun c ↦ ¬ Disjoint c C
    have hdisj_nc_P : Disjoint nonCore P := Finset.disjoint_left.mpr fun c hcn hcP ↦ by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hPcard c hcP]; decide)
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp hcn).2 hv
        (hPunion ▸ Finset.mem_biUnion.mpr ⟨c, hcP, hv⟩)
    have hcore₀_union : core₀.biUnion id = C := coreClasses_biUnion_eq hb hH₀
    have hcard_P : P.card = core₀.card := by
      have h1 : C.card = P.card * 2 := hPunion ▸ card_biUnion_of_card_two hPdisj hPcard
      have h2 : C.card = core₀.card * 2 := hcore₀_union ▸ card_biUnion_of_card_two
        (H₀.pairwiseDisjoint.subset (Finset.filter_subset _ _))
        fun c hc ↦ H₀.card_mem c (Finset.mem_filter.mp hc).1
      omega
    have hcard_classes : (nonCore ∪ P).card = p := by
      have hdisj₀ := Finset.disjoint_filter_filter_not H₀.classes H₀.classes (fun c ↦ Disjoint c C)
      rw [Finset.card_union_of_disjoint hdisj_nc_P, hcard_P, ← Finset.card_union_of_disjoint hdisj₀,
        Finset.filter_union_filter_not_eq (fun c ↦ Disjoint c C) H₀.classes, H₀.card_classes]
    have hcard_mem : ∀ c ∈ nonCore ∪ P, c.card = 2 := fun c hc ↦
      (Finset.mem_union.mp hc).elim (fun h ↦ H₀.card_mem c (Finset.mem_filter.mp h).1) (hPcard c)
    have hsubA : ∀ c ∈ nonCore ∪ P, c ⊆ A := fun c hc x hx ↦
      (Finset.mem_union.mp hc).elim
        (fun h ↦ hH₀ ▸ EquipartiteSubgraph.mem_verts_of_mem (Finset.mem_filter.mp h).1 hx)
        (fun h ↦ denseCore_subset A (hPunion ▸ Finset.mem_biUnion.mpr ⟨c, h, hx⟩))
    have hadj_ne : ∀ c₁ ∈ nonCore ∪ P, ∀ c₂ ∈ nonCore ∪ P, c₁ ≠ c₂ →
        ∀ u ∈ c₁, ∀ v ∈ c₂, G.Adj u v := fun c₁ hc₁ c₂ hc₂ hne u hu v hv ↦ by
      rcases Finset.mem_union.mp hc₁ with h1 | h1 <;> rcases Finset.mem_union.mp hc₂ with h2 | h2
      · exact H₀.adj_of_ne c₁ (Finset.mem_filter.mp h1).1 c₂ (Finset.mem_filter.mp h2).1
          hne u hu v hv
      · have hvC : v ∈ C := hPunion ▸ Finset.mem_biUnion.mpr ⟨c₂, h2, hv⟩
        exact (adj_of_mem_denseCore hcardA hvC (hsubA c₁ hc₁ hu)
          (fun h ↦ Finset.disjoint_left.mp (Finset.mem_filter.mp h1).2 (h ▸ hu) hvC)).symm
      · have huC : u ∈ C := hPunion ▸ Finset.mem_biUnion.mpr ⟨c₁, h1, hu⟩
        exact adj_of_mem_denseCore hcardA huC (hsubA c₂ hc₂ hv)
          (fun h ↦ Finset.disjoint_left.mp (Finset.mem_filter.mp h2).2 (h ▸ hv) huC)
      · have huC : u ∈ C := hPunion ▸ Finset.mem_biUnion.mpr ⟨c₁, h1, hu⟩
        exact adj_of_mem_denseCore hcardA huC (hsubA c₂ hc₂ hv)
          (fun h ↦ Finset.disjoint_left.mp (hPdisj h1 h2 hne) hu (h ▸ hv))
    let H : G.EquipartiteSubgraph p 2 := mkEquipartiteSubgraph (nonCore ∪ P)
      H₀.two_le (by decide) hcard_classes hcard_mem hadj_ne
    have hHverts : H.verts = A := by
      rw [H.verts_eq_biUnion]
      change (nonCore ∪ P).biUnion id = A
      rw [Finset.union_biUnion, hPunion, ← hcore₀_union, ← Finset.union_biUnion,
        Finset.filter_union_filter_not_eq (fun c ↦ Disjoint c C) H₀.classes,
        ← H₀.verts_eq_biUnion, hH₀]
    exact ⟨H, ⟨hHverts, rfl⟩, fun H' ⟨_, hH'c⟩ ↦ EquipartiteSubgraph.ext hH'c⟩

/-- Every edge of `G` with both endpoints in a dense set `A` belongs to some `K^p_2` spanning
`A`. -/
theorem mem_edges_exists_kpt_in_dense [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2)) {A : Finset V} (hA : IsDenseSet G p A)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) (hadj : G.Adj u v) :
    ∃ H : G.EquipartiteSubgraph p 2, H.verts = A ∧ s(u, v) ∈ H.edges := by
  obtain ⟨_, H₀, _, _, hH₀, _⟩ := (isDenseSet_iff G p A).mp hA
  obtain ⟨c₁, hc₁, huc₁⟩ := EquipartiteSubgraph.mem_verts.mp (hH₀.symm ▸ hu)
  obtain ⟨c₂, hc₂, hvc₂⟩ := EquipartiteSubgraph.mem_verts.mp (hH₀.symm ▸ hv)
  by_cases hc12 : c₁ ≠ c₂
  · exact ⟨H₀, hH₀, EquipartiteSubgraph.mk_mem_edges.mpr ⟨c₁, hc₁, c₂, hc₂, hc12, huc₁, hvc₂⟩⟩
  · push Not at hc12; subst hc12
    let C := denseCore G p A
    let core₀ := H₀.classes.filter fun c ↦ ¬ Disjoint c C
    have huv := G.ne_of_adj hadj
    have hc₁_core : c₁ ∈ core₀ := Finset.mem_filter.mpr ⟨hc₁, Finset.not_disjoint_iff.mpr
      ⟨u, huc₁, (mem_denseCore_iff_class_adj hb hH₀ hc₁ huc₁).mpr ⟨v, hvc₂, hadj⟩⟩⟩
    have hcore₀_union : core₀.biUnion id = C := coreClasses_biUnion_eq hb hH₀
    have hcore₀_card : 2 ≤ core₀.card := by
      have h4 : 4 ≤ C.card := (denseCore_even_and_four_le hp hb hA).2
      have h2 : C.card = core₀.card * 2 := hcore₀_union ▸ card_biUnion_of_card_two
        (H₀.pairwiseDisjoint.subset (Finset.filter_subset _ _))
        fun c hc ↦ H₀.card_mem c (Finset.mem_filter.mp hc).1
      omega
    obtain ⟨c', hc'er⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hc₁_core]; omega : 0 < (core₀.erase c₁).card)
    have ⟨hc'ne, hc'_core⟩ := Finset.mem_erase.mp hc'er
    have hc' := (Finset.mem_filter.mp hc'_core).1
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (H₀.card_mem c' hc')
    have hc₁eq := eq_pair_of_card_two (H₀.card_mem c₁ hc₁) huv huc₁ hvc₂
    have hdisj1 := H₀.pairwiseDisjoint hc₁ hc' hc'ne.symm
    have hne_c₁_xy : ∀ {a b : V}, a ∈ c₁ → b ∈ ({x, y} : Finset V) → a ≠ b :=
      fun ha hb h ↦ Finset.disjoint_left.mp hdisj1 ha (h ▸ hb)
    have hux : u ≠ x := hne_c₁_xy huc₁ (by simp)
    have huy : u ≠ y := hne_c₁_xy huc₁ (by simp)
    have hvx : v ≠ x := hne_c₁_xy hvc₂ (by simp)
    have hvy : v ≠ y := hne_c₁_xy hvc₂ (by simp)
    let rest := (core₀.erase c₁).erase {x, y}
    let P : Finset (Finset V) := insert {u, x} (insert {v, y} rest)
    have hPcard : ∀ c ∈ P, c.card = 2 := fun c hc ↦ by
      simp only [P, Finset.mem_insert] at hc
      rcases hc with rfl | rfl | hcr
      · exact Finset.card_pair hux
      · exact Finset.card_pair hvy
      · exact H₀.card_mem c
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hcr))).1
    have hdisj_rest : ∀ d ∈ rest,
        Disjoint ({u, x} : Finset V) d ∧ Disjoint ({v, y} : Finset V) d := fun d hd ↦ by
      have ⟨hd1, hd'⟩ := Finset.mem_erase.mp hd; have ⟨hd2, hdcore⟩ := Finset.mem_erase.mp hd'
      have hdH := (Finset.mem_filter.mp hdcore).1
      have hpair : ∀ {a b : V}, a ∈ c₁ → b ∈ ({x, y} : Finset V) →
          Disjoint ({a, b} : Finset V) d := fun ha hb ↦ Finset.disjoint_left.mpr fun z hz hzd ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.disjoint_left.mp (H₀.pairwiseDisjoint hc₁ hdH hd2.symm) ha hzd
        · exact Finset.disjoint_left.mp (H₀.pairwiseDisjoint hc' hdH hd1.symm) hb hzd
      exact ⟨hpair huc₁ (by simp), hpair hvc₂ (by simp)⟩
    have hdisj_ux_vy : Disjoint ({u, x} : Finset V) ({v, y} : Finset V) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> tauto
    have hPdisj : (P : Set (Finset V)).PairwiseDisjoint id := fun d₁ hd₁ d₂ hd₂ hne ↦ by
      simp only [P, Finset.mem_coe, Finset.mem_insert] at hd₁ hd₂
      rcases hd₁ with rfl | rfl | h1 <;> rcases hd₂ with rfl | rfl | h2
      · exact absurd rfl hne
      · exact hdisj_ux_vy
      · exact (hdisj_rest d₂ h2).1
      · exact hdisj_ux_vy.symm
      · exact absurd rfl hne
      · exact (hdisj_rest d₂ h2).2
      · exact (hdisj_rest d₁ h1).1.symm
      · exact (hdisj_rest d₁ h1).2.symm
      · exact H₀.pairwiseDisjoint
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1))).1
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2))).1 hne
    have hPunion : P.biUnion id = C := by
      have hpair_eq : ({u, x} : Finset V) ∪ {v, y} = c₁ ∪ {x, y} := by
        rw [hc₁eq]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      calc P.biUnion id
          = (({u, x} : Finset V) ∪ {v, y}) ∪ rest.biUnion id := by
            simp only [P, Finset.biUnion_insert, id_eq, Finset.union_assoc]
        _ = (insert c₁ (insert {x, y} rest)).biUnion id := by
            simp only [hpair_eq, Finset.biUnion_insert, id_eq, Finset.union_assoc]
        _ = C := by rw [Finset.insert_erase hc'er, Finset.insert_erase hc₁_core, hcore₀_union]
    obtain ⟨H, ⟨hHverts, hHclasses⟩, _⟩ :=
      (all_kpt_in_dense_subgraph hb hH₀).2 P hPcard hPdisj hPunion
    have hne_pair : ({u, x} : Finset V) ≠ {v, y} := fun h ↦
      Finset.disjoint_left.mp hdisj_ux_vy (by simp) (h ▸ (by simp : u ∈ ({u, x} : Finset V)))
    exact ⟨H, hHverts, EquipartiteSubgraph.mk_mem_edges.mpr
      ⟨{u, x}, hHclasses ▸ Finset.mem_union_right _ (by simp [P]),
        {v, y}, hHclasses ▸ Finset.mem_union_right _ (by simp [P]), hne_pair, by simp, by simp⟩⟩

/-- For `3 ≤ p`, any two `K^p_2` subgraphs on the same vertex set share a common triangle at every
vertex, so any potentials `r₁` of `H₁` and `r₂` of `H₂` agree on every vertex of `H₁.verts`. -/
theorem partite_dense_potential_eq (hp : 3 ≤ p)
    {H₁ H₂ : G.EquipartiteSubgraph p 2} (hverts : H₁.verts = H₂.verts)
    {w : Sym2 V → ℝ} {r₁ r₂ : V → ℝ} (hr₁ : H₁.IsPotential w r₁) (hr₂ : H₂.IsPotential w r₂)
    {v : V} (hv : v ∈ H₁.verts) : r₁ v = r₂ v := by
  classical
  obtain ⟨c₁, hc₁, hvc₁⟩ := EquipartiteSubgraph.mem_verts.mp hv
  have hcard : 1 < (H₁.classes.erase c₁).card := by
    rw [Finset.card_erase_of_mem hc₁, H₁.card_classes]; omega
  obtain ⟨c₂, hc₂', c₃, hc₃', h23⟩ := Finset.one_lt_card.mp hcard
  have hc₂ := Finset.mem_of_mem_erase hc₂'
  have hc₃ := Finset.mem_of_mem_erase hc₃'
  have h12 := (Finset.ne_of_mem_erase hc₂').symm
  have h13 := (Finset.ne_of_mem_erase hc₃').symm
  obtain ⟨dv, hdv, hvdv⟩ := EquipartiteSubgraph.mem_verts.mp (hverts ▸ hv)
  obtain ⟨a₁, a₂, ha12, rfl⟩ := Finset.card_eq_two.mp (H₁.card_mem c₂ hc₂)
  obtain ⟨b₁, b₂, hb12, rfl⟩ := Finset.card_eq_two.mp (H₁.card_mem c₃ hc₃)
  have htri : ∀ {y₁ y₂ : V} {dy₁ dy₂ : Finset V}, y₁ ∈ ({a₁, a₂} : Finset V) →
      y₂ ∈ ({b₁, b₂} : Finset V) → dy₁ ∈ H₂.classes → dy₂ ∈ H₂.classes →
      y₁ ∈ dy₁ → y₂ ∈ dy₂ → dv ≠ dy₁ → dy₁ ≠ dy₂ → dv ≠ dy₂ → r₁ v = r₂ v :=
    fun {y₁ y₂ dy₁ dy₂} hy₁ hy₂ hdy₁ hdy₂ hy₁d hy₂d h01 h12' h02 ↦
      hr₁.eq_of_common_triangle hr₂
        (EquipartiteSubgraph.mk_mem_edges.mpr ⟨c₁, hc₁, {a₁, a₂}, hc₂, h12, hvc₁, hy₁⟩)
        (EquipartiteSubgraph.mk_mem_edges.mpr ⟨{a₁, a₂}, hc₂, {b₁, b₂}, hc₃, h23, hy₁, hy₂⟩)
        (EquipartiteSubgraph.mk_mem_edges.mpr ⟨c₁, hc₁, {b₁, b₂}, hc₃, h13, hvc₁, hy₂⟩)
        (EquipartiteSubgraph.mk_mem_edges.mpr ⟨dv, hdv, dy₁, hdy₁, h01, hvdv, hy₁d⟩)
        (EquipartiteSubgraph.mk_mem_edges.mpr ⟨dy₁, hdy₁, dy₂, hdy₂, h12', hy₁d, hy₂d⟩)
        (EquipartiteSubgraph.mk_mem_edges.mpr ⟨dv, hdv, dy₂, hdy₂, h02, hvdv, hy₂d⟩)
  have hva₁ : v ≠ a₁ := fun h ↦
    Finset.disjoint_left.mp (H₁.pairwiseDisjoint hc₁ hc₂ h12) hvc₁ (by rw [h]; simp)
  have hva₂ : v ≠ a₂ := fun h ↦
    Finset.disjoint_left.mp (H₁.pairwiseDisjoint hc₁ hc₂ h12) hvc₁ (by rw [h]; simp)
  obtain ⟨x₁, hx₁c₂, hx₁notdv⟩ : ∃ x₁ ∈ ({a₁, a₂} : Finset V), x₁ ∉ dv := by
    by_contra h; push Not at h
    exact not_mem_three_of_card_two (H₂.card_mem dv hdv) hva₁ hva₂ ha12 hvdv
      (h a₁ (by simp)) (h a₂ (by simp))
  obtain ⟨d₁, hd₁, hx₁d₁⟩ := EquipartiteSubgraph.mem_verts.mp
    (hverts ▸ EquipartiteSubgraph.mem_verts_of_mem hc₂ hx₁c₂)
  have hdvd₁ : dv ≠ d₁ := fun h ↦ hx₁notdv (h ▸ hx₁d₁)
  by_cases hex_v₂ : ∃ v₂ ∈ ({b₁, b₂} : Finset V), v₂ ∉ dv ∧ v₂ ∉ d₁
  · obtain ⟨v₂, hv₂c₃, hv₂dv, hv₂d₁⟩ := hex_v₂
    obtain ⟨d₂, hd₂, hv₂d₂⟩ := EquipartiteSubgraph.mem_verts.mp
      (hverts ▸ EquipartiteSubgraph.mem_verts_of_mem hc₃ hv₂c₃)
    exact htri hx₁c₂ hv₂c₃ hd₁ hd₂ hx₁d₁ hv₂d₂ hdvd₁
      (fun h ↦ hv₂d₁ (h ▸ hv₂d₂)) (fun h ↦ hv₂dv (h ▸ hv₂d₂))
  · push Not at hex_v₂
    have hnot_both : ∀ {d : Finset V} {w₀ : V}, d ∈ H₂.classes → w₀ ∈ d →
        w₀ ∉ ({b₁, b₂} : Finset V) → ¬ (b₁ ∈ d ∧ b₂ ∈ d) := fun {d w₀} hd hw₀ hwnot ⟨h1, h2⟩ ↦
      not_mem_three_of_card_two (H₂.card_mem d hd)
        (fun h ↦ hwnot (by rw [h]; simp)) (fun h ↦ hwnot (by rw [h]; simp)) hb12 hw₀ h1 h2
    have hvnotc₃ : v ∉ ({b₁, b₂} : Finset V) :=
      Finset.disjoint_left.mp (H₁.pairwiseDisjoint hc₁ hc₃ h13) hvc₁
    have hx₁notc₃ : x₁ ∉ ({b₁, b₂} : Finset V) :=
      Finset.disjoint_left.mp (H₁.pairwiseDisjoint hc₂ hc₃ h23) hx₁c₂
    have hb₁in : b₁ ∈ dv ∨ b₁ ∈ d₁ := by_cases Or.inl fun h ↦ Or.inr (hex_v₂ b₁ (by simp) h)
    have hb₂in : b₂ ∈ dv ∨ b₂ ∈ d₁ := by_cases Or.inl fun h ↦ Or.inr (hex_v₂ b₂ (by simp) h)
    obtain ⟨yv, y₁, hyvc₃, hy₁c₃, hyvdv, hy₁d₁⟩ :
        ∃ yv y₁, yv ∈ ({b₁, b₂} : Finset V) ∧ y₁ ∈ ({b₁, b₂} : Finset V) ∧
          yv ∈ dv ∧ y₁ ∈ d₁ := by
      rcases hb₁in with h1 | h1 <;> rcases hb₂in with h2 | h2
      · exact absurd ⟨h1, h2⟩ (hnot_both hdv hvdv hvnotc₃)
      · exact ⟨b₁, b₂, by simp, by simp, h1, h2⟩
      · exact ⟨b₂, b₁, by simp, by simp, h2, h1⟩
      · exact absurd ⟨h1, h2⟩ (hnot_both hd₁ hx₁d₁ hx₁notc₃)
    have hdveq := eq_pair_of_card_two (H₂.card_mem dv hdv)
      (fun h : v = yv ↦ hvnotc₃ (h ▸ hyvc₃)) hvdv hyvdv
    have hd₁eq := eq_pair_of_card_two (H₂.card_mem d₁ hd₁)
      (fun h : x₁ = y₁ ↦ hx₁notc₃ (h ▸ hy₁c₃)) hx₁d₁ hy₁d₁
    obtain ⟨x₁', hx₁'c₂, hx₁'ne, _⟩ := exists_other_of_card_two (Finset.card_pair ha12) hx₁c₂
    have hx₁'notdv : x₁' ∉ dv := by
      rw [hdveq, Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl)
      · exact Finset.disjoint_left.mp (H₁.pairwiseDisjoint hc₁ hc₂ h12) hvc₁ hx₁'c₂
      · exact Finset.disjoint_left.mp (H₁.pairwiseDisjoint hc₂ hc₃ h23) hx₁'c₂ hyvc₃
    have hx₁'notd₁ : x₁' ∉ d₁ := by
      rw [hd₁eq, Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl)
      · exact hx₁'ne rfl
      · exact Finset.disjoint_left.mp (H₁.pairwiseDisjoint hc₂ hc₃ h23) hx₁'c₂ hy₁c₃
    obtain ⟨d₁', hd₁', hx₁'d₁'⟩ := EquipartiteSubgraph.mem_verts.mp
      (hverts ▸ EquipartiteSubgraph.mem_verts_of_mem hc₂ hx₁'c₂)
    exact htri hx₁'c₂ hy₁c₃ hd₁' hd₁ hx₁'d₁' hy₁d₁
      (fun h ↦ hx₁'notdv (h ▸ hx₁'d₁')) (fun h ↦ hx₁'notd₁ (h ▸ hx₁'d₁')) hdvd₁

/-- Any potential `r` of a `K^p_2` spanning a dense set `A` extends to a potential of the entire
induced subgraph `G[A]` whenever `w` is vertex-induced on every `K^p_2` of `G`. -/
theorem partite_dense_potential [Fintype V] [DecidableRel G.Adj]
    (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2)) {A : Finset V} (hA : IsDenseSet G p A)
    {w : Sym2 V → ℝ} (hw : IsPartiteVertexInduced G p 2 w) {H : G.EquipartiteSubgraph p 2}
    (hH : H.verts = A) {r : V → ℝ} (hr : H.IsPotential w r) :
    G.IsPotentialOn w A r := by
  classical
  rw [SimpleGraph.isPotentialOn_iff]
  intro u hu v hv hadj
  obtain ⟨H', hH', huv⟩ := mem_edges_exists_kpt_in_dense hp hb hA hu hv hadj
  obtain ⟨r', hr'⟩ :=
    (EquipartiteSubgraph.isVertexInduced_iff H' w).mp ((isPartiteVertexInduced_def G p 2 w ▸ hw) H')
  have hveq : H.verts = H'.verts := hH.trans hH'.symm
  rw [partite_dense_potential_eq hp hveq hr hr' (hH.symm ▸ hu),
    partite_dense_potential_eq hp hveq hr hr' (hH.symm ▸ hv)]
  exact (H'.isPotential_iff_mem_edges w r').mp hr' u v huv

/-- Every dense set `A` has vertex-induced edge weights on `G[A]` whenever `w` is vertex-induced
on every `K^p_2` of `G`. -/
theorem partite_dense_isVertexInducedOn [Fintype V] [DecidableRel G.Adj]
    (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2)) {A : Finset V} (hA : IsDenseSet G p A)
    {w : Sym2 V → ℝ} (hw : IsPartiteVertexInduced G p 2 w) :
    G.IsVertexInducedOn w A := by
  obtain ⟨_, H, _, _, hH, _⟩ := (isDenseSet_iff G p A).mp hA
  obtain ⟨r, hr⟩ :=
    (EquipartiteSubgraph.isVertexInduced_iff H w).mp ((isPartiteVertexInduced_def G p 2 w ▸ hw) H)
  exact (SimpleGraph.isVertexInducedOn_iff G w A).mpr ⟨r, partite_dense_potential hp hb hA hw hH hr⟩

/-- Any two `K^p_2` subgraphs (`3 ≤ p`) on the same vertex set have equal weight under any
`K^p_2`-vertex-induced edge weight `w`. -/
theorem dense_weight_eq [DecidableEq V] (hp : 3 ≤ p) {w : Sym2 V → ℝ}
    (hw : IsPartiteVertexInduced G p 2 w) {H₁ H₂ : G.EquipartiteSubgraph p 2}
    (hverts : H₁.verts = H₂.verts) : H₁.weight w = H₂.weight w := by
  obtain ⟨r₁, hr₁⟩ :=
    (EquipartiteSubgraph.isVertexInduced_iff H₁ w).mp ((isPartiteVertexInduced_def G p 2 w ▸ hw) H₁)
  obtain ⟨r₂, hr₂⟩ :=
    (EquipartiteSubgraph.isVertexInduced_iff H₂ w).mp ((isPartiteVertexInduced_def G p 2 w ▸ hw) H₂)
  rw [hr₁.weight_eq_sum_potential, hr₂.weight_eq_sum_potential, ← hverts]
  exact congrArg _ (Finset.sum_congr rfl fun v hv ↦ partite_dense_potential_eq hp hverts hr₁ hr₂ hv)

/-- Every `K^p_2` spanning a dense set `A` is unproblematic when `w` is vertex-induced on all
`K^p_2` subgraphs of `G`. -/
theorem isUnproblematicPartite_of_dense [DecidableEq V] (hp : 3 ≤ p) {A : Finset V}
    (hA : IsDenseSet G p A) {w : Sym2 V → ℝ} (hw : IsPartiteVertexInduced G p 2 w)
    {H : G.EquipartiteSubgraph p 2} (hH : H.verts = A) :
    IsUnproblematicPartite G w H := by
  obtain ⟨_, H₁, H₂, hne12, hH₁, hH₂⟩ := (isDenseSet_iff G p A).mp hA
  have ⟨H', hne', hH'⟩ : ∃ H' : G.EquipartiteSubgraph p 2, H' ≠ H ∧ H'.verts = A :=
    if h : H = H₁ then ⟨H₂, fun h2 ↦ hne12 (h.symm.trans h2.symm), hH₂⟩ else ⟨H₁, Ne.symm h, hH₁⟩
  refine (isUnproblematicPartite_iff G w H).mpr ⟨H', hne', ?_,
    (dense_weight_eq hp hw (hH.trans hH'.symm)).le⟩
  rw [hH, hH', Finset.inter_self]; exact hH ▸ H.verts_nonempty

/-- Every problematic `K^p_2` subgraph is vertex-disjoint from every dense set `A`. -/
theorem dense_disjoint_problematic [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2)) {A : Finset V} (hA : IsDenseSet G p A)
    {w : Sym2 V → ℝ} (hw : IsPartiteVertexInduced G p 2 w)
    {H : G.EquipartiteSubgraph p 2} (hprob : IsProblematicPartite G w H) :
    Disjoint H.verts A := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hH := dense_verts_eq_of_inter_nonempty hp hb hA (Finset.nonempty_iff_ne_empty.mpr hne)
  exact (isProblematicPartite_iff G w H).mp hprob (isUnproblematicPartite_of_dense hp hA hw hH)

/-- An edge finset `M` is a perfect matching of `G[C]` if every edge of `M` lies in `G[C]` and
every vertex of `C` is incident to exactly one edge of `M`. -/
def IsPerfectMatchingOn (G : SimpleGraph V) [DecidableEq V] (C : Finset V)
    (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ C) ∧ ∀ v ∈ C, SimpleGraph.edgeDegree M v = 1

/-- Definitional unfolding of `IsPerfectMatchingOn`. -/
theorem isPerfectMatchingOn_def (G : SimpleGraph V) [DecidableEq V] (C : Finset V)
    (M : Finset (Sym2 V)) : IsPerfectMatchingOn G C M =
      ((∀ e ∈ M, e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ C) ∧ ∀ v ∈ C, SimpleGraph.edgeDegree M v = 1) := rfl

/-- Characterization of `IsPerfectMatchingOn`. -/
@[simp, grind =]
theorem isPerfectMatchingOn_iff (G : SimpleGraph V) [DecidableEq V] (C : Finset V)
    (M : Finset (Sym2 V)) : IsPerfectMatchingOn G C M ↔
      (∀ e ∈ M, e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ C) ∧ ∀ v ∈ C, SimpleGraph.edgeDegree M v = 1 :=
  Iff.rfl

/-- Equivalent characterizations of when an edge subset `M ⊆ E(G[A])` incident to every vertex of
the core `C` of a dense set `A` covers every `K^p_2` spanning `A`. -/
theorem partite2_edges_tfae [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hb : IsBoundedGraph G (2 * p - 2)) {A : Finset V} (hA : IsDenseSet G p A)
    {M : Finset (Sym2 V)} (hM_sub : ∀ e ∈ M, e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ A)
    (hM_deg : ∀ v ∈ denseCore G p A, 1 ≤ SimpleGraph.edgeDegree M v) :
    let C := denseCore G p A
    List.TFAE
      [ ∀ H : G.EquipartiteSubgraph p 2, H.verts = A → (H.edges ∩ M).Nonempty,
        ¬ IsPerfectMatchingOn G C M,
        (∃ v ∈ C, 2 ≤ SimpleGraph.edgeDegree M v) ∨ (∃ e ∈ M, ∃ u ∈ e, u ∈ A \ C) ] := by
  intro C
  tfae_have 1 → 2 := by
    intro hcov hpm
    obtain ⟨hpmE, hpmDeg⟩ := (isPerfectMatchingOn_iff G C M).mp hpm
    obtain ⟨_, H₀, _, _, hH₀, _⟩ := (isDenseSet_iff G p A).mp hA
    let P : Finset (Finset V) := M.image Sym2.toFinset
    have hPcard : ∀ c ∈ P, c.card = 2 := fun c hc ↦ by
      obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hc
      exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hpmE e heM).1)
    have hPdisj : (P : Set (Finset V)).PairwiseDisjoint id := fun c₁ hc₁ c₂ hc₂ hne ↦ by
      obtain ⟨e₁, he₁M, rfl⟩ := Finset.mem_image.mp hc₁
      obtain ⟨e₂, he₂M, rfl⟩ := Finset.mem_image.mp hc₂
      have he12 : e₁ ≠ e₂ := fun h ↦ hne (congrArg Sym2.toFinset h)
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      have hx₁' := Sym2.mem_toFinset.mp hx₁; have hx₂' := Sym2.mem_toFinset.mp hx₂
      have h2 : 2 ≤ SimpleGraph.edgeDegree M x := by
        rw [SimpleGraph.edgeDegree_def, ← Finset.card_pair he12]
        exact Finset.card_le_card fun e he ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨he₁M, hx₁'⟩
          · exact Finset.mem_filter.mpr ⟨he₂M, hx₂'⟩
      have h1 := hpmDeg x ((hpmE e₁ he₁M).2 x hx₁'); omega
    have hPunion : P.biUnion id = C := by
      ext x; simp only [P, Finset.mem_biUnion, Finset.mem_image, id_eq]
      refine ⟨fun ⟨_, ⟨e, heM, rfl⟩, hx⟩ ↦ (hpmE e heM).2 x (Sym2.mem_toFinset.mp hx),
        fun hxC ↦ let ⟨e, heM, hxe⟩ := edgeDegree_pos_iff.mp (by rw [hpmDeg x hxC]; decide)
          ⟨e.toFinset, ⟨e, heM, rfl⟩, Sym2.mem_toFinset.mpr hxe⟩⟩
    obtain ⟨H, ⟨hHverts, hHclasses⟩, _⟩ :=
      (all_kpt_in_dense_subgraph hb hH₀).2 P hPcard hPdisj hPunion
    obtain ⟨e, he⟩ := hcov H hHverts
    have ⟨heH, heM⟩ := Finset.mem_inter.mp he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨c₁, hc₁, c₂, hc₂, hne12, hu₁, hv₂⟩ := EquipartiteSubgraph.mk_mem_edges.mp heH
      have hcM : s(u, v).toFinset ∈ H.classes :=
        hHclasses ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s(u, v), heM, rfl⟩)
      have h1 := H.eq_of_mem_classes hc₁ hcM hu₁ (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
      have h2 := H.eq_of_mem_classes hc₂ hcM hv₂ (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))
      exact hne12 (h1.trans h2.symm)
  tfae_have 2 → 3 := fun hnotpm ↦ by_contra fun hnot3 ↦ by
    push Not at hnot3
    exact hnotpm <| (isPerfectMatchingOn_iff G C M).mpr ⟨fun e heM ↦ ⟨(hM_sub e heM).1,
      fun x hxe ↦ by_contra fun hnotC ↦ hnot3.2 e heM x hxe
        (Finset.mem_sdiff.mpr ⟨(hM_sub e heM).2 x hxe, hnotC⟩)⟩,
      fun v hvC ↦ by have := hnot3.1 v hvC; have := hM_deg v hvC; omega⟩
  tfae_have 3 → 1 := by
    rintro (⟨v, hvC, hvdeg⟩ | ⟨e, heM, u, hue, huAC⟩) H hH
    · rw [SimpleGraph.edgeDegree_def] at hvdeg
      obtain ⟨e₁, he₁f, e₂, he₂f, he12⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (M.filter fun e ↦ v ∈ e).card)
      have ⟨he₁M, hve₁⟩ := Finset.mem_filter.mp he₁f; have ⟨he₂M, hve₂⟩ := Finset.mem_filter.mp he₂f
      obtain ⟨u₁, he₁eq⟩ := Sym2.mem_iff_exists.mp hve₁
      obtain ⟨u₂, he₂eq⟩ := Sym2.mem_iff_exists.mp hve₂
      have hu₁ne : v ≠ u₁ := G.ne_of_adj (by simpa [he₁eq] using (hM_sub e₁ he₁M).1)
      have hu₂ne : v ≠ u₂ := G.ne_of_adj (by simpa [he₂eq] using (hM_sub e₂ he₂M).1)
      have hu12 : u₁ ≠ u₂ := fun h ↦ he12 (he₁eq.trans (h ▸ he₂eq.symm))
      obtain ⟨cv, hcv, hvcv⟩ := EquipartiteSubgraph.mem_verts.mp (hH.symm ▸ denseCore_subset A hvC)
      have hnotboth : u₁ ∉ cv ∨ u₂ ∉ cv := by
        by_contra h; push Not at h
        exact not_mem_three_of_card_two (H.card_mem cv hcv) hu₁ne hu₂ne hu12 hvcv h.1 h.2
      have hcover : ∀ {e' : Sym2 V} {u' : V}, e' ∈ M → e' = s(v, u') → u' ∉ cv →
          (H.edges ∩ M).Nonempty := fun {e' u'} he'M he'eq hu'not ↦ by
        obtain ⟨cu, hcu, hu'cu⟩ := EquipartiteSubgraph.mem_verts.mp
          (hH.symm ▸ (hM_sub e' he'M).2 u' (he'eq ▸ Sym2.mem_mk_right v u'))
        exact ⟨e', Finset.mem_inter.mpr ⟨he'eq ▸ EquipartiteSubgraph.mk_mem_edges.mpr
          ⟨cv, hcv, cu, hcu, fun h ↦ hu'not (h ▸ hu'cu), hvcv, hu'cu⟩, he'M⟩⟩
      rcases hnotboth with h | h <;> [exact hcover he₁M he₁eq h; exact hcover he₂M he₂eq h]
    · obtain ⟨v, heq⟩ := Sym2.mem_iff_exists.mp hue
      have hadj : G.Adj u v := by simpa [heq] using (hM_sub e heM).1
      have ⟨huA, huNotC⟩ := Finset.mem_sdiff.mp huAC
      obtain ⟨cu, hcu, hucu⟩ := EquipartiteSubgraph.mem_verts.mp (hH.symm ▸ huA)
      obtain ⟨cv, hcv, hvcv⟩ := EquipartiteSubgraph.mem_verts.mp
        (hH.symm ▸ (hM_sub e heM).2 v (heq ▸ Sym2.mem_mk_right u v))
      have hne : cu ≠ cv := fun h ↦
        huNotC ((mem_denseCore_iff_class_adj hb hH hcu hucu).mpr ⟨v, h ▸ hvcv, hadj⟩)
      exact ⟨e, Finset.mem_inter.mpr ⟨heq ▸ EquipartiteSubgraph.mk_mem_edges.mpr
        ⟨cu, hcu, cv, hcv, hne, hucu, hvcv⟩, heM⟩⟩
  tfae_finish

end DenseStructure

section UnproblematicCoveringTwo

variable {V : Type*} {G : SimpleGraph V} {p : ℕ}

/-- Single-step unproblematic covering lemma for `q = 2` outside dense sets: any co-`(2*p-2)`-
matching leaving an unproblematic non-dense `K^p_2` `H` uncovered can be modified without
increasing weight to cover `H` and preserve all previously covered `K^p_2` subgraphs. -/
theorem partite_two_removing_unproblematic [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2)) (w : Sym2 V → ℝ)
    {M : Finset (Sym2 V)} (hM : G.IsCoTMatching (2 * p - 2) M)
    {H : G.EquipartiteSubgraph p 2} (huncov : ¬ (H.edges ∩ M).Nonempty)
    (hunp : IsUnproblematicPartite G w H) (hnd : ¬ IsDenseSet G p H.verts) :
    ∃ N : Finset (Sym2 V),
      G.IsCoTMatching (2 * p - 2) N ∧
      SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M ∧
      (H.edges ∩ N).Nonempty ∧
      ∀ H'' : G.EquipartiteSubgraph p 2, (H''.edges ∩ M).Nonempty → (H''.edges ∩ N).Nonempty := by
  obtain ⟨H', hne, hinter, hwt⟩ := (isUnproblematicPartite_iff G w H).mp hunp
  rcases partite_two_overlap hp hb hne.symm hinter with ⟨hv1, _, hc1⟩ | ⟨hveq, _⟩
  · have ht : (p - 1) * 2 = 2 * p - 2 := by omega
    rw [← ht] at hb hM ⊢
    exact partite_removing_of_one_class_diff hp le_rfl hb w hM huncov hwt hv1 hc1
  · exact absurd ((isDenseSet_iff G p H.verts).mpr
      ⟨by rw [H.card_verts]; omega, H, H', hne.symm, rfl, hveq.symm⟩) hnd

/-- For `3 ≤ p` and `q = 2`, any co-`(2*p-2)`-matching covering every problematic `K^p_2` and
every `K^p_2` in a dense set extends to a `K^p_2`-covering co-`(2*p-2)`-matching of weight at
most `edgeSetWeight w M`. -/
theorem partite_two_extend_to_covering [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2)) (w : Sym2 V → ℝ)
    {M : Finset (Sym2 V)} (hM : G.IsCoTMatching (2 * p - 2) M)
    (hcov : ∀ H : G.EquipartiteSubgraph p 2,
      IsProblematicPartite G w H ∨ IsDenseSet G p H.verts → (H.edges ∩ M).Nonempty) :
    ∃ N : Finset (Sym2 V),
      G.IsPartiteCoveringCoTMatching p 2 (2 * p - 2) N ∧
      SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M :=
  partite_extend_to_covering_of_step w (fun H ↦ IsProblematicPartite G w H ∨ IsDenseSet G p H.verts)
    (fun _ hM' H huncov hnotP ↦ by
      rw [not_or] at hnotP
      exact partite_two_removing_unproblematic hp hb w hM' huncov
        (not_not.mp ((isProblematicPartite_iff G w H).not.mp hnotP.1)) hnotP.2)
    _ M hM hcov le_rfl

end UnproblematicCoveringTwo

end Papers.arxiv_2405_00429
