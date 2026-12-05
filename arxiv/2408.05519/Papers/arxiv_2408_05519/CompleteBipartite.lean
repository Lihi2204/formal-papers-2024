module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyam Guragain, Ravi Srivastava, "$k$-edge
   geodetic graphs", arXiv:2408.05519, https://arxiv.org/abs/2408.05519. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2408_05519.Defs
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Complete Bipartite Graphs for $k$-Edge Geodeticity (`arXiv:2408.05519`)

Exact edge geodetic dimensions and maximum geodesic generator numbers for complete bipartite graphs
$K_{n,m}$, built using standard Lean axioms on `Papers.arxiv_2408_05519.Defs`.

## Main declarations

* `isExactEdgeGeodetic_completeBipartiteGraph`: every finite nonempty complete bipartite graph
  other than $K_{1,1}$ is $[2]$-edge geodetic.
* `geodesicGenNum_completeBipartiteGraph`, `maxGeodesicGenNum_completeBipartiteGraph`:
  $|\mathrm{gen}(K_{n,m})| = \lceil mn / 2 \rceil$ away from $K_{1,1}$.
* `isExactEdgeGeodetic_completeBipartiteGraph_fin`, `geodesicGenNum_completeBipartiteGraph_fin`,
  `maxGeodesicGenNum_completeBipartiteGraph_fin`: `Fin n`/`Fin m` specializations.
* `isExactEdgeGeodetic_completeBipartiteGraph_unit`, `geodesicGenNum_completeBipartiteGraph_unit`,
  `maxGeodesicGenNum_completeBipartiteGraph_unit`: the degenerate $K_{1,1}$ case.

## Source correspondence

* `main.tex` (`arXiv:2408.05519`):
  * Lines 108–125 ($K_{n,m}$ is $[2]$-edge geodetic unless $n = m = 1$, with
    $|\mathrm{gen}(K_{n,m})| = \lceil mn / 2 \rceil$).

## Formalization Notes

None (minor display-formula omission in Case III of the proof of the $K_{n,m}$ theorem does not
affect the theorem statement).
-/

public section

namespace Papers.arxiv_2408_05519

open SimpleGraph

/-! ### Complete Bipartite Graphs `completeBipartiteGraph V W` -/

section CompleteBipartite

variable {V W : Type*}

private def completeBipartiteGraphComm (V W : Type*) :
    completeBipartiteGraph V W ≃g completeBipartiteGraph W V where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' {x y} := by
    rcases x with u | v <;> rcases y with u' | v' <;> simp

private def twoGeodesicLeft (V W : Type*) (u₁ u₂ : V) (v : W) :
    (completeBipartiteGraph V W).Walk (Sum.inl u₁) (Sum.inl u₂) :=
  Walk.cons (by simp : (completeBipartiteGraph V W).Adj (Sum.inl u₁) (Sum.inr v))
    (Walk.cons (by simp : (completeBipartiteGraph V W).Adj (Sum.inr v) (Sum.inl u₂)) Walk.nil)

private def twoGeodesicRight (V W : Type*) (v₁ v₂ : W) (u : V) :
    (completeBipartiteGraph V W).Walk (Sum.inr v₁) (Sum.inr v₂) :=
  Walk.cons (by simp : (completeBipartiteGraph V W).Adj (Sum.inr v₁) (Sum.inl u))
    (Walk.cons (by simp : (completeBipartiteGraph V W).Adj (Sum.inl u) (Sum.inr v₂)) Walk.nil)

private lemma twoGeodesicLeft_isKGeodesic {u₁ u₂ : V} (hne : u₁ ≠ u₂) (v : W) :
    IsKGeodesic (twoGeodesicLeft V W u₁ u₂ v) 2 := by
  rw [isKGeodesic_iff]
  refine ⟨?_, by simp [twoGeodesicLeft]⟩
  rw [Walk.isGeodesic_iff]
  have hle : (completeBipartiteGraph V W).dist (Sum.inl u₁) (Sum.inl u₂) ≤ 2 :=
    (dist_le (twoGeodesicLeft V W u₁ u₂ v)).trans_eq (by simp [twoGeodesicLeft])
  have hpos : 0 < (completeBipartiteGraph V W).dist (Sum.inl u₁) (Sum.inl u₂) :=
    Reachable.pos_dist_of_ne ⟨twoGeodesicLeft V W u₁ u₂ v⟩ (by simp [hne])
  have hne1 : (completeBipartiteGraph V W).dist (Sum.inl u₁) (Sum.inl u₂) ≠ 1 := by
    intro h1
    have hadj := dist_eq_one_iff_adj.mp h1
    simp at hadj
  have hlen : (twoGeodesicLeft V W u₁ u₂ v).length = 2 := by simp [twoGeodesicLeft]
  omega

private lemma twoGeodesicRight_isKGeodesic {v₁ v₂ : W} (hne : v₁ ≠ v₂) (u : V) :
    IsKGeodesic (twoGeodesicRight V W v₁ v₂ u) 2 := by
  rw [isKGeodesic_iff]
  refine ⟨?_, by simp [twoGeodesicRight]⟩
  rw [Walk.isGeodesic_iff]
  have hle : (completeBipartiteGraph V W).dist (Sum.inr v₁) (Sum.inr v₂) ≤ 2 :=
    (dist_le (twoGeodesicRight V W v₁ v₂ u)).trans_eq (by simp [twoGeodesicRight])
  have hpos : 0 < (completeBipartiteGraph V W).dist (Sum.inr v₁) (Sum.inr v₂) :=
    Reachable.pos_dist_of_ne ⟨twoGeodesicRight V W v₁ v₂ u⟩ (by simp [hne])
  have hne1 : (completeBipartiteGraph V W).dist (Sum.inr v₁) (Sum.inr v₂) ≠ 1 := by
    intro h1
    have hadj := dist_eq_one_iff_adj.mp h1
    simp at hadj
  have hlen : (twoGeodesicRight V W v₁ v₂ u).length = 2 := by simp [twoGeodesicRight]
  omega

private lemma completeBipartiteGraph_dist_le_two [Nonempty V] [Nonempty W]
    (x y : V ⊕ W) : (completeBipartiteGraph V W).dist x y ≤ 2 := by
  rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂
  · exact (dist_le (twoGeodesicLeft V W u₁ u₂ (Classical.arbitrary W))).trans_eq
      (by simp [twoGeodesicLeft])
  · exact (dist_le (Walk.cons
      (by simp : (completeBipartiteGraph V W).Adj (Sum.inl u₁) (Sum.inr v₂)) Walk.nil)).trans
      (by simp)
  · exact (dist_le (Walk.cons
      (by simp : (completeBipartiteGraph V W).Adj (Sum.inr v₁) (Sum.inl u₂)) Walk.nil)).trans
      (by simp)
  · exact (dist_le (twoGeodesicRight V W v₁ v₂ (Classical.arbitrary V))).trans_eq
      (by simp [twoGeodesicRight])

/-- Except for $K_{1,1}$, every finite nonempty complete bipartite graph is $[2]$-edge
geodetic. -/
theorem isExactEdgeGeodetic_completeBipartiteGraph [Fintype V] [Fintype W]
    (hV : 1 ≤ Fintype.card V) (hW : 1 ≤ Fintype.card W)
    (hne : ¬ (Fintype.card V = 1 ∧ Fintype.card W = 1)) :
    IsExactEdgeGeodetic (completeBipartiteGraph V W) 2 := by
  have hneV : Nonempty V := Fintype.card_pos_iff.mp hV
  have hneW : Nonempty W := Fintype.card_pos_iff.mp hW
  rw [isExactEdgeGeodetic_iff, isEdgeGeodetic_iff]
  refine ⟨fun e he ↦ ?_, fun h3 ↦ ?_⟩
  · induction e using Sym2.ind with | _ x y =>
    have hxy : (completeBipartiteGraph V W).Adj x y :=
      (completeBipartiteGraph V W).mem_edgeSet.mp he
    have hcover : ∀ (u : V) (v : W),
        ∃ (a b : V ⊕ W) (p : (completeBipartiteGraph V W).Walk a b),
          IsKGeodesic p 2 ∧ s(Sum.inl u, Sum.inr v) ∈ p.edges := by
      intro u v
      by_cases hV2 : 2 ≤ Fintype.card V
      · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨u', hu'⟩ := exists_ne u
        exact ⟨_, _, twoGeodesicLeft V W u u' v, twoGeodesicLeft_isKGeodesic hu'.symm v,
          by simp [twoGeodesicLeft]⟩
      · have hW2 : 2 ≤ Fintype.card W := by omega
        have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨v', hv'⟩ := exists_ne v
        refine ⟨_, _, twoGeodesicRight V W v' v u, twoGeodesicRight_isKGeodesic hv' u, ?_⟩
        simp [twoGeodesicRight]
    rcases x with u | v <;> rcases y with u' | v'
    · simp at hxy
    · exact hcover u v'
    · rw [Sym2.eq_swap]; exact hcover u' v
    · simp at hxy
  · obtain ⟨u₀⟩ := hneV
    obtain ⟨v₀⟩ := hneW
    rw [isEdgeGeodetic_iff] at h3
    obtain ⟨x, y, p, hp, -⟩ := h3 s(Sum.inl u₀, Sum.inr v₀) (by simp)
    have hd : (completeBipartiteGraph V W).dist x y = 3 := hp.dist_eq
    have hle := @completeBipartiteGraph_dist_le_two V W ⟨u₀⟩ ⟨v₀⟩ x y
    omega

private lemma card_edgeFinset_completeBipartiteGraph [Fintype V] [Fintype W]
    [Fintype (completeBipartiteGraph V W).edgeSet] :
    (completeBipartiteGraph V W).edgeFinset.card = Fintype.card V * Fintype.card W := by
  classical
  let f : V × W → Sym2 (V ⊕ W) := fun p ↦ s(Sum.inl p.1, Sum.inr p.2)
  have hf_inj : Function.Injective f := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    simp only [f, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact (Sum.inl_ne_inr h1).elim
  have himg : Finset.univ.image f = (completeBipartiteGraph V W).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_edgeFinset, Prod.exists, f]
    constructor
    · rintro ⟨u, v, h⟩
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rintro hxy
      rcases x with u | v <;> rcases y with u' | v' <;> simp at hxy
      · exact ⟨u, v', rfl⟩
      · exact ⟨u', v, Sym2.eq_swap⟩
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod]

private lemma geodesicGenNum_completeBipartiteGraph_fin_even_left (a m : ℕ) :
    geodesicGenNum (completeBipartiteGraph (Fin (2 * a)) (Fin m)) 2 ≤ a * m := by
  classical
  let g : Fin a × Fin m → (completeBipartiteGraph (Fin (2 * a)) (Fin m)).Subgraph :=
    fun ⟨i, j⟩ ↦
      (twoGeodesicLeft (Fin (2 * a)) (Fin m) ⟨2 * i.val, by omega⟩
        ⟨2 * i.val + 1, by omega⟩ j).toSubgraph
  let S : Finset ((completeBipartiteGraph (Fin (2 * a)) (Fin m)).Subgraph) := Finset.univ.image g
  have hcov : IsKGeodesicEdgeCover (completeBipartiteGraph (Fin (2 * a)) (Fin m)) 2
      (S : Set _) := by
    rw [isKGeodesicEdgeCover_iff]
    refine ⟨fun H hH ↦ ?_, fun e he ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hH
      obtain ⟨⟨i, j⟩, -, rfl⟩ := hH
      rw [isKGeodesicSubgraph_iff]
      exact ⟨_, _, _, twoGeodesicLeft_isKGeodesic (by simp [Fin.ext_iff]) j, rfl⟩
    · induction e using Sym2.ind with | _ x y =>
      have hxy := (completeBipartiteGraph _ _).mem_edgeSet.mp he
      suffices hpair : ∀ (u : Fin (2 * a)) (v : Fin m),
          ∃ p ∈ S, s(Sum.inl u, Sum.inr v) ∈ p.edgeSet by
        rcases x with u | v <;> rcases y with u' | v'
        · simp at hxy
        · exact hpair u v'
        · rw [Sym2.eq_swap]; exact hpair u' v
        · simp at hxy
      intro u v
      let i : Fin a := ⟨u.val / 2, by omega⟩
      refine ⟨g (i, v),
        Finset.mem_coe.mpr (Finset.mem_image_of_mem g (Finset.mem_univ (i, v))), ?_⟩
      rw [Walk.mem_edges_toSubgraph]
      simp only [twoGeodesicLeft]
      by_cases heven : u.val % 2 = 0
      · have hu : u = ⟨2 * i.val, by omega⟩ := Fin.ext (by dsimp; simp [i]; omega)
        rw [hu]
        simp
      · have hu : u = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by dsimp; simp [i]; omega)
        rw [hu]
        simp
  exact (geodesicGenNum_le_of_isKGeodesicEdgeCover hcov).trans
    (Finset.card_image_le.trans_eq (by simp))

private lemma geodesicGenNum_completeBipartiteGraph_fin_odd_odd (a b : ℕ) (hb : 1 ≤ b) :
    geodesicGenNum (completeBipartiteGraph (Fin (2 * a + 1)) (Fin (2 * b + 1))) 2 ≤
      a * (2 * b + 1) + b + 1 := by
  classical
  let g₁ : Fin a × Fin (2 * b + 1) →
      (completeBipartiteGraph (Fin (2 * a + 1)) (Fin (2 * b + 1))).Subgraph :=
    fun ⟨i, j⟩ ↦
      (twoGeodesicLeft (Fin (2 * a + 1)) (Fin (2 * b + 1)) ⟨2 * i.val, by omega⟩
        ⟨2 * i.val + 1, by omega⟩ j).toSubgraph
  let g₂ : Fin b →
      (completeBipartiteGraph (Fin (2 * a + 1)) (Fin (2 * b + 1))).Subgraph :=
    fun j ↦
      (twoGeodesicRight (Fin (2 * a + 1)) (Fin (2 * b + 1)) ⟨2 * j.val, by omega⟩
        ⟨2 * j.val + 1, by omega⟩ ⟨2 * a, by omega⟩).toSubgraph
  let H_last :=
    (twoGeodesicRight (Fin (2 * a + 1)) (Fin (2 * b + 1)) ⟨2 * b - 1, by omega⟩
      ⟨2 * b, by omega⟩ ⟨2 * a, by omega⟩).toSubgraph
  let S : Finset ((completeBipartiteGraph (Fin (2 * a + 1)) (Fin (2 * b + 1))).Subgraph) :=
    insert H_last (Finset.univ.image g₁ ∪ Finset.univ.image g₂)
  have hcov : IsKGeodesicEdgeCover (completeBipartiteGraph (Fin (2 * a + 1)) (Fin (2 * b + 1))) 2
      (S : Set _) := by
    rw [isKGeodesicEdgeCover_iff]
    refine ⟨fun H hH ↦ ?_, fun e he ↦ ?_⟩
    · simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and] at hH
      rw [isKGeodesicSubgraph_iff]
      rcases hH with rfl | ⟨⟨i, j⟩, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨_, _, _, twoGeodesicRight_isKGeodesic (by simp [Fin.ext_iff]; omega) _, rfl⟩
      · exact ⟨_, _, _, twoGeodesicLeft_isKGeodesic (by simp [Fin.ext_iff]) j, rfl⟩
      · exact ⟨_, _, _, twoGeodesicRight_isKGeodesic (by simp [Fin.ext_iff]) _, rfl⟩
    · induction e using Sym2.ind with | _ x y =>
      have hxy := (completeBipartiteGraph _ _).mem_edgeSet.mp he
      suffices hpair : ∀ (u : Fin (2 * a + 1)) (v : Fin (2 * b + 1)),
          ∃ p ∈ S, s(Sum.inl u, Sum.inr v) ∈ p.edgeSet by
        rcases x with u | v <;> rcases y with u' | v'
        · simp at hxy
        · exact hpair u v'
        · rw [Sym2.eq_swap]; exact hpair u' v
        · simp at hxy
      intro u v
      by_cases hu : u.val < 2 * a
      · let i : Fin a := ⟨u.val / 2, by omega⟩
        refine ⟨g₁ (i, v), ?_, ?_⟩
        · simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
            Finset.mem_univ, true_and]
          right; left; exact ⟨(i, v), rfl⟩
        · rw [Walk.mem_edges_toSubgraph]
          simp only [twoGeodesicLeft]
          by_cases heven : u.val % 2 = 0
          · have hu' : u = ⟨2 * i.val, by omega⟩ := Fin.ext (by dsimp; simp [i]; omega)
            rw [hu']; simp
          · have hu' : u = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by dsimp; simp [i]; omega)
            rw [hu']; simp
      · have hu_lt : u.val < 2 * a + 1 := u.isLt
        have hu_eq : u = ⟨2 * a, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hu_eq]
        by_cases hv : v.val < 2 * b
        · let j : Fin b := ⟨v.val / 2, by omega⟩
          refine ⟨g₂ j, ?_, ?_⟩
          · simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
              Finset.mem_univ, true_and]
            right; right; exact ⟨j, rfl⟩
          · rw [Walk.mem_edges_toSubgraph]
            simp only [twoGeodesicRight]
            by_cases heven : v.val % 2 = 0
            · have hv' : v = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp; simp [j]; omega)
              rw [hv']; simp
            · have hv' : v = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp; simp [j]; omega)
              rw [hv']; simp
        · have hv_lt : v.val < 2 * b + 1 := v.isLt
          have hv_eq : v = ⟨2 * b, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hv_eq]
          refine ⟨H_last, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
          rw [Walk.mem_edges_toSubgraph]
          simp [twoGeodesicRight]
  have hcard : S.card ≤ a * (2 * b + 1) + b + 1 := by
    calc S.card ≤ (Finset.univ.image g₁ ∪ Finset.univ.image g₂).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (Finset.univ.image g₁).card + (Finset.univ.image g₂).card + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ (Finset.univ : Finset (Fin a × Fin (2 * b + 1))).card +
          (Finset.univ : Finset (Fin b)).card + 1 :=
        Nat.add_le_add_right (Nat.add_le_add Finset.card_image_le Finset.card_image_le) 1
      _ = a * (2 * b + 1) + b + 1 := by simp
  exact (geodesicGenNum_le_of_isKGeodesicEdgeCover hcov).trans hcard

/-- For any finite nonempty complete bipartite graph except $K_{1,1}$, the $2$-geodesic
generator number equals `(Fintype.card V * Fintype.card W + 1) / 2`. -/
theorem geodesicGenNum_completeBipartiteGraph [Fintype V] [Fintype W]
    (hV : 1 ≤ Fintype.card V) (hW : 1 ≤ Fintype.card W)
    (hne : ¬ (Fintype.card V = 1 ∧ Fintype.card W = 1)) :
    geodesicGenNum (completeBipartiteGraph V W) 2 =
      (Fintype.card V * Fintype.card W + 1) / 2 := by
  refine le_antisymm ?_ ?_
  · let n := Fintype.card V
    let m := Fintype.card W
    let iso : completeBipartiteGraph V W ≃g completeBipartiteGraph (Fin n) (Fin m) :=
      completeBipartiteGraphCongr (Fintype.equivFin V) (Fintype.equivFin W)
    rw [iso_geodesicGenNum_eq iso]
    by_cases hn_even : n % 2 = 0
    · obtain ⟨a, ha⟩ : ∃ a, n = 2 * a := ⟨n / 2, by omega⟩
      have iso_a : completeBipartiteGraph (Fin n) (Fin m) ≃g
          completeBipartiteGraph (Fin (2 * a)) (Fin m) :=
        completeBipartiteGraphCongr (finCongr ha) (Equiv.refl _)
      rw [iso_geodesicGenNum_eq iso_a]
      have hle := geodesicGenNum_completeBipartiteGraph_fin_even_left a m
      have hnm : n * m = 2 * (a * m) := by rw [ha]; ring
      have hdiv : (n * m + 1) / 2 = a * m := by rw [hnm]; omega
      exact hle.trans_eq hdiv.symm
    · by_cases hm_even : m % 2 = 0
      · obtain ⟨b, hb⟩ : ∃ b, m = 2 * b := ⟨m / 2, by omega⟩
        have iso_b : completeBipartiteGraph (Fin n) (Fin m) ≃g
            completeBipartiteGraph (Fin (2 * b)) (Fin n) :=
          (completeBipartiteGraphComm (Fin n) (Fin m)).trans
            (completeBipartiteGraphCongr (finCongr hb) (Equiv.refl _))
        rw [iso_geodesicGenNum_eq iso_b]
        have hle := geodesicGenNum_completeBipartiteGraph_fin_even_left b n
        have hnm : n * m = 2 * (b * n) := by rw [hb]; ring
        have hdiv : (n * m + 1) / 2 = b * n := by rw [hnm]; omega
        exact hle.trans_eq hdiv.symm
      · obtain ⟨a, ha⟩ : ∃ a, n = 2 * a + 1 := ⟨n / 2, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, m = 2 * b + 1 := ⟨m / 2, by omega⟩
        by_cases hb1 : 1 ≤ b
        · have iso_ab : completeBipartiteGraph (Fin n) (Fin m) ≃g
              completeBipartiteGraph (Fin (2 * a + 1)) (Fin (2 * b + 1)) :=
            completeBipartiteGraphCongr (finCongr ha) (finCongr hb)
          rw [iso_geodesicGenNum_eq iso_ab]
          have hle := geodesicGenNum_completeBipartiteGraph_fin_odd_odd a b hb1
          have hnm : (n * m + 1) / 2 = a * (2 * b + 1) + b + 1 := by
            rw [ha, hb]; ring_nf; omega
          exact hle.trans_eq hnm.symm
        · have hb0 : b = 0 := by omega
          have hm1 : m = 1 := by omega
          have ha1 : 1 ≤ a := by omega
          have iso_ba : completeBipartiteGraph (Fin n) (Fin m) ≃g
              completeBipartiteGraph (Fin (2 * 0 + 1)) (Fin (2 * a + 1)) :=
            (completeBipartiteGraphComm (Fin n) (Fin m)).trans
              (completeBipartiteGraphCongr (finCongr hm1) (finCongr ha))
          rw [iso_geodesicGenNum_eq iso_ba]
          have hle := geodesicGenNum_completeBipartiteGraph_fin_odd_odd 0 a ha1
          have hnm : (n * m + 1) / 2 = 0 * (2 * a + 1) + a + 1 := by
            rw [ha, hm1]; omega
          exact hle.trans_eq hnm.symm
  · classical
    have hlb := ceil_div_le_geodesicGenNum (G := completeBipartiteGraph V W) (k := 2)
      (by decide) (isExactEdgeGeodetic_completeBipartiteGraph hV hW hne).isEdgeGeodetic
    rw [card_edgeFinset_completeBipartiteGraph] at hlb
    simpa [Nat.add_assoc] using hlb

/-- Maximum geodesic generator number of `completeBipartiteGraph V W` (except $K_{1,1}$). -/
theorem maxGeodesicGenNum_completeBipartiteGraph [Fintype V] [Fintype W]
    (hV : 1 ≤ Fintype.card V) (hW : 1 ≤ Fintype.card W)
    (hne : ¬ (Fintype.card V = 1 ∧ Fintype.card W = 1)) :
    maxGeodesicGenNum (completeBipartiteGraph V W) =
      (Fintype.card V * Fintype.card W + 1) / 2 := by
  rw [(isExactEdgeGeodetic_completeBipartiteGraph hV hW hne).maxGeodesicGenNum_eq,
    geodesicGenNum_completeBipartiteGraph hV hW hne]

/-- Specialization of `isExactEdgeGeodetic_completeBipartiteGraph` to `Fin n` and `Fin m`. -/
theorem isExactEdgeGeodetic_completeBipartiteGraph_fin {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hne : ¬ (n = 1 ∧ m = 1)) :
    IsExactEdgeGeodetic (completeBipartiteGraph (Fin n) (Fin m)) 2 :=
  isExactEdgeGeodetic_completeBipartiteGraph (by simpa using hn) (by simpa using hm)
    (by simpa using hne)

/-- Specialization of `geodesicGenNum_completeBipartiteGraph` to `Fin n` and `Fin m`. -/
theorem geodesicGenNum_completeBipartiteGraph_fin {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hne : ¬ (n = 1 ∧ m = 1)) :
    geodesicGenNum (completeBipartiteGraph (Fin n) (Fin m)) 2 = (n * m + 1) / 2 := by
  simpa using geodesicGenNum_completeBipartiteGraph (V := Fin n) (W := Fin m)
    (by simpa using hn) (by simpa using hm) (by simpa using hne)

/-- Specialization of `maxGeodesicGenNum_completeBipartiteGraph` to `Fin n` and `Fin m`. -/
theorem maxGeodesicGenNum_completeBipartiteGraph_fin {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hne : ¬ (n = 1 ∧ m = 1)) :
    maxGeodesicGenNum (completeBipartiteGraph (Fin n) (Fin m)) = (n * m + 1) / 2 := by
  rw [(isExactEdgeGeodetic_completeBipartiteGraph_fin hn hm hne).maxGeodesicGenNum_eq,
    geodesicGenNum_completeBipartiteGraph_fin hn hm hne]

/-- Degenerate `n = m = 1` case: $K_{1,1}$ is $[1]$-edge geodetic. -/
theorem isExactEdgeGeodetic_completeBipartiteGraph_unit :
    IsExactEdgeGeodetic (completeBipartiteGraph (Fin 1) (Fin 1)) 1 := by
  rw [isExactEdgeGeodetic_iff]
  refine ⟨isEdgeGeodetic_one _, ?_⟩
  exact not_isEdgeGeodetic_of_card_le ⟨s(Sum.inl 0, Sum.inr 0), by simp⟩ (by simp)

/-- For $K_{1,1}$, the $1$-geodesic generator number is `1`. -/
theorem geodesicGenNum_completeBipartiteGraph_unit :
    geodesicGenNum (completeBipartiteGraph (Fin 1) (Fin 1)) 1 = 1 := by
  classical
  rw [geodesicGenNum_one_eq_card_edgeFinset, card_edgeFinset_completeBipartiteGraph]
  decide

/-- For $K_{1,1}$, the maximum geodesic generator number is `1`. -/
theorem maxGeodesicGenNum_completeBipartiteGraph_unit :
    maxGeodesicGenNum (completeBipartiteGraph (Fin 1) (Fin 1)) = 1 := by
  rw [isExactEdgeGeodetic_completeBipartiteGraph_unit.maxGeodesicGenNum_eq,
    geodesicGenNum_completeBipartiteGraph_unit]

end CompleteBipartite

end Papers.arxiv_2408_05519
