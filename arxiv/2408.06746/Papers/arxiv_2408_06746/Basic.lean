module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dian Kastika Syofyan, Suhadi Wido Saputro, Edy Tri Baskoro, and Ira Apni Purwasih,
"On the locating-chromatic number of corona product of graphs", arXiv:2408.06746 (2024-08-13),
https://arxiv.org/abs/2408.06746. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.LocatingChromatic

/-!
# Preliminaries for Locating-Chromatic Numbers of Corona Products

Paper-level preliminaries for the formalization of Dian Kastika Syofyan, Suhadi Wido Saputro,
Edy Tri Baskoro, and Ira Apni Purwasih, *On the locating-chromatic number of corona product of
graphs* (`locating_corona.tex`, `arXiv:2408.06746`):

1. **Section 1 metric twin separation**: `ne_of_dist_eq` in natural-number graph
   distance `G.dist`, together with
   `add_one_le_locatingChromaticNumber_of_le_ncard_leafNeighbors` for Corollary `\label{ColA}`.
2. **Adjacency-witness locating criterion**: `isLocatingColoring_of_adj_color` and
   `one_lt_colorClassEDist_of_not_adj`, reducing distinctness of color codes for monochromatic
   vertex pairs to existence of a color appearing in the neighborhood of one vertex and absent from
   the closed neighborhood of the other.
3. **Connected-component metric preservation**: `edist_toSimpleGraph_eq`, proving that distances in
   an induced connected component `C.toSimpleGraph` agree identically with ambient distances in `H`.

## Main declarations

- `Papers.arxiv_2408_06746.ne_of_dist_eq`
- `Papers.arxiv_2408_06746.add_one_le_locatingChromaticNumber_of_le_ncard_leafNeighbors`
- `Papers.arxiv_2408_06746.one_lt_colorClassEDist_of_not_adj`
- `Papers.arxiv_2408_06746.isLocatingColoring_of_adj_color`
- `Papers.arxiv_2408_06746.edist_toSimpleGraph_eq`

## Source correspondence

- Section 1, Lemma (`\label{lema}`, `locating_corona.tex` L88–90):
  `Papers.arxiv_2408_06746.ne_of_dist_eq`.
- Section 1, Corollary (`\label{ColA}`, `locating_corona.tex` L92–94):
  `Papers.arxiv_2408_06746.add_one_le_locatingChromaticNumber_of_le_ncard_leafNeighbors`.

## Formalization Notes

None in this module (Section 2–3 proof-step discrepancies are documented in `GeneralCorona.lean`,
`TreeCorona.lean`, and `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2408_06746

open SimpleGraph

/-! ### 1. Section 1 Preliminaries (`\label{lema}` and `\label{ColA}`) -/

section SectionOne

variable {V α : Type*}

/-- **Metric twin color separation**: in a connected graph `G`, if two distinct
vertices `u ≠ v` have equal graph distances `G.dist u w = G.dist v w` to every vertex
`w ∉ {u, v}`, then every locating coloring assigns them distinct colors. -/
theorem ne_of_dist_eq {G : SimpleGraph V} (hG : G.Connected) {c : V → α}
    (hc : G.IsLocatingColoring c) {u v : V} (huv : u ≠ v)
    (hdist : ∀ w : V, w ≠ u → w ≠ v → G.dist u w = G.dist v w) : c u ≠ c v := by
  refine hc.ne_of_edist_eq huv fun w hwu hwv ↦ ?_
  rw [← (hG u w).coe_dist_eq_edist, ← (hG v w).coe_dist_eq_edist, hdist w hwu hwv]

/-- **Leaf-neighbor lower bound**: if a finite connected graph `G` has a vertex
`v` adjacent to at least `k` leaf vertices (endpoints) of `G`, then
`k + 1 ≤ G.locatingChromaticNumber`. -/
theorem add_one_le_locatingChromaticNumber_of_le_ncard_leafNeighbors [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {v : V} {k : ℕ}
    (hk : k ≤ (G.leafNeighbors v).ncard) : k + 1 ≤ G.locatingChromaticNumber :=
  (Nat.add_le_add_right hk 1).trans (hG.ncard_leafNeighbors_add_one_le_locatingChromaticNumber v)

end SectionOne

/-! ### 2. Adjacency-Witness Criterion for Locating Colorings -/

section AdjacencyCriterion

variable {V α : Type*}

/-- If a vertex `v` is neither colored `a` nor adjacent to any vertex of color `a`, then its
extended distance to the color class of `a` is strictly greater than `1`. -/
theorem one_lt_colorClassEDist_of_not_adj {G : SimpleGraph V} {c : V → α} {v : V} {a : α}
    (hva : c v ≠ a) (hnbr : ∀ w : V, G.Adj v w → c w ≠ a) :
    1 < G.colorClassEDist c v a := by
  refine lt_of_le_of_ne (one_le_colorClassEDist_of_ne hva) (fun h1 ↦ ?_)
  have h1' : G.colorClassEDist c v a = 1 := h1.symm
  rw [colorClassEDist_def] at h1'
  have hmem : (1 : ℕ∞) ∈ G.edist v '' {u : V | c u = a} := by
    by_contra hnot
    have hge2 : 2 ≤ sInf (G.edist v '' {u : V | c u = a}) := by
      refine le_sInf ?_
      rintro d ⟨u, hu, rfl⟩
      have hvu : v ≠ u := fun h ↦ hva (h ▸ hu)
      have hne1 : G.edist v u ≠ 1 := fun h1u ↦
        hnbr u (edist_eq_one_iff_adj.mp h1u) hu
      have hpos : 0 < G.edist v u := edist_pos_of_ne hvu
      have h1lt : (1 : ℕ∞) < G.edist v u :=
        lt_of_le_of_ne (Order.one_le_iff_pos.mpr hpos) hne1.symm
      exact Order.add_one_le_of_lt h1lt
    rw [h1'] at hge2
    exact absurd hge2 (by decide)
  obtain ⟨u, hu, hed⟩ := hmem
  exact hnbr u (edist_eq_one_iff_adj.mp hed) hu

/-- **Neighborhood color-code separation criterion**: if `c` is a proper coloring of `G` and every
pair of distinct monochromatic vertices `u ≠ v` (`c u = c v`) can be separated by a color `a`
adjacent to one vertex and absent from the open neighborhood of the other (with `c u ≠ a`), then
`c` is a locating coloring of `G`. -/
theorem isLocatingColoring_of_adj_color {G : SimpleGraph V} {c : V → α}
    (hprop : G.IsProperColoring c)
    (hsep : ∀ u v : V, u ≠ v → c u = c v →
      ∃ a : α, a ≠ c u ∧
        ((∃ w, G.Adj u w ∧ c w = a) ∧ (∀ w, G.Adj v w → c w ≠ a) ∨
         (∃ w, G.Adj v w ∧ c w = a) ∧ (∀ w, G.Adj u w → c w ≠ a))) :
    G.IsLocatingColoring c := by
  refine ⟨hprop, fun u v huv ↦ ?_⟩
  by_contra hne
  have hce : c u = c v := by
    have h0 := congrFun huv (c u)
    rw [colorCode_apply, colorCode_apply, colorClassEDist_self, eq_comm,
      colorClassEDist_eq_zero_iff] at h0
    exact h0.symm
  obtain ⟨a, hau, hcase⟩ := hsep u v hne hce
  rcases hcase with ⟨⟨w, huw, hwa⟩, hnv⟩ | ⟨⟨w, hvw, hwa⟩, hnu⟩
  · have h1 := colorClassEDist_eq_one_of_adj huw hwa hau.symm
    have hgt := one_lt_colorClassEDist_of_not_adj (hce ▸ hau.symm) hnv
    have heq := congrFun huv a
    rw [colorCode_apply, colorCode_apply, h1] at heq
    exact hgt.ne heq
  · have h1 := colorClassEDist_eq_one_of_adj hvw hwa (hce ▸ hau.symm)
    have hgt := one_lt_colorClassEDist_of_not_adj hau.symm hnu
    have heq := congrFun huv a
    rw [colorCode_apply, colorCode_apply, h1] at heq
    exact hgt.ne heq.symm

end AdjacencyCriterion

/-! ### 3. Connected-Component Metric Bridge -/

section ComponentMetric

variable {W : Type*}

private lemma walk_mem_component_of_walk {H : SimpleGraph W} {C : H.ConnectedComponent}
    {x y : W} (p : H.Walk x y) (hx : x ∈ C.supp) :
    ∀ z ∈ p.support, z ∈ C.supp := by
  induction p with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hx
  | @cons a b c hadj p' ih =>
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact hx
    · exact ih (C.mem_supp_of_adj_mem_supp hx hadj) z hz'

private lemma length_walk_induce {H : SimpleGraph W} (S : Set W) {x y : W}
    (p : H.Walk x y) (hp : ∀ z ∈ p.support, z ∈ S) :
    (p.induce S hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Extended distance in a connected component graph `C.toSimpleGraph` agrees with extended
distance in the ambient graph `H`. -/
theorem edist_toSimpleGraph_eq {H : SimpleGraph W} (C : H.ConnectedComponent) (x y : C) :
    C.toSimpleGraph.edist x y = H.edist x.1 y.1 := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun p ↦ ?_
    let q : C.toSimpleGraph.Walk x y :=
      (p.induce C.supp (fun z hz ↦ walk_mem_component_of_walk p x.2 z hz)).copy
        (Subtype.ext rfl) (Subtype.ext rfl)
    refine (edist_le q).trans_eq ?_
    rw [show q.length = p.length from (Walk.length_copy _ _ _).trans (length_walk_induce _ p _)]
  · exact C.toSimpleGraph_hom.edist_le x y

end ComponentMetric

end Papers.arxiv_2408_06746
