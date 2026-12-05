module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maidoun Mortada, Olivier Togni, "Further
   results and questions on S-packing coloring of subcubic graphs", arXiv:2407.07424,
   https://arxiv.org/abs/2407.07424, DOI: https://doi.org/10.1016/j.disc.2024.114376. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07424.Defs
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy

/-!
# `(1, 2, 2, 2, 2)`-Packing Coloring of `1`-Saturated Subcubic Graphs (`arXiv:2407.07424`)

This module formalizes Section 3, Lemma 1 and Theorem 2 of
Maidoun Mortada and Olivier Togni, *Further Results and Questions on $S$-Packing Coloring of
Subcubic Graphs* (`arXiv:2407.07424`, *Discrete Mathematics*, 2025), proving under standard Lean
axioms that every finite `1`-saturated subcubic graph admits a `(1, 2, 2, 2, 2)`-packing coloring.

## Main declarations

* `IsSaturatedSubcubic.induce`: induced subgraphs of `i`-saturated subcubic graphs are
  `i`-saturated subcubic.
* `isPackingColorable_one_two_four_of_induce_compl_degree_le_one`: deleting a vertex of degree at
  most `1` is reducible for `(1, 2, 2, 2, 2)`-packing coloring.
* `isPackingColorable_one_two_four_of_induce_compl_triangle`,
  `suppressTwoVertex`, `isSaturatedSubcubic_one_suppressTwoVertex`,
  `isPackingColorable_one_two_four_of_suppressTwoVertex`:
  vertex-deletion (triangle case) and `2`-vertex suppression (non-triangle case) reductions for
  adjacent `2`-vertices in `1`-saturated subcubic graphs.
* `no_adj_two_vertices_of_min_counterexample_12222` (**Lemma 1**):
  in a minimum-order `1`-saturated subcubic counterexample to `(1, 2, 2, 2, 2)`-packing
  colorability, every vertex has degree `2` or `3` and no two `2`-vertices are adjacent.
* `ncard_three_vertex_graphPower_two_le_three`,
  `isSubgraphDegenerate_three_vertices_graphPower_two`:
  every `3`-vertex in a `1`-saturated subcubic graph has at most `3` other `3`-vertices at
  distance `1` or `2`, so the induced subgraph of $G^{(2)}$ on the `3`-vertices is `3`-degenerate.
* `isPackingColorable_one_two_four_of_isSaturatedSubcubic_one` (**Theorem 2**):
  every finite `1`-saturated subcubic graph is `[1, 2, 2, 2, 2]`-packing colorable.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2407_07424

open SimpleGraph
open scoped Finset

/-! ### 1. Induced Subgraphs, Walk Contraction, and Degree-`≤ 1` Reduction -/

section BasicStructure

variable {V : Type*}

/-- Every induced subgraph of an `i`-saturated subcubic graph is `i`-saturated subcubic. -/
theorem IsSaturatedSubcubic.induce {G : SimpleGraph V} {i : ℕ} (hG : IsSaturatedSubcubic G i)
    (S : Set V) : IsSaturatedSubcubic (G.induce S) i := by
  refine ⟨fun x ↦ ?_, fun x hx3 ↦ ?_⟩
  · have hsub : Subtype.val '' (G.induce S).neighborSet x ⊆ G.neighborSet x.1 := by
      rintro _ ⟨y, hy, rfl⟩
      exact hy
    have hfin_img : (Subtype.val '' (G.induce S).neighborSet x).Finite :=
      (hG.1 x.1).1.subset hsub
    refine ⟨hfin_img.of_finite_image Subtype.val_injective.injOn, ?_⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_le_ncard hsub (hG.1 x.1).1).trans (hG.1 x.1).2
  · have hsub : Subtype.val '' (G.induce S).neighborSet x ⊆ G.neighborSet x.1 := by
      rintro _ ⟨y, hy, rfl⟩
      exact hy
    have hxG3 : IsKVertex G 3 x.1 := by
      refine ⟨(hG.1 x.1).1, le_antisymm (hG.1 x.1).2 ?_⟩
      rw [← hx3.2, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact Set.ncard_le_ncard hsub (hG.1 x.1).1
    have hsub3 :
        Subtype.val '' {y : S | (G.induce S).Adj x y ∧ IsKVertex (G.induce S) 3 y} ⊆
          {w : V | G.Adj x.1 w ∧ IsKVertex G 3 w} := by
      rintro _ ⟨y, ⟨hxy, hy3⟩, rfl⟩
      refine ⟨hxy, (hG.1 y.1).1, le_antisymm (hG.1 y.1).2 ?_⟩
      have hsuby : Subtype.val '' (G.induce S).neighborSet y ⊆ G.neighborSet y.1 := by
        rintro _ ⟨z, hz, rfl⟩
        exact hz
      rw [← hy3.2, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact Set.ncard_le_ncard hsuby (hG.1 y.1).1
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_le_ncard hsub3 ((hG.1 x.1).1.subset fun _ hw ↦ hw.1)).trans (hG.2 x.1 hxG3)

/-- In a `2`-vertex `v` with distinct neighbors `u` and `w`, the neighbor set of `v` equals
`{u, w}`. -/
lemma neighborSet_eq_pair_of_isKVertex_two {G : SimpleGraph V} {v u w : V}
    (hv : IsKVertex G 2 v) (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : u ≠ w) :
    G.neighborSet v = {u, w} := by
  have hsub : ({u, w} : Set V) ⊆ G.neighborSet v := by
    intro x hx
    rcases hx with rfl | rfl
    · exact hvu
    · exact hvw
  have hcard : (G.neighborSet v).ncard ≤ ({u, w} : Set V).ncard := by
    rw [Set.ncard_pair huw, hv.2]
  exact (Set.eq_of_subset_of_ncard_le hsub hcard hv.1).symm

/-- Unified walk-contraction distance bound: if `G' : SimpleGraph ({v}ᶜ : Set V)` contains all
edges of `G.induce ({v}ᶜ)` and shortcuts every two-step path `a - v - b` (`a, b ≠ v`) to either
`a = b` or an edge in `G'`, then `G'.edist x y ≤ G.edist x.1 y.1` for all `x, y ≠ v`. -/
lemma edist_le_edist_of_avoid_vertex {G : SimpleGraph V} {v : V}
    {G' : SimpleGraph ({v}ᶜ : Set V)}
    (hsub : ∀ {a b : ({v}ᶜ : Set V)}, G.Adj a.1 b.1 → G'.Adj a b)
    (hbridge : ∀ {a b : ({v}ᶜ : Set V)}, G.Adj a.1 v → G.Adj v b.1 → a = b ∨ G'.Adj a b)
    {x y : ({v}ᶜ : Set V)} :
    G'.edist x y ≤ G.edist x.1 y.1 := by
  classical
  refine le_iInf fun p ↦ ?_
  have hwalk : ∀ (n : ℕ) {a b : V} (q : G.Walk a b),
      q.length = n → ∀ (ha : a ≠ v) (hb : b ≠ v),
      ∃ q' : G'.Walk ⟨a, ha⟩ ⟨b, hb⟩, q'.length ≤ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b q hlen ha hb
      cases q with
      | nil =>
        exact ⟨Walk.nil, Nat.zero_le n⟩
      | @cons _ c _ hac q' =>
        by_cases hc : c = v
        · cases q' with
          | nil => exact False.elim (hb hc)
          | @cons _ d _ hcd r =>
            by_cases hd : d = v
            · exact False.elim (G.loopless.irrefl c ((hd.trans hc.symm) ▸ hcd))
            · have hr_lt : r.length < n := by
                simp only [Walk.length_cons] at hlen; omega
              obtain ⟨r', hr'⟩ := ih r.length hr_lt r rfl hd hb
              rcases hbridge (a := ⟨a, ha⟩) (b := ⟨d, hd⟩) (hc ▸ hac) (hc ▸ hcd) with
                heq | hadj
              · obtain rfl : a = d := congrArg Subtype.val heq
                exact ⟨r', hr'.trans (by omega)⟩
              · exact ⟨Walk.cons hadj r', by simp only [Walk.length_cons]; omega⟩
        · have hq'_lt : q'.length < n := by
            simp only [Walk.length_cons] at hlen; omega
          obtain ⟨q'', hq''⟩ := ih q'.length hq'_lt q' rfl hc hb
          exact ⟨Walk.cons (hsub (a := ⟨a, ha⟩) (b := ⟨c, hc⟩) hac) q'',
            by simp only [Walk.length_cons]; omega⟩
  obtain ⟨p', hp'⟩ := hwalk p.length p rfl x.2 y.2
  exact (Walk.edist_le p').trans (Nat.cast_le.mpr hp')

/-- Any vertex `v` of degree at most `1` has `(G.induce ({v}ᶜ)).edist x y ≤ G.edist x.1 y.1`. -/
lemma edist_induce_compl_le_of_degree_le_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hv : G.degree v ≤ 1) {x y : ({v}ᶜ : Set V)} :
    (G.induce ({v}ᶜ : Set V)).edist x y ≤ G.edist x.1 y.1 := by
  classical
  refine edist_le_edist_of_avoid_vertex (fun hadj ↦ hadj) fun {a b} hav hvb ↦ Or.inl ?_
  ext
  by_contra hne
  have hsub : ({a.1, b.1} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (G.mem_neighborFinset v a.1).mpr hav.symm
    · exact (G.mem_neighborFinset v b.1).mpr hvb
  have h2 : 2 ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hne]
    exact Finset.card_le_card hsub
  omega

/-- Auxiliary `[1, 2, 2, 2, 2]`-packing coloring extension when `G' = G.induce ({v}ᶜ)` satisfies
`G'.edist a b ≤ G.edist a.1 b.1` and we assign color `0` to `v`. -/
lemma isPackingColoring_extend_zero_of_induce_compl [DecidableEq V] {G : SimpleGraph V} {v : V}
    {c' : ({v}ᶜ : Set V) → Fin 5}
    (hc' : (G.induce ({v}ᶜ : Set V)).IsPackingColoring [1, 2, 2, 2, 2] c')
    (hed : ∀ {a b : ({v}ᶜ : Set V)}, (G.induce ({v}ᶜ : Set V)).edist a b ≤ G.edist a.1 b.1)
    (h0 : ∀ {a : ({v}ᶜ : Set V)}, G.Adj v a.1 → c' a ≠ 0) :
    G.IsPackingColoring [1, 2, 2, 2, 2]
      (fun x ↦ if hx : x = v then 0 else c' ⟨x, hx⟩) := by
  let c : V → Fin 5 := fun x ↦ if hx : x = v then 0 else c' ⟨x, hx⟩
  change G.IsPackingColoring [1, 2, 2, 2, 2] c
  rw [isPackingColoring_iff_edist] at hc' ⊢
  intro a b hab hcol
  by_cases ha : a = v <;> by_cases hb : b = v
  · exact False.elim (hab (ha.trans hb.symm))
  · have hca : c a = 0 := dite_eq_left ha
    have hcb : c b = c' ⟨b, hb⟩ := dite_eq_right hb
    have hcb0 : c' ⟨b, hb⟩ = 0 := hcb.symm.trans (hcol.symm.trans hca)
    have hnadj : ¬ G.Adj a b := fun hadj ↦ h0 (a := ⟨b, hb⟩) (ha ▸ hadj) hcb0
    simp only [hca]
    change (1 : ℕ∞) < G.edist a b
    by_contra! hle
    rcases edist_le_one_iff_adj_or_eq.mp hle with hadj | rfl
    · exact hnadj hadj
    · exact hab rfl
  · have hca : c a = c' ⟨a, ha⟩ := dite_eq_right ha
    have hcb : c b = 0 := dite_eq_left hb
    have hca0 : c' ⟨a, ha⟩ = 0 := hca.symm.trans (hcol.trans hcb)
    have hnadj : ¬ G.Adj b a := fun hadj ↦ h0 (a := ⟨a, ha⟩) (hb ▸ hadj) hca0
    simp only [hca, hca0]
    change (1 : ℕ∞) < G.edist a b
    by_contra! hle
    rcases edist_le_one_iff_adj_or_eq.mp hle with hadj | rfl
    · exact hnadj hadj.symm
    · exact hab rfl
  · have hca : c a = c' ⟨a, ha⟩ := dite_eq_right ha
    have hcb : c b = c' ⟨b, hb⟩ := dite_eq_right hb
    simp only [hca]
    have hab' : (⟨a, ha⟩ : ({v}ᶜ : Set V)) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
    exact (hc' hab' (hca.symm.trans (hcol.trans hcb))).trans_le hed

/-- Auxiliary `[1, 2, 2, 2, 2]`-packing coloring extension when `G' = G.induce ({v}ᶜ)` satisfies
`G'.edist a b ≤ G.edist a.1 b.1` and we assign a nonzero color `k : Fin 5` (`k ≠ 0`) to `v`. -/
lemma isPackingColoring_extend_nonzero_of_induce_compl [DecidableEq V] {G : SimpleGraph V} {v : V}
    {c' : ({v}ᶜ : Set V) → Fin 5}
    (hc' : (G.induce ({v}ᶜ : Set V)).IsPackingColoring [1, 2, 2, 2, 2] c')
    (hed : ∀ {a b : ({v}ᶜ : Set V)}, (G.induce ({v}ᶜ : Set V)).edist a b ≤ G.edist a.1 b.1)
    {k : Fin 5} (hk0 : k ≠ 0)
    (hk2 : ∀ {a : ({v}ᶜ : Set V)}, G.edist v a.1 ≤ 2 → c' a ≠ k) :
    G.IsPackingColoring [1, 2, 2, 2, 2]
      (fun x ↦ if hx : x = v then k else c' ⟨x, hx⟩) := by
  let c : V → Fin 5 := fun x ↦ if hx : x = v then k else c' ⟨x, hx⟩
  change G.IsPackingColoring [1, 2, 2, 2, 2] c
  have hval : ([1, 2, 2, 2, 2] : List ℕ)[k] = 2 := by
    fin_cases k <;> simp at hk0 ⊢
  rw [isPackingColoring_iff_edist] at hc' ⊢
  intro a b hab hcol
  by_cases ha : a = v <;> by_cases hb : b = v
  · exact False.elim (hab (ha.trans hb.symm))
  · have hca : c a = k := dite_eq_left ha
    have hcb : c b = c' ⟨b, hb⟩ := dite_eq_right hb
    simp only [hca, hval]
    by_contra! hle
    exact hk2 (a := ⟨b, hb⟩) (ha ▸ hle) (hcb.symm.trans (hcol.symm.trans hca))
  · have hca : c a = c' ⟨a, ha⟩ := dite_eq_right ha
    have hcb : c b = k := dite_eq_left hb
    simp only [hca, hca.symm.trans (hcol.trans hcb), hval]
    by_contra! hle
    rw [G.edist_comm] at hle
    exact hk2 (a := ⟨a, ha⟩) (hb ▸ hle) (hca.symm.trans (hcol.trans hcb))
  · have hca : c a = c' ⟨a, ha⟩ := dite_eq_right ha
    have hcb : c b = c' ⟨b, hb⟩ := dite_eq_right hb
    simp only [hca]
    have hab' : (⟨a, ha⟩ : ({v}ᶜ : Set V)) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
    exact (hc' hab' (hca.symm.trans (hcol.trans hcb))).trans_le hed

/-- Deleting a vertex `v` of degree at most `1` in a finite subcubic graph preserves
`[1, 2, 2, 2, 2]`-packing colorability. -/
theorem isPackingColorable_one_two_four_of_induce_compl_degree_le_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hsub : IsSubcubic G) {v : V} (hv : G.degree v ≤ 1)
    (hc' : (G.induce ({v}ᶜ : Set V)).IsPackingColorable [1, 2, 2, 2, 2]) :
    G.IsPackingColorable [1, 2, 2, 2, 2] := by
  classical
  obtain ⟨c', hc'⟩ := hc'
  have hed : ∀ {a b : ({v}ᶜ : Set V)}, (G.induce ({v}ᶜ : Set V)).edist a b ≤ G.edist a.1 b.1 :=
    fun {_ _} ↦ edist_induce_compl_le_of_degree_le_one hv
  by_cases h0 : ∀ {a : ({v}ᶜ : Set V)}, G.Adj v a.1 → c' a ≠ 0
  · exact ⟨_, isPackingColoring_extend_zero_of_induce_compl hc' hed h0⟩
  · push Not at h0
    obtain ⟨u', hvu, hcu0⟩ := h0
    have huniq : ∀ w : V, G.Adj v w → w = u'.1 := by
      intro w hvw
      by_contra hne
      have hsub2 : ({u'.1, w} : Finset V) ⊆ G.neighborFinset v := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (G.mem_neighborFinset v u'.1).mpr hvu
        · exact (G.mem_neighborFinset v z).mpr hvw
      have h2 : 2 ≤ G.degree v := by
        rw [← card_neighborFinset_eq_degree, ← Finset.card_pair (Ne.symm hne)]
        exact Finset.card_le_card hsub2
      omega
    let S_avoid : Finset (Fin 5) :=
      (G.neighborFinset u'.1).biUnion fun z ↦
        if hz : z = v then ∅ else {c' ⟨z, hz⟩}
    have hcard_avoid : S_avoid.card ≤ 2 := by
      have hdeg_u : G.degree u'.1 ≤ 3 :=
        (isSubcubic_iff_degree_le_three.mp hsub) u'.1
      have hv_mem : v ∈ G.neighborFinset u'.1 := (G.mem_neighborFinset u'.1 v).mpr hvu.symm
      have hsub_u :
          S_avoid ⊆ ((G.neighborFinset u'.1).erase v).biUnion fun z ↦
            if hz : z = v then ∅ else {c' ⟨z, hz⟩} := by
        intro col hcol
        obtain ⟨z, hz_mem, hz_col⟩ := Finset.mem_biUnion.mp hcol
        by_cases hzv : z = v
        · simp [hzv] at hz_col
        · exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_erase.mpr ⟨hzv, hz_mem⟩, hz_col⟩
      calc S_avoid.card
          ≤ (((G.neighborFinset u'.1).erase v).biUnion fun z ↦
              if hz : z = v then ∅ else {c' ⟨z, hz⟩}).card := Finset.card_le_card hsub_u
        _ ≤ ∑ z ∈ (G.neighborFinset u'.1).erase v,
              (if hz : z = v then (∅ : Finset (Fin 5)) else {c' ⟨z, hz⟩}).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ (G.neighborFinset u'.1).erase v, 1 := by
            refine Finset.sum_le_sum fun z _ ↦ ?_
            split_ifs <;> simp
        _ = ((G.neighborFinset u'.1).erase v).card := by simp
        _ ≤ 2 := by
            rw [Finset.card_erase_of_mem hv_mem, card_neighborFinset_eq_degree]
            omega
    let fourColors : Finset (Fin 5) := {1, 2, 3, 4}
    let allowed : Finset (Fin 5) := fourColors \ S_avoid
    have hall_pos : 0 < allowed.card := by
      have h4 : fourColors.card = 4 := by decide
      have hle : fourColors.card - S_avoid.card ≤ allowed.card :=
        Finset.le_card_sdiff S_avoid fourColors
      omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hall_pos
    rw [Finset.mem_sdiff] at hk
    have hk_mem4 : k ∈ fourColors := hk.1
    have hk0 : k ≠ 0 := by fin_cases k <;> simp [fourColors] at hk_mem4 ⊢
    refine ⟨_, isPackingColoring_extend_nonzero_of_induce_compl hc' hed hk0 ?_⟩
    intro a hle hca
    have ha_ne_v : a.1 ≠ v := a.2
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hle)
    rw [← hp] at hle
    have hlen : p.length ≤ 2 := Nat.cast_le.mp hle
    generalize h_end : a.1 = ax at p hp hlen
    cases p with
    | nil => exact ha_ne_v h_end
    | @cons _ x _ hvx q =>
      obtain rfl : x = u'.1 := huniq x hvx
      cases q with
      | nil =>
        have ha_eq : a = u' := Subtype.ext h_end
        rw [ha_eq, hcu0] at hca
        exact hk0 hca.symm
      | @cons _ y _ huy r =>
        cases r with
        | nil =>
          apply hk.2
          refine Finset.mem_biUnion.mpr ⟨a.1, (G.mem_neighborFinset u'.1 a.1).mpr (h_end ▸ huy), ?_⟩
          simp [ha_ne_v, hca]
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen
          omega

end BasicStructure

/-! ### 2. Lemma 1: Triangle Deletion and `2`-Vertex Suppression -/

section LemmaOne

variable {V : Type*}

/-- **Lemma 1, Case 1 (Triangle reduction)**: if `u` and `v` are adjacent `2`-vertices in a
finite `1`-saturated subcubic graph `G`, `w ≠ u` is the other neighbor of `v`, and `G.Adj u w`,
then any `[1, 2, 2, 2, 2]`-packing coloring of `G.induce ({v}ᶜ)` extends to `G`. -/
theorem isPackingColorable_one_two_four_of_induce_compl_triangle [Finite V]
    {G : SimpleGraph V} (hG : IsSaturatedSubcubic G 1)
    {v u w : V} (hv : IsKVertex G 2 v) (hu : IsKVertex G 2 u)
    (hvu : G.Adj v u) (hvw : G.Adj v w) (huw_ne : u ≠ w) (huw : G.Adj u w)
    (hc' : (G.induce ({v}ᶜ : Set V)).IsPackingColorable [1, 2, 2, 2, 2]) :
    G.IsPackingColorable [1, 2, 2, 2, 2] := by
  have : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨c', hc'⟩ := hc'
  have hNv : G.neighborSet v = {u, w} := neighborSet_eq_pair_of_isKVertex_two hv hvu hvw huw_ne
  have hNu : G.neighborSet u = {v, w} :=
    neighborSet_eq_pair_of_isKVertex_two hu hvu.symm huw (G.ne_of_adj hvw)
  have hed : ∀ {a b : ({v}ᶜ : Set V)}, (G.induce ({v}ᶜ : Set V)).edist a b ≤ G.edist a.1 b.1 := by
    intro a b
    refine edist_le_edist_of_avoid_vertex (fun hadj ↦ hadj) fun {x y} hxv hvy ↦ ?_
    have hx_mem : x.1 ∈ ({u, w} : Set V) := hNv ▸ hxv.symm
    have hy_mem : y.1 ∈ ({u, w} : Set V) := hNv ▸ hvy
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right
      have hx_ne_y : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      rcases hx_mem with hxu | hxw <;> rcases hy_mem with hyu | hyw
      · exact False.elim (hx_ne_y (hxu.trans hyu.symm))
      · change G.Adj x.1 y.1; rw [hxu, hyw]; exact huw
      · change G.Adj x.1 y.1; rw [hxw, hyu]; exact huw.symm
      · exact False.elim (hx_ne_y (hxw.trans hyw.symm))
  let u' : ({v}ᶜ : Set V) := ⟨u, (G.ne_of_adj hvu).symm⟩
  let w' : ({v}ᶜ : Set V) := ⟨w, (G.ne_of_adj hvw).symm⟩
  by_cases h0 : c' u' ≠ 0 ∧ c' w' ≠ 0
  · refine ⟨_, isPackingColoring_extend_zero_of_induce_compl hc' hed ?_⟩
    intro a hva
    have ha_mem : a.1 ∈ ({u, w} : Set V) := hNv ▸ hva
    rcases ha_mem with hau | haw
    · have : a = u' := Subtype.ext hau
      rw [this]; exact h0.1
    · have : a = w' := Subtype.ext haw
      rw [this]; exact h0.2
  · have hzero_uw : c' u' = 0 ∨ c' w' = 0 := by
      by_cases hcu : c' u' = 0
      · exact Or.inl hcu
      · exact Or.inr (by_contra fun hcw ↦ h0 ⟨hcu, hcw⟩)
    let ball2 : Finset ({v}ᶜ : Set V) :=
      Finset.univ.filter fun a ↦ G.edist v a.1 ≤ 2
    let lift_w : V → Finset ({v}ᶜ : Set V) := fun z ↦
      if hz : z = v ∨ z = u then ∅ else {⟨z, fun hzv ↦ hz (Or.inl hzv)⟩}
    have hball2_sub :
        ball2 ⊆ ({u', w'} : Finset ({v}ᶜ : Set V)) ∪ (G.neighborFinset w).biUnion lift_w := by
      intro a ha
      have ha_ne_v : a.1 ≠ v := a.2
      rw [Finset.mem_filter] at ha
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) ha.2)
      rw [← hp] at ha
      have hlen : p.length ≤ 2 := Nat.cast_le.mp ha.2
      generalize h_end : a.1 = ax at p hp hlen
      cases p with
      | nil => exact False.elim (ha_ne_v h_end)
      | @cons _ x _ hvx q =>
        have hx_mem : x ∈ ({u, w} : Set V) := hNv ▸ hvx
        cases q with
        | nil =>
          apply Finset.mem_union_left
          rcases hx_mem with rfl | rfl
          · have : a = u' := Subtype.ext h_end
            rw [this]; exact Finset.mem_insert_self u' {w'}
          · have : a = w' := Subtype.ext h_end
            rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w')
        | @cons _ y _ hxy r =>
          cases r with
          | nil =>
            rcases hx_mem with rfl | rfl
            · have hy_mem : ax ∈ ({v, w} : Set V) := hNu ▸ hxy
              rcases hy_mem with rfl | rfl
              · exact False.elim (ha_ne_v h_end)
              · apply Finset.mem_union_left
                have : a = w' := Subtype.ext h_end
                rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w')
            · by_cases hax_u : ax = u
              · apply Finset.mem_union_left
                have : a = u' := Subtype.ext (h_end.trans hax_u)
                rw [this]; exact Finset.mem_insert_self u' {w'}
              · apply Finset.mem_union_right
                refine Finset.mem_biUnion.mpr
                  ⟨a.1, (G.mem_neighborFinset x a.1).mpr (h_end ▸ hxy), ?_⟩
                have hay_u : a.1 ≠ u := fun h ↦ hax_u (h_end.symm.trans h)
                simp [lift_w, ha_ne_v, hay_u]
          | cons _ _ =>
            simp only [Walk.length_cons] at hlen
            omega
    let fourColors : Finset (Fin 5) := {1, 2, 3, 4}
    let used : Finset (Fin 5) := (ball2.image c') ∩ fourColors
    have hball2_card : ball2.card ≤ 3 := by
      have hdeg_w : G.degree w ≤ 3 :=
        (isSubcubic_iff_degree_le_three.mp hG.1) w
      have hv_mem : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr hvw.symm
      have hu_mem : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).mpr huw.symm
      have hvu_ne : v ≠ u := G.ne_of_adj hvu
      have hsub_w : ((G.neighborFinset w).biUnion lift_w).card ≤ 1 := by
        have hrew :
            (G.neighborFinset w).biUnion lift_w ⊆
              (((G.neighborFinset w).erase v).erase u).biUnion lift_w := by
          intro a ha
          obtain ⟨z, hz_mem, hz_a⟩ := Finset.mem_biUnion.mp ha
          by_cases hzv : z = v
          · simp [lift_w, hzv] at hz_a
          · by_cases hzu : z = u
            · simp [lift_w, hzu] at hz_a
            · exact Finset.mem_biUnion.mpr
                ⟨z, Finset.mem_erase.mpr ⟨hzu, Finset.mem_erase.mpr ⟨hzv, hz_mem⟩⟩, hz_a⟩
        calc ((G.neighborFinset w).biUnion lift_w).card
            ≤ ((((G.neighborFinset w).erase v).erase u).biUnion lift_w).card :=
              Finset.card_le_card hrew
          _ ≤ ∑ z ∈ ((G.neighborFinset w).erase v).erase u, (lift_w z).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _ ∈ ((G.neighborFinset w).erase v).erase u, 1 := by
              refine Finset.sum_le_sum fun z _ ↦ ?_
              simp only [lift_w]
              split_ifs <;> simp
          _ = (((G.neighborFinset w).erase v).erase u).card := by simp
          _ ≤ 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvu_ne.symm, hu_mem⟩),
                Finset.card_erase_of_mem hv_mem, card_neighborFinset_eq_degree]
              omega
      calc ball2.card
          ≤ (({u', w'} : Finset ({v}ᶜ : Set V)) ∪ (G.neighborFinset w).biUnion lift_w).card :=
            Finset.card_le_card hball2_sub
        _ ≤ ({u', w'} : Finset ({v}ᶜ : Set V)).card + ((G.neighborFinset w).biUnion lift_w).card :=
            Finset.card_union_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add (Finset.card_le_two) hsub_w
    have hused_le_two : used.card ≤ 2 := by
      have h0_in : (0 : Fin 5) ∈ ball2.image c' := by
        rcases hzero_uw with hcu | hcw
        · refine Finset.mem_image.mpr ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hcu⟩
          exact (Walk.edist_le (Walk.cons hvu Walk.nil)).trans (by simp)
        · refine Finset.mem_image.mpr ⟨w', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hcw⟩
          exact (Walk.edist_le (Walk.cons hvw Walk.nil)).trans (by simp)
      have hsub_erase : used ⊆ (ball2.image c').erase 0 := by
        intro col hcol
        rw [Finset.mem_inter] at hcol
        refine Finset.mem_erase.mpr ⟨?_, hcol.1⟩
        have hmem := hcol.2
        fin_cases col <;> simp [fourColors] at hmem ⊢
      calc used.card
          ≤ ((ball2.image c').erase 0).card := Finset.card_le_card hsub_erase
        _ = (ball2.image c').card - 1 := Finset.card_erase_of_mem h0_in
        _ ≤ ball2.card - 1 := Nat.sub_le_sub_right Finset.card_image_le 1
        _ ≤ 2 := by omega
    let allowed : Finset (Fin 5) := fourColors \ used
    have hall_pos : 0 < allowed.card := by
      have h4 : fourColors.card = 4 := by decide
      have hle : fourColors.card - used.card ≤ allowed.card :=
        Finset.le_card_sdiff used fourColors
      omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hall_pos
    rw [Finset.mem_sdiff] at hk
    have hk_mem4 : k ∈ fourColors := hk.1
    have hk0 : k ≠ 0 := by fin_cases k <;> simp [fourColors] at hk_mem4 ⊢
    refine ⟨_, isPackingColoring_extend_nonzero_of_induce_compl hc' hed hk0 ?_⟩
    intro a hle hca
    apply hk.2
    refine Finset.mem_inter.mpr ⟨?_, hk_mem4⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, hca⟩

/-- Suppressing a `2`-vertex `v` whose neighbors `u` and `w` are distinct and non-adjacent:
delete `v` and add the edge `{u, w}` on `{v}ᶜ`. -/
def suppressTwoVertex (G : SimpleGraph V) (v u w : V) : SimpleGraph ({v}ᶜ : Set V) where
  Adj a b := G.Adj a.1 b.1 ∨ (u ≠ w ∧ ((a.1 = u ∧ b.1 = w) ∨ (a.1 = w ∧ b.1 = u)))
  symm := ⟨fun _ _ h ↦ h.imp SimpleGraph.Adj.symm fun ⟨hne, h'⟩ ↦
    ⟨hne, h'.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun a h ↦ h.elim (G.loopless.irrefl a.1) fun ⟨hne, h'⟩ ↦
    h'.elim (fun ⟨h1, h2⟩ ↦ hne (h1.symm.trans h2)) (fun ⟨h1, h2⟩ ↦ hne (h2.symm.trans h1))⟩

/-- Definitional unfolding of adjacency in `suppressTwoVertex`. -/
theorem suppressTwoVertex_def (G : SimpleGraph V) (v u w : V) :
    (suppressTwoVertex G v u w).Adj =
      fun a b ↦ G.Adj a.1 b.1 ∨ (u ≠ w ∧ ((a.1 = u ∧ b.1 = w) ∨ (a.1 = w ∧ b.1 = u))) := rfl

/-- Adjacency characterization in `suppressTwoVertex G v u w`. -/
@[simp, grind =]
theorem suppressTwoVertex_adj {G : SimpleGraph V} {v u w : V} {a b : ({v}ᶜ : Set V)} :
    (suppressTwoVertex G v u w).Adj a b ↔
      G.Adj a.1 b.1 ∨ (u ≠ w ∧ ((a.1 = u ∧ b.1 = w) ∨ (a.1 = w ∧ b.1 = u))) := Iff.rfl

/-- Every vertex in `suppressTwoVertex G v u w` has the exact same neighbor-set cardinality and
finiteness as in `G` when `v` is a `2`-vertex with distinct non-adjacent neighbors `u` and `w`. -/
lemma neighborSet_suppressTwoVertex_ncard {G : SimpleGraph V} {v u w : V}
    (hG : IsSubcubic G) (hv : IsKVertex G 2 v)
    (hvu : G.Adj v u) (hvw : G.Adj v w) (huw_ne : u ≠ w) (huw_nadj : ¬ G.Adj u w)
    (a : ({v}ᶜ : Set V)) :
    ((suppressTwoVertex G v u w).neighborSet a).Finite ∧
      ((suppressTwoVertex G v u w).neighborSet a).ncard = (G.neighborSet a.1).ncard := by
  let G' := suppressTwoVertex G v u w
  have hNv : G.neighborSet v = {u, w} := neighborSet_eq_pair_of_isKVertex_two hv hvu hvw huw_ne
  let u' : ({v}ᶜ : Set V) := ⟨u, (G.ne_of_adj hvu).symm⟩
  let w' : ({v}ᶜ : Set V) := ⟨w, (G.ne_of_adj hvw).symm⟩
  by_cases hau : a = u'
  · have hG_eq :
        G.neighborSet u'.1 =
          insert v (Subtype.val '' (G.induce ({v}ᶜ : Set V)).neighborSet u') := by
      ext z
      simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_image, comap_adj,
        Function.Embedding.coe_subtype, Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff,
        exists_and_right, exists_eq_right]
      by_cases hzv : z = v
      · subst hzv
        have hadj_uv : G.Adj u'.1 z := hvu.symm
        simp [hadj_uv]
      · simp [hzv]
    have hv_not_mem : v ∉ Subtype.val '' (G.induce ({v}ᶜ : Set V)).neighborSet u' := by
      rintro ⟨b, _, hbv⟩; exact b.2 hbv
    have hG'_eq : G'.neighborSet u' = insert w' ((G.induce ({v}ᶜ : Set V)).neighborSet u') := by
      ext b
      simp only [G', mem_neighborSet, suppressTwoVertex_adj, Set.mem_insert_iff, comap_adj,
        Function.Embedding.coe_subtype, Subtype.ext_iff, u', w']
      refine ⟨?_, ?_⟩
      · rintro (hadj | ⟨_, ⟨_, hbw⟩ | ⟨huw', _⟩⟩)
        · exact Or.inr hadj
        · exact Or.inl hbw
        · exact False.elim (huw_ne huw')
      · rintro (hbw | hadj)
        · exact Or.inr ⟨huw_ne, Or.inl ⟨trivial, hbw⟩⟩
        · exact Or.inl hadj
    have hw'_not_mem : w' ∉ (G.induce ({v}ᶜ : Set V)).neighborSet u' := fun h ↦ huw_nadj h
    have hfin_ind : ((G.induce ({v}ᶜ : Set V)).neighborSet u').Finite :=
      ((hG u'.1).1.subset (by
        rintro _ ⟨b, hb, rfl⟩; exact hb)).of_finite_image Subtype.val_injective.injOn
    rw [hau]
    change (G'.neighborSet u').Finite ∧ (G'.neighborSet u').ncard = (G.neighborSet u'.1).ncard
    refine ⟨hG'_eq ▸ hfin_ind.insert w', ?_⟩
    rw [hG'_eq, Set.ncard_insert_of_notMem hw'_not_mem hfin_ind,
      ← Set.ncard_image_of_injective _ Subtype.val_injective,
      ← Set.ncard_insert_of_notMem hv_not_mem (hfin_ind.image Subtype.val), ← hG_eq]
  · by_cases haw : a = w'
    · have hG_eq :
          G.neighborSet w'.1 =
            insert v (Subtype.val '' (G.induce ({v}ᶜ : Set V)).neighborSet w') := by
        ext z
        simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_image, comap_adj,
          Function.Embedding.coe_subtype, Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff,
          exists_and_right, exists_eq_right]
        by_cases hzv : z = v
        · subst hzv
          have hadj_wv : G.Adj w'.1 z := hvw.symm
          simp [hadj_wv]
        · simp [hzv]
      have hv_not_mem : v ∉ Subtype.val '' (G.induce ({v}ᶜ : Set V)).neighborSet w' := by
        rintro ⟨b, _, hbv⟩; exact b.2 hbv
      have hG'_eq : G'.neighborSet w' = insert u' ((G.induce ({v}ᶜ : Set V)).neighborSet w') := by
        ext b
        simp only [G', mem_neighborSet, suppressTwoVertex_adj, Set.mem_insert_iff, comap_adj,
          Function.Embedding.coe_subtype, Subtype.ext_iff, u', w']
        refine ⟨?_, ?_⟩
        · rintro (hadj | ⟨_, ⟨hwu', _⟩ | ⟨_, hbu⟩⟩)
          · exact Or.inr hadj
          · exact False.elim (huw_ne hwu'.symm)
          · exact Or.inl hbu
        · rintro (hbu | hadj)
          · exact Or.inr ⟨huw_ne, Or.inr ⟨trivial, hbu⟩⟩
          · exact Or.inl hadj
      have hu'_not_mem : u' ∉ (G.induce ({v}ᶜ : Set V)).neighborSet w' :=
        fun h ↦ huw_nadj (SimpleGraph.Adj.symm h)
      have hfin_ind : ((G.induce ({v}ᶜ : Set V)).neighborSet w').Finite :=
        ((hG w'.1).1.subset (by
          rintro _ ⟨b, hb, rfl⟩; exact hb)).of_finite_image Subtype.val_injective.injOn
      rw [haw]
      change (G'.neighborSet w').Finite ∧ (G'.neighborSet w').ncard = (G.neighborSet w'.1).ncard
      refine ⟨hG'_eq ▸ hfin_ind.insert u', ?_⟩
      rw [hG'_eq, Set.ncard_insert_of_notMem hu'_not_mem hfin_ind,
        ← Set.ncard_image_of_injective _ Subtype.val_injective,
        ← Set.ncard_insert_of_notMem hv_not_mem (hfin_ind.image Subtype.val), ← hG_eq]
    · have ha_ne_u : a.1 ≠ u := fun h ↦ hau (Subtype.ext h)
      have ha_ne_w : a.1 ≠ w := fun h ↦ haw (Subtype.ext h)
      have ha_nadj_v : ¬ G.Adj a.1 v := by
        intro hadj
        have hmem : a.1 ∈ ({u, w} : Set V) := hNv ▸ hadj.symm
        rcases hmem with h | h
        · exact ha_ne_u h
        · exact ha_ne_w h
      have himg : Subtype.val '' G'.neighborSet a = G.neighborSet a.1 := by
        ext z
        simp only [G', Set.mem_image, mem_neighborSet, suppressTwoVertex_adj, Subtype.exists,
          Set.mem_compl_iff, Set.mem_singleton_iff, exists_and_right, exists_eq_right]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, hadj | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩⟩
          · exact hadj
          · exact False.elim (ha_ne_u h1)
          · exact False.elim (ha_ne_w h1)
        · intro hadj
          have hzv : z ≠ v := fun h ↦ ha_nadj_v (h ▸ hadj)
          exact ⟨hzv, Or.inl hadj⟩
      have hfin : (G'.neighborSet a).Finite :=
        (himg ▸ (hG a.1).1).of_finite_image Subtype.val_injective.injOn
      refine ⟨hfin, ?_⟩
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]

/-- **Lemma 1, Case 2 (`1`-saturation preservation under `2`-vertex suppression)**:
suppressing a `2`-vertex `v` adjacent to a `2`-vertex `u` and a non-adjacent neighbor `w`
preserves `IsSaturatedSubcubic _ 1`. -/
theorem isSaturatedSubcubic_one_suppressTwoVertex {G : SimpleGraph V}
    (hG : IsSaturatedSubcubic G 1) {v u w : V}
    (hv : IsKVertex G 2 v) (hu : IsKVertex G 2 u)
    (hvu : G.Adj v u) (hvw : G.Adj v w) (huw_ne : u ≠ w) (huw_nadj : ¬ G.Adj u w) :
    IsSaturatedSubcubic (suppressTwoVertex G v u w) 1 := by
  let G' := suppressTwoVertex G v u w
  let u' : ({v}ᶜ : Set V) := ⟨u, (G.ne_of_adj hvu).symm⟩
  have hdeg_eq : ∀ a : ({v}ᶜ : Set V),
      (G'.neighborSet a).Finite ∧ (G'.neighborSet a).ncard = (G.neighborSet a.1).ncard :=
    neighborSet_suppressTwoVertex_ncard hG.1 hv hvu hvw huw_ne huw_nadj
  have hK3_iff : ∀ a : ({v}ᶜ : Set V), IsKVertex G' 3 a ↔ IsKVertex G 3 a.1 := fun a ↦
    ⟨fun h ↦ ⟨(hG.1 a.1).1, (hdeg_eq a).2 ▸ h.2⟩,
     fun h ↦ ⟨(hdeg_eq a).1, (hdeg_eq a).2.trans h.2⟩⟩
  refine ⟨fun a ↦ ⟨(hdeg_eq a).1, (hdeg_eq a).2 ▸ (hG.1 a.1).2⟩, fun a ha3 ↦ ?_⟩
  have haG3 : IsKVertex G 3 a.1 := (hK3_iff a).mp ha3
  have hau : a ≠ u' := by
    rintro rfl
    have h2 : (G.neighborSet u).ncard = 2 := hu.2
    have h3 : (G.neighborSet u).ncard = 3 := haG3.2
    omega
  have hsub3 :
      Subtype.val '' {b : ({v}ᶜ : Set V) | G'.Adj a b ∧ IsKVertex G' 3 b} ⊆
        {z : V | G.Adj a.1 z ∧ IsKVertex G 3 z} := by
    rintro _ ⟨b, ⟨hab, hb3⟩, rfl⟩
    have hbG3 : IsKVertex G 3 b.1 := (hK3_iff b).mp hb3
    have hbu : b ≠ u' := by
      rintro rfl
      have h2 : (G.neighborSet u).ncard = 2 := hu.2
      have h3 : (G.neighborSet u).ncard = 3 := hbG3.2
      omega
    have hadjG : G.Adj a.1 b.1 := by
      rcases hab with hadj | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
      · exact hadj
      · exact False.elim (hau (Subtype.ext h1))
      · exact False.elim (hbu (Subtype.ext h2))
    exact ⟨hadjG, hbG3⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (Set.ncard_le_ncard hsub3 ((hG.1 a.1).1.subset fun _ hz ↦ hz.1)).trans (hG.2 a.1 haG3)

/-- **Lemma 1, Case 2 (Suppression coloring extension/recoloring)**: if `u` and `v` are adjacent
`2`-vertices in a finite `1`-saturated subcubic graph `G`, `w ≠ u` is the non-adjacent second
neighbor of `v`, and `suppressTwoVertex G v u w` is `[1, 2, 2, 2, 2]`-packing colorable, then
so is `G`. -/
theorem isPackingColorable_one_two_four_of_suppressTwoVertex [Finite V]
    {G : SimpleGraph V} (hG : IsSaturatedSubcubic G 1)
    {v u w : V} (hv : IsKVertex G 2 v) (hu : IsKVertex G 2 u)
    (hvu : G.Adj v u) (hvw : G.Adj v w) (huw_ne : u ≠ w) (huw_nadj : ¬ G.Adj u w)
    (hc' : (suppressTwoVertex G v u w).IsPackingColorable [1, 2, 2, 2, 2]) :
    G.IsPackingColorable [1, 2, 2, 2, 2] := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let G' := suppressTwoVertex G v u w
  obtain ⟨c', hc'⟩ := hc'
  have hNv : G.neighborSet v = {u, w} := neighborSet_eq_pair_of_isKVertex_two hv hvu hvw huw_ne
  let u' : ({v}ᶜ : Set V) := ⟨u, (G.ne_of_adj hvu).symm⟩
  let w' : ({v}ᶜ : Set V) := ⟨w, (G.ne_of_adj hvw).symm⟩
  have huwG' : G'.Adj u' w' := Or.inr ⟨huw_ne, Or.inl ⟨rfl, rfl⟩⟩
  have hed : ∀ {a b : ({v}ᶜ : Set V)}, G'.edist a b ≤ G.edist a.1 b.1 := by
    intro a b
    refine edist_le_edist_of_avoid_vertex (fun hadj ↦ Or.inl hadj) fun {x y} hxv hvy ↦ ?_
    have hx_mem : x.1 ∈ ({u, w} : Set V) := hNv ▸ hxv.symm
    have hy_mem : y.1 ∈ ({u, w} : Set V) := hNv ▸ hvy
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right
      have hx_ne_y : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      rcases hx_mem with hxu | hxw <;> rcases hy_mem with hyu | hyw
      · exact False.elim (hx_ne_y (hxu.trans hyu.symm))
      · exact Or.inr ⟨huw_ne, Or.inl ⟨hxu, hyw⟩⟩
      · exact Or.inr ⟨huw_ne, Or.inr ⟨hxw, hyu⟩⟩
      · exact False.elim (hx_ne_y (hxw.trans hyw.symm))
  by_cases h0 : c' u' ≠ 0 ∧ c' w' ≠ 0
  · let c0 : V → Fin 5 := fun x ↦ if hx : x = v then 0 else c' ⟨x, hx⟩
    refine ⟨c0, ?_⟩
    rw [isPackingColoring_iff_edist] at hc' ⊢
    intro a b hab hcol
    by_cases ha : a = v <;> by_cases hb : b = v
    · exact False.elim (hab (ha.trans hb.symm))
    · have hca : c0 a = 0 := dite_eq_left ha
      have hcb : c0 b = c' ⟨b, hb⟩ := dite_eq_right hb
      have hcb0 : c' ⟨b, hb⟩ = 0 := hcb.symm.trans (hcol.symm.trans hca)
      have hnadj : ¬ G.Adj a b := fun hadj ↦ by
        rcases (hNv ▸ (ha ▸ hadj) : b ∈ ({u, w} : Set V)) with rfl | rfl
        · exact h0.1 hcb0
        · exact h0.2 hcb0
      simp only [hca]
      change (1 : ℕ∞) < G.edist a b
      by_contra! hle
      rcases edist_le_one_iff_adj_or_eq.mp hle with hadj | rfl
      · exact hnadj hadj
      · exact hab rfl
    · have hca : c0 a = c' ⟨a, ha⟩ := dite_eq_right ha
      have hcb : c0 b = 0 := dite_eq_left hb
      have hca0 : c' ⟨a, ha⟩ = 0 := hca.symm.trans (hcol.trans hcb)
      have hnadj : ¬ G.Adj b a := fun hadj ↦ by
        rcases (hNv ▸ (hb ▸ hadj) : a ∈ ({u, w} : Set V)) with rfl | rfl
        · exact h0.1 hca0
        · exact h0.2 hca0
      simp only [hca, hca0]
      change (1 : ℕ∞) < G.edist a b
      by_contra! hle
      rcases edist_le_one_iff_adj_or_eq.mp hle with hadj | rfl
      · exact hnadj hadj.symm
      · exact hab rfl
    · have hca : c0 a = c' ⟨a, ha⟩ := dite_eq_right ha
      have hcb : c0 b = c' ⟨b, hb⟩ := dite_eq_right hb
      simp only [hca]
      have hab' : (⟨a, ha⟩ : ({v}ᶜ : Set V)) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
      exact (hc' hab' (hca.symm.trans (hcol.trans hcb))).trans_le hed
  · -- Exactly one of u', w' has color 0 in c'
    have hnot_both_zero : ¬ (c' u' = 0 ∧ c' w' = 0) := by
      rintro ⟨hcu, hcw⟩
      have huw'_ne : u' ≠ w' := fun h ↦ huw_ne (congrArg Subtype.val h)
      have hlt := (isPackingColoring_iff_edist.mp hc') huw'_ne (hcu.trans hcw.symm)
      simp only [hcu] at hlt
      exact hlt.not_ge (edist_eq_one_iff_adj.mpr huwG').le
    obtain ⟨x₀, y₀, hx₀_zero, hy₀_ne_zero, hpair_set, hxy_adjG', hxy_nadjG⟩ :
        ∃ x₀ y₀ : ({v}ᶜ : Set V),
          c' x₀ = 0 ∧ c' y₀ ≠ 0 ∧ ({x₀.1, y₀.1} : Set V) = {u, w} ∧
          G'.Adj x₀ y₀ ∧ ¬ G.Adj x₀.1 y₀.1 := by
      by_cases hcu : c' u' = 0
      · have hcw : c' w' ≠ 0 := fun hcw ↦ hnot_both_zero ⟨hcu, hcw⟩
        exact ⟨u', w', hcu, hcw, rfl, huwG', huw_nadj⟩
      · have hcw : c' w' = 0 := by_contra fun hcw ↦ h0 ⟨hcu, hcw⟩
        exact ⟨w', u', hcw, hcu, Set.pair_comm w u, huwG'.symm, fun h ↦ huw_nadj h.symm⟩
    have hNv_xy : G.neighborSet v = {x₀.1, y₀.1} := hNv.trans hpair_set.symm
    have hxy_ne : x₀ ≠ y₀ := fun h ↦ hy₀_ne_zero (h ▸ hx₀_zero)
    let N_other : Finset ({v}ᶜ : Set V) :=
      ((G'.neighborFinset x₀).erase y₀) ∪ ((G'.neighborFinset y₀).erase x₀)
    have hy_in_x : y₀ ∈ G'.neighborFinset x₀ := by
      rw [mem_neighborFinset]; exact hxy_adjG'
    have hx_in_y : x₀ ∈ G'.neighborFinset y₀ := by
      rw [mem_neighborFinset]; exact hxy_adjG'.symm
    have hN_other_card : N_other.card ≤ 3 := by
      have hdeg_eq := neighborSet_suppressTwoVertex_ncard hG.1 hv hvu hvw huw_ne huw_nadj
      have hdeg_u' : G'.degree u' = 2 := by
        rw [← ncard_neighborSet, (hdeg_eq u').2]; exact hu.2
      have hdeg_w' : G'.degree w' ≤ 3 := by
        rw [← ncard_neighborSet, (hdeg_eq w').2]; exact (hG.1 w).2
      have hdeg_sum : G'.degree x₀ + G'.degree y₀ ≤ 5 := by
        have hx_mem : x₀.1 ∈ ({u, w} : Set V) := hpair_set ▸ Set.mem_insert x₀.1 {y₀.1}
        have hy_mem : y₀.1 ∈ ({u, w} : Set V) :=
          hpair_set ▸ Set.mem_insert_of_mem x₀.1 (Set.mem_singleton y₀.1)
        rcases hx_mem with hxu | hxw <;> rcases hy_mem with hyu | hyw
        · exact False.elim (hxy_ne (Subtype.ext (hxu.trans hyu.symm)))
        · have hx_eq : x₀ = u' := Subtype.ext hxu
          have hy_eq : y₀ = w' := Subtype.ext hyw
          rw [hx_eq, hy_eq]; omega
        · have hx_eq : x₀ = w' := Subtype.ext hxw
          have hy_eq : y₀ = u' := Subtype.ext hyu
          rw [hx_eq, hy_eq]; omega
        · exact False.elim (hxy_ne (Subtype.ext (hxw.trans hyw.symm)))
      calc N_other.card
          ≤ ((G'.neighborFinset x₀).erase y₀).card + ((G'.neighborFinset y₀).erase x₀).card :=
            Finset.card_union_le _ _
        _ = (G'.degree x₀ - 1) + (G'.degree y₀ - 1) := by
            rw [Finset.card_erase_of_mem hy_in_x, Finset.card_erase_of_mem hx_in_y,
              card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
        _ ≤ 3 := by
            have h1 : 1 ≤ G'.degree x₀ := by
              rw [← card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨y₀, hy_in_x⟩
            have h2 : 1 ≤ G'.degree y₀ := by
              rw [← card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨x₀, hx_in_y⟩
            omega
    let S_cand : Finset ({v}ᶜ : Set V) := insert y₀ N_other
    have hy₀_not_N : y₀ ∉ N_other := by
      simp only [N_other, Finset.mem_union, Finset.mem_erase, ne_eq, not_true_eq_false,
        false_and, false_or, mem_neighborFinset, SimpleGraph.irrefl, and_false, not_false_eq_true]
    have hS_cand_card : S_cand.card ≤ 4 := by
      rw [Finset.card_insert_of_notMem hy₀_not_N]; omega
    let fourColors : Finset (Fin 5) := {1, 2, 3, 4}
    by_cases hex : ∃ k ∈ fourColors, k ∉ S_cand.image c'
    · -- Case 2b(i): Some color k ∈ {1, 2, 3, 4} is unused in S_cand, so color v with k
      obtain ⟨k, hk4, hk_not⟩ := hex
      have hk0 : k ≠ 0 := by fin_cases k <;> simp [fourColors] at hk4 ⊢
      have hval_k : ([1, 2, 2, 2, 2] : List ℕ)[k] = 2 := by fin_cases k <;> simp at hk0 ⊢
      let ck : V → Fin 5 := fun x ↦ if hx : x = v then k else c' ⟨x, hx⟩
      refine ⟨ck, ?_⟩
      rw [isPackingColoring_iff_edist] at hc' ⊢
      intro a b hab hcol
      by_cases ha : a = v <;> by_cases hb : b = v
      · exact False.elim (hab (ha.trans hb.symm))
      · have hca : ck a = k := dite_eq_left ha
        have hcb : ck b = c' ⟨b, hb⟩ := dite_eq_right hb
        have hcb_eq : c' ⟨b, hb⟩ = k := hcb.symm.trans (hcol.symm.trans hca)
        simp only [hca, hval_k]
        by_contra! hle
        rw [ha] at hle
        obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
          (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hle)
        rw [← hp] at hle
        have hlen : p.length ≤ 2 := Nat.cast_le.mp hle
        cases p with
        | nil => exact hb rfl
        | @cons _ z _ haz q =>
          have hz_mem : z ∈ ({x₀.1, y₀.1} : Set V) := hNv_xy ▸ haz
          cases q with
          | nil =>
            rcases hz_mem with rfl | rfl
            · exact hk0 (hcb_eq.symm.trans hx₀_zero)
            · apply hk_not
              exact Finset.mem_image.mpr ⟨y₀, Finset.mem_insert_self y₀ N_other, hcb_eq⟩
          | @cons _ t _ hzt r =>
            cases r with
            | nil =>
              apply hk_not
              refine Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_insert_of_mem ?_, hcb_eq⟩
              simp only [N_other, Finset.mem_union, Finset.mem_erase, mem_neighborFinset]
              rcases hz_mem with rfl | rfl
              · by_cases hby : (⟨b, hb⟩ : ({v}ᶜ : Set V)) = y₀
                · subst hby
                  exact False.elim (hxy_nadjG hzt)
                · exact Or.inl ⟨hby, Or.inl hzt⟩
              · by_cases hbx : (⟨b, hb⟩ : ({v}ᶜ : Set V)) = x₀
                · subst hbx
                  exact False.elim (hxy_nadjG hzt.symm)
                · exact Or.inr ⟨hbx, Or.inl hzt⟩
            | cons _ _ =>
              simp only [Walk.length_cons] at hlen
              omega
      · have hca : ck a = c' ⟨a, ha⟩ := dite_eq_right ha
        have hcb : ck b = k := dite_eq_left hb
        have hca_eq : c' ⟨a, ha⟩ = k := hca.symm.trans (hcol.trans hcb)
        simp only [hca, hca_eq, hval_k]
        by_contra! hle
        rw [G.edist_comm, hb] at hle
        obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
          (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hle)
        rw [← hp] at hle
        have hlen : p.length ≤ 2 := Nat.cast_le.mp hle
        cases p with
        | nil => exact ha rfl
        | @cons _ z _ hbz q =>
          have hz_mem : z ∈ ({x₀.1, y₀.1} : Set V) := hNv_xy ▸ hbz
          cases q with
          | nil =>
            rcases hz_mem with rfl | rfl
            · exact hk0 (hca_eq.symm.trans hx₀_zero)
            · apply hk_not
              exact Finset.mem_image.mpr ⟨y₀, Finset.mem_insert_self y₀ N_other, hca_eq⟩
          | @cons _ t _ hzt r =>
            cases r with
            | nil =>
              apply hk_not
              refine Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_insert_of_mem ?_, hca_eq⟩
              simp only [N_other, Finset.mem_union, Finset.mem_erase, mem_neighborFinset]
              rcases hz_mem with rfl | rfl
              · by_cases hay : (⟨a, ha⟩ : ({v}ᶜ : Set V)) = y₀
                · subst hay
                  exact False.elim (hxy_nadjG hzt)
                · exact Or.inl ⟨hay, Or.inl hzt⟩
              · by_cases hax : (⟨a, ha⟩ : ({v}ᶜ : Set V)) = x₀
                · subst hax
                  exact False.elim (hxy_nadjG hzt.symm)
                · exact Or.inr ⟨hax, Or.inl hzt⟩
            | cons _ _ =>
              simp only [Walk.length_cons] at hlen
              omega
      · have hca : ck a = c' ⟨a, ha⟩ := dite_eq_right ha
        have hcb : ck b = c' ⟨b, hb⟩ := dite_eq_right hb
        simp only [hca]
        have hab' : (⟨a, ha⟩ : ({v}ᶜ : Set V)) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
        exact (hc' hab' (hca.symm.trans (hcol.trans hcb))).trans_le hed
    · -- Case 2b(ii): All 4 colors {1, 2, 3, 4} appear in S_cand.image c', so c' is injective
      -- on S_cand and maps S_cand into {1, 2, 3, 4}. Recolor y₀ by 0 and color v by c' y₀!
      push Not at hex
      have hsub_four : fourColors ⊆ S_cand.image c' := fun k hk ↦ hex k hk
      have h4 : fourColors.card = 4 := by decide
      have himg_le_cand : (S_cand.image c').card ≤ S_cand.card := Finset.card_image_le
      have himg_le4 : (S_cand.image c').card ≤ fourColors.card := by omega
      have hcard_ge : 4 ≤ (S_cand.image c').card := h4 ▸ Finset.card_le_card hsub_four
      have hinj_S : Set.InjOn c' (S_cand : Set ({v}ᶜ : Set V)) :=
        Finset.injOn_of_card_image_eq (by omega)
      have himg_eq : S_cand.image c' = fourColors :=
        (Finset.eq_of_subset_of_card_le hsub_four himg_le4).symm
      have hN_ne_zero : ∀ z ∈ N_other, c' z ≠ 0 := by
        intro z hz hcz0
        have hmem : (0 : Fin 5) ∈ fourColors :=
          hcz0 ▸ (himg_eq ▸ Finset.mem_image_of_mem c' (Finset.mem_insert_of_mem hz))
        simp [fourColors] at hmem
      have hN_ne_y : ∀ z ∈ N_other, c' z ≠ c' y₀ := by
        intro z hz hcol
        have heq := hinj_S (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hz))
          (Finset.mem_coe.mpr (Finset.mem_insert_self y₀ N_other)) hcol
        exact hy₀_not_N (heq ▸ hz)
      let i₀ : Fin 5 := c' y₀
      have hi₀_val : ([1, 2, 2, 2, 2] : List ℕ)[i₀] = 2 := by
        rcases h_i₀ : i₀ with ⟨val, hlt⟩
        have hval0 : val ≠ 0 := fun hv0 ↦ hy₀_ne_zero (h_i₀.trans (Fin.ext hv0))
        interval_cases val <;> simp at hval0 ⊢
      let c : V → Fin 5 := fun x ↦
        if hx : x = v then i₀ else if x = y₀.1 then 0 else c' ⟨x, hx⟩
      refine ⟨c, ?_⟩
      rw [isPackingColoring_iff_edist] at hc' ⊢
      intro a b hab hcol
      by_cases ha : a = v <;> by_cases hb : b = v
      · exact False.elim (hab (ha.trans hb.symm))
      · -- a = v, b ≠ v: c v = i₀ ≠ 0, so b ≠ y₀.1 and c' ⟨b, hb⟩ = i₀
        have hca : c a = i₀ := dite_eq_left ha
        have hby : b ≠ y₀.1 := by
          rintro rfl
          have hcy0 : c y₀.1 = 0 := by
            change (if hx : y₀.1 = v then i₀ else if y₀.1 = y₀.1 then 0 else c' ⟨y₀.1, hx⟩) = 0
            split_ifs <;> simp_all
          exact hy₀_ne_zero (hca.symm.trans (hcol.trans hcy0))
        have hcb : c b = c' ⟨b, hb⟩ := by
          change (if hx : b = v then i₀ else if b = y₀.1 then 0 else c' ⟨b, hx⟩) = c' ⟨b, hb⟩
          split_ifs
          rfl
        have hcb_i₀ : c' ⟨b, hb⟩ = i₀ := hcb.symm.trans (hcol.symm.trans hca)
        simp only [hca, hi₀_val]
        by_contra! hle
        rw [ha] at hle
        obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
          (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hle)
        rw [← hp] at hle
        have hlen : p.length ≤ 2 := Nat.cast_le.mp hle
        cases p with
        | nil => exact hb rfl
        | @cons _ z _ haz q =>
          have hz_mem : z ∈ ({x₀.1, y₀.1} : Set V) := hNv_xy ▸ haz
          cases q with
          | nil =>
            rcases hz_mem with rfl | rfl
            · have : (⟨x₀.1, hb⟩ : ({v}ᶜ : Set V)) = x₀ := rfl
              rw [this, hx₀_zero] at hcb_i₀
              exact hy₀_ne_zero hcb_i₀.symm
            · exact hby rfl
          | @cons _ t _ hzt r =>
            cases r with
            | nil =>
              have hb_mem : (⟨b, hb⟩ : ({v}ᶜ : Set V)) ∈ N_other := by
                simp only [N_other, Finset.mem_union, Finset.mem_erase, mem_neighborFinset]
                rcases hz_mem with rfl | rfl
                · exact Or.inl ⟨fun h ↦ hby (congrArg Subtype.val h), Or.inl hzt⟩
                · by_cases hbx : (⟨b, hb⟩ : ({v}ᶜ : Set V)) = x₀
                  · subst hbx
                    exact False.elim (hxy_nadjG hzt.symm)
                  · exact Or.inr ⟨hbx, Or.inl hzt⟩
              exact hN_ne_y ⟨b, hb⟩ hb_mem hcb_i₀
            | cons _ _ =>
              simp only [Walk.length_cons] at hlen
              omega
      · -- a ≠ v, b = v: symmetric to above
        have hcb : c b = i₀ := dite_eq_left hb
        have hay : a ≠ y₀.1 := by
          rintro rfl
          have hca0 : c y₀.1 = 0 := by
            change (if hx : y₀.1 = v then i₀ else if y₀.1 = y₀.1 then 0 else c' ⟨y₀.1, hx⟩) = 0
            split_ifs <;> simp_all
          exact hy₀_ne_zero (hcb.symm.trans (hcol.symm.trans hca0))
        have hca : c a = c' ⟨a, ha⟩ := by
          change (if hx : a = v then i₀ else if a = y₀.1 then 0 else c' ⟨a, hx⟩) = c' ⟨a, ha⟩
          split_ifs
          rfl
        have hca_i₀ : c' ⟨a, ha⟩ = i₀ := hca.symm.trans (hcol.trans hcb)
        simp only [hca, hca_i₀, hi₀_val]
        by_contra! hle
        rw [G.edist_comm, hb] at hle
        obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
          (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hle)
        rw [← hp] at hle
        have hlen : p.length ≤ 2 := Nat.cast_le.mp hle
        cases p with
        | nil => exact ha rfl
        | @cons _ z _ hbz q =>
          have hz_mem : z ∈ ({x₀.1, y₀.1} : Set V) := hNv_xy ▸ hbz
          cases q with
          | nil =>
            rcases hz_mem with rfl | rfl
            · have : (⟨x₀.1, ha⟩ : ({v}ᶜ : Set V)) = x₀ := rfl
              rw [this, hx₀_zero] at hca_i₀
              exact hy₀_ne_zero hca_i₀.symm
            · exact hay rfl
          | @cons _ t _ hzt r =>
            cases r with
            | nil =>
              have ha_mem : (⟨a, ha⟩ : ({v}ᶜ : Set V)) ∈ N_other := by
                simp only [N_other, Finset.mem_union, Finset.mem_erase, mem_neighborFinset]
                rcases hz_mem with rfl | rfl
                · exact Or.inl ⟨fun h ↦ hay (congrArg Subtype.val h), Or.inl hzt⟩
                · by_cases hax : (⟨a, ha⟩ : ({v}ᶜ : Set V)) = x₀
                  · subst hax
                    exact False.elim (hxy_nadjG hzt.symm)
                  · exact Or.inr ⟨hax, Or.inl hzt⟩
              exact hN_ne_y ⟨a, ha⟩ ha_mem hca_i₀
            | cons _ _ =>
              simp only [Walk.length_cons] at hlen
              omega
      · -- a ≠ v and b ≠ v
        by_cases hay : a = y₀.1 <;> by_cases hby : b = y₀.1
        · exact False.elim (hab (hay.trans hby.symm))
        · -- a = y₀.1, b ≠ y₀.1, so c a = c b = 0
          have hca : c a = 0 := by
            change (if hx : a = v then i₀ else if a = y₀.1 then 0 else c' ⟨a, hx⟩) = 0
            split_ifs
            rfl
          have hcb : c b = c' ⟨b, hb⟩ := by
            change (if hx : b = v then i₀ else if b = y₀.1 then 0 else c' ⟨b, hx⟩) = c' ⟨b, hb⟩
            split_ifs
            rfl
          have hcb0 : c' ⟨b, hb⟩ = 0 := hcb.symm.trans (hcol.symm.trans hca)
          simp only [hca]
          change (1 : ℕ∞) < G.edist a b
          by_contra! hle
          rcases edist_le_one_iff_adj_or_eq.mp hle with hadj | rfl
          · by_cases hbx : (⟨b, hb⟩ : ({v}ᶜ : Set V)) = x₀
            · subst hbx
              exact hxy_nadjG (hay ▸ hadj).symm
            · have hb_mem : (⟨b, hb⟩ : ({v}ᶜ : Set V)) ∈ N_other := by
                simp only [N_other, Finset.mem_union, Finset.mem_erase, mem_neighborFinset]
                exact Or.inr ⟨hbx, Or.inl (hay ▸ hadj)⟩
              exact hN_ne_zero ⟨b, hb⟩ hb_mem hcb0
          · exact hab rfl
        · -- a ≠ y₀.1, b = y₀.1, so c a = c b = 0
          have hca : c a = c' ⟨a, ha⟩ := by
            change (if hx : a = v then i₀ else if a = y₀.1 then 0 else c' ⟨a, hx⟩) = c' ⟨a, ha⟩
            split_ifs
            rfl
          have hcb : c b = 0 := by
            change (if hx : b = v then i₀ else if b = y₀.1 then 0 else c' ⟨b, hx⟩) = 0
            split_ifs
            rfl
          have hca0 : c' ⟨a, ha⟩ = 0 := hca.symm.trans (hcol.trans hcb)
          simp only [hca, hca0]
          change (1 : ℕ∞) < G.edist a b
          by_contra! hle
          rcases edist_le_one_iff_adj_or_eq.mp hle with hadj | rfl
          · by_cases hax : (⟨a, ha⟩ : ({v}ᶜ : Set V)) = x₀
            · subst hax
              exact hxy_nadjG (hby ▸ hadj)
            · have ha_mem : (⟨a, ha⟩ : ({v}ᶜ : Set V)) ∈ N_other := by
                simp only [N_other, Finset.mem_union, Finset.mem_erase, mem_neighborFinset]
                exact Or.inr ⟨hax, Or.inl (hby ▸ hadj).symm⟩
              exact hN_ne_zero ⟨a, ha⟩ ha_mem hca0
          · exact hab rfl
        · -- a, b ∉ {v, y₀.1}, so c agrees with c' on both
          have hca : c a = c' ⟨a, ha⟩ := by
            change (if hx : a = v then i₀ else if a = y₀.1 then 0 else c' ⟨a, hx⟩) = c' ⟨a, ha⟩
            split_ifs
            rfl
          have hcb : c b = c' ⟨b, hb⟩ := by
            change (if hx : b = v then i₀ else if b = y₀.1 then 0 else c' ⟨b, hx⟩) = c' ⟨b, hb⟩
            split_ifs
            rfl
          simp only [hca]
          have hab' : (⟨a, ha⟩ : ({v}ᶜ : Set V)) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
          exact (hc' hab' (hca.symm.trans (hcol.trans hcb))).trans_le hed

/-- **Lemma 1** (`\label{le1}`, `main.tex` lines 399–407):
Let $G$ be a finite $1$-saturated subcubic graph that is not $(1, 2^4)$-packing colorable with the
minimum number of vertices among such counterexamples. Then:
1. Every vertex of $G$ has degree $2$ or $3$;
2. No two $2$-vertices in $G$ are adjacent. -/
theorem no_adj_two_vertices_of_min_counterexample_12222 {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hG : IsSaturatedSubcubic G 1)
    (hnot : ¬ G.IsPackingColorable [1, 2, 2, 2, 2])
    (hmin : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      IsSaturatedSubcubic H 1 → ¬ H.IsPackingColorable [1, 2, 2, 2, 2] →
      Fintype.card V ≤ Fintype.card W) :
    (∀ v : V, IsKVertex G 2 v ∨ IsKVertex G 3 v) ∧
      (∀ ⦃u v : V⦄, IsKVertex G 2 u → IsKVertex G 2 v → ¬ G.Adj u v) := by
  classical
  have hcard_lt : ∀ v : V, Fintype.card ({v}ᶜ : Set V) < Fintype.card V := by
    intro v
    rw [Fintype.card_compl_set]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have h1 : Fintype.card ({v} : Set V) = 1 := Fintype.card_unique
    omega
  have hdeg23 : ∀ v : V, IsKVertex G 2 v ∨ IsKVertex G 3 v := by
    intro v
    have hle3 : G.degree v ≤ 3 := (isSubcubic_iff_degree_le_three.mp hG.1) v
    by_cases hle1 : G.degree v ≤ 1
    · exfalso
      have hG' : IsSaturatedSubcubic (G.induce ({v}ᶜ : Set V)) 1 := hG.induce ({v}ᶜ : Set V)
      have hcol' : (G.induce ({v}ᶜ : Set V)).IsPackingColorable [1, 2, 2, 2, 2] := by
        by_contra hnot'
        have hle := hmin (G.induce ({v}ᶜ : Set V)) hG' hnot'
        have hlt := hcard_lt v
        omega
      exact hnot (isPackingColorable_one_two_four_of_induce_compl_degree_le_one hG.1 hle1 hcol')
    · interval_cases hdeg : G.degree v
      · left; exact isKVertex_iff_degree_eq.mpr hdeg
      · right; exact isKVertex_iff_degree_eq.mpr hdeg
  refine ⟨hdeg23, fun u v hu hv huv ↦ ?_⟩
  have hdeg_v : G.degree v = 2 := isKVertex_iff_degree_eq.mp hv
  have hv_pos : 0 < ((G.neighborFinset v).erase u).card := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm),
      card_neighborFinset_eq_degree, hdeg_v]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hv_pos
  rw [Finset.mem_erase, mem_neighborFinset] at hw
  obtain ⟨hwu, hvw⟩ := hw
  by_cases huw : G.Adj u w
  · have hG' : IsSaturatedSubcubic (G.induce ({v}ᶜ : Set V)) 1 := hG.induce ({v}ᶜ : Set V)
    have hcol' : (G.induce ({v}ᶜ : Set V)).IsPackingColorable [1, 2, 2, 2, 2] := by
      by_contra hnot'
      have hle := hmin (G.induce ({v}ᶜ : Set V)) hG' hnot'
      have hlt := hcard_lt v
      omega
    exact hnot (isPackingColorable_one_two_four_of_induce_compl_triangle
      hG hv hu huv.symm hvw hwu.symm huw hcol')
  · have hG' : IsSaturatedSubcubic (suppressTwoVertex G v u w) 1 :=
      isSaturatedSubcubic_one_suppressTwoVertex hG hv hu huv.symm hvw hwu.symm huw
    have hcol' : (suppressTwoVertex G v u w).IsPackingColorable [1, 2, 2, 2, 2] := by
      by_contra hnot'
      have hle := hmin (suppressTwoVertex G v u w) hG' hnot'
      have hlt := hcard_lt v
      omega
    exact hnot (isPackingColorable_one_two_four_of_suppressTwoVertex
      hG hv hu huv.symm hvw hwu.symm huw hcol')

end LemmaOne

/-! ### 3. Theorem 2: `(1, 2, 2, 2, 2)`-Packing Coloring -/

section TheoremTwo

variable {V : Type*}

private lemma ncard_finset_biUnion_le {α β : Type*} (F : Finset α)
    (f : α → Set β) (hf : ∀ a ∈ F, (f a).Finite) :
    (⋃ a ∈ F, f a).ncard ≤ ∑ a ∈ F, (f a).ncard := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (⋃ b ∈ insert a s, f b) = f a ∪ ⋃ b ∈ s, f b := by
      ext z
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_insert, Set.mem_union]
      refine ⟨?_, ?_⟩
      · rintro ⟨b, hmem, hzb⟩
        rcases hmem with rfl | hbs
        · exact Or.inl hzb
        · exact Or.inr ⟨b, hbs, hzb⟩
      · rintro (hza | ⟨b, hbs, hzb⟩)
        · exact ⟨a, Or.inl rfl, hza⟩
        · exact ⟨b, Or.inr hbs, hzb⟩
    rw [hrew, Finset.sum_insert ha]
    exact (Set.ncard_union_le (f a) _).trans
      (Nat.add_le_add_left (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) _)

/-- In any `1`-saturated subcubic graph `G`, every `3`-vertex `x` has at most `3` other
`3`-vertices at distance `1` or `2` in `G`. -/
theorem ncard_three_vertex_graphPower_two_le_three {G : SimpleGraph V}
    (hG : IsSaturatedSubcubic G 1) {x : V} (hx : IsKVertex G 3 x) :
    {z : V | IsKVertex G 3 z ∧ (G.graphPower 2).Adj x z}.ncard ≤ 3 := by
  classical
  let A : Set V := {y : V | G.Adj x y ∧ IsKVertex G 3 y}
  let B : Set V := G.neighborSet x \ A
  have hfin_N : (G.neighborSet x).Finite := hx.1
  have hA_sub : A ⊆ G.neighborSet x := fun _ hy ↦ hy.1
  have hfin_A : A.Finite := hfin_N.subset hA_sub
  have hfin_B : B.Finite := hfin_N.sdiff
  have hAB_sum : A.ncard + B.ncard = 3 := by
    have h := Set.ncard_sdiff_add_ncard_of_subset hA_sub hfin_N
    change B.ncard + A.ncard = (G.neighborSet x).ncard at h
    rw [hx.2] at h
    omega
  have hsub :
      {z : V | IsKVertex G 3 z ∧ (G.graphPower 2).Adj x z} ⊆
        A ∪ ⋃ y ∈ B, (G.neighborSet y \ {x}) := by
    intro z ⟨hz3, hadj2⟩
    obtain ⟨hxz_ne, hxz_le⟩ := graphPower_adj.mp hadj2
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hxz_le)
    rw [← hp] at hxz_le
    have hlen : p.length ≤ 2 := Nat.cast_le.mp hxz_le
    cases p with
    | nil => exact False.elim (hxz_ne rfl)
    | @cons _ y _ hxy q =>
      cases q with
      | nil =>
        exact Set.mem_union_left _ ⟨hxy, hz3⟩
      | @cons _ w _ hyw r =>
        cases r with
        | nil =>
          apply Set.mem_union_right
          have hyB : y ∈ B := by
            refine ⟨hxy, fun hyA ↦ ?_⟩
            have hy3 : IsKVertex G 3 y := hyA.2
            have hfin_y : {u : V | G.Adj y u ∧ IsKVertex G 3 u}.Finite :=
              (hG.1 y).1.subset fun _ hu ↦ hu.1
            have hpair_sub : ({x, z} : Set V) ⊆ {u : V | G.Adj y u ∧ IsKVertex G 3 u} := by
              intro u hu
              rcases hu with rfl | rfl
              · exact ⟨hxy.symm, hx⟩
              · exact ⟨hyw, hz3⟩
            have h2 : 2 ≤ {u : V | G.Adj y u ∧ IsKVertex G 3 u}.ncard := by
              rw [← Set.ncard_pair hxz_ne]
              exact Set.ncard_le_ncard hpair_sub hfin_y
            have h1 : {u : V | G.Adj y u ∧ IsKVertex G 3 u}.ncard ≤ 1 := hG.2 y hy3
            omega
          exact Set.mem_biUnion hyB ⟨hyw, hxz_ne.symm⟩
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen
          omega
  have hfin_bi : (⋃ y ∈ B, (G.neighborSet y \ {x})).Finite :=
    hfin_B.biUnion fun y _ ↦ (hG.1 y).1.sdiff
  have hB_bound : (⋃ y ∈ B, (G.neighborSet y \ {x})).ncard ≤ B.ncard := by
    let F_B : Finset V := hfin_B.toFinset
    have hF_B : (F_B : Set V) = B := hfin_B.coe_toFinset
    have hbi_eq :
        (⋃ y ∈ B, (G.neighborSet y \ {x})) =
          ⋃ y ∈ F_B, (G.neighborSet y \ {x}) := by
      simp [F_B]
    rw [hbi_eq, ← hF_B, Set.ncard_coe_finset]
    calc (⋃ y ∈ F_B, (G.neighborSet y \ {x})).ncard
        ≤ ∑ y ∈ F_B, (G.neighborSet y \ {x}).ncard :=
          ncard_finset_biUnion_le F_B (fun y ↦ G.neighborSet y \ {x})
            (fun y _ ↦ (hG.1 y).1.sdiff)
      _ ≤ ∑ _ ∈ F_B, 1 := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hyB : y ∈ B := hfin_B.mem_toFinset.mp hy
          have hy_not3 : ¬ IsKVertex G 3 y := fun hy3 ↦ hyB.2 ⟨hyB.1, hy3⟩
          have hy_le2 : (G.neighborSet y).ncard ≤ 2 := by
            have := (hG.1 y).2
            have hfin_y := (hG.1 y).1
            by_contra! hge3
            exact hy_not3 ⟨hfin_y, by omega⟩
          have hx_mem_y : x ∈ G.neighborSet y := hyB.1.symm
          rw [Set.ncard_sdiff_singleton_of_mem hx_mem_y]
          omega
      _ = F_B.card := by simp
  calc {z : V | IsKVertex G 3 z ∧ (G.graphPower 2).Adj x z}.ncard
      ≤ (A ∪ ⋃ y ∈ B, (G.neighborSet y \ {x})).ncard :=
        Set.ncard_le_ncard hsub (hfin_A.union hfin_bi)
    _ ≤ A.ncard + (⋃ y ∈ B, (G.neighborSet y \ {x})).ncard :=
        Set.ncard_union_le A _
    _ ≤ A.ncard + B.ncard := Nat.add_le_add_left hB_bound _
    _ = 3 := hAB_sum

/-- In any `1`-saturated subcubic graph `G`, the subgraph of `G.graphPower 2` induced on
the `3`-vertices is `3`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_three_vertices_graphPower_two {G : SimpleGraph V}
    (hG : IsSaturatedSubcubic G 1) :
    ((G.graphPower 2).induce {v : V | IsKVertex G 3 v}).IsSubgraphDegenerate 3 := by
  rw [isSubgraphDegenerate_def]
  intro S _ ⟨x, hxS⟩
  let V₃ : Set V := {v : V | IsKVertex G 3 v}
  let H : SimpleGraph V₃ := (G.graphPower 2).induce V₃
  refine ⟨x, hxS, ?_⟩
  have hsub : Subtype.val '' {w ∈ S | H.Adj x w} ⊆
      {z : V | IsKVertex G 3 z ∧ (G.graphPower 2).Adj x.1 z} := by
    rintro _ ⟨w, ⟨_, hadj⟩, rfl⟩
    exact ⟨w.2, hadj⟩
  have hfin_target : {z : V | IsKVertex G 3 z ∧ (G.graphPower 2).Adj x.1 z}.Finite := by
    have hsub_ball :
        {z : V | IsKVertex G 3 z ∧ (G.graphPower 2).Adj x.1 z} ⊆
          G.neighborSet x.1 ∪ ⋃ y ∈ G.neighborSet x.1, G.neighborSet y := by
      intro z ⟨_, hadj2⟩
      obtain ⟨hxz_ne, hxz_le⟩ := graphPower_adj.mp hadj2
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hxz_le)
      rw [← hp] at hxz_le
      have hlen : p.length ≤ 2 := Nat.cast_le.mp hxz_le
      cases p with
      | nil => exact False.elim (hxz_ne rfl)
      | @cons _ y _ hxy q =>
        cases q with
        | nil => exact Set.mem_union_left _ hxy
        | @cons _ w _ hyw r =>
          cases r with
          | nil => exact Set.mem_union_right _ (Set.mem_biUnion hxy hyw)
          | cons _ _ => simp only [Walk.length_cons] at hlen; omega
    exact ((hG.1 x.1).1.union ((hG.1 x.1).1.biUnion fun y _ ↦ (hG.1 y).1)).subset hsub_ball
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (Set.ncard_le_ncard hsub hfin_target).trans
    (ncard_three_vertex_graphPower_two_le_three hG x.2)

/-- **Theorem 2** (`\label{thm4}`, `main.tex` lines 416–423):
Every finite $1$-saturated subcubic graph is $(1, 2^4)$-packing colorable. -/
theorem isPackingColorable_one_two_four_of_isSaturatedSubcubic_one {V : Type u} [Finite V]
    {G : SimpleGraph V} (hG : IsSaturatedSubcubic G 1) :
    G.IsPackingColorable [1, 2, 2, 2, 2] := by
  classical
  by_contra hnot
  let P : ℕ → Prop := fun n ↦
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W),
      Nat.card W = n ∧ IsSaturatedSubcubic H 1 ∧ ¬ H.IsPackingColorable [1, 2, 2, 2, 2]
  have hex : ∃ n : ℕ, P n :=
    ⟨Nat.card V, V, ‹Finite V›, G, rfl, hG, hnot⟩
  obtain ⟨V₀, instFin, G₀, hcard₀, hG₀, hnot₀⟩ := Nat.find_spec hex
  have : Fintype V₀ := Fintype.ofFinite V₀
  have hmin : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      IsSaturatedSubcubic H 1 → ¬ H.IsPackingColorable [1, 2, 2, 2, 2] →
      Fintype.card V₀ ≤ Fintype.card W := by
    intro W instW H hH hHnot
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard₀]
    exact Nat.find_min' hex ⟨W, Finite.of_fintype W, H, rfl, hH, hHnot⟩
  obtain ⟨hdeg23, hno_adj2⟩ := no_adj_two_vertices_of_min_counterexample_12222 hG₀ hnot₀ hmin
  let V₃ : Set V₀ := {v : V₀ | IsKVertex G₀ 3 v}
  let H : SimpleGraph V₃ := (G₀.graphPower 2).induce V₃
  obtain ⟨C₃⟩ := (isSubgraphDegenerate_three_vertices_graphPower_two hG₀).colorable_of_finite
  let c : V₀ → Fin 5 := fun v ↦
    if hv : IsKVertex G₀ 3 v then (C₃ ⟨v, hv⟩).succ else 0
  apply hnot₀
  refine ⟨c, (isPackingColoring_iff_edist).mpr ?_⟩
  intro x y hxy hcol
  by_cases hx3 : IsKVertex G₀ 3 x <;> by_cases hy3 : IsKVertex G₀ 3 y
  · have hcx : c x = (C₃ ⟨x, hx3⟩).succ := dite_eq_left hx3
    have hcy : c y = (C₃ ⟨y, hy3⟩).succ := dite_eq_left hy3
    have hC_eq : C₃ ⟨x, hx3⟩ = C₃ ⟨y, hy3⟩ :=
      Fin.succ_injective _ (hcx.symm.trans (hcol.trans hcy))
    have hnadjH : ¬ H.Adj ⟨x, hx3⟩ ⟨y, hy3⟩ := fun hadj ↦ C₃.valid hadj hC_eq
    have hval : ([1, 2, 2, 2, 2] : List ℕ)[c x] = 2 := by
      rcases h_cx3 : C₃ ⟨x, hx3⟩ with ⟨m, hm⟩
      interval_cases m <;> simp [hcx, h_cx3]
    rw [hval]
    by_contra! hle
    exact hnadjH (graphPower_adj.mpr ⟨hxy, hle⟩)
  · have hcx : c x = (C₃ ⟨x, hx3⟩).succ := dite_eq_left hx3
    have hcy : c y = 0 := dite_eq_right hy3
    exact False.elim (Fin.succ_ne_zero _ (hcx.symm.trans (hcol.trans hcy)))
  · have hcx : c x = 0 := dite_eq_right hx3
    have hcy : c y = (C₃ ⟨y, hy3⟩).succ := dite_eq_left hy3
    exact False.elim (Fin.succ_ne_zero _ (hcy.symm.trans (hcol.symm.trans hcx)))
  · have hx2 : IsKVertex G₀ 2 x := (hdeg23 x).resolve_right hx3
    have hy2 : IsKVertex G₀ 2 y := (hdeg23 y).resolve_right hy3
    have hnadj : ¬ G₀.Adj x y := hno_adj2 hx2 hy2
    have hcx : c x = 0 := dite_eq_right hx3
    simp only [hcx]
    change (1 : ℕ∞) < G₀.edist x y
    by_contra! hle
    rcases edist_le_one_iff_adj_or_eq.mp hle with hadj | rfl
    · exact hnadj hadj
    · exact hxy rfl

end TheoremTwo

end Papers.arxiv_2407_07424
