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

import Mathlib.Tactic.FinCases

/-!
# Minimum-Order Counterexample and Lemma 2 (`arXiv:2407.07424`, Section 3)

Formalization of `IsMinCounterexample122222`, structural preservation of `(3, 0)`-saturation
under connected-component induction, singleton vertex deletion, and `2`-vertex suppression, and
**Lemma 2** (`\label{le2}`, `main.tex` lines 410–415) from Maidoun Mortada and Olivier Togni,
*Further Results and Questions on $S$-Packing Coloring of Subcubic Graphs* (`arXiv:2407.07424`,
*Discrete Mathematics*, 2025).

## Main declarations

* `IsMinCounterexample122222`: minimum-order `(3, 0)`-saturated subcubic counterexample to
  `[1, 2, 2, 2, 2, 2]`-packing colorability.
* `no_adj_two_vertices_of_min_counterexample_122222`: Lemma 2 (`\label{le2}`, `main.tex`
  lines 410–415).

## Formalization Notes

None for Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2407_07424

open SimpleGraph Finset

/-! ### 1. `[1, 2^5]`-Packing Coloring Extension and Recoloring Helpers -/

section Helpers

private lemma mem_nbr {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} :
    b ∈ G.neighborFinset a ↔ G.Adj a b := mem_neighborFinset G a b

private lemma mem_pair {α : Type*} [DecidableEq α] {x a b : α}
    (h : x ∈ ({a, b} : Finset α)) : x = a ∨ x = b := by simpa using h

private lemma mem_triple {α : Type*} [DecidableEq α] {x a b c : α}
    (h : x ∈ ({a, b, c} : Finset α)) : x = a ∨ x = b ∨ x = c := by simpa using h

/-- Characterization of extended graph distance `≤ 2` between distinct vertices in terms of
adjacency and length-`2` walks. -/
lemma edist_le_two_iff_walk {V : Type*} {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    G.edist u v ≤ 2 ↔ G.Adj u v ∨ ∃ z : V, G.Adj u z ∧ G.Adj z v := by
  refine ⟨fun hed ↦ ?_, fun h ↦ h.elim
    (fun huv ↦ (edist_le_one_iff_adj_or_eq.mpr (Or.inl huv)).trans (by decide))
    fun ⟨z, huz, hzv⟩ ↦ by simpa using (Walk.cons huz (Walk.cons hzv Walk.nil)).edist_le⟩
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hed)
  rw [← hp] at hed; have hlen : p.length ≤ 2 := Nat.cast_le.mp hed
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ z _ huz q => cases q with
    | nil => exact Or.inl huz
    | @cons _ w _ hzw r => cases r with
      | nil => exact Or.inr ⟨z, huz, hzw⟩
      | cons _ _ => simp at hlen

private lemma seq122222_getElem (i : Fin 6) :
    ([1, 2, 2, 2, 2, 2] : List ℕ)[i] = if i = 0 then 1 else 2 := by fin_cases i <;> rfl

/-- Distinct vertices receiving color `0` in a `[1, 2^5]`-packing coloring are non-adjacent. -/
lemma packing_not_adj_of_zero {V : Type*} {G : SimpleGraph V} {c : V → Fin 6}
    (hc : G.IsPackingColoring [1, 2, 2, 2, 2, 2] c) {u v : V} (huv : u ≠ v)
    (hcu : c u = 0) (hcv : c v = 0) : ¬ G.Adj u v := fun hadj ↦ by
  have hed := isPackingColoring_iff_edist.mp hc huv (hcu.trans hcv.symm)
  rw [seq122222_getElem, ite_eq_left_iff.mpr (fun h ↦ absurd hcu h), Nat.cast_one,
    edist_eq_one_iff_adj.mpr hadj] at hed; exact lt_irrefl 1 hed

/-- Distinct vertices receiving the same nonzero color in a `[1, 2^5]`-packing coloring have
extended distance strictly greater than `2`. -/
lemma packing_edist_gt_two {V : Type*} {G : SimpleGraph V} {c : V → Fin 6}
    (hc : G.IsPackingColoring [1, 2, 2, 2, 2, 2] c) {u v : V} (huv : u ≠ v)
    (hcol : c u = c v) (hc0 : c u ≠ 0) : 2 < G.edist u v := by
  have hed := isPackingColoring_iff_edist.mp hc huv hcol
  rwa [seq122222_getElem, ite_eq_right_iff.mpr (fun h ↦ absurd h hc0), Nat.cast_two] at hed

/-- Criterion for a `Fin 6`-coloring to be a `[1, 2^5]`-packing coloring via absence of edges
inside color `0` and absence of length-`1` or length-`2` walks inside each nonzero color. -/
lemma isPackingColoring_one_two_five_of_no_short_walks {V : Type*} {G : SimpleGraph V}
    {c : V → Fin 6}
    (h0 : ∀ u v : V, u ≠ v → c u = 0 → c v = 0 → ¬ G.Adj u v)
    (hpos : ∀ u v : V, u ≠ v → c u ≠ 0 → c u = c v →
      ¬ G.Adj u v ∧ ∀ z : V, ¬ (G.Adj u z ∧ G.Adj z v)) :
    G.IsPackingColoring [1, 2, 2, 2, 2, 2] c := by
  rw [isPackingColoring_iff_edist]; intro u v huv hcol; rw [seq122222_getElem]
  by_cases hc0 : c u = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc0 h), Nat.cast_one]; by_contra! hle
    rcases edist_le_one_iff_adj_or_eq.mp hle with hadj | rfl
    exacts [h0 u v huv hc0 (hcol ▸ hc0) hadj, huv rfl]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc0), Nat.cast_two]; by_contra! hle
    obtain ⟨hnadj, hno2⟩ := hpos u v huv hc0 hcol
    rcases (edist_le_two_iff_walk huv).mp hle with hadj | ⟨z, huz, hzv⟩
    exacts [hnadj hadj, hno2 z ⟨huz, hzv⟩]

/-- Extending a `[1, 2^5]`-packing coloring from `V \ {x}` to `V` by assigning color `k` to `x`. -/
lemma extend_packingColoring_one_two_five {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (x : V) {G' : SimpleGraph ({x}ᶜ : Set V)}
    {c' : ({x}ᶜ : Set V) → Fin 6} (hc' : G'.IsPackingColoring [1, 2, 2, 2, 2, 2] c')
    (h1 : ∀ ⦃a b : ({x}ᶜ : Set V)⦄, G.Adj a.1 b.1 → G'.Adj a b)
    (h2 : ∀ ⦃a b : ({x}ᶜ : Set V)⦄, a ≠ b → c' a = c' b → c' a ≠ 0 →
      G.edist a.1 b.1 ≤ 2 → G'.edist a b ≤ 2)
    (k : Fin 6) (hk0 : k = 0 → ∀ w : ({x}ᶜ : Set V), G.Adj x w.1 → c' w ≠ 0)
    (hkpos : k ≠ 0 → ∀ w : ({x}ᶜ : Set V),
      (G.Adj x w.1 ∨ ∃ z : V, G.Adj x z ∧ G.Adj z w.1) → c' w ≠ k) :
    G.IsPackingColoring [1, 2, 2, 2, 2, 2] (fun v ↦ if hv : v = x then k else c' ⟨v, hv⟩) := by
  let c : V → Fin 6 := fun v ↦ if hv : v = x then k else c' ⟨v, hv⟩
  refine isPackingColoring_one_two_five_of_no_short_walks (fun u v huv hcu hcv hadj ↦ ?_)
    (fun u v huv hc0 hcol ↦ ?_)
  · by_cases hux : u = x
    · subst hux
      exact hk0 (by simpa [c] using hcu) ⟨v, huv.symm⟩ hadj (by simpa [c, huv.symm] using hcv)
    · by_cases hvx : v = x
      · subst hvx
        exact hk0 (by simpa [c] using hcv) ⟨u, hux⟩ hadj.symm (by simpa [c, hux] using hcu)
      · exact packing_not_adj_of_zero hc' (fun h ↦ huv (congrArg Subtype.val h))
          (by simpa [c, hux] using hcu) (by simpa [c, hvx] using hcv) (h1 hadj)
  · suffices hno : ∀ a b : V, b ≠ x → a ≠ b → c a ≠ 0 → c a = c b →
        ¬ G.Adj a b ∧ ∀ z : V, ¬ (G.Adj a z ∧ G.Adj z b) by
      by_cases hvx : v = x
      · subst hvx
        obtain ⟨h1', h2'⟩ := hno v u huv huv.symm (fun h ↦ hc0 (hcol.trans h)) hcol.symm
        exact ⟨fun h ↦ h1' h.symm, fun z ⟨huz, hzv⟩ ↦ h2' z ⟨hzv.symm, huz.symm⟩⟩
      · exact hno u v hvx huv hc0 hcol
    intro a b hbx hab hca0 hcab
    by_cases hax : a = x
    · subst hax; have hk : k ≠ 0 := by simpa [c] using hca0
      have hcb : c' ⟨b, hbx⟩ = k := by simpa [c, hbx] using hcab.symm
      exact ⟨fun h ↦ hkpos hk ⟨b, hbx⟩ (Or.inl h) hcb,
        fun z hz ↦ hkpos hk ⟨b, hbx⟩ (Or.inr ⟨z, hz⟩) hcb⟩
    · have hab' : (⟨a, hax⟩ : ({x}ᶜ : Set V)) ≠ ⟨b, hbx⟩ := fun h ↦ hab (congrArg Subtype.val h)
      have hed' := packing_edist_gt_two hc' hab'
        (by simpa [c, hax, hbx] using hcab) (by simpa [c, hax] using hca0)
      have hle2 := fun hed ↦ not_lt_of_ge (h2 hab'
        (by simpa [c, hax, hbx] using hcab) (by simpa [c, hax] using hca0) hed) hed'
      exact ⟨fun h ↦ hle2 ((edist_le_two_iff_walk hab).mpr (Or.inl h)),
        fun z hz ↦ hle2 ((edist_le_two_iff_walk hab).mpr (Or.inr ⟨z, hz⟩))⟩

/-- Recoloring a single vertex `w` to color `i` in a `[1, 2^5]`-packing coloring when no
conflict occurs at distance `1` (for `i = 0`) or distance `≤ 2` (for `i ≠ 0`). -/
lemma recolor_packingColoring_one_two_five {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {c : V → Fin 6}
    (hc : G.IsPackingColoring [1, 2, 2, 2, 2, 2] c) (w : V) (i : Fin 6)
    (hi0 : i = 0 → ∀ z : V, G.Adj w z → c z ≠ 0)
    (hipos : i ≠ 0 → ∀ z : V, z ≠ w → (G.Adj w z ∨ ∃ y : V, G.Adj w y ∧ G.Adj y z) → c z ≠ i) :
    G.IsPackingColoring [1, 2, 2, 2, 2, 2] (Function.update c w i) := by
  rw [show Function.update c w i =
      fun v ↦ if hv : v = w then i else (c ∘ Subtype.val) (⟨v, hv⟩ : ({w}ᶜ : Set V)) from
    funext fun v ↦ by by_cases h : v = w <;> simp [h]]
  have hc' : (G.induce ({w}ᶜ : Set V)).IsPackingColoring [1, 2, 2, 2, 2, 2] (c ∘ Subtype.val) := by
    rw [isPackingColoring_iff_edist] at hc ⊢; intro a b hab hcol
    refine (hc (fun h ↦ hab (Subtype.ext h)) hcol).trans_le ?_
    by_cases htop : (G.induce ({w}ᶜ : Set V)).edist a b = ⊤
    · simp [htop]
    · obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top htop
      have hq' := (q.map (Embedding.induce ({w}ᶜ : Set V)).toHom).edist_le
      rwa [Walk.length_map, hq] at hq'
  exact extend_packingColoring_one_two_five w hc' (fun _ _ h ↦ h)
    (fun a b hab hcol hc0 hed ↦ False.elim (not_lt_of_ge hed
      (packing_edist_gt_two hc (fun h ↦ hab (Subtype.ext h)) hcol hc0)))
    i (fun h0 z hwz ↦ hi0 h0 z.1 hwz) (fun hpos z hwalk ↦ hipos hpos z.1 z.2 hwalk)

/-- If `a, b ≠ x` have extended distance `≤ 2` in `G` and do not both neighbor `x`, then their
extended distance in `G[{x}ᶜ]` remains `≤ 2`. -/
lemma edist_induce_compl_le_two {V : Type*} {G : SimpleGraph V} (x : V)
    {a b : ({x}ᶜ : Set V)} (hab : a ≠ b) (hno : ¬ (G.Adj a.1 x ∧ G.Adj x b.1))
    (hed : G.edist a.1 b.1 ≤ 2) : (G.induce ({x}ᶜ : Set V)).edist a b ≤ 2 := by
  rcases (edist_le_two_iff_walk (fun h ↦ hab (Subtype.ext h))).mp hed with hadj | ⟨z, haz, hzb⟩
  · exact (edist_le_one_iff_adj_or_eq.mpr
      (Or.inl (show (G.induce ({x}ᶜ : Set V)).Adj a b from hadj))).trans (by decide)
  · by_cases hzx : z = x
    · subst hzx; exact absurd ⟨haz, hzb⟩ hno
    · exact (edist_le_two_iff_walk hab).mpr (Or.inr ⟨⟨z, hzx⟩, haz, hzb⟩)

private lemma card_subtype_le {V : Type*} (p : V → Prop) [DecidablePred p]
    (S : Finset V) : (S.subtype p).card ≤ S.card := by
  rw [Finset.card_subtype]; exact Finset.card_filter_le _ _

private lemma card_erase_nbr {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b) :
    ((G.neighborFinset a).erase b).card = G.degree a - 1 := by
  rw [Finset.card_erase_of_mem (mem_nbr.mpr hab), card_neighborFinset_eq_degree]

/-- Bound on nonzero-colored vertices in `S` when one member of `S` has color `0`. -/
lemma card_filter_ne_zero_le_of_one_zero {α : Type*}
    (S : Finset α) (f : α → Fin 6) {a : α} (ha : a ∈ S) (hfa : f a = 0) :
    (S.filter fun z ↦ f z ≠ 0).card ≤ S.card - 1 := by
  classical
  exact (Finset.card_le_card fun z hz ↦ by
    simp only [Finset.mem_filter, Finset.mem_erase] at hz ⊢
    exact ⟨fun hza ↦ hz.2 (hza ▸ hfa), hz.1⟩).trans_eq (Finset.card_erase_of_mem ha)

/-- Bound on nonzero-colored vertices in `S` when two distinct members of `S` have color `0`. -/
lemma card_filter_ne_zero_le_of_two_zero {α : Type*}
    (S : Finset α) (f : α → Fin 6) {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hfa : f a = 0) (hfb : f b = 0) :
    (S.filter fun z ↦ f z ≠ 0).card ≤ S.card - 2 := by
  classical
  have hle := Finset.card_le_card (show (S.filter fun z ↦ f z ≠ 0) ⊆ (S.erase a).erase b from
    fun z hz ↦ by
      simp only [Finset.mem_filter, Finset.mem_erase] at hz ⊢
      exact ⟨fun hzb ↦ hz.2 (hzb ▸ hfb), fun hza ↦ hz.2 (hza ▸ hfa), hz.1⟩)
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
    Finset.card_erase_of_mem ha] at hle; omega

/-- A degree-`2` vertex adjacent to `u` has a unique other neighbor `v ≠ u`. -/
lemma exists_other_neighbor_of_degree_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x u : V} (hx2 : G.degree x = 2) (hxu : G.Adj x u) :
    ∃ v : V, u ≠ v ∧ G.neighborFinset x = {u, v} := by
  obtain ⟨p, q, hpq_ne, hx_eq⟩ := Finset.card_eq_two.mp
    (by rw [card_neighborFinset_eq_degree, hx2] : (G.neighborFinset x).card = 2)
  rcases mem_pair (hx_eq ▸ mem_nbr.mpr hxu) with rfl | rfl
  exacts [⟨q, hpq_ne, hx_eq⟩, ⟨p, hpq_ne.symm, by rw [hx_eq, Finset.pair_comm]⟩]

private lemma card_pair_union_subtype_le {V : Type*} [DecidableEq V]
    (p : V → Prop) [DecidablePred p] (a b : Subtype p) (S : Finset V) :
    (({a, b} : Finset (Subtype p)) ∪ S.subtype p).card ≤ S.card + 2 := by
  have := Finset.card_union_le ({a, b} : Finset (Subtype p)) (S.subtype p)
  have := Finset.card_le_two (a := a) (b := b)
  have := card_subtype_le p S; omega

/-- Exact neighbor finset of a degree-`2` vertex given two distinct neighbors. -/
lemma neighborFinset_eq_pair_of_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b : V}
    (hv2 : G.degree v = 2) (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b) :
    G.neighborFinset v = {a, b} :=
  (Finset.eq_of_subset_of_card_le (fun _ hz ↦ (mem_pair hz).elim (· ▸ mem_nbr.mpr hva)
    (· ▸ mem_nbr.mpr hvb)) (by rw [card_neighborFinset_eq_degree, hv2, Finset.card_pair hab])).symm

/-- Exact neighbor finset of a degree-`3` vertex given three pairwise distinct neighbors. -/
lemma neighborFinset_eq_triple_of_deg_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b c : V}
    (hv3 : G.degree v = 3) (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : G.neighborFinset v = {a, b, c} :=
  (Finset.eq_of_subset_of_card_le (fun _ hz ↦ (mem_triple hz).elim (· ▸ mem_nbr.mpr hva)
    fun h ↦ h.elim (· ▸ mem_nbr.mpr hvb) (· ▸ mem_nbr.mpr hvc)) (by
      rw [card_neighborFinset_eq_degree, hv3,
        Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc])).symm

end Helpers

/-! ### 2. `(3, 0)`-Saturation Under Subgraphs, Vertex Deletion, and `2`-Vertex Suppression -/

section StructuralPreservation

private lemma isHeavySaturatedSubcubic_zero_induce_of_closed {V : Type*} {G : SimpleGraph V}
    (hG : IsHeavySaturatedSubcubic G 0) {S : Set V}
    (hclosed : ∀ ⦃v : V⦄, v ∈ S → ∀ ⦃w : V⦄, G.Adj v w → w ∈ S) :
    IsHeavySaturatedSubcubic (G.induce S) 0 := by
  have himg : ∀ v : S, Subtype.val '' (G.induce S).neighborSet v = G.neighborSet v.1 := fun v ↦ by
    ext w; simp only [Set.mem_image, mem_neighborSet, comap_adj, Function.Embedding.coe_subtype,
      Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hvw⟩ ↦ hvw, fun hvw ↦ ⟨hclosed v.2 hvw, hvw⟩⟩
  have hk_iff : ∀ (k : ℕ) (v : S), IsKVertex (G.induce S) k v ↔ IsKVertex G k v.1 := fun k v ↦
    ⟨fun ⟨hfin, hcard⟩ ↦ ⟨himg v ▸ hfin.image Subtype.val, by
      rw [← himg v, Set.ncard_image_of_injective _ Subtype.val_injective]; exact hcard⟩,
     fun ⟨hfin, hcard⟩ ↦ by
      rw [← himg v] at hfin hcard
      exact ⟨Set.Finite.of_finite_image hfin Subtype.val_injective.injOn,
        (Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans hcard⟩⟩
  rw [isHeavySaturatedSubcubic_zero_iff] at hG ⊢
  refine ⟨fun v ↦ ?_, fun u v huv hu hv ↦ hG.2 huv
    ⟨(hk_iff 3 u).mp hu.1, fun w hvw ↦ (hk_iff 3 ⟨w, hclosed u.2 hvw⟩).mp (hu.2 ⟨w, _⟩ hvw)⟩
    ⟨(hk_iff 3 v).mp hv.1, fun w hvw ↦ (hk_iff 3 ⟨w, hclosed v.2 hvw⟩).mp (hv.2 ⟨w, _⟩ hvw)⟩⟩
  obtain ⟨hfin, hle⟩ := hG.1 v.1; rw [← himg v] at hfin hle
  exact ⟨Set.Finite.of_finite_image hfin Subtype.val_injective.injOn,
    (Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans_le hle⟩

/-- Deleting a single vertex from a `(3, 0)`-saturated subcubic graph yields a `(3, 0)`-saturated
subcubic graph. -/
lemma isHeavySaturatedSubcubic_zero_induce_compl_singleton {V : Type*}
    {G : SimpleGraph V} (hG : IsHeavySaturatedSubcubic G 0) (x : V) :
    IsHeavySaturatedSubcubic (G.induce ({x}ᶜ : Set V)) 0 := by
  let G' := G.induce ({x}ᶜ : Set V)
  have hsub_nbr : ∀ v : ({x}ᶜ : Set V), Subtype.val '' G'.neighborSet v ⊆ G.neighborSet v.1 :=
    fun v _ ⟨w, hw, hweq⟩ ↦ hweq ▸ hw
  have hheavy_lift : ∀ v : ({x}ᶜ : Set V), IsHeavyVertex G' v → IsHeavyVertex G v.1 := by
    rintro v ⟨⟨_, hcard'⟩, hnbr'⟩; obtain ⟨hfin, hle⟩ := hG.1 v.1
    have himg_card : (Subtype.val '' G'.neighborSet v).ncard = 3 := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, hcard']
    have heq_set : Subtype.val '' G'.neighborSet v = G.neighborSet v.1 :=
      Set.eq_of_subset_of_ncard_le (hsub_nbr v) (by omega) hfin
    refine ⟨⟨hfin, by rw [← heq_set, himg_card]⟩, fun w hvw ↦ ?_⟩
    obtain ⟨w', hw', rfl⟩ : w ∈ Subtype.val '' G'.neighborSet v := heq_set.symm ▸ hvw
    obtain ⟨hfinw, hlew⟩ := hG.1 w'.1
    have himgw : (Subtype.val '' G'.neighborSet w').ncard = 3 := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, (hnbr' w' hw').2]
    exact ⟨hfinw, le_antisymm hlew (himgw ▸ Set.ncard_le_ncard (hsub_nbr w') hfinw)⟩
  rw [isHeavySaturatedSubcubic_zero_iff] at hG ⊢
  refine ⟨fun v ↦ ?_, fun u v huv hu hv ↦ hG.2 huv (hheavy_lift u hu) (hheavy_lift v hv)⟩
  obtain ⟨hfin, hle⟩ := hG.1 v.1
  refine ⟨Set.Finite.of_finite_image (hfin.subset (hsub_nbr v)) Subtype.val_injective.injOn, ?_⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (Set.ncard_le_ncard (hsub_nbr v) hfin).trans hle

private def suppressGraph {V : Type*} (G : SimpleGraph V) (v u w : V) (huw : u ≠ w) :
    SimpleGraph ({v}ᶜ : Set V) where
  Adj a b := G.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = w) ∨ (a.1 = w ∧ b.1 = u)
  symm := ⟨fun _ _ (h : G.Adj _ _ ∨ _) ↦ by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl h.symm, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)]⟩
  loopless := ⟨fun _ (h : G.Adj _ _ ∨ _) ↦ by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [G.irrefl h, huw (h1.symm.trans h2), huw (h2.symm.trans h1)]⟩

private lemma suppressGraph_neighborFinset_endpoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u w a b : V}
    (hv : G.neighborFinset v = {u, w}) (huw : u ≠ w) (hnadj : ¬ G.Adj u w)
    [DecidableRel (suppressGraph G v u w huw).Adj]
    (hab : ({u, w} : Finset V) = {a, b}) (hne : a ≠ b) :
    (suppressGraph G v u w huw).degree ⟨a, fun h ↦ G.ne_of_adj
      (mem_nbr.mp (by rw [hv, hab]; simp)) h.symm⟩ = G.degree a := by
  have hva : G.Adj v a := mem_nbr.mp (by rw [hv, hab]; simp)
  have hvb : G.Adj v b := mem_nbr.mp (by rw [hv, hab]; simp)
  have hpair : ∀ x y : V,
      (x = u ∧ y = w) ∨ (x = w ∧ y = u) ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := fun x y ↦ by
    rcases mem_pair (hab ▸ Finset.mem_insert_self u {w}) with rfl | rfl <;>
      rcases mem_pair (hab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) with hw' | hw'
    exacts [absurd hw' huw.symm, by rw [hw'], by rw [hw']; exact or_comm, absurd hw' huw.symm]
  have hnadj_ab : ¬ G.Adj a b := fun hadj ↦ by
    rcases (hpair a b).mpr (Or.inl ⟨rfl, rfl⟩) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hnadj hadj, hnadj hadj.symm]
  have hset : (suppressGraph G v u w huw).neighborFinset ⟨a, (G.ne_of_adj hva).symm⟩ =
      ((G.neighborFinset a).erase v ∪ {b}).subtype (· ∈ ({v}ᶜ : Set V)) := by
    ext z
    rw [mem_nbr, Finset.mem_subtype, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    change (G.Adj a z.1 ∨ (a = u ∧ z.1 = w) ∨ (a = w ∧ z.1 = u)) ↔ _; rw [hpair a z.1]
    exact ⟨fun h ↦ h.elim (fun haz ↦ Or.inl ⟨z.2, mem_nbr.mpr haz⟩)
      fun h ↦ h.elim (fun h ↦ Or.inr h.2) fun h ↦ absurd h.1 hne,
      fun h ↦ h.elim (fun h ↦ Or.inl (mem_nbr.mp h.2)) fun h ↦ Or.inr (Or.inl ⟨rfl, h⟩)⟩
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_subtype,
    Finset.filter_true_of_mem fun z hz ↦ by
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hz
      rcases hz with ⟨hzv, _⟩ | rfl; exacts [hzv, (G.ne_of_adj hvb).symm],
    Finset.card_union_of_disjoint (by simp [Finset.disjoint_singleton_right, hnadj_ab]),
    card_erase_nbr hva.symm, Finset.card_singleton]
  have hpos := Finset.card_pos.mpr ⟨v, mem_nbr.mpr hva.symm⟩
  rw [card_neighborFinset_eq_degree] at hpos; omega

private lemma isHeavySaturatedSubcubic_zero_suppress {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsHeavySaturatedSubcubic G 0)
    {v u w : V} (hv : G.neighborFinset v = {u, w}) (huw : u ≠ w)
    (hnadj : ¬ G.Adj u w) (hu2 : G.degree u = 2) :
    IsHeavySaturatedSubcubic (suppressGraph G v u w huw) 0 := by
  classical
  let G' := suppressGraph G v u w huw
  have huv : G.Adj v u := mem_nbr.mp (by simp [hv])
  have hnbr_v : ∀ z : V, G.Adj z v ↔ z = u ∨ z = w := fun z ↦ by
    rw [adj_comm, ← mem_nbr, hv, Finset.mem_insert, Finset.mem_singleton]
  have hdeg_eq : ∀ a : ({v}ᶜ : Set V), G'.degree a = G.degree a.1 := by
    rintro ⟨a, ha⟩
    by_cases hau : a = u
    · subst hau; exact suppressGraph_neighborFinset_endpoint hv huw hnadj rfl huw
    · by_cases haw : a = w
      · subst haw
        exact suppressGraph_neighborFinset_endpoint hv huw hnadj (Finset.pair_comm u a) huw.symm
      · have hset : G'.neighborFinset ⟨a, ha⟩ =
            (G.neighborFinset a).subtype (· ∈ ({v}ᶜ : Set V)) := by
          ext b; rw [mem_nbr, Finset.mem_subtype, mem_nbr]
          change (G.Adj a b.1 ∨ (a = u ∧ b.1 = w) ∨ (a = w ∧ b.1 = u)) ↔ G.Adj a b.1
          simp [hau, haw]
        rw [← card_neighborFinset_eq_degree, hset, Finset.card_subtype,
          Finset.filter_true_of_mem fun z hz hzv ↦ by
            rcases (hnbr_v a).mp (hzv ▸ mem_nbr.mp hz) with rfl | rfl; exacts [hau rfl, haw rfl],
          card_neighborFinset_eq_degree]
  have hsub_G := (isSubcubic_iff_degree_le_three).mp hG.1
  rw [isHeavySaturatedSubcubic_zero_iff]
  refine ⟨(isSubcubic_iff_degree_le_three).mpr fun a ↦ (hdeg_eq a).symm ▸ hsub_G a.1,
    fun a b hab ha hb ↦ ?_⟩
  have ha3 : G.degree a.1 = 3 := (hdeg_eq a).symm.trans ((isKVertex_iff_degree_eq).mp ha.1)
  have hb3 : G.degree b.1 = 3 := (hdeg_eq b).symm.trans ((isKVertex_iff_degree_eq).mp hb.1)
  have hu_deg2' : G'.degree ⟨u, (G.ne_of_adj huv).symm⟩ = 2 :=
    (hdeg_eq ⟨u, (G.ne_of_adj huv).symm⟩).trans hu2
  have hnot_uw : ∀ c : ({v}ᶜ : Set V), G.degree c.1 = 3 → IsHeavyVertex G' c →
      c.1 ≠ u ∧ c.1 ≠ w := fun c hc3 hc ↦ ⟨fun h ↦ by rw [h] at hc3; omega, fun hcw ↦ by
    have := (isKVertex_iff_degree_eq).mp
      (hc.2 ⟨u, (G.ne_of_adj huv).symm⟩ (Or.inr (Or.inr ⟨hcw, rfl⟩))); omega⟩
  obtain ⟨hau, haw⟩ := hnot_uw a ha3 ha
  have hab_G : G.Adj a.1 b.1 := by
    rcases hab with h | ⟨h, _⟩ | ⟨h, _⟩; exacts [h, absurd h hau, absurd h haw]
  have hheavy_lift : ∀ c : ({v}ᶜ : Set V), G.degree c.1 = 3 → IsHeavyVertex G' c →
      IsHeavyVertex G c.1 := fun c hc3 hc ↦ by
    obtain ⟨hcu, hcw⟩ := hnot_uw c hc3 hc; rw [isHeavyVertex_def]
    refine ⟨(isKVertex_iff_degree_eq).mpr hc3, fun z hcz ↦ ?_⟩
    have hzv : z ≠ v := by
      rintro rfl; rcases (hnbr_v c.1).mp hcz with rfl | rfl; exacts [hcu rfl, hcw rfl]
    have hz3' : IsKVertex G' 3 ⟨z, hzv⟩ := hc.2 ⟨z, hzv⟩ (Or.inl hcz)
    rw [isKVertex_iff_degree_eq, hdeg_eq] at hz3'; exact (isKVertex_iff_degree_eq).mpr hz3'
  exact (isHeavySaturatedSubcubic_zero_iff.mp hG).2 hab_G
    (hheavy_lift a ha3 ha) (hheavy_lift b hb3 hb)

private lemma edist_suppress_le_two_of_edist_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u w : V}
    (hv : G.neighborFinset v = {u, w}) (huw : u ≠ w)
    {a b : ({v}ᶜ : Set V)} (hab : a ≠ b) (hed : G.edist a.1 b.1 ≤ 2) :
    (suppressGraph G v u w huw).edist a b ≤ 2 := by
  have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
  rcases (edist_le_two_iff_walk hne).mp hed with hadj | ⟨z, haz, hzb⟩
  · exact (edist_le_two_iff_walk hab).mpr
      (Or.inl (show (suppressGraph G v u w huw).Adj a b from Or.inl hadj))
  · by_cases hzv : z = v
    · subst hzv; refine (edist_le_two_iff_walk hab).mpr (Or.inl ?_)
      rcases mem_pair (hv ▸ mem_nbr.mpr haz.symm) with ha_u | ha_w <;>
        rcases mem_pair (hv ▸ mem_nbr.mpr hzb) with hb_u | hb_w
      exacts [absurd (ha_u.trans hb_u.symm) hne, Or.inr (Or.inl ⟨ha_u, hb_w⟩),
        Or.inr (Or.inr ⟨ha_w, hb_u⟩), absurd (ha_w.trans hb_w.symm) hne]
    · exact (edist_le_two_iff_walk hab).mpr (Or.inr ⟨⟨z, hzv⟩,
        (show (suppressGraph G v u w huw).Adj a ⟨z, hzv⟩ from Or.inl haz),
        (show (suppressGraph G v u w huw).Adj ⟨z, hzv⟩ b from Or.inl hzb)⟩)

end StructuralPreservation

/-! ### 3. Minimum Counterexample Properties and Lemma 2 -/

section Lemma2

/-- A finite simple graph `G` is a minimum-order `(3, 0)`-saturated subcubic counterexample to
`[1, 2, 2, 2, 2, 2]`-packing colorability if `G` is `(3, 0)`-saturated subcubic, not
`[1, 2, 2, 2, 2, 2]`-packing colorable, and every `(3, 0)`-saturated subcubic graph of strictly
smaller order is `[1, 2, 2, 2, 2, 2]`-packing colorable. -/
def IsMinCounterexample122222 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsHeavySaturatedSubcubic G 0 ∧ ¬ G.IsPackingColorable [1, 2, 2, 2, 2, 2] ∧
    ∀ {W : Type} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → IsHeavySaturatedSubcubic H 0 →
        H.IsPackingColorable [1, 2, 2, 2, 2, 2]

/-- Any `(3, 0)`-saturated subcubic graph of strictly smaller order than a minimum counterexample
`G` is `[1, 2, 2, 2, 2, 2]`-packing colorable. -/
lemma IsMinCounterexample122222.smaller_colorable {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} (hmin : IsMinCounterexample122222 G) {H : SimpleGraph W}
    (hcard : Fintype.card W < Fintype.card V) (hH : IsHeavySaturatedSubcubic H 0) :
    H.IsPackingColorable [1, 2, 2, 2, 2, 2] := by
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  exact ((Iso.map e H).isPackingColorable_iff _).mpr (hmin.2.2 _ (by simpa using hcard)
    ((iso_isHeavySaturatedSubcubic_iff (Iso.map e H) 0).mp hH))

/-- Every minimum-order `(3, 0)`-saturated subcubic counterexample to `[1, 2^5]`-packing
colorability is connected. -/
lemma IsMinCounterexample122222.connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hmin : IsMinCounterexample122222 G) : G.Connected := by
  classical
  have hne : Nonempty V := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hmin.2.1 (isPackingColorable_of_isEmpty G _)
  by_contra hconn
  have hex : ∀ C : G.ConnectedComponent,
      ∃ c : C.supp → Fin 6, (G.induce C.supp).IsPackingColoring [1, 2, 2, 2, 2, 2] c := by
    intro C
    obtain ⟨x, hx⟩ : ∃ x : V, x ∉ C.supp := by
      by_contra! hall
      exact hconn (Connected.mk (nonempty := hne) fun a b ↦
        ConnectedComponent.eq.mp ((hall a).trans (hall b).symm))
    exact hmin.smaller_colorable (Fintype.card_subtype_lt hx)
      (isHeavySaturatedSubcubic_zero_induce_of_closed hmin.1
        fun v hv w hvw ↦ (ConnectedComponent.mem_supp_iff _ _).mpr
          ((ConnectedComponent.eq.mpr hvw.reachable.symm).trans
            ((ConnectedComponent.mem_supp_iff _ _).mp hv)))
  choose cC hcC using hex
  refine hmin.2.1 ⟨fun v ↦ cC (G.connectedComponentMk v) ⟨v, rfl⟩,
    isPackingColoring_iff_edist.mpr fun u v huv hcol ↦ ?_⟩
  by_contra! hle
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)
  have hcomp_eq : G.connectedComponentMk u = G.connectedComponentMk v :=
    ConnectedComponent.eq.mpr p.reachable
  have hvC : v ∈ (G.connectedComponentMk u).supp :=
    (ConnectedComponent.mem_supp_iff _ _).mpr hcomp_eq.symm
  have hcc_eq : ∀ {C₁ C₂ : G.ConnectedComponent} (hC : C₁ = C₂) (hv₁ : v ∈ C₁.supp)
      (hv₂ : v ∈ C₂.supp), cC C₁ ⟨v, hv₁⟩ = cC C₂ ⟨v, hv₂⟩ := by rintro C _ rfl _ _; rfl
  have hedC := isPackingColoring_iff_edist.mp (hcC (G.connectedComponentMk u))
    (fun h ↦ huv (congrArg Subtype.val h))
    (hcol.trans (hcc_eq hcomp_eq.symm rfl hvC))
  have hp_supp : ∀ z ∈ p.support, z ∈ (G.connectedComponentMk u).supp := fun z hz ↦
    (ConnectedComponent.mem_supp_iff _ _).mpr
      (ConnectedComponent.eq.mpr (p.reachable_of_mem_support (Walk.start_mem_support p) hz).symm)
  have hlen_aux : ∀ {a b : V} (q : G.Walk a b) (hq),
      (q.induce (G.connectedComponentMk u).supp hq).length = q.length := fun q _ ↦ by
    induction q <;> simp [*]
  rw [← hp, ← hlen_aux p hp_supp] at hle
  exact not_lt_of_ge ((p.induce _ hp_supp).edist_le.trans hle) hedC

/-- Removing a single element from a finite type strictly decreases its cardinality. -/
lemma card_subtype_compl_singleton_lt {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    Fintype.card ({x}ᶜ : Set V) < Fintype.card V := by
  rw [← Set.toFinset_card, ← Finset.card_univ]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦
    (Set.mem_toFinset.mp (h ▸ Finset.mem_univ x) : x ∈ ({x}ᶜ : Set V)) rfl⟩)

/-- Pigeonhole helper: if at most `4` elements of `S` receive nonzero colors in `Fin 6`, then
some nonzero color `k ∈ {1, 2, 3, 4, 5}` is unused on `S`. -/
lemma exists_unused_color_one_to_five {α : Type*} (S : Finset α) (f : α → Fin 6)
    (hcard : (S.filter fun a ↦ f a ≠ 0).card ≤ 4) : ∃ k : Fin 6, k ≠ 0 ∧ ∀ a ∈ S, f a ≠ k := by
  obtain ⟨k, hk_cols, hk_not_used⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by have := Finset.card_image_le (f := f) (s := S.filter fun a ↦ f a ≠ 0)
        have : ({1, 2, 3, 4, 5} : Finset (Fin 6)).card = 5 := by decide
        omega : (Finset.image f (S.filter fun a ↦ f a ≠ 0)).card <
          ({1, 2, 3, 4, 5} : Finset (Fin 6)).card)
  have hk0 : k ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk_cols
    rcases hk_cols with rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨k, hk0, fun a ha hfak ↦ hk_not_used (Finset.mem_image.mpr
    ⟨a, Finset.mem_filter.mpr ⟨ha, hfak ▸ hk0⟩, hfak⟩)⟩

/-- **Lemma 2**: In a minimum-order `(3, 0)`-saturated subcubic graph `G` that is
not `[1, 2, 2, 2, 2, 2]`-packing colorable, `G` is connected, every vertex has degree `2` or `3`,
and no two `2`-vertices are adjacent. -/
theorem no_adj_two_vertices_of_min_counterexample_122222 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample122222 G) :
    G.Connected ∧ (∀ v : V, G.degree v = 2 ∨ G.degree v = 3) ∧
      ∀ ⦃u v : V⦄, G.Adj u v → G.degree u = 2 → G.degree v = 3 := by
  classical
  have hconn := hmin.connected
  have hsub : ∀ v : V, G.degree v ≤ 3 := (isSubcubic_iff_degree_le_three).mp hmin.1.1
  have hdeg23 : ∀ v : V, G.degree v = 2 ∨ G.degree v = 3 := by
    intro v; have hv_le := hsub v
    by_cases hv0 : G.degree v = 0
    · have h_eq : ∀ w : V, w = v := fun w ↦ by
        obtain ⟨p⟩ := hconn v w; cases p with
        | nil => rfl
        | @cons _ z _ hvz _ =>
          have := Finset.card_pos.mpr ⟨z, mem_nbr.mpr hvz⟩
          rw [card_neighborFinset_eq_degree] at this; omega
      exact absurd ⟨fun _ ↦ 0, isPackingColoring_iff_edist.mpr fun a b hab _ ↦
        absurd ((h_eq a).trans (h_eq b).symm) hab⟩ hmin.2.1
    · by_cases hv1 : G.degree v = 1
      · rw [← card_neighborFinset_eq_degree, Finset.card_eq_one] at hv1; obtain ⟨u, hu_nbr⟩ := hv1
        obtain ⟨c', hc'⟩ := hmin.smaller_colorable (card_subtype_compl_singleton_lt v)
          (isHeavySaturatedSubcubic_zero_induce_compl_singleton hmin.1 v)
        let bad : Finset ({v}ᶜ : Set V) :=
          (insert u (G.neighborFinset u)).subtype (· ∈ ({v}ᶜ : Set V))
        have hbad_card : bad.card ≤ 4 := by
          have := (card_subtype_le (· ∈ ({v}ᶜ : Set V)) (insert u (G.neighborFinset u))).trans
            (Finset.card_insert_le _ _)
          rw [card_neighborFinset_eq_degree] at this; dsimp only [bad]; have := hsub u; omega
        obtain ⟨k, hk0, hk_free⟩ := exists_unused_color_one_to_five bad c'
          ((Finset.card_filter_le _ _).trans hbad_card)
        have hvu_eq : ∀ z : V, G.Adj v z → z = u := fun z hvz ↦
          Finset.mem_singleton.mp (hu_nbr ▸ mem_nbr.mpr hvz)
        refine absurd ⟨_, extend_packingColoring_one_two_five v hc' (fun _ _ h ↦ h)
          (fun a b hab _ _ hed ↦ edist_induce_compl_le_two v hab
            (fun ⟨hav, hvb⟩ ↦ hab (Subtype.ext ((hvu_eq a.1 hav.symm).trans (hvu_eq b.1 hvb).symm)))
            hed)
          k (fun hk ↦ absurd hk hk0) fun _ w hw ↦ hk_free w ?_⟩ hmin.2.1
        simp only [bad, Finset.mem_subtype, Finset.mem_insert]
        exact hw.elim (fun hvw ↦ Or.inl (hvu_eq w.1 hvw))
          fun ⟨z, hvz, hzw⟩ ↦ Or.inr (mem_nbr.mpr (hvu_eq z hvz ▸ hzw))
      · omega
  refine ⟨hconn, hdeg23, fun u v huv hu2 ↦ (hdeg23 v).resolve_left fun hv2 ↦ ?_⟩
  obtain ⟨w, huw, hv_nbr⟩ := exists_other_neighbor_of_degree_two hv2 huv.symm
  have hvw : G.Adj v w := mem_nbr.mp (by simp [hv_nbr])
  let u' : ({v}ᶜ : Set V) := ⟨u, G.ne_of_adj huv⟩
  let w' : ({v}ᶜ : Set V) := ⟨w, (G.ne_of_adj hvw).symm⟩
  have hv_adj_iff : ∀ z : V, G.Adj v z ↔ z = u ∨ z = w := fun z ↦ by
    rw [← mem_nbr, hv_nbr, Finset.mem_insert, Finset.mem_singleton]
  have h_uw_of_adj : ∀ {z : ({v}ᶜ : Set V)}, G.Adj v z.1 → z = u' ∨ z = w' :=
    fun {z} h ↦ ((hv_adj_iff z.1).mp h).imp Subtype.ext Subtype.ext
  have hmem_pair_sub : ∀ (z : ({v}ᶜ : Set V)) {S : Finset V},
      (G.Adj v z.1 ∨ ∃ y : V, G.Adj v y ∧ G.Adj y z.1) →
      (∀ y : V, G.Adj v y → G.Adj y z.1 → z.1 = u ∨ z.1 = w ∨ z.1 ∈ S) →
      z ∈ ({u', w'} : Finset ({v}ᶜ : Set V)) ∪ S.subtype (· ∈ ({v}ᶜ : Set V)) :=
    fun z {S} hz hstep ↦ by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_subtype,
        Subtype.ext_iff]
      rcases hz with hvz | ⟨y, hvy, hyz⟩
      · exact Or.inl ((hv_adj_iff z.1).mp hvz)
      · rcases hstep y hvy hyz with h1 | h2 | h3
        exacts [Or.inl (Or.inl h1), Or.inl (Or.inr h2), Or.inr h3]
  have h_ext : ∀ {G' : SimpleGraph ({v}ᶜ : Set V)} {c' : ({v}ᶜ : Set V) → Fin 6},
      G'.IsPackingColoring [1, 2, 2, 2, 2, 2] c' →
      (∀ ⦃a b : ({v}ᶜ : Set V)⦄, G.Adj a.1 b.1 → G'.Adj a b) →
      (∀ ⦃a b : ({v}ᶜ : Set V)⦄, a ≠ b → c' a = c' b → c' a ≠ 0 →
        G.edist a.1 b.1 ≤ 2 → G'.edist a b ≤ 2) →
      (c' u' = 0 ∨ c' w' = 0 → ∃ bad : Finset ({v}ᶜ : Set V),
        (bad.filter fun z ↦ c' z ≠ 0).card ≤ 4 ∧
        ∀ z : ({v}ᶜ : Set V), (G.Adj v z.1 ∨ ∃ y : V, G.Adj v y ∧ G.Adj y z.1) → z ∈ bad) →
      False := by
    intro G' c' hc' h1 h2 hbad
    by_cases h0 : c' u' ≠ 0 ∧ c' w' ≠ 0
    · exact hmin.2.1 ⟨_, extend_packingColoring_one_two_five v hc' h1 h2 0
        (fun _ _ hzv ↦ (h_uw_of_adj hzv).elim (· ▸ h0.1) (· ▸ h0.2)) (fun h ↦ absurd rfl h)⟩
    · push Not at h0
      obtain ⟨bad, hfilt, hmem⟩ := hbad (by
        by_cases hu0 : c' u' = 0; exacts [Or.inl hu0, Or.inr (h0 hu0)])
      obtain ⟨k, hk0, hk_free⟩ := exists_unused_color_one_to_five bad c' hfilt
      exact hmin.2.1 ⟨_, extend_packingColoring_one_two_five v hc' h1 h2 k
        (fun hk ↦ absurd hk hk0) (fun _ z hz ↦ hk_free z (hmem z hz))⟩
  by_cases hadj_uw : G.Adj u w
  · let G' := G.induce ({v}ᶜ : Set V)
    obtain ⟨c', hc'⟩ := hmin.smaller_colorable (card_subtype_compl_singleton_lt v)
      (isHeavySaturatedSubcubic_zero_induce_compl_singleton hmin.1 v)
    refine h_ext hc' (fun _ _ h ↦ h)
      (fun a b hab hcol hc0 hed ↦ edist_induce_compl_le_two v hab (fun ⟨hav, hvb⟩ ↦ ?_) hed)
      (fun _ ↦ ?_)
    · have hadj' : G'.Adj a b := by
        rcases h_uw_of_adj hav.symm with rfl | rfl <;> rcases h_uw_of_adj hvb with rfl | rfl
        exacts [absurd rfl hab, hadj_uw, hadj_uw.symm, absurd rfl hab]
      exact not_lt_of_ge ((edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj')).trans
        (by decide : (1 : ℕ∞) ≤ 2)) (packing_edist_gt_two hc' hab hcol hc0)
    · have hu_nbr := neighborFinset_eq_pair_of_deg_two hu2 huv hadj_uw (G.ne_of_adj hvw)
      let bad : Finset ({v}ᶜ : Set V) :=
        {u', w'} ∪ ((G.neighborFinset w).erase v).subtype (· ∈ ({v}ᶜ : Set V))
      have hbad_card : bad.card ≤ 4 := by
        have := card_pair_union_subtype_le (· ∈ ({v}ᶜ : Set V)) u' w' ((G.neighborFinset w).erase v)
        have := card_erase_nbr hvw.symm; dsimp only [bad]; have := hsub w; omega
      refine ⟨bad, (Finset.card_filter_le _ _).trans hbad_card, fun z hz ↦ hmem_pair_sub z hz ?_⟩
      intro y hvy hyz; rcases (hv_adj_iff y).mp hvy with rfl | rfl
      · exact Or.inr (Or.inl ((mem_pair (hu_nbr ▸ mem_nbr.mpr hyz)).resolve_left z.2))
      · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨z.2, mem_nbr.mpr hyz⟩))
  · obtain ⟨c', hc'⟩ := hmin.smaller_colorable (card_subtype_compl_singleton_lt v)
      (isHeavySaturatedSubcubic_zero_suppress hmin.1 hv_nbr huw hadj_uw hu2)
    refine h_ext hc' (fun _ _ h ↦ show (suppressGraph G v u w huw).Adj _ _ from Or.inl h)
      (fun a b hab _ _ hed ↦ edist_suppress_le_two_of_edist_le_two hv_nbr huw hab hed)
      (fun hzero ↦ ?_)
    let bad : Finset ({v}ᶜ : Set V) :=
      {u', w'} ∪ ((G.neighborFinset u).erase v ∪ (G.neighborFinset w).erase v).subtype
        (· ∈ ({v}ᶜ : Set V))
    have hbad_card : bad.card ≤ 5 := by
      have := card_pair_union_subtype_le (· ∈ ({v}ᶜ : Set V)) u' w'
        ((G.neighborFinset u).erase v ∪ (G.neighborFinset w).erase v)
      have := Finset.card_union_le ((G.neighborFinset u).erase v) ((G.neighborFinset w).erase v)
      have := card_erase_nbr huv; have := card_erase_nbr hvw.symm
      have := hsub w; dsimp only [bad]; omega
    obtain ⟨z₀, hz₀_mem, hz₀_zero⟩ : ∃ z₀ ∈ bad, c' z₀ = 0 :=
      hzero.elim (fun h ↦ ⟨u', by simp [bad], h⟩) (fun h ↦ ⟨w', by simp [bad], h⟩)
    have := card_filter_ne_zero_le_of_one_zero bad c' hz₀_mem hz₀_zero
    refine ⟨bad, by omega, fun z hz ↦ hmem_pair_sub z hz fun y hvy hyz ↦ ?_⟩
    rcases (hv_adj_iff y).mp hvy with rfl | rfl
    exacts [Or.inr (Or.inr (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨z.2, mem_nbr.mpr hyz⟩))),
      Or.inr (Or.inr (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨z.2, mem_nbr.mpr hyz⟩)))]

end Lemma2

end Papers.arxiv_2407_07424
