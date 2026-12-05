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

public import Papers.arxiv_2407_07424.HeavyZeroSaturatedLemma2

import PaperLib.Combinatorics.SimpleGraph.Brooks
import Mathlib.Tactic.FinCases

/-!
# `(1, 2^5)`-Packing Coloring of `(3, 0)`-Saturated Subcubic Graphs

Formalization of Claim 3.1, Figure 4 `[1, 2^5]`-packing colorings, and Theorem 3 from Maidoun
Mortada and Olivier Togni,
*Further Results and Questions on $S$-Packing Coloring of Subcubic Graphs* (`arXiv:2407.07424`,
*Discrete Mathematics*, 2025).

## Main declarations

* `isPackingColorable_fig4LeftGraph`, `isPackingColorable_fig4RightGraph`: Figure 4 (`\label{Fig1}`,
  `main.tex` lines 476–525).
* `three_vertex_at_most_one_two_neighbor_of_min_counterexample_122222`: Claim 3.1 (`\label{cl3.1}`,
  `main.tex` lines 456–461).
* `isPackingColorable_one_two_five_of_isHeavySaturatedSubcubic_zero`: Theorem 3 (`\label{thm5}`,
  `main.tex` lines 451–474).

## Formalization Notes

None for Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2407_07424

open SimpleGraph Finset

/-! ### 1. Figure 4 Witnesses and Graph Isomorphism Helpers -/

section Figure4AndIsoHelpers

private lemma mem_nbr {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} :
    b ∈ G.neighborFinset a ↔ G.Adj a b := mem_neighborFinset G a b

private lemma mem_pair {α : Type*} [DecidableEq α] {x a b : α}
    (h : x ∈ ({a, b} : Finset α)) : x = a ∨ x = b := by simpa using h

private lemma mem_triple {α : Type*} [DecidableEq α] {x a b c : α}
    (h : x ∈ ({a, b, c} : Finset α)) : x = a ∨ x = b ∨ x = c := by simpa using h

private lemma card_subtype_le {V : Type*} (p : V → Prop) [DecidablePred p]
    (S : Finset V) : (S.subtype p).card ≤ S.card := by
  rw [Finset.card_subtype]; exact Finset.card_filter_le _ _

private lemma card_erase_nbr {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b) :
    ((G.neighborFinset a).erase b).card = G.degree a - 1 := by
  rw [Finset.card_erase_of_mem (mem_nbr.mpr hab), card_neighborFinset_eq_degree]

private lemma card_pair_union_subtype_le {V : Type*} [DecidableEq V]
    (p : V → Prop) [DecidablePred p] (a b : Subtype p) (S : Finset V) :
    (({a, b} : Finset (Subtype p)) ∪ S.subtype p).card ≤ S.card + 2 := by
  have := Finset.card_union_le ({a, b} : Finset (Subtype p)) (S.subtype p)
  have := Finset.card_le_two (a := a) (b := b)
  have := card_subtype_le p S; omega

/-- Figure 4 left (`\label{Fig1}`, `arXiv:2407.07424`) admits a `[1, 2, 2, 2, 2, 2]`-packing
coloring (using only the first five colors). -/
theorem isPackingColorable_fig4LeftGraph :
    fig4LeftGraph.IsPackingColorable [1, 2, 2, 2, 2, 2] :=
  ⟨fun i ↦ ([0, 1, 0, 2, 0, 3, 4, 4, 4] : List (Fin 6))[i.val]'i.isLt,
    isPackingColoring_one_two_five_of_no_short_walks
      (by rw [fig4LeftGraph_def]; decide) (by rw [fig4LeftGraph_def]; decide)⟩

/-- Figure 4 right (`\label{Fig1}`, `arXiv:2407.07424`) admits a `[1, 2, 2, 2, 2, 2]`-packing
coloring (using only the first five colors). -/
theorem isPackingColorable_fig4RightGraph :
    fig4RightGraph.IsPackingColorable [1, 2, 2, 2, 2, 2] :=
  ⟨fun i ↦ ([0, 2, 0, 3, 4, 0, 1, 2, 3, 4, 0, 1, 1] : List (Fin 6))[i.val]'i.isLt,
    isPackingColoring_one_two_five_of_no_short_walks
      (by rw [fig4RightGraph_def]; decide) (by rw [fig4RightGraph_def]; decide)⟩

private lemma fig4LeftGraph_neighborFinset [DecidableRel fig4LeftGraph.Adj] (i : Fin 9) :
    fig4LeftGraph.neighborFinset i =
      match i with
      | 0 => {1, 5, 6} | 1 => {0, 2, 7} | 2 => {1, 3, 8}
      | 3 => {2, 4, 6} | 4 => {3, 5, 7} | 5 => {4, 0, 8}
      | 6 => {0, 3} | 7 => {1, 4} | 8 => {2, 5} := by
  ext x; rw [mem_nbr, fig4LeftGraph_def]; fin_cases i <;> fin_cases x <;> decide

private lemma fig4RightGraph_neighborFinset [DecidableRel fig4RightGraph.Adj] (i : Fin 13) :
    fig4RightGraph.neighborFinset i =
      match i with
      | 0 => {6, 7, 8} | 1 => {6, 9, 10} | 2 => {7, 9, 11} | 3 => {7, 10, 12}
      | 4 => {8, 10, 11} | 5 => {8, 9, 12} | 6 => {0, 1} | 7 => {0, 2, 3}
      | 8 => {0, 4, 5} | 9 => {1, 2, 5} | 10 => {1, 3, 4} | 11 => {2, 4}
      | 12 => {3, 5} := by
  ext x; rw [mem_nbr, fig4RightGraph_def]; fin_cases i <;> fin_cases x <;> decide

private noncomputable def iso_of_injective_neighborFinset_image {n : ℕ} [NeZero n]
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (f : Fin n → V) (hinj : Function.Injective f)
    (hnbr : ∀ i : Fin n, G.neighborFinset (f i) = (H.neighborFinset i).image f) : H ≃g G where
  toEquiv := Equiv.ofBijective f ⟨hinj, fun v ↦ by
    obtain ⟨p⟩ := hconn (f 0) v
    have hmem : ∀ {a b : V} (q : G.Walk a b), a ∈ Set.range f → b ∈ Set.range f := fun q ↦ by
      induction q with
      | nil => exact id
      | @cons u w _ huw _ ih =>
        rintro ⟨i, rfl⟩
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hnbr i ▸ mem_nbr.mpr huw); exact ih ⟨j, rfl⟩
    exact hmem p ⟨0, rfl⟩⟩
  map_rel_iff' := fun {i j} ↦ by
    change G.Adj (f i) (f j) ↔ H.Adj i j; rw [← mem_nbr, hnbr i, hinj.mem_finset_image, mem_nbr]

private lemma injective_vec9_of_deg {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : Fin 6 → V} {y : Fin 3 → V}
    (hu : Function.Injective u) (hy : Function.Injective y)
    (hdu : ∀ i : Fin 6, G.degree (u i) = 3) (hdy : ∀ r : Fin 3, G.degree (y r) = 2) :
    Function.Injective ![u 0, u 1, u 2, u 3, u 4, u 5, y 0, y 1, y 2] := by
  let f : Fin 9 → V := ![u 0, u 1, u 2, u 3, u 4, u 5, y 0, y 1, y 2]
  let cls : Fin 9 → Fin 6 ⊕ Fin 3 :=
    ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5,
      Sum.inr 0, Sum.inr 1, Sum.inr 2]
  let inv : Fin 6 ⊕ Fin 3 → Fin 9 := fun s ↦ match s with
    | Sum.inl i => ![0, 1, 2, 3, 4, 5] i
    | Sum.inr r => ![6, 7, 8] r
  have hcls_inv : ∀ a : Fin 9, inv (cls a) = a := fun a ↦ by fin_cases a <;> rfl
  have hf_eq : ∀ a : Fin 9, f a = Sum.elim u y (cls a) := fun a ↦ by fin_cases a <;> rfl
  intro a b hab
  change f a = f b at hab
  rw [hf_eq a, hf_eq b] at hab
  have hsum : cls a = cls b := by
    cases ha : cls a with
    | inl i =>
      cases hb : cls b with
      | inl j => rw [ha, hb] at hab; exact congrArg Sum.inl (hu hab)
      | inr r =>
        rw [ha, hb] at hab; dsimp only [Sum.elim] at hab
        have hd : G.degree (u i) = G.degree (y r) := hab ▸ rfl
        rw [hdu i, hdy r] at hd; omega
    | inr r =>
      cases hb : cls b with
      | inl i =>
        rw [ha, hb] at hab; dsimp only [Sum.elim] at hab
        have hd : G.degree (y r) = G.degree (u i) := hab ▸ rfl
        rw [hdu i, hdy r] at hd; omega
      | inr s => rw [ha, hb] at hab; exact congrArg Sum.inr (hy hab)
  rw [← hcls_inv a, ← hcls_inv b, hsum]

private lemma injective_vec13_of_blocks {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : Fin 6 → V} {w : Fin 4 → V} {y : Fin 3 → V}
    (hu : Function.Injective u) (hw : Function.Injective w) (hy : Function.Injective y)
    (hdu : ∀ i : Fin 6, G.degree (u i) = 3)
    (hdy : ∀ r : Fin 3, G.degree (y r) = 2)
    (hdw : ∀ k : Fin 4, G.degree (w k) = 3 ∧ ∃ m : Fin 6, G.Adj (w k) (u m))
    (hindep : ∀ i j : Fin 6, ¬ G.Adj (u i) (u j)) :
    Function.Injective ![u 0, u 1, u 2, u 3, u 4, u 5, y 0, w 0, w 1, w 2, w 3, y 1, y 2] := by
  let f : Fin 13 → V := ![u 0, u 1, u 2, u 3, u 4, u 5, y 0, w 0, w 1, w 2, w 3, y 1, y 2]
  let cls : Fin 13 → Fin 6 ⊕ (Fin 4 ⊕ Fin 3) :=
    ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5,
      Sum.inr (Sum.inr 0), Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1),
      Sum.inr (Sum.inl 2), Sum.inr (Sum.inl 3), Sum.inr (Sum.inr 1), Sum.inr (Sum.inr 2)]
  let inv : Fin 6 ⊕ (Fin 4 ⊕ Fin 3) → Fin 13 := fun s ↦ match s with
    | Sum.inl i => ![0, 1, 2, 3, 4, 5] i
    | Sum.inr (Sum.inl k) => ![7, 8, 9, 10] k
    | Sum.inr (Sum.inr r) => ![6, 11, 12] r
  have hcls_inv : ∀ a : Fin 13, inv (cls a) = a := fun a ↦ by fin_cases a <;> rfl
  have hf_eq : ∀ a : Fin 13, f a = Sum.elim u (Sum.elim w y) (cls a) := fun a ↦ by
    fin_cases a <;> rfl
  have huw_ne : ∀ (i : Fin 6) (k : Fin 4), u i ≠ w k := fun i k h ↦ by
    obtain ⟨_, m, hm⟩ := hdw k; exact hindep i m (h ▸ hm)
  intro a b hab
  change f a = f b at hab
  rw [hf_eq a, hf_eq b] at hab
  have hsum : cls a = cls b := by
    rcases ha : cls a with i | k | r <;> rcases hb : cls b with j | l | s <;>
      rw [ha, hb] at hab
    · exact congrArg Sum.inl (hu hab)
    · exact absurd hab (huw_ne i l)
    · dsimp only [Sum.elim] at hab
      have hd : G.degree (u i) = G.degree (y s) := hab ▸ rfl
      rw [hdu i, hdy s] at hd; omega
    · exact absurd hab.symm (huw_ne j k)
    · exact congrArg (Sum.inr ∘ Sum.inl) (hw hab)
    · dsimp only [Sum.elim] at hab
      have hd : G.degree (w k) = G.degree (y s) := hab ▸ rfl
      rw [(hdw k).1, hdy s] at hd; omega
    · dsimp only [Sum.elim] at hab
      have hd : G.degree (y r) = G.degree (u j) := hab ▸ rfl
      rw [hdu j, hdy r] at hd; omega
    · dsimp only [Sum.elim] at hab
      have hd : G.degree (y r) = G.degree (w l) := hab ▸ rfl
      rw [(hdw l).1, hdy r] at hd; omega
    · exact congrArg (Sum.inr ∘ Sum.inr) (hy hab)
  rw [← hcls_inv a, ← hcls_inv b, hsum]

end Figure4AndIsoHelpers

/-! ### 2. Claim 3.1: Every `3`-Vertex Has at Most One `2`-Neighbor in a Minimum Counterexample -/

section Claim31

/-- **Claim 3.1**: In a minimum-order `(3, 0)`-saturated subcubic graph `G`
that is not `[1, 2, 2, 2, 2, 2]`-packing colorable, every `3`-vertex is adjacent to at most one
`2`-vertex. -/
theorem three_vertex_at_most_one_two_neighbor_of_min_counterexample_122222 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample122222 G)
    {u : V} (hu3 : G.degree u = 3) :
    ((G.neighborFinset u).filter fun w ↦ G.degree w = 2).card ≤ 1 := by
  classical
  by_contra! hgt; rw [Finset.one_lt_card] at hgt
  obtain ⟨x, hx_mem, x', hx'_mem, hxx'⟩ := hgt
  simp only [Finset.mem_filter, mem_nbr] at hx_mem hx'_mem
  obtain ⟨hux, hx2⟩ := hx_mem; obtain ⟨hux', hx'2⟩ := hx'_mem
  obtain ⟨_, _, hno22⟩ := no_adj_two_vertices_of_min_counterexample_122222 hmin
  have hsub : ∀ z : V, G.degree z ≤ 3 := (isSubcubic_iff_degree_le_three).mp hmin.1.1
  obtain ⟨v, huv_ne, hx_nbr⟩ := exists_other_neighbor_of_degree_two hx2 hux.symm
  have hxv : G.Adj x v := mem_nbr.mp (by simp [hx_nbr])
  have hv3 : G.degree v = 3 := hno22 hxv hx2
  have hx'_ne_v : x' ≠ v := fun h ↦ by subst h; omega
  have hx_adj_iff : ∀ z : V, G.Adj x z ↔ z = u ∨ z = v := fun z ↦ by
    rw [← mem_nbr, hx_nbr, Finset.mem_insert, Finset.mem_singleton]
  let G' := G.induce ({x}ᶜ : Set V)
  obtain ⟨c', hc'⟩ := hmin.smaller_colorable (card_subtype_compl_singleton_lt x)
    (isHeavySaturatedSubcubic_zero_induce_compl_singleton hmin.1 x)
  let u' : ({x}ᶜ : Set V) := ⟨u, G.ne_of_adj hux⟩
  let v' : ({x}ᶜ : Set V) := ⟨v, (G.ne_of_adj hxv).symm⟩
  have hu'_ne_v' : u' ≠ v' := fun h ↦ huv_ne (congrArg Subtype.val h)
  have h_uv_of_adj : ∀ {z : ({x}ᶜ : Set V)}, G.Adj x z.1 → z = u' ∨ z = v' :=
    fun {z} h ↦ ((hx_adj_iff z.1).mp h).imp Subtype.ext Subtype.ext
  have hu_er_card : ((G.neighborFinset u).erase x).card = 2 := by
    have := card_erase_nbr hux; rw [hu3] at this; exact this
  have h_ext_x : ∀ {c'' : ({x}ᶜ : Set V) → Fin 6},
      G'.IsPackingColoring [1, 2, 2, 2, 2, 2] c'' → ∀ (k : Fin 6),
      (∀ ⦃a b : ({x}ᶜ : Set V)⦄, a ≠ b → c'' a = c'' b → c'' a ≠ 0 →
        G.Adj a.1 x → G.Adj x b.1 → False) →
      (k = 0 → c'' u' ≠ 0 ∧ c'' v' ≠ 0) →
      (k ≠ 0 → ∀ z : ({x}ᶜ : Set V),
        (G.Adj x z.1 ∨ ∃ y : V, G.Adj x y ∧ G.Adj y z.1) → c'' z ≠ k) → False :=
    fun hc'' k hno hk0 hkpos ↦ hmin.2.1 ⟨_,
      extend_packingColoring_one_two_five x hc'' (fun _ _ h ↦ h)
        (fun a b hab hcol hc0 hed ↦
          edist_induce_compl_le_two x hab (fun ⟨hax, hxb⟩ ↦ hno hab hcol hc0 hax hxb) hed)
        k (fun h _ hxz ↦ (h_uv_of_adj hxz).elim (· ▸ (hk0 h).1) (· ▸ (hk0 h).2)) hkpos⟩
  have h_from_avoid : ∀ {c'' : ({x}ᶜ : Set V) → Fin 6} (S : Finset ({x}ᶜ : Set V)),
      G'.IsPackingColoring [1, 2, 2, 2, 2, 2] c'' → (S.filter fun z ↦ c'' z ≠ 0).card ≤ 4 →
      (∀ z : ({x}ᶜ : Set V), (G.Adj x z.1 ∨ ∃ y : V, G.Adj x y ∧ G.Adj y z.1) → z ∈ S) →
      (∀ ⦃a b : ({x}ᶜ : Set V)⦄, a ≠ b → c'' a = c'' b → c'' a ≠ 0 →
        G.Adj a.1 x → G.Adj x b.1 → False) → False := fun {c''} S hc'' hcard hmem hno ↦ by
    obtain ⟨j, hj0, hj_free⟩ := exists_unused_color_one_to_five S c'' hcard
    exact h_ext_x hc'' j hno (fun hj ↦ absurd hj hj0) fun _ z hz ↦ hj_free z (hmem z hz)
  have h_not_adj_uv : ¬ G.Adj u v := by
    intro hadj_uv
    let bad : Finset ({x}ᶜ : Set V) := {u', v'} ∪
      (((G.neighborFinset u).erase x).erase v ∪ ((G.neighborFinset v).erase x).erase u).subtype
        (· ∈ ({x}ᶜ : Set V))
    have hbad_le4 : bad.card ≤ 4 := by
      have := card_pair_union_subtype_le (· ∈ ({x}ᶜ : Set V)) u' v'
        (((G.neighborFinset u).erase x).erase v ∪ ((G.neighborFinset v).erase x).erase u)
      have h2 := Finset.card_union_le
        (((G.neighborFinset u).erase x).erase v) (((G.neighborFinset v).erase x).erase u)
      have he1 := Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨(G.ne_of_adj hxv).symm, mem_nbr.mpr hadj_uv⟩)
      have he2 := Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨G.ne_of_adj hux, mem_nbr.mpr hadj_uv.symm⟩)
      have he3 := card_erase_nbr hxv.symm; dsimp only [bad]; omega
    refine h_from_avoid bad hc' ((Finset.card_filter_le _ _).trans hbad_le4) (fun z hz ↦ ?_)
      fun a b hab hcol hc0 hax hxb ↦ ?_
    · simp only [bad, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_subtype,
        Finset.mem_erase, Subtype.ext_iff]
      rcases hz with hxz | ⟨y, hxy, hyz⟩
      · exact Or.inl ((hx_adj_iff z.1).mp hxz)
      · rcases (hx_adj_iff y).mp hxy with rfl | rfl
        · exact (eq_or_ne z.1 v).elim (Or.inl ∘ Or.inr) fun h ↦
            Or.inr (Or.inl ⟨h, z.2, mem_nbr.mpr hyz⟩)
        · exact (eq_or_ne z.1 u).elim (Or.inl ∘ Or.inl) fun h ↦
            Or.inr (Or.inr ⟨h, z.2, mem_nbr.mpr hyz⟩)
    · have hadj' : G'.Adj a b := by
        rcases h_uv_of_adj hax.symm with rfl | rfl <;> rcases h_uv_of_adj hxb with rfl | rfl
        exacts [absurd rfl hab, hadj_uv, hadj_uv.symm, absurd rfl hab]
      exact not_lt_of_ge ((edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj')).trans
        (by decide : (1 : ℕ∞) ≤ 2)) (packing_edist_gt_two hc' hab hcol hc0)
  let badUV : Finset ({x}ᶜ : Set V) := {u', v'} ∪
    ((G.neighborFinset u).erase x ∪ (G.neighborFinset v).erase x).subtype (· ∈ ({x}ᶜ : Set V))
  have hmem_badUV : ∀ w : ({x}ᶜ : Set V),
      (G.Adj x w.1 ∨ ∃ y : V, G.Adj x y ∧ G.Adj y w.1) → w ∈ badUV := fun w hw ↦ by
    simp only [badUV, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_subtype,
      Finset.mem_erase, Subtype.ext_iff]
    rcases hw with hxw | ⟨y, hxy, hyw⟩
    · exact Or.inl ((hx_adj_iff w.1).mp hxw)
    · rcases (hx_adj_iff y).mp hxy with rfl | rfl
      exacts [Or.inr (Or.inl ⟨w.2, mem_nbr.mpr hyw⟩), Or.inr (Or.inr ⟨w.2, mem_nbr.mpr hyw⟩)]
  have h_from_two_zero : ∀ {c'' : ({x}ᶜ : Set V) → Fin 6},
      G'.IsPackingColoring [1, 2, 2, 2, 2, 2] c'' →
      ∀ {a b : ({x}ᶜ : Set V)}, (a = u' ∨ a = v') → b ∈ badUV → a ≠ b →
        c'' a = 0 → c'' b = 0 → False := fun {c''} hc'' {a b} ha_uv hb_mem hab_ne hca0 hcb0 ↦ by
    have hbadUV_card : badUV.card ≤ 6 := by
      have := card_pair_union_subtype_le (· ∈ ({x}ᶜ : Set V)) u' v'
        ((G.neighborFinset u).erase x ∪ (G.neighborFinset v).erase x)
      have := Finset.card_union_le ((G.neighborFinset u).erase x) ((G.neighborFinset v).erase x)
      have := card_erase_nbr hxv.symm; dsimp only [badUV]; omega
    have := card_filter_ne_zero_le_of_two_zero badUV c''
      (ha_uv.elim (fun h ↦ by simp [badUV, h]) (fun h ↦ by simp [badUV, h])) hb_mem hab_ne hca0 hcb0
    refine h_from_avoid badUV hc'' (by omega) hmem_badUV fun p q hpq hcol hc0 hpx hxq ↦ ?_
    rcases h_uv_of_adj hpx.symm with rfl | rfl <;> rcases h_uv_of_adj hxq with rfl | rfl <;>
      rcases ha_uv with rfl | rfl
    all_goals first | exact absurd rfl hpq | exact hc0 hca0 | exact hc0 (hcol.trans hca0)
  have h_not_adj_x_zero : ∀ (c'' : ({x}ᶜ : Set V) → Fin 6),
      G'.IsPackingColoring [1, 2, 2, 2, 2, 2] c'' →
      ∀ {p q : ({x}ᶜ : Set V)}, (p = u' ∧ q = v' ∨ p = v' ∧ q = u') → c'' p ≠ 0 :=
    fun c'' hc'' {p q} hpq hcp0 ↦ by
      obtain ⟨hp_uv, hq_mem, hpq_ne, hq_adj⟩ :
          (p = u' ∨ p = v') ∧ q ∈ badUV ∧ p ≠ q ∧ G.Adj x q.1 :=
        hpq.elim (fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, by simp [badUV, h2], h1 ▸ h2 ▸ hu'_ne_v', h2 ▸ hxv⟩)
          fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, by simp [badUV, h2], h1 ▸ h2 ▸ hu'_ne_v'.symm, h2 ▸ hux.symm⟩
      by_cases hcq0 : c'' q = 0
      · exact h_from_two_zero hc'' hp_uv hq_mem hpq_ne hcp0 hcq0
      · by_cases hq_nbr0 : ∃ z : ({x}ᶜ : Set V), G'.Adj q z ∧ c'' z = 0
        · obtain ⟨z, hqz, hcz0⟩ := hq_nbr0
          refine h_from_two_zero hc'' hp_uv (hmem_badUV z (Or.inr ⟨q.1, hq_adj, hqz⟩)) (fun h ↦ by
            have hadj_pq : G.Adj p.1 q.1 := (h ▸ hqz).symm
            exact hpq.elim
              (fun ⟨h1, h2⟩ ↦ h_not_adj_uv (by
                rw [← show p.1 = u from congrArg Subtype.val h1,
                    ← show q.1 = v from congrArg Subtype.val h2]; exact hadj_pq))
              fun ⟨h1, h2⟩ ↦ h_not_adj_uv (by
                rw [← show p.1 = v from congrArg Subtype.val h1,
                    ← show q.1 = u from congrArg Subtype.val h2]; exact hadj_pq.symm))
            hcp0 hcz0
        · push Not at hq_nbr0
          exact h_from_two_zero (recolor_packingColoring_one_two_five hc'' q 0 (fun _ ↦ hq_nbr0)
            (fun h ↦ absurd rfl h)) hp_uv hq_mem hpq_ne
            (by rw [Function.update_of_ne hpq_ne]; exact hcp0) (Function.update_self q 0 c'')
  have h_same_color : ∀ {c'' : ({x}ᶜ : Set V) → Fin 6},
      G'.IsPackingColoring [1, 2, 2, 2, 2, 2] c'' → c'' u' = c'' v' := fun {c''} hc'' ↦ by
    by_contra! hne_col
    refine h_ext_x hc'' 0 (fun a b hab hcol _ hax hxb ↦ ?_)
      (fun _ ↦ ⟨h_not_adj_x_zero c'' hc'' (Or.inl ⟨rfl, rfl⟩),
        h_not_adj_x_zero c'' hc'' (Or.inr ⟨rfl, rfl⟩)⟩) (fun h ↦ absurd rfl h)
    rcases h_uv_of_adj hax.symm with rfl | rfl <;> rcases h_uv_of_adj hxb with rfl | rfl
    exacts [absurd rfl hab, hne_col hcol, hne_col hcol.symm, absurd rfl hab]
  have h_recolor_u : ∀ {c'' : ({x}ᶜ : Set V) → Fin 6},
      G'.IsPackingColoring [1, 2, 2, 2, 2, 2] c'' → ∀ (i : Fin 6), i ≠ 0 → i ≠ c'' v' →
        (∀ z : ({x}ᶜ : Set V), z ≠ u' →
          (G'.Adj u' z ∨ ∃ y : ({x}ᶜ : Set V), G'.Adj u' y ∧ G'.Adj y z) → c'' z ≠ i) → False :=
    fun {c''} hc'' i hi0 hiv hi_free ↦
      (show Function.update c'' u' i u' ≠ Function.update c'' u' i v' by
        rw [Function.update_self, Function.update_of_ne hu'_ne_v'.symm]; exact hiv)
        (h_same_color (recolor_packingColoring_one_two_five hc'' u' i
          (fun h ↦ absurd h hi0) (fun _ z hz hwalk ↦ hi_free z hz hwalk)))
  obtain ⟨p₁, p₂, hp12_ne, hu_er_eq⟩ := Finset.card_eq_two.mp hu_er_card
  obtain ⟨u₂, hx'u2_ne, hu_er_nbr⟩ :
      ∃ u₂ : V, x' ≠ u₂ ∧ (G.neighborFinset u).erase x = {x', u₂} := by
    rcases mem_pair (hu_er_eq ▸ Finset.mem_erase.mpr ⟨hxx'.symm, mem_nbr.mpr hux'⟩) with rfl | rfl
    exacts [⟨p₂, hp12_ne, hu_er_eq⟩, ⟨p₁, hp12_ne.symm, by rw [hu_er_eq, Finset.pair_comm]⟩]
  have hu_adj_er_iff : ∀ z : V, (z ≠ x ∧ G.Adj u z) ↔ z = x' ∨ z = u₂ := fun z ↦ by
    rw [← mem_nbr, ← Finset.mem_erase, hu_er_nbr, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨hu2_ne_x, hu_u2⟩ := (hu_adj_er_iff u₂).mpr (Or.inr rfl)
  obtain ⟨w₁, huw1_ne, hx'_nbr⟩ := exists_other_neighbor_of_degree_two hx'2 hux'.symm
  have hx'w1 : G.Adj x' w₁ := mem_nbr.mp (by simp [hx'_nbr])
  have hw1_ne_x : w₁ ≠ x := fun h ↦ ((hx_adj_iff x').mp (h ▸ hx'w1.symm)).elim
    (fun hxu' ↦ G.ne_of_adj hux' hxu'.symm) (fun hxv' ↦ hx'_ne_v hxv')
  let x₁' : ({x}ᶜ : Set V) := ⟨x', hxx'.symm⟩
  let u₂' : ({x}ᶜ : Set V) := ⟨u₂, hu2_ne_x⟩; let w₁' : ({x}ᶜ : Set V) := ⟨w₁, hw1_ne_x⟩
  let box : Finset ({x}ᶜ : Set V) :=
    {x₁', u₂', w₁'} ∪ ((G.neighborFinset u₂).erase u).subtype (· ∈ ({x}ᶜ : Set V))
  have hbox_card : box.card ≤ 5 := by
    have := (Finset.card_union_le ({x₁', u₂', w₁'} : Finset ({x}ᶜ : Set V))
      (((G.neighborFinset u₂).erase u).subtype (· ∈ ({x}ᶜ : Set V)))).trans (Nat.add_le_add
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
      (card_subtype_le (· ∈ ({x}ᶜ : Set V)) ((G.neighborFinset u₂).erase u)))
    simp only [Finset.card_singleton] at this
    have := card_erase_nbr hu_u2.symm; have := hsub u₂; dsimp only [box]; omega
  have h_try_box : ∀ {c'' : ({x}ᶜ : Set V) → Fin 6},
      G'.IsPackingColoring [1, 2, 2, 2, 2, 2] c'' →
      (box.filter fun z ↦ c'' z ≠ 0).card ≤ 3 → False := fun {c''} hc'' hfilt3 ↦ by
    let cols : Finset (Fin 6) := ({1, 2, 3, 4, 5} : Finset (Fin 6)).erase (c'' v')
    have hcols_ge : 4 ≤ cols.card := by
      by_cases h : c'' v' ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6))
      · rw [Finset.card_erase_of_mem h]; decide
      · simp [cols, h]
    have := Finset.card_image_le (f := c'') (s := box.filter fun z ↦ c'' z ≠ 0)
    obtain ⟨i, hi_cols, hi_not_used⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by omega : (Finset.image c'' (box.filter fun z ↦ c'' z ≠ 0)).card < cols.card)
    have hi0 : i ≠ 0 := by
      have hm := Finset.mem_of_mem_erase hi_cols
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
    refine h_recolor_u hc'' i hi0 (Finset.ne_of_mem_erase hi_cols) fun z hz_ne hwalk hcz_eq ↦
      hi_not_used (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨?_, hcz_eq ▸ hi0⟩, hcz_eq⟩)
    simp only [box, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_subtype,
      Finset.mem_erase, Subtype.ext_iff]
    rcases hwalk with huz | ⟨y, huy, hyz⟩
    · exact ((hu_adj_er_iff z.1).mp ⟨z.2, huz⟩).elim (Or.inl ∘ Or.inl) (Or.inl ∘ Or.inr ∘ Or.inl)
    · rcases (hu_adj_er_iff y.1).mp ⟨y.2, huy⟩ with hyx' | hyu2
      · exact Or.inl (Or.inr (Or.inr ((mem_pair (hx'_nbr ▸ mem_nbr.mpr (hyx' ▸ hyz))).resolve_left
          fun h ↦ hz_ne (Subtype.ext h))))
      · exact Or.inr ⟨fun h ↦ hz_ne (Subtype.ext h), mem_nbr.mpr (hyu2 ▸ hyz)⟩
  have h_box_from_two_zero : ∀ {c'' : ({x}ᶜ : Set V) → Fin 6},
      G'.IsPackingColoring [1, 2, 2, 2, 2, 2] c'' →
      ∀ {a b : ({x}ᶜ : Set V)}, a ∈ box → b ∈ box → a ≠ b → c'' a = 0 → c'' b = 0 → False :=
    fun hc'' _ _ ha hb hab hca0 hcb0 ↦ by
      have := card_filter_ne_zero_le_of_two_zero box _ ha hb hab hca0 hcb0
      exact h_try_box hc'' (by omega)
  have hu2_nbr_in_box : ∀ (c'' : ({x}ᶜ : Set V) → Fin 6),
      G'.IsPackingColoring [1, 2, 2, 2, 2, 2] c'' →
      ∀ {z : ({x}ᶜ : Set V)}, G'.Adj u₂' z → c'' z = 0 → z ∈ box := fun c'' hc'' {z} hu2z hcz0 ↦ by
    have hzu' : z ≠ u' := fun h ↦
      h_not_adj_x_zero c'' hc'' (p := u') (q := v') (Or.inl ⟨rfl, rfl⟩) (h ▸ hcz0)
    simp only [box, Finset.mem_union, Finset.mem_subtype, Finset.mem_erase]
    exact Or.inr ⟨fun h ↦ hzu' (Subtype.ext h), mem_nbr.mpr hu2z⟩
  have hu2_adj_x1_imp_u2_eq_w1 : G'.Adj u₂' x₁' → u₂' = w₁' := fun hadj ↦
    Subtype.ext ((mem_pair (hx'_nbr ▸ mem_nbr.mpr hadj.symm)).resolve_left (G.ne_of_adj hu_u2).symm)
  have hx1_nbr_eq_w1' : ∀ (c'' : ({x}ᶜ : Set V) → Fin 6),
      G'.IsPackingColoring [1, 2, 2, 2, 2, 2] c'' →
      ∀ {z : ({x}ᶜ : Set V)}, G'.Adj x₁' z → c'' z = 0 → z = w₁' := fun c'' hc'' {z} hx1z hcz0 ↦ by
    have hzu' : z ≠ u' := fun h ↦
      h_not_adj_x_zero c'' hc'' (p := u') (q := v') (Or.inl ⟨rfl, rfl⟩) (h ▸ hcz0)
    exact Subtype.ext ((mem_pair (hx'_nbr ▸ mem_nbr.mpr (hx1z : G.Adj x' z.1))).resolve_left
      fun h ↦ hzu' (Subtype.ext h))
  have h_ensure : ∀ (c₀ : ({x}ᶜ : Set V) → Fin 6), G'.IsPackingColoring [1, 2, 2, 2, 2, 2] c₀ →
      ∀ (q : ({x}ᶜ : Set V)), ∃ c₁ : ({x}ᶜ : Set V) → Fin 6,
        G'.IsPackingColoring [1, 2, 2, 2, 2, 2] c₁ ∧
        (c₁ q = 0 ∨ ∃ z : ({x}ᶜ : Set V), G'.Adj q z ∧ c₁ z = 0) ∧
        (∀ r : ({x}ᶜ : Set V), c₀ r = 0 → c₁ r = 0) := fun c₀ hc₀ q ↦ by
    by_cases hcq : c₀ q = 0
    · exact ⟨c₀, hc₀, Or.inl hcq, fun _ h ↦ h⟩
    · by_cases hq_nbr : ∃ z : ({x}ᶜ : Set V), G'.Adj q z ∧ c₀ z = 0
      · exact ⟨c₀, hc₀, Or.inr hq_nbr, fun _ h ↦ h⟩
      · push Not at hq_nbr
        exact ⟨Function.update c₀ q 0,
          recolor_packingColoring_one_two_five hc₀ q 0 (fun _ ↦ hq_nbr) (fun h ↦ absurd rfl h),
          Or.inl (Function.update_self q 0 c₀), fun r hr ↦ (eq_or_ne r q).elim
            (fun h ↦ h ▸ Function.update_self q 0 c₀) fun h ↦ by rwa [Function.update_of_ne h]⟩
  obtain ⟨c₁, hc₁, hx1_cond, _⟩ := h_ensure c' hc' x₁'
  obtain ⟨c₂, hc₂, hu2_ok, hpres⟩ := h_ensure c₁ hc₁ u₂'
  have hx1_ok : c₂ x₁' = 0 ∨ ∃ z : ({x}ᶜ : Set V), G'.Adj x₁' z ∧ c₂ z = 0 :=
    hx1_cond.elim (fun h ↦ Or.inl (hpres _ h)) fun ⟨z, hz, hcz⟩ ↦ Or.inr ⟨z, hz, hpres _ hcz⟩
  have h_finish : ∀ {p : ({x}ᶜ : Set V)}, p ∈ box → c₂ p = 0 →
      (u₂' = p → w₁' ∈ insert u₂' (((G.neighborFinset u₂).erase u).subtype (· ∈ ({x}ᶜ : Set V)))) →
      (G'.Adj u₂' p →
        w₁' ∈ insert u₂' (((G.neighborFinset u₂).erase u).subtype (· ∈ ({x}ᶜ : Set V)))) →
      False := fun {p} hp hcp h1 h2 ↦ by
    have hcontra : w₁' ∈ insert u₂'
        (((G.neighborFinset u₂).erase u).subtype (· ∈ ({x}ᶜ : Set V))) → False := fun hw1_in ↦ by
      have hsub4 : box ⊆ insert x₁' (insert u₂'
          (((G.neighborFinset u₂).erase u).subtype (· ∈ ({x}ᶜ : Set V)))) := fun q hq ↦ by
        simp only [box, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with (rfl | rfl | rfl) | hmem
        exacts [Finset.mem_insert.mpr (Or.inl rfl),
          Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl))),
          Finset.mem_insert.mpr (Or.inr hw1_in),
          Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr hmem)))]
      have := (Finset.card_le_card hsub4).trans ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
      have := card_subtype_le (· ∈ ({x}ᶜ : Set V)) ((G.neighborFinset u₂).erase u)
      have := card_erase_nbr hu_u2.symm; have := hsub u₂
      have := card_filter_ne_zero_le_of_one_zero box c₂ hp hcp; exact h_try_box hc₂ (by omega)
    rcases hu2_ok with hcu2 | ⟨y, hu2y, hcy0⟩
    · exact (eq_or_ne u₂' p).elim (fun h ↦ hcontra (h1 h)) fun h ↦
        h_box_from_two_zero hc₂ (by simp [box]) hp h hcu2 hcp
    · exact (eq_or_ne y p).elim (fun h ↦ hcontra (h2 (h ▸ hu2y))) fun h ↦
        h_box_from_two_zero hc₂ (hu2_nbr_in_box c₂ hc₂ hu2y hcy0) hp h hcy0 hcp
  rcases hx1_ok with hcx1 | ⟨z, hx1z, hcz0⟩
  · exact h_finish (by simp [box]) hcx1 (fun h ↦ absurd (congrArg Subtype.val h) hx'u2_ne.symm)
      (fun h ↦ Finset.mem_insert.mpr (Or.inl (hu2_adj_x1_imp_u2_eq_w1 h).symm))
  · exact h_finish (by simp [box]) (hx1_nbr_eq_w1' c₂ hc₂ hx1z hcz0 ▸ hcz0)
      (fun h ↦ Finset.mem_insert.mpr (Or.inl h.symm)) (fun h ↦ Finset.mem_insert.mpr (Or.inr
        (Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨huw1_ne.symm, mem_nbr.mpr h⟩))))

end Claim31

/-! ### 3. Theorem 3: `(3, 0)`-Saturated Subcubic Graphs Are `[1, 2^5]`-Packing Colorable -/

section Theorem3

private lemma exists_minCounterexample122222_fin {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsHeavySaturatedSubcubic G 0) (hnot : ¬ G.IsPackingColorable [1, 2, 2, 2, 2, 2]) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), IsMinCounterexample122222 H := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hex : ∃ m, ∃ (H : SimpleGraph (Fin m)),
      IsHeavySaturatedSubcubic H 0 ∧ ¬ H.IsPackingColorable [1, 2, 2, 2, 2, 2] :=
    let e := Fintype.equivFin V
    ⟨Fintype.card V, G.map e.toEmbedding, (iso_isHeavySaturatedSubcubic_iff (Iso.map e G) 0).mp hG,
      fun hc ↦ hnot (((Iso.map e G).isPackingColorable_iff _).mpr hc)⟩
  obtain ⟨H, hH, hHnot⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, H, hH, hHnot, fun {W} _ K hcard hK ↦ ?_⟩
  by_contra hKnot
  let e := Fintype.equivFin W
  exact Nat.find_min hex (by simpa using hcard)
    ⟨K.map e.toEmbedding, (iso_isHeavySaturatedSubcubic_iff (Iso.map e K) 0).mp hK,
      fun hc ↦ hKnot (((Iso.map e K).isPackingColorable_iff _).mpr hc)⟩

private lemma unique_two_neighbor {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hmin : IsMinCounterexample122222 H)
    {v y w : V} (hv3 : H.degree v = 3) (hvy : H.Adj v y) (hy2 : H.degree y = 2)
    (hvw : H.Adj v w) (hw2 : H.degree w = 2) : w = y := by
  classical
  have hcl := three_vertex_at_most_one_two_neighbor_of_min_counterexample_122222 hmin hv3
  by_contra hwy
  have hcard := Finset.card_le_card (show ({w, y} : Finset V) ⊆
      (H.neighborFinset v).filter fun z ↦ H.degree z = 2 from fun z hz ↦
    (mem_pair hz).elim (fun h ↦ Finset.mem_filter.mpr ⟨h ▸ mem_nbr.mpr hvw, h.symm ▸ hw2⟩)
      fun h ↦ Finset.mem_filter.mpr ⟨h ▸ mem_nbr.mpr hvy, h.symm ▸ hy2⟩)
  rw [Finset.card_pair hwy] at hcard; omega

private lemma nonheavy_three_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hmin : IsMinCounterexample122222 H)
    {v : V} (hv3 : H.degree v = 3) (hy_ex : ∃ y : V, H.Adj v y ∧ H.degree y = 2) :
    ∃ (y z₁ z₂ : V), H.degree y = 2 ∧ H.degree z₁ = 3 ∧ H.degree z₂ = 3 ∧
      y ≠ z₁ ∧ y ≠ z₂ ∧ z₁ ≠ z₂ ∧ H.neighborFinset v = {y, z₁, z₂} := by
  obtain ⟨_, hdeg23, _⟩ := no_adj_two_vertices_of_min_counterexample_122222 hmin
  obtain ⟨y, hvy, hy2⟩ := hy_ex
  obtain ⟨z₁, z₂, hz12, her_eq⟩ := Finset.card_eq_two.mp
    (show ((H.neighborFinset v).erase y).card = 2 by have := card_erase_nbr hvy; omega)
  have hz1_mem := Finset.mem_erase.mp (her_eq ▸ by simp : z₁ ∈ (H.neighborFinset v).erase y)
  have hz2_mem := Finset.mem_erase.mp (her_eq ▸ by simp : z₂ ∈ (H.neighborFinset v).erase y)
  refine ⟨y, z₁, z₂, hy2,
    (hdeg23 z₁).resolve_left fun h ↦ hz1_mem.1
      (unique_two_neighbor hmin hv3 hvy hy2 (mem_nbr.mp hz1_mem.2) h),
    (hdeg23 z₂).resolve_left fun h ↦ hz2_mem.1
      (unique_two_neighbor hmin hv3 hvy hy2 (mem_nbr.mp hz2_mem.2) h),
    hz1_mem.1.symm, hz2_mem.1.symm, hz12, ?_⟩
  rw [← Finset.insert_erase (mem_nbr.mpr hvy), her_eq]

private lemma brooks_six_nonheavy_three_vertices {n : ℕ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (hmin : IsMinCounterexample122222 H) :
    ∃ (u : Fin 6 → Fin n) (y : Fin 6 → Fin n),
      Function.Injective u ∧
      (∀ i : Fin 6, H.degree (u i) = 3 ∧ H.Adj (u i) (y i) ∧ H.degree (y i) = 2) ∧
      (∀ i j : Fin 6, i ≠ j →
        H.Adj (u i) (u j) ∨ ∃ w : Fin n, H.Adj (u i) w ∧ H.Adj w (u j)) := by
  classical
  obtain ⟨_, hdeg23, hno22⟩ := no_adj_two_vertices_of_min_counterexample_122222 hmin
  let nonHeavy3 : Fin n → Prop := fun v ↦ H.degree v = 3 ∧ ∃ y : Fin n, H.Adj v y ∧ H.degree y = 2
  have hnot_nh3 : ∀ v : Fin n, ¬ nonHeavy3 v → H.degree v = 2 ∨ IsHeavyVertex H v := fun v hv ↦
    (hdeg23 v).imp_right fun hv3 ↦ ⟨(isKVertex_iff_degree_eq).mpr hv3, fun w hvw ↦
      (isKVertex_iff_degree_eq).mpr ((hdeg23 w).resolve_left fun hw2 ↦ hv ⟨hv3, w, hvw, hw2⟩)⟩
  have hindep_compl : ∀ ⦃a b : Fin n⦄, ¬ nonHeavy3 a → ¬ nonHeavy3 b → ¬ H.Adj a b :=
    fun a b ha hb hab ↦ match hnot_nh3 a ha, hnot_nh3 b hb with
    | Or.inl ha2, Or.inl hb2 => by have := hno22 hab ha2; omega
    | Or.inl ha2, Or.inr hbH => by have := (isKVertex_iff_degree_eq).mp (hbH.2 a hab.symm); omega
    | Or.inr haH, Or.inl hb2 => by have := (isKVertex_iff_degree_eq).mp (haH.2 b hab); omega
    | Or.inr haH, Or.inr hbH => (isHeavySaturatedSubcubic_zero_iff.mp hmin.1).2 hab haH hbH
  let S : Set (Fin n) := {v | nonHeavy3 v}
  let G' : SimpleGraph S := (H.graphPower 2).induce S
  have hnot_col5 : ¬ G'.Colorable 5 := by
    rintro ⟨col⟩
    let c : Fin n → Fin 6 := fun v ↦ if hv : nonHeavy3 v then (col ⟨v, hv⟩).succ else 0
    refine hmin.2.1 ⟨c, isPackingColoring_one_two_five_of_no_short_walks
      (fun u v _ hcu hcv hadj ↦ hindep_compl (fun h ↦ by simp [c, h] at hcu)
        (fun h ↦ by simp [c, h] at hcv) hadj) (fun u v huv hc0 hcol ↦ ?_)⟩
    have hu : nonHeavy3 u := by by_contra h; simp [c, h] at hc0
    have hv : nonHeavy3 v := by by_contra h; exact hc0 (hcol.trans (by simp [c, h]))
    have hnadj' : ¬ (H.graphPower 2).Adj u v := fun hadj' ↦
      col.valid (show G'.Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj')
        (Fin.succ_injective _ (by simpa [c, hu, hv] using hcol))
    rw [graphPower_adj] at hnadj'
    exact ⟨fun hadj ↦ hnadj' ⟨huv, (edist_le_two_iff_walk huv).mpr (Or.inl hadj)⟩,
      fun z hwalk ↦ hnadj' ⟨huv, (edist_le_two_iff_walk huv).mpr (Or.inr ⟨z, hwalk⟩)⟩⟩
  have hdeg5 : ∀ x : S, G'.degree x ≤ 5 := by
    intro x
    obtain ⟨y, z₁, z₂, hy2, hz1_3, hz2_3, _, _, _, hnbr_x⟩ :=
      nonheavy_three_neighbors hmin x.2.1 x.2.2
    have hxy : H.Adj x.1 y := mem_nbr.mp (by simp [hnbr_x])
    have hbox_z : ∀ z : Fin n, H.Adj x.1 z → H.degree z = 3 →
        ∃ B : Finset (Fin n), B.card ≤ 2 ∧
          ∀ w : Fin n, nonHeavy3 w → (w = z ∨ H.Adj z w ∧ w ≠ x.1) → w ∈ B := by
      intro z hxz hz3; by_cases hnhz : nonHeavy3 z
      · obtain ⟨w₂, hw2_adj, hw2_2⟩ := hnhz.2
        have hw2_ne_x : w₂ ≠ x.1 := fun h ↦ by subst h; have := x.2.1; omega
        refine ⟨insert z (((H.neighborFinset z).erase x.1).erase w₂), ?_, fun w hw hcond ↦ ?_⟩
        · have := Finset.card_insert_le z (((H.neighborFinset z).erase x.1).erase w₂)
          have := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw2_ne_x, mem_nbr.mpr hw2_adj⟩)
          have := card_erase_nbr hxz.symm; omega
        · exact hcond.elim (fun h ↦ h ▸ Finset.mem_insert_self _ _) fun ⟨hzw, hwx⟩ ↦
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨fun h ↦ by subst h; have := hw.1; omega,
                Finset.mem_erase.mpr ⟨hwx, mem_nbr.mpr hzw⟩⟩)
      · refine ⟨(H.neighborFinset z).erase x.1, by have := card_erase_nbr hxz.symm; omega,
          fun w hw hcond ↦ hcond.elim (fun h ↦ absurd (h ▸ hw) hnhz)
            fun ⟨hzw, hwx⟩ ↦ Finset.mem_erase.mpr ⟨hwx, mem_nbr.mpr hzw⟩⟩
    obtain ⟨B₁, hB1_card, hB1_mem⟩ := hbox_z z₁ (mem_nbr.mp (by simp [hnbr_x])) hz1_3
    obtain ⟨B₂, hB2_card, hB2_mem⟩ := hbox_z z₂ (mem_nbr.mp (by simp [hnbr_x])) hz2_3
    let B : Finset (Fin n) := (H.neighborFinset y).erase x.1 ∪ (B₁ ∪ B₂)
    have hB_card : B.card ≤ 5 := by
      have := Finset.card_union_le ((H.neighborFinset y).erase x.1) (B₁ ∪ B₂)
      have := Finset.card_union_le B₁ B₂; have := card_erase_nbr hxy.symm; dsimp only [B]; omega
    have hsub : G'.neighborFinset x ⊆ B.subtype (· ∈ S) := by
      intro w hw; rw [mem_nbr] at hw; change (H.graphPower 2).Adj x.1 w.1 at hw
      rw [graphPower_adj] at hw; refine Finset.mem_subtype.mpr ?_; simp only [B, Finset.mem_union]
      rcases (edist_le_two_iff_walk hw.1).mp hw.2 with hxw | ⟨p, hxp, hpw⟩
      · rcases mem_triple (hnbr_x ▸ mem_nbr.mpr hxw) with h | rfl | rfl
        exacts [by have := h ▸ w.2.1; omega, Or.inr (Or.inl (hB1_mem w.1 w.2 (Or.inl rfl))),
          Or.inr (Or.inr (hB2_mem w.1 w.2 (Or.inl rfl)))]
      · rcases mem_triple (hnbr_x ▸ mem_nbr.mpr hxp) with rfl | rfl | rfl
        exacts [Or.inl (Finset.mem_erase.mpr ⟨hw.1.symm, mem_nbr.mpr hpw⟩),
          Or.inr (Or.inl (hB1_mem w.1 w.2 (Or.inr ⟨hpw, hw.1.symm⟩))),
          Or.inr (Or.inr (hB2_mem w.1 w.2 (Or.inr ⟨hpw, hw.1.symm⟩)))]
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans ((card_subtype_le _ B).trans hB_card)
  have hnot_cl6 : ¬ G'.CliqueFree 6 := fun hcf ↦ hnot_col5
    (SimpleGraph.colorable_of_forall_degree_le_of_cliqueFree (by decide : 3 ≤ 5) hdeg5 hcf)
  obtain ⟨K, hK_cl, hK_card⟩ : ∃ K : Finset S, G'.IsClique K ∧ K.card = 6 := by
    by_contra! hcf; exact hnot_cl6 fun K hK ↦ hcf K hK.1 hK.2
  let e : Fin 6 ≃ K := (Finset.equivFinOfCardEq hK_card).symm
  choose y hy_adj hy_deg2 using fun i : Fin 6 ↦ (e i).1.2.2
  refine ⟨fun i ↦ (e i).1.1, y, fun i j hij ↦ e.injective (Subtype.ext (Subtype.ext hij)),
    fun i ↦ ⟨(e i).1.2.1, hy_adj i, hy_deg2 i⟩, fun i j hij ↦ ?_⟩
  have hadj' : (H.graphPower 2).Adj (e i).1.1 (e j).1.1 :=
    hK_cl (e i).2 (e j).2 (fun h ↦ hij (e.injective (Subtype.ext h)))
  rw [graphPower_adj] at hadj'; exact (edist_le_two_iff_walk hadj'.1).mp hadj'.2

private lemma finset_triple_eq_of_iff {α : Type*} [DecidableEq α] {a b c d e g : α}
    (h : ∀ z, (z = a ∨ z = b ∨ z = c) ↔ (z = d ∨ z = e ∨ z = g)) :
    ({a, b, c} : Finset α) = {d, e, g} := by
  ext z; simpa only [Finset.mem_insert, Finset.mem_singleton] using h z

private lemma or3_bca {P Q R : Prop} : (P ∨ Q ∨ R) ↔ (Q ∨ R ∨ P) := by tauto
private lemma or3_cba {P Q R : Prop} : (P ∨ Q ∨ R) ↔ (R ∨ Q ∨ P) := by tauto

private lemma two_nbr_ne_of_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {u y : Fin 6 → V} (hinj : Function.Injective u)
    {p q r s : Fin 6}
    (hp : H.neighborFinset (y p) = {u p, u q}) (hr : H.neighborFinset (y r) = {u r, u s})
    (hpr : p ≠ r) (hps : p ≠ s) : y p ≠ y r := fun h ↦ by
  rcases mem_pair (hr ▸ h ▸ hp ▸ by simp : u p ∈ ({u r, u s} : Finset V)) with e | e
  exacts [hpr (hinj e), hps (hinj e)]

private lemma not_deg_le_one_and_eq_one {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hmin : IsMinCounterexample122222 H) {u y : Fin 6 → Fin n} (hinj : Function.Injective u)
    (hnh : ∀ i : Fin 6, H.degree (u i) = 3 ∧ H.Adj (u i) (y i) ∧ H.degree (y i) = 2)
    (hdist : ∀ i j : Fin 6, i ≠ j →
      H.Adj (u i) (u j) ∨ ∃ w : Fin n, H.Adj (u i) w ∧ H.Adj w (u j))
    (hle1 : ∀ i : Fin 6, (Finset.univ.filter fun j : Fin 6 ↦ H.Adj (u i) (u j)).card ≤ 1)
    (heq1 : ∃ i : Fin 6, (Finset.univ.filter fun j : Fin 6 ↦ H.Adj (u i) (u j)).card = 1) :
    False := by
  obtain ⟨i₀, hi₀_card⟩ := heq1
  obtain ⟨i₁, hi₁_eq⟩ := Finset.card_eq_one.mp hi₀_card
  have hi₀_i₁ : H.Adj (u i₀) (u i₁) := by
    have hm : i₁ ∈ Finset.univ.filter (fun j : Fin 6 ↦ H.Adj (u i₀) (u j)) := by
      rw [hi₁_eq]; exact Finset.mem_singleton_self i₁
    exact (Finset.mem_filter.mp hm).2
  have hi₀_ne_i₁ : i₀ ≠ i₁ := fun h ↦ H.irrefl (h ▸ hi₀_i₁)
  obtain ⟨y₀, z₁, z₂, hy₀_2, _, _, _, _, _, hnbr_i₀⟩ :=
    nonheavy_three_neighbors hmin (hnh i₀).1 ⟨y i₀, (hnh i₀).2⟩
  obtain ⟨z₀, hnbr_i₀'⟩ : ∃ z₀ : Fin n, H.neighborFinset (u i₀) = {y₀, u i₁, z₀} := by
    rcases mem_triple (hnbr_i₀ ▸ mem_nbr.mpr hi₀_i₁) with h | rfl | rfl
    exacts [by have := (hnh i₁).1; rw [← h] at hy₀_2; omega, ⟨z₂, hnbr_i₀⟩,
      ⟨z₁, by rw [hnbr_i₀]; ext w; simp [or_comm]⟩]
  let rem : Finset (Fin 6) := (Finset.univ.erase i₀).erase i₁
  have hrem_card : rem.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₀_ne_i₁.symm, Finset.mem_univ i₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀)]; decide
  have hsub : rem.image u ⊆
      (H.neighborFinset y₀).erase (u i₀) ∪ (H.neighborFinset z₀).erase (u i₀) := by
    intro v hv; obtain ⟨j, hj_rem, rfl⟩ := Finset.mem_image.mp hv
    simp only [rem, Finset.mem_erase, Finset.mem_univ, and_true] at hj_rem
    obtain ⟨hji₁, hji₀⟩ := hj_rem
    rcases hdist i₀ j hji₀.symm with hadj | ⟨w, hi₀w, hwj⟩
    · exact absurd (Finset.mem_singleton.mp
        (hi₁_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj⟩)) hji₁
    · rcases mem_triple (hnbr_i₀' ▸ mem_nbr.mpr hi₀w) with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hinj.ne hji₀, mem_nbr.mpr hwj⟩)
      · have h2 := Finset.card_le_card (show ({i₀, j} : Finset (Fin 6)) ⊆
            Finset.univ.filter fun k : Fin 6 ↦ H.Adj (u i₁) (u k) from fun k hk ↦
          (mem_pair hk).elim (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hi₀_i₁.symm⟩)
            fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hwj⟩)
        rw [Finset.card_pair hji₀.symm] at h2; have := hle1 i₁; omega
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hinj.ne hji₀, mem_nbr.mpr hwj⟩)
  have hcard_img := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, hrem_card] at hcard_img
  have := Finset.card_union_le
    ((H.neighborFinset y₀).erase (u i₀)) ((H.neighborFinset z₀).erase (u i₀))
  have := card_erase_nbr (mem_nbr.mp (by rw [hnbr_i₀']; simp : y₀ ∈ H.neighborFinset (u i₀))).symm
  have := card_erase_nbr (mem_nbr.mp (by rw [hnbr_i₀']; simp : z₀ ∈ H.neighborFinset (u i₀))).symm
  have := (isSubcubic_iff_degree_le_three.mp hmin.1.1) z₀; omega

private lemma exists_hex_labeling_of_deg_two_in_clique {n : ℕ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (hmin : IsMinCounterexample122222 H)
    {u y : Fin 6 → Fin n} (hinj : Function.Injective u)
    (hnh : ∀ i : Fin 6, H.degree (u i) = 3 ∧ H.Adj (u i) (y i) ∧ H.degree (y i) = 2)
    (hdist : ∀ i j : Fin 6, i ≠ j →
      H.Adj (u i) (u j) ∨ ∃ w : Fin n, H.Adj (u i) w ∧ H.Adj w (u j))
    (hge2 : ∃ i : Fin 6, 2 ≤ (Finset.univ.filter fun j : Fin 6 ↦ H.Adj (u i) (u j)).card) :
    ∃ (i₀ i₁ i₂ i₃ i₄ i₅ : Fin 6),
      Function.Injective ![i₀, i₁, i₂, i₃, i₄, i₅] ∧
      H.neighborFinset (u i₀) = {y i₀, u i₁, u i₂} ∧
      H.neighborFinset (u i₁) = {y i₁, u i₀, u i₄} ∧
      H.neighborFinset (u i₄) = {y i₂, u i₁, u i₃} ∧
      H.neighborFinset (u i₃) = {y i₀, u i₄, u i₅} ∧
      H.neighborFinset (u i₅) = {y i₁, u i₂, u i₃} ∧
      H.neighborFinset (u i₂) = {y i₂, u i₀, u i₅} ∧
      H.neighborFinset (y i₀) = {u i₀, u i₃} ∧
      H.neighborFinset (y i₁) = {u i₁, u i₅} ∧
      H.neighborFinset (y i₂) = {u i₂, u i₄} := by
  classical
  obtain ⟨i₀, hi₀_ge⟩ := hge2
  obtain ⟨i₁, hi₁_m, i₂, hi₂_m, hi12⟩ := Finset.one_lt_card.mp (hi₀_ge : 1 < _)
  have hi₀_i₁ : H.Adj (u i₀) (u i₁) := (Finset.mem_filter.mp hi₁_m).2
  have hi₀_i₂ : H.Adj (u i₀) (u i₂) := (Finset.mem_filter.mp hi₂_m).2
  have hi₀_ne_i₁ : i₀ ≠ i₁ := fun h ↦ H.irrefl (h ▸ hi₀_i₁)
  have hi₀_ne_i₂ : i₀ ≠ i₂ := fun h ↦ H.irrefl (h ▸ hi₀_i₂)
  have hdeg3 : ∀ i, H.degree (u i) = 3 := fun i ↦ (hnh i).1
  have hy_adj : ∀ i, H.Adj (u i) (y i) := fun i ↦ (hnh i).2.1
  have hy_deg2 : ∀ i, H.degree (y i) = 2 := fun i ↦ (hnh i).2.2
  have hne_yu : ∀ i j, y i ≠ u j := fun i j h ↦ by
    have := hy_deg2 i; have := hdeg3 j; rw [h] at *; omega
  have hnbr_x0 : H.neighborFinset (u i₀) = {y i₀, u i₁, u i₂} :=
    neighborFinset_eq_triple_of_deg_three (hdeg3 i₀) (hy_adj i₀) hi₀_i₁ hi₀_i₂
      (hne_yu i₀ i₁) (hne_yu i₀ i₂) (hinj.ne hi12)
  let rem : Finset (Fin 6) := ((Finset.univ.erase i₀).erase i₁).erase i₂
  have hrem_card : rem.card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi12.symm,
          Finset.mem_erase.mpr ⟨hi₀_ne_i₂.symm, Finset.mem_univ i₂⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₀_ne_i₁.symm, Finset.mem_univ i₁⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i₀)]; decide
  let rel : Fin 3 → Fin 6 → Prop := fun t k ↦ match t with
    | 0 => H.Adj (y i₀) (u k) | 1 => H.Adj (u i₁) (u k) | 2 => H.Adj (u i₂) (u k)
  have hrem_ex : ∀ k ∈ rem, k ≠ i₀ ∧ k ≠ i₁ ∧ k ≠ i₂ ∧ ∃ t : Fin 3, rel t k := fun k hk ↦ by
    simp only [rem, Finset.mem_erase, Finset.mem_univ, and_true] at hk
    refine ⟨hk.2.2, hk.2.1, hk.1, ?_⟩
    rcases hdist i₀ k hk.2.2.symm with hadj | ⟨w, hi₀w, hwk⟩
    · rcases mem_triple (hnbr_x0 ▸ mem_nbr.mpr hadj) with h | h | h
      exacts [absurd h.symm (hne_yu i₀ k), absurd (hinj h) hk.2.1, absurd (hinj h) hk.1]
    · rcases mem_triple (hnbr_x0 ▸ mem_nbr.mpr hi₀w) with rfl | rfl | rfl
      exacts [⟨0, hwk⟩, ⟨1, hwk⟩, ⟨2, hwk⟩]
  have hrel3 : ∀ {a p q : Fin 6}, p ≠ q → p ≠ i₀ → q ≠ i₀ → H.Adj (u i₀) (u a) →
      H.Adj (u a) (u p) → H.Adj (u a) (u q) → False := fun {a p q} hpq hpi0 hqi0 h0a hp hq ↦ by
    rcases mem_triple (neighborFinset_eq_triple_of_deg_three (hdeg3 a) (hy_adj a) h0a.symm hp
      (hne_yu a i₀) (hne_yu a p) (hinj.ne hpi0.symm) ▸ mem_nbr.mpr hq) with h | h | h
    exacts [hne_yu a q h.symm, hqi0 (hinj h), hpq.symm (hinj h)]
  have hrel_uniq : ∀ {t : Fin 3} {p q : Fin 6}, p ≠ q → p ≠ i₀ → q ≠ i₀ →
      rel t p → rel t q → False := fun {t p q} hpq hpi0 hqi0 hp hq ↦ by
    fin_cases t
    · rcases mem_pair (neighborFinset_eq_pair_of_deg_two (hy_deg2 i₀) (hy_adj i₀).symm hp
        (hinj.ne hpi0.symm) ▸ mem_nbr.mpr hq) with h | h
      exacts [hqi0 (hinj h), hpq.symm (hinj h)]
    · exact hrel3 hpq hpi0 hqi0 hi₀_i₁ hp hq
    · exact hrel3 hpq hpi0 hqi0 hi₀_i₂ hp hq
  let tOf : Fin 6 → Fin 3 := fun k ↦ if hk : k ∈ rem then (hrem_ex k hk).2.2.2.choose else 0
  have htOf_spec : ∀ {k} (hk : k ∈ rem), rel (tOf k) k := fun {k} hk ↦ by
    have heq : tOf k = (hrem_ex k hk).2.2.2.choose := by simp [tOf, hk]
    rw [heq]; exact (hrem_ex k hk).2.2.2.choose_spec
  have htOf_inj : Set.InjOn tOf rem := fun p hp q hq hpq ↦ by
    by_contra hne
    exact hrel_uniq hne (hrem_ex p hp).1 (hrem_ex q hq).1 (htOf_spec hp) (hpq ▸ htOf_spec hq)
  have htOf_img : rem.image tOf = Finset.univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_image_of_injOn htOf_inj, hrem_card]; decide)
  choose iOf hiOf_mem hiOf_t using
    fun s : Fin 3 ↦ Finset.mem_image.mp (htOf_img ▸ Finset.mem_univ s)
  have hex_s : ∀ s : Fin 3, iOf s ≠ i₀ ∧ iOf s ≠ i₁ ∧ iOf s ≠ i₂ ∧ rel s (iOf s) := fun s ↦
    ⟨(hrem_ex _ (hiOf_mem s)).1, (hrem_ex _ (hiOf_mem s)).2.1, (hrem_ex _ (hiOf_mem s)).2.2.1,
      by have hs := htOf_spec (hiOf_mem s); rw [hiOf_t s] at hs; exact hs⟩
  let i₃ := iOf 0; let i₄ := iOf 1; let i₅ := iOf 2
  obtain ⟨hi3_0, hi3_1, hi3_2, hy0_i3⟩ := hex_s 0
  obtain ⟨hi4_0, hi4_1, hi4_2, hi1_i4⟩ := hex_s 1
  obtain ⟨hi5_0, hi5_1, hi5_2, hi2_i5⟩ := hex_s 2
  have hi_ne_of : ∀ {a b : Fin 3}, a ≠ b → iOf a ≠ iOf b := fun hab h ↦
    hab ((hiOf_t _).symm.trans ((congrArg tOf h).trans (hiOf_t _)))
  have hi34 : i₃ ≠ i₄ := hi_ne_of (by decide)
  have hi35 : i₃ ≠ i₅ := hi_ne_of (by decide)
  have hi45 : i₄ ≠ i₅ := hi_ne_of (by decide)
  have hnbr_y0 : H.neighborFinset (y i₀) = {u i₀, u i₃} :=
    neighborFinset_eq_pair_of_deg_two (hy_deg2 i₀) (hy_adj i₀).symm hy0_i3 (hinj.ne hi3_0.symm)
  have hnbr_x1 : H.neighborFinset (u i₁) = {y i₁, u i₀, u i₄} :=
    neighborFinset_eq_triple_of_deg_three (hdeg3 i₁) (hy_adj i₁) hi₀_i₁.symm hi1_i4
      (hne_yu i₁ i₀) (hne_yu i₁ i₄) (hinj.ne hi4_0.symm)
  have hnbr_x2 : H.neighborFinset (u i₂) = {y i₂, u i₀, u i₅} :=
    neighborFinset_eq_triple_of_deg_three (hdeg3 i₂) (hy_adj i₂) hi₀_i₂.symm hi2_i5
      (hne_yu i₂ i₀) (hne_yu i₂ i₅) (hinj.ne hi5_0.symm)
  have hnot_ym_x3 : ∀ {m : Fin 6}, m ≠ i₀ → m ≠ i₃ → ¬ H.Adj (y m) (u i₃) :=
    fun {m} hm0 hm3 h ↦ by
      have heq := unique_two_neighbor hmin (hdeg3 i₃) hy0_i3.symm (hy_deg2 i₀) h.symm (hy_deg2 m)
      rcases mem_pair (hnbr_y0 ▸ mem_nbr.mpr (heq ▸ (hy_adj m).symm)) with h' | h'
      exacts [hm0 (hinj h'), hm3 (hinj h')]
  have hvia : ∀ {a b z : Fin 6}, a ≠ b → H.neighborFinset (u a) = {y a, u i₀, u z} →
      ¬ H.Adj (u a) (u b) → ¬ H.Adj (u i₀) (u b) → H.Adj (y a) (u b) ∨ H.Adj (u z) (u b) :=
    fun {a b _} hab hna hnab h0b ↦
      (hdist a b hab).elim (fun h ↦ absurd h hnab) fun ⟨w, haw, hwb⟩ ↦ by
        rcases mem_triple (hna ▸ mem_nbr.mpr haw) with rfl | rfl | rfl
        exacts [Or.inl hwb, absurd hwb h0b, Or.inr hwb]
  have hno_nbr : ∀ {a k p q : Fin 6}, H.neighborFinset (u a) = {y a, u p, u q} →
      k ≠ p → k ≠ q → ¬ H.Adj (u a) (u k) := fun {a k p q} hna hkp hkq h ↦ by
    rcases mem_triple (hna ▸ mem_nbr.mpr h) with h' | h' | h'
    exacts [hne_yu _ _ h'.symm, hkp (hinj h'), hkq (hinj h')]
  have hx4_x3 : H.Adj (u i₄) (u i₃) := (hvia hi3_1.symm hnbr_x1
    (hno_nbr hnbr_x1 hi3_0 hi34) (hno_nbr hnbr_x0 hi3_1 hi3_2)).resolve_left
    (hnot_ym_x3 hi₀_ne_i₁.symm hi3_1.symm)
  have hx5_x3 : H.Adj (u i₅) (u i₃) := (hvia hi3_2.symm hnbr_x2
    (hno_nbr hnbr_x2 hi3_0 hi35) (hno_nbr hnbr_x0 hi3_1 hi3_2)).resolve_left
    (hnot_ym_x3 hi₀_ne_i₂.symm hi3_2.symm)
  have hnbr_x3 : H.neighborFinset (u i₃) = {y i₀, u i₄, u i₅} :=
    neighborFinset_eq_triple_of_deg_three (hdeg3 i₃) hy0_i3.symm hx4_x3.symm hx5_x3.symm
      (hne_yu i₀ i₄) (hne_yu i₀ i₅) (hinj.ne hi45)
  have hnbr_x4 : H.neighborFinset (u i₄) = {y i₄, u i₁, u i₃} :=
    neighborFinset_eq_triple_of_deg_three (hdeg3 i₄) (hy_adj i₄) hi1_i4.symm hx4_x3
      (hne_yu i₄ i₁) (hne_yu i₄ i₃) (hinj.ne hi3_1.symm)
  have hnbr_x5 : H.neighborFinset (u i₅) = {y i₅, u i₂, u i₃} :=
    neighborFinset_eq_triple_of_deg_three (hdeg3 i₅) (hy_adj i₅) hi2_i5.symm hx5_x3
      (hne_yu i₅ i₂) (hne_yu i₅ i₃) (hinj.ne hi3_2.symm)
  have hy1_x5 : H.Adj (y i₁) (u i₅) := (hvia hi5_1.symm hnbr_x1
    (hno_nbr hnbr_x1 hi5_0 hi45.symm) (hno_nbr hnbr_x0 hi5_1 hi5_2)).resolve_right
    (hno_nbr hnbr_x4 hi5_1 hi35.symm)
  have hy2_x4 : H.Adj (y i₂) (u i₄) := (hvia hi4_2.symm hnbr_x2
    (hno_nbr hnbr_x2 hi4_0 hi45) (hno_nbr hnbr_x0 hi4_1 hi4_2)).resolve_right
    (hno_nbr hnbr_x5 hi4_2 hi34.symm)
  have hy1_eq_y5 : y i₁ = y i₅ :=
    unique_two_neighbor hmin (hdeg3 i₅) (hy_adj i₅) (hy_deg2 i₅) hy1_x5.symm (hy_deg2 i₁)
  have hy2_eq_y4 : y i₂ = y i₄ :=
    unique_two_neighbor hmin (hdeg3 i₄) (hy_adj i₄) (hy_deg2 i₄) hy2_x4.symm (hy_deg2 i₂)
  have hi_vec_inj : Function.Injective ![i₀, i₁, i₂, i₃, i₄, i₅] := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;>
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    all_goals
      first
      | rfl
      | exact absurd h (by assumption)
      | exact absurd h.symm (by assumption)
  refine ⟨i₀, i₁, i₂, i₃, i₄, i₅, hi_vec_inj,
    hnbr_x0, hnbr_x1, by rw [hy2_eq_y4]; exact hnbr_x4,
    hnbr_x3, by rw [hy1_eq_y5]; exact hnbr_x5, hnbr_x2,
    hnbr_y0,
    neighborFinset_eq_pair_of_deg_two (hy_deg2 i₁) (hy_adj i₁).symm hy1_x5 (hinj.ne hi5_1.symm),
    neighborFinset_eq_pair_of_deg_two (hy_deg2 i₂) (hy_adj i₂).symm hy2_x4 (hinj.ne hi4_2.symm)⟩

private lemma iso_fig4LeftGraph_of_deg_two_in_clique {n : ℕ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (hmin : IsMinCounterexample122222 H)
    {u y : Fin 6 → Fin n} (hinj : Function.Injective u)
    (hnh : ∀ i : Fin 6, H.degree (u i) = 3 ∧ H.Adj (u i) (y i) ∧ H.degree (y i) = 2)
    (hdist : ∀ i j : Fin 6, i ≠ j →
      H.Adj (u i) (u j) ∨ ∃ w : Fin n, H.Adj (u i) w ∧ H.Adj w (u j))
    (hge2 : ∃ i : Fin 6, 2 ≤ (Finset.univ.filter fun j : Fin 6 ↦ H.Adj (u i) (u j)).card) :
    Nonempty (fig4LeftGraph ≃g H) := by
  classical
  obtain ⟨i₀, i₁, i₂, i₃, i₄, i₅, hiArr_inj, hnbr_x0, hnbr_x1, hnbr_x4, hnbr_x3,
    hnbr_x5, hnbr_x2, hnbr_y0, hnbr_y1, hnbr_y2⟩ :=
    exists_hex_labeling_of_deg_two_in_clique hmin hinj hnh hdist hge2
  let iArr : Fin 6 → Fin 6 := fun
    | 0 => i₀ | 1 => i₁ | 2 => i₄ | 3 => i₃ | 4 => i₅ | 5 => i₂
  let yArr : Fin 3 → Fin n := fun | 0 => y i₀ | 1 => y i₁ | 2 => y i₂
  let f : Fin 9 → Fin n := fun
    | 0 => u i₀ | 1 => u i₁ | 2 => u i₄ | 3 => u i₃ | 4 => u i₅ | 5 => u i₂
    | 6 => y i₀ | 7 => y i₁ | 8 => y i₂
  have hiArr_inj' : Function.Injective iArr := by
    let p : Fin 6 → Fin 6 := fun | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 3 | 4 => 5 | 5 => 2
    have hperm : ∀ a : Fin 6, iArr a = ![i₀, i₁, i₂, i₃, i₄, i₅] (p a) := fun a ↦ by
      fin_cases a <;> rfl
    have hp_inj : Function.Injective p := by decide
    intro a b h; rw [hperm a, hperm b] at h; exact hp_inj (hiArr_inj h)
  have hyArr_inj : Function.Injective yArr := fun a b h ↦ by
    have hi01 : i₀ ≠ i₁ := hiArr_inj.ne (by decide : (0 : Fin 6) ≠ 1)
    have hi02 : i₀ ≠ i₂ := hiArr_inj.ne (by decide : (0 : Fin 6) ≠ 2)
    have hi12 : i₁ ≠ i₂ := hiArr_inj.ne (by decide : (1 : Fin 6) ≠ 2)
    have hi50 : i₅ ≠ i₀ := hiArr_inj.ne (by decide : (5 : Fin 6) ≠ 0)
    have hi04 : i₀ ≠ i₄ := hiArr_inj.ne (by decide : (0 : Fin 6) ≠ 4)
    have hi41 : i₄ ≠ i₁ := hiArr_inj.ne (by decide : (4 : Fin 6) ≠ 1)
    have hy01 : y i₀ ≠ y i₁ :=
      two_nbr_ne_of_neighborFinset (y := y) hinj hnbr_y0 hnbr_y1 hi01 hi50.symm
    have hy02 : y i₀ ≠ y i₂ :=
      two_nbr_ne_of_neighborFinset (y := y) hinj hnbr_y0 hnbr_y2 hi02 hi04
    have hy12 : y i₁ ≠ y i₂ :=
      two_nbr_ne_of_neighborFinset (y := y) hinj hnbr_y1 hnbr_y2 hi12 hi41.symm
    fin_cases a <;> fin_cases b <;> dsimp only [yArr] at h
    exacts [rfl, absurd h hy01, absurd h hy02,
      absurd h.symm hy01, rfl, absurd h hy12,
      absurd h.symm hy02, absurd h.symm hy12, rfl]
  have hinj_f : Function.Injective f := by
    have hvec := injective_vec9_of_deg (hinj.comp hiArr_inj') hyArr_inj
      (fun k ↦ (hnh (iArr k)).1)
      (fun r ↦ by fin_cases r <;> dsimp only [yArr] <;> exact (hnh _).2.2)
    have hfeq : ∀ k : Fin 9, f k = ![(u ∘ iArr) 0, (u ∘ iArr) 1, (u ∘ iArr) 2,
        (u ∘ iArr) 3, (u ∘ iArr) 4, (u ∘ iArr) 5, yArr 0, yArr 1, yArr 2] k := fun k ↦ by
      fin_cases k <;> rfl
    intro a b h; rw [hfeq a, hfeq b] at h; exact hvec h
  refine ⟨iso_of_injective_neighborFinset_image hmin.connected f hinj_f fun i ↦ ?_⟩
  fin_cases i
  all_goals rw [fig4LeftGraph_neighborFinset]; simp only [Finset.image_insert,
    Finset.image_singleton]; dsimp only [f]
  exacts [hnbr_x0.trans (finset_triple_eq_of_iff fun _ ↦ or3_bca),
    hnbr_x1.trans (finset_triple_eq_of_iff fun _ ↦ or3_bca),
    hnbr_x4.trans (finset_triple_eq_of_iff fun _ ↦ or3_bca),
    hnbr_x3.trans (finset_triple_eq_of_iff fun _ ↦ or3_bca),
    hnbr_x5.trans (finset_triple_eq_of_iff fun _ ↦ or3_cba),
    hnbr_x2.trans (finset_triple_eq_of_iff fun _ ↦ or3_cba),
    hnbr_y0, hnbr_y1, by rw [Finset.pair_comm]; exact hnbr_y2]

private lemma exists_four_common_neighbors_of_indep_clique {n : ℕ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (hmin : IsMinCounterexample122222 H)
    {u y : Fin 6 → Fin n} (hinj : Function.Injective u)
    (hnh : ∀ i : Fin 6, H.degree (u i) = 3 ∧ H.Adj (u i) (y i) ∧ H.degree (y i) = 2)
    (hdist : ∀ i j : Fin 6, i ≠ j →
      H.Adj (u i) (u j) ∨ ∃ w : Fin n, H.Adj (u i) w ∧ H.Adj w (u j))
    (hindep : ∀ i j : Fin 6, ¬ H.Adj (u i) (u j)) :
    let W₃ : Finset (Fin n) := Finset.univ.filter fun w ↦
      H.degree w = 3 ∧ ∃ i : Fin 6, H.Adj w (u i)
    let φ : Fin 6 → Finset (Fin n) := fun i ↦ W₃.filter fun w ↦ H.Adj w (u i)
    W₃.card = 4 ∧ (∀ i : Fin 6, φ i = (H.neighborFinset (u i)).erase (y i)) ∧
      (∀ {a b : Fin n}, a ∈ W₃ → b ∈ W₃ → a ≠ b → ∃ i : Fin 6, φ i = {a, b}) := by
  classical
  obtain ⟨_, hdeg23, _⟩ := no_adj_two_vertices_of_min_counterexample_122222 hmin
  have hy_adj : ∀ i : Fin 6, H.Adj (u i) (y i) := fun i ↦ (hnh i).2.1
  have hy_deg2 : ∀ i : Fin 6, H.degree (y i) = 2 := fun i ↦ (hnh i).2.2
  have hdeg3 : ∀ i, H.degree (u i) = 3 := fun i ↦ (hnh i).1
  let W₃ : Finset (Fin n) := Finset.univ.filter fun w ↦
    H.degree w = 3 ∧ ∃ i : Fin 6, H.Adj w (u i)
  let T : Fin n → Finset (Fin 6) := fun w ↦ Finset.univ.filter fun i ↦ H.Adj w (u i)
  let φ : Fin 6 → Finset (Fin n) := fun i ↦ W₃.filter fun w ↦ H.Adj w (u i)
  have hφ_eq : ∀ i : Fin 6, φ i = (H.neighborFinset (u i)).erase (y i) := fun i ↦ by
    ext w
    simp only [φ, W₃, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, mem_nbr]
    exact ⟨fun ⟨_, hwu⟩ ↦ ⟨fun h ↦ by subst h; have := hy_deg2 i; omega, hwu.symm⟩,
      fun ⟨hwy, huw⟩ ↦ ⟨⟨(hdeg23 w).resolve_left fun hw2 ↦
        hwy (unique_two_neighbor hmin (hdeg3 i) (hy_adj i) (hy_deg2 i) huw hw2), ⟨i, huw.symm⟩⟩,
        huw.symm⟩⟩
  have hφ_card : ∀ i : Fin 6, (φ i).card = 2 := fun i ↦ by
    rw [hφ_eq]; have := card_erase_nbr (hy_adj i); have := hdeg3 i; omega
  have hT_le3 : ∀ w ∈ W₃, (T w).card ≤ 3 := fun w hw ↦ by
    rw [← Finset.card_image_of_injective (T w) hinj]
    exact (Finset.card_le_card fun z hz ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact mem_nbr.mpr (Finset.mem_filter.mp hi).2).trans
      (by rw [card_neighborFinset_eq_degree, (Finset.mem_filter.mp hw).2.1])
  have hsum_T : ∑ w ∈ W₃, (T w).card = 12 := by
    simp only [T, Finset.card_filter]; rw [Finset.sum_comm]
    have h2 : ∀ i : Fin 6, ∑ x ∈ W₃, (if H.Adj x (u i) then 1 else 0) = 2 := fun i ↦ by
      have := hφ_card i; simp only [φ, Finset.card_filter] at this; exact this
    simp [h2]
  let P : Finset (Finset (Fin 6)) := (Finset.univ : Finset (Fin 6)).powersetCard 2
  let P₂ : Finset (Finset (Fin 6)) :=
    P.filter fun s ↦ ∃ i j : Fin 6, i ≠ j ∧ s = {i, j} ∧ y i = y j
  have hP2_sub : P₂ ⊆ P := Finset.filter_subset _ P
  have hP2_disj : (P₂ : Set (Finset (Fin 6))).PairwiseDisjoint id := by
    intro s₁ hs₁ s₂ hs₂ hne; change Disjoint s₁ s₂; rw [Finset.disjoint_left]; intro k hk1 hk2
    have himg_u : ∀ {s}, s ∈ P₂ → k ∈ s → s.image u = H.neighborFinset (y k) := fun {s} hs hk ↦ by
      obtain ⟨_, i, j, hij, rfl, hyij⟩ := Finset.mem_filter.mp hs
      have hku : ∀ m ∈ ({i, j} : Finset (Fin 6)), H.Adj (y k) (u m) := fun m hm ↦ by
        rcases mem_pair hk with hki | hkj <;> rcases mem_pair hm with hmi | hmj
        exacts [hki ▸ hmi ▸ (hy_adj i).symm, hki ▸ hmj ▸ hyij ▸ (hy_adj j).symm,
          hkj ▸ hmi ▸ hyij.symm ▸ (hy_adj i).symm, hkj ▸ hmj ▸ (hy_adj j).symm]
      rw [Finset.image_insert, Finset.image_singleton]
      exact (neighborFinset_eq_pair_of_deg_two (hy_deg2 k)
        (hku i (by simp)) (hku j (by simp)) (hinj.ne hij)).symm
    exact hne (Finset.image_injective hinj ((himg_u hs₁ hk1).trans (himg_u hs₂ hk2).symm))
  have hP2_le3 : P₂.card ≤ 3 := by
    have hbi : (P₂.biUnion id).card = ∑ s ∈ P₂, s.card := Finset.card_biUnion hP2_disj
    rw [Finset.sum_congr rfl fun s hs ↦ (Finset.mem_powersetCard.mp (hP2_sub hs)).2,
      Finset.sum_const, smul_eq_mul] at hbi
    have := (Finset.card_le_univ (P₂.biUnion id)).trans
      (by simp : (Finset.univ : Finset (Fin 6)).card ≤ 6); omega
  have hP_sub : P \ P₂ ⊆ W₃.biUnion fun w ↦ (T w).powersetCard 2 := by
    intro s hs; obtain ⟨hsP, hs2⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hsP).2
    have hyij : y i ≠ y j := fun h ↦ hs2 (Finset.mem_filter.mpr ⟨hsP, i, j, hij, rfl, h⟩)
    obtain ⟨w, hiw, hwj⟩ := (hdist i j hij).resolve_left (hindep i j)
    have hw3 : H.degree w = 3 := (hdeg23 w).resolve_left fun hw2 ↦ hyij
      ((unique_two_neighbor hmin (hdeg3 i) (hy_adj i) (hy_deg2 i) hiw hw2).symm.trans
        (unique_two_neighbor hmin (hdeg3 j) (hy_adj j) (hy_deg2 j) hwj.symm hw2))
    refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw3, i, hiw.symm⟩,
      Finset.mem_powersetCard.mpr ⟨fun k hk ↦ (mem_pair hk).elim
        (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hiw.symm⟩)
        fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hwj⟩, Finset.card_pair hij⟩⟩
  have hP_card : P.card = 15 := by decide
  have hbi_le : (W₃.biUnion fun w ↦ (T w).powersetCard 2).card ≤
      ∑ w ∈ W₃, Nat.choose (T w).card 2 :=
    (Finset.card_biUnion_le).trans_eq (Finset.sum_congr rfl fun w _ ↦ Finset.card_powersetCard _ _)
  have hP_sdiff : 12 ≤ (P \ P₂).card := by
    have := Finset.card_sdiff_add_card_eq_card hP2_sub; omega
  have hT_eq3 : ∀ w ∈ W₃, (T w).card = 3 := fun w hw ↦ by
    have hdiff : ∑ x ∈ W₃, ((T x).card - Nat.choose (T x).card 2) = 0 := by
      rw [Finset.sum_tsub_distrib _ fun x hx ↦ by
        have hd := hT_le3 x hx; interval_cases (T x).card <;> decide]
      have := (hP_sdiff.trans (Finset.card_le_card hP_sub)).trans hbi_le; omega
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hdiff w hw
    have hd := hT_le3 w hw; obtain ⟨_, i, hi⟩ := (Finset.mem_filter.mp hw).2
    have hpos : 0 < (T w).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    interval_cases hcard : (T w).card <;> simp_all
  have hW3_card : W₃.card = 4 := by
    have h12 : ∑ w ∈ W₃, 3 = 12 := (Finset.sum_congr rfl hT_eq3).symm.trans hsum_T
    rw [Finset.sum_const, smul_eq_mul] at h12; omega
  have hT_inter : ∀ w₁ ∈ W₃, ∀ w₂ ∈ W₃, w₁ ≠ w₂ → (T w₁ ∩ T w₂).card ≤ 1 := by
    intro w₁ hw₁ w₂ hw₂ hw12; by_contra! hgt2; obtain ⟨s, hs⟩ := Finset.exists_subset_card_eq hgt2
    have hlt_bi : (W₃.biUnion fun w ↦ (T w).powersetCard 2).card <
        ∑ w ∈ W₃, ((T w).powersetCard 2).card := by
      rw [← Finset.insert_erase hw₁, Finset.biUnion_insert,
        Finset.sum_insert (Finset.notMem_erase _ _)]
      have hs_in : s ∈ (T w₁).powersetCard 2 ∩
          (W₃.erase w₁).biUnion fun w ↦ (T w).powersetCard 2 := Finset.mem_inter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hs.1.trans Finset.inter_subset_left, hs.2⟩,
          Finset.mem_biUnion.mpr ⟨w₂, Finset.mem_erase.mpr ⟨hw12.symm, hw₂⟩,
            Finset.mem_powersetCard.mpr ⟨hs.1.trans Finset.inter_subset_right, hs.2⟩⟩⟩
      have := Finset.card_union_add_card_inter ((T w₁).powersetCard 2)
        ((W₃.erase w₁).biUnion fun w ↦ (T w).powersetCard 2)
      have := Finset.card_pos.mpr ⟨s, hs_in⟩
      have := Finset.card_biUnion_le (s := W₃.erase w₁) (t := fun w ↦ (T w).powersetCard 2); omega
    have hsum_ch : ∑ w ∈ W₃, ((T w).powersetCard 2).card = 12 := by
      rw [Finset.sum_congr rfl fun w hw ↦ by rw [Finset.card_powersetCard, hT_eq3 w hw],
        Finset.sum_const, hW3_card]; decide
    have := hP_sdiff.trans (Finset.card_le_card hP_sub); omega
  have hφ_inj : Function.Injective φ := fun i j hij ↦ by
    by_contra hne
    obtain ⟨w₁, hw1, w₂, hw2, hw12⟩ :=
      Finset.one_lt_card.mp (by rw [hφ_card]; decide : 1 < (φ i).card)
    have hw1' : w₁ ∈ φ j := hij ▸ hw1; have hw2' : w₂ ∈ φ j := hij ▸ hw2
    simp only [φ, Finset.mem_filter] at hw1 hw2 hw1' hw2'
    have hsub : ({i, j} : Finset (Fin 6)) ⊆ T w₁ ∩ T w₂ := fun k hk ↦
      (mem_pair hk).elim (fun h ↦ by simp [T, h, hw1.2, hw2.2])
        fun h ↦ by simp [T, h, hw1'.2, hw2'.2]
    have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this
    have := hT_inter w₁ hw1.1 w₂ hw2.1 hw12; omega
  refine ⟨hW3_card, hφ_eq, fun {a b} ha hb hab ↦ ?_⟩
  have heq_img : Finset.univ.image φ = W₃.powersetCard 2 :=
    Finset.eq_of_subset_of_card_le (fun s hs ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hφ_card i⟩) (by
        rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_powersetCard, hW3_card]; decide)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (heq_img ▸ Finset.mem_powersetCard.mpr
    ⟨fun z hz ↦ (mem_pair hz).elim (fun h ↦ by rwa [h]) (fun h ↦ by rwa [h]),
      Finset.card_pair hab⟩)
  exact ⟨i, hi⟩

private lemma exists_k33_labeling_of_indep_clique {n : ℕ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (hmin : IsMinCounterexample122222 H)
    {u y : Fin 6 → Fin n} (hinj : Function.Injective u)
    (hnh : ∀ i : Fin 6, H.degree (u i) = 3 ∧ H.Adj (u i) (y i) ∧ H.degree (y i) = 2)
    (hdist : ∀ i j : Fin 6, i ≠ j →
      H.Adj (u i) (u j) ∨ ∃ w : Fin n, H.Adj (u i) w ∧ H.Adj w (u j))
    (hindep : ∀ i j : Fin 6, ¬ H.Adj (u i) (u j)) :
    ∃ (i₀ i₁ i₂ i₃ i₄ i₅ : Fin 6) (w₇ w₈ w₉ w₁₀ : Fin n),
      Function.Injective ![i₀, i₁, i₂, i₃, i₄, i₅] ∧
      Function.Injective ![w₇, w₈, w₉, w₁₀] ∧
      (∀ z ∈ [w₇, w₈, w₉, w₁₀], H.degree z = 3 ∧ ∃ k, H.Adj z (u k)) ∧
      H.neighborFinset (u i₀) = {y i₀, w₇, w₈} ∧
      H.neighborFinset (u i₁) = {y i₀, w₉, w₁₀} ∧
      H.neighborFinset (u i₂) = {y i₂, w₇, w₉} ∧
      H.neighborFinset (u i₃) = {y i₃, w₇, w₁₀} ∧
      H.neighborFinset (u i₄) = {y i₂, w₈, w₁₀} ∧
      H.neighborFinset (u i₅) = {y i₃, w₈, w₉} ∧
      H.neighborFinset (y i₀) = {u i₀, u i₁} ∧
      H.neighborFinset w₇ = {u i₀, u i₂, u i₃} ∧
      H.neighborFinset w₈ = {u i₀, u i₄, u i₅} ∧
      H.neighborFinset w₉ = {u i₁, u i₂, u i₅} ∧
      H.neighborFinset w₁₀ = {u i₁, u i₃, u i₄} ∧
      H.neighborFinset (y i₂) = {u i₂, u i₄} ∧
      H.neighborFinset (y i₃) = {u i₃, u i₅} := by
  classical
  obtain ⟨_, hdeg23, _⟩ := no_adj_two_vertices_of_min_counterexample_122222 hmin
  have hy_adj : ∀ i : Fin 6, H.Adj (u i) (y i) := fun i ↦ (hnh i).2.1
  have hy_deg2 : ∀ i : Fin 6, H.degree (y i) = 2 := fun i ↦ (hnh i).2.2
  have hdeg3 : ∀ i, H.degree (u i) = 3 := fun i ↦ (hnh i).1
  let W₃ : Finset (Fin n) := Finset.univ.filter fun w ↦
    H.degree w = 3 ∧ ∃ i : Fin 6, H.Adj w (u i)
  let φ : Fin 6 → Finset (Fin n) := fun i ↦ W₃.filter fun w ↦ H.Adj w (u i)
  obtain ⟨hW3_card, hφ_eq, hφ_surj⟩ :=
    exists_four_common_neighbors_of_indep_clique hmin hinj hnh hdist hindep
  obtain ⟨w₇, hw7⟩ := Finset.card_pos.mp (by rw [hW3_card]; decide : 0 < W₃.card)
  obtain ⟨w₈, w₉, w₁₀, hw89, hw810, hw910, her_eq⟩ := Finset.card_eq_three.mp
    (by rw [Finset.card_erase_of_mem hw7, hW3_card] : (W₃.erase w₇).card = 3)
  have hw_mem : ∀ z ∈ ({w₈, w₉, w₁₀} : Finset (Fin n)), z ∈ W₃ ∧ z ≠ w₇ := fun z hz ↦
    ⟨(Finset.mem_erase.mp (her_eq ▸ hz)).2, (Finset.mem_erase.mp (her_eq ▸ hz)).1⟩
  obtain ⟨hw8, hw78⟩ := hw_mem w₈ (by simp); obtain ⟨hw9, hw79⟩ := hw_mem w₉ (by simp)
  obtain ⟨hw10, hw710⟩ := hw_mem w₁₀ (by simp)
  obtain ⟨i₀, hi₀⟩ := hφ_surj hw7 hw8 hw78.symm; obtain ⟨i₁, hi₁⟩ := hφ_surj hw9 hw10 hw910
  obtain ⟨i₂, hi₂⟩ := hφ_surj hw7 hw9 hw79.symm; obtain ⟨i₃, hi₃⟩ := hφ_surj hw7 hw10 hw710.symm
  obtain ⟨i₄, hi₄⟩ := hφ_surj hw8 hw10 hw810; obtain ⟨i₅, hi₅⟩ := hφ_surj hw8 hw9 hw89
  let iArr : Fin 6 → Fin 6 := fun
    | 0 => i₀ | 1 => i₁ | 2 => i₂ | 3 => i₃ | 4 => i₄ | 5 => i₅
  let P : Fin 6 → Finset (Fin n) := fun
    | 0 => {w₇, w₈} | 1 => {w₉, w₁₀} | 2 => {w₇, w₉}
    | 3 => {w₇, w₁₀} | 4 => {w₈, w₁₀} | 5 => {w₈, w₉}
  have hφ_P : ∀ k : Fin 6, φ (iArr k) = P k := fun k ↦ by
    fin_cases k <;> dsimp only [iArr, P] <;> assumption
  have hi_inj : Function.Injective iArr := fun a b h ↦ by
    have hP : P a = P b := (hφ_P a).symm.trans ((congrArg φ h).trans (hφ_P b))
    have h78 : w₇ ≠ w₈ := hw78.symm
    have h79 : w₇ ≠ w₉ := hw79.symm
    have h710 : w₇ ≠ w₁₀ := hw710.symm
    have h87 : w₈ ≠ w₇ := hw78
    have h97 : w₉ ≠ w₇ := hw79
    have h107 : w₁₀ ≠ w₇ := hw710
    have h98 : w₉ ≠ w₈ := hw89.symm
    have h108 : w₁₀ ≠ w₈ := hw810.symm
    have h109 : w₁₀ ≠ w₉ := hw910.symm
    fin_cases a <;> fin_cases b <;> dsimp only [P] at hP
    all_goals
      first
      | rfl
      | exfalso
        simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton] at hP
        first
        | (have h1 := (hP w₇).mp (.inl rfl); rcases h1 with h1 | h1 <;>
            first | exact h78 h1 | exact h79 h1 | exact h710 h1)
        | (have h1 := (hP w₈).mp (.inl rfl); rcases h1 with h1 | h1 <;>
            first | exact h87 h1 | exact hw89 h1 | exact hw810 h1)
        | (have h1 := (hP w₈).mp (.inr rfl); rcases h1 with h1 | h1 <;>
            first | exact h87 h1 | exact hw89 h1 | exact hw810 h1)
        | (have h1 := (hP w₉).mp (.inl rfl); rcases h1 with h1 | h1 <;>
            first | exact h97 h1 | exact h98 h1 | exact hw910 h1)
        | (have h1 := (hP w₉).mp (.inr rfl); rcases h1 with h1 | h1 <;>
            first | exact h97 h1 | exact h98 h1 | exact hw910 h1)
        | (have h1 := (hP w₁₀).mp (.inr rfl); rcases h1 with h1 | h1 <;>
            first | exact h107 h1 | exact h108 h1 | exact h109 h1)
  have hi_vec_inj : Function.Injective ![i₀, i₁, i₂, i₃, i₄, i₅] := fun a b h ↦
    hi_inj (by fin_cases a <;> fin_cases b <;> exact h)
  have hpair_y : ∀ {p q : Fin 6}, Disjoint (φ p) (φ q) → p ≠ q →
      y p = y q ∧ H.neighborFinset (y p) = {u p, u q} := fun {p q} hdisj hpq ↦ by
    obtain ⟨z, hpz, hzq⟩ := (hdist p q hpq).resolve_left (hindep p q)
    have hz2 : H.degree z = 2 := (hdeg23 z).resolve_right fun hz3 ↦ Finset.disjoint_left.mp hdisj
      (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz3, p, hpz.symm⟩, hpz.symm⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz3, q, hzq⟩, hzq⟩)
    have hzp := unique_two_neighbor hmin (hdeg3 p) (hy_adj p) (hy_deg2 p) hpz hz2
    have hzq' := unique_two_neighbor hmin (hdeg3 q) (hy_adj q) (hy_deg2 q) hzq.symm hz2
    exact ⟨hzp.symm.trans hzq',
      hzp ▸ neighborFinset_eq_pair_of_deg_two hz2 hpz.symm hzq (hinj.ne hpq)⟩
  have hdisj_pairs : ∀ {a b c d : Fin n}, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      Disjoint ({a, b} : Finset (Fin n)) {c, d} := fun hac had hbc hbd ↦ by
    simp [Finset.disjoint_left, hac, had, hbc, hbd]
  obtain ⟨hy01, hnbr_y0⟩ := hpair_y
    (by rw [hφ_P 0, hφ_P 1]; exact hdisj_pairs hw79.symm hw710.symm hw89 hw810)
    (hi_inj.ne (by decide : (0 : Fin 6) ≠ 1))
  obtain ⟨hy24, hnbr_y2⟩ := hpair_y
    (by rw [hφ_P 2, hφ_P 4]; exact hdisj_pairs hw78.symm hw710.symm hw89.symm hw910)
    (hi_inj.ne (by decide : (2 : Fin 6) ≠ 4))
  obtain ⟨hy35, hnbr_y3⟩ := hpair_y
    (by rw [hφ_P 3, hφ_P 5]; exact hdisj_pairs hw78.symm hw79.symm hw810.symm hw910.symm)
    (hi_inj.ne (by decide : (3 : Fin 6) ≠ 5))
  have hnbr_w_of : ∀ {w} (hw : w ∈ W₃) {p q r : Fin 6} {a b c : Fin n},
      p ≠ q → p ≠ r → q ≠ r → φ p = {w, a} → φ q = {w, b} → φ r = {w, c} →
      H.neighborFinset w = {u p, u q, u r} := by
    intro w hw p q r _ _ _ hpq hpr hqr hp hq hr
    have hm : ∀ {k : Fin 6} {s : Fin n}, φ k = {w, s} → H.Adj w (u k) := fun {k _} hk ↦
      (Finset.mem_filter.mp (by rw [hk]; simp : w ∈ φ k)).2
    exact neighborFinset_eq_triple_of_deg_three (Finset.mem_filter.mp hw).2.1
      (hm hp) (hm hq) (hm hr) (hinj.ne hpq) (hinj.ne hpr) (hinj.ne hqr)
  have hnbr_u : ∀ {i} {a b : Fin n}, φ i = {a, b} → a ≠ b →
      H.neighborFinset (u i) = {y i, a, b} := fun {i a b} hφ _ ↦ by
    have h1 := hφ_eq i; dsimp only at h1; dsimp only [φ, W₃] at hφ; rw [hφ] at h1
    rw [← Finset.insert_erase (mem_nbr.mpr (hy_adj i)), ← h1]
  have h1 := hnbr_u (a := w₉) (b := w₁₀) hi₁ hw910; rw [← hy01] at h1
  have h4 := hnbr_u (a := w₈) (b := w₁₀) hi₄ hw810; rw [← hy24] at h4
  have h5 := hnbr_u (a := w₈) (b := w₉) hi₅ hw89; rw [← hy35] at h5
  let wVec : Fin 4 → Fin n := fun | 0 => w₇ | 1 => w₈ | 2 => w₉ | 3 => w₁₀
  have hw_vec_inj : Function.Injective ![w₇, w₈, w₉, w₁₀] := fun a b h ↦ by
    have h' : wVec a = wVec b := by
      have ha : wVec a = ![w₇, w₈, w₉, w₁₀] a := by fin_cases a <;> rfl
      have hb : wVec b = ![w₇, w₈, w₉, w₁₀] b := by fin_cases b <;> rfl
      exact ha.trans (h.trans hb.symm)
    fin_cases a <;> fin_cases b <;> dsimp only [wVec] at h'
    all_goals
      first
      | rfl
      | exact absurd h' hw78.symm | exact absurd h' hw79.symm | exact absurd h' hw710.symm
      | exact absurd h' hw78 | exact absurd h' hw89 | exact absurd h' hw810
      | exact absurd h' hw79 | exact absurd h' hw89.symm | exact absurd h' hw910
      | exact absurd h' hw710 | exact absurd h' hw810.symm | exact absurd h' hw910.symm
  refine ⟨i₀, i₁, i₂, i₃, i₄, i₅, w₇, w₈, w₉, w₁₀, hi_vec_inj, hw_vec_inj,
    fun z hz ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [(Finset.mem_filter.mp hw7).2, (Finset.mem_filter.mp hw8).2,
        (Finset.mem_filter.mp hw9).2, (Finset.mem_filter.mp hw10).2],
    hnbr_u (a := w₇) (b := w₈) hi₀ hw78.symm, h1,
    hnbr_u (a := w₇) (b := w₉) hi₂ hw79.symm,
    hnbr_u (a := w₇) (b := w₁₀) hi₃ hw710.symm, h4, h5,
    hnbr_y0,
    hnbr_w_of hw7 (hi_inj.ne (by decide : (0 : Fin 6) ≠ 2))
      (hi_inj.ne (by decide : (0 : Fin 6) ≠ 3))
      (hi_inj.ne (by decide : (2 : Fin 6) ≠ 3)) hi₀ hi₂ hi₃,
    hnbr_w_of hw8 (hi_inj.ne (by decide : (0 : Fin 6) ≠ 4))
      (hi_inj.ne (by decide : (0 : Fin 6) ≠ 5))
      (hi_inj.ne (by decide : (4 : Fin 6) ≠ 5))
      (hi₀.trans (Finset.pair_comm w₇ w₈)) hi₄ hi₅,
    hnbr_w_of hw9 (hi_inj.ne (by decide : (1 : Fin 6) ≠ 2))
      (hi_inj.ne (by decide : (1 : Fin 6) ≠ 5))
      (hi_inj.ne (by decide : (2 : Fin 6) ≠ 5))
      hi₁ (hi₂.trans (Finset.pair_comm w₇ w₉)) (hi₅.trans (Finset.pair_comm w₈ w₉)),
    hnbr_w_of hw10 (hi_inj.ne (by decide : (1 : Fin 6) ≠ 3))
      (hi_inj.ne (by decide : (1 : Fin 6) ≠ 4))
      (hi_inj.ne (by decide : (3 : Fin 6) ≠ 4))
      (hi₁.trans (Finset.pair_comm w₉ w₁₀)) (hi₃.trans (Finset.pair_comm w₇ w₁₀))
      (hi₄.trans (Finset.pair_comm w₈ w₁₀)),
    hnbr_y2, hnbr_y3⟩

private lemma iso_fig4RightGraph_of_indep_clique {n : ℕ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (hmin : IsMinCounterexample122222 H)
    {u y : Fin 6 → Fin n} (hinj : Function.Injective u)
    (hnh : ∀ i : Fin 6, H.degree (u i) = 3 ∧ H.Adj (u i) (y i) ∧ H.degree (y i) = 2)
    (hdist : ∀ i j : Fin 6, i ≠ j →
      H.Adj (u i) (u j) ∨ ∃ w : Fin n, H.Adj (u i) w ∧ H.Adj w (u j))
    (hindep : ∀ i j : Fin 6, ¬ H.Adj (u i) (u j)) :
    Nonempty (fig4RightGraph ≃g H) := by
  classical
  obtain ⟨i₀, i₁, i₂, i₃, i₄, i₅, w₇, w₈, w₉, w₁₀, hi_inj, hwArr_inj, hdegW,
    hnbr_u0, hnbr_u1, hnbr_u2, hnbr_u3, hnbr_u4, hnbr_u5,
    hnbr_y0, hnbr_w7, hnbr_w8, hnbr_w9, hnbr_w10, hnbr_y2, hnbr_y3⟩ :=
    exists_k33_labeling_of_indep_clique hmin hinj hnh hdist hindep
  let iArr : Fin 6 → Fin 6 := ![i₀, i₁, i₂, i₃, i₄, i₅]
  let wArr : Fin 4 → Fin n := ![w₇, w₈, w₉, w₁₀]
  let yArr : Fin 3 → Fin n := ![y i₀, y i₂, y i₃]
  let f : Fin 13 → Fin n := fun
    | 0 => u i₀ | 1 => u i₁ | 2 => u i₂ | 3 => u i₃ | 4 => u i₄ | 5 => u i₅
    | 6 => y i₀ | 7 => w₇ | 8 => w₈ | 9 => w₉ | 10 => w₁₀ | 11 => y i₂ | 12 => y i₃
  have hy02 : y i₀ ≠ y i₂ := two_nbr_ne_of_neighborFinset (y := y) hinj hnbr_y0 hnbr_y2
    (hi_inj.ne (by decide : (0 : Fin 6) ≠ 2)) (hi_inj.ne (by decide : (0 : Fin 6) ≠ 4))
  have hy03 : y i₀ ≠ y i₃ := two_nbr_ne_of_neighborFinset (y := y) hinj hnbr_y0 hnbr_y3
    (hi_inj.ne (by decide : (0 : Fin 6) ≠ 3)) (hi_inj.ne (by decide : (0 : Fin 6) ≠ 5))
  have hy23 : y i₂ ≠ y i₃ := two_nbr_ne_of_neighborFinset (y := y) hinj hnbr_y2 hnbr_y3
    (hi_inj.ne (by decide : (2 : Fin 6) ≠ 3)) (hi_inj.ne (by decide : (2 : Fin 6) ≠ 5))
  have hyArr_inj : Function.Injective yArr := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> dsimp only [yArr] at h
    all_goals
      first
      | rfl
      | exact absurd h hy02
      | exact absurd h hy02.symm
      | exact absurd h hy03
      | exact absurd h hy03.symm
      | exact absurd h hy23
      | exact absurd h hy23.symm
  have hf_eq_vec : f = ![(u ∘ iArr) 0, (u ∘ iArr) 1, (u ∘ iArr) 2, (u ∘ iArr) 3,
      (u ∘ iArr) 4, (u ∘ iArr) 5, yArr 0, wArr 0, wArr 1, wArr 2, wArr 3, yArr 1, yArr 2] := by
    ext k; fin_cases k <;> rfl
  have hinj_f : Function.Injective f := by
    rw [hf_eq_vec]
    exact injective_vec13_of_blocks (u := u ∘ iArr) (w := wArr) (y := yArr)
      (hinj.comp hi_inj) hwArr_inj hyArr_inj
      (fun k ↦ (hnh (iArr k)).1) (fun r ↦ by fin_cases r <;> exact (hnh _).2.2)
      (fun k ↦ by
        fin_cases k
        · exact ⟨(hdegW w₇ (by simp)).1, 0,
            by change H.Adj w₇ (u i₀); rw [← mem_nbr, hnbr_w7]; simp⟩
        · exact ⟨(hdegW w₈ (by simp)).1, 0,
            by change H.Adj w₈ (u i₀); rw [← mem_nbr, hnbr_w8]; simp⟩
        · exact ⟨(hdegW w₉ (by simp)).1, 1,
            by change H.Adj w₉ (u i₁); rw [← mem_nbr, hnbr_w9]; simp⟩
        · exact ⟨(hdegW w₁₀ (by simp)).1, 1,
            by change H.Adj w₁₀ (u i₁); rw [← mem_nbr, hnbr_w10]; simp⟩)
      (fun a b hab ↦ hindep (iArr a) (iArr b) hab)
  refine ⟨iso_of_injective_neighborFinset_image hmin.connected f hinj_f fun i ↦ ?_⟩
  fin_cases i
  all_goals rw [fig4RightGraph_neighborFinset]; simp only [Finset.image_insert,
    Finset.image_singleton]; dsimp only [f]
  exacts [hnbr_u0, hnbr_u1,
    hnbr_u2.trans (finset_triple_eq_of_iff fun _ ↦ or3_bca),
    hnbr_u3.trans (finset_triple_eq_of_iff fun _ ↦ or3_bca),
    hnbr_u4.trans (finset_triple_eq_of_iff fun _ ↦ or3_bca),
    hnbr_u5.trans (finset_triple_eq_of_iff fun _ ↦ or3_bca),
    hnbr_y0, hnbr_w7, hnbr_w8, hnbr_w9, hnbr_w10, hnbr_y2, hnbr_y3]

/-- **Theorem 3** (`\label{thm5}`, `arXiv:2407.07424`): Every finite `(3, 0)`-saturated subcubic
graph is `[1, 2, 2, 2, 2, 2]`-packing colorable. -/
theorem isPackingColorable_one_two_five_of_isHeavySaturatedSubcubic_zero
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsHeavySaturatedSubcubic G 0) :
    G.IsPackingColorable [1, 2, 2, 2, 2, 2] := by
  classical
  by_contra hnot
  obtain ⟨n, H, hmin⟩ := exists_minCounterexample122222_fin hG hnot
  obtain ⟨u, y, hinj, hnh, hdist⟩ := brooks_six_nonheavy_three_vertices hmin
  let degIn : Fin 6 → ℕ := fun i ↦ (Finset.univ.filter fun j : Fin 6 ↦ H.Adj (u i) (u j)).card
  by_cases hge2 : ∃ i : Fin 6, 2 ≤ degIn i
  · obtain ⟨iso⟩ := iso_fig4LeftGraph_of_deg_two_in_clique hmin hinj hnh hdist hge2
    exact hmin.2.1 ((iso.isPackingColorable_iff _).mp isPackingColorable_fig4LeftGraph)
  · push Not at hge2
    by_cases heq1 : ∃ i : Fin 6, degIn i = 1
    · exact not_deg_le_one_and_eq_one hmin hinj hnh hdist
        (fun i ↦ Nat.lt_succ_iff.mp (hge2 i)) heq1
    · push Not at heq1
      obtain ⟨iso⟩ := iso_fig4RightGraph_of_indep_clique hmin hinj hnh hdist fun i j hadj ↦
        heq1 i (le_antisymm (Nat.lt_succ_iff.mp (hge2 i))
          (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj⟩⟩))
      exact hmin.2.1 ((iso.isPackingColorable_iff _).mp isPackingColorable_fig4RightGraph)

end Theorem3

end Papers.arxiv_2407_07424
