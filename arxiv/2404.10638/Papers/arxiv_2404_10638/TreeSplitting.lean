module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rockel-Wolff, "A Fast
   3-Approximation for the Capacitated Tree Cover Problem with Edge Loads", arXiv:2404.10638
   (v1), https://arxiv.org/abs/2404.10638. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10638.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2404_10638.TreeSplittingStep
public import Mathlib.Combinatorics.SimpleGraph.Star
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Capacitated Tree Cover with Edge Loads: Portal-Tracked Tree Splitting

This module formalizes the tree-splitting subroutine from Section 5.1 (`TreeCover.tex:343-361`)
of Benjamin Rockel-Wolff, *"A Fast 3-Approximation for the Capacitated Tree Cover Problem with
Edge Loads"* (`arXiv:2404.10638v1`).

We implement the repaired bottom-up portal-tracked algorithm: at each vertex `v`, heavy children
are emitted immediately, remaining light children are greedily absorbed in ascending `w_f` order
into `R'_v`, any leftover children are packed in descending `w_f` order by Next-Fit under
`starLoad ≤ 1` using star shortcuts through a lexicographic `(u_f, c_f)`-minimal portal, and a
light last bin (`W_m ≤ 1/2`) is propagated upward via its portal (`d_u`, `d_c`).

## Main declarations

* `Papers.arxiv_2404_10638.splitTree`, `Papers.arxiv_2404_10638.splitTree_spec`,
  `Papers.arxiv_2404_10638.splitTree_isFeasibleForest`,
  `Papers.arxiv_2404_10638.splitTree_card_connectedComponent_lt`,
  `Papers.arxiv_2404_10638.splitTree_card_connectedComponent_le`,
  `Papers.arxiv_2404_10638.splitTree_card_connectedComponent_eq_one`,
  `Papers.arxiv_2404_10638.splitTree_edgeCost_le`: splits any rooted tree `T` into a feasible
  forest with `< 2 * load(T)` components when `load(T) > 1` (and `1` component when `load(T) ≤ 1`)
  and edge cost at most `2 * ∑_{e ∈ E(T)} c(e)`.
* `Papers.arxiv_2404_10638.isTree_induce_componentVerts`,
  `Papers.arxiv_2404_10638.restrictInstance`,
  `Papers.arxiv_2404_10638.splitSubtree`, `Papers.arxiv_2404_10638.splitSubtree_spec`:
  induced-component version for a nonempty subtree `S` of a forest `F_round`.
* `Papers.arxiv_2404_10638.starCounterexampleInst`,
  `Papers.arxiv_2404_10638.starCounterexampleGraph`,
  `Papers.arxiv_2404_10638.star_splitting_cost_counterexample`: 101-vertex star witness showing
  that splitting into at most `3` legal trees can strictly exceed the input star's edge cost.

## Source correspondence

* Section 5.1 (`TreeCover.tex:343-361`): `splitTree`,
  `splitTree_spec`, `splitSubtree`, `splitSubtree_spec`.

## Formalization Notes

* In the proof sketch (`TreeCover.tex:350-361`), passing an arbitrary smallest bin to `t(v)` and
  shortcutting paths without tracking portals can violate `load ≤ 1` or double edge costs. The
  repaired portal-tracked algorithm maintains feasibility and achieves edge cost `≤ 2 * cost(T)`,
  while `star_splitting_cost_counterexample` proves that `≤ cost(T)` cannot hold in general.
-/

public section

namespace Papers.arxiv_2404_10638

open scoped BigOperators


section RecursiveAlgorithm

private noncomputable def insertByWf {V : Type*} (x : ChildItem V) :
    List (ChildItem V) → List (ChildItem V)
  | [] => [x]
  | y :: ys => by classical exact if x.wf ≤ y.wf then x :: y :: ys else y :: insertByWf x ys

private lemma insertByWf_perm {V : Type*} (x : ChildItem V) (l : List (ChildItem V)) :
    (insertByWf x l).Perm (x :: l) := by
  classical
  induction l with | nil => simp [insertByWf] | cons y ys ih =>
    dsimp [insertByWf]; split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private lemma insertByWf_pairwise {V : Type*} (x : ChildItem V) (l : List (ChildItem V))
    (hl : l.Pairwise fun a b ↦ a.wf ≤ b.wf) :
    (insertByWf x l).Pairwise fun a b ↦ a.wf ≤ b.wf := by
  classical
  induction l with | nil => simp [insertByWf] | cons y ys ih =>
    rw [List.pairwise_cons] at hl; dsimp [insertByWf]; split_ifs with hxy
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, List.pairwise_cons.mpr hl⟩
      rcases List.mem_cons.mp hz with rfl | hmem; exacts [hxy, hxy.trans (hl.1 z hmem)]
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih hl.2⟩
      rcases List.mem_cons.mp ((insertByWf_perm x ys).subset hz) with rfl | hy
      exacts [by linarith, hl.1 z hy]

private noncomputable def sortByWf {V : Type*} : List (ChildItem V) → List (ChildItem V)
  | [] => []
  | x :: xs => insertByWf x (sortByWf xs)

private lemma sortByWf_perm {V : Type*} (l : List (ChildItem V)) : (sortByWf l).Perm l := by
  induction l with | nil => simp [sortByWf] | cons x _ ih =>
    exact (insertByWf_perm x _).trans (List.Perm.cons x ih)

private lemma sortByWf_pairwise {V : Type*} (l : List (ChildItem V)) :
    (sortByWf l).Pairwise fun a b ↦ a.wf ≤ b.wf := by
  induction l with | nil => simp [sortByWf] | cons x _ ih => exact insertByWf_pairwise x _ ih

private noncomputable def mkStarFragOfList {V : Type*} [DecidableEq V] (v : V) :
    List (ChildItem V) → TreeFrag V
  | [] => singletonFrag v
  | x :: xs => mkStarFrag x xs

private lemma mkStarFragOfList_verts_eq {V : Type*} [DecidableEq V] (v : V)
    {B : List (ChildItem V)} (hB : B ≠ []) :
    (mkStarFragOfList v B).verts = listUnion (B.map fun z ↦ z.rem.verts) := by
  cases B with | nil => exact absurd rfl hB | cons x xs => exact mkStarFrag_verts_eq x xs

private noncomputable def extLoad {V : Type*} (I : TreeCoverInstance V) (R : TreeFrag V) : ℝ :=
  treeLoad I R.verts R.edges + R.d_u

private structure FragInv {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) (v : V) (verts : Finset V) (totLoad totCost : ℝ)
    (F : List (TreeFrag V)) (R : TreeFrag V) : Prop where
  valid_R : ValidFrag R
  valid_F : ∀ U ∈ F, ValidFrag U
  verts_eq : listUnion ((R :: F).map TreeFrag.verts) = verts
  verts_disj : ((R :: F).map TreeFrag.verts).Pairwise Disjoint
  du_bound : I.u s(v, R.portal) ≤ R.d_u
  dc_bound : I.c s(v, R.portal) ≤ R.d_c
  cap_F : ∀ U ∈ F, treeLoad I U.verts U.edges ≤ 1
  cap_R : extLoad I R ≤ 1
  load_empty : F = [] → extLoad I R ≤ totLoad
  load_nonempty_ext : F ≠ [] → (1 / 2 : ℝ) * (F.length : ℝ) + extLoad I R < totLoad
  load_nonempty_half : F ≠ [] → (1 / 2 : ℝ) * (F.length : ℝ) + 1 / 2 < totLoad
  cost_bound :
    (F.map fun U ↦ ∑ e ∈ U.edges, I.c e).sum + (∑ e ∈ R.edges, I.c e) + 2 * R.d_c ≤ 2 * totCost

private lemma listUnion_child_verts_eq {V : Type*} [DecidableEq V]
    (items : List (ChildItem V)) (cVerts : V → Finset V)
    (hsub : ∀ x ∈ items, listUnion ((x.rem :: x.emitted).map TreeFrag.verts) = cVerts x.child) :
    listUnion (items.map fun x ↦ x.rem.verts) ∪
        listUnion ((items.map (·.emitted)).flatten.map TreeFrag.verts) =
      listUnion (items.map fun x ↦ cVerts x.child) := by
  rw [← listUnion_map_listUnion (items.map (·.emitted)) TreeFrag.verts]
  simp only [List.map_map, Function.comp_def]
  induction items with | nil => simp [listUnion_nil] | cons x _ ih =>
    simp only [List.map_cons, listUnion_cons]
    have h1 := hsub x (by simp); simp only [List.map_cons, listUnion_cons] at h1
    rw [← h1, ← ih fun z hz ↦ hsub z (by simp [hz])]; ac_rfl

private lemma pairwise_disjoint_child_emitted {V : Type*} [DecidableEq V]
    (items : List (ChildItem V)) (cVerts : V → Finset V)
    (hsub : ∀ x ∈ items, ((x.rem :: x.emitted).map TreeFrag.verts).Pairwise Disjoint ∧
      listUnion ((x.rem :: x.emitted).map TreeFrag.verts) = cVerts x.child)
    (hCdisj : (items.map fun x ↦ cVerts x.child).Pairwise Disjoint) :
    ((items.map (·.emitted)).flatten.map TreeFrag.verts).Pairwise Disjoint := by
  have hfl : (items.map fun x ↦ x.emitted.map TreeFrag.verts).flatten.Pairwise Disjoint := by
    refine pairwise_disjoint_flatten (fun l hl ↦ ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
      exact (List.pairwise_cons.mp (by simpa using (hsub x hx).1)).2
    · induction items with | nil => simp | cons x xs ih =>
        rw [List.map_cons, List.pairwise_cons] at hCdisj ⊢
        refine ⟨fun l hl ↦ ?_, ih (fun z hz ↦ hsub z (by simp [hz])) hCdisj.2⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
        have hsub_em : ∀ z ∈ x :: xs, listUnion (z.emitted.map TreeFrag.verts) ⊆ cVerts z.child :=
          fun z hz a ha ↦ by
            rw [← (hsub z hz).2, mem_listUnion]
            obtain ⟨s, hs, has⟩ := mem_listUnion.mp ha; exact ⟨s, by simp [hs], has⟩
        exact (hCdisj.1 _ (List.mem_map.mpr ⟨y, hy, rfl⟩)).mono
          (hsub_em x (by simp)) (hsub_em y (by simp [hy]))
  simpa only [List.map_flatten, List.map_map, Function.comp_def] using hfl

private lemma child_disj_mem {V : Type*} (items : List (ChildItem V))
    (cVerts : V → Finset V) (hCdisj : (items.map fun x ↦ cVerts x.child).Pairwise Disjoint)
    {x y : ChildItem V} (hx : x ∈ items) (hy : y ∈ items) {a : V}
    (ha_x : a ∈ cVerts x.child) (ha_y : a ∈ cVerts y.child) : x = y := by
  induction items with | nil => simp at hx | cons z _ ih =>
    rw [List.map_cons, List.pairwise_cons] at hCdisj
    rcases List.mem_cons.mp hx with rfl | hxz <;> rcases List.mem_cons.mp hy with rfl | hyz
    · rfl
    · exact absurd ha_y (Finset.disjoint_left.mp
        (hCdisj.1 _ (List.mem_map.mpr ⟨y, hyz, rfl⟩)) ha_x)
    · exact absurd ha_x (Finset.disjoint_left.mp
        (hCdisj.1 _ (List.mem_map.mpr ⟨x, hxz, rfl⟩)) ha_y)
    · exact ih hCdisj.2 hxz hyz

private lemma combine_verts_props {V : Type*} [DecidableEq V]
    (v : V) (items : List (ChildItem V)) (cVerts : V → Finset V) (M : List (TreeFrag V))
    (hsub : ∀ x ∈ items, ((x.rem :: x.emitted).map TreeFrag.verts).Pairwise Disjoint ∧
      listUnion ((x.rem :: x.emitted).map TreeFrag.verts) = cVerts x.child)
    (hvnot : ∀ x ∈ items, v ∉ cVerts x.child)
    (hCdisj : (items.map fun x ↦ cVerts x.child).Pairwise Disjoint)
    (hMdisj : (M.map TreeFrag.verts).Pairwise Disjoint)
    (hMeq : listUnion (M.map TreeFrag.verts) =
      insert v (listUnion (items.map fun x ↦ x.rem.verts))) :
    listUnion ((M ++ (items.map (·.emitted)).flatten).map TreeFrag.verts) =
        insert v (listUnion (items.map fun x ↦ cVerts x.child)) ∧
      ((M ++ (items.map (·.emitted)).flatten).map TreeFrag.verts).Pairwise Disjoint := by
  refine ⟨by rw [List.map_append, listUnion_append, hMeq, Finset.insert_union,
    listUnion_child_verts_eq items cVerts fun x hx ↦ (hsub x hx).2], ?_⟩
  rw [List.map_append, List.pairwise_append]
  refine ⟨hMdisj, pairwise_disjoint_child_emitted items cVerts hsub hCdisj, fun s hs t ht ↦ ?_⟩
  rw [Finset.disjoint_left]; intro a has hat
  have haM : a ∈ insert v (listUnion (items.map fun x ↦ x.rem.verts)) := by
    rw [← hMeq, mem_listUnion]; exact ⟨s, hs, has⟩
  obtain ⟨U, hU, rfl⟩ := List.mem_map.mp ht
  obtain ⟨L, hL, hUL⟩ := List.mem_flatten.mp hU; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hL
  have ha_cx : a ∈ cVerts x.child := by
    rw [← (hsub x hx).2, mem_listUnion]
    exact ⟨U.verts, List.mem_map.mpr ⟨U, by simp [hUL], rfl⟩, hat⟩
  rcases Finset.mem_insert.mp haM with rfl | haR
  · exact hvnot x hx ha_cx
  · obtain ⟨S, hS, haS⟩ := mem_listUnion.mp haR; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hS
    have ha_cy : a ∈ cVerts y.child := by
      rw [← (hsub y hy).2, mem_listUnion]; exact ⟨y.rem.verts, by simp, haS⟩
    obtain rfl := child_disj_mem items cVerts hCdisj hx hy ha_cx ha_cy
    have hp := (hsub x hx).1; rw [List.map_cons, List.pairwise_cons] at hp
    exact Finset.disjoint_left.mp (disjoint_listUnion_right hp.1) haS
      (mem_listUnion.mpr ⟨U.verts, List.mem_map.mpr ⟨U, hUL, rfl⟩, hat⟩)

private noncomputable def splitStep {V : Type*} [DecidableEq V] (I : TreeCoverInstance V)
    (v : V) (items : List (ChildItem V)) : List (TreeFrag V) × TreeFrag V := by
  classical
  let heavy := items.filter fun x ↦ 1 < x.wc; let light := items.filter fun x ↦ ¬ (1 < x.wc)
  let pr := absorbPrefix (I.b v) (sortByWf light); let R' := mkAbsorbFrag v pr.1
  let base := heavy.map (·.rem) ++ (items.map (·.emitted)).flatten
  match pr.2 with
  | [] => exact (base, R')
  | a :: as => match (a :: as).reverse with
    | [] => exact (base, R')
    | y :: ys =>
      let nf := nextFitAux I [y] ys; let U_mlast := mkStarFragOfList v nf.2
      let starBins := nf.1.map (mkStarFragOfList v)
      if (1 / 2 : ℝ) < (nf.2.map (·.wf)).sum then exact (U_mlast :: (starBins ++ base), R')
      else exact (R' :: (starBins ++ base), U_mlast)

private lemma filter_perm_partition {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p ++ l.filter (fun x ↦ !p x)).Perm l := by
  induction l with | nil => simp | cons x _ ih =>
    cases h : p x <;> simp only [List.filter_cons, h, Bool.not_true, Bool.not_false,
      ↓reduceIte, Bool.false_eq_true]
    · exact List.perm_middle.trans (List.Perm.cons x ih)
    · exact List.Perm.cons x ih

private lemma childItems_cost_sum_le {V : Type*} (I : TreeCoverInstance V) (v : V)
    (L : List (ChildItem V)) (cCost : V → ℝ)
    (hitem : ∀ x ∈ L, (x.emitted.map fun U ↦ ∑ e ∈ U.edges, I.c e).sum +
        (∑ e ∈ x.rem.edges, I.c e) + 2 * x.cf ≤ 2 * (cCost x.child + I.c s(v, x.child))) :
    (L.map fun x ↦ (x.emitted.map fun U ↦ ∑ e ∈ U.edges, I.c e).sum).sum +
        (L.map fun z ↦ ∑ e ∈ z.rem.edges, I.c e).sum + 2 * (L.map (·.cf)).sum ≤
      2 * (L.map fun x ↦ cCost x.child + I.c s(v, x.child)).sum := by
  have h1 := list_sum_map_le L
    (fun x ↦ (x.emitted.map fun U ↦ ∑ e ∈ U.edges, I.c e).sum +
      ((∑ e ∈ x.rem.edges, I.c e) + 2 * x.cf))
    (fun x ↦ 2 * (cCost x.child + I.c s(v, x.child))) fun x hx ↦ by linarith [hitem x hx]
  rw [list_sum_map_add, list_sum_map_add, list_sum_map_mul_left, list_sum_map_mul_left] at h1
  linarith

private lemma heavy_or_emitted_load_lt {V : Type*} (I : TreeCoverInstance V)
    (v : V) (items heavy P : List (ChildItem V)) (cLoad : V → ℝ)
    (hHP : (heavy ++ P).Perm items) (hP_sub : ∀ x ∈ P, x ∈ items)
    (hitem_nn : ∀ x ∈ items, 0 ≤ x.wf)
    (hitem_le : ∀ x ∈ items,
      (1 / 2 : ℝ) * (x.emitted.length : ℝ) + x.wf ≤ cLoad x.child + I.u s(v, x.child))
    (hitem_lt : ∀ x ∈ items, x.emitted ≠ [] →
      (1 / 2 : ℝ) * (x.emitted.length : ℝ) + x.wf < cLoad x.child + I.u s(v, x.child) ∧
      (1 / 2 : ℝ) * (x.emitted.length : ℝ) + 1 / 2 < cLoad x.child + I.u s(v, x.child))
    (hheavy_lt : ∀ x ∈ heavy,
      (1 / 2 : ℝ) * (x.emitted.length : ℝ) + 1 < cLoad x.child + I.u s(v, x.child))
    (hb : heavy.map (·.rem) ++ (items.map (·.emitted)).flatten ≠ []) :
    (1 / 2 : ℝ) * ((heavy.map (·.rem) ++ (items.map (·.emitted)).flatten).length : ℝ) +
        (I.b v + (P.map (·.wf)).sum) <
      I.b v + (items.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum ∧
    (1 / 2 : ℝ) * ((heavy.map (·.rem) ++ (items.map (·.emitted)).flatten).length : ℝ) + 1 / 2 <
      I.b v + (items.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum := by
  let emitted := (items.map (·.emitted)).flatten
  have hlen_b : ((heavy.map (·.rem) ++ emitted).length : ℝ) = (heavy.length : ℝ) +
      (heavy.map fun x ↦ (x.emitted.length : ℝ)).sum +
      (P.map fun x ↦ (x.emitted.length : ℝ)).sum := by
    dsimp only [emitted]
    simp only [List.length_append, List.length_map, Nat.cast_add]
    rw [length_flatten_cast items (·.emitted),
      ← (hHP.map fun x ↦ (x.emitted.length : ℝ)).sum_eq, List.map_append, List.sum_append]; ring
  have hitems_sum : (items.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum =
      (heavy.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum +
        (P.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum := by
    rw [← (hHP.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum_eq,
      List.map_append, List.sum_append]
  have hbv := I.b_nonneg v; rw [hlen_b, hitems_sum]
  by_cases hH : heavy = []
  · have hEne : emitted ≠ [] := fun h0 ↦ hb (by dsimp only [emitted] at h0; simp [hH, h0])
    obtain ⟨U, hU⟩ := List.exists_mem_of_ne_nil _ hEne
    obtain ⟨L, hL, hUL⟩ := List.mem_flatten.mp hU; obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hL
    have hx₀_P : x₀ ∈ P := (by simpa [hH] using hHP : P.Perm items).symm.subset hx₀
    have hlt1 := list_sum_map_add_lt_of_mem P (fun x ↦ (1 / 2 : ℝ) * (x.emitted.length : ℝ) + x.wf)
      (fun x ↦ cLoad x.child + I.u s(v, x.child)) 0 (fun x hx ↦ hitem_le x (hP_sub x hx))
      hx₀_P (by simpa using (hitem_lt x₀ hx₀ (List.ne_nil_of_mem hUL)).1)
    have hlt2 := list_sum_map_add_lt_of_mem P (fun x ↦ (1 / 2 : ℝ) * (x.emitted.length : ℝ))
      (fun x ↦ cLoad x.child + I.u s(v, x.child)) (1 / 2)
      (fun x hx ↦ by linarith [hitem_nn x (hP_sub x hx), hitem_le x (hP_sub x hx)])
      hx₀_P (hitem_lt x₀ hx₀ (List.ne_nil_of_mem hUL)).2
    rw [list_sum_map_add, list_sum_map_mul_left] at hlt1; rw [list_sum_map_mul_left] at hlt2
    simp only [hH, List.length_nil, Nat.cast_zero, List.map_nil, List.sum_nil, add_zero,
      zero_add] at hlt1 hlt2 ⊢; exact ⟨by linarith, by linarith⟩
  · obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil _ hH
    have hlt1 := list_sum_map_add_lt_of_mem heavy
      (fun x ↦ 1 / 2 + (1 / 2 : ℝ) * (x.emitted.length : ℝ))
      (fun x ↦ cLoad x.child + I.u s(v, x.child)) 0 (fun x hx ↦ by linarith [hheavy_lt x hx])
      hx₀ (by linarith [hheavy_lt x₀ hx₀])
    have hlt2 := list_sum_map_add_lt_of_mem heavy
      (fun x ↦ 1 / 2 + (1 / 2 : ℝ) * (x.emitted.length : ℝ))
      (fun x ↦ cLoad x.child + I.u s(v, x.child)) (1 / 2)
      (fun x hx ↦ by linarith [hheavy_lt x hx]) hx₀ (by linarith [hheavy_lt x₀ hx₀])
    rw [list_sum_map_add, list_sum_map_const, list_sum_map_mul_left] at hlt1 hlt2
    have hle1 := list_sum_map_le P (fun x ↦ (1 / 2 : ℝ) * (x.emitted.length : ℝ) + x.wf)
      (fun x ↦ cLoad x.child + I.u s(v, x.child)) fun x hx ↦ hitem_le x (hP_sub x hx)
    have hle2 := list_sum_map_le P (fun x ↦ (1 / 2 : ℝ) * (x.emitted.length : ℝ))
      (fun x ↦ cLoad x.child + I.u s(v, x.child)) fun x hx ↦ by
        linarith [hitem_nn x (hP_sub x hx), hitem_le x (hP_sub x hx)]
    rw [list_sum_map_add, list_sum_map_mul_left] at hle1; rw [list_sum_map_mul_left] at hle2
    exact ⟨by linarith, by linarith⟩

private lemma splitStep_cons_verts {V : Type*} [DecidableEq V]
    (v : V) (items heavy P : List (ChildItem V)) (bins : List (List (ChildItem V)))
    (cVerts : V → Finset V) (R' R_out extra U_mlast : TreeFrag V) (starBins : List (TreeFrag V))
    (hsub : ∀ x ∈ items, ((x.rem :: x.emitted).map TreeFrag.verts).Pairwise Disjoint ∧
      listUnion ((x.rem :: x.emitted).map TreeFrag.verts) = cVerts x.child)
    (hvnot : ∀ x ∈ items, v ∉ cVerts x.child) (hv_rem : ∀ x ∈ items, v ∉ x.rem.verts)
    (hCdisj : (items.map fun x ↦ cVerts x.child).Pairwise Disjoint)
    (hrem_disj : (items.map fun x ↦ x.rem.verts).Pairwise Disjoint)
    (hAll : (heavy ++ P ++ bins.flatten).Perm items)
    (hH_sub : ∀ x ∈ heavy, x ∈ items) (hb_sub : ∀ x ∈ bins.flatten, x ∈ items)
    (hR'_v : R'.verts = insert v (listUnion (P.map fun x ↦ x.rem.verts)))
    (hB_verts : (U_mlast :: starBins).map TreeFrag.verts =
      bins.map fun B ↦ listUnion (B.map fun z ↦ z.rem.verts))
    (hperm_pair : [R_out, extra].Perm [R', U_mlast]) :
    let F_out := extra :: (starBins ++ (heavy.map (·.rem) ++ (items.map (·.emitted)).flatten))
    listUnion ((R_out :: F_out).map TreeFrag.verts) =
      insert v (listUnion (items.map fun x ↦ cVerts x.child)) ∧
    ((R_out :: F_out).map TreeFrag.verts).Pairwise Disjoint := by
  let M₀ := R' :: U_mlast :: (starBins ++ heavy.map (·.rem))
  have hM_perm : (R_out :: extra :: (starBins ++ heavy.map (·.rem))).Perm M₀ :=
    List.Perm.append_right (starBins ++ heavy.map (·.rem)) hperm_pair
  have hM₀_eq : listUnion (M₀.map TreeFrag.verts) =
      insert v (listUnion (items.map fun x ↦ x.rem.verts)) := by
    simp only [M₀, List.map_cons, List.map_append, listUnion_cons, listUnion_append,
      List.map_map, Function.comp_def]
    rw [hR'_v, show U_mlast.verts ∪ (listUnion (starBins.map TreeFrag.verts) ∪
        listUnion (heavy.map fun x ↦ x.rem.verts)) =
        listUnion ((U_mlast :: starBins).map TreeFrag.verts) ∪
          listUnion (heavy.map fun x ↦ x.rem.verts) by simp [listUnion_cons, Finset.union_assoc],
      hB_verts, listUnion_map_listUnion]
    have h2 : insert v (listUnion (P.map fun x ↦ x.rem.verts)) ∪
        (listUnion (bins.flatten.map fun z ↦ z.rem.verts) ∪
          listUnion (heavy.map fun x ↦ x.rem.verts)) =
        insert v (listUnion ((heavy ++ P ++ bins.flatten).map fun x ↦ x.rem.verts)) := by
      simp only [List.map_append, listUnion_append, Finset.insert_union]; ac_rfl
    exact h2.trans (congrArg (insert v) (listUnion_perm (hAll.map _)))
  have hM₀_disj : (M₀.map TreeFrag.verts).Pairwise Disjoint := by
    have hp := pairwise_disjoint_perm (hAll.symm.map fun z ↦ z.rem.verts) hrem_disj
    rw [List.append_assoc, List.map_append, List.pairwise_append] at hp
    have hPB := hp.2.1; rw [List.map_append, List.map_flatten, List.pairwise_append] at hPB
    have hB_disj : ((U_mlast :: starBins).map TreeFrag.verts).Pairwise Disjoint := by
      rw [hB_verts]; simpa [List.map_map, Function.comp_def] using
        pairwise_listUnion_of_flatten hPB.2.1
    have htail_disj : (((U_mlast :: starBins) ++ heavy.map (·.rem)).map
        TreeFrag.verts).Pairwise Disjoint := by
      rw [List.map_append, List.pairwise_append]
      refine ⟨hB_disj, by simpa [List.map_map, Function.comp_def] using hp.1, fun s hs t ht ↦ ?_⟩
      rw [hB_verts] at hs; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hs
      obtain ⟨W, hW, rfl⟩ := List.mem_map.mp ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hW
      exact disjoint_listUnion_left fun a ha ↦ by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
        exact (hp.2.2 _ (List.mem_map.mpr ⟨x, hx, rfl⟩) _ (List.mem_map.mpr
          ⟨z, List.mem_append_right _ (List.mem_flatten.mpr ⟨B, hB, hz⟩), rfl⟩)).symm
    rw [show M₀ = R' :: ((U_mlast :: starBins) ++ heavy.map (·.rem)) from rfl,
      List.map_cons, List.pairwise_cons, hR'_v]
    refine ⟨fun s hs ↦ ?_, htail_disj⟩
    rw [Finset.disjoint_insert_left]; obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hs
    rcases List.mem_append.mp hU with hU | hU
    · have hmem : U.verts ∈ bins.map fun B ↦ listUnion (B.map fun z ↦ z.rem.verts) :=
        hB_verts ▸ List.mem_map.mpr ⟨U, hU, rfl⟩
      obtain ⟨B, hB, hBeq⟩ := List.mem_map.mp hmem; rw [← hBeq]
      refine ⟨fun hv ↦ ?_, disjoint_listUnion_left fun a ha ↦ ?_⟩
      · obtain ⟨S, hS, hvS⟩ := mem_listUnion.mp hv; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hS
        exact hv_rem z (hb_sub z (List.mem_flatten.mpr ⟨B, hB, hz⟩)) hvS
      · refine disjoint_listUnion_right fun b hb ↦ ?_
        obtain ⟨p, hp1, rfl⟩ := List.mem_map.mp ha; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
        exact hPB.2.2 _ (List.mem_map.mpr ⟨p, hp1, rfl⟩) _ (List.mem_flatten.mpr
          ⟨B.map (·.rem.verts), List.mem_map.mpr ⟨B, hB, rfl⟩, List.mem_map.mpr ⟨z, hz, rfl⟩⟩)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hU
      refine ⟨hv_rem x (hH_sub x hx), disjoint_listUnion_left fun a ha ↦ ?_⟩
      obtain ⟨p, hp1, rfl⟩ := List.mem_map.mp ha
      exact (hp.2.2 _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
        _ (List.mem_map.mpr ⟨p, List.mem_append_left _ hp1, rfl⟩)).symm
  simpa [List.append_assoc] using
    combine_verts_props v items cVerts (R_out :: extra :: (starBins ++ heavy.map (·.rem)))
      hsub hvnot hCdisj (pairwise_disjoint_perm (hM_perm.symm.map TreeFrag.verts) hM₀_disj)
      ((listUnion_perm (hM_perm.map TreeFrag.verts)).trans hM₀_eq)

private lemma splitStep_cons_bounds {V : Type*} (I : TreeCoverInstance V)
    (v : V) (items heavy P B_last : List (ChildItem V)) (Bs : List (List (ChildItem V)))
    (cLoad cCost : V → ℝ) (R' R_out extra U_mlast : TreeFrag V) (starBins : List (TreeFrag V))
    (hAll : (heavy ++ P ++ (B_last :: Bs).flatten).Perm items)
    (hH_sub : ∀ x ∈ heavy, x ∈ items) (hP_sub : ∀ x ∈ P, x ∈ items)
    (hitem_le : ∀ x ∈ items,
      (1 / 2 : ℝ) * (x.emitted.length : ℝ) + x.wf ≤ cLoad x.child + I.u s(v, x.child))
    (hheavy_lt : ∀ x ∈ heavy,
      (1 / 2 : ℝ) * (x.emitted.length : ℝ) + 1 < cLoad x.child + I.u s(v, x.child))
    (hitem_cost : ∀ x ∈ items,
      (x.emitted.map fun U ↦ ∑ e ∈ U.edges, I.c e).sum + (∑ e ∈ x.rem.edges, I.c e) + 2 * x.cf ≤
        2 * (cCost x.child + I.c s(v, x.child)))
    (hcf_nn : ∀ L : List (ChildItem V), (∀ x ∈ L, x ∈ items) → 0 ≤ (L.map (·.cf)).sum)
    (hR'_load : extLoad I R' = I.b v + (P.map (·.wf)).sum)
    (hR'_cost : ∑ e ∈ R'.edges, I.c e =
      (P.map fun x ↦ ∑ e ∈ x.rem.edges, I.c e).sum + (P.map (·.cf)).sum)
    (hstarBins_len : starBins.length = Bs.length)
    (hstarBins_cost : (starBins.map fun U ↦ ∑ e ∈ U.edges, I.c e).sum ≤
      (Bs.flatten.map fun z ↦ ∑ e ∈ z.rem.edges, I.c e).sum + 2 * (Bs.flatten.map (·.cf)).sum)
    (hBins_half : ∀ B ∈ Bs, (1 / 2 : ℝ) < (B.map (·.wf)).sum)
    (hUm_cost : ∑ e ∈ U_mlast.edges, I.c e ≤
      (B_last.map fun z ↦ ∑ e ∈ z.rem.edges, I.c e).sum +
        2 * (B_last.map (·.cf)).sum - 2 * U_mlast.d_c)
    (hWm_gt1 : 1 < extLoad I R' + (B_last.map (·.wf)).sum)
    (hhalf_ext : (1 / 2 : ℝ) + extLoad I R_out < extLoad I R' + (B_last.map (·.wf)).sum)
    (hcost_pair : (∑ e ∈ extra.edges, I.c e) + (∑ e ∈ R_out.edges, I.c e) + 2 * R_out.d_c ≤
      (∑ e ∈ R'.edges, I.c e) + (∑ e ∈ U_mlast.edges, I.c e) + 2 * U_mlast.d_c) :
    let F_out := extra :: (starBins ++ (heavy.map (·.rem) ++ (items.map (·.emitted)).flatten))
    (1 / 2 : ℝ) * (F_out.length : ℝ) + extLoad I R_out <
      I.b v + (items.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum ∧
    (1 / 2 : ℝ) * (F_out.length : ℝ) + 1 / 2 <
      I.b v + (items.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum ∧
    (F_out.map fun U ↦ ∑ e ∈ U.edges, I.c e).sum + (∑ e ∈ R_out.edges, I.c e) + 2 * R_out.d_c ≤
      2 * (items.map fun x ↦ cCost x.child + I.c s(v, x.child)).sum := by
  let emitted := (items.map (·.emitted)).flatten
  have hEm_cost : (emitted.map fun U ↦ ∑ e ∈ U.edges, I.c e).sum =
      (items.map fun x ↦ (x.emitted.map fun U ↦ ∑ e ∈ U.edges, I.c e).sum).sum := by
    simpa only [emitted, List.map_map, Function.comp_def] using
      sum_flatten_map_eq (items.map (·.emitted)) (fun U ↦ ∑ e ∈ U.edges, I.c e)
  have hlen_split : (1 / 2 : ℝ) *
      ((extra :: (starBins ++ (heavy.map (·.rem) ++ emitted))).length : ℝ) =
      1 / 2 + (1 / 2 : ℝ) * (Bs.length : ℝ) + (1 / 2 : ℝ) * (heavy.length : ℝ) +
        (1 / 2 : ℝ) * (emitted.length : ℝ) := by
    simp only [List.length_cons, List.length_append, List.length_map, hstarBins_len, Nat.cast_add,
      Nat.cast_one]; ring
  have hitems_sum : (items.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum =
      (heavy.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum +
        (P.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum +
        ((B_last :: Bs).map fun B ↦ (B.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum).sum := by
    rw [← (hAll.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum_eq,
      List.map_append, List.map_append, List.sum_append, List.sum_append, sum_flatten_map_eq]
  have hEm_split : (emitted.length : ℝ) = (heavy.map fun x ↦ (x.emitted.length : ℝ)).sum +
      (P.map fun x ↦ (x.emitted.length : ℝ)).sum +
      ((B_last :: Bs).map fun B ↦ (B.map fun x ↦ (x.emitted.length : ℝ)).sum).sum := by
    rw [length_flatten_cast items (·.emitted), ← (hAll.map fun x ↦ (x.emitted.length : ℝ)).sum_eq,
      List.map_append, List.map_append, List.sum_append, List.sum_append, sum_flatten_map_eq]
  have hL_le : ∀ L : List (ChildItem V), (∀ x ∈ L, x ∈ items) →
      (L.map (·.wf)).sum + (1 / 2 : ℝ) * (L.map fun x ↦ (x.emitted.length : ℝ)).sum ≤
        (L.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum := fun L hL ↦ by
    have h1 := list_sum_map_le L (fun x ↦ x.wf + (1 / 2 : ℝ) * (x.emitted.length : ℝ))
      (fun x ↦ cLoad x.child + I.u s(v, x.child)) fun x hx ↦ by linarith [hitem_le x (hL x hx)]
    rwa [list_sum_map_add, list_sum_map_mul_left] at h1
  have hbins_half : (1 / 2 : ℝ) * (Bs.length : ℝ) +
      (1 / 2 : ℝ) * (Bs.map fun B ↦ (B.map fun x ↦ (x.emitted.length : ℝ)).sum).sum ≤
      (Bs.map fun B ↦ (B.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum).sum := by
    rw [mul_comm (1 / 2 : ℝ), ← list_sum_map_const Bs (1 / 2 : ℝ),
      ← list_sum_map_mul_left, ← list_sum_map_add]
    exact list_sum_map_le Bs _ _ fun B hB ↦ by
      have hB2 := hL_le B fun x hx ↦ hAll.subset (List.mem_append_right _
        (List.mem_flatten.mpr ⟨B, by simp [hB], hx⟩))
      linarith [hBins_half B hB]
  have hmlast_le := hL_le B_last fun x hx ↦
    hAll.subset (List.mem_append_right _ (List.mem_flatten.mpr ⟨B_last, by simp, hx⟩))
  have hP_le := hL_le P hP_sub
  have hH_le : (1 / 2 : ℝ) * (heavy.length : ℝ) +
      (1 / 2 : ℝ) * (heavy.map fun x ↦ (x.emitted.length : ℝ)).sum ≤
      (heavy.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum := by
    rw [mul_comm (1 / 2 : ℝ), ← list_sum_map_const heavy (1 / 2 : ℝ),
      ← list_sum_map_mul_left, ← list_sum_map_add]
    exact list_sum_map_le heavy _ _ fun x hx ↦ by linarith [hheavy_lt x hx]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlen_split, hEm_split, hitems_sum]; simp only [List.map_cons, List.sum_cons]; linarith
  · rw [hlen_split, hEm_split, hitems_sum]; simp only [List.map_cons, List.sum_cons]; linarith
  · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def]
    rw [hEm_cost, ← (hAll.map fun x ↦ (x.emitted.map fun U ↦ ∑ e ∈ U.edges, I.c e).sum).sum_eq,
      ← (hAll.map fun x ↦ cCost x.child + I.c s(v, x.child)).sum_eq,
      List.map_append, List.map_append, List.sum_append, List.sum_append,
      List.map_append, List.map_append, List.sum_append, List.sum_append,
      List.flatten_cons, List.map_append, List.sum_append, List.map_append, List.sum_append]
    have hH_c := childItems_cost_sum_le I v heavy cCost fun x hx ↦ hitem_cost x (hH_sub x hx)
    have hP_c := childItems_cost_sum_le I v P cCost fun x hx ↦ hitem_cost x (hP_sub x hx)
    have hm_c := childItems_cost_sum_le I v B_last cCost fun z hz ↦ hitem_cost z
      (hAll.subset (List.mem_append_right _ (List.mem_flatten.mpr ⟨B_last, by simp, hz⟩)))
    have hfl_c := childItems_cost_sum_le I v Bs.flatten cCost fun z hz ↦
      hitem_cost z (hAll.subset (List.mem_append_right _ (List.mem_flatten.mpr
        (by obtain ⟨B, hB, hzB⟩ := List.mem_flatten.mp hz; exact ⟨B, by simp [hB], hzB⟩))))
    linarith [hcf_nn heavy hH_sub, hcf_nn P hP_sub]

private lemma pairwise_rem_verts_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) (items : List (ChildItem V))
    (cVerts : V → Finset V) (cLoad cCost : V → ℝ)
    (hSub : ∀ x ∈ items,
      FragInv I x.child (cVerts x.child) (cLoad x.child) (cCost x.child) x.emitted x.rem)
    (hCdisj : (items.map fun x ↦ cVerts x.child).Pairwise Disjoint) :
    (items.map fun x ↦ x.rem.verts).Pairwise Disjoint := by
  induction items with | nil => simp | cons x xs ih =>
    rw [List.map_cons, List.pairwise_cons] at hCdisj ⊢
    refine ⟨fun s hs ↦ ?_, ih (fun z hz ↦ hSub z (by simp [hz])) hCdisj.2⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
    have hsub_r : ∀ z ∈ x :: xs, z.rem.verts ⊆ cVerts z.child := fun z hz a ha ↦ by
      rw [← (hSub z hz).verts_eq, mem_listUnion]; exact ⟨z.rem.verts, by simp, ha⟩
    exact (hCdisj.1 _ (List.mem_map.mpr ⟨y, hy, rfl⟩)).mono
      (hsub_r x (by simp)) (hsub_r y (by simp [hy]))

private lemma splitStep_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) (v : V) (items : List (ChildItem V))
    (cVerts : V → Finset V) (cLoad cCost : V → ℝ)
    (hSub : ∀ x ∈ items,
      FragInv I x.child (cVerts x.child) (cLoad x.child) (cCost x.child) x.emitted x.rem)
    (hwc : ∀ x ∈ items, x.wc = extLoad I x.rem + I.u s(v, x.child))
    (hitem : ∀ x ∈ items, ItemWF I v x)
    (hvnot : ∀ x ∈ items, v ∉ cVerts x.child)
    (hCdisj : (items.map fun x ↦ cVerts x.child).Pairwise Disjoint) :
    let res := splitStep I v items
    FragInv I v (insert v (listUnion (items.map fun x ↦ cVerts x.child)))
      (I.b v + (items.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum)
      ((items.map fun x ↦ cCost x.child + I.c s(v, x.child)).sum) res.1 res.2 := by
  classical
  let p : ChildItem V → Bool := fun x ↦ decide (1 < x.wc)
  let heavy := items.filter fun x ↦ 1 < x.wc; let light := items.filter fun x ↦ ¬ (1 < x.wc)
  have hHLperm : (heavy ++ light).Perm items := by
    have h2 : light = items.filter fun x ↦ !p x := by simp only [light, p, decide_not]
    rw [show heavy = items.filter p from rfl, h2]; exact filter_perm_partition p items
  let pr := absorbPrefix (I.b v) (sortByWf light); let R' := mkAbsorbFrag v pr.1
  let emitted := (items.map (·.emitted)).flatten; let base := heavy.map (·.rem) ++ emitted
  have hPrPerm : (pr.1 ++ pr.2).Perm light :=
    (congrArg (fun l ↦ l.Perm light) (absorbPrefix_append (I.b v) (sortByWf light))).mpr
      (sortByWf_perm light)
  have hP_sub : ∀ x ∈ pr.1, x ∈ items := fun x hx ↦
    hHLperm.subset (List.mem_append_right _ (hPrPerm.subset (List.mem_append_left _ hx)))
  have hRem_sub : ∀ x ∈ pr.2, x ∈ items := fun x hx ↦
    hHLperm.subset (List.mem_append_right _ (hPrPerm.subset (List.mem_append_right _ hx)))
  have hH_sub : ∀ x ∈ heavy, x ∈ items := fun x hx ↦ hHLperm.subset (List.mem_append_left _ hx)
  have hsub_verts : ∀ x ∈ items, ((x.rem :: x.emitted).map TreeFrag.verts).Pairwise Disjoint ∧
      listUnion ((x.rem :: x.emitted).map TreeFrag.verts) = cVerts x.child :=
    fun x hx ↦ ⟨(hSub x hx).verts_disj, (hSub x hx).verts_eq⟩
  have hrem_disj := pairwise_rem_verts_disjoint I items cVerts cLoad cCost hSub hCdisj
  have hv_rem : ∀ x ∈ items, v ∉ x.rem.verts := fun x hx hv ↦
    hvnot x hx (by rw [← (hSub x hx).verts_eq, mem_listUnion]; exact ⟨x.rem.verts, by simp, hv⟩)
  have hwf_le_wc : ∀ x ∈ items, x.wf ≤ x.wc := fun x hx ↦ by
    have := I.u_metric.tri v x.child x.rem.portal
    rw [(hitem x hx).2.2, (hitem x hx).1, hwc x hx, extLoad]; linarith [(hSub x hx).du_bound]
  have hitem_nn : ∀ x ∈ items, 0 ≤ x.uf ∧ 0 ≤ x.cf ∧ 0 ≤ x.wf := fun x hx ↦ by
    have h0 := ValidFrag.treeLoad_nonneg I (U := x.rem)
    have h1 : 0 ≤ x.uf := (hitem x hx).1 ▸ I.u_nonneg _
    have h2 : 0 ≤ x.cf := (hitem x hx).2.1 ▸ I.c_nonneg _
    exact ⟨h1, h2, by rw [(hitem x hx).2.2]; linarith⟩
  have hitem_load_le : ∀ x ∈ items,
      (1 / 2 : ℝ) * (x.emitted.length : ℝ) + x.wf ≤ cLoad x.child + I.u s(v, x.child) :=
    fun x hx ↦ by
      have hinv := hSub x hx
      by_cases hem : x.emitted = []
      · simp only [hem, List.length_nil, Nat.cast_zero, mul_zero, zero_add]
        linarith [hinv.load_empty hem, hwf_le_wc x hx, hwc x hx]
      · linarith [hinv.load_nonempty_ext hem, hwf_le_wc x hx, hwc x hx]
  have hitem_load_lt : ∀ x ∈ items, x.emitted ≠ [] →
      (1 / 2 : ℝ) * (x.emitted.length : ℝ) + x.wf < cLoad x.child + I.u s(v, x.child) ∧
      (1 / 2 : ℝ) * (x.emitted.length : ℝ) + 1 / 2 < cLoad x.child + I.u s(v, x.child) :=
    fun x hx hem ↦ ⟨by linarith [(hSub x hx).load_nonempty_ext hem, hwf_le_wc x hx, hwc x hx],
      by linarith [(hSub x hx).load_nonempty_half hem, I.u_nonneg s(v, x.child)]⟩
  have hheavy_lt : ∀ x ∈ heavy,
      (1 / 2 : ℝ) * (x.emitted.length : ℝ) + 1 < cLoad x.child + I.u s(v, x.child) :=
    fun x hx ↦ by
      have hxm := hH_sub x hx; have h1 : 1 < x.wc := of_decide_eq_true (List.mem_filter.mp hx).2
      have hinv := hSub x hxm
      by_cases hem : x.emitted = []
      · simp only [hem, List.length_nil, Nat.cast_zero, mul_zero, zero_add]
        linarith [hinv.load_empty hem, hwc x hxm]
      · linarith [hinv.load_nonempty_ext hem, hwc x hxm]
  have hitem_cost : ∀ x ∈ items,
      (x.emitted.map fun U ↦ ∑ e ∈ U.edges, I.c e).sum +
          (∑ e ∈ x.rem.edges, I.c e) + 2 * x.cf ≤
        2 * (cCost x.child + I.c s(v, x.child)) := fun x hx ↦ by
    have hinv := hSub x hx; have := I.c_metric.tri v x.child x.rem.portal
    rw [(hitem x hx).2.1]; linarith [hinv.cost_bound, hinv.dc_bound]
  have hR'_props : ValidFrag R' ∧ extLoad I R' = I.b v + (pr.1.map (·.wf)).sum ∧
      extLoad I R' ≤ 1 ∧ ∑ e ∈ R'.edges, I.c e =
        (pr.1.map fun x ↦ ∑ e ∈ x.rem.edges, I.c e).sum + (pr.1.map (·.cf)).sum := by
    have hPR_disj : (pr.1.map fun x ↦ x.rem.verts).Pairwise Disjoint := by
      have hsub : (pr.1 ++ pr.2 ++ heavy).Perm items :=
        ((List.Perm.append_right heavy hPrPerm).trans List.perm_append_comm).trans hHLperm
      have h1 := pairwise_disjoint_perm (hsub.symm.map fun x ↦ x.rem.verts) hrem_disj
      simp only [List.map_append, List.pairwise_append] at h1; exact h1.1.1
    have hmk := mkAbsorbFrag_props I v pr.1 (fun x hx ↦ (hSub x (hP_sub x hx)).valid_R)
      (fun x hx ↦ hv_rem x (hP_sub x hx)) hPR_disj (fun x hx ↦ hitem x (hP_sub x hx))
    have hsum_le := absorbPrefix_sum_le (I.b v) (sortByWf light) (I.b_le_one v)
    have hdu0 : R'.d_u = 0 := rfl
    refine ⟨hmk.1, ?_, ?_, hmk.2.2⟩
    · dsimp only [R', extLoad]; rw [hdu0, add_zero, hmk.2.1]
    · dsimp only [R', extLoad]; rw [hdu0, add_zero, hmk.2.1]; exact hsum_le
  have hbase : ∀ U ∈ base, ValidFrag U ∧ treeLoad I U.verts U.edges ≤ 1 := fun U hU ↦ by
    simp only [base, List.mem_append, List.mem_map] at hU
    rcases hU with ⟨x, hx, rfl⟩ | hU
    · have hinv := hSub x (hH_sub x hx)
      have hcap : treeLoad I x.rem.verts x.rem.edges + x.rem.d_u ≤ 1 := hinv.cap_R
      exact ⟨hinv.valid_R, by
        linarith [hcap, (I.u_nonneg s(x.child, x.rem.portal)).trans hinv.du_bound]⟩
    · obtain ⟨L, hL, hUL⟩ := List.mem_flatten.mp hU; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hL
      exact ⟨(hSub x hx).valid_F U hUL, (hSub x hx).cap_F U hUL⟩
  have hEmitted_cost : (emitted.map fun U ↦ ∑ e ∈ U.edges, I.c e).sum =
      (items.map fun x ↦ (x.emitted.map fun U ↦ ∑ e ∈ U.edges, I.c e).sum).sum := by
    simpa only [emitted, List.map_map, Function.comp_def] using
      sum_flatten_map_eq (items.map (·.emitted)) (fun U ↦ ∑ e ∈ U.edges, I.c e)
  have hcf_nn : ∀ L : List (ChildItem V), (∀ x ∈ L, x ∈ items) → 0 ≤ (L.map (·.cf)).sum :=
    fun L hL ↦ List.sum_nonneg fun r hr ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr; exact (hitem_nn x (hL x hx)).2.1
  dsimp [splitStep]; change let heavy' := items.filter fun x ↦ 1 < x.wc; _
  cases hpr2 : pr.2 with
  | nil =>
    dsimp only
    have hHP : (heavy ++ pr.1).Perm items :=
      (List.Perm.append_left heavy (by simpa [hpr2] using hPrPerm)).trans hHLperm
    have hV_verts : listUnion ((R' :: base).map TreeFrag.verts) =
        insert v (listUnion (items.map fun x ↦ cVerts x.child)) ∧
        ((R' :: base).map TreeFrag.verts).Pairwise Disjoint := by
      let M := R' :: heavy.map (·.rem)
      have hM_eq : listUnion (M.map TreeFrag.verts) =
          insert v (listUnion (items.map fun x ↦ x.rem.verts)) := by
        simp only [M, R', List.map_cons, listUnion_cons, List.map_map, Function.comp_def,
          mkAbsorbFrag_verts_eq v pr.1, Finset.insert_union]
        rw [Finset.union_comm (listUnion (pr.1.map _)), ← listUnion_append, ← List.map_append]
        exact congrArg (insert v) (listUnion_perm ((hHP.map _)))
      have hM_disj : (M.map TreeFrag.verts).Pairwise Disjoint := by
        have hp := pairwise_disjoint_perm (hHP.symm.map fun x ↦ x.rem.verts) hrem_disj
        rw [List.map_append, List.pairwise_append] at hp
        rw [List.map_cons, List.pairwise_cons, mkAbsorbFrag_verts_eq v pr.1]
        refine ⟨fun s hs ↦ ?_, by simpa [List.map_map, Function.comp_def] using hp.1⟩
        obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hs; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hU
        rw [Finset.disjoint_insert_left]
        refine ⟨hv_rem x (hH_sub x hx), disjoint_listUnion_left fun t ht ↦ ?_⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
        exact (hp.2.2 _ (List.mem_map.mpr ⟨x, hx, rfl⟩) _ (List.mem_map.mpr ⟨y, hy, rfl⟩)).symm
      simpa [M, base, emitted, List.cons_append] using
        combine_verts_props v items cVerts M hsub_verts hvnot hCdisj hM_disj hM_eq
    have hload0 : base = [] →
        extLoad I R' ≤ I.b v + (items.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum := by
      intro hb0
      have hH0 : heavy = [] := List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp hb0).1
      have hE0 : emitted = [] := (List.append_eq_nil_iff.mp hb0).2
      rw [hR'_props.2.1, ← ((by simpa [hH0] using hHP : pr.1.Perm items).map
        fun x ↦ cLoad x.child + I.u s(v, x.child)).sum_eq]
      have hle := list_sum_map_le pr.1 (·.wf) (fun x ↦ cLoad x.child + I.u s(v, x.child))
        fun x hx ↦ by
          have hem0 : x.emitted = [] := by
            by_contra hne; obtain ⟨U, hU⟩ := List.exists_mem_of_ne_nil _ hne
            have : U ∈ emitted := List.mem_flatten.mpr
              ⟨x.emitted, List.mem_map.mpr ⟨x, hP_sub x hx, rfl⟩, hU⟩
            rw [hE0] at this; simp at this
          simpa [hem0] using hitem_load_le x (hP_sub x hx)
      linarith
    have hload12 := fun hb ↦ heavy_or_emitted_load_lt I v items heavy pr.1 cLoad hHP hP_sub
      (fun x hx ↦ (hitem_nn x hx).2.2) hitem_load_le hitem_load_lt hheavy_lt hb
    have hcost : (base.map fun U ↦ ∑ e ∈ U.edges, I.c e).sum +
          (∑ e ∈ R'.edges, I.c e) + 2 * R'.d_c ≤
        2 * (items.map fun x ↦ cCost x.child + I.c s(v, x.child)).sum := by
      have hdc0 : R'.d_c = 0 := rfl; rw [hdc0, mul_zero, add_zero, hR'_props.2.2.2]
      simp only [base, List.map_append, List.sum_append, List.map_map, Function.comp_def]
      rw [hEmitted_cost,
        ← (hHP.map fun x ↦ (x.emitted.map fun U ↦ ∑ e ∈ U.edges, I.c e).sum).sum_eq,
        ← (hHP.map fun x ↦ cCost x.child + I.c s(v, x.child)).sum_eq,
        List.map_append, List.sum_append, List.map_append, List.sum_append]
      have hH_c := childItems_cost_sum_le I v heavy cCost fun x hx ↦ hitem_cost x (hH_sub x hx)
      have hP_c := childItems_cost_sum_le I v pr.1 cCost fun x hx ↦ hitem_cost x (hP_sub x hx)
      linarith [hcf_nn heavy hH_sub, hcf_nn pr.1 hP_sub]
    exact ⟨hR'_props.1, fun U hU ↦ (hbase U hU).1, hV_verts.1, hV_verts.2,
      by simp [mkAbsorbFrag_portal, mkAbsorbFrag_d_u, I.u_metric.diag_zero],
      by simp [mkAbsorbFrag_portal, mkAbsorbFrag_d_c, I.c_metric.diag_zero],
      fun U hU ↦ (hbase U hU).2, hR'_props.2.2.1, hload0,
      fun hb ↦ hR'_props.2.1 ▸ (hload12 hb).1, fun hb ↦ (hload12 hb).2, hcost⟩
  | cons a as =>
    dsimp only; cases hrev : (a :: as).reverse with
    | nil => exfalso; have := congrArg List.length hrev; simp at this
    | cons y ys =>
      dsimp only; let nf := nextFitAux I [y] ys
      let U_mlast := mkStarFragOfList v nf.2; let starBins := nf.1.map (mkStarFragOfList v)
      let Wm := (nf.2.map (·.wf)).sum
      have hrev_perm : (y :: ys).Perm (a :: as) := hrev ▸ List.reverse_perm (a :: as)
      have hpr_sort : (pr.1 ++ a :: as).Pairwise fun b c ↦ b.wf ≤ c.wf := by
        have happ := absorbPrefix_append (I.b v) (sortByWf light)
        change pr.1 ++ pr.2 = sortByWf light at happ; rw [hpr2] at happ
        simpa [happ] using sortByWf_pairwise light
      have hdesc : (y :: ys).Pairwise fun b c ↦ c.wf ≤ b.wf := by
        rw [← hrev, List.pairwise_reverse]; exact (List.pairwise_append.mp hpr_sort).2.1
      have hsub_yys : ∀ z ∈ [y] ++ ys, z ∈ items := fun z hz ↦
        hRem_sub z (hpr2 ▸ hrev_perm.subset hz)
      have hlt1 : ∀ z ∈ [y] ++ ys, z.wf ≤ 1 := fun z hz ↦ by
        have h1 : z ∈ light := hPrPerm.subset (List.mem_append_right _
          (hpr2 ▸ hrev_perm.subset hz))
        linarith [of_decide_eq_true (List.mem_filter.mp h1).2, hwf_le_wc z (hsub_yys z hz)]
      have hnf := nextFitAux_props I v [y] ys (List.cons_ne_nil y [])
        (by rw [starLoad_singleton]; linarith [(hitem_nn y (hsub_yys y (by simp))).1,
          (hitem y (hsub_yys y (by simp))).2.2, hlt1 y (by simp)])
        (fun z hz ↦ ⟨hitem z (hsub_yys z hz), hlt1 z hz⟩)
        (fun z hz u hu ↦ by simp only [List.mem_singleton] at hz; subst hz
                            exact (List.pairwise_cons.mp hdesc).1 u hu)
        (List.pairwise_cons.mp hdesc).2
      have hnf_perm : (nf.2 :: nf.1).flatten.Perm (a :: as) :=
        (nextFitAux_flatten_perm I [y] ys).trans hrev_perm
      have hAll : (heavy ++ pr.1 ++ (nf.2 :: nf.1).flatten).Perm items := by
        simpa [List.append_assoc] using (List.Perm.append_left heavy
          ((List.Perm.append_left pr.1 hnf_perm).trans (hpr2 ▸ hPrPerm))).trans hHLperm
      have hB_sub : ∀ B ∈ nf.2 :: nf.1, ∀ z ∈ B, z ∈ items := fun B hB z hz ↦
        hAll.subset (List.mem_append_right _ (List.mem_flatten.mpr ⟨B, hB, hz⟩))
      have hRem_all_disj : ((pr.1 ++ (nf.2 :: nf.1).flatten).map fun z ↦ z.rem.verts).Pairwise
          Disjoint := by
        have h1 := pairwise_disjoint_perm (hAll.symm.map fun z ↦ z.rem.verts) hrem_disj
        rw [List.append_assoc, List.map_append, List.pairwise_append] at h1; exact h1.2.1
      have hB_props : ∀ B ∈ nf.2 :: nf.1, B ≠ [] →
          let U := mkStarFragOfList v B
          ValidFrag U ∧ I.u s(v, U.portal) = U.d_u ∧ I.c s(v, U.portal) = U.d_c ∧
            (∀ z ∈ B, U.d_u ≤ z.uf ∧ U.d_c ≤ z.cf) ∧ treeLoad I U.verts U.edges ≤ starLoad I B ∧
            extLoad I U ≤ (B.map (·.wf)).sum + ((B.length - 1 : ℕ) : ℝ) * U.d_u ∧
            ∑ e ∈ U.edges, I.c e ≤
              (B.map fun z ↦ (∑ e ∈ z.rem.edges, I.c e) + 2 * z.cf).sum - 2 * U.d_c := by
        intro B hB hBne
        have hB_disj : (B.map fun z ↦ z.rem.verts).Pairwise Disjoint := by
          have h1 := hRem_all_disj
          rw [List.map_append, List.map_flatten, List.pairwise_append] at h1
          exact pairwise_of_mem_flatten h1.2.1 (List.mem_map.mpr ⟨B, hB, rfl⟩)
        cases B with | nil => exact absurd rfl hBne | cons b bs =>
          have hp := mkStarFrag_props I v b bs (fun z hz ↦ (hSub z (hB_sub _ hB z hz)).valid_R)
            hB_disj (fun z hz ↦ hitem z (hB_sub _ hB z hz))
          dsimp [mkStarFragOfList]
          exact ⟨hp.1, hp.2.1.symm, hp.2.2.1.symm, hp.2.2.2.1, hp.2.2.2.2.1,
            by simpa [extLoad] using hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
      have hUm := hB_props nf.2 (by simp) hnf.1
      have hBins : ∀ B ∈ nf.1, ValidFrag (mkStarFragOfList v B) ∧
          treeLoad I (mkStarFragOfList v B).verts (mkStarFragOfList v B).edges ≤ 1 ∧
          (1 / 2 : ℝ) < (B.map (·.wf)).sum ∧ ∑ e ∈ (mkStarFragOfList v B).edges, I.c e ≤
            (B.map fun z ↦ (∑ e ∈ z.rem.edges, I.c e) + 2 * z.cf).sum := fun B hB ↦ by
        have hnb := hnf.2.2 B hB; have hp := hB_props B (by simp [hB]) hnb.1
        have hdc_nn : 0 ≤ (mkStarFragOfList v B).d_c := hp.2.2.1 ▸ I.c_nonneg _
        exact ⟨hp.1, hp.2.2.2.2.1.trans hnb.2.1, hnb.2.2, by linarith [hp.2.2.2.2.2.2]⟩
      have hRem_gt_mlast : ∀ z ∈ nf.2, 1 < extLoad I R' + z.wf := fun z hz ↦ by
        have hgt := absorbPrefix_rem_gt (I.b v) (sortByWf light) (sortByWf_pairwise light) z
          (hpr2 ▸ hnf_perm.subset (List.mem_flatten.mpr ⟨nf.2, by simp, hz⟩))
        linarith [hR'_props.2.1]
      have hWm_gt1 : 1 < extLoad I R' + Wm := by
        obtain ⟨z₀, hz₀⟩ := List.exists_mem_of_ne_nil _ hnf.1
        have hle := mem_le_sum_map nf.2 (·.wf)
          (fun w hw ↦ (hitem_nn w (hB_sub nf.2 (by simp) w hw)).2.2) hz₀
        linarith [hRem_gt_mlast z₀ hz₀]
      have hpost : ∀ (R_out extra : TreeFrag V), [R_out, extra].Perm [R', U_mlast] →
          ValidFrag R_out → ValidFrag extra → I.u s(v, R_out.portal) ≤ R_out.d_u →
          I.c s(v, R_out.portal) ≤ R_out.d_c → treeLoad I extra.verts extra.edges ≤ 1 →
          extLoad I R_out ≤ 1 → (1 / 2 : ℝ) + extLoad I R_out < extLoad I R' + Wm →
          (∑ e ∈ extra.edges, I.c e) + (∑ e ∈ R_out.edges, I.c e) + 2 * R_out.d_c ≤
            (∑ e ∈ R'.edges, I.c e) + (∑ e ∈ U_mlast.edges, I.c e) + 2 * U_mlast.d_c →
          FragInv I v (insert v (listUnion (items.map fun x ↦ cVerts x.child)))
            (I.b v + (items.map fun x ↦ cLoad x.child + I.u s(v, x.child)).sum)
            ((items.map fun x ↦ cCost x.child + I.c s(v, x.child)).sum)
            (extra :: (starBins ++ base)) R_out := by
        intro R_out extra hperm_pair hVR hVex hdu hdc hcap_ex hcap_R hhalf_ext hcost_pair
        have hB_verts : (U_mlast :: starBins).map TreeFrag.verts =
            (nf.2 :: nf.1).map fun B ↦ listUnion (B.map fun z ↦ z.rem.verts) := by
          simp only [U_mlast, starBins, List.map_cons, List.map_map, Function.comp_def]
          exact congrArg₂ List.cons (mkStarFragOfList_verts_eq v hnf.1)
            (List.map_congr_left fun B hB ↦ mkStarFragOfList_verts_eq v (hnf.2.2 B hB).1)
        have hM_verts := splitStep_cons_verts v items heavy pr.1 (nf.2 :: nf.1) cVerts
          R' R_out extra U_mlast starBins hsub_verts hvnot hv_rem hCdisj hrem_disj hAll hH_sub
          (fun x hx ↦ hAll.subset (List.mem_append_right _ hx)) (mkAbsorbFrag_verts_eq v pr.1)
          hB_verts hperm_pair
        have hbins_cost : (starBins.map fun U ↦ ∑ e ∈ U.edges, I.c e).sum ≤
            (nf.1.flatten.map fun z ↦ ∑ e ∈ z.rem.edges, I.c e).sum +
              2 * (nf.1.flatten.map (·.cf)).sum := by
          have h1 := list_sum_map_le nf.1 (fun x ↦ ∑ e ∈ (mkStarFragOfList v x).edges, I.c e)
            (fun B ↦ (B.map fun z ↦ (∑ e ∈ z.rem.edges, I.c e) + 2 * z.cf).sum)
            fun B hB ↦ (hBins B hB).2.2.2
          rw [← sum_flatten_map_eq, list_sum_map_add, list_sum_map_mul_left] at h1
          simpa [starBins, List.map_map, Function.comp_def] using h1
        have hUm_cost : ∑ e ∈ U_mlast.edges, I.c e ≤
            (nf.2.map fun z ↦ ∑ e ∈ z.rem.edges, I.c e).sum +
              2 * (nf.2.map (·.cf)).sum - 2 * U_mlast.d_c := by
          have h := hUm.2.2.2.2.2.2; rwa [list_sum_map_add, list_sum_map_mul_left] at h
        have hB := splitStep_cons_bounds I v items heavy pr.1 nf.2 nf.1 cLoad cCost
          R' R_out extra U_mlast starBins hAll hH_sub hP_sub hitem_load_le hheavy_lt hitem_cost
          hcf_nn hR'_props.2.1 hR'_props.2.2.2 (List.length_map _) hbins_cost
          (fun B hB ↦ (hBins B hB).2.2.1) hUm_cost hWm_gt1 hhalf_ext hcost_pair
        refine ⟨hVR, fun U hU ↦ ?_, hM_verts.1, hM_verts.2, hdu, hdc, fun U hU ↦ ?_,
          hcap_R, fun h ↦ by simp at h, fun _ ↦ hB.1, fun _ ↦ hB.2.1, hB.2.2⟩
        · rcases List.mem_cons.mp hU with rfl | hU; · exact hVex
          rcases List.mem_append.mp hU with hU | hU
          · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hU; exact (hBins B hB).1
          · exact (hbase U hU).1
        · rcases List.mem_cons.mp hU with rfl | hU; · exact hcap_ex
          rcases List.mem_append.mp hU with hU | hU
          · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hU; exact (hBins B hB).2.1
          · exact (hbase U hU).2
      split_ifs with hwm
      · refine hpost R' U_mlast (List.Perm.refl _) hR'_props.1 hUm.1
          (by simp [R', mkAbsorbFrag_portal, mkAbsorbFrag_d_u, I.u_metric.diag_zero])
          (by simp [R', mkAbsorbFrag_portal, mkAbsorbFrag_d_c, I.c_metric.diag_zero])
          (hUm.2.2.2.2.1.trans hnf.2.1) hR'_props.2.2.1 (by linarith) ?_
        have hdc_nn : 0 ≤ U_mlast.d_c := hUm.2.2.1 ▸ I.c_nonneg _
        have hdc0 : R'.d_c = 0 := rfl; rw [hdc0]; linarith
      · push Not at hwm
        have hlen_pos : 0 < (nf.2.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hnf.1)
        have hdu_nn : 0 ≤ U_mlast.d_u := hUm.2.1 ▸ I.u_nonneg _
        have hmul_du : (nf.2.length : ℝ) * U_mlast.d_u ≤ Wm := by
          have h1 := list_sum_map_le nf.2 (fun _ ↦ U_mlast.d_u) (·.wf) fun z hz ↦ by
            have hz_it := hB_sub nf.2 (by simp) z hz
            linarith [(hUm.2.2.2.1 z hz).1, ValidFrag.treeLoad_nonneg I (U := z.rem),
              (hitem z hz_it).2.2]
          simpa [list_sum_map_const, Wm] using h1
        have hmul_gt : (nf.2.length : ℝ) < (nf.2.length : ℝ) * extLoad I R' + Wm := by
          obtain ⟨z₀, hz₀⟩ := List.exists_mem_of_ne_nil _ hnf.1
          have hlt := list_sum_map_add_lt_of_mem nf.2 (fun _ ↦ (1 : ℝ))
            (fun z ↦ extLoad I R' + z.wf) 0 (fun z hz ↦ by linarith [hRem_gt_mlast z hz])
            hz₀ (by linarith [hRem_gt_mlast z₀ hz₀])
          simpa [list_sum_map_const, list_sum_map_add, Wm] using hlt
        have hext_U := hUm.2.2.2.2.2.1
        have hlen1 : 1 ≤ nf.2.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hnf.1)
        rw [Nat.cast_sub hlen1, Nat.cast_one] at hext_U
        have hcap_U : extLoad I U_mlast ≤ 1 := by nlinarith
        have hhalf_U : (1 / 2 : ℝ) + extLoad I U_mlast < extLoad I R' + Wm := by
          have hwm' : Wm ≤ 1 / 2 := hwm
          have hk1 : 0 ≤ (nf.2.length : ℝ) - 1 := by
            linarith [show (1 : ℝ) ≤ nf.2.length by exact_mod_cast hlen1]
          have h1 : (nf.2.length : ℝ) * ((1 / 2 : ℝ) + extLoad I U_mlast) ≤
              (nf.2.length : ℝ) * ((1 / 2 : ℝ) + Wm + ((nf.2.length : ℝ) - 1) * U_mlast.d_u) :=
            mul_le_mul_of_nonneg_left (by linarith) hlen_pos.le
          have h2 : ((nf.2.length : ℝ) - 1) * ((nf.2.length : ℝ) * U_mlast.d_u) ≤
              ((nf.2.length : ℝ) - 1) * Wm := mul_le_mul_of_nonneg_left hmul_du hk1
          have h3 : (nf.2.length : ℝ) * Wm ≤ (nf.2.length : ℝ) * (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hwm' hlen_pos.le
          nlinarith
        exact hpost U_mlast R' (List.Perm.swap _ _ _) hUm.1 hR'_props.1
          (le_of_eq hUm.2.1) (le_of_eq hUm.2.2.1)
          (by simpa [extLoad, show R'.d_u = 0 from rfl] using hR'_props.2.2.1)
          hcap_U hhalf_U (by rw [add_comm (∑ e ∈ R'.edges, I.c e)])

private noncomputable def splitChildItem {V : Type*} (I : TreeCoverInstance V)
    (v c : V) (res : List (TreeFrag V) × TreeFrag V) : ChildItem V :=
  let rc := res.2
  { child := c, emitted := res.1, rem := rc, wc := extLoad I rc + I.u s(v, c),
    uf := I.u s(v, rc.portal), cf := I.c s(v, rc.portal),
    wf := treeLoad I rc.verts rc.edges + I.u s(v, rc.portal) }

private noncomputable def splitAtAux {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    (n : ℕ) → (v : V) → (sectorFinset hT r v).card ≤ n → List (TreeFrag V) × TreeFrag V
  | 0, v, hn => by
    exfalso; have := Finset.card_pos.mpr ⟨v, self_mem_sectorFinset hT r v⟩; omega
  | n + 1, v, hn => by
    classical
    exact splitStep I v ((hT.childrenFinset r v).toList.map fun c ↦
      if hc : hT.IsChild r v c then
        splitChildItem I v c (splitAtAux I hT r n c
          (by have hlt := sectorFinset_card_lt_of_isChild hT hc; omega))
      else { child := c, emitted := [], rem := singletonFrag c,
             wc := 0, uf := 0, cf := 0, wf := 0 })

private noncomputable def splitAt {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r v : V) : List (TreeFrag V) × TreeFrag V :=
  splitAtAux I hT r (Fintype.card V) v (Finset.card_le_univ _)

private lemma map_splitChildItem {V α : Type*} (I : TreeCoverInstance V)
    (P : V → Prop) [DecidablePred P] (v : V) (cs : List V) (hcs : ∀ c ∈ cs, P c)
    (res : ∀ c, P c → List (TreeFrag V) × TreeFrag V) (f : ChildItem V → α) (g : V → α)
    (hfg : ∀ c, P c → ∀ r, f (splitChildItem I v c r) = g c) :
    (cs.map fun c ↦ if hc : P c then splitChildItem I v c (res c hc) else
      { child := c, emitted := [], rem := singletonFrag c,
        wc := 0, uf := 0, cf := 0, wf := 0 }).map f = cs.map g := by
  rw [List.map_map]; refine List.map_congr_left fun c hc ↦ ?_
  simp only [Function.comp_def, hcs c hc, ↓reduceDIte]; exact hfg c (hcs c hc) _

private lemma splitAtAux_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    ∀ (n : ℕ) (v : V) (hn : (sectorFinset hT r v).card ≤ n),
      let res := splitAtAux I hT r n v hn
      FragInv I v (sectorFinset hT r v)
        (treeLoad I (sectorFinset hT r v) (inducedEdges T (sectorFinset hT r v)))
        (∑ e ∈ inducedEdges T (sectorFinset hT r v), I.c e) res.1 res.2
  | 0, v, hn => by
    exfalso; have := Finset.card_pos.mpr ⟨v, self_mem_sectorFinset hT r v⟩; omega
  | n + 1, v, hn => by
    classical
    let cs := (hT.childrenFinset r v).toList
    let res : ∀ c, hT.IsChild r v c → List (TreeFrag V) × TreeFrag V := fun c hc ↦
      splitAtAux I hT r n c (by have hlt := sectorFinset_card_lt_of_isChild hT hc; omega)
    let items := cs.map fun c ↦ if hc : hT.IsChild r v c then splitChildItem I v c (res c hc)
      else { child := c, emitted := [], rem := singletonFrag c,
             wc := 0, uf := 0, cf := 0, wf := 0 }
    have hmem_cs : ∀ c ∈ cs, hT.IsChild r v c := fun c hc ↦
      hT.mem_childrenFinset_iff.mp (Finset.mem_toList.mp hc)
    have hSub : ∀ x ∈ items, FragInv I x.child (sectorFinset hT r x.child)
        (treeLoad I (sectorFinset hT r x.child) (inducedEdges T (sectorFinset hT r x.child)))
        (∑ e ∈ inducedEdges T (sectorFinset hT r x.child), I.c e) x.emitted x.rem := by
      intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      simp only [hmem_cs c hc, ↓reduceDIte, splitChildItem]; exact splitAtAux_invariant I hT r n c _
    have h1 : items.map (fun x ↦ sectorFinset hT r x.child) = cs.map (sectorFinset hT r) :=
      map_splitChildItem I (hT.IsChild r v) v cs hmem_cs res _ _ fun _ _ _ ↦ rfl
    have hCdisj : (items.map fun x ↦ sectorFinset hT r x.child).Pairwise Disjoint := by
      rw [h1, List.pairwise_map]
      exact (Finset.nodup_toList _).imp_of_mem fun {a b} ha hb hne ↦
        sector_children_disjoint hT r v (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) hne
    have hstep := splitStep_invariant I v items (sectorFinset hT r)
      (fun c ↦ treeLoad I (sectorFinset hT r c) (inducedEdges T (sectorFinset hT r c)))
      (fun c ↦ ∑ e ∈ inducedEdges T (sectorFinset hT r c), I.c e) hSub
      (fun x hx ↦ by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        simp [hmem_cs c hc, splitChildItem])
      (fun x hx ↦ by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        simp [hmem_cs c hc, splitChildItem, ItemWF_def])
      (fun x hx hv ↦ by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        have hchild := hmem_cs c hc; simp only [hchild, ↓reduceDIte, splitChildItem] at hv
        exact hT.notMem_sector_of_isChild hchild (mem_sectorFinset_iff.mp hv))
      hCdisj
    have hverts_eq : insert v (listUnion (items.map fun x ↦ sectorFinset hT r x.child)) =
        sectorFinset hT r v := by
      rw [h1, listUnion_map_toList, ← sectorFinset_eq_insert_biUnion]
    have hload_eq : I.b v + (items.map fun x ↦
          treeLoad I (sectorFinset hT r x.child) (inducedEdges T (sectorFinset hT r x.child)) +
            I.u s(v, x.child)).sum =
        treeLoad I (sectorFinset hT r v) (inducedEdges T (sectorFinset hT r v)) := by
      dsimp only [items]
      rw [map_splitChildItem I (hT.IsChild r v) v cs hmem_cs res
        (fun x ↦ treeLoad I (sectorFinset hT r x.child)
            (inducedEdges T (sectorFinset hT r x.child)) + I.u s(v, x.child))
        (fun c ↦ treeLoad I (sectorFinset hT r c) (inducedEdges T (sectorFinset hT r c)) +
          I.u s(v, c)) (fun _ _ _ ↦ rfl), sum_map_toList, ← treeLoad_sectorFinset_eq]
    have hcost_eq : (items.map fun x ↦
          (∑ e ∈ inducedEdges T (sectorFinset hT r x.child), I.c e) + I.c s(v, x.child)).sum =
        ∑ e ∈ inducedEdges T (sectorFinset hT r v), I.c e := by
      dsimp only [items]
      rw [map_splitChildItem I (hT.IsChild r v) v cs hmem_cs res
        (fun x ↦ (∑ e ∈ inducedEdges T (sectorFinset hT r x.child), I.c e) + I.c s(v, x.child))
        (fun c ↦ (∑ e ∈ inducedEdges T (sectorFinset hT r c), I.c e) + I.c s(v, c))
        (fun _ _ _ ↦ rfl), sum_map_toList, ← edgeCost_sectorFinset_eq]
    rw [hverts_eq, hload_eq, hcost_eq] at hstep; exact hstep

private lemma splitAt_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r v : V) :
    let res := splitAt I hT r v
    FragInv I v (sectorFinset hT r v)
      (treeLoad I (sectorFinset hT r v) (inducedEdges T (sectorFinset hT r v)))
      (∑ e ∈ inducedEdges T (sectorFinset hT r v), I.c e) res.1 res.2 :=
  splitAtAux_invariant I hT r (Fintype.card V) v (Finset.card_le_univ _)

end RecursiveAlgorithm

section SplitTreeAndSubtree

private lemma walk_induce_props {V : Type*} (F : SimpleGraph V) (S : Set V)
    {a b : V} (q : F.Walk a b) (hq : ∀ z ∈ q.support, z ∈ S) :
    (q.induce S hq).length = q.length ∧
      (q.induce S hq).edges.map (Sym2.map Subtype.val) = q.edges ∧
      (q.induce S hq).support.map Subtype.val = q.support := by
  induction q with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | @cons _ _ _ _ q' ih =>
    have hq' : ∀ z ∈ q'.support, z ∈ S := fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)
    have ⟨hl, he, _⟩ := ih hq'
    exact ⟨by simp [hl], by simp [he], by simp⟩

private lemma pairwise_getElem_disjoint {V : Type*} {L : List (TreeFrag V)}
    (hD : (L.map TreeFrag.verts).Pairwise Disjoint) (i j : Fin L.length) {x : V}
    (hi : x ∈ L[i.1].verts) (hj : x ∈ L[j.1].verts) : i = j := by
  rw [List.pairwise_iff_getElem] at hD
  rcases Nat.lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · have hd := hD i.1 j.1 (by simp) (by simp) hlt
    simp only [List.getElem_map] at hd; exact absurd hj (Finset.disjoint_left.mp hd hi)
  · exact Fin.ext heq
  · have hd := hD j.1 i.1 (by simp) (by simp) hgt
    simp only [List.getElem_map] at hd; exact absurd hi (Finset.disjoint_left.mp hd hj)

private lemma fromEdgeSet_partition_props {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) (L : List (TreeFrag V)) (hV : ∀ U ∈ L, ValidFrag U)
    (hpart : listUnion (L.map TreeFrag.verts) = Finset.univ)
    (hdisj : (L.map TreeFrag.verts).Pairwise Disjoint)
    (hcap : ∀ U ∈ L, treeLoad I U.verts U.edges ≤ 1) :
    let F := SimpleGraph.fromEdgeSet (listUnion (L.map TreeFrag.edges) : Set (Sym2 V))
    IsFeasibleForest I F ∧ Nat.card F.ConnectedComponent = L.length ∧
      ∀ [DecidableRel F.Adj], F.edgeFinset = listUnion (L.map TreeFrag.edges) ∧
        ∑ e ∈ F.edgeFinset, I.c e = (L.map fun U ↦ ∑ e ∈ U.edges, I.c e).sum := by
  let E_all := listUnion (L.map TreeFrag.edges)
  let F := SimpleGraph.fromEdgeSet (E_all : Set (Sym2 V))
  have hnd : ∀ e ∈ E_all, ¬ e.IsDiag := fun e he ↦ by
    obtain ⟨S, hS, heS⟩ := mem_listUnion.mp he; obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hS
    exact ((hV U hU).2.1 e heS).1
  have hEfin : ∀ [DecidableRel F.Adj], F.edgeFinset = E_all := fun [DecidableRel F.Adj] ↦ by
    ext e; induction e using Sym2.inductionOn with | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun heq ↦ hnd _ h (Sym2.mk_isDiag_iff.mpr heq)⟩⟩
  have hedge_frag : ∀ {i : Fin L.length} {a b : V}, F.Adj a b → a ∈ L[i.1].verts →
      b ∈ L[i.1].verts ∧ s(a, b) ∈ L[i.1].edges := fun {i} {a b} hab ha ↦ by
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    obtain ⟨S, hS, heS⟩ := mem_listUnion.mp hab.1; obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hS
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hW
    have hij := pairwise_getElem_disjoint hdisj i ⟨j, hj⟩ ha
      (((hV _ hW).2.1 _ heS).2 a (by simp))
    subst hij; exact ⟨((hV _ hW).2.1 _ heS).2 b (by simp), heS⟩
  have hE_sub : ∀ {i : Fin L.length} {e : Sym2 V}, e ∈ L[i.1].edges → e ∈ E_all := fun {i} _ he ↦
    mem_listUnion.mpr ⟨L[i.1].edges, List.mem_map.mpr ⟨L[i.1], List.getElem_mem _, rfl⟩, he⟩
  have hwalk_stay : ∀ {i : Fin L.length} {a b : V} (q : F.Walk a b),
      a ∈ L[i.1].verts → ∀ z ∈ q.support, z ∈ L[i.1].verts := by
    intro i a b q; induction q with
    | nil => intro ha z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
             exact hz ▸ ha
    | @cons a b c hab _ ih =>
      intro ha z hz; simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ha
      · exact ih (hedge_frag hab ha).1 z hz
  let G_i (i : Fin L.length) :=
    (SimpleGraph.fromEdgeSet (L[i.1].edges : Set (Sym2 V))).induce (L[i.1].verts : Set V)
  have hGeq : ∀ i : Fin L.length, F.induce (L[i.1].verts : Set V) = G_i i := fun i ↦ by
    ext a b
    simp only [G_i, SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    refine ⟨fun ⟨he, hne⟩ ↦ ⟨?_, hne⟩, fun ⟨he, hne⟩ ↦ ⟨hE_sub he, hne⟩⟩
    exact (hedge_frag ((SimpleGraph.fromEdgeSet_adj ..).mpr ⟨he, hne⟩) a.2).2
  let hHomG : ∀ i : Fin L.length, G_i i →g F := fun i ↦
    ⟨Subtype.val, fun {a b} hadj ↦ by
      rw [SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj] at hadj
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨hE_sub hadj.1, fun heq ↦ hadj.2 heq⟩⟩
  have hV_ex : ∀ v : V, ∃ i : Fin L.length, v ∈ L[i.1].verts := fun v ↦ by
    have hv : v ∈ listUnion (L.map TreeFrag.verts) := hpart ▸ Finset.mem_univ v
    obtain ⟨S, hS, hvS⟩ := mem_listUnion.mp hv; obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hS
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hU; exact ⟨⟨i, hi⟩, hvS⟩
  have hAcyc : F.IsAcyclic := by
    intro v c hc
    obtain ⟨i, hvi⟩ := hV_ex v
    let c₀ := c.induce (L[i.1].verts : Set V) (hwalk_stay c hvi)
    have ⟨hl, he, hs⟩ := walk_induce_props F (L[i.1].verts : Set V) c (hwalk_stay c hvi)
    have hc₀_len : 3 ≤ c₀.length := hl ▸ hc.three_le_length
    have hc₀_ne : c₀ ≠ .nil := fun h ↦ by simp [h] at hc₀_len
    have hc₀_edges : c₀.edges.Nodup := List.Nodup.of_map _ (he ▸ hc.edges_nodup)
    have hc₀_supp : c₀.support.tail.Nodup := by
      have h2 : c₀.support.tail.map Subtype.val = c.support.tail := by rw [List.map_tail, hs]
      exact List.Nodup.of_map _ (h2 ▸ hc.support_nodup)
    have hc₀ : c₀.IsCycle :=
      { edges_nodup := hc₀_edges, ne_nil := hc₀_ne, support_nodup := hc₀_supp }
    have hTreeF : (F.induce (L[i.1].verts : Set V)).IsTree :=
      (hGeq i).symm ▸ (hV _ (List.getElem_mem _)).2.2
    exact hTreeF.isAcyclic c₀ hc₀
  let toComp : Fin L.length → F.ConnectedComponent := fun i ↦
    F.connectedComponentMk L[i.1].portal
  have hbij : Function.Bijective toComp := by
    refine ⟨fun i j heq ↦ ?_, fun C ↦ ?_⟩
    · obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.eq.mp heq
      have hp : L[j.1].portal ∈ L[i.1].verts :=
        hwalk_stay q (hV _ (List.getElem_mem _)).1 _ (SimpleGraph.Walk.end_mem_support q)
      exact pairwise_getElem_disjoint hdisj i j hp (hV _ (List.getElem_mem _)).1
    · refine SimpleGraph.ConnectedComponent.ind (fun v ↦ ?_) C
      obtain ⟨i, hvi⟩ := hV_ex v
      have hreach : (G_i i).Reachable ⟨v, hvi⟩ ⟨L[i.1].portal, (hV _ (List.getElem_mem _)).1⟩ :=
        (hV _ (List.getElem_mem _)).2.2.connected _ _
      exact ⟨i, SimpleGraph.ConnectedComponent.eq.mpr (hreach.map (hHomG i)).symm⟩
  have hcard : Nat.card F.ConnectedComponent = L.length := by
    rw [← Nat.card_fin L.length]
    exact (Nat.card_congr (Equiv.ofBijective toComp hbij)).symm
  have hcomp_eq : ∀ i : Fin L.length,
      componentVerts F (toComp i) = L[i.1].verts ∧
        ∀ [DecidableRel F.Adj], inducedEdges F (L[i.1].verts) = L[i.1].edges := by
    intro i; refine ⟨?_, fun [DecidableRel F.Adj] ↦ ?_⟩
    · ext x; simp only [mem_componentVerts_iff, toComp, SimpleGraph.ConnectedComponent.eq]
      refine ⟨fun ⟨q⟩ ↦ hwalk_stay q.reverse (hV _ (List.getElem_mem _)).1 _
        (SimpleGraph.Walk.end_mem_support _), fun hx ↦ ?_⟩
      exact ((hV _ (List.getElem_mem _)).2.2.connected ⟨x, hx⟩
        ⟨L[i.1].portal, (hV _ (List.getElem_mem _)).1⟩).map (hHomG i)
    · ext e; induction e using Sym2.inductionOn with | _ a b =>
      simp only [mem_inducedEdges_mk_iff]
      refine ⟨fun ⟨hab, ha, _⟩ ↦ (hedge_frag hab ha).2, fun he ↦ ?_⟩
      have hsub := (hV _ (List.getElem_mem _)).2.1 s(a, b) he
      refine ⟨?_, hsub.2 a (by simp), hsub.2 b (by simp)⟩
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨hE_sub he, fun hab ↦ hsub.1 (Sym2.mk_isDiag_iff.mpr hab)⟩
  have hfeas : IsFeasibleForest I F := by
    rw [isFeasibleForest_iff]
    refine ⟨hAcyc, fun C ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hbij.2 C
    rw [componentLoad_def, (hcomp_eq i).1, (hcomp_eq i).2]
    exact hcap L[i.1] (List.getElem_mem _)
  refine ⟨hfeas, hcard, fun [DecidableRel F.Adj] ↦ ⟨hEfin, ?_⟩⟩
  rw [hEfin, sum_listUnion_of_pairwise (pairwise_edges_disjoint_of_verts hV hdisj),
    List.map_map, Function.comp_def]

private noncomputable def splitTreeFrags {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) :
    List (TreeFrag V) :=
  let r : V := hT.nonempty.some
  let res := splitAt I hT r r
  res.2 :: res.1

/-- Portal-tracked tree-splitting algorithm (`TreeCover.tex:343-361`): splits a tree `T`
into a feasible forest `splitTree I T hT`. -/
noncomputable def splitTree {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) :
    SimpleGraph V :=
  SimpleGraph.fromEdgeSet (listUnion ((splitTreeFrags I T hT).map TreeFrag.edges) : Set (Sym2 V))

private lemma splitTree_props {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) :
    let F := splitTree I T hT
    IsFeasibleForest I F ∧
      (1 < treeLoad I Finset.univ T.edgeFinset →
        (Nat.card F.ConnectedComponent : ℝ) < 2 * treeLoad I Finset.univ T.edgeFinset) ∧
      (treeLoad I Finset.univ T.edgeFinset ≤ 1 → Nat.card F.ConnectedComponent = 1) ∧
      (∀ [DecidableRel F.Adj],
        ∑ e ∈ F.edgeFinset, I.c e ≤ 2 * ∑ e ∈ T.edgeFinset, I.c e) := by
  let r : V := hT.nonempty.some
  let res := splitAt I hT r r
  have hinv := splitAt_invariant I hT r r
  rw [sectorFinset_root hT r, inducedEdges_univ T] at hinv
  let L := res.2 :: res.1
  have hV : ∀ U ∈ L, ValidFrag U := fun U hU ↦ by
    rcases List.mem_cons.mp hU with rfl | hU'
    · exact hinv.valid_R
    · exact hinv.valid_F U hU'
  have hcap : ∀ U ∈ L, treeLoad I U.verts U.edges ≤ 1 := fun U hU ↦ by
    rcases List.mem_cons.mp hU with rfl | hU'
    · have h1 : treeLoad I res.2.verts res.2.edges + res.2.d_u ≤ 1 := hinv.cap_R
      linarith [(I.u_nonneg s(r, res.2.portal)).trans hinv.du_bound]
    · exact hinv.cap_F U hU'
  have hp := fromEdgeSet_partition_props I L hV hinv.verts_eq hinv.verts_disj hcap
  change IsFeasibleForest I (splitTree I T hT) ∧ _
  have hcard : Nat.card (splitTree I T hT).ConnectedComponent = res.1.length + 1 := by
    simpa [L, splitTree, splitTreeFrags, List.length_cons] using hp.2.1
  refine ⟨hp.1, fun hgt ↦ ?_, fun hle ↦ ?_, fun [DecidableRel (splitTree I T hT).Adj] ↦ ?_⟩
  · rw [hcard, Nat.cast_add, Nat.cast_one]
    by_cases hnil : res.1 = []
    · simp only [hnil, List.length_nil, Nat.cast_zero, zero_add]; linarith
    · linarith [hinv.load_nonempty_half hnil]
  · rw [hcard]
    by_cases hnil : res.1 = []
    · simp [hnil]
    · exfalso
      have hlen1 : (1 : ℝ) ≤ res.1.length := by
        exact_mod_cast List.length_pos_of_ne_nil hnil
      linarith [hinv.load_nonempty_half hnil]
  · have hsum : ∑ e ∈ (splitTree I T hT).edgeFinset, I.c e =
        (L.map fun U ↦ ∑ e ∈ U.edges, I.c e).sum := by convert (@hp.2.2 ‹_›).2; rfl
    rw [hsum, List.map_cons, List.sum_cons]
    have hdc_nn : 0 ≤ res.2.d_c := (I.c_nonneg s(r, res.2.portal)).trans hinv.dc_bound
    linarith [hinv.cost_bound]

theorem splitTree_isFeasibleForest {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) :
    IsFeasibleForest I (splitTree I T hT) := (splitTree_props I T hT).1

theorem splitTree_card_connectedComponent_lt {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hgt : 1 < treeLoad I Finset.univ T.edgeFinset) :
    (Nat.card (splitTree I T hT).ConnectedComponent : ℝ) <
      2 * treeLoad I Finset.univ T.edgeFinset :=
  (splitTree_props I T hT).2.1 hgt

theorem splitTree_card_connectedComponent_le {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hgt : 1 < treeLoad I Finset.univ T.edgeFinset) :
    (Nat.card (splitTree I T hT).ConnectedComponent : ℝ) ≤
      2 * treeLoad I Finset.univ T.edgeFinset :=
  (splitTree_card_connectedComponent_lt I T hT hgt).le

theorem splitTree_card_connectedComponent_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hle : treeLoad I Finset.univ T.edgeFinset ≤ 1) :
    Nat.card (splitTree I T hT).ConnectedComponent = 1 :=
  (splitTree_props I T hT).2.2.1 hle

theorem splitTree_edgeCost_le {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    [DecidableRel (splitTree I T hT).Adj] :
    ∑ e ∈ (splitTree I T hT).edgeFinset, I.c e ≤ 2 * ∑ e ∈ T.edgeFinset, I.c e :=
  (splitTree_props I T hT).2.2.2

theorem splitTree_spec {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    [DecidableRel (splitTree I T hT).Adj] :
    IsFeasibleForest I (splitTree I T hT) ∧
      (1 < treeLoad I Finset.univ T.edgeFinset →
        (Nat.card (splitTree I T hT).ConnectedComponent : ℝ) <
          2 * treeLoad I Finset.univ T.edgeFinset) ∧
      (treeLoad I Finset.univ T.edgeFinset ≤ 1 →
        Nat.card (splitTree I T hT).ConnectedComponent = 1) ∧
      ∑ e ∈ (splitTree I T hT).edgeFinset, I.c e ≤ 2 * ∑ e ∈ T.edgeFinset, I.c e :=
  ⟨splitTree_isFeasibleForest I T hT, splitTree_card_connectedComponent_lt I T hT,
    splitTree_card_connectedComponent_eq_one I T hT, splitTree_edgeCost_le I T hT⟩

/-- Every connected component of an acyclic graph `F` induces a tree. -/
theorem isTree_induce_componentVerts {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hF : F.IsAcyclic) (C : F.ConnectedComponent) :
    (F.induce (componentVerts F C : Set V)).IsTree := by
  classical
  have hne : Nonempty ↥(componentVerts F C : Set V) :=
    let ⟨v, hv⟩ := C.nonempty_supp; ⟨⟨v, by simpa [mem_componentVerts_iff] using hv⟩⟩
  refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, nonempty := hne, isAcyclic := hF.induce _ }
  rw [Finset.mem_coe, mem_componentVerts_iff] at hu hv
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp (hu.trans hv.symm)
  exact ⟨p.induce _ fun z hz ↦ by
    rw [Finset.mem_coe, mem_componentVerts_iff]
    exact (SimpleGraph.ConnectedComponent.eq.mpr ((p.takeUntil z hz).reachable.symm)).trans hu⟩

/-- Restrict a `TreeCoverInstance` from `V` to a subset `S : Set V`. -/
@[expose] def restrictInstance {V : Type*} (I : TreeCoverInstance V) (S : Set V) :
    TreeCoverInstance S where
  b v := I.b v.1
  c e := I.c (Sym2.map Subtype.val e)
  u e := I.u (Sym2.map Subtype.val e)
  gamma := I.gamma
  b_nonneg v := I.b_nonneg v.1
  b_le_one v := I.b_le_one v.1
  c_metric :=
    { nonneg := fun e ↦ I.c_metric.nonneg _
      diag_zero := fun v ↦ by simpa [Sym2.map_mk] using I.c_metric.diag_zero v.1
      tri := fun x y z ↦ by simpa [Sym2.map_mk] using I.c_metric.tri x.1 y.1 z.1 }
  u_metric :=
    { nonneg := fun e ↦ I.u_metric.nonneg _
      diag_zero := fun v ↦ by simpa [Sym2.map_mk] using I.u_metric.diag_zero v.1
      tri := fun x y z ↦ by simpa [Sym2.map_mk] using I.u_metric.tri x.1 y.1 z.1 }
  u_lt_imp_c_le _ _ h := I.u_lt_imp_c_le _ _ h
  gamma_nonneg := I.gamma_nonneg

private lemma sum_induce_edgeFinset_map {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (S : Finset V)
    [DecidableRel (F.induce (S : Set V)).Adj] (w : Sym2 V → ℝ) :
    ∑ e ∈ (F.induce (S : Set V)).edgeFinset, w (Sym2.map Subtype.val e) =
      ∑ e ∈ inducedEdges F S, w e := by
  have himg : (F.induce (S : Set V)).edgeFinset.image (Sym2.map Subtype.val) =
      inducedEdges F S := by
    ext e; induction e using Sym2.inductionOn with | _ x y =>
      simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, mem_inducedEdges_mk_iff]
      refine ⟨fun ⟨e', he', heq⟩ ↦ ?_, fun ⟨hxy, hx, hy⟩ ↦ ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩⟩
      induction e' using Sym2.inductionOn with | _ a b =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he'
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact ⟨he', a.2, b.2⟩; exact ⟨he'.symm, b.2, a.2⟩]
  rw [← himg, Finset.sum_image fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h]

/-- Induced-component tree splitting on `S : Finset V` (`TreeCover.tex:346-361`). -/
@[expose] noncomputable def splitSubtree {V : Type*} [DecidableEq V]
    (I : TreeCoverInstance V) (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (hS : (F.induce (S : Set V)).IsTree) : SimpleGraph ↥(S : Set V) :=
  splitTree (restrictInstance I (S : Set V)) (F.induce (S : Set V)) hS

theorem splitSubtree_spec {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (hS : (F.induce (S : Set V)).IsTree)
    [DecidableRel (splitSubtree I F S hS).Adj] :
    IsFeasibleForest (restrictInstance I (S : Set V)) (splitSubtree I F S hS) ∧
      (1 < treeLoad I S (inducedEdges F S) →
        (Nat.card (splitSubtree I F S hS).ConnectedComponent : ℝ) <
          2 * treeLoad I S (inducedEdges F S)) ∧
      (treeLoad I S (inducedEdges F S) ≤ 1 →
        Nat.card (splitSubtree I F S hS).ConnectedComponent = 1) ∧
      ∑ e ∈ (splitSubtree I F S hS).edgeFinset, I.c (Sym2.map Subtype.val e) ≤
        2 * ∑ e ∈ inducedEdges F S, I.c e := by
  let IS := restrictInstance I (S : Set V); let TS := F.induce (S : Set V)
  have hsp := @splitTree_spec _ _ _ IS TS _ hS ‹DecidableRel (splitSubtree I F S hS).Adj›
  have hload_eq : treeLoad IS Finset.univ TS.edgeFinset = treeLoad I S (inducedEdges F S) := by
    rw [treeLoad_def, treeLoad_def]
    have hb : ∑ v : ↥(S : Set V), I.b v.1 = ∑ v ∈ S, I.b v := by
      simpa using Finset.sum_coe_sort S I.b
    simpa [IS, TS, restrictInstance] using congrArg₂ (· + ·) hb (sum_induce_edgeFinset_map F S I.u)
  rw [hload_eq] at hsp
  have hcost : ∑ e ∈ (splitSubtree I F S hS).edgeFinset, I.c (Sym2.map Subtype.val e) ≤
      2 * ∑ e ∈ inducedEdges F S, I.c e := by
    have hc := hsp.2.2.2
    change ∑ e ∈ (splitSubtree I F S hS).edgeFinset, I.c (Sym2.map Subtype.val e) ≤
      2 * ∑ e ∈ (F.induce (S : Set V)).edgeFinset, I.c (Sym2.map Subtype.val e) at hc
    rwa [sum_induce_edgeFinset_map F S I.c] at hc
  exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hcost⟩

end SplitTreeAndSubtree

section StarCounterexample

private noncomputable def starCounterWeight (e : Sym2 (Fin 101)) : ℝ :=
  if e.IsDiag then 0 else if (0 : Fin 101) ∈ e then 1 / 100 else 2 / 100

private lemma starCounterWeight_metric : MetricEdgeWeight (Fin 101) starCounterWeight := by
  refine { nonneg := fun e ↦ by dsimp [starCounterWeight]; split_ifs <;> norm_num,
           diag_zero := fun v ↦ by simp [starCounterWeight],
           tri := fun x y z ↦ ?_ }
  dsimp [starCounterWeight]
  by_cases hxz : x = z
  · subst hxz; simp; split_ifs <;> norm_num
  · have hnd : ¬ (s(x, z) : Sym2 (Fin 101)).IsDiag := fun h ↦ hxz (Sym2.mk_isDiag_iff.mp h)
    simp only [hnd, ↓reduceIte]
    by_cases h0 : (0 : Fin 101) ∈ s(x, z)
    · simp only [h0, ↓reduceIte]
      by_cases hxy : x = y
      · have hyz : ¬ (s(y, z) : Sym2 (Fin 101)).IsDiag := fun h ↦
          hxz (hxy.trans (Sym2.mk_isDiag_iff.mp h))
        simp [hxy, hyz]; split_ifs <;> norm_num
      · have hxy' : ¬ (s(x, y) : Sym2 (Fin 101)).IsDiag := fun h ↦ hxy (Sym2.mk_isDiag_iff.mp h)
        simp only [hxy', ↓reduceIte]; split_ifs <;> norm_num
    · simp only [h0, ↓reduceIte]
      have hx0 : x ≠ 0 := fun h ↦ h0 (by simp [h])
      have hz0 : z ≠ 0 := fun h ↦ h0 (by simp [h])
      by_cases hy0 : y = 0
      · subst hy0
        have h1 : ¬ (s(x, 0) : Sym2 (Fin 101)).IsDiag := fun h ↦ hx0 (Sym2.mk_isDiag_iff.mp h)
        have h2 : ¬ (s(0, z) : Sym2 (Fin 101)).IsDiag := fun h ↦ hz0 (Sym2.mk_isDiag_iff.mp h).symm
        simp [h1, h2]; norm_num
      · by_cases hxy : x = y
        · have hyz : ¬ (s(y, z) : Sym2 (Fin 101)).IsDiag := fun h ↦
            hxz (hxy.trans (Sym2.mk_isDiag_iff.mp h))
          have hyz0 : (0 : Fin 101) ∉ s(y, z) := fun hm ↦ by
            rw [Sym2.mem_iff] at hm; rcases hm with h | h <;> [exact hy0 h.symm; exact hz0 h.symm]
          simp [hxy, hyz, hyz0]
        · have hxy' : ¬ (s(x, y) : Sym2 (Fin 101)).IsDiag := fun h ↦ hxy (Sym2.mk_isDiag_iff.mp h)
          have hxy0 : (0 : Fin 101) ∉ s(x, y) := fun hm ↦ by
            rw [Sym2.mem_iff] at hm; rcases hm with h | h <;> [exact hx0 h.symm; exact hy0 h.symm]
          simp only [hxy', hxy0, ↓reduceIte]; split_ifs <;> norm_num

/-- 101-vertex star instance counterexample to `cost ≤ cost(T)` in Lemma
(`TreeCover.tex:346-361`). -/
noncomputable def starCounterexampleInst : TreeCoverInstance (Fin 101) where
  b v := if v = 0 then 99 / 100 else 0
  c := starCounterWeight
  u := starCounterWeight
  gamma := 1
  b_nonneg v := by split_ifs <;> norm_num
  b_le_one v := by split_ifs <;> norm_num
  c_metric := starCounterWeight_metric
  u_metric := starCounterWeight_metric
  u_lt_imp_c_le _ _ h := h.le
  gamma_nonneg := by norm_num

/-- The 101-vertex star graph centered at `0`. -/
def starCounterexampleGraph : SimpleGraph (Fin 101) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h2 h1) (fun ⟨h1, h2⟩ ↦ h2 h1)⟩

/-- Counterexample witnessing `README.md#formalization-notes` for Section 5.1
(`TreeCover.tex:346-361`):
`starCounterexampleGraph` has `load = 199/100 ∈ (1, 2)` and edge cost `1`, yet every feasible
forest with `≤ 3` (`< 2 * load`) components has edge cost `≥ 195/100 > 1`. -/
theorem star_splitting_cost_counterexample :
    let _ : DecidableRel starCounterexampleGraph.Adj := Classical.decRel _
    starCounterexampleGraph.IsTree ∧
      1 < treeLoad starCounterexampleInst Finset.univ starCounterexampleGraph.edgeFinset ∧
      treeLoad starCounterexampleInst Finset.univ starCounterexampleGraph.edgeFinset < 2 ∧
      (∑ e ∈ starCounterexampleGraph.edgeFinset, starCounterexampleInst.c e) = 1 ∧
      ∀ (F : SimpleGraph (Fin 101)) [DecidableRel F.Adj],
        IsFeasibleForest starCounterexampleInst F → Nat.card F.ConnectedComponent ≤ 3 →
        (195 / 100 : ℝ) ≤ ∑ e ∈ F.edgeFinset, starCounterexampleInst.c e ∧
          (∑ e ∈ starCounterexampleGraph.edgeFinset, starCounterexampleInst.c e) <
            ∑ e ∈ F.edgeFinset, starCounterexampleInst.c e := by
  classical
  have hedge_eq : starCounterexampleGraph.edgeFinset =
      (Finset.univ.erase (0 : Fin 101)).image fun i ↦ s((0 : Fin 101), i) := by
    ext e; induction e using Sym2.inductionOn with | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, and_true, Sym2.eq_iff]
      change ((x = 0 ∧ y ≠ 0) ∨ (y = 0 ∧ x ≠ 0)) ↔ _
      constructor
      · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
        · exact ⟨y, hy, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨x, hx, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨rfl, hi⟩
        · exact Or.inr ⟨rfl, hi⟩
  have hinj : Set.InjOn (fun i : Fin 101 ↦ s((0 : Fin 101), i))
      ((Finset.univ.erase (0 : Fin 101) : Finset (Fin 101)) : Set (Fin 101)) := by
    intro a ha b hb heq
    rw [Finset.mem_coe, Finset.mem_erase] at ha hb
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h.symm hb.1
  have hcardE : starCounterexampleGraph.edgeFinset.card = 100 := by
    rw [hedge_eq, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hConn : starCounterexampleGraph.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨0, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (by change (0 = 0 ∧ v ≠ 0) ∨ _; exact Or.inl ⟨rfl, hv⟩)
  have hIsTree : starCounterexampleGraph.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]; refine ⟨hConn, ?_⟩
    have hnc : starCounterexampleGraph.edgeSet.ncard = 100 := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hcardE]
    rw [Nat.card_coe_set_eq, hnc, Nat.card_fin]
  have hcost_star : ∑ e ∈ starCounterexampleGraph.edgeFinset, starCounterexampleInst.c e = 1 := by
    rw [hedge_eq, Finset.sum_image (fun a ha b hb heq ↦ hinj ha hb heq)]
    have hterm : ∀ i ∈ Finset.univ.erase (0 : Fin 101),
        starCounterexampleInst.c s((0 : Fin 101), i) = (1 / 100 : ℝ) := fun i hi ↦ by
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      have hnd : ¬ (s((0 : Fin 101), i) : Sym2 (Fin 101)).IsDiag := fun h ↦
        hi0 (Sym2.mk_isDiag_iff.mp h).symm
      simp [starCounterexampleInst, starCounterWeight, hnd]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; norm_num
  have hb_univ : ∑ v : Fin 101, starCounterexampleInst.b v = 99 / 100 := by
    have h := Finset.add_sum_erase Finset.univ starCounterexampleInst.b
      (Finset.mem_univ (0 : Fin 101))
    have hz : ∑ v ∈ Finset.univ.erase (0 : Fin 101), starCounterexampleInst.b v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by simp [starCounterexampleInst, (Finset.mem_erase.mp hv).1]
    have h0 : starCounterexampleInst.b 0 = 99 / 100 := by simp [starCounterexampleInst]
    linarith
  have hload_star : treeLoad starCounterexampleInst Finset.univ
      starCounterexampleGraph.edgeFinset = 199 / 100 := by
    rw [treeLoad_def, hb_univ]
    have hue : ∑ e ∈ starCounterexampleGraph.edgeFinset,
        starCounterexampleInst.u e = 1 := hcost_star
    linarith
  refine ⟨hIsTree, by linarith, by linarith, hcost_star, fun F _ hF hcomp ↦ ?_⟩
  rw [isFeasibleForest_iff] at hF
  let C₀ := F.connectedComponentMk (0 : Fin 101)
  let E₀ := F.edgeFinset.filter fun e ↦ (0 : Fin 101) ∈ e
  let E₁ := F.edgeFinset.filter fun e ↦ (0 : Fin 101) ∉ e
  have hE₀_sub : E₀ ⊆ inducedEdges F (componentVerts F C₀) := fun e he ↦ by
    induction e using Sym2.inductionOn with | _ a b =>
      rw [Finset.mem_filter] at he
      have hab : F.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he.1
      rw [mem_inducedEdges_mk_iff, mem_componentVerts_iff, mem_componentVerts_iff]
      rcases Sym2.mem_iff.mp he.2 with rfl | rfl
      · exact ⟨hab, rfl, SimpleGraph.ConnectedComponent.eq.mpr hab.reachable.symm⟩
      · exact ⟨hab, SimpleGraph.ConnectedComponent.eq.mpr hab.reachable, rfl⟩
  have hnd_F : ∀ e ∈ F.edgeFinset, ¬ e.IsDiag := fun e heF ↦ by
    induction e using Sym2.inductionOn with | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heF
      exact Sym2.mk_isDiag_iff.not.mpr heF.ne
  have hE₀_val : ∀ e ∈ F.edgeFinset, (0 : Fin 101) ∈ e → starCounterexampleInst.c e = 1 / 100 :=
    fun e heF h0e ↦ by simp [starCounterexampleInst, starCounterWeight, hnd_F e heF, h0e]
  have hE₁_val : ∀ e ∈ F.edgeFinset, (0 : Fin 101) ∉ e → starCounterexampleInst.c e = 2 / 100 :=
    fun e heF h0e ↦ by simp [starCounterexampleInst, starCounterWeight, hnd_F e heF, h0e]
  have hload₀ := hF.2 C₀
  rw [componentLoad_def] at hload₀
  have hb0_le : (99 / 100 : ℝ) ≤ ∑ v ∈ componentVerts F C₀, starCounterexampleInst.b v := by
    have hmem0 : (0 : Fin 101) ∈ componentVerts F C₀ := mem_componentVerts_iff.mpr rfl
    have hb0 : starCounterexampleInst.b 0 = 99 / 100 := by simp [starCounterexampleInst]
    have h := Finset.single_le_sum (fun v _ ↦ starCounterexampleInst.b_nonneg v) hmem0
    linarith
  have hue₀ : (E₀.card : ℝ) * (1 / 100) ≤
      ∑ e ∈ inducedEdges F (componentVerts F C₀), starCounterexampleInst.u e := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hE₀_sub
      fun e _ _ ↦ starCounterexampleInst.u_nonneg e
    have h2 : ∑ e ∈ E₀, starCounterexampleInst.u e = (E₀.card : ℝ) * (1 / 100) := by
      have hc : ∑ e ∈ E₀, starCounterexampleInst.u e = ∑ _e ∈ E₀, (1 / 100 : ℝ) :=
        Finset.sum_congr rfl fun e he ↦ hE₀_val e (Finset.mem_filter.mp he).1
          (Finset.mem_filter.mp he).2
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hE₀_le1 : E₀.card ≤ 1 := by exact_mod_cast (by linarith : (E₀.card : ℝ) ≤ 1)
  have hcard_all : F.edgeFinset.card + Nat.card F.ConnectedComponent = 101 := by
    simpa [Fintype.card_fin] using card_connectedComponent_of_isAcyclic F hF.1
  have hdisjE : Disjoint E₀ E₁ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunionE : F.edgeFinset = E₀ ∪ E₁ := by
    ext e; simp only [E₀, E₁, Finset.mem_union, Finset.mem_filter]; tauto
  have hpartE : F.edgeFinset.card = E₀.card + E₁.card := by
    rw [hunionE, Finset.card_union_of_disjoint hdisjE]
  have hcost_F : ∑ e ∈ F.edgeFinset, starCounterexampleInst.c e =
      (E₀.card : ℝ) * (1 / 100) + (E₁.card : ℝ) * (2 / 100) := by
    rw [hunionE, Finset.sum_union hdisjE]
    have h0 : ∑ e ∈ E₀, starCounterexampleInst.c e = ∑ _e ∈ E₀, (1 / 100 : ℝ) :=
      Finset.sum_congr rfl fun e he ↦ hE₀_val e (Finset.mem_filter.mp he).1
        (Finset.mem_filter.mp he).2
    have h1 : ∑ e ∈ E₁, starCounterexampleInst.c e = ∑ _e ∈ E₁, (2 / 100 : ℝ) :=
      Finset.sum_congr rfl fun e he ↦ hE₁_val e (Finset.mem_filter.mp he).1
        (Finset.mem_filter.mp he).2
    rw [h0, h1, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hE₀_cast : (E₀.card : ℝ) ≤ 1 := by exact_mod_cast hE₀_le1
  have hE_ge98 : (98 : ℝ) ≤ (E₀.card : ℝ) + (E₁.card : ℝ) := by
    exact_mod_cast (by omega : 98 ≤ E₀.card + E₁.card)
  have h195 : (195 / 100 : ℝ) ≤ ∑ e ∈ F.edgeFinset, starCounterexampleInst.c e := by
    rw [hcost_F]; linarith
  exact ⟨h195, by linarith⟩

end StarCounterexample

end Papers.arxiv_2404_10638

end
