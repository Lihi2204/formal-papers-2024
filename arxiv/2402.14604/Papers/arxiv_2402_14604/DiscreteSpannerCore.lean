module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Embeddings
   and near-neighbor searching with constant additive error for hyperbolic spaces",
   arXiv:2402.14604, https://arxiv.org/abs/2402.14604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14604.DiscretePaths
public import Papers.arxiv_2402_14604.CompressedQuadtreeBuild
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete 2-Additive Spanner (`arXiv:2402.14604`, Section 6)

This module formalizes Section 6 of Park and Vigneron (`arXiv:2402.14604`):
- `parentEdgesAux` and `lcaCloseOrthantM`: linear-time monotone-stack vertical edge extraction and
  LCA closure on Z-order sorted vertex lists;
- `buildDiscreteSpannerM`: genuine `TimeM ℕ` $2^{O(D)} n \log n$ construction of the $2$-additive
  spanner $S$ in $(\mathbb{B}^D, d_1)$ via multi-orthant compressed quadtrees (without WLOG
  restrictions on the horizontal bounding box), Case-1 and Case-2 bridge enumeration, and LCA-closed
  vertical Steiner trees;
- `discreteSpanner_path_bounds` (Proposition `prop:spannererror`): for every $p, q \in P$, there is
  a walk in $S$ of length $d_2(p, q)$ satisfying $d_1(p, q) \le d_S(p, q) \le d_1(p, q) + 2$;
- `discrete_two_additive_spanner` (Theorem `th:spanner_d1`): complete size, time, and metric
  guarantees bundled with a genuine `SimpleGraph.WeightedGraph`.
-/

public section

namespace Papers.arxiv_2402_14604

open Cslib.Algorithms.Lean

/-! ### Strict successor in a sorted array and compressed-child queries -/

/-- Strict successor in a strictly Z-order sorted array (`≤ Nat.clog 2 (arr.size + 1)` ticks):
returns the least element `y ∈ arr` with `key < y`, or `none`. -/
def succStrictInSortedM {D : ℕ} (arr : Array (ZOrderKey D)) (key : ZOrderKey D) :
    TimeM ℕ (Option (DiscPoint D)) := do
  let idx ← binarySearchM arr (fun x => decide (x ≤ key))
  if idx < arr.size then pure (some (arr[idx]!).pt)
  else pure none

theorem succStrictInSortedM_time {D : ℕ} (arr : Array (ZOrderKey D)) (key : ZOrderKey D) :
    (succStrictInSortedM arr key).time ≤ Nat.clog 2 (arr.size + 1) := by
  unfold succStrictInSortedM
  simp only [TimeM.time_bind]
  split_ifs <;> simp only [TimeM.time_pure, Nat.add_zero] <;> exact binarySearchM_time arr _

theorem succStrictInSortedM_correct {D : ℕ} (arr : Array (ZOrderKey D))
    (hs : List.Pairwise (· < ·) arr.toList) (key : ZOrderKey D) :
    match (succStrictInSortedM arr key).ret with
    | none => ∀ y ∈ arr.toList, y ≤ key
    | some p =>
        (⟨p⟩ : ZOrderKey D) ∈ arr.toList ∧ key < ⟨p⟩ ∧
        ∀ y ∈ arr.toList, key < y → (⟨p⟩ : ZOrderKey D) ≤ y := by
  have hmono : ∀ i j, i < arr.size → j < arr.size → i ≤ j → arr[i]! ≤ arr[j]! := by
    intro i j hi hj hij
    have h1 : arr[i]! = arr.toList[i]'(by simpa using hi) := by simp [getElem!_pos, hi]
    have h2 : arr[j]! = arr.toList[j]'(by simpa using hj) := by simp [getElem!_pos, hj]
    rw [h1, h2]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hs i j (by simpa using hi) (by simpa using hj) hlt).le
  have hanti : ∀ i j, i ≤ j → j < arr.size →
      decide (arr[j]! ≤ key) = true → decide (arr[i]! ≤ key) = true := by
    intro i j hij hj hle
    rw [decide_eq_true_eq] at hle ⊢
    exact (hmono i j (lt_of_le_of_lt hij hj) hj hij).trans hle
  have hcor := binarySearchM_correct arr (fun x => decide (x ≤ key)) hanti
  have hbnd := binarySearchM_bounds arr (fun x => decide (x ≤ key))
  set idx := (binarySearchM arr (fun x => decide (x ≤ key))).ret
  unfold succStrictInSortedM
  simp only [TimeM.ret_bind]
  split_ifs with hlt
  · simp only [TimeM.ret_pure]
    have hlt' : idx < arr.size := hlt
    have hget : arr[idx]! = arr.toList[idx]'(by simpa using hlt') := by simp [getElem!_pos, hlt']
    have hmem : arr[idx]! ∈ arr.toList := by rw [hget]; exact List.getElem_mem _
    have hgt : key < arr[idx]! := by
      have hfalse := hcor.2 idx le_rfl hlt
      rwa [decide_eq_false_iff_not, not_le] at hfalse
    refine ⟨by simpa using hmem, by simpa using hgt, fun y hy hky => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have hj_sz : j < arr.size := by simpa using hj
    have hget_j : arr[j]! = arr.toList[j] := by simp [getElem!_pos, hj_sz]
    have hji : idx ≤ j := by
      by_contra hlt_j; push Not at hlt_j
      have htrue := hcor.1 j hlt_j
      rw [hget_j, decide_eq_true_eq] at htrue
      exact not_lt_of_ge htrue hky
    rw [← hget_j]
    exact hmono idx j hlt hj_sz hji
  · simp only [TimeM.ret_pure]
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have hj_sz : j < arr.size := by simpa using hj
    have htrue := hcor.1 j (by omega)
    have hget_j : arr[j]! = arr.toList[j] := by simp [getElem!_pos, hj_sz]
    rwa [hget_j, decide_eq_true_eq] at htrue

/-- On a compressed node `ν` of `T`, `succStrictInSortedM T.sortedNodes ⟨ν⟩` returns
`some (T.compChild ν)`. -/
theorem succStrictInSortedM_eq_compChild {D : ℕ} (T : CompressedQuadtree D) {ν : DiscPoint D}
    (hc : T.IsCompressed ν) :
    (succStrictInSortedM T.sortedNodes ⟨ν⟩).ret = some (T.compChild ν) := by
  have hspec := T.compChild_spec hc
  have hcc_mem : (⟨T.compChild ν⟩ : ZOrderKey D) ∈ T.sortedNodes.toList :=
    (T.sortedNodes_mem ⟨T.compChild ν⟩).mpr (T.skeleton_subset_nodes hspec.1)
  have hcc_gt : (⟨ν⟩ : ZOrderKey D) < ⟨T.compChild ν⟩ := zOrder_lt_of_isAncestor hspec.2.1
  have hcor := succStrictInSortedM_correct T.sortedNodes T.sortedNodes_strict ⟨ν⟩
  cases hres : (succStrictInSortedM T.sortedNodes ⟨ν⟩).ret with
  | none =>
    rw [hres] at hcor
    exact absurd hcc_gt (not_lt_of_ge (hcor _ hcc_mem))
  | some p =>
    rw [hres] at hcor
    obtain ⟨hp_arr, hp_gt, hp_min⟩ := hcor
    have hp_mem : p ∈ T.nodes := (T.sortedNodes_mem ⟨p⟩).mp hp_arr
    have hp_le_cc : (⟨p⟩ : ZOrderKey D) ≤ ⟨T.compChild ν⟩ := hp_min _ hcc_mem hcc_gt
    have hνp_anc : DiscPoint.IsAncestorOrEq ν p :=
      isAncestorOrEq_of_zOrder_between
        (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hspec.2.1))
        hp_gt.le hp_le_cc
    have hνp_strict : DiscPoint.IsAncestor ν p :=
      (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hνp_anc).resolve_left
        (fun heq => by subst heq; exact lt_irrefl _ hp_gt)
    have hcc_p : DiscPoint.IsAncestorOrEq (T.compChild ν) p := hspec.2.2 p hp_mem hνp_strict
    have hcc_le_p : (⟨T.compChild ν⟩ : ZOrderKey D) ≤ ⟨p⟩ := zOrder_le_of_isAncestorOrEq hcc_p
    congr 1
    exact congrArg ZOrderKey.pt (le_antisymm hp_le_cc hcc_le_p)

/-- Counts the non-empty children of `ν` in `T` by querying `T.sortedPoints` (`≤ 2^(D-1) * log n`
ticks). For every `ν ∈ T.nodes`, this equals `T.nonEmptyChildCount ν`. -/
noncomputable def countNonemptyChildrenPointsM {D : ℕ} (T : CompressedQuadtree D)
    (ν : DiscPoint D) : TimeM ℕ ℕ :=
  countNonemptyChildrenM T.sortedPoints ν.childrenFinset.toList

theorem countNonemptyChildrenPointsM_time {D : ℕ} (T : CompressedQuadtree D) (ν : DiscPoint D) :
    (countNonemptyChildrenPointsM T ν).time ≤ 2 ^ (D - 1) * Nat.clog 2 (T.points.card + 1) := by
  unfold countNonemptyChildrenPointsM
  have h := countNonemptyChildrenM_time T.sortedPoints ν.childrenFinset.toList
  rw [Finset.length_toList, DiscPoint.card_childrenFinset, T.sortedPoints_size] at h
  exact h

theorem countNonemptyChildrenPointsM_eq {D : ℕ} (T : CompressedQuadtree D) {ν : DiscPoint D}
    (hν : ν ∈ T.nodes) :
    (countNonemptyChildrenPointsM T ν).ret = T.nonEmptyChildCount ν := by
  unfold countNonemptyChildrenPointsM
  rw [CompressedQuadtree.nonEmptyChildCount_eq,
    countNonemptyChildrenM_correct T.sortedPoints T.points T.sortedPoints_strict
      T.sortedPoints_mem]
  have hnd : (ν.childrenFinset.toList.filter fun ch =>
      decide (∃ y ∈ T.points, DiscPoint.IsAncestorOrEq ch y)).Nodup :=
    (Finset.nodup_toList _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext ch
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, decide_eq_true_eq,
    Finset.mem_filter]
  refine and_congr_right fun hch => ⟨fun ⟨p, hp, hcp⟩ => ⟨p, T.points_subset_skeleton hp, hcp⟩, ?_⟩
  rintro ⟨x, hx, hcx⟩
  have hpar : ch.parent = ν := DiscPoint.isChild_iff.mp (DiscPoint.mem_childrenFinset_iff.mp hch)
  have hch_lev : ch.level = ν.level - 1 := by rw [← hpar]; simp
  have hν_lev : ν.level ≤ T.root.level := (DiscPoint.isAncestorOrEq_iff.mp (T.nodes_sub hν)).1
  have hx_lev : x.level ≤ ch.level := (DiscPoint.isAncestorOrEq_iff.mp hcx).1
  have hx_ne : x ≠ T.root := fun h => by subst h; omega
  obtain ⟨p, hp, hxp⟩ := T.skeleton_nonempty_of_ne_root x hx hx_ne
  exact ⟨p, hp, hcx.trans hxp⟩

/-! ### Linear-time monotone-stack vertical edge extraction and LCA closure -/

/-- Monotone-stack vertical parent-edge extraction on a strictly Z-order sorted list.
For an LCA-closed list rooted at its first element, every non-root `x` is connected by an edge
`(parent_V(x), x)` to its deepest strict ancestor in `V`, in `≤ 2 * xs.length + st.length` ticks. -/
def parentEdgesAux {D : ℕ} :
    List (DiscPoint D) → List (ZOrderKey D) → TimeM ℕ (List (DiscPoint D × DiscPoint D))
  | _, [] => pure []
  | [], x :: xs => do
    TimeM.tick 1
    parentEdgesAux [x.pt] xs
  | top :: rest, x :: xs => do
    TimeM.tick 1
    if DiscPoint.IsAncestorOrEq top x.pt then
      let tl ← parentEdgesAux (x.pt :: top :: rest) xs
      pure ((top, x.pt) :: tl)
    else
      parentEdgesAux rest (x :: xs)
termination_by st xs => 2 * xs.length + st.length

theorem parentEdgesAux_time {D : ℕ} (st : List (DiscPoint D)) (xs : List (ZOrderKey D)) :
    (parentEdgesAux st xs).time ≤ 2 * xs.length + st.length := by
  induction st, xs using parentEdgesAux.induct with
  | case1 st => simp [parentEdgesAux]
  | case2 x xs ih =>
    simp only [parentEdgesAux, TimeM.time_bind, TimeM.time_tick, List.length_cons,
      List.length_nil] at ih ⊢
    omega
  | case3 top rest x xs ih1 ih2 =>
    simp only [parentEdgesAux, TimeM.time_bind, TimeM.time_tick, List.length_cons] at ih1 ih2 ⊢
    split_ifs with hanc
    · simp only [TimeM.time_bind, TimeM.time_pure]; omega
    · omega

theorem parentEdgesAux_length_le {D : ℕ} (st : List (DiscPoint D)) (xs : List (ZOrderKey D)) :
    (parentEdgesAux st xs).ret.length ≤ xs.length := by
  induction st, xs using parentEdgesAux.induct with
  | case1 st => simp [parentEdgesAux]
  | case2 x xs ih =>
    simp only [parentEdgesAux, TimeM.ret_bind, List.length_cons] at ih ⊢
    omega
  | case3 top rest x xs ih1 ih2 =>
    simp only [parentEdgesAux, TimeM.ret_bind, List.length_cons] at ih1 ih2 ⊢
    split_ifs with hanc
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.length_cons]; omega
    · exact ih2

/-- Stack invariant for `parentEdgesAux`:
- every element on `st` lies in `V` and is strictly less than every element of `xs`;
- `st` is strictly descending in ancestor order (tail elements strictly ancestor head);
- every `a ∈ V` that is a strict ancestor of an element in `xs` and appeared before `xs`
  lies on `st`. -/
private structure StackInv {D : ℕ} (V : Finset (DiscPoint D))
    (st : List (DiscPoint D)) (xs : List (ZOrderKey D)) : Prop where
  st_mem : ∀ u ∈ st, u ∈ V
  xs_mem : ∀ x ∈ xs, x.pt ∈ V
  xs_strict : List.Pairwise (· < ·) xs
  st_lt_xs : ∀ u ∈ st, ∀ x ∈ xs, (⟨u⟩ : ZOrderKey D) < x
  st_chain : List.Pairwise (fun a b => DiscPoint.IsAncestor b a) st
  anc_on_st : ∀ x ∈ xs, ∀ a ∈ V, (⟨a⟩ : ZOrderKey D) < x →
    (∀ y ∈ xs, a ≠ y.pt) → DiscPoint.IsAncestor a x.pt → a ∈ st

private theorem parentEdgesAux_valid_and_complete {D : ℕ} {V : Finset (DiscPoint D)}
    (st : List (DiscPoint D)) (xs : List (ZOrderKey D)) (hinv : StackInv V st xs) :
    (∀ e ∈ (parentEdgesAux st xs).ret,
      e.1 ∈ V ∧ e.2 ∈ V ∧ DiscPoint.IsAncestor e.1 e.2) ∧
    (∀ x ∈ xs, (∃ a ∈ V, DiscPoint.IsAncestor a x.pt) →
      ∃ p ∈ V, (p, x.pt) ∈ (parentEdgesAux st xs).ret ∧
        DiscPoint.IsAncestor p x.pt ∧
        ∀ a ∈ V, DiscPoint.IsAncestor a x.pt → DiscPoint.IsAncestorOrEq a p) := by
  induction st, xs using parentEdgesAux.induct with
  | case1 st =>
    simp [parentEdgesAux]
  | case2 x xs ih =>
    simp only [parentEdgesAux, TimeM.ret_bind]
    have hxs_strict : List.Pairwise (· < ·) xs := (List.pairwise_cons.mp hinv.xs_strict).2
    have hx_lt_xs : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hinv.xs_strict).1
    have hinv' : StackInv V [x.pt] xs :=
      { st_mem := fun u hu => by
          rw [List.mem_singleton] at hu; subst hu
          exact hinv.xs_mem x (List.mem_cons_self ..)
        xs_mem := fun y hy => hinv.xs_mem y (List.mem_cons_of_mem _ hy)
        xs_strict := hxs_strict
        st_lt_xs := fun u hu y hy => by
          rw [List.mem_singleton] at hu; subst hu; exact hx_lt_xs y hy
        st_chain := List.pairwise_singleton _ _
        anc_on_st := fun y hy a ha hay hnotxs hanc => by
          by_cases hax : a = x.pt
          · exact List.mem_singleton.mpr hax
          · exfalso
            have hnot_all : ∀ z ∈ x :: xs, a ≠ z.pt := by
              intro z hz
              rcases List.mem_cons.mp hz with hze | hz'
              · exact hze ▸ hax
              · exact hnotxs z hz'
            have hmem_nil := hinv.anc_on_st y (List.mem_cons_of_mem _ hy) a ha hay hnot_all hanc
            exact List.not_mem_nil hmem_nil }
    obtain ⟨hval, hcomp⟩ := ih hinv'
    refine ⟨hval, fun y hy ⟨a, ha, hanc⟩ => ?_⟩
    rcases List.mem_cons.mp hy with hyx | hy'
    · exfalso
      subst y
      have hlt : (⟨a⟩ : ZOrderKey D) < x := zOrder_lt_of_isAncestor hanc
      have hnot_all : ∀ z ∈ x :: xs, a ≠ z.pt := by
        intro z hz hne
        rcases List.mem_cons.mp hz with hze | hz'
        · subst z; exact lt_irrefl _ (ZOrderKey.ext hne ▸ hlt)
        · exact not_lt_of_gt (hx_lt_xs z hz') (ZOrderKey.ext hne ▸ hlt)
      exact List.not_mem_nil (hinv.anc_on_st x (List.mem_cons_self ..) a ha hlt hnot_all hanc)
    · exact hcomp y hy' ⟨a, ha, hanc⟩
  | case3 top rest x xs ih1 ih2 =>
    simp only [parentEdgesAux, TimeM.ret_bind]
    have hxs_strict : List.Pairwise (· < ·) xs := (List.pairwise_cons.mp hinv.xs_strict).2
    have hx_lt_xs : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hinv.xs_strict).1
    have htop_mem : top ∈ V := hinv.st_mem top (List.mem_cons_self ..)
    have hx_mem : x.pt ∈ V := hinv.xs_mem x (List.mem_cons_self ..)
    have htop_lt_x : (⟨top⟩ : ZOrderKey D) < x :=
      hinv.st_lt_xs top (List.mem_cons_self ..) x (List.mem_cons_self ..)
    split_ifs with hanc
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      have htop_strict : DiscPoint.IsAncestor top x.pt :=
        (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hanc).resolve_left
          (fun h => ne_of_lt htop_lt_x (ZOrderKey.ext h))
      have hinv' : StackInv V (x.pt :: top :: rest) xs :=
        { st_mem := fun u hu => by
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hx_mem
            · exact hinv.st_mem u hu'
          xs_mem := fun y hy => hinv.xs_mem y (List.mem_cons_of_mem _ hy)
          xs_strict := hxs_strict
          st_lt_xs := fun u hu y hy => by
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hx_lt_xs y hy
            · exact hinv.st_lt_xs u hu' y (List.mem_cons_of_mem _ hy)
          st_chain := by
            rw [List.pairwise_cons]
            refine ⟨fun b hb => ?_, hinv.st_chain⟩
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact htop_strict
            · exact ((List.pairwise_cons.mp hinv.st_chain).1 b hb').trans htop_strict
          anc_on_st := fun y hy a ha hay hnotxs hanc_ay => by
            by_cases hax : a = x.pt
            · rw [hax]; exact List.mem_cons_self ..
            · right
              have hnot_all : ∀ z ∈ x :: xs, a ≠ z.pt := by
                intro z hz
                rcases List.mem_cons.mp hz with hze | hz'
                · exact hze ▸ hax
                · exact hnotxs z hz'
              exact hinv.anc_on_st y (List.mem_cons_of_mem _ hy) a ha hay hnot_all hanc_ay }
      obtain ⟨hval, hcomp⟩ := ih1 hinv'
      refine ⟨fun e he => ?_, fun y hy ⟨a, ha, hanc_ay⟩ => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨htop_mem, hx_mem, htop_strict⟩
        · exact hval e he'
      · rcases List.mem_cons.mp hy with hyx | hy'
        · subst y
          refine ⟨top, htop_mem, List.mem_cons_self .., htop_strict, fun b hb hanc_bx => ?_⟩
          have hlt_bx : (⟨b⟩ : ZOrderKey D) < x := zOrder_lt_of_isAncestor hanc_bx
          have hnot_all : ∀ z ∈ x :: xs, b ≠ z.pt := by
            intro z hz hne
            rcases List.mem_cons.mp hz with hze | hz'
            · subst z; exact lt_irrefl _ (ZOrderKey.ext hne ▸ hlt_bx)
            · exact not_lt_of_gt (hx_lt_xs z hz') (ZOrderKey.ext hne ▸ hlt_bx)
          have hb_st := hinv.anc_on_st x (List.mem_cons_self ..) b hb hlt_bx hnot_all hanc_bx
          rcases List.mem_cons.mp hb_st with hbt | hb_rest
          · subst b; exact DiscPoint.isAncestorOrEq_of_ancestor top 0
          · exact DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr
              (Or.inr ((List.pairwise_cons.mp hinv.st_chain).1 b hb_rest))
        · obtain ⟨p, hp, hp_edge, hp_anc, hp_deep⟩ := hcomp y hy' ⟨a, ha, hanc_ay⟩
          exact ⟨p, hp, List.mem_cons_of_mem _ hp_edge, hp_anc, hp_deep⟩
    · have hinv' : StackInv V rest (x :: xs) :=
        { st_mem := fun u hu => hinv.st_mem u (List.mem_cons_of_mem _ hu)
          xs_mem := hinv.xs_mem
          xs_strict := hinv.xs_strict
          st_lt_xs := fun u hu y hy => hinv.st_lt_xs u (List.mem_cons_of_mem _ hu) y hy
          st_chain := (List.pairwise_cons.mp hinv.st_chain).2
          anc_on_st := fun y hy a ha hay hnotxs hanc_ay => by
            have ha_st := hinv.anc_on_st y hy a ha hay hnotxs hanc_ay
            rcases List.mem_cons.mp ha_st with rfl | ha_rest
            · exfalso
              have hxy : x ≤ y := by
                rcases List.mem_cons.mp hy with hyx | hy'
                · subst y; exact le_rfl
                · exact (hx_lt_xs y hy').le
              exact hanc (isAncestorOrEq_of_zOrder_between
                (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc_ay))
                htop_lt_x.le hxy)
            · exact ha_rest }
      exact ih2 hinv'

/-- Top-level vertical parent edges from a strictly Z-order sorted list `xs` of vertices `V`. -/
theorem parentEdgesAux_empty_spec {D : ℕ} {V : Finset (DiscPoint D)} (xs : List (ZOrderKey D))
    (hs : List.Pairwise (· < ·) xs) (hmem : ∀ x : ZOrderKey D, x ∈ xs ↔ x.pt ∈ V) :
    (∀ e ∈ (parentEdgesAux [] xs).ret,
      e.1 ∈ V ∧ e.2 ∈ V ∧ DiscPoint.IsAncestor e.1 e.2) ∧
    (∀ v ∈ V, (∃ a ∈ V, DiscPoint.IsAncestor a v) →
      ∃ p ∈ V, (p, v) ∈ (parentEdgesAux [] xs).ret ∧
        DiscPoint.IsAncestor p v ∧
        ∀ a ∈ V, DiscPoint.IsAncestor a v → DiscPoint.IsAncestorOrEq a p) := by
  have hinv : StackInv V [] xs :=
    { st_mem := fun _ h => absurd h (List.not_mem_nil)
      xs_mem := fun x hx => (hmem x).mp hx
      xs_strict := hs
      st_lt_xs := fun _ h => absurd h (List.not_mem_nil)
      st_chain := List.Pairwise.nil
      anc_on_st := fun _ _ a ha _ hnotxs _ =>
        absurd rfl (hnotxs ⟨a⟩ ((hmem ⟨a⟩).mpr ha)) }
  obtain ⟨hval, hcomp⟩ := parentEdgesAux_valid_and_complete [] xs hinv
  exact ⟨hval, fun v hv hex => hcomp ⟨v⟩ ((hmem ⟨v⟩).mpr hv) hex⟩

/-- LCA-closes a list `raw ⊆ subtree(root)` containing `root` in `O(m log m)` ticks, returning
a strictly Z-order sorted LCA-closed list `V_list` and its vertical parent edges. -/
def lcaCloseAndTreeEdgesM {D : ℕ} (root : DiscPoint D) (raw : List (DiscPoint D)) :
    TimeM ℕ (List (ZOrderKey D) × List (DiscPoint D × DiscPoint D)) := do
  let s1 ← TimeM.mergeSort (⟨root⟩ :: raw.map ZOrderKey.mk)
  let d1 ← dedupSortedM s1
  let lcas ← adjLCAsM d1
  let s2 ← TimeM.mergeSort (d1 ++ lcas)
  let Vlist ← dedupSortedM s2
  let vedges ← parentEdgesAux [] Vlist
  pure (Vlist, vedges)

theorem clog2_mul_le_add (a b : ℕ) :
    Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · rw [Nat.clog_le_iff_le_pow one_lt_two, pow_add]
      exact Nat.mul_le_mul (Nat.le_pow_clog one_lt_two a) (Nat.le_pow_clog one_lt_two b)

private def lcaCloseD1 {D : ℕ} (root : DiscPoint D) (raw : List (DiscPoint D)) :
    List (ZOrderKey D) :=
  (dedupSortedM (TimeM.mergeSort (⟨root⟩ :: raw.map ZOrderKey.mk)).ret).ret

private theorem lcaCloseAndTreeEdgesM_stage_lengths {D : ℕ} (root : DiscPoint D)
    (raw : List (DiscPoint D)) :
    let s1 := (TimeM.mergeSort (⟨root⟩ :: raw.map ZOrderKey.mk)).ret
    let d1 := lcaCloseD1 root raw
    let lcas := (adjLCAsM d1).ret
    let s2 := (TimeM.mergeSort (d1 ++ lcas)).ret
    let Vlist := (dedupSortedM s2).ret
    s1.length = raw.length + 1 ∧
    d1.length ≤ raw.length + 1 ∧
    lcas.length ≤ raw.length + 1 ∧
    (d1 ++ lcas).length ≤ 2 * (raw.length + 1) ∧
    s2.length ≤ 2 * (raw.length + 1) ∧
    Vlist.length ≤ 2 * (raw.length + 1) := by
  dsimp only [lcaCloseD1]
  have h1 : (TimeM.mergeSort (⟨root⟩ :: raw.map ZOrderKey.mk)).ret.length = raw.length + 1 := by
    simp
  have h2 : (dedupSortedM (TimeM.mergeSort (⟨root⟩ :: raw.map ZOrderKey.mk)).ret).ret.length ≤
      raw.length + 1 := (dedupSortedM_length_le _).trans h1.le
  have h3 : (adjLCAsM (lcaCloseD1 root raw)).ret.length ≤ raw.length + 1 :=
    (adjLCAsM_length_le _).trans (by dsimp only [lcaCloseD1]; omega)
  have h4 : (lcaCloseD1 root raw ++ (adjLCAsM (lcaCloseD1 root raw)).ret).length ≤
      2 * (raw.length + 1) := by
    rw [List.length_append]; dsimp only [lcaCloseD1] at h3 ⊢; omega
  have h5 : (TimeM.mergeSort (lcaCloseD1 root raw ++
      (adjLCAsM (lcaCloseD1 root raw)).ret)).ret.length ≤ 2 * (raw.length + 1) := by
    rw [TimeM.mergeSort_same_length]; exact h4
  have h6 : (dedupSortedM (TimeM.mergeSort (lcaCloseD1 root raw ++
      (adjLCAsM (lcaCloseD1 root raw)).ret)).ret).ret.length ≤ 2 * (raw.length + 1) :=
    (dedupSortedM_length_le _).trans h5
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem lcaCloseAndTreeEdgesM_length_le {D : ℕ} (root : DiscPoint D) (raw : List (DiscPoint D)) :
    (lcaCloseAndTreeEdgesM root raw).ret.1.length ≤ 2 * (raw.length + 1) ∧
    (lcaCloseAndTreeEdgesM root raw).ret.2.length ≤ 2 * (raw.length + 1) := by
  unfold lcaCloseAndTreeEdgesM
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  have hst := lcaCloseAndTreeEdgesM_stage_lengths root raw
  dsimp only [lcaCloseD1] at hst
  exact ⟨hst.2.2.2.2.2, (parentEdgesAux_length_le [] _).trans hst.2.2.2.2.2⟩

theorem lcaCloseAndTreeEdgesM_time {D : ℕ} (root : DiscPoint D) (raw : List (DiscPoint D)) :
    (lcaCloseAndTreeEdgesM root raw).time ≤
      12 * (raw.length + 1) * (Nat.clog 2 (raw.length + 2) + 2) := by
  unfold lcaCloseAndTreeEdgesM
  simp only [TimeM.time_bind, TimeM.time_pure, Nat.add_zero]
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := lcaCloseAndTreeEdgesM_stage_lengths root raw
  dsimp only [lcaCloseD1] at h1 h2 h4 h5 h6
  set m := raw.length
  set s1 := (TimeM.mergeSort (⟨root⟩ :: raw.map ZOrderKey.mk)).ret
  set d1 := (dedupSortedM s1).ret
  set lcas := (adjLCAsM d1).ret
  set s2 := (TimeM.mergeSort (d1 ++ lcas)).ret
  set Vlist := (dedupSortedM s2).ret
  set L := Nat.clog 2 (m + 2) + 2
  have hlog1 : Nat.clog 2 (m + 1) ≤ L := by
    have := Nat.clog_monotone 2 (show m + 1 ≤ m + 2 by omega); omega
  have hlog2 : Nat.clog 2 (2 * (m + 1)) ≤ L := by
    have := clog2_mul_le_add 2 (m + 1)
    have h2' : Nat.clog 2 2 = 1 := by decide
    have hm := Nat.clog_monotone 2 (show m + 1 ≤ m + 2 by omega)
    omega
  have ht1 : (TimeM.mergeSort (⟨root⟩ :: raw.map ZOrderKey.mk)).time ≤ (m + 1) * L := by
    have h := TimeM.mergeSort_time (⟨root⟩ :: raw.map ZOrderKey.mk)
    simp only [List.length_cons, List.length_map] at h
    exact h.trans (Nat.mul_le_mul_left _ hlog1)
  have ht2 : (dedupSortedM s1).time ≤ m + 1 := (dedupSortedM_time _).trans h1.le
  have ht3 : (adjLCAsM d1).time ≤ m + 1 := (adjLCAsM_time _).trans h2
  have ht4 : (TimeM.mergeSort (d1 ++ lcas)).time ≤ 2 * ((m + 1) * L) := by
    have h := TimeM.mergeSort_time (d1 ++ lcas)
    have h' := h.trans (Nat.mul_le_mul h4 ((Nat.clog_monotone 2 h4).trans hlog2))
    have : 2 * (m + 1) * L = 2 * ((m + 1) * L) := by ring
    omega
  have ht5 : (dedupSortedM s2).time ≤ 2 * (m + 1) := (dedupSortedM_time _).trans h5
  have ht6 : (parentEdgesAux [] Vlist).time ≤ 4 * (m + 1) := by
    have h := parentEdgesAux_time ([] : List (DiscPoint D)) Vlist
    simp only [List.length_nil, Nat.add_zero] at h
    omega
  have hL2 : 2 ≤ L := by omega
  have hmL : 2 * (m + 1) ≤ (m + 1) * L := by
    calc 2 * (m + 1) = (m + 1) * 2 := by ring
      _ ≤ (m + 1) * L := Nat.mul_le_mul_left _ hL2
  have hgoal : 12 * (m + 1) * L = 12 * ((m + 1) * L) := by ring
  rw [hgoal]
  omega

theorem lcaCloseAndTreeEdgesM_spec {D : ℕ} (root : DiscPoint D) (raw : List (DiscPoint D))
    (hraw : ∀ p ∈ raw, DiscPoint.IsAncestorOrEq root p) :
    let res := (lcaCloseAndTreeEdgesM root raw).ret
    let V := (res.1.map ZOrderKey.pt).toFinset
    List.Pairwise (· < ·) res.1 ∧
    (∀ x : ZOrderKey D, x ∈ res.1 ↔ x.pt ∈ V) ∧
    root ∈ V ∧
    (∀ p ∈ raw, p ∈ V) ∧
    (∀ v ∈ V, DiscPoint.IsAncestorOrEq root v) ∧
    (∀ a ∈ V, ∀ b ∈ V, ∀ c, cellLCA a b = some c → c ∈ V) ∧
    (∀ e ∈ res.2, e.1 ∈ V ∧ e.2 ∈ V ∧ DiscPoint.IsAncestor e.1 e.2) ∧
    (∀ v ∈ V, v ≠ root →
      ∃ p ∈ V, (p, v) ∈ res.2 ∧ DiscPoint.IsAncestor p v ∧
        ∀ a ∈ V, DiscPoint.IsAncestor a v → DiscPoint.IsAncestorOrEq a p) := by
  dsimp only
  unfold lcaCloseAndTreeEdgesM
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  set s1 := (TimeM.mergeSort (⟨root⟩ :: raw.map ZOrderKey.mk)).ret
  set d1 := (dedupSortedM s1).ret
  set lcas := (adjLCAsM d1).ret
  set s2 := (TimeM.mergeSort (d1 ++ lcas)).ret
  set Vlist := (dedupSortedM s2).ret
  set V := (Vlist.map ZOrderKey.pt).toFinset
  have hd1_strict : List.Pairwise (· < ·) d1 :=
    dedupSortedM_strictly_sorted _ (TimeM.mergeSort_sorted _)
  have hV_strict : List.Pairwise (· < ·) Vlist :=
    dedupSortedM_strictly_sorted _ (TimeM.mergeSort_sorted _)
  have hV_mem : ∀ x : ZOrderKey D, x ∈ Vlist ↔ x.pt ∈ V := by
    intro x
    simp only [V, List.mem_toFinset, List.mem_map]
    exact ⟨fun hx => ⟨x, hx, rfl⟩,
      fun ⟨y, hy, hye⟩ => by rwa [show x = y from ZOrderKey.ext hye.symm]⟩
  have hd1_sub : ∀ x ∈ d1, DiscPoint.IsAncestorOrEq root x.pt := by
    intro x hx
    rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_cons] at hx
    rcases hx with rfl | hm
    · exact DiscPoint.isAncestorOrEq_of_ancestor root 0
    · rw [List.mem_map] at hm
      obtain ⟨p, hp, rfl⟩ := hm
      exact hraw p hp
  have hroot_d1 : (⟨root⟩ : ZOrderKey D) ∈ d1 := by
    rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff]
    exact List.mem_cons_self ..
  have hraw_d1 : ∀ p ∈ raw, (⟨p⟩ : ZOrderKey D) ∈ d1 := by
    intro p hp
    rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_cons]
    right; exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have hroot_V : root ∈ V := by
    rw [← hV_mem ⟨root⟩, dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_append]
    exact Or.inl hroot_d1
  have hraw_V : ∀ p ∈ raw, p ∈ V := by
    intro p hp
    rw [← hV_mem ⟨p⟩, dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_append]
    exact Or.inl (hraw_d1 p hp)
  have hV_sub : ∀ v ∈ V, DiscPoint.IsAncestorOrEq root v := by
    intro v hv
    rw [← hV_mem ⟨v⟩, dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_append] at hv
    rcases hv with h1 | h2
    · exact hd1_sub ⟨v⟩ h1
    · rw [mem_adjLCAsM_iff] at h2
      obtain ⟨i, hi, hlca⟩ := h2
      obtain ⟨c, hc, hrc⟩ := cellLCA_of_common_ancestor
        (hd1_sub _ (List.getElem_mem (show i < d1.length by omega)))
        (hd1_sub _ (List.getElem_mem hi))
      rw [hlca] at hc; cases Option.some.inj hc; exact hrc
  have hV_lca : ∀ a ∈ V, ∀ b ∈ V, ∀ c, cellLCA a b = some c → c ∈ V := by
    intro a ha b hb c hc
    have hV_rep : ∀ u ∈ V, ∃ x ∈ d1, DiscPoint.IsAncestorOrEq u x.pt := by
      intro u hu
      rw [← hV_mem ⟨u⟩, dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_append] at hu
      rcases hu with h1 | h2
      · exact ⟨⟨u⟩, h1, DiscPoint.isAncestorOrEq_of_ancestor u 0⟩
      · rw [mem_adjLCAsM_iff] at h2
        obtain ⟨i, hi, hlca⟩ := h2
        exact ⟨d1[i], List.getElem_mem (by omega), (cellLCA_spec hlca).1⟩
    obtain ⟨x, hx, hax⟩ := hV_rep a ha
    obtain ⟨y, hy, hby⟩ := hV_rep b hb
    -- Either `c = a` or `c = b`, or `c` is an adjacent LCA of `d1`!
    by_cases hca : c = a
    · rwa [hca]
    · by_cases hcb : c = b
      · rwa [hcb]
      · have hspec := cellLCA_spec hc
        have hcx : DiscPoint.IsAncestorOrEq c x.pt := hspec.1.trans hax
        have hcy : DiscPoint.IsAncestorOrEq c y.pt := hspec.2.1.trans hby
        obtain ⟨l, hl, hcl⟩ := cellLCA_of_common_ancestor hcx hcy
        -- Show `l = c`! Since `l` is an ancestor of `x` and `y`, compare `l` with `a` and `b`
        have hl_eq_c : l = c := by
          have hspec_l := cellLCA_spec hl
          have hlt_a : a.level < c.level := by
            have := (DiscPoint.isAncestorOrEq_iff.mp hspec.1).1
            rcases eq_or_lt_of_le this with hlev | hlt
            · exfalso; apply hca
              have h0 : (c.level - a.level).toNat = 0 := by omega
              have h2 := (DiscPoint.isAncestorOrEq_iff.mp hspec.1).2
              rw [h0, DiscPoint.ancestor_zero] at h2; exact h2.symm
            · exact hlt
          have hlt_b : b.level < c.level := by
            have := (DiscPoint.isAncestorOrEq_iff.mp hspec.2.1).1
            rcases eq_or_lt_of_le this with hlev | hlt
            · exfalso; apply hcb
              have h0 : (c.level - b.level).toNat = 0 := by omega
              have h2 := (DiscPoint.isAncestorOrEq_iff.mp hspec.2.1).2
              rw [h0, DiscPoint.ancestor_zero] at h2; exact h2.symm
            · exact hlt
          -- Suppose for contradiction `l.level < c.level`: then `a` and `b` would have to be
          -- ancestors of `l`? Wait: `l` and `a` are both ancestors of `x`, `l` and `b` of `y`!
          have hle_lc : l.level ≤ c.level := (DiscPoint.isAncestorOrEq_iff.mp hcl).1
          rcases eq_or_lt_of_le hle_lc with hlev | hlt
          · have h0 : (c.level - l.level).toNat = 0 := by omega
            have h2 := (DiscPoint.isAncestorOrEq_iff.mp hcl).2
            rw [h0, DiscPoint.ancestor_zero] at h2; exact h2
          · exfalso
            -- Compare `l` with `a` and `b` using common descendants `x` and `y`.
            have anc_of_desc : ∀ {d u v : DiscPoint D},
                DiscPoint.IsAncestorOrEq u d → DiscPoint.IsAncestorOrEq v d →
                u.level ≤ v.level → DiscPoint.IsAncestorOrEq v u := by
              intro d u v hu hv hle
              obtain ⟨hu1, hu2⟩ := DiscPoint.isAncestorOrEq_iff.mp hu
              obtain ⟨hv1, hv2⟩ := DiscPoint.isAncestorOrEq_iff.mp hv
              rw [DiscPoint.isAncestorOrEq_iff]
              refine ⟨hle, ?_⟩
              have hsum : (u.level - d.level).toNat + (v.level - u.level).toNat =
                  (v.level - d.level).toNat := by omega
              rw [← hsum, DiscPoint.ancestor_add, hu2] at hv2
              exact hv2
            by_cases hal : a.level ≤ l.level
            · by_cases hbl : b.level ≤ l.level
              · have hla := anc_of_desc hax hspec_l.1 hal
                have hlb := anc_of_desc hby hspec_l.2.1 hbl
                have hlc := hspec.2.2 l hla hlb
                have := (DiscPoint.isAncestorOrEq_iff.mp hlc).1
                omega
              · push Not at hbl
                have hbl' : DiscPoint.IsAncestorOrEq b l := anc_of_desc hspec_l.2.1 hby hbl.le
                have hba : DiscPoint.IsAncestorOrEq b a :=
                  hbl'.trans (anc_of_desc hax hspec_l.1 hal)
                have hcb' : c = b := by
                  have hbc := hspec.2.2 b hba (DiscPoint.isAncestorOrEq_of_ancestor b 0)
                  have := (DiscPoint.isAncestorOrEq_iff.mp hbc).1; omega
                exact hcb hcb'
            · push Not at hal
              have hal' : DiscPoint.IsAncestorOrEq a l := anc_of_desc hspec_l.1 hax hal.le
              have hay : DiscPoint.IsAncestorOrEq a y.pt := hal'.trans hspec_l.2.1
              rcases le_or_gt a.level b.level with hab | hba
              · have hba' : DiscPoint.IsAncestorOrEq b a := anc_of_desc hay hby hab
                have hbc := hspec.2.2 b hba' (DiscPoint.isAncestorOrEq_of_ancestor b 0)
                have := (DiscPoint.isAncestorOrEq_iff.mp hbc).1; omega
              · have hab' : DiscPoint.IsAncestorOrEq a b := anc_of_desc hby hay hba.le
                have hac := hspec.2.2 a (DiscPoint.isAncestorOrEq_of_ancestor a 0) hab'
                have := (DiscPoint.isAncestorOrEq_iff.mp hac).1; omega
        subst hl_eq_c
        -- Now `cellLCA x.pt y.pt = some l`, with `x, y ∈ d1`!
        have hd1_sorted : List.Pairwise (· ≤ ·) d1 := hd1_strict.imp (fun h => le_of_lt h)
        rcases exists_adjacent_lca_of_sorted d1 hd1_sorted hd1_sub hx hy hl with
          rfl | rfl | ⟨i, hi, hlca_adj⟩
        · rw [← hV_mem x, dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_append]
          exact Or.inl hx
        · rw [← hV_mem y, dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_append]
          exact Or.inl hy
        · rw [← hV_mem ⟨l⟩, dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_append]
          right
          rw [mem_adjLCAsM_iff]
          exact ⟨i, hi, hlca_adj⟩
  obtain ⟨hval, hcomp⟩ := parentEdgesAux_empty_spec Vlist hV_strict hV_mem
  refine ⟨hV_strict, hV_mem, hroot_V, hraw_V, hV_sub, hV_lca, hval, fun v hv hne => ?_⟩
  have hrv : DiscPoint.IsAncestor root v :=
    (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp (hV_sub v hv)).resolve_left hne.symm
  exact hcomp v hv ⟨root, hroot_V, hrv⟩

/-! ### Multi-orthant quadtree forest and Case-1 / Case-2 bridge enumeration -/

/-- Filters a list of points to those lying in `subtree(r)` (`≤ pts.length` ticks). -/
def filterSubtreeM {D : ℕ} (r : DiscPoint D) :
    List (DiscPoint D) → TimeM ℕ (List (DiscPoint D))
  | [] => pure []
  | p :: ps => do
    TimeM.tick 1
    let rest ← filterSubtreeM r ps
    if DiscPoint.IsAncestorOrEq r p then pure (p :: rest) else pure rest

theorem filterSubtreeM_ret {D : ℕ} (r : DiscPoint D) (pts : List (DiscPoint D)) :
    (filterSubtreeM r pts).ret = pts.filter (fun p => decide (DiscPoint.IsAncestorOrEq r p)) := by
  induction pts with
  | nil => simp [filterSubtreeM]
  | cons p ps ih =>
    simp only [filterSubtreeM, TimeM.ret_bind, List.filter_cons, ih]
    by_cases h : DiscPoint.IsAncestorOrEq r p <;> simp [h]

theorem filterSubtreeM_time {D : ℕ} (r : DiscPoint D) (pts : List (DiscPoint D)) :
    (filterSubtreeM r pts).time ≤ pts.length := by
  induction pts with
  | nil => simp [filterSubtreeM]
  | cons p ps ih =>
    simp only [filterSubtreeM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs <;> simp only [TimeM.time_pure] <;> omega

/-- Finds the first quadtree in `trees` whose root is an ancestor-or-equal of `x`
(`≤ trees.length` ticks). -/
def findTreeM {D : ℕ} (x : DiscPoint D) :
    List (CompressedQuadtree D) → TimeM ℕ (Option (CompressedQuadtree D))
  | [] => pure none
  | T :: rest => do
    TimeM.tick 1
    if DiscPoint.IsAncestorOrEq T.root x then pure (some T)
    else findTreeM x rest

theorem findTreeM_time {D : ℕ} (x : DiscPoint D) (trees : List (CompressedQuadtree D)) :
    (findTreeM x trees).time ≤ trees.length := by
  induction trees with
  | nil => simp [findTreeM]
  | cons T rest ih =>
    simp only [findTreeM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp only [TimeM.time_pure]; omega
    · omega

theorem findTreeM_eq_some_of_unique {D : ℕ} {x : DiscPoint D} {trees : List (CompressedQuadtree D)}
    {T : CompressedQuadtree D} (hT : T ∈ trees) (hanc : DiscPoint.IsAncestorOrEq T.root x)
    (huniq : ∀ T' ∈ trees, DiscPoint.IsAncestorOrEq T'.root x → T' = T) :
    (findTreeM x trees).ret = some T := by
  induction trees with
  | nil => cases hT
  | cons T₀ rest ih =>
    simp only [findTreeM, TimeM.ret_bind]
    split_ifs with h0
    · have heq := huniq T₀ (List.mem_cons_self ..) h0
      subst heq; rfl
    · rcases List.mem_cons.mp hT with rfl | hT'
      · exact absurd hanc h0
      · exact ih hT' (fun T' h' => huniq T' (List.mem_cons_of_mem _ h'))

theorem findTreeM_mem_of_some {D : ℕ} {x : DiscPoint D} {trees : List (CompressedQuadtree D)}
    {T : CompressedQuadtree D} (h : (findTreeM x trees).ret = some T) :
    T ∈ trees ∧ DiscPoint.IsAncestorOrEq T.root x := by
  induction trees with
  | nil => simp [findTreeM] at h
  | cons T₀ rest ih =>
    simp only [findTreeM, TimeM.ret_bind] at h
    split_ifs at h with h0
    · simp only [TimeM.ret_pure, Option.some.injEq] at h
      subst h; exact ⟨List.mem_cons_self .., h0⟩
    · obtain ⟨hm, ha⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, ha⟩

/-- Case-1 bridges for one node `u` of `T₁` over candidate horizontal neighbors `nbrs`. -/
def case1NeighborsM {D : ℕ} (trees : List (CompressedQuadtree D)) (T₁ : CompressedQuadtree D)
    (u : DiscPoint D) : List (DiscPoint D) → TimeM ℕ (List (DiscPoint D × DiscPoint D))
  | [] => pure []
  | v :: vs => do
    let rest ← case1NeighborsM trees T₁ u vs
    let oT₂ ← findTreeM v trees
    match oT₂ with
    | none => pure rest
    | some T₂ =>
      let b₁ ← T₁.subtreePointsNonemptyM u
      let b₂ ← T₂.subtreePointsNonemptyM v
      if b₁ && b₂ then pure ((u, v) :: rest) else pure rest

/-- Case-2 bridges for one compressed node `ν₁` (with compressed child `c₁`) over horizontal
neighbors `w₂ ∈ ν₁.horizNeighborFinset`. -/
noncomputable def case2NeighborsM {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ : CompressedQuadtree D) (c₁ : DiscPoint D) :
    List (DiscPoint D) → TimeM ℕ (List (DiscPoint D × DiscPoint D))
  | [] => pure []
  | w₂ :: ws => do
    let rest ← case2NeighborsM trees T₁ c₁ ws
    let oT₂ ← findTreeM w₂ trees
    match oT₂ with
    | none => pure rest
    | some T₂ =>
      let oν₂ ← T₂.cellQueryUpperM w₂
      match oν₂ with
      | none => pure rest
      | some ν₂ =>
        let cnt₂ ← countNonemptyChildrenPointsM T₂ ν₂
        if cnt₂ = 1 then
          let oc₂ ← succStrictInSortedM T₂.sortedNodes ⟨ν₂⟩
          match oc₂ with
          | none => pure rest
          | some c₂ =>
            TimeM.tick 1
            let a := bridgeLeft c₁ c₂
            let b := bridgeRight c₁ c₂
            if DiscPoint.IsHorizNeighbor a b ∧
                DiscPoint.IsAncestorOrEq T₁.root a ∧
                DiscPoint.IsAncestorOrEq T₂.root b then
              pure ((a, b) :: rest)
            else pure rest
        else pure rest

/-! ### Correctness and complexity lemmas for the sub-loops -/

theorem case1NeighborsM_length_le {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ : CompressedQuadtree D) (u : DiscPoint D) (vs : List (DiscPoint D)) :
    (case1NeighborsM trees T₁ u vs).ret.length ≤ vs.length := by
  induction vs with
  | nil => simp [case1NeighborsM]
  | cons v vs ih =>
    simp only [case1NeighborsM, TimeM.ret_bind, List.length_cons]
    cases (findTreeM v trees).ret with
    | none => simp only [TimeM.ret_pure]; omega
    | some T₂ =>
      simp only [TimeM.ret_bind]
      split_ifs <;> simp only [TimeM.ret_pure, List.length_cons] <;> omega

theorem case1NeighborsM_time {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ : CompressedQuadtree D) (u : DiscPoint D) (vs : List (DiscPoint D)) (n : ℕ)
    (hpts : ∀ T ∈ trees, T.points.card ≤ n) (hT1 : T₁.points.card ≤ n) :
    (case1NeighborsM trees T₁ u vs).time ≤
      vs.length * (trees.length + 2 * Nat.clog 2 (n + 1)) := by
  induction vs with
  | nil => simp [case1NeighborsM]
  | cons v vs ih =>
    simp only [case1NeighborsM, TimeM.time_bind, List.length_cons]
    have hf := findTreeM_time v trees
    cases hfind : (findTreeM v trees).ret with
    | none =>
      simp only [TimeM.time_pure]
      have : (vs.length + 1) * (trees.length + 2 * Nat.clog 2 (n + 1)) =
          vs.length * (trees.length + 2 * Nat.clog 2 (n + 1)) +
          (trees.length + 2 * Nat.clog 2 (n + 1)) := by ring
      omega
    | some T₂ =>
      have hT2 : T₂ ∈ trees := (findTreeM_mem_of_some hfind).1
      have ht1 : (T₁.subtreePointsNonemptyM u).time ≤ Nat.clog 2 (n + 1) :=
        (T₁.subtreePointsNonemptyM_time u).trans (Nat.clog_monotone 2 (by omega))
      have ht2 : (T₂.subtreePointsNonemptyM v).time ≤ Nat.clog 2 (n + 1) :=
        (T₂.subtreePointsNonemptyM_time v).trans
          (Nat.clog_monotone 2 (by have := hpts T₂ hT2; omega))
      simp only [TimeM.time_bind]
      have hstep : (vs.length + 1) * (trees.length + 2 * Nat.clog 2 (n + 1)) =
          vs.length * (trees.length + 2 * Nat.clog 2 (n + 1)) +
          (trees.length + 2 * Nat.clog 2 (n + 1)) := by ring
      split_ifs <;> simp only [TimeM.time_pure] <;> omega

theorem case1NeighborsM_valid {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ : CompressedQuadtree D) (u : DiscPoint D) (vs : List (DiscPoint D))
    (hu : DiscPoint.IsAncestorOrEq T₁.root u)
    (hvs : ∀ v ∈ vs, DiscPoint.IsHorizNeighbor u v) :
    ∀ e ∈ (case1NeighborsM trees T₁ u vs).ret,
      DiscPoint.IsHorizNeighbor e.1 e.2 ∧
      DiscPoint.IsAncestorOrEq T₁.root e.1 ∧
      ∃ T₂ ∈ trees, DiscPoint.IsAncestorOrEq T₂.root e.2 := by
  induction vs with
  | nil => simp [case1NeighborsM]
  | cons v vs ih =>
    intro e he
    simp only [case1NeighborsM, TimeM.ret_bind] at he
    cases hfind : (findTreeM v trees).ret with
    | none =>
      rw [hfind] at he; simp only [TimeM.ret_pure] at he
      exact ih (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) e he
    | some T₂ =>
      rw [hfind] at he; simp only [TimeM.ret_bind] at he
      split_ifs at he with hb
      · simp only [TimeM.ret_pure, List.mem_cons] at he
        rcases he with rfl | he'
        · exact ⟨hvs v (List.mem_cons_self ..), hu, T₂, findTreeM_mem_of_some hfind⟩
        · exact ih (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) e he'
      · simp only [TimeM.ret_pure] at he
        exact ih (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) e he

theorem case1NeighborsM_mem {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ T₂ : CompressedQuadtree D) (u v : DiscPoint D) (vs : List (DiscPoint D))
    (hv : v ∈ vs) (hfind : (findTreeM v trees).ret = some T₂)
    (h1 : ∃ p ∈ T₁.points, DiscPoint.IsAncestorOrEq u p)
    (h2 : ∃ q ∈ T₂.points, DiscPoint.IsAncestorOrEq v q) :
    (u, v) ∈ (case1NeighborsM trees T₁ u vs).ret := by
  induction vs with
  | nil => cases hv
  | cons w ws ih =>
    simp only [case1NeighborsM, TimeM.ret_bind]
    rcases List.mem_cons.mp hv with rfl | hv'
    · rw [hfind]
      simp only [TimeM.ret_bind, (T₁.subtreePointsNonemptyM_correct u).mpr h1,
        (T₂.subtreePointsNonemptyM_correct v).mpr h2, Bool.and_self, ↓reduceIte,
        TimeM.ret_pure, List.mem_cons, true_or]
    · have hm := ih hv'
      cases (findTreeM w trees).ret with
      | none => simpa using hm
      | some T' =>
        simp only [TimeM.ret_bind]
        split_ifs <;> simp [hm]

theorem case2NeighborsM_length_le {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ : CompressedQuadtree D) (c₁ : DiscPoint D) (ws : List (DiscPoint D)) :
    (case2NeighborsM trees T₁ c₁ ws).ret.length ≤ ws.length := by
  induction ws with
  | nil => simp [case2NeighborsM]
  | cons w ws ih =>
    simp only [case2NeighborsM, TimeM.ret_bind, List.length_cons]
    cases (findTreeM w trees).ret with
    | none => simp only [TimeM.ret_pure]; omega
    | some T₂ =>
      simp only [TimeM.ret_bind]
      cases (T₂.cellQueryUpperM w).ret with
      | none => simp only [TimeM.ret_pure]; omega
      | some ν₂ =>
        simp only [TimeM.ret_bind]
        split_ifs
        · simp only [TimeM.ret_bind]
          cases (succStrictInSortedM T₂.sortedNodes ⟨ν₂⟩).ret with
          | none => simp only [TimeM.ret_pure]; omega
          | some c₂ =>
            dsimp only
            simp only [TimeM.ret_bind]
            split_ifs <;> simp only [TimeM.ret_pure, List.length_cons] <;> omega
        · simp only [TimeM.ret_pure]; omega

theorem case2NeighborsM_time {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ : CompressedQuadtree D) (c₁ : DiscPoint D) (ws : List (DiscPoint D)) (n L : ℕ)
    (hpts : ∀ T ∈ trees, T.points.card ≤ n)
    (hlogN : ∀ T ∈ trees, Nat.clog 2 (T.nodes.card + 1) ≤ L)
    (hlogP : Nat.clog 2 (n + 1) ≤ L) :
    (case2NeighborsM trees T₁ c₁ ws).time ≤
      ws.length * (trees.length + (2 ^ (D - 1) + 3) * L + 2) := by
  induction ws with
  | nil => simp [case2NeighborsM]
  | cons w ws ih =>
    simp only [case2NeighborsM, TimeM.time_bind, List.length_cons]
    have hf := findTreeM_time w trees
    have hmul : (2 ^ (D - 1) + 3) * L = 2 ^ (D - 1) * L + 3 * L := by ring
    have hstep : (ws.length + 1) * (trees.length + (2 ^ (D - 1) + 3) * L + 2) =
        ws.length * (trees.length + (2 ^ (D - 1) + 3) * L + 2) +
        (trees.length + (2 ^ (D - 1) + 3) * L + 2) := by ring
    cases hfind : (findTreeM w trees).ret with
    | none => simp only [TimeM.time_pure]; omega
    | some T₂ =>
      have hT2 := (findTreeM_mem_of_some hfind).1
      have hq : (T₂.cellQueryUpperM w).time ≤ 2 * L + 1 := by
        have := T₂.cellQueryUpperM_time w; have := hlogN T₂ hT2; omega
      simp only [TimeM.time_bind]
      cases (T₂.cellQueryUpperM w).ret with
      | none => simp only [TimeM.time_pure]; omega
      | some ν₂ =>
        simp only [TimeM.time_bind]
        have hcnt : (countNonemptyChildrenPointsM T₂ ν₂).time ≤ 2 ^ (D - 1) * L :=
          (countNonemptyChildrenPointsM_time T₂ ν₂).trans
            (Nat.mul_le_mul_left _
              ((Nat.clog_monotone 2 (by have := hpts T₂ hT2; omega)).trans hlogP))
        split_ifs
        · simp only [TimeM.time_bind]
          have hsucc : (succStrictInSortedM T₂.sortedNodes ⟨ν₂⟩).time ≤ L := by
            have := succStrictInSortedM_time T₂.sortedNodes ⟨ν₂⟩
            rw [T₂.sortedNodes_size] at this
            exact this.trans (hlogN T₂ hT2)
          cases (succStrictInSortedM T₂.sortedNodes ⟨ν₂⟩).ret with
          | none => simp only [TimeM.time_pure]; omega
          | some c₂ =>
            dsimp only
            simp only [TimeM.time_bind, TimeM.time_tick]
            split_ifs <;> simp only [TimeM.time_pure] <;> omega
        · simp only [TimeM.time_pure]; omega

theorem case2NeighborsM_valid {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ : CompressedQuadtree D) (c₁ : DiscPoint D) (ws : List (DiscPoint D)) :
    ∀ e ∈ (case2NeighborsM trees T₁ c₁ ws).ret,
      DiscPoint.IsHorizNeighbor e.1 e.2 ∧
      DiscPoint.IsAncestorOrEq T₁.root e.1 ∧
      ∃ T₂ ∈ trees, DiscPoint.IsAncestorOrEq T₂.root e.2 := by
  induction ws with
  | nil => simp [case2NeighborsM]
  | cons w ws ih =>
    intro e he
    simp only [case2NeighborsM, TimeM.ret_bind] at he
    cases hfind : (findTreeM w trees).ret with
    | none => rw [hfind] at he; simp only [TimeM.ret_pure] at he; exact ih e he
    | some T₂ =>
      rw [hfind] at he; simp only [TimeM.ret_bind] at he
      cases hq : (T₂.cellQueryUpperM w).ret with
      | none => rw [hq] at he; simp only [TimeM.ret_pure] at he; exact ih e he
      | some ν₂ =>
        rw [hq] at he; simp only [TimeM.ret_bind] at he
        split_ifs at he
        · simp only [TimeM.ret_bind] at he
          cases hs : (succStrictInSortedM T₂.sortedNodes ⟨ν₂⟩).ret with
          | none => rw [hs] at he; simp only [TimeM.ret_pure] at he; exact ih e he
          | some c₂ =>
            rw [hs] at he; dsimp only at he; simp only [TimeM.ret_bind] at he
            split_ifs at he with hcond
            · simp only [TimeM.ret_pure, List.mem_cons] at he
              rcases he with rfl | he'
              · exact ⟨hcond.1, hcond.2.1, T₂, (findTreeM_mem_of_some hfind).1, hcond.2.2⟩
              · exact ih e he'
            · simp only [TimeM.ret_pure] at he; exact ih e he
        · simp only [TimeM.ret_pure] at he; exact ih e he

theorem case2NeighborsM_mem {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ T₂ : CompressedQuadtree D) (c₁ ν₂ : DiscPoint D) (w₂ : DiscPoint D)
    (ws : List (DiscPoint D)) (hw : w₂ ∈ ws) (hfind : (findTreeM w₂ trees).ret = some T₂)
    (hq : (T₂.cellQueryUpperM w₂).ret = some ν₂) (hcomp₂ : T₂.IsCompressed ν₂)
    (hcond : DiscPoint.IsHorizNeighbor (bridgeLeft c₁ (T₂.compChild ν₂))
        (bridgeRight c₁ (T₂.compChild ν₂)) ∧
      DiscPoint.IsAncestorOrEq T₁.root (bridgeLeft c₁ (T₂.compChild ν₂)) ∧
      DiscPoint.IsAncestorOrEq T₂.root (bridgeRight c₁ (T₂.compChild ν₂))) :
    (bridgeLeft c₁ (T₂.compChild ν₂), bridgeRight c₁ (T₂.compChild ν₂)) ∈
      (case2NeighborsM trees T₁ c₁ ws).ret := by
  induction ws with
  | nil => cases hw
  | cons w ws ih =>
    simp only [case2NeighborsM, TimeM.ret_bind]
    rcases List.mem_cons.mp hw with rfl | hw'
    · obtain ⟨hν₂_mem, hν₂_cnt⟩ := (T₂.isCompressed_iff ν₂).mp hcomp₂
      rw [hfind]
      simp only [TimeM.ret_bind, hq, countNonemptyChildrenPointsM_eq T₂ hν₂_mem, hν₂_cnt,
        ↓reduceIte, succStrictInSortedM_eq_compChild T₂ hcomp₂, hcond, and_self,
        TimeM.ret_pure, List.mem_cons, true_or]
    · have hm := ih hw'
      cases (findTreeM w trees).ret with
      | none => simpa using hm
      | some T' =>
        simp only [TimeM.ret_bind]
        cases (T'.cellQueryUpperM w).ret with
        | none => simpa using hm
        | some ν' =>
          simp only [TimeM.ret_bind]
          split_ifs
          · simp only [TimeM.ret_bind]
            cases (succStrictInSortedM T'.sortedNodes ⟨ν'⟩).ret with
            | none => simpa using hm
            | some c' =>
              dsimp only
              simp only [TimeM.ret_bind]
              split_ifs <;> simp [hm]
          · simpa using hm

/-! ### Key discrete bridge classification lemma (Case 1 vs Case 2) -/

theorem bridge_eq_compChild_bridge {D : ℕ} {p q c₁ c₂ : DiscPoint D}
    (hc1p : DiscPoint.IsAncestorOrEq c₁ p) (hc2q : DiscPoint.IsAncestorOrEq c₂ q)
    (hu_c1 : DiscPoint.IsAncestor (bridgeLeft p q) c₁)
    (hv_c2 : DiscPoint.IsAncestor (bridgeRight p q) c₂) :
    bridgeLeft c₁ c₂ = bridgeLeft p q ∧ bridgeRight c₁ c₂ = bridgeRight p q := by
  have hu_lev : c₁.level < bridgeLevel p q := by
    have := (DiscPoint.isAncestor_iff_level_lt.mp hu_c1).1; simpa using this
  have hv_lev : c₂.level < bridgeLevel p q := by
    have := (DiscPoint.isAncestor_iff_level_lt.mp hv_c2).1; simpa using this
  have h1 := (DiscPoint.isAncestor_iff_level_lt.mp hu_c1).2
  have h2 := (DiscPoint.isAncestor_iff_level_lt.mp hv_c2).2
  simp only [bridgeLeft_level, bridgeRight_level] at h1 h2
  have hbl_le : bridgeLevel c₁ c₂ ≤ bridgeLevel p q := by
    apply bridgeLevel_le_of_horizDist_le_one hu_lev.le hv_lev.le
    rw [h1, h2]
    exact bridgeLeft_horizDist_bridgeRight_le_one p q
  have hbl_ge : bridgeLevel p q ≤ bridgeLevel c₁ c₂ := by
    set L := bridgeLevel c₁ c₂
    have hpL : p.level ≤ L :=
      ((DiscPoint.isAncestorOrEq_iff.mp hc1p).1).trans (le_bridgeLevel_left c₁ c₂)
    have hqL : q.level ≤ L :=
      ((DiscPoint.isAncestorOrEq_iff.mp hc2q).1).trans (le_bridgeLevel_right c₁ c₂)
    apply bridgeLevel_le_of_horizDist_le_one hpL hqL
    have hap : p.ancestor (L - p.level).toNat = bridgeLeft c₁ c₂ := by
      have hp1 := DiscPoint.isAncestorOrEq_iff.mp hc1p
      have hsum : (c₁.level - p.level).toNat + (L - c₁.level).toNat = (L - p.level).toNat := by
        have := le_bridgeLevel_left c₁ c₂; omega
      rw [← hsum, DiscPoint.ancestor_add, hp1.2, ← bridgeLeft_eq]
    have haq : q.ancestor (L - q.level).toNat = bridgeRight c₁ c₂ := by
      have hq1 := DiscPoint.isAncestorOrEq_iff.mp hc2q
      have hsum : (c₂.level - q.level).toNat + (L - c₂.level).toNat = (L - q.level).toNat := by
        have := le_bridgeLevel_right c₁ c₂; omega
      rw [← hsum, DiscPoint.ancestor_add, hq1.2, ← bridgeRight_eq]
    rw [hap, haq]
    exact bridgeLeft_horizDist_bridgeRight_le_one c₁ c₂
  have hbl_eq : bridgeLevel c₁ c₂ = bridgeLevel p q := le_antisymm hbl_le hbl_ge
  rw [bridgeLeft_eq, bridgeRight_eq, hbl_eq]
  exact ⟨h1, h2⟩

/-! ### The `DiscreteSpanner` structure and full `TimeM ℕ` construction -/

/-- A 2-additive spanner `S` for a finite nonempty point set `P ⊆ 𝔹^D` (`main.tex:899-953`),
realized as a `SimpleGraph.WeightedGraph` on `vertices ⊇ P` with edge weight `d1`, together with
the forest of LCA-closed orthant trees and horizontal bridge edges (directly reused by Section 7's
$k$-TC-spanner construction). -/
structure DiscreteSpanner {D : ℕ} (P : Finset (DiscPoint D)) where
  /-- Full vertex set `V ⊇ P` (`P` plus Steiner vertices). -/
  vertices : Finset (DiscPoint D)
  /-- Every input point lies in `vertices`. -/
  points_subset : P ⊆ vertices
  /-- Undirected edge set of `S`. -/
  edges : Finset (Sym2 (DiscPoint D))
  /-- Every edge connects two distinct vertices of `vertices`. -/
  edges_valid : ∀ u v, s(u, v) ∈ edges → u ∈ vertices ∧ v ∈ vertices ∧ u ≠ v
  /-- Genuine `SimpleGraph.WeightedGraph` on `{ v // v ∈ vertices }` with weight `d1`. -/
  weightedGraph : SimpleGraph.WeightedGraph { v : DiscPoint D // v ∈ vertices }
  /-- Adjacency in `weightedGraph.graph` matches `edges`. -/
  adj_iff : ∀ u v : { v : DiscPoint D // v ∈ vertices },
    weightedGraph.graph.Adj u v ↔ s(u.1, v.1) ∈ edges
  /-- Every edge `uv` has weight `d1 u v`. -/
  weight_eq : ∀ u v : { v : DiscPoint D // v ∈ vertices },
    weightedGraph.graph.Adj u v → weightedGraph.weight s(u, v) = (d1 u.1 v.1 : ℝ)
  /-- Bounding level `M` of the multi-orthant forest. -/
  rootLevel : ℤ
  /-- Non-empty orthant roots at level `rootLevel`. -/
  activeRoots : Finset (DiscPoint D)
  /-- Active roots form a subset of `orthantRoots D rootLevel`. -/
  activeRoots_subset : activeRoots ⊆ orthantRoots D rootLevel
  /-- Every active root is a vertex of `S`. -/
  activeRoots_subset_vertices : activeRoots ⊆ vertices
  /-- Every vertex of `S` lies in `subtree(r)` for some `r ∈ activeRoots`. -/
  vertices_cover : ∀ v ∈ vertices, ∃ r ∈ activeRoots, DiscPoint.IsAncestorOrEq r v
  /-- Each orthant's vertex set `V_r` is closed under pairwise LCAs. -/
  orthant_lca_closed : ∀ r ∈ activeRoots, ∀ u ∈ vertices, ∀ v ∈ vertices,
    DiscPoint.IsAncestorOrEq r u → DiscPoint.IsAncestorOrEq r v →
    ∀ c, cellLCA u v = some c → c ∈ vertices
  /-- Horizontal edges of `S` (subset of `edges` whose endpoints are horizontal neighbors). -/
  horizEdges : Finset (Sym2 (DiscPoint D))
  /-- Horizontal edges are edges of `S`. -/
  horizEdges_subset : horizEdges ⊆ edges
  /-- Every horizontal edge joins horizontal neighbors. -/
  horizEdges_valid : ∀ u v, s(u, v) ∈ horizEdges → DiscPoint.IsHorizNeighbor u v
  /-- Distinct active roots are joined by horizontal edges. -/
  activeRoots_horiz : ∀ r₁ ∈ activeRoots, ∀ r₂ ∈ activeRoots, r₁ ≠ r₂ → s(r₁, r₂) ∈ horizEdges
  /-- Every incomparable pair `p, q ∈ P` has its bridge in `horizEdges`. -/
  bridge_mem_horizEdges : ∀ p ∈ P, ∀ q ∈ P,
    ¬ DiscPoint.IsAncestorOrEq q p → ¬ DiscPoint.IsAncestorOrEq p q →
    s(bridgeLeft p q, bridgeRight p q) ∈ horizEdges
  /-- Every ancestor pair `u ≤_anc v` in `vertices` has a vertical walk of length `d1 v u`. -/
  vertical_walk : ∀ u v : { x : DiscPoint D // x ∈ vertices },
    DiscPoint.IsAncestorOrEq u.1 v.1 →
    ∃ w : weightedGraph.graph.Walk v u,
      SimpleGraph.walkLength weightedGraph.weight w = (d1 v.1 u.1 : ℝ)

/-! ### Proposition `prop:spannererror` (`main.tex:899-902`) -/

/-- Any walk in a `DiscreteSpanner` has length at least `d1 u v` (by triangle inequality). -/
theorem discreteSpanner_d1_le_walkLength {D : ℕ} {P : Finset (DiscPoint D)}
    (S : DiscreteSpanner P) {u v : { x : DiscPoint D // x ∈ S.vertices }}
    (w : S.weightedGraph.graph.Walk u v) :
    (d1 u.1 v.1 : ℝ) ≤ SimpleGraph.walkLength S.weightedGraph.weight w := by
  induction w with
  | nil => simp
  | cons h w ih =>
    rename_i a b c
    rw [SimpleGraph.walkLength_cons, S.weight_eq a b h]
    have htri : (d1 a.1 c.1 : ℝ) ≤ (d1 a.1 b.1 : ℝ) + (d1 b.1 c.1 : ℝ) := by
      exact_mod_cast d1_triangle a.1 b.1 c.1
    linarith

/-- Shortest-path distance in `S` is always bounded below by `d1`. -/
theorem discreteSpanner_d1_le_vertexDist {D : ℕ} {P : Finset (DiscPoint D)}
    (S : DiscreteSpanner P) (u v : { x : DiscPoint D // x ∈ S.vertices }) :
    (d1 u.1 v.1 : ℝ) ≤ SimpleGraph.vertexDist S.weightedGraph.graph S.weightedGraph.weight u v := by
  obtain ⟨w, -, hw⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
    S.weightedGraph.weight_nonneg (S.weightedGraph.connected u v)
  rw [← hw]
  exact discreteSpanner_d1_le_walkLength S w

/-- Every pair `p, q ∈ P` is connected in `S` by a walk of exact length `d2 p q`. -/
theorem discreteSpanner_exists_walk_eq_d2 {D : ℕ} {P : Finset (DiscPoint D)}
    (S : DiscreteSpanner P) {p q : DiscPoint D} (hp : p ∈ P) (hq : q ∈ P) :
    ∃ w : S.weightedGraph.graph.Walk ⟨p, S.points_subset hp⟩ ⟨q, S.points_subset hq⟩,
      SimpleGraph.walkLength S.weightedGraph.weight w = (d2 p q : ℝ) := by
  by_cases hqp : DiscPoint.IsAncestorOrEq q p
  · obtain ⟨w, hw⟩ := S.vertical_walk ⟨q, S.points_subset hq⟩ ⟨p, S.points_subset hp⟩ hqp
    refine ⟨w, hw.trans ?_⟩
    rw [d1_of_isAncestorOrEq hqp, d2_of_isAncestorOrEq hqp]
  · by_cases hpq : DiscPoint.IsAncestorOrEq p q
    · obtain ⟨w, hw⟩ := S.vertical_walk ⟨p, S.points_subset hp⟩ ⟨q, S.points_subset hq⟩ hpq
      refine ⟨w.reverse, (SimpleGraph.walkLength_reverse _ w).trans (hw.trans ?_)⟩
      rw [d1_of_isAncestorOrEq hpq, d2_comm, d2_of_isAncestorOrEq hpq]
    · have hbr := S.bridge_mem_horizEdges p hp q hq hqp hpq
      have hbr_e := S.horizEdges_subset hbr
      have hval := S.edges_valid _ _ hbr_e
      set u : { x : DiscPoint D // x ∈ S.vertices } := ⟨bridgeLeft p q, hval.1⟩
      set v : { x : DiscPoint D // x ∈ S.vertices } := ⟨bridgeRight p q, hval.2.1⟩
      obtain ⟨w1, hw1⟩ := S.vertical_walk u ⟨p, S.points_subset hp⟩ (bridgeLeft_isAncestorOrEq p q)
      obtain ⟨w2, hw2⟩ := S.vertical_walk v ⟨q, S.points_subset hq⟩ (bridgeRight_isAncestorOrEq p q)
      have hadj : S.weightedGraph.graph.Adj u v := (S.adj_iff u v).mpr hbr_e
      refine ⟨w1.append (SimpleGraph.Walk.cons hadj w2.reverse), ?_⟩
      rw [SimpleGraph.walkLength_append, SimpleGraph.walkLength_cons,
        SimpleGraph.walkLength_reverse, hw1, hw2, S.weight_eq u v hadj]
      have hnbr : DiscPoint.IsHorizNeighbor u.1 v.1 :=
        bridgeLeft_isHorizNeighbor_bridgeRight hqp hpq
      have hd1_uv : d1 u.1 v.1 = 1 :=
        le_antisymm
          ((d1_le_horizDist hnbr.1).trans
            (DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mp hnbr).2.le)
          (d1_pos_of_ne hnbr.2.1)
      have hd1_pu : d1 p u.1 = (bridgeLevel p q - p.level).toNat := by
        rw [d1_of_isAncestorOrEq (bridgeLeft_isAncestorOrEq p q), bridgeLeft_level]
      have hd1_qv : d1 q v.1 = (bridgeLevel p q - q.level).toNat := by
        rw [d1_of_isAncestorOrEq (bridgeRight_isAncestorOrEq p q), bridgeRight_level]
      have hd2_eq := d2_eq_of_incomparable hqp hpq
      have : (d1 p u.1 : ℝ) + (d1 u.1 v.1 : ℝ) + (d1 q v.1 : ℝ) = (d2 p q : ℝ) := by
        rw [hd1_pu, hd1_uv, hd1_qv, hd2_eq]
        push_cast; ring
      linarith

/-- **Proposition `prop:spannererror` (`main.tex:899-902`)**: for any `p, q ∈ P`, there is a path
in `S` from `p` to `q` of length `d2 p q` (hence between `d1 p q` and `d1 p q + 2`), and the
shortest-path distance `d_S(p, q)` satisfies `d1 p q ≤ d_S(p, q) ≤ d1 p q + 2`. -/
theorem discreteSpanner_path_bounds {D : ℕ} {P : Finset (DiscPoint D)}
    (S : DiscreteSpanner P) {p q : DiscPoint D} (hp : p ∈ P) (hq : q ∈ P) :
    (∃ w : S.weightedGraph.graph.Walk ⟨p, S.points_subset hp⟩ ⟨q, S.points_subset hq⟩,
      SimpleGraph.walkLength S.weightedGraph.weight w = (d2 p q : ℝ) ∧
      (d1 p q : ℝ) ≤ SimpleGraph.walkLength S.weightedGraph.weight w ∧
      SimpleGraph.walkLength S.weightedGraph.weight w ≤ (d1 p q : ℝ) + 2) ∧
    (d1 p q : ℝ) ≤ SimpleGraph.vertexDist S.weightedGraph.graph S.weightedGraph.weight
        ⟨p, S.points_subset hp⟩ ⟨q, S.points_subset hq⟩ ∧
    SimpleGraph.vertexDist S.weightedGraph.graph S.weightedGraph.weight
        ⟨p, S.points_subset hp⟩ ⟨q, S.points_subset hq⟩ ≤ (d1 p q : ℝ) + 2 := by
  obtain ⟨w, hw⟩ := discreteSpanner_exists_walk_eq_d2 S hp hq
  have hdisc := d1_le_d2_le_d1_add_two p q
  have hle1 : (d1 p q : ℝ) ≤ (d2 p q : ℝ) := by exact_mod_cast hdisc.1
  have hle2 : (d2 p q : ℝ) ≤ (d1 p q : ℝ) + 2 := by exact_mod_cast hdisc.2
  have hvd_le : SimpleGraph.vertexDist S.weightedGraph.graph S.weightedGraph.weight
      ⟨p, S.points_subset hp⟩ ⟨q, S.points_subset hq⟩ ≤ (d2 p q : ℝ) :=
    (SimpleGraph.vertexDist_le S.weightedGraph.weight_nonneg w).trans_eq hw
  exact ⟨⟨w, hw, hw ▸ hle1, hw ▸ hle2⟩,
    discreteSpanner_d1_le_vertexDist S ⟨p, S.points_subset hp⟩ ⟨q, S.points_subset hq⟩,
    hvd_le.trans hle2⟩

/-! ### Root-pair, endpoint-extraction, and orthant-tree builders (`TimeM ℕ`) -/

/-- All ordered distinct pairs of active orthant roots (ensuring connectivity across orthants). -/
def rootPairsM {D : ℕ} (allRoots : List (DiscPoint D)) :
    List (DiscPoint D) → TimeM ℕ (List (DiscPoint D × DiscPoint D))
  | [] => pure []
  | r :: rs => do
    let rest ← rootPairsM allRoots rs
    let row ← (allRoots.filter (fun r' => decide (r ≠ r'))).map (fun r' => (r, r')) |>
      fun l => do TimeM.tick allRoots.length; pure l
    pure (row ++ rest)

/-- Extracts endpoints of a list of horizontal edges (`2 * es.length` ticks). -/
def endpointsM {D : ℕ} : List (DiscPoint D × DiscPoint D) → TimeM ℕ (List (DiscPoint D))
  | [] => pure []
  | e :: es => do
    TimeM.tick 2
    let rest ← endpointsM es
    pure (e.1 :: e.2 :: rest)

/-- Builds LCA-closed vertex lists and vertical parent edges for every orthant root in `roots`. -/
def buildOrthantTreesM {D : ℕ} (rawPts : List (DiscPoint D)) :
    List (DiscPoint D) → TimeM ℕ (List (List (ZOrderKey D) × List (DiscPoint D × DiscPoint D)))
  | [] => pure []
  | r :: rs => do
    let sub ← filterSubtreeM r rawPts
    let tree ← lcaCloseAndTreeEdgesM r sub
    let rest ← buildOrthantTreesM rawPts rs
    pure (tree :: rest)

theorem rootPairsM_length_le {D : ℕ} (allRoots rs : List (DiscPoint D)) :
    (rootPairsM allRoots rs).ret.length ≤ rs.length * allRoots.length := by
  induction rs with
  | nil => simp [rootPairsM]
  | cons r rs ih =>
    simp only [rootPairsM, TimeM.ret_bind, TimeM.ret_pure, List.length_append, List.length_map,
      List.length_cons]
    have h1 := List.length_filter_le (fun r' => decide (r ≠ r')) allRoots
    have hstep : (rs.length + 1) * allRoots.length =
        allRoots.length + rs.length * allRoots.length := by ring
    omega

theorem rootPairsM_time {D : ℕ} (allRoots rs : List (DiscPoint D)) :
    (rootPairsM allRoots rs).time ≤ rs.length * allRoots.length := by
  induction rs with
  | nil => simp [rootPairsM]
  | cons r rs ih =>
    simp only [rootPairsM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons]
    have hstep : (rs.length + 1) * allRoots.length =
        rs.length * allRoots.length + allRoots.length := by ring
    omega

theorem rootPairsM_mem_iff {D : ℕ} (allRoots rs : List (DiscPoint D))
    (e : DiscPoint D × DiscPoint D) :
    e ∈ (rootPairsM allRoots rs).ret ↔ e.1 ∈ rs ∧ e.2 ∈ allRoots ∧ e.1 ≠ e.2 := by
  induction rs with
  | nil => simp [rootPairsM]
  | cons r rs ih =>
    simp only [rootPairsM, TimeM.ret_bind, TimeM.ret_pure, List.mem_append, List.mem_map,
      List.mem_filter, decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (⟨r', ⟨hr', hne⟩, he⟩ | ⟨h1, h2, h3⟩)
      · rw [← he]; exact ⟨Or.inl rfl, hr', hne⟩
      · exact ⟨Or.inr h1, h2, h3⟩
    · rintro ⟨rfl | h1, h2, h3⟩
      · left; exact ⟨e.2, ⟨h2, h3⟩, rfl⟩
      · right; exact ⟨h1, h2, h3⟩

theorem endpointsM_length {D : ℕ} (es : List (DiscPoint D × DiscPoint D)) :
    (endpointsM es).ret.length = 2 * es.length := by
  induction es with
  | nil => simp [endpointsM]
  | cons e es ih =>
    simp only [endpointsM, TimeM.ret_bind, TimeM.ret_pure, List.length_cons, ih]
    omega

theorem endpointsM_time {D : ℕ} (es : List (DiscPoint D × DiscPoint D)) :
    (endpointsM es).time = 2 * es.length := by
  induction es with
  | nil => simp [endpointsM]
  | cons e es ih =>
    simp only [endpointsM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons, ih]
    omega

theorem mem_endpointsM_iff {D : ℕ} (es : List (DiscPoint D × DiscPoint D)) (x : DiscPoint D) :
    x ∈ (endpointsM es).ret ↔ ∃ e ∈ es, x = e.1 ∨ x = e.2 := by
  induction es with
  | nil => simp [endpointsM]
  | cons e es ih =>
    simp only [endpointsM, TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | ⟨e', he', hx⟩)
      · exact ⟨e, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨e, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨e', Or.inr he', hx⟩
    · rintro ⟨e', rfl | he', rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨e', he', Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨e', he', Or.inr rfl⟩)

theorem buildOrthantTreesM_time {D : ℕ} (rawPts rs : List (DiscPoint D)) :
    (buildOrthantTreesM rawPts rs).time ≤
      rs.length *
        (rawPts.length + 12 * (rawPts.length + 1) * (Nat.clog 2 (rawPts.length + 2) + 2)) := by
  induction rs with
  | nil => simp [buildOrthantTreesM]
  | cons r rs ih =>
    simp only [buildOrthantTreesM, TimeM.time_bind, TimeM.time_pure, List.length_cons]
    have h1 := filterSubtreeM_time r rawPts
    have hsub : (filterSubtreeM r rawPts).ret.length ≤ rawPts.length := by
      rw [filterSubtreeM_ret]; exact List.length_filter_le _ _
    have h2 := lcaCloseAndTreeEdgesM_time r (filterSubtreeM r rawPts).ret
    have h2' : (lcaCloseAndTreeEdgesM r (filterSubtreeM r rawPts).ret).time ≤
        12 * (rawPts.length + 1) * (Nat.clog 2 (rawPts.length + 2) + 2) :=
      h2.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 12 (by omega))
        (Nat.add_le_add_right (Nat.clog_monotone 2 (by omega)) 2))
    set B := rawPts.length + 12 * (rawPts.length + 1) * (Nat.clog 2 (rawPts.length + 2) + 2)
    have hstep : (rs.length + 1) * B = B + rs.length * B := by ring
    omega

theorem buildOrthantTreesM_sum_sizes {D : ℕ} (rawPts rs : List (DiscPoint D)) :
    ((buildOrthantTreesM rawPts rs).ret.map (fun t => t.1.length)).sum ≤
      rs.length * (2 * (rawPts.length + 1)) ∧
    ((buildOrthantTreesM rawPts rs).ret.map (fun t => t.2.length)).sum ≤
      rs.length * (2 * (rawPts.length + 1)) := by
  induction rs with
  | nil => simp [buildOrthantTreesM]
  | cons r rs ih =>
    simp only [buildOrthantTreesM, TimeM.ret_bind, TimeM.ret_pure, List.map_cons, List.sum_cons,
      List.length_cons]
    have hsub : (filterSubtreeM r rawPts).ret.length ≤ rawPts.length := by
      rw [filterSubtreeM_ret]; exact List.length_filter_le _ _
    have hlen := lcaCloseAndTreeEdgesM_length_le r (filterSubtreeM r rawPts).ret
    have hstep : (rs.length + 1) * (2 * (rawPts.length + 1)) =
        2 * (rawPts.length + 1) + rs.length * (2 * (rawPts.length + 1)) := by ring
    exact ⟨by omega, by omega⟩

theorem buildOrthantTreesM_mem_iff {D : ℕ} (rawPts rs : List (DiscPoint D))
    (t : List (ZOrderKey D) × List (DiscPoint D × DiscPoint D)) :
    t ∈ (buildOrthantTreesM rawPts rs).ret ↔
      ∃ r ∈ rs, t = (lcaCloseAndTreeEdgesM r (filterSubtreeM r rawPts).ret).ret := by
  induction rs with
  | nil => simp [buildOrthantTreesM]
  | cons r rs ih =>
    simp only [buildOrthantTreesM, TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨r', hr', rfl⟩)
      · exact ⟨r, Or.inl rfl, rfl⟩
      · exact ⟨r', Or.inr hr', rfl⟩
    · rintro ⟨r', rfl | hr', rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨r', hr', rfl⟩

end Papers.arxiv_2402_14604
