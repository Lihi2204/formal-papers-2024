module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Finding
   maximum matchings in RDV graphs efficiently", arXiv:2406.03632,
   https://arxiv.org/abs/2406.03632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03632.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tree coordinates, geometric segment reduction (Theorem 2), and Observation 1

This module formalizes the planar tree-coordinate assignment (`main.tex:219-222`), Definition 4
(`main.tex:292-302`), Theorem 2 (`thm:RDVgeometric`, `main.tex:320-324`), Observation 1
(`main.tex:367-374`), the disjointness perturbation analysis (`main.tex:386-388`), the Section 4
`Δ`-leaf geometric reduction (`main.tex:521-525`), and the linear-size RDV representation
observation (`main.tex:407-410`) from Biedl and Gokhale (`arXiv:2406.03632`).

## Main definitions

* `OrderedRootedTree`: finite rooted tree `(T, root)` equipped with an ordered children list at
  each node, together with left-to-right leaf enumeration `leaves`, leftmost/rightmost leaf
  descendants `leftLeaf` (`ℓ(i)`) and `rightLeaf` (`r(i)`), and coordinates `xCoord` (`x(i)`),
  `rightX` (`x(r(i))`), and `yCoord` (`y(i)`).
* `horizSeg`, `vertSeg`, `upwardRay`: Definition 4 horizontal segment `s(v)`, vertical query
  segment `q(v)`, and upward vertical ray `q⃗(v)` in `ℝ × ℝ`.
* `shiftedHorizSegPlus`, `shiftedHorizSegMinus`, `shiftedUpwardRayPlus`: disjointness
  perturbations for horizontal segments and upward rays (`main.tex:386-388`).
* `leafVertSeg`, `leafUpwardRay`: per-leaf query segments and upward rays for `Δ`-leaf rooted
  clique-trees (`main.tex:522`).

## Main results

* `OrderedRootedTree.isAncestor_iff_coords`: `u` is an ancestor of `v` in `(T, root)` iff
  `y(u) ≤ y(v)` and `x(u) ≤ x(v) ≤ x(r(u))`.
* `horizSeg_eq_segment`, `vertSeg_eq_segment`: `horizSeg` and `vertSeg` coincide with Mathlib's
  `segment ℝ`.
* `rdv_adj_iff_vertSeg_inter_horizSeg`: **Theorem 2 (`thm:RDVgeometric`, `main.tex:320-324`)** —
  for `i < j` in a bottom-up enumeration, `(v_i, v_j)` is an edge iff `q(v_j)` intersects `s(v_i)`.
* `rdv_upwardRay_inter_iff_vertSeg_inter`, `rdv_firstHit_upwardRay_maximizes_y`:
  **Observation 1 (`main.tex:367-374`)** — for `i < j`, `q⃗(v_j)` intersects `s(v_i)` iff `q(v_j)`
  does, and the first segment hit by `q⃗(v_j)` is the one maximizing `y(t(v_i))`.
* `shiftedHorizSegPlus_unshifted_ray_counterexample`: concrete disproof showing that shifting
  `s(v_i)` upward by `(n - i) / n` without shifting the ray origin misses edges with
  `y(t(v_i)) = y(b(v_j))` (logged in `README.md` `## Formalization Notes`).
* `shiftedHorizSegMinus_spec`, `shiftedHorizSegPlus_shiftedUpwardRayPlus_spec`: two exact
  disjointness repairs preserving adjacency equivalence and strictly aligning maximum `y` with
  minimum index `i`.
* `boundedLeaf_adj_iff_exists_leafVertSeg_inter_horizSeg`,
  `boundedLeaf_adj_iff_exists_leafUpwardRay_inter_horizSeg`: Section 4 `Δ`-leaf geometric
  reduction (`main.tex:522`).
-/

public section

namespace Papers.arxiv_2406_03632

open SimpleGraph

/-! ## Ordered rooted trees and `(x(i), y(i))` planar coordinates (`main.tex:219-222`) -/

section OrderedTrees

variable {U : Type*}

/-- A finite rooted tree `(T, root)` with a fixed left-to-right ordering of the children of each
node (`main.tex:219`). -/
structure OrderedRootedTree [Fintype U] (T : SimpleGraph U) (root : U) where
  /-- The underlying host graph `T` is a tree. -/
  isTree : T.IsTree
  /-- Ordered list of children of each node `u`. -/
  childrenList : U → List U
  /-- Each child list has no duplicates. -/
  childrenList_nodup : ∀ u : U, (childrenList u).Nodup
  /-- Membership in `childrenList u` matches `isTree.IsChild root u`. -/
  mem_childrenList_iff : ∀ u c : U, c ∈ childrenList u ↔ isTree.IsChild root u c

namespace OrderedRootedTree

variable [Fintype U] {T : SimpleGraph U} {root : U}

/-- Every finite rooted tree admits an `OrderedRootedTree` structure. -/
theorem exists_of_isTree (hT : T.IsTree) (root : U) :
    Nonempty (OrderedRootedTree T root) := by
  classical
  refine ⟨⟨hT, fun u ↦ (Finset.univ.filter (fun c ↦ hT.IsChild root u c)).toList,
    fun u ↦ Finset.nodup_toList _, fun u c ↦ ?_⟩⟩
  simp

/-- Every node in a finite tree has distance from the root strictly less than `Fintype.card U`. -/
theorem dist_lt_card (O : OrderedRootedTree T root) (u : U) :
    T.dist root u < Fintype.card U := by
  classical
  have hcard := O.isTree.card_ancestorFinset root u
  have hle : (O.isTree.ancestorFinset root u).card ≤ Fintype.card U := Finset.card_le_univ _
  rw [SimpleGraph.vertexLength_def] at hcard
  omega

/-- Left-to-right enumeration of the leaves in the subtree rooted at `u` (`main.tex:219`). -/
def subtreeLeaves (O : OrderedRootedTree T root) (u : U) : List U :=
  match h : O.childrenList u with
  | [] => [u]
  | cs =>
    cs.attach.flatMap fun ⟨c, hc⟩ ↦
      have hterm : Fintype.card U - T.dist root c < Fintype.card U - T.dist root u := by
        have hchild : O.isTree.IsChild root u c := (O.mem_childrenList_iff u c).mp (h ▸ hc)
        have hdist : T.dist root c = T.dist root u + 1 :=
          (O.isTree.isChild_iff_adj_and_dist_eq.mp hchild).2
        have hlt := O.dist_lt_card c
        omega
      O.subtreeLeaves c
termination_by Fintype.card U - T.dist root u

/-- Strong induction principle on nodes of an `OrderedRootedTree` from leaves upward. -/
theorem rec_bottomUp (O : OrderedRootedTree T root) {P : U → Prop}
    (hstep : ∀ u : U, (∀ c ∈ O.childrenList u, P c) → P u) (u : U) : P u := by
  induction hk : Fintype.card U - T.dist root u using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    apply hstep u
    intro c hc
    have hchild : O.isTree.IsChild root u c := (O.mem_childrenList_iff u c).mp hc
    have hdist : T.dist root c = T.dist root u + 1 :=
      (O.isTree.isChild_iff_adj_and_dist_eq.mp hchild).2
    have hlt := O.dist_lt_card c
    exact ih (Fintype.card U - T.dist root c) (by omega) c rfl

theorem subtreeLeaves_of_nil (O : OrderedRootedTree T root) {u : U} (h : O.childrenList u = []) :
    O.subtreeLeaves u = [u] := by
  rw [subtreeLeaves]
  split
  · rfl
  · rename_i cs hne
    exact (hne h).elim

theorem subtreeLeaves_of_ne_nil (O : OrderedRootedTree T root) {u : U}
    (h : O.childrenList u ≠ []) :
    O.subtreeLeaves u = (O.childrenList u).flatMap O.subtreeLeaves := by
  rw [subtreeLeaves]
  split
  · rename_i heq
    exact (h heq).elim
  · rename_i cs hne
    change ((O.childrenList u).attach.flatMap fun x ↦ O.subtreeLeaves x.1) =
      (O.childrenList u).flatMap O.subtreeLeaves
    induction O.childrenList u with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
      congr 1

/-- Every node `u` has at least one leaf descendant. -/
theorem subtreeLeaves_ne_nil (O : OrderedRootedTree T root) (u : U) :
    O.subtreeLeaves u ≠ [] := by
  apply O.rec_bottomUp (P := fun v ↦ O.subtreeLeaves v ≠ [])
  intro v ih
  by_cases h : O.childrenList v = []
  · rw [O.subtreeLeaves_of_nil h]; simp
  · rw [O.subtreeLeaves_of_ne_nil h]
    cases hcs : O.childrenList v with
    | nil => exact (h hcs).elim
    | cons c cs =>
      simp only [List.flatMap_cons]
      intro hemp
      exact ih c (hcs ▸ List.mem_cons_self) (List.append_eq_nil_iff.mp hemp).1

/-- A node `w` belongs to `O.subtreeLeaves u` iff `w` is a leaf descendant of `u`. -/
theorem mem_subtreeLeaves_iff (O : OrderedRootedTree T root) (u w : U) :
    w ∈ O.subtreeLeaves u ↔ O.isTree.IsAncestor root u w ∧ O.childrenList w = [] := by
  apply O.rec_bottomUp
    (P := fun v ↦ w ∈ O.subtreeLeaves v ↔ O.isTree.IsAncestor root v w ∧ O.childrenList w = [])
  intro v ih
  by_cases h : O.childrenList v = []
  · rw [O.subtreeLeaves_of_nil h, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨O.isTree.isAncestor_refl root w, h⟩
    · rintro ⟨hvw, _⟩
      by_contra hne
      obtain ⟨c, ⟨hvc, _⟩, _⟩ :=
        (O.isTree.mem_sector_ne_iff_existsUnique_child (o := root) (u := v) (v := w)).mp ⟨hvw, hne⟩
      have hc := (O.mem_childrenList_iff v c).mpr hvc
      rw [h] at hc
      exact List.not_mem_nil hc
  · rw [O.subtreeLeaves_of_ne_nil h, List.mem_flatMap]
    constructor
    · rintro ⟨c, hc, hw⟩
      obtain ⟨hcw, hleaf⟩ := (ih c hc).mp hw
      have hvc : O.isTree.IsChild root v c := (O.mem_childrenList_iff v c).mp hc
      exact ⟨O.isTree.isAncestor_trans hvc.isAncestor hcw, hleaf⟩
    · rintro ⟨hvw, hleaf⟩
      have hne : w ≠ v := by
        rintro rfl
        exact h hleaf
      obtain ⟨c, ⟨hvc, hcw⟩, _⟩ :=
        (O.isTree.mem_sector_ne_iff_existsUnique_child (o := root) (u := v) (v := w)).mp ⟨hvw, hne⟩
      have hc : c ∈ O.childrenList v := (O.mem_childrenList_iff v c).mpr hvc
      exact ⟨c, hc, (ih c hc).mpr ⟨hcw, hleaf⟩⟩

/-- The leaf list of any subtree has no duplicates. -/
theorem subtreeLeaves_nodup (O : OrderedRootedTree T root) (u : U) :
    (O.subtreeLeaves u).Nodup := by
  apply O.rec_bottomUp (P := fun v ↦ (O.subtreeLeaves v).Nodup)
  intro v ih
  by_cases h : O.childrenList v = []
  · rw [O.subtreeLeaves_of_nil h]; exact List.nodup_singleton v
  · rw [O.subtreeLeaves_of_ne_nil h, List.nodup_flatMap]
    refine ⟨ih, ?_⟩
    exact (O.childrenList_nodup v).imp_of_mem fun {c₁ c₂} hc₁ hc₂ hne ↦ by
      change List.Disjoint (O.subtreeLeaves c₁) (O.subtreeLeaves c₂)
      rw [List.disjoint_iff_ne]
      intro x hx y hy hxy
      subst hxy
      have hx' := ((O.mem_subtreeLeaves_iff c₁ x).mp hx).1
      have hy' := ((O.mem_subtreeLeaves_iff c₂ x).mp hy).1
      have h1 := (O.mem_childrenList_iff v c₁).mp hc₁
      have h2 := (O.mem_childrenList_iff v c₂).mp hc₂
      exact Set.disjoint_left.mp (O.isTree.disjoint_sector_of_isChild_ne h1 h2 hne) hx' hy'

/-- The full left-to-right enumeration of leaves `L₁, …, L_ℓ` of `(T, root)` (`main.tex:219`). -/
def leaves (O : OrderedRootedTree T root) : List U :=
  O.subtreeLeaves root

theorem leaves_nodup (O : OrderedRootedTree T root) : O.leaves.Nodup :=
  O.subtreeLeaves_nodup root

theorem mem_leaves_iff (O : OrderedRootedTree T root) (w : U) :
    w ∈ O.leaves ↔ O.childrenList w = [] := by
  rw [leaves, O.mem_subtreeLeaves_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨O.isTree.isAncestor_root root w, h⟩⟩

/-- For any ancestor `u` of `v`, `O.subtreeLeaves v` appears as a contiguous sublist of
`O.subtreeLeaves u`. -/
theorem subtreeLeaves_contiguous_of_isAncestor (O : OrderedRootedTree T root) {u v : U}
    (huv : O.isTree.IsAncestor root u v) :
    ∃ pref suff : List U, O.subtreeLeaves u = pref ++ O.subtreeLeaves v ++ suff := by
  revert huv
  apply O.rec_bottomUp (P := fun w ↦ O.isTree.IsAncestor root w v →
    ∃ pref suff : List U, O.subtreeLeaves w = pref ++ O.subtreeLeaves v ++ suff)
  intro w ih hwv
  by_cases heq : v = w
  · subst heq
    exact ⟨[], [], by simp⟩
  · obtain ⟨c, ⟨hwc, hcv⟩, _⟩ :=
      (O.isTree.mem_sector_ne_iff_existsUnique_child (o := root) (u := w) (v := v)).mp ⟨hwv, heq⟩
    have hc_mem : c ∈ O.childrenList w := (O.mem_childrenList_iff w c).mpr hwc
    have hne_nil : O.childrenList w ≠ [] := List.ne_nil_of_mem hc_mem
    obtain ⟨L₁, L₂, hcs⟩ := List.append_of_mem hc_mem
    obtain ⟨p, s, hcv_eq⟩ := ih c hc_mem hcv
    refine ⟨L₁.flatMap O.subtreeLeaves ++ p, s ++ L₂.flatMap O.subtreeLeaves, ?_⟩
    rw [O.subtreeLeaves_of_ne_nil hne_nil, hcs, List.flatMap_append, List.flatMap_cons, hcv_eq]
    simp [List.append_assoc]

/-- The leftmost leaf descendant `ℓ(u)` of node `u` (`main.tex:219`). -/
def leftLeaf (O : OrderedRootedTree T root) (u : U) : U :=
  (O.subtreeLeaves u).head (O.subtreeLeaves_ne_nil u)

/-- The rightmost leaf descendant `r(u)` of node `u` (`main.tex:219`). -/
def rightLeaf (O : OrderedRootedTree T root) (u : U) : U :=
  (O.subtreeLeaves u).getLast (O.subtreeLeaves_ne_nil u)

theorem leftLeaf_mem_subtreeLeaves (O : OrderedRootedTree T root) (u : U) :
    O.leftLeaf u ∈ O.subtreeLeaves u :=
  List.head_mem (O.subtreeLeaves_ne_nil u)

theorem rightLeaf_mem_subtreeLeaves (O : OrderedRootedTree T root) (u : U) :
    O.rightLeaf u ∈ O.subtreeLeaves u :=
  List.getLast_mem (O.subtreeLeaves_ne_nil u)

/-- The `x`-coordinate `x(u)` of node `u`: the 1-based index of `ℓ(u)` in `O.leaves`
(`main.tex:219`). -/
noncomputable def xCoord (O : OrderedRootedTree T root) (u : U) : ℕ := by
  classical
  exact O.leaves.idxOf (O.leftLeaf u) + 1

/-- The `x`-coordinate `x(r(u))` of the rightmost leaf descendant of `u` (`main.tex:296`). -/
noncomputable def rightX (O : OrderedRootedTree T root) (u : U) : ℕ := by
  classical
  exact O.leaves.idxOf (O.rightLeaf u) + 1

/-- The `y`-coordinate `y(u)` of node `u`: distance from the root (`main.tex:221`). -/
noncomputable def yCoord (_ : OrderedRootedTree T root) (u : U) : ℕ :=
  T.dist root u

theorem yCoord_eq_dist (O : OrderedRootedTree T root) (u : U) :
    O.yCoord u = T.dist root u := by rfl

private theorem idxOf_append_nodup {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hnodup : (l₁ ++ l₂).Nodup) {x : α} (hx : x ∈ l₂) :
    (l₁ ++ l₂).idxOf x = l₁.length + l₂.idxOf x := by
  have hx1 : x ∉ l₁ := fun h ↦
    (List.nodup_append.mp hnodup).2.2 x h x hx rfl
  induction l₁ with
  | nil => simp
  | cons a as ih =>
    have hax : a ≠ x := fun h ↦ hx1 (h ▸ List.mem_cons_self)
    have hnodup' : (as ++ l₂).Nodup := (List.nodup_cons.mp hnodup).2
    have hxas : x ∉ as := fun h ↦ hx1 (List.mem_cons_of_mem a h)
    simp only [List.cons_append, List.idxOf_cons_ne _ hax, List.length_cons,
      ih hnodup' hxas]
    omega

private theorem idxOf_append_left {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    {x : α} (hx : x ∈ l₁) : (l₁ ++ l₂).idxOf x = l₁.idxOf x := by
  induction l₁ with
  | nil => exact (List.not_mem_nil hx).elim
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax; simp
    · simp only [List.cons_append, List.idxOf_cons_ne _ hax]
      exact congrArg Nat.succ (ih ((List.mem_cons.mp hx).resolve_left (Ne.symm hax)))

/-- Every leaf `w ∈ O.subtreeLeaves u` has its 1-based leaf index in `[x(u), x(r(u))]`, and
conversely every leaf in `O.leaves` with index in `[x(u), x(r(u))]` lies in `O.subtreeLeaves u`. -/
theorem mem_subtreeLeaves_iff_idxOf_between (O : OrderedRootedTree T root) [DecidableEq U]
    (u w : U) (hw : w ∈ O.leaves) :
    w ∈ O.subtreeLeaves u ↔
      O.xCoord u ≤ O.leaves.idxOf w + 1 ∧ O.leaves.idxOf w + 1 ≤ O.rightX u := by
  have hdecEq : Classical.decEq U = ‹DecidableEq U› := Subsingleton.elim _ _
  have hdec : ∀ x : U,
      @List.idxOf U (@instBEqOfDecidableEq U (Classical.decEq U)) x O.leaves =
        O.leaves.idxOf x := fun x ↦ by
    rw [hdecEq]
  obtain ⟨pref, suff, hsplit⟩ :=
    O.subtreeLeaves_contiguous_of_isAncestor (O.isTree.isAncestor_root root u)
  have hleaves_eq : O.leaves = pref ++ O.subtreeLeaves u ++ suff := hsplit
  have hnodup : (pref ++ O.subtreeLeaves u ++ suff).Nodup := hleaves_eq ▸ O.leaves_nodup
  have hnodup_ps : (pref ++ O.subtreeLeaves u).Nodup :=
    (List.nodup_append.mp hnodup).1
  have hne := O.subtreeLeaves_ne_nil u
  have hleft_idx : O.leaves.idxOf (O.leftLeaf u) = pref.length := by
    have hidx_head : (O.subtreeLeaves u).idxOf (O.leftLeaf u) = 0 := by
      cases h : O.subtreeLeaves u with
      | nil => exact (hne h).elim
      | cons a as => simp [leftLeaf, h]
    have h1 : (pref ++ O.subtreeLeaves u ++ suff).idxOf (O.leftLeaf u) =
        (pref ++ O.subtreeLeaves u).idxOf (O.leftLeaf u) :=
      idxOf_append_left (List.mem_append_right pref (O.leftLeaf_mem_subtreeLeaves u))
    have h2 := idxOf_append_nodup hnodup_ps (O.leftLeaf_mem_subtreeLeaves u)
    rw [hleaves_eq, h1, h2, hidx_head, Nat.add_zero]
  have hright_idx : O.leaves.idxOf (O.rightLeaf u) =
      pref.length + (O.subtreeLeaves u).length - 1 := by
    have hlen_pos : 0 < (O.subtreeLeaves u).length := List.length_pos_of_ne_nil hne
    have hgetLast : (O.subtreeLeaves u)[(O.subtreeLeaves u).length - 1]'(by omega) =
        O.rightLeaf u := (List.getLast_eq_getElem hne).symm
    have hidx_last : (O.subtreeLeaves u).idxOf (O.rightLeaf u) =
        (O.subtreeLeaves u).length - 1 := by
      have hnod := O.subtreeLeaves_nodup u
      have hlt : (O.subtreeLeaves u).idxOf (O.rightLeaf u) < (O.subtreeLeaves u).length :=
        List.idxOf_lt_length_of_mem (O.rightLeaf_mem_subtreeLeaves u)
      have hget1 := List.getElem_idxOf hlt
      exact (List.Nodup.getElem_inj_iff hnod).mp (hget1.trans hgetLast.symm)
    have h1 : (pref ++ O.subtreeLeaves u ++ suff).idxOf (O.rightLeaf u) =
        (pref ++ O.subtreeLeaves u).idxOf (O.rightLeaf u) :=
      idxOf_append_left (List.mem_append_right pref (O.rightLeaf_mem_subtreeLeaves u))
    have h2 := idxOf_append_nodup hnodup_ps (O.rightLeaf_mem_subtreeLeaves u)
    rw [hleaves_eq, h1, h2, hidx_last]
    omega
  have hx_eq : O.xCoord u = pref.length + 1 := by
    change @List.idxOf U (@instBEqOfDecidableEq U (Classical.decEq U)) (O.leftLeaf u) O.leaves + 1 =
      pref.length + 1
    rw [hdec, hleft_idx]
  have hr_eq : O.rightX u = pref.length + (O.subtreeLeaves u).length := by
    have hlen_pos : 0 < (O.subtreeLeaves u).length := List.length_pos_of_ne_nil hne
    change @List.idxOf U (@instBEqOfDecidableEq U (Classical.decEq U)) (O.rightLeaf u) O.leaves +
      1 = _
    rw [hdec, hright_idx]
    omega
  rw [hx_eq, hr_eq]
  constructor
  · intro hwu
    have h1 : (pref ++ O.subtreeLeaves u ++ suff).idxOf w =
        (pref ++ O.subtreeLeaves u).idxOf w :=
      idxOf_append_left (List.mem_append_right pref hwu)
    have h2 := idxOf_append_nodup hnodup_ps hwu
    have hlt : (O.subtreeLeaves u).idxOf w < (O.subtreeLeaves u).length :=
      List.idxOf_lt_length_of_mem hwu
    rw [hleaves_eq, h1, h2]
    omega
  · rintro ⟨hlo, hhi⟩
    have hlt : O.leaves.idxOf w < O.leaves.length := List.idxOf_lt_length_of_mem hw
    have hget : O.leaves[O.leaves.idxOf w]'hlt = w := List.getElem_idxOf hlt
    have hk : O.leaves.idxOf w - pref.length < (O.subtreeLeaves u).length := by omega
    have hget2 : (pref ++ O.subtreeLeaves u ++ suff)[O.leaves.idxOf w]'(by rwa [← hleaves_eq]) =
        (O.subtreeLeaves u)[O.leaves.idxOf w - pref.length]'hk := by
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega)]
    have hw_eq : (O.subtreeLeaves u)[O.leaves.idxOf w - pref.length]'hk = w := by
      rw [← hget2]
      exact (List.getElem_of_eq hleaves_eq.symm _).trans hget
    rw [← hw_eq]
    exact List.getElem_mem hk

theorem xCoord_le_rightX (O : OrderedRootedTree T root) (u : U) :
    O.xCoord u ≤ O.rightX u := by
  classical
  have hmem : O.leftLeaf u ∈ O.leaves :=
    (O.mem_leaves_iff _).mpr ((O.mem_subtreeLeaves_iff u _).mp (O.leftLeaf_mem_subtreeLeaves u)).2
  have h := (O.mem_subtreeLeaves_iff_idxOf_between u (O.leftLeaf u) hmem).mp
    (O.leftLeaf_mem_subtreeLeaves u)
  have hidx : O.xCoord u = O.leaves.idxOf (O.leftLeaf u) + 1 := by unfold xCoord; congr
  omega

/-- If `u` is an ancestor of `v`, then `[x(v), x(r(v))] ⊆ [x(u), x(r(u))]`. -/
theorem coords_nested_of_isAncestor (O : OrderedRootedTree T root) {u v : U}
    (huv : O.isTree.IsAncestor root u v) :
    O.xCoord u ≤ O.xCoord v ∧ O.rightX v ≤ O.rightX u := by
  classical
  have hlv_sub : O.leftLeaf v ∈ O.subtreeLeaves u := by
    have ⟨h1, h2⟩ := (O.mem_subtreeLeaves_iff v _).mp (O.leftLeaf_mem_subtreeLeaves v)
    exact (O.mem_subtreeLeaves_iff u _).mpr ⟨O.isTree.isAncestor_trans huv h1, h2⟩
  have hrv_sub : O.rightLeaf v ∈ O.subtreeLeaves u := by
    have ⟨h1, h2⟩ := (O.mem_subtreeLeaves_iff v _).mp (O.rightLeaf_mem_subtreeLeaves v)
    exact (O.mem_subtreeLeaves_iff u _).mpr ⟨O.isTree.isAncestor_trans huv h1, h2⟩
  have hlv_leaf : O.leftLeaf v ∈ O.leaves :=
    (O.mem_leaves_iff _).mpr ((O.mem_subtreeLeaves_iff u _).mp hlv_sub).2
  have hrv_leaf : O.rightLeaf v ∈ O.leaves :=
    (O.mem_leaves_iff _).mpr ((O.mem_subtreeLeaves_iff u _).mp hrv_sub).2
  have h1 := (O.mem_subtreeLeaves_iff_idxOf_between u _ hlv_leaf).mp hlv_sub
  have h2 := (O.mem_subtreeLeaves_iff_idxOf_between u _ hrv_leaf).mp hrv_sub
  have hx : O.xCoord v = O.leaves.idxOf (O.leftLeaf v) + 1 := by unfold xCoord; congr
  have hr : O.rightX v = O.leaves.idxOf (O.rightLeaf v) + 1 := by unfold rightX; congr
  exact ⟨hx ▸ h1.1, hr ▸ h2.2⟩

/-- **Coordinate characterization of ancestry**: `u` is an ancestor of `v` in `(T, root)` if and
only if `y(u) ≤ y(v)` and `x(u) ≤ x(v) ≤ x(r(u))`. -/
theorem isAncestor_iff_coords (O : OrderedRootedTree T root) {u v : U} :
    O.isTree.IsAncestor root u v ↔
      O.yCoord u ≤ O.yCoord v ∧ O.xCoord u ≤ O.xCoord v ∧ O.xCoord v ≤ O.rightX u := by
  classical
  constructor
  · intro huv
    have hy : O.yCoord u ≤ O.yCoord v := O.isTree.vertexLength_le_of_isAncestor huv
    obtain ⟨hx1, hx2⟩ := O.coords_nested_of_isAncestor huv
    exact ⟨hy, hx1, le_trans (O.xCoord_le_rightX v) hx2⟩
  · rintro ⟨hy, hx1, hx2⟩
    have hlv_leaf : O.leftLeaf v ∈ O.leaves :=
      (O.mem_leaves_iff _).mpr ((O.mem_subtreeLeaves_iff v _).mp (O.leftLeaf_mem_subtreeLeaves v)).2
    have hx : O.xCoord v = O.leaves.idxOf (O.leftLeaf v) + 1 := by unfold xCoord; congr
    have hlv_in_u : O.leftLeaf v ∈ O.subtreeLeaves u :=
      (O.mem_subtreeLeaves_iff_idxOf_between u (O.leftLeaf v) hlv_leaf).mpr
        ⟨hx ▸ hx1, hx ▸ hx2⟩
    have hu_anc : O.isTree.IsAncestor root u (O.leftLeaf v) :=
      ((O.mem_subtreeLeaves_iff u _).mp hlv_in_u).1
    have hv_anc : O.isTree.IsAncestor root v (O.leftLeaf v) :=
      ((O.mem_subtreeLeaves_iff v _).mp (O.leftLeaf_mem_subtreeLeaves v)).1
    exact (isAncestor_iff_dist_le_of_common_descendant O.isTree hu_anc hv_anc).mpr hy

end OrderedRootedTree

end OrderedTrees

/-! ## Definition 4, Theorem 2, Observation 1, and Disjointness Perturbation -/

section GeometricReduction

variable {V U : Type*} [Fintype U] {G : SimpleGraph V} {T : SimpleGraph U} {root : U}

/-- **Definition 4 (`main.tex:295-297`)**: The horizontal segment `s(v) ⊆ ℝ × ℝ` of vertex `v`,
extending from `(x(t(v)), y(t(v)))` to `(x(r(t(v))), y(t(v)))`. -/
def horizSeg (O : OrderedRootedTree T root) (R : RootedCliqueTreeRep G T root) (v : V) :
    Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 = (O.yCoord (R.top v) : ℝ) ∧
    (O.xCoord (R.top v) : ℝ) ≤ p.1 ∧ p.1 ≤ (O.rightX (R.top v) : ℝ)}

/-- **Definition 4 (`main.tex:298-300`)**: The vertical segment `q(v) ⊆ ℝ × ℝ` of vertex `v` in
an RDV representation, extending from `(x(b(v)), y(b(v)))` upward to `(x(b(v)), y(t(v)))`. -/
def vertSeg (O : OrderedRootedTree T root) (R : RDVRep G T root) (v : V) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 = (O.xCoord (R.botNode v) : ℝ) ∧
    (O.yCoord (R.topNode v) : ℝ) ≤ p.2 ∧ p.2 ≤ (O.yCoord (R.botNode v) : ℝ)}

/-- The upward vertical ray `q⃗(v) ⊆ ℝ × ℝ` originating at `(x(b(v)), y(b(v)))` and extending
towards smaller `y`-coordinates (`main.tex:365`). -/
def upwardRay (O : OrderedRootedTree T root) (R : RDVRep G T root) (v : V) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 = (O.xCoord (R.botNode v) : ℝ) ∧ p.2 ≤ (O.yCoord (R.botNode v) : ℝ)}

/-- `horizSeg` equals Mathlib's geometric line `segment ℝ` between `(x(t(v)), y(t(v)))` and
`(x(r(t(v))), y(t(v)))`. -/
theorem horizSeg_eq_segment (O : OrderedRootedTree T root) (R : RootedCliqueTreeRep G T root)
    (v : V) :
    horizSeg O R v =
      segment ℝ ((O.xCoord (R.top v) : ℝ), (O.yCoord (R.top v) : ℝ))
        ((O.rightX (R.top v) : ℝ), (O.yCoord (R.top v) : ℝ)) := by
  have hle : (O.xCoord (R.top v) : ℝ) ≤ (O.rightX (R.top v) : ℝ) :=
    Nat.cast_le.mpr (O.xCoord_le_rightX (R.top v))
  ext ⟨x, y⟩
  simp only [horizSeg, Set.mem_ofPred_eq, segment_eq_image, Set.mem_image, Set.mem_Icc,
    Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, hx1, hx2⟩
    by_cases heq : (O.xCoord (R.top v) : ℝ) = (O.rightX (R.top v) : ℝ)
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, by ring⟩
      linarith
    · have hpos : (0 : ℝ) < (O.rightX (R.top v) : ℝ) - (O.xCoord (R.top v) : ℝ) :=
        sub_pos.mpr (lt_of_le_of_ne hle heq)
      refine ⟨(x - (O.xCoord (R.top v) : ℝ)) /
          ((O.rightX (R.top v) : ℝ) - (O.xCoord (R.top v) : ℝ)), ⟨?_, ?_⟩, ?_, by ring⟩
      · exact div_nonneg (by linarith) (le_of_lt hpos)
      · exact (div_le_one hpos).mpr (by linarith)
      · field_simp [ne_of_gt hpos]
        ring
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl, rfl⟩
    refine ⟨by ring, ?_, ?_⟩ <;> nlinarith

/-- `vertSeg` equals Mathlib's geometric line `segment ℝ` between `(x(b(v)), y(b(v)))` and
`(x(b(v)), y(t(v)))`. -/
theorem vertSeg_eq_segment (O : OrderedRootedTree T root) (R : RDVRep G T root) (v : V) :
    vertSeg O R v =
      segment ℝ ((O.xCoord (R.botNode v) : ℝ), (O.yCoord (R.botNode v) : ℝ))
        ((O.xCoord (R.botNode v) : ℝ), (O.yCoord (R.topNode v) : ℝ)) := by
  have hle : (O.yCoord (R.topNode v) : ℝ) ≤ (O.yCoord (R.botNode v) : ℝ) :=
    Nat.cast_le.mpr (R.isTree.vertexLength_le_of_isAncestor (R.top_isAncestor_bot v))
  ext ⟨x, y⟩
  simp only [vertSeg, Set.mem_ofPred_eq, segment_eq_image, Set.mem_image, Set.mem_Icc,
    Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, hy1, hy2⟩
    by_cases heq : (O.yCoord (R.topNode v) : ℝ) = (O.yCoord (R.botNode v) : ℝ)
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, by ring, ?_⟩
      linarith
    · have hpos : (0 : ℝ) < (O.yCoord (R.botNode v) : ℝ) - (O.yCoord (R.topNode v) : ℝ) :=
        sub_pos.mpr (lt_of_le_of_ne hle heq)
      refine ⟨((O.yCoord (R.botNode v) : ℝ) - y) /
          ((O.yCoord (R.botNode v) : ℝ) - (O.yCoord (R.topNode v) : ℝ)), ⟨?_, ?_⟩, by ring, ?_⟩
      · exact div_nonneg (by linarith) (le_of_lt hpos)
      · exact (div_le_one hpos).mpr (by linarith)
      · field_simp [ne_of_gt hpos]
        ring
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl, rfl⟩
    refine ⟨by ring, ?_, ?_⟩ <;> nlinarith

/-- Coordinate characterization of vertical-segment / horizontal-segment intersection. -/
theorem vertSeg_inter_horizSeg_nonempty_iff (O : OrderedRootedTree T root) (R : RDVRep G T root)
    (u v : V) :
    (vertSeg O R v ∩ horizSeg O R.toRootedCliqueTreeRep u).Nonempty ↔
      O.xCoord (R.topNode u) ≤ O.xCoord (R.botNode v) ∧
      O.xCoord (R.botNode v) ≤ O.rightX (R.topNode u) ∧
      O.yCoord (R.topNode v) ≤ O.yCoord (R.topNode u) ∧
      O.yCoord (R.topNode u) ≤ O.yCoord (R.botNode v) := by
  simp only [Set.Nonempty, Set.mem_inter_iff, vertSeg, horizSeg, Set.mem_ofPred_eq,
    R.top_eq_topNode]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨rfl, hy1, hy2⟩, ⟨rfl, hx1, hx2⟩⟩
    exact ⟨Nat.cast_le.mp hx1, Nat.cast_le.mp hx2, Nat.cast_le.mp hy1, Nat.cast_le.mp hy2⟩
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    exact ⟨((O.xCoord (R.botNode v) : ℝ), (O.yCoord (R.topNode u) : ℝ)),
      ⟨rfl, Nat.cast_le.mpr hy1, Nat.cast_le.mpr hy2⟩,
      ⟨rfl, Nat.cast_le.mpr hx1, Nat.cast_le.mpr hx2⟩⟩

/-- Coordinate characterization of upward-ray / horizontal-segment intersection. -/
theorem upwardRay_inter_horizSeg_nonempty_iff (O : OrderedRootedTree T root) (R : RDVRep G T root)
    (u v : V) :
    (upwardRay O R v ∩ horizSeg O R.toRootedCliqueTreeRep u).Nonempty ↔
      O.xCoord (R.topNode u) ≤ O.xCoord (R.botNode v) ∧
      O.xCoord (R.botNode v) ≤ O.rightX (R.topNode u) ∧
      O.yCoord (R.topNode u) ≤ O.yCoord (R.botNode v) := by
  simp only [Set.Nonempty, Set.mem_inter_iff, upwardRay, horizSeg, Set.mem_ofPred_eq,
    R.top_eq_topNode]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨rfl, hy⟩, ⟨rfl, hx1, hx2⟩⟩
    exact ⟨Nat.cast_le.mp hx1, Nat.cast_le.mp hx2, Nat.cast_le.mp hy⟩
  · rintro ⟨hx1, hx2, hy⟩
    exact ⟨((O.xCoord (R.botNode v) : ℝ), (O.yCoord (R.topNode u) : ℝ)),
      ⟨rfl, Nat.cast_le.mpr hy⟩, ⟨rfl, Nat.cast_le.mpr hx1, Nat.cast_le.mpr hx2⟩⟩

/-- **Theorem 2 (`thm:RDVgeometric`, `main.tex:320-324`)**: Let `G` be a graph with an RDV
representation `R`, an ordered host tree `O`, and a bottom-up enumeration `σ : Fin n ≃ V`. Then
for any `i < j`, edge `(σ i, σ j)` exists in `G` if and only if the vertical segment `q(σ j)`
intersects the horizontal segment `s(σ i)`. -/
theorem rdv_adj_iff_vertSeg_inter_horizSeg (O : OrderedRootedTree T root) (R : RDVRep G T root)
    {n : ℕ} (σ : Fin n ≃ V) (hbu : R.IsBottomUpOrder σ) {i j : Fin n} (hij : i < j) :
    G.Adj (σ i) (σ j) ↔
      (vertSeg O R (σ j) ∩ horizSeg O R.toRootedCliqueTreeRep (σ i)).Nonempty := by
  have hy_bu : O.yCoord (R.topNode (σ j)) ≤ O.yCoord (R.topNode (σ i)) := by
    simpa [OrderedRootedTree.yCoord_eq_dist, R.top_eq_topNode] using hbu.dist_le (le_of_lt hij)
  rw [vertSeg_inter_horizSeg_nonempty_iff, R.adj_iff]
  have hne : σ i ≠ σ j := fun h ↦ ne_of_lt hij (σ.injective h)
  constructor
  · rintro ⟨_, hinter⟩
    have htop_mem : R.topNode (σ i) ∈ R.subtree (σ j) := by
      have h := R.top_mem_of_inter_of_dist_le hinter
        (by simpa [OrderedRootedTree.yCoord_eq_dist, R.top_eq_topNode] using hy_bu)
      simpa [R.top_eq_topNode] using h
    rw [R.mem_subtree_iff] at htop_mem
    have hcoords := (O.isAncestor_iff_coords).mp htop_mem.2
    exact ⟨hcoords.2.1, hcoords.2.2, hy_bu, hcoords.1⟩
  · rintro ⟨hx1, hx2, _, hy2⟩
    have hanc_bot : R.isTree.IsAncestor root (R.topNode (σ i)) (R.botNode (σ j)) :=
      (O.isAncestor_iff_coords).mpr ⟨hy2, hx1, hx2⟩
    have hanc_top : R.isTree.IsAncestor root (R.topNode (σ j)) (R.topNode (σ i)) :=
      (isAncestor_iff_dist_le_of_common_descendant R.isTree (R.top_isAncestor_bot (σ j))
        hanc_bot).mpr hy_bu
    refine ⟨hne, R.topNode (σ i), ?_, ?_⟩
    · rw [R.mem_subtree_iff]
      exact ⟨R.isTree.isAncestor_refl root _, R.top_isAncestor_bot (σ i)⟩
    · rw [R.mem_subtree_iff]
      exact ⟨hanc_top, hanc_bot⟩

/-- **Observation 1 (`main.tex:367-374`)**: For `i < j` in a bottom-up enumeration (so `v_i` is
eligible to lie in the free set `F` when processing `v_j`), the upward vertical ray `q⃗(v_j)`
intersects `s(v_i)` if and only if the vertical segment `q(v_j)` intersects `s(v_i)` (hence iff
`(v_i, v_j)` is an edge). -/
theorem rdv_upwardRay_inter_iff_vertSeg_inter (O : OrderedRootedTree T root) (R : RDVRep G T root)
    {n : ℕ} (σ : Fin n ≃ V) (hbu : R.IsBottomUpOrder σ) {i j : Fin n} (hij : i < j) :
    (upwardRay O R (σ j) ∩ horizSeg O R.toRootedCliqueTreeRep (σ i)).Nonempty ↔
      (vertSeg O R (σ j) ∩ horizSeg O R.toRootedCliqueTreeRep (σ i)).Nonempty := by
  have hy_bu : O.yCoord (R.topNode (σ j)) ≤ O.yCoord (R.topNode (σ i)) := by
    simpa [OrderedRootedTree.yCoord_eq_dist, R.top_eq_topNode] using hbu.dist_le (le_of_lt hij)
  rw [upwardRay_inter_horizSeg_nonempty_iff, vertSeg_inter_horizSeg_nonempty_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hy_bu, h3⟩, fun ⟨h1, h2, _, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- **Observation 1 (`main.tex:377-378`)**: Among segments `s(v_i)` intersected by the upward ray
`q⃗(v_j)` (which starts at `y(b(v_j))` and travels toward smaller `y`), the segment hit first
(minimizing vertical travel distance `y(b(v_j)) - y(t(v_i))`) is precisely the segment maximizing
`y(t(v_i))`. -/
theorem rdv_firstHit_upwardRay_iff_max_y (O : OrderedRootedTree T root) (R : RDVRep G T root)
    {j i₁ i₂ : V}
    (h₁ : (upwardRay O R j ∩ horizSeg O R.toRootedCliqueTreeRep i₁).Nonempty)
    (h₂ : (upwardRay O R j ∩ horizSeg O R.toRootedCliqueTreeRep i₂).Nonempty) :
    ((O.yCoord (R.botNode j) : ℝ) - (O.yCoord (R.topNode i₁) : ℝ) ≤
        (O.yCoord (R.botNode j) : ℝ) - (O.yCoord (R.topNode i₂) : ℝ)) ↔
      O.yCoord (R.topNode i₂) ≤ O.yCoord (R.topNode i₁) := by
  have hy₁ := ((upwardRay_inter_horizSeg_nonempty_iff O R i₁ j).mp h₁).2.2
  have hy₂ := ((upwardRay_inter_horizSeg_nonempty_iff O R i₂ j).mp h₂).2.2
  constructor
  · intro h
    have h' : (O.yCoord (R.topNode i₂) : ℝ) ≤ (O.yCoord (R.topNode i₁) : ℝ) := by linarith
    exact Nat.cast_le.mp h'
  · intro h
    have h' : (O.yCoord (R.topNode i₂) : ℝ) ≤ (O.yCoord (R.topNode i₁) : ℝ) := Nat.cast_le.mpr h
    linarith

/-! ## Disjointness perturbation note & repairs (`main.tex:386-388`) -/

/-- Literal perturbation from `main.tex:387`: shift `s(σ i)`'s `y`-coordinate upward by
`(n - (i + 1)) / n` (matching 1-based indexing `1 ≤ i + 1 ≤ n`). -/
def shiftedHorizSegPlus (O : OrderedRootedTree T root) (R : RDVRep G T root)
    {n : ℕ} (σ : Fin n ≃ V) (i : Fin n) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 = (O.yCoord (R.topNode (σ i)) : ℝ) +
      ((n - (i.val + 1) : ℕ) : ℝ) / (n : ℝ) ∧
    (O.xCoord (R.topNode (σ i)) : ℝ) ≤ p.1 ∧ p.1 ≤ (O.rightX (R.topNode (σ i)) : ℝ)}

/-- **Formalization Note counterexample (`main.tex:386-388`)**: Shifting `s(v_i)` by
`+(n - i) / n` without shifting the query ray `q⃗(v_j)` breaks ray-shooting intersection
equivalence whenever `y(t(v_i)) = y(b(v_j))`. Witnessed on the non-degenerate 2-vertex RDV graph
`K₂` on the 2-node rooted path tree `0 - 1` (`P(v₁) = {1}`, `P(v₂) = {0, 1}`). -/
theorem shiftedHorizSegPlus_unshifted_ray_counterexample :
    ∃ (T : SimpleGraph (Fin 2)) (root : Fin 2) (O : OrderedRootedTree T root)
      (G : SimpleGraph (Fin 2)) (R : RDVRep G T root) (σ : Fin 2 ≃ Fin 2),
      R.IsBottomUpOrder σ ∧
      G.Adj (σ 0) (σ 1) ∧
      (upwardRay O R (σ 1) ∩ shiftedHorizSegPlus O R σ 0) = ∅ := by
  let T : SimpleGraph (Fin 2) := SimpleGraph.fromRel (fun a b : Fin 2 ↦ a = 0 ∧ b = 1)
  have hT_adj : ∀ a b : Fin 2, T.Adj a b ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hT_conn : T.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    have h01 : T.Adj 0 1 := (hT_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
    fin_cases a <;> fin_cases b
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.symm.reachable
    · exact Reachable.refl 1
  have hT_acyc : T.IsAcyclic := by
    intro v c hc
    have hlen := hc.three_le_length
    have hnodup := hc.support_nodup
    have hcard : c.support.tail.length ≤ Fintype.card (Fin 2) := by
      simpa using hnodup.length_le_card
    have hlen_tail : c.support.tail.length = c.length := by
      rw [List.length_tail, Walk.length_support]; omega
    simp only [Fintype.card_fin] at hcard
    omega
  have hT : T.IsTree := ⟨hT_conn, hT_acyc⟩
  have h01 : T.Adj 0 1 := (hT_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have hdist0 : T.dist 0 0 = 0 := SimpleGraph.dist_self
  have hdist1 : T.dist 0 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h01
  have hchild0 : ∀ c : Fin 2, hT.IsChild 0 0 c ↔ c = 1 := by
    intro c
    rw [hT.isChild_iff_adj_and_dist_eq, hdist0]
    fin_cases c <;> simp [hT_adj, hdist1]
  have hchild1 : ∀ c : Fin 2, hT.IsChild 0 1 c ↔ False := by
    intro c
    rw [hT.isChild_iff_adj_and_dist_eq, hdist1]
    fin_cases c <;> simp [hT_adj, hdist1]
  let O : OrderedRootedTree T 0 :=
    { isTree := hT
      childrenList := fun u ↦ if u = 0 then [1] else []
      childrenList_nodup := fun u ↦ by fin_cases u <;> simp
      mem_childrenList_iff := fun u c ↦ by
        fin_cases u
        · simp [hchild0]
        · simp [hchild1] }
  let topN : Fin 2 → Fin 2 := ![1, 0]
  let botN : Fin 2 → Fin 2 := ![1, 1]
  have hanc : ∀ v : Fin 2, hT.IsAncestor 0 (topN v) (botN v) := by
    intro v; fin_cases v
    · exact hT.isAncestor_refl 0 1
    · exact hT.isAncestor_root 0 1
  have hadj : ∀ u v : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj u v ↔
      u ≠ v ∧ (downwardPath hT 0 (topN u) (botN u) ∩
        downwardPath hT 0 (topN v) (botN v)).Nonempty := by
    intro u v
    simp only [SimpleGraph.top_adj]
    refine ⟨fun hne ↦ ⟨hne, 1, ?_, ?_⟩, fun h ↦ h.1⟩
    · rw [mem_downwardPath_iff]
      fin_cases u
      · exact ⟨hT.isAncestor_refl 0 1, hT.isAncestor_refl 0 1⟩
      · exact ⟨hT.isAncestor_root 0 1, hT.isAncestor_refl 0 1⟩
    · rw [mem_downwardPath_iff]
      fin_cases v
      · exact ⟨hT.isAncestor_refl 0 1, hT.isAncestor_refl 0 1⟩
      · exact ⟨hT.isAncestor_root 0 1, hT.isAncestor_refl 0 1⟩
  let R : RDVRep (⊤ : SimpleGraph (Fin 2)) T 0 := RDVRep.ofTopBot hT 0 topN botN hanc hadj
  refine ⟨T, 0, O, ⊤, R, Equiv.refl (Fin 2), ?_, ?_, ?_⟩
  · rw [RootedCliqueTreeRep.isBottomUpOrder_iff]
    intro i j hij
    simp only [Equiv.refl_apply, R.top_eq_topNode, R, RDVRep.ofTopBot_topNode]
    fin_cases i <;> fin_cases j <;> simp [topN, hdist1] at hij ⊢
  · simp
  · ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, upwardRay,
      shiftedHorizSegPlus, Set.mem_ofPred_eq]
    rintro ⟨⟨_, hy⟩, ⟨hy_eq, _, _⟩⟩
    have htop0 : R.topNode 0 = 1 := RDVRep.ofTopBot_topNode hT 0 topN botN hanc hadj 0
    have hbot1 : R.botNode 1 = 1 := RDVRep.ofTopBot_botNode hT 0 topN botN hanc hadj 1
    simp only [Equiv.refl_apply, OrderedRootedTree.yCoord_eq_dist, htop0, hbot1, hdist1] at hy hy_eq
    norm_num at hy hy_eq
    linarith

/-- **Disjointness Repair (a)**: Shift `s(σ i)`'s `y`-coordinate by `-(i + 1) / (n + 1)` while
keeping the upward ray `q⃗(σ j)` completely unchanged. -/
def shiftedHorizSegMinus (O : OrderedRootedTree T root) (R : RDVRep G T root)
    {n : ℕ} (σ : Fin n ≃ V) (i : Fin n) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 = (O.yCoord (R.topNode (σ i)) : ℝ) -
      ((i.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ∧
    (O.xCoord (R.topNode (σ i)) : ℝ) ≤ p.1 ∧ p.1 ≤ (O.rightX (R.topNode (σ i)) : ℝ)}

/-- **Properties of Repair (a) (`shiftedHorizSegMinus`)**:
1. All `n` horizontal segments are pairwise disjoint (strictly ordered in `y` by index `i`).
2. For `i < j`, the unshifted upward ray `q⃗(σ j)` intersects `shiftedHorizSegMinus i` iff
   `(σ i, σ j)` is an edge of `G`.
3. Among all intersected segments, maximizing the shifted `y`-coordinate is strictly equivalent
   to minimizing index `i`. -/
theorem shiftedHorizSegMinus_spec (O : OrderedRootedTree T root) (R : RDVRep G T root)
    {n : ℕ} (σ : Fin n ≃ V) (hbu : R.IsBottomUpOrder σ) :
    (∀ i₁ i₂ : Fin n, i₁ < i₂ →
      (O.yCoord (R.topNode (σ i₂)) : ℝ) - ((i₂.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) <
      (O.yCoord (R.topNode (σ i₁)) : ℝ) - ((i₁.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ∧
    (∀ i₁ i₂ : Fin n, i₁ ≠ i₂ →
      Disjoint (shiftedHorizSegMinus O R σ i₁) (shiftedHorizSegMinus O R σ i₂)) ∧
    (∀ {i j : Fin n}, i < j →
      (G.Adj (σ i) (σ j) ↔
        (upwardRay O R (σ j) ∩ shiftedHorizSegMinus O R σ i).Nonempty)) := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hstrict : ∀ i₁ i₂ : Fin n, i₁ < i₂ →
      (O.yCoord (R.topNode (σ i₂)) : ℝ) - ((i₂.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) <
      (O.yCoord (R.topNode (σ i₁)) : ℝ) - ((i₁.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    intro i₁ i₂ hlt
    have hy : (O.yCoord (R.topNode (σ i₂)) : ℝ) ≤ (O.yCoord (R.topNode (σ i₁)) : ℝ) := by
      exact Nat.cast_le.mpr (by
        simpa [OrderedRootedTree.yCoord_eq_dist, R.top_eq_topNode] using hbu.dist_le (le_of_lt hlt))
    have hi : ((i₁.val + 1 : ℕ) : ℝ) < ((i₂.val + 1 : ℕ) : ℝ) := by
      exact Nat.cast_lt.mpr (by omega)
    have hdiv : ((i₁.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) <
        ((i₂.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) :=
      div_lt_div_of_pos_right hi hn_pos
    linarith
  refine ⟨hstrict, ?_, ?_⟩
  · intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hstrict i₁ i₂ hlt
      have h1 := hp₁.1; have h2 := hp₂.1; linarith
    · have := hstrict i₂ i₁ hgt
      have h1 := hp₁.1; have h2 := hp₂.1; linarith
  · intro i j hij
    rw [rdv_adj_iff_vertSeg_inter_horizSeg O R σ hbu hij,
      ← rdv_upwardRay_inter_iff_vertSeg_inter O R σ hbu hij,
      upwardRay_inter_horizSeg_nonempty_iff]
    have hfrac_pos : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
    have hfrac_lt1 : ((i.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one hn_pos]
      exact Nat.cast_lt.mpr (by omega)
    simp only [Set.Nonempty, Set.mem_inter_iff, upwardRay, shiftedHorizSegMinus, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx1, hx2, hy⟩
      refine ⟨((O.xCoord (R.botNode (σ j)) : ℝ),
        (O.yCoord (R.topNode (σ i)) : ℝ) - ((i.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)),
        ⟨rfl, ?_⟩, ⟨rfl, Nat.cast_le.mpr hx1, Nat.cast_le.mpr hx2⟩⟩
      have hy' : (O.yCoord (R.topNode (σ i)) : ℝ) ≤ (O.yCoord (R.botNode (σ j)) : ℝ) :=
        Nat.cast_le.mpr hy
      linarith
    · rintro ⟨⟨x, y⟩, ⟨rfl, hy⟩, ⟨rfl, hx1, hx2⟩⟩
      refine ⟨Nat.cast_le.mp hx1, Nat.cast_le.mp hx2, ?_⟩
      by_contra hgt
      push Not at hgt
      have hge : (O.yCoord (R.botNode (σ j)) : ℝ) + 1 ≤ (O.yCoord (R.topNode (σ i)) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      linarith

/-- **Disjointness Repair (b)**: Shift the upward ray origin `q⃗(σ j)` upward in `y` by
`(n - 1) / n` to match the literal `+(n - (i + 1)) / n` horizontal shift `shiftedHorizSegPlus`. -/
def shiftedUpwardRayPlus (O : OrderedRootedTree T root) (R : RDVRep G T root)
    (n : ℕ) (v : V) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 = (O.xCoord (R.botNode v) : ℝ) ∧
    p.2 ≤ (O.yCoord (R.botNode v) : ℝ) + ((n - 1 : ℕ) : ℝ) / (n : ℝ)}

/-- **Properties of Repair (b) (`shiftedHorizSegPlus` + `shiftedUpwardRayPlus`)**:
pairwise disjointness, exact intersection iff adjacency for `i < j`, and strict alignment of
maximum shifted `y` with minimum index `i`. -/
theorem shiftedHorizSegPlus_shiftedUpwardRayPlus_spec (O : OrderedRootedTree T root)
    (R : RDVRep G T root) {n : ℕ} (σ : Fin n ≃ V) (hbu : R.IsBottomUpOrder σ) :
    (∀ i₁ i₂ : Fin n, i₁ < i₂ →
      (O.yCoord (R.topNode (σ i₂)) : ℝ) + ((n - (i₂.val + 1) : ℕ) : ℝ) / (n : ℝ) <
      (O.yCoord (R.topNode (σ i₁)) : ℝ) + ((n - (i₁.val + 1) : ℕ) : ℝ) / (n : ℝ)) ∧
    (∀ i₁ i₂ : Fin n, i₁ ≠ i₂ →
      Disjoint (shiftedHorizSegPlus O R σ i₁) (shiftedHorizSegPlus O R σ i₂)) ∧
    (∀ {i j : Fin n}, i < j →
      (G.Adj (σ i) (σ j) ↔
        (shiftedUpwardRayPlus O R n (σ j) ∩ shiftedHorizSegPlus O R σ i).Nonempty)) := by
  have hstrict : ∀ i₁ i₂ : Fin n, i₁ < i₂ →
      (O.yCoord (R.topNode (σ i₂)) : ℝ) + ((n - (i₂.val + 1) : ℕ) : ℝ) / (n : ℝ) <
      (O.yCoord (R.topNode (σ i₁)) : ℝ) + ((n - (i₁.val + 1) : ℕ) : ℝ) / (n : ℝ) := by
    intro i₁ i₂ hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.isLt)
    have hy : (O.yCoord (R.topNode (σ i₂)) : ℝ) ≤ (O.yCoord (R.topNode (σ i₁)) : ℝ) :=
      Nat.cast_le.mpr (by
        simpa [OrderedRootedTree.yCoord_eq_dist, R.top_eq_topNode] using hbu.dist_le (le_of_lt hlt))
    have hnum : ((n - (i₂.val + 1) : ℕ) : ℝ) < ((n - (i₁.val + 1) : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (by omega)
    have hdiv := div_lt_div_of_pos_right hnum hn_pos
    linarith
  refine ⟨hstrict, ?_, ?_⟩
  · intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hstrict i₁ i₂ hlt; have h1 := hp₁.1; have h2 := hp₂.1; linarith
    · have := hstrict i₂ i₁ hgt; have h1 := hp₁.1; have h2 := hp₂.1; linarith
  · intro i j hij
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [rdv_adj_iff_vertSeg_inter_horizSeg O R σ hbu hij,
      ← rdv_upwardRay_inter_iff_vertSeg_inter O R σ hbu hij,
      upwardRay_inter_horizSeg_nonempty_iff]
    simp only [Set.Nonempty, Set.mem_inter_iff, shiftedUpwardRayPlus, shiftedHorizSegPlus,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx1, hx2, hy⟩
      refine ⟨((O.xCoord (R.botNode (σ j)) : ℝ),
        (O.yCoord (R.topNode (σ i)) : ℝ) + ((n - (i.val + 1) : ℕ) : ℝ) / (n : ℝ)),
        ⟨rfl, ?_⟩, ⟨rfl, Nat.cast_le.mpr hx1, Nat.cast_le.mpr hx2⟩⟩
      have hy' : (O.yCoord (R.topNode (σ i)) : ℝ) ≤ (O.yCoord (R.botNode (σ j)) : ℝ) :=
        Nat.cast_le.mpr hy
      have hnum : ((n - (i.val + 1) : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hn_pos)
      linarith
    · rintro ⟨⟨x, y⟩, ⟨rfl, hy⟩, ⟨rfl, hx1, hx2⟩⟩
      refine ⟨Nat.cast_le.mp hx1, Nat.cast_le.mp hx2, ?_⟩
      by_contra hgt
      push Not at hgt
      have hge : (O.yCoord (R.botNode (σ j)) : ℝ) + 1 ≤ (O.yCoord (R.topNode (σ i)) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      have h0 : (0 : ℝ) ≤ ((n - (i.val + 1) : ℕ) : ℝ) / (n : ℝ) := by positivity
      have hlt1 : ((n - 1 : ℕ) : ℝ) / (n : ℝ) < 1 := by
        rw [div_lt_one hn_pos]
        exact Nat.cast_lt.mpr (by omega)
      linarith

/-! ## Section 4: `Δ`-leaf geometric reduction (`main.tex:521-525`) -/

/-- The vertical query segment `q_m(v)` associated with a leaf endpoint `b` of `T(v)` in a
rooted clique-tree (`main.tex:522`). -/
def leafVertSeg (O : OrderedRootedTree T root) (R : RootedCliqueTreeRep G T root) (v : V) (b : U) :
    Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 = (O.xCoord b : ℝ) ∧
    (O.yCoord (R.top v) : ℝ) ≤ p.2 ∧ p.2 ≤ (O.yCoord b : ℝ)}

/-- The upward vertical ray `q⃗_m(v)` originating at `(x(b), y(b))` for a leaf `b` of `T(v)`
(`main.tex:522`). -/
def leafUpwardRay (O : OrderedRootedTree T root) (b : U) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 = (O.xCoord b : ℝ) ∧ p.2 ≤ (O.yCoord b : ℝ)}

/-- **Section 4 geometric reduction (`main.tex:522`)**: In a `BoundedLeafCliqueTreeRep` with
bottom-up enumeration `σ`, for any `i < j`, `(σ i, σ j)` is an edge of `G` iff at least one of
the leaf query segments `q_m(σ j)` intersects `s(σ i)` (equivalently, iff at least one upward
leaf ray `q⃗_m(σ j)` intersects `s(σ i)`). -/
theorem boundedLeaf_adj_iff_exists_leafVertSeg_inter_horizSeg (O : OrderedRootedTree T root)
    {Δ : ℕ} (R : BoundedLeafCliqueTreeRep G T root Δ) {n : ℕ} (σ : Fin n ≃ V)
    (hbu : R.IsBottomUpOrder σ) {i j : Fin n} (hij : i < j) :
    G.Adj (σ i) (σ j) ↔
      ∃ b ∈ R.leaves (σ j),
        (leafVertSeg O R.toRootedCliqueTreeRep (σ j) b ∩
          horizSeg O R.toRootedCliqueTreeRep (σ i)).Nonempty := by
  have hy_bu : O.yCoord (R.top (σ j)) ≤ O.yCoord (R.top (σ i)) :=
    hbu.dist_le (le_of_lt hij)
  have hne : σ i ≠ σ j := fun h ↦ ne_of_lt hij (σ.injective h)
  rw [R.adj_iff]
  constructor
  · rintro ⟨_, hinter⟩
    have htop_mem : R.top (σ i) ∈ R.subtree (σ j) :=
      R.top_mem_of_inter_of_dist_le hinter hy_bu
    rw [R.subtree_eq_biUnion_paths (σ j)] at htop_mem
    simp only [Set.mem_iUnion] at htop_mem
    obtain ⟨b, hb_mem, hpath⟩ := htop_mem
    have hanc_b : R.isTree.IsAncestor root (R.top (σ i)) b :=
      ((mem_downwardPath_iff R.isTree).mp hpath).2
    have hcoords := (O.isAncestor_iff_coords).mp hanc_b
    refine ⟨b, hb_mem, ((O.xCoord b : ℝ), (O.yCoord (R.top (σ i)) : ℝ)), ?_, ?_⟩
    · exact ⟨rfl, Nat.cast_le.mpr hy_bu, Nat.cast_le.mpr hcoords.1⟩
    · exact ⟨rfl, Nat.cast_le.mpr hcoords.2.1, Nat.cast_le.mpr hcoords.2.2⟩
  · rintro ⟨b, hb_mem, ⟨x, y⟩, ⟨rfl, _, hy2⟩, ⟨rfl, hx1, hx2⟩⟩
    have hanc_b : R.isTree.IsAncestor root (R.top (σ i)) b :=
      (O.isAncestor_iff_coords).mpr
        ⟨Nat.cast_le.mp hy2, Nat.cast_le.mp hx1, Nat.cast_le.mp hx2⟩
    have htb : R.isTree.IsAncestor root (R.top (σ j)) b :=
      R.top_isAncestor (σ j) (R.leaves_subset (σ j) hb_mem)
    have hanc_top : R.isTree.IsAncestor root (R.top (σ j)) (R.top (σ i)) :=
      (isAncestor_iff_dist_le_of_common_descendant R.isTree htb hanc_b).mpr hy_bu
    have hmem_j : R.top (σ i) ∈ R.subtree (σ j) := by
      rw [R.subtree_eq_biUnion_paths (σ j)]
      simp only [Set.mem_iUnion]
      exact ⟨b, hb_mem, (mem_downwardPath_iff R.isTree).mpr ⟨hanc_top, hanc_b⟩⟩
    exact ⟨hne, R.top (σ i), R.top_mem (σ i), hmem_j⟩

/-- Upward-ray version of the Section 4 `Δ`-leaf geometric reduction (`main.tex:522-523`). -/
theorem boundedLeaf_adj_iff_exists_leafUpwardRay_inter_horizSeg (O : OrderedRootedTree T root)
    {Δ : ℕ} (R : BoundedLeafCliqueTreeRep G T root Δ) {n : ℕ} (σ : Fin n ≃ V)
    (hbu : R.IsBottomUpOrder σ) {i j : Fin n} (hij : i < j) :
    G.Adj (σ i) (σ j) ↔
      ∃ b ∈ R.leaves (σ j),
        (leafUpwardRay O b ∩ horizSeg O R.toRootedCliqueTreeRep (σ i)).Nonempty := by
  have hy_bu : O.yCoord (R.top (σ j)) ≤ O.yCoord (R.top (σ i)) :=
    hbu.dist_le (le_of_lt hij)
  rw [boundedLeaf_adj_iff_exists_leafVertSeg_inter_horizSeg O R σ hbu hij]
  constructor
  · rintro ⟨b, hb, p, ⟨hp1, _, hp3⟩, hps⟩
    exact ⟨b, hb, p, ⟨hp1, hp3⟩, hps⟩
  · rintro ⟨b, hb, p, ⟨hp1, hp3⟩, hps⟩
    refine ⟨b, hb, p, ⟨hp1, ?_, hp3⟩, hps⟩
    rw [hps.1]
    exact Nat.cast_le.mpr hy_bu

/-! ## Linear-size RDV representation (`main.tex:407-410`) -/

private theorem isTree_comap {α β : Type*} {T : SimpleGraph β} (hT : T.IsTree) (e : α ≃ β) :
    (T.comap e).IsTree := by
  have hne : Nonempty α := ⟨e.symm hT.1.nonempty.some⟩
  let f : T.comap e ≃g T := ⟨e, Iff.rfl⟩
  refine ⟨⟨fun x y ↦ ?_⟩, fun {v} c hc ↦ ?_⟩
  · have h := (hT.1 (e x) (e y)).map f.symm.toHom
    have hx : f.symm.toHom (e x) = x := e.symm_apply_apply x
    have hy : f.symm.toHom (e y) = y := e.symm_apply_apply y
    rwa [hx, hy] at h
  · exact hT.isAcyclic (c.map f.toHom) (hc.map f.injective)

private theorem tree_isAncestor_comap_iff {α β : Type*} {T : SimpleGraph β}
    (hT : T.IsTree) (e : α ≃ β) (root a b : α) :
    (isTree_comap hT e).IsAncestor root a b ↔ hT.IsAncestor (e root) (e a) (e b) := by
  classical
  let hT' := isTree_comap hT e
  let f : T.comap e ≃g T := ⟨e, Iff.rfl⟩
  have hpath_eq : (hT'.uniquePath root b).map f.toHom = hT.uniquePath (e root) (e b) := by
    have hp : ((hT'.uniquePath root b).map f.toHom).IsPath :=
      (hT'.uniquePath_isPath root b).map f.injective
    exact hT.uniquePath_eq_of_isPath hp
  change a ∈ (hT'.uniquePath root b).support ↔ e a ∈ (hT.uniquePath (e root) (e b)).support
  rw [← hpath_eq, SimpleGraph.Walk.support_map, List.mem_map]
  constructor
  · intro ha; exact ⟨a, ha, rfl⟩
  · rintro ⟨x, hx, hxe⟩; exact f.injective hxe ▸ hx

/-- **Linear-size RDV representation (`main.tex:407-410`)**: Every finite RDV graph `G` on `n`
vertices admits an RDV representation on a rooted host tree with `m` nodes where
`1 ≤ m ≤ n + 1`. -/
theorem IsRDVGraph.exists_linear_rdvRep [Fintype V] (hG : IsRDVGraph G) :
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (root : Fin m),
      1 ≤ m ∧ m ≤ Fintype.card V + 1 ∧ Nonempty (RDVRep G T root) := by
  classical
  obtain ⟨U, T, root, ⟨R⟩⟩ := isRDVGraph_iff.mp hG
  let S : Finset U := insert root (Finset.univ.image R.topNode)
  have hrootS : root ∈ S := Finset.mem_insert_self root _
  have hScard_pos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨root, hrootS⟩
  have hScard_le : S.card ≤ Fintype.card V + 1 := by
    calc S.card ≤ (Finset.univ.image R.topNode).card + 1 := Finset.card_insert_le _ _
      _ ≤ Finset.univ.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = Fintype.card V + 1 := by simp
  let rootS : { u : U // u ∈ S } := ⟨root, hrootS⟩
  have hanc_eq_of_dist : ∀ {u w : U}, R.isTree.IsAncestor root u w →
      T.dist root u = T.dist root w → u = w := by
    intro u w huw hd
    exact R.isTree.isAncestor_antisymm huw
      ((isAncestor_iff_dist_le_of_common_descendant R.isTree (R.isTree.isAncestor_refl root w)
        huw).mpr hd.ge)
  -- Deepest ancestor in `S` of any `u : U`
  have hA_ne : ∀ u : U, (S.filter (fun s ↦ R.isTree.IsAncestor root s u)).Nonempty :=
    fun u ↦ ⟨root, Finset.mem_filter.mpr ⟨hrootS, R.isTree.isAncestor_root root u⟩⟩
  let proj : U → { u : U // u ∈ S } := fun u ↦
    let h := (S.filter (fun s ↦ R.isTree.IsAncestor root s u)).exists_max_image
      (fun s ↦ T.dist root s) (hA_ne u)
    ⟨h.choose, (Finset.mem_filter.mp h.choose_spec.1).1⟩
  have hproj_anc : ∀ u : U, R.isTree.IsAncestor root (proj u).1 u := fun u ↦ by
    dsimp only [proj]
    exact (Finset.mem_filter.mp
      ((S.filter (fun s ↦ R.isTree.IsAncestor root s u)).exists_max_image
        (fun s ↦ T.dist root s) (hA_ne u)).choose_spec.1).2
  have hproj_max : ∀ u : U, ∀ s ∈ S, R.isTree.IsAncestor root s u →
      T.dist root s ≤ T.dist root (proj u).1 := fun u s hs hsu ↦ by
    dsimp only [proj]
    exact ((S.filter (fun s ↦ R.isTree.IsAncestor root s u)).exists_max_image
      (fun s ↦ T.dist root s) (hA_ne u)).choose_spec.2 s (Finset.mem_filter.mpr ⟨hs, hsu⟩)
  have hproj_iff : ∀ (u : U) (s : { u : U // u ∈ S }),
      R.isTree.IsAncestor root s.1 u ↔ R.isTree.IsAncestor root s.1 (proj u).1 := by
    intro u s
    constructor
    · intro hsu
      exact (isAncestor_iff_dist_le_of_common_descendant R.isTree hsu (hproj_anc u)).mpr
        (hproj_max u s.1 s.2 hsu)
    · intro hsp
      exact R.isTree.isAncestor_trans hsp (hproj_anc u)
  -- Parent function on `S`: deepest proper ancestor in `S`
  have hP_ne : ∀ x : { u : U // u ∈ S }, x ≠ rootS →
      (S.filter (fun s ↦ R.isTree.IsAncestor root s x.1 ∧ s ≠ x.1)).Nonempty := by
    intro x hx
    refine ⟨root, Finset.mem_filter.mpr ⟨hrootS, R.isTree.isAncestor_root root x.1, ?_⟩⟩
    intro h
    exact hx (Subtype.ext h.symm)
  let par : { u : U // u ∈ S } → { u : U // u ∈ S } := fun x ↦
    if hx : x = rootS then rootS
    else
      let h := (S.filter (fun s ↦ R.isTree.IsAncestor root s x.1 ∧ s ≠ x.1)).exists_max_image
        (fun s ↦ T.dist root s) (hP_ne x hx)
      ⟨h.choose, (Finset.mem_filter.mp h.choose_spec.1).1⟩
  have hpar_anc : ∀ x : { u : U // u ∈ S }, x ≠ rootS →
      R.isTree.IsAncestor root (par x).1 x.1 := by
    intro x hx
    simp only [par, hx, dite_false]
    exact (Finset.mem_filter.mp
      ((S.filter (fun s ↦ R.isTree.IsAncestor root s x.1 ∧ s ≠ x.1)).exists_max_image
        (fun s ↦ T.dist root s) (hP_ne x hx)).choose_spec.1).2.1
  have hpar_ne : ∀ x : { u : U // u ∈ S }, x ≠ rootS → par x ≠ x := by
    intro x hx hEq
    have hne : (par x).1 ≠ x.1 := by
      simp only [par, hx, dite_false]
      exact (Finset.mem_filter.mp
        ((S.filter (fun s ↦ R.isTree.IsAncestor root s x.1 ∧ s ≠ x.1)).exists_max_image
          (fun s ↦ T.dist root s) (hP_ne x hx)).choose_spec.1).2.2
    exact hne (congrArg Subtype.val hEq)
  have hpar_dist : ∀ x : { u : U // u ∈ S }, x ≠ rootS →
      T.dist root (par x).1 < T.dist root x.1 := by
    intro x hx
    have hle := R.isTree.vertexLength_le_of_isAncestor (hpar_anc x hx)
    refine lt_of_le_of_ne hle fun hd ↦
      hpar_ne x hx (Subtype.ext (hanc_eq_of_dist (hpar_anc x hx) hd))
  have hpar_max : ∀ (x s : { u : U // u ∈ S }), x ≠ rootS →
      R.isTree.IsAncestor root s.1 x.1 → s ≠ x →
      R.isTree.IsAncestor root s.1 (par x).1 := by
    intro x s hx hsx hne
    have hle : T.dist root s.1 ≤ T.dist root (par x).1 := by
      simp only [par, hx, dite_false]
      exact ((S.filter (fun t ↦ R.isTree.IsAncestor root t x.1 ∧ t ≠ x.1)).exists_max_image
        (fun t ↦ T.dist root t) (hP_ne x hx)).choose_spec.2 s.1
        (Finset.mem_filter.mpr ⟨s.2, hsx, fun h ↦ hne (Subtype.ext h)⟩)
    exact (isAncestor_iff_dist_le_of_common_descendant R.isTree hsx (hpar_anc x hx)).mpr hle
  -- Contracted tree `T'` on `{ u : U // u ∈ S }`
  let T' : SimpleGraph { u : U // u ∈ S } :=
    { Adj := fun a b ↦ a ≠ b ∧ (par a = b ∨ par b = a)
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have : Nonempty { u : U // u ∈ S } := ⟨rootS⟩
  have hT'_conn : T'.Connected := by
    have hreach : ∀ d : ℕ, ∀ x : { u : U // u ∈ S }, T.dist root x.1 = d →
        T'.Reachable rootS x := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro x hdx
        by_cases hx : x = rootS
        · subst hx; exact SimpleGraph.Reachable.refl rootS
        · have hlt : T.dist root (par x).1 < d := hdx ▸ hpar_dist x hx
          have hr : T'.Reachable rootS (par x) := ih _ hlt (par x) rfl
          have hadj : T'.Adj (par x) x := ⟨hpar_ne x hx, Or.inr rfl⟩
          exact hr.trans hadj.reachable
    exact ⟨fun a b ↦ (hreach _ a rfl).symm.trans (hreach _ b rfl)⟩
  have hT'_acyc : T'.IsAcyclic := by
    intro v c hc
    have hsup_ne : c.support.toFinset.Nonempty :=
      ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨u, hu_mem, humax⟩ :=
      c.support.toFinset.exists_max_image (fun x ↦ T.dist root x.1) hsup_ne
    have hu_sup : u ∈ c.support := List.mem_toFinset.mp hu_mem
    let c' := c.rotate u hu_sup
    have hc' : c'.IsCycle := hc.rotate hu_sup
    have hlen : 3 ≤ c'.length := hc'.three_le_length
    let a := c'.getVert 1
    let b := c'.getVert (c'.length - 1)
    have ha_adj : T'.Adj u a := by
      have h := c'.adj_getVert_succ (i := 0) (by omega)
      simpa [a] using h
    have hb_adj : T'.Adj b u := by
      have h := c'.adj_getVert_succ (i := c'.length - 1) (by omega)
      have heq : c'.length - 1 + 1 = c'.length := by omega
      rw [heq, SimpleGraph.Walk.getVert_length] at h
      exact h
    have ha_sup : a ∈ c.support :=
      (c.mem_support_rotate_iff u hu_sup).mp (c'.getVert_mem_support 1)
    have hb_sup : b ∈ c.support :=
      (c.mem_support_rotate_iff u hu_sup).mp (c'.getVert_mem_support (c'.length - 1))
    have ha_le : T.dist root a.1 ≤ T.dist root u.1 :=
      humax a (List.mem_toFinset.mpr ha_sup)
    have hb_le : T.dist root b.1 ≤ T.dist root u.1 :=
      humax b (List.mem_toFinset.mpr hb_sup)
    have hpar_eq_of_adj : ∀ x, T'.Adj u x → T.dist root x.1 ≤ T.dist root u.1 → par u = x := by
      intro x ⟨hne, h⟩ hle
      rcases h with h1 | h2
      · exact h1
      · by_cases hx : x = rootS
        · subst hx
          simp only [par, dite_true] at h2
          exact (hne h2.symm).elim
        · have hlt := hpar_dist x hx
          rw [h2] at hlt
          omega
    have hpa : par u = a := hpar_eq_of_adj a ha_adj ha_le
    have hpb : par u = b := hpar_eq_of_adj b hb_adj.symm hb_le
    have hab : a = b := hpa.symm.trans hpb
    have hnod : c'.support.tail.Nodup := hc'.support_nodup
    have hget_tail : ∀ k (hk : k < c'.length),
        c'.support.tail[k]'(by rw [List.length_tail, SimpleGraph.Walk.length_support]; omega) =
          c'.getVert (k + 1) := by
      intro k hk
      rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem c' (by omega)]
    have h1 :
        c'.support.tail[0]'(by rw [List.length_tail, SimpleGraph.Walk.length_support]; omega) =
        c'.support.tail[c'.length - 2]'(by
          rw [List.length_tail, SimpleGraph.Walk.length_support]; omega) := by
      rw [hget_tail 0 (by omega), hget_tail (c'.length - 2) (by omega)]
      have hidx : c'.length - 2 + 1 = c'.length - 1 := by omega
      rw [hidx]
      exact hab
    have heq_idx := (List.Nodup.getElem_inj_iff hnod).mp h1
    omega
  have hT' : T'.IsTree := ⟨hT'_conn, hT'_acyc⟩
  have hT'_anc : ∀ a b : { u : U // u ∈ S },
      hT'.IsAncestor rootS a b ↔ R.isTree.IsAncestor root a.1 b.1 := by
    have hmain : ∀ d : ℕ, ∀ b : { u : U // u ∈ S }, T.dist root b.1 = d →
        ∀ a : { u : U // u ∈ S },
          hT'.IsAncestor rootS a b ↔ R.isTree.IsAncestor root a.1 b.1 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro b hdb a
        by_cases hb : b = rootS
        · subst hb
          constructor
          · intro h
            have ha : a = rootS := hT'.isAncestor_antisymm h (hT'.isAncestor_root rootS a)
            subst ha; exact R.isTree.isAncestor_refl root root
          · intro h
            have ha : a.1 = root :=
              R.isTree.isAncestor_antisymm h (R.isTree.isAncestor_root root a.1)
            have ha' : a = rootS := Subtype.ext ha
            subst ha'; exact hT'.isAncestor_refl rootS rootS
        · have hlt : T.dist root (par b).1 < d := hdb ▸ hpar_dist b hb
          have hih := ih _ hlt (par b) rfl
          have hb_nmem : b ∉ (hT'.uniquePath rootS (par b)).support := by
            intro hmem
            have hanc_b : R.isTree.IsAncestor root b.1 (par b).1 := (hih b).mp hmem
            have hle : T.dist root b.1 ≤ T.dist root (par b).1 :=
              R.isTree.vertexLength_le_of_isAncestor hanc_b
            have hlt' := hpar_dist b hb
            omega
          have hadj : T'.Adj (par b) b := ⟨hpar_ne b hb, Or.inr rfl⟩
          let w : T'.Walk rootS b := (hT'.uniquePath rootS (par b)).concat hadj
          have hw_sup : w.support = (hT'.uniquePath rootS (par b)).support ++ [b] := by
            simp [w, SimpleGraph.Walk.support_concat]
          have hw_path : w.IsPath := by
            rw [SimpleGraph.Walk.isPath_def, hw_sup, List.nodup_append]
            refine ⟨(hT'.uniquePath_isPath rootS (par b)).support_nodup,
              List.nodup_singleton b, ?_⟩
            intro x hx y hy hxy
            rw [List.mem_singleton.mp hy] at hxy
            exact hb_nmem (hxy ▸ hx)
          have hpath_eq : hT'.uniquePath rootS b = w := (hT'.uniquePath_eq_of_isPath hw_path).symm
          change a ∈ (hT'.uniquePath rootS b).support ↔ R.isTree.IsAncestor root a.1 b.1
          rw [hpath_eq, hw_sup, List.mem_append, List.mem_singleton]
          change hT'.IsAncestor rootS a (par b) ∨ a = b ↔ R.isTree.IsAncestor root a.1 b.1
          rw [hih a]
          constructor
          · rintro (h | rfl)
            · exact R.isTree.isAncestor_trans h (hpar_anc b hb)
            · exact R.isTree.isAncestor_refl root a.1
          · intro hab
            by_cases heq : a = b
            · exact Or.inr heq
            · exact Or.inl (hpar_max b a hb hab heq)
    intro a b
    exact hmain _ b rfl a
  -- Build `RDVRep G T' rootS`
  let topS : V → { u : U // u ∈ S } := fun v ↦
    ⟨R.topNode v, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))⟩
  let botS : V → { u : U // u ∈ S } := fun v ↦ proj (R.botNode v)
  have htbS : ∀ v : V, hT'.IsAncestor rootS (topS v) (botS v) := by
    intro v
    rw [hT'_anc]
    exact (hproj_iff (R.botNode v) (topS v)).mp (R.top_isAncestor_bot v)
  have hadjS : ∀ u v : V, G.Adj u v ↔
      u ≠ v ∧ (downwardPath hT' rootS (topS u) (botS u) ∩
        downwardPath hT' rootS (topS v) (botS v)).Nonempty := by
    intro u v
    rw [R.adj_iff]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨w, hwu, hwv⟩
      rcases le_total (T.dist root (R.topNode u)) (T.dist root (R.topNode v)) with hle | hle
      · have htv : R.topNode v ∈ R.subtree u := by
          have h := R.top_mem_of_inter_of_dist_le ⟨w, hwv, hwu⟩
            (by simpa [R.top_eq_topNode] using hle)
          simpa [R.top_eq_topNode] using h
        rw [R.mem_subtree_iff] at htv
        refine ⟨topS v, ?_, ?_⟩
        · rw [mem_downwardPath_iff, hT'_anc, hT'_anc]
          exact ⟨htv.1, (hproj_iff (R.botNode u) (topS v)).mp htv.2⟩
        · rw [mem_downwardPath_iff]
          exact ⟨hT'.isAncestor_refl rootS _, htbS v⟩
      · have htu : R.topNode u ∈ R.subtree v := by
          have h := R.top_mem_of_inter_of_dist_le ⟨w, hwu, hwv⟩
            (by simpa [R.top_eq_topNode] using hle)
          simpa [R.top_eq_topNode] using h
        rw [R.mem_subtree_iff] at htu
        refine ⟨topS u, ?_, ?_⟩
        · rw [mem_downwardPath_iff]
          exact ⟨hT'.isAncestor_refl rootS _, htbS u⟩
        · rw [mem_downwardPath_iff, hT'_anc, hT'_anc]
          exact ⟨htu.1, (hproj_iff (R.botNode v) (topS u)).mp htu.2⟩
    · rintro ⟨x, hxu, hxv⟩
      rw [mem_downwardPath_iff, hT'_anc, hT'_anc] at hxu hxv
      refine ⟨x.1, ?_, ?_⟩
      · rw [R.mem_subtree_iff]
        exact ⟨hxu.1, (hproj_iff (R.botNode u) x).mpr hxu.2⟩
      · rw [R.mem_subtree_iff]
        exact ⟨hxv.1, (hproj_iff (R.botNode v) x).mpr hxv.2⟩
  -- Transport along `e : Fin S.card ≃ { u : U // u ∈ S }`
  let e : Fin S.card ≃ { u : U // u ∈ S } := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let T'' : SimpleGraph (Fin S.card) := T'.comap e
  let root'' : Fin S.card := e.symm rootS
  have hT'' : T''.IsTree := isTree_comap hT' e
  have hT''_anc : ∀ a b : Fin S.card,
      hT''.IsAncestor root'' a b ↔ hT'.IsAncestor rootS (e a) (e b) := by
    intro a b
    have h := tree_isAncestor_comap_iff hT' e root'' a b
    simpa [root'', e.apply_symm_apply] using h
  let R'' : RDVRep G T'' root'' :=
    RDVRep.ofTopBot hT'' root'' (fun v ↦ e.symm (topS v)) (fun v ↦ e.symm (botS v))
      (fun v ↦ by rw [hT''_anc]; simpa using htbS v)
      (fun u v ↦ by
        rw [hadjS u v]
        refine and_congr_right fun _ ↦ ?_
        constructor
        · rintro ⟨x, hxu, hxv⟩
          refine ⟨e.symm x, ?_, ?_⟩
          · rw [mem_downwardPath_iff, hT''_anc, hT''_anc]
            simpa using (mem_downwardPath_iff hT').mp hxu
          · rw [mem_downwardPath_iff, hT''_anc, hT''_anc]
            simpa using (mem_downwardPath_iff hT').mp hxv
        · rintro ⟨y, hyu, hyv⟩
          refine ⟨e y, ?_, ?_⟩
          · rw [mem_downwardPath_iff]
            have h := (mem_downwardPath_iff hT'').mp hyu
            rw [hT''_anc, hT''_anc] at h
            simpa using h
          · rw [mem_downwardPath_iff]
            have h := (mem_downwardPath_iff hT'').mp hyv
            rw [hT''_anc, hT''_anc] at h
            simpa using h)
  exact ⟨S.card, T'', root'', hScard_pos, hScard_le, ⟨R''⟩⟩

end GeometricReduction

end Papers.arxiv_2406_03632

end
