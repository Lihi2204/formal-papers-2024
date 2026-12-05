module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Inenaga, "Faster and Simpler
   Online Computation of String Net Frequency", arXiv:2410.06837,
   https://arxiv.org/abs/2410.06837. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06837.WeinerState

import Mathlib.Tactic.Linarith

/-!
# Suffix-Tree Edge Transitions, Weiner-Link Cardinality, and Concrete Tree Climbs

This module bridges the abstract structural transition of `STree(S) → STree(aS)` (Section 3.3 of
`arXiv:2410.06837`) and the concrete `WeinerNFState` data structure:

* Pure suffix-tree transition lemmas (`isLeafNode_cons_iff`, `parentNode_cons_*`,
  `outEdgeChar_cons_*`, `soft_edge_chars_ne`, `weinerLinks_subset_cons`,
  `card_weinerLinks_cons_ge_soft`).
* Total, cost-instrumented tree-climbing routines (`climbToV`, `climbVtoZ`) and batch Weiner-link
  update routine (`applyWLinks`), together with their exact correctness and `O(log σ)`-per-step
  comparison-cost specifications.

## Main definitions

* `climbToVLoop`, `climbToV`: climbs from `currLeaf` up to `lowestWeinerAncestor S a`.
* `climbVtoZLoop`, `climbVtoZ`: climbs from `v` up to `lowestHardWeinerAncestor S a`.
* `applyWLinks`: batch-inserts Weiner links labeled `a` along a climbed path.

## Main results

* `parentNode_cons_new_leaf_of_none`, `parentNode_cons_new_leaf_of_some`,
  `parentNode_cons_of_no_soft`, `parentNode_cons_ax_of_soft`,
  `parentNode_cons_new_internal_of_soft`, `parentNode_cons_other_of_soft`.
* `soft_edge_chars_ne`: distinctness of the two child-edge keys of the newly created internal node
  `a :: v` in the soft Weiner-link case.
* `card_weinerLinks_cons_ge_soft`: `(weinerLinks S).card + copied ≤ (weinerLinks (a :: S)).card`,
  paying for copying `ax`'s Weiner links to `a :: v` in the amortized analysis.
* `climbToV_spec`, `climbVtoZ_spec`, `applyWLinks_spec`.
-/

public section

namespace Papers.arxiv_2410_06837

open Cslib.DataStructure

/-! ### Pure suffix-tree edge, parent, and Weiner-link transition lemmas -/

section PureTransition

universe u
variable {α : Type u} [DecidableEq α]

omit [DecidableEq α] in
private theorem prefix_of_prefix_le_tr {u v w : List α}
    (hu : u <+: w) (hv : v <+: w) (hle : u.length ≤ v.length) : u <+: v := by
  have hu' := List.prefix_iff_eq_take.mp hu
  have hv' := List.prefix_iff_eq_take.mp hv
  rw [List.prefix_iff_eq_take, hv', List.take_take, Nat.min_eq_left hle]
  exact hu'

omit [DecidableEq α] in
/-- Leaf nodes of `STree(a :: S)` are the leaf nodes of `STree(S)` together with `a :: S`. -/
theorem isLeafNode_cons_iff {S x : List α} {a : α} :
    IsLeafNode (a :: S) x ↔ IsLeafNode S x ∨ x = a :: S := by
  rw [isLeafNode_iff, isLeafNode_iff, List.suffix_cons_iff]
  constructor
  · rintro ⟨rfl | hsuf, hne⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨hsuf, hne⟩
  · rintro (⟨hsuf, hne⟩ | rfl)
    · exact ⟨Or.inr hsuf, hne⟩
    · exact ⟨Or.inl rfl, List.cons_ne_nil a S⟩

/-- If `W_link_a(v) = ax` is soft in `STree(S)`, then `a :: v` is not a node of `STree(S)`. -/
theorem not_isSuffixTreeNode_of_soft_weinerLink {S v ax : List α} {a : α}
    (hsoft : IsSoftWeinerLink S a v ax) : ¬ IsSuffixTreeNode S (a :: v) := by
  intro havNode
  obtain ⟨hwlink, hne⟩ := isSoftWeinerLink_iff.mp hsoft
  obtain ⟨_, _, hav_ax, haxMin⟩ := weinerLink_eq_some_iff.mp hwlink
  have hax_av : ax <+: a :: v := haxMin (a :: v) havNode List.prefix_rfl
  exact hne (hax_av.eq_of_length (Nat.le_antisymm hax_av.length_le hav_ax.length_le))

/-- If `lowestWeinerAncestor S a = none`, then `STree(a :: S)` adds only the new leaf `a :: S`. -/
theorem isSuffixTreeNode_cons_of_none {sentinel : α} {S x : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hnone : lowestWeinerAncestor S a = none) :
    IsSuffixTreeNode (a :: S) x ↔ IsSuffixTreeNode S x ∨ x = a :: S := by
  rw [isSuffixTreeNode_cons_iff hS ha, hnone]
  simp

/-- If `lowestWeinerAncestor S a = some v` has a hard Weiner link `W_link_a(v) = a :: v`, then
`STree(a :: S)` adds only the new leaf `a :: S`. -/
theorem isSuffixTreeNode_cons_of_hard {sentinel : α} {S v x : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hv : lowestWeinerAncestor S a = some v) (hhard : IsHardWeinerLink S a v (a :: v)) :
    IsSuffixTreeNode (a :: S) x ↔ IsSuffixTreeNode S x ∨ x = a :: S := by
  rw [isSuffixTreeNode_cons_iff hS ha]
  have havNode : IsSuffixTreeNode S (a :: v) := isHardWeinerLink_iff.mp hhard
  constructor
  · rintro (h | h | ⟨v', hv', rfl⟩)
    · exact Or.inl h
    · exact Or.inr h
    · rw [Option.some.inj (hv'.symm.trans hv)]
      exact Or.inl havNode
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- When `lowestWeinerAncestor S a = none`, the parent of the new leaf `a :: S` is the root `[]`. -/
theorem parentNode_cons_new_leaf_of_none {sentinel : α} {S : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hnone : lowestWeinerAncestor S a = none) :
    parentNode (a :: S) (a :: S) = some [] := by
  have hocc0 : occ S [a] = 0 := (lowestWeinerAncestor_eq_none_iff hS).mp hnone
  rw [parentNode_eq_some_iff]
  refine ⟨isSuffixTreeNode_iff.mpr (Or.inl rfl), List.nil_prefix, (List.cons_ne_nil a S).symm,
    fun x hxNode _ hxPre => ?_⟩
  rcases (isSuffixTreeNode_cons_of_none hS ha hnone).mp hxNode with hxS | rfl
  · by_cases hx0 : x = []
    · exact Or.inl hx0
    · exfalso
      obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil hx0
      have hca : c = a := (List.cons_prefix_cons.mp hxPre).1
      subst c
      have hocc : 0 < occ S (a :: u) :=
        occ_pos_of_isInfix (List.cons_ne_nil a u) (isInfix_of_isSuffixTreeNode hxS)
      have hle : occ S (a :: u) ≤ occ S [a] := occ_le_of_prefix ⟨u, rfl⟩
      omega
  · exact Or.inr rfl

/-- When `lowestWeinerAncestor S a = some v` (hard or soft), the parent of the new leaf `a :: S` in
`STree(a :: S)` is `a :: v`. -/
theorem parentNode_cons_new_leaf_of_some {sentinel : α} {S v : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hv : lowestWeinerAncestor S a = some v) :
    parentNode (a :: S) (a :: S) = some (a :: v) := by
  obtain ⟨hvPre, hvOcc, hvMax⟩ := (lowestWeinerAncestor_eq_some_iff hS ha).mp hv
  have havNode : IsSuffixTreeNode (a :: S) (a :: v) :=
    (isSuffixTreeNode_cons_iff hS ha).mpr (Or.inr (Or.inr ⟨v, hv, rfl⟩))
  have hvNeS : v ≠ S := by
    intro hEq; subst hEq
    obtain ⟨i, _, hpre⟩ := occ_pos_iff.mp hvOcc
    have h := hpre.length_le; rw [List.length_cons, List.length_drop] at h; omega
  rw [parentNode_eq_some_iff]
  refine ⟨havNode, List.cons_prefix_cons.mpr ⟨rfl, hvPre⟩, fun h => hvNeS (List.cons.inj h).2,
    fun x hxNode hav_x hx_aS => ?_⟩
  rcases (isSuffixTreeNode_cons_iff hS ha).mp hxNode with hxS | rfl | ⟨v', hv', rfl⟩
  · by_cases hxEq : x = a :: v
    · exact Or.inl hxEq
    · exfalso
      obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil
        (fun h0 => List.cons_ne_nil a v (List.prefix_nil.mp (h0 ▸ hav_x)))
      have hca : c = a := (List.cons_prefix_cons.mp hav_x).1.symm
      subst c
      have hvu : v <+: u := (List.cons_prefix_cons.mp hav_x).2
      have huPre : u <+: S := (List.cons_prefix_cons.mp hx_aS).2
      have hocc : 0 < occ S (a :: u) :=
        occ_pos_of_isInfix (List.cons_ne_nil a u) (isInfix_of_isSuffixTreeNode hxS)
      have huv : u <+: v := hvMax u huPre hocc
      exact hxEq (by rw [hvu.eq_of_length (Nat.le_antisymm hvu.length_le huv.length_le)])
  · exact Or.inr rfl
  · rw [Option.some.inj (hv'.symm.trans hv)]
    exact Or.inl rfl

/-- When no new internal node is split (`STree(a :: S)` has nodes `STree(S) ∪ {a :: S}`), every
existing nonempty node `x` of `STree(S)` keeps the exact same parent in `STree(a :: S)`. -/
theorem parentNode_cons_of_no_split {S x : List α} {a : α}
    (hnodes : ∀ y, IsSuffixTreeNode (a :: S) y ↔ IsSuffixTreeNode S y ∨ y = a :: S)
    (hxNode : IsSuffixTreeNode S x) (hxNe : x ≠ []) :
    parentNode (a :: S) x = parentNode S x := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (parentNode_isSome_of_ne_nil (S := S) hxNe)
  rw [hp]
  obtain ⟨hpNode, hpx, hpNe, hpMax⟩ := parentNode_eq_some_iff.mp hp
  rw [parentNode_eq_some_iff]
  refine ⟨(hnodes p).mpr (Or.inl hpNode), hpx, hpNe, fun y hyNode hpy hyx => ?_⟩
  rcases (hnodes y).mp hyNode with hyS | rfl
  · exact hpMax y hyS hpy hyx
  · exfalso
    have h1 := hyx.length_le
    have h2 := (isInfix_of_isSuffixTreeNode hxNode).length_le
    simp only [List.length_cons] at h1; omega

/-- In the soft Weiner-link case `W_link_a(v) = ax`, the parent of `ax` in `STree(a :: S)` becomes
the newly created internal node `a :: v`. -/
theorem parentNode_cons_ax_of_soft {sentinel : α} {S v ax : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hv : lowestWeinerAncestor S a = some v) (hsoft : IsSoftWeinerLink S a v ax) :
    parentNode (a :: S) ax = some (a :: v) := by
  obtain ⟨hwlink, hne⟩ := isSoftWeinerLink_iff.mp hsoft
  obtain ⟨_, haxNode, hav_ax, haxMin⟩ := weinerLink_eq_some_iff.mp hwlink
  have havNode : IsSuffixTreeNode (a :: S) (a :: v) :=
    (isSuffixTreeNode_cons_iff hS ha).mpr (Or.inr (Or.inr ⟨v, hv, rfl⟩))
  rw [parentNode_eq_some_iff]
  refine ⟨havNode, hav_ax, hne.symm, fun y hyNode hav_y hy_ax => ?_⟩
  rcases (isSuffixTreeNode_cons_iff hS ha).mp hyNode with hyS | rfl | ⟨v', hv', rfl⟩
  · have hax_y : ax <+: y := haxMin y hyS hav_y
    exact Or.inr (hy_ax.eq_of_length (Nat.le_antisymm hy_ax.length_le hax_y.length_le))
  · exfalso
    have h1 := hy_ax.length_le
    have h2 := (isInfix_of_isSuffixTreeNode haxNode).length_le
    simp only [List.length_cons] at h1; omega
  · rw [Option.some.inj (hv'.symm.trans hv)]
    exact Or.inl rfl

/-- In the soft Weiner-link case `W_link_a(v) = ax`, the parent of the newly created internal node
`a :: v` in `STree(a :: S)` is the old parent `parentNode S ax`. -/
theorem parentNode_cons_new_internal_of_soft {sentinel : α} {S v ax : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hv : lowestWeinerAncestor S a = some v) (hsoft : IsSoftWeinerLink S a v ax) :
    parentNode (a :: S) (a :: v) = parentNode S ax := by
  obtain ⟨hwlink, hne⟩ := isSoftWeinerLink_iff.mp hsoft
  obtain ⟨_, haxNode, hav_ax, haxMin⟩ := weinerLink_eq_some_iff.mp hwlink
  have haxNe : ax ≠ [] := fun h0 => List.cons_ne_nil a v (List.prefix_nil.mp (h0 ▸ hav_ax))
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (parentNode_isSome_of_ne_nil (S := S) haxNe)
  rw [hp]
  obtain ⟨hpNode, hp_ax, hpNe_ax, hpMax⟩ := parentNode_eq_some_iff.mp hp
  have hp_lt_av : p.length < (a :: v).length := by
    by_contra hge
    have hav_p : a :: v <+: p := prefix_of_prefix_le_tr hav_ax hp_ax (by omega)
    have hax_p : ax <+: p := haxMin p hpNode hav_p
    exact hpNe_ax (hp_ax.eq_of_length (Nat.le_antisymm hp_ax.length_le hax_p.length_le))
  have hp_av : p <+: a :: v := prefix_of_prefix_le_tr hp_ax hav_ax (Nat.le_of_lt hp_lt_av)
  have hpNe_av : p ≠ a :: v := fun h => by rw [h] at hp_lt_av; omega
  rw [parentNode_eq_some_iff]
  refine ⟨(isSuffixTreeNode_cons_iff hS ha).mpr (Or.inl hpNode), hp_av, hpNe_av,
    fun y hyNode hpy hy_av => ?_⟩
  rcases (isSuffixTreeNode_cons_iff hS ha).mp hyNode with hyS | rfl | ⟨v', hv', rfl⟩
  · rcases hpMax y hyS hpy (hy_av.trans hav_ax) with rfl | rfl
    · exact Or.inl rfl
    · exfalso
      have h1 := hy_av.length_le
      have h2 := hav_ax.length_le
      exact hne (hy_av.eq_of_length (Nat.le_antisymm h1 h2))
  · exfalso
    have h1 := (hy_av.trans hav_ax).length_le
    have h2 := (isInfix_of_isSuffixTreeNode haxNode).length_le
    simp only [List.length_cons] at h1; omega
  · rw [Option.some.inj (hv'.symm.trans hv)]
    exact Or.inr rfl

/-- In the soft Weiner-link case `W_link_a(v) = ax`, every existing nonempty node `x ≠ ax` of
`STree(S)` keeps the exact same parent in `STree(a :: S)`. -/
theorem parentNode_cons_other_of_soft {sentinel : α} {S v ax x : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hv : lowestWeinerAncestor S a = some v) (hsoft : IsSoftWeinerLink S a v ax)
    (hxNode : IsSuffixTreeNode S x) (hxNe : x ≠ []) (hxNe_ax : x ≠ ax) :
    parentNode (a :: S) x = parentNode S x := by
  obtain ⟨hwlink, hne⟩ := isSoftWeinerLink_iff.mp hsoft
  obtain ⟨_, haxNode, hav_ax, haxMin⟩ := weinerLink_eq_some_iff.mp hwlink
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (parentNode_isSome_of_ne_nil (S := S) hxNe)
  rw [hp]
  obtain ⟨hpNode, hpx, hpNe, hpMax⟩ := parentNode_eq_some_iff.mp hp
  rw [parentNode_eq_some_iff]
  refine ⟨(isSuffixTreeNode_cons_iff hS ha).mpr (Or.inl hpNode), hpx, hpNe,
    fun y hyNode hpy hyx => ?_⟩
  rcases (isSuffixTreeNode_cons_iff hS ha).mp hyNode with hyS | rfl | ⟨v', hv', rfl⟩
  · exact hpMax y hyS hpy hyx
  · exfalso
    have h1 := hyx.length_le
    have h2 := (isInfix_of_isSuffixTreeNode hxNode).length_le
    simp only [List.length_cons] at h1; omega
  · exfalso
    have hvEq : v' = v := Option.some.inj (hv'.symm.trans hv)
    subst v'
    have hax_x : ax <+: x := haxMin x hxNode hyx
    rcases hpMax ax haxNode (hpy.trans hav_ax) hax_x with hEq | hEq
    · have h1 := hpy.length_le
      have h2 := hav_ax.length_le
      have h3 : (a :: v).length < ax.length :=
        Nat.lt_of_le_of_ne h2 fun hlen => hne (hav_ax.eq_of_length hlen).symm
      rw [← hEq] at h1; omega
    · exact hxNe_ax hEq.symm

/-- In the soft Weiner-link case `W_link_a(v) = ax`, the first character `c_ax` of the split edge
from `a :: v` to `ax` is strictly distinct from the first character `b_v` of the new leaf edge from
`a :: v` to `a :: S`. -/
theorem soft_edge_chars_ne {sentinel : α} {S v ax : List α} {a c_ax b_v : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hv : lowestWeinerAncestor S a = some v) (hsoft : IsSoftWeinerLink S a v ax)
    (hc : (a :: v) ++ [c_ax] <+: ax) (hb : v ++ [b_v] <+: S) :
    c_ax ≠ b_v := by
  intro hEq; subst hEq
  obtain ⟨hwlink, _⟩ := isSoftWeinerLink_iff.mp hsoft
  obtain ⟨_, haxNode, hav_ax, _⟩ := weinerLink_eq_some_iff.mp hwlink
  obtain ⟨_, _, hvMax⟩ := (lowestWeinerAncestor_eq_some_iff hS ha).mp hv
  have haxNe : ax ≠ [] := fun h0 => List.cons_ne_nil a v (List.prefix_nil.mp (h0 ▸ hav_ax))
  obtain ⟨c0, x, haxEq⟩ := List.exists_cons_of_ne_nil haxNe
  rw [haxEq] at haxNode hav_ax hc
  have hc0 : c0 = a := (List.cons_prefix_cons.mp hav_ax).1.symm
  subst c0
  have hxNode : IsSuffixTreeNode S x := isSuffixTreeNode_of_cons haxNode
  have hSNode : IsSuffixTreeNode S S :=
    isSuffixTreeNode_iff.mpr (Or.inr (Or.inr (isLeafNode_iff.mpr ⟨List.suffix_rfl, hS.ne_nil⟩)))
  have hvc_x : v ++ [c_ax] <+: x := (List.cons_prefix_cons.mp hc).2
  set u := S.take (List.lcpLen S x)
  have huPre : u <+: S := List.take_prefix _ S
  have hle_lcp : (v ++ [c_ax]).length ≤ List.lcpLen S x := by
    rw [List.le_lcpLen_iff]
    exact ⟨hb.length_le, hvc_x.length_le,
      (List.prefix_iff_eq_take.mp hb).symm.trans (List.prefix_iff_eq_take.mp hvc_x)⟩
  have hu_x : u <+: x := by
    have htake : S.take (List.lcpLen S x) = x.take (List.lcpLen S x) :=
      (List.le_lcpLen_iff.mp (le_refl _)).2.2
    simp only [u, htake]
    exact List.take_prefix _ x
  have hau_ax : a :: u <+: a :: x := List.cons_prefix_cons.mpr ⟨rfl, hu_x⟩
  have hocc_au : 0 < occ S (a :: u) :=
    occ_pos_of_isInfix (List.cons_ne_nil a u)
      (hau_ax.isInfix.trans (isInfix_of_isSuffixTreeNode haxNode))
  have huv : u <+: v := hvMax u huPre hocc_au
  have hulen : u.length = List.lcpLen S x := by
    rw [List.length_take, Nat.min_eq_left (List.lcpLen_le_length_left S x)]
  have h1 := huv.length_le
  simp only [List.length_append, List.length_singleton] at hle_lcp
  omega

/-- Every Weiner link of `STree(S)` remains defined in `STree(a :: S)`. -/
theorem weinerLinks_subset_cons {sentinel : α} {S : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel) :
    weinerLinks S ⊆ weinerLinks (a :: S) := by
  intro ⟨w, c⟩ hmem
  rw [mem_weinerLinks_iff] at hmem ⊢
  obtain ⟨hwNode, hocc⟩ := hmem
  have hw' : IsSuffixTreeNode (a :: S) w := (isSuffixTreeNode_cons_iff hS ha).mpr (Or.inl hwNode)
  exact ⟨hw', hocc.trans_le (occ_le_occ_cons a S (c :: w))⟩

/-- In the soft Weiner-link case `W_link_a(v) = ax`, every post-update Weiner link copied from
`ax` to the brand-new internal node `a :: v` contributes a genuinely new entry to
`weinerLinks (a :: S) \ weinerLinks S`. -/
theorem card_weinerLinks_cons_ge_soft {sentinel : α} {S v ax : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hv : lowestWeinerAncestor S a = some v) (hsoft : IsSoftWeinerLink S a v ax) :
    (weinerLinks S).card +
      ((a :: S).toFinset.filter fun d => (weinerLink (a :: S) d ax).isSome).card ≤
      (weinerLinks (a :: S)).card := by
  set copied := ((a :: S).toFinset.filter fun d => (weinerLink (a :: S) d ax).isSome).image
    fun d => (a :: v, d)
  have hcard_copied : copied.card =
      ((a :: S).toFinset.filter fun d => (weinerLink (a :: S) d ax).isSome).card :=
    Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
  have hdisj : Disjoint (weinerLinks S) copied := by
    rw [Finset.disjoint_left]
    intro ⟨w, d⟩ hSmem hCmem
    rw [mem_weinerLinks_iff] at hSmem
    simp only [copied, Finset.mem_image] at hCmem
    obtain ⟨_, _, hEq⟩ := hCmem
    have hwEq : w = a :: v := (Prod.mk.inj hEq).1.symm
    rw [hwEq] at hSmem
    exact not_isSuffixTreeNode_of_soft_weinerLink hsoft hSmem.1
  have hsub : weinerLinks S ∪ copied ⊆ weinerLinks (a :: S) := by
    rw [Finset.union_subset_iff]
    refine ⟨weinerLinks_subset_cons hS ha, ?_⟩
    intro ⟨w, d⟩ hCmem
    simp only [copied, Finset.mem_image, Finset.mem_filter] at hCmem
    obtain ⟨d', ⟨_, hdef⟩, hEq⟩ := hCmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    rw [mem_weinerLinks_iff]
    have hdef' : (weinerLink (a :: S) d' (a :: v)).isSome := by
      rwa [weinerLink_cons_new_internal hS ha hv hsoft]
    exact weinerLink_isSome_iff.mp hdef'
  calc (weinerLinks S).card +
        ((a :: S).toFinset.filter fun d => (weinerLink (a :: S) d ax).isSome).card
      = (weinerLinks S).card + copied.card := by rw [hcard_copied]
    _ = (weinerLinks S ∪ copied).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (weinerLinks (a :: S)).card := Finset.card_le_card hsub

/-- Every node's `treeDepth` is strictly less than `(suffixTreeNodes S).card`. -/
theorem treeDepth_lt_card_nodes {S w : List α} (hw : IsSuffixTreeNode S w) :
    treeDepth S w < (suffixTreeNodes S).card := by
  rw [treeDepth_eq_card]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro hEq
  have hmem : w ∈ (suffixTreeNodes S).filter fun u => u <+: w ∧ u ≠ w := by
    rw [hEq]; exact mem_suffixTreeNodes_iff.mpr hw
  simp at hmem

/-- Stepping to `parentNode S w = some p` strictly decreases `treeDepth`. -/
theorem treeDepth_parent_lt {S w p : List α} (hpar : parentNode S w = some p) :
    treeDepth S p < treeDepth S w := by
  obtain ⟨hpNode, hpw, hpNe, _⟩ := parentNode_eq_some_iff.mp hpar
  rw [treeDepth_eq_card, treeDepth_eq_card]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro u hu
    simp only [Finset.mem_filter, mem_suffixTreeNodes_iff] at hu ⊢
    refine ⟨hu.1, hu.2.1.trans hpw, fun hEq => ?_⟩
    subst hEq
    exact hpNe (hpw.eq_of_length (Nat.le_antisymm hpw.length_le hu.2.1.length_le))
  · intro hEq
    have hmem : p ∈ (suffixTreeNodes S).filter fun u => u <+: w ∧ u ≠ w := by
      simp [mem_suffixTreeNodes_iff, hpNode, hpw, hpNe]
    rw [← hEq] at hmem
    simp at hmem

end PureTransition

/-! ### Concrete tree-climbing routines and batch Weiner-link updates -/

section ConcreteClimbs

variable {α : Type} [LinearOrder α]

/-- Climbs from node `cur` toward the root looking up `a` in `wlinks` via `BTree.lookupQ`.
Returns `(pathToV, vOpt, cost)` where `pathToV` lists visited node IDs whose `a`-Weiner link is
`none`, `vOpt = some (vId, tgtId, isHard)` is the first ancestor with a defined `a`-Weiner link
(or `none`), and `cost` is the exact counted comparison + overhead cost. -/
def climbToVLoop (st : WeinerNFState α) (a : α) :
    ℕ → ℕ → List ℕ × Option (ℕ × ℕ × Bool) × ℕ
  | _, 0 => ([], none, 0)
  | cur, fuel + 1 =>
    if hcur : cur < st.nodes.size then
      let nd := st.nodes[cur]'hcur
      let lq := BTree.lookupQ a nd.wlinks
      let c1 := lq.countQueries BTree.orderOracle + 1
      match lq.eval BTree.orderOracle with
      | some (tgtId, isHard) => ([], some (cur, tgtId, isHard), c1)
      | none =>
        match nd.parent with
        | none => ([cur], none, c1)
        | some p =>
          let (rest, vOpt, cRest) := climbToVLoop st a p fuel
          (cur :: rest, vOpt, c1 + cRest)
    else ([], none, 0)

/-- Top-level climb from `st.currLeaf` to `lowestWeinerAncestor S a`. -/
def climbToV (st : WeinerNFState α) (a : α) : List ℕ × Option (ℕ × ℕ × Bool) × ℕ :=
  climbToVLoop st a st.currLeaf st.nodes.size

/-- Inductive invariant for `climbToVLoop` starting at any prefix node `cur` of `S` below which no
prefix of `S` has a positive `a`-extension occurrence. -/
private theorem climbToVLoop_spec {sentinel : α} {st : WeinerNFState α} {S : List α} {a : α}
    {σ cur fuel : ℕ}
    (hv : ValidState sentinel st S) (ha : a ≠ sentinel) (hσ : S.toFinset.card ≤ σ)
    (hcur : cur < st.nodes.size)
    (hpre : nodeStr st.revText (st.nodes[cur]'hcur) <+: S)
    (hbelow : ∀ u, u <+: S →
      (nodeStr st.revText (st.nodes[cur]'hcur)).length < u.length →
      occ S (a :: u) = 0)
    (hfuel : treeDepth S (nodeStr st.revText (st.nodes[cur]'hcur)) < fuel) :
    let r := climbToVLoop st a cur fuel
    r.1.Nodup ∧
    (∀ i, i ∈ r.1 → ∃ hi : i < st.nodes.size,
      nodeStr st.revText (st.nodes[i]'hi) <+: nodeStr st.revText (st.nodes[cur]'hcur) ∧
      weinerLink S a (nodeStr st.revText (st.nodes[i]'hi)) = none) ∧
    (∀ i (hi : i < st.nodes.size),
      nodeStr st.revText (st.nodes[i]'hi) <+: nodeStr st.revText (st.nodes[cur]'hcur) →
      weinerLink S a (nodeStr st.revText (st.nodes[i]'hi)) = none → i ∈ r.1) ∧
    (r.2.1 = none ↔ lowestWeinerAncestor S a = none) ∧
    (∀ vId tgtId isHard, r.2.1 = some (vId, tgtId, isHard) →
      ∃ hvId : vId < st.nodes.size, ∃ hTgt : tgtId < st.nodes.size,
        lowestWeinerAncestor S a = some (nodeStr st.revText (st.nodes[vId]'hvId)) ∧
        weinerLink S a (nodeStr st.revText (st.nodes[vId]'hvId)) =
          some (nodeStr st.revText (st.nodes[tgtId]'hTgt)) ∧
        (isHard = true ↔ IsHardWeinerLink S a (nodeStr st.revText (st.nodes[vId]'hvId))
          (nodeStr st.revText (st.nodes[tgtId]'hTgt)))) ∧
    r.2.2 ≤ (r.1.length + 1) * btreeOpBound σ := by
  induction fuel generalizing cur with
  | zero => omega
  | succ fuel ih =>
    dsimp only [climbToVLoop]
    simp only [hcur, ↓reduceDIte, BTree.eval_lookupQ]
    set nd := st.nodes[cur]'hcur
    set w := nodeStr st.revText nd
    have hwNode : IsSuffixTreeNode S w := hv.isNode cur hcur
    have hc1 : (BTree.lookupQ a nd.wlinks).countQueries BTree.orderOracle + 1 ≤ btreeOpBound σ :=
      btree_lookupQ_cost_le (hv.wlinks_wf cur hcur)
        ((hv.wlinks_size_le_alphabet hcur).trans hσ) a
    cases hlook : BTree.lookup a nd.wlinks with
    | some pair =>
      rcases pair with ⟨tgtId, isHard⟩
      obtain ⟨hTgt, hwlink, hhard⟩ := (hv.wlinks_spec cur hcur a tgtId isHard).mp hlook
      have hwOcc : 0 < occ S (a :: w) :=
        (weinerLink_isSome_iff.mp (by rw [hwlink]; rfl)).2
      have hvEq : lowestWeinerAncestor S a = some w := by
        rw [lowestWeinerAncestor_eq_some_iff hv.sentinel_ok ha]
        refine ⟨hpre, hwOcc, fun u huPre huOcc => ?_⟩
        have hle : u.length ≤ w.length := by
          by_contra hgt
          have := hbelow u huPre (by omega)
          omega
        exact prefix_of_prefix_le_tr huPre hpre hle
      refine ⟨List.nodup_nil, by simp, ?_, ?_, ?_, ?_⟩
      · intro i hi hiPre hiNone
        exfalso
        have hocc_i : 0 < occ S (a :: nodeStr st.revText (st.nodes[i]'hi)) :=
          hwOcc.trans_le (occ_le_of_prefix (List.cons_prefix_cons.mpr ⟨rfl, hiPre⟩))
        have hdef := weinerLink_isSome_iff.mpr ⟨hv.isNode i hi, hocc_i⟩
        rw [hiNone] at hdef; simp at hdef
      · simp [hvEq]
      · intro vId' tgtId' isHard' hEq
        simp only [Option.some.injEq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl, rfl⟩
        exact ⟨hcur, hTgt, hvEq, hwlink, hhard⟩
      · simpa using hc1
    | none =>
      have hwNone : weinerLink S a w = none := by
        by_contra hne
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
        have hyNode : IsSuffixTreeNode S y := (weinerLink_eq_some_iff.mp hy).2.1
        obtain ⟨j, hj, hjStr⟩ := hv.node_surj y hyNode
        have hlook' : BTree.lookup a nd.wlinks = some (j, decide (y = a :: w)) := by
          rw [hv.wlinks_spec cur hcur a j]
          refine ⟨hj, by rw [hjStr]; exact hy, ?_⟩
          rw [hjStr, isHardWeinerLink_eq_iff, decide_eq_true_eq]
          exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
        rw [hlook] at hlook'; simp at hlook'
      have hwOcc0 : occ S (a :: w) = 0 := by
        by_contra hpos
        have hdef := weinerLink_isSome_iff.mpr ⟨hwNode, Nat.pos_of_ne_zero hpos⟩
        rw [hwNone] at hdef; simp at hdef
      by_cases hcur0 : cur = 0
      · subst hcur0
        have hparNone : nd.parent = none := hv.root_parent
        have hwNil : w = [] := hv.root_str
        simp only [hparNone]
        have hvNone : lowestWeinerAncestor S a = none := by
          rw [lowestWeinerAncestor_eq_none_iff hv.sentinel_ok]
          rwa [hwNil] at hwOcc0
        refine ⟨List.nodup_singleton 0, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          rw [List.mem_singleton] at hi; subst hi
          exact ⟨hv.nodes_pos, List.prefix_rfl, hwNone⟩
        · intro i hi hiPre _
          rw [hwNil, List.prefix_nil] at hiPre
          have hi0 : i = 0 := hv.node_inj i hi 0 hv.nodes_pos (hiPre.trans hv.root_str.symm)
          simp [hi0]
        · simp [hvNone]
        · intro _ _ _ h; simp at h
        · dsimp only [List.length_singleton]
          have : 1 * btreeOpBound σ ≤ 2 * btreeOpBound σ := Nat.mul_le_mul_right _ (by omega)
          omega
      · obtain ⟨p, hp, hparEq, hparStr⟩ := hv.parent_spec cur hcur (by omega)
        change nd.parent = some p at hparEq
        simp only [hparEq]
        obtain ⟨hpNode, hp_w, hpNe_w, hpMax⟩ := parentNode_eq_some_iff.mp hparStr
        have hpPre : nodeStr st.revText (st.nodes[p]'hp) <+: S := hp_w.trans hpre
        have hpBelow : ∀ u, u <+: S →
            (nodeStr st.revText (st.nodes[p]'hp)).length < u.length →
            occ S (a :: u) = 0 := by
          intro u huPre hlt
          by_cases hgt : w.length < u.length
          · exact hbelow u huPre hgt
          · by_contra hpos
            have hu_w : u <+: w := prefix_of_prefix_le_tr huPre hpre (by omega)
            have hp_u : nodeStr st.revText (st.nodes[p]'hp) <+: u :=
              prefix_of_prefix_le_tr hpPre huPre (Nat.le_of_lt hlt)
            obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
              ((locus_isSome_iff_occ_pos (List.cons_ne_nil a u)).mpr (Nat.pos_of_ne_zero hpos))
            obtain ⟨hyNode, hau_y, _⟩ := locus_eq_some_iff.mp hy
            obtain ⟨c0, x, rfl⟩ := List.exists_cons_of_ne_nil
              (fun h0 => List.cons_ne_nil a u (List.prefix_nil.mp (h0 ▸ hau_y)))
            have hc0 : c0 = a := (List.cons_prefix_cons.mp hau_y).1.symm
            subst c0
            have hu_x : u <+: x := (List.cons_prefix_cons.mp hau_y).2
            have hxNode : IsSuffixTreeNode S x := isSuffixTreeNode_of_cons hyNode
            set m := w.take (List.lcpLen w x)
            have hmNode : IsSuffixTreeNode S m := isSuffixTreeNode_take_lcpLen hwNode hxNode
            have hle_lcp : u.length ≤ List.lcpLen w x := by
              rw [List.le_lcpLen_iff]
              exact ⟨hu_w.length_le, hu_x.length_le,
                (List.prefix_iff_eq_take.mp hu_w).symm.trans (List.prefix_iff_eq_take.mp hu_x)⟩
            have hu_m : u <+: m := prefix_of_prefix_le_tr hu_w (List.take_prefix _ w) (by
              rw [List.length_take, Nat.min_eq_left (List.lcpLen_le_length_left w x)]
              exact hle_lcp)
            have hm_x : m <+: x := by
              have htake : w.take (List.lcpLen w x) = x.take (List.lcpLen w x) :=
                (List.le_lcpLen_iff.mp (le_refl _)).2.2
              simp only [m, htake]
              exact List.take_prefix _ x
            rcases hpMax m hmNode (hp_u.trans hu_m) (List.take_prefix _ w) with hEq | hEq
            · have := hu_m.length_le; rw [hEq] at this; omega
            · have hw_x : w <+: x := by
                change nodeStr st.revText (st.nodes[cur]'hcur) <+: x
                rwa [← hEq]
              have haw_ax : a :: w <+: a :: x := List.cons_prefix_cons.mpr ⟨rfl, hw_x⟩
              have hocc_aw : 0 < occ S (a :: w) :=
                occ_pos_of_isInfix (List.cons_ne_nil a w)
                  (haw_ax.isInfix.trans (isInfix_of_isSuffixTreeNode hyNode))
              omega
        have hfuelP : treeDepth S (nodeStr st.revText (st.nodes[p]'hp)) < fuel := by
          have hlt := treeDepth_parent_lt hparStr
          change treeDepth S (nodeStr st.revText (st.nodes[p]'hp)) < treeDepth S w at hlt
          omega
        have hih := ih hp hpPre hpBelow hfuelP
        rcases hih with ⟨hnodup, hmem_iff1, hmem_iff2, hnone_iff, hsome_spec, hcost⟩
        have hcurNotMem : cur ∉ (climbToVLoop st a p fuel).1 := by
          intro hmem
          obtain ⟨_, hcw, _⟩ := hmem_iff1 cur hmem
          have h1 := hcw.length_le
          have h2 := hp_w.length_le
          exact hpNe_w (hp_w.eq_of_length (Nat.le_antisymm h2 h1))
        refine ⟨List.nodup_cons.mpr ⟨hcurNotMem, hnodup⟩, ?_, ?_, hnone_iff, hsome_spec, ?_⟩
        · intro i hi
          rw [List.mem_cons] at hi
          rcases hi with rfl | hiRest
          · exact ⟨hcur, List.prefix_rfl, hwNone⟩
          · obtain ⟨hiLt, hiP, hiNone⟩ := hmem_iff1 i hiRest
            exact ⟨hiLt, hiP.trans hp_w, hiNone⟩
        · intro i hi hiPre hiNone
          rw [List.mem_cons]
          by_cases hiEq : i = cur
          · exact Or.inl hiEq
          · right
            have hiNeW : nodeStr st.revText (st.nodes[i]'hi) ≠ w := fun hEq =>
              hiEq (hv.node_inj i hi cur hcur hEq)
            have hiP : nodeStr st.revText (st.nodes[i]'hi) <+:
                nodeStr st.revText (st.nodes[p]'hp) := by
              by_contra hnot
              have hlt : (nodeStr st.revText (st.nodes[p]'hp)).length <
                  (nodeStr st.revText (st.nodes[i]'hi)).length := by
                by_contra hle
                exact hnot (prefix_of_prefix_le_tr hiPre hp_w (by omega))
              have hp_i : nodeStr st.revText (st.nodes[p]'hp) <+:
                  nodeStr st.revText (st.nodes[i]'hi) :=
                prefix_of_prefix_le_tr hp_w hiPre (Nat.le_of_lt hlt)
              rcases hpMax _ (hv.isNode i hi) hp_i hiPre with hEq | hEq
              · rw [hEq] at hlt; omega
              · exact hiNeW hEq
            exact hmem_iff2 i hi hiP hiNone
        · dsimp only [List.length_cons]
          have hmul : ((climbToVLoop st a p fuel).1.length + 1 + 1) * btreeOpBound σ =
              ((climbToVLoop st a p fuel).1.length + 1) * btreeOpBound σ + btreeOpBound σ := by
            rw [Nat.add_mul, Nat.one_mul]
          exact (Nat.add_le_add hc1 hcost).trans (by rw [hmul, Nat.add_comm])

/-- Full specification of `climbToV st a`: exact path membership `= climbedToV S a`, exact
`lowestWeinerAncestor S a`, `Nodup`, and comparison cost `≤ (|climbedToV S a| + 1) * B(σ)`. -/
theorem climbToV_spec {sentinel : α} {st : WeinerNFState α} {S : List α} {a : α} {σ : ℕ}
    (hv : ValidState sentinel st S) (ha : a ≠ sentinel) (hσ : S.toFinset.card ≤ σ) :
    let r := climbToV st a
    r.1.Nodup ∧
    (∀ i, i ∈ r.1 → i < st.nodes.size) ∧
    (∀ i (hi : i < st.nodes.size), i ∈ r.1 ↔
      nodeStr st.revText (st.nodes[i]'hi) ∈ climbedToV S a) ∧
    r.1.length = (climbedToV S a).card ∧
    (r.2.1 = none ↔ lowestWeinerAncestor S a = none) ∧
    (∀ vId tgtId isHard, r.2.1 = some (vId, tgtId, isHard) →
      ∃ hvId : vId < st.nodes.size, ∃ hTgt : tgtId < st.nodes.size,
        lowestWeinerAncestor S a = some (nodeStr st.revText (st.nodes[vId]'hvId)) ∧
        weinerLink S a (nodeStr st.revText (st.nodes[vId]'hvId)) =
          some (nodeStr st.revText (st.nodes[tgtId]'hTgt)) ∧
        (isHard = true ↔ IsHardWeinerLink S a (nodeStr st.revText (st.nodes[vId]'hvId))
          (nodeStr st.revText (st.nodes[tgtId]'hTgt)))) ∧
    r.2.2 ≤ ((climbedToV S a).card + 1) * btreeOpBound σ := by
  have hcurStr := hv.currLeaf_str
  have hfuel : treeDepth S (nodeStr st.revText (st.nodes[st.currLeaf]'hv.currLeaf_lt)) <
      st.nodes.size := by
    rw [hv.nodes_size_eq]
    exact treeDepth_lt_card_nodes (hv.isNode st.currLeaf hv.currLeaf_lt)
  have hbelow : ∀ u, u <+: S →
      (nodeStr st.revText (st.nodes[st.currLeaf]'hv.currLeaf_lt)).length < u.length →
      occ S (a :: u) = 0 := by
    intro u huPre hlt
    rw [hcurStr] at hlt
    have := huPre.length_le; omega
  have hloop := climbToVLoop_spec hv ha hσ hv.currLeaf_lt (by rw [hcurStr]) hbelow hfuel
  rcases hloop with ⟨hnodup, hmem1, hmem2, hnone, hsome, hcost⟩
  change (climbToV st a).1.Nodup at hnodup
  have hmem_iff : ∀ i (hi : i < st.nodes.size), i ∈ (climbToV st a).1 ↔
      nodeStr st.revText (st.nodes[i]'hi) ∈ climbedToV S a := by
    intro i hi
    rw [mem_climbedToV_iff]
    constructor
    · intro hmem
      obtain ⟨_, hiPre, hiNone⟩ := hmem1 i hmem
      rw [hcurStr] at hiPre
      exact ⟨hv.isNode i hi, hiPre, hiNone⟩
    · rintro ⟨_, hiPre, hiNone⟩
      exact hmem2 i hi (by rw [hcurStr]; exact hiPre) hiNone
  have hlen : (climbToV st a).1.length = (climbedToV S a).card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij
      (fun i hi =>
        if h : i < st.nodes.size then nodeStr st.revText (st.nodes[i]'h) else [])
      ?_ ?_ ?_
    · intro i hi
      have hiMem : i ∈ (climbToV st a).1 := List.mem_toFinset.mp hi
      have hiLt : i < st.nodes.size := (hmem1 i hiMem).1
      simp only [hiLt, ↓reduceDIte]
      exact (hmem_iff i hiLt).mp hiMem
    · intro i₁ hi₁ i₂ hi₂ hEq
      have h1 : i₁ < st.nodes.size := (hmem1 i₁ (List.mem_toFinset.mp hi₁)).1
      have h2 : i₂ < st.nodes.size := (hmem1 i₂ (List.mem_toFinset.mp hi₂)).1
      simp only [h1, h2, ↓reduceDIte] at hEq
      exact hv.node_inj i₁ h1 i₂ h2 hEq
    · intro w hw
      have hwNode : IsSuffixTreeNode S w := (mem_climbedToV_iff.mp hw).1
      obtain ⟨i, hi, hiStr⟩ := hv.node_surj w hwNode
      refine ⟨i, List.mem_toFinset.mpr ((hmem_iff i hi).mpr (by rw [hiStr]; exact hw)), ?_⟩
      simp [hi, hiStr]
  exact ⟨hnodup, fun i hi => (hmem1 i hi).1, hmem_iff, hlen, hnone, hsome, by rwa [← hlen]⟩

/-- Climbs from `cur` (starting at `vId` in the soft Weiner-link case) toward the root looking for
the first ancestor with a hard `a`-Weiner link (`lowestHardWeinerAncestor S a`).
Returns `(pathVtoZ, zOpt, cost)`. -/
def climbVtoZLoop (st : WeinerNFState α) (a : α) :
    ℕ → ℕ → List ℕ × Option ℕ × ℕ
  | _, 0 => ([], none, 0)
  | cur, fuel + 1 =>
    if hcur : cur < st.nodes.size then
      let nd := st.nodes[cur]'hcur
      let lq := BTree.lookupQ a nd.wlinks
      let c1 := lq.countQueries BTree.orderOracle + 1
      match lq.eval BTree.orderOracle with
      | some (_, true) => ([], some cur, c1)
      | some (_, false) =>
        match nd.parent with
        | none => ([cur], none, c1)
        | some p =>
          let (rest, zOpt, cRest) := climbVtoZLoop st a p fuel
          (cur :: rest, zOpt, c1 + cRest)
      | none => ([], none, c1)
    else ([], none, 0)

/-- Top-level climb from `vId` to `lowestHardWeinerAncestor S a`. -/
def climbVtoZ (st : WeinerNFState α) (a : α) (vId : ℕ) : List ℕ × Option ℕ × ℕ :=
  climbVtoZLoop st a vId st.nodes.size

private theorem climbVtoZLoop_spec {sentinel : α} {st : WeinerNFState α} {S : List α} {a : α}
    {σ cur fuel : ℕ}
    (hv : ValidState sentinel st S) (hσ : S.toFinset.card ≤ σ)
    (hcur : cur < st.nodes.size)
    (hpre : nodeStr st.revText (st.nodes[cur]'hcur) <+: S)
    (hdef : (weinerLink S a (nodeStr st.revText (st.nodes[cur]'hcur))).isSome)
    (hbelow : ∀ u, IsSuffixTreeNode S u → u <+: S → u ≠ S →
      (nodeStr st.revText (st.nodes[cur]'hcur)).length < u.length →
      ¬ IsSuffixTreeNode S (a :: u))
    (hfuel : treeDepth S (nodeStr st.revText (st.nodes[cur]'hcur)) < fuel) :
    let r := climbVtoZLoop st a cur fuel
    r.1.Nodup ∧
    (∀ i, i ∈ r.1 → ∃ hi : i < st.nodes.size,
      nodeStr st.revText (st.nodes[i]'hi) <+: nodeStr st.revText (st.nodes[cur]'hcur) ∧
      (lowestHardWeinerAncestor S a).all
        (fun z => decide (z.length < (nodeStr st.revText (st.nodes[i]'hi)).length))) ∧
    (∀ i (hi : i < st.nodes.size),
      nodeStr st.revText (st.nodes[i]'hi) <+: nodeStr st.revText (st.nodes[cur]'hcur) →
      (lowestHardWeinerAncestor S a).all
        (fun z => decide (z.length < (nodeStr st.revText (st.nodes[i]'hi)).length)) → i ∈ r.1) ∧
    (r.2.1 = none ↔ lowestHardWeinerAncestor S a = none) ∧
    (∀ zId, r.2.1 = some zId → ∃ hz : zId < st.nodes.size,
      lowestHardWeinerAncestor S a = some (nodeStr st.revText (st.nodes[zId]'hz))) ∧
    r.2.2 ≤ (r.1.length + 1) * btreeOpBound σ := by
  induction fuel generalizing cur with
  | zero => omega
  | succ fuel ih =>
    dsimp only [climbVtoZLoop]
    simp only [hcur, ↓reduceDIte, BTree.eval_lookupQ]
    set nd := st.nodes[cur]'hcur
    set w := nodeStr st.revText nd
    have hwNode : IsSuffixTreeNode S w := hv.isNode cur hcur
    have hwOcc : 0 < occ S (a :: w) := (weinerLink_isSome_iff.mp hdef).2
    have hwNeS : w ≠ S := by
      intro hEq; rw [hEq] at hwOcc
      obtain ⟨i, _, hpre'⟩ := occ_pos_iff.mp hwOcc
      have h := hpre'.length_le; rw [List.length_cons, List.length_drop] at h; omega
    have hc1 : (BTree.lookupQ a nd.wlinks).countQueries BTree.orderOracle + 1 ≤ btreeOpBound σ :=
      btree_lookupQ_cost_le (hv.wlinks_wf cur hcur)
        ((hv.wlinks_size_le_alphabet hcur).trans hσ) a
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hdef
    have hyNode : IsSuffixTreeNode S y := (weinerLink_eq_some_iff.mp hy).2.1
    obtain ⟨tgtId, hTgt, hTgtStr⟩ := hv.node_surj y hyNode
    have hlook : BTree.lookup a nd.wlinks = some (tgtId, decide (y = a :: w)) := by
      rw [hv.wlinks_spec cur hcur a tgtId]
      refine ⟨hTgt, by rw [hTgtStr]; exact hy, ?_⟩
      rw [hTgtStr, isHardWeinerLink_eq_iff, decide_eq_true_eq]
      exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
    rw [hlook]
    by_cases hhard : y = a :: w
    · simp only [hhard, decide_true]
      have hawNode : IsSuffixTreeNode S (a :: w) := hhard ▸ hyNode
      have hzEq : lowestHardWeinerAncestor S a = some w := by
        rw [lowestHardWeinerAncestor_eq_some_iff]
        refine ⟨hpre, hwNeS, hawNode, fun u huPre huNe hauNode => ?_⟩
        have hle : u.length ≤ w.length := by
          by_contra hgt
          exact hbelow u (isSuffixTreeNode_of_cons hauNode) huPre huNe (by omega) hauNode
        exact prefix_of_prefix_le_tr huPre hpre hle
      refine ⟨List.nodup_nil, by simp, ?_, ?_, ?_, ?_⟩
      · intro i hi hiPre hiAll
        rw [hzEq] at hiAll; simp only [Option.all_some, decide_eq_true_eq] at hiAll
        have := hiPre.length_le; omega
      · simp [hzEq]
      · intro zId hEq; simp only [Option.some.injEq] at hEq; subst hEq
        exact ⟨hcur, hzEq⟩
      · simpa using hc1
    · simp only [hhard, decide_false]
      have hawNotNode : ¬ IsSuffixTreeNode S (a :: w) := by
        intro hawNode
        have hhard' := isHardWeinerLink_iff.mpr hawNode
        have hEq := Option.some.inj (hy.symm.trans (isHardWeinerLink_eq_iff.mp hhard').1)
        exact hhard hEq
      by_cases hcur0 : cur = 0
      · subst hcur0
        have hparNone : nd.parent = none := hv.root_parent
        have hwNil : w = [] := hv.root_str
        simp only [hparNone]
        have hzNone : lowestHardWeinerAncestor S a = none := by
          rw [lowestHardWeinerAncestor_eq_none_iff]
          intro u huPre huNe hauNode
          by_cases hu0 : u = []
          · subst hu0; exact hawNotNode (by rwa [hwNil])
          · exact hbelow u (isSuffixTreeNode_of_cons hauNode) huPre huNe
              (by rw [hwNil, List.length_nil]; exact List.length_pos_of_ne_nil hu0) hauNode
        refine ⟨List.nodup_singleton 0, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi; rw [List.mem_singleton] at hi; subst hi
          exact ⟨hv.nodes_pos, List.prefix_rfl, by rw [hzNone]; rfl⟩
        · intro i hi hiPre _
          rw [hwNil, List.prefix_nil] at hiPre
          have hi0 : i = 0 := hv.node_inj i hi 0 hv.nodes_pos (hiPre.trans hv.root_str.symm)
          simp [hi0]
        · simp [hzNone]
        · intro _ h; simp at h
        · dsimp only [List.length_singleton]
          have : 1 * btreeOpBound σ ≤ 2 * btreeOpBound σ := Nat.mul_le_mul_right _ (by omega)
          omega
      · obtain ⟨p, hp, hparEq, hparStr⟩ := hv.parent_spec cur hcur (by omega)
        change nd.parent = some p at hparEq
        simp only [hparEq]
        obtain ⟨hpNode, hp_w, hpNe_w, hpMax⟩ := parentNode_eq_some_iff.mp hparStr
        have hpPre : nodeStr st.revText (st.nodes[p]'hp) <+: S := hp_w.trans hpre
        have hpDef : (weinerLink S a (nodeStr st.revText (st.nodes[p]'hp))).isSome :=
          weinerLink_isSome_iff.mpr
            ⟨hpNode, hwOcc.trans_le (occ_le_of_prefix (List.cons_prefix_cons.mpr ⟨rfl, hp_w⟩))⟩
        have hpBelow : ∀ u, IsSuffixTreeNode S u → u <+: S → u ≠ S →
            (nodeStr st.revText (st.nodes[p]'hp)).length < u.length →
            ¬ IsSuffixTreeNode S (a :: u) := by
          intro u huNode huPre huNe hlt
          by_cases hgt : w.length < u.length
          · exact hbelow u huNode huPre huNe hgt
          · have hu_w : u <+: w := prefix_of_prefix_le_tr huPre hpre (by omega)
            have hp_u : nodeStr st.revText (st.nodes[p]'hp) <+: u :=
              prefix_of_prefix_le_tr hpPre huPre (Nat.le_of_lt hlt)
            rcases hpMax u huNode hp_u hu_w with hEq | hEq
            · rw [hEq] at hlt; omega
            · rw [hEq]; exact hawNotNode
        have hfuelP : treeDepth S (nodeStr st.revText (st.nodes[p]'hp)) < fuel := by
          have hlt := treeDepth_parent_lt hparStr
          change treeDepth S (nodeStr st.revText (st.nodes[p]'hp)) < treeDepth S w at hlt
          omega
        have hih := ih hp hpPre hpDef hpBelow hfuelP
        rcases hih with ⟨hnodup, hmem1, hmem2, hnone_iff, hsome_spec, hcost⟩
        have hcurAll : (lowestHardWeinerAncestor S a).all
            (fun z => decide (z.length < w.length)) = true := by
          cases hz : lowestHardWeinerAncestor S a with
          | none => rfl
          | some z =>
            simp only [Option.all_some, decide_eq_true_eq]
            obtain ⟨hzPre, hzNe, hazNode, _⟩ := lowestHardWeinerAncestor_eq_some_iff.mp hz
            have hzLe : z.length ≤ w.length := by
              by_contra hgt
              exact hbelow z (isSuffixTreeNode_of_cons hazNode) hzPre hzNe (by omega) hazNode
            have hzNeW : z ≠ w := fun hEq => hawNotNode (hEq ▸ hazNode)
            have hz_w : z <+: w := prefix_of_prefix_le_tr hzPre hpre hzLe
            exact Nat.lt_of_le_of_ne hzLe fun hEq => hzNeW (hz_w.eq_of_length hEq)
        have hcurNotMem : cur ∉ (climbVtoZLoop st a p fuel).1 := by
          intro hmem
          obtain ⟨_, hcw, _⟩ := hmem1 cur hmem
          have h1 := hcw.length_le; have h2 := hp_w.length_le
          exact hpNe_w (hp_w.eq_of_length (Nat.le_antisymm h2 h1))
        refine ⟨List.nodup_cons.mpr ⟨hcurNotMem, hnodup⟩, ?_, ?_, hnone_iff, hsome_spec, ?_⟩
        · intro i hi
          rw [List.mem_cons] at hi
          rcases hi with rfl | hiRest
          · exact ⟨hcur, List.prefix_rfl, hcurAll⟩
          · obtain ⟨hiLt, hiP, hiAll⟩ := hmem1 i hiRest
            exact ⟨hiLt, hiP.trans hp_w, hiAll⟩
        · intro i hi hiPre hiAll
          rw [List.mem_cons]
          by_cases hiEq : i = cur
          · exact Or.inl hiEq
          · right
            have hiNeW : nodeStr st.revText (st.nodes[i]'hi) ≠ w := fun hEq =>
              hiEq (hv.node_inj i hi cur hcur hEq)
            have hiP : nodeStr st.revText (st.nodes[i]'hi) <+:
                nodeStr st.revText (st.nodes[p]'hp) := by
              by_contra hnot
              have hlt : (nodeStr st.revText (st.nodes[p]'hp)).length <
                  (nodeStr st.revText (st.nodes[i]'hi)).length := by
                by_contra hle
                exact hnot (prefix_of_prefix_le_tr hiPre hp_w (by omega))
              have hp_i : nodeStr st.revText (st.nodes[p]'hp) <+:
                  nodeStr st.revText (st.nodes[i]'hi) :=
                prefix_of_prefix_le_tr hp_w hiPre (Nat.le_of_lt hlt)
              rcases hpMax _ (hv.isNode i hi) hp_i hiPre with hEq | hEq
              · rw [hEq] at hlt; omega
              · exact hiNeW hEq
            exact hmem2 i hi hiP hiAll
        · dsimp only [List.length_cons]
          have hmul : ((climbVtoZLoop st a p fuel).1.length + 1 + 1) * btreeOpBound σ =
              ((climbVtoZLoop st a p fuel).1.length + 1) * btreeOpBound σ + btreeOpBound σ := by
            rw [Nat.add_mul, Nat.one_mul]
          exact (Nat.add_le_add hc1 hcost).trans (by rw [hmul, Nat.add_comm])

/-- Full specification of `climbVtoZ st a vId` when `vId` represents `v = lowestWeinerAncestor S a`:
exact path membership `= climbedVtoZ S a`, exact `lowestHardWeinerAncestor S a`, `Nodup`, and
comparison cost `≤ (|climbedVtoZ S a| + 1) * B(σ)`. -/
theorem climbVtoZ_spec {sentinel : α} {st : WeinerNFState α} {S : List α} {a : α} {σ vId : ℕ}
    (hv : ValidState sentinel st S) (ha : a ≠ sentinel) (hσ : S.toFinset.card ≤ σ)
    (hvId : vId < st.nodes.size)
    (hvEq : lowestWeinerAncestor S a = some (nodeStr st.revText (st.nodes[vId]'hvId))) :
    let r := climbVtoZ st a vId
    r.1.Nodup ∧
    (∀ i, i ∈ r.1 → i < st.nodes.size) ∧
    (∀ i (hi : i < st.nodes.size), i ∈ r.1 ↔
      nodeStr st.revText (st.nodes[i]'hi) ∈ climbedVtoZ S a) ∧
    r.1.length = (climbedVtoZ S a).card ∧
    (r.2.1 = none ↔ lowestHardWeinerAncestor S a = none) ∧
    (∀ zId, r.2.1 = some zId → ∃ hz : zId < st.nodes.size,
      lowestHardWeinerAncestor S a = some (nodeStr st.revText (st.nodes[zId]'hz))) ∧
    r.2.2 ≤ ((climbedVtoZ S a).card + 1) * btreeOpBound σ := by
  obtain ⟨hvPre, hvOcc, hvMax⟩ := (lowestWeinerAncestor_eq_some_iff hv.sentinel_ok ha).mp hvEq
  have hvDef : (weinerLink S a (nodeStr st.revText (st.nodes[vId]'hvId))).isSome :=
    weinerLink_isSome_iff.mpr ⟨hv.isNode vId hvId, hvOcc⟩
  have hbelow : ∀ u, IsSuffixTreeNode S u → u <+: S → u ≠ S →
      (nodeStr st.revText (st.nodes[vId]'hvId)).length < u.length →
      ¬ IsSuffixTreeNode S (a :: u) := by
    intro u _ huPre _ hlt hauNode
    have hocc : 0 < occ S (a :: u) :=
      occ_pos_of_isInfix (List.cons_ne_nil a u) (isInfix_of_isSuffixTreeNode hauNode)
    have huv := hvMax u huPre hocc
    have := huv.length_le; omega
  have hfuel : treeDepth S (nodeStr st.revText (st.nodes[vId]'hvId)) < st.nodes.size := by
    rw [hv.nodes_size_eq]
    exact treeDepth_lt_card_nodes (hv.isNode vId hvId)
  have hloop := climbVtoZLoop_spec hv hσ hvId hvPre hvDef hbelow hfuel
  rcases hloop with ⟨hnodup, hmem1, hmem2, hnone, hsome, hcost⟩
  change (climbVtoZ st a vId).1.Nodup at hnodup
  have hmem_iff : ∀ i (hi : i < st.nodes.size), i ∈ (climbVtoZ st a vId).1 ↔
      nodeStr st.revText (st.nodes[i]'hi) ∈ climbedVtoZ S a := by
    intro i hi
    rw [mem_climbedVtoZ_iff]
    constructor
    · intro hmem
      obtain ⟨_, hiV, hiAll⟩ := hmem1 i hmem
      have hiOcc : 0 < occ S (a :: nodeStr st.revText (st.nodes[i]'hi)) :=
        hvOcc.trans_le (occ_le_of_prefix (List.cons_prefix_cons.mpr ⟨rfl, hiV⟩))
      exact ⟨hv.isNode i hi, hiV.trans hvPre,
        weinerLink_isSome_iff.mpr ⟨hv.isNode i hi, hiOcc⟩, hiAll⟩
    · rintro ⟨_, hiPre, hiDef, hiAll⟩
      have hiV : nodeStr st.revText (st.nodes[i]'hi) <+:
          nodeStr st.revText (st.nodes[vId]'hvId) :=
        hvMax _ hiPre (weinerLink_isSome_iff.mp hiDef).2
      exact hmem2 i hi hiV hiAll
  have hlen : (climbVtoZ st a vId).1.length = (climbedVtoZ S a).card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij
      (fun i hi =>
        if h : i < st.nodes.size then nodeStr st.revText (st.nodes[i]'h) else [])
      ?_ ?_ ?_
    · intro i hi
      have hiMem : i ∈ (climbVtoZ st a vId).1 := List.mem_toFinset.mp hi
      have hiLt : i < st.nodes.size := (hmem1 i hiMem).1
      simp only [hiLt, ↓reduceDIte]
      exact (hmem_iff i hiLt).mp hiMem
    · intro i₁ hi₁ i₂ hi₂ hEq
      have h1 : i₁ < st.nodes.size := (hmem1 i₁ (List.mem_toFinset.mp hi₁)).1
      have h2 : i₂ < st.nodes.size := (hmem1 i₂ (List.mem_toFinset.mp hi₂)).1
      simp only [h1, h2, ↓reduceDIte] at hEq
      exact hv.node_inj i₁ h1 i₂ h2 hEq
    · intro w hw
      have hwNode : IsSuffixTreeNode S w := (mem_climbedVtoZ_iff.mp hw).1
      obtain ⟨i, hi, hiStr⟩ := hv.node_surj w hwNode
      refine ⟨i, List.mem_toFinset.mpr ((hmem_iff i hi).mpr (by rw [hiStr]; exact hw)), ?_⟩
      simp [hi, hiStr]
  exact ⟨hnodup, fun i hi => (hmem1 i hi).1, hmem_iff, hlen, hnone, hsome, by rwa [← hlen]⟩

/-- Batch-inserts Weiner links `(a, (targetId, idx == hardId))` into `nodes[idx].wlinks` for each
node ID `idx ∈ path`, returning `(updatedNodes, totalCost)`. -/
def applyWLinks (nodes : Array (STNode α)) (a : α) (targetId hardId : ℕ) :
    List ℕ → Array (STNode α) × ℕ
  | [] => (nodes, 0)
  | idx :: rest =>
    if hidx : idx < nodes.size then
      let nd := nodes[idx]'hidx
      let iq := BTree.insertQ 2 a (targetId, idx == hardId) nd.wlinks
      let c1 := iq.countQueries BTree.orderOracle + 1
      let nd' := { nd with wlinks := iq.eval BTree.orderOracle }
      let (nodes', cRest) := applyWLinks (nodes.set idx nd' hidx) a targetId hardId rest
      (nodes', c1 + cRest)
    else
      applyWLinks nodes a targetId hardId rest

/-- Full specification of `applyWLinks`: preserves `nodes.size`, all non-`wlinks` fields, and
`wlinks` well-formedness; updates `wlinks` at key `a` exclusively for `i ∈ path`; and runs in
comparison cost `≤ path.length * btreeOpBound σ`. -/
theorem applyWLinks_spec {nodes : Array (STNode α)} {a : α} {targetId hardId σ : ℕ}
    {path : List ℕ}
    (hnodup : path.Nodup)
    (hpath : ∀ i ∈ path, i < nodes.size)
    (hwf : ∀ i (hi : i < nodes.size), BTree.IsWF 2 (nodes[i]'hi).wlinks)
    (hsz : ∀ i ∈ path, ∀ (hi : i < nodes.size), (nodes[i]'hi).wlinks.size ≤ σ) :
    let res := applyWLinks nodes a targetId hardId path
    res.1.size = nodes.size ∧
    (∀ i (hi : i < nodes.size) (hi' : i < res.1.size),
      (res.1[i]'hi').parent = (nodes[i]'hi).parent ∧
      (res.1[i]'hi').depth = (nodes[i]'hi).depth ∧
      (res.1[i]'hi').suffixLen = (nodes[i]'hi).suffixLen ∧
      (res.1[i]'hi').isLeaf = (nodes[i]'hi).isLeaf ∧
      (res.1[i]'hi').children = (nodes[i]'hi).children ∧
      (res.1[i]'hi').slink = (nodes[i]'hi).slink ∧
      (res.1[i]'hi').nf = (nodes[i]'hi).nf ∧
      (res.1[i]'hi').activeSlot = (nodes[i]'hi).activeSlot ∧
      BTree.IsWF 2 (res.1[i]'hi').wlinks ∧
      (i ∉ path → (res.1[i]'hi').wlinks = (nodes[i]'hi).wlinks) ∧
      (i ∈ path → (res.1[i]'hi').wlinks =
        BTree.insert 2 a (targetId, decide (i = hardId)) (nodes[i]'hi).wlinks)) ∧
    res.2 ≤ path.length * btreeOpBound σ := by
  induction path generalizing nodes with
  | nil =>
    dsimp only [applyWLinks]
    refine ⟨rfl, fun i hi hi' => ?_, by simp⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hwf i hi, fun _ => rfl, fun h => by simp at h⟩
  | cons idx rest ih =>
    have hidx : idx < nodes.size := hpath idx List.mem_cons_self
    obtain ⟨hidxNotRest, hnodupRest⟩ := List.nodup_cons.mp hnodup
    dsimp only [applyWLinks]
    simp only [hidx, ↓reduceDIte, BTree.eval_insertQ]
    set nd := nodes[idx]'hidx
    set nd' : STNode α := { nd with wlinks := BTree.insert 2 a (targetId, idx == hardId) nd.wlinks }
    set nodes1 := nodes.set idx nd' hidx
    have hsz1 : nodes1.size = nodes.size := Array.size_set hidx
    have hwf1 : ∀ i (hi : i < nodes1.size), BTree.IsWF 2 (nodes1[i]'hi).wlinks := by
      intro i hi
      have hi0 : i < nodes.size := hsz1 ▸ hi
      by_cases hiEq : i = idx
      · subst hiEq
        simp only [nodes1, Array.getElem_set_self, nd']
        exact (hwf i hi0).insert a _
      · simp only [nodes1, Array.getElem_set, Ne.symm hiEq, ↓reduceIte]
        exact hwf i hi0
    have hpathRest : ∀ i ∈ rest, i < nodes1.size := fun i hi =>
      hsz1.symm ▸ hpath i (List.mem_cons_of_mem idx hi)
    have hszRest : ∀ i ∈ rest, ∀ (hi : i < nodes1.size), (nodes1[i]'hi).wlinks.size ≤ σ := by
      intro i hi hiLt
      have hne : i ≠ idx := fun hEq => hidxNotRest (hEq ▸ hi)
      simp only [nodes1, Array.getElem_set, Ne.symm hne, ↓reduceIte]
      exact hsz i (List.mem_cons_of_mem idx hi) (hsz1 ▸ hiLt)
    have hih := ih hnodupRest hpathRest hwf1 hszRest
    rcases hih with ⟨hsize, hnodes, hcost⟩
    have hc1 : (BTree.insertQ 2 a (targetId, idx == hardId) nd.wlinks).countQueries
        BTree.orderOracle + 1 ≤ btreeOpBound σ :=
      btree_insertQ_cost_le (hwf idx hidx) (hsz idx List.mem_cons_self hidx) a _
    refine ⟨hsize.trans hsz1, ?_, ?_⟩
    · intro i hi hi'
      have hi1 : i < nodes1.size := hsz1.symm ▸ hi
      have hstep := hnodes i hi1 hi'
      by_cases hiEq : i = idx
      · subst hiEq
        have hwl : ((applyWLinks nodes1 a targetId hardId rest).1[i]'hi').wlinks = nd'.wlinks := by
          have := hstep.2.2.2.2.2.2.2.2.2.1 hidxNotRest
          simpa [nodes1, Array.getElem_set_self] using this
        have hbeq : (i == hardId) = decide (i = hardId) := by
          by_cases h : i = hardId <;> simp [h]
        refine ⟨by simpa [nodes1, nd'] using hstep.1,
          by simpa [nodes1, nd'] using hstep.2.1,
          by simpa [nodes1, nd'] using hstep.2.2.1,
          by simpa [nodes1, nd'] using hstep.2.2.2.1,
          by simpa [nodes1, nd'] using hstep.2.2.2.2.1,
          by simpa [nodes1, nd'] using hstep.2.2.2.2.2.1,
          by simpa [nodes1, nd'] using hstep.2.2.2.2.2.2.1,
          by simpa [nodes1, nd'] using hstep.2.2.2.2.2.2.2.1,
          hstep.2.2.2.2.2.2.2.2.1,
          fun hnot => absurd List.mem_cons_self hnot,
          fun _ => by rw [hwl]; simp only [nd', nd, hbeq]⟩
      · have hnodes1_eq : nodes1[i]'hi1 = nodes[i]'hi := by
          simp [nodes1, Array.getElem_set, Ne.symm hiEq]
        refine ⟨by simpa [hnodes1_eq] using hstep.1,
          by simpa [hnodes1_eq] using hstep.2.1,
          by simpa [hnodes1_eq] using hstep.2.2.1,
          by simpa [hnodes1_eq] using hstep.2.2.2.1,
          by simpa [hnodes1_eq] using hstep.2.2.2.2.1,
          by simpa [hnodes1_eq] using hstep.2.2.2.2.2.1,
          by simpa [hnodes1_eq] using hstep.2.2.2.2.2.2.1,
          by simpa [hnodes1_eq] using hstep.2.2.2.2.2.2.2.1,
          hstep.2.2.2.2.2.2.2.2.1,
          fun hnot => by
            have hnotR : i ∉ rest := fun h => hnot (List.mem_cons_of_mem idx h)
            simpa [hnodes1_eq] using hstep.2.2.2.2.2.2.2.2.2.1 hnotR,
          fun hmem => by
            have hmemR : i ∈ rest := (List.mem_cons.mp hmem).resolve_left hiEq
            simpa [hnodes1_eq] using hstep.2.2.2.2.2.2.2.2.2.2 hmemR⟩
    · dsimp only [List.length_cons]
      have hmul : (rest.length + 1) * btreeOpBound σ =
          rest.length * btreeOpBound σ + btreeOpBound σ := by
        rw [Nat.add_mul, Nat.one_mul]
      change (BTree.insertQ 2 a (targetId, idx == hardId) nd.wlinks).countQueries
          BTree.orderOracle + 1 + (applyWLinks nodes1 a targetId hardId rest).2 ≤
        (rest.length + 1) * btreeOpBound σ
      omega

end ConcreteClimbs

end Papers.arxiv_2410_06837
