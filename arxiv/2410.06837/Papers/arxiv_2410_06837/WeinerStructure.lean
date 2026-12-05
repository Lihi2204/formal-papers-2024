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

public import Papers.arxiv_2410_06837.Combinatorics

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Suffix-Tree Characterization of Net Frequency and Weiner's Structural Transition

This module formalizes Sections 3.2 and 3.3 of Shunsuke Inenaga, *"Faster and Simpler Online
Computation of String Net Frequency"* (`arXiv:2410.06837`):

* **Lemma 6 (`lem:NF_iff`, `main.tex:661-670`)**: exact suffix-tree characterization of
  `(α, β) ∈ Φ_S(w)` via internal branching nodes, soft Weiner links to leaves, and leaf out-edges.
* **Weiner's suffix-tree transition (`STree(S) → STree(aS)`)**: characterization of the lowest
  ancestors `v` (defined Weiner link `W_link_a(v)`) and `z` (hard Weiner link `W_link_a(z)`),
  the exact node-set transition `STree(aS)` (`main.tex:584-634`), the exact Weiner-link updates,
  and the amortized tree-depth potential inequality underlying Lemma 5 (`lem:Weiner_time`,
  `main.tex:636-640`).

## Main definitions

* `lowestWeinerAncestor`: lowest ancestor `v` of leaf `S` in `STree(S)` with `W_link_a(v)` defined.
* `lowestHardWeinerAncestor`: lowest ancestor `z` of leaf `S` in `STree(S)` with hard `W_link_a(z)`.
* `climbedToV`, `climbedVtoZ`: the paths climbed during Weiner's update from `STree(S)` to
  `STree(aS)`.

## Main results

* `mem_netOccPairs_iff_suffixTree` (`lem:NF_iff`, `main.tex:661-670`).
* `lowestWeinerAncestor_eq_some_iff`, `lowestHardWeinerAncestor_eq_some_iff`.
* `isSuffixTreeNode_cons_iff`: exact node set of `STree(aS)` after prepending `a`.
* `parentNode_of_soft_weinerLink`: in the soft Weiner link case, `parentNode S ax` equals
  `a :: z` when `lowestHardWeinerAncestor S a = some z`, and `[]` when it is `none`.
* `weinerLink_cons_of_ne`, `weinerLink_cons_of_not_prefix`, `weinerLink_cons_new_internal`:
  exact Weiner link updates in `STree(aS)`.
* `climbedNodes_add_treeDepth_le`: amortized `O(1)` climbed-node potential inequality
  `climbedToV.card + climbedVtoZ.card + treeDepth (a :: S) (a :: S) ≤ treeDepth S S + 3`.
-/

public section

namespace Papers.arxiv_2410_06837

universe u

variable {α : Type u} [DecidableEq α]

/-! ### Helper lemmas for prefixes, loci, and leaf out-edges -/

omit [DecidableEq α] in
private theorem prefix_of_prefix_le {u v w : List α}
    (hu : u <+: w) (hv : v <+: w) (hle : u.length ≤ v.length) : u <+: v := by
  have hu' := List.prefix_iff_eq_take.mp hu
  have hv' := List.prefix_iff_eq_take.mp hv
  rw [List.prefix_iff_eq_take, hv', List.take_take, Nat.min_eq_left hle]
  exact hu'

private theorem find?_eq_some_of_pw {β : Type*} {L : List β} {R : β → β → Prop}
    {p : β → Bool} {u : β} (hpw : L.Pairwise R) (hfind : L.find? p = some u) :
    p u = true ∧ u ∈ L ∧ ∀ x ∈ L, p x = true → x = u ∨ R u x := by
  rw [List.find?_eq_some_iff_append] at hfind
  rcases hfind with ⟨hpu, xs, ys, hsplit, hnone⟩
  refine ⟨hpu, by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self, ?_⟩
  intro x hx hpx
  rw [hsplit, List.mem_append, List.mem_cons] at hx
  rcases hx with hxs | rfl | hys
  · have hfx := hnone x hxs; rw [hpx] at hfx; simp at hfx
  · exact Or.inl rfl
  · rw [hsplit, List.pairwise_append] at hpw
    exact Or.inr ((List.pairwise_cons.mp hpw.2.1).1 x hys)

private theorem find?_eq_some_of_min {β : Type*} {L : List β} {R : β → β → Prop}
    {p : β → Bool} {u : β} (hpw : L.Pairwise R) (hpu : p u = true) (huL : u ∈ L)
    (hmin : ∀ x ∈ L, p x = true → ¬ R x u) : L.find? p = some u := by
  cases h : L.find? p with
  | none =>
    rw [List.find?_eq_none] at h
    have hno := h u huL; rw [hpu] at hno; simp at hno
  | some v =>
    obtain ⟨hpv, hvL, hvmin⟩ := find?_eq_some_of_pw hpw h
    rcases hvmin u huL hpu with rfl | hvu
    · rfl
    · exact absurd hvu (hmin v hvL hpv)

/-- For a sentinel-terminated string `S`, `locus S x = some l` with `IsLeafNode S l` holds iff
`occ S x = 1` (for nonempty `x`). -/
theorem locus_isLeaf_iff_occ_eq_one {sentinel : α} {S x l : List α}
    (hS : EndsWithUniqueSentinel sentinel S) (hx : x ≠ []) (hloc : locus S x = some l) :
    IsLeafNode S l ↔ occ S x = 1 := by
  have hocc : occ S x = occ S l := occ_eq_of_locus_eq_some hloc
  obtain ⟨hlNode, hxl, _⟩ := locus_eq_some_iff.mp hloc
  constructor
  · intro hleaf
    rw [hocc]
    obtain ⟨hsuf, hne⟩ := isLeafNode_iff.mp hleaf
    exact hS.occ_eq_one_of_suffix hsuf hne
  · intro h1
    rw [hocc] at h1
    rcases isSuffixTreeNode_iff.mp hlNode with rfl | hint | hleaf
    · exact absurd (List.prefix_nil.mp hxl) hx
    · exfalso
      have h2 : 2 ≤ occ S l :=
        (isInternalBranchingNode_iff.mp hint).trans (card_rightExt_le_occ S l)
      omega
    · exact hleaf

/-- Under a unique sentinel, `w` has an out-edge beginning with `b` leading to a leaf iff
`IsSuffixTreeNode S w` and `occ S (w ++ [b]) = 1`. -/
theorem exists_outEdgeChar_leaf_iff {sentinel : α} {S w : List α} {b : α}
    (hS : EndsWithUniqueSentinel sentinel S) (hw : IsSuffixTreeNode S w) :
    (∃ l : List α, outEdgeChar S w l b ∧ IsLeafNode S l) ↔ occ S (w ++ [b]) = 1 := by
  have hne : w ++ [b] ≠ [] := List.append_ne_nil_of_right_ne_nil w (by simp)
  constructor
  · rintro ⟨l, hout, hleaf⟩
    obtain ⟨hedge, hwb⟩ := outEdgeChar_iff.mp hout
    obtain ⟨_, hlNode, hwl, _, hmax⟩ := isEdge_iff.mp hedge
    have hloc : locus S (w ++ [b]) = some l := by
      rw [locus_eq_some_iff]
      refine ⟨hlNode, hwb, fun x hxNode hwbx => ?_⟩
      have hlcp := isSuffixTreeNode_take_lcpLen hlNode hxNode
      set z := l.take (List.lcpLen l x)
      have hle_lcp : (w ++ [b]).length ≤ List.lcpLen l x := by
        rw [List.le_lcpLen_iff]
        exact ⟨hwb.length_le, hwbx.length_le,
          (List.prefix_iff_eq_take.mp hwb).symm.trans (List.prefix_iff_eq_take.mp hwbx)⟩
      have hwz : w <+: z :=
        prefix_of_prefix_le hwl (List.take_prefix _ l) (by
          rw [List.length_take, Nat.min_eq_left (List.lcpLen_le_length_left l x)]
          have : w.length < (w ++ [b]).length := by simp
          omega)
      have hzl : z <+: l := List.take_prefix _ l
      have hzne : z ≠ w := by
        intro hEq
        have hlen := congrArg List.length hEq
        rw [List.length_take, Nat.min_eq_left (List.lcpLen_le_length_left l x)] at hlen
        simp only [List.length_append, List.length_singleton] at hle_lcp
        omega
      have hzeq : z = l := (hmax z hlcp hwz hzl).resolve_left hzne
      have htake : l.take (List.lcpLen l x) = x.take (List.lcpLen l x) :=
        (List.le_lcpLen_iff.mp (le_refl _)).2.2
      rw [← hzeq]
      simp only [z, htake]
      exact List.take_prefix _ x
    exact (locus_isLeaf_iff_occ_eq_one hS hne hloc).mp hleaf
  · intro h1
    obtain ⟨l, hloc⟩ := Option.isSome_iff_exists.mp
      ((locus_isSome_iff_occ_pos (S := S) hne).mpr (by omega))
    have hleaf := (locus_isLeaf_iff_occ_eq_one hS hne hloc).mpr h1
    obtain ⟨hlNode, hwb, hmin⟩ := locus_eq_some_iff.mp hloc
    refine ⟨l, outEdgeChar_iff.mpr ⟨isEdge_iff.mpr
      ⟨hw, hlNode, (List.prefix_append w [b]).trans hwb, ?_, ?_⟩, hwb⟩, hleaf⟩
    · intro hEq
      have hle := hwb.length_le
      have := congrArg List.length hEq
      simp only [List.length_append, List.length_singleton] at hle
      omega
    · intro x hxNode hwx hxl
      by_cases hxw : x = w
      · exact Or.inl hxw
      · right
        have hlt : w.length < x.length := by
          have hle := hwx.length_le
          by_contra hge
          exact hxw (hwx.eq_of_length (by omega)).symm
        have hwbx : w ++ [b] <+: x :=
          prefix_of_prefix_le hwb hxl
            (by simp only [List.length_append, List.length_singleton]; omega)
        have hlx : l <+: x := hmin x hxNode hwbx
        exact hxl.eq_of_length (Nat.le_antisymm hxl.length_le hlx.length_le)

/-! ### Lemma 6 (`lem:NF_iff`, `main.tex:661-670`) -/

/-- **Lemma 6 (`lem:NF_iff`, `main.tex:661-670`)**: for a sentinel-terminated string `S`,
`(α, β) ∈ Φ_S(w)` holds iff:
(1) `w` is an internal branching node of `STree(S)`,
(2) `w` has a soft Weiner link `W_link_α(w)` pointing to a leaf `α w t` with `t ≠ []` and
    first character `β`, and
(3) `w` has an out-edge beginning with `β` that leads to a leaf. -/
theorem mem_netOccPairs_iff_suffixTree {sentinel : α} {S w : List α} {a b : α}
    (hS : EndsWithUniqueSentinel sentinel S) :
    (a, b) ∈ netOccPairs S w ↔
      IsInternalBranchingNode S w ∧
      (∃ t : List α, t ≠ [] ∧ t.head? = some b ∧
        IsSoftWeinerLink S a w (a :: w ++ t) ∧ IsLeafNode S (a :: w ++ t)) ∧
      (∃ l : List α, outEdgeChar S w l b ∧ IsLeafNode S l) := by
  constructor
  · intro hab
    obtain ⟨hrep, hab1, ha1, hb1⟩ := mem_netOccPairs_iff.mp hab
    have hmr := isMaximalRepeat_of_netFreq_pos (S := S) (w := w) (by
      rw [netFreq_eq_card]; exact Finset.card_pos.mpr ⟨(a, b), hab⟩)
    have hint : IsInternalBranchingNode S w :=
      isInternalBranchingNode_iff.mpr
        (hS.isRightMaximal_iff_two_le_card_rightExt.mp (isMaximalRepeat_iff.mp hmr).2)
    have hwNode : IsSuffixTreeNode S w := isSuffixTreeNode_iff.mpr (Or.inr (Or.inl hint))
    have hcond3 : ∃ l : List α, outEdgeChar S w l b ∧ IsLeafNode S l :=
      (exists_outEdgeChar_leaf_iff hS hwNode).mpr hb1
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
      ((locus_isSome_iff_occ_pos (S := S) (List.cons_ne_nil a w)).mpr (by omega))
    have hyLeaf : IsLeafNode S y :=
      (locus_isLeaf_iff_occ_eq_one hS (List.cons_ne_nil a w) hy).mpr ha1
    obtain ⟨hyNode, hpre, hmin⟩ := locus_eq_some_iff.mp hy
    obtain ⟨t, ht⟩ := hpre
    have hyEq : y = a :: w ++ t := by simpa only [List.cons_append] using ht.symm
    obtain ⟨i, hi, hpreab⟩ := occ_pos_iff.mp (by omega : 0 < occ S (a :: w ++ [b]))
    have hleaf_i : IsSuffixTreeNode S (S.drop i) := by
      rw [isSuffixTreeNode_iff]; right; right; rw [isLeafNode_iff]
      exact ⟨List.drop_suffix i S, fun h0 => by
        have := congrArg List.length h0
        simp only [List.length_drop, List.length_nil] at this; omega⟩
    have hy_drop : y <+: S.drop i :=
      hmin (S.drop i) hleaf_i ((List.prefix_append (a :: w) [b]).trans hpreab)
    have hy_eq_drop : y = S.drop i := by
      obtain ⟨hySuf, hyNe⟩ := isLeafNode_iff.mp hyLeaf
      have hy1 := hS.occ_eq_one_of_suffix hySuf hyNe
      obtain ⟨p, hp⟩ := hySuf
      have hplen : p.length < S.length := by
        have h := congrArg List.length hp
        have hypos : 0 < y.length := List.length_pos_of_ne_nil hyNe
        rw [List.length_append] at h; omega
      have hip : i = p.length :=
        eq_of_occ_eq_one hy1 hi hy_drop hplen
          ⟨[], by rw [List.append_nil, ← hp, List.drop_left]⟩
      rw [hip, ← hp, List.drop_left]
    rw [← hy_eq_drop, hyEq] at hpreab
    obtain ⟨r, hr⟩ := hpreab
    simp only [List.cons_append, List.append_assoc, List.cons.injEq,
      List.append_cancel_left_eq] at hr
    have htEq : t = b :: r := hr.2.symm
    have htne : t ≠ [] := by rw [htEq]; simp
    have hthead : t.head? = some b := by rw [htEq]; rfl
    have hwlink : weinerLink S a w = some (a :: w ++ t) := by
      rw [weinerLink_eq_some_iff]
      obtain ⟨hyN, hpr, hmn⟩ := locus_eq_some_iff.mp hy
      rw [hyEq] at hyN hpr hmn
      exact ⟨hwNode, hyN, hpr, hmn⟩
    have hsoft : IsSoftWeinerLink S a w (a :: w ++ t) := by
      rw [isSoftWeinerLink_iff]
      refine ⟨hwlink, fun hEq => ?_⟩
      have := congrArg List.length hEq
      simp only [List.cons_append, List.length_cons, List.length_append] at this
      have := List.length_pos_of_ne_nil htne
      omega
    exact ⟨hint, ⟨t, htne, hthead, hsoft, hyEq ▸ hyLeaf⟩, hcond3⟩
  · rintro ⟨hint, ⟨t, htne, hthead, hsoft, hleaf⟩, hcond3⟩
    have hwNode : IsSuffixTreeNode S w := isSuffixTreeNode_iff.mpr (Or.inr (Or.inl hint))
    have hrep : IsRepeat S w := isRepeat_iff.mpr
      ((isInternalBranchingNode_iff.mp hint).trans (card_rightExt_le_occ S w))
    have hb1 : occ S (w ++ [b]) = 1 := (exists_outEdgeChar_leaf_iff hS hwNode).mp hcond3
    obtain ⟨hwlink, _⟩ := isSoftWeinerLink_iff.mp hsoft
    have hloc : locus S (a :: w) = some (a :: w ++ t) := by
      obtain ⟨_, hyN, hpr, hmn⟩ := weinerLink_eq_some_iff.mp hwlink
      exact locus_eq_some_iff.mpr ⟨hyN, hpr, hmn⟩
    have ha1 : occ S (a :: w) = 1 :=
      (locus_isLeaf_iff_occ_eq_one hS (List.cons_ne_nil a w) hloc).mp hleaf
    obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil htne
    simp only [List.head?_cons, Option.some.injEq] at hthead
    subst c
    have hle1 : occ S (a :: w ++ [b]) ≤ 1 := by
      rw [← ha1]
      exact occ_le_of_prefix (List.prefix_append (a :: w) [b])
    have hge1 : 1 ≤ occ S (a :: w ++ [b]) := by
      have hpre : a :: w ++ [b] <+: a :: w ++ b :: r :=
        ⟨r, by simp only [List.cons_append, List.append_assoc, List.nil_append]⟩
      have hocc_leaf : occ S (a :: w ++ b :: r) = 1 := by
        obtain ⟨hsuf, hne⟩ := isLeafNode_iff.mp hleaf
        exact hS.occ_eq_one_of_suffix hsuf hne
      have := occ_le_of_prefix (S := S) hpre
      omega
    exact mem_netOccPairs_iff.mpr ⟨hrep, by omega, ha1, hb1⟩

/-! ### Weiner's algorithm ancestors `v` and `z`, node-set transition, and depth potential -/

/-- The lowest ancestor `v` of leaf `S` in `STree(S)` such that `W_link_a(v)` is defined
(equivalently, the longest prefix `v <+: S` such that `a :: v` occurs in `S`). -/
def lowestWeinerAncestor (S : List α) (a : α) : Option (List α) :=
  ((List.range S.length).reverse.map fun l => S.take l).find? fun v =>
    decide (IsSuffixTreeNode S v ∧ (weinerLink S a v).isSome)

/-- The lowest ancestor `z` of leaf `S` in `STree(S)` such that `W_link_a(z)` is a hard
Weiner link (equivalently, `a :: z` is an explicit node of `STree(S)`). -/
def lowestHardWeinerAncestor (S : List α) (a : α) : Option (List α) :=
  ((List.range S.length).reverse.map fun l => S.take l).find? fun z =>
    decide (IsSuffixTreeNode S (a :: z))

omit [DecidableEq α] in
private theorem pairwise_rev_take (S : List α) :
    ((List.range S.length).reverse.map fun l => S.take l).Pairwise
      (fun x y => y.length < x.length) := by
  rw [List.pairwise_map]
  have hrev : (List.range S.length).reverse.Pairwise (fun i j => j < i) := by
    rw [List.pairwise_reverse, List.pairwise_iff_getElem]
    intro i j hi hj hij; simp only [List.getElem_range]; exact hij
  refine List.Pairwise.imp_of_mem ?_ hrev
  intro i j hi hj hji
  rw [List.mem_reverse, List.mem_range] at hi hj
  rw [List.length_take, List.length_take, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
  exact hji

omit [DecidableEq α] in
private theorem mem_rev_take_iff {S w : List α} :
    w ∈ ((List.range S.length).reverse.map fun l => S.take l) ↔ w <+: S ∧ w ≠ S := by
  simp only [List.mem_map, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨l, hlt, rfl⟩
    exact ⟨List.take_prefix l S, fun h => by
      have := congrArg List.length h; rw [List.length_take] at this; omega⟩
  · rintro ⟨hpre, hne⟩
    have hlt : w.length < S.length := by
      have hle := hpre.length_le
      by_contra hge
      exact hne (hpre.eq_of_length (by omega))
    exact ⟨w.length, hlt, (List.prefix_iff_eq_take.mp hpre).symm⟩

/-- `lowestWeinerAncestor S a = none` iff `a` does not occur in `S` (i.e. `occ S [a] = 0`). -/
theorem lowestWeinerAncestor_eq_none_iff {sentinel : α} {S : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) :
    lowestWeinerAncestor S a = none ↔ occ S [a] = 0 := by
  unfold lowestWeinerAncestor
  rw [List.find?_eq_none]
  constructor
  · intro h
    by_contra hpos
    have hnilMem : [] ∈ (List.range S.length).reverse.map fun l => S.take l :=
      mem_rev_take_iff.mpr ⟨List.nil_prefix, Ne.symm hS.ne_nil⟩
    have hno := h [] hnilMem
    have htrue : IsSuffixTreeNode S [] ∧ (weinerLink S a []).isSome :=
      ⟨isSuffixTreeNode_nil S, weinerLink_isSome_iff.mpr ⟨isSuffixTreeNode_nil S, by omega⟩⟩
    rw [decide_eq_true htrue] at hno
    simp at hno
  · intro h0 v _
    simp only [decide_eq_true_eq, not_and]
    intro _ hw
    have hocc := (weinerLink_isSome_iff.mp hw).2
    have hle := occ_le_of_prefix (S := S) (show [a] <+: a :: v from ⟨v, rfl⟩)
    omega

/-- Any maximal prefix `v <+: S` with `0 < occ S (a :: v)` (for `a ≠ sentinel`) is automatically
an internal branching node of `STree(S)`. -/
theorem isInternalBranchingNode_of_max_weiner_prefix {sentinel : α} {S v : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hvpre : v <+: S) (hocc : 0 < occ S (a :: v))
    (hmax : ∀ w, w <+: S → 0 < occ S (a :: w) → w.length ≤ v.length) :
    IsInternalBranchingNode S v := by
  have hvne : v ≠ S := by
    intro hEq; subst hEq
    obtain ⟨i, _, hpre⟩ := occ_pos_iff.mp hocc
    have hlen := hpre.length_le
    rw [List.length_cons, List.length_drop] at hlen
    omega
  obtain ⟨t, ht⟩ := hvpre
  have htne : t ≠ [] := by intro h0; subst h0; rw [List.append_nil] at ht; exact hvne ht
  obtain ⟨b₁, t', rfl⟩ := List.exists_cons_of_ne_nil htne
  have hvb₁ : v ++ [b₁] <+: S := ⟨t', by rw [List.append_assoc, List.singleton_append]; exact ht⟩
  have hmb₁ : b₁ ∈ rightExt S v :=
    mem_rightExt_iff.mpr (occ_pos_of_isInfix (by simp) hvb₁.isInfix)
  obtain ⟨i, hi, r, hr⟩ := occ_pos_iff.mp hocc
  have hrne : r ≠ [] := by
    intro h0; subst h0; rw [List.append_nil] at hr
    have hav_suf : a :: v <:+ S := hr ▸ List.drop_suffix i S
    obtain ⟨T, hST, _⟩ := endsWithUniqueSentinel_iff.mp hS
    -- The last character of `a :: v` must equal `sentinel`
    have hlast : (a :: v).getLast (List.cons_ne_nil a v) = sentinel := by
      obtain ⟨p, hp⟩ := hav_suf
      have h1 := congrArg (fun l => l.getLast?) (hp.trans hST)
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a v),
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil sentinel []),
        List.getLast?_eq_some_getLast (List.cons_ne_nil a v), List.getLast?_singleton] at h1
      exact Option.some.inj h1
    by_cases hv0 : v = []
    · subst hv0; simp only [List.getLast_singleton] at hlast; exact ha hlast
    · have hvsuf : v <:+ S := (List.suffix_cons a v).trans hav_suf
      have hv1 := hS.occ_eq_one_of_suffix hvsuf hv0
      obtain ⟨p, hp⟩ := hvsuf
      have hplen : p.length < S.length := by
        have h := congrArg List.length hp
        have := List.length_pos_of_ne_nil hv0
        rw [List.length_append] at h; omega
      have hp0 : 0 = p.length :=
        eq_of_occ_eq_one hv1 hS.length_pos
          (by rw [List.drop_zero]; exact ⟨b₁ :: t', ht⟩) hplen
          ⟨[], by rw [List.append_nil, ← hp, List.drop_left]⟩
      have hpnil : p = [] := List.eq_nil_of_length_eq_zero hp0.symm
      subst hpnil; rw [List.nil_append] at hp; exact hvne hp
  obtain ⟨b₂, r', rfl⟩ := List.exists_cons_of_ne_nil hrne
  have havb₂ : a :: (v ++ [b₂]) <+: S.drop i :=
    ⟨r', by simp only [List.cons_append, List.append_assoc]; exact hr⟩
  have hocc_avb₂ : 0 < occ S (a :: (v ++ [b₂])) := occ_pos_iff.mpr ⟨i, hi, havb₂⟩
  have hne : b₂ ≠ b₁ := by
    intro hEq; subst hEq
    have hle := hmax (v ++ [b₂]) hvb₁ hocc_avb₂
    simp only [List.length_append, List.length_singleton] at hle
    omega
  have hmb₂ : b₂ ∈ rightExt S v := by
    rw [mem_rightExt_iff]
    exact (occ_le_of_infix (S := S) (List.suffix_cons a (v ++ [b₂])).isInfix).trans' hocc_avb₂
  have hsub : ({b₂, b₁} : Finset α) ⊆ rightExt S v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [isInternalBranchingNode_iff, ← Finset.card_pair hne]
  exact Finset.card_le_card hsub

/-- Exact characterization of `lowestWeinerAncestor S a = some v`: `v` is the longest prefix of
`S` (and automatically an internal branching node of `STree(S)`) such that `0 < occ S (a :: v)`. -/
theorem lowestWeinerAncestor_eq_some_iff {sentinel : α} {S v : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel) :
    lowestWeinerAncestor S a = some v ↔
      v <+: S ∧ 0 < occ S (a :: v) ∧
        ∀ w, w <+: S → 0 < occ S (a :: w) → w <+: v := by
  have hpw := pairwise_rev_take S
  constructor
  · intro hfind
    unfold lowestWeinerAncestor at hfind
    obtain ⟨hvDec, hvMem, hmin⟩ := find?_eq_some_of_pw hpw hfind
    obtain ⟨hvNode, hwDef⟩ := of_decide_eq_true hvDec
    obtain ⟨hvPre, _⟩ := mem_rev_take_iff.mp hvMem
    have hocc : 0 < occ S (a :: v) := (weinerLink_isSome_iff.mp hwDef).2
    refine ⟨hvPre, hocc, ?_⟩
    -- Take the maximal prefix `v*` of `S` with `0 < occ S (a :: v*)`
    have hex_max : ∃ u, u <+: S ∧ 0 < occ S (a :: u) ∧
        ∀ w, w <+: S → 0 < occ S (a :: w) → w.length ≤ u.length := by
      set C := (Finset.range S.length).filter fun l => 0 < occ S (a :: S.take l)
      have hCne : C.Nonempty := by
        refine ⟨v.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
        · have hvne := (mem_rev_take_iff.mp hvMem).2
          have hle := hvPre.length_le
          by_contra hge
          exact hvne (hvPre.eq_of_length (by omega))
        · rwa [← List.prefix_iff_eq_take.mp hvPre]
      let lmax := C.max' hCne
      have hlmem := Finset.mem_filter.mp (Finset.max'_mem C hCne)
      refine ⟨S.take lmax, List.take_prefix lmax S, hlmem.2, fun w hwPre hwOcc => ?_⟩
      have hwlt : w.length < S.length := by
        have hle := hwPre.length_le
        by_contra hge
        have hwS : w = S := hwPre.eq_of_length (by omega)
        subst hwS
        obtain ⟨i, _, hpre⟩ := occ_pos_iff.mp hwOcc
        have h := hpre.length_le; rw [List.length_cons, List.length_drop] at h; omega
      have hwinC : w.length ∈ C := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hwlt, ?_⟩
        rwa [← List.prefix_iff_eq_take.mp hwPre]
      have hle_max : w.length ≤ lmax := Finset.le_max' C w.length hwinC
      rw [List.length_take, Nat.min_eq_left (by have := Finset.mem_range.mp hlmem.1; omega)]
      exact hle_max
    obtain ⟨u, huPre, huOcc, huMax⟩ := hex_max
    have huInt := isInternalBranchingNode_of_max_weiner_prefix hS ha huPre huOcc huMax
    have huNode : IsSuffixTreeNode S u := isSuffixTreeNode_iff.mpr (Or.inr (Or.inl huInt))
    have huNe : u ≠ S := by
      intro hEq; subst hEq
      obtain ⟨i, _, hpre⟩ := occ_pos_iff.mp huOcc
      have h := hpre.length_le; rw [List.length_cons, List.length_drop] at h; omega
    have huMem : u ∈ (List.range S.length).reverse.map fun l => S.take l :=
      mem_rev_take_iff.mpr ⟨huPre, huNe⟩
    have huTrue : decide (IsSuffixTreeNode S u ∧ (weinerLink S a u).isSome) = true :=
      decide_eq_true ⟨huNode, weinerLink_isSome_iff.mpr ⟨huNode, huOcc⟩⟩
    have huv : u.length ≤ v.length := by
      rcases hmin u huMem huTrue with rfl | hlt
      · exact le_rfl
      · exact Nat.le_of_lt hlt
    intro w hwPre hwOcc
    exact prefix_of_prefix_le hwPre hvPre ((huMax w hwPre hwOcc).trans huv)
  · rintro ⟨hvPre, hvOcc, hvMax⟩
    have hvInt : IsInternalBranchingNode S v :=
      isInternalBranchingNode_of_max_weiner_prefix hS ha hvPre hvOcc
        (fun w hwPre hwOcc => (hvMax w hwPre hwOcc).length_le)
    have hvNode : IsSuffixTreeNode S v := isSuffixTreeNode_iff.mpr (Or.inr (Or.inl hvInt))
    have hvNe : v ≠ S := by
      intro hEq; subst hEq
      obtain ⟨i, _, hpre⟩ := occ_pos_iff.mp hvOcc
      have h := hpre.length_le; rw [List.length_cons, List.length_drop] at h; omega
    unfold lowestWeinerAncestor
    refine find?_eq_some_of_min hpw
      (decide_eq_true ⟨hvNode, weinerLink_isSome_iff.mpr ⟨hvNode, hvOcc⟩⟩)
      (mem_rev_take_iff.mpr ⟨hvPre, hvNe⟩) ?_
    intro x hxMem hxDec hlt
    obtain ⟨hxNode, hxDef⟩ := of_decide_eq_true hxDec
    obtain ⟨hxPre, _⟩ := mem_rev_take_iff.mp hxMem
    have hle := (hvMax x hxPre (weinerLink_isSome_iff.mp hxDef).2).length_le
    omega

/-- Any `lowestWeinerAncestor S a = some v` is an internal branching node of `STree(S)`. -/
theorem isInternalBranchingNode_of_lowestWeinerAncestor {sentinel : α} {S v : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hv : lowestWeinerAncestor S a = some v) : IsInternalBranchingNode S v := by
  obtain ⟨hvPre, hvOcc, hvMax⟩ := (lowestWeinerAncestor_eq_some_iff hS ha).mp hv
  exact isInternalBranchingNode_of_max_weiner_prefix hS ha hvPre hvOcc
    (fun w hwPre hwOcc => (hvMax w hwPre hwOcc).length_le)

/-- Exact characterization of `lowestHardWeinerAncestor S a = some z`: `z` is the longest proper
prefix of `S` such that `a :: z` is an explicit node of `STree(S)`. -/
theorem lowestHardWeinerAncestor_eq_some_iff {S z : List α} {a : α} :
    lowestHardWeinerAncestor S a = some z ↔
      z <+: S ∧ z ≠ S ∧ IsSuffixTreeNode S (a :: z) ∧
        ∀ w, w <+: S → w ≠ S → IsSuffixTreeNode S (a :: w) → w <+: z := by
  have hpw := pairwise_rev_take S
  constructor
  · intro hfind
    unfold lowestHardWeinerAncestor at hfind
    obtain ⟨hzDec, hzMem, hmin⟩ := find?_eq_some_of_pw hpw hfind
    have haz : IsSuffixTreeNode S (a :: z) := of_decide_eq_true hzDec
    obtain ⟨hzPre, hzNe⟩ := mem_rev_take_iff.mp hzMem
    refine ⟨hzPre, hzNe, haz, fun w hwPre hwNe haw => ?_⟩
    have hwMem : w ∈ (List.range S.length).reverse.map fun l => S.take l :=
      mem_rev_take_iff.mpr ⟨hwPre, hwNe⟩
    have hwTrue : decide (IsSuffixTreeNode S (a :: w)) = true := decide_eq_true haw
    have hle : w.length ≤ z.length := by
      rcases hmin w hwMem hwTrue with rfl | hlt
      · exact le_rfl
      · exact Nat.le_of_lt hlt
    exact prefix_of_prefix_le hwPre hzPre hle
  · rintro ⟨hzPre, hzNe, haz, hmax⟩
    unfold lowestHardWeinerAncestor
    refine find?_eq_some_of_min hpw
      (decide_eq_true haz)
      (mem_rev_take_iff.mpr ⟨hzPre, hzNe⟩) ?_
    intro x hxMem hxDec hlt
    have hax : IsSuffixTreeNode S (a :: x) := of_decide_eq_true hxDec
    obtain ⟨hxPre, hxNe⟩ := mem_rev_take_iff.mp hxMem
    have hle := (hmax x hxPre hxNe hax).length_le
    omega

/-- `lowestHardWeinerAncestor S a = none` iff no proper prefix `w` of `S` has `a :: w` as a
node of `STree(S)`. -/
theorem lowestHardWeinerAncestor_eq_none_iff {S : List α} {a : α} :
    lowestHardWeinerAncestor S a = none ↔
      ∀ w, w <+: S → w ≠ S → ¬ IsSuffixTreeNode S (a :: w) := by
  unfold lowestHardWeinerAncestor
  rw [List.find?_eq_none]
  constructor
  · intro h w hwPre hwNe haw
    have hno := h w (mem_rev_take_iff.mpr ⟨hwPre, hwNe⟩)
    rw [decide_eq_true haw] at hno
    simp at hno
  · intro h w hwMem
    obtain ⟨hwPre, hwNe⟩ := mem_rev_take_iff.mp hwMem
    simp only [decide_eq_true_eq]
    exact h w hwPre hwNe

/-- In the soft Weiner link case `W_link_a(v) = ax` (`ax ≠ a :: v`), the parent of `ax` in
`STree(S)` is `a :: z` when `lowestHardWeinerAncestor S a = some z`, and `[]` when it is `none`. -/
theorem parentNode_of_soft_weinerLink {sentinel : α} {S v ax : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hv : lowestWeinerAncestor S a = some v) (hsoft : IsSoftWeinerLink S a v ax) :
    parentNode S ax = some (match lowestHardWeinerAncestor S a with
      | some z => a :: z
      | none => []) := by
  obtain ⟨hvPre, _, hvMax⟩ := (lowestWeinerAncestor_eq_some_iff hS ha).mp hv
  obtain ⟨hwlink, hne_av⟩ := isSoftWeinerLink_iff.mp hsoft
  obtain ⟨_, haxNode, hav_ax, hax_min⟩ := weinerLink_eq_some_iff.mp hwlink
  have hax_ne : ax ≠ [] := fun h => List.cons_ne_nil a v (List.prefix_nil.mp (h ▸ hav_ax))
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (parentNode_isSome_of_ne_nil (S := S) hax_ne)
  obtain ⟨hpNode, hp_ax, hp_ne, hp_max⟩ := parentNode_eq_some_iff.mp hp
  -- `p` must be a proper prefix of `a :: v` (since `a :: v` is not a node and `ax` is minimal)
  have hp_lt : p.length < (a :: v).length := by
    by_contra hge
    have hav_p : a :: v <+: p := prefix_of_prefix_le hav_ax hp_ax (by omega)
    have hax_p : ax <+: p := hax_min p hpNode hav_p
    exact hp_ne (hp_ax.eq_of_length (Nat.le_antisymm hp_ax.length_le hax_p.length_le))
  have hp_av : p <+: a :: v := prefix_of_prefix_le hp_ax hav_ax (Nat.le_of_lt hp_lt)
  rw [hp]
  congr 1
  cases hz : lowestHardWeinerAncestor S a with
  | none =>
    have hnone := lowestHardWeinerAncestor_eq_none_iff.mp hz
    by_cases hp0 : p = []
    · exact hp0
    · exfalso
      obtain ⟨c, z, rfl⟩ := List.exists_cons_of_ne_nil hp0
      have hca : c = a := (List.cons_prefix_cons.mp hp_av).1
      subst c
      have hzv : z <+: v := (List.cons_prefix_cons.mp hp_av).2
      have hzPre : z <+: S := hzv.trans hvPre
      have hzNe : z ≠ S := by
        intro hEq; subst hEq
        have h1 := hvPre.length_le
        have h2 := hzv.length_le
        have hlt := hp_lt
        simp only [List.length_cons] at hlt
        omega
      exact hnone z hzPre hzNe hpNode
  | some z =>
    obtain ⟨hzPre, hzNe, hazNode, hzMax⟩ := lowestHardWeinerAncestor_eq_some_iff.mp hz
    have hz_v : z <+: v := hvMax z hzPre
      (occ_pos_of_isInfix (List.cons_ne_nil a z) (isInfix_of_isSuffixTreeNode hazNode))
    have haz_av : a :: z <+: a :: v := List.cons_prefix_cons.mpr ⟨rfl, hz_v⟩
    have haz_ax : a :: z <+: ax := haz_av.trans hav_ax
    have haz_ne_ax : a :: z ≠ ax := by
      intro hEq; subst hEq
      have := hav_ax.length_le
      have := haz_av.length_le
      exact hne_av (haz_av.eq_of_length (Nat.le_antisymm ‹_› ‹_›))
    have haz_le_p : (a :: z).length ≤ p.length := by
      by_contra hgt
      have hp_az : p <+: a :: z := prefix_of_prefix_le hp_ax haz_ax (by omega)
      rcases hp_max (a :: z) hazNode hp_az haz_ax with hEq | hEq
      · have := congrArg List.length hEq; omega
      · exact haz_ne_ax hEq
    have hp_ne_nil : p ≠ [] := by intro h0; subst h0; simp at haz_le_p
    obtain ⟨c, p', rfl⟩ := List.exists_cons_of_ne_nil hp_ne_nil
    have hca : c = a := (List.cons_prefix_cons.mp hp_av).1
    subst c
    have hp'v : p' <+: v := (List.cons_prefix_cons.mp hp_av).2
    have hp'S : p' <+: S := hp'v.trans hvPre
    have hp'Ne : p' ≠ S := by
      intro hEq; subst hEq
      have h1 := hvPre.length_le; have h2 := hp'v.length_le
      simp only [List.length_cons] at hp_lt; omega
    have hp'_le_z : p'.length ≤ z.length := (hzMax p' hp'S hp'Ne hpNode).length_le
    simp only [List.length_cons] at haz_le_p
    have hlenEq : (a :: p').length = (a :: z).length := by simp; omega
    exact (prefix_of_prefix_le hp_ax haz_ax (le_of_eq hlenEq)).eq_of_length hlenEq

/-! ### Exact node-set transition `STree(S) → STree(aS)` -/

/-- Exact characterization of the explicit nodes of `STree(aS)` after prepending `a ≠ sentinel`
(`main.tex:584-634`): the only possible new nodes are the new leaf `a :: S` and (when
`lowestWeinerAncestor S a = some v` has a soft Weiner link) the new internal node `a :: v`. -/
theorem isSuffixTreeNode_cons_iff {sentinel : α} {S w : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel) :
    IsSuffixTreeNode (a :: S) w ↔
      IsSuffixTreeNode S w ∨ w = a :: S ∨
        ∃ v, lowestWeinerAncestor S a = some v ∧ w = a :: v := by
  have hS' : EndsWithUniqueSentinel sentinel (a :: S) := hS.cons ha
  constructor
  · intro hw
    rcases isSuffixTreeNode_iff.mp hw with rfl | hint | hleaf
    · exact Or.inl (isSuffixTreeNode_nil S)
    · -- `w` is an internal branching node of `STree(a :: S)`
      by_cases hwOld : IsInternalBranchingNode S w
      · exact Or.inl (isSuffixTreeNode_iff.mpr (Or.inr (Or.inl hwOld)))
      · -- `rightExt (a :: S) w` strictly grew, so `w ++ [b] <+: a :: S` for some new `b`
        have hcard2 : 2 ≤ (rightExt (a :: S) w).card := isInternalBranchingNode_iff.mp hint
        have hlt2 : (rightExt S w).card < 2 := by
          rw [isInternalBranchingNode_iff] at hwOld; omega
        -- Every `b ∈ rightExt (a :: S) w \ rightExt S w` satisfies `w ++ [b] <+: a :: S`
        have hex_new : ∃ b ∈ rightExt (a :: S) w, b ∉ rightExt S w := by
          by_contra hno
          push Not at hno
          have hsub : rightExt (a :: S) w ⊆ rightExt S w := hno
          have := Finset.card_le_card hsub; omega
        obtain ⟨b₁, hb₁, hb₁not⟩ := hex_new
        have hocc_b₁ : 0 < occ (a :: S) (w ++ [b₁]) := mem_rightExt_iff.mp hb₁
        have hocc_b₁_S : occ S (w ++ [b₁]) = 0 := by
          by_contra hne; exact hb₁not (mem_rightExt_iff.mpr (by omega))
        have hwb₁_pre : w ++ [b₁] <+: a :: S := by
          rw [occ_cons] at hocc_b₁
          split_ifs at hocc_b₁ with hpre
          · exact hpre
          · omega
        -- Also there exists another `b₂ ∈ rightExt (a :: S) w` with `b₂ ≠ b₁`
        obtain ⟨b₂, hb₂, hb₂ne⟩ :=
          Finset.exists_mem_ne (by omega : 1 < (rightExt (a :: S) w).card) b₁
        have hwb₂_not_pre : ¬ (w ++ [b₂] <+: a :: S) := by
          intro hpre2
          obtain ⟨t₁, ht₁⟩ := hwb₁_pre
          obtain ⟨t₂, ht₂⟩ := hpre2
          have h := ht₁.trans ht₂.symm
          simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
            List.cons.injEq] at h
          exact hb₂ne h.1.symm
        have hocc_b₂_S : 0 < occ S (w ++ [b₂]) := by
          have h := mem_rightExt_iff.mp hb₂
          rw [occ_cons] at h; simp only [hwb₂_not_pre, ↓reduceIte] at h; omega
        have hw_pre : w <+: a :: S := (List.prefix_append w [b₁]).trans hwb₁_pre
        by_cases hw0 : w = []
        · subst hw0; exact Or.inl (isSuffixTreeNode_nil S)
        · obtain ⟨c, v, rfl⟩ := List.exists_cons_of_ne_nil hw0
          have hca : c = a := (List.cons_prefix_cons.mp hw_pre).1
          subst c
          have hvPre : v <+: S := (List.cons_prefix_cons.mp hw_pre).2
          have hocc_av : 0 < occ S (a :: v) :=
            (occ_le_of_prefix (S := S) (List.prefix_append (a :: v) [b₂])).trans' hocc_b₂_S
          right; right
          refine ⟨v, (lowestWeinerAncestor_eq_some_iff hS ha).mpr ⟨hvPre, hocc_av, ?_⟩, rfl⟩
          intro u huPre huOcc
          by_contra hnot
          have hlt : v.length < u.length := by
            by_contra hge
            exact hnot (prefix_of_prefix_le huPre hvPre (by omega))
          have hvb₁_S : v ++ [b₁] <+: S := (List.cons_prefix_cons.mp hwb₁_pre).2
          have hvb₁_u : v ++ [b₁] <+: u :=
            prefix_of_prefix_le hvb₁_S huPre
              (by simp only [List.length_append, List.length_singleton]; omega)
          have havb₁_au : a :: v ++ [b₁] <+: a :: u :=
            List.cons_prefix_cons.mpr ⟨rfl, hvb₁_u⟩
          have := occ_le_of_prefix (S := S) havb₁_au
          omega
    · -- `w` is a leaf of `STree(a :: S)`
      obtain ⟨hsuf, hne⟩ := isLeafNode_iff.mp hleaf
      rw [List.suffix_cons_iff] at hsuf
      rcases hsuf with rfl | hsufS
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (isSuffixTreeNode_iff.mpr (Or.inr (Or.inr (isLeafNode_iff.mpr ⟨hsufS, hne⟩))))
  · rintro (hwS | rfl | ⟨v, hv, rfl⟩)
    · rcases isSuffixTreeNode_iff.mp hwS with rfl | hint | hleaf
      · exact isSuffixTreeNode_nil (a :: S)
      · rw [isSuffixTreeNode_iff]; right; left; rw [isInternalBranchingNode_iff]
        refine (isInternalBranchingNode_iff.mp hint).trans (Finset.card_le_card fun b hb => ?_)
        rw [mem_rightExt_iff] at hb ⊢
        exact hb.trans (occ_le_occ_cons a S _)
      · rw [isSuffixTreeNode_iff]; right; right; rw [isLeafNode_iff]
        obtain ⟨hsuf, hne⟩ := isLeafNode_iff.mp hleaf
        exact ⟨hsuf.trans (List.suffix_cons a S), hne⟩
    · rw [isSuffixTreeNode_iff]; right; right; rw [isLeafNode_iff]
      exact ⟨List.suffix_rfl, List.cons_ne_nil a S⟩
    · -- `a :: v` has at least two right-extensions in `a :: S` (one from `a :: S`, one from `S`)
      obtain ⟨hvPre, hocc_av, hvMax⟩ := (lowestWeinerAncestor_eq_some_iff hS ha).mp hv
      have hvNe : v ≠ S := by
        intro hEq; subst hEq
        obtain ⟨i, _, hpre⟩ := occ_pos_iff.mp hocc_av
        have h := hpre.length_le; rw [List.length_cons, List.length_drop] at h; omega
      obtain ⟨t, ht⟩ := hvPre
      have htne : t ≠ [] := by intro h0; subst h0; rw [List.append_nil] at ht; exact hvNe ht
      obtain ⟨b₁, t', rfl⟩ := List.exists_cons_of_ne_nil htne
      have hvb₁ : v ++ [b₁] <+: S :=
        ⟨t', by rw [List.append_assoc, List.singleton_append]; exact ht⟩
      have hmb₁ : b₁ ∈ rightExt (a :: S) (a :: v) := by
        rw [mem_rightExt_iff]
        have hpre : a :: v ++ [b₁] <+: a :: S := List.cons_prefix_cons.mpr ⟨rfl, hvb₁⟩
        exact occ_pos_of_isInfix (by simp) hpre.isInfix
      obtain ⟨i, hi, r, hr⟩ := occ_pos_iff.mp hocc_av
      have hrne : r ≠ [] := by
        intro h0; subst h0; rw [List.append_nil] at hr
        have hav_suf : a :: v <:+ S := hr ▸ List.drop_suffix i S
        obtain ⟨T, hST, _⟩ := endsWithUniqueSentinel_iff.mp hS
        have hlast : (a :: v).getLast (List.cons_ne_nil a v) = sentinel := by
          obtain ⟨p, hp⟩ := hav_suf
          have h1 := congrArg (fun l => l.getLast?) (hp.trans hST)
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a v),
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil sentinel []),
            List.getLast?_eq_some_getLast (List.cons_ne_nil a v), List.getLast?_singleton] at h1
          exact Option.some.inj h1
        by_cases hv0 : v = []
        · subst hv0; simp only [List.getLast_singleton] at hlast; exact ha hlast
        · have hvsuf : v <:+ S := (List.suffix_cons a v).trans hav_suf
          have hv1 := hS.occ_eq_one_of_suffix hvsuf hv0
          obtain ⟨p, hp⟩ := hvsuf
          have hplen : p.length < S.length := by
            have h := congrArg List.length hp
            have := List.length_pos_of_ne_nil hv0
            rw [List.length_append] at h; omega
          have hp0 : 0 = p.length :=
            eq_of_occ_eq_one hv1 hS.length_pos
              (by rw [List.drop_zero]; exact ⟨b₁ :: t', ht⟩) hplen
              ⟨[], by rw [List.append_nil, ← hp, List.drop_left]⟩
          have hpnil : p = [] := List.eq_nil_of_length_eq_zero hp0.symm
          subst hpnil; rw [List.nil_append] at hp; exact hvNe hp
      obtain ⟨b₂, r', rfl⟩ := List.exists_cons_of_ne_nil hrne
      have havb₂ : a :: v ++ [b₂] <+: S.drop i :=
        ⟨r', by simp only [List.cons_append, List.append_assoc]; exact hr⟩
      have hocc_avb₂ : 0 < occ S (a :: (v ++ [b₂])) := occ_pos_iff.mpr ⟨i, hi, havb₂⟩
      have hne : b₂ ≠ b₁ := by
        intro hEq; subst hEq
        have hle := (hvMax (v ++ [b₂]) hvb₁ hocc_avb₂).length_le
        simp only [List.length_append, List.length_singleton] at hle
        omega
      have hmb₂ : b₂ ∈ rightExt (a :: S) (a :: v) := by
        rw [mem_rightExt_iff]
        exact hocc_avb₂.trans_le (occ_le_occ_cons a S _)
      rw [isSuffixTreeNode_iff]; right; left; rw [isInternalBranchingNode_iff]
      have hsub : ({b₂, b₁} : Finset α) ⊆ rightExt (a :: S) (a :: v) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [← Finset.card_pair hne]
      exact Finset.card_le_card hsub

/-! ### Exact Weiner-link transition `STree(S) → STree(aS)` -/

/-- For any character `c ≠ a`, Weiner links labeled `c` on existing nodes are completely
unchanged when prepending `a`. -/
theorem weinerLink_cons_of_ne {sentinel : α} {S w : List α} {a c : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hw : IsSuffixTreeNode S w) (hca : c ≠ a) :
    weinerLink (a :: S) c w = weinerLink S c w := by
  have hw' : IsSuffixTreeNode (a :: S) w :=
    (isSuffixTreeNode_cons_iff hS ha).mpr (Or.inl hw)
  cases h : weinerLink S c w with
  | none =>
    by_contra hne
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
    have hocc : 0 < occ (a :: S) (c :: w) := (weinerLink_isSome_iff.mp (by rw [hy]; rfl)).2
    have hnot_pre : ¬ (c :: w <+: a :: S) := fun hpre => hca (List.cons_prefix_cons.mp hpre).1
    rw [occ_cons] at hocc; simp only [hnot_pre, ↓reduceIte, Nat.add_zero] at hocc
    have hdef := weinerLink_isSome_iff.mpr ⟨hw, hocc⟩
    rw [h] at hdef; simp at hdef
  | some y =>
    obtain ⟨_, hyNode, hpre, hmin⟩ := weinerLink_eq_some_iff.mp h
    rw [weinerLink_eq_some_iff]
    refine ⟨hw', (isSuffixTreeNode_cons_iff hS ha).mpr (Or.inl hyNode), hpre,
      fun x hxNode hcx => ?_⟩
    rcases (isSuffixTreeNode_cons_iff hS ha).mp hxNode with hxS | rfl | ⟨v, _, rfl⟩
    · exact hmin x hxS hcx
    · exact absurd (List.cons_prefix_cons.mp hcx).1 hca
    · exact absurd (List.cons_prefix_cons.mp hcx).1 hca

/-- For any existing node `w` that is NOT a prefix of `S`, `W_link_a(w)` is completely unchanged
when prepending `a`. -/
theorem weinerLink_cons_of_not_prefix {sentinel : α} {S w : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hw : IsSuffixTreeNode S w) (hnot : ¬ w <+: S) :
    weinerLink (a :: S) a w = weinerLink S a w := by
  have hw' : IsSuffixTreeNode (a :: S) w :=
    (isSuffixTreeNode_cons_iff hS ha).mpr (Or.inl hw)
  have hnot_aw : ¬ (a :: w <+: a :: S) := fun h => hnot (List.cons_prefix_cons.mp h).2
  cases h : weinerLink S a w with
  | none =>
    by_contra hne
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
    have hocc : 0 < occ (a :: S) (a :: w) := (weinerLink_isSome_iff.mp (by rw [hy]; rfl)).2
    rw [occ_cons] at hocc; simp only [hnot_aw, ↓reduceIte, Nat.add_zero] at hocc
    have hdef := weinerLink_isSome_iff.mpr ⟨hw, hocc⟩
    rw [h] at hdef; simp at hdef
  | some y =>
    obtain ⟨_, hyNode, hpre, hmin⟩ := weinerLink_eq_some_iff.mp h
    rw [weinerLink_eq_some_iff]
    refine ⟨hw', (isSuffixTreeNode_cons_iff hS ha).mpr (Or.inl hyNode), hpre,
      fun x hxNode hax => ?_⟩
    rcases (isSuffixTreeNode_cons_iff hS ha).mp hxNode with hxS | rfl | ⟨v, hv, rfl⟩
    · exact hmin x hxS hax
    · exact absurd hax hnot_aw
    · have hwv : w <+: v := (List.cons_prefix_cons.mp hax).2
      have hvS : v <+: S := ((lowestWeinerAncestor_eq_some_iff hS ha).mp hv).1
      exact absurd (hwv.trans hvS) hnot

/-- Every existing prefix node `w` of `S` strictly below `v` (i.e. with `weinerLink S a w = none`)
receives a new Weiner link `W_link_a(w) = a :: S` in `STree(a :: S)` (`main.tex:631-634`). -/
theorem weinerLink_cons_of_none {sentinel : α} {S w : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hw : IsSuffixTreeNode S w) (hwPre : w <+: S) (hnone : weinerLink S a w = none) :
    weinerLink (a :: S) a w = some (a :: S) := by
  have hw' : IsSuffixTreeNode (a :: S) w := (isSuffixTreeNode_cons_iff hS ha).mpr (Or.inl hw)
  have haS' : IsSuffixTreeNode (a :: S) (a :: S) :=
    (isSuffixTreeNode_cons_iff hS ha).mpr (Or.inr (Or.inl rfl))
  have hocc0 : occ S (a :: w) = 0 := by
    by_contra hpos
    have hdef := (weinerLink_isSome_iff (S := S) (a := a) (v := w)).mpr ⟨hw, by omega⟩
    rw [hnone] at hdef; simp at hdef
  rw [weinerLink_eq_some_iff]
  refine ⟨hw', haS', List.cons_prefix_cons.mpr ⟨rfl, hwPre⟩, fun x hxNode hawx => ?_⟩
  rcases (isSuffixTreeNode_cons_iff hS ha).mp hxNode with hxS | rfl | ⟨v, hv, rfl⟩
  · exfalso
    have hpos : 0 < occ S (a :: w) :=
      occ_pos_of_isInfix (List.cons_ne_nil a w)
        (hawx.isInfix.trans (isInfix_of_isSuffixTreeNode hxS))
    omega
  · exact List.prefix_rfl
  · exfalso
    have hvOcc := ((lowestWeinerAncestor_eq_some_iff hS ha).mp hv).2.1
    have hle := occ_le_of_prefix (S := S) hawx
    omega

/-- In the soft Weiner link case `W_link_a(v) = ax`, every prefix node `w` of `S` between `v`
(inclusive) and `z` (exclusive) — i.e., `w <+: v` and strictly below `lowestHardWeinerAncestor` —
has its Weiner link redirected to `a :: v` in `STree(a :: S)` (`main.tex:616-619`). -/
theorem weinerLink_cons_redirect {sentinel : α} {S v w : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hv : lowestWeinerAncestor S a = some v) (hw : IsSuffixTreeNode S w)
    (hwv : w <+: v)
    (hbelowZ : ∀ z, lowestHardWeinerAncestor S a = some z → z.length < w.length) :
    weinerLink (a :: S) a w = some (a :: v) := by
  have hw' : IsSuffixTreeNode (a :: S) w := (isSuffixTreeNode_cons_iff hS ha).mpr (Or.inl hw)
  have hav' : IsSuffixTreeNode (a :: S) (a :: v) :=
    (isSuffixTreeNode_cons_iff hS ha).mpr (Or.inr (Or.inr ⟨v, hv, rfl⟩))
  obtain ⟨hvPre, hvOcc, _⟩ := (lowestWeinerAncestor_eq_some_iff hS ha).mp hv
  rw [weinerLink_eq_some_iff]
  refine ⟨hw', hav', List.cons_prefix_cons.mpr ⟨rfl, hwv⟩, fun x hxNode hawx => ?_⟩
  rcases (isSuffixTreeNode_cons_iff hS ha).mp hxNode with hxS | rfl | ⟨v', hv', rfl⟩
  · obtain ⟨ax, hax⟩ := Option.isSome_iff_exists.mp
      ((locus_isSome_iff_occ_pos (List.cons_ne_nil a v)).mpr hvOcc)
    obtain ⟨haxNode, hav_ax, _⟩ := locus_eq_some_iff.mp hax
    have hax_lcp := isSuffixTreeNode_take_lcpLen haxNode hxS
    set y := ax.take (List.lcpLen ax x)
    have haw_ax : a :: w <+: ax := (List.cons_prefix_cons.mpr ⟨rfl, hwv⟩).trans hav_ax
    have hle_lcp : (a :: w).length ≤ List.lcpLen ax x := by
      rw [List.le_lcpLen_iff]
      exact ⟨haw_ax.length_le, hawx.length_le,
        (List.prefix_iff_eq_take.mp haw_ax).symm.trans (List.prefix_iff_eq_take.mp hawx)⟩
    have haw_y : a :: w <+: y :=
      prefix_of_prefix_le haw_ax (List.take_prefix _ ax) (by
        rw [List.length_take, Nat.min_eq_left (List.lcpLen_le_length_left ax x)]; exact hle_lcp)
    have hav_y : a :: v <+: y := by
      by_contra hnot
      have hylt : y.length < (a :: v).length := by
        by_contra hge
        exact hnot (prefix_of_prefix_le hav_ax (List.take_prefix _ ax) (by omega))
      have hy_av : y <+: a :: v :=
        prefix_of_prefix_le (List.take_prefix _ ax) hav_ax (Nat.le_of_lt hylt)
      have hy_ne_nil : y ≠ [] := fun h0 => List.cons_ne_nil a w (List.prefix_nil.mp (h0 ▸ haw_y))
      obtain ⟨c, u, huEq⟩ := List.exists_cons_of_ne_nil hy_ne_nil
      rw [huEq] at hy_av haw_y hax_lcp
      have hca : c = a := (List.cons_prefix_cons.mp hy_av).1
      subst c
      have huv : u <+: v := (List.cons_prefix_cons.mp hy_av).2
      have hwu : w <+: u := (List.cons_prefix_cons.mp haw_y).2
      have huS : u <+: S := huv.trans hvPre
      have huNe : u ≠ S := by
        intro hEq; subst hEq
        have h1 := hvPre.length_le; have h2 := huv.length_le
        have := congrArg List.length huEq; simp only [List.length_cons] at hylt this; omega
      cases hz : lowestHardWeinerAncestor S a with
      | none => exact lowestHardWeinerAncestor_eq_none_iff.mp hz u huS huNe hax_lcp
      | some z =>
        have huz : u <+: z := (lowestHardWeinerAncestor_eq_some_iff.mp hz).2.2.2 u huS huNe hax_lcp
        have h1 := hwu.length_le; have h2 := huz.length_le; have h3 := hbelowZ z hz
        omega
    have hy_x : y <+: x := by
      have htake : ax.take (List.lcpLen ax x) = x.take (List.lcpLen ax x) :=
        (List.le_lcpLen_iff.mp (le_refl _)).2.2
      simp only [y, htake]
      exact List.take_prefix _ x
    exact hav_y.trans hy_x
  · exact List.cons_prefix_cons.mpr ⟨rfl, hvPre⟩
  · have : v' = v := Option.some.inj (hv'.symm.trans hv)
    subst this; exact List.prefix_rfl

/-- In the soft Weiner link case `W_link_a(v) = ax`, the copied Weiner links of the newly created
internal node `a :: v` in `STree(a :: S)` coincide with the post-update Weiner links of `ax`
(`main.tex:620-623`), and every such Weiner link is soft. -/
theorem weinerLink_cons_new_internal {sentinel : α} {S v ax : List α} {a d : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hv : lowestWeinerAncestor S a = some v) (hsoft : IsSoftWeinerLink S a v ax) :
    weinerLink (a :: S) d (a :: v) = weinerLink (a :: S) d ax := by
  obtain ⟨hwlink, hne_av⟩ := isSoftWeinerLink_iff.mp hsoft
  obtain ⟨hvNode, haxNode, hav_ax, hax_min⟩ := weinerLink_eq_some_iff.mp hwlink
  have hloc_av : locus S (a :: v) = some ax := locus_eq_some_iff.mpr ⟨haxNode, hav_ax, hax_min⟩
  have hav' : IsSuffixTreeNode (a :: S) (a :: v) :=
    (isSuffixTreeNode_cons_iff hS ha).mpr (Or.inr (Or.inr ⟨v, hv, rfl⟩))
  have hax' : IsSuffixTreeNode (a :: S) ax := (isSuffixTreeNode_cons_iff hS ha).mpr (Or.inl haxNode)
  -- Helper: in `S`, every occurrence of `d :: a :: v` extends to `d :: ax`
  have hext_S : ∀ i < S.length, d :: a :: v <+: S.drop i → d :: ax <+: S.drop i := by
    intro i hi hpre
    have hi1 : i + 1 < S.length := by
      have hlen := hpre.length_le
      simp only [List.length_cons, List.length_drop] at hlen; omega
    have hdrop1 : S.drop (i + 1) = (S.drop i).tail := by rw [← List.drop_drop, List.drop_one]
    have hav_drop : a :: v <+: S.drop (i + 1) := by
      obtain ⟨t, ht⟩ := hpre
      refine ⟨t, ?_⟩
      rw [hdrop1, ← ht]; rfl
    have hleaf1 : IsSuffixTreeNode S (S.drop (i + 1)) := by
      rw [isSuffixTreeNode_iff]; right; right; rw [isLeafNode_iff]
      exact ⟨List.drop_suffix (i + 1) S, fun h0 => by
        have := congrArg List.length h0
        simp only [List.length_drop, List.length_nil] at this; omega⟩
    have hax_drop : ax <+: S.drop (i + 1) := hax_min (S.drop (i + 1)) hleaf1 hav_drop
    have hcons : S.drop i = S[i] :: S.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hSi : S[i] = d := by
      obtain ⟨t, ht⟩ := hpre
      rw [hcons, List.cons_append, List.cons.injEq] at ht
      exact ht.1.symm
    rw [hcons, hSi, List.cons_prefix_cons]
    exact ⟨rfl, hax_drop⟩
  -- Helper: in `a :: S`, if `d :: a :: v <+: a :: S` then `d = a` and `ax <+: S`
  have hpre_aS : d :: a :: v <+: a :: S → d :: ax <+: a :: S := by
    intro hpre
    obtain ⟨hda, hav_S⟩ := List.cons_prefix_cons.mp hpre
    subst hda
    have hSleaf : IsSuffixTreeNode S S :=
      isSuffixTreeNode_iff.mpr (Or.inr (Or.inr (isLeafNode_iff.mpr ⟨List.suffix_rfl, hS.ne_nil⟩)))
    exact List.cons_prefix_cons.mpr ⟨rfl, hax_min S hSleaf hav_S⟩
  -- Now compare `weinerLink (a :: S) d (a :: v)` and `weinerLink (a :: S) d ax`
  cases h : weinerLink (a :: S) d ax with
  | none =>
    by_contra hne
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
    have hocc : 0 < occ (a :: S) (d :: a :: v) := (weinerLink_isSome_iff.mp (by rw [hy]; rfl)).2
    have hocc_ax : 0 < occ (a :: S) (d :: ax) := by
      rw [occ_cons] at hocc ⊢
      by_cases hp : d :: a :: v <+: a :: S
      · simp only [hpre_aS hp, ↓reduceIte]; omega
      · simp only [hp, ↓reduceIte, Nat.add_zero] at hocc
        obtain ⟨i, hi, hpre⟩ := occ_pos_iff.mp hocc
        have hposS : 0 < occ S (d :: ax) := occ_pos_iff.mpr ⟨i, hi, hext_S i hi hpre⟩
        omega
    have hdef := weinerLink_isSome_iff.mpr ⟨hax', hocc_ax⟩
    rw [h] at hdef; simp at hdef
  | some y =>
    obtain ⟨_, hyNode, hdax_y, hy_min⟩ := weinerLink_eq_some_iff.mp h
    rw [weinerLink_eq_some_iff]
    refine ⟨hav', hyNode, (List.cons_prefix_cons.mpr ⟨rfl, hav_ax⟩).trans hdax_y,
      fun x hxNode hdav_x => ?_⟩
    -- Any node `x` of `STree(a :: S)` with `d :: a :: v <+: x` must also satisfy `d :: ax <+: x`
    have hdax_x : d :: ax <+: x := by
      rcases (isSuffixTreeNode_cons_iff hS ha).mp hxNode with hxS | rfl | ⟨v', hv', rfl⟩
      · have hocc_x : 0 < occ S x :=
          occ_pos_of_isInfix
            (fun h0 => List.cons_ne_nil d (a :: v) (List.prefix_nil.mp (h0 ▸ hdav_x)))
            (isInfix_of_isSuffixTreeNode hxS)
        obtain ⟨i, hi, hx_i⟩ := occ_pos_iff.mp hocc_x
        have hdax_i : d :: ax <+: S.drop i := hext_S i hi (hdav_x.trans hx_i)
        -- If `|x| < |d :: ax|`, then `x = d :: u` with `a :: v <+: u ⊊ ax` and `u` a node of `S`,
        -- contradicting minimality of `ax = locus S (a :: v)`!
        have hlen : (d :: ax).length ≤ x.length := by
          by_contra hlt
          obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil
            (fun h0 => List.cons_ne_nil d (a :: v) (List.prefix_nil.mp (h0 ▸ hdav_x)))
          have hcd : c = d := (List.cons_prefix_cons.mp hdav_x).1.symm
          subst c
          have hav_u : a :: v <+: u := (List.cons_prefix_cons.mp hdav_x).2
          have huNode : IsSuffixTreeNode S u := isSuffixTreeNode_of_cons hxS
          have hax_u : ax <+: u := hax_min u huNode hav_u
          have := hax_u.length_le
          simp only [List.length_cons] at hlt
          omega
        exact prefix_of_prefix_le hdax_i hx_i hlen
      · exact hpre_aS hdav_x
      · exfalso
        have hvEq : v' = v := Option.some.inj (hv'.symm.trans hv)
        subst hvEq
        have := hdav_x.length_le
        simp only [List.length_cons] at this
        omega
    exact hy_min x hxNode hdax_x

/-! ### Amortized tree-depth potential inequality (`lem:Weiner_time`, `main.tex:636-640`) -/

/-- Nodes on the path from leaf `S` up to (and excluding) `lowestWeinerAncestor S a` that
receive new Weiner links labeled `a`. -/
def climbedToV (S : List α) (a : α) : Finset (List α) :=
  (suffixTreeNodes S).filter fun w => w <+: S ∧ (weinerLink S a w).isNone

/-- Membership characterization for `climbedToV S a`. -/
theorem mem_climbedToV_iff {S w : List α} {a : α} :
    w ∈ climbedToV S a ↔ IsSuffixTreeNode S w ∧ w <+: S ∧ weinerLink S a w = none := by
  simp only [climbedToV, Finset.mem_filter, mem_suffixTreeNodes_iff, Option.isNone_iff_eq_none]

/-- Nodes on the path from `lowestWeinerAncestor S a` (inclusive) up to `lowestHardWeinerAncestor`
(exclusive) whose soft Weiner links labeled `a` are redirected. -/
def climbedVtoZ (S : List α) (a : α) : Finset (List α) :=
  (suffixTreeNodes S).filter fun w =>
    w <+: S ∧ (weinerLink S a w).isSome ∧
      (lowestHardWeinerAncestor S a).all (fun z => decide (z.length < w.length))

/-- Membership characterization for `climbedVtoZ S a`. -/
theorem mem_climbedVtoZ_iff {S w : List α} {a : α} :
    w ∈ climbedVtoZ S a ↔
      IsSuffixTreeNode S w ∧ w <+: S ∧ (weinerLink S a w).isSome ∧
        (lowestHardWeinerAncestor S a).all (fun z => decide (z.length < w.length)) := by
  simp only [climbedVtoZ, Finset.mem_filter, mem_suffixTreeNodes_iff]

/-- **Core tree-depth potential inequality for Weiner's algorithm (`lem:Weiner_time`,
`main.tex:636-640`)**: the total number of nodes climbed from leaf `S` to `v` and from `v` to `z`
satisfies `|climbedToV| + |climbedVtoZ| + treeDepth(aS, aS) ≤ treeDepth(S, S) + 3`. -/
theorem climbedNodes_add_treeDepth_le {sentinel : α} {S : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel) :
    (climbedToV S a).card + (climbedVtoZ S a).card + treeDepth (a :: S) (a :: S) ≤
      treeDepth S S + 3 := by
  have hdisj : Disjoint (climbedToV S a) (climbedVtoZ S a) := by
    unfold climbedToV climbedVtoZ
    rw [Finset.disjoint_filter]
    intro w _ h1 h2
    obtain ⟨_, hnone⟩ := h1
    rw [Option.isNone_iff_eq_none] at hnone
    rw [hnone] at h2; simp at h2
  set A_new := (suffixTreeNodes (a :: S)).filter fun x => x <+: a :: S ∧ x ≠ a :: S
  have hdepth_new : treeDepth (a :: S) (a :: S) = A_new.card := treeDepth_eq_card (a :: S) (a :: S)
  cases hz : lowestHardWeinerAncestor S a with
  | none =>
    have hnone := lowestHardWeinerAncestor_eq_none_iff.mp hz
    have hCle : (climbedToV S a ∪ climbedVtoZ S a).card ≤ treeDepth S S + 1 := by
      have hsub : climbedToV S a ∪ climbedVtoZ S a ⊆
          insert S ((suffixTreeNodes S).filter fun u => u <+: S ∧ u ≠ S) := by
        intro w hw
        simp only [climbedToV, climbedVtoZ, Finset.mem_union, Finset.mem_filter,
          mem_suffixTreeNodes_iff] at hw
        rw [Finset.mem_insert, Finset.mem_filter, mem_suffixTreeNodes_iff]
        have ⟨hwNode, hwPre⟩ : IsSuffixTreeNode S w ∧ w <+: S := by
          rcases hw with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact ⟨h1, h2⟩
        by_cases hEq : w = S
        · exact Or.inl hEq
        · exact Or.inr ⟨hwNode, hwPre, hEq⟩
      rw [treeDepth_eq_card]
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hA2 : A_new.card ≤ 2 := by
      cases hv : lowestWeinerAncestor S a with
      | none =>
        have hsub : A_new ⊆ {[]} := by
          intro x hx
          simp only [A_new, Finset.mem_filter, mem_suffixTreeNodes_iff] at hx
          rw [Finset.mem_singleton]
          rcases (isSuffixTreeNode_cons_iff hS ha).mp hx.1 with hxS | hEq | ⟨v, hv', _⟩
          · by_cases hx0 : x = []
            · exact hx0
            · exfalso
              obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil hx0
              have hca : c = a := (List.cons_prefix_cons.mp hx.2.1).1
              subst c
              have huPre : u <+: S := (List.cons_prefix_cons.mp hx.2.1).2
              have huNe : u ≠ S := fun h => hx.2.2 (by rw [h])
              exact hnone u huPre huNe hxS
          · exact absurd hEq hx.2.2
          · rw [hv] at hv'; simp at hv'
        exact (Finset.card_le_card hsub).trans (by simp)
      | some v =>
        have hsub : A_new ⊆ {[], a :: v} := by
          intro x hx
          simp only [A_new, Finset.mem_filter, mem_suffixTreeNodes_iff] at hx
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases (isSuffixTreeNode_cons_iff hS ha).mp hx.1 with hxS | hEq | ⟨v', hv', rfl⟩
          · by_cases hx0 : x = []
            · exact Or.inl hx0
            · exfalso
              obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil hx0
              have hca : c = a := (List.cons_prefix_cons.mp hx.2.1).1
              subst c
              have huPre : u <+: S := (List.cons_prefix_cons.mp hx.2.1).2
              have huNe : u ≠ S := fun h => hx.2.2 (by rw [h])
              exact hnone u huPre huNe hxS
          · exact absurd hEq hx.2.2
          · exact Or.inr (by rw [Option.some.inj (hv'.symm.trans hv)])
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [← Finset.card_union_of_disjoint hdisj, hdepth_new]
    omega
  | some z =>
    obtain ⟨hzPre, hzNe, hazNode, hzMax⟩ := lowestHardWeinerAncestor_eq_some_iff.mp hz
    have hzNode : IsSuffixTreeNode S z := isSuffixTreeNode_of_cons hazNode
    have hgtZ : ∀ w ∈ climbedToV S a ∪ climbedVtoZ S a, w <+: S ∧ z.length < w.length := by
      intro w hw
      simp only [climbedToV, climbedVtoZ, hz, Option.all_some, decide_eq_true_eq,
        Finset.mem_union, Finset.mem_filter, mem_suffixTreeNodes_iff] at hw
      rcases hw with ⟨hwNode, hwPre, hnone⟩ | ⟨_, hwPre, _, hlt⟩
      · refine ⟨hwPre, ?_⟩
        by_contra hle
        have hwz : w <+: z := prefix_of_prefix_le hwPre hzPre (by omega)
        have hocc_aw : 0 < occ S (a :: w) :=
          (occ_le_of_prefix (S := S) (List.cons_prefix_cons.mpr ⟨rfl, hwz⟩)).trans'
            (occ_pos_of_isInfix (List.cons_ne_nil a z) (isInfix_of_isSuffixTreeNode hazNode))
        have hdef := weinerLink_isSome_iff.mpr ⟨hwNode, hocc_aw⟩
        rw [Option.isNone_iff_eq_none] at hnone
        rw [hnone] at hdef; simp at hdef
      · exact ⟨hwPre, hlt⟩
    set C := climbedToV S a ∪ climbedVtoZ S a
    set AncZ := (suffixTreeNodes S).filter fun u => u <+: z ∧ u ≠ z
    set AncS := (suffixTreeNodes S).filter fun u => u <+: S ∧ u ≠ S
    have hdisj_CZ : Disjoint (C.erase S) (insert z AncZ) := by
      rw [Finset.disjoint_left]
      intro w hwC hwZ
      have hwgt := (hgtZ w (Finset.mem_of_mem_erase hwC)).2
      rw [Finset.mem_insert] at hwZ
      rcases hwZ with rfl | hwAnc
      · omega
      · have hle := (Finset.mem_filter.mp hwAnc).2.1.length_le; omega
    have hsub_S : (C.erase S) ∪ insert z AncZ ⊆ AncS := by
      intro w hw
      rw [Finset.mem_union] at hw
      simp only [AncS, Finset.mem_filter, mem_suffixTreeNodes_iff]
      rcases hw with hwC | hwZ
      · have hmemC := Finset.mem_of_mem_erase hwC
        have hwNode : IsSuffixTreeNode S w := by
          simp only [C, climbedToV, climbedVtoZ, Finset.mem_union, Finset.mem_filter,
            mem_suffixTreeNodes_iff] at hmemC
          rcases hmemC with h | h <;> exact h.1
        exact ⟨hwNode, (hgtZ w hmemC).1, (Finset.mem_erase.mp hwC).1⟩
      · rw [Finset.mem_insert] at hwZ
        rcases hwZ with rfl | hwAnc
        · exact ⟨hzNode, hzPre, hzNe⟩
        · simp only [AncZ, Finset.mem_filter, mem_suffixTreeNodes_iff] at hwAnc
          exact ⟨hwAnc.1, hwAnc.2.1.trans hzPre, fun hEq => by
            subst hEq
            have h1 := hwAnc.2.1.length_le; have h2 := hzPre.length_le
            exact hzNe (hzPre.eq_of_length (Nat.le_antisymm h2 h1))⟩
    have hzNotAnc : z ∉ AncZ := by simp [AncZ]
    have hC_bound : C.card + treeDepth S z ≤ treeDepth S S := by
      have hcard_union := Finset.card_le_card hsub_S
      rw [Finset.card_union_of_disjoint hdisj_CZ, Finset.card_insert_of_notMem hzNotAnc]
        at hcard_union
      have hCe : C.card ≤ (C.erase S).card + 1 := by
        by_cases hSmem : S ∈ C
        · have := Finset.card_erase_add_one hSmem; omega
        · rw [Finset.erase_eq_of_notMem hSmem]; omega
      have h1 : treeDepth S z = AncZ.card := treeDepth_eq_card S z
      have h2 : treeDepth S S = AncS.card := treeDepth_eq_card S S
      omega
    set AncAZ := (suffixTreeNodes S).filter fun u => u <+: a :: z ∧ u ≠ a :: z
    have hA_bound : A_new.card ≤ AncAZ.card + 2 := by
      cases hv : lowestWeinerAncestor S a with
      | none =>
        have hsub : A_new ⊆ insert (a :: z) AncAZ := by
          intro x hx
          simp only [A_new, Finset.mem_filter, mem_suffixTreeNodes_iff] at hx
          rw [Finset.mem_insert, Finset.mem_filter, mem_suffixTreeNodes_iff]
          rcases (isSuffixTreeNode_cons_iff hS ha).mp hx.1 with hxS | hEq | ⟨v, hv', _⟩
          · by_cases hxEq : x = a :: z
            · exact Or.inl hxEq
            · right; refine ⟨hxS, ?_, hxEq⟩
              by_cases hx0 : x = []
              · subst hx0; exact List.nil_prefix
              · obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil hx0
                have hca : c = a := (List.cons_prefix_cons.mp hx.2.1).1
                subst c
                have huPre : u <+: S := (List.cons_prefix_cons.mp hx.2.1).2
                have huNe : u ≠ S := fun h => hx.2.2 (by rw [h])
                exact List.cons_prefix_cons.mpr ⟨rfl, hzMax u huPre huNe hxS⟩
          · exact absurd hEq hx.2.2
          · rw [hv] at hv'; simp at hv'
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        omega
      | some v =>
        have hsub : A_new ⊆ insert (a :: v) (insert (a :: z) AncAZ) := by
          intro x hx
          simp only [A_new, Finset.mem_filter, mem_suffixTreeNodes_iff] at hx
          rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_filter, mem_suffixTreeNodes_iff]
          rcases (isSuffixTreeNode_cons_iff hS ha).mp hx.1 with hxS | hEq | ⟨v', hv', rfl⟩
          · by_cases hxEq : x = a :: z
            · exact Or.inr (Or.inl hxEq)
            · right; right; refine ⟨hxS, ?_, hxEq⟩
              by_cases hx0 : x = []
              · subst hx0; exact List.nil_prefix
              · obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil hx0
                have hca : c = a := (List.cons_prefix_cons.mp hx.2.1).1
                subst c
                have huPre : u <+: S := (List.cons_prefix_cons.mp hx.2.1).2
                have huNe : u ≠ S := fun h => hx.2.2 (by rw [h])
                exact List.cons_prefix_cons.mpr ⟨rfl, hzMax u huPre huNe hxS⟩
          · exact absurd hEq hx.2.2
          · exact Or.inl (by rw [Option.some.inj (hv'.symm.trans hv)])
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have h2 := Finset.card_insert_le (a :: z) AncAZ
        omega
    have hcons_depth := treeDepth_cons_le_succ S a z
    have hAncAZ_eq : treeDepth S (a :: z) = AncAZ.card := treeDepth_eq_card S (a :: z)
    rw [← Finset.card_union_of_disjoint hdisj, hdepth_new]
    change C.card + A_new.card ≤ treeDepth S S + 3
    omega

end Papers.arxiv_2410_06837
