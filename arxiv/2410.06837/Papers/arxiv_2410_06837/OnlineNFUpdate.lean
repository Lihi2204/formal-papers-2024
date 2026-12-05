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

public import Papers.arxiv_2410_06837.WeinerStructure

import Mathlib.Tactic.Linarith

/-!
# Online Net-Frequency Transition Lemmas (Section 4)

This module formalizes Section 4 of Shunsuke Inenaga, *"Faster and Simpler Online Computation of
String Net Frequency"* (`arXiv:2410.06837`): the exact transition of net occurrence pairs `Φ_S(w)`
and net frequencies `φ_S(w)` when prepending a character `a ≠ sentinel` to a sentinel-terminated
string `S`.

## Main definitions

* `typeICond`: Type (i) condition — `w` is the parent `u` of leaf `S` in `STree(S)` with
  `W_link_a(u)` undefined (`u ≠ v`).
* `typeIICond`: Type (ii) condition — `w = a :: v` where `v = lowestWeinerAncestor S a` has a
  soft Weiner link to a leaf `ax` in `STree(S)`.
* `typeIII1Cond`: Type (iii)-1 condition — `w = v = lowestWeinerAncestor S a` has a soft Weiner
  link to a leaf `ax` whose suffix link `x = ax.tail` is a child of `v`.
* `typeIII2Cond`: Type (iii)-2 condition — `w = parentNode S ax` (i.e., `a :: z` when
  `lowestHardWeinerAncestor S a = some z`, or `[]` when `none`) where `W_link_a(v) = ax` is a
  soft Weiner link to a leaf `ax ≠ S` preceded by `d` in `S` with `W_link_d(w) = some (d :: ax)`.

## Main results

* **Lemma 7 (`lem:type_i`, `main.tex:768-779`)**: `type_i_mem_diff`,
  `mem_netOccPairs_cons_diff_iff`.
* **Lemma 8 (`lem:new_node`, `main.tex:852-855`)**: compiling counterexample
  `counterexample_lem_new_node` on `"axbaybay$"` and sharp repair `type_ii_sharp_repair`.
* **Lemma 9 (`lem:type-ii`, `main.tex:898-905`)**: compiling counterexample
  `counterexample_lem_type_ii_eq_text` on `"aa$"` and unified repair `type_ii_mem_diff`,
  `type_ii_mem_diff_of_ne_text`.
* **Type (iii)-1 & (iii)-2 Lemmas (`main.tex:959-966, 1055-1064`)**: compiling counterexample
  `counterexample_type_iii_uniqueness` on `"abdaa$"`, pair disjointness
  `not_type_iii_both_for_pair`, `type_iii_1_iff`, `type_iii_2_iff`.
* **Master exact update identity**: `netFreq_cons_add_eq` and `update_cond_of_netFreq_ne`.
-/

public section

namespace Papers.arxiv_2410_06837

universe u

variable {α : Type u} [DecidableEq α]

/-! ### Helper lemmas for occurrences, prefixes, suffixes, and leaves -/

omit [DecidableEq α] in
private theorem prefix_of_prefix_le' {u v w : List α}
    (hu : u <+: w) (hv : v <+: w) (hle : u.length ≤ v.length) : u <+: v := by
  have hu' := List.prefix_iff_eq_take.mp hu
  have hv' := List.prefix_iff_eq_take.mp hv
  rw [List.prefix_iff_eq_take, hv', List.take_take, Nat.min_eq_left hle]
  exact hu'

/-- Every occurrence of `d :: w` in `a :: S` (for nonempty `w`) shifts to an occurrence of `w`
in `S`, so `occ (a :: S) (d :: w) ≤ occ S w`. -/
theorem occ_cons_cons_le (a d : α) (S w : List α) (hw : w ≠ []) :
    occ (a :: S) (d :: w) ≤ occ S w := by
  rw [occ_eq_card, occ_eq_card]
  refine Finset.card_le_card fun i hi => ?_
  rw [mem_occPositions_iff] at hi ⊢
  obtain ⟨hilt, hpre⟩ := hi
  have hlen := hpre.length_le
  have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw
  simp only [List.length_cons, List.length_drop] at hlen hilt
  refine ⟨by omega, ?_⟩
  obtain ⟨t, ht⟩ := hpre
  refine ⟨t, ?_⟩
  have htail := congrArg List.tail ht
  simp only [List.cons_append, List.tail_cons] at htail
  have hdrop : ((a :: S).drop i).tail = S.drop i := by
    rw [← List.drop_one, List.drop_drop]
    exact List.drop_succ_cons
  rwa [hdrop] at htail

omit [DecidableEq α] in
private theorem eq_char_of_prefix_append_singleton {S w : List α} {b₁ b₂ : α}
    (h₁ : w ++ [b₁] <+: S) (h₂ : w ++ [b₂] <+: S) : b₁ = b₂ := by
  obtain ⟨t₁, ht₁⟩ := h₁
  obtain ⟨t₂, ht₂⟩ := h₂
  have h := ht₁.trans ht₂.symm
  simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
    List.cons.injEq] at h
  exact h.1

omit [DecidableEq α] in
private theorem exists_next_char_of_proper_prefix {u v : List α}
    (hpre : u <+: v) (hne : u ≠ v) : ∃ c, u ++ [c] <+: v := by
  obtain ⟨t, ht⟩ := hpre
  have htne : t ≠ [] := by intro h0; subst h0; rw [List.append_nil] at ht; exact hne ht
  obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil htne
  exact ⟨c, r, by rw [List.append_assoc, List.singleton_append]; exact ht⟩

omit [DecidableEq α] in
private theorem exists_pred_char_of_proper_suffix {u v : List α}
    (hsuf : u <:+ v) (hne : u ≠ v) : ∃ d, d :: u <:+ v := by
  obtain ⟨p, hp⟩ := hsuf
  have hpne : p ≠ [] := by intro h0; subst h0; rw [List.nil_append] at hp; exact hne hp
  rcases List.eq_nil_or_concat p with rfl | ⟨q, d, rfl⟩
  · exact absurd rfl hpne
  · rw [List.concat_eq_append, List.append_assoc, List.singleton_append] at hp
    exact ⟨d, q, hp⟩

omit [DecidableEq α] in
private theorem unique_pred_char_of_suffix {u v : List α} {d₁ d₂ : α}
    (h₁ : d₁ :: u <:+ v) (h₂ : d₂ :: u <:+ v) : d₁ = d₂ := by
  obtain ⟨p₁, hp₁⟩ := h₁
  obtain ⟨p₂, hp₂⟩ := h₂
  have hlen : p₁.length = p₂.length := by
    have h1 := congrArg List.length hp₁
    have h2 := congrArg List.length hp₂
    simp only [List.length_append, List.length_cons] at h1 h2; omega
  have heq := hp₁.trans hp₂.symm
  have hdrop := congrArg (List.drop p₁.length) heq
  rw [List.drop_left, hlen, List.drop_left] at hdrop
  exact (List.cons.inj hdrop).1

private theorem eq_drop_of_isLeafNode {S u l : List α} {i : ℕ}
    (hl : IsLeafNode S l) (h1 : occ S u = 1) (hi : i < S.length)
    (hu_l : u <+: l) (hu_i : u <+: S.drop i) : l = S.drop i := by
  obtain ⟨hsuf, hne⟩ := isLeafNode_iff.mp hl
  obtain ⟨p, hp⟩ := hsuf
  have hplen : p.length < S.length := by
    have h := congrArg List.length hp
    have := List.length_pos_of_ne_nil hne; rw [List.length_append] at h; omega
  have hpi : p.length = i :=
    eq_of_occ_eq_one h1 hplen (by rw [← hp, List.drop_left]; exact hu_l) hi hu_i
  rw [← hpi, ← hp, List.drop_left]

private theorem eq_of_isLeafNode_prefix_occ_one {S u l₁ l₂ : List α}
    (hl₁ : IsLeafNode S l₁) (hl₂ : IsLeafNode S l₂) (h1 : occ S u = 1)
    (h₁ : u <+: l₁) (h₂ : u <+: l₂) : l₁ = l₂ := by
  obtain ⟨hsuf₂, hne₂⟩ := isLeafNode_iff.mp hl₂
  obtain ⟨p₂, hp₂⟩ := hsuf₂
  have hp₂lt : p₂.length < S.length := by
    have h := congrArg List.length hp₂
    have := List.length_pos_of_ne_nil hne₂; rw [List.length_append] at h; omega
  have hEq := eq_drop_of_isLeafNode hl₁ h1 hp₂lt h₁ (by rw [← hp₂, List.drop_left]; exact h₂)
  rw [hEq, ← hp₂, List.drop_left]

omit [DecidableEq α] in
private theorem not_isLeafNode_of_proper_prefix {sentinel : α} {S u : List α}
    (hS : EndsWithUniqueSentinel sentinel S) (huPre : u <+: S) (huNe : u ≠ S) :
    ¬ IsLeafNode S u := by
  classical
  intro hleaf
  obtain ⟨hsuf, hne⟩ := isLeafNode_iff.mp hleaf
  have h1 := hS.occ_eq_one_of_suffix hsuf hne
  have hEq := eq_drop_of_isLeafNode hleaf h1 hS.length_pos List.prefix_rfl
    (by rw [List.drop_zero]; exact huPre)
  rw [List.drop_zero] at hEq
  exact huNe hEq

private theorem occ_eq_one_of_soft_leaf {sentinel : α} {S v ax : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S)
    (hsoft : IsSoftWeinerLink S a v ax) (hleaf : IsLeafNode S ax) :
    occ S (a :: v) = 1 := by
  obtain ⟨hwlink, _⟩ := isSoftWeinerLink_iff.mp hsoft
  obtain ⟨_, haxN, hpre, hmin⟩ := weinerLink_eq_some_iff.mp hwlink
  have hloc : locus S (a :: v) = some ax := locus_eq_some_iff.mpr ⟨haxN, hpre, hmin⟩
  exact (locus_isLeaf_iff_occ_eq_one hS (List.cons_ne_nil a v) hloc).mp hleaf

private theorem locus_eq_leaf_of_occ_one {S u l : List α}
    (hl : IsLeafNode S l) (huNe : u ≠ []) (h1 : occ S u = 1) (hul : u <+: l) :
    locus S u = some l := by
  rw [locus_eq_some_iff]
  refine ⟨isSuffixTreeNode_iff.mpr (Or.inr (Or.inr hl)), hul, fun x hxNode hux => ?_⟩
  have hx1 : occ S x = 1 := by
    have hpos : 0 < occ S x :=
      occ_pos_of_isInfix (fun h0 => huNe (List.prefix_nil.mp (h0 ▸ hux)))
        (isInfix_of_isSuffixTreeNode hxNode)
    have hle := occ_le_of_prefix (S := S) hux
    omega
  rcases isSuffixTreeNode_iff.mp hxNode with rfl | hint | hleaf
  · exact absurd (List.prefix_nil.mp hux) huNe
  · have := (isInternalBranchingNode_iff.mp hint).trans (card_rightExt_le_occ S x); omega
  · rw [eq_of_isLeafNode_prefix_occ_one hl hleaf h1 hul hux]

/-! ### The four online net-frequency update conditions -/

/-- **Type (i) condition (`lem:type_i`, `main.tex:768-779`)**: `w` is the parent of leaf `S` in
`STree(S)` and has no Weiner link labeled `a` (equivalently `u ≠ v`). -/
def typeICond (S : List α) (a : α) (w : List α) : Prop :=
  parentNode S S = some w ∧ weinerLink S a w = none

/-- **Type (ii) condition (`lem:type-ii`, `main.tex:898-905`)**: `w = a :: v` where
`v = lowestWeinerAncestor S a` has a soft Weiner link to a leaf `ax` in `STree(S)`. -/
def typeIICond (S : List α) (a : α) (w : List α) : Prop :=
  ∃ v ax, lowestWeinerAncestor S a = some v ∧
    IsSoftWeinerLink S a v ax ∧ IsLeafNode S ax ∧ w = a :: v

/-- **Type (iii)-1 condition (`main.tex:959-966`)**: `w = v = lowestWeinerAncestor S a` has a
soft Weiner link to a leaf `ax` whose suffix `x = ax.tail` is a child of `v` in `STree(S)`. -/
def typeIII1Cond (S : List α) (a : α) (w : List α) : Prop :=
  lowestWeinerAncestor S a = some w ∧
    ∃ ax, IsSoftWeinerLink S a w ax ∧ IsLeafNode S ax ∧ parentNode S ax.tail = some w

/-- **Type (iii)-2 condition (`main.tex:1055-1064`, unified across `z = ⊥` and `z ≠ ⊥`)**:
`v = lowestWeinerAncestor S a` has a soft Weiner link to a leaf `ax ≠ S` whose parent in
`STree(S)` is `w` (so `w = a :: z` when `lowestHardWeinerAncestor S a = some z`, and `w = []`
when `none`), and the unique character `d` immediately preceding `ax` in `S` satisfies
`W_link_d(w) = some (d :: ax)`. -/
def typeIII2Cond (S : List α) (a : α) (w : List α) : Prop :=
  ∃ v ax, lowestWeinerAncestor S a = some v ∧
    IsSoftWeinerLink S a v ax ∧ IsLeafNode S ax ∧
    parentNode S ax = some w ∧
    ∃ d, d :: ax <:+ S ∧ weinerLink S d w = some (d :: ax)

/-- Characterization of `typeICond`. -/
theorem typeICond_iff {S : List α} {a : α} {w : List α} :
    typeICond S a w ↔ parentNode S S = some w ∧ weinerLink S a w = none :=
  Iff.rfl

/-- Characterization of `typeIICond`. -/
theorem typeIICond_iff {S : List α} {a : α} {w : List α} :
    typeIICond S a w ↔
      ∃ v ax, lowestWeinerAncestor S a = some v ∧
        IsSoftWeinerLink S a v ax ∧ IsLeafNode S ax ∧ w = a :: v :=
  Iff.rfl

/-- Characterization of `typeIII1Cond`. -/
theorem typeIII1Cond_iff {S : List α} {a : α} {w : List α} :
    typeIII1Cond S a w ↔
      lowestWeinerAncestor S a = some w ∧
        ∃ ax, IsSoftWeinerLink S a w ax ∧ IsLeafNode S ax ∧ parentNode S ax.tail = some w :=
  Iff.rfl

/-- Characterization of `typeIII2Cond`. -/
theorem typeIII2Cond_iff {S : List α} {a : α} {w : List α} :
    typeIII2Cond S a w ↔
      ∃ v ax, lowestWeinerAncestor S a = some v ∧
        IsSoftWeinerLink S a v ax ∧ IsLeafNode S ax ∧
        parentNode S ax = some w ∧
        ∃ d, d :: ax <:+ S ∧ weinerLink S d w = some (d :: ax) :=
  Iff.rfl

/-! ### Lemma 7: Type (i) characterization (`lem:type_i`, `main.tex:768-779`) -/

/-- **Lemma 7 (`lem:type_i`, `main.tex:768-779`), forward direction**: if `u = parentNode S S` has
no Weiner link labeled `a` (`u ≠ v`), and `b` is the first character of the edge label from `u` to
`S`, then `(a, b) ∈ Φ_{aS}(u) \ Φ_S(u)`. -/
theorem type_i_mem_diff {sentinel : α} {S u : List α} {a b : α}
    (hS : EndsWithUniqueSentinel sentinel S)
    (hI : typeICond S a u) (hub : u ++ [b] <+: S) :
    (a, b) ∈ netOccPairs (a :: S) u ∧ (a, b) ∉ netOccPairs S u := by
  obtain ⟨hpar, hnone⟩ := hI
  obtain ⟨huNode, huPre, huNe, _⟩ := parentNode_eq_some_iff.mp hpar
  have hocc_au_S : occ S (a :: u) = 0 := by
    by_contra hpos
    have hdef := (weinerLink_isSome_iff (S := S) (a := a) (v := u)).mpr ⟨huNode, by omega⟩
    rw [hnone] at hdef; simp at hdef
  have hnot_old : (a, b) ∉ netOccPairs S u := by
    intro hmem
    have := (mem_netOccPairs_iff.mp hmem).2.2.1
    omega
  refine ⟨?_, hnot_old⟩
  have hrep : IsRepeat (a :: S) u := by
    rw [isRepeat_iff]
    rcases isSuffixTreeNode_iff.mp huNode with rfl | hint | hleaf
    · have hlen := hS.length_pos
      have : occ (a :: S) [] = (a :: S).length := by
        rw [occ_eq_card]
        have hEq : occPositions (a :: S) [] = Finset.range (a :: S).length := by
          ext i; simp [mem_occPositions_iff]
        rw [hEq, Finset.card_range]
      simp only [List.length_cons] at this; omega
    · exact ((isInternalBranchingNode_iff.mp hint).trans (card_rightExt_le_occ S u)).trans
        (occ_le_occ_cons a S u)
    · exact absurd hleaf (not_isLeafNode_of_proper_prefix hS huPre huNe)
  have hau_pre : a :: u <+: a :: S := List.cons_prefix_cons.mpr ⟨rfl, huPre⟩
  have hocc_au : occ (a :: S) (a :: u) = 1 := by
    rw [occ_cons, hocc_au_S]; simp [hau_pre]
  have hSleaf : IsLeafNode S S := isLeafNode_iff.mpr ⟨List.suffix_rfl, hS.ne_nil⟩
  have hedge : IsEdge S u S :=
    isEdge_iff_parentNode.mpr ⟨isSuffixTreeNode_iff.mpr (Or.inr (Or.inr hSleaf)), hpar⟩
  have hocc_ub_S : occ S (u ++ [b]) = 1 :=
    (exists_outEdgeChar_leaf_iff hS huNode).mp ⟨S, outEdgeChar_iff.mpr ⟨hedge, hub⟩, hSleaf⟩
  have hub_not_pre : ¬ (u ++ [b] <+: a :: S) := by
    intro hpre
    have hEq : a :: u = u ++ [b] :=
      (prefix_of_prefix_le' hau_pre hpre (by simp)).eq_of_length (by simp)
    have hauS : a :: u <+: S := hEq ▸ hub
    have hpos : 0 < occ S (a :: u) := occ_pos_of_isInfix (List.cons_ne_nil a u) hauS.isInfix
    omega
  have hocc_ub : occ (a :: S) (u ++ [b]) = 1 := by
    rw [occ_cons, hocc_ub_S]; simp [hub_not_pre]
  have haub_pre : a :: u ++ [b] <+: a :: S := List.cons_prefix_cons.mpr ⟨rfl, hub⟩
  have hocc_aub : occ (a :: S) (a :: u ++ [b]) = 1 := by
    have hge : 1 ≤ occ (a :: S) (a :: u ++ [b]) :=
      occ_pos_of_isInfix (List.cons_ne_nil a _) haub_pre.isInfix
    have hle : occ (a :: S) (a :: u ++ [b]) ≤ occ (a :: S) (a :: u) :=
      occ_le_of_prefix (List.prefix_append (a :: u) [b])
    omega
  exact mem_netOccPairs_iff.mpr ⟨hrep, hocc_aub, hocc_au, hocc_ub⟩

/-! ### Lemma 8: Counterexample to `lem:new_node` and sharp repair (`main.tex:852-871`) -/

/-- **Counterexample to Lemma 8 (`lem:new_node`, `main.tex:852-855`)**: for `S = "axbaybay$"`
(with unique sentinel `'$'`), `a = 'c'`, and `w = "a"`, we have `w ∈ M(S)` (already a maximal
repeat in `S`), `φ_S(w) = 0`, and `φ_{aS}(w) = 1` (`('c', 'x') ∈ Φ_{aS}(w)`).
Here `w` is the Type (i) parent of leaf `S`, showing that `φ_S(w) = 0 < φ_{aS}(w)` does NOT
imply `w ∉ M(S)` (the source proof at `main.tex:864-869` overlooks `occ_S(α w) = 0`). -/
theorem counterexample_lem_new_node :
    let S : List Char := "axbaybay$".toList
    let w : List Char := "a".toList
    EndsWithUniqueSentinel '$' S ∧ ('c' ≠ '$') ∧
      IsMaximalRepeat S w ∧ netFreq S w = 0 ∧ netFreq ('c' :: S) w = 1 ∧
      parentNode S S = some w ∧ weinerLink S 'c' w = none := by
  have hS : EndsWithUniqueSentinel '$' "axbaybay$".toList :=
    endsWithUniqueSentinel_iff.mpr ⟨"axbaybay".toList, rfl, by decide⟩
  have hne : ('c' : Char) ≠ '$' := by decide
  have hrep : IsRepeat "axbaybay$".toList "a".toList := by
    rw [isRepeat_iff, occ_eq_occList]; decide
  have hmr : IsMaximalRepeat "axbaybay$".toList "a".toList := by
    rw [isMaximalRepeat_iff, isLeftMaximal_iff, isRightMaximal_iff]
    refine ⟨⟨hrep, Or.inl (by decide)⟩, ⟨hrep, Or.inr ?_⟩⟩
    have h1 : 'x' ∈ rightExt "axbaybay$".toList "a".toList := by
      rw [mem_rightExt_iff, occ_eq_occList]; decide
    have h2 : 'y' ∈ rightExt "axbaybay$".toList "a".toList := by
      rw [mem_rightExt_iff, occ_eq_occList]; decide
    have hsub : ({'x', 'y'} : Finset Char) ⊆ rightExt "axbaybay$".toList "a".toList := by
      intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> assumption
    rw [← Finset.card_pair (by decide : ('x' : Char) ≠ 'y')]
    exact Finset.card_le_card hsub
  have hnf0 : netFreq "axbaybay$".toList "a".toList = 0 := by
    rw [netFreq_eq_netFreqList]; decide
  have hnf1 : netFreq ('c' :: "axbaybay$".toList) "a".toList = 1 := by
    rw [netFreq_eq_netFreqList]; decide
  have hpar : parentNode "axbaybay$".toList "axbaybay$".toList = some "a".toList := by
    rw [parentNode_eq_some_iff]
    have haNode : IsSuffixTreeNode "axbaybay$".toList "a".toList := by
      rw [isSuffixTreeNode_iff]; right; left
      exact isInternalBranchingNode_iff.mpr
        (hS.isRightMaximal_iff_two_le_card_rightExt.mp (isMaximalRepeat_iff.mp hmr).2)
    refine ⟨haNode, by decide, by decide, fun x hxNode hax hxS => ?_⟩
    by_cases hlen : x.length ≤ 1
    · left; exact (hax.eq_of_length (Nat.le_antisymm hax.length_le hlen)).symm
    · right
      have hax2 : "ax".toList <+: x :=
        prefix_of_prefix_le' (by decide : "ax".toList <+: "axbaybay$".toList) hxS (by simp; omega)
      have hocc1 : occ "axbaybay$".toList "ax".toList = 1 := by rw [occ_eq_occList]; decide
      have hloc := locus_eq_leaf_of_occ_one
        (isLeafNode_iff.mpr ⟨List.suffix_rfl, by decide⟩) (by decide) hocc1 (by decide)
      have hSx : "axbaybay$".toList <+: x := (locus_eq_some_iff.mp hloc).2.2 x hxNode hax2
      exact hxS.eq_of_length (Nat.le_antisymm hxS.length_le hSx.length_le)
  have hnone : weinerLink "axbaybay$".toList 'c' "a".toList = none := by
    by_contra hne'
    have hocc : 0 < occ "axbaybay$".toList ('c' :: "a".toList) :=
      (weinerLink_isSome_iff.mp (Option.isSome_iff_ne_none.mpr hne')).2
    rw [occ_eq_occList] at hocc; revert hocc; decide
  exact ⟨hS, hne, hmr, hnf0, hnf1, hpar, hnone⟩

/-! ### Lemma 9: Type (ii) counterexample and unified characterization (`lem:type-ii`) -/

/-- **Counterexample to literal Lemma 9 (`lem:type-ii`, `main.tex:898-905`)**: for `S = "aa$"`
and `a = 'a'`, `v = "a"` is the lowest Weiner ancestor with soft Weiner link `W_link_a(v) = S`
(a leaf), so `av = "aa"` is on an edge to leaf `ax = S`. Because `ax = S` is a prefix of `S`,
no character `d` immediately precedes `ax` in `S`, whereas `d = a = 'a'` immediately precedes
`ax` in `a :: S = "aaa$"` and `('a', '$') ∈ Φ_{aS}("aa") \ Φ_S("aa")`. -/
theorem counterexample_lem_type_ii_eq_text :
    let S : List Char := "aa$".toList
    EndsWithUniqueSentinel '$' S ∧ ('a' ≠ '$') ∧
      lowestWeinerAncestor S 'a' = some "a".toList ∧
      IsSoftWeinerLink S 'a' "a".toList S ∧ IsLeafNode S S ∧
      (¬ ∃ d : Char, d :: S <:+ S) ∧
      ('a', '$') ∈ netOccPairs ('a' :: S) "aa".toList ∧
      ('a', '$') ∉ netOccPairs S "aa".toList := by
  have hS : EndsWithUniqueSentinel '$' "aa$".toList :=
    endsWithUniqueSentinel_iff.mpr ⟨"aa".toList, rfl, by decide⟩
  have hne : ('a' : Char) ≠ '$' := by decide
  have hv : lowestWeinerAncestor "aa$".toList 'a' = some "a".toList := by
    rw [lowestWeinerAncestor_eq_some_iff hS hne]
    refine ⟨by decide, by rw [occ_eq_occList]; decide, fun w hwPre hwOcc => ?_⟩
    by_contra hnot
    have hgt : 1 < w.length := by
      by_contra hle
      exact hnot (prefix_of_prefix_le' hwPre (by decide : "a".toList <+: "aa$".toList)
        (by simp; omega))
    have h2 : "aa".toList <+: w :=
      prefix_of_prefix_le' (by decide : "aa".toList <+: "aa$".toList) hwPre (by simp; omega)
    have h3 : occ "aa$".toList ('a' :: "aa".toList) = 0 := by rw [occ_eq_occList]; decide
    have hle := occ_le_of_prefix (S := "aa$".toList)
      (List.cons_prefix_cons.mpr ⟨(rfl : ('a' : Char) = 'a'), h2⟩)
    omega
  have hvNode : IsSuffixTreeNode "aa$".toList "a".toList :=
    isSuffixTreeNode_iff.mpr (Or.inr (Or.inl (isInternalBranchingNode_of_lowestWeinerAncestor
      hS hne hv)))
  have hSleaf : IsLeafNode "aa$".toList "aa$".toList :=
    isLeafNode_iff.mpr ⟨List.suffix_rfl, by decide⟩
  have hsoft : IsSoftWeinerLink "aa$".toList 'a' "a".toList "aa$".toList := by
    rw [isSoftWeinerLink_iff]
    have hocc1 : occ "aa$".toList ('a' :: "a".toList) = 1 := by rw [occ_eq_occList]; decide
    have hloc := locus_eq_leaf_of_occ_one hSleaf (by decide) hocc1 (by decide)
    obtain ⟨hN, hP, hM⟩ := locus_eq_some_iff.mp hloc
    exact ⟨weinerLink_eq_some_iff.mpr ⟨hvNode, hN, hP, hM⟩, by decide⟩
  have hnopred : ¬ ∃ d : Char, d :: "aa$".toList <:+ "aa$".toList := by
    rintro ⟨d, h⟩; have := h.length_le; simp at this
  have hmem : ('a', '$') ∈ netOccPairs ('a' :: "aa$".toList) "aa".toList := by
    rw [netOccPairs_eq_toFinset]; decide
  have hnotmem : ('a', '$') ∉ netOccPairs "aa$".toList "aa".toList := by
    rw [netOccPairs_eq_toFinset]; decide
  exact ⟨hS, hne, hv, hsoft, hSleaf, hnopred, hmem, hnotmem⟩

/-- **Unified Lemma 9 (`lem:type-ii`, `main.tex:898-905`)**: when `v = lowestWeinerAncestor S a`
has a soft Weiner link `W_link_a(v) = ax` to a leaf `ax`, let `c` be the first character after
`a :: v` in `ax` and `d` be the unique character immediately preceding `ax` in `a :: S` (so `d = a`
if `ax = S`, and `d` is the unique character preceding `ax` in `S` if `ax ≠ S`).
Then `Φ_S(a :: v) = ∅` and `(d, c) ∈ Φ_{aS}(a :: v) \ Φ_S(a :: v)`. -/
theorem type_ii_mem_diff {sentinel : α} {S v ax : List α} {a c d : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hv : lowestWeinerAncestor S a = some v)
    (hsoft : IsSoftWeinerLink S a v ax) (hleaf : IsLeafNode S ax)
    (hc : a :: v ++ [c] <+: ax) (hd : d :: ax <:+ a :: S) :
    (d, c) ∈ netOccPairs (a :: S) (a :: v) ∧ (d, c) ∉ netOccPairs S (a :: v) := by
  have hocc_av_S : occ S (a :: v) = 1 := occ_eq_one_of_soft_leaf hS hsoft hleaf
  have hnot_old : (d, c) ∉ netOccPairs S (a :: v) := by
    intro hmem
    have hrep := isRepeat_iff.mp (mem_netOccPairs_iff.mp hmem).1
    omega
  refine ⟨?_, hnot_old⟩
  obtain ⟨hvPre, _, hvMax⟩ := (lowestWeinerAncestor_eq_some_iff hS ha).mp hv
  have hav_pre : a :: v <+: a :: S := List.cons_prefix_cons.mpr ⟨rfl, hvPre⟩
  have hrep : IsRepeat (a :: S) (a :: v) := by
    rw [isRepeat_iff, occ_cons, hocc_av_S]; simp [hav_pre]
  have hocc_avc_S : occ S (a :: v ++ [c]) = 1 := by
    have hax1 : occ S ax = 1 := by
      obtain ⟨hsuf, hne⟩ := isLeafNode_iff.mp hleaf
      exact hS.occ_eq_one_of_suffix hsuf hne
    have hge : 1 ≤ occ S (a :: v ++ [c]) := hax1 ▸ occ_le_of_prefix hc
    have hle : occ S (a :: v ++ [c]) ≤ occ S (a :: v) :=
      occ_le_of_prefix (List.prefix_append (a :: v) [c])
    omega
  have havc_not_pre : ¬ (a :: v ++ [c] <+: a :: S) := by
    intro hpre
    have hvc : v ++ [c] <+: S := (List.cons_prefix_cons.mp hpre).2
    have hpos : 0 < occ S (a :: (v ++ [c])) := by
      simpa only [List.cons_append] using (by omega : 0 < occ S (a :: v ++ [c]))
    have hle := (hvMax (v ++ [c]) hvc hpos).length_le
    simp only [List.length_append, List.length_singleton] at hle; omega
  have hocc_avc : occ (a :: S) (a :: v ++ [c]) = 1 := by
    rw [occ_cons, hocc_avc_S]; simp only [havc_not_pre, ↓reduceIte, Nat.add_zero]
  have hdav_infix : d :: a :: v <:+: a :: S :=
    ((List.cons_prefix_cons.mpr ⟨rfl, (List.prefix_append (a :: v) [c]).trans hc⟩).isInfix).trans
      hd.isInfix
  have hocc_dav : occ (a :: S) (d :: a :: v) = 1 := by
    have hge : 1 ≤ occ (a :: S) (d :: a :: v) :=
      occ_pos_of_isInfix (List.cons_ne_nil d (a :: v)) hdav_infix
    have hle : occ (a :: S) (d :: a :: v) ≤ occ S (a :: v) :=
      occ_cons_cons_le a d S (a :: v) (List.cons_ne_nil a v)
    omega
  have hdavc_infix : d :: a :: v ++ [c] <:+: a :: S :=
    ((List.cons_prefix_cons.mpr ⟨rfl, hc⟩).isInfix).trans hd.isInfix
  have hocc_davc : occ (a :: S) (d :: a :: v ++ [c]) = 1 := by
    have hge : 1 ≤ occ (a :: S) (d :: a :: v ++ [c]) :=
      occ_pos_of_isInfix (List.cons_ne_nil d _) hdavc_infix
    have hle : occ (a :: S) (d :: a :: v ++ [c]) ≤ occ (a :: S) (d :: a :: v) :=
      occ_le_of_prefix (List.prefix_append (d :: a :: v) [c])
    omega
  exact mem_netOccPairs_iff.mpr ⟨hrep, hocc_davc, hocc_dav, hocc_avc⟩

/-- Literal form of **Lemma 9 (`lem:type-ii`, `main.tex:898-905`)** under the sharp side condition
`ax ≠ S` (so `d` immediately precedes `ax` in `S`). -/
theorem type_ii_mem_diff_of_ne_text {sentinel : α} {S v ax : List α} {a c d : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hv : lowestWeinerAncestor S a = some v)
    (hsoft : IsSoftWeinerLink S a v ax) (hleaf : IsLeafNode S ax)
    (hc : a :: v ++ [c] <+: ax) (hdS : d :: ax <:+ S) :
    (d, c) ∈ netOccPairs (a :: S) (a :: v) ∧ (d, c) ∉ netOccPairs S (a :: v) :=
  type_ii_mem_diff hS ha hv hsoft hleaf hc (hdS.trans (List.suffix_cons a S))

/-! ### Complete classification of gained pairs `Φ_{aS}(w) \ Φ_S(w)` -/

/-- Exact classification of all gained pairs `(α, β) ∈ Φ_{aS}(w) \ Φ_S(w)`: every gained pair
arises either from Type (i) (`w = parentNode S S`, `W_link_a(w) = none`, `α = a`, `w ++ [β] <+: S`)
or from Type (ii) (`w = a :: v`, `W_link_a(v) = ax` soft to a leaf `ax`, `d :: ax <:+ a :: S`,
`a :: v ++ [β] <+: ax`). -/
theorem mem_netOccPairs_cons_diff_iff {sentinel : α} {S w : List α} {a c₁ c₂ : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel) :
    ((c₁, c₂) ∈ netOccPairs (a :: S) w ∧ (c₁, c₂) ∉ netOccPairs S w) ↔
      (typeICond S a w ∧ c₁ = a ∧ w ++ [c₂] <+: S) ∨
      (∃ v ax, lowestWeinerAncestor S a = some v ∧
        IsSoftWeinerLink S a v ax ∧ IsLeafNode S ax ∧ w = a :: v ∧
        c₁ :: ax <:+ a :: S ∧ a :: v ++ [c₂] <+: ax) := by
  constructor
  · rintro ⟨hmem, hnot⟩
    obtain ⟨hrep, h1, ha1, hb1⟩ := mem_netOccPairs_iff.mp hmem
    have htypeII_of_occ1 : occ S w = 1 → w <+: a :: S → w ≠ [] →
        ∃ v ax, lowestWeinerAncestor S a = some v ∧
          IsSoftWeinerLink S a v ax ∧ IsLeafNode S ax ∧ w = a :: v ∧
          c₁ :: ax <:+ a :: S ∧ a :: v ++ [c₂] <+: ax := by
      intro hw1 hwPre hwNe
      obtain ⟨c, v, rfl⟩ := List.exists_cons_of_ne_nil hwNe
      have hca : c = a := (List.cons_prefix_cons.mp hwPre).1
      subst c
      have hvPre : v <+: S := (List.cons_prefix_cons.mp hwPre).2
      have hocc_av : 0 < occ S (a :: v) := by omega
      have hv : lowestWeinerAncestor S a = some v := by
        rw [lowestWeinerAncestor_eq_some_iff hS ha]
        refine ⟨hvPre, hocc_av, fun u huPre huOcc => ?_⟩
        by_contra hnotPre
        have hlt : v.length < u.length := by
          by_contra hge
          exact hnotPre (prefix_of_prefix_le' huPre hvPre (by omega))
        obtain ⟨b₁, hvb₁⟩ := exists_next_char_of_proper_prefix
          (prefix_of_prefix_le' hvPre huPre (Nat.le_of_lt hlt))
          (fun hEq => by have := congrArg List.length hEq; omega)
        have hvb₁_S : v ++ [b₁] <+: S := hvb₁.trans huPre
        have havb₁_S : 0 < occ S (a :: v ++ [b₁]) :=
          (occ_le_of_prefix (S := S) (List.cons_prefix_cons.mpr ⟨rfl, hvb₁⟩)).trans' huOcc
        have havb₁_aS : a :: v ++ [b₁] <+: a :: S := List.cons_prefix_cons.mpr ⟨rfl, hvb₁_S⟩
        have hocc_b₁_aS : 2 ≤ occ (a :: S) (a :: v ++ [b₁]) := by
          rw [occ_cons]; simp only [havb₁_aS, ↓reduceIte]; omega
        have hbne : b₁ ≠ c₂ := by intro hEq; subst hEq; omega
        have hnot_c₂ : ¬ (a :: v ++ [c₂] <+: a :: S) := fun hpre =>
          hbne (eq_char_of_prefix_append_singleton havb₁_aS hpre)
        have hocc_c₂_S : occ S (a :: v ++ [c₂]) = 1 := by
          rw [occ_cons] at hb1; simp only [hnot_c₂, ↓reduceIte, Nat.add_zero] at hb1; exact hb1
        have hsub : ({b₁, c₂} : Finset α) ⊆ rightExt S (a :: v) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_rightExt_iff.mpr havb₁_S
          · exact mem_rightExt_iff.mpr (by omega)
        have h2 : 2 ≤ occ S (a :: v) := by
          rw [← Finset.card_pair hbne]
          exact (Finset.card_le_card hsub).trans (card_rightExt_le_occ S (a :: v))
        omega
      obtain ⟨ax, haxLoc⟩ := Option.isSome_iff_exists.mp
        ((locus_isSome_iff_occ_pos (S := S) (List.cons_ne_nil a v)).mpr hocc_av)
      have haxLeaf : IsLeafNode S ax :=
        (locus_isLeaf_iff_occ_eq_one hS (List.cons_ne_nil a v) haxLoc).mpr hw1
      obtain ⟨haxNode, hav_ax, haxMin⟩ := locus_eq_some_iff.mp haxLoc
      have hvNode : IsSuffixTreeNode S v :=
        isSuffixTreeNode_iff.mpr (Or.inr (Or.inl (isInternalBranchingNode_of_lowestWeinerAncestor
          hS ha hv)))
      have hwlink : weinerLink S a v = some ax :=
        weinerLink_eq_some_iff.mpr ⟨hvNode, haxNode, hav_ax, haxMin⟩
      have hnot_c₂_pre : ¬ (a :: v ++ [c₂] <+: a :: S) := by
        intro hpre
        have hocc0 : occ S (a :: v ++ [c₂]) = 0 := by
          rw [occ_cons] at hb1; simp only [hpre, ↓reduceIte] at hb1; omega
        have hle := occ_cons_cons_le a c₁ S (a :: v ++ [c₂]) (List.cons_ne_nil a _)
        rw [← List.cons_append] at hle
        omega
      have hocc_c₂_S : occ S (a :: v ++ [c₂]) = 1 := by
        rw [occ_cons] at hb1; simp only [hnot_c₂_pre, ↓reduceIte, Nat.add_zero] at hb1; exact hb1
      obtain ⟨i, hi, havc₂_i⟩ := occ_pos_iff.mp (by omega : 0 < occ S (a :: v ++ [c₂]))
      have hax_eq_i : ax = S.drop i :=
        eq_drop_of_isLeafNode haxLeaf hw1 hi hav_ax
          ((List.prefix_append (a :: v) [c₂]).trans havc₂_i)
      have havc₂_ax : a :: v ++ [c₂] <+: ax := hax_eq_i ▸ havc₂_i
      have hsoft : IsSoftWeinerLink S a v ax := by
        rw [isSoftWeinerLink_iff]
        refine ⟨hwlink, fun hEq => ?_⟩
        have hlen := havc₂_ax.length_le
        rw [hEq, List.length_append, List.length_singleton] at hlen; omega
      obtain ⟨j, hj, hc₁_j⟩ := occ_pos_iff.mp (by omega : 0 < occ (a :: S) (c₁ :: a :: v))
      have hjlt : j < S.length := by
        have hlen := hc₁_j.length_le
        simp only [List.length_cons, List.length_drop] at hlen; omega
      have hav_j : a :: v <+: S.drop j := by
        obtain ⟨t, ht⟩ := hc₁_j
        refine ⟨t, ?_⟩
        have htail := congrArg List.tail ht
        simp only [List.cons_append, List.tail_cons] at htail
        have hdrop : ((a :: S).drop j).tail = S.drop j := by
          rw [← List.drop_one, List.drop_drop]; exact List.drop_succ_cons
        rwa [hdrop] at htail
      have hji : j = i := eq_of_occ_eq_one hw1 hjlt hav_j hi
        ((List.prefix_append (a :: v) [c₂]).trans havc₂_i)
      have hc₁ax_suf : c₁ :: ax <:+ a :: S := by
        have hcons : (a :: S).drop j = (a :: S)[j] :: S.drop j := by
          have h1' := List.drop_eq_getElem_cons hj
          have h2' : (a :: S).drop (j + 1) = S.drop j := rfl
          rwa [h2'] at h1'
        have hch : (a :: S)[j] = c₁ := by
          obtain ⟨t, ht⟩ := hc₁_j
          rw [hcons, List.cons_append, List.cons.injEq] at ht
          exact ht.1.symm
        rw [hch, hji, ← hax_eq_i] at hcons
        rw [← hcons]
        exact List.drop_suffix i (a :: S)
      exact ⟨v, ax, hv, hsoft, haxLeaf, rfl, hc₁ax_suf, havc₂_ax⟩
    by_cases h0 : occ S (c₁ :: w ++ [c₂]) = 0
    · have hpre : c₁ :: w ++ [c₂] <+: a :: S := by
        rw [occ_cons, h0] at h1
        split_ifs at h1 with hp
        · exact hp
        · omega
      have hc₁a : c₁ = a := (List.cons_prefix_cons.mp hpre).1
      subst c₁
      have hwc₂_S : w ++ [c₂] <+: S := (List.cons_prefix_cons.mp hpre).2
      have hwS : w <+: S := (List.prefix_append w [c₂]).trans hwc₂_S
      have hocc_wc₂_S : occ S (w ++ [c₂]) = 1 := by
        have hge : 1 ≤ occ S (w ++ [c₂]) :=
          occ_pos_of_isInfix (List.append_ne_nil_of_right_ne_nil w (by simp)) hwc₂_S.isInfix
        have hle := occ_le_occ_cons a S (w ++ [c₂])
        omega
      have hocc_aw_S : occ S (a :: w) = 0 := by
        have haw_pre : a :: w <+: a :: S := List.cons_prefix_cons.mpr ⟨rfl, hwS⟩
        rw [occ_cons] at ha1; simp only [haw_pre, ↓reduceIte] at ha1; omega
      obtain ⟨u, huPar⟩ := Option.isSome_iff_exists.mp
        (parentNode_isSome_of_ne_nil (S := S) hS.ne_nil)
      obtain ⟨huNode, huPre, huNe, huMax⟩ := parentNode_eq_some_iff.mp huPar
      by_cases hle_u : w.length ≤ u.length
      · have hwu : w = u := by
          by_contra hne
          have hlt : w.length < u.length := by
            by_contra hge
            exact hne ((prefix_of_prefix_le' hwS huPre (by omega)).eq_of_length (by omega))
          have hwc₂_u : w ++ [c₂] <+: u :=
            prefix_of_prefix_le' hwc₂_S huPre
              (by simp only [List.length_append, List.length_singleton]; omega)
          have huNeNil : u ≠ [] := by intro h0; subst h0; simp at hlt
          rcases isSuffixTreeNode_iff.mp huNode with h0 | hint | hleaf
          · exact huNeNil h0
          · have h2 : 2 ≤ occ S u :=
              (isInternalBranchingNode_iff.mp hint).trans (card_rightExt_le_occ S u)
            have := occ_le_of_prefix (S := S) hwc₂_u; omega
          · exact absurd hleaf (not_isLeafNode_of_proper_prefix hS huPre huNe)
        subst hwu
        have hnone : weinerLink S a w = none := by
          by_contra hsome
          have := (weinerLink_isSome_iff.mp (Option.isSome_iff_ne_none.mpr hsome)).2; omega
        exact Or.inl ⟨⟨huPar, hnone⟩, rfl, hwc₂_S⟩
      · have hwNeNil : w ≠ [] := by intro h0; subst h0; simp at hle_u
        have hlocS : locus S w = some S := by
          rw [locus_eq_some_iff]
          refine ⟨isSuffixTreeNode_iff.mpr (Or.inr (Or.inr (isLeafNode_iff.mpr
            ⟨List.suffix_rfl, hS.ne_nil⟩))), hwS, fun x hxNode hwx => ?_⟩
          have hlcp := isSuffixTreeNode_take_lcpLen
            (isSuffixTreeNode_iff.mpr (Or.inr (Or.inr (isLeafNode_iff.mpr
              ⟨List.suffix_rfl, hS.ne_nil⟩)))) hxNode
          set z := S.take (List.lcpLen S x)
          have hle_lcp : w.length ≤ List.lcpLen S x := by
            rw [List.le_lcpLen_iff]
            exact ⟨hwS.length_le, hwx.length_le,
              (List.prefix_iff_eq_take.mp hwS).symm.trans (List.prefix_iff_eq_take.mp hwx)⟩
          have huz : u <+: z :=
            prefix_of_prefix_le' huPre (List.take_prefix _ S) (by
              rw [List.length_take, Nat.min_eq_left (List.lcpLen_le_length_left S x)]; omega)
          have hzne : z ≠ u := by
            intro hEq
            have hlen := congrArg List.length hEq
            rw [List.length_take, Nat.min_eq_left (List.lcpLen_le_length_left S x)] at hlen
            omega
          have hzS : z = S := (huMax z hlcp huz (List.take_prefix _ S)).resolve_left hzne
          have htake : S.take (List.lcpLen S x) = x.take (List.lcpLen S x) :=
            (List.le_lcpLen_iff.mp (le_refl _)).2.2
          rw [← hzS]; simp only [z, htake]; exact List.take_prefix _ x
        have hw1 : occ S w = 1 :=
          (locus_isLeaf_iff_occ_eq_one hS hwNeNil hlocS).mp
            (isLeafNode_iff.mpr ⟨List.suffix_rfl, hS.ne_nil⟩)
        have hw_aS : w <+: a :: S := by
          have h2 := isRepeat_iff.mp hrep
          rw [occ_cons, hw1] at h2
          split_ifs at h2 with hp
          · exact hp
          · omega
        exact Or.inr (htypeII_of_occ1 hw1 hw_aS hwNeNil)
    · have hle_S := occ_le_occ_cons a S (c₁ :: w ++ [c₂])
      have h1S : occ S (c₁ :: w ++ [c₂]) = 1 := by omega
      have ha1S : occ S (c₁ :: w) = 1 := by
        have hge := occ_le_of_prefix (S := S) (List.prefix_append (c₁ :: w) [c₂])
        have hle := occ_le_occ_cons a S (c₁ :: w)
        omega
      have hb1S : occ S (w ++ [c₂]) = 1 := by
        have hge := occ_le_of_infix (S := S) (List.suffix_cons c₁ (w ++ [c₂])).isInfix
        rw [← List.cons_append] at hge
        have hle := occ_le_occ_cons a S (w ++ [c₂])
        omega
      have hw1 : occ S w = 1 := by
        have hge : 1 ≤ occ S w := by
          have := occ_le_of_infix (S := S) (List.suffix_cons c₁ w).isInfix; omega
        have hlt2 : occ S w < 2 := by
          by_contra hge2
          exact hnot (mem_netOccPairs_iff.mpr ⟨isRepeat_iff.mpr (by omega), h1S, ha1S, hb1S⟩)
        omega
      have hw_aS : w <+: a :: S := by
        have h2 := isRepeat_iff.mp hrep
        rw [occ_cons, hw1] at h2
        split_ifs at h2 with hp
        · exact hp
        · omega
      have hwNeNil : w ≠ [] := by
        intro h0; subst h0
        obtain ⟨i, _, hpre⟩ := occ_pos_iff.mp (by omega : 0 < occ S (c₁ :: [] ++ [c₂]))
        have hlen := hpre.length_le; simp only [List.length_cons, List.length_nil,
          List.length_append, List.length_drop] at hlen
        have hocc_nil : occ S [] = S.length := by
          rw [occ_eq_card]
          have hEq : occPositions S [] = Finset.range S.length := by
            ext k; simp [mem_occPositions_iff]
          rw [hEq, Finset.card_range]
        omega
      exact Or.inr (htypeII_of_occ1 hw1 hw_aS hwNeNil)
  · rintro (⟨hI, rfl, hpre⟩ | ⟨v, ax, hv, hsoft, hleaf, rfl, hd, hc⟩)
    · exact type_i_mem_diff hS hI hpre
    · exact type_ii_mem_diff hS ha hv hsoft hleaf hc hd

/-- **Sharp repair of Lemma 8 (`lem:new_node`, `main.tex:852-855`)**: if `φ_S(w) = 0` and
`φ_{aS}(w) ≥ 1`, then `w ∈ M(aS)`, and EITHER `w` is the Type (i) parent of leaf `S`
(in which case `w` may already belong to `M(S)`, as witnessed by `counterexample_lem_new_node`),
OR `w ∉ M(S)` and `w = a :: v` is the Type (ii) newly created internal node. -/
theorem type_ii_sharp_repair {sentinel : α} {S w : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (h0 : netFreq S w = 0) (hpos : 0 < netFreq (a :: S) w) :
    IsMaximalRepeat (a :: S) w ∧
      (typeICond S a w ∨ (¬ IsMaximalRepeat S w ∧ typeIICond S a w)) := by
  refine ⟨isMaximalRepeat_of_netFreq_pos hpos, ?_⟩
  rw [netFreq_eq_card] at hpos h0
  obtain ⟨⟨c₁, c₂⟩, hmem⟩ := Finset.card_pos.mp hpos
  have hnot : (c₁, c₂) ∉ netOccPairs S w := by
    rw [Finset.card_eq_zero.mp h0]; simp
  rcases (mem_netOccPairs_cons_diff_iff hS ha).mp ⟨hmem, hnot⟩ with
    ⟨hI, _, _⟩ | ⟨v, ax, hv, hsoft, hleaf, rfl, _, _⟩
  · exact Or.inl hI
  · right
    refine ⟨fun hmr => ?_, v, ax, hv, hsoft, hleaf, rfl⟩
    have hrep := isRepeat_iff.mp (isLeftMaximal_iff.mp (isMaximalRepeat_iff.mp hmr).1).1
    have h1 := occ_eq_one_of_soft_leaf hS hsoft hleaf
    omega

/-! ### Type (iii)-1 and Type (iii)-2: counterexample, disjointness, and exact characterizations -/

/-- **Counterexample to literal single-pair uniqueness in the Type (iii)-1 and Type (iii)-2
lemmas (`main.tex:959-966, 1055-1064`)**: for `S = "abdaa$"` and `a = 'a'`, we have `v = "a"`,
`z = []`, `az = "a" = v`, and BOTH `('a', '$')` (Type (iii)-1) and `('d', 'a')` (Type (iii)-2)
belong to `Φ_S("a") \ Φ_{aS}("a")`, so `(Φ_S("a") \ Φ_{aS}("a")).card = 2`. -/
theorem counterexample_type_iii_uniqueness :
    let S : List Char := "abdaa$".toList
    let w : List Char := "a".toList
    EndsWithUniqueSentinel '$' S ∧ ('a' ≠ '$') ∧
      lowestWeinerAncestor S 'a' = some w ∧
      lowestHardWeinerAncestor S 'a' = some [] ∧
      ('a', '$') ∈ netOccPairs S w ∧ ('a', '$') ∉ netOccPairs ('a' :: S) w ∧
      ('d', 'a') ∈ netOccPairs S w ∧ ('d', 'a') ∉ netOccPairs ('a' :: S) w ∧
      (netOccPairs S w \ netOccPairs ('a' :: S) w).card = 2 := by
  have hS : EndsWithUniqueSentinel '$' "abdaa$".toList :=
    endsWithUniqueSentinel_iff.mpr ⟨"abdaa".toList, rfl, by decide⟩
  have hne : ('a' : Char) ≠ '$' := by decide
  have hv : lowestWeinerAncestor "abdaa$".toList 'a' = some "a".toList := by
    rw [lowestWeinerAncestor_eq_some_iff hS hne]
    refine ⟨by decide, by rw [occ_eq_occList]; decide, fun w hwPre hwOcc => ?_⟩
    by_contra hnot
    have hgt : 1 < w.length := by
      by_contra hle
      exact hnot (prefix_of_prefix_le' hwPre (by decide : "a".toList <+: "abdaa$".toList)
        (by simp; omega))
    have h2 : "ab".toList <+: w :=
      prefix_of_prefix_le' (by decide : "ab".toList <+: "abdaa$".toList) hwPre (by simp; omega)
    have h3 : occ "abdaa$".toList ('a' :: "ab".toList) = 0 := by rw [occ_eq_occList]; decide
    have hle := occ_le_of_prefix (S := "abdaa$".toList)
      (List.cons_prefix_cons.mpr ⟨(rfl : ('a' : Char) = 'a'), h2⟩)
    omega
  have hz : lowestHardWeinerAncestor "abdaa$".toList 'a' = some [] := by
    rw [lowestHardWeinerAncestor_eq_some_iff]
    have haNode : IsSuffixTreeNode "abdaa$".toList "a".toList :=
      isSuffixTreeNode_iff.mpr (Or.inr (Or.inl (isInternalBranchingNode_of_lowestWeinerAncestor
        hS hne hv)))
    refine ⟨List.nil_prefix, by decide, haNode, fun w hwPre hwNeS haw => ?_⟩
    by_cases hw0 : w = []
    · subst hw0; exact List.prefix_rfl
    · exfalso
      have h1 : "a".toList <+: w :=
        prefix_of_prefix_le' (by decide : "a".toList <+: "abdaa$".toList) hwPre
          (by have := List.length_pos_of_ne_nil hw0; simp; omega)
      have haa : "aa".toList <+: 'a' :: w := List.cons_prefix_cons.mpr ⟨rfl, h1⟩
      have hocc1 : occ "abdaa$".toList "aa".toList = 1 := by rw [occ_eq_occList]; decide
      have hocc_aw : 0 < occ "abdaa$".toList ('a' :: w) :=
        occ_pos_of_isInfix (List.cons_ne_nil 'a' w) (isInfix_of_isSuffixTreeNode haw)
      have haw1 : occ "abdaa$".toList ('a' :: w) = 1 := by
        have := occ_le_of_prefix (S := "abdaa$".toList) haa; omega
      rcases isSuffixTreeNode_iff.mp haw with h0 | hint | hleaf
      · exact List.cons_ne_nil 'a' w h0
      · have := (isInternalBranchingNode_iff.mp hint).trans (card_rightExt_le_occ _ ('a' :: w))
        omega
      · obtain ⟨hsuf, _⟩ := isLeafNode_iff.mp hleaf
        exact not_isLeafNode_of_proper_prefix hS hwPre hwNeS
          (isLeafNode_iff.mpr ⟨(List.suffix_cons 'a' w).trans hsuf, hw0⟩)
  have h1 : ('a', '$') ∈ netOccPairs "abdaa$".toList "a".toList := by
    rw [netOccPairs_eq_toFinset]; decide
  have h2 : ('a', '$') ∉ netOccPairs ('a' :: "abdaa$".toList) "a".toList := by
    rw [netOccPairs_eq_toFinset]; decide
  have h3 : ('d', 'a') ∈ netOccPairs "abdaa$".toList "a".toList := by
    rw [netOccPairs_eq_toFinset]; decide
  have h4 : ('d', 'a') ∉ netOccPairs ('a' :: "abdaa$".toList) "a".toList := by
    rw [netOccPairs_eq_toFinset]; decide
  have hcard : (netOccPairs "abdaa$".toList "a".toList \
      netOccPairs ('a' :: "abdaa$".toList) "a".toList).card = 2 := by
    rw [netOccPairs_eq_toFinset, netOccPairs_eq_toFinset]; decide
  exact ⟨hS, hne, hv, hz, h1, h2, h3, h4, hcard⟩

/-- **Pairwise disjointness of Type (iii)-1 and Type (iii)-2**: no pair `(c₁, c₂) ∈ Φ_S(w)` can
simultaneously satisfy `c₁ :: w <+: a :: S` (Type (iii)-1) and `w ++ [c₂] <+: a :: S`
(Type (iii)-2). -/
theorem not_type_iii_both_for_pair {S w : List α} {a c₁ c₂ : α}
    (hmem : (c₁, c₂) ∈ netOccPairs S w) :
    ¬ (c₁ :: w <+: a :: S ∧ w ++ [c₂] <+: a :: S) := by
  rintro ⟨hpre1, hpre2⟩
  have hEq : c₁ :: w = w ++ [c₂] :=
    (prefix_of_prefix_le' hpre1 hpre2 (by simp)).eq_of_length (by simp)
  obtain ⟨_, h1, ha1, _⟩ := mem_netOccPairs_iff.mp hmem
  obtain ⟨i, hi, hpre_i⟩ := occ_pos_iff.mp (by omega : 0 < occ S (c₁ :: w ++ [c₂]))
  have hi1 : i + 1 < S.length := by
    have hlen := hpre_i.length_le
    simp only [List.length_cons, List.length_append, List.length_drop] at hlen; omega
  have hmem_i : i ∈ occPositions S (c₁ :: w) :=
    mem_occPositions_iff.mpr ⟨hi, (List.prefix_append (c₁ :: w) [c₂]).trans hpre_i⟩
  have hmem_i1 : i + 1 ∈ occPositions S (c₁ :: w) := by
    rw [mem_occPositions_iff]
    refine ⟨hi1, ?_⟩
    rw [hEq]
    obtain ⟨t, ht⟩ := hpre_i
    refine ⟨t, ?_⟩
    have htail := congrArg List.tail ht
    simp only [List.cons_append, List.tail_cons] at htail
    have hdrop : (S.drop i).tail = S.drop (i + 1) := by
      rw [← List.drop_one, List.drop_drop, Nat.add_comm]
    rwa [hdrop] at htail
  have hsub : ({i, i + 1} : Finset ℕ) ⊆ occPositions S (c₁ :: w) := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hcard : 2 ≤ occ S (c₁ :: w) := by
    rw [occ_eq_card, ← Finset.card_pair (by omega : i ≠ i + 1)]
    exact Finset.card_le_card hsub
  omega

/-- Every lost pair `(c₁, c₂) ∈ Φ_S(w) \ Φ_{aS}(w)` is either of Type (iii)-1
(`c₁ :: w <+: a :: S`) or of Type (iii)-2 (`w ++ [c₂] <+: a :: S`). -/
theorem mem_netOccPairs_diff_cons_iff_or {S w : List α} {a c₁ c₂ : α} :
    ((c₁, c₂) ∈ netOccPairs S w ∧ (c₁, c₂) ∉ netOccPairs (a :: S) w) ↔
      (c₁, c₂) ∈ netOccPairs S w ∧ (c₁ :: w <+: a :: S ∨ w ++ [c₂] <+: a :: S) := by
  constructor
  · rintro ⟨hmem, hnot⟩
    refine ⟨hmem, ?_⟩
    obtain ⟨hrep, h1, ha1, hb1⟩ := mem_netOccPairs_iff.mp hmem
    by_contra hneither
    push Not at hneither
    obtain ⟨hnot1, hnot2⟩ := hneither
    have hnot12 : ¬ (c₁ :: w ++ [c₂] <+: a :: S) :=
      fun hpre => hnot1 ((List.prefix_append (c₁ :: w) [c₂]).trans hpre)
    have hrep' : IsRepeat (a :: S) w :=
      isRepeat_iff.mpr ((isRepeat_iff.mp hrep).trans (occ_le_occ_cons a S w))
    have h1' : occ (a :: S) (c₁ :: w ++ [c₂]) = 1 := by
      rw [occ_cons, h1]; simp only [hnot12, ↓reduceIte, Nat.add_zero]
    have ha1' : occ (a :: S) (c₁ :: w) = 1 := by
      rw [occ_cons, ha1]; simp only [hnot1, ↓reduceIte, Nat.add_zero]
    have hb1' : occ (a :: S) (w ++ [c₂]) = 1 := by
      rw [occ_cons, hb1]; simp only [hnot2, ↓reduceIte, Nat.add_zero]
    exact hnot (mem_netOccPairs_iff.mpr ⟨hrep', h1', ha1', hb1'⟩)
  · rintro ⟨hmem, h1 | h2⟩
    · refine ⟨hmem, fun hmem' => ?_⟩
      have ha1 := (mem_netOccPairs_iff.mp hmem).2.2.1
      have ha1' := (mem_netOccPairs_iff.mp hmem').2.2.1
      rw [occ_cons, ha1] at ha1'; simp only [h1, ↓reduceIte] at ha1'; omega
    · refine ⟨hmem, fun hmem' => ?_⟩
      have hb1 := (mem_netOccPairs_iff.mp hmem).2.2.2
      have hb1' := (mem_netOccPairs_iff.mp hmem').2.2.2
      rw [occ_cons, hb1] at hb1'; simp only [h2, ↓reduceIte] at hb1'; omega

/-- **Sharp Type (iii)-1 Lemma (`main.tex:959-966`)**: `(c₁, c₂)` is a Type (iii)-1 lost pair
at `w` iff `typeIII1Cond S a w`, `c₁ = a`, and `c₂` is the first character of the edge from `w`
to `x = ax.tail` (where `W_link_a(w) = ax`). -/
theorem type_iii_1_iff {sentinel : α} {S w : List α} {a c₁ c₂ : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel) :
    ((c₁, c₂) ∈ netOccPairs S w ∧ c₁ :: w <+: a :: S) ↔
      (lowestWeinerAncestor S a = some w ∧ c₁ = a ∧
        ∃ ax, IsSoftWeinerLink S a w ax ∧ IsLeafNode S ax ∧
          parentNode S ax.tail = some w ∧ w ++ [c₂] <+: ax.tail) := by
  constructor
  · rintro ⟨hmem, hpre⟩
    obtain ⟨hrep, h1, ha1, hb1⟩ := mem_netOccPairs_iff.mp hmem
    have hc₁a : c₁ = a := (List.cons_prefix_cons.mp hpre).1
    subst c₁
    have hwS : w <+: S := (List.cons_prefix_cons.mp hpre).2
    have hwV : lowestWeinerAncestor S a = some w := by
      rw [lowestWeinerAncestor_eq_some_iff hS ha]
      refine ⟨hwS, by omega, fun u huPre huOcc => ?_⟩
      by_contra hnot
      have hlt : w.length < u.length := by
        by_contra hge; exact hnot (prefix_of_prefix_le' huPre hwS (by omega))
      obtain ⟨c, hwc⟩ := exists_next_char_of_proper_prefix
        (prefix_of_prefix_le' hwS huPre (Nat.le_of_lt hlt))
        (fun hEq => by have := congrArg List.length hEq; omega)
      have hocc_awc : 0 < occ S (a :: w ++ [c]) :=
        (occ_le_of_prefix (S := S) (List.cons_prefix_cons.mpr ⟨rfl, hwc⟩)).trans' huOcc
      obtain ⟨i, hi, hpre_c⟩ := occ_pos_iff.mp hocc_awc
      obtain ⟨j, hj, hpre_b⟩ := occ_pos_iff.mp (by omega : 0 < occ S (a :: w ++ [c₂]))
      have hij : i = j := eq_of_occ_eq_one ha1 hi
        ((List.prefix_append (a :: w) [c]).trans hpre_c) hj
        ((List.prefix_append (a :: w) [c₂]).trans hpre_b)
      subst hij
      have hcb : c = c₂ := eq_char_of_prefix_append_singleton hpre_c hpre_b
      subst hcb
      cases hv : lowestWeinerAncestor S a with
      | none =>
        have h0 := (lowestWeinerAncestor_eq_none_iff hS).mp hv
        have := occ_le_of_prefix (S := S) (show [a] <+: a :: w from ⟨w, rfl⟩); omega
      | some v =>
        have hvInt := isInternalBranchingNode_of_lowestWeinerAncestor hS ha hv
        have huv : u <+: v := ((lowestWeinerAncestor_eq_some_iff hS ha).mp hv).2.2 u huPre huOcc
        have h2 : 2 ≤ occ S (w ++ [c]) :=
          ((isInternalBranchingNode_iff.mp hvInt).trans (card_rightExt_le_occ S v)).trans
            (occ_le_of_prefix (hwc.trans huv))
        omega
    obtain ⟨hint, ⟨t, htne, hthead, hsoft, haxLeaf⟩, ⟨l, hout, hlLeaf⟩⟩ :=
      (mem_netOccPairs_iff_suffixTree hS).mp hmem
    refine ⟨hwV, rfl, a :: w ++ t, hsoft, haxLeaf, ?_, ?_⟩
    · have htailEq : (a :: w ++ t).tail = w ++ t := rfl
      rw [htailEq]
      obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil htne
      simp only [List.head?_cons, Option.some.injEq] at hthead
      subst c
      have hwt_suf : w ++ c₂ :: r <:+ S :=
        (List.suffix_cons a (w ++ c₂ :: r)).trans (isLeafNode_iff.mp haxLeaf).1
      have hwt_leaf : IsLeafNode S (w ++ c₂ :: r) :=
        isLeafNode_iff.mpr ⟨hwt_suf, List.append_ne_nil_of_right_ne_nil w (by simp)⟩
      obtain ⟨hedge, hwl⟩ := outEdgeChar_iff.mp hout
      have hwt_pre : w ++ [c₂] <+: w ++ c₂ :: r :=
        ⟨r, by simp only [List.append_assoc, List.singleton_append]⟩
      have hEq : l = w ++ c₂ :: r := eq_of_isLeafNode_prefix_occ_one hlLeaf hwt_leaf hb1 hwl hwt_pre
      rw [← hEq]
      exact (isEdge_iff_parentNode.mp hedge).2
    · obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil htne
      simp only [List.head?_cons, Option.some.injEq] at hthead
      subst c
      exact ⟨r, by simp only [List.cons_append, List.tail_cons, List.append_assoc, List.nil_append]⟩
  · rintro ⟨hv, hc₁a, ax, hsoft, haxLeaf, hpar, hwc₂⟩
    subst c₁
    obtain ⟨hvPre, _, _⟩ := (lowestWeinerAncestor_eq_some_iff hS ha).mp hv
    have hint := isInternalBranchingNode_of_lowestWeinerAncestor hS ha hv
    obtain ⟨hwlink, hne_av⟩ := isSoftWeinerLink_iff.mp hsoft
    obtain ⟨_, _, hav_ax, _⟩ := weinerLink_eq_some_iff.mp hwlink
    obtain ⟨t, ht⟩ := hav_ax
    have haxEq : ax = a :: w ++ t := by simpa only [List.cons_append] using ht.symm
    have htailEq : ax.tail = w ++ t := by rw [haxEq]; rfl
    rw [htailEq] at hpar hwc₂
    have htne : t ≠ [] := by
      intro h0; subst h0; rw [List.append_nil] at haxEq; exact hne_av haxEq
    obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil htne
    have hcc₂ : c = c₂ := eq_char_of_prefix_append_singleton
      ⟨r, by rw [List.append_assoc, List.singleton_append]⟩ hwc₂
    subst c
    have hwt_leaf : IsLeafNode S (w ++ c₂ :: r) := by
      obtain ⟨hsuf, _⟩ := isLeafNode_iff.mp haxLeaf
      rw [haxEq] at hsuf
      exact isLeafNode_iff.mpr
        ⟨(List.suffix_cons a (w ++ c₂ :: r)).trans hsuf,
          List.append_ne_nil_of_right_ne_nil w (by simp)⟩
    have hedge : IsEdge S w (w ++ c₂ :: r) :=
      isEdge_iff_parentNode.mpr ⟨isSuffixTreeNode_iff.mpr (Or.inr (Or.inr hwt_leaf)), hpar⟩
    have hmem : (a, c₂) ∈ netOccPairs S w := by
      rw [mem_netOccPairs_iff_suffixTree hS]
      refine ⟨hint, ⟨c₂ :: r, by simp, rfl, haxEq ▸ hsoft, haxEq ▸ haxLeaf⟩,
        ⟨w ++ c₂ :: r, outEdgeChar_iff.mpr ⟨hedge, hwc₂⟩, hwt_leaf⟩⟩
    exact ⟨hmem, List.cons_prefix_cons.mpr ⟨rfl, hvPre⟩⟩

/-- **Sharp Type (iii)-2 Lemma (`main.tex:1055-1064`, unified across `z = ⊥` and `z ≠ ⊥`)**:
`(c₁, c₂)` is a Type (iii)-2 lost pair at `w` iff `typeIII2Cond S a w` holds with witness
`(v, ax, c₁)` and `c₂` is the first character of the edge from `w` to `ax` (`w ++ [c₂] <+: ax`). -/
theorem type_iii_2_iff {sentinel : α} {S w : List α} {a c₁ c₂ : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel) :
    ((c₁, c₂) ∈ netOccPairs S w ∧ w ++ [c₂] <+: a :: S) ↔
      (∃ v ax, lowestWeinerAncestor S a = some v ∧
        IsSoftWeinerLink S a v ax ∧ IsLeafNode S ax ∧
        parentNode S ax = some w ∧ w ++ [c₂] <+: ax ∧
        c₁ :: ax <:+ S ∧ weinerLink S c₁ w = some (c₁ :: ax)) := by
  constructor
  · rintro ⟨hmem, hpre⟩
    obtain ⟨hrep, h1, ha1, hb1⟩ := mem_netOccPairs_iff.mp hmem
    obtain ⟨hint, ⟨t, htne, hthead, hsoft_c₁, hdleaf⟩, ⟨ax, hout, haxLeaf⟩⟩ :=
      (mem_netOccPairs_iff_suffixTree hS).mp hmem
    obtain ⟨hedge, hwc₂_ax⟩ := outEdgeChar_iff.mp hout
    have hpar : parentNode S ax = some w := (isEdge_iff_parentNode.mp hedge).2
    have hocc_a : 0 < occ S [a] := by
      have ha_pre : [a] <+: w ++ [c₂] :=
        prefix_of_prefix_le' (show [a] <+: a :: S from ⟨S, rfl⟩) hpre (by simp)
      have := occ_le_of_prefix (S := S) ha_pre; omega
    cases hv : lowestWeinerAncestor S a with
    | none => exact absurd ((lowestWeinerAncestor_eq_none_iff hS).mp hv) (by omega)
    | some v =>
      obtain ⟨hvPre, hvOcc, hvMax⟩ := (lowestWeinerAncestor_eq_some_iff hS ha).mp hv
      have hwc₂_av : w ++ [c₂] <+: a :: v := by
        by_cases hw0 : w = []
        · subst hw0
          have hc₂a : c₂ = a := (List.cons_prefix_cons.mp hpre).1
          subst c₂; exact ⟨v, rfl⟩
        · obtain ⟨c, z, rfl⟩ := List.exists_cons_of_ne_nil hw0
          have hca : c = a := (List.cons_prefix_cons.mp hpre).1
          subst c
          have hzc₂_S : z ++ [c₂] <+: S := (List.cons_prefix_cons.mp hpre).2
          have hpos : 0 < occ S (a :: (z ++ [c₂])) := by
            simpa only [List.cons_append] using (by omega : 0 < occ S (a :: z ++ [c₂]))
          exact List.cons_prefix_cons.mpr ⟨rfl, hvMax (z ++ [c₂]) hzc₂_S hpos⟩
      have hocc_av1 : occ S (a :: v) = 1 := by
        have := occ_le_of_prefix (S := S) hwc₂_av; omega
      obtain ⟨i, hi, hav_i⟩ := occ_pos_iff.mp hvOcc
      have hax_eq_i : ax = S.drop i :=
        eq_drop_of_isLeafNode haxLeaf hb1 hi hwc₂_ax (hwc₂_av.trans hav_i)
      have hav_ax : a :: v <+: ax := hax_eq_i ▸ hav_i
      have hvNode : IsSuffixTreeNode S v :=
        isSuffixTreeNode_iff.mpr (Or.inr (Or.inl (isInternalBranchingNode_of_lowestWeinerAncestor
          hS ha hv)))
      have hloc_av := locus_eq_leaf_of_occ_one haxLeaf (List.cons_ne_nil a v) hocc_av1 hav_ax
      have hsoft_av : IsSoftWeinerLink S a v ax := by
        rw [isSoftWeinerLink_iff]
        obtain ⟨hN, hP, hM⟩ := locus_eq_some_iff.mp hloc_av
        refine ⟨weinerLink_eq_some_iff.mpr ⟨hvNode, hN, hP, hM⟩, fun hEq => ?_⟩
        have hvInt := isInternalBranchingNode_of_lowestWeinerAncestor hS ha hv
        obtain ⟨hsuf, _⟩ := isLeafNode_iff.mp haxLeaf
        rw [hEq] at hsuf
        by_cases hv0 : v = []
        · subst hv0
          obtain ⟨T, hST, _⟩ := endsWithUniqueSentinel_iff.mp hS
          obtain ⟨p, hp⟩ := hsuf
          have hlast := congrArg List.getLast? (hp.trans hST)
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a []),
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil sentinel []),
            List.getLast?_singleton, List.getLast?_singleton] at hlast
          exact ha (Option.some.inj hlast)
        · have hvsuf : v <:+ S := (List.suffix_cons a v).trans hsuf
          have hv1 := hS.occ_eq_one_of_suffix hvsuf hv0
          have hv2 : 2 ≤ occ S v :=
            (isInternalBranchingNode_iff.mp hvInt).trans (card_rightExt_le_occ S v)
          omega
      obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil htne
      simp only [List.head?_cons, Option.some.injEq] at hthead
      subst c
      have hwt_leaf : IsLeafNode S (w ++ c₂ :: r) :=
        isLeafNode_iff.mpr
          ⟨(List.suffix_cons c₁ _).trans (isLeafNode_iff.mp hdleaf).1,
            List.append_ne_nil_of_right_ne_nil w (by simp)⟩
      have hwt_eq_ax : w ++ c₂ :: r = ax :=
        eq_of_isLeafNode_prefix_occ_one hwt_leaf haxLeaf hb1
          ⟨r, by rw [List.append_assoc, List.singleton_append]⟩ hwc₂_ax
      have hc₁ax_suf : c₁ :: ax <:+ S := by
        rw [← hwt_eq_ax]; exact (isLeafNode_iff.mp hdleaf).1
      have hwlink_c₁ : weinerLink S c₁ w = some (c₁ :: ax) := by
        rw [← hwt_eq_ax]; exact (isSoftWeinerLink_iff.mp hsoft_c₁).1
      exact ⟨v, ax, rfl, hsoft_av, haxLeaf, hpar, hwc₂_ax, hc₁ax_suf, hwlink_c₁⟩
  · rintro ⟨v, ax, hv, hsoft, haxLeaf, hpar, hwc₂_ax, hc₁ax_suf, hwlink_c₁⟩
    obtain ⟨hvPre, hvOcc, _⟩ := (lowestWeinerAncestor_eq_some_iff hS ha).mp hv
    obtain ⟨hwlink_a, _⟩ := isSoftWeinerLink_iff.mp hsoft
    obtain ⟨_, haxNode, hav_ax, haxMin⟩ := weinerLink_eq_some_iff.mp hwlink_a
    obtain ⟨hwNode, hw_ax, hw_ne, _⟩ := parentNode_eq_some_iff.mp hpar
    have haOcc : 0 < occ S [a] :=
      (occ_le_of_prefix (S := S) (show [a] <+: a :: v from ⟨v, rfl⟩)).trans' hvOcc
    have hint : IsInternalBranchingNode S w := by
      rcases isSuffixTreeNode_iff.mp hwNode with rfl | h | hleaf
      · rw [isInternalBranchingNode_iff]
        have ha_mem : a ∈ rightExt S [] := by
          rw [mem_rightExt_iff, List.nil_append]; exact haOcc
        have hs_mem : sentinel ∈ rightExt S [] := by
          rw [mem_rightExt_iff]
          obtain ⟨T, hST, _⟩ := endsWithUniqueSentinel_iff.mp hS
          exact occ_pos_of_isInfix (by simp) ⟨T, [], by simpa using hST.symm⟩
        have hsub : ({a, sentinel} : Finset α) ⊆ rightExt S [] := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [← Finset.card_pair ha]; exact Finset.card_le_card hsub
      · exact h
      · exfalso
        obtain ⟨hsuf, hne⟩ := isLeafNode_iff.mp hleaf
        exact hw_ne (eq_of_isLeafNode_prefix_occ_one hleaf haxLeaf
          (hS.occ_eq_one_of_suffix hsuf hne) List.prefix_rfl hw_ax)
    have hw_lt_av : w.length < (a :: v).length := by
      by_contra hge
      have hav_w : a :: v <+: w := prefix_of_prefix_le' hav_ax hw_ax (by omega)
      have hax_w : ax <+: w := haxMin w hwNode hav_w
      exact hw_ne (hw_ax.eq_of_length (Nat.le_antisymm hw_ax.length_le hax_w.length_le))
    have hwc₂_av : w ++ [c₂] <+: a :: v :=
      prefix_of_prefix_le' hwc₂_ax hav_ax
        (by simp only [List.length_append, List.length_singleton]; omega)
    have hwc₂_aS : w ++ [c₂] <+: a :: S :=
      hwc₂_av.trans (List.cons_prefix_cons.mpr ⟨rfl, hvPre⟩)
    have ⟨r, hr⟩ := hwc₂_ax
    have haxEq : ax = w ++ c₂ :: r := by
      rw [← hr, List.append_assoc, List.singleton_append]
    have hc₁ax_leaf : IsLeafNode S (c₁ :: ax) :=
      isLeafNode_iff.mpr ⟨hc₁ax_suf, List.cons_ne_nil c₁ ax⟩
    have hsoft_c₁ : IsSoftWeinerLink S c₁ w (c₁ :: ax) := by
      rw [isSoftWeinerLink_iff]
      refine ⟨hwlink_c₁, fun hEq => hw_ne (List.cons.inj hEq).2.symm⟩
    have hedge : IsEdge S w ax := isEdge_iff_parentNode.mpr ⟨haxNode, hpar⟩
    have hmem : (c₁, c₂) ∈ netOccPairs S w := by
      rw [mem_netOccPairs_iff_suffixTree hS]
      refine ⟨hint, ⟨c₂ :: r, by simp, rfl, ?_, ?_⟩,
        ⟨ax, outEdgeChar_iff.mpr ⟨hedge, hwc₂_ax⟩, haxLeaf⟩⟩
      · simpa only [haxEq, List.cons_append] using hsoft_c₁
      · simpa only [haxEq, List.cons_append] using hc₁ax_leaf
    exact ⟨hmem, hwc₂_aS⟩

/-! ### Mutual exclusions and master exact net-frequency update theorem -/

/-- Type (i) and Type (ii) are mutually exclusive on every string `w`. -/
theorem typeI_not_typeII {S w : List α} {a : α}
    (hI : typeICond S a w) : ¬ typeIICond S a w := by
  rintro ⟨v, ax, _, hsoft, _, rfl⟩
  obtain ⟨hpar, _⟩ := hI
  have hwNode : IsSuffixTreeNode S (a :: v) := (parentNode_eq_some_iff.mp hpar).1
  obtain ⟨hwlink, hne⟩ := isSoftWeinerLink_iff.mp hsoft
  obtain ⟨_, _, hav_ax, haxMin⟩ := weinerLink_eq_some_iff.mp hwlink
  have hax_av : ax <+: a :: v := haxMin (a :: v) hwNode List.prefix_rfl
  exact hne (hax_av.eq_of_length (Nat.le_antisymm hax_av.length_le hav_ax.length_le))

/-- Type (i) and Type (iii)-1 are mutually exclusive on every string `w`. -/
theorem typeI_not_typeIII1 {S w : List α} {a : α}
    (hI : typeICond S a w) : ¬ typeIII1Cond S a w := by
  rintro ⟨_, ax, hsoft, _, _⟩
  have hwlink := (isSoftWeinerLink_iff.mp hsoft).1
  rw [hI.2] at hwlink; simp at hwlink

/-- Type (i) and Type (iii)-2 are mutually exclusive on every string `w`. -/
theorem typeI_not_typeIII2 {sentinel : α} {S w : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hI : typeICond S a w) : ¬ typeIII2Cond S a w := by
  rintro ⟨v, ax, hv, hsoft, _, hpar_ax, _⟩
  obtain ⟨hpar_S, hnone⟩ := hI
  obtain ⟨hvPre, hvOcc, _⟩ := (lowestWeinerAncestor_eq_some_iff hS ha).mp hv
  have hvNode : IsSuffixTreeNode S v :=
    isSuffixTreeNode_iff.mpr (Or.inr (Or.inl (isInternalBranchingNode_of_lowestWeinerAncestor
      hS ha hv)))
  have hvNeS : v ≠ S := by
    intro hEq; subst hEq
    obtain ⟨i, _, hpre⟩ := occ_pos_iff.mp hvOcc
    have h := hpre.length_le; rw [List.length_cons, List.length_drop] at h; omega
  obtain ⟨hwNode, hwPre, _, hwMax⟩ := parentNode_eq_some_iff.mp hpar_S
  have hv_le_w : v.length ≤ w.length := by
    by_contra hgt
    have hw_v : w <+: v := prefix_of_prefix_le' hwPre hvPre (by omega)
    rcases hwMax v hvNode hw_v hvPre with hEq | hEq
    · have := congrArg List.length hEq; omega
    · exact hvNeS hEq
  have hparEq := parentNode_of_soft_weinerLink hS ha hv hsoft
  rw [hpar_ax] at hparEq
  have hwEq := Option.some.inj hparEq
  cases hz : lowestHardWeinerAncestor S a with
  | none =>
    rw [hz] at hwEq; simp only at hwEq; subst w
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hv_le_w)
    subst hv0
    have hdef := (weinerLink_isSome_iff (S := S) (a := a) (v := [])).mpr ⟨hwNode, hvOcc⟩
    rw [hnone] at hdef; simp at hdef
  | some z =>
    rw [hz] at hwEq; simp only at hwEq; subst w
    obtain ⟨hwlink, _⟩ := isSoftWeinerLink_iff.mp hsoft
    obtain ⟨_, _, hav_ax, haxMin⟩ := weinerLink_eq_some_iff.mp hwlink
    obtain ⟨_, hw_ax, hw_ne_ax, _⟩ := parentNode_eq_some_iff.mp hpar_ax
    have hw_lt_av : (a :: z).length < (a :: v).length := by
      by_contra hge
      have hav_w : a :: v <+: a :: z := prefix_of_prefix_le' hav_ax hw_ax (by omega)
      have hax_w : ax <+: a :: z := haxMin (a :: z) hwNode hav_w
      exact hw_ne_ax (hw_ax.eq_of_length (Nat.le_antisymm hw_ax.length_le hax_w.length_le))
    have hlenEq : v.length = (a :: z).length := by
      simp only [List.length_cons] at hw_lt_av hv_le_w ⊢; omega
    have hvw : v = a :: z :=
      (prefix_of_prefix_le' hvPre hwPre (le_of_eq hlenEq)).eq_of_length hlenEq
    have hdef := (weinerLink_isSome_iff (S := S) (a := a) (v := a :: z)).mpr
      ⟨hwNode, hvw ▸ hvOcc⟩
    rw [hnone] at hdef; simp at hdef

/-- Type (ii) and Type (iii)-1 are mutually exclusive on every string `w`. -/
theorem typeII_not_typeIII1 {sentinel : α} {S w : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hII : typeIICond S a w) : ¬ typeIII1Cond S a w := by
  rintro ⟨hwV, _⟩
  obtain ⟨v, ax, _, hsoft, hleaf, rfl⟩ := hII
  have h1 := occ_eq_one_of_soft_leaf hS hsoft hleaf
  have h2 : 2 ≤ occ S (a :: v) :=
    (isInternalBranchingNode_iff.mp
      (isInternalBranchingNode_of_lowestWeinerAncestor hS ha hwV)).trans
      (card_rightExt_le_occ S (a :: v))
  omega

/-- Type (ii) and Type (iii)-2 are mutually exclusive on every string `w`. -/
theorem typeII_not_typeIII2 {S w : List α} {a : α}
    (hII : typeIICond S a w) : ¬ typeIII2Cond S a w := by
  rintro ⟨_, _, _, _, _, hpar, _⟩
  obtain ⟨v, ax, _, hsoft, _, rfl⟩ := hII
  have hwNode : IsSuffixTreeNode S (a :: v) := (parentNode_eq_some_iff.mp hpar).1
  obtain ⟨hwlink, hne⟩ := isSoftWeinerLink_iff.mp hsoft
  obtain ⟨_, _, hav_ax, haxMin⟩ := weinerLink_eq_some_iff.mp hwlink
  have hax_av : ax <+: a :: v := haxMin (a :: v) hwNode List.prefix_rfl
  exact hne (hax_av.eq_of_length (Nat.le_antisymm hax_av.length_le hav_ax.length_le))

/-- Exact cardinality of gained pairs `Φ_{aS}(w) \ Φ_S(w)`. -/
theorem card_netOccPairs_cons_sdiff {sentinel : α} {S w : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel) :
    (netOccPairs (a :: S) w \ netOccPairs S w).card =
      @ite ℕ (typeICond S a w) (Classical.propDecidable _) 1 0 +
        @ite ℕ (typeIICond S a w) (Classical.propDecidable _) 1 0 := by
  by_cases hI : typeICond S a w
  · have hnotII := typeI_not_typeII hI
    simp only [hI, hnotII, ↓reduceIte, Nat.add_zero]
    obtain ⟨_, huPre, huNe, _⟩ := parentNode_eq_some_iff.mp hI.1
    obtain ⟨b, hub⟩ := exists_next_char_of_proper_prefix huPre huNe
    have hEq : netOccPairs (a :: S) w \ netOccPairs S w = {(a, b)} := by
      ext ⟨c₁, c₂⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton, Prod.mk.injEq,
        mem_netOccPairs_cons_diff_iff hS ha]
      constructor
      · rintro (⟨_, rfl, hpre⟩ | ⟨v, ax, hv, hsoft, hleaf, rfl, _, _⟩)
        · exact ⟨rfl, eq_char_of_prefix_append_singleton hpre hub⟩
        · exact absurd ⟨v, ax, hv, hsoft, hleaf, rfl⟩ hnotII
      · rintro ⟨rfl, rfl⟩
        exact Or.inl ⟨hI, rfl, hub⟩
    rw [hEq, Finset.card_singleton]
  · by_cases hII : typeIICond S a w
    · simp only [hI, hII, ↓reduceIte, Nat.zero_add]
      obtain ⟨v, ax, hv, hsoft, hleaf, rfl⟩ := hII
      obtain ⟨hwlink, hne_av⟩ := isSoftWeinerLink_iff.mp hsoft
      obtain ⟨_, _, hav_ax, _⟩ := weinerLink_eq_some_iff.mp hwlink
      obtain ⟨c, hc⟩ := exists_next_char_of_proper_prefix hav_ax hne_av.symm
      have hax_suf_aS : ax <:+ a :: S := (isLeafNode_iff.mp hleaf).1.trans (List.suffix_cons a S)
      have hax_ne_aS : ax ≠ a :: S := by
        intro hEq; have hle := (isLeafNode_iff.mp hleaf).1.length_le; rw [hEq] at hle; simp at hle
      obtain ⟨d, hd⟩ := exists_pred_char_of_proper_suffix hax_suf_aS hax_ne_aS
      have hEq : netOccPairs (a :: S) (a :: v) \ netOccPairs S (a :: v) = {(d, c)} := by
        ext ⟨c₁, c₂⟩
        rw [Finset.mem_sdiff, Finset.mem_singleton, Prod.mk.injEq,
          mem_netOccPairs_cons_diff_iff hS ha]
        constructor
        · rintro (⟨hI', _, _⟩ | ⟨v', ax', hv', hsoft', _, hveq, hc₁, hc₂⟩)
          · exact absurd hI' hI
          · have hvEq : v' = v := (List.cons.inj hveq).2.symm
            subst hvEq
            have haxEq : ax' = ax :=
              Option.some.inj ((isSoftWeinerLink_iff.mp hsoft').1.symm.trans hwlink)
            subst haxEq
            exact ⟨unique_pred_char_of_suffix hc₁ hd, eq_char_of_prefix_append_singleton hc₂ hc⟩
        · rintro ⟨rfl, rfl⟩
          exact Or.inr ⟨v, ax, hv, hsoft, hleaf, rfl, hd, hc⟩
      rw [hEq, Finset.card_singleton]
    · simp only [hI, hII, ↓reduceIte, Nat.add_zero]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      rintro ⟨c₁, c₂⟩ hmem
      rw [Finset.mem_sdiff, mem_netOccPairs_cons_diff_iff hS ha] at hmem
      rcases hmem with ⟨hI', _, _⟩ | ⟨v, ax, hv, hsoft, hleaf, rfl, _, _⟩
      · exact hI hI'
      · exact hII ⟨v, ax, hv, hsoft, hleaf, rfl⟩

/-- Exact cardinality of lost pairs `Φ_S(w) \ Φ_{aS}(w)`. -/
theorem card_netOccPairs_sdiff_cons {sentinel : α} {S w : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel) :
    (netOccPairs S w \ netOccPairs (a :: S) w).card =
      @ite ℕ (typeIII1Cond S a w) (Classical.propDecidable _) 1 0 +
        @ite ℕ (typeIII2Cond S a w) (Classical.propDecidable _) 1 0 := by
  classical
  set L1 := (netOccPairs S w).filter fun p => p.1 :: w <+: a :: S
  set L2 := (netOccPairs S w).filter fun p => w ++ [p.2] <+: a :: S
  have hunion : netOccPairs S w \ netOccPairs (a :: S) w = L1 ∪ L2 := by
    ext ⟨c₁, c₂⟩
    simp only [L1, L2, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
      mem_netOccPairs_diff_cons_iff_or]
    tauto
  have hdisj : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]
    rintro ⟨c₁, c₂⟩ h1 h2
    simp only [L1, L2, Finset.mem_filter] at h1 h2
    exact not_type_iii_both_for_pair h1.1 ⟨h1.2, h2.2⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcard1 : L1.card = if typeIII1Cond S a w then 1 else 0 := by
    by_cases h1 : typeIII1Cond S a w
    · simp only [h1, ↓reduceIte]
      obtain ⟨hv, ax, hsoft, hleaf, hpar⟩ := h1
      obtain ⟨_, hw_x, hw_ne_x, _⟩ := parentNode_eq_some_iff.mp hpar
      obtain ⟨c, hc⟩ := exists_next_char_of_proper_prefix hw_x hw_ne_x
      have hEq : L1 = {(a, c)} := by
        ext ⟨c₁, c₂⟩
        simp only [L1, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq,
          type_iii_1_iff hS ha]
        constructor
        · rintro ⟨_, rfl, ax', hsoft', _, _, hc₂⟩
          have haxEq : ax' = ax := Option.some.inj
            ((isSoftWeinerLink_iff.mp hsoft').1.symm.trans (isSoftWeinerLink_iff.mp hsoft).1)
          subst haxEq
          exact ⟨rfl, eq_char_of_prefix_append_singleton hc₂ hc⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨hv, rfl, ax, hsoft, hleaf, hpar, hc⟩
      rw [hEq, Finset.card_singleton]
    · simp only [h1, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      rintro ⟨c₁, c₂⟩ hmem
      simp only [L1, Finset.mem_filter, type_iii_1_iff hS ha] at hmem
      obtain ⟨hv, _, ax, hsoft, hleaf, hpar, _⟩ := hmem
      exact h1 ⟨hv, ax, hsoft, hleaf, hpar⟩
  have hcard2 : L2.card = if typeIII2Cond S a w then 1 else 0 := by
    by_cases h2 : typeIII2Cond S a w
    · simp only [h2, ↓reduceIte]
      obtain ⟨v, ax, hv, hsoft, hleaf, hpar, d, hd, hwlink_d⟩ := h2
      obtain ⟨_, hw_ax, hw_ne_ax, _⟩ := parentNode_eq_some_iff.mp hpar
      obtain ⟨e, he⟩ := exists_next_char_of_proper_prefix hw_ax hw_ne_ax
      have hEq : L2 = {(d, e)} := by
        ext ⟨c₁, c₂⟩
        simp only [L2, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq,
          type_iii_2_iff hS ha]
        constructor
        · rintro ⟨v', ax', hv', hsoft', _, _, hc₂, hc₁, _⟩
          have hvEq : v' = v := Option.some.inj (hv'.symm.trans hv)
          subst hvEq
          have haxEq : ax' = ax := Option.some.inj
            ((isSoftWeinerLink_iff.mp hsoft').1.symm.trans (isSoftWeinerLink_iff.mp hsoft).1)
          subst haxEq
          exact ⟨unique_pred_char_of_suffix hc₁ hd, eq_char_of_prefix_append_singleton hc₂ he⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨v, ax, hv, hsoft, hleaf, hpar, he, hd, hwlink_d⟩
      rw [hEq, Finset.card_singleton]
    · simp only [h2, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      rintro ⟨c₁, c₂⟩ hmem
      simp only [L2, Finset.mem_filter, type_iii_2_iff hS ha] at hmem
      obtain ⟨v, ax, hv, hsoft, hleaf, hpar, _, hd, hwlink_d⟩ := hmem
      exact h2 ⟨v, ax, hv, hsoft, hleaf, hpar, c₁, hd, hwlink_d⟩
  rw [hcard1, hcard2]

/-- **Master Exact Online Net-Frequency Update Identity**: for every sentinel-terminated string `S`,
character `a ≠ sentinel`, and substring `w`,
`φ_{aS}(w) + [Type (iii)-1] + [Type (iii)-2] = φ_S(w) + [Type (i)] + [Type (ii)]`. -/
theorem netFreq_cons_add_eq {sentinel : α} {S w : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel) :
    netFreq (a :: S) w +
        @ite ℕ (typeIII1Cond S a w) (Classical.propDecidable _) 1 0 +
        @ite ℕ (typeIII2Cond S a w) (Classical.propDecidable _) 1 0 =
      netFreq S w +
        @ite ℕ (typeICond S a w) (Classical.propDecidable _) 1 0 +
        @ite ℕ (typeIICond S a w) (Classical.propDecidable _) 1 0 := by
  set A := netOccPairs (a :: S) w
  set B := netOccPairs S w
  have h1 : A.card + (B \ A).card = B.card + (A \ B).card := by
    have hA : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
    have hB : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at hB
    omega
  rw [Nat.add_assoc, Nat.add_assoc, netFreq_eq_card, netFreq_eq_card,
    ← card_netOccPairs_sdiff_cons hS ha, ← card_netOccPairs_cons_sdiff hS ha]
  omega

/-- Each of the four update conditions (`typeICond`, `typeIICond`, `typeIII1Cond`, `typeIII2Cond`)
holds for at most ONE string `w`, so at most 4 strings have `φ_{aS}(w) ≠ φ_S(w)`. -/
theorem typeICond_unique {S w₁ w₂ : List α} {a : α}
    (h₁ : typeICond S a w₁) (h₂ : typeICond S a w₂) : w₁ = w₂ :=
  Option.some.inj (h₁.1.symm.trans h₂.1)

/-- `typeIICond` holds for at most one string `w` (namely `a :: v`). -/
theorem typeIICond_unique {S w₁ w₂ : List α} {a : α}
    (h₁ : typeIICond S a w₁) (h₂ : typeIICond S a w₂) : w₁ = w₂ := by
  obtain ⟨v₁, _, hv₁, _, _, rfl⟩ := h₁
  obtain ⟨v₂, _, hv₂, _, _, rfl⟩ := h₂
  rw [Option.some.inj (hv₁.symm.trans hv₂)]

/-- `typeIII1Cond` holds for at most one string `w` (namely `v`). -/
theorem typeIII1Cond_unique {S w₁ w₂ : List α} {a : α}
    (h₁ : typeIII1Cond S a w₁) (h₂ : typeIII1Cond S a w₂) : w₁ = w₂ :=
  Option.some.inj (h₁.1.symm.trans h₂.1)

/-- `typeIII2Cond` holds for at most one string `w` (namely `parentNode S ax`). -/
theorem typeIII2Cond_unique {S w₁ w₂ : List α} {a : α}
    (h₁ : typeIII2Cond S a w₁) (h₂ : typeIII2Cond S a w₂) : w₁ = w₂ := by
  obtain ⟨v₁, ax₁, hv₁, hsoft₁, _, hpar₁, _⟩ := h₁
  obtain ⟨v₂, ax₂, hv₂, hsoft₂, _, hpar₂, _⟩ := h₂
  have hvEq : v₁ = v₂ := Option.some.inj (hv₁.symm.trans hv₂)
  subst hvEq
  have haxEq : ax₁ = ax₂ := Option.some.inj
    ((isSoftWeinerLink_iff.mp hsoft₁).1.symm.trans (isSoftWeinerLink_iff.mp hsoft₂).1)
  subst haxEq
  exact Option.some.inj (hpar₁.symm.trans hpar₂)

/-- Every string `w` whose net frequency changes between `S` and `a :: S` satisfies one of the
four update conditions (and hence there are at most 4 such strings). -/
theorem update_cond_of_netFreq_ne {sentinel : α} {S w : List α} {a : α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hne : netFreq (a :: S) w ≠ netFreq S w) :
    typeICond S a w ∨ typeIICond S a w ∨ typeIII1Cond S a w ∨ typeIII2Cond S a w := by
  classical
  have h := netFreq_cons_add_eq hS ha (w := w)
  by_contra hnone
  push Not at hnone
  obtain ⟨h1, h2, h3, h4⟩ := hnone
  simp only [h1, h2, h3, h4, ↓reduceIte, Nat.add_zero] at h
  exact hne h

end Papers.arxiv_2410_06837
