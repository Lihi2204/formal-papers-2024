module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaru Kikuchi, Shunsuke Inenaga,
   "All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings", arXiv:2407.17814,
   https://arxiv.org/abs/2407.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17814.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Infix

/-!
# Weiner Suffix Tree Specification, Observation 2, and Deletion Boundary Note (Sections 3.4 & 6)

Mathematical specification of the generalized Weiner suffix tree `STree(𝒮)` for an indexed active
string set `𝒮 : ActiveSet α` from Sections 3.4 and 6 of Masaru Kikuchi and Shunsuke Inenaga,
*All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings* (`arXiv:2407.17814`,
`main.tex`, lines 557–617 and 852–938).

## Main definitions

* `IsActiveSubstr`, `IsActiveSuffix`, `IsActiveTrieNode`, `IsActiveComTrieNode`, `activeDes`:
  substring, suffix, trie, compacted trie, and `des` predicates on `ActiveSet α`.
* `IsSTreeBranching`, `IsSTreeNode`, `streeNodes`: the Weiner suffix tree node set
  `{[]} ∪ Suffix(𝒮) ∪ Branching(Substr(𝒮))` (`main.tex:559–604`).
* `streeInducedTrieNodes`: the induced tree of `STree(𝒮)` consisting of the paths spelling out
  the strings in `𝒮` (`main.tex:861–868`).
* `activeSufCount`: multiplicity of active strings having `w` as a suffix.

## Main results

* `isSTreeNode_tail`: suffix-link closure (`a :: w ∈ STree(𝒮) → w ∈ STree(𝒮)`, `main.tex:570`).
* `card_streeNodes_le`: `|V(STree(𝒮))| ≤ 2 ‖𝒮‖ + 1` (`main.tex:594`).
* `obs_suffix_tree_induced`: **Observation 2** (`sec:suffix_tree_induced`, `main.tex:861–868`) —
  `ComTrie(𝒮) ⊆ streeInducedTrieNodes(𝒮) ⊆ Trie(𝒮)` and `des(w) = des(v)` on every compacted-trie
  edge split (`main.tex:880–888`).
* `stree_deletion_proper_suffix_counterexample`: Case-1 formalization note (`main.tex:907–916`)
  showing on `{"ab", "bb"}` over `Fin 2` that the literal stopping threshold `p = min{r, t}` can
  remove a proper suffix of a remaining string, together with the sharp `activeSufCount`-based
  persistence characterization `isSTreeNode_erase_iff`.
-/

public section

namespace Papers.arxiv_2407_17814

section ActiveSuffixTree

variable {α : Type*}

/-- Substrings of an active set `S : ActiveSet α` (including `[]`). -/
@[expose] def IsActiveSubstr (S : ActiveSet α) (w : List α) : Prop :=
  w = [] ∨ ∃ j ∈ S.ids, w <:+: S.strOf j

/-- Suffixes of an active set `S : ActiveSet α`. -/
@[expose] def IsActiveSuffix (S : ActiveSet α) (w : List α) : Prop :=
  ∃ j ∈ S.ids, w <:+ S.strOf j

/-- Prefixes of an active set `S : ActiveSet α` (nodes of `Trie(S)`). -/
@[expose] def IsActiveTrieNode (S : ActiveSet α) (w : List α) : Prop :=
  w = [] ∨ ∃ j ∈ S.ids, w <+: S.strOf j

/-- Branching nodes of `Trie(S)`. -/
@[expose] def IsActiveTrieBranching (S : ActiveSet α) (w : List α) : Prop :=
  ∃ c₁ c₂ : α, c₁ ≠ c₂ ∧ IsActiveTrieNode S (w ++ [c₁]) ∧ IsActiveTrieNode S (w ++ [c₂])

/-- Nodes of `ComTrie(S)` for an active set `S : ActiveSet α`. -/
@[expose] def IsActiveComTrieNode (S : ActiveSet α) (w : List α) : Prop :=
  w = [] ∨ (∃ j ∈ S.ids, S.strOf j = w) ∨ IsActiveTrieBranching S w

/-- Branching nodes of `STree(S)`: substrings with at least two distinct right-extensions. -/
@[expose] def IsSTreeBranching (S : ActiveSet α) (w : List α) : Prop :=
  ∃ c₁ c₂ : α, c₁ ≠ c₂ ∧ IsActiveSubstr S (w ++ [c₁]) ∧ IsActiveSubstr S (w ++ [c₂])

/-- Nodes of the Weiner suffix tree `STree(S)` (`main.tex:559–604`):
root `[]`, all suffixes in `Suffix(S)`, and all branching substrings. -/
@[expose] def IsSTreeNode (S : ActiveSet α) (w : List α) : Prop :=
  w = [] ∨ IsActiveSuffix S w ∨ IsSTreeBranching S w

theorem isActiveTrieNode_iff {S : ActiveSet α} {w : List α} :
    IsActiveTrieNode S w ↔ w = [] ∨ ∃ j ∈ S.ids, w <+: S.strOf j := Iff.rfl

theorem isActiveTrieBranching_iff {S : ActiveSet α} {w : List α} :
    IsActiveTrieBranching S w ↔
      ∃ c₁ c₂ : α, c₁ ≠ c₂ ∧ IsActiveTrieNode S (w ++ [c₁]) ∧ IsActiveTrieNode S (w ++ [c₂]) :=
  Iff.rfl

theorem isActiveComTrieNode_iff {S : ActiveSet α} {w : List α} :
    IsActiveComTrieNode S w ↔
      w = [] ∨ (∃ j ∈ S.ids, S.strOf j = w) ∨ IsActiveTrieBranching S w := Iff.rfl

theorem isSTreeBranching_iff {S : ActiveSet α} {w : List α} :
    IsSTreeBranching S w ↔
      ∃ c₁ c₂ : α, c₁ ≠ c₂ ∧ IsActiveSubstr S (w ++ [c₁]) ∧ IsActiveSubstr S (w ++ [c₂]) :=
  Iff.rfl

theorem isSTreeNode_iff {S : ActiveSet α} {w : List α} :
    IsSTreeNode S w ↔ w = [] ∨ IsActiveSuffix S w ∨ IsSTreeBranching S w := Iff.rfl

@[simp]
theorem isActiveTrieNode_empty_iff {w : List α} :
    IsActiveTrieNode (ActiveSet.empty (α := α)) w ↔ w = [] := by
  simp [IsActiveTrieNode]

@[simp]
theorem isActiveComTrieNode_empty_iff {w : List α} :
    IsActiveComTrieNode (ActiveSet.empty (α := α)) w ↔ w = [] := by
  simp [IsActiveComTrieNode, IsActiveTrieBranching]

theorem IsActiveSubstr.of_prefix {S : ActiveSet α} {u w : List α}
    (hw : IsActiveSubstr S w) (huw : u <+: w) : IsActiveSubstr S u := by
  rcases hw with rfl | ⟨j, hj, hinf⟩
  · exact Or.inl (List.prefix_nil.mp huw)
  · exact Or.inr ⟨j, hj, huw.isInfix.trans hinf⟩

theorem IsActiveSubstr.of_suffix {S : ActiveSet α} {u w : List α}
    (hw : IsActiveSubstr S w) (huw : u <:+ w) : IsActiveSubstr S u := by
  rcases hw with rfl | ⟨j, hj, hinf⟩
  · exact Or.inl (List.suffix_nil.mp huw)
  · exact Or.inr ⟨j, hj, huw.isInfix.trans hinf⟩

theorem IsActiveTrieNode.of_prefix {S : ActiveSet α} {u w : List α}
    (hw : IsActiveTrieNode S w) (huw : u <+: w) : IsActiveTrieNode S u := by
  rcases hw with rfl | ⟨j, hj, hp⟩
  · exact Or.inl (List.prefix_nil.mp huw)
  · exact Or.inr ⟨j, hj, huw.trans hp⟩

theorem IsActiveTrieNode.isActiveSubstr {S : ActiveSet α} {w : List α}
    (hw : IsActiveTrieNode S w) : IsActiveSubstr S w := by
  rcases hw with rfl | ⟨j, hj, hp⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, hj, hp.isInfix⟩

theorem IsActiveSuffix.isActiveSubstr {S : ActiveSet α} {w : List α}
    (hw : IsActiveSuffix S w) : IsActiveSubstr S w := by
  rcases hw with ⟨j, hj, hs⟩
  exact Or.inr ⟨j, hj, hs.isInfix⟩

theorem IsSTreeNode.isActiveSubstr {S : ActiveSet α} {w : List α}
    (hw : IsSTreeNode S w) : IsActiveSubstr S w := by
  rcases hw with rfl | hs | ⟨c₁, _, _, h1, _⟩
  · exact Or.inl rfl
  · exact hs.isActiveSubstr
  · exact h1.of_prefix (List.prefix_append w [c₁])

/-- **Suffix-link closure (`main.tex:570`)**: if `a :: w` is a node of `STree(S)`, then
`slink(a :: w) = w` is also a node of `STree(S)`. -/
theorem isSTreeNode_tail {S : ActiveSet α} {a : α} {w : List α}
    (h : IsSTreeNode S (a :: w)) : IsSTreeNode S w := by
  rcases h with h0 | ⟨j, hj, hs⟩ | ⟨c₁, c₂, hne, h1, h2⟩
  · simp at h0
  · exact Or.inr (Or.inl ⟨j, hj, (List.suffix_cons a w).trans hs⟩)
  · refine Or.inr (Or.inr ⟨c₁, c₂, hne, ?_, ?_⟩)
    · exact h1.of_suffix (by simp [List.cons_append])
    · exact h2.of_suffix (by simp [List.cons_append])

variable [DecidableEq α]

/-- All suffixes of a single string `s`, as a `Finset`. -/
def suffixesFinset (s : List α) : Finset (List α) :=
  (Finset.range (s.length + 1)).image fun k => s.drop k

theorem mem_suffixesFinset_iff {s w : List α} : w ∈ suffixesFinset s ↔ w <:+ s := by
  simp only [suffixesFinset, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨k, _, rfl⟩; exact List.drop_suffix k s
  · intro hw
    obtain ⟨p, hp⟩ := hw
    refine ⟨p.length, by rw [← hp]; simp, ?_⟩
    rw [← hp, List.drop_left]

/-- Non-empty suffixes of a single string `s`, of cardinality at most `|s|`. -/
theorem card_suffixesFinset_erase_nil (s : List α) :
    ((suffixesFinset s).erase []).card ≤ s.length := by
  have hnil : [] ∈ suffixesFinset s := mem_suffixesFinset_iff.mpr List.nil_suffix
  rw [Finset.card_erase_of_mem hnil]
  have hle : (suffixesFinset s).card ≤ s.length + 1 := by
    calc
      (suffixesFinset s).card ≤ (Finset.range (s.length + 1)).card := Finset.card_image_le
      _ = s.length + 1 := Finset.card_range _
  omega

/-- All substrings of a single string `s`, as a `Finset`. -/
def substrsFinset (s : List α) : Finset (List α) :=
  (suffixesFinset s).biUnion prefixesFinset

theorem mem_substrsFinset_iff {s w : List α} : w ∈ substrsFinset s ↔ w <:+: s := by
  simp only [substrsFinset, Finset.mem_biUnion, mem_suffixesFinset_iff, mem_prefixesFinset_iff]
  constructor
  · rintro ⟨t, ht, hwt⟩; exact hwt.isInfix.trans ht.isInfix
  · rintro ⟨p, q, rfl⟩
    exact ⟨w ++ q, ⟨p, by simp [List.append_assoc]⟩, List.prefix_append w q⟩

/-- Finite set of all substrings of `S : ActiveSet α` (including `[]`). -/
def activeSubstrs (S : ActiveSet α) : Finset (List α) :=
  Insert.insert [] (S.ids.biUnion fun j => substrsFinset (S.strOf j))

theorem mem_activeSubstrs_iff {S : ActiveSet α} {w : List α} :
    w ∈ activeSubstrs S ↔ IsActiveSubstr S w := by
  simp [activeSubstrs, IsActiveSubstr, mem_substrsFinset_iff]

/-- Finite set of all suffixes of `S : ActiveSet α`. -/
def activeSuffixes (S : ActiveSet α) : Finset (List α) :=
  S.ids.biUnion fun j => suffixesFinset (S.strOf j)

theorem mem_activeSuffixes_iff {S : ActiveSet α} {w : List α} :
    w ∈ activeSuffixes S ↔ IsActiveSuffix S w := by
  simp [activeSuffixes, IsActiveSuffix, mem_suffixesFinset_iff]

/-- Finite set of all prefixes (`Trie(S)` nodes) of `S : ActiveSet α`. -/
def activeTrieNodes (S : ActiveSet α) : Finset (List α) :=
  Insert.insert [] (S.ids.biUnion fun j => prefixesFinset (S.strOf j))

theorem mem_activeTrieNodes_iff {S : ActiveSet α} {w : List α} :
    w ∈ activeTrieNodes S ↔ IsActiveTrieNode S w := by
  simp [activeTrieNodes, IsActiveTrieNode, mem_prefixesFinset_iff]

/-- Multiplicity of active strings in `S` having `w` as a suffix (`sufCount`). -/
@[expose] def activeSufCount (S : ActiveSet α) (w : List α) : ℕ :=
  (S.ids.filter fun j => decide (w <:+ S.strOf j)).card

theorem activeSufCount_pos_iff {S : ActiveSet α} {w : List α} :
    0 < activeSufCount S w ↔ IsActiveSuffix S w := by
  simp [activeSufCount, Finset.card_pos, Finset.Nonempty, IsActiveSuffix]

/-- Finite set of characters right-extending `w` in `Substr(S)`. -/
def streeChildrenChars (S : ActiveSet α) (w : List α) : Finset α :=
  (activeSubstrs S).biUnion fun u =>
    if h : u.length = w.length + 1 ∧ w <+: u then {u[w.length]'(by omega)} else ∅

theorem mem_streeChildrenChars_iff {S : ActiveSet α} {w : List α} {a : α} :
    a ∈ streeChildrenChars S w ↔ IsActiveSubstr S (w ++ [a]) := by
  simp only [streeChildrenChars, Finset.mem_biUnion, mem_activeSubstrs_iff]
  constructor
  · rintro ⟨u, hu, ha⟩
    split_ifs at ha with h
    · rw [Finset.mem_singleton] at ha
      subst ha
      obtain ⟨t, rfl⟩ := h.2
      have ht : t.length = 1 := by simp only [List.length_append] at h; omega
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp ht
      simpa [List.getElem_append_right] using hu
    · simp at ha
  · intro h
    refine ⟨w ++ [a], h, ?_⟩
    have hcond : (w ++ [a]).length = w.length + 1 ∧ w <+: w ++ [a] :=
      ⟨by simp, List.prefix_append w [a]⟩
    simp [hcond]

theorem isSTreeBranching_iff_two_le_card {S : ActiveSet α} {w : List α} :
    IsSTreeBranching S w ↔ 2 ≤ (streeChildrenChars S w).card := by
  rw [show (2 : ℕ) ≤ (streeChildrenChars S w).card ↔ 1 < (streeChildrenChars S w).card by omega,
    Finset.one_lt_card_iff]
  constructor
  · rintro ⟨c₁, c₂, hne, h1, h2⟩
    exact ⟨c₁, c₂, mem_streeChildrenChars_iff.mpr h1, mem_streeChildrenChars_iff.mpr h2, hne⟩
  · rintro ⟨c₁, c₂, h1, h2, hne⟩
    exact ⟨c₁, c₂, hne, mem_streeChildrenChars_iff.mp h1, mem_streeChildrenChars_iff.mp h2⟩

/-- Finite set of all nodes of the Weiner suffix tree `STree(S)` (`main.tex:559–604`). -/
def streeNodes (S : ActiveSet α) : Finset (List α) :=
  (activeSubstrs S).filter fun w =>
    decide (w = [] ∨ w ∈ activeSuffixes S ∨ 2 ≤ (streeChildrenChars S w).card)

theorem mem_streeNodes_iff {S : ActiveSet α} {w : List α} :
    w ∈ streeNodes S ↔ IsSTreeNode S w := by
  simp only [streeNodes, Finset.mem_filter, mem_activeSubstrs_iff, decide_eq_true_eq,
    mem_activeSuffixes_iff, ← isSTreeBranching_iff_two_le_card]
  exact ⟨fun h => h.2, fun h => ⟨h.isActiveSubstr, h⟩⟩

/-- Finite set of `ComTrie(S)` nodes for `S : ActiveSet α`. -/
def activeComTrieNodes (S : ActiveSet α) : Finset (List α) :=
  (activeTrieNodes S).filter fun w =>
    decide (w = [] ∨ (∃ j ∈ S.ids, S.strOf j = w) ∨
      2 ≤ ((activeTrieNodes S).filter fun u => decide (u.length = w.length + 1 ∧ w <+: u)).card)

theorem mem_activeComTrieNodes_iff {S : ActiveSet α} {w : List α} :
    w ∈ activeComTrieNodes S ↔ IsActiveComTrieNode S w := by
  have hbr : ∀ w, IsActiveTrieBranching S w ↔
      2 ≤ ((activeTrieNodes S).filter fun u =>
        u.length = w.length + 1 ∧ w <+: u).card := by
    intro w
    have h2 : (2 : ℕ) ≤ ((activeTrieNodes S).filter fun u =>
        u.length = w.length + 1 ∧ w <+: u).card ↔
        1 < ((activeTrieNodes S).filter fun u =>
        u.length = w.length + 1 ∧ w <+: u).card := by omega
    rw [h2, Finset.one_lt_card_iff]
    constructor
    · rintro ⟨c₁, c₂, hne, h1, h2⟩
      refine ⟨w ++ [c₁], w ++ [c₂],
        Finset.mem_filter.mpr ⟨mem_activeTrieNodes_iff.mpr h1, by simp⟩,
        Finset.mem_filter.mpr ⟨mem_activeTrieNodes_iff.mpr h2, by simp⟩, ?_⟩
      intro heq
      have := List.append_cancel_left heq
      exact hne (List.cons.inj this).1
    · rintro ⟨u₁, u₂, hu₁, hu₂, hne⟩
      simp only [Finset.mem_filter, mem_activeTrieNodes_iff] at hu₁ hu₂
      obtain ⟨t₁, rfl⟩ := hu₁.2.2
      obtain ⟨t₂, rfl⟩ := hu₂.2.2
      have ht₁ : t₁.length = 1 := by simp only [List.length_append] at hu₁; omega
      have ht₂ : t₂.length = 1 := by simp only [List.length_append] at hu₂; omega
      obtain ⟨c₁, rfl⟩ := List.length_eq_one_iff.mp ht₁
      obtain ⟨c₂, rfl⟩ := List.length_eq_one_iff.mp ht₂
      exact ⟨c₁, c₂, fun hc => hne (hc ▸ rfl), hu₁.1, hu₂.1⟩
  simp only [activeComTrieNodes, Finset.mem_filter, mem_activeTrieNodes_iff, decide_eq_true_eq,
    ← hbr]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with rfl | ⟨j, hj, rfl⟩ | ⟨c₁, _, _, h1, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, hj, List.prefix_rfl⟩
    · exact h1.of_prefix (List.prefix_append w [c₁])

/-- Induced tree of `STree(S)` consisting only of the paths spelling out the strings in `S`
(`main.tex:861–868`). -/
def streeInducedTrieNodes (S : ActiveSet α) : Finset (List α) :=
  (streeNodes S).filter fun w => decide (w ∈ activeTrieNodes S)

theorem mem_streeInducedTrieNodes_iff {S : ActiveSet α} {w : List α} :
    w ∈ streeInducedTrieNodes S ↔ IsSTreeNode S w ∧ IsActiveTrieNode S w := by
  simp [streeInducedTrieNodes, mem_streeNodes_iff, mem_activeTrieNodes_iff]

/-- Shallowest descendant `des(v)` of `v ∈ Trie(S)` in `ComTrie(S)` for an active set `S`. -/
noncomputable def activeDes (S : ActiveSet α) (v : List α) : List α :=
  if h : ((activeComTrieNodes S).filter fun u => decide (v <+: u)).Nonempty then
    Classical.choose (((activeComTrieNodes S).filter fun u =>
      decide (v <+: u)).exists_min_image List.length h)
  else v

theorem activeDes_spec {S : ActiveSet α} {v : List α} (hv : IsActiveTrieNode S v) :
    IsActiveComTrieNode S (activeDes S v) ∧ v <+: activeDes S v ∧
    ∀ w, IsActiveComTrieNode S w → v <+: w → (activeDes S v).length ≤ w.length := by
  have hne : ((activeComTrieNodes S).filter fun u => decide (v <+: u)).Nonempty := by
    rcases hv with rfl | ⟨j, hj, hvp⟩
    · exact ⟨[], Finset.mem_filter.mpr ⟨mem_activeComTrieNodes_iff.mpr (Or.inl rfl), by simp⟩⟩
    · exact ⟨S.strOf j, Finset.mem_filter.mpr
        ⟨mem_activeComTrieNodes_iff.mpr (Or.inr (Or.inl ⟨j, hj, rfl⟩)), by simp [hvp]⟩⟩
  unfold activeDes
  simp only [hne, ↓reduceDIte]
  have hspec := Classical.choose_spec
    (((activeComTrieNodes S).filter fun u => decide (v <+: u)).exists_min_image List.length hne)
  have hm := Finset.mem_filter.mp hspec.1
  refine ⟨mem_activeComTrieNodes_iff.mp hm.1, of_decide_eq_true hm.2, fun w hw hvw => ?_⟩
  exact hspec.2 w (Finset.mem_filter.mpr ⟨mem_activeComTrieNodes_iff.mpr hw, decide_eq_true hvw⟩)

theorem activeDes_prefix_of_comTrie {S : ActiveSet α} {v w : List α}
    (hw : IsActiveComTrieNode S w) (hvw : v <+: w) : activeDes S v <+: w := by
  have hv : IsActiveTrieNode S v :=
    (mem_activeComTrieNodes_iff.mpr hw |> fun h =>
      mem_activeTrieNodes_iff.mp (Finset.mem_filter.mp h).1).of_prefix hvw
  obtain ⟨hd_com, hvd, hd_min⟩ := activeDes_spec hv
  have hle := hd_min w hw hvw
  by_contra hnot
  set p := lcp (activeDes S v) w
  have hp_left : p <+: activeDes S v := lcp_prefix_left _ _
  have hp_right : p <+: w := lcp_prefix_right _ _
  have hvp : v <+: p := prefix_lcp hvd hvw
  have hne1 : p ≠ activeDes S v := fun h => hnot (h ▸ hp_right)
  have hp_lt1 : p.length < (activeDes S v).length :=
    lt_of_le_of_ne hp_left.length_le fun h => hne1 (hp_left.eq_of_length h)
  have hp_lt2 : p.length < w.length := lt_of_lt_of_le hp_lt1 hle
  have hd_trie : IsActiveTrieNode S (activeDes S v) :=
    mem_activeTrieNodes_iff.mp (Finset.mem_filter.mp (mem_activeComTrieNodes_iff.mpr hd_com)).1
  have hw_trie : IsActiveTrieNode S w :=
    mem_activeTrieNodes_iff.mp (Finset.mem_filter.mp (mem_activeComTrieNodes_iff.mpr hw)).1
  have hc1 : IsActiveTrieNode S (p ++ [(activeDes S v)[p.length]'hp_lt1]) := by
    refine hd_trie.of_prefix ?_
    have h1 := List.take_succ_eq_append_getElem (l := activeDes S v) (i := p.length) hp_lt1
    have htk : (activeDes S v).take p.length = p := by obtain ⟨t, ht⟩ := hp_left; rw [← ht]; simp
    rw [htk] at h1; rw [← h1]; exact List.take_prefix _ _
  have hc2 : IsActiveTrieNode S (p ++ [w[p.length]'hp_lt2]) := by
    refine hw_trie.of_prefix ?_
    have h1 := List.take_succ_eq_append_getElem (l := w) (i := p.length) hp_lt2
    have htk : w.take p.length = p := by obtain ⟨t, ht⟩ := hp_right; rw [← ht]; simp
    rw [htk] at h1; rw [← h1]; exact List.take_prefix _ _
  have hne_c : (activeDes S v)[p.length]'hp_lt1 ≠ w[p.length]'hp_lt2 := by
    intro heq
    have h1 := List.take_succ_eq_append_getElem (l := activeDes S v) (i := p.length) hp_lt1
    have h2 := List.take_succ_eq_append_getElem (l := w) (i := p.length) hp_lt2
    have htk1 : (activeDes S v).take p.length = p := by obtain ⟨t, ht⟩ := hp_left; rw [← ht]; simp
    have htk2 : w.take p.length = p := by obtain ⟨t, ht⟩ := hp_right; rw [← ht]; simp
    rw [htk1] at h1; rw [htk2, ← heq] at h2
    have hpre1 : p ++ [(activeDes S v)[p.length]'hp_lt1] <+: activeDes S v := by
      rw [← h1]; exact List.take_prefix _ _
    have hpre2 : p ++ [(activeDes S v)[p.length]'hp_lt1] <+: w := by
      rw [← h2]; exact List.take_prefix _ _
    have hle_lcp : (p ++ [(activeDes S v)[p.length]'hp_lt1]).length ≤ p.length :=
      (prefix_lcp hpre1 hpre2).length_le
    simp at hle_lcp
  have hp_com : IsActiveComTrieNode S p := Or.inr (Or.inr ⟨_, _, hne_c, hc1, hc2⟩)
  have := hd_min p hp_com hvp
  omega

/-- **Node-count bound for `STree(S)` (`main.tex:594`)**: `|V(STree(S))| ≤ 2 ‖S‖ + 1`. -/
theorem card_streeNodes_le (S : ActiveSet α) :
    (streeNodes S).card ≤ 2 * S.totalLen + 1 := by
  -- Every leaf (0-child node) of the prefix-closed tree `activeSubstrs S` is in `activeSuffixes S`.
  have hleaf_suf : ∀ w ∈ activeSubstrs S, w ≠ [] → (streeChildrenChars S w).card = 0 →
      w ∈ activeSuffixes S := by
    intro w hw hne hdeg
    obtain ⟨j, hj, p, q, hpq⟩ := (mem_activeSubstrs_iff.mp hw).resolve_left hne
    cases q with
    | nil =>
      rw [mem_activeSuffixes_iff]
      exact ⟨j, hj, ⟨p, by simpa using hpq⟩⟩
    | cons c q' =>
      have hwc : c ∈ streeChildrenChars S w := by
        rw [mem_streeChildrenChars_iff]
        exact Or.inr ⟨j, hj, ⟨p, q', by simpa [List.append_assoc] using hpq⟩⟩
      have hpos : 0 < (streeChildrenChars S w).card := Finset.card_pos.mpr ⟨c, hwc⟩
      omega
  -- Pure finite-tree degree counting on `T = activeSubstrs S`:
  -- `∑_{w ∈ T} deg(w) = |T| - 1`, hence `#(deg ≥ 2) ≤ #(deg = 0)`.
  let T := activeSubstrs S
  let B := T.filter fun w => 2 ≤ (streeChildrenChars S w).card
  let L := T.filter fun w => (streeChildrenChars S w).card = 0
  have hsum_deg : ∑ w ∈ T, (streeChildrenChars S w).card = T.card - 1 := by
    let step (w : List α) : Finset (List α) := (streeChildrenChars S w).image fun a => w ++ [a]
    have hcard_step : ∀ w ∈ T, (step w).card = (streeChildrenChars S w).card := fun w _ =>
      Finset.card_image_of_injective _ fun a b h => (List.cons.inj (List.append_cancel_left h)).1
    have hdisj : Set.PairwiseDisjoint (T : Set (List α)) step := by
      intro u _ v _ hne
      change Disjoint (step u) (step v)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, _, heq⟩
      exact hne (List.append_inj_left' heq rfl).symm
    have hunion : T.biUnion step = T.erase [] := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image, step,
        mem_streeChildrenChars_iff, T, mem_activeSubstrs_iff]
      constructor
      · rintro ⟨w, _, a, hwa, rfl⟩
        exact ⟨by simp, hwa⟩
      · rintro ⟨hne, hx⟩
        rcases List.eq_nil_or_concat x with rfl | ⟨init, a, rfl⟩
        · exact absurd rfl hne
        · rw [List.concat_eq_append] at hx ⊢
          exact ⟨init, hx.of_prefix (List.prefix_append init [a]), a, hx, rfl⟩
    have hnil : [] ∈ T := mem_activeSubstrs_iff.mpr (Or.inl rfl)
    calc
      ∑ w ∈ T, (streeChildrenChars S w).card = ∑ w ∈ T, (step w).card :=
        (Finset.sum_congr rfl hcard_step).symm
      _ = (T.biUnion step).card := (Finset.card_biUnion hdisj).symm
      _ = (T.erase []).card := by rw [hunion]
      _ = T.card - 1 := Finset.card_erase_of_mem hnil
  have hB_le_L : B.card ≤ L.card := by
    let M := T.filter fun w => (streeChildrenChars S w).card = 1
    have hpart : T = B ∪ M ∪ L := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, B, M, L]
      constructor
      · intro hw
        by_cases h0 : (streeChildrenChars S w).card = 0
        · exact Or.inr ⟨hw, h0⟩
        · by_cases h1 : (streeChildrenChars S w).card = 1
          · exact Or.inl (Or.inr ⟨hw, h1⟩)
          · exact Or.inl (Or.inl ⟨hw, by omega⟩)
      · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
    have hd1 : Disjoint B M := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_filter, B, M] at h1 h2; omega
    have hd2 : Disjoint (B ∪ M) L := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, B, M, L] at h1 h2; omega
    have hcard_T : T.card = B.card + M.card + L.card := by
      rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hsum_ge : 2 * B.card + M.card ≤ ∑ w ∈ T, (streeChildrenChars S w).card := by
      rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
      have h1 : 2 * B.card ≤ ∑ w ∈ B, (streeChildrenChars S w).card := by
        calc
          2 * B.card = ∑ _w ∈ B, 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ w ∈ B, (streeChildrenChars S w).card :=
            Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
      have h2 : M.card = ∑ w ∈ M, (streeChildrenChars S w).card := by
        calc
          M.card = ∑ _w ∈ M, 1 := by simp
          _ = ∑ w ∈ M, (streeChildrenChars S w).card :=
            Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2.symm
      omega
    have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨[], mem_activeSubstrs_iff.mpr (Or.inl rfl)⟩
    omega
  have hSuf_le : ((activeSuffixes S).erase []).card ≤ S.totalLen := by
    have hsub : (activeSuffixes S).erase [] ⊆
        S.ids.biUnion fun j => (suffixesFinset (S.strOf j)).erase [] := by
      intro w hw
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
      obtain ⟨j, hj, hws⟩ := Finset.mem_biUnion.mp hmem
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_erase.mpr ⟨hne, hws⟩⟩
    calc
      ((activeSuffixes S).erase []).card
        ≤ (S.ids.biUnion fun j => (suffixesFinset (S.strOf j)).erase []).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j ∈ S.ids, ((suffixesFinset (S.strOf j)).erase []).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ S.ids, (S.strOf j).length :=
          Finset.sum_le_sum fun j _ => card_suffixesFinset_erase_nil _
      _ = S.totalLen := rfl
  have hL_le : (L.erase []).card ≤ ((activeSuffixes S).erase []).card := by
    refine Finset.card_le_card fun w hw => ?_
    obtain ⟨hne, hwL⟩ := Finset.mem_erase.mp hw
    obtain ⟨hwT, hdeg⟩ := Finset.mem_filter.mp hwL
    exact Finset.mem_erase.mpr ⟨hne, hleaf_suf w hwT hne hdeg⟩
  have hstree_sub : streeNodes S ⊆ Insert.insert [] (((activeSuffixes S).erase []) ∪ B) := by
    intro w hw
    obtain ⟨hwT, hcond⟩ := Finset.mem_filter.mp hw
    rw [decide_eq_true_eq] at hcond
    rw [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
    by_cases h0 : w = []
    · exact Or.inl h0
    · rcases hcond with rfl | hsuf | hbr
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨h0, hsuf⟩)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hwT, hbr⟩))
  by_cases hL0 : [] ∈ L
  · -- If `[]` is a leaf, `S` is empty (`T = {[]}`), so `streeNodes S = {[]}` has size 1.
    have hB0 : B.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hwT := (Finset.mem_filter.mp hw).1
      have hdeg := (Finset.mem_filter.mp hw).2
      have h0deg := (Finset.mem_filter.mp hL0).2
      have hne : w ≠ [] := fun h => by rw [h] at hdeg; omega
      obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
      have hc : c ∈ streeChildrenChars S [] := by
        rw [mem_streeChildrenChars_iff]
        exact (mem_activeSubstrs_iff.mp hwT).of_prefix ⟨rest, rfl⟩
      have := Finset.card_pos.mpr ⟨c, hc⟩
      omega
    calc
      (streeNodes S).card ≤ (Insert.insert [] (((activeSuffixes S).erase []) ∪ B)).card :=
        Finset.card_le_card hstree_sub
      _ ≤ (((activeSuffixes S).erase []) ∪ B).card + 1 := Finset.card_insert_le _ _
      _ ≤ ((activeSuffixes S).erase []).card + B.card + 1 := by
          have := Finset.card_union_le ((activeSuffixes S).erase []) B; omega
      _ ≤ 2 * S.totalLen + 1 := by omega
  · have hL_eq : L.card = (L.erase []).card := by rw [Finset.erase_eq_of_notMem hL0]
    calc
      (streeNodes S).card ≤ (Insert.insert [] (((activeSuffixes S).erase []) ∪ B)).card :=
        Finset.card_le_card hstree_sub
      _ ≤ (((activeSuffixes S).erase []) ∪ B).card + 1 := Finset.card_insert_le _ _
      _ ≤ ((activeSuffixes S).erase []).card + B.card + 1 := by
          have := Finset.card_union_le ((activeSuffixes S).erase []) B; omega
      _ ≤ 2 * S.totalLen + 1 := by omega

/-- **Observation 2 (`sec:suffix_tree_induced`, `main.tex:861–868` & `880–888`)**:
1. Every node of `ComTrie(S)` belongs to the induced tree `streeInducedTrieNodes S` of `STree(S)`
   spelling out the strings in `S` (and every node of `streeInducedTrieNodes S` lies in `Trie(S)`).
2. Whenever a `Trie(S)` edge `(u, v)` on a compacted-trie edge is split at an intermediate node
   `w ∈ streeInducedTrieNodes S` (`u <+: w <+: v` with no `ComTrie(S)` node strictly between `u`
   and `v`), `activeDes S w = activeDes S v` (`main.tex:884–887`). -/
theorem obs_suffix_tree_induced (S : ActiveSet α) :
    activeComTrieNodes S ⊆ streeInducedTrieNodes S ∧
    streeInducedTrieNodes S ⊆ activeTrieNodes S ∧
    (∀ u w v : List α,
      IsActiveTrieNode S u → IsActiveTrieNode S w → IsActiveTrieNode S v →
      u <+: w → w <+: v →
      (∀ z, IsActiveComTrieNode S z → u <+: z → z <+: v → z = u ∨ z = v) →
      w ≠ u → activeDes S w = activeDes S v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rw [mem_streeInducedTrieNodes_iff]
    have hcom := mem_activeComTrieNodes_iff.mp hw
    have htrie : IsActiveTrieNode S w := mem_activeTrieNodes_iff.mp (Finset.mem_filter.mp hw).1
    refine ⟨?_, htrie⟩
    rcases hcom with rfl | ⟨j, hj, rfl⟩ | ⟨c₁, c₂, hne, h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨j, hj, List.suffix_rfl⟩)
    · exact Or.inr (Or.inr ⟨c₁, c₂, hne, h1.isActiveSubstr, h2.isActiveSubstr⟩)
  · intro w hw
    exact mem_activeTrieNodes_iff.mpr (mem_streeInducedTrieNodes_iff.mp hw).2
  · intro u w v _ hw hv huw hwv hno hne
    obtain ⟨hdw_com, hwd, hdw_min⟩ := activeDes_spec hw
    obtain ⟨hdv_com, hvd, hdv_min⟩ := activeDes_spec hv
    have hdw_v : activeDes S w <+: activeDes S v :=
      activeDes_prefix_of_comTrie hdv_com (hwv.trans hvd)
    have hvw_d : v <+: activeDes S w := by
      by_cases hle : v.length ≤ (activeDes S w).length
      · exact List.prefix_of_prefix_length_le hvd hdw_v hle
      · exfalso
        have hdw_pref_v : activeDes S w <+: v :=
          List.prefix_of_prefix_length_le hdw_v hvd (by omega)
        rcases hno (activeDes S w) hdw_com (huw.trans hwd) hdw_pref_v with heq | heq
        · exact hne ((huw.eq_of_length (Nat.le_antisymm huw.length_le (heq ▸ hwd.length_le))).symm)
        · rw [heq] at hle; exact hle le_rfl
    have hdv_w : activeDes S v <+: activeDes S w := activeDes_prefix_of_comTrie hdw_com hvw_d
    exact hdw_v.eq_of_length (Nat.le_antisymm hdw_v.length_le hdv_w.length_le)

/-! ## Case-1 Formalization Note: Suffix-Tree Deletion Threshold (`main.tex:907–916`) -/

/-- Exact persistence criterion for nodes of `STree(S.erase i)` (`main.tex:907–924` repair):
a string `w` remains a node of `STree(S.erase i)` iff `w = []`, `0 < activeSufCount (S.erase i) w`,
or `IsSTreeBranching (S.erase i) w`. -/
theorem isSTreeNode_erase_iff (S : ActiveSet α) (i : ℕ) (w : List α) :
    IsSTreeNode (S.erase i) w ↔
      w = [] ∨ 0 < activeSufCount (S.erase i) w ∨ IsSTreeBranching (S.erase i) w := by
  simp [IsSTreeNode, activeSufCount_pos_iff]

/-- **Case-1 Formalization Note (`main.tex:907–916`)**:
On `𝒮 = {S_0 = [0, 1], S_1 = [1, 1]}` (`{"ab", "bb"}` over `Fin 2`), when deleting `S_0 = [0, 1]`:
- The only branching suffix of `S_0` in `STree(𝒮)` is `[]` (start offset `r = 2`, 0-based),
- No suffix of `S_0` equals `S_1 = [1, 1]` (`t = ∞`),
- Yet the proper suffix `[1] = S_0.drop 1` (`1 < min r t`) is a suffix of `S_1`, so it is a
  required non-branching Weiner suffix node of `STree(𝒮.erase 0)` (`activeSufCount = 1 > 0`).
Removing every suffix `S_0.drop q` for `0 ≤ q < min r t` would erroneously delete `[1]`.
Replacing the `p = min{r, t}` cutoff with the `activeSufCount`-guarded criterion
`isSTreeNode_erase_iff` repairs deletion cleanly in worst-case `O(|S_i| (log σ + 1))` time. -/
theorem stree_deletion_proper_suffix_counterexample :
    ∃ (S : ActiveSet (Fin 2)),
      0 ∈ S.ids ∧ 1 ∈ S.ids ∧ S.strOf 0 = [0, 1] ∧ S.strOf 1 = [1, 1] ∧
      -- No non-empty suffix of `S_0` is branching in `STree(S)`:
      (∀ q < 2, ¬ IsSTreeBranching S (([0, 1] : List (Fin 2)).drop q)) ∧
      -- No suffix of `S_0` equals any other string in `S`:
      (∀ q ≤ 2, ∀ j ∈ S.ids.erase 0, (([0, 1] : List (Fin 2)).drop q) ≠ S.strOf j) ∧
      -- Yet `[1] = S_0.drop 1` is a required node of `STree(S.erase 0)` (`activeSufCount = 1`):
      IsSTreeNode (S.erase 0) [1] ∧ activeSufCount (S.erase 0) [1] = 1 := by
  let S : ActiveSet (Fin 2) := {
    ids := {0, 1}
    strOf := fun j => if j = 0 then [0, 1] else if j = 1 then [1, 1] else []
    nonempty := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp
    injOn := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hj₁ hj₂
      rcases hj₁ with rfl | rfl <;> rcases hj₂ with rfl | rfl <;> simp at heq ⊢
    outside := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hj.1, hj.2]
  }
  refine ⟨S, by simp [S], by simp [S], by simp [S], by simp [S], ?_, ?_, ?_, ?_⟩
  · intro q hq ⟨c₁, c₂, hne, h1, h2⟩
    have hq01 : q = 0 ∨ q = 1 := by omega
    rcases hq01 with rfl | rfl
    · rcases h1 with h0 | ⟨j, hj, hinf⟩
      · simp at h0
      · have hlen := hinf.length_le
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp [S] at hlen
    · have hsub_eq : ∀ c : Fin 2, IsActiveSubstr S ([1, c]) → c = 1 := by
        intro c hc
        rcases hc with h0 | ⟨j, hj, p, r, hpr⟩
        · simp at h0
        · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · simp only [S, ↓reduceIte] at hpr
            have hlen := congrArg List.length hpr
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hp0; subst hr0; simp at hpr
          · simp only [S, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hpr
            have hlen := congrArg List.length hpr
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hp0; subst hr0
            simp only [List.nil_append, List.append_nil, List.cons.injEq, and_true] at hpr
            exact hpr.2
      exact hne ((hsub_eq c₁ h1).trans (hsub_eq c₂ h2).symm)
  · intro q hq j hj
    simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hj
    have hj1 : j = 1 := by omega
    subst hj1
    have hq012 : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases hq012 with rfl | rfl | rfl <;> simp [S]
  · refine Or.inr (Or.inl ⟨1, by simp [S], ?_⟩)
    exact ⟨[1], by simp [S]⟩
  · have hids : (S.erase 0).ids = {1} := by
      ext j; simp [S]
    have hfilt : ((S.erase 0).ids.filter fun j => [1] <:+ (S.erase 0).strOf j) = {1} := by
      rw [hids]
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, ⟨[1], by simp [S]⟩⟩
    unfold activeSufCount
    simpa using congrArg Finset.card hfilt

end ActiveSuffixTree

end Papers.arxiv_2407_17814
