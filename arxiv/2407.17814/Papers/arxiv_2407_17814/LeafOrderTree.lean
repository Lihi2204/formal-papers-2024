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

public import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Nodup

/-!
# Worst-Case `O(1)` Leaf-Pointer Maintenance for Dynamic Suffix Trees (Section 6.2)

Self-contained worst-case `O(1)` edge-label / leaf-pointer maintenance structure following
Leonard, Inenaga, Mieno, and Bannai (2024) as used in Section 6.2 of Masaru Kikuchi and
Shunsuke Inenaga, *All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings*
(`arXiv:2407.17814`, `main.tex`, lines 926–938).

In a dynamic rooted tree whose leaves carry active string-suffix witnesses, maintaining edge labels
under arbitrary insertions and deletions reduces to returning an active leaf in the subtree of any
node `v` in worst-case `O(1)` time.

We maintain an Euler leaf order `L` as a doubly-linked list (`headLeaf`, `tailLeaf`, `prevLeaf`,
`nextLeaf`) together with ordered child lists (`firstChild`, `prevSib`, `nextSib`) and two
`O(1)`-updated boundary maps:
* `sepLeaf c`: for any node `c` that has a right sibling (`nextSib c ≠ none`), stores the rightmost
  leaf of `c`'s subtree;
* `rightOwner ℓ`: inverse map sending each leaf `ℓ` to the unique node `c` (if any) with
  `nextSib c ≠ none` and `sepLeaf c = ℓ`.

Every tree update (`addLeafToNode`, `splitEdgeAndAddLeaf`, `removeLeaf`, `contractNode`,
`wrapLeaf`) and every `getLeaf` query performs `O(1)` pointer updates/reads and preserves exact
subtree-leaf validity under arbitrary insertions and deletions.

## Main definitions

* `LeafOrderTree`: doubly-linked Euler leaf-order and sibling-boundary pointer structure.
* `LeafOrderTree.addLeafToNode`, `LeafOrderTree.splitEdgeAndAddLeaf`, `LeafOrderTree.removeLeaf`,
  `LeafOrderTree.contractNode`, `LeafOrderTree.wrapLeaf`, `LeafOrderTree.getLeaf`: worst-case
  `O(1)` operations.
* `LeafOrderTree.ValidBase`, `LeafOrderTree.Valid`: structural invariants coupling pointer tables
  to an abstract rooted tree with ordered child lists and DFS leaf intervals.

## Main results

* `LeafOrderTree.init_valid`: empty `LeafOrderTree.init` satisfies `Valid`.
* `LeafOrderTree.Valid.getLeaf_spec`: `getLeaf v` returns an active leaf in `v`'s subtree in `O(1)`.
* `LeafOrderTree.ValidBase.unique_rightOwner`: uniqueness of the separator-leaf owner.
-/

public section

namespace Papers.arxiv_2407_17814

/-- Doubly-linked Euler leaf-order and sibling-boundary structure supporting worst-case `O(1)`
subtree leaf queries under arbitrary leaf insertions, edge splits, leaf deletions, and unary-node
contractions (`main.tex:931–937`).

Convention: internal tree nodes carry even identifiers `2 * v` (`0` is the root) and leaf
identifiers are odd (`2 * v + 1`). -/
structure LeafOrderTree where
  /-- Leftmost leaf in the global Euler leaf list `L`. -/
  headLeaf : Option ℕ
  /-- Rightmost leaf in the global Euler leaf list `L`. -/
  tailLeaf : Option ℕ
  /-- Predecessor in the doubly-linked leaf list `L`. -/
  prevLeaf : ℕ → Option ℕ
  /-- Successor in the doubly-linked leaf list `L`. -/
  nextLeaf : ℕ → Option ℕ
  /-- First child of each internal node `u` in its ordered sibling list. -/
  firstChild : ℕ → Option ℕ
  /-- Left sibling of each node in its parent's ordered child list. -/
  prevSib : ℕ → Option ℕ
  /-- Right sibling of each node in its parent's ordered child list. -/
  nextSib : ℕ → Option ℕ
  /-- For any node `c` with `nextSib c ≠ none`, `sepLeaf c` is the rightmost leaf of `subtree(c)`.
  -/
  sepLeaf : ℕ → ℕ
  /-- Inverse of `sepLeaf`: `rightOwner ℓ = some c` iff `nextSib c ≠ none ∧ sepLeaf c = ℓ`. -/
  rightOwner : ℕ → Option ℕ

namespace LeafOrderTree

/-- Initial empty `LeafOrderTree` (root `0` has no children, leaf list `L = []`). -/
@[expose] def init : LeafOrderTree where
  headLeaf := none
  tailLeaf := none
  prevLeaf _ := none
  nextLeaf _ := none
  firstChild _ := none
  prevSib _ := none
  nextSib _ := none
  sepLeaf _ := 0
  rightOwner _ := none

/-- Helper: insert fresh leaf `ℓ` into the doubly-linked list `L` immediately after existing leaf
`r` (`O(1)`). -/
@[expose] def dllInsertAfter (t : LeafOrderTree) (r ℓ : ℕ) : LeafOrderTree :=
  let nxt := t.nextLeaf r
  { t with
    tailLeaf := match nxt with | none => some ℓ | some _ => t.tailLeaf
    prevLeaf := fun x =>
      if x = ℓ then some r
      else if nxt = some x then some ℓ
      else t.prevLeaf x
    nextLeaf := fun x =>
      if x = r then some ℓ
      else if x = ℓ then nxt
      else t.nextLeaf x }

/-- Helper: remove existing leaf `ℓ` from the doubly-linked list `L` (`O(1)`). -/
@[expose] def dllRemove (t : LeafOrderTree) (ℓ : ℕ) : LeafOrderTree :=
  let prv := t.prevLeaf ℓ
  let nxt := t.nextLeaf ℓ
  { t with
    headLeaf := if t.headLeaf = some ℓ then nxt else t.headLeaf
    tailLeaf := if t.tailLeaf = some ℓ then prv else t.tailLeaf
    prevLeaf := fun x =>
      if x = ℓ then none
      else if nxt = some x then prv
      else t.prevLeaf x
    nextLeaf := fun x =>
      if x = ℓ then none
      else if prv = some x then nxt
      else t.nextLeaf x }

/-- **Query (`O(1)` worst-case)**: return an active leaf inside `v`'s subtree (`none` only if the
entire tree is empty). -/
@[expose] def getLeaf (t : LeafOrderTree) (v : ℕ) : Option ℕ :=
  match t.firstChild v with
  | none => none
  | some c₁ =>
    match t.nextSib c₁ with
    | some _ => some (t.sepLeaf c₁)
    | none =>
      if c₁ % 2 = 1 then some c₁
      else t.headLeaf

/-! ## Pure List Helpers for Doubly-Linked Lists and Sibling Lists -/

/-- Insert `y` immediately after the first occurrence of `x` in `L`. -/
@[expose] def listInsertAfter (L : List ℕ) (x y : ℕ) : List ℕ :=
  match L with
  | [] => []
  | a :: rest => if a = x then a :: y :: rest else a :: listInsertAfter rest x y

@[simp] theorem listInsertAfter_nil (x y : ℕ) : listInsertAfter [] x y = [] := rfl

theorem listInsertAfter_cons (a : ℕ) (rest : List ℕ) (x y : ℕ) :
    listInsertAfter (a :: rest) x y =
      if a = x then a :: y :: rest else a :: listInsertAfter rest x y := rfl

/-- Replace the first occurrence of `x` in `L` with `y`. -/
@[expose] def listReplace (L : List ℕ) (x y : ℕ) : List ℕ :=
  match L with
  | [] => []
  | a :: rest => if a = x then y :: rest else a :: listReplace rest x y

@[simp] theorem listReplace_nil (x y : ℕ) : listReplace [] x y = [] := rfl

theorem listReplace_cons (a : ℕ) (rest : List ℕ) (x y : ℕ) :
    listReplace (a :: rest) x y =
      if a = x then y :: rest else a :: listReplace rest x y := rfl

theorem listInsertAfter_of_not_mem {L : List ℕ} {x y : ℕ} (hx : x ∉ L) :
    listInsertAfter L x y = L := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.mem_cons, not_or] at hx
    simp [listInsertAfter, Ne.symm hx.1, ih hx.2]

theorem listInsertAfter_append {L₁ L₂ : List ℕ} {x y : ℕ} (hnd : (L₁ ++ L₂).Nodup) :
    listInsertAfter (L₁ ++ L₂) x y =
      if x ∈ L₁ then listInsertAfter L₁ x y ++ L₂ else L₁ ++ listInsertAfter L₂ x y := by
  induction L₁ with
  | nil => simp
  | cons a rest ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append] at hnd ⊢
    by_cases hax : a = x
    · subst hax; simp [listInsertAfter]
    · have hih := ih hnd.2
      simp only [listInsertAfter, hax, ↓reduceIte, List.mem_cons, Ne.symm hax, false_or]
      split_ifs <;> simp [hih, ‹_›]

theorem listInsertAfter_eq_append_of_getLast {L : List ℕ} {y : ℕ} (hne : L ≠ []) (hnd : L.Nodup) :
    listInsertAfter L (L.getLast hne) y = L ++ [y] := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp [listInsertAfter]
    | cons b tail =>
      have hnd_rest : (b :: tail).Nodup := (List.nodup_cons.mp hnd).2
      have ha_not : a ∉ b :: tail := (List.nodup_cons.mp hnd).1
      have hne' : b :: tail ≠ [] := List.cons_ne_nil _ _
      have hlast_mem : (b :: tail).getLast hne' ∈ b :: tail := List.getLast_mem hne'
      have hne_a : a ≠ (b :: tail).getLast hne' := fun h => ha_not (h ▸ hlast_mem)
      simp only [List.getLast_cons hne', listInsertAfter, hne_a, ↓reduceIte, List.cons_append]
      congr 1
      exact ih hne' hnd_rest

theorem listInsertAfter_nodup {L : List ℕ} {x y : ℕ} (hnd : L.Nodup) (hy : y ∉ L) :
    (listInsertAfter L x y).Nodup := by
  induction L with
  | nil => simp [listInsertAfter]
  | cons a rest ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd hy
    by_cases hax : a = x
    · subst hax
      simp [listInsertAfter, List.nodup_cons, hy.2, hnd.1, hnd.2, Ne.symm hy.1]
    · have hmem : ∀ z, z ∈ listInsertAfter rest x y ↔ z ∈ rest ∨ (x ∈ rest ∧ z = y) := by
        clear ih hnd hy hax a
        induction rest with
        | nil => simp [listInsertAfter]
        | cons b tl iht =>
          intro z; simp only [listInsertAfter]
          by_cases hbx : b = x
          · subst hbx; simp only [↓reduceIte, List.mem_cons]; tauto
          · simp only [hbx, ↓reduceIte, List.mem_cons, iht z, Ne.symm hbx, false_or]; tauto
      simp only [listInsertAfter, hax, ↓reduceIte, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2 hy.2⟩
      rcases (hmem a).mp hm with ha | ⟨_, rfl⟩
      · exact hnd.1 ha
      · exact hy.1 rfl

theorem mem_listInsertAfter_iff {L : List ℕ} {x y z : ℕ} (hx : x ∈ L) :
    z ∈ listInsertAfter L x y ↔ z = y ∨ z ∈ L := by
  induction L with
  | nil => simp at hx
  | cons a rest ih =>
    simp only [listInsertAfter]
    by_cases hax : a = x
    · subst hax; simp only [↓reduceIte, List.mem_cons]; tauto
    · simp only [hax, ↓reduceIte, List.mem_cons] at hx ⊢
      rw [ih (hx.resolve_left (Ne.symm hax))]; tauto

theorem listInsertAfter_getLast_of_ne {L : List ℕ} {x y : ℕ} (hne : L ≠ []) (hnd : L.Nodup)
    (hx : x ∈ L) (hxne : x ≠ L.getLast hne) :
    ∃ hne' : listInsertAfter L x y ≠ [], (listInsertAfter L x y).getLast hne' = L.getLast hne := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hx
      exact absurd hx hxne
    | cons b tail =>
      have hne' : b :: tail ≠ [] := List.cons_ne_nil _ _
      simp only [List.getLast_cons hne'] at hxne ⊢
      have hnd_rest : (b :: tail).Nodup := (List.nodup_cons.mp hnd).2
      by_cases hax : a = x
      · subst hax
        refine ⟨by simp [listInsertAfter], ?_⟩
        simp [listInsertAfter, List.getLast_cons hne']
      · have hx' : x ∈ b :: tail := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
        obtain ⟨hne1, hl1⟩ := ih hne' hnd_rest hx' hxne
        refine ⟨by simp [listInsertAfter, hax], ?_⟩
        simp only [listInsertAfter, hax, ↓reduceIte]
        exact (List.getLast_cons hne1).trans hl1

theorem listInsertAfter_head_eq {L : List ℕ} {x y : ℕ} (hne : L ≠ []) :
    ∃ hne' : listInsertAfter L x y ≠ [], (listInsertAfter L x y).head hne' = L.head hne := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a rest =>
    by_cases hax : a = x <;> simp [listInsertAfter, hax]

theorem listReplace_of_not_mem {L : List ℕ} {x y : ℕ} (hx : x ∉ L) :
    listReplace L x y = L := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.mem_cons, not_or] at hx
    simp [listReplace, Ne.symm hx.1, ih hx.2]

theorem listReplace_length {L : List ℕ} {x y : ℕ} :
    (listReplace L x y).length = L.length := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    by_cases hax : a = x <;> simp [listReplace, hax, ih]

theorem mem_listReplace_iff {L : List ℕ} {x y z : ℕ} (hnd : L.Nodup) (hx : x ∈ L) :
    z ∈ listReplace L x y ↔ z = y ∨ (z ∈ L ∧ z ≠ x) := by
  induction L with
  | nil => simp at hx
  | cons a rest ih =>
    simp only [List.nodup_cons, List.mem_cons] at hnd hx
    by_cases hax : a = x
    · subst hax
      simp only [listReplace, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (rfl | hz)
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inr hz, fun h => hnd.1 (h ▸ hz)⟩
      · rintro (rfl | ⟨rfl | hz, hne⟩)
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr hz
    · simp only [listReplace, hax, ↓reduceIte, List.mem_cons]
      rw [ih hnd.2 (hx.resolve_left (Ne.symm hax))]
      constructor
      · rintro (rfl | rfl | ⟨hz, hzx⟩)
        · exact Or.inr ⟨Or.inl rfl, hax⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inr hz, hzx⟩
      · rintro (rfl | ⟨rfl | hz, hzx⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hz, hzx⟩)

theorem listReplace_nodup {L : List ℕ} {x y : ℕ} (hnd : L.Nodup) (hy : y ∉ L) :
    (listReplace L x y).Nodup := by
  induction L with
  | nil => simp [listReplace]
  | cons a rest ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd hy
    by_cases hax : a = x
    · subst hax; simp [listReplace, List.nodup_cons, hy.2, hnd.2]
    · simp only [listReplace, hax, ↓reduceIte, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2 hy.2⟩
      by_cases hxr : x ∈ rest
      · rcases (mem_listReplace_iff hnd.2 hxr).mp hm with rfl | ⟨ha, _⟩
        · exact hy.1 rfl
        · exact hnd.1 ha
      · rw [listReplace_of_not_mem hxr] at hm; exact hnd.1 hm

theorem flatMap_erase_of_nodup {cs : List ℕ} {f : ℕ → List ℕ} {ℓ : ℕ}
    (hnd : (cs.flatMap f).Nodup) :
    (cs.flatMap f).erase ℓ = cs.flatMap fun c => (f c).erase ℓ := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.flatMap_cons] at hnd ⊢
    rw [List.erase_append]
    by_cases hℓ : ℓ ∈ f c
    · simp only [hℓ, ↓reduceIte]
      have hnot : ℓ ∉ rest.flatMap f := fun hr =>
        (List.nodup_append.mp hnd).2.2 ℓ hℓ ℓ hr rfl
      have hkeep : rest.flatMap (fun x => (f x).erase ℓ) = rest.flatMap f := by
        refine List.flatMap_congr fun x hx => List.erase_of_not_mem fun h =>
          hnot (List.mem_flatMap.mpr ⟨x, hx, h⟩)
      rw [hkeep]
    · simp only [hℓ, ↓reduceIte, List.erase_of_not_mem hℓ, ih (List.nodup_append.mp hnd).2.1]

/-! ## Structural Invariant (`IsDLL`, `IsSibList`, `Valid`) -/

/-- Exact doubly-linked list invariant for a `Nodup` list `L : List ℕ`. -/
structure IsDLL (L : List ℕ) (head tail : Option ℕ) (prev next : ℕ → Option ℕ) : Prop where
  /-- List elements are pairwise distinct. -/
  nodup : L.Nodup
  /-- `head` equals `L.head?`. -/
  head_eq : head = L.head?
  /-- `tail` equals `L.getLast?`. -/
  tail_eq : tail = L.getLast?
  /-- `prev` on `L[0]` is `none`, and on `L[i+1]` is `some L[i]`. -/
  prev_eq : ∀ i (hi : i < L.length),
    prev L[i] = if _ : i = 0 then none else some (L[i - 1]'(by omega))
  /-- `next` on `L[L.length - 1]` is `none`, and on `L[i]` (`i + 1 < L.length`) is `some L[i+1]`.
  -/
  next_eq : ∀ i (hi : i < L.length),
    next L[i] = if _ : i + 1 < L.length then some L[i + 1] else none

/-- Exact sibling-list invariant for a `Nodup` list `cs : List ℕ`. -/
structure IsSibList (cs : List ℕ) (first : Option ℕ) (prevSib nextSib : ℕ → Option ℕ) : Prop where
  /-- Siblings are pairwise distinct. -/
  nodup : cs.Nodup
  /-- `first` equals `cs.head?`. -/
  first_eq : first = cs.head?
  /-- `prevSib` on `cs[0]` is `none`, and on `cs[i+1]` is `some cs[i]`. -/
  prev_eq : ∀ i (hi : i < cs.length),
    prevSib cs[i] = if _ : i = 0 then none else some (cs[i - 1]'(by omega))
  /-- `nextSib` on `cs[i]` is `some cs[i+1]` if `i + 1 < cs.length`, else `none`. -/
  next_eq : ∀ i (hi : i < cs.length),
    nextSib cs[i] = if _ : i + 1 < cs.length then some cs[i + 1] else none

/-- `dllInsertAfter` preserves `IsDLL` on `listInsertAfter L r ℓ`. -/
theorem IsDLL.insertAfter {t : LeafOrderTree} {L : List ℕ} {r ℓ : ℕ}
    (hD : IsDLL L t.headLeaf t.tailLeaf t.prevLeaf t.nextLeaf)
    (hr : r ∈ L) (hℓ : ℓ ∉ L) :
    let t' := t.dllInsertAfter r ℓ
    IsDLL (listInsertAfter L r ℓ) t'.headLeaf t'.tailLeaf t'.prevLeaf t'.nextLeaf := by
  obtain ⟨k, hk, hr_eq⟩ := List.mem_iff_getElem.mp hr
  have hL_split : L = L.take (k + 1) ++ L.drop (k + 1) := (List.take_append_drop (k + 1) L).symm
  have hlen_tk : (L.take (k + 1)).length = k + 1 := by simp; omega
  have hL'_eq : listInsertAfter L r ℓ = L.take (k + 1) ++ [ℓ] ++ L.drop (k + 1) := by
    have htk_ne : L.take (k + 1) ≠ [] := by
      intro h; have := congrArg List.length h; simp [hlen_tk] at this
    have htk_last : (L.take (k + 1)).getLast htk_ne = r := by
      rw [List.getLast_eq_getElem]
      simp [hlen_tk, hr_eq]
    have htk_nd : (L.take (k + 1)).Nodup := (List.nodup_append.mp (hL_split ▸ hD.nodup)).1
    have hr_in_tk : r ∈ L.take (k + 1) := htk_last ▸ List.getLast_mem htk_ne
    conv_lhs => rw [hL_split]
    rw [listInsertAfter_append (hL_split ▸ hD.nodup)]
    simp only [hr_in_tk, ↓reduceIte]
    rw [← htk_last, listInsertAfter_eq_append_of_getLast htk_ne htk_nd]
  have hlen' : (listInsertAfter L r ℓ).length = L.length + 1 := by
    rw [hL'_eq]; simp [List.length_take, List.length_drop]; omega
  have hget' : ∀ i (hi : i < (listInsertAfter L r ℓ).length),
      (listInsertAfter L r ℓ)[i] =
        if h1 : i ≤ k then L[i]'(by omega)
        else if h2 : i = k + 1 then ℓ
        else L[i - 1]'(by omega) := by
    intro i hi
    have h1 : (listInsertAfter L r ℓ)[i] = (L.take (k + 1) ++ [ℓ] ++ L.drop (k + 1))[i]'(by
      simpa [hL'_eq] using hi) := by simp [hL'_eq]
    rw [h1]
    by_cases hik : i ≤ k
    · simp only [hik, ↓reduceDIte]
      rw [List.getElem_append_left (by simp [hlen_tk]; omega),
        List.getElem_append_left (by omega), List.getElem_take]
    · by_cases hi1 : i = k + 1
      · subst hi1; simp only [hik, ↓reduceDIte]
        rw [List.getElem_append_left (by simp [hlen_tk]),
          List.getElem_append_right (by omega)]
        simp [hlen_tk]
      · simp only [hik, hi1, ↓reduceDIte]
        rw [List.getElem_append_right (by simp [hlen_tk]; omega), List.getElem_drop]
        congr 1; simp [hlen_tk]; omega
  have hnxt_r : t.nextLeaf r = if h : k + 1 < L.length then some L[k + 1] else none := by
    rw [← hr_eq]; exact hD.next_eq k hk
  have hnd' : (listInsertAfter L r ℓ).Nodup := listInsertAfter_nodup hD.nodup hℓ
  have hhead' : t.headLeaf = (listInsertAfter L r ℓ).head? := by
    rw [hD.head_eq]
    cases L with
    | nil => simp at hk
    | cons a rest => by_cases hax : a = r <;> simp [listInsertAfter, hax]
  have htail' : (match t.nextLeaf r with | none => some ℓ | some _ => t.tailLeaf) =
      (listInsertAfter L r ℓ).getLast? := by
    rw [hnxt_r]
    by_cases hlt : k + 1 < L.length
    · simp only [hlt, ↓reduceDIte, hD.tail_eq]
      have hneL : L ≠ [] := by intro h; rw [h] at hk; simp at hk
      have hne_last : r ≠ L.getLast hneL := by
        rw [← hr_eq, List.getLast_eq_getElem]
        intro hEq
        have := (List.Nodup.getElem_inj_iff hD.nodup).mp hEq
        omega
      obtain ⟨hne', hgl⟩ := listInsertAfter_getLast_of_ne hneL hD.nodup hr hne_last
      rw [List.getLast?_eq_some_getLast hneL, List.getLast?_eq_some_getLast hne', hgl]
    · simp only [hlt, ↓reduceDIte]
      have hkeq : k + 1 = L.length := by omega
      have hdrop : L.drop (k + 1) = [] := by simp [hkeq]
      rw [hL'_eq, hdrop, List.append_nil, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl
  refine ⟨hnd', hhead', htail', fun i hi => ?_, fun i hi => ?_⟩
  · dsimp only [dllInsertAfter]
    rw [hget' i hi]
    by_cases hik : i ≤ k
    · simp only [hik, ↓reduceDIte]
      have hne_ℓ : L[i] ≠ ℓ := fun h => hℓ (h ▸ List.getElem_mem (by omega))
      have hne_nxt : t.nextLeaf r ≠ some L[i] := by
        rw [hnxt_r]
        split_ifs with hlt
        · simp only [Option.some.injEq, ne_eq]
          intro hEq; have := (List.Nodup.getElem_inj_iff hD.nodup).mp hEq; omega
        · simp
      simp only [hne_ℓ, ↓reduceIte, hne_nxt, hD.prev_eq i (by omega)]
      split_ifs with h0
      · rfl
      · congr 1; rw [hget' (i - 1) (by omega)]; simp [show i - 1 ≤ k by omega]
    · by_cases hi1 : i = k + 1
      · subst hi1
        simp only [hik, ↓reduceDIte, ↓reduceIte, show ¬ (k + 1 = 0) by omega, Nat.add_sub_cancel]
        congr 1; rw [hget' k (by omega)]; simp [hr_eq]
      · simp only [hik, hi1, ↓reduceDIte]
        have hne_ℓ : L[i - 1] ≠ ℓ := fun h => hℓ (h ▸ List.getElem_mem (by omega))
        simp only [hne_ℓ, ↓reduceIte]
        by_cases hi2 : i = k + 2
        · subst hi2
          have hlt : k + 1 < L.length := by omega
          simp only [hnxt_r, hlt, ↓reduceDIte, show k + 2 - 1 = k + 1 by omega, ↓reduceIte,
            show ¬ (k + 2 = 0) by omega]
          congr 1; rw [hget' (k + 1) (by omega)]; simp
        · have hne_nxt : t.nextLeaf r ≠ some (L[i - 1]'(by omega)) := by
            rw [hnxt_r]
            split_ifs with hlt
            · simp only [Option.some.injEq, ne_eq]
              intro hEq; have := (List.Nodup.getElem_inj_iff hD.nodup).mp hEq; omega
            · simp
          simp only [hne_nxt, ↓reduceIte, hD.prev_eq (i - 1) (by omega),
            show ¬ (i - 1 = 0) by omega, show ¬ (i = 0) by omega, ↓reduceDIte]
          congr 1
          rw [hget' (i - 1) (by omega)]
          simp [show ¬ (i - 1 ≤ k) by omega, show ¬ (i - 1 = k + 1) by omega]
  · dsimp only [dllInsertAfter]
    rw [hget' i hi]
    by_cases hik : i ≤ k
    · simp only [hik, ↓reduceDIte]
      by_cases hi_eq : i = k
      · subst hi_eq
        simp only [hr_eq, ↓reduceIte, show i + 1 < (listInsertAfter L r ℓ).length by omega,
          ↓reduceDIte]
        congr 1; rw [hget' (i + 1) (by omega)]; simp
      · have hne_r : L[i] ≠ r := fun hEq => by
          have := (List.Nodup.getElem_inj_iff hD.nodup).mp (hEq.trans hr_eq.symm); omega
        have hne_ℓ : L[i] ≠ ℓ := fun h => hℓ (h ▸ List.getElem_mem (by omega))
        simp only [hne_r, hne_ℓ, ↓reduceIte, hD.next_eq i (by omega),
          show i + 1 < L.length by omega, show i + 1 < (listInsertAfter L r ℓ).length by omega,
          ↓reduceDIte]
        congr 1; rw [hget' (i + 1) (by omega)]; simp [show i + 1 ≤ k by omega]
    · by_cases hi1 : i = k + 1
      · subst hi1
        have hne_r : ℓ ≠ r := fun h => hℓ (h ▸ hr)
        simp only [hik, ↓reduceDIte, hne_r, ↓reduceIte, hnxt_r]
        by_cases hlt : k + 1 < L.length
        · simp only [hlt, ↓reduceDIte, show k + 1 + 1 < (listInsertAfter L r ℓ).length by omega]
          congr 1; rw [hget' (k + 2) (by omega)]
          simp [show ¬ (k + 2 ≤ k) by omega]
        · simp [hlt, show ¬ (k + 1 + 1 < (listInsertAfter L r ℓ).length) by omega]
      · simp only [hik, hi1, ↓reduceDIte]
        have hne_r : L[i - 1] ≠ r := fun hEq => by
          have := (List.Nodup.getElem_inj_iff hD.nodup).mp (hEq.trans hr_eq.symm); omega
        have hne_ℓ : L[i - 1] ≠ ℓ := fun h => hℓ (h ▸ List.getElem_mem (by omega))
        simp only [hne_r, hne_ℓ, ↓reduceIte, hD.next_eq (i - 1) (by omega)]
        by_cases hlt : i < L.length
        · simp only [show i - 1 + 1 < L.length by omega,
            show i + 1 < (listInsertAfter L r ℓ).length by omega, ↓reduceDIte]
          congr 1; rw [hget' (i + 1) (by omega)]
          simp only [show ¬ (i + 1 ≤ k) by omega, show ¬ (i + 1 = k + 1) by omega, ↓reduceDIte]
          congr 1; omega
        · simp [show ¬ (i - 1 + 1 < L.length) by omega,
            show ¬ (i + 1 < (listInsertAfter L r ℓ).length) by omega]

/-- `dllRemove` preserves `IsDLL` on `L.erase ℓ`. -/
theorem IsDLL.remove {t : LeafOrderTree} {L : List ℕ} {ℓ : ℕ}
    (hD : IsDLL L t.headLeaf t.tailLeaf t.prevLeaf t.nextLeaf) (hℓ : ℓ ∈ L) :
    let t' := t.dllRemove ℓ
    IsDLL (L.erase ℓ) t'.headLeaf t'.tailLeaf t'.prevLeaf t'.nextLeaf := by
  obtain ⟨k, hk, hℓ_eq⟩ := List.mem_iff_getElem.mp hℓ
  have hL_split : L = L.take k ++ [ℓ] ++ L.drop (k + 1) := by
    have h1 := List.take_append_drop k L
    have h2 : L.drop k = ℓ :: L.drop (k + 1) := by
      rw [← hℓ_eq]; exact List.drop_eq_getElem_cons hk
    conv_lhs => rw [← h1, h2]
    simp [List.append_assoc]
  have hnot_tk : ℓ ∉ L.take k := by
    intro hm
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
    rw [List.getElem_take] at hjeq
    have hj_lt : j < k := by simp only [List.length_take] at hj; omega
    have := (List.Nodup.getElem_inj_iff hD.nodup).mp (hjeq.trans hℓ_eq.symm)
    omega
  have hL'_eq : L.erase ℓ = L.take k ++ L.drop (k + 1) := by
    conv_lhs => rw [hL_split]
    rw [List.append_assoc, List.erase_append_right _ hnot_tk, List.singleton_append,
      List.erase_cons_head]
  have hlen_tk : (L.take k).length = k := by simp; omega
  have hlen' : (L.erase ℓ).length = L.length - 1 := by
    rw [hL'_eq]; simp [List.length_take, List.length_drop]; omega
  have hget' : ∀ i (hi : i < (L.erase ℓ).length),
      (L.erase ℓ)[i] = if h1 : i < k then L[i]'(by omega) else L[i + 1]'(by omega) := by
    intro i hi
    have h1 : (L.erase ℓ)[i] = (L.take k ++ L.drop (k + 1))[i]'(by simpa [hL'_eq] using hi) := by
      simp [hL'_eq]
    rw [h1]
    by_cases hik : i < k
    · simp only [hik, ↓reduceDIte]
      rw [List.getElem_append_left (by omega), List.getElem_take]
    · simp only [hik, ↓reduceDIte]
      rw [List.getElem_append_right (by omega), List.getElem_drop]
      congr 1; omega
  have hprv_ℓ : t.prevLeaf ℓ = if h : k = 0 then none else some (L[k - 1]'(by omega)) := by
    rw [← hℓ_eq]; exact hD.prev_eq k hk
  have hnxt_ℓ : t.nextLeaf ℓ = if h : k + 1 < L.length then some L[k + 1] else none := by
    rw [← hℓ_eq]; exact hD.next_eq k hk
  have hhead' : (if t.headLeaf = some ℓ then t.nextLeaf ℓ else t.headLeaf) = (L.erase ℓ).head? := by
    rw [hD.head_eq, hnxt_ℓ]
    by_cases hk0 : k = 0
    · subst hk0
      have hhd : L.head? = some ℓ := by
        cases L with
        | nil => simp at hk
        | cons a rest => simp only [List.getElem_cons_zero] at hℓ_eq; simp [hℓ_eq]
      simp only [hhd, ↓reduceIte, hL'_eq, List.take_zero, List.nil_append]
      by_cases h1 : 1 < L.length
      · simp only [h1, ↓reduceDIte, List.drop_eq_getElem_cons h1]; rfl
      · have hd : L.drop (0 + 1) = [] := List.drop_eq_nil_of_le (by omega)
        simp only [h1, ↓reduceDIte, hd]; rfl
    · have hhd_ne : L.head? ≠ some ℓ := by
        cases L with
        | nil => simp at hk
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq, ne_eq]
          intro hEq
          have h0 : (a :: rest)[0]'(by omega) = (a :: rest)[k] := hEq.trans hℓ_eq.symm
          have := (List.Nodup.getElem_inj_iff hD.nodup).mp h0; omega
      simp only [hhd_ne, ↓reduceIte, hL'_eq]
      have htk_ne : L.take k ≠ [] := fun h => by
        have := congrArg List.length h; simp [hlen_tk] at this; omega
      rw [List.head?_append_of_ne_nil _ htk_ne]
      cases L with
      | nil => simp at hk
      | cons a rest => cases k with | zero => exact absurd rfl hk0 | succ m => simp
  have htail' : (if t.tailLeaf = some ℓ then t.prevLeaf ℓ else t.tailLeaf) =
      (L.erase ℓ).getLast? := by
    rw [hD.tail_eq, hprv_ℓ]
    by_cases hlast : k + 1 = L.length
    · have hneL : L ≠ [] := by intro h; rw [h] at hk; simp at hk
      have htl : L.getLast? = some ℓ := by
        rw [List.getLast?_eq_some_getLast hneL, List.getLast_eq_getElem]
        congr 1; simp [show L.length - 1 = k by omega, hℓ_eq]
      have hd : L.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
      simp only [htl, ↓reduceIte, hL'_eq, hd, List.append_nil]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [hk0, ↓reduceDIte]
        have htk_ne : L.take k ≠ [] := fun h => by
          have := congrArg List.length h; simp [hlen_tk] at this; omega
        rw [List.getLast?_eq_some_getLast htk_ne, List.getLast_eq_getElem]
        congr 1; simp [hlen_tk]
    · have hlt : k + 1 < L.length := by omega
      have hneL : L ≠ [] := by intro h; rw [h] at hk; simp at hk
      have htl_ne : L.getLast? ≠ some ℓ := by
        rw [List.getLast?_eq_some_getLast hneL, List.getLast_eq_getElem]
        simp only [Option.some.injEq, ne_eq]
        intro hEq
        have := (List.Nodup.getElem_inj_iff hD.nodup).mp (hEq.trans hℓ_eq.symm)
        omega
      simp only [htl_ne, ↓reduceIte, hL'_eq]
      have hdrop_ne : L.drop (k + 1) ≠ [] := by simp; omega
      rw [List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_eq_some_getLast hneL,
        List.getLast?_eq_some_getLast hdrop_ne, List.getLast_eq_getElem, List.getLast_eq_getElem]
      congr 1; simp [List.length_drop]; congr 1; omega
  refine ⟨hD.nodup.erase ℓ, hhead', htail', fun i hi => ?_, fun i hi => ?_⟩
  · dsimp only [dllRemove]
    rw [hget' i hi]
    by_cases hik : i < k
    · simp only [hik, ↓reduceDIte]
      have hne_ℓ : L[i] ≠ ℓ := fun hEq => by
        have := (List.Nodup.getElem_inj_iff hD.nodup).mp (hEq.trans hℓ_eq.symm); omega
      have hne_nxt : t.nextLeaf ℓ ≠ some L[i] := by
        rw [hnxt_ℓ]
        split_ifs with hlt
        · simp only [Option.some.injEq, ne_eq]
          intro hEq; have := (List.Nodup.getElem_inj_iff hD.nodup).mp hEq; omega
        · simp
      simp only [hne_ℓ, ↓reduceIte, hne_nxt, hD.prev_eq i (by omega)]
      split_ifs with h0
      · rfl
      · congr 1; rw [hget' (i - 1) (by omega)]; simp [show i - 1 < k by omega]
    · simp only [hik, ↓reduceDIte]
      have hne_ℓ : L[i + 1] ≠ ℓ := fun hEq => by
        have := (List.Nodup.getElem_inj_iff hD.nodup).mp (hEq.trans hℓ_eq.symm); omega
      simp only [hne_ℓ, ↓reduceIte]
      by_cases hik' : i = k
      · subst hik'
        simp only [hnxt_ℓ, show i + 1 < L.length by omega, ↓reduceDIte, ↓reduceIte, hprv_ℓ]
        split_ifs with h0
        · rfl
        · congr 1; rw [hget' (i - 1) (by omega)]; simp [show i - 1 < i by omega]
      · have hne_nxt : t.nextLeaf ℓ ≠ some (L[i + 1]'(by omega)) := by
          rw [hnxt_ℓ]
          split_ifs with hlt
          · simp only [Option.some.injEq, ne_eq]
            intro hEq; have := (List.Nodup.getElem_inj_iff hD.nodup).mp hEq; omega
          · simp
        simp only [hne_nxt, ↓reduceIte, hD.prev_eq (i + 1) (by omega),
          show ¬ (i + 1 = 0) by omega, ↓reduceDIte, show ¬ (i = 0) by omega]
        congr 1; rw [hget' (i - 1) (by omega)]
        simp [show ¬ (i - 1 < k) by omega, show i - 1 + 1 = i by omega]
  · dsimp only [dllRemove]
    rw [hget' i hi]
    by_cases hik : i < k
    · simp only [hik, ↓reduceDIte]
      have hne_ℓ : L[i] ≠ ℓ := fun hEq => by
        have := (List.Nodup.getElem_inj_iff hD.nodup).mp (hEq.trans hℓ_eq.symm); omega
      simp only [hne_ℓ, ↓reduceIte]
      by_cases hi1 : i + 1 = k
      · have hk0 : k ≠ 0 := by omega
        simp only [hprv_ℓ, hk0, ↓reduceDIte, show k - 1 = i by omega, ↓reduceIte, hnxt_ℓ]
        by_cases hlt : k + 1 < L.length
        · simp only [hlt, show i + 1 < (L.erase ℓ).length by omega, ↓reduceDIte]
          congr 1; rw [hget' (i + 1) (by omega)]; simp [hi1]
        · simp [hlt, show ¬ (i + 1 < (L.erase ℓ).length) by omega]
      · have hne_prv : t.prevLeaf ℓ ≠ some (L[i]'(by omega)) := by
          rw [hprv_ℓ]
          split_ifs with hk0
          · simp
          · simp only [Option.some.injEq, ne_eq]
            intro hEq; have := (List.Nodup.getElem_inj_iff hD.nodup).mp hEq; omega
        simp only [hne_prv, ↓reduceIte, hD.next_eq i (by omega),
          show i + 1 < L.length by omega, show i + 1 < (L.erase ℓ).length by omega, ↓reduceDIte]
        congr 1; rw [hget' (i + 1) (by omega)]; simp [show i + 1 < k by omega]
    · simp only [hik, ↓reduceDIte]
      have hne_ℓ : L[i + 1] ≠ ℓ := fun hEq => by
        have := (List.Nodup.getElem_inj_iff hD.nodup).mp (hEq.trans hℓ_eq.symm); omega
      have hne_prv : t.prevLeaf ℓ ≠ some (L[i + 1]'(by omega)) := by
        rw [hprv_ℓ]
        split_ifs with hk0
        · simp
        · simp only [Option.some.injEq, ne_eq]
          intro hEq; have := (List.Nodup.getElem_inj_iff hD.nodup).mp hEq; omega
      simp only [hne_ℓ, hne_prv, ↓reduceIte, hD.next_eq (i + 1) (by omega)]
      by_cases hlt : i + 2 < L.length
      · simp only [show i + 1 + 1 < L.length by omega,
          show i + 1 < (L.erase ℓ).length by omega, ↓reduceDIte]
        congr 1; rw [hget' (i + 1) (by omega)]; simp [show ¬ (i + 1 < k) by omega]
      · simp [show ¬ (i + 1 + 1 < L.length) by omega,
          show ¬ (i + 1 < (L.erase ℓ).length) by omega]

/-- Base structural invariant of `LeafOrderTree` (all tree, Euler-list, sibling-list, and
separator-leaf invariants except the non-root branching requirement). Used as the clean
intermediate state between `removeLeaf` and `contractNode`. -/
structure ValidBase (t : LeafOrderTree) (nodes leaves : Finset ℕ)
    (children leavesOf : ℕ → List ℕ) (rank : ℕ → ℕ) : Prop where
  /-- Root `0` is always active. -/
  root_mem : 0 ∈ nodes
  /-- Root `0` has rank `0`. -/
  rank_root : rank 0 = 0
  /-- All internal nodes are even. -/
  nodes_even : ∀ u ∈ nodes, u % 2 = 0
  /-- All leaves are odd. -/
  leaves_odd : ∀ ℓ ∈ leaves, ℓ % 2 = 1
  /-- Strict tree-rank monotonicity along parent-to-child edges (guarantees acyclicity). -/
  rank_lt : ∀ u ∈ nodes, ∀ c ∈ children u, rank u < rank c
  /-- Children of active nodes are active nodes or active leaves. -/
  child_mem : ∀ u ∈ nodes, ∀ c ∈ children u, c ∈ nodes ∨ c ∈ leaves
  /-- Distinct active nodes have disjoint child lists. -/
  children_disj : ∀ u₁ ∈ nodes, ∀ u₂ ∈ nodes, u₁ ≠ u₂ →
    ∀ c, c ∈ children u₁ → c ∉ children u₂
  /-- Root `0` is never a child of any node. -/
  root_not_child : ∀ u ∈ nodes, 0 ∉ children u
  /-- Every non-root active node and every active leaf is a child of some active node. -/
  has_parent : ∀ x, (x ∈ nodes ∧ x ≠ 0) ∨ x ∈ leaves → ∃ u ∈ nodes, x ∈ children u
  /-- `leavesOf ℓ = [ℓ]` on leaves. -/
  leavesOf_leaf : ∀ ℓ ∈ leaves, leavesOf ℓ = [ℓ]
  /-- Concatenation law for internal nodes. -/
  leavesOf_node : ∀ u ∈ nodes, leavesOf u = (children u).flatMap leavesOf
  /-- Every active node/leaf's leaf list is an infix of the global leaf list `leavesOf 0`. -/
  leavesOf_infix : ∀ x, x ∈ nodes ∨ x ∈ leaves → leavesOf x <:+: leavesOf 0
  /-- Every non-root node and every leaf has a non-empty leaf list. -/
  leavesOf_nonempty : ∀ x, (x ∈ nodes ∧ x ≠ 0) ∨ x ∈ leaves → leavesOf x ≠ []
  /-- Global leaf list `L = leavesOf 0` is stored in `(headLeaf, tailLeaf, prevLeaf, nextLeaf)`.
  -/
  dll : IsDLL (leavesOf 0) t.headLeaf t.tailLeaf t.prevLeaf t.nextLeaf
  /-- Every active leaf belongs to `leavesOf 0`, and conversely. -/
  mem_leavesOf_root : ∀ ℓ, ℓ ∈ leavesOf 0 ↔ ℓ ∈ leaves
  /-- Each active node's child list matches `(firstChild, prevSib, nextSib)`. -/
  sib : ∀ u ∈ nodes, IsSibList (children u) (t.firstChild u) t.prevSib t.nextSib
  /-- Separator-leaf invariant: for every active node `u` and every child `c₁` with a right
  sibling, `sepLeaf c₁` is the last leaf of `leavesOf c₁`. -/
  sepLeaf_eq : ∀ u ∈ nodes, ∀ i (hi : i + 1 < (children u).length),
    let c₁ := (children u)[i]'(by omega)
    ∃ hne : leavesOf c₁ ≠ [], t.sepLeaf c₁ = (leavesOf c₁).getLast hne
  /-- `rightOwner` is the exact inverse of `sepLeaf` over all children that have a right sibling. -/
  rightOwner_iff : ∀ ℓ ∈ leaves, ∀ c,
    t.rightOwner ℓ = some c ↔
      ∃ u ∈ nodes, ∃ i, ∃ hi : i + 1 < (children u).length,
        (children u)[i]'(by omega) = c ∧ t.sepLeaf c = ℓ

/-- Full structural invariant of `LeafOrderTree` extending `ValidBase` with the non-root branching
requirement needed for `O(1)` `getLeaf` and `addLeafToNode`. -/
structure Valid (t : LeafOrderTree) (nodes leaves : Finset ℕ)
    (children leavesOf : ℕ → List ℕ) (rank : ℕ → ℕ) : Prop
    extends ValidBase t nodes leaves children leavesOf rank where
  /-- Every non-root active node (`u ∈ nodes \ {0}`) has at least two children or a single leaf
  child. -/
  nonroot_children : ∀ u ∈ nodes, u ≠ 0 →
    (children u).length ≥ 2 ∨ ∃ ℓ ∈ leaves, children u = [ℓ]

/-- Initial `LeafOrderTree.init` is valid for `{0}` and `∅`. -/
theorem init_valid :
    LeafOrderTree.init.Valid {0} ∅ (fun _ => []) (fun _ => []) (fun _ => 0) where
  root_mem := Finset.mem_singleton_self 0
  rank_root := rfl
  nodes_even u hu := by rw [Finset.mem_singleton.mp hu]
  leaves_odd _ h := absurd h (Finset.notMem_empty _)
  rank_lt _ _ _ hc := absurd hc List.not_mem_nil
  nonroot_children u hu hne := absurd (Finset.mem_singleton.mp hu) hne
  child_mem _ _ _ hc := absurd hc List.not_mem_nil
  children_disj _ _ _ _ _ _ hc := absurd hc List.not_mem_nil
  root_not_child _ _ hc := List.not_mem_nil hc
  has_parent x hx := by
    rcases hx with ⟨hx, hne⟩ | h
    · exact absurd (Finset.mem_singleton.mp hx) hne
    · exact absurd h (Finset.notMem_empty _)
  leavesOf_leaf _ h := absurd h (Finset.notMem_empty _)
  leavesOf_node _ _ := rfl
  leavesOf_infix _ _ := List.infix_rfl
  leavesOf_nonempty x hx := by
    rcases hx with ⟨hx, hne⟩ | h
    · exact absurd (Finset.mem_singleton.mp hx) hne
    · exact absurd h (Finset.notMem_empty _)
  dll := ⟨List.nodup_nil, rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _),
    fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  mem_leavesOf_root ℓ := by simp
  sib _ _ := ⟨List.nodup_nil, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _),
    fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  sepLeaf_eq _ _ _ hi := by simp at hi
  rightOwner_iff _ h _ := absurd h (Finset.notMem_empty _)

/-- Every element of `leavesOf x` belongs to `leaves`. -/
theorem ValidBase.mem_leaves_of_mem_leavesOf {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.ValidBase nodes leaves children leavesOf rank)
    {x ℓ : ℕ} (hx : x ∈ nodes ∨ x ∈ leaves) (hℓ : ℓ ∈ leavesOf x) :
    ℓ ∈ leaves :=
  (hV.mem_leavesOf_root ℓ).mp ((hV.leavesOf_infix x hx).subset hℓ)

/-- Every `leavesOf x` is `Nodup`. -/
theorem ValidBase.leavesOf_nodup {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.ValidBase nodes leaves children leavesOf rank)
    {x : ℕ} (hx : x ∈ nodes ∨ x ∈ leaves) : (leavesOf x).Nodup := by
  obtain ⟨p, q, hpq⟩ := hV.leavesOf_infix x hx
  have hnd := hV.dll.nodup
  rw [← hpq] at hnd
  exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1

/-- **Worst-case `O(1)` query correctness (`getLeaf_spec`)**:
for any active node `v ∈ nodes` with `leavesOf v ≠ []`, `t.getLeaf v` returns `some ℓ` for an
active leaf `ℓ ∈ leavesOf v` (`ℓ ∈ leaves`). -/
theorem Valid.getLeaf_spec {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.Valid nodes leaves children leavesOf rank)
    {v : ℕ} (hv : v ∈ nodes) (hne : leavesOf v ≠ []) :
    ∃ ℓ ∈ leavesOf v, ℓ ∈ leaves ∧ t.getLeaf v = some ℓ := by
  have hsib := hV.sib v hv
  have hcs_ne : children v ≠ [] := by
    intro hnil
    rw [hV.leavesOf_node v hv, hnil] at hne
    exact hne rfl
  cases hcs : children v with
  | nil => exact absurd hcs hcs_ne
  | cons c₁ rest =>
    have hf : t.firstChild v = some c₁ := by rw [hsib.first_eq, hcs]; rfl
    unfold getLeaf
    rw [hf]
    dsimp only
    cases rest with
    | nil =>
      have hn : t.nextSib c₁ = none := by
        have h := hsib.next_eq 0 (by rw [hcs]; simp)
        simp only [hcs, List.getElem_cons_zero, List.length_singleton, Nat.lt_irrefl,
          ↓reduceDIte] at h
        exact h
      rw [hn]
      by_cases hv0 : v = 0
      · subst hv0
        rcases hV.child_mem 0 hv c₁ (by rw [hcs]; simp) with hc₁_n | hc₁_l
        · have heven : c₁ % 2 = 0 := hV.nodes_even c₁ hc₁_n
          have hodd : ¬ c₁ % 2 = 1 := by omega
          simp only [hodd, ↓reduceIte]
          cases hL : leavesOf 0 with
          | nil => exact absurd hL hne
          | cons ℓ tail =>
            have hhead : t.headLeaf = some ℓ := by rw [hV.dll.head_eq, hL]; rfl
            have hℓ_mem : ℓ ∈ leavesOf 0 := by rw [hL]; exact List.mem_cons_self
            exact ⟨ℓ, List.mem_cons_self, (hV.mem_leavesOf_root ℓ).mp hℓ_mem, hhead⟩
        · have hodd : c₁ % 2 = 1 := hV.leaves_odd c₁ hc₁_l
          simp only [hodd, ↓reduceIte]
          have hmem : c₁ ∈ leavesOf 0 := by
            rw [hV.leavesOf_node 0 hv, hcs, List.flatMap_singleton, hV.leavesOf_leaf c₁ hc₁_l]
            exact List.mem_singleton_self c₁
          exact ⟨c₁, hmem, hc₁_l, rfl⟩
      · rcases hV.nonroot_children v hv hv0 with h2 | ⟨ℓ, hℓ, h1⟩
        · rw [hcs] at h2; simp at h2
        · rw [hcs] at h1
          have hceq : c₁ = ℓ := (List.cons.inj h1).1
          subst hceq
          have hodd : c₁ % 2 = 1 := hV.leaves_odd c₁ hℓ
          simp only [hodd, ↓reduceIte]
          have hmem : c₁ ∈ leavesOf v := by
            rw [hV.leavesOf_node v hv, hcs, List.flatMap_singleton, hV.leavesOf_leaf c₁ hℓ]
            exact List.mem_singleton_self c₁
          exact ⟨c₁, hmem, hℓ, rfl⟩
    | cons c₂ rest' =>
      have hn : t.nextSib c₁ = some c₂ := by
        have h := hsib.next_eq 0 (by rw [hcs]; simp)
        simp only [hcs, List.getElem_cons_zero, List.length_cons, Nat.zero_add,
          List.getElem_cons_succ, show 1 < rest'.length + 1 + 1 by omega, ↓reduceDIte] at h
        exact h
      rw [hn]
      obtain ⟨hne1, hsep⟩ := hV.sepLeaf_eq v hv 0 (by rw [hcs]; simp)
      simp only [hcs, List.getElem_cons_zero] at hne1 hsep
      have hmem1 : t.sepLeaf c₁ ∈ leavesOf c₁ := by
        rw [hsep]; exact List.getLast_mem hne1
      have hmem_v : t.sepLeaf c₁ ∈ leavesOf v := by
        rw [hV.leavesOf_node v hv, hcs, List.flatMap_cons]
        exact List.mem_append_left _ hmem1
      exact ⟨t.sepLeaf c₁, hmem_v,
        hV.toValidBase.mem_leaves_of_mem_leavesOf (Or.inl hv) hmem_v, rfl⟩

/-- Distinct children `c₁ ≠ c₂` of `u` have disjoint leaf lists. -/
theorem ValidBase.disjoint_leavesOf_children {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.ValidBase nodes leaves children leavesOf rank)
    {u c₁ c₂ : ℕ} (hu : u ∈ nodes) (hc₁ : c₁ ∈ children u) (hc₂ : c₂ ∈ children u)
    (hne : c₁ ≠ c₂) : ∀ ℓ, ℓ ∈ leavesOf c₁ → ℓ ∉ leavesOf c₂ := by
  intro ℓ h1 h2
  have hnd : ((children u).flatMap leavesOf).Nodup := by
    rw [← hV.leavesOf_node u hu]; exact hV.leavesOf_nodup (Or.inl hu)
  have hnd_cs := (hV.sib u hu).nodup
  clear hV
  generalize children u = cs at hc₁ hc₂ hnd hnd_cs
  induction cs with
  | nil => simp at hc₁
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.nodup_append, List.nodup_cons,
      List.mem_cons] at hnd hnd_cs hc₁ hc₂
    rcases hc₁ with rfl | hc₁' <;> rcases hc₂ with rfl | hc₂'
    · exact hne rfl
    · exact hnd.2.2 ℓ h1 ℓ (List.mem_flatMap.mpr ⟨c₂, hc₂', h2⟩) rfl
    · exact hnd.2.2 ℓ h2 ℓ (List.mem_flatMap.mpr ⟨c₁, hc₁', h1⟩) rfl
    · exact ih hc₁' hc₂' hnd.2.1 hnd_cs.2

/-- Every non-root active node or leaf has a unique parent in `nodes`. -/
theorem ValidBase.unique_parent {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.ValidBase nodes leaves children leavesOf rank)
    {u₁ u₂ c : ℕ} (hu₁ : u₁ ∈ nodes) (hu₂ : u₂ ∈ nodes)
    (hc₁ : c ∈ children u₁) (hc₂ : c ∈ children u₂) : u₁ = u₂ := by
  by_contra hne
  exact hV.children_disj u₁ hu₁ u₂ hu₂ hne c hc₁ hc₂

/-- Active nodes and active leaves are disjoint (`nodes` are even, `leaves` are odd). -/
theorem ValidBase.disjoint_nodes_leaves {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.ValidBase nodes leaves children leavesOf rank)
    {x : ℕ} (hn : x ∈ nodes) (hl : x ∈ leaves) : False := by
  have := hV.nodes_even x hn; have := hV.leaves_odd x hl; omega

/-- Leaves of a child `c ∈ children u` belong to `leavesOf u`. -/
theorem ValidBase.mem_leavesOf_of_child {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.ValidBase nodes leaves children leavesOf rank)
    {u c ℓ : ℕ} (hu : u ∈ nodes) (hc : c ∈ children u) (hℓ : ℓ ∈ leavesOf c) :
    ℓ ∈ leavesOf u := by
  rw [hV.leavesOf_node u hu]; exact List.mem_flatMap.mpr ⟨c, hc, hℓ⟩

/-- On active nodes and leaves, `rank x = 0 ↔ x = 0`. -/
theorem ValidBase.rank_eq_zero_iff {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.ValidBase nodes leaves children leavesOf rank)
    {x : ℕ} (hx : x ∈ nodes ∨ x ∈ leaves) : rank x = 0 ↔ x = 0 := by
  refine ⟨fun hr => ?_, fun h0 => h0 ▸ hV.rank_root⟩
  by_contra hne
  have hact : (x ∈ nodes ∧ x ≠ 0) ∨ x ∈ leaves := hx.elim (fun h => Or.inl ⟨h, hne⟩) Or.inr
  obtain ⟨p, hp, hxp⟩ := hV.has_parent x hact
  have := hV.rank_lt p hp x hxp
  omega

/-- **Laminar ancestor dichotomy**: if `x, y` are active nodes/leaves with `rank x ≤ rank y` sharing
a leaf `ℓ ∈ leavesOf x ∩ leavesOf y`, then either `x = y`, or `rank x < rank y`, `x ∈ nodes`, and
some child `c ∈ children x` satisfies `ℓ ∈ leavesOf c ∧ rank c ≤ rank y`. -/
theorem ValidBase.eq_or_exists_child_of_mem_leavesOf {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.ValidBase nodes leaves children leavesOf rank) :
    ∀ (n : ℕ) {x y ℓ : ℕ},
      rank x + rank y ≤ n →
      (x ∈ nodes ∨ x ∈ leaves) → (y ∈ nodes ∨ y ∈ leaves) →
      rank x ≤ rank y → ℓ ∈ leavesOf x → ℓ ∈ leavesOf y →
      x = y ∨ (rank x < rank y ∧ x ∈ nodes ∧
        ∃ c ∈ children x, ℓ ∈ leavesOf c ∧ rank c ≤ rank y) := by
  intro n
  induction n with
  | zero =>
    intro x y ℓ hsum hx hy _ _ _
    have hx0 : x = 0 := (hV.rank_eq_zero_iff hx).mp (by omega)
    have hy0 : y = 0 := (hV.rank_eq_zero_iff hy).mp (by omega)
    exact Or.inl (hx0.trans hy0.symm)
  | succ n ih =>
    intro x y ℓ hsum hx hy hle hℓx hℓy
    by_cases hy0 : y = 0
    · subst hy0
      have hr0 : rank 0 = 0 := hV.rank_root
      have hx0 : x = 0 := (hV.rank_eq_zero_iff hx).mp (by omega)
      exact Or.inl hx0
    · have hy_act : (y ∈ nodes ∧ y ≠ 0) ∨ y ∈ leaves := hy.elim (fun h => Or.inl ⟨h, hy0⟩) Or.inr
      obtain ⟨py, hpy, hyp⟩ := hV.has_parent y hy_act
      have hr_py : rank py < rank y := hV.rank_lt py hpy y hyp
      have hℓ_py : ℓ ∈ leavesOf py := hV.mem_leavesOf_of_child hpy hyp hℓy
      by_cases hx_le_py : rank x ≤ rank py
      · rcases ih (by omega) hx (Or.inl hpy) hx_le_py hℓx hℓ_py with rfl | ⟨_, hxn, c, hc, hℓc, hrc⟩
        · exact Or.inr ⟨hr_py, hpy, y, hyp, hℓy, le_rfl⟩
        · exact Or.inr ⟨by omega, hxn, c, hc, hℓc, by omega⟩
      · have hpy_lt_x : rank py < rank x := by omega
        rcases ih (by omega) (Or.inl hpy) hx (by omega) hℓ_py hℓx with hEq | ⟨_, _, c, hc, hℓc, hrc⟩
        · subst hEq; omega
        · have hcy : c = y := by
            by_contra hne
            exact hV.disjoint_leavesOf_children hpy hc hyp hne ℓ hℓc hℓy
          rw [hcy] at hrc
          have hreq : rank x = rank y := by omega
          have hx0 : x ≠ 0 := fun h => by
            have := (hV.rank_eq_zero_iff hx).mpr h; omega
          have hx_act : (x ∈ nodes ∧ x ≠ 0) ∨ x ∈ leaves :=
            hx.elim (fun h => Or.inl ⟨h, hx0⟩) Or.inr
          obtain ⟨px, hpx, hxp⟩ := hV.has_parent x hx_act
          have hr_px : rank px < rank x := hV.rank_lt px hpx x hxp
          have hℓ_px : ℓ ∈ leavesOf px := hV.mem_leavesOf_of_child hpx hxp hℓx
          by_cases hpx_le_py : rank px ≤ rank py
          · rcases ih (by omega) (Or.inl hpx) (Or.inl hpy) hpx_le_py hℓ_px hℓ_py with
              hpxy | ⟨_, _, c₁, hc₁, hℓc₁, hrc₁⟩
            · subst hpxy
              by_contra hne
              have hxy : x ≠ y := fun h => hne (Or.inl h)
              exact hV.disjoint_leavesOf_children hpx hxp hyp hxy ℓ hℓx hℓy
            · have hc₁x : c₁ = x := by
                by_contra hne
                exact hV.disjoint_leavesOf_children hpx hc₁ hxp hne ℓ hℓc₁ hℓx
              rw [hc₁x] at hrc₁; omega
          · rcases ih (by omega) (Or.inl hpy) (Or.inl hpx) (by omega) hℓ_py hℓ_px with
              hpyx | ⟨_, _, c₂, hc₂, hℓc₂, hrc₂⟩
            · subst hpyx; omega
            · have hc₂y : c₂ = y := by
                by_contra hne
                exact hV.disjoint_leavesOf_children hpy hc₂ hyp hne ℓ hℓc₂ hℓy
              rw [hc₂y] at hrc₂; omega

/-- Two active nodes/leaves of equal rank sharing a leaf must be equal. -/
theorem ValidBase.eq_of_mem_leavesOf_of_rank_eq {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.ValidBase nodes leaves children leavesOf rank)
    {x y ℓ : ℕ} (hx : x ∈ nodes ∨ x ∈ leaves) (hy : y ∈ nodes ∨ y ∈ leaves)
    (hℓx : ℓ ∈ leavesOf x) (hℓy : ℓ ∈ leavesOf y) (hr : rank x = rank y) : x = y := by
  rcases hV.eq_or_exists_child_of_mem_leavesOf (rank x + rank y) le_rfl hx hy (le_of_eq hr)
      hℓx hℓy with hEq | ⟨hlt, _⟩
  · exact hEq
  · omega

/-- Laminar inclusion: if `x, y` share a leaf `ℓ` and `rank x ≤ rank y`, then
`leavesOf y ⊆ leavesOf x`. -/
theorem ValidBase.leavesOf_subset_of_mem_of_rank_le {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.ValidBase nodes leaves children leavesOf rank) :
    ∀ (d : ℕ) {x y ℓ : ℕ},
      rank y - rank x ≤ d →
      (x ∈ nodes ∨ x ∈ leaves) → (y ∈ nodes ∨ y ∈ leaves) →
      rank x ≤ rank y → ℓ ∈ leavesOf x → ℓ ∈ leavesOf y →
      ∀ z ∈ leavesOf y, z ∈ leavesOf x := by
  intro d
  induction d with
  | zero =>
    intro x y ℓ hd hx hy hle hℓx hℓy z hz
    have hxy := hV.eq_of_mem_leavesOf_of_rank_eq hx hy hℓx hℓy (by omega)
    exact hxy ▸ hz
  | succ d ih =>
    intro x y ℓ hd hx hy hle hℓx hℓy z hz
    rcases hV.eq_or_exists_child_of_mem_leavesOf (rank x + rank y) le_rfl hx hy hle hℓx hℓy with
      rfl | ⟨hlt, hxn, c, hc, hℓc, hrc⟩
    · exact hz
    · have hrc_gt : rank x < rank c := hV.rank_lt x hxn c hc
      have hzc := ih (by omega) (hV.child_mem x hxn c hc) hy hrc hℓc hℓy z hz
      exact hV.mem_leavesOf_of_child hxn hc hzc

/-- Infix order lemma: in a `Nodup` list `L`, if `A ++ B <:+: L`, `x ∈ A`, and `y ∈ B`, then
`x` cannot be the last element of any infix `I <:+: L` containing `y`. -/
theorem getLast_ne_of_append_infix_of_nodup {L A B I : List ℕ} {x y : ℕ}
    (hnd : L.Nodup) (hAB : A ++ B <:+: L) (hI : I <:+: L)
    (hxA : x ∈ A) (hyB : y ∈ B) (hyI : y ∈ I) (hneI : I ≠ []) :
    I.getLast hneI ≠ x := by
  obtain ⟨p₁, q₁, h1⟩ := hAB
  obtain ⟨p₂, q₂, h2⟩ := hI
  obtain ⟨ia, hia, hxa⟩ := List.mem_iff_getElem.mp hxA
  obtain ⟨ib, hib, hyb⟩ := List.mem_iff_getElem.mp hyB
  obtain ⟨ii, hii, hyi⟩ := List.mem_iff_getElem.mp hyI
  have hx_idx : L[p₁.length + ia]'(by rw [← h1]; simp; omega) = x := by
    simp only [← h1, List.append_assoc]
    rw [List.getElem_append_right (by omega),
      List.getElem_append_left (by omega)]
    simpa [Nat.add_sub_cancel_left] using hxa
  have hy_idx1 : L[p₁.length + A.length + ib]'(by rw [← h1]; simp; omega) = y := by
    simp only [← h1, List.append_assoc]
    rw [List.getElem_append_right (by omega),
      List.getElem_append_right (by omega),
      List.getElem_append_left (by omega)]
    have hsub : p₁.length + A.length + ib - p₁.length - A.length = ib := by omega
    simpa [hsub] using hyb
  have hy_idx2 : L[p₂.length + ii]'(by rw [← h2]; simp; omega) = y := by
    simp only [← h2, List.append_assoc]
    rw [List.getElem_append_right (by omega),
      List.getElem_append_left (by omega)]
    simpa [Nat.add_sub_cancel_left] using hyi
  have hlast_idx : L[p₂.length + (I.length - 1)]'(by rw [← h2]; simp; omega) = I.getLast hneI := by
    simp only [← h2, List.append_assoc]
    rw [List.getElem_append_right (by omega),
      List.getElem_append_left (by omega), List.getLast_eq_getElem]
    simp [Nat.add_sub_cancel_left]
  intro hEq
  have hy_eq_idx := (List.Nodup.getElem_inj_iff hnd).mp (hy_idx1.trans hy_idx2.symm)
  have hx_eq_idx := (List.Nodup.getElem_inj_iff hnd).mp ((hlast_idx.trans hEq).trans hx_idx.symm)
  omega

/-- **Uniqueness of `rightOwner`**: at most one node `c` can simultaneously have a right sibling
and have `ℓ` as the rightmost leaf of `leavesOf c`. -/
theorem ValidBase.unique_rightOwner {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.ValidBase nodes leaves children leavesOf rank)
    {u₁ u₂ : ℕ} (hu₁ : u₁ ∈ nodes) (hu₂ : u₂ ∈ nodes)
    {i₁ i₂ : ℕ} (hi₁ : i₁ + 1 < (children u₁).length) (hi₂ : i₂ + 1 < (children u₂).length)
    (hne₁ : leavesOf ((children u₁)[i₁]'(by omega)) ≠ [])
    (hne₂ : leavesOf ((children u₂)[i₂]'(by omega)) ≠ [])
    (hEq : (leavesOf ((children u₁)[i₁]'(by omega))).getLast hne₁ =
           (leavesOf ((children u₂)[i₂]'(by omega))).getLast hne₂) :
    (children u₁)[i₁]'(by omega) = (children u₂)[i₂]'(by omega) := by
  set c₁ := (children u₁)[i₁]'(by omega)
  set c₂ := (children u₂)[i₂]'(by omega)
  set ℓ := (leavesOf c₁).getLast hne₁
  have hℓ₁ : ℓ ∈ leavesOf c₁ := List.getLast_mem hne₁
  have hℓ₂ : ℓ ∈ leavesOf c₂ := hEq ▸ List.getLast_mem hne₂
  have hc₁_mem : c₁ ∈ nodes ∨ c₁ ∈ leaves := hV.child_mem u₁ hu₁ c₁ (List.getElem_mem _)
  have hc₂_mem : c₂ ∈ nodes ∨ c₂ ∈ leaves := hV.child_mem u₂ hu₂ c₂ (List.getElem_mem _)
  -- Helper showing `rank c₁ < rank c₂` is impossible when `c₂` has a right sibling.
  have hnot_lt : ∀ {a b ua ub : ℕ} (hua : ua ∈ nodes) (hub : ub ∈ nodes)
      {ia ib : ℕ} (hia : ia + 1 < (children ua).length) (hib : ib + 1 < (children ub).length)
      (ha_eq : (children ua)[ia]'(by omega) = a) (hb_eq : (children ub)[ib]'(by omega) = b)
      (hnea : leavesOf a ≠ []) (hneb : leavesOf b ≠ [])
      (hlast : (leavesOf a).getLast hnea = (leavesOf b).getLast hneb),
      ¬ rank a < rank b := by
    intro a b ua ub hua hub ia ib hia hib ha_eq hb_eq hnea hneb hlast hlt
    have ha_m : a ∈ nodes ∨ a ∈ leaves := hV.child_mem ua hua a (ha_eq ▸ List.getElem_mem _)
    have hb_m : b ∈ nodes ∨ b ∈ leaves := hV.child_mem ub hub b (hb_eq ▸ List.getElem_mem _)
    have hℓa : (leavesOf a).getLast hnea ∈ leavesOf a := List.getLast_mem hnea
    have hℓb : (leavesOf a).getLast hnea ∈ leavesOf b := hlast ▸ List.getLast_mem hneb
    have hℓub : (leavesOf a).getLast hnea ∈ leavesOf ub :=
      hV.mem_leavesOf_of_child hub (hb_eq ▸ List.getElem_mem _) hℓb
    by_cases ha_le_ub : rank a ≤ rank ub
    · -- Then `leavesOf ub ⊆ leavesOf a`, so the right sibling `b'` of `b` lies inside `leavesOf a`
      -- strictly after `b`, contradicting `(leavesOf a).getLast = (leavesOf b).getLast`.
      set b' := (children ub)[ib + 1]'(by omega)
      have hb'_mem : b' ∈ children ub := List.getElem_mem _
      have hb'_ne0 : b' ≠ 0 := fun h0 => hV.root_not_child ub hub (h0 ▸ hb'_mem)
      have hb'_act : (b' ∈ nodes ∧ b' ≠ 0) ∨ b' ∈ leaves :=
        (hV.child_mem ub hub b' hb'_mem).elim (fun h => Or.inl ⟨h, hb'_ne0⟩) Or.inr
      have hneb' : leavesOf b' ≠ [] := hV.leavesOf_nonempty b' hb'_act
      obtain ⟨y, hyb'⟩ := List.exists_mem_of_ne_nil (leavesOf b') hneb'
      have hy_ub : y ∈ leavesOf ub := hV.mem_leavesOf_of_child hub hb'_mem hyb'
      have hy_a : y ∈ leavesOf a :=
        hV.leavesOf_subset_of_mem_of_rank_le (rank ub - rank a) le_rfl ha_m (Or.inl hub) ha_le_ub
          hℓa hℓub y hy_ub
      -- `leavesOf b ++ leavesOf b'` is an infix of `leavesOf ub`, hence of `leavesOf 0`.
      have hpair_inf : leavesOf b ++ leavesOf b' <:+: leavesOf 0 := by
        have hcs_inf : [b, b'] <:+: children ub := by
          refine ⟨(children ub).take ib, (children ub).drop (ib + 2), ?_⟩
          have h1 := List.take_append_drop ib (children ub)
          have h2 : (children ub).drop ib = b :: (children ub).drop (ib + 1) := by
            rw [← hb_eq]; exact List.drop_eq_getElem_cons (by omega)
          have h3 : (children ub).drop (ib + 1) = b' :: (children ub).drop (ib + 2) :=
            List.drop_eq_getElem_cons (by omega)
          rw [h2, h3] at h1
          simpa [List.append_assoc] using h1
        have hfm : leavesOf b ++ leavesOf b' <:+: leavesOf ub := by
          rw [hV.leavesOf_node ub hub]
          obtain ⟨p, q, hpq⟩ := hcs_inf
          refine ⟨p.flatMap leavesOf, q.flatMap leavesOf, ?_⟩
          rw [← hpq]; simp [List.flatMap_append, List.append_assoc]
        exact hfm.trans (hV.leavesOf_infix ub (Or.inl hub))
      exact getLast_ne_of_append_infix_of_nodup hV.dll.nodup hpair_inf
        (hV.leavesOf_infix a ha_m) hℓb hyb' hy_a hnea rfl
    · rcases hV.eq_or_exists_child_of_mem_leavesOf (rank ub + rank a) le_rfl (Or.inl hub) ha_m
          (by omega) hℓub hℓa with hEq_uba | ⟨_, _, c, hc, hℓc, hrc⟩
      · subst hEq_uba; omega
      · have hcb : c = b := by
          by_contra hne
          exact hV.disjoint_leavesOf_children hub hc (hb_eq ▸ List.getElem_mem _) hne _ hℓc hℓb
        rw [hcb] at hrc; omega
  have h1 : ¬ rank c₁ < rank c₂ := hnot_lt hu₁ hu₂ hi₁ hi₂ rfl rfl hne₁ hne₂ hEq
  have h2 : ¬ rank c₂ < rank c₁ := hnot_lt hu₂ hu₁ hi₂ hi₁ rfl rfl hne₂ hne₁ hEq.symm
  exact hV.eq_of_mem_leavesOf_of_rank_eq hc₁_mem hc₂_mem hℓ₁ hℓ₂ (by omega)

/-- Inserting `y` after `r` in a `Nodup` list `L` preserves infixes `I <:+: L` containing `r`. -/
theorem infix_listInsertAfter_of_mem {L I : List ℕ} {r y : ℕ}
    (hnd : L.Nodup) (hI : I <:+: L) (hr : r ∈ I) :
    listInsertAfter I r y <:+: listInsertAfter L r y := by
  obtain ⟨p, q, hpq⟩ := hI
  rw [← hpq] at hnd ⊢
  have hnd1 : (p ++ (I ++ q)).Nodup := by simpa [List.append_assoc] using hnd
  have hr_not_p : r ∉ p := fun hp =>
    (List.nodup_append.mp hnd1).2.2 r hp r (List.mem_append_left _ hr) rfl
  rw [List.append_assoc, listInsertAfter_append hnd1]
  simp only [hr_not_p, ↓reduceIte]
  rw [listInsertAfter_append (List.nodup_append.mp hnd1).2.1]
  simp only [hr, ↓reduceIte]
  exact ⟨p, q, by simp [List.append_assoc]⟩

/-- Inserting `y` after `r` in a `Nodup` list `L` preserves infixes `I <:+: L` not containing `r`.
-/
theorem infix_listInsertAfter_of_not_mem {L I : List ℕ} {r y : ℕ}
    (hnd : L.Nodup) (hI : I <:+: L) (hr : r ∉ I) :
    I <:+: listInsertAfter L r y := by
  obtain ⟨p, q, hpq⟩ := hI
  rw [← hpq] at hnd ⊢
  have hnd1 : (p ++ (I ++ q)).Nodup := by simpa [List.append_assoc] using hnd
  rw [List.append_assoc, listInsertAfter_append hnd1]
  split_ifs with hrp
  · exact ⟨listInsertAfter p r y, q, by simp [List.append_assoc]⟩
  · rw [listInsertAfter_append (List.nodup_append.mp hnd1).2.1]
    simp only [hr, ↓reduceIte]
    exact ⟨p, listInsertAfter q r y, by simp [List.append_assoc]⟩

/-- Inserting `y` after `r` in a `Nodup` list `L` preserves an infix `I <:+: L` whose LAST element
is `r` (since `y` is inserted immediately AFTER `I`). -/
theorem infix_listInsertAfter_of_getLast {L I : List ℕ} {r y : ℕ}
    (hnd : L.Nodup) (hI : I <:+: L) (hne : I ≠ []) (hlast : I.getLast hne = r) :
    I <:+: listInsertAfter L r y := by
  obtain ⟨p, q, hpq⟩ := hI
  rw [← hpq] at hnd ⊢
  have hnd1 : (p ++ (I ++ q)).Nodup := by simpa [List.append_assoc] using hnd
  have hndI : I.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd1).2.1).1
  have hrI : r ∈ I := hlast ▸ List.getLast_mem hne
  have hr_not_p : r ∉ p := fun hp =>
    (List.nodup_append.mp hnd1).2.2 r hp r (List.mem_append_left _ hrI) rfl
  rw [List.append_assoc, listInsertAfter_append hnd1]
  simp only [hr_not_p, ↓reduceIte]
  rw [listInsertAfter_append (List.nodup_append.mp hnd1).2.1]
  simp only [hrI, ↓reduceIte]
  rw [← hlast, listInsertAfter_eq_append_of_getLast hne hndI]
  exact ⟨p, y :: q, by simp [List.append_assoc]⟩

/-- If `I <:+: A <:+: L` with `L.Nodup`, `r = A.getLast`, and `r ∈ I`, then `I.getLast = r`. -/
theorem getLast_eq_of_mem_of_subset_getLast {L A I : List ℕ} {r : ℕ}
    (hnd : L.Nodup) (hIA : ∀ z ∈ I, z ∈ A) (hA : A <:+: L) (hI : I <:+: L)
    (hneA : A ≠ []) (hneI : I ≠ []) (hlastA : A.getLast hneA = r) (hrI : r ∈ I) :
    I.getLast hneI = r := by
  by_contra hne
  obtain ⟨p₁, q₁, h1⟩ := hA
  obtain ⟨p₂, q₂, h2⟩ := hI
  obtain ⟨ir, hir, hri⟩ := List.mem_iff_getElem.mp hrI
  have hlast_memA : I.getLast hneI ∈ A := hIA _ (List.getLast_mem hneI)
  obtain ⟨il, hil, hli⟩ := List.mem_iff_getElem.mp hlast_memA
  have hr_idxA : L[p₁.length + (A.length - 1)]'(by rw [← h1]; simp; omega) = r := by
    simp only [← h1, List.append_assoc]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega),
      ← hlastA, List.getLast_eq_getElem]
    simp [Nat.add_sub_cancel_left]
  have hr_idxI : L[p₂.length + ir]'(by rw [← h2]; simp; omega) = r := by
    simp only [← h2, List.append_assoc]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    simpa [Nat.add_sub_cancel_left] using hri
  have hl_idxA : L[p₁.length + il]'(by rw [← h1]; simp; omega) = I.getLast hneI := by
    simp only [← h1, List.append_assoc]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    simpa [Nat.add_sub_cancel_left] using hli
  have hl_idxI : L[p₂.length + (I.length - 1)]'(by rw [← h2]; simp; omega) = I.getLast hneI := by
    simp only [← h2, List.append_assoc]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega),
      List.getLast_eq_getElem]
    simp [Nat.add_sub_cancel_left]
  have heq1 := (List.Nodup.getElem_inj_iff hnd).mp (hr_idxA.trans hr_idxI.symm)
  have heq2 := (List.Nodup.getElem_inj_iff hnd).mp (hl_idxA.trans hl_idxI.symm)
  have hil_lt : il < A.length - 1 := by
    have : il ≤ A.length - 1 := by omega
    by_contra hge
    have hileq : il = A.length - 1 := by omega
    apply hne
    rw [← hli, ← hlastA, List.getLast_eq_getElem]
    congr 1
  omega

/-- `flatMap` commutes with `listInsertAfter` when `(cs.flatMap f).Nodup`. -/
theorem flatMap_listInsertAfter_of_nodup {cs : List ℕ} {f : ℕ → List ℕ} {r y : ℕ}
    (hnd : (cs.flatMap f).Nodup) :
    listInsertAfter (cs.flatMap f) r y = cs.flatMap fun c => listInsertAfter (f c) r y := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.flatMap_cons] at hnd ⊢
    rw [listInsertAfter_append hnd]
    by_cases hr : r ∈ f c
    · simp only [hr, ↓reduceIte]
      have hnot : r ∉ rest.flatMap f := fun h =>
        (List.nodup_append.mp hnd).2.2 r hr r h rfl
      congr 1
      symm
      refine List.flatMap_congr fun x hx => listInsertAfter_of_not_mem fun h =>
        hnot (List.mem_flatMap.mpr ⟨x, hx, h⟩)
    · simp only [hr, ↓reduceIte, listInsertAfter_of_not_mem hr,
        ih (List.nodup_append.mp hnd).2.1]

/-- `IsSibList` is invariant under replacing `prevSib`/`nextSib` outside `cs`. -/
theorem IsSibList.congr {cs : List ℕ} {first first' : Option ℕ} {p p' n n' : ℕ → Option ℕ}
    (hS : IsSibList cs first p n) (hf : first' = first)
    (hp : ∀ x ∈ cs, p' x = p x) (hn : ∀ x ∈ cs, n' x = n x) :
    IsSibList cs first' p' n' where
  nodup := hS.nodup
  first_eq := hf.trans hS.first_eq
  prev_eq i hi := (hp _ (List.getElem_mem hi)).trans (hS.prev_eq i hi)
  next_eq i hi := (hn _ (List.getElem_mem hi)).trans (hS.next_eq i hi)

end LeafOrderTree

end Papers.arxiv_2407_17814
