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

public import Papers.arxiv_2407_17814.LeafOrderTreeRemove
public import Papers.arxiv_2407_17814.LeafOrderTreeSplit
public import Papers.arxiv_2407_17814.OrderedTrie
public import Papers.arxiv_2407_17814.SuffixTreeSpec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Concrete Fully Dynamic Generalized Weiner Suffix Tree (`ConcreteSTree`)

Concrete `O(‖𝒮‖)`-space generalized Weiner suffix tree (`main.tex:559–617, 852–938`) with:
* balanced `Cslib.DataStructure.BTree` (`t = 2`) outgoing-edge dictionaries (`O(log σ + 1)`),
* worst-case `O(1)` Leonard et al. (2024) leaf-pointer maintenance (`LeafOrderTree`) for active
  edge-label retrieval (`nodeWitness`, `nodeChar`) under arbitrary insertions and deletions,
* `O(1)` intrusive doubly-linked per-node suffix lists (`sufCount`, `sufHead`, `sufPrev`,
  `sufNext`), and
* the induced compacted trie (`inTrie`, `desPtr`, `comParent`, `comEdges`, `strId`) per
  Observation 2 (`main.tex:861–888`).

## Main definitions

* `IsSufDLL`: doubly-linked list invariant for per-node suffix occurrences `(j, q)`.
* `activeOcc`, `OccSuffix`, `OccSubstr`, `OccBranching`, `IsOccNode`: occurrence-indexed suffix
  tree predicates unifying full active sets `𝒮` and intermediate insertion/deletion states.
* `ConcreteSTree`: concrete `O(n)`-space generalized Weiner suffix tree with `LeafOrderTree` and
  induced `ComTrie` fields.
* `ConcreteSTree.CoreValidRep`, `ConcreteSTree.ComTrieValid`, `ConcreteSTree.Valid`: structural
  and semantic invariants.

## Main results

* `ConcreteSTree.init_valid`: empty suffix tree satisfies `Valid ActiveSet.empty`.
* `ConcreteSTree.CoreValidRep.nodeWitness_spec`, `nodeStr_eq`, `nodeChar_eq`: worst-case `O(1)`
  active string-slice witness and character access for every non-root node.
* `ConcreteSTree.Valid.space_le`: working space is `≤ 44 * S.totalLen + 20` (`O(‖𝒮‖)`).
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

/-! ## Section 1: Intrusive Doubly-Linked Per-Node Suffix Lists (`IsSufDLL`) -/

section SufDLL

/-- Doubly-linked list invariant for a list `L : List (ℕ × ℕ)` of suffix occurrences `(j, q)`
stored intrusively via `head`, `prev`, and `next`. -/
structure IsSufDLL (head : Option (ℕ × ℕ)) (prev next : (ℕ × ℕ) → Option (ℕ × ℕ))
    (L : List (ℕ × ℕ)) : Prop where
  /-- Occurrence pairs in `L` are pairwise distinct. -/
  nodup : L.Nodup
  /-- `head` equals the first element of `L` (`none` iff `L = []`). -/
  head_eq : head = L.head?
  /-- `prev` of element `i` is `L[i - 1]` (or `none` if `i = 0`). -/
  prev_eq : ∀ (i : ℕ) (hi : i < L.length),
    prev (L[i]'hi) = if _h : i = 0 then none else some (L[i - 1]'(by omega))
  /-- `next` of element `i` is `L[i + 1]` (or `none` if `i + 1 = L.length`). -/
  next_eq : ∀ (i : ℕ) (hi : i < L.length),
    next (L[i]'hi) = if h : i + 1 < L.length then some (L[i + 1]'h) else none

theorem IsSufDLL.nil (prev next : (ℕ × ℕ) → Option (ℕ × ℕ)) :
    IsSufDLL none prev next [] where
  nodup := List.nodup_nil
  head_eq := rfl
  prev_eq _ hi := absurd hi (Nat.not_lt_zero _)
  next_eq _ hi := absurd hi (Nat.not_lt_zero _)

theorem IsSufDLL.congr {h₁ h₂ : Option (ℕ × ℕ)} {p₁ p₂ n₁ n₂ : (ℕ × ℕ) → Option (ℕ × ℕ)}
    {L : List (ℕ × ℕ)} (hD : IsSufDLL h₁ p₁ n₁ L) (hh : h₂ = h₁)
    (hp : ∀ x ∈ L, p₂ x = p₁ x) (hn : ∀ x ∈ L, n₂ x = n₁ x) :
    IsSufDLL h₂ p₂ n₂ L where
  nodup := hD.nodup
  head_eq := hh.trans hD.head_eq
  prev_eq i hi := (hp _ (List.getElem_mem hi)).trans (hD.prev_eq i hi)
  next_eq i hi := (hn _ (List.getElem_mem hi)).trans (hD.next_eq i hi)

theorem IsSufDLL.head_mem {head : Option (ℕ × ℕ)} {prev next : (ℕ × ℕ) → Option (ℕ × ℕ)}
    {L : List (ℕ × ℕ)} (hD : IsSufDLL head prev next L) (hne : L ≠ []) :
    ∃ p ∈ L, head = some p := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a rest => exact ⟨a, List.mem_cons_self, hD.head_eq⟩

/-- Pushing a fresh pair `p ∉ L` onto the head of a suffix DLL preserves `IsSufDLL`. -/
theorem IsSufDLL.push {head : Option (ℕ × ℕ)} {prev next : (ℕ × ℕ) → Option (ℕ × ℕ)}
    {L : List (ℕ × ℕ)} (hD : IsSufDLL head prev next L) {p : ℕ × ℕ} (hp : p ∉ L) :
    IsSufDLL (some p)
      (fun x => if x = p then none else if head = some x then some p else prev x)
      (fun x => if x = p then head else next x) (p :: L) where
  nodup := List.nodup_cons.mpr ⟨hp, hD.nodup⟩
  head_eq := rfl
  prev_eq i hi := by
    cases i with
    | zero => simp
    | succ k =>
      have hk : k < L.length := by simpa using hi
      have hne : L[k]'hk ≠ p := fun h => hp (h ▸ List.getElem_mem hk)
      simp only [List.getElem_cons_succ, hne, ↓reduceIte]
      cases k with
      | zero =>
        have hhd : head = some (L[0]'hk) := by
          rw [hD.head_eq]; cases L with | nil => simp at hk | cons a r => rfl
        simp [hhd]
      | succ m =>
        have hne_hd : head ≠ some (L[m + 1]'hk) := by
          rw [hD.head_eq, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          simp only [Option.some.injEq, ne_eq]
          intro hEq
          have := (List.Nodup.getElem_inj_iff hD.nodup).mp hEq
          omega
        simp only [hne_hd, ↓reduceIte]
        have hpr := hD.prev_eq (m + 1) hk
        simpa using hpr
  next_eq i hi := by
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, ↓reduceIte, hD.head_eq]
      cases L with
      | nil => simp
      | cons a r => simp
    | succ k =>
      have hk : k < L.length := by simpa using hi
      have hne : L[k]'hk ≠ p := fun h => hp (h ▸ List.getElem_mem hk)
      simp only [List.getElem_cons_succ, hne, ↓reduceIte]
      have hnx := hD.next_eq k hk
      simp only [List.length_cons, Nat.add_lt_add_iff_right]
      exact hnx

/-- Removing an existing pair `p ∈ L` from a suffix DLL preserves `IsSufDLL`. -/
theorem IsSufDLL.erase {head : Option (ℕ × ℕ)} {prev next : (ℕ × ℕ) → Option (ℕ × ℕ)}
    {L : List (ℕ × ℕ)} (hD : IsSufDLL head prev next L) {p : ℕ × ℕ} (hp : p ∈ L) :
    let prv := prev p
    let nxt := next p
    IsSufDLL (if head = some p then nxt else head)
      (fun x => if x = p then none else if nxt = some x then prv else prev x)
      (fun x => if x = p then none else if prv = some x then nxt else next x)
      (L.erase p) := by
  intro prv nxt
  obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
  have hL_split : L = L.take k ++ [p] ++ L.drop (k + 1) := by
    have h1 := List.take_append_drop k L
    have h2 : L.drop k = p :: L.drop (k + 1) := by rw [← hpk]; exact List.drop_eq_getElem_cons hk
    conv_lhs => rw [← h1, h2]
    simp [List.append_assoc]
  have hnot_tk : p ∉ L.take k := by
    intro hm
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
    rw [List.getElem_take] at hjeq
    have hj_lt : j < k := by simp only [List.length_take] at hj; omega
    have := (List.Nodup.getElem_inj_iff hD.nodup).mp (hjeq.trans hpk.symm)
    omega
  have hEr : L.erase p = L.take k ++ L.drop (k + 1) := by
    conv_lhs => rw [hL_split]
    rw [List.append_assoc, List.erase_append_right _ hnot_tk, List.singleton_append,
      List.erase_cons_head]
  have hlen : (L.erase p).length = L.length - 1 := by
    rw [hEr]; simp [List.length_take, List.length_drop]; omega
  have hget : ∀ i (hi : i < (L.erase p).length),
      (L.erase p)[i] = if _ : i < k then L[i]'(by omega) else L[i + 1]'(by omega) := by
    intro i hi
    have h1 : (L.erase p)[i] = (L.take k ++ L.drop (k + 1))[i]'(by simpa [hEr] using hi) := by
      simp [hEr]
    rw [h1]
    have htk : (L.take k).length = k := by simp; omega
    by_cases hik : i < k
    · simp only [hik, ↓reduceDIte]
      rw [List.getElem_append_left (by omega), List.getElem_take]
    · simp only [hik, ↓reduceDIte]
      rw [List.getElem_append_right (by omega), List.getElem_drop]
      congr 1; omega
  have hprv : prv = if _ : k = 0 then none else some (L[k - 1]'(by omega)) := by
    dsimp only [prv]; rw [← hpk]; exact hD.prev_eq k hk
  have hnxt : nxt = if h : k + 1 < L.length then some (L[k + 1]'h) else none := by
    dsimp only [nxt]; rw [← hpk]; exact hD.next_eq k hk
  refine ⟨hD.nodup.erase p, ?_, ?_, ?_⟩
  · cases k with
    | zero =>
      have hhd : head = some p := by
        rw [hD.head_eq]
        cases hL : L with
        | nil => simp [hL] at hk
        | cons a r => simp only [hL, List.getElem_cons_zero] at hpk; simp [hpk]
      simp only [hhd, ↓reduceIte, hnxt]
      rw [hEr]; simp only [List.take_zero, List.nil_append]
      split_ifs with h1
      · rw [List.drop_eq_getElem_cons h1]; rfl
      · rw [List.drop_eq_nil_of_le (by omega)]; rfl
    | succ m =>
      cases hL : L with
      | nil => simp [hL] at hk
      | cons a r =>
        have hne_ap : a ≠ p := by
          intro hEq
          have h0 : (a :: r)[0]'(by simp) = a := rfl
          have hpk' : (a :: r)[m + 1]'(by simpa [hL] using hk) = p := by simpa [hL] using hpk
          have := (List.Nodup.getElem_inj_iff (hL ▸ hD.nodup)).mp (h0.trans (hEq.trans hpk'.symm))
          omega
        have hhd_eq : head = some a := by rw [hD.head_eq, hL]; rfl
        rw [hhd_eq]
        simp [hne_ap]
  · intro i hi
    rw [hget i hi]
    by_cases hik : i < k
    · simp only [hik, ↓reduceDIte]
      have hne_p : L[i]'(by omega) ≠ p := fun h => by
        have := (List.Nodup.getElem_inj_iff hD.nodup).mp (h.trans hpk.symm); omega
      have hne_nxt : nxt ≠ some (L[i]'(by omega)) := by
        rw [hnxt]; split_ifs with hlt
        · simp only [Option.some.injEq, ne_eq]
          intro hEq; have := (List.Nodup.getElem_inj_iff hD.nodup).mp hEq; omega
        · simp
      simp only [hne_p, hne_nxt, ↓reduceIte]
      rw [hD.prev_eq i (by omega)]
      by_cases hi0 : i = 0
      · simp [hi0]
      · simp only [hi0, ↓reduceDIte]
        rw [hget (i - 1) (by omega)]
        simp [show i - 1 < k by omega]
    · simp only [hik, ↓reduceDIte]
      have hne_p : L[i + 1]'(by omega) ≠ p := fun h => by
        have := (List.Nodup.getElem_inj_iff hD.nodup).mp (h.trans hpk.symm); omega
      simp only [hne_p, ↓reduceIte]
      by_cases hi_eq : i = k
      · subst hi_eq
        have hnxt_eq : nxt = some (L[i + 1]'(by omega)) := by
          rw [hnxt]; simp [show i + 1 < L.length by omega]
        simp only [hnxt_eq, ↓reduceIte, hprv]
        by_cases hi0 : i = 0
        · simp [hi0]
        · simp only [hi0, ↓reduceDIte]
          rw [hget (i - 1) (by omega)]
          simp [show i - 1 < i by omega]
      · have hne_nxt : nxt ≠ some (L[i + 1]'(by omega)) := by
          rw [hnxt]; split_ifs with hlt
          · simp only [Option.some.injEq, ne_eq]
            intro hEq; have := (List.Nodup.getElem_inj_iff hD.nodup).mp hEq; omega
          · simp
        simp only [hne_nxt, ↓reduceIte]
        rw [hD.prev_eq (i + 1) (by omega)]
        have hi0 : i ≠ 0 := by omega
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hi0,
          Nat.add_sub_cancel]
        rw [hget (i - 1) (by omega)]
        simp only [show ¬ i - 1 < k by omega, ↓reduceDIte, show i - 1 + 1 = i by omega]
  · intro i hi
    rw [hget i hi]
    by_cases hik : i < k
    · simp only [hik, ↓reduceDIte]
      have hne_p : L[i]'(by omega) ≠ p := fun h => by
        have := (List.Nodup.getElem_inj_iff hD.nodup).mp (h.trans hpk.symm); omega
      simp only [hne_p, ↓reduceIte]
      by_cases hi_eq : i + 1 = k
      · have hprv_eq : prv = some (L[i]'(by omega)) := by
          rw [hprv]; simp [show k ≠ 0 by omega, show k - 1 = i by omega]
        simp only [hprv_eq, ↓reduceIte, hnxt]
        by_cases hlt1 : k + 1 < L.length
        · have hlt2 : i + 1 < (L.erase p).length := by omega
          simp only [hlt1, hlt2, ↓reduceDIte]
          rw [hget (i + 1) hlt2]
          simp only [show ¬ i + 1 < k by omega, ↓reduceDIte, show i + 1 + 1 = k + 1 by omega]
        · have hlt2 : ¬ i + 1 < (L.erase p).length := by omega
          simp [hlt1, hlt2]
      · have hne_prv : prv ≠ some (L[i]'(by omega)) := by
          rw [hprv]; split_ifs with hk0
          · simp
          · simp only [Option.some.injEq, ne_eq]
            intro hEq; have := (List.Nodup.getElem_inj_iff hD.nodup).mp hEq; omega
        simp only [hne_prv, ↓reduceIte]
        rw [hD.next_eq i (by omega)]
        have hlt1 : i + 1 < L.length := by omega
        have hlt2 : i + 1 < (L.erase p).length := by omega
        simp only [hlt1, hlt2, ↓reduceDIte]
        rw [hget (i + 1) hlt2]; simp [show i + 1 < k by omega]
    · simp only [hik, ↓reduceDIte]
      have hne_p : L[i + 1]'(by omega) ≠ p := fun h => by
        have := (List.Nodup.getElem_inj_iff hD.nodup).mp (h.trans hpk.symm); omega
      have hne_prv : prv ≠ some (L[i + 1]'(by omega)) := by
        rw [hprv]; split_ifs with hk0
        · simp
        · simp only [Option.some.injEq, ne_eq]
          intro hEq; have := (List.Nodup.getElem_inj_iff hD.nodup).mp hEq; omega
      simp only [hne_p, hne_prv, ↓reduceIte]
      rw [hD.next_eq (i + 1) (by omega)]
      by_cases hlt1 : i + 1 + 1 < L.length
      · have hlt2 : i + 1 < (L.erase p).length := by omega
        simp only [hlt1, hlt2, ↓reduceDIte]
        rw [hget (i + 1) hlt2]; simp [show ¬ i + 1 < k by omega]
      · have hlt2 : ¬ i + 1 < (L.erase p).length := by omega
        simp [hlt1, hlt2]

end SufDLL

/-! ## Section 2: Occurrence-Indexed Suffix Tree Predicates -/

section OccPredicates

variable {α : Type*}

/-- Non-empty suffix occurrences `(j, q)` (`j ∈ S.ids`, `q < |S_j|`) of an active set `S`. -/
@[expose] def activeOcc (S : ActiveSet α) : Finset (ℕ × ℕ) :=
  S.ids.biUnion fun j => (Finset.range (S.strOf j).length).image fun q => (j, q)

theorem mem_activeOcc_iff {S : ActiveSet α} {p : ℕ × ℕ} :
    p ∈ activeOcc S ↔ p.1 ∈ S.ids ∧ p.2 < (S.strOf p.1).length := by
  rcases p with ⟨j, q⟩
  simp only [activeOcc, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', q', hq', rfl, rfl⟩; exact ⟨hj', hq'⟩
  · rintro ⟨hj, hq⟩; exact ⟨j, hj, q, hq, rfl, rfl⟩

theorem card_activeOcc (S : ActiveSet α) : (activeOcc S).card = S.totalLen := by
  unfold activeOcc
  rw [ActiveSet.totalLen_eq_sum, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_range]
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨q₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨q₂, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

/-- Non-empty suffixes represented by a finite occurrence set `occ` over string array `strArr`. -/
@[expose] def OccSuffix (strArr : ℕ → Array α) (occ : Finset (ℕ × ℕ)) (w : List α) : Prop :=
  ∃ p ∈ occ, (strArr p.1).toList.drop p.2 = w

/-- Substrings (prefixes of active suffix occurrences, plus `[]`) for `occ` over `strArr`. -/
@[expose] def OccSubstr (strArr : ℕ → Array α) (occ : Finset (ℕ × ℕ)) (w : List α) : Prop :=
  w = [] ∨ ∃ p ∈ occ, w <+: (strArr p.1).toList.drop p.2

/-- Branching substrings for `occ` over `strArr`. -/
@[expose] def OccBranching (strArr : ℕ → Array α) (occ : Finset (ℕ × ℕ)) (w : List α) : Prop :=
  ∃ c₁ c₂ : α, c₁ ≠ c₂ ∧ OccSubstr strArr occ (w ++ [c₁]) ∧ OccSubstr strArr occ (w ++ [c₂])

/-- Explicit Weiner suffix tree nodes for an occurrence set `occ`: root `[]`, suffixes in `occ`,
and branching substrings of `occ`. -/
@[expose] def IsOccNode (strArr : ℕ → Array α) (occ : Finset (ℕ × ℕ)) (w : List α) : Prop :=
  w = [] ∨ OccSuffix strArr occ w ∨ OccBranching strArr occ w

theorem occSubstr_iff {strArr : ℕ → Array α} {occ : Finset (ℕ × ℕ)} {w : List α} :
    OccSubstr strArr occ w ↔ w = [] ∨ ∃ p ∈ occ, w <+: (strArr p.1).toList.drop p.2 := Iff.rfl

theorem occBranching_iff {strArr : ℕ → Array α} {occ : Finset (ℕ × ℕ)} {w : List α} :
    OccBranching strArr occ w ↔
      ∃ c₁ c₂ : α, c₁ ≠ c₂ ∧ OccSubstr strArr occ (w ++ [c₁]) ∧ OccSubstr strArr occ (w ++ [c₂]) :=
  Iff.rfl

theorem isOccNode_iff {strArr : ℕ → Array α} {occ : Finset (ℕ × ℕ)} {w : List α} :
    IsOccNode strArr occ w ↔ w = [] ∨ OccSuffix strArr occ w ∨ OccBranching strArr occ w :=
  Iff.rfl

theorem OccSubstr.of_prefix {strArr : ℕ → Array α} {occ : Finset (ℕ × ℕ)} {u w : List α}
    (hw : OccSubstr strArr occ w) (huw : u <+: w) : OccSubstr strArr occ u := by
  rcases hw with rfl | ⟨p, hp, hwp⟩
  · exact Or.inl (List.prefix_nil.mp huw)
  · exact Or.inr ⟨p, hp, huw.trans hwp⟩

theorem OccSuffix.occSubstr {strArr : ℕ → Array α} {occ : Finset (ℕ × ℕ)} {w : List α}
    (hw : OccSuffix strArr occ w) : OccSubstr strArr occ w := by
  rcases hw with ⟨p, hp, rfl⟩; exact Or.inr ⟨p, hp, List.prefix_rfl⟩

theorem IsOccNode.occSubstr {strArr : ℕ → Array α} {occ : Finset (ℕ × ℕ)} {w : List α}
    (hw : IsOccNode strArr occ w) : OccSubstr strArr occ w := by
  rcases hw with rfl | hs | ⟨c₁, _, _, h1, _⟩
  · exact Or.inl rfl
  · exact hs.occSubstr
  · exact h1.of_prefix (List.prefix_append w [c₁])

theorem OccSubstr.mono {strArr : ℕ → Array α} {occ₁ occ₂ : Finset (ℕ × ℕ)}
    (hsub : occ₁ ⊆ occ₂) {w : List α} (hw : OccSubstr strArr occ₁ w) :
    OccSubstr strArr occ₂ w :=
  hw.imp_right fun ⟨p, hp, hwp⟩ => ⟨p, hsub hp, hwp⟩

theorem IsOccNode.mono {strArr : ℕ → Array α} {occ₁ occ₂ : Finset (ℕ × ℕ)}
    (hsub : occ₁ ⊆ occ₂) {w : List α} (hw : IsOccNode strArr occ₁ w) :
    IsOccNode strArr occ₂ w := by
  rcases hw with rfl | ⟨p, hp, hwp⟩ | ⟨c₁, c₂, hne, h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨p, hsub hp, hwp⟩)
  · exact Or.inr (Or.inr ⟨c₁, c₂, hne, h1.mono hsub, h2.mono hsub⟩)

theorem occSubstr_activeOcc_iff {S : ActiveSet α} {strArr : ℕ → Array α}
    (hstr : ∀ j ∈ S.ids, (strArr j).toList = S.strOf j) {w : List α} :
    OccSubstr strArr (activeOcc S) w ↔ IsActiveSubstr S w := by
  constructor
  · rintro (rfl | ⟨p, hp, hwp⟩)
    · exact Or.inl rfl
    · obtain ⟨hj, _⟩ := mem_activeOcc_iff.mp hp
      rw [hstr p.1 hj] at hwp
      exact Or.inr ⟨p.1, hj, hwp.isInfix.trans (List.drop_suffix p.2 (S.strOf p.1)).isInfix⟩
  · rintro (rfl | ⟨j, hj, p, q, hpq⟩)
    · exact Or.inl rfl
    · by_cases hw : w = []
      · exact Or.inl hw
      · right
        have hlen : p.length < (S.strOf j).length := by
          have := congrArg List.length hpq
          have hwpos : 0 < w.length := List.length_pos_iff.mpr hw
          simp only [List.length_append] at this; omega
        refine ⟨(j, p.length), mem_activeOcc_iff.mpr ⟨hj, hlen⟩, ?_⟩
        rw [hstr j hj, ← hpq, List.append_assoc, List.drop_left]
        exact List.prefix_append w q

theorem occSuffix_activeOcc_iff {S : ActiveSet α} {strArr : ℕ → Array α}
    (hstr : ∀ j ∈ S.ids, (strArr j).toList = S.strOf j) {w : List α} :
    OccSuffix strArr (activeOcc S) w ↔ IsActiveSuffix S w ∧ w ≠ [] := by
  constructor
  · rintro ⟨⟨j, q⟩, hp, rfl⟩
    obtain ⟨hj, hq⟩ := mem_activeOcc_iff.mp hp
    dsimp only at hj hq
    rw [hstr j hj]
    refine ⟨⟨j, hj, List.drop_suffix q (S.strOf j)⟩, ?_⟩
    intro hnil
    have := congrArg List.length hnil
    simp only [List.length_drop, List.length_nil] at this; omega
  · rintro ⟨⟨j, hj, p, hp⟩, hw⟩
    have hlen : p.length < (S.strOf j).length := by
      have := congrArg List.length hp
      have hwpos : 0 < w.length := List.length_pos_iff.mpr hw
      simp only [List.length_append] at this; omega
    refine ⟨(j, p.length), mem_activeOcc_iff.mpr ⟨hj, hlen⟩, ?_⟩
    rw [hstr j hj, ← hp, List.drop_left]

theorem occBranching_activeOcc_iff {S : ActiveSet α} {strArr : ℕ → Array α}
    (hstr : ∀ j ∈ S.ids, (strArr j).toList = S.strOf j) {w : List α} :
    OccBranching strArr (activeOcc S) w ↔ IsSTreeBranching S w := by
  simp [OccBranching, isSTreeBranching_iff, occSubstr_activeOcc_iff hstr]

theorem isOccNode_activeOcc_iff {S : ActiveSet α} {strArr : ℕ → Array α}
    (hstr : ∀ j ∈ S.ids, (strArr j).toList = S.strOf j) {w : List α} :
    IsOccNode strArr (activeOcc S) w ↔ IsSTreeNode S w := by
  simp only [IsOccNode, isSTreeNode_iff, occSuffix_activeOcc_iff hstr,
    occBranching_activeOcc_iff hstr]
  by_cases hw : w = [] <;> simp [hw]

end OccPredicates

/-! ## Section 3: Concrete `ConcreteSTree` Data Structure & Invariants -/

section ConcreteSTreeDef

variable {α : Type}

/-- Concrete fully dynamic generalized Weiner suffix tree `STree(𝒮)` (`main.tex:559–617, 852–938`)
augmented with `LeafOrderTree` (`O(1)` active leaf pointers), `O(1)` intrusive per-node suffix
lists, and the induced `ComTrie(𝒮)` (`main.tex:861–888`). -/
structure ConcreteSTree (α : Type) where
  /-- Set of currently active suffix tree node ids (`0` is always the root). -/
  activeNodes : Finset ℕ
  /-- Cached cardinality `activeNodes.card` (avoids scanning `activeNodes` at query time). -/
  numActiveNodes : ℕ
  /-- Monotonic allocator for strictly fresh node ids. -/
  nextNodeId : ℕ
  /-- Active stored input strings indexed by string id `j` (`#[]` for inactive ids). -/
  strArr : ℕ → Array α
  /-- Set of active string identifiers `ind(𝒮)`. -/
  activeStrIds : Finset ℕ
  /-- Exact total length `‖𝒮‖` of currently active strings. -/
  totalStrLen : ℕ
  /-- String depth `|str(v)|` of each active node (`depth 0 = 0`). -/
  depth : ℕ → ℕ
  /-- Parent pointer in `STree` (`none` at root `0`). -/
  parent : ℕ → Option ℕ
  /-- Balanced 2–3–4 tree mapping first character of each compacted out-edge to its child node. -/
  edges : ℕ → BTree α ℕ
  /-- Suffix link pointer `slink(v)` (`none` at root `0`). -/
  slink : ℕ → Option ℕ
  /-- Number of active suffix occurrences `(j, q)` landing at node `v` (`0` at root `0`). -/
  sufCount : ℕ → ℕ
  /-- Head of the `O(1)` intrusive doubly-linked list of suffix occurrences at node `v`. -/
  sufHead : ℕ → Option (ℕ × ℕ)
  /-- Predecessor in the intrusive per-node suffix occurrence list. -/
  sufPrev : (ℕ × ℕ) → Option (ℕ × ℕ)
  /-- Successor in the intrusive per-node suffix occurrence list. -/
  sufNext : (ℕ × ℕ) → Option (ℕ × ℕ)
  /-- Exact total count of active suffix occurrence entries (`= ‖𝒮‖`). -/
  totalSufEntries : ℕ
  /-- Leonard et al. (2024) worst-case `O(1)` leaf-pointer maintenance structure. -/
  lot : LeafOrderTree
  /-- Node id representing string `S_j` for each active `j ∈ ind(𝒮)`. -/
  strNode : ℕ → ℕ
  /-- `some j` iff node `v` represents active string `S_j`. -/
  strId : ℕ → Option ℕ
  /-- `true` iff node `v` belongs to the induced tree of `Trie(𝒮)` (`main.tex:861–868`). -/
  inTrie : ℕ → Bool
  /-- Shallowest `ComTrie(𝒮)` descendant `des(v)` for every `v` with `inTrie v = true`. -/
  desPtr : ℕ → ℕ
  /-- Parent pointer in `ComTrie(𝒮)` (`none` at root `0`). -/
  comParent : ℕ → Option ℕ
  /-- Balanced 2–3–4 tree of outgoing `ComTrie(𝒮)` edges for each `ComTrie(𝒮)` node. -/
  comEdges : ℕ → BTree α ℕ
  /-- Exact total number of suffix tree edges `∑ v ∈ activeNodes, (edges v).size`. -/
  numEdges : ℕ
  /-- Exact total number of compacted trie edges `∑ v ∈ activeNodes, (comEdges v).size`. -/
  numComEdges : ℕ

/-- Working space (in machine words) of `ConcreteSTree`. -/
@[expose] def ConcreteSTree.space (st : ConcreteSTree α) : ℕ :=
  16 * st.numActiveNodes + 2 * st.numEdges + 2 * st.numComEdges +
    3 * st.totalSufEntries + st.totalStrLen

/-- Initial empty generalized suffix tree (only root `0` active). -/
@[expose] def ConcreteSTree.init : ConcreteSTree α where
  activeNodes := {0}
  numActiveNodes := 1
  nextNodeId := 1
  strArr _ := #[]
  activeStrIds := ∅
  totalStrLen := 0
  depth _ := 0
  parent _ := none
  edges _ := .leaf
  slink _ := none
  sufCount _ := 0
  sufHead _ := none
  sufPrev _ := none
  sufNext _ := none
  totalSufEntries := 0
  lot := LeafOrderTree.init
  strNode _ := 0
  strId _ := none
  inTrie v := v == 0
  desPtr _ := 0
  comParent _ := none
  comEdges _ := .leaf
  numEdges := 0
  numComEdges := 0

/-- Worst-case `O(1)` active string-suffix witness `(j, pos)` for any non-root node `v`:
queries `lot.getLeaf (2 * v)` and returns `sufHead (ℓ / 2)` (`main.tex:931–937`). -/
@[expose] def ConcreteSTree.nodeWitness (st : ConcreteSTree α) (v : ℕ) : Option (ℕ × ℕ) :=
  match st.lot.getLeaf (2 * v) with
  | none => none
  | some ℓ => st.sufHead (ℓ / 2)

/-- Worst-case `O(1)` access to character `k` of `str(v)` using `nodeWitness v`. -/
@[expose] def ConcreteSTree.nodeChar (st : ConcreteSTree α) (v k : ℕ) : Option α :=
  match st.nodeWitness v with
  | none => none
  | some (j, pos) => (st.strArr j)[pos + k]?

/-- Computable string label `str(v)` reconstructed from `nodeWitness v` and `depth v`. -/
@[expose] def ConcreteSTree.nodeStr (st : ConcreteSTree α) (v : ℕ) : List α :=
  if v = 0 then []
  else match st.nodeWitness v with
    | none => []
    | some (j, pos) => ((st.strArr j).toList.drop pos).take (st.depth v)

/-- `O(1)` intrusive push of suffix occurrence `p = (j, q)` onto node `v`'s suffix list. -/
@[expose, simps -fullyApplied] def ConcreteSTree.sufListPush (st : ConcreteSTree α) (v : ℕ)
    (p : ℕ × ℕ) : ConcreteSTree α :=
  let oldH := st.sufHead v
  { st with
    sufCount := fun x => if x = v then st.sufCount v + 1 else st.sufCount x
    sufHead := fun x => if x = v then some p else st.sufHead x
    sufPrev := fun x =>
      if x = p then none
      else if oldH = some x then some p
      else st.sufPrev x
    sufNext := fun x => if x = p then oldH else st.sufNext x
    totalSufEntries := st.totalSufEntries + 1 }

/-- `O(1)` intrusive removal of suffix occurrence `p = (j, q)` from node `v`'s suffix list. -/
@[expose, simps -fullyApplied] def ConcreteSTree.sufListRemove (st : ConcreteSTree α) (v : ℕ)
    (p : ℕ × ℕ) : ConcreteSTree α :=
  let prv := st.sufPrev p
  let nxt := st.sufNext p
  { st with
    sufCount := fun x => if x = v then st.sufCount v - 1 else st.sufCount x
    sufHead := fun x => if x = v ∧ st.sufHead v = some p then nxt else st.sufHead x
    sufPrev := fun x =>
      if x = p then none
      else if nxt = some x then prv
      else st.sufPrev x
    sufNext := fun x =>
      if x = p then none
      else if prv = some x then nxt
      else st.sufNext x
    totalSufEntries := st.totalSufEntries - 1 }

/-- Core structural invariant tying `st : ConcreteSTree α` to a finite occurrence set `occ`
(allowing a small set `pending` of nodes with deferred suffix links during McCreight steps). -/
structure ConcreteSTree.CoreValidRep [LinearOrder α] (occ : Finset (ℕ × ℕ)) (pending : Finset ℕ)
    (st : ConcreteSTree α) (label : ℕ → List α) (sufList : ℕ → List (ℕ × ℕ))
    (lotNodes lotLeaves : Finset ℕ) (lotChildren lotLeavesOf : ℕ → List ℕ)
    (lotRank : ℕ → ℕ) : Prop where
  /-- Every occurrence `(j, q) ∈ occ` is strictly within bounds of `st.strArr j`. -/
  occ_bounds : ∀ p ∈ occ, p.2 < (st.strArr p.1).size
  /-- Root `0` is always active. -/
  root_mem : 0 ∈ st.activeNodes
  /-- Cached node count equals `activeNodes.card`. -/
  numActive_eq : st.numActiveNodes = st.activeNodes.card
  /-- Every active node id is `< nextNodeId`. -/
  lt_next : ∀ v ∈ st.activeNodes, v < st.nextNodeId
  /-- Root `0` represents `[]`. -/
  label_root : label 0 = []
  /-- Stored depth equals `|label v|` on active nodes. -/
  depth_eq : ∀ v ∈ st.activeNodes, st.depth v = (label v).length
  /-- Every active node represents a node of `STree(occ)`. -/
  label_mem : ∀ v ∈ st.activeNodes, IsOccNode st.strArr occ (label v)
  /-- Distinct active nodes have distinct string labels. -/
  label_inj : ∀ u ∈ st.activeNodes, ∀ v ∈ st.activeNodes, label u = label v → u = v
  /-- Every node of `STree(occ)` is represented by an active node. -/
  label_surj : ∀ w, IsOccNode st.strArr occ w → ∃ v ∈ st.activeNodes, label v = w
  /-- Every node's outgoing edge dictionary is a well-formed `t = 2` B-tree. -/
  edges_wf : ∀ v ∈ st.activeNodes, BTree.IsWF 2 (st.edges v)
  /-- Compacted suffix tree edge specification. -/
  edges_spec : ∀ u ∈ st.activeNodes, ∀ c v,
    BTree.lookup c (st.edges u) = some v ↔
      v ∈ st.activeNodes ∧ label u ++ [c] <+: label v ∧
      ∀ w, IsOccNode st.strArr occ w → label u <+: w → w <+: label v →
        w = label u ∨ w = label v
  /-- Root has no parent. -/
  parent_root : st.parent 0 = none
  /-- Every non-root active node's `parent` points to its unique incoming edge source. -/
  parent_spec : ∀ v ∈ st.activeNodes, v ≠ 0 →
    ∃ u ∈ st.activeNodes, ∃ c, st.parent v = some u ∧ BTree.lookup c (st.edges u) = some v
  /-- Root has no suffix link. -/
  slink_root : st.slink 0 = none
  /-- Every non-root, non-pending active node has a valid suffix link `slink(a :: w) = w`. -/
  slink_spec : ∀ v ∈ st.activeNodes, v ≠ 0 → v ∉ pending →
    ∃ sv ∈ st.activeNodes, st.slink v = some sv ∧ label sv = (label v).tail
  /-- Per-node intrusive suffix lists satisfy `IsSufDLL`. -/
  sufDLL : ∀ v ∈ st.activeNodes, IsSufDLL (st.sufHead v) st.sufPrev st.sufNext (sufList v)
  /-- Stored `sufCount v` equals `(sufList v).length`. -/
  sufCount_eq : ∀ v ∈ st.activeNodes, st.sufCount v = (sufList v).length
  /-- Exact membership of `sufList v`: active occurrences in `occ` spelling `label v`. -/
  sufList_mem : ∀ v ∈ st.activeNodes, ∀ p,
    p ∈ sufList v ↔ p ∈ occ ∧ (st.strArr p.1).toList.drop p.2 = label v
  /-- Stored `totalSufEntries` equals `occ.card`. -/
  totalSuf_eq : st.totalSufEntries = occ.card
  /-- Underlying `LeafOrderTree` satisfies its full invariant. -/
  lot_valid : st.lot.Valid lotNodes lotLeaves lotChildren lotLeavesOf lotRank
  /-- Even `LeafOrderTree` nodes are `2 * v` for active `STree` nodes `v`. -/
  lotNodes_eq : lotNodes = st.activeNodes.image (2 * ·)
  /-- Odd `LeafOrderTree` leaves are `2 * v + 1` for active `STree` nodes with `sufCount v > 0`. -/
  lotLeaves_eq : lotLeaves =
    (st.activeNodes.filter fun v => 0 < st.sufCount v).image (fun v => 2 * v + 1)
  /-- Children of `2 * u` in `LeafOrderTree` are `2 * v` for `STree` children `v` of `u`,
  plus `2 * u + 1` whenever `0 < sufCount u`. -/
  lotChildren_mem : ∀ u ∈ st.activeNodes, ∀ z,
    z ∈ lotChildren (2 * u) ↔
      (∃ c v, BTree.lookup c (st.edges u) = some v ∧ z = 2 * v) ∨
      (0 < st.sufCount u ∧ z = 2 * u + 1)
  /-- Stored edge count matches exact sum of `BTree` sizes. -/
  numEdges_eq : st.numEdges = ∑ v ∈ st.activeNodes, (st.edges v).size

/-- Induced `ComTrie(S)` validity invariant on top of `ConcreteSTree` (`main.tex:861–888`). -/
structure ConcreteSTree.ComTrieValid [LinearOrder α] (S : ActiveSet α) (st : ConcreteSTree α)
    (label : ℕ → List α) : Prop where
  /-- Every active string `j ∈ S.ids` is mapped by `strNode j` to the active node spelling `S_j`. -/
  strNode_spec : ∀ j ∈ S.ids, st.strNode j ∈ st.activeNodes ∧ label (st.strNode j) = S.strOf j
  /-- `strId v = some j` iff `j ∈ S.ids` and `label v = S_j`. -/
  strId_spec : ∀ v ∈ st.activeNodes, ∀ j, st.strId v = some j ↔ j ∈ S.ids ∧ label v = S.strOf j
  /-- `inTrie v = true` iff `label v ∈ Trie(S)`. -/
  inTrie_spec : ∀ v ∈ st.activeNodes, st.inTrie v = true ↔ IsActiveTrieNode S (label v)
  /-- For `inTrie v = true`, `desPtr v` is the active node representing `activeDes S (label v)`. -/
  desPtr_spec : ∀ v ∈ st.activeNodes, st.inTrie v = true →
    st.desPtr v ∈ st.activeNodes ∧ label (st.desPtr v) = activeDes S (label v)
  /-- Every node's `comEdges` dictionary is a well-formed `t = 2` B-tree. -/
  comEdges_wf : ∀ v ∈ st.activeNodes, BTree.IsWF 2 (st.comEdges v)
  /-- Compacted trie edge specification on `ComTrie(S)` nodes. -/
  comEdges_spec : ∀ u ∈ st.activeNodes, ∀ c v,
    BTree.lookup c (st.comEdges u) = some v ↔
      IsActiveComTrieNode S (label u) ∧ v ∈ st.activeNodes ∧ IsActiveComTrieNode S (label v) ∧
      label u ++ [c] <+: label v ∧
      ∀ w, IsActiveComTrieNode S w → label u <+: w → w <+: label v →
        w = label u ∨ w = label v
  /-- Root has no `ComTrie` parent. -/
  comParent_root : st.comParent 0 = none
  /-- Every non-root `ComTrie(S)` node's `comParent` points to its unique `ComTrie` parent. -/
  comParent_spec : ∀ v ∈ st.activeNodes, v ≠ 0 → IsActiveComTrieNode S (label v) →
    ∃ u ∈ st.activeNodes, ∃ c, st.comParent v = some u ∧ BTree.lookup c (st.comEdges u) = some v
  /-- Non-`ComTrie` nodes carry empty `comEdges` dictionaries. -/
  comEdges_nonCom : ∀ u ∈ st.activeNodes, ¬ IsActiveComTrieNode S (label u) →
    st.comEdges u = .leaf
  /-- Stored `numComEdges` matches exact sum of `comEdges` sizes. -/
  numComEdges_eq : st.numComEdges = ∑ v ∈ st.activeNodes, (st.comEdges v).size

/-- Full validity invariant of `ConcreteSTree` for an active indexed string set `S : ActiveSet α`.
-/
@[expose] def ConcreteSTree.Valid [LinearOrder α] (S : ActiveSet α) (st : ConcreteSTree α) :
    Prop :=
  st.activeStrIds = S.ids ∧
  (∀ j, (st.strArr j).toList = S.strOf j) ∧
  st.totalStrLen = S.totalLen ∧
  ∃ label sufList lotNodes lotLeaves lotChildren lotLeavesOf lotRank,
    st.CoreValidRep (activeOcc S) ∅ label sufList
      lotNodes lotLeaves lotChildren lotLeavesOf lotRank ∧
    st.ComTrieValid S label

end ConcreteSTreeDef

/-! ## Section 4: Core Structural Properties, `O(1)` Witness Soundness & `O(n)` Space -/

section CoreProps

variable {α : Type} [LinearOrder α]

/-- Uniqueness of outgoing suffix tree child along a prefix path. -/
theorem ConcreteSTree.CoreValidRep.exists_child_prefix
    {occ pending st label sufList lotNodes lotLeaves lotChildren lotLeavesOf lotRank}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList
      lotNodes lotLeaves lotChildren lotLeavesOf lotRank)
    {u w : ℕ} (hu : u ∈ st.activeNodes) (hw : w ∈ st.activeNodes)
    (huw : label u <+: label w) (hne : u ≠ w) :
    ∃ c v, BTree.lookup c (st.edges u) = some v ∧ v ∈ st.activeNodes ∧ label v <+: label w := by
  have hlt : (label u).length < (label w).length :=
    lt_of_le_of_ne huw.length_le fun hlen =>
      hne (hC.label_inj u hu w hw (huw.eq_of_length hlen))
  let S_mid := st.activeNodes.filter fun x =>
    decide (label u <+: label x ∧ label x <+: label w ∧ (label u).length < (label x).length)
  have hS_ne : S_mid.Nonempty :=
    ⟨w, Finset.mem_filter.mpr ⟨hw, decide_eq_true ⟨huw, List.prefix_rfl, hlt⟩⟩⟩
  obtain ⟨v, hv_mem, hv_min⟩ := S_mid.exists_min_image (fun x => (label x).length) hS_ne
  have hv_f := Finset.mem_filter.mp hv_mem
  have hv_act : v ∈ st.activeNodes := hv_f.1
  obtain ⟨huv, hvw, hlt_v⟩ := of_decide_eq_true hv_f.2
  set c := (label v)[(label u).length]'hlt_v
  have huc : label u ++ [c] <+: label v := by
    have h1 := List.take_succ_eq_append_getElem (l := label v) (i := (label u).length) hlt_v
    have htk : (label v).take (label u).length = label u := by
      obtain ⟨r, hr⟩ := huv; rw [← hr]; simp
    rw [htk] at h1; rw [← h1]; exact List.take_prefix _ _
  refine ⟨c, v, (hC.edges_spec u hu c v).mpr ⟨hv_act, huc, fun z hz huz hzv => ?_⟩, hv_act, hvw⟩
  by_cases hzu : z = label u
  · exact Or.inl hzu
  · right
    have hlt_z : (label u).length < z.length :=
      lt_of_le_of_ne huz.length_le fun hlen => hzu (huz.eq_of_length hlen).symm
    obtain ⟨x, hx_act, hx_eq⟩ := hC.label_surj z hz
    have hx_in : x ∈ S_mid := Finset.mem_filter.mpr
      ⟨hx_act, decide_eq_true ⟨hx_eq ▸ huz, hx_eq ▸ hzv.trans hvw, hx_eq ▸ hlt_z⟩⟩
    have hle := hv_min x hx_in
    rw [hx_eq] at hle
    exact hzv.eq_of_length (Nat.le_antisymm hzv.length_le hle)

/-- Prefix-extension uniqueness: if `v` is an active node with `u` its `parent`, then `u` is
active and `label u` is a strict prefix of `label v`. -/
theorem ConcreteSTree.CoreValidRep.parent_prefix
    {occ pending st label sufList lotNodes lotLeaves lotChildren lotLeavesOf lotRank}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList
      lotNodes lotLeaves lotChildren lotLeavesOf lotRank)
    {v u : ℕ} (hv : v ∈ st.activeNodes) (hv0 : v ≠ 0) (hp : st.parent v = some u) :
    u ∈ st.activeNodes ∧ label u <+: label v ∧ (label u).length < (label v).length := by
  obtain ⟨u', hu', c, hp', hlk⟩ := hC.parent_spec v hv hv0
  have huu' : u = u' := Option.some.inj (hp.symm.trans hp')
  subst huu'
  have huc := ((hC.edges_spec u hu' c v).mp hlk).2.1
  have hlen := huc.length_le; simp only [List.length_append, List.length_singleton] at hlen
  exact ⟨hu', (List.prefix_append _ _).trans huc, by omega⟩

/-- Every leaf `ℓ ∈ lotLeavesOf (2 * v)` belongs to an active node `w = ℓ / 2` in `v`'s subtree
with `0 < sufCount w` and `label v <+: label w`. -/
theorem ConcreteSTree.CoreValidRep.leaf_of_mem_lotLeavesOf
    {occ pending st label sufList lotNodes lotLeaves lotChildren lotLeavesOf lotRank}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList
      lotNodes lotLeaves lotChildren lotLeavesOf lotRank) :
    ∀ {v : ℕ}, v ∈ st.activeNodes → ∀ ℓ ∈ lotLeavesOf (2 * v),
      ℓ % 2 = 1 ∧ ℓ / 2 ∈ st.activeNodes ∧ 0 < st.sufCount (ℓ / 2) ∧
      label v <+: label (ℓ / 2) := by
  let M := (lotNodes ∪ lotLeaves).sup lotRank
  have hrec : ∀ d v, v ∈ st.activeNodes → M - lotRank (2 * v) ≤ d →
      ∀ ℓ ∈ lotLeavesOf (2 * v),
        ℓ % 2 = 1 ∧ ℓ / 2 ∈ st.activeNodes ∧ 0 < st.sufCount (ℓ / 2) ∧
        label v <+: label (ℓ / 2) := by
    intro d
    induction d with
    | zero =>
      intro v hv hle ℓ hℓ
      have h2v : 2 * v ∈ lotNodes := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
      rw [hC.lot_valid.leavesOf_node (2 * v) h2v] at hℓ
      obtain ⟨z, hz_ch, _⟩ := List.mem_flatMap.mp hℓ
      have hz_mem : z ∈ lotNodes ∨ z ∈ lotLeaves := hC.lot_valid.child_mem (2 * v) h2v z hz_ch
      have hz_le : lotRank z ≤ M := Finset.le_sup (f := lotRank) (Finset.mem_union.mpr hz_mem)
      have hlt : lotRank (2 * v) < lotRank z := hC.lot_valid.rank_lt (2 * v) h2v z hz_ch
      omega
    | succ d ih =>
      intro v hv hle ℓ hℓ
      have h2v : 2 * v ∈ lotNodes := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
      rw [hC.lot_valid.leavesOf_node (2 * v) h2v] at hℓ
      obtain ⟨z, hz_ch, hℓz⟩ := List.mem_flatMap.mp hℓ
      rcases (hC.lotChildren_mem v hv z).mp hz_ch with ⟨c, u, hlk, rfl⟩ | ⟨hpos, rfl⟩
      · obtain ⟨hu, hvu, _⟩ := (hC.edges_spec v hv c u).mp hlk
        have hlt : lotRank (2 * v) < lotRank (2 * u) := hC.lot_valid.rank_lt (2 * v) h2v _ hz_ch
        have h2u_le : lotRank (2 * u) ≤ M :=
          Finset.le_sup (f := lotRank)
            (Finset.mem_union.mpr (Or.inl (hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩)))
        obtain ⟨hodd, hw, hsc, huw⟩ := ih u hu (by omega) ℓ hℓz
        exact ⟨hodd, hw, hsc, ((List.prefix_append _ _).trans hvu).trans huw⟩
      · have hleaf : 2 * v + 1 ∈ lotLeaves :=
          hC.lotLeaves_eq ▸ Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hpos⟩, rfl⟩
        rw [hC.lot_valid.leavesOf_leaf (2 * v + 1) hleaf, List.mem_singleton] at hℓz
        subst hℓz
        refine ⟨by omega, ?_, ?_, ?_⟩
        · simpa [show (2 * v + 1) / 2 = v by omega] using hv
        · simpa [show (2 * v + 1) / 2 = v by omega] using hpos
        · simp [show (2 * v + 1) / 2 = v by omega]
  intro v hv ℓ hℓ
  exact hrec (M - lotRank (2 * v)) v hv le_rfl ℓ hℓ

/-- **Worst-case `O(1)` active leaf-witness soundness (`main.tex:931–937`)**:
for every non-root active node `v`, `st.nodeWitness v` returns `some (j, pos)` with `(j, pos) ∈ occ`
and `label v <+: (st.strArr j).toList.drop pos`. -/
theorem ConcreteSTree.CoreValidRep.nodeWitness_spec
    {occ pending st label sufList lotNodes lotLeaves lotChildren lotLeavesOf lotRank}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList
      lotNodes lotLeaves lotChildren lotLeavesOf lotRank)
    {v : ℕ} (hv : v ∈ st.activeNodes) (hv0 : v ≠ 0) :
    ∃ p ∈ occ, st.nodeWitness v = some p ∧ label v <+: (st.strArr p.1).toList.drop p.2 := by
  have h2v : 2 * v ∈ lotNodes := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
  have hne_lo : lotLeavesOf (2 * v) ≠ [] :=
    hC.lot_valid.leavesOf_nonempty (2 * v) (Or.inl ⟨h2v, by omega⟩)
  obtain ⟨ℓ, hℓ_mem, _, hget⟩ := hC.lot_valid.getLeaf_spec h2v hne_lo
  obtain ⟨_, hw, hpos, hvw⟩ := hC.leaf_of_mem_lotLeavesOf hv ℓ hℓ_mem
  have hne : sufList (ℓ / 2) ≠ [] := by
    rw [← List.length_pos_iff, ← hC.sufCount_eq (ℓ / 2) hw]; exact hpos
  obtain ⟨p, hp_mem, hhd⟩ := (hC.sufDLL (ℓ / 2) hw).head_mem hne
  obtain ⟨hp_occ, hp_str⟩ := (hC.sufList_mem (ℓ / 2) hw p).mp hp_mem
  refine ⟨p, hp_occ, ?_, hp_str.symm ▸ hvw⟩
  simp [ConcreteSTree.nodeWitness, hget, hhd]

/-- The computable string label `st.nodeStr v` agrees identically with `label v` on all active
nodes, independent of which leaf `LeafOrderTree.getLeaf` returns. -/
theorem ConcreteSTree.CoreValidRep.nodeStr_eq
    {occ pending st label sufList lotNodes lotLeaves lotChildren lotLeavesOf lotRank}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList
      lotNodes lotLeaves lotChildren lotLeavesOf lotRank)
    {v : ℕ} (hv : v ∈ st.activeNodes) :
    st.nodeStr v = label v := by
  by_cases hv0 : v = 0
  · subst hv0; simp [ConcreteSTree.nodeStr, hC.label_root]
  · obtain ⟨p, _, hwit, hpref⟩ := hC.nodeWitness_spec hv hv0
    simp only [ConcreteSTree.nodeStr, hv0, ↓reduceIte, hwit, hC.depth_eq v hv]
    obtain ⟨r, hr⟩ := hpref
    rw [← hr, List.take_left]

/-- Worst-case `O(1)` character lookup `st.nodeChar v k` equals `(label v)[k]?` for every
`k < st.depth v`. -/
theorem ConcreteSTree.CoreValidRep.nodeChar_eq
    {occ pending st label sufList lotNodes lotLeaves lotChildren lotLeavesOf lotRank}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList
      lotNodes lotLeaves lotChildren lotLeavesOf lotRank)
    {v k : ℕ} (hv : v ∈ st.activeNodes) (hk : k < st.depth v) :
    st.nodeChar v k = (label v)[k]? := by
  have hv0 : v ≠ 0 := by
    intro h0; subst h0; rw [hC.depth_eq 0 hv, hC.label_root] at hk; simp at hk
  obtain ⟨p, _, hwit, hpref⟩ := hC.nodeWitness_spec hv hv0
  have hlen : k < (label v).length := hC.depth_eq v hv ▸ hk
  obtain ⟨r, hr⟩ := hpref
  simp only [ConcreteSTree.nodeChar, hwit]
  have hlen_arr : p.2 + k < (st.strArr p.1).size := by
    have := congrArg List.length hr
    simp only [List.length_append, List.length_drop, Array.length_toList] at this
    omega
  rw [Array.getElem?_eq_getElem hlen_arr, List.getElem?_eq_getElem hlen]
  congr 1
  have h1 : (st.strArr p.1)[p.2 + k] = ((st.strArr p.1).toList.drop p.2)[k]'(by
      simp only [List.length_drop, Array.length_toList]; omega) := by
    simp [List.getElem_drop]
  rw [h1]
  have h2 : ((st.strArr p.1).toList.drop p.2)[k]'(by
      simp only [List.length_drop, Array.length_toList]; omega) =
      (label v ++ r)[k]'(by rw [List.length_append]; omega) := by
    simp only [hr]
  rw [h2, List.getElem_append_left hlen]

/-- Tree edge count bound: `∑ v ∈ activeNodes, (edges v).size ≤ activeNodes.card`. -/
theorem ConcreteSTree.CoreValidRep.numEdges_le
    {occ pending st label sufList lotNodes lotLeaves lotChildren lotLeavesOf lotRank}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList
      lotNodes lotLeaves lotChildren lotLeavesOf lotRank) :
    st.numEdges ≤ st.activeNodes.card := by
  rw [hC.numEdges_eq]
  let childSet (u : ℕ) : Finset ℕ := (st.edges u).toList.toFinset.image Prod.snd
  have hcard_eq : ∀ u ∈ st.activeNodes, (st.edges u).size = (childSet u).card := by
    intro u hu
    have hwf := hC.edges_wf u hu
    have hinj : Set.InjOn Prod.snd ((st.edges u).toList.toFinset : Set (α × ℕ)) := by
      rintro ⟨c₁, v₁⟩ h1 ⟨c₂, v₂⟩ h2 heq
      dsimp only at heq; subst heq
      have hlk1 := (btree_lookup_eq_some_iff hwf).mpr (List.mem_toFinset.mp h1)
      have hlk2 := (btree_lookup_eq_some_iff hwf).mpr (List.mem_toFinset.mp h2)
      have hp1 := ((hC.edges_spec u hu c₁ v₁).mp hlk1).2.1
      have hp2 := ((hC.edges_spec u hu c₂ v₁).mp hlk2).2.1
      obtain ⟨r₁, hr₁⟩ := hp1; obtain ⟨r₂, hr₂⟩ := hp2
      have hget : (label u ++ [c₁] ++ r₁)[(label u).length]? =
          (label u ++ [c₂] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
      have hc : c₁ = c₂ := by simpa [List.append_assoc] using hget
      exact Prod.ext hc rfl
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup (btree_toList_nodup hwf),
      BTree.length_toList]
  have hdisj : Set.PairwiseDisjoint (st.activeNodes : Set ℕ) childSet := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨⟨c₁, v₁⟩, h1, hveq1⟩
    rcases Finset.mem_image.mp hv₂ with ⟨⟨c₂, v₂⟩, h2, hveq2⟩
    dsimp only at hveq1 hveq2; rw [hveq1] at h1; rw [hveq2] at h2
    have hlk1 := (btree_lookup_eq_some_iff (hC.edges_wf u₁ hu₁)).mpr (List.mem_toFinset.mp h1)
    have hlk2 := (btree_lookup_eq_some_iff (hC.edges_wf u₂ hu₂)).mpr (List.mem_toFinset.mp h2)
    have hs1 := (hC.edges_spec u₁ hu₁ c₁ v).mp hlk1
    have hs2 := (hC.edges_spec u₂ hu₂ c₂ v).mp hlk2
    have hle1 : (label u₁).length < (label v).length := by
      have := hs1.2.1.length_le; simp at this; omega
    have hle2 : (label u₂).length < (label v).length := by
      have := hs2.2.1.length_le; simp at this; omega
    have hu1_v : label u₁ <+: label v := (List.prefix_append _ _).trans hs1.2.1
    have hu2_v : label u₂ <+: label v := (List.prefix_append _ _).trans hs2.2.1
    by_cases hlen : (label u₁).length ≤ (label u₂).length
    · have h12 : label u₁ <+: label u₂ := List.prefix_of_prefix_length_le hu1_v hu2_v hlen
      rcases hs1.2.2 (label u₂) (hC.label_mem u₂ hu₂) h12 hu2_v with hEq | hEq
      · exact hne (hC.label_inj u₁ hu₁ u₂ hu₂ hEq.symm)
      · rw [hEq] at hle2; omega
    · have h21 : label u₂ <+: label u₁ := List.prefix_of_prefix_length_le hu2_v hu1_v (by omega)
      rcases hs2.2.2 (label u₁) (hC.label_mem u₁ hu₁) h21 hu1_v with hEq | hEq
      · exact hne (hC.label_inj u₁ hu₁ u₂ hu₂ hEq)
      · rw [hEq] at hle1; omega
  have hsub : st.activeNodes.biUnion childSet ⊆ st.activeNodes := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨u, hu, hvu⟩
    rcases Finset.mem_image.mp hvu with ⟨⟨c, v'⟩, hm, rfl⟩
    exact ((hC.edges_spec u hu c v').mp
      ((btree_lookup_eq_some_iff (hC.edges_wf u hu)).mpr (List.mem_toFinset.mp hm))).1
  calc
    ∑ u ∈ st.activeNodes, (st.edges u).size = ∑ u ∈ st.activeNodes, (childSet u).card :=
      Finset.sum_congr rfl hcard_eq
    _ = (st.activeNodes.biUnion childSet).card := (Finset.card_biUnion hdisj).symm
    _ ≤ st.activeNodes.card := Finset.card_le_card hsub

/-- Compacted trie edge count bound: `numComEdges ≤ activeNodes.card`. -/
theorem ConcreteSTree.ComTrieValid.numComEdges_le
    {occ pending S st label sufList lotNodes lotLeaves lotChildren lotLeavesOf lotRank}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList
      lotNodes lotLeaves lotChildren lotLeavesOf lotRank)
    (hT : st.ComTrieValid S label) :
    st.numComEdges ≤ st.activeNodes.card := by
  rw [hT.numComEdges_eq]
  let childSet (u : ℕ) : Finset ℕ := (st.comEdges u).toList.toFinset.image Prod.snd
  have hcard_eq : ∀ u ∈ st.activeNodes, (st.comEdges u).size = (childSet u).card := by
    intro u hu
    have hwf := hT.comEdges_wf u hu
    have hinj : Set.InjOn Prod.snd ((st.comEdges u).toList.toFinset : Set (α × ℕ)) := by
      rintro ⟨c₁, v₁⟩ h1 ⟨c₂, v₂⟩ h2 heq
      dsimp only at heq; subst heq
      have hlk1 := (btree_lookup_eq_some_iff hwf).mpr (List.mem_toFinset.mp h1)
      have hlk2 := (btree_lookup_eq_some_iff hwf).mpr (List.mem_toFinset.mp h2)
      have hp1 := ((hT.comEdges_spec u hu c₁ v₁).mp hlk1).2.2.2.1
      have hp2 := ((hT.comEdges_spec u hu c₂ v₁).mp hlk2).2.2.2.1
      obtain ⟨r₁, hr₁⟩ := hp1; obtain ⟨r₂, hr₂⟩ := hp2
      have hget : (label u ++ [c₁] ++ r₁)[(label u).length]? =
          (label u ++ [c₂] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
      have hc : c₁ = c₂ := by simpa [List.append_assoc] using hget
      exact Prod.ext hc rfl
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup (btree_toList_nodup hwf),
      BTree.length_toList]
  have hdisj : Set.PairwiseDisjoint (st.activeNodes : Set ℕ) childSet := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨⟨c₁, v₁⟩, h1, hveq1⟩
    rcases Finset.mem_image.mp hv₂ with ⟨⟨c₂, v₂⟩, h2, hveq2⟩
    dsimp only at hveq1 hveq2; rw [hveq1] at h1; rw [hveq2] at h2
    have hlk1 := (btree_lookup_eq_some_iff (hT.comEdges_wf u₁ hu₁)).mpr (List.mem_toFinset.mp h1)
    have hlk2 := (btree_lookup_eq_some_iff (hT.comEdges_wf u₂ hu₂)).mpr (List.mem_toFinset.mp h2)
    have hs1 := (hT.comEdges_spec u₁ hu₁ c₁ v).mp hlk1
    have hs2 := (hT.comEdges_spec u₂ hu₂ c₂ v).mp hlk2
    have hle1 : (label u₁).length < (label v).length := by
      have := hs1.2.2.2.1.length_le; simp at this; omega
    have hle2 : (label u₂).length < (label v).length := by
      have := hs2.2.2.2.1.length_le; simp at this; omega
    have hu1_v : label u₁ <+: label v := (List.prefix_append _ _).trans hs1.2.2.2.1
    have hu2_v : label u₂ <+: label v := (List.prefix_append _ _).trans hs2.2.2.2.1
    by_cases hlen : (label u₁).length ≤ (label u₂).length
    · have h12 : label u₁ <+: label u₂ := List.prefix_of_prefix_length_le hu1_v hu2_v hlen
      rcases hs1.2.2.2.2 (label u₂) hs2.1 h12 hu2_v with hEq | hEq
      · exact hne (hC.label_inj u₁ hu₁ u₂ hu₂ hEq.symm)
      · rw [hEq] at hle2; omega
    · have h21 : label u₂ <+: label u₁ := List.prefix_of_prefix_length_le hu2_v hu1_v (by omega)
      rcases hs2.2.2.2.2 (label u₁) hs1.1 h21 hu1_v with hEq | hEq
      · exact hne (hC.label_inj u₁ hu₁ u₂ hu₂ hEq)
      · rw [hEq] at hle1; omega
  have hsub : st.activeNodes.biUnion childSet ⊆ st.activeNodes := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨u, hu, hvu⟩
    rcases Finset.mem_image.mp hvu with ⟨⟨c, v'⟩, hm, rfl⟩
    exact ((hT.comEdges_spec u hu c v').mp
      ((btree_lookup_eq_some_iff (hT.comEdges_wf u hu)).mpr (List.mem_toFinset.mp hm))).2.1
  calc
    ∑ u ∈ st.activeNodes, (st.comEdges u).size = ∑ u ∈ st.activeNodes, (childSet u).card :=
      Finset.sum_congr rfl hcard_eq
    _ = (st.activeNodes.biUnion childSet).card := (Finset.card_biUnion hdisj).symm
    _ ≤ st.activeNodes.card := Finset.card_le_card hsub

/-- **Linear `O(‖𝒮‖)` space bound (`main.tex:594, 890, 963`)**:
every valid `ConcreteSTree` for `S` occupies at most `44 * S.totalLen + 20` words. -/
theorem ConcreteSTree.Valid.space_le {S : ActiveSet α} {st : ConcreteSTree α}
    (hV : st.Valid S) : st.space ≤ 44 * S.totalLen + 20 := by
  obtain ⟨_, hstr, htot, label, sufList, lN, lL, lC, lLO, lR, hC, hT⟩ := hV
  have hcard_nodes : st.activeNodes.card ≤ (streeNodes S).card := by
    have hinj : Set.InjOn label (st.activeNodes : Set ℕ) :=
      fun u hu v hv heq => hC.label_inj u hu v hv heq
    have hsub : st.activeNodes.image label ⊆ streeNodes S := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      rw [mem_streeNodes_iff, ← isOccNode_activeOcc_iff (fun j _ => hstr j)]
      exact hC.label_mem v hv
    calc
      st.activeNodes.card = (st.activeNodes.image label).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (streeNodes S).card := Finset.card_le_card hsub
  have hstree := card_streeNodes_le S
  have hne := hC.numEdges_le
  have hnc := hT.numComEdges_le hC
  have hsuf : st.totalSufEntries = S.totalLen := hC.totalSuf_eq.trans (card_activeOcc S)
  have hna := hC.numActive_eq
  unfold ConcreteSTree.space
  omega

/-- Initial empty suffix tree `ConcreteSTree.init` satisfies `Valid ActiveSet.empty`. -/
theorem ConcreteSTree.init_valid : (ConcreteSTree.init (α := α)).Valid ActiveSet.empty := by
  have hocc_empty : activeOcc (ActiveSet.empty (α := α)) = ∅ := by
    ext p; simp [mem_activeOcc_iff]
  have hnode_empty : ∀ w : List α, IsOccNode (fun _ => #[]) ∅ w ↔ w = [] := by
    intro w; simp [IsOccNode, OccSuffix, OccBranching, OccSubstr]
  have hcom_empty : ∀ w : List α, IsActiveComTrieNode (ActiveSet.empty (α := α)) w ↔ w = [] :=
    fun _ => isActiveComTrieNode_empty_iff
  have htrie_empty : ∀ w : List α, IsActiveTrieNode (ActiveSet.empty (α := α)) w ↔ w = [] :=
    fun _ => isActiveTrieNode_empty_iff
  refine ⟨rfl, fun _ => rfl, by simp [ConcreteSTree.init],
    fun _ => [], fun _ => [], {0}, ∅, fun _ => [], fun _ => [], fun _ => 0, ?_, ?_⟩
  · rw [hocc_empty]
    exact {
      occ_bounds := fun _ h => absurd h (Finset.notMem_empty _)
      root_mem := Finset.mem_singleton_self 0
      numActive_eq := rfl
      lt_next := fun v hv => by
        simp only [ConcreteSTree.init, Finset.mem_singleton] at hv ⊢; omega
      label_root := rfl
      depth_eq := fun _ _ => rfl
      label_mem := fun _ _ => Or.inl rfl
      label_inj := fun u hu v hv _ => by
        simp only [ConcreteSTree.init, Finset.mem_singleton] at hu hv; omega
      label_surj := fun w hw => ⟨0, Finset.mem_singleton_self 0, ((hnode_empty w).mp hw).symm⟩
      edges_wf := fun _ _ => btree_isWF_leaf
      edges_spec := fun u hu c v => by
        simp only [ConcreteSTree.init, BTree.lookup_leaf, reduceCtorEq, false_iff, not_and]
        intro _ hpre; simp at hpre
      parent_root := rfl
      parent_spec := fun v hv hv0 => by
        simp only [ConcreteSTree.init, Finset.mem_singleton] at hv; exact absurd hv hv0
      slink_root := rfl
      slink_spec := fun v hv hv0 _ => by
        simp only [ConcreteSTree.init, Finset.mem_singleton] at hv; exact absurd hv hv0
      sufDLL := fun _ _ => IsSufDLL.nil _ _
      sufCount_eq := fun _ _ => rfl
      sufList_mem := fun _ _ _ => by simp
      totalSuf_eq := rfl
      lot_valid := LeafOrderTree.init_valid
      lotNodes_eq := by simp [ConcreteSTree.init]
      lotLeaves_eq := by simp [ConcreteSTree.init]
      lotChildren_mem := fun u hu z => by
        simp only [ConcreteSTree.init, List.not_mem_nil, BTree.lookup_leaf, reduceCtorEq,
          false_and, exists_false, lt_self_iff_false, or_self]
      numEdges_eq := by simp [ConcreteSTree.init, BTree.size]
    }
  · exact {
      strNode_spec := fun _ hj => absurd hj (Finset.notMem_empty _)
      strId_spec := fun _ _ _ => by simp [ConcreteSTree.init]
      inTrie_spec := fun v hv => by
        simp only [ConcreteSTree.init, Finset.mem_singleton] at hv
        subst hv; simp [ConcreteSTree.init, htrie_empty]
      desPtr_spec := fun v hv _ => by
        simp only [ConcreteSTree.init, Finset.mem_singleton] at hv
        subst hv
        have hdes : activeDes (ActiveSet.empty (α := α)) [] = [] := by
          obtain ⟨hc, _, _⟩ := activeDes_spec (S := ActiveSet.empty (α := α)) (Or.inl rfl)
          exact (hcom_empty _).mp hc
        exact ⟨Finset.mem_singleton_self 0, hdes.symm⟩
      comEdges_wf := fun _ _ => btree_isWF_leaf
      comEdges_spec := fun u hu c v => by
        simp only [ConcreteSTree.init, BTree.lookup_leaf, reduceCtorEq, false_iff, not_and]
        intro _ _ _ hpre; simp at hpre
      comParent_root := rfl
      comParent_spec := fun v hv hv0 _ => by
        simp only [ConcreteSTree.init, Finset.mem_singleton] at hv; exact absurd hv hv0
      comEdges_nonCom := fun _ _ _ => rfl
      numComEdges_eq := by simp [ConcreteSTree.init, BTree.size]
    }

end CoreProps

end Papers.arxiv_2407_17814
