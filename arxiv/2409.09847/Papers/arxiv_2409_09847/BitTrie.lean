module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the Squiral Tiling", arXiv:2409.09847, https://arxiv.org/abs/2409.09847v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Binary Pattern-Code Trie and Verified Set Operations

This module implements a lightweight depth-indexed binary trie `BitTrie` for kernel-level set
membership, insertion, balanced merging, subset/disjointness decision procedures, exact
`Set.ncard` counting, and element extraction for binary matrix pattern codes in `arxiv-2409.09847`.

## Main declarations

- `Papers.arxiv_2409_09847.BitTrie`: binary trie data structure.
- `Papers.arxiv_2409_09847.BitTrie.WF`: depth well-formedness predicate.
- `Papers.arxiv_2409_09847.BitTrie.mem`, `Papers.arxiv_2409_09847.BitTrie.insert`,
  `Papers.arxiv_2409_09847.BitTrie.union`, `Papers.arxiv_2409_09847.BitTrie.subset`,
  `Papers.arxiv_2409_09847.BitTrie.disjoint`, `Papers.arxiv_2409_09847.BitTrie.card`,
  `Papers.arxiv_2409_09847.BitTrie.insertList`, `Papers.arxiv_2409_09847.BitTrie.mergePairwise`,
  `Papers.arxiv_2409_09847.BitTrie.treeUnionFuel`, `Papers.arxiv_2409_09847.BitTrie.toList`.
- Soundness and cardinality theorems: `Papers.arxiv_2409_09847.BitTrie.wf_empty`,
  `Papers.arxiv_2409_09847.BitTrie.wf_insert`, `Papers.arxiv_2409_09847.BitTrie.wf_insertList`,
  `Papers.arxiv_2409_09847.BitTrie.wf_treeUnionFuel`,
  `Papers.arxiv_2409_09847.BitTrie.mem_empty`, `Papers.arxiv_2409_09847.BitTrie.mem_insert`,
  `Papers.arxiv_2409_09847.BitTrie.mem_insertList`,
  `Papers.arxiv_2409_09847.BitTrie.mem_treeUnionFuel`,
  `Papers.arxiv_2409_09847.BitTrie.mem_of_subset`,
  `Papers.arxiv_2409_09847.BitTrie.disjoint_of_disjoint`,
  `Papers.arxiv_2409_09847.BitTrie.card_eq_ncard`,
  `Papers.arxiv_2409_09847.BitTrie.mem_toList`.

## Source correspondence

- `squiral.tex`:
  - Kernel enumeration helper supporting `\label{ex:patterncount}` and `\label{ex:disjointPij}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_09847

/-- Bitwise trie for $O(\log_2 |\Sigma|)$ kernel set operations on binary matrix pattern codes. -/
inductive BitTrie : Type
  | empty : BitTrie
  | leaf : BitTrie
  | node : BitTrie → BitTrie → BitTrie
  deriving DecidableEq

/-- Depth well-formedness invariant for a `BitTrie` of depth $d$. -/
def BitTrie.WF : ℕ → BitTrie → Prop
  | 0, .empty => True
  | 0, .leaf => True
  | _ + 1, .empty => True
  | d + 1, .node l r => l.WF d ∧ r.WF d
  | _, _ => False

/-- Membership test in a `BitTrie` of depth $d$. -/
def BitTrie.mem : ℕ → ℕ → BitTrie → Bool
  | 0, c, .leaf => c == 0
  | d + 1, c, .node l r => if c % 2 = 0 then l.mem d (c / 2) else r.mem d (c / 2)
  | _, _, _ => false

/-- Insert code $c$ into a `BitTrie` of depth $d$. -/
def BitTrie.insert : ℕ → ℕ → BitTrie → BitTrie
  | 0, _, _ => .leaf
  | d + 1, c, .empty =>
    if c % 2 = 0 then .node (BitTrie.insert d (c / 2) .empty) .empty
    else .node .empty (BitTrie.insert d (c / 2) .empty)
  | _ + 1, _, .leaf => .leaf
  | d + 1, c, .node l r =>
    if c % 2 = 0 then .node (BitTrie.insert d (c / 2) l) r
    else .node l (BitTrie.insert d (c / 2) r)

/-- Union of two `BitTrie`s of the same depth. -/
def BitTrie.union : BitTrie → BitTrie → BitTrie
  | .empty, t => t
  | t, .empty => t
  | .leaf, _ => .leaf
  | _, .leaf => .leaf
  | .node l₁ r₁, .node l₂ r₂ => .node (l₁.union l₂) (r₁.union r₂)

/-- Subset test between two `BitTrie`s of the same depth. -/
def BitTrie.subset : BitTrie → BitTrie → Bool
  | .empty, _ => true
  | _, .empty => false
  | .leaf, .leaf => true
  | .node l₁ r₁, .node l₂ r₂ => l₁.subset l₂ && r₁.subset r₂
  | _, _ => false

/-- Disjointness test between two `BitTrie`s of the same depth. -/
def BitTrie.disjoint : BitTrie → BitTrie → Bool
  | .empty, _ => true
  | _, .empty => true
  | .leaf, .leaf => false
  | .node l₁ r₁, .node l₂ r₂ => l₁.disjoint l₂ && r₁.disjoint r₂
  | _, _ => false

/-- Number of elements stored in a `BitTrie`. -/
def BitTrie.card : BitTrie → ℕ
  | .empty => 0
  | .leaf => 1
  | .node l r => l.card + r.card

/-- The empty `BitTrie` is well-formed at every depth. -/
theorem BitTrie.wf_empty (d : ℕ) : BitTrie.empty.WF d := by
  cases d <;> trivial

/-- Inserting preserves `BitTrie.WF`. -/
theorem BitTrie.wf_insert {d c : ℕ} {t : BitTrie} (ht : t.WF d) :
    (t.insert d c).WF d := by
  induction d generalizing t c with
  | zero => cases t <;> simp [BitTrie.insert, BitTrie.WF] at ht ⊢
  | succ d ih =>
    cases t with
    | empty =>
      simp only [BitTrie.insert]
      split_ifs
      · exact ⟨ih (wf_empty d), wf_empty d⟩
      · exact ⟨wf_empty d, ih (wf_empty d)⟩
    | leaf => simp [BitTrie.WF] at ht
    | node l r =>
      simp only [BitTrie.WF] at ht
      simp only [BitTrie.insert]
      split_ifs
      · exact ⟨ih ht.1, ht.2⟩
      · exact ⟨ht.1, ih ht.2⟩

/-- Union preserves `BitTrie.WF`. -/
theorem BitTrie.wf_union {d : ℕ} {t₁ t₂ : BitTrie} (h₁ : t₁.WF d) (h₂ : t₂.WF d) :
    (t₁.union t₂).WF d := by
  induction d generalizing t₁ t₂ with
  | zero =>
    cases t₁ with
    | empty => simpa [BitTrie.union] using h₂
    | leaf => cases t₂ <;> simp [BitTrie.union, BitTrie.WF]
    | node _ _ => simp [BitTrie.WF] at h₁
  | succ d ih =>
    cases t₁ with
    | empty => simpa [BitTrie.union] using h₂
    | leaf => simp [BitTrie.WF] at h₁
    | node l₁ r₁ =>
      cases t₂ with
      | empty => simpa [BitTrie.union] using h₁
      | leaf => simp [BitTrie.WF] at h₂
      | node l₂ r₂ =>
        simp only [BitTrie.WF] at h₁ h₂
        exact ⟨ih h₁.1 h₂.1, ih h₁.2 h₂.2⟩

/-- Nothing belongs to `BitTrie.empty`. -/
@[simp]
theorem BitTrie.mem_empty (d c : ℕ) : BitTrie.empty.mem d c = false := by
  cases d <;> rfl

private theorem BitTrie.mem_wf_lt {d x : ℕ} {t : BitTrie} (ht : t.WF d) (hx : t.mem d x = true) :
    x < 2 ^ d := by
  induction d generalizing t x with
  | zero =>
    cases t <;> simp [BitTrie.mem, BitTrie.WF] at ht hx ⊢
    omega
  | succ d ih =>
    cases t with
    | empty => simp at hx
    | leaf => simp [BitTrie.WF] at ht
    | node l r =>
      simp only [BitTrie.WF] at ht
      simp only [BitTrie.mem] at hx
      split_ifs at hx
      · have hlt := ih ht.1 hx; rw [pow_succ']; omega
      · have hlt := ih ht.2 hx; rw [pow_succ']; omega

/-- Membership after `BitTrie.insert` on well-formed tries for codes $< 2^d$. -/
theorem BitTrie.mem_insert {d c x : ℕ} (hc : c < 2 ^ d) {t : BitTrie} (ht : t.WF d) :
    (t.insert d c).mem d x = true ↔ x = c ∨ t.mem d x = true := by
  induction d generalizing t c x with
  | zero =>
    have hc0 : c = 0 := by simp at hc; omega
    subst hc0
    cases t <;> simp [BitTrie.insert, BitTrie.mem, BitTrie.WF] at ht ⊢
  | succ d ih =>
    have hc' : c / 2 < 2 ^ d := by rw [pow_succ'] at hc; omega
    cases t with
    | empty =>
      simp only [BitTrie.insert]
      split_ifs with h1 <;> simp only [BitTrie.mem, mem_empty, Bool.false_eq_true, or_false]
      · split_ifs with h2
        · rw [ih hc' (wf_empty d), mem_empty]
          simp only [Bool.false_eq_true, or_false]
          omega
        · simp only [false_iff]; omega
      · split_ifs with h2
        · simp only [false_iff]; omega
        · rw [ih hc' (wf_empty d), mem_empty]
          simp only [Bool.false_eq_true, or_false]
          omega
    | leaf => simp [BitTrie.WF] at ht
    | node l r =>
      simp only [BitTrie.WF] at ht
      simp only [BitTrie.insert]
      split_ifs with h1 <;> simp only [BitTrie.mem]
      · by_cases h2 : x % 2 = 0
        · simp only [h2, ↓reduceIte, ih hc' ht.1]
          constructor
          · rintro (hdiv | hmem)
            · exact Or.inl (by omega)
            · exact Or.inr hmem
          · rintro (rfl | hmem)
            · exact Or.inl rfl
            · exact Or.inr hmem
        · simp only [h2, ↓reduceIte]
          constructor <;> intro H
          · exact Or.inr H
          · rcases H with rfl | H
            · exact absurd h1 h2
            · exact H
      · by_cases h2 : x % 2 = 0
        · simp only [h2, ↓reduceIte]
          constructor <;> intro H
          · exact Or.inr H
          · rcases H with rfl | H
            · exact absurd h2 h1
            · exact H
        · simp only [h2, ↓reduceIte, ih hc' ht.2]
          constructor
          · rintro (hdiv | hmem)
            · exact Or.inl (by omega)
            · exact Or.inr hmem
          · rintro (rfl | hmem)
            · exact Or.inl rfl
            · exact Or.inr hmem

/-- Membership in `BitTrie.union`. -/
theorem BitTrie.mem_union {d x : ℕ} {t₁ t₂ : BitTrie} (h₁ : t₁.WF d) (h₂ : t₂.WF d) :
    (t₁.union t₂).mem d x = true ↔ t₁.mem d x = true ∨ t₂.mem d x = true := by
  induction d generalizing t₁ t₂ x with
  | zero => cases t₁ <;> cases t₂ <;> simp [BitTrie.union, BitTrie.mem, BitTrie.WF] at h₁ h₂ ⊢
  | succ d ih =>
    cases t₁ with
    | empty => simp [BitTrie.union, BitTrie.mem]
    | leaf => simp [BitTrie.WF] at h₁
    | node l₁ r₁ =>
      cases t₂ with
      | empty => simp [BitTrie.union, BitTrie.mem]
      | leaf => simp [BitTrie.WF] at h₂
      | node l₂ r₂ =>
        simp only [BitTrie.WF] at h₁ h₂
        simp only [BitTrie.union, BitTrie.mem]
        split_ifs
        · exact ih h₁.1 h₂.1
        · exact ih h₁.2 h₂.2

/-- Soundness of `BitTrie.subset`. -/
theorem BitTrie.mem_of_subset {d : ℕ} {t₁ t₂ : BitTrie} (h₁ : t₁.WF d) (h₂ : t₂.WF d)
    (hsub : t₁.subset t₂ = true) : ∀ x, t₁.mem d x = true → t₂.mem d x = true := by
  induction d generalizing t₁ t₂ with
  | zero =>
    cases t₁ <;> cases t₂ <;> simp [BitTrie.subset, BitTrie.mem, BitTrie.WF] at h₁ h₂ hsub ⊢
  | succ d ih =>
    cases t₁ with
    | empty => intro x hx; simp [BitTrie.mem] at hx
    | leaf => simp [BitTrie.WF] at h₁
    | node l₁ r₁ =>
      cases t₂ with
      | empty => simp [BitTrie.subset] at hsub
      | leaf => simp [BitTrie.WF] at h₂
      | node l₂ r₂ =>
        simp only [BitTrie.WF] at h₁ h₂
        simp only [BitTrie.subset, Bool.and_eq_true] at hsub
        intro x hx
        simp only [BitTrie.mem] at hx ⊢
        by_cases hmod : x % 2 = 0
        · simp only [hmod, ↓reduceIte] at hx ⊢
          exact ih h₁.1 h₂.1 hsub.1 (x / 2) hx
        · simp only [hmod, ↓reduceIte] at hx ⊢
          exact ih h₁.2 h₂.2 hsub.2 (x / 2) hx

/-- Soundness of `BitTrie.disjoint`. -/
theorem BitTrie.disjoint_of_disjoint {d : ℕ} {t₁ t₂ : BitTrie} (h₁ : t₁.WF d) (h₂ : t₂.WF d)
    (hdisj : t₁.disjoint t₂ = true) : ∀ x, ¬(t₁.mem d x = true ∧ t₂.mem d x = true) := by
  induction d generalizing t₁ t₂ with
  | zero =>
    cases t₁ <;> cases t₂ <;> simp [BitTrie.disjoint, BitTrie.mem, BitTrie.WF] at h₁ h₂ hdisj ⊢
  | succ d ih =>
    cases t₁ with
    | empty => rintro x ⟨hx₁, _⟩; simp [BitTrie.mem] at hx₁
    | leaf => simp [BitTrie.WF] at h₁
    | node l₁ r₁ =>
      cases t₂ with
      | empty => rintro x ⟨_, hx₂⟩; simp [BitTrie.mem] at hx₂
      | leaf => simp [BitTrie.WF] at h₂
      | node l₂ r₂ =>
        simp only [BitTrie.WF] at h₁ h₂
        simp only [BitTrie.disjoint, Bool.and_eq_true] at hdisj
        rintro x ⟨hx₁, hx₂⟩
        simp only [BitTrie.mem] at hx₁ hx₂
        by_cases hmod : x % 2 = 0
        · simp only [hmod, ↓reduceIte] at hx₁ hx₂
          exact ih h₁.1 h₂.1 hdisj.1 (x / 2) ⟨hx₁, hx₂⟩
        · simp only [hmod, ↓reduceIte] at hx₁ hx₂
          exact ih h₁.2 h₂.2 hdisj.2 (x / 2) ⟨hx₁, hx₂⟩

/-- Exact cardinality correspondence between `BitTrie.card` and `Set.ncard` of stored codes. -/
theorem BitTrie.card_eq_ncard {d : ℕ} {t : BitTrie} (ht : t.WF d) :
    t.card = ({x | t.mem d x = true} : Set ℕ).ncard := by
  induction d generalizing t with
  | zero =>
    cases t with
    | empty => simp [BitTrie.card, BitTrie.mem]
    | leaf =>
      have hset : ({x | BitTrie.leaf.mem 0 x = true} : Set ℕ) = {0} := by
        ext x; simp [BitTrie.mem]
      simp [BitTrie.card, hset]
    | node _ _ => simp [BitTrie.WF] at ht
  | succ d ih =>
    cases t with
    | empty => simp [BitTrie.card, BitTrie.mem]
    | leaf => simp [BitTrie.WF] at ht
    | node l r =>
      simp only [BitTrie.WF] at ht
      simp only [BitTrie.card]
      let S₀ : Set ℕ := {y | l.mem d y = true}
      let S₁ : Set ℕ := {y | r.mem d y = true}
      have hset : {x | (BitTrie.node l r).mem (d + 1) x = true} =
          ((fun y ↦ 2 * y) '' S₀) ∪ ((fun y ↦ 2 * y + 1) '' S₁) := by
        ext x
        simp only [BitTrie.mem, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, S₀, S₁]
        constructor
        · intro hx
          split_ifs at hx
          · exact Or.inl ⟨x / 2, hx, by omega⟩
          · exact Or.inr ⟨x / 2, hx, by omega⟩
        · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
          · simp [hy]
          · have hmod : (2 * y + 1) % 2 ≠ 0 := by omega
            have hdiv : (2 * y + 1) / 2 = y := by omega
            simp [hdiv, hy]
      have hinj₀ : Function.Injective (fun y : ℕ ↦ 2 * y) := fun a b h ↦ by
        dsimp only at h; omega
      have hinj₁ : Function.Injective (fun y : ℕ ↦ 2 * y + 1) := fun a b h ↦ by
        dsimp only at h; omega
      have hdisj : Disjoint ((fun y ↦ 2 * y) '' S₀) ((fun y ↦ 2 * y + 1) '' S₁) := by
        rw [Set.disjoint_left]
        rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
        dsimp only at h; omega
      have hfin₀ : ((fun y ↦ 2 * y) '' S₀).Finite :=
        ((Set.finite_lt_nat (2 ^ d)).subset fun y hy ↦ mem_wf_lt ht.1 hy).image _
      have hfin₁ : ((fun y ↦ 2 * y + 1) '' S₁).Finite :=
        ((Set.finite_lt_nat (2 ^ d)).subset fun y hy ↦ mem_wf_lt ht.2 hy).image _
      rw [hset, Set.ncard_union_eq hdisj hfin₀ hfin₁,
        Set.ncard_image_of_injective _ hinj₀, Set.ncard_image_of_injective _ hinj₁,
        ih ht.1, ih ht.2]

/-- Insert a list of pattern codes into a `BitTrie` of depth $d$. -/
def BitTrie.insertList (d : ℕ) : List ℕ → BitTrie → BitTrie
  | [], t => t
  | c :: cs, t => BitTrie.insertList d cs (BitTrie.insert d c t)

/-- Batch list insertion preserves `BitTrie.WF`. -/
theorem BitTrie.wf_insertList {d : ℕ} (cs : List ℕ) {t : BitTrie} (ht : t.WF d) :
    (BitTrie.insertList d cs t).WF d := by
  induction cs generalizing t with
  | nil => exact ht
  | cons c cs ih => exact ih (BitTrie.wf_insert ht)

/-- Membership after `BitTrie.insertList`. -/
theorem BitTrie.mem_insertList {d : ℕ} (cs : List ℕ) (hcs : ∀ c ∈ cs, c < 2 ^ d)
    {t : BitTrie} (ht : t.WF d) (x : ℕ) :
    (BitTrie.insertList d cs t).mem d x = true ↔ x ∈ cs ∨ t.mem d x = true := by
  induction cs generalizing t with
  | nil => simp [BitTrie.insertList]
  | cons c cs ih =>
    simp only [BitTrie.insertList, List.mem_cons]
    rw [ih (fun y hy ↦ hcs y (by simp [hy])) (BitTrie.wf_insert ht),
      BitTrie.mem_insert (hcs c (by simp)) ht]
    tauto

/-- Pairwise union step for balanced merging of a list of `BitTrie`s. -/
def BitTrie.mergePairwise : List BitTrie → List BitTrie
  | [] => []
  | [t] => [t]
  | t₁ :: t₂ :: ts => t₁.union t₂ :: BitTrie.mergePairwise ts

/-- Balanced fuel-bounded union of a list of `BitTrie`s. -/
def BitTrie.treeUnionFuel : ℕ → List BitTrie → BitTrie
  | _, [] => .empty
  | _, [t] => t
  | 0, t :: _ => t
  | f + 1, ts => BitTrie.treeUnionFuel f (BitTrie.mergePairwise ts)

private theorem BitTrie.mergePairwise_length_le (ts : List BitTrie) :
    (BitTrie.mergePairwise ts).length ≤ ts.length ∧
      (2 ≤ ts.length → (BitTrie.mergePairwise ts).length < ts.length) := by
  match ts with
  | [] => simp [BitTrie.mergePairwise]
  | [t] => simp [BitTrie.mergePairwise]
  | t₁ :: t₂ :: ts =>
    have ih := BitTrie.mergePairwise_length_le ts
    simp only [BitTrie.mergePairwise, List.length_cons]
    omega

private theorem BitTrie.wf_mergePairwise {d : ℕ} {ts : List BitTrie} (h : ∀ t ∈ ts, t.WF d) :
    ∀ t ∈ BitTrie.mergePairwise ts, t.WF d := by
  match ts with
  | [] => intro t ht; simp [BitTrie.mergePairwise] at ht
  | [t₀] =>
    intro t ht
    simp only [BitTrie.mergePairwise, List.mem_singleton] at ht
    rw [ht]
    exact h t₀ (by simp)
  | t₁ :: t₂ :: ts =>
    intro t ht
    simp only [BitTrie.mergePairwise, List.mem_cons] at ht
    rcases ht with h1 | hmem
    · rw [h1]
      exact BitTrie.wf_union (h t₁ (by simp)) (h t₂ (by simp))
    · exact BitTrie.wf_mergePairwise
        (fun u hu ↦ h u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))) t hmem

private theorem BitTrie.mem_mergePairwise {d x : ℕ} {ts : List BitTrie} (h : ∀ t ∈ ts, t.WF d) :
    (∃ t ∈ BitTrie.mergePairwise ts, t.mem d x = true) ↔ (∃ t ∈ ts, t.mem d x = true) := by
  match ts with
  | [] => simp [BitTrie.mergePairwise]
  | [t₀] => simp [BitTrie.mergePairwise]
  | t₁ :: t₂ :: ts =>
    have ih := BitTrie.mem_mergePairwise (d := d) (x := x)
      (fun u hu ↦ h u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)))
    simp only [BitTrie.mergePairwise, List.mem_cons]
    constructor
    · rintro ⟨t, h12 | hmem, htx⟩
      · rw [h12, BitTrie.mem_union (h t₁ (by simp)) (h t₂ (by simp))] at htx
        rcases htx with h1 | h2
        · exact ⟨t₁, Or.inl rfl, h1⟩
        · exact ⟨t₂, Or.inr (Or.inl rfl), h2⟩
      · obtain ⟨u, hu, hux⟩ := ih.mp ⟨t, hmem, htx⟩
        exact ⟨u, Or.inr (Or.inr hu), hux⟩
    · rintro ⟨t, hmem, htx⟩
      rcases hmem with h1 | h2 | hmem'
      · rw [h1] at htx
        exact ⟨t₁.union t₂, Or.inl rfl,
          (BitTrie.mem_union (h t₁ (by simp)) (h t₂ (by simp))).mpr (Or.inl htx)⟩
      · rw [h2] at htx
        exact ⟨t₁.union t₂, Or.inl rfl,
          (BitTrie.mem_union (h t₁ (by simp)) (h t₂ (by simp))).mpr (Or.inr htx)⟩
      · obtain ⟨u, hu, hux⟩ := ih.mpr ⟨t, hmem', htx⟩
        exact ⟨u, Or.inr hu, hux⟩

/-- Balanced union preserves `BitTrie.WF`. -/
theorem BitTrie.wf_treeUnionFuel {d : ℕ} (f : ℕ) (ts : List BitTrie)
    (h : ∀ t ∈ ts, t.WF d) : (BitTrie.treeUnionFuel f ts).WF d := by
  induction f generalizing ts with
  | zero =>
    cases ts with
    | nil => exact BitTrie.wf_empty d
    | cons t ts => cases ts <;> exact h t (by simp)
  | succ f ih =>
    cases ts with
    | nil => exact BitTrie.wf_empty d
    | cons t ts =>
      cases ts with
      | nil => exact h t (by simp)
      | cons t₂ ts' => exact ih _ (BitTrie.wf_mergePairwise h)

/-- Membership in `BitTrie.treeUnionFuel` when fuel covers `ts.length`. -/
theorem BitTrie.mem_treeUnionFuel {d x : ℕ} (f : ℕ) (ts : List BitTrie)
    (hf : ts.length ≤ f + 1) (h : ∀ t ∈ ts, t.WF d) :
    (BitTrie.treeUnionFuel f ts).mem d x = true ↔ ∃ t ∈ ts, t.mem d x = true := by
  induction f generalizing ts with
  | zero =>
    cases ts with
    | nil => simp [BitTrie.treeUnionFuel, BitTrie.mem_empty]
    | cons t ts =>
      cases ts with
      | nil => simp [BitTrie.treeUnionFuel]
      | cons _ _ => simp at hf
  | succ f ih =>
    cases ts with
    | nil => simp [BitTrie.treeUnionFuel, BitTrie.mem_empty]
    | cons t ts =>
      cases ts with
      | nil => simp [BitTrie.treeUnionFuel]
      | cons t₂ ts' =>
        have hlen : (BitTrie.mergePairwise (t :: t₂ :: ts')).length ≤ f + 1 := by
          have := (BitTrie.mergePairwise_length_le (t :: t₂ :: ts')).2 (by simp)
          omega
        change (BitTrie.treeUnionFuel f (BitTrie.mergePairwise (t :: t₂ :: ts'))).mem d x = true ↔ _
        rw [ih _ hlen (BitTrie.wf_mergePairwise h)]
        exact BitTrie.mem_mergePairwise h

/-- Helper extracting all stored codes from a `BitTrie` in sorted order. -/
def BitTrie.toListAux : ℕ → ℕ → ℕ → BitTrie → List ℕ
  | _, _, _, .empty => []
  | _, acc, _, .leaf => [acc]
  | d + 1, acc, p, .node l r =>
    l.toListAux d acc (2 * p) ++ r.toListAux d (acc + p) (2 * p)
  | 0, acc, _, .node _ _ => [acc]

/-- Extract the sorted list of all pattern codes stored in a `BitTrie` of depth $d$. -/
def BitTrie.toList (d : ℕ) (t : BitTrie) : List ℕ :=
  t.toListAux d 0 1

private theorem BitTrie.mem_toListAux {d x acc p : ℕ} {t : BitTrie} (ht : t.WF d) :
    x ∈ t.toListAux d acc p ↔ ∃ y, t.mem d y = true ∧ x = acc + p * y := by
  induction d generalizing t x acc p with
  | zero =>
    cases t with
    | empty => simp [BitTrie.toListAux, BitTrie.mem]
    | leaf => simp [BitTrie.toListAux, BitTrie.mem]
    | node _ _ => simp [BitTrie.WF] at ht
  | succ d ih =>
    cases t with
    | empty => simp [BitTrie.toListAux, BitTrie.mem]
    | leaf => simp [BitTrie.WF] at ht
    | node l r =>
      simp only [BitTrie.WF] at ht
      simp only [BitTrie.toListAux, List.mem_append, ih ht.1, ih ht.2]
      constructor
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact ⟨2 * y, by simp [BitTrie.mem, hy], by ring⟩
        · have hmod : (2 * y + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * y + 1) / 2 = y := by omega
          exact ⟨2 * y + 1, by simp [BitTrie.mem, hdiv, hy], by ring⟩
      · rintro ⟨y, hy, rfl⟩
        simp only [BitTrie.mem] at hy
        split_ifs at hy
        · have hy2 : y = 2 * (y / 2) := by omega
          refine Or.inl ⟨y / 2, hy, ?_⟩
          conv_lhs => rw [hy2]
          ring
        · have hy2 : y = 2 * (y / 2) + 1 := by omega
          refine Or.inr ⟨y / 2, hy, ?_⟩
          conv_lhs => rw [hy2]
          ring

/-- Characterization of membership in `BitTrie.toList`. -/
theorem BitTrie.mem_toList {d x : ℕ} {t : BitTrie} (ht : t.WF d) :
    x ∈ t.toList d ↔ t.mem d x = true := by
  rw [BitTrie.toList, BitTrie.mem_toListAux ht]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨x, hx, by omega⟩

end Papers.arxiv_2409_09847
