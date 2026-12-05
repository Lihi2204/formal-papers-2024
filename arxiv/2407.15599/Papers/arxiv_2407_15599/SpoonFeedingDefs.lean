module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Whittington, "Online String
   Attractors", arXiv:2407.15599, https://arxiv.org/abs/2407.15599. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2407_15599.Lazy

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Ring

/-!
# Spoon-Feeding Strings for Online `k`-Attractors

Formalization of the spoon-feeding construction from Section 5.2 of Philip Whittington,
*"Online String Attractors"* (`arXiv:2407.15599`, `main.tex:671-785`), covering:

* Definition `def:sfsubstringsdef` (`spoonFeedList`, `spoonFeedSet`): spoon-feeding substrings
  `W(l)` for `l ≥ 2` (`w[0] ≠ w[1]` and `w[l - 2] ≠ w[l - 1]`).
* Lemma `lemma:sfnumber` (`card_spoonFeedSet`, `length_spoonFeedList`):
  `|W(l)| = σ ^ (l - 2) * (σ - 1) ^ 2` for `l ≥ 3`, and `|W(2)| = σ * (σ - 1)`.
* Definitions of `sf(l, k)` (`sfWord`) and `SF(k)` (`SFWord`).
* Lemma `lemma:sffproperties` (`length_sfWord`, `card_lazyKAttractor_sfWord_ge`,
  `card_lazySharpKAttractor_sfWord_ge`, `all_subwords_infix_sfWord`).
* Lemma `lemma:SFproperties` (`length_SFWord_int`, `length_SFWord`,
  `SFWord_literal_length_counterexample`, `card_lazyKAttractor_SFWord_ge`,
  `all_subwords_infix_SFWord`).

## Main results

* `SFWord_literal_length_counterexample`: public counterexample showing that the literal length
  formula `(3k - 2)σ^k - (3k - 1)σ^{k-1} - kσ^2 + (2k + 1)σ` in `lemma:SFproperties` Part 1
  (`main.tex:748`) fails at `σ = 3, k = 3` (`|SF(3)| = 120 ≠ 111`), because `|sf(2, k)|` is
  `2kσ(σ - 1)` rather than `kσ^2`.
* `length_SFWord_int` and `length_SFWord`: the repaired exact length identity
  `|SF(k)| = (3k - 2)σ^k - (3k - 1)σ^{k-1} + σ`.
* `card_lazyKAttractor_SFWord_ge`: `σ ^ k - σ ^ (k - 1) ≤ (lazyKAttractor k (SFWord Σ k)).card`.
-/

namespace Papers.arxiv_2407_15599

public section

section AllWordsAndSpoonFeed

variable {α : Type*}

/-- Canonical lexicographically sorted list of all words of length `l` over a finite linearly
ordered alphabet `Σ`. -/
@[expose] def allWordsOfLen (α : Type*) [Fintype α] [LinearOrder α] : ℕ → List (List α)
  | 0 => [[]]
  | l + 1 =>
      (Finset.univ.sort (· ≤ ·)).flatMap fun c ↦
        (allWordsOfLen α l).map (c :: ·)

theorem mem_allWordsOfLen [Fintype α] [LinearOrder α] {l : ℕ} {w : List α} :
    w ∈ allWordsOfLen α l ↔ w.length = l := by
  induction l generalizing w with
  | zero => simp [allWordsOfLen]
  | succ l ih =>
    simp only [allWordsOfLen, List.mem_flatMap, Finset.mem_sort, Finset.mem_univ, true_and,
      List.mem_map]
    constructor
    · rintro ⟨c, u, hu, rfl⟩
      rw [List.length_cons, ih.mp hu]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons c u => exact ⟨c, u, ih.mpr (by simpa using hlen), rfl⟩

theorem nodup_allWordsOfLen [Fintype α] [LinearOrder α] (l : ℕ) :
    (allWordsOfLen α l).Nodup := by
  induction l with
  | zero => simp [allWordsOfLen]
  | succ l ih =>
    rw [allWordsOfLen, List.nodup_flatMap]
    refine ⟨fun c _ ↦ ih.map (fun _ _ h ↦ (List.cons.inj h).2), ?_⟩
    refine (Finset.sort_nodup (s := (Finset.univ : Finset α)) (r := (· ≤ ·))).imp ?_
    intro a b hab w hwa hwb
    rw [List.mem_map] at hwa hwb
    obtain ⟨u, _, rfl⟩ := hwa
    obtain ⟨v, _, hv⟩ := hwb
    exact hab (List.cons.inj hv).1.symm

@[simp] theorem length_allWordsOfLen [Fintype α] [LinearOrder α] (l : ℕ) :
    (allWordsOfLen α l).length = Fintype.card α ^ l := by
  induction l with
  | zero => simp [allWordsOfLen]
  | succ l ih =>
    rw [allWordsOfLen]
    have hflat : ∀ (cs : List α),
        (cs.flatMap fun c ↦ (allWordsOfLen α l).map (c :: ·)).length =
          cs.length * Fintype.card α ^ l := by
      intro cs
      induction cs with
      | nil => simp
      | cons c cs ihc =>
        simp [List.flatMap_cons, ih, ihc, Nat.succ_mul, Nat.add_comm]
    rw [hflat, Finset.length_sort, Finset.card_univ, pow_succ']

/-- Boolean predicate for spoon-feeding substrings `w ∈ W(l)` (`l ≥ 2`, `w.length = l`,
`w[0] ≠ w[1]`, and `w[l - 2] ≠ w[l - 1]`; Definition `def:sfsubstringsdef`, `main.tex:671-675`,
extended to `l = 2` as in `main.tex:742`). -/
@[expose] def isSpoonFeedWordBool [DecidableEq α] (l : ℕ) (w : List α) : Bool :=
  if h : w.length = l ∧ 2 ≤ l then
    decide (w[0]'(by omega) ≠ w[1]'(by omega) ∧ w[l - 2]'(by omega) ≠ w[l - 1]'(by omega))
  else false

/-- Canonical duplicate-free list of spoon-feeding substrings `W(l)`. -/
@[expose] def spoonFeedList (α : Type*) [Fintype α] [LinearOrder α] (l : ℕ) : List (List α) :=
  (allWordsOfLen α l).filter (isSpoonFeedWordBool l)

/-- Finset of all spoon-feeding substrings `W(l)` (Definition `def:sfsubstringsdef`). -/
@[expose] def spoonFeedSet (α : Type*) [Fintype α] [LinearOrder α] (l : ℕ) : Finset (List α) :=
  (spoonFeedList α l).toFinset

theorem mem_spoonFeedList [Fintype α] [LinearOrder α] {l : ℕ} {w : List α} :
    w ∈ spoonFeedList α l ↔
      ∃ h : w.length = l ∧ 2 ≤ l,
        w[0]'(by omega) ≠ w[1]'(by omega) ∧ w[l - 2]'(by omega) ≠ w[l - 1]'(by omega) := by
  simp only [spoonFeedList, List.mem_filter, mem_allWordsOfLen, isSpoonFeedWordBool]
  constructor
  · rintro ⟨hlen, hbool⟩
    split_ifs at hbool with h
    exact ⟨h, of_decide_eq_true hbool⟩
  · rintro ⟨h, hne⟩
    refine ⟨h.1, ?_⟩
    simp [h, hne]

theorem mem_spoonFeedSet [Fintype α] [LinearOrder α] {l : ℕ} {w : List α} :
    w ∈ spoonFeedSet α l ↔ w ∈ spoonFeedList α l :=
  List.mem_toFinset

theorem nodup_spoonFeedList [Fintype α] [LinearOrder α] (l : ℕ) :
    (spoonFeedList α l).Nodup :=
  (nodup_allWordsOfLen l).filter _

theorem card_spoonFeedSet_eq_length [Fintype α] [LinearOrder α] (l : ℕ) :
    (spoonFeedSet α l).card = (spoonFeedList α l).length :=
  List.toFinset_card_of_nodup (nodup_spoonFeedList l)

/-- Cardinality of `W(2)`: `|W(2)| = σ * (σ - 1)` (`main.tex:742`). -/
theorem length_spoonFeedList_two (α : Type*) [Fintype α] [LinearOrder α] :
    (spoonFeedList α 2).length = Fintype.card α * (Fintype.card α - 1) := by
  rw [← card_spoonFeedSet_eq_length]
  let S : Finset ((_ : α) × α) := (Finset.univ : Finset α).sigma fun a ↦ Finset.univ.erase a
  have hS_card : S.card = Fintype.card α * (Fintype.card α - 1) := by
    rw [Finset.card_sigma]
    have hterm : ∀ a ∈ (Finset.univ : Finset α),
        (Finset.univ.erase a).card = Fintype.card α - 1 := fun a _ ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← hS_card]
  symm
  refine Finset.card_bij (fun p _ ↦ [p.1, p.2]) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma] at hp
    have hne : p.1 ≠ p.2 := (Finset.mem_erase.mp hp.2).1.symm
    rw [mem_spoonFeedSet, mem_spoonFeedList]
    exact ⟨⟨rfl, le_rfl⟩, hne, hne⟩
  · intro p₁ _ p₂ _ h
    simp only [List.cons.injEq, and_true] at h
    exact Sigma.ext h.1 (heq_of_eq h.2)
  · intro w hw
    rw [mem_spoonFeedSet, mem_spoonFeedList] at hw
    obtain ⟨⟨hlen, _⟩, hne, _⟩ := hw
    match w with
    | [a, b] =>
      refine ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ a,
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩⟩, rfl⟩

/-- **Lemma `lemma:sfnumber` (`main.tex:677-684`)**: for `l ≥ 3`,
`|W(l)| = σ ^ (l - 2) * (σ - 1) ^ 2`. -/
theorem length_spoonFeedList (α : Type*) [Fintype α] [LinearOrder α] {l : ℕ} (hl : 3 ≤ l) :
    (spoonFeedList α l).length = Fintype.card α ^ (l - 2) * (Fintype.card α - 1) ^ 2 := by
  rw [← card_spoonFeedSet_eq_length]
  let midSet : Finset (List α) := (allWordsOfLen α (l - 2)).toFinset
  let S : Finset ((_ : List α) × (α × α)) :=
    midSet.sigma fun mid ↦
      (Finset.univ.filter fun a : α ↦ some a ≠ mid.head?) ×ˢ
      (Finset.univ.filter fun b : α ↦ some b ≠ mid.getLast?)
  have hmid_card : midSet.card = Fintype.card α ^ (l - 2) := by
    rw [List.toFinset_card_of_nodup (nodup_allWordsOfLen (l - 2)), length_allWordsOfLen]
  have hS_card : S.card = Fintype.card α ^ (l - 2) * (Fintype.card α - 1) ^ 2 := by
    rw [Finset.card_sigma]
    have hterm : ∀ mid ∈ midSet,
        ((Finset.univ.filter fun a : α ↦ some a ≠ mid.head?) ×ˢ
          (Finset.univ.filter fun b : α ↦ some b ≠ mid.getLast?)).card =
          (Fintype.card α - 1) ^ 2 := by
      intro mid hmid
      have hlen : mid.length = l - 2 := mem_allWordsOfLen.mp (List.mem_toFinset.mp hmid)
      have hne : mid ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hhead : mid.head? = some (mid.head hne) := List.head?_eq_some_head hne
      have hlast : mid.getLast? = some (mid.getLast hne) := List.getLast?_eq_some_getLast hne
      have hf1 : (Finset.univ.filter fun a : α ↦ some a ≠ mid.head?) =
          Finset.univ.erase (mid.head hne) := by
        ext a; simp [hhead]
      have hf2 : (Finset.univ.filter fun b : α ↦ some b ≠ mid.getLast?) =
          Finset.univ.erase (mid.getLast hne) := by
        ext b; simp [hlast]
      rw [Finset.card_product, hf1, hf2, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, sq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hmid_card, smul_eq_mul]
  rw [← hS_card]
  symm
  refine Finset.card_bij (fun p _ ↦ p.2.1 :: p.1 ++ [p.2.2]) ?_ ?_ ?_
  · intro ⟨mid, a, b⟩ hp
    rw [Finset.mem_sigma] at hp
    have hlen : mid.length = l - 2 := mem_allWordsOfLen.mp (List.mem_toFinset.mp hp.1)
    have hne : mid ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hmem_ab := Finset.mem_product.mp hp.2
    have ha : some a ≠ mid.head? := (Finset.mem_filter.mp hmem_ab.1).2
    have hb : some b ≠ mid.getLast? := (Finset.mem_filter.mp hmem_ab.2).2
    rw [List.head?_eq_some_head hne] at ha
    rw [List.getLast?_eq_some_getLast hne] at hb
    rw [mem_spoonFeedSet, mem_spoonFeedList]
    have hlen_w : (a :: mid ++ [b]).length = l := by simp [hlen]; omega
    refine ⟨⟨hlen_w, by omega⟩, ?_, ?_⟩
    · have h1 : (a :: mid ++ [b])[1]'(by omega) = mid[0]'(by omega) := by
        simp only [List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by omega)]
      rw [h1, ← List.head_eq_getElem_zero hne]
      exact fun hEq ↦ ha (congrArg some hEq)
    · have h2 : (a :: mid ++ [b])[l - 2]'(by omega) = mid[l - 3]'(by omega) := by
        have hidx : l - 2 = (l - 3) + 1 := by omega
        simp only [List.cons_append, hidx, List.getElem_cons_succ]
        rw [List.getElem_append_left (by omega)]
      have h3 : (a :: mid ++ [b])[l - 1]'(by omega) = b := by
        have hidx : l - 1 = (l - 2) + 1 := by omega
        simp only [List.cons_append, hidx, List.getElem_cons_succ]
        rw [List.getElem_append_right (by omega)]
        simp [hlen]
      rw [h2, h3]
      have hlast_eq : mid[l - 3]'(by omega) = mid.getLast hne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hlast_eq]
      exact fun hEq ↦ hb (congrArg some hEq.symm)
  · intro ⟨mid₁, a₁, b₁⟩ _ ⟨mid₂, a₂, b₂⟩ _ h
    simp only [List.cons_append, List.cons.injEq] at h
    have htail := List.append_inj_left' h.2 rfl
    have hlast := List.append_inj_right' h.2 rfl
    simp only [List.cons.injEq, and_true] at hlast
    exact Sigma.ext htail (heq_of_eq (Prod.ext h.1 hlast))
  · intro w hw
    rw [mem_spoonFeedSet, mem_spoonFeedList] at hw
    obtain ⟨⟨hlen, _⟩, hne0, hne_end⟩ := hw
    have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    let a := w[0]'(by omega)
    let b := w[l - 1]'(by omega)
    let mid := w.tail.dropLast
    have hmid_len : mid.length = l - 2 := by
      simp only [mid, List.length_dropLast, List.length_tail, hlen]; omega
    have hmid_ne : mid ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hw_eq : a :: mid ++ [b] = w := by
      refine List.ext_getElem ?_ ?_
      · simp [hmid_len, hlen]; omega
      · intro i hi₁ hi₂
        cases i with
        | zero => rfl
        | succ i =>
          simp only [List.cons_append, List.getElem_cons_succ]
          by_cases hi : i < mid.length
          · rw [List.getElem_append_left hi]
            simp only [mid, List.getElem_dropLast, List.getElem_tail]
          · rw [List.getElem_append_right (by omega)]
            have hi_eq : i - mid.length = 0 := by omega
            simp only [hi_eq, List.getElem_singleton, b]
            congr 1; omega
    have hmid_head : mid.head? = some (w[1]'(by omega)) := by
      rw [List.head?_eq_some_head hmid_ne, List.head_eq_getElem_zero hmid_ne]
      simp only [mid, List.getElem_dropLast, List.getElem_tail]
    have hmid_last : mid.getLast? = some (w[l - 2]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hmid_ne, List.getLast_eq_getElem]
      have hm_eq : mid.length - 1 = l - 3 := by omega
      simp only [hm_eq, mid, List.getElem_dropLast, List.getElem_tail]
      congr 2; omega
    refine ⟨⟨mid, a, b⟩,
      Finset.mem_sigma.mpr ⟨List.mem_toFinset.mpr (mem_allWordsOfLen.mpr hmid_len),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩, hw_eq⟩
    · rw [hmid_head]; intro h; exact hne0 (Option.some.inj h)
    · rw [hmid_last]; intro h; exact hne_end (Option.some.inj h).symm

/-- **Lemma `lemma:sfnumber` (`main.tex:677-684`), Finset form** (including expanded identity
`σ ^ l - 2 * σ ^ (l - 1) + σ ^ (l - 2)` in `ℤ`). -/
theorem card_spoonFeedSet (α : Type*) [Fintype α] [LinearOrder α] {l : ℕ} (hl : 3 ≤ l) :
    (spoonFeedSet α l).card = Fintype.card α ^ (l - 2) * (Fintype.card α - 1) ^ 2 := by
  rw [card_spoonFeedSet_eq_length, length_spoonFeedList α hl]

theorem card_spoonFeedSet_int (α : Type*) [Fintype α] [LinearOrder α] {l : ℕ} (hl : 3 ≤ l)
    (hσ : 1 ≤ Fintype.card α) :
    ((spoonFeedSet α l).card : ℤ) =
      (Fintype.card α : ℤ) ^ l - 2 * (Fintype.card α : ℤ) ^ (l - 1) +
        (Fintype.card α : ℤ) ^ (l - 2) := by
  rw [card_spoonFeedSet α hl]
  have hcast : ((Fintype.card α - 1 : ℕ) : ℤ) = (Fintype.card α : ℤ) - 1 := by omega
  push_cast [hcast]
  have hp1 : (Fintype.card α : ℤ) ^ (l - 1) =
      (Fintype.card α : ℤ) * (Fintype.card α : ℤ) ^ (l - 2) := by
    rw [← pow_succ']; congr 1; omega
  have hp0 : (Fintype.card α : ℤ) ^ l =
      (Fintype.card α : ℤ) ^ 2 * (Fintype.card α : ℤ) ^ (l - 2) := by
    rw [← pow_add]; congr 1; omega
  rw [hp0, hp1]
  ring

end AllWordsAndSpoonFeed

section SpoonFeedStrings

variable {α : Type*}

/-- Encode a spoon-feeding substring `w = w₁ w₂ ... w_l` (`l ≥ 2`) as
`w₁^k w₂ ... w_{l-1} w_l^k` (`main.tex:699`). -/
@[expose] def sfEncode (k : ℕ) (w : List α) : List α :=
  match w with
  | [] => []
  | a :: rest =>
    match rest.reverse with
    | [] => List.replicate k a
    | b :: midRev => List.replicate k a ++ midRev.reverse ++ List.replicate k b

theorem sfEncode_eq_replicate_append {k : ℕ} {w : List α} (hw : 2 ≤ w.length) :
    sfEncode k w =
      List.replicate k (w[0]'(by omega)) ++ w.tail.dropLast ++
        List.replicate k (w[w.length - 1]'(by omega)) := by
  cases w with
  | nil => simp at hw
  | cons a rest =>
    have hrest_ne : rest ≠ [] := by intro h; subst h; simp at hw
    have hrev_ne : rest.reverse ≠ [] := by simpa using hrest_ne
    obtain ⟨b, midRev, hrev⟩ := List.exists_cons_of_ne_nil hrev_ne
    have hrest_eq : rest = midRev.reverse ++ [b] := by
      have := congrArg List.reverse hrev
      simpa using this
    have hmid_eq : (a :: rest).tail.dropLast = midRev.reverse := by
      simp [hrest_eq, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
    have hlast_eq : (a :: rest)[(a :: rest).length - 1]'(by omega) = b := by
      have h1 : (a :: rest).length - 1 = rest.length := by simp
      simp only [h1]
      simp [hrest_eq]
    simp only [sfEncode, hrev, hmid_eq, hlast_eq, List.getElem_cons_zero]

@[simp] theorem length_sfEncode {k : ℕ} {w : List α} (hw : 2 ≤ w.length) :
    (sfEncode k w).length = 2 * k + (w.length - 2) := by
  rw [sfEncode_eq_replicate_append hw, List.length_append, List.length_append,
    List.length_replicate, List.length_replicate, List.length_dropLast, List.length_tail]
  omega

theorem sfEncode_getElem_left {k : ℕ} {w : List α} (hw : 2 ≤ w.length) {r : ℕ} (hr : r < k) :
    (sfEncode k w)[r]'(by rw [length_sfEncode hw]; omega) = w[0]'(by omega) := by
  have heq := sfEncode_eq_replicate_append (k := k) hw
  have h1 : (List.replicate k (w[0]'(by omega)) ++ w.tail.dropLast ++
      List.replicate k (w[w.length - 1]'(by omega)))[r]'(by
        simp only [List.length_append, List.length_replicate, List.length_dropLast,
          List.length_tail]; omega) = w[0]'(by omega) := by
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_replicate]; omega),
      List.getElem_append_left (by simp only [List.length_replicate]; omega),
      List.getElem_replicate]
  simpa [heq] using h1

theorem sfEncode_getElem_right {k : ℕ} {w : List α} (hw : 2 ≤ w.length) {r : ℕ}
    (hr1 : k + (w.length - 2) ≤ r) (hr2 : r < 2 * k + (w.length - 2)) :
    (sfEncode k w)[r]'(by rw [length_sfEncode hw]; omega) = w[w.length - 1]'(by omega) := by
  have heq := sfEncode_eq_replicate_append (k := k) hw
  have hlen_l : (List.replicate k (w[0]'(by omega)) ++ w.tail.dropLast).length =
      k + (w.length - 2) := by
    simp only [List.length_append, List.length_replicate, List.length_dropLast, List.length_tail]
    omega
  have h1 : (List.replicate k (w[0]'(by omega)) ++ w.tail.dropLast ++
      List.replicate k (w[w.length - 1]'(by omega)))[r]'(by
        rw [List.length_append, hlen_l, List.length_replicate]; omega) =
      w[w.length - 1]'(by omega) := by
    rw [List.getElem_append_right (by omega), List.getElem_replicate]
  simpa [heq] using h1

theorem sfEncode_subword_center {k : ℕ} (hk : 1 ≤ k) {w : List α} (hw : 2 ≤ w.length) :
    subword (sfEncode k w) (k - 1) w.length = w := by
  have heq := sfEncode_eq_replicate_append (k := k) hw
  have hlen_enc : (sfEncode k w).length = 2 * k + (w.length - 2) := length_sfEncode hw
  refine List.ext_getElem ?_ ?_
  · rw [subword_length (by omega)]
  · intro i hi₁ hi₂
    rw [subword_length (by omega)] at hi₁
    rw [subword_getElem hi₁ (by omega)]
    by_cases hi0 : i = 0
    · subst hi0
      simpa using sfEncode_getElem_left (k := k) hw (r := k - 1) (by omega)
    · by_cases hil : i = w.length - 1
      · subst hil
        have hidx : k - 1 + (w.length - 1) = k + (w.length - 2) := by omega
        have h := sfEncode_getElem_right (k := k) hw (r := k - 1 + (w.length - 1))
          (by omega) (by omega)
        exact h
      · have hlen_mid : w.tail.dropLast.length = w.length - 2 := by
          rw [List.length_dropLast, List.length_tail]; omega
        have h1 : (List.replicate k (w[0]'(by omega)) ++ w.tail.dropLast ++
            List.replicate k (w[w.length - 1]'(by omega)))[k - 1 + i]'(by
              simp only [List.length_append, List.length_replicate, hlen_mid]; omega) = w[i] := by
          have hlt1 :
              k - 1 + i < (List.replicate k (w[0]'(by omega)) ++ w.tail.dropLast).length := by
            simp only [List.length_append, List.length_replicate, hlen_mid]; omega
          have hge1 : (List.replicate k (w[0]'(by omega))).length ≤ k - 1 + i := by
            simp only [List.length_replicate]; omega
          rw [List.getElem_append_left hlt1, List.getElem_append_right hge1]
          simp only [List.length_replicate, List.getElem_dropLast, List.getElem_tail]
          congr 1; omega
        simpa [heq] using h1

theorem sfEncode_reverse {k : ℕ} {w : List α} (hw : 2 ≤ w.length) :
    sfEncode k w.reverse = (sfEncode k w).reverse := by
  have hwr : 2 ≤ w.reverse.length := by simpa using hw
  rw [sfEncode_eq_replicate_append hwr, sfEncode_eq_replicate_append hw]
  simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
  have h0 : w.reverse[0]'(by omega) = w[w.length - 1]'(by omega) := by
    rw [List.getElem_reverse]; congr 1
  have hl : w.reverse[w.reverse.length - 1]'(by omega) = w[0]'(by omega) := by
    rw [List.getElem_reverse]; congr 1; simp
  have hmid : w.reverse.tail.dropLast = w.tail.dropLast.reverse := by
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_dropLast, List.length_tail, List.length_reverse]
    · intro i hi₁ hi₂
      simp only [List.length_dropLast, List.length_tail, List.length_reverse] at hi₁
      simp only [List.getElem_dropLast, List.getElem_tail, List.getElem_reverse]
      congr 1; simp only [List.length_dropLast, List.length_tail]; omega
  rw [h0, hl, hmid]

theorem sfEncode_pair (k : ℕ) (a b : α) :
    sfEncode k [a, b] = List.replicate k a ++ List.replicate k b := by
  simp [sfEncode]

/-- Spoon-feeding string `sf(l, k)` for length `l ≥ 2` and scope `k` (`main.tex:697-700, 742`). -/
@[expose] def sfWord (α : Type*) [Fintype α] [LinearOrder α] (l k : ℕ) : List α :=
  (spoonFeedList α l).flatMap (sfEncode k)

theorem sfWord_eq_flatMap (α : Type*) [Fintype α] [LinearOrder α] (l k : ℕ) :
    sfWord α l k = (spoonFeedList α l).flatMap (sfEncode k) :=
  rfl

/-- Concatenated spoon-feeding string `SF(k) = ∏_{l=2}^k sf(l, k)` (`main.tex:702-706`). -/
@[expose] def SFWord (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) : List α :=
  ((List.range (k - 1)).map (· + 2)).flatMap (fun l ↦ sfWord α l k)

theorem SFWord_eq_flatMap (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) :
    SFWord α k = ((List.range (k - 1)).map (· + 2)).flatMap (fun l ↦ sfWord α l k) :=
  rfl

/-- **Lemma `lemma:sffproperties` Part 1 (`main.tex:711`)**:
`|sf(l, k)| = (2 * k + (l - 2)) * |W(l)|` for all `l ≥ 2` and `k`. -/
theorem length_sfWord (α : Type*) [Fintype α] [LinearOrder α] {l : ℕ} (hl : 2 ≤ l) (k : ℕ) :
    (sfWord α l k).length = (2 * k + (l - 2)) * (spoonFeedList α l).length := by
  have hflat : ∀ (L : List (List α)),
      (∀ w ∈ L, (sfEncode k w).length = 2 * k + (l - 2)) →
      (L.flatMap (sfEncode k)).length = (2 * k + (l - 2)) * L.length := by
    intro L hL
    induction L with
    | nil => simp
    | cons w ws ih =>
      rw [List.flatMap_cons, List.length_append, hL w (by simp),
        ih (fun u hu ↦ hL u (by simp [hu])), List.length_cons, Nat.mul_succ, Nat.add_comm]
  refine hflat (spoonFeedList α l) fun w hw ↦ ?_
  obtain ⟨⟨hlen, _⟩, _⟩ := mem_spoonFeedList.mp hw
  rw [length_sfEncode (by omega), hlen]

theorem sum_geom_step_int (σ : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (σ - 1) * σ ^ j = σ ^ (n + 1) - σ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    ring

private theorem sum_arith_geom_int (σ : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℤ) * (σ - 1) ^ 2 * σ ^ j =
      (n : ℤ) * σ ^ (n + 2) - ((n : ℤ) + 1) * σ ^ (n + 1) + σ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    push_cast
    ring

/-- **Lemma `lemma:SFproperties` Part 1 (repaired, in `ℤ`)**: for every `k ≥ 2` and every finite
linearly ordered alphabet `Σ` of size `σ = Fintype.card Σ`,
`|SF(k)| = (3k - 2)σ^k - (3k - 1)σ^{k-1} + σ`. -/
theorem length_SFWord_int (α : Type*) [Fintype α] [LinearOrder α] {k : ℕ} (hk : 2 ≤ k) :
    ((SFWord α k).length : ℤ) =
      (3 * (k : ℤ) - 2) * (Fintype.card α : ℤ) ^ k -
        (3 * (k : ℤ) - 1) * (Fintype.card α : ℤ) ^ (k - 1) +
        (Fintype.card α : ℤ) := by
  set σ : ℕ := Fintype.card α
  have hlen_sum : (SFWord α k).length =
      ∑ l ∈ Finset.Icc 2 k, (sfWord α l k).length := by
    rw [SFWord, List.length_flatMap]
    have hnodup : ((List.range (k - 1)).map (· + 2)).Nodup :=
      List.nodup_range.map (fun _ _ h ↦ by omega)
    have htoFinset : ((List.range (k - 1)).map (· + 2)).toFinset = Finset.Icc 2 k := by
      ext x
      simp only [List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨a, ha, rfl⟩; omega
      · intro hx; exact ⟨x - 2, by omega, by omega⟩
    rw [← htoFinset, List.sum_toFinset _ hnodup]
  rcases Nat.eq_zero_or_pos σ with hσ0 | hσpos
  · have hsf0 : ∀ l ∈ Finset.Icc 2 k, (sfWord α l k).length = 0 := by
      intro l hl
      have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
      rw [length_sfWord α hl2 k]
      rcases eq_or_lt_of_le hl2 with rfl | hl3
      · rw [length_spoonFeedList_two]; change (2 * k + (2 - 2)) * (σ * (σ - 1)) = 0; simp [hσ0]
      · rw [length_spoonFeedList α hl3]
        change (2 * k + (l - 2)) * (σ ^ (l - 2) * (σ - 1) ^ 2) = 0
        rw [hσ0, zero_pow (by omega)]; simp
    rw [hlen_sum, Finset.sum_eq_zero hsf0, hσ0]
    simp [zero_pow (show k ≠ 0 by omega), zero_pow (show k - 1 ≠ 0 by omega)]
  · have hsplit : Finset.Icc 2 k = insert 2 (Finset.Icc 3 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hlen_sum, hsplit, Finset.sum_insert (by simp), length_sfWord α le_rfl k,
      length_spoonFeedList_two]
    have hterms : ∀ l ∈ Finset.Icc 3 k,
        (sfWord α l k).length = (2 * k + (l - 2)) * (σ ^ (l - 2) * (σ - 1) ^ 2) := by
      intro l hl
      have hl3 : 3 ≤ l := (Finset.mem_Icc.mp hl).1
      rw [length_sfWord α (by omega) k, length_spoonFeedList α hl3]
    rw [Finset.sum_congr rfl hterms]
    have hreindex : ∑ l ∈ Finset.Icc 3 k, (2 * k + (l - 2)) * (σ ^ (l - 2) * (σ - 1) ^ 2) =
        ∑ j ∈ Finset.Icc 1 (k - 2), (2 * k + j) * (σ ^ j * (σ - 1) ^ 2) := by
      refine Finset.sum_bij (fun l _ ↦ l - 2) ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_Icc] at hl ⊢; omega
      · intro l₁ hl₁ l₂ hl₂ h; simp only [Finset.mem_Icc] at hl₁ hl₂; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; exact ⟨j + 2, by simp; omega, by omega⟩
      · intro l _; rfl
    rw [hreindex]
    have hcast_sub : ((σ - 1 : ℕ) : ℤ) = (σ : ℤ) - 1 := by omega
    rw [Nat.cast_add, Nat.cast_sum]
    change (((2 * k + (2 - 2)) * (σ * (σ - 1)) : ℕ) : ℤ) +
        ∑ j ∈ Finset.Icc 1 (k - 2), (((2 * k + j) * (σ ^ j * (σ - 1) ^ 2) : ℕ) : ℤ) = _
    push_cast [hcast_sub]
    have hsum_split :
        ∑ j ∈ Finset.Icc 1 (k - 2), (2 * (k : ℤ) + (j : ℤ)) * ((σ : ℤ) ^ j * ((σ : ℤ) - 1) ^ 2) =
        2 * (k : ℤ) * ((σ : ℤ) - 1) * (∑ j ∈ Finset.Icc 1 (k - 2), ((σ : ℤ) - 1) * (σ : ℤ) ^ j) +
        ∑ j ∈ Finset.Icc 1 (k - 2), (j : ℤ) * ((σ : ℤ) - 1) ^ 2 * (σ : ℤ) ^ j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_split, sum_geom_step_int (σ : ℤ) (k - 2), sum_arith_geom_int (σ : ℤ) (k - 2)]
    have hk1 : k - 2 + 1 = k - 1 := by omega
    have hk2 : k - 2 + 2 = k := by omega
    have hkm2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
    have hpow : (σ : ℤ) ^ k = (σ : ℤ) * (σ : ℤ) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hk1, hk2, hkm2, hpow]
    ring

/-- **Lemma `lemma:SFproperties` Part 1 (repaired, in `ℕ`)**: for `k ≥ 2` and `σ ≥ 2`,
`|SF(k)| = (3k - 2)σ^k - (3k - 1)σ^{k-1} + σ`. -/
theorem length_SFWord (α : Type*) [Fintype α] [LinearOrder α] {k : ℕ} (hk : 2 ≤ k)
    (hσ : 2 ≤ Fintype.card α) :
    (SFWord α k).length =
      (3 * k - 2) * Fintype.card α ^ k - (3 * k - 1) * Fintype.card α ^ (k - 1) +
        Fintype.card α := by
  have hint := length_SFWord_int α hk
  have hle : (3 * k - 1) * Fintype.card α ^ (k - 1) ≤ (3 * k - 2) * Fintype.card α ^ k := by
    have hk_pow : Fintype.card α ^ k = Fintype.card α * Fintype.card α ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hk_pow, ← mul_assoc]
    have h3 : 3 * k - 1 ≤ (3 * k - 2) * Fintype.card α := by
      have : (3 * k - 2) * 2 ≤ (3 * k - 2) * Fintype.card α := Nat.mul_le_mul_left _ hσ
      omega
    exact Nat.mul_le_mul_right _ h3
  have hz : (((3 * k - 2) * Fintype.card α ^ k - (3 * k - 1) * Fintype.card α ^ (k - 1) +
      Fintype.card α : ℕ) : ℤ) =
      (3 * (k : ℤ) - 2) * (Fintype.card α : ℤ) ^ k -
        (3 * (k : ℤ) - 1) * (Fintype.card α : ℤ) ^ (k - 1) + (Fintype.card α : ℤ) := by
    rw [Nat.cast_add, Nat.cast_sub hle]
    have h1 : ((3 * k - 2 : ℕ) : ℤ) = 3 * (k : ℤ) - 2 := by omega
    have h2 : ((3 * k - 1 : ℕ) : ℤ) = 3 * (k : ℤ) - 1 := by omega
    push_cast [h1, h2]
    ring
  exact Int.ofNat.inj (hint.trans hz.symm)

/-- **Public counterexample to the literal length formula in Lemma `lemma:SFproperties` Part 1
(`main.tex:748`)**: for `Σ = Fin 3` (`σ = 3`) and `k = 3`, the true length is `|SF(3)| = 120`,
whereas the formula `(3k - 2)σ^k - (3k - 1)σ^{k-1} - kσ^2 + (2k + 1)σ` evaluates to `111`. -/
theorem SFWord_literal_length_counterexample :
    (SFWord (Fin 3) 3).length = 120 ∧
      (SFWord (Fin 3) 3).length ≠
        (3 * 3 - 2) * 3 ^ 3 - (3 * 3 - 1) * 3 ^ (3 - 1) - 3 * 3 ^ 2 + (2 * 3 + 1) * 3 := by
  have hlen : (SFWord (Fin 3) 3).length = 120 := by
    have h := length_SFWord (Fin 3) (k := 3) (by omega) (by simp)
    simpa using h
  refine ⟨hlen, ?_⟩
  rw [hlen]
  omega

end SpoonFeedStrings


section SpoonFeedCoverage

variable {α : Type*}

private theorem exists_ne_of_two_le_card [Fintype α] (hσ : 2 ≤ Fintype.card α) (a : α) :
    ∃ b : α, b ≠ a := by
  classical
  have hne : (Finset.univ.erase a : Finset α).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    omega
  obtain ⟨b, hb⟩ := hne
  exact ⟨b, (Finset.mem_erase.mp hb).1⟩

private theorem sfEncode_infix_sfWord [Fintype α] [LinearOrder α] {l k : ℕ} {w : List α}
    (hw : w ∈ spoonFeedList α l) :
    sfEncode k w <:+: sfWord α l k := by
  obtain ⟨s, t, hst⟩ := List.append_of_mem hw
  refine ⟨s.flatMap (sfEncode k), t.flatMap (sfEncode k), ?_⟩
  rw [sfWord, hst, List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-- Auxiliary case of `lemma:sffproperties` Part 3: any non-constant word `x` of length `l`
(`3 ≤ l ≤ k`) with `x[0] = x[1]` occurs inside `sfEncode k w` for some `w ∈ W(l)`. -/
private theorem exists_sfEncode_infix_of_eq_head [Fintype α] [LinearOrder α]
    (hσ : 2 ≤ Fintype.card α)
    {l k : ℕ} (hl : 3 ≤ l) (hlk : l ≤ k) {x : List α} (hx_len : x.length = l)
    (heq01 : x[0]'(by omega) = x[1]'(by omega))
    (hnonconst : ∃ i, ∃ hi : i < l, x[i]'(by omega) ≠ x[0]'(by omega)) :
    ∃ w ∈ spoonFeedList α l, x <:+: sfEncode k w := by
  classical
  let a := x[0]'(by omega)
  let i := Nat.find hnonconst
  have hi_spec := Nat.find_spec hnonconst
  have hi_lt : i < l := hi_spec.1
  have hi_ne : x[i]'(by omega) ≠ a := hi_spec.2
  have hi_ge2 : 2 ≤ i := by
    by_contra hlt
    rcases (show i = 0 ∨ i = 1 by omega) with h0 | h1
    · exact hi_ne (by simp [h0, a])
    · exact hi_ne (by simpa [h1, a] using heq01.symm)
  have hpref : x.take i = List.replicate i a := by
    refine List.ext_getElem ?_ ?_
    · rw [List.length_take, List.length_replicate, hx_len]; omega
    · intro j hj₁ hj₂
      rw [List.length_replicate] at hj₂
      rw [List.getElem_take, List.getElem_replicate]
      by_contra hj_ne
      exact Nat.find_min hnonconst hj₂ ⟨by omega, hj_ne⟩
  let c := x[l - 1]'(by omega)
  obtain ⟨d, hdc⟩ := exists_ne_of_two_le_card hσ c
  let tailAlt : List α := List.ofFn fun t : Fin (i - 1) ↦ if t.1 % 2 = 0 then d else c
  let w : List α := a :: x.drop i ++ tailAlt
  have hw_len : w.length = l := by
    simp only [w, tailAlt, List.cons_append, List.length_cons, List.length_append,
      List.length_drop, List.length_ofFn, hx_len]
    omega
  have hw_mem : w ∈ spoonFeedList α l := by
    rw [mem_spoonFeedList]
    refine ⟨⟨hw_len, by omega⟩, ?_, ?_⟩
    · have h0 : w[0]'(by omega) = a := rfl
      have h1 : w[1]'(by omega) = x[i]'(by omega) := by
        simp only [w, List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by rw [List.length_drop, hx_len]; omega), List.getElem_drop]
        simp
      rw [h0, h1]
      exact hi_ne.symm
    · have hlen_l : (a :: x.drop i).length = l - i + 1 := by
        rw [List.length_cons, List.length_drop, hx_len]
      have hlast : w[l - 1]'(by omega) =
          if (i - 2) % 2 = 0 then d else c := by
        simp only [w]
        rw [List.getElem_append_right (by omega)]
        simp only [tailAlt, List.getElem_ofFn]
        have hidx : l - 1 - (a :: x.drop i).length = i - 2 := by omega
        simp only [hidx]
      by_cases hi2 : i = 2
      · have hpen : w[l - 2]'(by omega) = c := by
          simp only [w]
          rw [List.getElem_append_left (by omega)]
          have hidx : l - 2 = (l - 3) + 1 := by omega
          simp only [hidx, List.getElem_cons_succ, List.getElem_drop, c]
          congr 1; omega
        rw [hpen, hlast, hi2]
        simpa using hdc.symm
      · have hpen : w[l - 2]'(by omega) =
            if (i - 3) % 2 = 0 then d else c := by
          simp only [w]
          rw [List.getElem_append_right (by omega)]
          simp only [tailAlt, List.getElem_ofFn]
          have hidx : l - 2 - (a :: x.drop i).length = i - 3 := by omega
          simp only [hidx]
        rw [hpen, hlast]
        have hpar : (i - 3) % 2 ≠ (i - 2) % 2 := by omega
        split_ifs with h1 h2
        · omega
        · exact hdc
        · exact hdc.symm
        · omega
  -- `x = List.replicate i a ++ x.drop i` occurs in `sfEncode k w` at offset `k - i`!
  have hx_in_enc : x <:+: sfEncode k w := by
    have hocc : IsOccurrence (sfEncode k w) x (k - i) := by
      rw [isOccurrence_iff]
      have hlen_enc : (sfEncode k w).length = 2 * k + (l - 2) := by
        rw [length_sfEncode (by omega), hw_len]
      refine ⟨by rw [hlen_enc, hx_len]; omega, ?_⟩
      refine List.ext_getElem ?_ ?_
      · rw [subword_length (by rw [hlen_enc, hx_len]; omega)]
      · intro j hj₁ hj₂
        rw [subword_length (by rw [hlen_enc, hx_len]; omega)] at hj₁
        rw [subword_getElem hj₁ (by rw [hlen_enc, hx_len]; omega)]
        by_cases hji : j < i
        · have h1 := sfEncode_getElem_left (k := k) (w := w) (by omega) (r := k - i + j) (by omega)
          have hw0 : w[0]'(by omega) = a := rfl
          have hxj : x[j] = a := by
            have := congrArg (fun l ↦ l[j]?) hpref
            rw [List.getElem?_take_of_lt hji, List.getElem?_eq_getElem hj₂,
              List.getElem?_replicate] at this
            simp only [hji, ↓reduceIte] at this
            exact Option.some.inj this
          rw [h1, hw0, hxj]
        · have heq := sfEncode_eq_replicate_append (k := k) (w := w) (by omega)
          have hlen_mid : w.tail.dropLast.length = l - 2 := by
            rw [List.length_dropLast, List.length_tail, hw_len]; omega
          have hidx_mid : k - i + j - k = j - i := by omega
          have hlt_mid : j - i < l - 2 := by omega
          have h1 : (List.replicate k (w[0]'(by omega)) ++ w.tail.dropLast ++
              List.replicate k (w[w.length - 1]'(by omega)))[k - i + j]'(by
                simp only [List.length_append, List.length_replicate, hlen_mid]; omega) =
              w.tail.dropLast[j - i]'(by omega) := by
            have hlt1 :
                k - i + j < (List.replicate k (w[0]'(by omega)) ++ w.tail.dropLast).length := by
              simp only [List.length_append, List.length_replicate, hlen_mid]; omega
            have hge1 : (List.replicate k (w[0]'(by omega))).length ≤ k - i + j := by
              simp only [List.length_replicate]; omega
            rw [List.getElem_append_left hlt1, List.getElem_append_right hge1]
            simp only [List.length_replicate, hidx_mid]
          have h2 : w.tail.dropLast[j - i]'(by omega) = x[j] := by
            rw [List.getElem_dropLast, List.getElem_tail]
            simp only [w, List.cons_append, List.getElem_cons_succ]
            rw [List.getElem_append_left (by rw [List.length_drop, hx_len]; omega),
              List.getElem_drop]
            congr 1; omega
          simpa [heq] using h1.trans h2
    exact hocc.isInfix
  exact ⟨w, hw_mem, hx_in_enc⟩

/-- **Lemma `lemma:sffproperties` Part 3 (`main.tex:713`)**: for `3 ≤ l ≤ k` and any alphabet `Σ`
with `|Σ| ≥ 2`, `sf(l, k)` contains every substring over `Σ` of length at most `l`. -/
theorem all_subwords_infix_sfWord (α : Type*) [Fintype α] [LinearOrder α]
    (hσ : 2 ≤ Fintype.card α) {l k : ℕ} (hl : 3 ≤ l) (hlk : l ≤ k)
    (y : List α) (hy : y.length ≤ l) :
    y <:+: sfWord α l k := by
  -- First reduce to `y.length = l` by padding with any letter `a0 : Σ`.
  have hne_sig : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a0⟩ := hne_sig
  suffices hlen_l : ∀ x : List α, x.length = l → x <:+: sfWord α l k by
    exact (List.prefix_append y (List.replicate (l - y.length) a0)).isInfix.trans
      (hlen_l (y ++ List.replicate (l - y.length) a0) (by simp; omega))
  intro x hx_len
  -- Case 1: `x` is constant `List.replicate l a`.
  by_cases hconst : ∀ i (hi : i < l), x[i]'(by omega) = x[0]'(by omega)
  · let a := x[0]'(by omega)
    obtain ⟨b, hba⟩ := exists_ne_of_two_le_card hσ a
    let w : List α := List.ofFn fun i : Fin l ↦ if i.1 % 2 = 0 then a else b
    have hw_len : w.length = l := List.length_ofFn
    have hw_mem : w ∈ spoonFeedList α l := by
      rw [mem_spoonFeedList]
      refine ⟨⟨hw_len, by omega⟩, ?_, ?_⟩
      · simp [w, hba.symm]
      · simp only [w, List.getElem_ofFn]
        have hpar : (l - 2) % 2 ≠ (l - 1) % 2 := by omega
        split_ifs with h1 h2
        · omega
        · exact hba.symm
        · exact hba
        · omega
    have hx_eq : x = List.replicate l a := by
      refine List.ext_getElem (by simp [hx_len]) fun i hi₁ hi₂ ↦ ?_
      rw [List.getElem_replicate]
      exact hconst i (by omega)
    have hx_pre : x <+: sfEncode k w := by
      rw [hx_eq, sfEncode_eq_replicate_append (by omega), List.append_assoc]
      have hw0 : w[0]'(by omega) = a := by simp [w]
      rw [hw0]
      exact (show List.replicate l a <+: List.replicate k a by
        rw [show k = l + (k - l) by omega, List.replicate_add]
        exact List.prefix_append _ _).trans (List.prefix_append _ _)
    exact hx_pre.isInfix.trans (sfEncode_infix_sfWord hw_mem)
  · push Not at hconst
    by_cases h01 : x[0]'(by omega) = x[1]'(by omega)
    · obtain ⟨w, hw, hinf⟩ := exists_sfEncode_infix_of_eq_head hσ hl hlk hx_len h01 hconst
      exact hinf.trans (sfEncode_infix_sfWord hw)
    · by_cases hend : x[l - 2]'(by omega) = x[l - 1]'(by omega)
      · -- Reverse `x`, apply `exists_sfEncode_infix_of_eq_head` to `x.reverse`, and reverse back.
        have hxrev_len : x.reverse.length = l := by simpa using hx_len
        have hrev01 : x.reverse[0]'(by omega) = x.reverse[1]'(by omega) := by
          simp only [List.getElem_reverse, hx_len]
          exact hend.symm
        have hrev_nc : ∃ i, ∃ hi : i < l,
            x.reverse[i]'(by omega) ≠ x.reverse[0]'(by omega) := by
          obtain ⟨i, hi, hine⟩ := hconst
          by_cases h1 : x[0]'(by omega) ≠ x[l - 1]'(by omega)
          · refine ⟨l - 1, by omega, ?_⟩
            simp only [List.getElem_reverse, hx_len, show l - 1 - (l - 1) = 0 by omega]
            exact h1
          · push Not at h1
            refine ⟨l - 1 - i, by omega, ?_⟩
            simp only [List.getElem_reverse, hx_len]
            have hidx : l - 1 - (l - 1 - i) = i := by omega
            simpa [hidx, h1] using hine
        obtain ⟨w', hw', hinf_rev⟩ :=
          exists_sfEncode_infix_of_eq_head hσ hl hlk hxrev_len hrev01 hrev_nc
        obtain ⟨⟨hw'_len, _⟩, hw'1, hw'2⟩ := mem_spoonFeedList.mp hw'
        have hw_rev_mem : w'.reverse ∈ spoonFeedList α l := by
          rw [mem_spoonFeedList]
          refine ⟨⟨by simpa using hw'_len, by omega⟩, ?_, ?_⟩
          · simp only [List.getElem_reverse, hw'_len]; exact hw'2.symm
          · simp only [List.getElem_reverse, hw'_len]
            have ha : l - 1 - (l - 2) = 1 := by omega
            have hb : l - 1 - (l - 1) = 0 := by omega
            simpa [ha, hb] using hw'1.symm
        have hinf_x : x <:+: sfEncode k w'.reverse := by
          rw [sfEncode_reverse (by omega)]
          simpa using List.reverse_infix.mpr hinf_rev
        exact hinf_x.trans (sfEncode_infix_sfWord hw_rev_mem)
      · -- `x ∈ W(l)` directly!
        have hx_mem : x ∈ spoonFeedList α l := by
          rw [mem_spoonFeedList]
          exact ⟨⟨hx_len, by omega⟩, h01, hend⟩
        have hx_in : x <:+: sfEncode k x := by
          have hocc : IsOccurrence (sfEncode k x) x (k - 1) := by
            rw [isOccurrence_iff]
            refine ⟨by rw [length_sfEncode (by omega), hx_len]; omega,
              sfEncode_subword_center (by omega) (by omega)⟩
          exact hocc.isInfix
        exact hx_in.trans (sfEncode_infix_sfWord hx_mem)

/-- **Lemma `lemma:SFproperties` Part 3 (`main.tex:750`)**: for `k ≥ 2` and `|Σ| ≥ 2`,
`SF(k)` contains every substring over `Σ` of length at most `k`. -/
theorem all_subwords_infix_SFWord (α : Type*) [Fintype α] [LinearOrder α]
    (hσ : 2 ≤ Fintype.card α) {k : ℕ} (hk : 2 ≤ k) (y : List α) (hy : y.length ≤ k) :
    y <:+: SFWord α k := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · -- `k = 2`: `SF(2) = sf(2, 2)` contains all words of length `≤ 2`.
    have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨a0⟩ := hne
    suffices h2 : ∀ a b : α, [a, b] <:+: sfWord α 2 2 by
      have hSF2 : SFWord α 2 = sfWord α 2 2 := by simp [SFWord]
      rw [hSF2]
      match y with
      | [] => exact List.nil_infix
      | [a] => exact (show [a] <+: [a, a0] from ⟨[a0], rfl⟩).isInfix.trans (h2 a a0)
      | [a, b] => exact h2 a b
    intro a b
    by_cases hab : a = b
    · subst hab
      obtain ⟨c, hca⟩ := exists_ne_of_two_le_card hσ a
      have hw : [a, c] ∈ spoonFeedList α 2 := by
        rw [mem_spoonFeedList]; exact ⟨⟨rfl, le_rfl⟩, hca.symm, hca.symm⟩
      have hpre : [a, a] <+: sfEncode 2 [a, c] := ⟨[c, c], rfl⟩
      exact hpre.isInfix.trans (sfEncode_infix_sfWord hw)
    · have hw : [a, b] ∈ spoonFeedList α 2 := by
        rw [mem_spoonFeedList]; exact ⟨⟨rfl, le_rfl⟩, hab, hab⟩
      have hinf : [a, b] <:+: sfEncode 2 [a, b] := ⟨[a], [b], rfl⟩
      exact hinf.trans (sfEncode_infix_sfWord hw)
  · -- `k ≥ 3`: `sf(k, k)` is an infix of `SF(k)`, so apply `all_subwords_infix_sfWord`.
    have hsf_inf : sfWord α k k <:+: SFWord α k := by
      have hk_mem : k ∈ (List.range (k - 1)).map (· + 2) := by
        rw [List.mem_map]
        exact ⟨k - 2, List.mem_range.mpr (by omega), by omega⟩
      obtain ⟨s, t, hst⟩ := List.append_of_mem hk_mem
      refine ⟨s.flatMap (fun l ↦ sfWord α l k), t.flatMap (fun l ↦ sfWord α l k), ?_⟩
      rw [SFWord, hst, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    exact (all_subwords_infix_sfWord α hσ hk3 le_rfl y hy).trans hsf_inf

end SpoonFeedCoverage

end

end Papers.arxiv_2407_15599
