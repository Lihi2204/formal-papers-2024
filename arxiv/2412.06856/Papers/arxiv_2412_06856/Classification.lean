module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Neubauer, Harmony Vargas, "A note
   on Diagonal sequences of integer partitions", arXiv:2412.06856 (v1),
   https://arxiv.org/abs/2412.06856. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06856.Cardinality
import Mathlib.Tactic.Ring

/-!
# Small-Cardinality Classification of Diagonal Equivalence Classes (`|[d]| ≤ 3`)

This module formalizes Corollary 4.8 (1)–(3) of Michael Neubauer and Harmony Vargas, *A note on
Diagonal sequences of integer partitions* (`arXiv:2412.06856v1`), classifying diagonal sequences
$d \in \Delta(n)$ and their equivalence classes $[d]$ when $|[d]| \in \{1, 2, 3\}$, together with
reusable sorted-partition constructors and jump-block helpers used for $|[d]| = 4$ in
`Papers.arxiv_2412_06856.ClassificationFour`.

## Main declarations

* `Papers.arxiv_2412_06856.partitionOfSortedList`: constructor for `n.Partition` from a
  non-increasing list of positive integers summing to `n`, with `sort (· ≥ ·)` and `partAt` lemmas.
* `Papers.arxiv_2412_06856.HasTwoSortedParts`, `HasThreeSortedParts`, `HasFourSortedParts`:
  explicit sorted-parts predicates for small equivalence classes.
* `Papers.arxiv_2412_06856.card_diagClass_eq_one_iff`, `card_diagClass_eq_two_iff`,
  `card_diagClass_eq_three_iff`: classification of diagonal sequences with $|[d]| \in \{1, 2, 3\}$.

## Formalization Notes (`main.tex`, `arXiv:2412.06856v1`)

* Lines 570–575 (Corollary 4.8 (2)–(3)): necessity also includes the `k = 1` boundary sequences
  $d = (1, 1)$ ($q = 1, k = 1, n = 2$) in (2) and $d = (1, 2, 2)$ ($q = 2, k = 1, n = 5$) in (3).
-/

public section

namespace Papers.arxiv_2412_06856

open scoped Finset

/-! ### Explicit partition construction from sorted part lists -/

/-- Construct a partition of `n` from a non-increasing list `l` of positive integers summing to
`n`. -/
def partitionOfSortedList {n : ℕ} (l : List ℕ) (_hl_pw : l.Pairwise (· ≥ ·))
    (hl_pos : ∀ x ∈ l, 0 < x) (hl_sum : l.sum = n) : n.Partition where
  parts := (l : Multiset ℕ)
  parts_pos hx := hl_pos _ (Multiset.mem_coe.mp hx)
  parts_sum := by rw [Multiset.sum_coe, hl_sum]

/-- The non-increasingly sorted parts list of `partitionOfSortedList l hl_pw hl_pos hl_sum` is
`l`. -/
theorem sort_parts_partitionOfSortedList {n : ℕ} (l : List ℕ) (hl_pw : l.Pairwise (· ≥ ·))
    (hl_pos : ∀ x ∈ l, 0 < x) (hl_sum : l.sum = n) :
    (partitionOfSortedList l hl_pw hl_pos hl_sum).parts.sort (· ≥ ·) = l := by
  change (l : Multiset ℕ).sort (· ≥ ·) = l
  rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ hl_pw

/-- The number of parts of `partitionOfSortedList l hl_pw hl_pos hl_sum` equals `l.length`. -/
@[simp, grind =]
theorem card_parts_partitionOfSortedList {n : ℕ} (l : List ℕ) (hl_pw : l.Pairwise (· ≥ ·))
    (hl_pos : ∀ x ∈ l, 0 < x) (hl_sum : l.sum = n) :
    (partitionOfSortedList l hl_pw hl_pos hl_sum).parts.card = l.length :=
  Multiset.coe_card l

/-- For `1 ≤ i`, the `i`-th part of `partitionOfSortedList l hl_pw hl_pos hl_sum` is
`l.getD (i - 1) 0`. -/
theorem partAt_partitionOfSortedList {n : ℕ} (l : List ℕ) (hl_pw : l.Pairwise (· ≥ ·))
    (hl_pos : ∀ x ∈ l, 0 < x) (hl_sum : l.sum = n) {i : ℕ} (hi : 1 ≤ i) :
    partAt (partitionOfSortedList l hl_pw hl_pos hl_sum) i = l.getD (i - 1) 0 := by
  rw [partAt_eq_getD_sort _ hi, sort_parts_partitionOfSortedList]

/-- `diagClass n d` consists of two distinct partitions of `n` with non-increasingly sorted
parts `l₁` and `l₂`. -/
abbrev HasTwoSortedParts (n : ℕ) (d l₁ l₂ : List ℕ) : Prop :=
  ∃ α₁ α₂ : n.Partition, α₁ ≠ α₂ ∧
    α₁.parts.sort (· ≥ ·) = l₁ ∧ α₂.parts.sort (· ≥ ·) = l₂ ∧ diagClass n d = {α₁, α₂}

/-- `diagClass n d` consists of three pairwise distinct partitions of `n` with non-increasingly
sorted parts `l₁`, `l₂`, and `l₃`. -/
abbrev HasThreeSortedParts (n : ℕ) (d l₁ l₂ l₃ : List ℕ) : Prop :=
  ∃ α₁ α₂ α₃ : n.Partition, α₁ ≠ α₂ ∧ α₁ ≠ α₃ ∧ α₂ ≠ α₃ ∧
    α₁.parts.sort (· ≥ ·) = l₁ ∧ α₂.parts.sort (· ≥ ·) = l₂ ∧ α₃.parts.sort (· ≥ ·) = l₃ ∧
    diagClass n d = {α₁, α₂, α₃}

/-- `diagClass n d` consists of four pairwise distinct partitions of `n` with non-increasingly
sorted parts `l₁`, `l₂`, `l₃`, and `l₄`. -/
abbrev HasFourSortedParts (n : ℕ) (d l₁ l₂ l₃ l₄ : List ℕ) : Prop :=
  ∃ α₁ α₂ α₃ α₄ : n.Partition, α₁ ≠ α₂ ∧ α₁ ≠ α₃ ∧ α₁ ≠ α₄ ∧ α₂ ≠ α₃ ∧ α₂ ≠ α₄ ∧ α₃ ≠ α₄ ∧
    α₁.parts.sort (· ≥ ·) = l₁ ∧ α₂.parts.sort (· ≥ ·) = l₂ ∧
    α₃.parts.sort (· ≥ ·) = l₃ ∧ α₄.parts.sort (· ≥ ·) = l₄ ∧ diagClass n d = {α₁, α₂, α₃, α₄}

/-- Congruence on the four sorted part lists in `HasFourSortedParts`. -/
theorem HasFourSortedParts.congr_lists {n : ℕ} {d l₁ l₂ l₃ l₄ l₁' l₂' l₃' l₄' : List ℕ}
    (h : HasFourSortedParts n d l₁ l₂ l₃ l₄)
    (h₁ : l₁ = l₁') (h₂ : l₂ = l₂') (h₃ : l₃ = l₃') (h₄ : l₄ = l₄') :
    HasFourSortedParts n d l₁' l₂' l₃' l₄' :=
  h₁ ▸ h₂ ▸ h₃ ▸ h₄ ▸ h

/-- Auxiliary lemma `ne_of_sort_parts_ne` for small-cardinality classification. -/
theorem ne_of_sort_parts_ne {n : ℕ} {α β : n.Partition}
    (h : α.parts.sort (· ≥ ·) ≠ β.parts.sort (· ≥ ·)) : α ≠ β :=
  fun heq ↦ h (congrArg (fun γ : n.Partition ↦ γ.parts.sort (· ≥ ·)) heq)

/-- Auxiliary lemma `ne_of_head_gt_all` for small-cardinality classification. -/
theorem ne_of_head_gt_all {n : ℕ} {α β : n.Partition} {x : ℕ} {xs ys : List ℕ}
    (hα : α.parts.sort (· ≥ ·) = x :: xs) (hβ : β.parts.sort (· ≥ ·) = ys)
    (hlt : ∀ y ∈ ys, y < x) : α ≠ β := by
  apply ne_of_sort_parts_ne; rw [hα, hβ]; intro heq
  exact absurd (hlt x (heq ▸ List.mem_cons_self)) (by omega)

/-- Auxiliary lemma `diagList_eq_diagFromBlocks_of_diagSeq` for small-cardinality classification. -/
theorem diagList_eq_diagFromBlocks_of_diagSeq {n q : ℕ} {α : n.Partition} {s : ℕ → ℕ}
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n)
    (h_le : ∀ m, 1 ≤ m → m ≤ q → diagSeq α m = m)
    (h_gt : ∀ m, q < m →
      diagSeq α m = ((Finset.Icc 1 q).filter fun i ↦ m ≤ q + ∑ r ∈ Finset.Icc i q, s r).card) :
    diagList α = diagFromBlocks q s := by
  rw [← diagList_upperPartitionFromBlocks q s hn, diagList_eq_iff]; funext m
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · simp
  · rcases le_or_gt m q with hmq | hqm
    · rw [h_le m hm1 hmq, diagSeq_upperPartitionFromBlocks_le q s hn hm1 hmq]
    · rw [h_gt m hqm, diagSeq_upperPartitionFromBlocks_gt q s hn hqm]

/-- Auxiliary lemma `diagSeq_eq_card_of_filter_eq` for small-cardinality classification. -/
theorem diagSeq_eq_card_of_filter_eq {n m : ℕ} (α : n.Partition) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 m) (h : ∀ i, 1 ≤ i → i ≤ m → (m ≤ partAt α i + i - 1 ↔ i ∈ S)) :
    diagSeq α m = S.card := by
  rw [diagSeq_def]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨hi1, him⟩, hc⟩ ↦ (h i hi1 him).mp hc,
    fun hiS ↦ have hi := Finset.mem_Icc.mp (hS hiS); ⟨hi, (h i hi.1 hi.2).mpr hiS⟩⟩

/-! ### Reversed staircase list helpers -/

/-- Auxiliary lemma `reverse_range'_succ` for small-cardinality classification. -/
theorem reverse_range'_succ (a m : ℕ) :
    (List.range' a (m + 1)).reverse = (a + m) :: (List.range' a m).reverse := by
  rw [List.range'_concat, List.reverse_append, List.reverse_singleton, List.singleton_append,
    one_mul]

private theorem map_sub_range_eq_reverse_range' (q : ℕ) :
    (List.range q).map (fun j ↦ q - j) = (List.range' 1 q).reverse := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, reverse_range'_succ]
    simp only [Nat.sub_zero, List.cons.injEq]
    simpa [Function.comp_def, add_comm] using ih

/-- Auxiliary lemma `mem_reverse_range'_iff` for small-cardinality classification. -/
theorem mem_reverse_range'_iff {a m x : ℕ} :
    x ∈ (List.range' a m).reverse ↔ a ≤ x ∧ x < a + m := by
  rw [List.mem_reverse, List.mem_range']
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨x - a, by omega, by simp; omega⟩⟩

/-- Auxiliary lemma `pairwise_ge_reverse_range'` for small-cardinality classification. -/
theorem pairwise_ge_reverse_range' (a m : ℕ) :
    (List.range' a m).reverse.Pairwise (· ≥ ·) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [reverse_range'_succ, List.pairwise_cons]
    exact ⟨fun x hx ↦ by have := (mem_reverse_range'_iff.mp hx).2; omega, ih⟩

private theorem two_mul_sum_range' (a m : ℕ) :
    2 * (List.range' a m).sum = m * (2 * a + m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range'_concat, List.sum_append, List.sum_singleton]
    rcases Nat.eq_zero_or_pos (2 * a + m) with h0 | hm_pos
    · have ha_m : a = 0 ∧ m = 0 := ⟨by omega, by omega⟩; rcases ha_m with ⟨rfl, rfl⟩; simp
    · rw [show 2 * a + (m + 1) - 1 = (2 * a + m - 1) + 1 by omega]
      have hmul : (m + 1) * ((2 * a + m - 1) + 1) = m * (2 * a + m - 1) + 2 * (a + m) := by
        zify [hm_pos]; ring
      omega

/-- Auxiliary lemma `sum_reverse_range'_one` for small-cardinality classification. -/
theorem sum_reverse_range'_one (m : ℕ) :
    (List.range' 1 m).reverse.sum = m * (m + 1) / 2 := by
  rw [List.sum_reverse]
  have h := two_mul_sum_range' 1 m
  have h2 : m * (2 * 1 + m - 1) = m * (m + 1) := by congr 1; omega
  omega

/-- Auxiliary lemma `sum_reverse_range'_three` for small-cardinality classification. -/
theorem sum_reverse_range'_three (m : ℕ) :
    (List.range' 3 m).reverse.sum = m * (m + 5) / 2 := by
  rw [List.sum_reverse]
  have h := two_mul_sum_range' 3 m
  have h2 : m * (2 * 3 + m - 1) = m * (m + 5) := by congr 1; omega
  omega

/-- Auxiliary lemma `getD_reverse_range'` for small-cardinality classification. -/
theorem getD_reverse_range' (a m j : ℕ) :
    (List.range' a m).reverse.getD j 0 = if j < m then a + m - 1 - j else 0 := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [reverse_range'_succ]
    cases j with
    | zero => simp
    | succ j => rw [List.getD_cons_succ, ih j]; split_ifs <;> omega

/-- Auxiliary lemma `pairwise_ge_append_replicate` for small-cardinality classification. -/
theorem pairwise_ge_append_replicate {l : List ℕ} (hpw : l.Pairwise (· ≥ ·))
    (c v : ℕ) (hpos : ∀ x ∈ l, v ≤ x) : (l ++ List.replicate c v).Pairwise (· ≥ ·) := by
  rw [List.pairwise_append]; exact ⟨hpw, List.pairwise_replicate.mpr (Or.inr le_rfl),
    fun a ha b hb ↦ (List.mem_replicate.mp hb).2 ▸ hpos a ha⟩

/-! ### Binomial factor characterization and finite-product factorization -/

private theorem choose_add_ge_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a + b ≤ (a + b).choose a := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  induction b, hb using Nat.le_induction with
  | base => rw [Nat.add_assoc, Nat.choose_succ_self_right]
  | succ b hb ih =>
    rw [show a' + 1 + (b + 1) = (a' + 1 + b) + 1 by omega, Nat.choose_succ_succ,
      Nat.succ_eq_add_one]
    have hpos : 1 ≤ (a' + 1 + b).choose a' := Nat.choose_pos (by omega); omega

private theorem jump_choose_pos (x y : ℕ) : 1 ≤ (x + y + 1).choose (x + 1) :=
  Nat.choose_pos (by omega)

private theorem jump_choose_ge_of_ne_one {x y : ℕ} (h : (x + y + 1).choose (x + 1) ≠ 1) :
    1 ≤ y ∧ x + y + 1 ≤ (x + y + 1).choose (x + 1) := by
  have hy : 1 ≤ y := by by_contra hy0; rw [show y = 0 by omega] at h; simp at h
  have hge : x + y + 1 ≤ (x + y + 1).choose (x + 1) := by
    simpa [Nat.add_right_comm] using choose_add_ge_add (a := x + 1) (b := y) (by omega) hy
  exact ⟨hy, hge⟩

/-- Auxiliary lemma `jump_choose_eq_one_iff` for small-cardinality classification. -/
theorem jump_choose_eq_one_iff (x y : ℕ) :
    (x + y + 1).choose (x + 1) = 1 ↔ y = 0 :=
  ⟨fun h ↦ by
      by_contra hy
      have hge : x + y + 1 ≤ (x + y + 1).choose (x + 1) := by
        simpa [Nat.add_right_comm] using
          choose_add_ge_add (a := x + 1) (b := y) (by omega) (by omega)
      omega,
    by rintro rfl; simp⟩

/-- Auxiliary lemma `jump_choose_eq_two_iff` for small-cardinality classification. -/
theorem jump_choose_eq_two_iff (x y : ℕ) :
    (x + y + 1).choose (x + 1) = 2 ↔ x = 0 ∧ y = 1 :=
  ⟨fun h ↦ by
      have hy : 1 ≤ y := by by_contra hy0; rw [show y = 0 by omega] at h; simp at h
      have hge : x + y + 1 ≤ (x + y + 1).choose (x + 1) := by
        simpa [Nat.add_right_comm] using choose_add_ge_add (a := x + 1) (b := y) (by omega) hy
      exact ⟨by omega, by omega⟩,
    by rintro ⟨rfl, rfl⟩; decide⟩

private theorem jump_choose_eq_three_iff (x y : ℕ) :
    (x + y + 1).choose (x + 1) = 3 ↔ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 1) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide⟩
  have ⟨_, hge⟩ := jump_choose_ge_of_ne_one (x := x) (y := y) (by omega)
  rcases x with _ | _ | x <;> rcases y with _ | _ | _ | y
  all_goals first | omega | (simp at h ⊢)

/-- Auxiliary lemma `jump_choose_eq_four_iff` for small-cardinality classification. -/
theorem jump_choose_eq_four_iff (x y : ℕ) :
    (x + y + 1).choose (x + 1) = 4 ↔ (x = 0 ∧ y = 3) ∨ (x = 2 ∧ y = 1) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide⟩
  have ⟨_, hge⟩ := jump_choose_ge_of_ne_one (x := x) (y := y) (by omega)
  rcases x with _ | _ | _ | x <;> rcases y with _ | _ | _ | _ | y
  all_goals first | omega | exact absurd h (by decide)

private theorem prod_eq_one_iff_of_pos {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ i ∈ s, 1 ≤ f i) :
    ∏ i ∈ s, f i = 1 ↔ ∀ i ∈ s, f i = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.forall_mem_insert]
    have ha1 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 1 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := Finset.one_le_prod hfs; rw [← ih hfs]
    exact ⟨fun hp ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, mul_one]⟩

private theorem prod_eq_prime_of_pos {p : ℕ} (hp : Nat.Prime p) {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ i ∈ s, 1 ≤ f i) (hprod : ∏ i ∈ s, f i = p) :
    ∃ j ∈ s, f j = p ∧ ∀ i ∈ s, i ≠ j → f i = 1 := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at hprod; subst hprod; exact absurd hp (by decide)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hprod
    have hfs : ∀ i ∈ s, 1 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rcases hp.eq_one_or_self_of_dvd _ ⟨_, hprod.symm⟩ with ha_eq | ha_eq
    · rcases ih hfs (by rw [ha_eq, one_mul] at hprod; exact hprod) with ⟨j, hjs, hjp, hrest⟩
      exact ⟨j, Finset.mem_insert_of_mem hjs, hjp,
        fun i hi hne ↦ (Finset.mem_insert.mp hi).elim (· ▸ ha_eq) (hrest i · hne)⟩
    · have hs_eq := (prod_eq_one_iff_of_pos hfs).mp (Nat.eq_of_mul_eq_mul_left hp.pos
        (by rw [ha_eq] at hprod; exact hprod.trans (mul_one p).symm))
      exact ⟨a, Finset.mem_insert_self a s, ha_eq,
        fun i hi hne ↦ (Finset.mem_insert.mp hi).elim (absurd · hne) (hs_eq i)⟩

/-- Auxiliary lemma `prod_eq_four_of_pos` for small-cardinality classification. -/
theorem prod_eq_four_of_pos {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ i ∈ s, 1 ≤ f i) (hprod : ∏ i ∈ s, f i = 4) :
    (∃ j ∈ s, f j = 4 ∧ ∀ i ∈ s, i ≠ j → f i = 1) ∨
    (∃ j₁ ∈ s, ∃ j₂ ∈ s, j₁ < j₂ ∧ f j₁ = 2 ∧ f j₂ = 2 ∧ ∀ i ∈ s, i ≠ j₁ → i ≠ j₂ → f i = 1) := by
  induction s using Finset.induction_on with
  | empty => simp at hprod
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hprod; have ha1 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 1 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := Finset.one_le_prod hfs
    have ha_cases : f a = 1 ∨ f a = 2 ∨ f a = 4 := by
      have : f a ≤ 4 := by nlinarith
      by_cases h3 : f a = 3 <;> [rw [h3] at hprod; skip] <;> omega
    rcases ha_cases with ha1' | ha2 | ha4
    · rcases ih hfs (by rw [ha1', one_mul] at hprod; exact hprod) with
        ⟨j, hjs, hj4, hrest⟩ | ⟨j₁, hj₁, j₂, hj₂, hlt, h2₁, h2₂, hrest⟩
      · exact Or.inl ⟨j, Finset.mem_insert_of_mem hjs, hj4,
          fun i hi hne ↦ (Finset.mem_insert.mp hi).elim (· ▸ ha1') (hrest i · hne)⟩
      · exact Or.inr ⟨j₁, Finset.mem_insert_of_mem hj₁, j₂, Finset.mem_insert_of_mem hj₂, hlt,
          h2₁, h2₂, fun i hi h1 h2 ↦ (Finset.mem_insert.mp hi).elim (· ▸ ha1') (hrest i · h1 h2)⟩
    · rcases prod_eq_prime_of_pos Nat.prime_two hfs (by nlinarith : ∏ i ∈ s, f i = 2) with
        ⟨j, hjs, hj2, hrest⟩
      rcases lt_or_gt_of_ne (fun h : a = j ↦ ha (h ▸ hjs)) with hlt | hgt
      · exact Or.inr ⟨a, Finset.mem_insert_self a s, j, Finset.mem_insert_of_mem hjs, hlt, ha2,
          hj2, fun i hi h1 h2 ↦ (Finset.mem_insert.mp hi).elim (absurd · h1) (hrest i · h2)⟩
      · exact Or.inr ⟨j, Finset.mem_insert_of_mem hjs, a, Finset.mem_insert_self a s, hgt, hj2,
          ha2, fun i hi h1 h2 ↦ (Finset.mem_insert.mp hi).elim (absurd · h2) (hrest i · h1)⟩
    · have hs_eq := (prod_eq_one_iff_of_pos hfs).mp (by nlinarith : ∏ i ∈ s, f i = 1)
      exact Or.inl ⟨a, Finset.mem_insert_self a s, ha4,
        fun i hi hne ↦ (Finset.mem_insert.mp hi).elim (absurd · hne) (hs_eq i)⟩

/-! ### Jump-sequence uniqueness and Finset size helpers -/

private theorem getD_diagFromBlocks_of_le (q : ℕ) (s : ℕ → ℕ) {i : ℕ} (hi1 : 1 ≤ i)
    (hiq : i ≤ q) : (diagFromBlocks q s).getD (i - 1) 0 = i := by
  rw [diagFromBlocks_def, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp; omega), List.getElem?_range' (by omega)]; simp; omega

/-- Auxiliary lemma `diagJump_last_pos` for small-cardinality classification. -/
theorem diagJump_last_pos {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hq : 1 ≤ seqPeak d) : 1 ≤ diagJump d d.length := by
  have hqL : seqPeak d ≤ d.length := by
    rw [eq_diagFromBlocks_of_mem_diagSeqSet hd, seqPeak_diagFromBlocks, length_diagFromBlocks]
    omega
  rw [diagJump_def, List.getD_eq_default _ _ le_rfl, Nat.sub_zero]
  rcases mem_diagSeqSet.mp hd with ⟨α, rfl⟩
  exact pos_of_mem_diagList (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)

private theorem le_foldr_max_zero_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    exacts [Nat.le_max_left x _, (ih hx).trans (Nat.le_max_right a _)]

/-- Auxiliary lemma `getD_antitone_of_mem_diagSeqSet` for small-cardinality classification. -/
theorem getD_antitone_of_mem_diagSeqSet {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    {i : ℕ} (hqi : seqPeak d ≤ i) : d.getD i 0 ≤ d.getD (i - 1) 0 := by
  rcases mem_diagSeqSet.mp hd with ⟨α, rfl⟩; rw [seqPeak_diagList] at hqi
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · simp
  · have hgi := getD_diagList α hi1
    have hgi1 : (diagList α).getD i 0 = diagSeq α (i + 1) := by
      simpa using getD_diagList α (k := i + 1) (by omega)
    rw [hgi, hgi1]; rcases lt_or_eq_of_le (diagSeq_le_self α i) with hlt | heq
    · exact diagSeq_succ_le_of_lt α hi1 hlt
    · by_contra hgt
      have hsucc : diagSeq α (i + 1) = i + 1 := by have := diagSeq_succ_le_add_one α i; omega
      have hlt_len : i + 1 ≤ diagLength α :=
        (diagSeq_pos_iff_le_diagLength α (by omega)).mp (by omega)
      have hle : i + 1 ≤ diagPeak α := by
        rw [diagPeak_def, diagList_def]
        exact le_foldr_max_zero_of_mem (List.mem_map.mpr ⟨i, List.mem_range.mpr hlt_len, hsucc⟩)
      exact absurd (hle.trans hqi) (Nat.not_succ_le_self i)

/-- Auxiliary lemma `getD_antitone_of_le_of_mem_diagSeqSet` for small-cardinality classification. -/
theorem getD_antitone_of_le_of_mem_diagSeqSet {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    {a b : ℕ} (hqa : seqPeak d ≤ a) (hab : a ≤ b) : d.getD b 0 ≤ d.getD a 0 := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (getD_antitone_of_mem_diagSeqSet hd (i := b + 1) (by omega)).trans ih

/-- Auxiliary lemma `eq_diagFromBlocks_of_diagJump` for small-cardinality classification. -/
theorem eq_diagFromBlocks_of_diagJump {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hq : 1 ≤ seqPeak d) (s' : ℕ → ℕ)
    (hlen : (diagFromBlocks (seqPeak d) s').length = d.length)
    (hjumps : ∀ i, seqPeak d + 1 ≤ i → i ≤ d.length →
      diagJump d i = diagJump (diagFromBlocks (seqPeak d) s') i) :
    d = diagFromBlocks (seqPeak d) s' := by
  let q := seqPeak d; have hq_eq : seqPeak d = q := rfl
  have hqL : q ≤ d.length := by
    have h := congrArg List.length (eq_diagFromBlocks_of_mem_diagSeqSet hd)
    rw [length_diagFromBlocks] at h; dsimp only [q]; omega
  have hd' := diagFromBlocks_mem_diagSeqSet q s'
  have htail_eq : ∀ m, m ≤ d.length - q →
      d.getD (d.length - m) 0 = (diagFromBlocks q s').getD (d.length - m) 0 := by
    intro m; induction m with
    | zero =>
      intro _; rw [Nat.sub_zero, List.getD_eq_default _ _ le_rfl,
        List.getD_eq_default _ _ (by dsimp only [q] at hlen ⊢; omega)]
    | succ m ih =>
      intro hm; have hm1 := ih (by omega); set i := d.length - m
      rw [show d.length - (m + 1) = i - 1 by omega]
      have h1 := getD_antitone_of_mem_diagSeqSet hd (i := i) (by omega)
      have h2 := getD_antitone_of_mem_diagSeqSet hd' (i := i)
        (by rw [seqPeak_diagFromBlocks]; omega)
      have hj := hjumps i (by omega) (by omega); rw [diagJump_def, diagJump_def, hq_eq] at hj; omega
  apply List.ext_getElem hlen.symm; intro j hj1 hj2
  rw [← List.getD_eq_getElem _ 0 hj1, ← List.getD_eq_getElem _ 0 hj2]
  rcases lt_or_ge j q with hlt | hge
  · have h1 := getD_diagFromBlocks_of_le q (seqTailMult d) (i := j + 1) (by omega) (by omega)
    have h2 := getD_diagFromBlocks_of_le q s' (i := j + 1) (by omega) (by omega)
    rw [← eq_diagFromBlocks_of_mem_diagSeqSet hd] at h1
    simpa [Nat.add_sub_cancel] using h1.trans h2.symm
  · simpa [show d.length - (d.length - j) = j by omega] using
      htail_eq (d.length - j) (Nat.sub_le_sub_left hge d.length)

private theorem diagClass_eq_singleton_of_card_eq_one {n : ℕ} {d : List ℕ}
    {α₁ : n.Partition} (h1 : α₁ ∈ diagClass n d) (hcard : #(diagClass n d) = 1) :
    diagClass n d = {α₁} :=
  (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h1) (by simp [hcard])).symm

private theorem hasTwoSortedParts_of_mem {n : ℕ} {d l₁ l₂ : List ℕ} {α₁ α₂ : n.Partition}
    (h1 : α₁ ∈ diagClass n d) (h2 : α₂ ∈ diagClass n d) (hne : α₁ ≠ α₂)
    (hs1 : α₁.parts.sort (· ≥ ·) = l₁) (hs2 : α₂.parts.sort (· ≥ ·) = l₂)
    (hcard : #(diagClass n d) = 2) : HasTwoSortedParts n d l₁ l₂ :=
  ⟨α₁, α₂, hne, hs1, hs2, (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2))
    (by rw [Finset.card_pair hne]; omega)).symm⟩

private theorem hasThreeSortedParts_of_mem {n : ℕ} {d l₁ l₂ l₃ : List ℕ}
    {α₁ α₂ α₃ : n.Partition} (h1 : α₁ ∈ diagClass n d) (h2 : α₂ ∈ diagClass n d)
    (h3 : α₃ ∈ diagClass n d) (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    (hs1 : α₁.parts.sort (· ≥ ·) = l₁) (hs2 : α₂.parts.sort (· ≥ ·) = l₂)
    (hs3 : α₃.parts.sort (· ≥ ·) = l₃) (hcard : #(diagClass n d) = 3) :
    HasThreeSortedParts n d l₁ l₂ l₃ :=
  ⟨α₁, α₂, α₃, h12, h13, h23, hs1, hs2, hs3, (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset h1 (Finset.insert_subset h2 (Finset.singleton_subset_iff.mpr h3)))
    (by rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]; omega)).symm⟩

/-- Auxiliary lemma `hasFourSortedParts_of_mem` for small-cardinality classification. -/
theorem hasFourSortedParts_of_mem {n : ℕ} {d l₁ l₂ l₃ l₄ : List ℕ}
    {α₁ α₂ α₃ α₄ : n.Partition} (h1 : α₁ ∈ diagClass n d) (h2 : α₂ ∈ diagClass n d)
    (h3 : α₃ ∈ diagClass n d) (h4 : α₄ ∈ diagClass n d) (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃)
    (h14 : α₁ ≠ α₄) (h23 : α₂ ≠ α₃) (h24 : α₂ ≠ α₄) (h34 : α₃ ≠ α₄)
    (hs1 : α₁.parts.sort (· ≥ ·) = l₁) (hs2 : α₂.parts.sort (· ≥ ·) = l₂)
    (hs3 : α₃.parts.sort (· ≥ ·) = l₃) (hs4 : α₄.parts.sort (· ≥ ·) = l₄)
    (hcard : #(diagClass n d) = 4) : HasFourSortedParts n d l₁ l₂ l₃ l₄ :=
  ⟨α₁, α₂, α₃, α₄, h12, h13, h14, h23, h24, h34, hs1, hs2, hs3, hs4, (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset h1 (Finset.insert_subset h2
      (Finset.insert_subset h3 (Finset.singleton_subset_iff.mpr h4))))
    (by rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]; omega)).symm⟩

/-- Auxiliary lemma `upperPartitionOfDiag_eq_upperPartitionFromBlocks` for classification. -/
theorem upperPartitionOfDiag_eq_upperPartitionFromBlocks {n q : ℕ} {d : List ℕ}
    (hd : d ∈ diagSeqSet n) (s : ℕ → ℕ) (hd_eq : d = diagFromBlocks q s)
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n) :
    upperPartitionOfDiag d hd = upperPartitionFromBlocks q s hn := by
  have hpeak : seqPeak d = q := by rw [hd_eq, seqPeak_diagFromBlocks]
  apply partAt_ext; intro i hi1; rw [upperPartitionOfDiag_def]; rcases le_or_gt i q with hiq | hgt
  · rw [partAt_upperPartitionFromBlocks _ _ _ hi1 (hpeak.symm ▸ hiq),
      partAt_upperPartitionFromBlocks q s hn hi1 hiq]
    have hsum : ∑ k ∈ Finset.Icc i (seqPeak d), seqTailMult d k = ∑ k ∈ Finset.Icc i q, s k := by
      rw [hpeak]; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [hd_eq, seqTailMult_diagFromBlocks s (by omega) hk.2]
    rw [show seqPeak d - i + 1 = q - i + 1 by rw [hpeak], hsum]
  · rw [partAt_upperPartitionFromBlocks_of_gt _ _ _ (hpeak.symm ▸ hgt),
      partAt_upperPartitionFromBlocks_of_gt q s hn hgt]

/-- Auxiliary lemma `lowerPartitionOfDiag_eq_lowerPartition` for classification. -/
theorem lowerPartitionOfDiag_eq_lowerPartition {n : ℕ} {d : List ℕ}
    (hd : d ∈ diagSeqSet n) :
    lowerPartitionOfDiag d hd = lowerPartition (upperPartitionOfDiag d hd) := by
  rw [lowerPartitionOfDiag_def, lowerPartition_def,
    ← eq_upperPartition_iff_mem_distincts.mp (upperPartitionOfDiag_mem_distincts hd)]

/-! ### Explicit block-sequence evaluations -/

private def seqTailList (q : ℕ) (s : ℕ → ℕ) : List ℕ :=
  (List.range q).reverse.flatMap fun j ↦ List.replicate (s (j + 1)) (j + 1)

private theorem seqTailList_succ (q : ℕ) (s : ℕ → ℕ) :
    seqTailList (q + 1) s = List.replicate (s (q + 1)) (q + 1) ++ seqTailList q s := by
  simp [seqTailList, List.range_succ]

private theorem seqTailList_eq_nil_of_zero (q : ℕ) {s : ℕ → ℕ}
    (h : ∀ r, 1 ≤ r → r ≤ q → s r = 0) : seqTailList q s = [] := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [seqTailList_succ, h (q + 1) (by omega) le_rfl, List.replicate_zero, List.nil_append]
    exact ih fun r hr1 hrq ↦ h r hr1 (by omega)

/-- Auxiliary lemma `diagFromBlocks_single_block` for small-cardinality classification. -/
theorem diagFromBlocks_single_block (q r k : ℕ) (hr1 : 1 ≤ r) (hrq : r ≤ q) :
    diagFromBlocks q (fun i ↦ if i = r then k else 0) = List.range' 1 q ++ List.replicate k r := by
  rw [diagFromBlocks_def]; congr 1
  change seqTailList q (fun i ↦ if i = r then k else 0) = List.replicate k r
  induction q, hrq using Nat.le_induction with
  | base =>
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [seqTailList_succ, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      seqTailList_eq_nil_of_zero r' (fun x _ hxr ↦ ite_eq_right_iff.mpr (fun h ↦ by omega)),
      List.append_nil]
  | succ q hrq ih =>
    rw [seqTailList_succ, ite_eq_right_iff.mpr (fun h ↦ by omega), List.replicate_zero,
      List.nil_append, ih]

/-- Auxiliary lemma `diagFromBlocks_two_one` for small-cardinality classification. -/
theorem diagFromBlocks_two_one (q k l : ℕ) (hq : 2 ≤ q) :
    diagFromBlocks q (fun i ↦ if i = 2 then k else if i = 1 then l else 0) =
      List.range' 1 q ++ List.replicate k 2 ++ List.replicate l 1 := by
  rw [diagFromBlocks_def, List.append_assoc]; congr 1
  change seqTailList q (fun i ↦ if i = 2 then k else if i = 1 then l else 0) =
    List.replicate k 2 ++ List.replicate l 1
  induction q, hq using Nat.le_induction with
  | base => rw [seqTailList_succ, seqTailList_succ]; unfold seqTailList; simp
  | succ q hq ih =>
    rw [seqTailList_succ, ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_right_iff.mpr (fun h ↦ by omega), List.replicate_zero, List.nil_append, ih]

/-- Auxiliary lemma `sum_Icc_succ_left_local` for small-cardinality classification. -/
theorem sum_Icc_succ_left_local {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc a b, f k = f a + ∑ k ∈ Finset.Icc (a + 1) b, f k := by
  have hIcc : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]

/-- Auxiliary lemma `sum_Icc_single_block` for small-cardinality classification. -/
theorem sum_Icc_single_block (q r k : ℕ) (hr1 : 1 ≤ r) (hrq : r ≤ q) :
    ∑ i ∈ Finset.Icc 1 q, i * (if i = r then k else 0) = r * k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨hr1, hrq⟩),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1], add_zero]

/-- Auxiliary lemma `sum_Icc_two_one` for small-cardinality classification. -/
theorem sum_Icc_two_one (q k l : ℕ) (hq : 2 ≤ q) :
    ∑ i ∈ Finset.Icc 1 q, i * (if i = 2 then k else if i = 1 then l else 0) = 2 * k + l := by
  rw [sum_Icc_succ_left_local (by omega : 1 ≤ q), sum_Icc_succ_left_local (by omega : 2 ≤ q),
    Finset.sum_eq_zero fun i hi ↦ by rw [Finset.mem_Icc] at hi; simp [show i ≠ 2 by omega,
      show i ≠ 1 by omega]]; simp; omega

/-- Auxiliary lemma `getD_replicate_nat` for small-cardinality classification. -/
theorem getD_replicate_nat (c v j : ℕ) :
    (List.replicate c v).getD j 0 = if j < c then v else 0 := by
  induction c generalizing j with
  | zero => simp
  | succ c ih =>
    cases j with
    | zero => simp
    | succ j => rw [List.replicate_succ, List.getD_cons_succ, ih j]; split_ifs <;> omega

/-- Auxiliary lemma `getD_append_nat` for small-cardinality classification. -/
theorem getD_append_nat (l₁ l₂ : List ℕ) (j : ℕ) :
    (l₁ ++ l₂).getD j 0 = if j < l₁.length then l₁.getD j 0 else l₂.getD (j - l₁.length) 0 := by
  split_ifs with hj
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      List.getD_eq_getElem?_getD]

private theorem getD_range'_one_nat (q j : ℕ) :
    (List.range' 1 q).getD j 0 = if j < q then j + 1 else 0 := by
  rcases lt_or_ge j q with hj | hj
  · rw [List.getD_eq_getElem?_getD, List.getElem?_range' hj,
      ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]; simp; omega
  · rw [List.getD_eq_default _ _ (by simp; omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]

private theorem getD_range'_one_append_replicate (q k v j : ℕ) :
    (List.range' 1 q ++ List.replicate k v).getD j 0 =
      if j < q then j + 1 else if j < q + k then v else 0 := by
  rw [getD_append_nat, List.length_range', getD_range'_one_nat, getD_replicate_nat]
  split_ifs <;> omega

/-- Auxiliary lemma `diagJump_single_block` for small-cardinality classification. -/
theorem diagJump_single_block (q r k i : ℕ) (hr1 : 1 ≤ r) (hrq : r ≤ q) (hqi : q ≤ i) :
    diagJump (diagFromBlocks q (fun j ↦ if j = r then k else 0)) i =
      if k = 0 then (if i = q then q else 0)
      else if i = q then q - r else if i = q + k then r else 0 := by
  rw [diagJump_def, diagFromBlocks_single_block q r k hr1 hrq,
    getD_range'_one_append_replicate, getD_range'_one_append_replicate]; split_ifs <;> omega

/-- Auxiliary lemma `diagJump_two_one` for small-cardinality classification. -/
theorem diagJump_two_one (q k l i : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hqi : q ≤ i) :
    diagJump (diagFromBlocks q (fun j ↦ if j = 2 then k else if j = 1 then l else 0)) i =
      if i = q then q - 2 else if i = q + k then 1 else if i = q + k + l then 1 else 0 := by
  rw [diagJump_def, diagFromBlocks_two_one q k l hq]
  have getD_fn : ∀ j, (List.range' 1 q ++ List.replicate k 2 ++ List.replicate l 1).getD j 0 =
      if j < q then j + 1 else if j < q + k then 2 else if j < q + k + l then 1 else 0 := by
    intro j; rw [getD_append_nat, List.length_append, List.length_range', List.length_replicate,
      getD_range'_one_append_replicate, getD_replicate_nat]; split_ifs <;> omega
  rw [getD_fn (i - 1), getD_fn i]; split_ifs <;> omega

/-! ### Shared jump-product and block-parameter helpers -/

private theorem card_diagClass_single_jump {n q k r : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hpeak : seqPeak d = q) (hk : 1 ≤ k) (hlen : d.length = q + k)
    (hmid : ∀ i, q + 1 ≤ i → i < q + k → diagJump d i = 0)
    (hprev : diagJump d (q + k - 1) = 0) (hlast : diagJump d (q + k) = r) :
    #(diagClass n d) = r + 1 := by
  rw [card_diagClass hd, hpeak, hlen,
    show Finset.Ico q (q + k) = insert (q + k - 1) (Finset.Ico q (q + k - 1)) by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
    Finset.prod_insert (by simp),
    Finset.prod_eq_one fun i hi ↦ by simp at hi; rw [hmid (i + 1) (by omega) (by omega)]; simp,
    mul_one, hprev, Nat.sub_add_cancel (by omega : 1 ≤ q + k), hlast]; simp

/-- Auxiliary lemma `card_diagClass_single_jump_of_blocks` for classification. -/
theorem card_diagClass_single_jump_of_blocks {n q r k : ℕ} (hr1 : 1 ≤ r) (hrq : r ≤ q)
    (hk : 1 ≤ k) (hqk : q = r ∨ 2 ≤ k)
    {d : List ℕ} (hd_eq : d = diagFromBlocks q (fun i ↦ if i = r then k else 0))
    (hd : d ∈ diagSeqSet n) : #(diagClass n d) = r + 1 :=
  card_diagClass_single_jump (r := r) hd (by rw [hd_eq, seqPeak_diagFromBlocks]) hk
    (by rw [hd_eq, diagFromBlocks_single_block q r k hr1 hrq]; simp)
    (fun i _ _ ↦ by
      rw [hd_eq, diagJump_single_block q r k i hr1 hrq (by omega)]; split_ifs <;> omega)
    (by
      rw [hd_eq, diagJump_single_block q r k (q + k - 1) hr1 hrq (by omega)]
      rcases hqk with rfl | hk2 <;> split_ifs <;> omega)
    (by rw [hd_eq, diagJump_single_block q r k (q + k) hr1 hrq (by omega)]; split_ifs <;> omega)

/-- Auxiliary lemma `card_diagClass_peak_step` for small-cardinality classification. -/
theorem card_diagClass_peak_step {n q : ℕ} (hq : 1 ≤ q) {d : List ℕ}
    (hd_eq : d = diagFromBlocks q (fun i ↦ if i = 1 then 1 else 0))
    (hd : d ∈ diagSeqSet n) : #(diagClass n d) = q + 1 := by
  rw [card_diagClass hd, hd_eq, seqPeak_diagFromBlocks,
    show (diagFromBlocks q (fun i ↦ if i = 1 then 1 else 0)).length = q + 1 by
      rw [diagFromBlocks_single_block q 1 1 le_rfl hq]; simp,
    show Finset.Ico q (q + 1) = {q} by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega,
    Finset.prod_singleton, diagJump_single_block q 1 1 q le_rfl hq le_rfl,
    diagJump_single_block q 1 1 (q + 1) le_rfl hq (by omega)]; simp; omega

/-- Auxiliary lemma `eq_triangular_add_sum_of_eq_diagFromBlocks` for classification. -/
theorem eq_triangular_add_sum_of_eq_diagFromBlocks {n q : ℕ} {d : List ℕ}
    (hd : d ∈ diagSeqSet n) (hq : 1 ≤ q) (hq_def : seqPeak d = q)
    (s' : ℕ → ℕ) (hd_eq : d = diagFromBlocks q s') :
    n = q * (q + 1) / 2 + ∑ i ∈ Finset.Icc 1 q, i * s' i := by
  have hsum := seqPeak_triangular_add_sum_eq_of_mem_diagSeqSet hd
  have hs_eq := (diagFromBlocks_eq_iff (by omega : 0 < seqPeak d) (by omega : 0 < seqPeak d)).mp
    ((eq_diagFromBlocks_of_mem_diagSeqSet hd).symm.trans (hq_def ▸ hd_eq))
  have hsum_s : ∑ i ∈ Finset.Icc 1 q, i * seqTailMult d i =
      ∑ i ∈ Finset.Icc 1 q, i * s' i :=
    Finset.sum_congr rfl fun i hi ↦ congrArg (i * ·) (hs_eq.2 i (hq_def ▸ hi))
  rw [hq_def, hsum_s] at hsum; exact hsum.symm

private theorem eq_diagFromBlocks_peak_step {n q : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hq : 1 ≤ q) (hq_def : seqPeak d = q) (hlen : d.length = q + 1)
    (hb2 : diagJump d (q + 1) = 1) :
    d = diagFromBlocks q (fun i ↦ if i = 1 then 1 else 0) := by
  let s' : ℕ → ℕ := fun i ↦ if i = 1 then 1 else 0
  have h := eq_diagFromBlocks_of_diagJump hd (by omega) s'
    (by rw [hq_def, diagFromBlocks_single_block q 1 1 le_rfl hq]; simp; omega) fun i hqi hiL ↦ by
      rw [hq_def] at hqi ⊢; rw [show i = q + 1 by omega, hb2,
        diagJump_single_block q 1 1 (q + 1) le_rfl hq (by omega)]; simp
  rwa [hq_def] at h

/-- Auxiliary lemma `eq_diagFromBlocks_of_single_jump` for classification. -/
theorem eq_diagFromBlocks_of_single_jump {n q r k : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hq_def : seqPeak d = q) (hr1 : 1 ≤ r) (hrq : r ≤ q) (hk : 1 ≤ k) (hqk : q = r ∨ 2 ≤ k)
    (hlen : d.length = q + k)
    (hrest : ∀ i ∈ Finset.Ico q d.length, i ≠ d.length - 1 →
      (diagJump d i + diagJump d (i + 1) + 1).choose (diagJump d i + 1) = 1)
    (hb1 : diagJump d (d.length - 1) = 0) (hb2 : diagJump d d.length = r) :
    n = q * (q + 1) / 2 + r * k ∧ d = diagFromBlocks q (fun i ↦ if i = r then k else 0) := by
  let s' : ℕ → ℕ := fun i ↦ if i = r then k else 0
  have hlen' : (diagFromBlocks q s').length = d.length := by
    rw [diagFromBlocks_single_block q r k hr1 hrq]; simp; omega
  have hjumps : ∀ i, q + 1 ≤ i → i ≤ d.length →
      diagJump d i = diagJump (diagFromBlocks q s') i := by
    intro i hqi hiL; rw [diagJump_single_block q r k i hr1 hrq (by omega), hlen] at *
    rcases eq_or_lt_of_le hiL with rfl | hilt
    · rw [hb2]; split_ifs <;> omega
    · rcases eq_or_lt_of_le (show i ≤ q + k - 1 by omega) with rfl | hilt2
      · rw [hb1]; rcases hqk with rfl | hk2 <;> split_ifs <;> omega
      · have hb0 := (jump_choose_eq_one_iff _ _).mp (hrest (i - 1)
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by omega))
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hb0; rw [hb0]; split_ifs <;> omega
  have hd_eq : d = diagFromBlocks q s' :=
    hq_def ▸ eq_diagFromBlocks_of_diagJump hd (by omega) s' (hq_def ▸ hlen') (hq_def ▸ hjumps)
  have hn_eq := eq_triangular_add_sum_of_eq_diagFromBlocks hd (by omega) hq_def s' hd_eq
  rw [sum_Icc_single_block q r k hr1 hrq] at hn_eq; exact ⟨hn_eq, hd_eq⟩

/-- Auxiliary lemma `card_diagClass_two_jumps` for small-cardinality classification. -/
theorem card_diagClass_two_jumps {n q k l : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hpeak : seqPeak d = q) (hk : 1 ≤ k) (hl : 2 ≤ l) (hlen : d.length = q + k + l)
    (hmid1 : ∀ i, q + 1 ≤ i → i < q + k → diagJump d i = 0)
    (hprev1 : diagJump d (q + k - 1) = 0) (hj1 : diagJump d (q + k) = 1)
    (hmid2 : ∀ i, q + k + 1 ≤ i → i < q + k + l → diagJump d i = 0)
    (hj2 : diagJump d (q + k + l) = 1) : #(diagClass n d) = 4 := by
  rw [card_diagClass hd, hpeak, hlen,
    show Finset.Ico q (q + k + l) = insert (q + k + l - 1) (Finset.Ico q (q + k + l - 1)) by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
    Finset.prod_insert (by simp),
    show Finset.Ico q (q + k + l - 1) =
        insert (q + k - 1) (Finset.Ico q (q + k - 1) ∪ Finset.Ico (q + k) (q + k + l - 1)) by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_union]; omega,
    Finset.prod_insert (by simp; omega),
    Finset.prod_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by simp at hx1 hx2; omega),
    Finset.prod_eq_one fun i hi ↦ by simp at hi; rw [hmid1 (i + 1) (by omega) (by omega)]; simp,
    Finset.prod_eq_one fun i hi ↦ by simp at hi; rw [hmid2 (i + 1) (by omega) (by omega)]; simp,
    mul_one, mul_one, hmid2 (q + k + l - 1) (by omega) (by omega), hprev1,
    Nat.sub_add_cancel (by omega : 1 ≤ q + k + l), Nat.sub_add_cancel (by omega : 1 ≤ q + k),
    hj1, hj2]; decide

/-- Auxiliary lemma `eq_diagFromBlocks_of_two_jumps` for small-cardinality classification. -/
theorem eq_diagFromBlocks_of_two_jumps {n q k l : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hq_def : seqPeak d = q) (hq2 : 2 ≤ q) (hk1 : 1 ≤ k) (hl2 : 2 ≤ l)
    (hlen : d.length = q + k + l)
    (hrest : ∀ i ∈ Finset.Ico q d.length, i ≠ q + k - 1 → i ≠ d.length - 1 →
      (diagJump d i + diagJump d (i + 1) + 1).choose (diagJump d i + 1) = 1)
    (ha1 : diagJump d (q + k - 1) = 0) (ha2 : diagJump d (q + k) = 1)
    (hb1 : diagJump d (d.length - 1) = 0) (hb2 : diagJump d d.length = 1) :
    n = q * (q + 1) / 2 + 2 * k + l ∧
      d = diagFromBlocks q (fun i ↦ if i = 2 then k else if i = 1 then l else 0) := by
  let s' : ℕ → ℕ := fun i ↦ if i = 2 then k else if i = 1 then l else 0
  have hlen' : (diagFromBlocks q s').length = d.length := by
    rw [diagFromBlocks_two_one q k l hq2]; simp; omega
  have hjumps : ∀ i, q + 1 ≤ i → i ≤ d.length →
      diagJump d i = diagJump (diagFromBlocks q s') i := by
    intro i hqi hiL
    rw [diagJump_two_one q k l i hq2 hk1 (by omega) (by omega)]
    rw [hlen] at *
    rcases eq_or_lt_of_le hiL with rfl | hilt
    · rw [hb2]; split_ifs <;> omega
    · by_cases h1 : i = q + k + l - 1
      · rw [h1, hb1]; split_ifs <;> omega
      · by_cases h2 : i = q + k - 1
        · rw [h2, ha1]; split_ifs <;> omega
        · by_cases h3 : i = q + k
          · rw [h3, ha2]; split_ifs <;> omega
          · have hb0 := (jump_choose_eq_one_iff _ _).mp (hrest (i - 1)
              (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by omega) (by omega))
            rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hb0; rw [hb0]; split_ifs <;> omega
  have hd_eq : d = diagFromBlocks q s' := by
    rw [← hq_def] at hlen' hjumps ⊢
    exact eq_diagFromBlocks_of_diagJump hd (by omega) s' hlen' hjumps
  have hn_eq := eq_triangular_add_sum_of_eq_diagFromBlocks hd (by omega) hq_def s' hd_eq
  rw [sum_Icc_two_one q k l hq2] at hn_eq; exact ⟨by omega, hd_eq⟩

/-- Auxiliary lemma `seqPeak_pos_of_mem_Ico` for small-cardinality classification. -/
theorem seqPeak_pos_of_mem_Ico {n q j : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hq_def : seqPeak d = q) (hj : j ∈ Finset.Ico q d.length) : 1 ≤ q := by
  rw [Finset.mem_Ico] at hj; rcases Nat.eq_zero_or_pos q with rfl | hq1
  · have hn0 : n = 0 := by
      have := seqPeak_triangular_add_sum_eq_of_mem_diagSeqSet hd
      rw [hq_def] at this; simp at this; omega
    rcases mem_diagSeqSet.mp hd with ⟨α, rfl⟩; rw [diagList_eq_nil_iff.mpr hn0] at hj; simp at hj
  · exact hq1

/-- Auxiliary lemma `getD_peak_eq_peak` for small-cardinality classification. -/
theorem getD_peak_eq_peak {n q : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hq : 1 ≤ q) (hq_def : seqPeak d = q) : d.getD (q - 1) 0 = q := by
  have h1 := getD_diagFromBlocks_of_le (seqPeak d) (seqTailMult d) (i := seqPeak d)
    (by omega) le_rfl
  rwa [← eq_diagFromBlocks_of_mem_diagSeqSet hd, hq_def] at h1

/-- Auxiliary lemma `last_jump_eq_of_others_one` for small-cardinality classification. -/
theorem last_jump_eq_of_others_one {n q j : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hq_def : seqPeak d = q) (hj : j ∈ Finset.Ico q d.length)
    (hrest : ∀ i ∈ Finset.Ico q d.length, i ≠ j →
      (diagJump d i + diagJump d (i + 1) + 1).choose (diagJump d i + 1) = 1) :
    j = d.length - 1 := by
  have hq_pos : 1 ≤ q := seqPeak_pos_of_mem_Ico hd hq_def hj
  rw [Finset.mem_Ico] at hj; by_contra hne
  have hb0 := (jump_choose_eq_one_iff _ _).mp (hrest (d.length - 1)
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d.length)] at hb0
  have hpos := diagJump_last_pos hd (by omega); omega

/-- Auxiliary lemma `peak_eq_or_two_le_of_last_jump` for small-cardinality classification. -/
theorem peak_eq_or_two_le_of_last_jump {n q r : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hq : 1 ≤ q) (hq_def : seqPeak d = q) (hqL : q < d.length)
    (hb1 : diagJump d (d.length - 1) = 0) (hb2 : diagJump d d.length = r) :
    q = r ∨ 2 ≤ d.length - q := by
  by_contra hnot; push Not at hnot; have hq_eq : d.length - 1 = q := by omega
  have h0 : diagJump d q = 0 := hq_eq ▸ hb1
  have hd_q := getD_peak_eq_peak hd hq hq_def
  have hle_q := getD_antitone_of_mem_diagSeqSet hd (i := q)
  rw [hq_def, hd_q] at hle_q
  rw [diagJump_def, List.getD_eq_default _ _ le_rfl, Nat.sub_zero] at hb2
  rw [diagJump_def] at h0; rw [hq_eq] at hb2; omega

/-- Auxiliary lemma `peak_step_boundary_params` for small-cardinality classification. -/
theorem peak_step_boundary_params {n q : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hq : 2 ≤ q) (hq_def : seqPeak d = q) (hqL : q < d.length)
    (hrest : ∀ i ∈ Finset.Ico q d.length, i ≠ d.length - 1 →
      (diagJump d i + diagJump d (i + 1) + 1).choose (diagJump d i + 1) = 1)
    (hb1 : diagJump d (d.length - 1) = q - 1) (hb2 : diagJump d d.length = 1) :
    d.length = q + 1 ∧ d = diagFromBlocks q (fun i ↦ if i = 1 then 1 else 0) ∧
      n = q * (q + 1) / 2 + 1 := by
  have hq_eq : q = d.length - 1 := by
    by_contra hlt
    have hb0 := (jump_choose_eq_one_iff _ _).mp (hrest (d.length - 2)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by omega))
    rw [show d.length - 2 + 1 = d.length - 1 by omega] at hb0; omega
  have hd_eq := eq_diagFromBlocks_peak_step hd (by omega) hq_def (by omega)
    (by rw [show d.length = q + 1 by omega] at hb2; exact hb2)
  have hn_eq : n = q * (q + 1) / 2 + 1 := by
    have h := eq_triangular_add_sum_of_eq_diagFromBlocks hd (by omega) hq_def _ hd_eq
    rw [sum_Icc_single_block q 1 1 le_rfl (by omega), one_mul] at h; omega
  exact ⟨by omega, hd_eq, hn_eq⟩

/-- Auxiliary lemma `flatMap_reverse_range_split` for small-cardinality classification. -/
theorem flatMap_reverse_range_split (r m : ℕ) (s : ℕ → ℕ)
    (h0 : ∀ j, r ≤ j → s (j + 1) = 0) :
    ((List.range (m + r)).reverse.flatMap
      fun j ↦ List.replicate (s (j + 1) + 1) (j + 1)) = (List.range' (r + 1) m).reverse ++
        ((List.range r).reverse.flatMap
          fun j ↦ List.replicate (s (j + 1) + 1) (j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + r = (m + r) + 1 by omega, List.range_succ, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.flatMap_cons, h0 (m + r) (by omega),
      zero_add, List.replicate_one, List.singleton_append, reverse_range'_succ, List.cons_append,
      ih, show r + 1 + m = m + r + 1 by omega]

private theorem reverse_range'_two_append_one (m : ℕ) :
    (List.range' 2 m).reverse ++ [1] = (List.range' 1 (m + 1)).reverse := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [reverse_range'_succ, reverse_range'_succ (a := 1) (m := m + 1), List.cons_append, ih,
      show 2 + m = 1 + (m + 1) by omega]

/-- Auxiliary definition `twoPartList` for small-cardinality classification. -/
def twoPartList (a q c : ℕ) : List ℕ :=
  a :: (List.range' 1 (q - 1)).reverse ++ List.replicate c 1

/-- Auxiliary lemma `twoPartList_pairwise` for small-cardinality classification. -/
theorem twoPartList_pairwise {a q c : ℕ} (ha : q ≤ a) (hq : 1 ≤ q) :
    (twoPartList a q c).Pairwise (· ≥ ·) := by
  dsimp only [twoPartList]; refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_,
    pairwise_ge_append_replicate (pairwise_ge_reverse_range' 1 _) c 1
      (fun y hy ↦ (mem_reverse_range'_iff.mp hy).1)⟩
  rcases List.mem_append.mp hx with hx | hx
  · have := mem_reverse_range'_iff.mp hx; omega
  · have := List.mem_replicate.mp hx; omega

/-- Auxiliary lemma `twoPartList_pos` for small-cardinality classification. -/
theorem twoPartList_pos {a q c : ℕ} (_ha : q ≤ a) (_hq : 1 ≤ q) :
    ∀ x ∈ twoPartList a q c, 0 < x := fun x hx ↦ by simp [twoPartList] at hx; omega

/-- Auxiliary lemma `twoPartList_sum` for small-cardinality classification. -/
theorem twoPartList_sum {a q c : ℕ} (hq : 1 ≤ q) :
    (twoPartList a q c).sum = a + (q - 1) * q / 2 + c := by
  dsimp only [twoPartList]; rw [List.sum_append, List.sum_cons, sum_reverse_range'_one,
    List.sum_replicate, smul_eq_mul, show q - 1 + 1 = q by omega]; omega

private theorem partAt_twoPartPartition {n a q c : ℕ} (hq : 1 ≤ q) (ha : q ≤ a)
    (hsum : (twoPartList a q c).sum = n) {i : ℕ} (hi : 1 ≤ i) :
    partAt (partitionOfSortedList (twoPartList a q c)
      (twoPartList_pairwise ha hq) (twoPartList_pos ha hq) hsum) i =
      if i = 1 then a else if i ≤ q then q + 1 - i else if i ≤ q + c then 1 else 0 := by
  rw [partAt_partitionOfSortedList _ _ _ _ hi]
  rcases i with _ | _ | j
  · omega
  · simp [twoPartList]
  · dsimp only [twoPartList]
    rw [List.cons_append, show j + 1 + 1 - 1 = j + 1 by omega, List.getD_cons_succ,
      getD_append_nat, List.length_reverse, List.length_range', getD_reverse_range',
      getD_replicate_nat]
    split_ifs <;> omega

private theorem diagSeq_twoPartPartition {n a q c : ℕ} (hq : 1 ≤ q) (ha : q ≤ a)
    (hsum : (twoPartList a q c).sum = n) {m : ℕ} (hm1 : 1 ≤ m) :
    diagSeq (partitionOfSortedList (twoPartList a q c)
      (twoPartList_pairwise ha hq) (twoPartList_pos ha hq) hsum) m =
      if m ≤ q then m else (if m ≤ a then 1 else 0) + (if m ≤ q + c then 1 else 0) := by
  let α := partitionOfSortedList (twoPartList a q c)
    (twoPartList_pairwise ha hq) (twoPartList_pos ha hq) hsum
  change diagSeq α m = _; rcases le_or_gt m q with hmq | hqm
  · rw [ite_eq_left_iff.mpr (fun h ↦ by omega)]
    exact (diagSeq_eq_card_of_filter_eq α (Finset.Icc 1 m) (Finset.Subset.refl _) fun i hi1 him ↦ by
      rw [partAt_twoPartPartition hq ha hsum hi1, Finset.mem_Icc]; split_ifs <;> omega).trans
      (by simp [Nat.card_Icc])
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    let S : Finset ℕ := (if m ≤ a then {1} else ∅) ∪ (if m ≤ q + c then {m} else ∅)
    refine (diagSeq_eq_card_of_filter_eq α S (fun x hx ↦ ?_) (fun i hi1 him ↦ ?_)).trans ?_
    · rcases Finset.mem_union.mp hx with hx1 | hx2
      · split_ifs at hx1 with h1 <;>
          simp only [Finset.mem_singleton, Finset.notMem_empty] at hx1
        rw [hx1, Finset.mem_Icc]; omega
      · split_ifs at hx2 with h2 <;>
          simp only [Finset.mem_singleton, Finset.notMem_empty] at hx2
        rw [hx2, Finset.mem_Icc]; omega
    · rw [partAt_twoPartPartition hq ha hsum hi1]
      by_cases h1 : m ≤ a <;> by_cases h2 : m ≤ q + c <;> simp [S, h1, h2] <;>
        split_ifs <;> omega
    · by_cases h1 : m ≤ a <;> by_cases h2 : m ≤ q + c
      · simp only [S, h1, h2, ↓reduceIte]; exact Finset.card_pair (by omega)
      · simp [S, h1, h2]
      · simp [S, h1, h2]
      · simp [S, h1, h2]

/-- Auxiliary lemma `sort_parts_upper_three_step` for small-cardinality classification. -/
theorem sort_parts_upper_three_step {n q : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hq : 3 ≤ q) (s : ℕ → ℕ) (hd_eq : d = diagFromBlocks q s)
    (hn' : q * (q + 1) / 2 + ∑ i ∈ Finset.Icc 1 q, i * s i = n)
    (h0 : ∀ r, 4 ≤ r → r ≤ q → s r = 0) :
    (upperPartitionOfDiag d hd).parts.sort (· ≥ ·) =
      (q + s 1 + s 2 + s 3) :: (q - 1 + s 2 + s 3) :: (q - 2 + s 3) ::
        (List.range' 1 (q - 3)).reverse := by
  rw [upperPartitionOfDiag_eq_upperPartitionFromBlocks hd s hd_eq hn',
    sort_parts_upperPartitionFromBlocks]
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
  rw [show m + 3 - 3 = m by omega, List.range_succ_eq_map, List.map_cons, List.map_map,
    List.range_succ_eq_map, List.map_cons, List.map_map,
    List.range_succ_eq_map, List.map_cons, List.map_map]
  have hs3 : ∑ r ∈ Finset.Icc 3 (m + 3), s r = s 3 := by
    rw [sum_Icc_succ_left_local (by omega : 3 ≤ m + 3),
      Finset.sum_eq_zero fun r hr ↦ h0 r (by rw [Finset.mem_Icc] at hr; omega)
        (Finset.mem_Icc.mp hr).2, add_zero]
  have hs2 : ∑ r ∈ Finset.Icc 2 (m + 3), s r = s 2 + s 3 := by
    rw [sum_Icc_succ_left_local (by omega : 2 ≤ m + 3), hs3]
  have hs1 : ∑ r ∈ Finset.Icc 1 (m + 3), s r = s 1 + s 2 + s 3 := by
    rw [sum_Icc_succ_left_local (by omega : 1 ≤ m + 3), hs2]; omega
  simp only [Nat.sub_zero, Function.comp_apply, Nat.succ_eq_add_one, zero_add, hs1, hs2, hs3,
    List.cons.injEq, true_and]
  have hmap : (List.range m).map ((((fun j ↦ m + 3 - j +
      ∑ r ∈ Finset.Icc (j + 1) (m + 3), s r) ∘ Nat.succ) ∘ Nat.succ) ∘ Nat.succ) =
      (List.range m).map (fun j ↦ m - j) := by
    refine List.map_congr_left fun j hj ↦ ?_; rw [List.mem_range] at hj
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    rw [Finset.sum_eq_zero fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact h0 r (by omega) hr.2]
    omega
  rw [hmap, map_sub_range_eq_reverse_range']; exact ⟨by omega, by omega, rfl⟩

/-- Auxiliary lemma `sort_parts_upper_two_step` for small-cardinality classification. -/
theorem sort_parts_upper_two_step {n q : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hq : 2 ≤ q) (s : ℕ → ℕ) (hd_eq : d = diagFromBlocks q s)
    (hn' : q * (q + 1) / 2 + ∑ i ∈ Finset.Icc 1 q, i * s i = n)
    (h0 : ∀ r, 3 ≤ r → r ≤ q → s r = 0) :
    (upperPartitionOfDiag d hd).parts.sort (· ≥ ·) =
      (q + s 1 + s 2) :: (q - 1 + s 2) :: (List.range' 1 (q - 2)).reverse := by
  rcases eq_or_lt_of_le hq with rfl | hq3
  · rw [upperPartitionOfDiag_eq_upperPartitionFromBlocks hd s hd_eq hn',
      sort_parts_upperPartitionFromBlocks]
    simp [List.range_succ, sum_Icc_succ_left_local]; omega
  · rw [sort_parts_upper_three_step hd hq3 s hd_eq hn' (fun r hr hrq ↦ h0 r (by omega) hrq),
      h0 3 le_rfl hq3, add_zero, add_zero, add_zero,
      show q - 2 = (q - 3) + 1 by omega, reverse_range'_succ 1 (q - 3)]
    congr 2; congr 1; omega

/-- Auxiliary lemma `sort_parts_lower_two_block` for small-cardinality classification. -/
theorem sort_parts_lower_two_block {n q : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hq : 2 ≤ q) (s : ℕ → ℕ) (hd_eq : d = diagFromBlocks q s)
    (h0 : ∀ r, 3 ≤ r → s r = 0) :
    (lowerPartitionOfDiag d hd).parts.sort (· ≥ ·) = (List.range' 3 (q - 2)).reverse ++
        List.replicate (s 2 + 1) 2 ++ List.replicate (s 1 + 1) 1 := by
  rw [lowerPartitionOfDiag_eq_lowerPartition hd,
    sort_parts_lowerPartition (by rw [diagList_upperPartitionOfDiag hd, hd_eq])]
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩; rw [show m + 2 - 2 = m by omega,
    flatMap_reverse_range_split 2 m s (fun j hj ↦ h0 (j + 1) (by omega))]
  simp [List.range_succ, add_comm]

/-- Auxiliary lemma `getD_le_peak_of_ge` for small-cardinality classification. -/
theorem getD_le_peak_of_ge {n q m : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n)
    (hq : 1 ≤ q) (hq_def : seqPeak d = q) (hqm : q ≤ m) : d.getD m 0 ≤ q := by
  have h1 := (getD_antitone_of_le_of_mem_diagSeqSet hd (by rw [hq_def])
    (by omega : seqPeak d ≤ m)).trans (getD_antitone_of_mem_diagSeqSet hd (by rw [hq_def]))
  rw [hq_def, getD_peak_eq_peak hd hq hq_def] at h1; exact h1

/-! ### Corollary 4.7 (1): Classification of $|[d]| = 1$ -/

/-- Characterization of diagonal sequences `d ∈ diagSeqSet n` with equivalence class of size `1`
(including the empty diagonal sequence when $n = 0$). -/
theorem card_diagClass_eq_one_iff_nat {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    #(diagClass n d) = 1 ↔ ∃ q : ℕ, n = q * (q + 1) / 2 ∧ d = diagFromBlocks q (fun _ ↦ 0) ∧
        diagClass n d = {upperPartitionOfDiag d hd} := by
  constructor
  · intro hcard; let q := seqPeak d; have hd_eq := eq_diagFromBlocks_of_mem_diagSeqSet hd
    have hprod := card_diagClass hd; rw [hcard] at hprod
    have hall1 := (prod_eq_one_iff_of_pos fun i _ ↦ jump_choose_pos _ _).mp hprod.symm
    have hsum_len := congrArg List.length hd_eq; rw [length_diagFromBlocks] at hsum_len
    have hlen_eq : d.length = q := by
      have hqL : q ≤ d.length := by dsimp only [q]; omega
      by_contra hne
      have hmem : d.length - 1 ∈ Finset.Ico q d.length := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hb0 := (jump_choose_eq_one_iff _ _).mp (hall1 (d.length - 1) hmem)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d.length)] at hb0
      have hpos := diagJump_last_pos hd (seqPeak_pos_of_mem_Ico hd rfl hmem); omega
    have hs0 : ∀ k ∈ Finset.Icc 1 q, seqTailMult d k = 0 :=
      Finset.sum_eq_zero_iff.mp (by
        dsimp only [q] at hsum_len ⊢; omega)
    have hn_eq : n = q * (q + 1) / 2 := by
      have hsum := seqPeak_triangular_add_sum_eq_of_mem_diagSeqSet hd
      rw [Finset.sum_eq_zero fun k hk ↦ by rw [hs0 k hk, mul_zero]] at hsum
      dsimp only [q] at hsum ⊢; omega
    exact ⟨q, hn_eq, hd_eq.trans (diagFromBlocks_congr hs0),
      diagClass_eq_singleton_of_card_eq_one (upperPartitionOfDiag_mem_diagClass hd) hcard⟩
  · rintro ⟨_, _, _, hset⟩; rw [hset, Finset.card_singleton]

/-- Characterization of singleton diagonal classes for positive `n`: for a positive integer `n` and
`d ∈ diagSeqSet n`, `#(diagClass n d) = 1` if and only if there exists `q ≥ 1` such that
$n = q(q + 1)/2$, $d = (1, 2, \dots, q)$, and $[d] = \{\overline{\alpha}\}$ (whose sorted parts
are $(q, q - 1, \dots, 2, 1)$). -/
theorem card_diagClass_eq_one_iff {n : ℕ} (hn : 0 < n) {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    #(diagClass n d) = 1 ↔ ∃ q ≥ 1, n = q * (q + 1) / 2 ∧ d = diagFromBlocks q (fun _ ↦ 0) ∧
        diagClass n d = {upperPartitionOfDiag d hd} := by
  rw [card_diagClass_eq_one_iff_nat hd]
  exact ⟨fun ⟨q, h1, h2, h3⟩ ↦
    ⟨q, by by_contra h0; rw [show q = 0 by omega] at h1; simp at h1; omega, h1, h2, h3⟩,
    fun ⟨q, _, h1, h2, h3⟩ ↦ ⟨q, h1, h2, h3⟩⟩

/-! ### Corollary 4.7 (2): Classification of $|[d]| = 2$ -/

/-- Sufficiency for two-element diagonal classes: for `1 ≤ q` and `1 ≤ k` with `q = 1 ∨ 2 ≤ k`,
$n = q(q + 1)/2 + k$, and $d = (1, 2, \dots, q, 1^{(k)})$, the equivalence class `[d]` has
cardinality `2` and consists of the upper partition $(q + k, q - 1, \dots, 1)$ and the lower
partition $(q, q - 1, \dots, 2, 1^{(k+1)})$. -/
theorem card_diagClass_eq_two_of_family {n q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hqk : q = 1 ∨ 2 ≤ k) (hn : n = q * (q + 1) / 2 + k)
    {d : List ℕ} (hd_eq : d = diagFromBlocks q (fun i ↦ if i = 1 then k else 0))
    (hd : d ∈ diagSeqSet n) :
    #(diagClass n d) = 2 ∧ HasTwoSortedParts n d
      ((q + k) :: (List.range' 1 (q - 1)).reverse)
      ((List.range' 1 q).reverse ++ List.replicate k 1) := by
  let s : ℕ → ℕ := fun i ↦ if i = 1 then k else 0
  have hn' : q * (q + 1) / 2 + ∑ i ∈ Finset.Icc 1 q, i * s i = n := by
    rw [sum_Icc_single_block q 1 k le_rfl hq, one_mul]; omega
  have hcard : #(diagClass n d) = 2 :=
    card_diagClass_single_jump_of_blocks le_rfl hq hk hqk hd_eq hd
  let α₁ := upperPartitionOfDiag d hd; let α₂ := lowerPartitionOfDiag d hd
  have hsort₁ : α₁.parts.sort (· ≥ ·) = (q + k) :: (List.range' 1 (q - 1)).reverse := by
    rcases eq_or_lt_of_le hq with rfl | hq2
    · simp [α₁, upperPartitionOfDiag_eq_upperPartitionFromBlocks hd s hd_eq hn',
        sort_parts_upperPartitionFromBlocks, s]
    · have h := sort_parts_upper_two_step hd hq2 s hd_eq hn' (fun r hr _ ↦ by simp [s]; omega)
      dsimp only [α₁, s] at h ⊢; simp only [OfNat.ofNat_ne_one, ↓reduceIte, add_zero] at h
      rw [h, show q - 1 = (q - 2) + 1 by omega, reverse_range'_succ 1 (q - 2)]
      congr 2; omega
  have hsort₂ : α₂.parts.sort (· ≥ ·) = (List.range' 1 q).reverse ++ List.replicate k 1 := by
    dsimp only [α₂]; rw [lowerPartitionOfDiag_eq_lowerPartition hd,
      sort_parts_lowerPartition (by rw [diagList_upperPartitionOfDiag hd, hd_eq])]
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [flatMap_reverse_range_split 1 q' s (fun j hj ↦ by simp [s]; omega)]
    have hbase : ((List.range 1).reverse.flatMap fun j ↦ List.replicate (s (j + 1) + 1) (j + 1)) =
        [1] ++ List.replicate k 1 := by
      simp [s, List.replicate_succ]
    rw [hbase, ← List.append_assoc, reverse_range'_two_append_one]
  have hne : α₁ ≠ α₂ := ne_of_sort_parts_ne fun heq ↦ by
    rw [hsort₁, hsort₂] at heq; have hhead := congrArg (fun l ↦ l.getD 0 0) heq
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [reverse_range'_succ] at hhead; simp at hhead; omega
  exact ⟨hcard, hasTwoSortedParts_of_mem (upperPartitionOfDiag_mem_diagClass hd)
    (lowerPartitionOfDiag_mem_diagClass hd) hne hsort₁ hsort₂ hcard⟩

/-- Classification of diagonal classes of cardinality `2`: for `d ∈ diagSeqSet n`,
`#(diagClass n d) = 2` if and only if there exist `q ≥ 1` and `k ≥ 1` with `q = 1 ∨ 2 ≤ k`,
$n = q(q + 1)/2 + k$, $d = (1, 2, \dots, q, 1^{(k)})$, and
$[d] = \{(q + k, q - 1, \dots, 2, 1), (q, q - 1, \dots, 2, 1^{(k+1)})\}$. -/
theorem card_diagClass_eq_two_iff {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    #(diagClass n d) = 2 ↔ ∃ q ≥ 1, ∃ k ≥ 1, (q = 1 ∨ 2 ≤ k) ∧ n = q * (q + 1) / 2 + k ∧
        d = diagFromBlocks q (fun i ↦ if i = 1 then k else 0) ∧
        HasTwoSortedParts n d ((q + k) :: (List.range' 1 (q - 1)).reverse)
          ((List.range' 1 q).reverse ++ List.replicate k 1) := by
  constructor
  · intro hcard; obtain ⟨q, hq_def⟩ : ∃ q, seqPeak d = q := ⟨seqPeak d, rfl⟩
    have hprod := card_diagClass hd; rw [hcard, hq_def] at hprod
    rcases prod_eq_prime_of_pos Nat.prime_two (fun i _ ↦ jump_choose_pos _ _) hprod.symm with
      ⟨j, hj, hj2, hrest⟩
    have hq_pos : 1 ≤ q := seqPeak_pos_of_mem_Ico hd hq_def hj
    have hj_eq := last_jump_eq_of_others_one hd hq_def hj hrest
    rw [Finset.mem_Ico] at hj; rw [hj_eq] at hj2 hrest
    have hb_pair := (jump_choose_eq_two_iff _ _).mp hj2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d.length)] at hb_pair
    obtain ⟨k, hk_def⟩ : ∃ k, d.length - q = k := ⟨d.length - q, rfl⟩; have hk1 : 1 ≤ k := by omega
    have hqk : q = 1 ∨ 2 ≤ k :=
      hk_def ▸ peak_eq_or_two_le_of_last_jump hd hq_pos hq_def (by omega) hb_pair.1 hb_pair.2
    obtain ⟨hn_eq, hd_eq⟩ := eq_diagFromBlocks_of_single_jump hd hq_def le_rfl hq_pos hk1 hqk
      (by omega) hrest hb_pair.1 hb_pair.2
    exact ⟨q, hq_pos, k, hk1, hqk, by omega, hd_eq,
      (card_diagClass_eq_two_of_family hq_pos hk1 hqk (by omega) hd_eq hd).2⟩
  · rintro ⟨q, hq, k, hk, hqk, hn, hd_eq, _⟩
    exact (card_diagClass_eq_two_of_family hq hk hqk hn hd_eq hd).1

/-! ### Corollary 4.7 (3): Classification of $|[d]| = 3$ -/

/-- Auxiliary lemma `mem_diagClass_of_diagFromBlocks` for small-cardinality classification. -/
theorem mem_diagClass_of_diagFromBlocks {n q : ℕ} {α : n.Partition} {s : ℕ → ℕ}
    {d : List ℕ} (hd_eq : d = diagFromBlocks q s)
    (hn : q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n)
    (h_le : ∀ m, 1 ≤ m → m ≤ q → diagSeq α m = m)
    (h_gt : ∀ m, q < m →
      diagSeq α m = ((Finset.Icc 1 q).filter fun i ↦ m ≤ q + ∑ r ∈ Finset.Icc i q, s r).card) :
    α ∈ diagClass n d := by
  rw [mem_diagClass, hd_eq]; exact diagList_eq_diagFromBlocks_of_diagSeq hn h_le h_gt

/-- Auxiliary lemma `mem_diagClass_of_twoPartList` for small-cardinality classification. -/
theorem mem_diagClass_of_twoPartList {n a q c : ℕ} {d : List ℕ} {s : ℕ → ℕ}
    (hd_eq : d = diagFromBlocks q s)
    (hn' : q * (q + 1) / 2 + ∑ i ∈ Finset.Icc 1 q, i * s i = n)
    (hq : 1 ≤ q) (ha : q ≤ a) (hsum : (twoPartList a q c).sum = n)
    (h_gt : ∀ m, q < m → (if m ≤ a then 1 else 0) + (if m ≤ q + c then 1 else 0) =
        ((Finset.Icc 1 q).filter fun i ↦ m ≤ q + ∑ r ∈ Finset.Icc i q, s r).card) :
    partitionOfSortedList (twoPartList a q c)
      (twoPartList_pairwise ha hq) (twoPartList_pos ha hq) hsum ∈ diagClass n d :=
  mem_diagClass_of_diagFromBlocks hd_eq hn'
    (fun m hm1 hmq ↦ by
      rw [diagSeq_twoPartPartition hq ha hsum hm1, ite_eq_left_iff.mpr (fun h ↦ by omega)])
    (fun m hqm ↦ by
      rw [diagSeq_twoPartPartition hq ha hsum (by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega), h_gt m hqm])

/-- Auxiliary definition `concretePartition` for small-cardinality classification. -/
def concretePartition (n : ℕ) (l : List ℕ)
    (h : l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = n := by decide) : n.Partition :=
  partitionOfSortedList l h.1 h.2.1 h.2.2

/-- Auxiliary lemma `concrete_part_ne` for small-cardinality classification. -/
theorem concrete_part_ne {n : ℕ} {l₁ l₂ : List ℕ}
    {h₁ : l₁.Pairwise (· ≥ ·) ∧ (∀ x ∈ l₁, 0 < x) ∧ l₁.sum = n}
    {h₂ : l₂.Pairwise (· ≥ ·) ∧ (∀ x ∈ l₂, 0 < x) ∧ l₂.sum = n}
    (hne : l₁ ≠ l₂ := by decide) :
    concretePartition n l₁ h₁ ≠ concretePartition n l₂ h₂ :=
  ne_of_sort_parts_ne (by
    simp only [concretePartition, sort_parts_partitionOfSortedList]; exact hne)

/-- Auxiliary lemma `concrete_mem_diagClass` for small-cardinality classification. -/
theorem concrete_mem_diagClass {n q : ℕ} (l d : List ℕ) (s : ℕ → ℕ)
    (hd_eq : d = diagFromBlocks q s) (hn' : q * (q + 1) / 2 + ∑ i ∈ Finset.Icc 1 q, i * s i = n)
    (h : l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = n := by decide)
    (h_dec : (∀ m ∈ Finset.Icc 1 q,
        ((Finset.Icc 1 m).filter fun i ↦ m ≤ l.getD (i - 1) 0 + i - 1).card = m) ∧
      (∀ m ∈ Finset.Icc (q + 1) (n + l.length),
        ((Finset.Icc 1 m).filter fun i ↦ m ≤ l.getD (i - 1) 0 + i - 1).card =
          ((Finset.Icc 1 q).filter fun i ↦ m ≤ q + ∑ r ∈ Finset.Icc i q, s r).card) ∧
      q + ∑ r ∈ Finset.Icc 1 q, s r ≤ n + l.length := by decide) :
    concretePartition n l h ∈ diagClass n d := by
  have hflt : ∀ m, diagSeq (concretePartition n l h) m =
      ((Finset.Icc 1 m).filter fun i ↦ m ≤ l.getD (i - 1) 0 + i - 1).card := fun m ↦ by
    rw [diagSeq_def]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hi, hc⟩ ↦ ⟨hi, ?_⟩, fun ⟨hi, hc⟩ ↦ ⟨hi, ?_⟩⟩
    all_goals rw [concretePartition, partAt_partitionOfSortedList _ _ _ _ hi.1] at *; exact hc
  refine mem_diagClass_of_diagFromBlocks hd_eq hn'
    (fun m hm1 hmq ↦ (hflt m).trans (h_dec.1 m (Finset.mem_Icc.mpr ⟨hm1, hmq⟩))) (fun m hqm ↦ ?_)
  rcases le_or_gt m (n + l.length) with hm_le | hm_gt
  · exact (hflt m).trans (h_dec.2.1 m (Finset.mem_Icc.mpr ⟨by omega, hm_le⟩))
  · have hrhs : ((Finset.Icc 1 q).filter fun i ↦ m ≤ q + ∑ r ∈ Finset.Icc i q, s r).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i hi; rw [Finset.mem_Icc] at hi
      have := Finset.sum_le_sum_of_subset (f := s) (Finset.Icc_subset_Icc_left (b := q) hi.1); omega
    rw [hrhs, hflt m, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i hi
    rw [Finset.mem_Icc] at hi
    rcases lt_or_ge (i - 1) l.length with hlt | hge
    · rw [List.getD_eq_getElem _ _ hlt]
      have hle_n : l[i - 1] ≤ n :=
        h.2.2 ▸ List.single_le_sum (fun _ _ ↦ Nat.zero_le _) l[i - 1] (List.getElem_mem hlt)
      omega
    · rw [List.getD_eq_default _ _ hge]; omega

/-- Auxiliary lemma `card_filter_Icc_single_block` for small-cardinality classification. -/
theorem card_filter_Icc_single_block {q r k m : ℕ} (_hr1 : 1 ≤ r) (hrq : r ≤ q)
    (hqm : q < m) :
    ((Finset.Icc 1 q).filter fun i ↦ m ≤ q + ∑ j ∈ Finset.Icc i q, (if j = r then k else 0)).card =
      if m ≤ q + k then r else 0 := by
  have hsum_val : ∀ i, 1 ≤ i → i ≤ q →
      ∑ j ∈ Finset.Icc i q, (if j = r then k else 0) = if i ≤ r then k else 0 := by
    intro i hi1 hiq; rcases le_or_gt i r with hir | hri
    · rw [ite_eq_left_iff.mpr (fun h ↦ by omega),
        ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨hir, hrq⟩),
        Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]]; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      exact Finset.sum_eq_zero fun j hj ↦ by rw [Finset.mem_Icc] at hj; simp [show j ≠ r by omega]
  have hflt : ((Finset.Icc 1 q).filter fun i ↦
      m ≤ q + ∑ j ∈ Finset.Icc i q, (if j = r then k else 0)) =
      if m ≤ q + k then Finset.Icc 1 r else ∅ := by
    split_ifs with hmk
    · ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨⟨hi1, hiq⟩, hle⟩ ↦ ⟨hi1, ?_⟩,
        fun ⟨hi1, hir⟩ ↦ ⟨⟨hi1, by omega⟩, by rw [hsum_val i hi1 (by omega)]; split_ifs <;> omega⟩⟩
      rw [hsum_val i hi1 hiq] at hle
      by_contra hgt; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)] at hle; omega
    · ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false,
        not_and]
      intro ⟨hi1, hiq⟩; rw [hsum_val i hi1 hiq]; split_ifs <;> omega
  rw [hflt]; split_ifs
  · simp [Nat.card_Icc]
  · simp

/-- Sufficiency for the general three-element family: for `2 ≤ q` and `1 ≤ k` with
`q = 2 ∨ 2 ≤ k`, $n = q(q + 1)/2 + 2k$, and $d = (1, 2, \dots, q, 2^{(k)})$,
`#(diagClass n d) = 3` and `[d]` consists of $(q + k, q - 1 + k, q - 2, \dots, 1)$,
$(q + k, q - 1, \dots, 2, 1^{(k+1)})$, and $(q, q - 1, \dots, 3, 2^{(k+1)}, 1)$. -/
theorem card_diagClass_eq_three_of_three_a {n q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hqk : q = 2 ∨ 2 ≤ k) (hn : n = q * (q + 1) / 2 + 2 * k)
    {d : List ℕ} (hd_eq : d = diagFromBlocks q (fun i ↦ if i = 2 then k else 0))
    (hd : d ∈ diagSeqSet n) :
    #(diagClass n d) = 3 ∧ HasThreeSortedParts n d
      ((q + k) :: (q - 1 + k) :: (List.range' 1 (q - 2)).reverse)
      ((q + k) :: (List.range' 1 (q - 1)).reverse ++ List.replicate k 1)
      ((List.range' 3 (q - 2)).reverse ++ List.replicate (k + 1) 2 ++ [1]) := by
  let s : ℕ → ℕ := fun i ↦ if i = 2 then k else 0
  have hn' : q * (q + 1) / 2 + ∑ i ∈ Finset.Icc 1 q, i * s i = n := by
    rw [sum_Icc_single_block q 2 k (by omega) hq]; omega
  have hcard : #(diagClass n d) = 3 :=
    card_diagClass_single_jump_of_blocks (by omega) hq hk hqk hd_eq hd
  let α₁ := upperPartitionOfDiag d hd; let α₃ := lowerPartitionOfDiag d hd
  have hsort₁ : α₁.parts.sort (· ≥ ·) =
      (q + k) :: (q - 1 + k) :: (List.range' 1 (q - 2)).reverse := by
    have h := sort_parts_upper_two_step hd hq s hd_eq hn' (fun r hr _ ↦ by simp [s]; omega)
    dsimp only [α₁, s] at h ⊢; simp only [OfNat.one_ne_ofNat, ↓reduceIte, add_zero] at h; exact h
  have hsort₃ : α₃.parts.sort (· ≥ ·) =
      (List.range' 3 (q - 2)).reverse ++ List.replicate (k + 1) 2 ++ [1] := by
    have h := sort_parts_lower_two_block hd hq s hd_eq (fun r hr ↦ by simp [s]; omega)
    dsimp only [α₃, s] at h ⊢; simpa using h
  have hl₂_sum : (twoPartList (q + k) q k).sum = n := by
    rw [twoPartList_sum (by omega : 1 ≤ q)]; obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega]
    have htri : (m + 2) * (m + 2 + 1) = (m + 1) * (m + 2) + 2 * (m + 2) := by ring
    omega
  let α₂ := partitionOfSortedList (twoPartList (q + k) q k)
    (twoPartList_pairwise (by omega) (by omega)) (twoPartList_pos (by omega) (by omega)) hl₂_sum
  have hsort₂ : α₂.parts.sort (· ≥ ·) = _ := sort_parts_partitionOfSortedList _ _ _ _
  have hmem₂ : α₂ ∈ diagClass n d :=
    mem_diagClass_of_twoPartList hd_eq hn' (by omega) (by omega) hl₂_sum fun m hqm ↦ by
      rw [card_filter_Icc_single_block (by omega) hq hqm]; split_ifs <;> omega
  have h12 : α₁ ≠ α₂ := ne_of_sort_parts_ne fun heq ↦ by
    rw [hsort₁, hsort₂] at heq; have h2 := congrArg (fun l ↦ l.getD 1 0) heq
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
    dsimp only [twoPartList] at h2
    simp only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero] at h2
    rw [getD_append_nat, List.length_reverse, List.length_range', getD_reverse_range',
      getD_replicate_nat] at h2
    split_ifs at h2 <;> omega
  have hlt3 : ∀ x ∈ (List.range' 3 (q - 2)).reverse ++ List.replicate (k + 1) 2 ++ [1],
      x < q + k := fun x hx ↦ by simp at hx; omega
  dsimp only [twoPartList] at hsort₂
  exact ⟨hcard, hasThreeSortedParts_of_mem (upperPartitionOfDiag_mem_diagClass hd)
    hmem₂ (lowerPartitionOfDiag_mem_diagClass hd) h12 (ne_of_head_gt_all hsort₁ hsort₃ hlt3)
    (ne_of_head_gt_all hsort₂ hsort₃ hlt3) hsort₁ hsort₂ hsort₃ hcard⟩

/-- Sufficiency for the sporadic three-element case: for $n = 4$ and $d = (1, 2, 1)$,
`#(diagClass 4 [1, 2, 1]) = 3` and `[d] = {[3, 1], [2, 2], [2, 1, 1]}`. -/
theorem card_diagClass_eq_three_of_three_b {n : ℕ} (hn : n = 4) {d : List ℕ}
    (hd_eq : d = [1, 2, 1]) (hd : d ∈ diagSeqSet n) :
    #(diagClass n d) = 3 ∧ HasThreeSortedParts n d [3, 1] [2, 2] [2, 1, 1] := by
  subst hn; subst hd_eq; let s : ℕ → ℕ := fun i ↦ if i = 1 then 1 else 0
  have hd_b : ([1, 2, 1] : List ℕ) = diagFromBlocks 2 s := by
    rw [diagFromBlocks_single_block 2 1 1 le_rfl (by omega)]; decide
  have hn' : 2 * (2 + 1) / 2 + ∑ i ∈ Finset.Icc 1 2, i * s i = 4 := by
    rw [sum_Icc_single_block 2 1 1 le_rfl (by omega)]
  have hcard : #(diagClass 4 [1, 2, 1]) = 3 := card_diagClass_peak_step (by omega) hd_b hd
  have h31 : [3, 1].Pairwise (· ≥ ·) ∧ (∀ x ∈ [3, 1], 0 < x) ∧ [3, 1].sum = 4 := by decide
  have h22 : [2, 2].Pairwise (· ≥ ·) ∧ (∀ x ∈ [2, 2], 0 < x) ∧ [2, 2].sum = 4 := by decide
  have h211 : [2, 1, 1].Pairwise (· ≥ ·) ∧ (∀ x ∈ [2, 1, 1], 0 < x) ∧ [2, 1, 1].sum = 4 := by decide
  exact ⟨hcard, hasThreeSortedParts_of_mem
    (concrete_mem_diagClass [3, 1] [1, 2, 1] s hd_b hn' h31)
    (concrete_mem_diagClass [2, 2] [1, 2, 1] s hd_b hn' h22)
    (concrete_mem_diagClass [2, 1, 1] [1, 2, 1] s hd_b hn' h211)
    (concrete_part_ne (h₁ := h31) (h₂ := h22))
    (concrete_part_ne (h₁ := h31) (h₂ := h211))
    (concrete_part_ne (h₁ := h22) (h₂ := h211))
    (sort_parts_partitionOfSortedList _ h31.1 h31.2.1 h31.2.2)
    (sort_parts_partitionOfSortedList _ h22.1 h22.2.1 h22.2.2)
    (sort_parts_partitionOfSortedList _ h211.1 h211.2.1 h211.2.2) hcard⟩

/-- Classification of diagonal classes of cardinality `3`: for `d ∈ diagSeqSet n`,
`#(diagClass n d) = 3` if and only if either:
- (a) there exist `q ≥ 2` and `k ≥ 1` with `q = 2 ∨ 2 ≤ k`, $n = q(q + 1)/2 + 2k$,
  $d = (1, 2, \dots, q, 2^{(k)})$, and `[d]` consists of
  $(q + k, q - 1 + k, q - 2, \dots, 1)$, $(q + k, q - 1, \dots, 2, 1^{(k+1)})$, and
  $(q, q - 1, \dots, 3, 2^{(k+1)}, 1)$; or
- (b) $n = 4$, $d = (1, 2, 1)$, and $[d] = \{[3, 1], [2, 2], [2, 1, 1]\}$. -/
theorem card_diagClass_eq_three_iff {n : ℕ} {d : List ℕ} (hd : d ∈ diagSeqSet n) :
    #(diagClass n d) = 3 ↔ (∃ q ≥ 2, ∃ k ≥ 1, (q = 2 ∨ 2 ≤ k) ∧ n = q * (q + 1) / 2 + 2 * k ∧
        d = diagFromBlocks q (fun i ↦ if i = 2 then k else 0) ∧
        HasThreeSortedParts n d
          ((q + k) :: (q - 1 + k) :: (List.range' 1 (q - 2)).reverse)
          ((q + k) :: (List.range' 1 (q - 1)).reverse ++ List.replicate k 1)
          ((List.range' 3 (q - 2)).reverse ++ List.replicate (k + 1) 2 ++ [1])) ∨
      (n = 4 ∧ d = [1, 2, 1] ∧ HasThreeSortedParts n d [3, 1] [2, 2] [2, 1, 1]) := by
  constructor
  · intro hcard; obtain ⟨q, hq_def⟩ : ∃ q, seqPeak d = q := ⟨seqPeak d, rfl⟩
    have hprod := card_diagClass hd; rw [hcard, hq_def] at hprod
    rcases prod_eq_prime_of_pos Nat.prime_three (fun i _ ↦ jump_choose_pos _ _) hprod.symm with
      ⟨j, hj, hj3, hrest⟩
    have hq_pos : 1 ≤ q := seqPeak_pos_of_mem_Ico hd hq_def hj
    have hj_eq := last_jump_eq_of_others_one hd hq_def hj hrest
    rw [Finset.mem_Ico] at hj; rw [hj_eq] at hj hj3 hrest
    rcases (jump_choose_eq_three_iff _ _).mp hj3 with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · left; rw [Nat.sub_add_cancel (by omega : 1 ≤ d.length)] at hb2
      obtain ⟨k, hk_def⟩ : ∃ k, d.length - q = k := ⟨d.length - q, rfl⟩
      have hk1 : 1 ≤ k := by omega
      have hle_q := getD_le_peak_of_ge hd hq_pos hq_def hj.1
      have hb2_val : d.getD (d.length - 1) 0 = 2 := by
        simpa [diagJump_def, List.getD_eq_default _ _ le_rfl] using hb2
      have hq2 : 2 ≤ q := by omega
      have hqk : q = 2 ∨ 2 ≤ k :=
        hk_def ▸ peak_eq_or_two_le_of_last_jump hd hq_pos hq_def (by omega) hb1 hb2
      obtain ⟨hn_eq, hd_eq⟩ := eq_diagFromBlocks_of_single_jump hd hq_def (by omega) hq2 hk1 hqk
        (by omega) hrest hb1 hb2
      exact ⟨q, hq2, k, hk1, hqk, hn_eq, hd_eq,
        (card_diagClass_eq_three_of_three_a hq2 hk1 hqk hn_eq hd_eq hd).2⟩
    · right; rw [Nat.sub_add_cancel (by omega : 1 ≤ d.length)] at hb2
      obtain ⟨hj1, hj2⟩ := hj
      have hconst0 : ∀ r, q + 1 ≤ r → r ≤ d.length - 1 → diagJump d r = 0 := fun r hr1 hr2 ↦ by
        have hb0 := (jump_choose_eq_one_iff _ _).mp (hrest (r - 1)
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by omega))
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hb0
      have hq_eq_len : q = d.length - 1 := by
        by_contra hne
        have := hconst0 (d.length - 1) (by omega) le_rfl; omega
      have hd_q := getD_peak_eq_peak hd hq_pos hq_def
      rw [diagJump_def, List.getD_eq_default _ _ le_rfl, Nat.sub_zero, ← hq_eq_len] at hb2
      rw [diagJump_def, ← hq_eq_len] at hb1
      have hq_eq2 : q = 2 := by omega
      obtain ⟨_, hd_eq, hn_eq⟩ :=
        peak_step_boundary_params hd (by omega) hq_def (by omega) hrest
          (by rw [diagJump_def, ← hq_eq_len]; omega)
          (by rw [diagJump_def, List.getD_eq_default _ _ le_rfl, ← hq_eq_len]; omega)
      rw [hq_eq2] at hn_eq
      have hd_lit : d = [1, 2, 1] := by
        rw [hd_eq, hq_eq2, diagFromBlocks_single_block 2 1 1 le_rfl (by omega)]; decide
      exact ⟨by omega, hd_lit, (card_diagClass_eq_three_of_three_b (by omega) hd_lit hd).2⟩
  · rintro (⟨q, hq, k, hk, hqk, hn, hd_eq, _⟩ | ⟨hn, hd_eq, _⟩)
    exacts [(card_diagClass_eq_three_of_three_a hq hk hqk hn hd_eq hd).1,
      (card_diagClass_eq_three_of_three_b hn hd_eq hd).1]

end Papers.arxiv_2412_06856
