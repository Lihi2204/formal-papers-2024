module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Water Cells in Compositions of 1s and 2s", arXiv:2412.11528,
   https://arxiv.org/abs/2412.11528, DOI: https://doi.org/10.1080/00150517.2025.2513335.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11528.WaterCells

import Mathlib.Tactic.FinCases

/-!
# Normal-Form Decompositions of Water-Cell Sets

This module establishes unique canonical normal forms for the sets `WSet n 0` and `WSet n k`
(`k ≥ 1`) of compositions in `C₁₂(n)` with prescribed numbers of water cells.

## Main declarations

- `Papers.arxiv_2412_11528.wZeroBlocks`, `Papers.arxiv_2412_11528.wZeroEquiv`: normal-form
  equivalence showing every `c ∈ W(n, 0)` is either `(1^n)` or uniquely `(1^a, 2^{b+1}, 1^t)`
  with `a + 2(b + 1) + t = n`.
- `Papers.arxiv_2412_11528.wPosBlocks`, `Papers.arxiv_2412_11528.wPosEquiv`: normal-form
  equivalence showing every `c ∈ W(n, k)` (`k ≥ 1`) is uniquely encoded by leading `1`s (`a`),
  trailing `1`s (`t`), and `k + 1` multiplicities `m : Fin (k + 1) → ℕ` of `2`s satisfying
  `a + t + 2 ∑ i, m i + (k + 4) = n`.
- `Papers.arxiv_2412_11528.w_eq_zero_of_lt`: `w(n, k) = 0` for `k ≥ 1` and `n < k + 4`.

## Source correspondence

- `HopTang25.tex`, Section 2.1 structural decompositions used in
  Theorems `wum`, `wcolgf`, `wc1`, and `wc2` (`lines 260–415`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_11528

open Combinatorics

private lemma list_split_first_two {l : List ℕ} (hl : ∀ x ∈ l, x = 1 ∨ x = 2) (h2 : 2 ∈ l) :
    ∃ (a : ℕ) (rest : List ℕ), l = List.replicate a 1 ++ [2] ++ rest := by
  induction l with
  | nil => simp at h2
  | cons x xs ih =>
    rcases hl x (by simp) with rfl | rfl
    · have h2xs : 2 ∈ xs := by simpa using h2
      obtain ⟨a, rest, hrest⟩ := ih (fun y hy ↦ hl y (by simp [hy])) h2xs
      refine ⟨a + 1, rest, ?_⟩
      simp [List.replicate_succ, hrest]
    · exact ⟨0, xs, by simp⟩

private lemma list_split_last_two {l : List ℕ} (hl : ∀ x ∈ l, x = 1 ∨ x = 2) (h2 : 2 ∈ l) :
    ∃ (front : List ℕ) (t : ℕ), l = front ++ [2] ++ List.replicate t 1 := by
  have hlrev : ∀ x ∈ l.reverse, x = 1 ∨ x = 2 := fun x hx ↦ hl x (List.mem_reverse.mp hx)
  have h2rev : 2 ∈ l.reverse := List.mem_reverse.mpr h2
  obtain ⟨t, rest, hrest⟩ := list_split_first_two hlrev h2rev
  refine ⟨rest.reverse, t, ?_⟩
  have h := congrArg List.reverse hrest
  simp only [List.reverse_reverse, List.reverse_append, List.reverse_singleton,
    List.reverse_replicate] at h
  simpa [List.append_assoc] using h

private lemma list_no_two_eq_replicate_one {l : List ℕ} (hl : ∀ x ∈ l, x = 1 ∨ x = 2)
    (hno : 2 ∉ l) : l = List.replicate l.length 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases hl x (by simp) with rfl | rfl
    · have hxs := ih (fun y hy ↦ hl y (by simp [hy])) (fun h ↦ hno (by simp [h]))
      conv_lhs => rw [hxs]
      simp [List.replicate_succ]
    · exact absurd (by simp) hno

/-- Structural bracket decomposition of any `{1, 2}`-list into all-`1`s, single-`2`, or a `mid`
bracketed by two `2`s with outer runs of `1`s. -/
theorem list_bracket_decomp {l : List ℕ} (hl : ∀ x ∈ l, x = 1 ∨ x = 2) :
    (2 ∉ l ∧ l = List.replicate l.length 1) ∨
      (∃ a t : ℕ, l = List.replicate a 1 ++ [2] ++ List.replicate t 1) ∨
      (∃ (a t : ℕ) (mid : List ℕ), (∀ x ∈ mid, x = 1 ∨ x = 2) ∧
        l = List.replicate a 1 ++ [2] ++ mid ++ [2] ++ List.replicate t 1) := by
  by_cases h2 : 2 ∈ l
  · obtain ⟨a, rest, hrest⟩ := list_split_first_two hl h2
    have hrest_mem : ∀ x ∈ rest, x = 1 ∨ x = 2 := fun x hx ↦ hl x (by simp [hrest, hx])
    by_cases h2r : 2 ∈ rest
    · obtain ⟨mid, t, hmid⟩ := list_split_last_two hrest_mem h2r
      refine Or.inr (Or.inr ⟨a, t, mid, fun x hx ↦ hrest_mem x (by simp [hmid, hx]), ?_⟩)
      rw [hrest, hmid]
      simp [List.append_assoc]
    · refine Or.inr (Or.inl ⟨a, rest.length, ?_⟩)
      rw [hrest]
      congr 1
      exact list_no_two_eq_replicate_one hrest_mem h2r
  · exact Or.inl ⟨h2, list_no_two_eq_replicate_one hl h2⟩

private lemma replicate_one_append_two_inj {a₁ a₂ : ℕ} {r₁ r₂ : List ℕ}
    (hr₁ : r₁ = [] ∨ r₁.head? = some 2) (hr₂ : r₂ = [] ∨ r₂.head? = some 2)
    (heq : List.replicate a₁ 1 ++ r₁ = List.replicate a₂ 1 ++ r₂) :
    a₁ = a₂ ∧ r₁ = r₂ := by
  induction a₁ generalizing a₂ with
  | zero =>
    cases a₂ with
    | zero => exact ⟨rfl, by simpa using heq⟩
    | succ a₂ =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
      rcases hr₁ with rfl | h1
      · simp at heq
      · rw [heq] at h1
        simp at h1
  | succ a₁ ih =>
    cases a₂ with
    | zero =>
      simp only [List.replicate_succ, List.cons_append, List.replicate_zero, List.nil_append] at heq
      rcases hr₂ with rfl | h2
      · simp at heq
      · rw [← heq] at h2
        simp at h2
    | succ a₂ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at heq
      obtain ⟨ha, hr⟩ := ih heq
      exact ⟨congrArg Nat.succ ha, hr⟩

private lemma replicate_one_append_two_suffix_inj {t₁ t₂ : ℕ} {p₁ p₂ : List ℕ}
    (hp₁ : p₁.getLast? = some 2) (hp₂ : p₂.getLast? = some 2)
    (heq : p₁ ++ List.replicate t₁ 1 = p₂ ++ List.replicate t₂ 1) :
    p₁ = p₂ ∧ t₁ = t₂ := by
  have hrev := congrArg List.reverse heq
  simp only [List.reverse_append, List.reverse_replicate] at hrev
  have hr₁ : p₁.reverse.head? = some 2 := by rwa [← List.head?_reverse] at hp₁
  have hr₂ : p₂.reverse.head? = some 2 := by rwa [← List.head?_reverse] at hp₂
  obtain ⟨ht, hp⟩ := replicate_one_append_two_inj (Or.inr hr₁) (Or.inr hr₂) hrev
  exact ⟨List.reverse_injective hp, ht⟩

private lemma two_run_split {l : List ℕ} (hl : ∀ x ∈ l, x = 1 ∨ x = 2) (h1 : 1 ∈ l) :
    ∃ (b : ℕ) (rest : List ℕ), l = List.replicate b 2 ++ [1] ++ rest := by
  induction l with
  | nil => simp at h1
  | cons x xs ih =>
    rcases hl x (by simp) with rfl | rfl
    · exact ⟨0, xs, by simp⟩
    · have h1xs : 1 ∈ xs := by simpa using h1
      obtain ⟨b, rest, hrest⟩ := ih (fun y hy ↦ hl y (by simp [hy])) h1xs
      refine ⟨b + 1, rest, ?_⟩
      simp [List.replicate_succ, hrest]

private lemma list_no_one_eq_replicate_two {l : List ℕ} (hl : ∀ x ∈ l, x = 1 ∨ x = 2)
    (hno : 1 ∉ l) : l = List.replicate l.length 2 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases hl x (by simp) with rfl | rfl
    · exact absurd (by simp) hno
    · have hxs := ih (fun y hy ↦ hl y (by simp [hy])) (fun h ↦ hno (by simp [h]))
      conv_lhs => rw [hxs]
      simp [List.replicate_succ]

private lemma list_count_one_pos_decomp {l : List ℕ} (hl : ∀ x ∈ l, x = 1 ∨ x = 2) :
    ∀ k, l.count 1 = k →
      ∃ m : Fin (k + 1) → ℕ,
        l = (List.ofFn fun i : Fin k ↦ List.replicate (m i.castSucc) 2 ++ [1]).flatten ++
          List.replicate (m (Fin.last k)) 2 := by
  intro k
  induction k generalizing l with
  | zero =>
    intro h0
    have hno : 1 ∉ l := List.count_eq_zero.mp h0
    refine ⟨fun _ ↦ l.length, ?_⟩
    simpa using list_no_one_eq_replicate_two hl hno
  | succ k ih =>
    intro hk
    have h1 : 1 ∈ l := List.count_pos_iff.mp (by omega)
    obtain ⟨b, rest, hrest⟩ := two_run_split hl h1
    have hrest_mem : ∀ x ∈ rest, x = 1 ∨ x = 2 := fun x hx ↦ hl x (by simp [hrest, hx])
    have hk' : rest.count 1 = k := by
      have hc := congrArg (List.count 1) hrest
      simp only [List.count_append, List.count_replicate, List.count_singleton, beq_self_eq_true,
        ↓reduceIte, beq_iff_eq] at hc
      norm_num at hc
      omega
    obtain ⟨m', hm'⟩ := ih hrest_mem hk'
    refine ⟨Fin.cons b m', ?_⟩
    rw [hrest, hm', List.ofFn_succ]
    simp [List.flatten_cons, List.append_assoc]

private lemma replicate_two_append_one_inj {b₁ b₂ : ℕ} {r₁ r₂ : List ℕ}
    (hr₁ : r₁ = [] ∨ r₁.head? = some 1) (hr₂ : r₂ = [] ∨ r₂.head? = some 1)
    (heq : List.replicate b₁ 2 ++ r₁ = List.replicate b₂ 2 ++ r₂) :
    b₁ = b₂ ∧ r₁ = r₂ := by
  induction b₁ generalizing b₂ with
  | zero =>
    cases b₂ with
    | zero => exact ⟨rfl, by simpa using heq⟩
    | succ b₂ =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
      rcases hr₁ with rfl | h1
      · simp at heq
      · rw [heq] at h1
        simp at h1
  | succ b₁ ih =>
    cases b₂ with
    | zero =>
      simp only [List.replicate_succ, List.cons_append, List.replicate_zero, List.nil_append] at heq
      rcases hr₂ with rfl | h2
      · simp at heq
      · rw [← heq] at h2
        simp at h2
    | succ b₂ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at heq
      obtain ⟨hb, hr⟩ := ih heq
      exact ⟨congrArg Nat.succ hb, hr⟩

private lemma ofFn_two_blocks_inj : ∀ k (m₁ m₂ : Fin (k + 1) → ℕ),
    (List.ofFn fun i : Fin k ↦ List.replicate (m₁ i.castSucc) 2 ++ [1]).flatten ++
        List.replicate (m₁ (Fin.last k)) 2 =
      (List.ofFn fun i : Fin k ↦ List.replicate (m₂ i.castSucc) 2 ++ [1]).flatten ++
        List.replicate (m₂ (Fin.last k)) 2 →
    m₁ = m₂ := by
  intro k
  induction k with
  | zero =>
    intro m₁ m₂ heq
    simp only [List.ofFn_zero, List.flatten_nil, List.nil_append] at heq
    have hlen := congrArg List.length heq
    simp only [List.length_replicate] at hlen
    funext i
    fin_cases i
    exact hlen
  | succ k ih =>
    intro m₁ m₂ heq
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons,
      List.append_assoc, List.append_assoc] at heq
    have heq' : List.replicate (m₁ 0) 2 ++ (1 :: ((List.ofFn fun i : Fin k ↦
        List.replicate (m₁ i.succ.castSucc) 2 ++ [1]).flatten ++
        List.replicate (m₁ (Fin.last (k + 1))) 2)) =
      List.replicate (m₂ 0) 2 ++ (1 :: ((List.ofFn fun i : Fin k ↦
        List.replicate (m₂ i.succ.castSucc) 2 ++ [1]).flatten ++
        List.replicate (m₂ (Fin.last (k + 1))) 2)) := by
      simpa [List.append_assoc] using heq
    obtain ⟨h0, htail⟩ := replicate_two_append_one_inj (Or.inr rfl) (Or.inr rfl) heq'
    simp only [List.cons.injEq, true_and] at htail
    have hrec := ih (fun i ↦ m₁ i.succ) (fun i ↦ m₂ i.succ) htail
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact h0
    · exact congrFun hrec j

private lemma ofFn_two_blocks_sum {k : ℕ} (m : Fin (k + 1) → ℕ) :
    ((List.ofFn fun i : Fin k ↦ List.replicate (m i.castSucc) 2 ++ [1]).flatten ++
      List.replicate (m (Fin.last k)) 2).sum = k + 2 * ∑ i : Fin (k + 1), m i := by
  induction k with
  | zero => simp [mul_comm]
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.sum_append, List.sum_append, List.sum_append,
      List.sum_replicate, smul_eq_mul, List.sum_singleton]
    have hrec := ih (fun i ↦ m i.succ)
    rw [List.sum_append] at hrec
    rw [Fin.sum_univ_succ]
    simp only [List.sum_replicate, smul_eq_mul, Fin.castSucc_zero, Fin.castSucc_succ,
      Fin.succ_last, Nat.succ_eq_add_one] at hrec ⊢
    omega

private lemma ofFn_two_blocks_mem {k : ℕ} (m : Fin (k + 1) → ℕ) :
    ∀ x ∈ (List.ofFn fun i : Fin k ↦ List.replicate (m i.castSucc) 2 ++ [1]).flatten ++
      List.replicate (m (Fin.last k)) 2, x = 1 ∨ x = 2 := by
  intro x hx
  simp only [List.mem_append, List.mem_flatten, List.mem_ofFn, List.mem_replicate] at hx
  rcases hx with ⟨l, ⟨i, rfl⟩, hx⟩ | ⟨_, rfl⟩
  · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with ⟨_, rfl⟩ | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inr rfl

private lemma ofFn_two_blocks_count_one {k : ℕ} (m : Fin (k + 1) → ℕ) :
    ((List.ofFn fun i : Fin k ↦ List.replicate (m i.castSucc) 2 ++ [1]).flatten ++
      List.replicate (m (Fin.last k)) 2).count 1 = k := by
  induction k with
  | zero => simp [List.count_replicate]
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.count_append, List.count_append, List.count_append,
      List.count_replicate, List.count_singleton]
    have hrec := ih (fun i ↦ m i.succ)
    rw [List.count_append] at hrec
    simp only [List.count_replicate, Fin.castSucc_succ, Fin.succ_last,
      Nat.succ_eq_add_one] at hrec ⊢
    norm_num at hrec ⊢
    omega

/-- Normal-form block list `(1^a, 2^{b+1}, 1^t)` for `W(n, 0)`. -/
@[expose] def wZeroBlocks (a b t : ℕ) : List ℕ :=
  List.replicate a 1 ++ List.replicate (b + 1) 2 ++ List.replicate t 1

/-- Unfolding formula for `wZeroBlocks`. -/
theorem wZeroBlocks_def (a b t : ℕ) :
    wZeroBlocks a b t = List.replicate a 1 ++ List.replicate (b + 1) 2 ++ List.replicate t 1 :=
  rfl

/-- Sum of the blocks in `wZeroBlocks a b t`. -/
theorem wZeroBlocks_sum (a b t : ℕ) :
    (wZeroBlocks a b t).sum = a + 2 * (b + 1) + t := by
  simp only [wZeroBlocks, List.sum_append, List.sum_replicate, smul_eq_mul]
  ring

/-- Every entry of `wZeroBlocks a b t` is `1` or `2`. -/
theorem wZeroBlocks_mem (a b t : ℕ) :
    ∀ x ∈ wZeroBlocks a b t, x = 1 ∨ x = 2 := by
  intro x hx
  simp only [wZeroBlocks, List.mem_append, List.mem_replicate] at hx
  rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> simp

/-- Every `wZeroBlocks a b t` bargraph has `0` water cells. -/
theorem wZeroBlocks_waterCells (a b t : ℕ) :
    waterCellsList (wZeroBlocks a b t) = 0 := by
  cases b with
  | zero =>
    simpa [wZeroBlocks] using waterCellsList_single_two a t
  | succ b =>
    have hrep : List.replicate (b + 2) 2 = [2] ++ List.replicate b 2 ++ [2] := by
      rw [List.replicate_succ, List.replicate_succ']
      simp
    have heq : wZeroBlocks a (b + 1) t =
        List.replicate a 1 ++ [2] ++ List.replicate b 2 ++ [2] ++ List.replicate t 1 := by
      simp only [wZeroBlocks, hrep, List.append_assoc]
    rw [heq, waterCellsList_bracket_two (fun x hx ↦ Or.inr (List.mem_replicate.mp hx).2)]
    simp [List.count_replicate]

/-- Injectivity of the normal-form parameterization `wZeroBlocks`. -/
theorem wZeroBlocks_inj {a₁ b₁ t₁ a₂ b₂ t₂ : ℕ}
    (h : wZeroBlocks a₁ b₁ t₁ = wZeroBlocks a₂ b₂ t₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ t₁ = t₂ := by
  have heq : List.replicate a₁ 1 ++ (List.replicate (b₁ + 1) 2 ++ List.replicate t₁ 1) =
      List.replicate a₂ 1 ++ (List.replicate (b₂ + 1) 2 ++ List.replicate t₂ 1) := by
    simpa [wZeroBlocks, List.append_assoc] using h
  obtain ⟨ha, hrest⟩ := replicate_one_append_two_inj
    (Or.inr (by simp [List.replicate_succ])) (Or.inr (by simp [List.replicate_succ])) heq
  obtain ⟨hb', ht⟩ := replicate_one_append_two_suffix_inj
    (by rw [List.getLast?_replicate]; simp) (by rw [List.getLast?_replicate]; simp) hrest
  have hb : b₁ = b₂ := by
    have := congrArg List.length hb'
    simp only [List.length_replicate] at this
    omega
  exact ⟨ha, hb, ht⟩

private lemma wZeroBlocks_exists_of_waterCells_zero {n : ℕ} (c : WSet n 0)
    (h2 : 2 ∈ c.1.toComposition.blocks) :
    ∃ p : ℕ × ℕ × ℕ, c.1.toComposition.blocks = wZeroBlocks p.1 p.2.1 p.2.2 := by
  rcases list_bracket_decomp (fun _ h ↦ boundedTwo_mem_one_or_two c.1 h) with
    ⟨hno, _⟩ | ⟨a, t, hat⟩ | ⟨a, t, mid, hmid, hbr⟩
  · exact absurd h2 hno
  · refine ⟨(a, 0, t), ?_⟩
    simpa [wZeroBlocks] using hat
  · have hcount : mid.count 1 = 0 := by
      have hc := c.2
      rw [waterCells_def, hbr, waterCellsList_bracket_two hmid] at hc
      exact hc
    have hno1 : 1 ∉ mid := List.count_eq_zero.mp hcount
    have hmid2 := list_no_one_eq_replicate_two hmid hno1
    have hrep : List.replicate (mid.length + 2) 2 = [2] ++ mid ++ [2] := by
      rw [List.replicate_succ, List.replicate_succ', ← hmid2]
      simp
    refine ⟨(a, mid.length + 1, t), ?_⟩
    simp only [wZeroBlocks, hrep, hbr, List.append_assoc]

/-- Normal-form equivalence for `W(n, 0)`: every waterless composition in `C₁₂(n)` is either
`(1^n)` or uniquely of the form `(1^a, 2^{b+1}, 1^t)` with `a + 2(b + 1) + t = n`. -/
noncomputable def wZeroEquiv (n : ℕ) :
    WSet n 0 ≃ Unit ⊕ {p : ℕ × ℕ × ℕ // p.1 + 2 * (p.2.1 + 1) + p.2.2 = n} where
  toFun c :=
    if h2 : 2 ∈ c.1.toComposition.blocks then
      let hex := wZeroBlocks_exists_of_waterCells_zero c h2
      let p := Classical.choose hex
      Sum.inr ⟨p, by
        have hp := Classical.choose_spec hex
        have hs := c.1.toComposition.blocks_sum
        rw [hp, wZeroBlocks_sum] at hs
        exact hs⟩
    else
      Sum.inl ()
  invFun
    | Sum.inl () => ⟨BoundedComposition.ones n 2, by
        rw [waterCells_def, BoundedComposition.toComposition_ones, Composition.ones_blocks]
        exact waterCellsList_replicate_one n⟩
    | Sum.inr ⟨(a, b, t), hsum⟩ =>
      ⟨mkBoundedTwo (wZeroBlocks a b t) (wZeroBlocks_mem a b t) (wZeroBlocks_sum a b t ▸ hsum),
        by rw [waterCells_def, blocks_mkBoundedTwo]; exact wZeroBlocks_waterCells a b t⟩
  left_inv c := by
    by_cases h2 : 2 ∈ c.1.toComposition.blocks
    · simp only [h2, ↓reduceDIte]
      apply Subtype.ext
      apply BoundedComposition.ext_blocks
      simp only [blocks_mkBoundedTwo]
      exact (Classical.choose_spec (wZeroBlocks_exists_of_waterCells_zero c h2)).symm
    · simp only [h2, ↓reduceDIte]
      apply Subtype.ext
      apply BoundedComposition.ext_blocks
      rw [BoundedComposition.toComposition_ones, Composition.ones_blocks]
      have hlen : c.1.toComposition.blocks.length = n := by
        have hs := c.1.toComposition.blocks_sum
        have hno := list_no_two_eq_replicate_one (fun _ h ↦ boundedTwo_mem_one_or_two c.1 h) h2
        conv_lhs at hs => rw [hno]
        simpa using hs
      conv_rhs => rw [list_no_two_eq_replicate_one (fun _ h ↦ boundedTwo_mem_one_or_two c.1 h) h2,
        hlen]
  right_inv x := by
    rcases x with ⟨⟩ | ⟨⟨a, b, t⟩, hsum⟩
    · dsimp only
      simp
    · have h2 : 2 ∈ (mkBoundedTwo (n := n) (wZeroBlocks a b t) (wZeroBlocks_mem a b t)
          (wZeroBlocks_sum a b t ▸ hsum)).toComposition.blocks := by
        simp [wZeroBlocks]
      dsimp only
      simp only [h2, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq]
      let c' : WSet n 0 :=
        ⟨mkBoundedTwo (n := n) (wZeroBlocks a b t) (wZeroBlocks_mem a b t)
          (wZeroBlocks_sum a b t ▸ hsum),
          by rw [waterCells_def, blocks_mkBoundedTwo]; exact wZeroBlocks_waterCells a b t⟩
      set p := Classical.choose (wZeroBlocks_exists_of_waterCells_zero c' h2)
      have hp_raw := Classical.choose_spec (wZeroBlocks_exists_of_waterCells_zero c' h2)
      have hp : wZeroBlocks p.1 p.2.1 p.2.2 = wZeroBlocks a b t := hp_raw.symm
      obtain ⟨ha, hb, ht⟩ := wZeroBlocks_inj hp
      exact Prod.ext ha (Prod.ext hb ht)

/-- Forward application of `wZeroEquiv` on the all-ones composition. -/
@[simp]
theorem wZeroEquiv_ones (n : ℕ) :
    wZeroEquiv n ⟨BoundedComposition.ones n 2, by
      rw [waterCells_def, BoundedComposition.toComposition_ones, Composition.ones_blocks]
      exact waterCellsList_replicate_one n⟩ = Sum.inl () := by
  change (if h2 : 2 ∈ (BoundedComposition.ones n 2).toComposition.blocks then _ else Sum.inl ()) =
    Sum.inl ()
  simp

/-- Inverse evaluation of `wZeroEquiv` at `Sum.inl ()`. -/
@[simp]
theorem wZeroEquiv_symm_inl (n : ℕ) :
    ((wZeroEquiv n).symm (Sum.inl ())).1 = BoundedComposition.ones n 2 :=
  (rfl)

/-- Inverse evaluation of `wZeroEquiv` at `Sum.inr`. -/
@[simp]
theorem wZeroEquiv_symm_inr (n a b t : ℕ) (hsum : a + 2 * (b + 1) + t = n) :
    ((wZeroEquiv n).symm (Sum.inr ⟨(a, b, t), hsum⟩)).1.toComposition.blocks =
      wZeroBlocks a b t :=
  (rfl)

/-- Characterization of when `wZeroEquiv n c = Sum.inl ()`. -/
theorem wZeroEquiv_eq_inl_iff {n : ℕ} (c : WSet n 0) :
    wZeroEquiv n c = Sum.inl () ↔ c.1 = BoundedComposition.ones n 2 := by
  constructor
  · intro h
    have hc : c = (wZeroEquiv n).symm (Sum.inl ()) := (wZeroEquiv n).eq_symm_apply.mpr h
    rw [hc, wZeroEquiv_symm_inl]
  · intro h
    exact (wZeroEquiv n).eq_symm_apply.mp (Subtype.ext (h.trans (wZeroEquiv_symm_inl n).symm))

/-- Block recovery when `wZeroEquiv n c = Sum.inr p`. -/
theorem wZeroEquiv_apply_inr_blocks {n : ℕ} {c : WSet n 0}
    {p : {p : ℕ × ℕ × ℕ // p.1 + 2 * (p.2.1 + 1) + p.2.2 = n}}
    (hp : wZeroEquiv n c = Sum.inr p) :
    c.1.toComposition.blocks = wZeroBlocks p.1.1 p.1.2.1 p.1.2.2 := by
  have hc := (wZeroEquiv n).eq_symm_apply.mpr hp
  rcases p with ⟨⟨a, b, t⟩, hsum⟩
  rw [hc, wZeroEquiv_symm_inr]

/-- Normal-form block list for `W(n, k)` (`k ≥ 1`) corresponding to `(a, t, m)`. -/
@[expose] def wPosBlocks (k a t : ℕ) (m : Fin (k + 1) → ℕ) : List ℕ :=
  List.replicate a 1 ++ [2] ++
    ((List.ofFn fun i : Fin k ↦ List.replicate (m i.castSucc) 2 ++ [1]).flatten ++
      List.replicate (m (Fin.last k)) 2) ++
    [2] ++ List.replicate t 1

/-- Unfolding formula for `wPosBlocks`. -/
theorem wPosBlocks_def (k a t : ℕ) (m : Fin (k + 1) → ℕ) :
    wPosBlocks k a t m =
      List.replicate a 1 ++ [2] ++
        ((List.ofFn fun i : Fin k ↦ List.replicate (m i.castSucc) 2 ++ [1]).flatten ++
          List.replicate (m (Fin.last k)) 2) ++
        [2] ++ List.replicate t 1 :=
  rfl

/-- Sum of the blocks in `wPosBlocks k a t m`. -/
theorem wPosBlocks_sum (k a t : ℕ) (m : Fin (k + 1) → ℕ) :
    (wPosBlocks k a t m).sum = a + t + 2 * (∑ i : Fin (k + 1), m i) + (k + 4) := by
  have hsum := ofFn_two_blocks_sum m
  simp only [wPosBlocks, List.sum_append, List.sum_replicate, smul_eq_mul, List.sum_singleton]
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul] at hsum
  omega

/-- Every entry of `wPosBlocks k a t m` is `1` or `2`. -/
theorem wPosBlocks_mem (k a t : ℕ) (m : Fin (k + 1) → ℕ) :
    ∀ x ∈ wPosBlocks k a t m, x = 1 ∨ x = 2 := by
  intro x hx
  rcases List.mem_append.mp hx with hx1 | hx2
  · rcases List.mem_append.mp hx1 with hx1 | hx2'
    · rcases List.mem_append.mp hx1 with hx1 | hxmid
      · rcases List.mem_append.mp hx1 with ha | hx2''
        · exact Or.inl (List.mem_replicate.mp ha).2
        · exact Or.inr (List.mem_singleton.mp hx2'')
      · exact ofFn_two_blocks_mem m x hxmid
    · exact Or.inr (List.mem_singleton.mp hx2')
  · exact Or.inl (List.mem_replicate.mp hx2).2

/-- Every `wPosBlocks k a t m` bargraph has `k` water cells. -/
theorem wPosBlocks_waterCells (k a t : ℕ) (m : Fin (k + 1) → ℕ) :
    waterCellsList (wPosBlocks k a t m) = k := by
  rw [wPosBlocks, waterCellsList_bracket_two (ofFn_two_blocks_mem m)]
  exact ofFn_two_blocks_count_one m

/-- Injectivity of the normal-form parameterization `wPosBlocks`. -/
theorem wPosBlocks_inj {k a₁ t₁ a₂ t₂ : ℕ} {m₁ m₂ : Fin (k + 1) → ℕ}
    (h : wPosBlocks k a₁ t₁ m₁ = wPosBlocks k a₂ t₂ m₂) :
    a₁ = a₂ ∧ t₁ = t₂ ∧ m₁ = m₂ := by
  let mid₁ := (List.ofFn fun i : Fin k ↦ List.replicate (m₁ i.castSucc) 2 ++ [1]).flatten ++
    List.replicate (m₁ (Fin.last k)) 2
  let mid₂ := (List.ofFn fun i : Fin k ↦ List.replicate (m₂ i.castSucc) 2 ++ [1]).flatten ++
    List.replicate (m₂ (Fin.last k)) 2
  have heq1 : List.replicate a₁ 1 ++ ([2] ++ mid₁ ++ [2] ++ List.replicate t₁ 1) =
      List.replicate a₂ 1 ++ ([2] ++ mid₂ ++ [2] ++ List.replicate t₂ 1) := by
    simpa [wPosBlocks, mid₁, mid₂, List.append_assoc] using h
  obtain ⟨ha, hrest⟩ := replicate_one_append_two_inj (Or.inr rfl) (Or.inr rfl) heq1
  have hp1 : ([2] ++ mid₁ ++ [2]).getLast? = some 2 := List.getLast?_concat
  have hp2 : ([2] ++ mid₂ ++ [2]).getLast? = some 2 := List.getLast?_concat
  have hrest' : ([2] ++ mid₁ ++ [2]) ++ List.replicate t₁ 1 =
      ([2] ++ mid₂ ++ [2]) ++ List.replicate t₂ 1 := by
    simpa [List.append_assoc] using hrest
  obtain ⟨hmid_eq, ht⟩ := replicate_one_append_two_suffix_inj hp1 hp2 hrest'
  have hmid_eq' : mid₁ = mid₂ := by
    have h1 : ([2] ++ mid₁) ++ [2] = ([2] ++ mid₂) ++ [2] := by
      simpa [List.append_assoc] using hmid_eq
    exact List.append_cancel_left (List.append_cancel_right h1)
  exact ⟨ha, ht, ofFn_two_blocks_inj k m₁ m₂ hmid_eq'⟩

private lemma wPosBlocks_exists_of_waterCells_pos {n k : ℕ} (hk : 1 ≤ k) (c : WSet n k) :
    ∃ p : ℕ × ℕ × (Fin (k + 1) → ℕ),
      c.1.toComposition.blocks = wPosBlocks k p.1 p.2.1 p.2.2 := by
  rcases list_bracket_decomp (fun _ h ↦ boundedTwo_mem_one_or_two c.1 h) with
    ⟨_, hno⟩ | ⟨a, t, hat⟩ | ⟨a, t, mid, hmid, hbr⟩
  · have hc := c.2
    rw [waterCells_def, hno, waterCellsList_replicate_one] at hc
    omega
  · have hc := c.2
    rw [waterCells_def, hat, waterCellsList_single_two] at hc
    omega
  · have hcount : mid.count 1 = k := by
      have hc := c.2
      rw [waterCells_def, hbr, waterCellsList_bracket_two hmid] at hc
      exact hc
    obtain ⟨m, hm⟩ := list_count_one_pos_decomp hmid k hcount
    refine ⟨(a, t, m), ?_⟩
    rw [hbr, hm]
    rfl

/-- Normal-form equivalence for `W(n, k)` with `k ≥ 1`: every composition in `W(n, k)` is
uniquely encoded by leading `1`s (`a`), trailing `1`s (`t`), and `k + 1` multiplicities
`m : Fin (k + 1) → ℕ` of `2`s satisfying `a + t + 2 * ∑ i, m i + (k + 4) = n`. -/
noncomputable def wPosEquiv (n k : ℕ) (hk : 1 ≤ k) :
    WSet n k ≃ {p : ℕ × ℕ × (Fin (k + 1) → ℕ) //
      p.1 + p.2.1 + 2 * (∑ i : Fin (k + 1), p.2.2 i) + (k + 4) = n} where
  toFun c :=
    let hex := wPosBlocks_exists_of_waterCells_pos hk c
    let p := Classical.choose hex
    ⟨p, by
      have hp := Classical.choose_spec hex
      have hs := c.1.toComposition.blocks_sum
      rw [hp, wPosBlocks_sum] at hs
      exact hs⟩
  invFun p :=
    ⟨mkBoundedTwo (wPosBlocks k p.1.1 p.1.2.1 p.1.2.2) (wPosBlocks_mem k p.1.1 p.1.2.1 p.1.2.2)
      (wPosBlocks_sum k p.1.1 p.1.2.1 p.1.2.2 ▸ p.2),
      by
        rw [waterCells_def, blocks_mkBoundedTwo]
        exact wPosBlocks_waterCells k p.1.1 p.1.2.1 p.1.2.2⟩
  left_inv c := by
    apply Subtype.ext
    apply BoundedComposition.ext_blocks
    simp only [blocks_mkBoundedTwo]
    exact (Classical.choose_spec (wPosBlocks_exists_of_waterCells_pos hk c)).symm
  right_inv p := by
    rcases p with ⟨⟨a, t, m⟩, hsum⟩
    dsimp only
    simp only [Subtype.mk.injEq]
    let c' : WSet n k :=
      ⟨mkBoundedTwo (n := n) (wPosBlocks k a t m) (wPosBlocks_mem k a t m)
        (wPosBlocks_sum k a t m ▸ hsum),
        by rw [waterCells_def, blocks_mkBoundedTwo]; exact wPosBlocks_waterCells k a t m⟩
    set q := Classical.choose (wPosBlocks_exists_of_waterCells_pos hk c')
    have hq_raw := Classical.choose_spec (wPosBlocks_exists_of_waterCells_pos hk c')
    have hq : wPosBlocks k q.1 q.2.1 q.2.2 = wPosBlocks k a t m := hq_raw.symm
    obtain ⟨ha, ht, hm⟩ := wPosBlocks_inj hq
    exact Prod.ext ha (Prod.ext ht hm)

/-- Inverse evaluation of `wPosEquiv`. -/
@[simp]
theorem wPosEquiv_symm_apply_blocks (n k : ℕ) (hk : 1 ≤ k) (a t : ℕ) (m : Fin (k + 1) → ℕ)
    (hsum : a + t + 2 * (∑ i : Fin (k + 1), m i) + (k + 4) = n) :
    ((wPosEquiv n k hk).symm ⟨(a, t, m), hsum⟩).1.toComposition.blocks = wPosBlocks k a t m :=
  (rfl)

/-- Forward block recovery from `wPosEquiv`. -/
theorem wPosEquiv_apply_blocks {n k : ℕ} (hk : 1 ≤ k) (c : WSet n k) :
    c.1.toComposition.blocks =
      wPosBlocks k (wPosEquiv n k hk c).1.1 (wPosEquiv n k hk c).1.2.1
        (wPosEquiv n k hk c).1.2.2 := by
  have h := (wPosEquiv n k hk).symm_apply_apply c
  conv_lhs => rw [← h]
  rcases hq : wPosEquiv n k hk c with ⟨⟨a, t, m⟩, hsum⟩
  exact wPosEquiv_symm_apply_blocks n k hk a t m hsum

/-- For `k ≥ 1` and `n < k + 4`, there are no compositions in `C₁₂(n)` with `k` water cells. -/
theorem w_eq_zero_of_lt {n k : ℕ} (hk : 1 ≤ k) (hn : n < k + 4) : w n k = 0 := by
  rw [w_def, Fintype.card_eq_zero_iff]
  refine ⟨fun c ↦ ?_⟩
  obtain ⟨p, hp⟩ := (wPosEquiv n k hk) c
  omega

end Papers.arxiv_2412_11528
