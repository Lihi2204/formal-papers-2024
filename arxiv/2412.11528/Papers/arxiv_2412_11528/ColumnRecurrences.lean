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

public import Papers.arxiv_2412_11528.NormalForms

import Mathlib.Tactic.FinCases

/-!
# Cross-Column Recurrences for $w(n, k)$

This module formalizes the cross-column combinatorial recurrences for `w(n, k)` in Section 2.1
of Hopkins and Tangboonduangjit (`arXiv:2412.11528`, under standard Lean axioms):

- **Theorem `wc1`**: explicit combinatorial equivalence `wOneStepEquiv` between `W(n, 1)` and
  `W(n - 2, 1) ⊕ {c ∈ W(n - 3, 0) | c ≠ (1^{n-3})}` for `n ≥ 5`, deducing
  `w(n, 1) = w(n - 2, 1) + w(n - 3, 0) - 1` (`w_col_one_rec`, `w_col_one_rec_int`), together
  with block-level action lemmas (`wOneStepEquiv_symm_inl_blocks`,
  `wOneStepEquiv_symm_inr_blocks`).
- **Table `wc1ex`**: concrete verification of all `8` correspondences for `n = 8` (`table_wc1ex`).
- **Theorem `wc2`**: explicit combinatorial equivalence `wPosStepEquiv` between `W(n, k)` and
  `W(n - 1, k - 1) ⊕ W(n - 2, k)` for `k ≥ 2` and `n ≥ 6`, deducing
  `w(n, k) = w(n - 1, k - 1) + w(n - 2, k)` (`w_col_rec`), together with block-level action
  lemmas (`wPosStepEquiv_symm_inl_blocks`, `wPosStepEquiv_symm_inr_blocks`).
- **Table `wc2ex`**: concrete verification of all `7` correspondences for `n = 9`, `k = 3`
  (`table_wc2ex`).

## Main declarations

- `Papers.arxiv_2412_11528.mkWSet`, `Papers.arxiv_2412_11528.mkWSet_def`,
  `Papers.arxiv_2412_11528.blocks_mkWSet`
- `Papers.arxiv_2412_11528.wOneStepEquiv`,
  `Papers.arxiv_2412_11528.wOneStepEquiv_symm_inl_blocks`,
  `Papers.arxiv_2412_11528.wOneStepEquiv_symm_inr_blocks`,
  `Papers.arxiv_2412_11528.w_col_one_rec`, `Papers.arxiv_2412_11528.w_col_one_rec_int`,
  `Papers.arxiv_2412_11528.table_wc1ex`
- `Papers.arxiv_2412_11528.wPosStepEquiv`,
  `Papers.arxiv_2412_11528.wPosStepEquiv_symm_inl_blocks`,
  `Papers.arxiv_2412_11528.wPosStepEquiv_symm_inr_blocks`,
  `Papers.arxiv_2412_11528.w_col_rec`, `Papers.arxiv_2412_11528.table_wc2ex`

## Source correspondence

- `HopTang25.tex`, Section 2.1 (`lines 364–435`): Theorems `wc1`
  and `wc2`, Tables `wc1ex` and `wc2ex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_11528

open Combinatorics

/-! ### 1. Shared Normal-Form and Block-Splitting Helpers -/

/-- Construct an element of `WSet n k` from a validated `{1, 2}`-list of sum `n` and `k` water
cells. -/
@[expose] def mkWSet {n k : ℕ} (l : List ℕ) (hl : ∀ b ∈ l, b = 1 ∨ b = 2) (hsum : l.sum = n)
    (hw : waterCellsList l = k) : WSet n k :=
  ⟨mkBoundedTwo l hl hsum, by rw [waterCells_def, blocks_mkBoundedTwo]; exact hw⟩

/-- Unfolding formula for `mkWSet`. -/
theorem mkWSet_def {n k : ℕ} (l : List ℕ) (hl : ∀ b ∈ l, b = 1 ∨ b = 2) (hsum : l.sum = n)
    (hw : waterCellsList l = k) :
    mkWSet l hl hsum hw =
      ⟨mkBoundedTwo l hl hsum, by rw [waterCells_def, blocks_mkBoundedTwo]; exact hw⟩ :=
  rfl

/-- Block list of a water-cell composition constructed via `mkWSet`. -/
@[simp]
theorem blocks_mkWSet {n k : ℕ} (l : List ℕ) (hl : ∀ b ∈ l, b = 1 ∨ b = 2) (hsum : l.sum = n)
    (hw : waterCellsList l = k) :
    (mkWSet l hl hsum hw).1.toComposition.blocks = l :=
  rfl

private noncomputable def mkWZero {n : ℕ} (a b t : ℕ) (hsum : a + 2 * (b + 1) + t = n) :
    WSet n 0 :=
  (wZeroEquiv n).symm (Sum.inr ⟨(a, b, t), hsum⟩)

private lemma wZeroEquiv_mkWZero {n : ℕ} (a b t : ℕ) (hsum : a + 2 * (b + 1) + t = n) :
    wZeroEquiv n (mkWZero a b t hsum) = Sum.inr ⟨(a, b, t), hsum⟩ :=
  (wZeroEquiv n).apply_symm_apply _

private lemma mkWZero_ne_ones {n a b t : ℕ} (hsum : a + 2 * (b + 1) + t = n) :
    (mkWZero a b t hsum).1 ≠ BoundedComposition.ones n 2 := by
  intro h
  have h2 := (wZeroEquiv_eq_inl_iff (mkWZero a b t hsum)).mpr h
  rw [wZeroEquiv_mkWZero] at h2
  cases h2

private noncomputable def wZeroToTriple {n : ℕ} {c : WSet n 0}
    (hc : c.1 ≠ BoundedComposition.ones n 2) :
    {p : ℕ × ℕ × ℕ // p.1 + 2 * (p.2.1 + 1) + p.2.2 = n} :=
  match h : wZeroEquiv n c with
  | Sum.inl () => False.elim (hc ((wZeroEquiv_eq_inl_iff c).mp h))
  | Sum.inr p => p

private lemma wZeroToTriple_eq_of_apply {n : ℕ} {c : WSet n 0}
    (hc : c.1 ≠ BoundedComposition.ones n 2)
    {p : {p : ℕ × ℕ × ℕ // p.1 + 2 * (p.2.1 + 1) + p.2.2 = n}}
    (hp : wZeroEquiv n c = Sum.inr p) :
    wZeroToTriple hc = p := by
  dsimp only [wZeroToTriple]
  split
  · rename_i h1; rw [hp] at h1; cases h1
  · rename_i q h1; rw [hp] at h1; exact (Sum.inr.inj h1).symm

private noncomputable def mkWPos {n k : ℕ} (hk : 1 ≤ k) (a t : ℕ) (m : Fin (k + 1) → ℕ)
    (hsum : a + t + 2 * (∑ i : Fin (k + 1), m i) + (k + 4) = n) : WSet n k :=
  (wPosEquiv n k hk).symm ⟨(a, t, m), hsum⟩

private lemma wPosEquiv_mkWPos {n k : ℕ} (hk : 1 ≤ k) (a t : ℕ) (m : Fin (k + 1) → ℕ)
    (hsum : a + t + 2 * (∑ i : Fin (k + 1), m i) + (k + 4) = n) :
    wPosEquiv n k hk (mkWPos hk a t m hsum) = ⟨(a, t, m), hsum⟩ :=
  (wPosEquiv n k hk).apply_symm_apply _

private lemma mkWPos_blocks {n k : ℕ} (hk : 1 ≤ k) (a t : ℕ) (m : Fin (k + 1) → ℕ)
    (hsum : a + t + 2 * (∑ i : Fin (k + 1), m i) + (k + 4) = n) :
    (mkWPos hk a t m hsum).1.toComposition.blocks = wPosBlocks k a t m :=
  wPosEquiv_symm_apply_blocks n k hk a t m hsum

private lemma two_head_append_inj {p₁ p₂ s₁ s₂ : List ℕ}
    (hp₁ : p₁.head? = some 2) (hp₂ : p₂.head? = some 2)
    (hs₁ : 2 ∉ s₁) (hs₂ : 2 ∉ s₂) (heq : s₁ ++ p₁ = s₂ ++ p₂) :
    s₁ = s₂ ∧ p₁ = p₂ := by
  induction s₁ generalizing s₂ with
  | nil =>
    cases s₂ with
    | nil => exact ⟨rfl, by simpa using heq⟩
    | cons y ys =>
      simp only [List.nil_append, List.cons_append] at heq
      rw [heq] at hp₁
      simp only [List.head?_cons, Option.some.injEq] at hp₁
      exact absurd (hp₁ ▸ List.mem_cons_self) hs₂
  | cons x xs ih =>
    cases s₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append] at heq
      rw [← heq] at hp₂
      simp only [List.head?_cons, Option.some.injEq] at hp₂
      exact absurd (hp₂ ▸ List.mem_cons_self) hs₁
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨hxs, hp⟩ := ih (fun h ↦ hs₁ (by simp [h])) (fun h ↦ hs₂ (by simp [h])) heq.2
      exact ⟨by rw [heq.1, hxs], hp⟩

private lemma split_last_two_unique {p₁ p₂ s₁ s₂ : List ℕ}
    (hp₁ : p₁.getLast? = some 2) (hp₂ : p₂.getLast? = some 2)
    (hs₁ : 2 ∉ s₁) (hs₂ : 2 ∉ s₂) (heq : p₁ ++ s₁ = p₂ ++ s₂) :
    p₁ = p₂ ∧ s₁ = s₂ := by
  have hrev := congrArg List.reverse heq
  simp only [List.reverse_append] at hrev
  have hr₁ : p₁.reverse.head? = some 2 := by rwa [← List.head?_reverse] at hp₁
  have hr₂ : p₂.reverse.head? = some 2 := by rwa [← List.head?_reverse] at hp₂
  obtain ⟨hs, hp⟩ := two_head_append_inj hr₁ hr₂ (by simpa using hs₁) (by simpa using hs₂) hrev
  exact ⟨List.reverse_injective hp, List.reverse_injective hs⟩

/-! ### 2. Column-1 Recurrence (`wc1`) and Table (`wc1ex`) -/

private lemma wPosBlocks_one_eq (a t b r : ℕ) :
    wPosBlocks 1 a t ![b, r] =
      (List.replicate a 1 ++ [2] ++ List.replicate b 2) ++ [1] ++
        (List.replicate r 2 ++ [2] ++ List.replicate t 1) := by
  rw [wPosBlocks_def, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil]
  simp [List.append_assoc]

private lemma prefix_split_one_lt {a c : ℕ} {pre suf rest : List ℕ} (h2 : 2 ∈ pre)
    (heq : pre ++ 1 :: suf = (List.replicate a 1 ++ List.replicate c 2) ++ 1 :: rest) :
    ¬ pre.length < (List.replicate a 1 ++ List.replicate c 2).length := by
  intro hlt
  let P := List.replicate a 1 ++ List.replicate c 2
  have htake : pre = P.take pre.length := by
    have ht := congrArg (List.take pre.length) heq
    have hL : (pre ++ 1 :: suf).take pre.length = pre := by simp
    have hR : (P ++ 1 :: rest).take pre.length = P.take pre.length :=
      List.take_append_of_le_length (le_of_lt hlt)
    exact hL.symm.trans (ht.trans hR)
  have ha : a ≤ pre.length := by
    by_contra hlt_a
    have hpre_sub : pre = List.replicate pre.length 1 := by
      rw [htake]
      change (List.replicate a 1 ++ List.replicate c 2).take pre.length = _
      rw [List.take_append_of_le_length (by simp; omega), List.take_replicate]
      simp [Nat.min_eq_left (by omega : pre.length ≤ a)]
    rw [hpre_sub] at h2
    have := (List.mem_replicate.mp h2).2
    omega
  have hidx1 : (pre ++ 1 :: suf)[pre.length]? = some 1 := by
    rw [List.getElem?_append_right le_rfl]; simp
  have hidx2 : (P ++ 1 :: rest)[pre.length]? = some 2 := by
    rw [List.getElem?_append_left hlt, List.getElem?_append_right (by simpa using ha),
      List.getElem?_replicate]
    simp only [List.length_append, List.length_replicate] at hlt
    rw [List.length_replicate, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
  rw [heq, hidx2] at hidx1
  cases hidx1

private lemma wOne_unique_split {a t b r : ℕ} {pre post : List ℕ}
    (h2l : 2 ∈ pre) (h2r : 2 ∈ post)
    (heq : pre ++ [1] ++ post = wPosBlocks 1 a t ![b, r]) :
    pre = List.replicate a 1 ++ [2] ++ List.replicate b 2 ∧
      post = List.replicate r 2 ++ [2] ++ List.replicate t 1 := by
  let P := List.replicate a 1 ++ List.replicate (b + 1) 2
  let Q := List.replicate (r + 1) 2 ++ List.replicate t 1
  have hP_eq : P = List.replicate a 1 ++ [2] ++ List.replicate b 2 := by
    simp [P, List.replicate_succ, List.append_assoc]
  have hQ_eq : Q = List.replicate r 2 ++ [2] ++ List.replicate t 1 := by
    simp [Q, List.replicate_succ', List.append_assoc]
  have heq' : pre ++ 1 :: post = P ++ 1 :: Q := by
    simpa [hP_eq, hQ_eq, wPosBlocks_one_eq, List.append_assoc] using heq
  have hnot_lt1 : ¬ pre.length < P.length := prefix_split_one_lt h2l heq'
  have heq_rev : post.reverse ++ 1 :: pre.reverse =
      (List.replicate t 1 ++ List.replicate (r + 1) 2) ++ 1 :: P.reverse := by
    simpa [Q, List.reverse_append, List.append_assoc] using congrArg List.reverse heq'
  have hnot_lt2 : ¬ post.length < Q.length := by
    have h := prefix_split_one_lt (by simpa using h2r) heq_rev
    simp only [List.length_reverse, List.length_append, List.length_replicate] at h
    simp only [Q, List.length_append, List.length_replicate]; omega
  have hlen_eq := congrArg List.length heq'
  simp only [List.length_append, List.length_cons] at hlen_eq
  have hlen : pre.length = P.length := by omega
  have htake := congrArg (List.take P.length) heq'
  have hL1 : (pre ++ 1 :: post).take P.length = pre := by rw [← hlen]; simp
  have hR1 : (P ++ 1 :: Q).take P.length = P := by simp
  have hdrop := congrArg (List.drop (P.length + 1)) heq'
  have hL2 : (pre ++ 1 :: post).drop (P.length + 1) = post := by
    rw [← hlen, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]; simp
  have hR2 : (P ++ 1 :: Q).drop (P.length + 1) = Q := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]; simp
  exact ⟨hL1.symm.trans (htake.trans (hR1.trans hP_eq)),
    hL2.symm.trans (hdrop.trans (hR2.trans hQ_eq))⟩

private noncomputable def wOneStepToAux (n a t : ℕ) (m : Fin 2 → ℕ)
    (hsum : a + t + 2 * (∑ i : Fin 2, m i) + (1 + 4) = n) :
    WSet (n - 2) 1 ⊕ {c : WSet (n - 3) 0 // c.1 ≠ BoundedComposition.ones (n - 3) 2} :=
  match hm1 : m 1 with
  | 0 =>
    have hsum' : a + 2 * (m 0 + 1) + t = n - 3 := by rw [Fin.sum_univ_two, hm1] at hsum; omega
    Sum.inr ⟨mkWZero a (m 0) t hsum', mkWZero_ne_ones hsum'⟩
  | r + 1 =>
    have hsum' : a + t + 2 * (∑ i : Fin 2, (![m 0, r] : Fin 2 → ℕ) i) + (1 + 4) = n - 2 := by
      rw [Fin.sum_univ_two] at hsum ⊢; rw [hm1] at hsum; simp; omega
    Sum.inl (mkWPos le_rfl a t ![m 0, r] hsum')

private lemma wOneStepToAux_zero {n a t : ℕ} {m : Fin 2 → ℕ}
    (hsum : a + t + 2 * (∑ i : Fin 2, m i) + (1 + 4) = n) (hm1 : m 1 = 0)
    (hsum' : a + 2 * (m 0 + 1) + t = n - 3) :
    wOneStepToAux n a t m hsum = Sum.inr ⟨mkWZero a (m 0) t hsum', mkWZero_ne_ones hsum'⟩ := by
  dsimp only [wOneStepToAux]; split
  · rfl
  · rename_i hm_eq; omega

private lemma wOneStepToAux_succ {n a t : ℕ} {m : Fin 2 → ℕ}
    (hsum : a + t + 2 * (∑ i : Fin 2, m i) + (1 + 4) = n) {r : ℕ} (hm1 : m 1 = r + 1)
    (hsum' : a + t + 2 * (∑ i : Fin 2, (![m 0, r] : Fin 2 → ℕ) i) + (1 + 4) = n - 2) :
    wOneStepToAux n a t m hsum = Sum.inl (mkWPos le_rfl a t ![m 0, r] hsum') := by
  dsimp only [wOneStepToAux]; split
  · rename_i hm_eq; omega
  · rename_i r' hm_eq
    have hr : r' = r := by omega
    subst hr
    rfl

private noncomputable def wOneStepInv (n : ℕ) (hn : 5 ≤ n) :
    WSet (n - 2) 1 ⊕ {c : WSet (n - 3) 0 // c.1 ≠ BoundedComposition.ones (n - 3) 2} →
      WSet n 1
  | Sum.inl c =>
    match wPosEquiv (n - 2) 1 le_rfl c with
    | ⟨(a, t, m), hsum⟩ =>
      have hsum' : a + t + 2 * (∑ i : Fin 2, (![m 0, m 1 + 1] : Fin 2 → ℕ) i) + (1 + 4) = n := by
        dsimp only at hsum; rw [Fin.sum_univ_two] at hsum ⊢; simp; omega
      mkWPos le_rfl a t ![m 0, m 1 + 1] hsum'
  | Sum.inr ⟨_, hc⟩ =>
    match wZeroToTriple hc with
    | ⟨(a, b, t), hsum⟩ =>
      have hsum' : a + t + 2 * (∑ i : Fin 2, (![b, 0] : Fin 2 → ℕ) i) + (1 + 4) = n := by
        dsimp only at hsum; rw [Fin.sum_univ_two]; simp; omega
      mkWPos le_rfl a t ![b, 0] hsum'

/-- Combinatorial bijection for the first-column recurrence: for `n ≥ 5`,
`W(n, 1) ≃ W(n - 2, 1) ⊕ {c ∈ W(n - 3, 0) | c ≠ (1^{n-3})}`. -/
noncomputable def wOneStepEquiv (n : ℕ) (hn : 5 ≤ n) :
    WSet n 1 ≃
      WSet (n - 2) 1 ⊕ {c : WSet (n - 3) 0 // c.1 ≠ BoundedComposition.ones (n - 3) 2} where
  toFun c :=
    let p := wPosEquiv n 1 le_rfl c
    wOneStepToAux n p.1.1 p.1.2.1 p.1.2.2 p.2
  invFun := wOneStepInv n hn
  left_inv c := by
    dsimp only
    rcases hp : wPosEquiv n 1 le_rfl c with ⟨⟨a, t, m⟩, hsum⟩
    dsimp only at hsum
    cases hm1 : m 1 with
    | zero =>
      have hsum' : a + 2 * (m 0 + 1) + t = n - 3 := by rw [Fin.sum_univ_two, hm1] at hsum; omega
      rw [wOneStepToAux_zero hsum hm1 hsum']
      dsimp only [wOneStepInv]
      rw [wZeroToTriple_eq_of_apply _ (wZeroEquiv_mkWZero a (m 0) t hsum')]
      apply (wPosEquiv n 1 le_rfl).injective
      rw [wPosEquiv_mkWPos, hp]
      exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (by ext i; fin_cases i <;> simp [hm1])))
    | succ r =>
      have hsum' : a + t + 2 * (∑ i : Fin 2, (![m 0, r] : Fin 2 → ℕ) i) + (1 + 4) = n - 2 := by
        rw [Fin.sum_univ_two, hm1] at hsum; rw [Fin.sum_univ_two]; simp; omega
      rw [wOneStepToAux_succ hsum hm1 hsum']
      dsimp only [wOneStepInv]
      rw [wPosEquiv_mkWPos]
      apply (wPosEquiv n 1 le_rfl).injective
      rw [wPosEquiv_mkWPos, hp]
      exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (by ext i; fin_cases i <;> simp [hm1])))
  right_inv x := by
    rcases x with c | ⟨c, hc⟩
    · rcases hp : wPosEquiv (n - 2) 1 le_rfl c with ⟨⟨a, t, m⟩, hsum⟩
      dsimp only at hsum
      dsimp only [wOneStepInv]
      rw [hp]
      dsimp only
      rw [wPosEquiv_mkWPos]
      dsimp only
      have hm1 : (![m 0, m 1 + 1] : Fin 2 → ℕ) 1 = m 1 + 1 := rfl
      have hsum' : a + t + 2 * (∑ i : Fin 2, (![m 0, m 1 + 1] : Fin 2 → ℕ) i) + (1 + 4) = n := by
        rw [Fin.sum_univ_two] at hsum ⊢; simp; omega
      have hsum'' : a + t + 2 * (∑ i : Fin 2,
          (![(![m 0, m 1 + 1] : Fin 2 → ℕ) 0, m 1] : Fin 2 → ℕ) i) + (1 + 4) = n - 2 := by
        rw [Fin.sum_univ_two] at hsum ⊢; simp; omega
      rw [wOneStepToAux_succ hsum' hm1 hsum'']
      congr 1
      apply (wPosEquiv (n - 2) 1 le_rfl).injective
      rw [wPosEquiv_mkWPos, hp]
      exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (by ext i; fin_cases i <;> simp)))
    · rcases h : wZeroEquiv (n - 3) c with ⟨⟩ | ⟨⟨a, b, t⟩, hsum⟩
      · exact False.elim (hc ((wZeroEquiv_eq_inl_iff c).mp h))
      · dsimp only at hsum
        dsimp only [wOneStepInv]
        rw [wZeroToTriple_eq_of_apply hc h]
        dsimp only
        rw [wPosEquiv_mkWPos]
        dsimp only
        have hm1 : (![b, 0] : Fin 2 → ℕ) 1 = 0 := rfl
        have hsum' : a + t + 2 * (∑ i : Fin 2, (![b, 0] : Fin 2 → ℕ) i) + (1 + 4) = n := by
          rw [Fin.sum_univ_two]; simp; omega
        have hsum'' : a + 2 * ((![b, 0] : Fin 2 → ℕ) 0 + 1) + t = n - 3 := by simpa using hsum
        rw [wOneStepToAux_zero hsum' hm1 hsum'']
        congr 1
        apply Subtype.ext
        apply (wZeroEquiv (n - 3)).injective
        rw [wZeroEquiv_mkWZero, h]
        rfl

/-- Block-list action of `(wOneStepEquiv n hn).symm` on `W(n - 2, 1)`: inserting a `2`
immediately after the unique water cell `1`. -/
theorem wOneStepEquiv_symm_inl_blocks {n : ℕ} (hn : 5 ≤ n) {c : WSet (n - 2) 1}
    {pre post : List ℕ} (h2l : 2 ∈ pre) (h2r : 2 ∈ post)
    (hbl : c.1.toComposition.blocks = pre ++ [1] ++ post) :
    ((wOneStepEquiv n hn).symm (Sum.inl c)).1.toComposition.blocks = pre ++ [1, 2] ++ post := by
  have hc_blocks := wPosEquiv_apply_blocks le_rfl c
  rcases hp : wPosEquiv (n - 2) 1 le_rfl c with ⟨⟨a, t, m⟩, hsum⟩
  rw [hp] at hc_blocks
  dsimp only at hc_blocks
  have hm_eq : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
  rw [hm_eq, hbl] at hc_blocks
  obtain ⟨hpre, hpost⟩ := wOne_unique_split h2l h2r hc_blocks
  change (wOneStepInv n hn (Sum.inl c)).1.toComposition.blocks = pre ++ [1, 2] ++ post
  dsimp only [wOneStepInv]
  rw [hp]
  dsimp only
  rw [mkWPos_blocks, wPosBlocks_one_eq, hpre, hpost, List.replicate_succ]
  simp [List.append_assoc]

/-- Block-list action of `(wOneStepEquiv n hn).symm` on `W(n - 3, 0) \ {(1^{n-3})}`: appending
`[1, 2]` immediately after the last `2`. -/
theorem wOneStepEquiv_symm_inr_blocks {n : ℕ} (hn : 5 ≤ n)
    {c : {c : WSet (n - 3) 0 // c.1 ≠ BoundedComposition.ones (n - 3) 2}}
    {pre post : List ℕ} (hno2 : 2 ∉ post)
    (hbl : c.1.1.toComposition.blocks = pre ++ [2] ++ post) :
    ((wOneStepEquiv n hn).symm (Sum.inr c)).1.toComposition.blocks =
      pre ++ [2, 1, 2] ++ post := by
  rcases c with ⟨c, hc⟩
  dsimp only at hbl
  rcases h : wZeroEquiv (n - 3) c with ⟨⟩ | ⟨⟨a, b, t⟩, hsum⟩
  · exact False.elim (hc ((wZeroEquiv_eq_inl_iff c).mp h))
  · have hc_blocks := wZeroEquiv_apply_inr_blocks h
    dsimp only at hc_blocks
    rw [hbl] at hc_blocks
    have hzero : wZeroBlocks a b t = (List.replicate a 1 ++ List.replicate b 2) ++ [2] ++
        List.replicate t 1 := by
      rw [wZeroBlocks_def, List.replicate_succ']
      simp [List.append_assoc]
    rw [hzero] at hc_blocks
    have hp₁ : (pre ++ [2]).getLast? = some 2 := List.getLast?_concat
    have hp₂ : ((List.replicate a 1 ++ List.replicate b 2) ++ [2]).getLast? = some 2 :=
      List.getLast?_concat
    have hno2_t : 2 ∉ List.replicate t 1 := fun ht ↦ by
      have := (List.mem_replicate.mp ht).2; omega
    have heq' : (pre ++ [2]) ++ post =
        ((List.replicate a 1 ++ List.replicate b 2) ++ [2]) ++ List.replicate t 1 := by
      simpa [List.append_assoc] using hc_blocks
    obtain ⟨hpre2, hpost⟩ := split_last_two_unique hp₁ hp₂ hno2 hno2_t heq'
    have hpre : pre = List.replicate a 1 ++ List.replicate b 2 := List.append_cancel_right hpre2
    change (wOneStepInv n hn (Sum.inr ⟨c, hc⟩)).1.toComposition.blocks = pre ++ [2, 1, 2] ++ post
    dsimp only [wOneStepInv]
    rw [wZeroToTriple_eq_of_apply hc h]
    dsimp only
    have h2b : [2] ++ List.replicate b 2 = List.replicate b 2 ++ [2] := by
      rw [List.singleton_append, ← List.replicate_succ, List.replicate_succ']
    rw [mkWPos_blocks, wPosBlocks_one_eq, hpre, hpost]
    simp only [List.replicate_zero, List.nil_append]
    rw [List.append_assoc (List.replicate a 1), h2b]
    simp [List.append_assoc]

private lemma wOneStepEquiv_symm_inl_eq {n : ℕ} (hn : 5 ≤ n) (c : WSet (n - 2) 1)
    (l : List ℕ) (hl : ∀ b ∈ l, b = 1 ∨ b = 2) (hsum : l.sum = n) (hw : waterCellsList l = 1)
    {pre post : List ℕ} (h2l : 2 ∈ pre) (h2r : 2 ∈ post)
    (hbl : c.1.toComposition.blocks = pre ++ [1] ++ post)
    (hl_eq : pre ++ [1, 2] ++ post = l) :
    (wOneStepEquiv n hn).symm (Sum.inl c) = mkWSet l hl hsum hw := by
  apply Subtype.ext
  apply BoundedComposition.ext_blocks
  rw [wOneStepEquiv_symm_inl_blocks hn h2l h2r hbl, hl_eq, blocks_mkWSet]

private lemma wOneStepEquiv_symm_inr_eq {n : ℕ} (hn : 5 ≤ n)
    (c : {c : WSet (n - 3) 0 // c.1 ≠ BoundedComposition.ones (n - 3) 2})
    (l : List ℕ) (hl : ∀ b ∈ l, b = 1 ∨ b = 2) (hsum : l.sum = n) (hw : waterCellsList l = 1)
    {pre post : List ℕ} (hno2 : 2 ∉ post)
    (hbl : c.1.1.toComposition.blocks = pre ++ [2] ++ post)
    (hl_eq : pre ++ [2, 1, 2] ++ post = l) :
    (wOneStepEquiv n hn).symm (Sum.inr c) = mkWSet l hl hsum hw := by
  apply Subtype.ext
  apply BoundedComposition.ext_blocks
  rw [wOneStepEquiv_symm_inr_blocks hn hno2 hbl, hl_eq, blocks_mkWSet]

/-- First-column recurrence: `w(n, 1) = w(n - 2, 1) + w(n - 3, 0) - 1` for all `n ≥ 5`. -/
theorem w_col_one_rec {n : ℕ} (hn : 5 ≤ n) :
    w n 1 = w (n - 2) 1 + w (n - 3) 0 - 1 := by
  have hcard := Fintype.card_congr (wOneStepEquiv n hn)
  rw [Fintype.card_sum, ← w_def, ← w_def] at hcard
  let onesW : WSet (n - 3) 0 :=
    ⟨BoundedComposition.ones (n - 3) 2, by
      rw [waterCells_def, BoundedComposition.toComposition_ones, Composition.ones_blocks]
      exact waterCellsList_replicate_one (n - 3)⟩
  let eSub : {c : WSet (n - 3) 0 // c.1 ≠ BoundedComposition.ones (n - 3) 2} ⊕ Unit ≃
      WSet (n - 3) 0 :=
    { toFun := fun | Sum.inl c => c.1 | Sum.inr () => onesW
      invFun := fun c ↦
        if hc : c.1 = BoundedComposition.ones (n - 3) 2 then Sum.inr () else Sum.inl ⟨c, hc⟩
      left_inv := fun | Sum.inl ⟨c, hc⟩ => by simp [hc] | Sum.inr () => by simp [onesW]
      right_inv := fun c ↦ by
        by_cases hc : c.1 = BoundedComposition.ones (n - 3) 2
        · simp only [hc, ↓reduceDIte]; exact Subtype.ext hc.symm
        · simp [hc] }
  have hsub := Fintype.card_congr eSub
  rw [Fintype.card_sum, Fintype.card_unit, ← w_def] at hsub
  omega

/-- Integer form of the first-column recurrence:
`(w n 1 : ℤ) = (w (n - 2) 1 : ℤ) + (w (n - 3) 0 : ℤ) - 1` for all `n ≥ 5`. -/
theorem w_col_one_rec_int {n : ℕ} (hn : 5 ≤ n) :
    (w n 1 : ℤ) = (w (n - 2) 1 : ℤ) + (w (n - 3) 0 : ℤ) - 1 := by
  have h := congrArg (Nat.cast (R := ℤ)) (w_col_one_rec hn)
  have hpos : 1 ≤ w (n - 3) 0 := by
    rw [w_def]
    exact Fintype.card_pos_iff.mpr ⟨⟨BoundedComposition.ones (n - 3) 2, by
      rw [waterCells_def, BoundedComposition.toComposition_ones, Composition.ones_blocks]
      exact waterCellsList_replicate_one (n - 3)⟩⟩
  omega

/-- Concrete `n = 8` verification of all `8` correspondences in the `wc1ex` bijection table
between `{W(5, 0) \ (1^5)} ∪ W(6, 1)` and `W(8, 1)`. -/
theorem table_wc1ex :
    let e := (wOneStepEquiv 8 (by decide)).symm
    e (Sum.inr ⟨mkWSet [2, 2, 1] (by decide) (by decide) (by decide), by
        rw [ne_eq, BoundedComposition.ext_blocks_iff]; decide⟩) =
      mkWSet [2, 2, 1, 2, 1] (by decide) (by decide) (by decide) ∧
    e (Sum.inr ⟨mkWSet [2, 1, 1, 1] (by decide) (by decide) (by decide), by
        rw [ne_eq, BoundedComposition.ext_blocks_iff]; decide⟩) =
      mkWSet [2, 1, 2, 1, 1, 1] (by decide) (by decide) (by decide) ∧
    e (Sum.inr ⟨mkWSet [1, 2, 2] (by decide) (by decide) (by decide), by
        rw [ne_eq, BoundedComposition.ext_blocks_iff]; decide⟩) =
      mkWSet [1, 2, 2, 1, 2] (by decide) (by decide) (by decide) ∧
    e (Sum.inr ⟨mkWSet [1, 2, 1, 1] (by decide) (by decide) (by decide), by
        rw [ne_eq, BoundedComposition.ext_blocks_iff]; decide⟩) =
      mkWSet [1, 2, 1, 2, 1, 1] (by decide) (by decide) (by decide) ∧
    e (Sum.inr ⟨mkWSet [1, 1, 2, 1] (by decide) (by decide) (by decide), by
        rw [ne_eq, BoundedComposition.ext_blocks_iff]; decide⟩) =
      mkWSet [1, 1, 2, 1, 2, 1] (by decide) (by decide) (by decide) ∧
    e (Sum.inr ⟨mkWSet [1, 1, 1, 2] (by decide) (by decide) (by decide), by
        rw [ne_eq, BoundedComposition.ext_blocks_iff]; decide⟩) =
      mkWSet [1, 1, 1, 2, 1, 2] (by decide) (by decide) (by decide) ∧
    e (Sum.inl (mkWSet [2, 1, 2, 1] (by decide) (by decide) (by decide))) =
      mkWSet [2, 1, 2, 2, 1] (by decide) (by decide) (by decide) ∧
    e (Sum.inl (mkWSet [1, 2, 1, 2] (by decide) (by decide) (by decide))) =
      mkWSet [1, 2, 1, 2, 2] (by decide) (by decide) (by decide) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wOneStepEquiv_symm_inr_eq (by decide) _ _ _ _ _ (pre := [2]) (post := [1])
      (by decide) rfl (by decide)
  · exact wOneStepEquiv_symm_inr_eq (by decide) _ _ _ _ _ (pre := []) (post := [1, 1, 1])
      (by decide) rfl (by decide)
  · exact wOneStepEquiv_symm_inr_eq (by decide) _ _ _ _ _ (pre := [1, 2]) (post := [])
      (by decide) rfl (by decide)
  · exact wOneStepEquiv_symm_inr_eq (by decide) _ _ _ _ _ (pre := [1]) (post := [1, 1])
      (by decide) rfl (by decide)
  · exact wOneStepEquiv_symm_inr_eq (by decide) _ _ _ _ _ (pre := [1, 1]) (post := [1])
      (by decide) rfl (by decide)
  · exact wOneStepEquiv_symm_inr_eq (by decide) _ _ _ _ _ (pre := [1, 1, 1]) (post := [])
      (by decide) rfl (by decide)
  · exact wOneStepEquiv_symm_inl_eq (by decide) _ _ _ _ _ (pre := [2]) (post := [2, 1])
      (by decide) (by decide) rfl (by decide)
  · exact wOneStepEquiv_symm_inl_eq (by decide) _ _ _ _ _ (pre := [1, 2]) (post := [2])
      (by decide) (by decide) rfl (by decide)

/-! ### 3. General Positive-Column Recurrence (`wc2`) and Table (`wc2ex`) -/

private def dropLastFin {k : ℕ} (hk : 2 ≤ k) (m : Fin (k + 1) → ℕ) :
    Fin ((k - 1) + 1) → ℕ :=
  fun i ↦ m (Fin.cast (by omega) i.castSucc)

private def appendZeroFin {k : ℕ} (hk : 2 ≤ k) (m' : Fin ((k - 1) + 1) → ℕ) :
    Fin (k + 1) → ℕ :=
  Fin.snoc (fun i : Fin k ↦ m' (Fin.cast (by omega) i)) 0

@[simp]
private lemma appendZeroFin_last {k : ℕ} (hk : 2 ≤ k) (m' : Fin ((k - 1) + 1) → ℕ) :
    appendZeroFin hk m' (Fin.last k) = 0 :=
  Fin.snoc_last 0 _

@[simp]
private lemma dropLastFin_appendZeroFin {k : ℕ} (hk : 2 ≤ k) (m' : Fin ((k - 1) + 1) → ℕ) :
    dropLastFin hk (appendZeroFin hk m') = m' := by
  ext i
  change appendZeroFin hk m' (Fin.cast (by omega : (k - 1) + 1 + 1 = k + 1) i.castSucc) = m' i
  rw [show Fin.cast (by omega : (k - 1) + 1 + 1 = k + 1) i.castSucc =
    (Fin.cast (by omega : (k - 1) + 1 = k) i).castSucc from rfl]
  dsimp [appendZeroFin]
  rw [Fin.snoc_castSucc]
  rfl

private lemma appendZeroFin_dropLastFin {k : ℕ} (hk : 2 ≤ k) {m : Fin (k + 1) → ℕ}
    (hm : m (Fin.last k) = 0) :
    appendZeroFin hk (dropLastFin hk m) = m := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [hm]
  | cast j => dsimp [appendZeroFin, dropLastFin]; rw [Fin.snoc_castSucc]

private lemma sum_dropLastFin {k : ℕ} (hk : 2 ≤ k) (m : Fin (k + 1) → ℕ) :
    (∑ i : Fin ((k - 1) + 1), dropLastFin hk m i) + m (Fin.last k) = ∑ i : Fin (k + 1), m i := by
  conv_rhs => rw [Fin.sum_univ_castSucc]
  congr 1
  refine Fintype.sum_equiv (finCongr (by omega : (k - 1) + 1 = k)) (dropLastFin hk m)
    (fun j : Fin k ↦ m j.castSucc) fun i ↦ ?_
  dsimp [dropLastFin]
  congr 1

private lemma sum_appendZeroFin {k : ℕ} (hk : 2 ≤ k) (m' : Fin ((k - 1) + 1) → ℕ) :
    ∑ i : Fin (k + 1), appendZeroFin hk m' i = ∑ i : Fin ((k - 1) + 1), m' i := by
  have h := sum_dropLastFin hk (appendZeroFin hk m')
  rw [dropLastFin_appendZeroFin, appendZeroFin_last, add_zero] at h
  exact h.symm

private lemma sum_update_last {k : ℕ} (m : Fin (k + 1) → ℕ) (v : ℕ) :
    (∑ i : Fin (k + 1), Function.update m (Fin.last k) v i) + m (Fin.last k) =
      (∑ i : Fin (k + 1), m i) + v := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hcongr : (∑ i : Fin k, Function.update m (Fin.last k) v i.castSucc) =
      ∑ i : Fin k, m i.castSucc := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _
  rw [hcongr, Function.update_self]
  omega

private noncomputable def wPosStepToAux (n k a t : ℕ) (hk : 2 ≤ k) (m : Fin (k + 1) → ℕ)
    (hsum : a + t + 2 * (∑ i : Fin (k + 1), m i) + (k + 4) = n) :
    WSet (n - 1) (k - 1) ⊕ WSet (n - 2) k :=
  match hml : m (Fin.last k) with
  | 0 =>
    have hsum' : a + t + 2 * (∑ i : Fin ((k - 1) + 1), dropLastFin hk m i) + ((k - 1) + 4) =
        n - 1 := by
      have hs := sum_dropLastFin hk m; rw [hml, add_zero] at hs; rw [hs]; omega
    Sum.inl (mkWPos (by omega) a t (dropLastFin hk m) hsum')
  | r + 1 =>
    have hsum' : a + t + 2 * (∑ i : Fin (k + 1), Function.update m (Fin.last k) r i) + (k + 4) =
        n - 2 := by
      have hs := sum_update_last m r; rw [hml] at hs; omega
    Sum.inr (mkWPos (by omega) a t (Function.update m (Fin.last k) r) hsum')

private lemma wPosStepToAux_zero {n k a t : ℕ} (hk : 2 ≤ k) {m : Fin (k + 1) → ℕ}
    (hsum : a + t + 2 * (∑ i : Fin (k + 1), m i) + (k + 4) = n) (hml : m (Fin.last k) = 0)
    (hsum' : a + t + 2 * (∑ i : Fin ((k - 1) + 1), dropLastFin hk m i) + ((k - 1) + 4) = n - 1) :
    wPosStepToAux n k a t hk m hsum =
      Sum.inl (mkWPos (by omega) a t (dropLastFin hk m) hsum') := by
  dsimp only [wPosStepToAux]; split
  · rfl
  · rename_i hm_eq; omega

private lemma wPosStepToAux_succ {n k a t : ℕ} (hk : 2 ≤ k) {m : Fin (k + 1) → ℕ}
    (hsum : a + t + 2 * (∑ i : Fin (k + 1), m i) + (k + 4) = n) {r : ℕ}
    (hml : m (Fin.last k) = r + 1)
    (hsum' : a + t + 2 * (∑ i : Fin (k + 1), Function.update m (Fin.last k) r i) + (k + 4) =
      n - 2) :
    wPosStepToAux n k a t hk m hsum =
      Sum.inr (mkWPos (by omega) a t (Function.update m (Fin.last k) r) hsum') := by
  dsimp only [wPosStepToAux]; split
  · rename_i hm_eq; omega
  · rename_i r' hm_eq
    have hr : r' = r := by omega
    subst hr
    rfl

private noncomputable def wPosStepInv (n k : ℕ) (hk : 2 ≤ k) (hn : 6 ≤ n) :
    WSet (n - 1) (k - 1) ⊕ WSet (n - 2) k → WSet n k
  | Sum.inl c =>
    match wPosEquiv (n - 1) (k - 1) (by omega) c with
    | ⟨(a, t, m'), hsum⟩ =>
      have hsum' : a + t + 2 * (∑ i : Fin (k + 1), appendZeroFin hk m' i) + (k + 4) = n := by
        dsimp only at hsum; rw [sum_appendZeroFin]; omega
      mkWPos (by omega) a t (appendZeroFin hk m') hsum'
  | Sum.inr c =>
    match wPosEquiv (n - 2) k (by omega) c with
    | ⟨(a, t, m), hsum⟩ =>
      have hsum' : a + t + 2 * (∑ i : Fin (k + 1),
          Function.update m (Fin.last k) (m (Fin.last k) + 1) i) + (k + 4) = n := by
        dsimp only at hsum; have hs := sum_update_last m (m (Fin.last k) + 1); omega
      mkWPos (by omega) a t (Function.update m (Fin.last k) (m (Fin.last k) + 1)) hsum'

/-- Combinatorial bijection for the positive-column recurrence: for `k ≥ 2` and `n ≥ 6`,
`W(n, k) ≃ W(n - 1, k - 1) ⊕ W(n - 2, k)`. -/
noncomputable def wPosStepEquiv (n k : ℕ) (hk : 2 ≤ k) (hn : 6 ≤ n) :
    WSet n k ≃ WSet (n - 1) (k - 1) ⊕ WSet (n - 2) k where
  toFun c :=
    let p := wPosEquiv n k (by omega) c
    wPosStepToAux n k p.1.1 p.1.2.1 hk p.1.2.2 p.2
  invFun := wPosStepInv n k hk hn
  left_inv c := by
    dsimp only
    rcases hp : wPosEquiv n k (by omega) c with ⟨⟨a, t, m⟩, hsum⟩
    dsimp only at hsum
    cases hml : m (Fin.last k) with
    | zero =>
      have hsum' : a + t + 2 * (∑ i : Fin ((k - 1) + 1), dropLastFin hk m i) + ((k - 1) + 4) =
          n - 1 := by
        have hs := sum_dropLastFin hk m; rw [hml, add_zero] at hs; rw [hs]; omega
      rw [wPosStepToAux_zero hk hsum hml hsum']
      dsimp only [wPosStepInv]
      rw [wPosEquiv_mkWPos]
      apply (wPosEquiv n k (by omega)).injective
      rw [wPosEquiv_mkWPos, hp]
      exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (appendZeroFin_dropLastFin hk hml)))
    | succ r =>
      have hsum' : a + t + 2 * (∑ i : Fin (k + 1), Function.update m (Fin.last k) r i) + (k + 4) =
          n - 2 := by
        have hs := sum_update_last m r; rw [hml] at hs; omega
      rw [wPosStepToAux_succ hk hsum hml hsum']
      dsimp only [wPosStepInv]
      rw [wPosEquiv_mkWPos]
      apply (wPosEquiv n k (by omega)).injective
      rw [wPosEquiv_mkWPos, hp]
      refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
      simp only [Function.update_self, Function.update_idem]
      rw [← hml, Function.update_eq_self]
  right_inv x := by
    rcases x with c | c
    · rcases hp : wPosEquiv (n - 1) (k - 1) (by omega) c with ⟨⟨a, t, m'⟩, hsum⟩
      dsimp only at hsum
      dsimp only [wPosStepInv]
      rw [hp]
      dsimp only
      rw [wPosEquiv_mkWPos]
      dsimp only
      have hml : appendZeroFin hk m' (Fin.last k) = 0 := appendZeroFin_last hk m'
      have hsum' : a + t + 2 * (∑ i : Fin (k + 1), appendZeroFin hk m' i) + (k + 4) = n := by
        rw [sum_appendZeroFin]; omega
      have hsum'' : a + t + 2 * (∑ i : Fin ((k - 1) + 1),
          dropLastFin hk (appendZeroFin hk m') i) + ((k - 1) + 4) = n - 1 := by simpa using hsum
      rw [wPosStepToAux_zero hk hsum' hml hsum'']
      congr 1
      apply (wPosEquiv (n - 1) (k - 1) (by omega)).injective
      rw [wPosEquiv_mkWPos, hp]
      exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (dropLastFin_appendZeroFin hk m')))
    · rcases hp : wPosEquiv (n - 2) k (by omega) c with ⟨⟨a, t, m⟩, hsum⟩
      dsimp only at hsum
      dsimp only [wPosStepInv]
      rw [hp]
      dsimp only
      rw [wPosEquiv_mkWPos]
      dsimp only
      have hml : Function.update m (Fin.last k) (m (Fin.last k) + 1) (Fin.last k) =
          m (Fin.last k) + 1 := Function.update_self _ _ _
      have hsum' : a + t + 2 * (∑ i : Fin (k + 1),
          Function.update m (Fin.last k) (m (Fin.last k) + 1) i) + (k + 4) = n := by
        have hs := sum_update_last m (m (Fin.last k) + 1); omega
      have hsum'' : a + t + 2 * (∑ i : Fin (k + 1), Function.update
          (Function.update m (Fin.last k) (m (Fin.last k) + 1)) (Fin.last k)
          (m (Fin.last k)) i) + (k + 4) = n - 2 := by
        simpa [Function.update_idem] using hsum
      rw [wPosStepToAux_succ hk hsum' hml hsum'']
      congr 1
      apply (wPosEquiv (n - 2) k (by omega)).injective
      rw [wPosEquiv_mkWPos, hp]
      exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (by simp [Function.update_idem])))

private lemma wPosBlocks_fin_congr {k₁ k₂ a t : ℕ} (hk : k₁ = k₂)
    (m₁ : Fin (k₁ + 1) → ℕ) (m₂ : Fin (k₂ + 1) → ℕ)
    (hm : ∀ i : Fin (k₁ + 1), m₁ i = m₂ (Fin.cast (by omega) i)) :
    wPosBlocks k₁ a t m₁ = wPosBlocks k₂ a t m₂ := by
  subst hk; congr 1; ext i; exact hm i

private lemma wPosBlocks_snoc_zero (k' a t : ℕ) (m' : Fin (k' + 1) → ℕ) :
    wPosBlocks (k' + 1) a t (Fin.snoc m' 0) =
      (List.replicate a 1 ++ [2] ++
        ((List.ofFn fun i : Fin k' ↦ List.replicate (m' i.castSucc) 2 ++ [1]).flatten ++
          List.replicate (m' (Fin.last k')) 2)) ++
        [1, 2] ++ List.replicate t 1 := by
  rw [wPosBlocks_def, Fin.snoc_last, List.replicate_zero, List.append_nil,
    List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
  simp only [Fin.snoc_castSucc, List.append_assoc]
  rfl

private lemma wPosBlocks_appendZeroFin {k a t : ℕ} (hk : 2 ≤ k)
    (m' : Fin ((k - 1) + 1) → ℕ) :
    wPosBlocks k a t (appendZeroFin hk m') =
      (List.replicate a 1 ++ [2] ++
        ((List.ofFn fun i : Fin (k - 1) ↦
          List.replicate (m' i.castSucc) 2 ++ [1]).flatten ++
          List.replicate (m' (Fin.last (k - 1))) 2)) ++
        [1, 2] ++ List.replicate t 1 := by
  have heq : wPosBlocks k a t (appendZeroFin hk m') =
      wPosBlocks ((k - 1) + 1) a t (Fin.snoc m' 0) := by
    refine wPosBlocks_fin_congr (by omega) (appendZeroFin hk m') (Fin.snoc m' 0) fun i ↦ ?_
    induction i using Fin.lastCases with
    | last =>
      rw [appendZeroFin_last]
      rw [show Fin.cast (by omega : k + 1 = (k - 1) + 1 + 1) (Fin.last k) =
        Fin.last ((k - 1) + 1) from Fin.ext (by dsimp; omega), Fin.snoc_last]
    | cast j =>
      rw [show Fin.cast (by omega : k + 1 = (k - 1) + 1 + 1) j.castSucc =
        (Fin.cast (by omega : k = (k - 1) + 1) j).castSucc from rfl]
      dsimp [appendZeroFin]
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  rw [heq]
  exact wPosBlocks_snoc_zero (k - 1) a t m'

private lemma wPosBlocks_update_last_succ {k a t : ℕ} (m : Fin (k + 1) → ℕ) :
    wPosBlocks k a t (Function.update m (Fin.last k) (m (Fin.last k) + 1)) =
      (List.replicate a 1 ++ [2] ++
        ((List.ofFn fun i : Fin k ↦ List.replicate (m i.castSucc) 2 ++ [1]).flatten ++
          List.replicate (m (Fin.last k)) 2)) ++
        [2, 2] ++ List.replicate t 1 := by
  rw [wPosBlocks_def]
  have hcongr : (List.ofFn fun i : Fin k ↦
      List.replicate (Function.update m (Fin.last k) (m (Fin.last k) + 1) i.castSucc) 2 ++ [1]) =
      List.ofFn fun i : Fin k ↦ List.replicate (m i.castSucc) 2 ++ [1] :=
    congrArg List.ofFn (funext fun i ↦ by rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne])
  rw [hcongr, Function.update_self, List.replicate_succ']
  simp [List.append_assoc]

private lemma wPosBlocks_split_last_two {k a t : ℕ} (m : Fin (k + 1) → ℕ)
    {pre post : List ℕ} (hno2 : 2 ∉ post) (heq : pre ++ [2] ++ post = wPosBlocks k a t m) :
    pre = List.replicate a 1 ++ [2] ++
      ((List.ofFn fun i : Fin k ↦ List.replicate (m i.castSucc) 2 ++ [1]).flatten ++
        List.replicate (m (Fin.last k)) 2) ∧
      post = List.replicate t 1 := by
  let front := List.replicate a 1 ++ [2] ++
    ((List.ofFn fun i : Fin k ↦ List.replicate (m i.castSucc) 2 ++ [1]).flatten ++
      List.replicate (m (Fin.last k)) 2)
  have hpos : wPosBlocks k a t m = (front ++ [2]) ++ List.replicate t 1 := by rw [wPosBlocks_def]
  rw [hpos] at heq
  have hp₁ : (pre ++ [2]).getLast? = some 2 := List.getLast?_concat
  have hp₂ : (front ++ [2]).getLast? = some 2 := List.getLast?_concat
  have hno2_t : 2 ∉ List.replicate t 1 := fun ht ↦ by
    have := (List.mem_replicate.mp ht).2; omega
  have heq' : (pre ++ [2]) ++ post = (front ++ [2]) ++ List.replicate t 1 := by
    simpa [List.append_assoc] using heq
  obtain ⟨hpre2, hpost⟩ := split_last_two_unique hp₁ hp₂ hno2 hno2_t heq'
  exact ⟨List.append_cancel_right hpre2, hpost⟩

/-- Block-list action of `(wPosStepEquiv n k hk hn).symm` on `W(n - 1, k - 1)`: inserting a `1`
immediately before the last `2`. -/
theorem wPosStepEquiv_symm_inl_blocks {n k : ℕ} (hk : 2 ≤ k) (hn : 6 ≤ n)
    {c : WSet (n - 1) (k - 1)} {pre post : List ℕ} (hno2 : 2 ∉ post)
    (hbl : c.1.toComposition.blocks = pre ++ [2] ++ post) :
    ((wPosStepEquiv n k hk hn).symm (Sum.inl c)).1.toComposition.blocks =
      pre ++ [1, 2] ++ post := by
  have hc_blocks := wPosEquiv_apply_blocks (by omega : 1 ≤ k - 1) c
  rcases hp : wPosEquiv (n - 1) (k - 1) (by omega) c with ⟨⟨a, t, m'⟩, hsum⟩
  rw [hp] at hc_blocks
  dsimp only at hc_blocks
  obtain ⟨hpre, hpost⟩ := wPosBlocks_split_last_two m' hno2 (hbl.symm.trans hc_blocks)
  change (wPosStepInv n k hk hn (Sum.inl c)).1.toComposition.blocks = pre ++ [1, 2] ++ post
  dsimp only [wPosStepInv]
  rw [hp]
  dsimp only
  rw [mkWPos_blocks, wPosBlocks_appendZeroFin hk m', hpre, hpost]

/-- Block-list action of `(wPosStepEquiv n k hk hn).symm` on `W(n - 2, k)`: inserting a `2`
immediately before the last `2` (after the last water cell). -/
theorem wPosStepEquiv_symm_inr_blocks {n k : ℕ} (hk : 2 ≤ k) (hn : 6 ≤ n)
    {c : WSet (n - 2) k} {pre post : List ℕ} (hno2 : 2 ∉ post)
    (hbl : c.1.toComposition.blocks = pre ++ [2] ++ post) :
    ((wPosStepEquiv n k hk hn).symm (Sum.inr c)).1.toComposition.blocks =
      pre ++ [2, 2] ++ post := by
  have hc_blocks := wPosEquiv_apply_blocks (by omega : 1 ≤ k) c
  rcases hp : wPosEquiv (n - 2) k (by omega) c with ⟨⟨a, t, m⟩, hsum⟩
  rw [hp] at hc_blocks
  dsimp only at hc_blocks
  obtain ⟨hpre, hpost⟩ := wPosBlocks_split_last_two m hno2 (hbl.symm.trans hc_blocks)
  change (wPosStepInv n k hk hn (Sum.inr c)).1.toComposition.blocks = pre ++ [2, 2] ++ post
  dsimp only [wPosStepInv]
  rw [hp]
  dsimp only
  rw [mkWPos_blocks, wPosBlocks_update_last_succ m, hpre, hpost]

private lemma wPosStepEquiv_symm_inl_eq {n k : ℕ} (hk : 2 ≤ k) (hn : 6 ≤ n)
    (c : WSet (n - 1) (k - 1)) (l : List ℕ) (hl : ∀ b ∈ l, b = 1 ∨ b = 2) (hsum : l.sum = n)
    (hw : waterCellsList l = k) {pre post : List ℕ} (hno2 : 2 ∉ post)
    (hbl : c.1.toComposition.blocks = pre ++ [2] ++ post) (hl_eq : pre ++ [1, 2] ++ post = l) :
    (wPosStepEquiv n k hk hn).symm (Sum.inl c) = mkWSet l hl hsum hw := by
  apply Subtype.ext
  apply BoundedComposition.ext_blocks
  rw [wPosStepEquiv_symm_inl_blocks hk hn hno2 hbl, hl_eq, blocks_mkWSet]

private lemma wPosStepEquiv_symm_inr_eq {n k : ℕ} (hk : 2 ≤ k) (hn : 6 ≤ n)
    (c : WSet (n - 2) k) (l : List ℕ) (hl : ∀ b ∈ l, b = 1 ∨ b = 2) (hsum : l.sum = n)
    (hw : waterCellsList l = k) {pre post : List ℕ} (hno2 : 2 ∉ post)
    (hbl : c.1.toComposition.blocks = pre ++ [2] ++ post) (hl_eq : pre ++ [2, 2] ++ post = l) :
    (wPosStepEquiv n k hk hn).symm (Sum.inr c) = mkWSet l hl hsum hw := by
  apply Subtype.ext
  apply BoundedComposition.ext_blocks
  rw [wPosStepEquiv_symm_inr_blocks hk hn hno2 hbl, hl_eq, blocks_mkWSet]

/-- General positive-column recurrence: `w(n, k) = w(n - 1, k - 1) + w(n - 2, k)` for all
`k ≥ 2` and `n ≥ 6`. -/
theorem w_col_rec {n k : ℕ} (hk : 2 ≤ k) (hn : 6 ≤ n) :
    w n k = w (n - 1) (k - 1) + w (n - 2) k := by
  have hcard := Fintype.card_congr (wPosStepEquiv n k hk hn)
  simpa [w_def] using hcard

/-- Concrete `n = 9`, `k = 3` verification of all `7` correspondences in the `wc2ex` bijection
table between `W(8, 2) ∪ W(7, 3)` and `W(9, 3)`. -/
theorem table_wc2ex :
    let e := (wPosStepEquiv 9 3 (by decide) (by decide)).symm
    e (Sum.inl (mkWSet [2, 2, 1, 1, 2] (by decide) (by decide) (by decide))) =
      mkWSet [2, 2, 1, 1, 1, 2] (by decide) (by decide) (by decide) ∧
    e (Sum.inl (mkWSet [2, 1, 2, 1, 2] (by decide) (by decide) (by decide))) =
      mkWSet [2, 1, 2, 1, 1, 2] (by decide) (by decide) (by decide) ∧
    e (Sum.inl (mkWSet [2, 1, 1, 2, 2] (by decide) (by decide) (by decide))) =
      mkWSet [2, 1, 1, 2, 1, 2] (by decide) (by decide) (by decide) ∧
    e (Sum.inl (mkWSet [2, 1, 1, 2, 1, 1] (by decide) (by decide) (by decide))) =
      mkWSet [2, 1, 1, 1, 2, 1, 1] (by decide) (by decide) (by decide) ∧
    e (Sum.inl (mkWSet [1, 2, 1, 1, 2, 1] (by decide) (by decide) (by decide))) =
      mkWSet [1, 2, 1, 1, 1, 2, 1] (by decide) (by decide) (by decide) ∧
    e (Sum.inl (mkWSet [1, 1, 2, 1, 1, 2] (by decide) (by decide) (by decide))) =
      mkWSet [1, 1, 2, 1, 1, 1, 2] (by decide) (by decide) (by decide) ∧
    e (Sum.inr (mkWSet [2, 1, 1, 1, 2] (by decide) (by decide) (by decide))) =
      mkWSet [2, 1, 1, 1, 2, 2] (by decide) (by decide) (by decide) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wPosStepEquiv_symm_inl_eq (by decide) (by decide) _ _ _ _ _
      (pre := [2, 2, 1, 1]) (post := []) (by decide) rfl (by decide)
  · exact wPosStepEquiv_symm_inl_eq (by decide) (by decide) _ _ _ _ _
      (pre := [2, 1, 2, 1]) (post := []) (by decide) rfl (by decide)
  · exact wPosStepEquiv_symm_inl_eq (by decide) (by decide) _ _ _ _ _
      (pre := [2, 1, 1, 2]) (post := []) (by decide) rfl (by decide)
  · exact wPosStepEquiv_symm_inl_eq (by decide) (by decide) _ _ _ _ _
      (pre := [2, 1, 1]) (post := [1, 1]) (by decide) rfl (by decide)
  · exact wPosStepEquiv_symm_inl_eq (by decide) (by decide) _ _ _ _ _
      (pre := [1, 2, 1, 1]) (post := [1]) (by decide) rfl (by decide)
  · exact wPosStepEquiv_symm_inl_eq (by decide) (by decide) _ _ _ _ _
      (pre := [1, 1, 2, 1, 1]) (post := []) (by decide) rfl (by decide)
  · exact wPosStepEquiv_symm_inr_eq (by decide) (by decide) _ _ _ _ _
      (pre := [2, 1, 1, 1]) (post := []) (by decide) rfl (by decide)

end Papers.arxiv_2412_11528
