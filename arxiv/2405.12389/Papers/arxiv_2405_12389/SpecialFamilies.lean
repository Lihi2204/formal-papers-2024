module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayle Sigarreta, Hugo Cruz-Suarez, "Zagreb
   Connection indices on polyomino chains and random polyomino chains", arXiv:2405.12389 (v1),
   https://arxiv.org/abs/2405.12389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12389.ClosedForm

/-!
# Closed-Form Evaluations on Special Polyomino Chain Families

This module specializes Theorems 1 and 2 (`Papers.arxiv_2405_12389.ClosedForm`) to the three
structured families of polyomino chains studied in Section 2 (`L659–804`) of Sigarreta and
Cruz-Suárez under standard Lean axioms:

* **$PC_n^1$ (`pc1Links`)**: two-segment chains with $(l_1, l_2) = (2, n - 1)$ (Corollary
  `\label{R1}`).
* **$PC_n^2$ (`pc2Links`)**: multi-segment chains with $l_1 = l_m = 2$ and $l_2, \dots, l_{m-1}
  \ge 3$ (Corollary `\label{R2}`).
* **$PC_{n,k}$ (`unitPeriodicLinks`)**: periodic chains of $n$ units of $k$ squares each,
  including degenerate cases $PC_{n,1} = Li_n$ and $PC_{n,2} = Z_{2n}$ (Remark `L793–795`) and
  general $k \ge 3$ (Corollary `\label{R5}`).

## Main declarations

* `Papers.arxiv_2405_12389.zc1Chain_pc1Links`, `Papers.arxiv_2405_12389.zc1ChainReal_pc1Links`,
  `Papers.arxiv_2405_12389.zc2Chain_pc1Links`, `Papers.arxiv_2405_12389.zc2ChainReal_pc1Links`:
  Corollary `\label{R1}` ($n \ge 4$ for $ZC_1$, $n \ge 5$ for $ZC_2$).
* `Papers.arxiv_2405_12389.zc1Chain_pc2Links`, `Papers.arxiv_2405_12389.zc1ChainReal_pc2Links`,
  `Papers.arxiv_2405_12389.zc2Chain_pc2Links`, `Papers.arxiv_2405_12389.zc2ChainReal_pc2Links`:
  Corollary `\label{R2}` ($m \ge 3$).
* `Papers.arxiv_2405_12389.zc1Chain_unitPeriodicLinks_one`,
  `Papers.arxiv_2405_12389.zc2Chain_unitPeriodicLinks_one`,
  `Papers.arxiv_2405_12389.zc1Chain_unitPeriodicLinks_two`,
  `Papers.arxiv_2405_12389.zc2Chain_unitPeriodicLinks_two`: Remark `L793–795`
  (`unitPeriodicLinks_one`, `unitPeriodicLinks_two` in `Chain.lean`).
* `Papers.arxiv_2405_12389.zc1Chain_unitPeriodicLinks`,
  `Papers.arxiv_2405_12389.zc1ChainReal_unitPeriodicLinks`,
  `Papers.arxiv_2405_12389.zc2Chain_unitPeriodicLinks`,
  `Papers.arxiv_2405_12389.zc2ChainReal_unitPeriodicLinks`: Corollary `\label{R5}` ($k \ge 3$,
  $n \ge 2$).

## Source correspondence

* `template.tex` (`arXiv:2405.12389v1`):
  * Section 2, Corollary `\label{R1}` (`L659–666`): `zc1Chain_pc1Links`, `zc1ChainReal_pc1Links`,
    `zc2Chain_pc1Links`, `zc2ChainReal_pc1Links`.
  * Section 2, Corollary `\label{R2}` (`L671–679`): `zc1Chain_pc2Links`, `zc1ChainReal_pc2Links`,
    `zc2Chain_pc2Links`, `zc2ChainReal_pc2Links`.
  * Section 2, Remark (`L793–795`) and Corollary `\label{R5}` (`L796–804`):
    `zc1Chain_unitPeriodicLinks_one`, `zc2Chain_unitPeriodicLinks_one`,
    `zc1Chain_unitPeriodicLinks_two`, `zc2Chain_unitPeriodicLinks_two`,
    `zc1Chain_unitPeriodicLinks`, `zc1ChainReal_unitPeriodicLinks`,
    `zc2Chain_unitPeriodicLinks`, `zc2ChainReal_unitPeriodicLinks`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2405_12389

/-! ### Helper Lemmas for Special Chain Segment Decompositions -/

private theorem pc1Links_eq (n : ℕ) :
    pc1Links n = .two :: List.replicate (n - 3) .one := pc1Links_def n

private theorem pc2Links_eq (inner : List ℕ) :
    pc2Links inner = linksOfSegments ([2] ++ inner ++ [2]) := pc2Links_def inner

private theorem unitPeriodicLinks_eq (n k : ℕ) :
    unitPeriodicLinks n k =
      if k ≤ 1 then linearLinks n
      else if k = 2 then zigzagLinks (2 * n)
      else linksOfSegments ([k - 1, 2] ++ (List.replicate (n - 1) [k, 2]).flatten) :=
  unitPeriodicLinks_def n k

private theorem linksOfSegments_two_eq (a b : ℕ) :
    linksOfSegments [a, b] =
      List.replicate (a - 2) .one ++ [.two] ++ List.replicate (b - 2) .one := by
  rw [linksOfSegments_cons_cons, linksOfSegments_singleton]

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma list_getLastD_append_of_ne_nil {α : Type*} (l₁ : List α) {l₂ : List α} (d : α)
    (h : l₂ ≠ []) : (l₁ ++ l₂).getLastD d = l₂.getLastD d := by
  induction l₂ using List.reverseRecOn with
  | nil => exact absurd rfl h
  | append_singleton xs a _ => simp [← List.append_assoc]

private lemma list_getD_mem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d ∈ l := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

private lemma list_headD_mem {α : Type*} (l : List α) (d : α) (hl : 1 ≤ l.length) :
    l.headD d ∈ l := by
  cases l with
  | nil => simp at hl
  | cons a tl => simp

private lemma list_getLastD_mem {α : Type*} (l : List α) (d : α) (hl : 1 ≤ l.length) :
    l.getLastD d ∈ l := by
  induction l using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton xs a _ => simp

/-! ### Corollary 1 (`\label{R1}`, `L659–666`): Evaluations on $PC_n^1$ -/

private lemma pc1Links_eq_linksOfSegments (n : ℕ) :
    pc1Links n = linksOfSegments [2, n - 1] := by
  rw [pc1Links_eq, linksOfSegments_two_eq]
  simp [show n - 1 - 2 = n - 3 by omega]

private lemma length_pc1Links {n : ℕ} (hn : 4 ≤ n) : (pc1Links n).length = n - 2 := by
  rw [pc1Links_eq]
  simp only [List.length_cons, List.length_replicate]
  omega

private lemma segmentsOfLinks_pc1Links {n : ℕ} (hn : 4 ≤ n) :
    segmentsOfLinks (pc1Links n) = [2, n - 1] := by
  rw [pc1Links_eq_linksOfSegments]
  refine segmentsOfLinks_linksOfSegments (by simp) fun l hl ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  omega

/-- First Zagreb connection index $ZC_1(PC_n^1) = 32n - 30 - 2I_{\{n=4\}}$ for $n \ge 4$
(Corollary `\label{R1}`). -/
theorem zc1Chain_pc1Links {n : ℕ} (hn : 4 ≤ n) :
    zc1Chain (pc1Links n) = 32 * n - 30 - (if n = 4 then 2 else 0) := by
  have hlen : 2 ≤ (pc1Links n).length := by rw [length_pc1Links hn]; omega
  have hcf := zc1Chain_closed_form (pc1Links n) hlen
  dsimp only at hcf
  rw [length_pc1Links hn, segmentsOfLinks_pc1Links hn] at hcf
  have hn2 : n - 2 + 2 = n := by omega
  have hg1 : gamma1 [2, n - 1] = 1 := by
    simp only [gamma1_def, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
      beq_iff_eq]
    split_ifs <;> omega
  have hg2 : gamma2 [2, n - 1] = 0 := by
    simp [gamma2_def]
  rw [hn2, hg1, hg2] at hcf
  simp only [List.length_cons, List.length_nil, List.headD_cons, List.getLastD_cons,
    List.getLastD_nil] at hcf
  have hnot4 : ¬ (4 ≤ (2 : ℕ)) := by decide
  simp only [hnot4, ↓reduceIte, Nat.add_zero] at hcf
  by_cases hn4 : n = 4
  · subst hn4; norm_num at hcf ⊢; exact hcf
  · have h4n : 4 ≤ n - 1 := by omega
    simp only [hn4, h4n, ↓reduceIte] at hcf ⊢
    omega

/-- Real-valued first Zagreb connection index $ZC_1(PC_n^1)$ for $n \ge 4$
(Corollary `\label{R1}`). -/
theorem zc1ChainReal_pc1Links {n : ℕ} (hn : 4 ≤ n) :
    zc1ChainReal (pc1Links n) = 32 * (n : ℝ) - 30 - (if n = 4 then 2 else 0) := by
  rw [← natCast_zc1Chain, zc1Chain_pc1Links hn, Nat.cast_sub (by split_ifs <;> omega),
    Nat.cast_sub (by omega)]
  split_ifs <;> push_cast <;> ring

/-- Second Zagreb connection index $ZC_2(PC_n^1) = 48n - 58 - I_{\{n=5\}}$ for $n \ge 5$
(Corollary `\label{R1}`). -/
theorem zc2Chain_pc1Links {n : ℕ} (hn : 5 ≤ n) :
    zc2Chain (pc1Links n) = 48 * n - 58 - (if n = 5 then 1 else 0) := by
  have hlen_eq : (pc1Links n).length = n - 2 := length_pc1Links (by omega)
  have hsegs_eq : segmentsOfLinks (pc1Links n) = [2, n - 1] := segmentsOfLinks_pc1Links (by omega)
  have hlen : 3 ≤ (pc1Links n).length := by omega
  have hcf := zc2Chain_closed_form_int (pc1Links n) hlen
  clear hlen
  rw [zc2FormulaInt_def] at hcf
  dsimp only at hcf
  have hn2 : n - 2 + 2 = n := Nat.sub_add_cancel (by omega)
  rw [hlen_eq, hsegs_eq, hn2] at hcf
  have hg1 : gamma1 [2, n - 1] = 1 := by
    simp only [gamma1_def, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
      beq_iff_eq]
    split_ifs <;> omega
  have hg3 : gamma3 [2, n - 1] = 0 := by simp [gamma3_def]
  have hg4 : gamma4 [2, n - 1] = if n = 5 then 1 else 0 := by
    simp only [gamma4_def, List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  rw [hg1, hg3, hg4] at hcf
  apply Nat.cast_injective (R := ℤ)
  rw [hcf]
  clear hcf hlen_eq hsegs_eq hn2 hg1 hg3 hg4
  by_cases hn5 : n = 5
  · subst hn5; decide
  · have h4 : 4 ≤ n - 1 := by omega
    norm_num [hn5, show n - 1 ≠ 2 by omega, show n - 1 ≠ 3 by omega,
      show n - 1 ≠ 4 by omega, h4]
    omega

/-- Real-valued second Zagreb connection index $ZC_2(PC_n^1)$ for $n \ge 5$
(Corollary `\label{R1}`). -/
theorem zc2ChainReal_pc1Links {n : ℕ} (hn : 5 ≤ n) :
    zc2ChainReal (pc1Links n) = 48 * (n : ℝ) - 58 - (if n = 5 then 1 else 0) := by
  rw [← natCast_zc2Chain, zc2Chain_pc1Links hn, Nat.cast_sub (by split_ifs <;> omega),
    Nat.cast_sub (by omega)]
  split_ifs <;> push_cast <;> ring

/-! ### Corollary 2 (`\label{R2}`, `L671–679`): Evaluations on $PC_n^2$ -/

private lemma segmentsOfLinks_pc2Links (inner : List ℕ) (hge : ∀ l ∈ inner, 3 ≤ l) :
    segmentsOfLinks (pc2Links inner) = [2] ++ inner ++ [2] := by
  rw [pc2Links_eq]
  refine segmentsOfLinks_linksOfSegments (by simp) fun l hl ↦ ?_
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with (rfl | hl) | rfl
  · exact le_rfl
  · have := hge l hl; omega
  · exact le_rfl

private lemma length_le_sum_of_three_le (inner : List ℕ) (hge : ∀ l ∈ inner, 3 ≤ l) :
    3 * inner.length ≤ inner.sum := by
  induction inner with
  | nil => simp
  | cons a tl ih =>
    have ha := hge a List.mem_cons_self
    have htl := ih fun l hl ↦ hge l (List.mem_cons_of_mem _ hl)
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma length_pc2Links (inner : List ℕ) (hge : ∀ l ∈ inner, 3 ≤ l) :
    (pc2Links inner).length + 2 = 3 + inner.sum - inner.length := by
  have hsum := sum_segmentsOfLinks (pc2Links inner)
  have hlen := length_le_sum_of_three_le inner hge
  rw [segmentsOfLinks_pc2Links inner hge] at hsum
  simp only [List.sum_append, List.sum_cons, List.sum_nil, List.length_append,
    List.length_cons, List.length_nil] at hsum
  omega

private lemma pc2Segs_getD_one (inner : List ℕ) (hlen : 1 ≤ inner.length) :
    ([2] ++ inner ++ [2]).getD 1 0 = inner.headD 0 := by
  cases inner with
  | nil => simp at hlen
  | cons a tl => rfl

private lemma pc2Segs_getD_penult (inner : List ℕ) (hlen : 1 ≤ inner.length) :
    ([2] ++ inner ++ [2]).getD (inner.length + 2 - 2) 0 = inner.getLastD 0 := by
  have hidx : inner.length + 2 - 2 = inner.length := by omega
  rw [hidx, list_getD_append_left ([2] ++ inner) [2] 0 (by simp)]
  induction inner using List.reverseRecOn with
  | nil => simp at hlen
  | append_singleton xs a _ =>
    have hpeq : [2] ++ (xs ++ [a]) = ([2] ++ xs) ++ [a] := by simp
    have hlen_pre : ([2] ++ xs).length = xs.length + 1 := by simp
    rw [hpeq, List.length_append, List.length_singleton,
      list_getD_append_right _ _ _ (by omega), hlen_pre, Nat.sub_self]
    simp

private lemma pc2Segs_getD_interior_ge_three (inner : List ℕ) (hge : ∀ l ∈ inner, 3 ≤ l)
    {idx : ℕ} (h1 : 1 ≤ idx) (h2 : idx < inner.length + 1) :
    3 ≤ ([2] ++ inner ++ [2]).getD idx 0 := by
  have heq : [2] ++ inner ++ [2] = 2 :: (inner ++ [2]) := rfl
  rw [heq]
  have hpos : idx = (idx - 1) + 1 := by omega
  rw [hpos, List.getD_cons_succ, list_getD_append_left inner [2] 0 (by omega)]
  exact hge _ (list_getD_mem inner 0 (by omega))

/-- First Zagreb connection index $ZC_1(PC_n^2) = 32n + 20m - 76$ (Corollary `\label{R2}`). -/
theorem zc1Chain_pc2Links (inner : List ℕ) (hlen : 1 ≤ inner.length)
    (hge : ∀ l ∈ inner, 3 ≤ l) :
    let n : ℕ := 3 + inner.sum - inner.length
    let m : ℕ := inner.length + 2
    zc1Chain (pc2Links inner) = 32 * n + 20 * m - 76 := by
  have hsum_pos := length_le_sum_of_three_le inner hge
  have hlen_links : 2 ≤ (pc2Links inner).length := by
    have := length_pc2Links inner hge; omega
  have hcf := zc1Chain_closed_form (pc2Links inner) hlen_links
  dsimp only at hcf
  rw [length_pc2Links inner hge, segmentsOfLinks_pc2Links inner hge] at hcf
  have hm : ([2] ++ inner ++ [2]).length = inner.length + 2 := by simp
  have hl1 : ([2] ++ inner ++ [2]).headD 0 = 2 := rfl
  have hlm : ([2] ++ inner ++ [2]).getLastD 0 = 2 :=
    list_getLastD_append_of_ne_nil ([2] ++ inner) 0 (by simp)
  have hg1 : gamma1 ([2] ++ inner ++ [2]) = 2 := by
    have hcnt : inner.count 2 = 0 := List.count_eq_zero.mpr fun hmem ↦ by
      have := hge 2 hmem; omega
    simp [gamma1_def, List.count_append, hcnt]
  have hg2 : gamma2 ([2] ++ inner ++ [2]) = 0 := by
    rw [gamma2_def, hm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro idx hidx
    rw [Finset.mem_Ico] at hidx
    have h3 := pc2Segs_getD_interior_ge_three inner hge hidx.1 (by omega)
    omega
  rw [hm, hl1, hlm, hg1, hg2] at hcf
  simp only [Nat.not_le_of_gt (by decide : 2 < 4), ↓reduceIte] at hcf
  omega

/-- Real-valued first Zagreb connection index $ZC_1(PC_n^2)$ (Corollary `\label{R2}`). -/
theorem zc1ChainReal_pc2Links (inner : List ℕ) (hlen : 1 ≤ inner.length)
    (hge : ∀ l ∈ inner, 3 ≤ l) :
    let n : ℕ := 3 + inner.sum - inner.length
    let m : ℕ := inner.length + 2
    zc1ChainReal (pc2Links inner) = 32 * (n : ℝ) + 20 * (m : ℝ) - 76 := by
  have hsum_pos := length_le_sum_of_three_le inner hge
  dsimp only
  rw [← natCast_zc1Chain, zc1Chain_pc2Links inner hlen hge, Nat.cast_sub (by omega)]
  push_cast
  ring

private theorem zc2Chain_pc2Links_int (inner : List ℕ) (hlen : 1 ≤ inner.length)
    (hge : ∀ l ∈ inner, 3 ≤ l) :
    let n : ℕ := 3 + inner.sum - inner.length
    let m : ℕ := inner.length + 2
    (zc2Chain (pc2Links inner) : ℤ) =
      48 * (n : ℤ) + 34 * (m : ℤ) - 140
        - (if inner.headD 0 = 3 then 1 else 0)
        - (if inner.getLastD 0 = 3 then 1 else 0)
        + (inner.count 4 : ℤ) := by
  have hsum_pos := length_le_sum_of_three_le inner hge
  have hlen_links : 3 ≤ (pc2Links inner).length := by
    have := length_pc2Links inner hge; omega
  have hcf := zc2Chain_closed_form_int (pc2Links inner) hlen_links
  rw [zc2FormulaInt_def] at hcf
  dsimp only at hcf
  rw [length_pc2Links inner hge, segmentsOfLinks_pc2Links inner hge] at hcf
  have hm : ([2] ++ inner ++ [2]).length = inner.length + 2 := by simp
  have hl1 : ([2] ++ inner ++ [2]).headD 0 = 2 := rfl
  have hlm : ([2] ++ inner ++ [2]).getLastD 0 = 2 :=
    list_getLastD_append_of_ne_nil ([2] ++ inner) 0 (by simp)
  have hl2 : ([2] ++ inner ++ [2]).getD 1 0 = inner.headD 0 := pc2Segs_getD_one inner hlen
  have hlm1 : ([2] ++ inner ++ [2]).getD (inner.length + 2 - 2) 0 = inner.getLastD 0 :=
    pc2Segs_getD_penult inner hlen
  have hl2_ge3 : 3 ≤ inner.headD 0 := hge _ (list_headD_mem inner 0 hlen)
  have hlm1_ge3 : 3 ≤ inner.getLastD 0 := hge _ (list_getLastD_mem inner 0 hlen)
  have hg1 : gamma1 ([2] ++ inner ++ [2]) = 2 := by
    have hcnt : inner.count 2 = 0 := List.count_eq_zero.mpr fun hmem ↦ by
      have := hge 2 hmem; omega
    simp [gamma1_def, List.count_append, hcnt]
  have hg3 : gamma3 ([2] ++ inner ++ [2]) = inner.length - 1 := by
    rw [gamma3_def, hm]
    have hfilt :
        ((Finset.Ico 1 (inner.length + 2 - 2)).filter fun idx ↦
          ([2] ++ inner ++ [2]).getD (idx + 1) 0 = 3 ∨
            (([2] ++ inner ++ [2]).getD idx 0 = 2 ∧
              ([2] ++ inner ++ [2]).getD (idx + 1) 0 = 2) ∨
            (([2] ++ inner ++ [2]).getD idx 0 ≠ 2 ∧
              ([2] ++ inner ++ [2]).getD (idx + 1) 0 ≠ 2) ∨
            ([2] ++ inner ++ [2]).getD idx 0 = 3) =
          Finset.Ico 1 (inner.length + 2 - 2) := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
      intro hidx
      have ha := pc2Segs_getD_interior_ge_three inner hge hidx.1 (by omega)
      have hb := pc2Segs_getD_interior_ge_three inner hge (by omega : 1 ≤ idx + 1) (by omega)
      exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    rw [hfilt, Nat.card_Ico]
    omega
  have hg4 : gamma4 ([2] ++ inner ++ [2]) = inner.count 4 := by
    simp [gamma4_def, List.count_append]
  have hg5 : gamma5 ([2] ++ inner ++ [2]) = 3 - ((inner.length + 2 : ℕ) : ℤ) := by
    rw [gamma5_def, hm, hl2, hlm1]
    have hfilt :
        ((Finset.Ico 2 (inner.length + 2 - 2)).filter fun idx ↦
          ([2] ++ inner ++ [2]).getD idx 0 = 2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro idx hidx
      rw [Finset.mem_Ico] at hidx
      have ha := pc2Segs_getD_interior_ge_three inner hge (by omega : 1 ≤ idx) (by omega)
      omega
    rw [hfilt, Finset.card_empty]
    split_ifs <;> omega
  rw [hm, hl1, hlm, hl2, hlm1, hg1, hg3, hg4, hg5] at hcf
  have hf1 : inner.headD 0 ≠ 2 := by omega
  have hf2 : inner.getLastD 0 ≠ 2 := by omega
  have hm2 : 2 ≤ inner.length + 2 := by omega
  have hne3 : (2 : ℕ) ≠ 3 := by decide
  have hne4 : (2 : ℕ) ≠ 4 := by decide
  simp only [hf1, hf2, hm2, true_and, hne3, hne4, false_and, and_false, ↓reduceIte] at hcf
  have h4a : (if 4 ≤ inner.headD 0 then (1 : ℤ) else 0) =
      1 - (if inner.headD 0 = 3 then 1 else 0) := by split_ifs <;> omega
  have h4b : (if 4 ≤ inner.getLastD 0 then (1 : ℤ) else 0) =
      1 - (if inner.getLastD 0 = 3 then 1 else 0) := by split_ifs <;> omega
  rw [h4a, h4b] at hcf
  have hsub1 : ((inner.length - 1 : ℕ) : ℤ) = (inner.length : ℤ) - 1 := by omega
  rw [hsub1] at hcf
  by_cases hlen1 : inner.length = 1
  · have hm4_false : ¬(4 ≤ inner.length + 2) := by omega
    simp only [hm4_false, ↓reduceIte] at hcf
    rw [hlen1] at hcf ⊢
    by_cases ha3 : inner.headD 0 = 3 <;> by_cases hb3 : inner.getLastD 0 = 3 <;>
      simp only [ha3, hb3, ↓reduceIte] at hcf ⊢ <;> linear_combination hcf
  · have hm4_true : 4 ≤ inner.length + 2 := by omega
    simp only [hm4_true, ↓reduceIte] at hcf
    by_cases ha3 : inner.headD 0 = 3 <;> by_cases hb3 : inner.getLastD 0 = 3 <;>
      simp only [ha3, hb3, ↓reduceIte] at hcf ⊢ <;> push_cast at hcf ⊢ <;> linear_combination hcf

/-- Second Zagreb connection index $ZC_2(PC_n^2) = 48n + 34m - 140 - I_{\{l_2=3\}} -
I_{\{l_{m-1}=3\}} + m_4$ (Corollary `\label{R2}`). -/
theorem zc2Chain_pc2Links (inner : List ℕ) (hlen : 1 ≤ inner.length)
    (hge : ∀ l ∈ inner, 3 ≤ l) :
    let n : ℕ := 3 + inner.sum - inner.length
    let m : ℕ := inner.length + 2
    zc2Chain (pc2Links inner) =
      48 * n + 34 * m - 140
        - (if inner.headD 0 = 3 then 1 else 0)
        - (if inner.getLastD 0 = 3 then 1 else 0)
        + inner.count 4 := by
  have hsum_pos := length_le_sum_of_three_le inner hge
  have hint := zc2Chain_pc2Links_int inner hlen hge
  dsimp only at hint ⊢
  apply Nat.cast_injective (R := ℤ)
  rw [hint]
  generalize inner.sum = S at hsum_pos ⊢
  generalize inner.length = L at hsum_pos ⊢
  generalize inner.count 4 = C
  split_ifs <;> omega

/-- Real-valued second Zagreb connection index $ZC_2(PC_n^2)$ (Corollary `\label{R2}`). -/
theorem zc2ChainReal_pc2Links (inner : List ℕ) (hlen : 1 ≤ inner.length)
    (hge : ∀ l ∈ inner, 3 ≤ l) :
    let n : ℕ := 3 + inner.sum - inner.length
    let m : ℕ := inner.length + 2
    zc2ChainReal (pc2Links inner) =
      48 * (n : ℝ) + 34 * (m : ℝ) - 140
        - (if inner.headD 0 = 3 then 1 else 0)
        - (if inner.getLastD 0 = 3 then 1 else 0)
        + (inner.count 4 : ℝ) := by
  have hint := zc2Chain_pc2Links_int inner hlen hge
  dsimp only at hint ⊢
  rw [← natCast_zc2Chain, ← Int.cast_natCast, hint]
  split_ifs <;> push_cast <;> ring

/-! ### Remark (`L793–795`) and Corollary 3 (`\label{R5}`, `L796–804`): Evaluations on $PC_{n,k}$ -/

/-- Boundary identification $ZC_1(PC_{n,1}) = ZC_1(Li_n)$ (Remark `L793–795`). -/
theorem zc1Chain_unitPeriodicLinks_one (n : ℕ) :
    zc1Chain (unitPeriodicLinks n 1) = zc1Chain (linearLinks n) :=
  congrArg zc1Chain (unitPeriodicLinks_one n)

/-- Boundary identification $ZC_2(PC_{n,1}) = ZC_2(Li_n)$ (Remark `L793–795`). -/
theorem zc2Chain_unitPeriodicLinks_one (n : ℕ) :
    zc2Chain (unitPeriodicLinks n 1) = zc2Chain (linearLinks n) :=
  congrArg zc2Chain (unitPeriodicLinks_one n)

/-- Boundary identification $ZC_1(PC_{n,2}) = ZC_1(Z_{2n})$ (Remark `L793–795`). -/
theorem zc1Chain_unitPeriodicLinks_two (n : ℕ) :
    zc1Chain (unitPeriodicLinks n 2) = zc1Chain (zigzagLinks (2 * n)) :=
  congrArg zc1Chain (unitPeriodicLinks_two n)

/-- Boundary identification $ZC_2(PC_{n,2}) = ZC_2(Z_{2n})$ (Remark `L793–795`). -/
theorem zc2Chain_unitPeriodicLinks_two (n : ℕ) :
    zc2Chain (unitPeriodicLinks n 2) = zc2Chain (zigzagLinks (2 * n)) :=
  congrArg zc2Chain (unitPeriodicLinks_two n)

private lemma periodicTail_length (r k : ℕ) :
    (List.replicate r [k, 2]).flatten.length = 2 * r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega

private lemma periodicTail_sum (r k : ℕ) :
    (List.replicate r [k, 2]).flatten.sum = r * (k + 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.sum_append, List.sum_cons,
      List.sum_nil, ih]
    ring

private lemma periodicTail_mem {r k x : ℕ} (hx : x ∈ (List.replicate r [k, 2]).flatten) :
    x = k ∨ x = 2 := by
  induction r with
  | zero => simp at hx
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl) | hx
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ih hx

private lemma periodicTail_count (r k x : ℕ) :
    (List.replicate r [k, 2]).flatten.count x =
      r * ((if k = x then 1 else 0) + (if 2 = x then 1 else 0)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.count_append, List.count_cons,
      List.count_nil, beq_iff_eq, ih]
    ring

private lemma periodicTail_succ_right (r k : ℕ) :
    (List.replicate (r + 1) [k, 2]).flatten = (List.replicate r [k, 2]).flatten ++ [k, 2] := by
  induction r with
  | zero => rfl
  | succ r ih =>
    conv_lhs => rw [List.replicate_succ, List.flatten_cons, ih]
    conv_rhs => rw [List.replicate_succ, List.flatten_cons]
    simp

private lemma periodicTail_getLastD (r k : ℕ) (hr : 1 ≤ r) :
    (List.replicate r [k, 2]).flatten.getLastD 0 = 2 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm, periodicTail_succ_right,
    list_getLastD_append_of_ne_nil _ 0 (by simp)]
  rfl

private lemma periodicTail_getD (r k i : ℕ) (hi : i < 2 * r) :
    (List.replicate r [k, 2]).flatten.getD i 0 = if Even i then k else 2 := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    rcases i with _ | _ | j
    · simp
    · simp
    · have hj : j < 2 * r := by omega
      have hev : Even (j + 2) ↔ Even j :=
        ⟨fun ⟨t, ht⟩ ↦ ⟨t - 1, by omega⟩, fun ⟨t, ht⟩ ↦ ⟨t + 1, by omega⟩⟩
      simp only [List.cons_append, List.nil_append, List.getD_cons_succ, ih j hj, hev]

private abbrev unitSegs (n k : ℕ) : List ℕ :=
  [k - 1, 2] ++ (List.replicate (n - 1) [k, 2]).flatten

private lemma segmentsOfLinks_unitPeriodicLinks {n k : ℕ} (_hn : 2 ≤ n) (hk : 3 ≤ k) :
    segmentsOfLinks (unitPeriodicLinks n k) = unitSegs n k := by
  rw [unitPeriodicLinks_eq]
  simp only [show ¬(k ≤ 1) by omega, show k ≠ 2 by omega, ↓reduceIte]
  refine segmentsOfLinks_linksOfSegments (by simp) fun l hl ↦ ?_
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with (rfl | rfl) | hl
  · omega
  · exact le_rfl
  · rcases periodicTail_mem hl with rfl | rfl <;> omega

private lemma length_unitPeriodicLinks {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    (unitPeriodicLinks n k).length + 2 = n * k := by
  have hsum := sum_segmentsOfLinks (unitPeriodicLinks n k)
  rw [segmentsOfLinks_unitPeriodicLinks hn hk] at hsum
  simp only [List.sum_append, List.sum_cons, List.sum_nil, List.length_append,
    List.length_cons, List.length_nil, periodicTail_sum, periodicTail_length] at hsum
  have hnk : 6 ≤ n * k := Nat.mul_le_mul hn hk
  apply Nat.cast_injective (R := ℤ)
  have hsumz := congrArg Int.ofNat hsum
  change ((k - 1 + (2 + 0) + (n - 1) * (k + 2) : ℕ) : ℤ) =
    (((unitPeriodicLinks n k).length + 2 + (0 + 1 + 1 + 2 * (n - 1)) - 1 : ℕ) : ℤ) at hsumz
  zify [show 1 ≤ n by omega, show 1 ≤ k by omega,
    show 1 ≤ (unitPeriodicLinks n k).length + 2 + (0 + 1 + 1 + 2 * (n - 1)) by omega] at hsumz
  rw [Nat.cast_add, Nat.cast_mul]
  push_cast
  linear_combination -hsumz

private lemma unitSegs_getD {n k i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hi2 : i < 2 * n) :
    (unitSegs n k).getD i 0 = if Even i then k else 2 := by
  rcases (by omega : i = 1 ∨ 2 ≤ i) with rfl | hi
  · simp
  · rw [list_getD_append_right [k - 1, 2] _ 0 (by simp; omega)]
    simp only [List.length_cons, List.length_nil]
    have hlt : i - 2 < 2 * (n - 1) := by omega
    rw [periodicTail_getD (n - 1) k (i - 2) hlt]
    have hev : Even (i - 2) ↔ Even i :=
      ⟨fun ⟨t, ht⟩ ↦ ⟨t + 1, by omega⟩, fun ⟨t, ht⟩ ↦ ⟨t - 1, by omega⟩⟩
    simp [hev]

private lemma card_ico_odd (n : ℕ) (hn : 2 ≤ n) :
    ((Finset.Ico 2 (2 * n - 2)).filter fun idx ↦ ¬Even idx).card = n - 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction d with
  | zero => decide
  | succ d ih =>
    have h1 : 2 * (2 + (d + 1)) - 2 = (2 * (2 + d) - 2) + 2 := by omega
    have hsplit : Finset.Ico 2 ((2 * (2 + d) - 2) + 2) =
        Finset.Ico 2 (2 * (2 + d) - 2) ∪ {2 * (2 + d) - 2, 2 * (2 + d) - 2 + 1} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.Ico 2 (2 * (2 + d) - 2))
        {2 * (2 + d) - 2, 2 * (2 + d) - 2 + 1} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      omega
    have heven : Even (2 * (2 + d) - 2) := ⟨1 + d, by omega⟩
    have hodd : ¬Even (2 * (2 + d) - 2 + 1) := by rintro ⟨t, ht⟩; omega
    rw [h1, hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, Finset.filter_insert, Finset.filter_singleton]
    simp only [heven, hodd, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      Finset.card_singleton]
    omega

/-- First Zagreb connection index $ZC_1(PC_{n,k}) = n(32k + 36) - 66 - 6I_{\{k=3\}} - 2I_{\{k=4\}}$
for $k \ge 3$ and $n \ge 2$ (Corollary `\label{R5}`). -/
theorem zc1Chain_unitPeriodicLinks {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    zc1Chain (unitPeriodicLinks n k) =
      n * (32 * k + 36) - 66 - (if k = 3 then 6 else 0) - (if k = 4 then 2 else 0) := by
  have hnk : 6 ≤ n * k := Nat.mul_le_mul hn hk
  have hlen : 2 ≤ (unitPeriodicLinks n k).length := by
    have := length_unitPeriodicLinks hn hk; omega
  have hcf := zc1Chain_closed_form (unitPeriodicLinks n k) hlen
  dsimp only at hcf
  rw [length_unitPeriodicLinks hn hk, segmentsOfLinks_unitPeriodicLinks hn hk] at hcf
  have hm : (unitSegs n k).length = 2 * n := by
    simp only [List.length_append, List.length_cons, List.length_nil, periodicTail_length]
    omega
  have hl1 : (unitSegs n k).headD 0 = k - 1 := rfl
  have hlm : (unitSegs n k).getLastD 0 = 2 := by
    rw [list_getLastD_append_of_ne_nil [k - 1, 2] 0 (by
      intro hnil
      have := congrArg List.length hnil
      rw [periodicTail_length] at this
      simp at this
      omega)]
    exact periodicTail_getLastD (n - 1) k (by omega)
  have hg1 : gamma1 (unitSegs n k) = n + (if k = 3 then 1 else 0) := by
    simp only [gamma1_def, List.count_append, List.count_cons, List.count_nil,
      beq_self_eq_true, ↓reduceIte, beq_iff_eq, periodicTail_count]
    split_ifs <;> omega
  have hg2 : gamma2 (unitSegs n k) = 0 := by
    rw [gamma2_def, hm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro idx hidx
    rw [Finset.mem_Ico] at hidx
    rw [unitSegs_getD hn hidx.1 (by omega), unitSegs_getD hn (by omega) (by omega)]
    by_cases hev : Even idx
    · have hodd : ¬Even (idx + 1) := by obtain ⟨t, ht⟩ := hev; rintro ⟨s, hs⟩; omega
      simp [hev, hodd]; omega
    · have hev1 : Even (idx + 1) := by
        obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hev; exact ⟨t + 1, by omega⟩
      simp [hev, hev1]; omega
  rw [hm, hl1, hlm, hg1, hg2] at hcf
  have hn4l : ¬(4 ≤ (2 : ℕ)) := by decide
  simp only [hn4l, ↓reduceIte, Nat.add_zero] at hcf
  rw [hcf]
  clear hcf hm hl1 hlm hg1 hg2 hlen
  by_cases hk3 : k = 3
  · subst hk3; norm_num; omega
  · by_cases hk4 : k = 4
    · subst hk4; norm_num; omega
    · have hk5 : 5 ≤ k := by omega
      have h4k1 : 4 ≤ k - 1 := by omega
      have hnk_ge : 10 ≤ n * k := Nat.mul_le_mul hn hk5
      simp only [hk3, hk4, h4k1, ↓reduceIte]
      rw [show n * (32 * k + 36) = 32 * (n * k) + 36 * n by ring]
      generalize n * k = P at hnk_ge ⊢
      omega

/-- Real-valued first Zagreb connection index $ZC_1(PC_{n,k})$ for $k \ge 3$ and $n \ge 2$
(Corollary `\label{R5}`). -/
theorem zc1ChainReal_unitPeriodicLinks {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    zc1ChainReal (unitPeriodicLinks n k) =
      (n : ℝ) * (32 * (k : ℝ) + 36) - 66
        - (if k = 3 then 6 else 0) - (if k = 4 then 2 else 0) := by
  have hge : 74 ≤ n * (32 * k + 36) := by
    have : 132 ≤ 32 * k + 36 := by omega
    calc 74 ≤ 2 * 132 := by omega
      _ ≤ n * (32 * k + 36) := Nat.mul_le_mul hn this
  rw [← natCast_zc1Chain, zc1Chain_unitPeriodicLinks hn hk,
    Nat.cast_sub (by split_ifs <;> omega), Nat.cast_sub (by split_ifs <;> omega),
    Nat.cast_sub (by omega)]
  split_ifs <;> push_cast <;> ring

/-- Integer-valued second Zagreb connection index $ZC_2(PC_{n,k})$ for $k \ge 3$ and $n \ge 2$
(Corollary `\label{R5}`). -/
theorem zc2Chain_unitPeriodicLinks_int {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    (zc2Chain (unitPeriodicLinks n k) : ℤ) =
      (n : ℤ) * (48 * (k : ℤ) + 59) - 117
        + (if k = 3 then 2 * (n : ℤ) - 19 else 0)
        + (if k = 4 then (n : ℤ) - 5 else 0)
        - (if k = 5 then 1 else 0) := by
  have hnk : 6 ≤ n * k := Nat.mul_le_mul hn hk
  have hlen : 3 ≤ (unitPeriodicLinks n k).length := by
    have := length_unitPeriodicLinks hn hk; omega
  have hcf := zc2Chain_closed_form_int (unitPeriodicLinks n k) hlen
  rw [zc2FormulaInt_def] at hcf
  dsimp only at hcf
  rw [length_unitPeriodicLinks hn hk, segmentsOfLinks_unitPeriodicLinks hn hk] at hcf
  have hm : (unitSegs n k).length = 2 * n := by
    simp only [List.length_append, List.length_cons, List.length_nil, periodicTail_length]
    omega
  have hl1 : (unitSegs n k).headD 0 = k - 1 := rfl
  have hlm : (unitSegs n k).getLastD 0 = 2 := by
    rw [list_getLastD_append_of_ne_nil [k - 1, 2] 0 (by
      intro hnil
      have := congrArg List.length hnil
      rw [periodicTail_length] at this
      simp at this
      omega)]
    exact periodicTail_getLastD (n - 1) k (by omega)
  have hl2 : (unitSegs n k).getD 1 0 = 2 := rfl
  have hl3 : (unitSegs n k).getD 2 0 = k := by
    rw [unitSegs_getD hn (by omega) (by omega)]
    simp
  have hlm2 : (unitSegs n k).getD (2 * n - 3) 0 = 2 := by
    rw [unitSegs_getD hn (by omega) (by omega)]
    have hodd : ¬Even (2 * n - 3) := by rintro ⟨t, ht⟩; omega
    simp [hodd]
  have hlm1 : (unitSegs n k).getD (2 * n - 2) 0 = k := by
    rw [unitSegs_getD hn (by omega) (by omega)]
    have hev : Even (2 * n - 2) := ⟨n - 1, by omega⟩
    simp [hev]
  have hg1 : gamma1 (unitSegs n k) = n + (if k = 3 then 1 else 0) := by
    simp only [gamma1_def, List.count_append, List.count_cons, List.count_nil,
      beq_self_eq_true, ↓reduceIte, beq_iff_eq, periodicTail_count]
    split_ifs <;> omega
  have hg3 : gamma3 (unitSegs n k) = if k = 3 then 2 * n - 3 else 0 := by
    rw [gamma3_def, hm]
    by_cases hk3 : k = 3
    · subst hk3
      have hfilt :
          ((Finset.Ico 1 (2 * n - 2)).filter fun idx ↦
            (unitSegs n 3).getD (idx + 1) 0 = 3 ∨
              ((unitSegs n 3).getD idx 0 = 2 ∧ (unitSegs n 3).getD (idx + 1) 0 = 2) ∨
              ((unitSegs n 3).getD idx 0 ≠ 2 ∧ (unitSegs n 3).getD (idx + 1) 0 ≠ 2) ∨
              (unitSegs n 3).getD idx 0 = 3) =
            Finset.Ico 1 (2 * n - 2) := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
        intro hidx
        rw [unitSegs_getD hn hidx.1 (by omega), unitSegs_getD hn (by omega) (by omega)]
        by_cases hev : Even idx
        · simp [hev]
        · have hev1 : Even (idx + 1) := by
            obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hev; exact ⟨t + 1, by omega⟩
          simp [hev, hev1]
      rw [hfilt, Nat.card_Ico]
      simp only [↓reduceIte]
      omega
    · have hfilt :
          ((Finset.Ico 1 (2 * n - 2)).filter fun idx ↦
            (unitSegs n k).getD (idx + 1) 0 = 3 ∨
              ((unitSegs n k).getD idx 0 = 2 ∧ (unitSegs n k).getD (idx + 1) 0 = 2) ∨
              ((unitSegs n k).getD idx 0 ≠ 2 ∧ (unitSegs n k).getD (idx + 1) 0 ≠ 2) ∨
              (unitSegs n k).getD idx 0 = 3) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro idx hidx
        rw [Finset.mem_Ico] at hidx
        rw [unitSegs_getD hn hidx.1 (by omega), unitSegs_getD hn (by omega) (by omega)]
        by_cases hev : Even idx
        · have hodd1 : ¬Even (idx + 1) := by obtain ⟨t, ht⟩ := hev; rintro ⟨s, hs⟩; omega
          simp only [hev, ↓reduceIte, hodd1]
          omega
        · have hev1 : Even (idx + 1) := by
            obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hev; exact ⟨t + 1, by omega⟩
          simp only [hev, ↓reduceIte, hev1]
          omega
      rw [hfilt, Finset.card_empty]
      simp only [hk3, ↓reduceIte]
  have hg4 : gamma4 (unitSegs n k) =
      (if k = 5 then 1 else 0) + (n - 1) * (if k = 4 then 1 else 0) := by
    simp only [gamma4_def, List.count_append, List.count_cons, List.count_nil,
      beq_iff_eq, periodicTail_count]
    split_ifs <;> omega
  have hg5 : gamma5 (unitSegs n k) = 0 := by
    rw [gamma5_def, hm, hl2, hlm1]
    have hfilt :
        ((Finset.Ico 2 (2 * n - 2)).filter fun idx ↦ (unitSegs n k).getD idx 0 = 2) =
          (Finset.Ico 2 (2 * n - 2)).filter fun idx ↦ ¬Even idx := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨hidx, h2⟩
        rw [unitSegs_getD hn (by omega) (by omega)] at h2
        split_ifs at h2 with hev
        · omega
        · exact ⟨hidx, hev⟩
      · rintro ⟨hidx, hodd⟩
        refine ⟨hidx, ?_⟩
        rw [unitSegs_getD hn (by omega) (by omega)]
        simp [hodd]
    rw [hfilt, card_ico_odd n hn]
    split_ifs <;> omega
  rw [hm, hl1, hlm, hl2, hl3, hlm2, hlm1, hg1, hg3, hg4, hg5] at hcf
  have hcast_nk : ((n * k : ℕ) : ℤ) = (n : ℤ) * (k : ℤ) := Nat.cast_mul n k
  rw [hcast_nk] at hcf
  have hne2k : k ≠ 2 := by omega
  have hm2 : 2 ≤ 2 * n := by omega
  have hm3 : 3 ≤ 2 * n := by omega
  have hm4 : 4 ≤ 2 * n := by omega
  have hne3 : (2 : ℕ) ≠ 3 := by decide
  have hne4 : (2 : ℕ) ≠ 4 := by decide
  simp only [hne2k, hm2, hm3, hm4, true_and, hne3, hne4, false_and, and_false, ↓reduceIte] at hcf
  by_cases hk3 : k = 3
  · subst hk3
    have hsub3 : ((2 * n - 3 : ℕ) : ℤ) = 2 * (n : ℤ) - 3 := by omega
    norm_num at hcf ⊢
    rw [hsub3] at hcf
    linear_combination hcf
  · by_cases hk4 : k = 4
    · subst hk4
      have hsub1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      norm_num at hcf ⊢
      rw [hsub1] at hcf
      linear_combination hcf
    · by_cases hk5 : k = 5
      · subst hk5
        norm_num at hcf ⊢
        linear_combination hcf
      · have h5k : 6 ≤ k := by omega
        norm_num [hk3, hk4, hk5, show k - 1 ≠ 2 by omega, show k - 1 ≠ 3 by omega,
          show k - 1 ≠ 4 by omega, show 4 ≤ k by omega] at hcf ⊢
        linear_combination hcf

/-- Natural-number second Zagreb connection index $ZC_2(PC_{n,k})$ for $k \ge 3$ and $n \ge 2$
(Corollary `\label{R5}`). -/
theorem zc2Chain_unitPeriodicLinks {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    zc2Chain (unitPeriodicLinks n k) =
      ((n : ℤ) * (48 * (k : ℤ) + 59) - 117
        + (if k = 3 then 2 * (n : ℤ) - 19 else 0)
        + (if k = 4 then (n : ℤ) - 5 else 0)
        - (if k = 5 then 1 else 0)).toNat :=
  (Int.toNat_natCast (zc2Chain (unitPeriodicLinks n k))).symm.trans
    (congrArg Int.toNat (zc2Chain_unitPeriodicLinks_int hn hk))

/-- Real-valued second Zagreb connection index $ZC_2(PC_{n,k})$ for $k \ge 3$ and $n \ge 2$
(Corollary `\label{R5}`). -/
theorem zc2ChainReal_unitPeriodicLinks {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    zc2ChainReal (unitPeriodicLinks n k) =
      (n : ℝ) * (48 * (k : ℝ) + 59) - 117
        + (if k = 3 then 2 * (n : ℝ) - 19 else 0)
        + (if k = 4 then (n : ℝ) - 5 else 0)
        - (if k = 5 then 1 else 0) := by
  rw [← natCast_zc2Chain, ← Int.cast_natCast, zc2Chain_unitPeriodicLinks_int hn hk]
  split_ifs <;> push_cast <;> ring

end Papers.arxiv_2405_12389
