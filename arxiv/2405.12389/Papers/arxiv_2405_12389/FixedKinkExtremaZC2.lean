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

public import Papers.arxiv_2405_12389.FixedKinkExtrema

/-!
# Fixed-`(n, X_2)` Extrema of Polyomino Chains: $ZC_2$ Bounds

This module proves the fixed-`(n, X_2)` minimum and maximum theorems for the second Zagreb
connection index $ZC_2$ from Section 2 (`L934–943`) of Sigarreta and Cruz-Suárez under standard
Lean axioms (building on `Papers.arxiv_2405_12389.FixedKinkExtrema`):

* **Minimum for $ZC_2$**: for any polyomino chain $PC_n$ with $X_2$ kink links,
  $ZC_2(PC_n) \ge ZC_2(\mathrm{minX2Links}(n, X_2))$.
* **Maximum for $ZC_2$**: whenever $(n - 6)/3 \ge X_2$,
  $ZC_2(PC_n) \le ZC_2(\mathrm{maxZC2X2Links}(n, X_2))$.

## Main declarations

* `Papers.arxiv_2405_12389.zc2Chain_minX2Links_le`: fixed-`(n, X_2)` lower bound for $ZC_2$
  (`L936`).
* `Papers.arxiv_2405_12389.zc2Chain_le_maxZC2X2Links`: fixed-`(n, X_2)` upper bound for $ZC_2$
  when $3 X_2 + 6 \le n$ (`L942–943`).

## Source correspondence

* `template.tex` (`arXiv:2405.12389v1`):
  * Section 2 (`L934–943`): `zc2Chain_minX2Links_le`, `zc2Chain_le_maxZC2X2Links`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2405_12389

/-! ### List Utilities and Segment Decompositions -/

private lemma replicate_add_split {α : Type*} (a b : ℕ) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]

private lemma list_eq_replicate_of_forall_eq {α : Type*} (l : List α) (x : α)
    (h : ∀ y ∈ l, y = x) : l = List.replicate l.length x := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [List.length_cons, List.replicate_succ, h a List.mem_cons_self,
      ← ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]

private lemma link_count_one_add_two (links : List LinkType) :
    links.count .one + links.count .two = links.length := by
  induction links with
  | nil => rfl
  | cons a tl ih =>
    cases a
    · rw [List.count_cons_self, List.count_cons_of_ne (by decide), List.length_cons]; omega
    · rw [List.count_cons_of_ne (by decide), List.count_cons_self, List.length_cons]; omega

private lemma link_eq_replicate_one_of_count_two_zero (links : List LinkType)
    (h : links.count .two = 0) : links = List.replicate links.length .one := by
  refine list_eq_replicate_of_forall_eq links .one fun y hy ↦ ?_
  cases y with
  | one => rfl
  | two =>
    have hpos : 0 < links.count .two := List.count_pos_iff.mpr hy
    omega

private lemma link_eq_replicate_two_of_count_two_eq_length (links : List LinkType)
    (h : links.count .two = links.length) : links = List.replicate links.length .two := by
  refine list_eq_replicate_of_forall_eq links .two fun y hy ↦ ?_
  cases y with
  | two => rfl
  | one =>
    have hc := link_count_one_add_two links
    have hpos : 0 < links.count .one := List.count_pos_iff.mpr hy
    omega

private lemma list_count_add_count_le (l : List ℕ) {a b : ℕ} (hab : a ≠ b) :
    l.count a + l.count b ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      rw [List.count_cons_self, List.count_cons_of_ne hab, List.length_cons]
      omega
    · rw [List.count_cons_of_ne hxa, List.count_cons, List.length_cons]
      split_ifs <;> omega

private lemma list_sum_eq_two_mul_length (l : List ℕ) (h : ∀ x ∈ l, x = 2) :
    l.sum = 2 * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, h x List.mem_cons_self,
      ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]
    omega

private lemma gamma1_le_count_two_lt_length {links : List LinkType} {x₂ : ℕ}
    (hx : links.count .two = x₂) (hxlt : x₂ < links.length) :
    gamma1 (segmentsOfLinks links) ≤ x₂ := by
  set segs := segmentsOfLinks links
  have hm : segs.length = x₂ + 1 := by rw [length_segmentsOfLinks, hx]
  have hsum : segs.sum = links.length + 2 + x₂ := by
    have hs := sum_segmentsOfLinks links
    change segs.sum = links.length + 2 + segs.length - 1 at hs
    omega
  by_contra hgt
  have hg1_eq : gamma1 segs = x₂ + 1 := by
    have : gamma1 segs ≤ segs.length := by rw [gamma1_def]; exact List.count_le_length
    omega
  have hall : ∀ l ∈ segs, l = 2 := by
    intro l hl
    have hc2 : segs.count 2 = segs.length := by rw [← gamma1_def, hg1_eq, hm]
    by_contra hne2
    have hsum_le := list_count_add_count_le segs (Ne.symm hne2)
    have hpos : 0 < segs.count l := List.count_pos_iff.mpr hl
    omega
  have hsum2 := list_sum_eq_two_mul_length segs hall
  omega

private lemma linksOfSegments_replicate_two_succ (k : ℕ) :
    linksOfSegments (List.replicate (k + 1) 2) = List.replicate k .two := by
  induction k with
  | zero =>
    rw [show List.replicate 1 2 = [2] from rfl, linksOfSegments_singleton]
    rfl
  | succ k ih =>
    conv_lhs => rw [List.replicate_succ, List.replicate_succ]
    rw [linksOfSegments_cons_cons, Nat.sub_self, List.replicate_zero, List.nil_append,
      List.singleton_append, ← List.replicate_succ, ih, List.replicate_succ]

private lemma replicate_append_singleton {α : Type*} (k : ℕ) (x : α) :
    List.replicate (k + 1) x = List.replicate k x ++ [x] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact congrArg (x :: ·) ih

private lemma linksOfSegments_cons_replicate_two (l j : ℕ) :
    linksOfSegments (l :: List.replicate j 2) =
      List.replicate (l - 2) .one ++ List.replicate j .two := by
  cases j with
  | zero => simp [linksOfSegments_singleton]
  | succ j =>
    rw [List.replicate_succ, linksOfSegments_cons_cons,
      ← List.replicate_succ, linksOfSegments_replicate_two_succ]
    simp
    rfl

private lemma linksOfSegments_twoSegs (i d j : ℕ) :
    linksOfSegments (List.replicate i 2 ++ [d] ++ List.replicate j 2) =
      List.replicate i .two ++ List.replicate (d - 2) .one ++ List.replicate j .two := by
  induction i with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.singleton_append]
    exact linksOfSegments_cons_replicate_two d j
  | succ i ih =>
    have hne : List.replicate i 2 ++ [d] ++ List.replicate j 2 ≠ [] := by simp
    cases h : List.replicate i 2 ++ [d] ++ List.replicate j 2 with
    | nil => exact absurd h hne
    | cons x xs =>
      rw [List.replicate_succ, List.cons_append, List.cons_append, List.append_assoc]
      rw [List.append_assoc] at h
      rw [h, linksOfSegments_cons_cons, Nat.sub_self, List.replicate_zero, List.nil_append,
        List.singleton_append, ← h, ← List.append_assoc, ih]
      simp [List.replicate_succ, List.append_assoc]

private lemma linksOfSegments_rep4_append (r c : ℕ) :
    linksOfSegments (List.replicate r 4 ++ [c]) =
      (List.replicate r [.one, .one, .two]).flatten ++ List.replicate (c - 2) .one := by
  induction r with
  | zero => simp [linksOfSegments_singleton]
  | succ r ih =>
    have hne : List.replicate r 4 ++ [c] ≠ [] := by simp
    cases h : List.replicate r 4 ++ [c] with
    | nil => exact absurd h hne
    | cons x xs =>
      conv_lhs => rw [List.replicate_succ, List.cons_append, h]
      rw [linksOfSegments_cons_cons, ← h, ih]
      conv_rhs => rw [List.replicate_succ, List.flatten_cons]
      simp

private lemma linksOfSegments_cons_rep4_append (a r c : ℕ) :
    linksOfSegments (a :: (List.replicate r 4 ++ [c])) =
      List.replicate (a - 2) .one ++ [.two] ++
        (List.replicate r [.one, .one, .two]).flatten ++ List.replicate (c - 2) .one := by
  cases r with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.flatten_nil, List.append_nil,
      linksOfSegments_cons_cons, linksOfSegments_singleton, List.append_assoc]
  | succ r =>
    rw [List.replicate_succ, List.cons_append, linksOfSegments_cons_cons,
      ← List.cons_append, ← List.replicate_succ, linksOfSegments_rep4_append]
    simp [List.append_assoc]

private lemma flatten_twoOneOne_succ_split (r : ℕ) :
    [.two] ++ (List.replicate r [LinkType.one, .one, .two]).flatten ++ [.one, .one] =
      (List.replicate (r + 1) [.two, .one, .one]).flatten := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons]
    conv_rhs => rw [List.replicate_succ, List.flatten_cons]
    simp only [List.cons_append, List.nil_append] at ih ⊢
    exact congrArg (LinkType.two :: LinkType.one :: LinkType.one :: ·) ih

private lemma minX2Links_eq_of_zero {n : ℕ} :
    minX2Links n 0 = List.replicate (n - 2) .one := by
  simp [minX2Links_def]

private lemma minX2Links_eq_of_full (n : ℕ) :
    minX2Links (n + 2) n = List.replicate n .two := by
  rw [minX2Links_def]
  simp only [Nat.add_sub_cancel, Nat.sub_self, List.replicate_zero, List.append_nil]
  rw [← replicate_add_split, show n / 2 + (n + 1) / 2 = n by omega]

private lemma maxZC2X2Links_eq_of_zero {n : ℕ} (hn : 6 ≤ n) :
    maxZC2X2Links n 0 = List.replicate (n - 2) .one := by
  rw [maxZC2X2Links_def]
  simp only [Nat.mul_zero, Nat.sub_zero, List.replicate_zero, List.flatten_nil, List.append_nil,
    ← replicate_add_split]
  congr 1
  omega

private abbrev twoSegs (i d j : ℕ) : List ℕ :=
  List.replicate i 2 ++ [d] ++ List.replicate j 2

private lemma twoSegs_length (i d j : ℕ) : (twoSegs i d j).length = i + j + 1 := by
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  omega

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma list_getD_replicate_lt {α : Type*} (n : ℕ) (a d : α) {i : ℕ} (hi : i < n) :
    (List.replicate n a).getD i d = a := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma list_getLastD_append_singleton {α : Type*} (xs : List α) (a d : α) :
    (xs ++ [a]).getLastD d = a := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact ih d

private lemma list_getLastD_eq_getD_sub_one (l : List ℕ) (hl : 1 ≤ l.length) :
    l.getLastD 0 = l.getD (l.length - 1) 0 := by
  induction l with
  | nil => simp at hl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b bs =>
      have h1 : 1 ≤ (b :: bs).length := by simp
      simpa [List.getLastD_cons] using ih h1

private lemma twoSegs_getD (i d j idx : ℕ) :
    (twoSegs i d j).getD idx 0 =
      if idx = i then d else if idx < i + j + 1 then 2 else 0 := by
  by_cases hlt : idx < i
  · rw [list_getD_append_left (List.replicate i 2 ++ [d]) _ 0 (by simp; omega),
      list_getD_append_left (List.replicate i 2) [d] 0 (by simp; omega),
      list_getD_replicate_lt i 2 0 hlt]
    have hne : idx ≠ i := by omega
    have htot : idx < i + j + 1 := by omega
    simp [hne, htot]
  · by_cases heq : idx = i
    · subst heq
      rw [list_getD_append_left (List.replicate idx 2 ++ [d]) _ 0 (by simp),
        list_getD_append_right (List.replicate idx 2) [d] 0 (by simp)]
      simp
    · rw [list_getD_append_right (List.replicate i 2 ++ [d]) _ 0 (by simp; omega)]
      simp only [List.length_append, List.length_replicate, List.length_singleton]
      by_cases htot : idx < i + j + 1
      · have hj : idx - (i + 1) < j := by omega
        rw [list_getD_replicate_lt j 2 0 hj]
        simp [heq, htot]
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate,
          show ¬(idx - (i + 1) < j) by omega, ↓reduceIte, Option.getD_none]
        simp [heq, htot]

private lemma twoSegs_headD (i d j : ℕ) :
    (twoSegs i d j).headD 0 = if i = 0 then d else 2 := by
  cases i with
  | zero => simp [twoSegs]
  | succ i => simp [twoSegs, List.replicate_succ]

private lemma twoSegs_getLastD (i d j : ℕ) :
    (twoSegs i d j).getLastD 0 = if j = 0 then d else 2 := by
  cases j with
  | zero => simp [twoSegs]
  | succ j =>
    dsimp only [twoSegs]
    rw [replicate_append_singleton, ← List.append_assoc]
    exact list_getLastD_append_singleton _ 2 0

private lemma twoSegs_gamma1 (i d j : ℕ) (hd : 3 ≤ d) :
    gamma1 (twoSegs i d j) = i + j := by
  simp only [gamma1_def, List.count_append, List.count_replicate, List.count_cons,
    List.count_nil, beq_self_eq_true, ↓reduceIte, beq_iff_eq, show d ≠ 2 by omega]
  omega

private lemma twoSegs_gamma4 (i d j : ℕ) :
    gamma4 (twoSegs i d j) = if d = 4 then 1 else 0 := by
  simp only [gamma4_def, List.count_append, List.count_replicate, List.count_cons,
    List.count_nil, beq_iff_eq, show (2 : ℕ) ≠ 4 by decide, ↓reduceIte]
  omega

private lemma twoSegs_gamma3_three (i j : ℕ) :
    gamma3 (twoSegs i 3 j) = i + j - 2 := by
  rw [gamma3_def, twoSegs_length]
  have hsub : i + j + 1 - 2 = i + j - 1 := by omega
  rw [hsub]
  have hfilt :
      ((Finset.Ico 1 (i + j - 1)).filter fun idx ↦
        (twoSegs i 3 j).getD (idx + 1) 0 = 3 ∨
          ((twoSegs i 3 j).getD idx 0 = 2 ∧ (twoSegs i 3 j).getD (idx + 1) 0 = 2) ∨
          ((twoSegs i 3 j).getD idx 0 ≠ 2 ∧ (twoSegs i 3 j).getD (idx + 1) 0 ≠ 2) ∨
          (twoSegs i 3 j).getD idx 0 = 3) =
        Finset.Ico 1 (i + j - 1) := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
    intro hidx
    rw [twoSegs_getD, twoSegs_getD]
    split_ifs <;> omega
  rw [hfilt, Nat.card_Ico]
  omega

private lemma twoSegs_gamma3_four_le (i d j : ℕ) (hd : 4 ≤ d) :
    gamma3 (twoSegs i d j) = (i - 2) + (j - 2) := by
  rw [gamma3_def, twoSegs_length]
  have hsub : i + j + 1 - 2 = i + j - 1 := by omega
  rw [hsub]
  have hfilt :
      ((Finset.Ico 1 (i + j - 1)).filter fun idx ↦
        (twoSegs i d j).getD (idx + 1) 0 = 3 ∨
          ((twoSegs i d j).getD idx 0 = 2 ∧ (twoSegs i d j).getD (idx + 1) 0 = 2) ∨
          ((twoSegs i d j).getD idx 0 ≠ 2 ∧ (twoSegs i d j).getD (idx + 1) 0 ≠ 2) ∨
          (twoSegs i d j).getD idx 0 = 3) =
        Finset.Ico 1 (i - 1) ∪ Finset.Ico (i + 1) (i + j - 1) := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
    rw [twoSegs_getD, twoSegs_getD]
    split_ifs <;> omega
  have hdisj : Disjoint (Finset.Ico 1 (i - 1)) (Finset.Ico (i + 1) (i + j - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1 hx2
    omega
  rw [hfilt, Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico]
  omega

private lemma twoSegs_interiorLenTwoCount (i d j : ℕ) (hd : 3 ≤ d) (hij : 3 ≤ i + j) :
    interiorLenTwoCount (twoSegs i d j) =
      if 2 ≤ i ∧ 2 ≤ j then i + j - 4 else i + j - 3 := by
  rw [interiorLenTwoCount_def, twoSegs_length]
  have hsub : i + j + 1 - 2 = i + j - 1 := by omega
  rw [hsub]
  by_cases hmid : 2 ≤ i ∧ 2 ≤ j
  · have hfilt :
        ((Finset.Ico 2 (i + j - 1)).filter fun idx ↦ (twoSegs i d j).getD idx 0 = 2) =
          Finset.Ico 2 (i + j - 1) \ {i} := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_singleton]
      rw [twoSegs_getD]
      split_ifs <;> omega
    have hi_mem : i ∈ Finset.Ico 2 (i + j - 1) := by
      simp only [Finset.mem_Ico]
      omega
    rw [hfilt, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hi_mem),
      Nat.card_Ico, Finset.card_singleton]
    simp only [hmid, and_self, ↓reduceIte]
    omega
  · have hfilt :
        ((Finset.Ico 2 (i + j - 1)).filter fun idx ↦ (twoSegs i d j).getD idx 0 = 2) =
          Finset.Ico 2 (i + j - 1) := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
      intro hidx
      rw [twoSegs_getD]
      split_ifs <;> omega
    rw [hfilt, Nat.card_Ico]
    simp only [hmid, ↓reduceIte]
    omega

private lemma twoSegs_gamma5 (i d j : ℕ) (hd : 3 ≤ d) (hij : 3 ≤ i + j) :
    gamma5 (twoSegs i d j) =
      (i : ℤ) + (j : ℤ) - 2 - (if i = 1 then 1 else 0) - (if j = 1 then 1 else 0)
        - 2 * (if 2 ≤ i ∧ 2 ≤ j then 1 else 0) := by
  rw [gamma5_eq_interiorLenTwoCount, twoSegs_length, twoSegs_interiorLenTwoCount i d j hd hij,
    twoSegs_getD, twoSegs_getD]
  have hl2 : (if (if (1 : ℕ) = i then d else if 1 < i + j + 1 then 2 else 0) = 2 then
      (1 : ℤ) else 0) = if i = 1 then 0 else 1 := by
    split_ifs <;> omega
  have hsub : i + j + 1 - 2 = i + j - 1 := by omega
  have hlm1 : (if (if i + j - 1 = i then d else if i + j - 1 < i + j + 1 then 2 else 0) = 2 then
      (1 : ℤ) else 0) = if j = 1 then 0 else 1 := by
    split_ifs <;> omega
  rw [hsub]
  change 2 * ((if 2 ≤ i ∧ 2 ≤ j then i + j - 4 else i + j - 3 : ℕ) : ℤ) - ↑(i + j + 1) +
    (if (if (1 : ℕ) = i then d else if 1 < i + j + 1 then 2 else 0) = 2 then (1 : ℤ) else 0) +
    (if (if i + j - 1 = i then d else if i + j - 1 < i + j + 1 then 2 else 0) = 2 then (1 : ℤ)
      else 0) + 3 = _
  rw [hl2, hlm1]
  by_cases hmid : 2 ≤ i ∧ 2 ≤ j
  · simp only [hmid, and_self, ↓reduceIte]
    split_ifs <;> omega
  · simp only [hmid, ↓reduceIte]
    split_ifs <;> omega

private lemma segmentsOfLinks_minX2Links {n x₂ : ℕ} (hx : x₂ < n - 2) :
    segmentsOfLinks (minX2Links n x₂) =
      twoSegs (x₂ / 2) (n - x₂) ((x₂ + 1) / 2) := by
  have heq : minX2Links n x₂ =
      linksOfSegments (twoSegs (x₂ / 2) (n - x₂) ((x₂ + 1) / 2)) := by
    rw [minX2Links_def, linksOfSegments_twoSegs, show n - x₂ - 2 = n - 2 - x₂ by omega]
  rw [heq]
  refine segmentsOfLinks_linksOfSegments (by simp) fun l hl ↦ ?_
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
    or_false] at hl
  rcases hl with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega

private lemma segmentsOfLinks_maxZC2X2Links {n x₂ : ℕ} (hx : 1 ≤ x₂) (hb : 3 * x₂ + 6 ≤ n) :
    segmentsOfLinks (maxZC2X2Links n x₂) =
      [5 + (n - 3 * x₂ - 6) / 2] ++ List.replicate (x₂ - 1) 4 ++
        [5 + (n - 3 * x₂ - 6 + 1) / 2] := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hx
  clear hx
  set k := n - 3 * (1 + r) - 6
  have heq : maxZC2X2Links n (1 + r) =
      linksOfSegments ([5 + k / 2] ++ List.replicate r 4 ++ [5 + (k + 1) / 2]) := by
    rw [Nat.add_comm 1 r, maxZC2X2Links_def, List.singleton_append, List.cons_append,
      linksOfSegments_cons_rep4_append,
      show 5 + k / 2 - 2 = 3 + k / 2 by omega,
      show 5 + (k + 1) / 2 - 2 = 2 + (1 + (k + 1) / 2) by omega,
      replicate_add_split 2 (1 + (k + 1) / 2) LinkType.one]
    conv_lhs => rw [← flatten_twoOneOne_succ_split r]
    simp [k, Nat.add_comm 1 r, List.append_assoc,
      show List.replicate 2 LinkType.one = [.one, .one] from rfl]
  rw [heq, show 1 + r - 1 = r by omega]
  refine segmentsOfLinks_linksOfSegments (by simp) fun l hl ↦ ?_
  simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil,
    or_false] at hl
  rcases hl with (rfl | ⟨_, rfl⟩) | rfl <;> omega

private lemma sum_range_count_eq (l : List ℕ) (x : ℕ) :
    ∑ j ∈ Finset.range l.length, (if l.getD j 0 = x then 1 else 0) = l.count x := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.count_cons]
    simp only [List.getD_cons_zero, List.getD_cons_succ, ih, beq_iff_eq]

private lemma sum_eq_sum_range_getD (l : List ℕ) :
    l.sum = ∑ k ∈ Finset.range l.length, l.getD k 0 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, List.getD_cons_zero]
    simp only [List.getD_cons_succ, ih]
    omega

private lemma sum_range_split_four_le (w : ℕ → ℕ) {m : ℕ} (hm : 4 ≤ m) :
    ∑ j ∈ Finset.range m, w j =
      w 0 + w 1 + (∑ j ∈ Finset.Ico 2 (m - 2), w j) + w (m - 2) + w (m - 1) := by
  have h1 : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h2 : Finset.Ico 1 m = insert 1 (Finset.Ico 2 m) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have h3 : Finset.Ico 2 m = Finset.Ico 2 (m - 1) ∪ {m - 1} := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
  have h4 : Finset.Ico 2 (m - 1) = Finset.Ico 2 (m - 2) ∪ {m - 2} := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
  rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp),
    h3, Finset.sum_union (by rw [Finset.disjoint_right]; intro x hx; simp at hx ⊢; omega),
    h4, Finset.sum_union (by rw [Finset.disjoint_right]; intro x hx; simp at hx ⊢; omega),
    Finset.sum_singleton, Finset.sum_singleton]
  ring

/-! ### Non-Fixed $ZC_2$ Functional and Combinatorial Bounds (`L934–943`) -/

private def zc2NonFixed (segs : List ℕ) : ℤ :=
  let m : ℕ := segs.length; let l₁ : ℕ := segs.headD 0; let l₂ : ℕ := segs.getD 1 0
  let l₃ : ℕ := segs.getD 2 0; let lₘ₂ : ℕ := segs.getD (m - 3) 0
  let lₘ₁ : ℕ := segs.getD (m - 2) 0; let lₘ : ℕ := segs.getLastD 0;
  (-9) * (gamma1 segs : ℤ)
    - 6 * ((if l₁ = 2 then (1 : ℤ) else 0) + (if lₘ = 2 then 1 else 0))
    - 4 * ((if l₁ = 3 then (1 : ℤ) else 0) + (if lₘ = 3 then 1 else 0))
    - 2 * ((if l₁ = 4 then (1 : ℤ) else 0) + (if lₘ = 4 then 1 else 0))
    - ((if 3 ≤ m ∧ l₁ = 2 ∧ l₂ = 2 ∧ l₃ = 2 then (1 : ℤ) else 0)
        + (if 3 ≤ m ∧ lₘ₂ = 2 ∧ lₘ₁ = 2 ∧ lₘ = 2 then 1 else 0))
    + (if 2 ≤ m ∧ l₁ = 2 ∧ 4 ≤ l₂ then (1 : ℤ) else 0)
    + (if 2 ≤ m ∧ lₘ = 2 ∧ 4 ≤ lₘ₁ then 1 else 0)
    + (gamma3 segs : ℤ) + (gamma4 segs : ℤ)
    + (if 4 ≤ m then gamma5 segs else 0)

private lemma zc2FormulaInt_eq_add_zc2NonFixed (n : ℕ) (segs : List ℕ) :
    zc2FormulaInt n segs = 48 * (n : ℤ) + 34 * (segs.length : ℤ) + zc2NonFixed segs - 112 := by
  rw [zc2FormulaInt_def]
  unfold zc2NonFixed
  ring

private lemma zc2NonFixed_twoSegs_eval {i d j : ℕ} (hd : 3 ≤ d) (hij : 4 ≤ i + j) :
    zc2NonFixed (twoSegs i d j) =
      if d = 3 then
        -7 * ((i + j : ℕ) : ℤ) - 2
          + (if i = 0 then -4 else if i = 1 then -7 else if i = 2 then -8 else -9)
          + (if j = 0 then -4 else if j = 1 then -7 else if j = 2 then -8 else -9)
      else
        -7 * ((i + j : ℕ) : ℤ) - 4 + (if d = 4 then 1 else 0)
          + (if i = 0 then (if d = 4 then 0 else 2)
              else if i = 1 then -5 else if i = 2 then -8 else -9)
          + (if j = 0 then (if d = 4 then 0 else 2)
              else if j = 1 then -5 else if j = 2 then -8 else -9) := by
  unfold zc2NonFixed
  dsimp only
  rw [twoSegs_length, twoSegs_gamma1 i d j hd, twoSegs_gamma4 i d j,
    twoSegs_gamma5 i d j hd (by omega), twoSegs_headD, twoSegs_getLastD,
    twoSegs_getD, twoSegs_getD, twoSegs_getD, twoSegs_getD]
  have hm4 : 4 ≤ i + j + 1 := by omega
  have hm3 : 3 ≤ i + j + 1 := by omega
  have hm2 : 2 ≤ i + j + 1 := by omega
  have h3a : (if i = 0 then d else 2) = 2 ∧
      (if (1 : ℕ) = i then d else if 1 < i + j + 1 then 2 else 0) = 2 ∧
      (if (2 : ℕ) = i then d else if 2 < i + j + 1 then 2 else 0) = 2 ↔ 3 ≤ i := by
    split_ifs <;> omega
  have h3b : (if i + j + 1 - 3 = i then d else if i + j + 1 - 3 < i + j + 1 then 2 else 0) = 2 ∧
      (if i + j + 1 - 2 = i then d else if i + j + 1 - 2 < i + j + 1 then 2 else 0) = 2 ∧
      (if j = 0 then d else 2) = 2 ↔ 3 ≤ j := by
    split_ifs <;> omega
  have h4a : ((if i = 0 then d else 2) = 2 ∧
      4 ≤ if (1 : ℕ) = i then d else if 1 < i + j + 1 then 2 else 0) ↔ (i = 1 ∧ 4 ≤ d) := by
    split_ifs <;> omega
  have h4b : ((if j = 0 then d else 2) = 2 ∧
      4 ≤ if i + j + 1 - 2 = i then d else if i + j + 1 - 2 < i + j + 1 then 2 else 0) ↔
      (j = 1 ∧ 4 ≤ d) := by
    split_ifs <;> omega
  simp only [hm4, hm3, hm2, true_and, h3a, h3b, h4a, h4b, ↓reduceIte]
  have hsplit2 : (if 2 ≤ i ∧ 2 ≤ j then (0 : ℤ) else 2) =
      (if 2 ≤ i then 0 else 2) + (if 2 ≤ j then 0 else 2) := by
    by_cases hi : 2 ≤ i <;> by_cases hj : 2 ≤ j <;> simp [hi, hj]; omega
  have h2e : -2 * (if 2 ≤ i ∧ 2 ≤ j then (1 : ℤ) else 0) =
      -2 + (if 2 ≤ i ∧ 2 ≤ j then 0 else 2) := by
    split_ifs <;> omega
  have hsub2 : ((i + j - 2 : ℕ) : ℤ) = (i : ℤ) + (j : ℤ) - 2 := by omega
  have h2_if : ∀ k u : ℕ, 3 ≤ u → ((if k = 0 then u else 2) = 2 ↔ k ≠ 0) := fun k u hu ↦ by
    split_ifs <;> omega
  have h3_if : ∀ k u : ℕ, 3 ≤ u → ((if k = 0 then u else 2) = 3 ↔ k = 0 ∧ u = 3) := fun k u _ ↦ by
    split_ifs <;> omega
  have h4_if : ∀ k u : ℕ, 3 ≤ u → ((if k = 0 then u else 2) = 4 ↔ k = 0 ∧ u = 4) := fun k u _ ↦ by
    split_ifs <;> omega
  by_cases hd3 : d = 3
  · subst hd3
    rw [twoSegs_gamma3_three]
    simp only [h2_if _ 3 hd, h3_if _ 3 hd, h4_if _ 3 hd, and_true, and_false,
      show (3 : ℕ) ≠ 4 by decide, show ¬(4 ≤ (3 : ℕ)) by decide, ↓reduceIte]
    have hi_p :
        -6 * (if i ≠ 0 then (1 : ℤ) else 0) - 4 * (if i = 0 then 1 else 0) -
          (if 3 ≤ i then 1 else 0) - (if i = 1 then 1 else 0) + (if 2 ≤ i then 0 else 2) =
        2 + (if i = 0 then -4 else if i = 1 then -7 else if i = 2 then -8 else -9) := by
      split_ifs <;> omega
    have hj_p :
        -6 * (if j ≠ 0 then (1 : ℤ) else 0) - 4 * (if j = 0 then 1 else 0) -
          (if 3 ≤ j then 1 else 0) - (if j = 1 then 1 else 0) + (if 2 ≤ j then 0 else 2) =
        2 + (if j = 0 then -4 else if j = 1 then -7 else if j = 2 then -8 else -9) := by
      split_ifs <;> omega
    rw [hsub2]
    simp only [Nat.cast_add, Nat.cast_zero]
    linarith [h2e, hsplit2, hi_p, hj_p]
  · have hd4 : 4 ≤ d := by omega
    rw [twoSegs_gamma3_four_le i d j hd4]
    simp only [h2_if _ d hd, h3_if _ d hd, h4_if _ d hd, hd3, hd4, and_false, and_true, ↓reduceIte]
    have hi_sub : ((i - 2 : ℕ) : ℤ) =
        (i : ℤ) - 2 + (if i = 0 then 2 else if i = 1 then 1 else 0) := by
      split_ifs <;> omega
    have hj_sub : ((j - 2 : ℕ) : ℤ) =
        (j : ℤ) - 2 + (if j = 0 then 2 else if j = 1 then 1 else 0) := by
      split_ifs <;> omega
    have hi_p :
        -6 * (if i ≠ 0 then (1 : ℤ) else 0) - 2 * (if i = 0 ∧ d = 4 then 1 else 0) -
          (if 3 ≤ i then 1 else 0) + (if i = 0 then 2 else if i = 1 then 1 else 0) +
          (if 2 ≤ i then 0 else 2) =
        2 + (if i = 0 then (if d = 4 then 0 else 2)
              else if i = 1 then -5 else if i = 2 then -8 else -9) := by
      by_cases hd4eq : d = 4 <;> simp only [hd4eq, and_true, and_false, ↓reduceIte] <;>
        split_ifs <;> omega
    have hj_p :
        -6 * (if j ≠ 0 then (1 : ℤ) else 0) - 2 * (if j = 0 ∧ d = 4 then 1 else 0) -
          (if 3 ≤ j then 1 else 0) + (if j = 0 then 2 else if j = 1 then 1 else 0) +
          (if 2 ≤ j then 0 else 2) =
        2 + (if j = 0 then (if d = 4 then 0 else 2)
              else if j = 1 then -5 else if j = 2 then -8 else -9) := by
      by_cases hd4eq : d = 4 <;> simp only [hd4eq, and_true, and_false, ↓reduceIte] <;>
        split_ifs <;> omega
    have hd4_cast : ((if d = 4 then 1 else 0 : ℕ) : ℤ) = if d = 4 then 1 else 0 := by
      split_ifs <;> rfl
    simp only [Nat.cast_add]
    rw [hi_sub, hj_sub, hd4_cast]
    linarith [h2e, hsplit2, hi_p, hj_p]

private lemma zc2NonFixed_minTwoSegs_le_twoSegs {i d j : ℕ} (hd : 3 ≤ d) (hij : 4 ≤ i + j) :
    zc2NonFixed (twoSegs ((i + j) / 2) d ((i + j + 1) / 2)) ≤ zc2NonFixed (twoSegs i d j) := by
  have hsum : (i + j) / 2 + (i + j + 1) / 2 = i + j := by omega
  rw [zc2NonFixed_twoSegs_eval hd (by omega), zc2NonFixed_twoSegs_eval hd hij, hsum]
  set x := i + j
  have h2a : 2 ≤ x / 2 := by omega
  have h2b : 2 ≤ (x + 1) / 2 := by omega
  have hfa : (if x / 2 = 0 then (-4 : ℤ) else if x / 2 = 1 then -7
      else if x / 2 = 2 then -8 else -9) ≤ -8 := by
    split_ifs <;> omega
  have hfb : (if (x + 1) / 2 = 0 then (-4 : ℤ) else if (x + 1) / 2 = 1 then -7
      else if (x + 1) / 2 = 2 then -8 else -9) ≤ -8 := by
    split_ifs <;> omega
  by_cases hd3 : d = 3
  · simp only [hd3, ↓reduceIte]
    by_cases hx5 : x ≤ 5
    · have hcase : x = 4 ∨ x = 5 := by omega
      rcases hcase with hx4 | hx5'
      · rw [hx4]
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi3 <;>
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | rfl | hj3 <;>
          norm_num <;> omega
      · rw [hx5']
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi3 <;>
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | rfl | hj3 <;>
          norm_num <;> omega
    · have ha3 : 3 ≤ x / 2 := by omega
      have hb3 : 3 ≤ (x + 1) / 2 := by omega
      simp only [show x / 2 ≠ 0 by omega, show x / 2 ≠ 1 by omega, show x / 2 ≠ 2 by omega,
        show (x + 1) / 2 ≠ 0 by omega, show (x + 1) / 2 ≠ 1 by omega,
        show (x + 1) / 2 ≠ 2 by omega, ↓reduceIte]
      split_ifs <;> omega
  · simp only [hd3, ↓reduceIte]
    by_cases hx5 : x ≤ 5
    · have hcase : x = 4 ∨ x = 5 := by omega
      rcases hcase with hx4 | hx5'
      · rw [hx4]
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi3 <;>
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | rfl | hj3 <;>
          by_cases hd4 : d = 4 <;>
          simp [hd4] <;> omega
      · rw [hx5']
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi3 <;>
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | rfl | hj3 <;>
          by_cases hd4 : d = 4 <;>
          simp [hd4] <;> omega
    · have ha3 : 3 ≤ x / 2 := by omega
      have hb3 : 3 ≤ (x + 1) / 2 := by omega
      simp only [show x / 2 ≠ 0 by omega, show x / 2 ≠ 1 by omega, show x / 2 ≠ 2 by omega,
        show (x + 1) / 2 ≠ 0 by omega, show (x + 1) / 2 ≠ 1 by omega,
        show (x + 1) / 2 ≠ 2 by omega, ↓reduceIte]
      split_ifs <;> omega

private lemma zc2NonFixed_minTwoSegs_le_upper {x d : ℕ} (hd : 3 ≤ d) (hx : 4 ≤ x) :
    zc2NonFixed (twoSegs (x / 2) d ((x + 1) / 2)) ≤ -7 * (x : ℤ) - 18 := by
  rw [zc2NonFixed_twoSegs_eval hd (by omega), show x / 2 + (x + 1) / 2 = x by omega]
  have ha : 2 ≤ x / 2 := by omega
  have hb : 2 ≤ (x + 1) / 2 := by omega
  split_ifs <;> omega

private lemma exists_twoSegs_of_sum_ne_two_eq_one {segs : List ℕ} {d : ℕ} (hm : 5 ≤ segs.length)
    (_hge2 : ∀ l ∈ segs, 2 ≤ l) (hsum : segs.sum = d + 2 * (segs.length - 1))
    (hW : ∑ j ∈ Finset.range segs.length, (if segs.getD j 0 = 2 then 0 else 1) = 1) :
    ∃ i j, i + j = segs.length - 1 ∧ segs = twoSegs i d j := by
  set m := segs.length
  let w : ℕ → ℕ := fun j ↦ if segs.getD j 0 = 2 then 0 else 1
  change ∑ j ∈ Finset.range m, w j = 1 at hW
  have hw_le : ∀ j, w j ≤ 1 := fun j ↦ by dsimp only [w]; split_ifs <;> omega
  have hex : ∃ i ∈ Finset.range m, w i = 1 := by
    by_contra hnone
    have hzero : ∀ j ∈ Finset.range m, w j = 0 := fun j hj ↦ by
      have := hw_le j
      by_contra hne
      exact hnone ⟨j, hj, by omega⟩
    have hz : ∑ j ∈ Finset.range m, w j = 0 := Finset.sum_eq_zero hzero
    omega
  obtain ⟨i, hi_mem, hi_one⟩ := hex
  have hi_lt : i < m := Finset.mem_range.mp hi_mem
  have hothers : ∀ k ∈ Finset.range m, k ≠ i → w k = 0 := by
    intro k hk hne
    have hle : w i + w k ≤ ∑ j ∈ Finset.range m, w j := by
      have hpair : ({i, k} : Finset ℕ) ⊆ Finset.range m := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hi_mem
        · rw [Finset.mem_singleton.mp hz']; exact hk
      have hs : ∑ j ∈ ({i, k} : Finset ℕ), w j ≤ ∑ j ∈ Finset.range m, w j :=
        Finset.sum_le_sum_of_subset hpair
      rw [Finset.sum_pair hne.symm] at hs
      exact hs
    omega
  have hk_two : ∀ k, k < m → k ≠ i → segs.getD k 0 = 2 := by
    intro k hk hne
    have h0 := hothers k (Finset.mem_range.mpr hk) hne
    dsimp only [w] at h0
    by_cases h : segs.getD k 0 = 2
    · exact h
    · exfalso
      simp only [h, ↓reduceIte] at h0
      omega
  have hsum_eq : segs.sum = ∑ k ∈ Finset.range m, segs.getD k 0 := sum_eq_sum_range_getD segs
  have hsum_split : ∑ k ∈ Finset.range m, segs.getD k 0 =
      segs.getD i 0 + 2 * (m - 1) := by
    rw [← Finset.add_sum_erase _ _ hi_mem]
    have herase : ∑ k ∈ (Finset.range m).erase i, segs.getD k 0 =
        ∑ _k ∈ (Finset.range m).erase i, 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_erase, Finset.mem_range] at hk
      exact hk_two k hk.2 hk.1
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem hi_mem, Finset.card_range, smul_eq_mul]
    omega
  have hdi : segs.getD i 0 = d := by omega
  refine ⟨i, m - 1 - i, by omega, List.ext_getElem (by rw [twoSegs_length]; omega) ?_⟩
  intro k hk1 hk2
  have hk_getD : segs[k] = segs.getD k 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some]
  have hk_twoSegs : (twoSegs i d (m - 1 - i))[k] = (twoSegs i d (m - 1 - i)).getD k 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]
  rw [hk_getD, hk_twoSegs, twoSegs_getD]
  by_cases hki : k = i
  · subst hki; simp only [↓reduceIte, hdi]
  · have hlt : k < i + (m - 1 - i) + 1 := by omega
    simp only [hki, hlt, ↓reduceIte]
    exact hk_two k hk1 hki

private lemma zc2NonFixed_ge_of_two_le_w {segs : List ℕ} (hm : 5 ≤ segs.length)
    (hW : 2 ≤ ∑ j ∈ Finset.range segs.length, (if segs.getD j 0 = 2 then 0 else 1)) :
    -7 * ((segs.length : ℤ) - 1) - 17 ≤ zc2NonFixed segs := by
  set m := segs.length
  let w : ℕ → ℕ := fun j ↦ if segs.getD j 0 = 2 then 0 else 1
  set W := ∑ j ∈ Finset.range m, w j
  have hW_split := sum_range_split_four_le w (by omega : 4 ≤ m)
  have hg1 : gamma1 segs + W = m := by
    rw [gamma1_def, ← sum_range_count_eq segs 2]
    have hadd : ∑ j ∈ Finset.range m, ((if segs.getD j 0 = 2 then 1 else 0) + w j) =
        ∑ _j ∈ Finset.range m, 1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [w]; split_ifs <;> omega
    rw [Finset.sum_add_distrib] at hadd
    simpa [W] using hadd
  have hint2 : interiorLenTwoCount segs + ∑ j ∈ Finset.Ico 2 (m - 2), w j = m - 4 := by
    rw [interiorLenTwoCount_def]
    have hcard : ((Finset.Ico 2 (m - 2)).filter fun idx ↦ segs.getD idx 0 = 2).card =
        ∑ idx ∈ Finset.Ico 2 (m - 2), (if segs.getD idx 0 = 2 then 1 else 0) := by
      rw [Finset.card_filter]
    rw [hcard]
    have hadd : ∑ j ∈ Finset.Ico 2 (m - 2),
        ((if segs.getD j 0 = 2 then 1 else 0) + w j) = ∑ _j ∈ Finset.Ico 2 (m - 2), 1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [w]; split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hadd
    omega
  set Q : ℕ → Prop := fun idx ↦
    segs.getD (idx + 1) 0 = 3 ∨
      (segs.getD idx 0 = 2 ∧ segs.getD (idx + 1) 0 = 2) ∨
      (segs.getD idx 0 ≠ 2 ∧ segs.getD (idx + 1) 0 ≠ 2) ∨
      segs.getD idx 0 = 3
  have hsplit3 : ((Finset.Ico 1 (m - 2)).filter Q).card +
      ((Finset.Ico 1 (m - 2)).filter fun j ↦ ¬ Q j).card = m - 3 := by
    rw [Finset.card_filter_add_card_filter_not, Nat.card_Ico]; omega
  have hbad3 : ((Finset.Ico 1 (m - 2)).filter fun j ↦ ¬ Q j).card ≤
      ∑ j ∈ Finset.Ico 1 (m - 2), (w j + w (j + 1)) := by
    calc ((Finset.Ico 1 (m - 2)).filter fun j ↦ ¬ Q j).card
        = ∑ _j ∈ (Finset.Ico 1 (m - 2)).filter fun j ↦ ¬ Q j, 1 := by simp
      _ ≤ ∑ j ∈ (Finset.Ico 1 (m - 2)).filter fun j ↦ ¬ Q j, (w j + w (j + 1)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        simp only [Finset.mem_filter, Q, not_or, not_and, not_not] at hj
        dsimp only [w]
        by_cases h1 : segs.getD j 0 = 2
        · have h2 : segs.getD (j + 1) 0 ≠ 2 := hj.2.2.1 h1
          simp only [h1, h2, ↓reduceIte]; omega
        · have h2 : segs.getD (j + 1) 0 = 2 := hj.2.2.2.1 h1
          simp only [h1, h2, ↓reduceIte]; omega
      _ ≤ ∑ j ∈ Finset.Ico 1 (m - 2), (w j + w (j + 1)) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum_bad : ∑ j ∈ Finset.Ico 1 (m - 2), (w j + w (j + 1)) =
      w 1 + 2 * (∑ j ∈ Finset.Ico 2 (m - 2), w j) + w (m - 2) := by
    rw [Finset.sum_add_distrib]
    have hs1 : ∑ j ∈ Finset.Ico 1 (m - 2), w j =
        w 1 + ∑ j ∈ Finset.Ico 2 (m - 2), w j := by
      have hleft : Finset.Ico 1 (m - 2) = insert 1 (Finset.Ico 2 (m - 2)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hleft, Finset.sum_insert (by simp)]
    have hs2 : ∑ j ∈ Finset.Ico 1 (m - 2), w (j + 1) =
        (∑ j ∈ Finset.Ico 2 (m - 2), w j) + w (m - 2) := by
      have hr1 : ∑ j ∈ Finset.Ico 1 (m - 2), w (j + 1) =
          ∑ j ∈ Finset.Ico 2 (m - 1), w j := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
          show m - 2 - 1 = m - 3 by omega, show m - 1 - 2 = m - 3 by omega]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show 1 + k + 1 = 2 + k by omega]
      have hright : Finset.Ico 2 (m - 1) = Finset.Ico 2 (m - 2) ∪ {m - 2} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
      rw [hr1, hright,
        Finset.sum_union (by rw [Finset.disjoint_right]; intro x hx; simp at hx ⊢; omega),
        Finset.sum_singleton]
    rw [hs1, hs2]
    ring
  have hg3_bound : (gamma3 segs : ℤ) ≥
      (m : ℤ) - 3 - (2 * (W : ℤ) - 2 * (w 0 : ℤ) - (w 1 : ℤ) - (w (m - 2) : ℤ) -
        2 * (w (m - 1) : ℤ)) := by
    have hg3_def : gamma3 segs = ((Finset.Ico 1 (m - 2)).filter Q).card := gamma3_def segs
    rw [← hg3_def] at hsplit3
    omega
  have hg5_eq : gamma5 segs =
      (m : ℤ) - 2 * (W : ℤ) - 3 + 2 * (w 0 : ℤ) + (w 1 : ℤ) + (w (m - 2) : ℤ) +
        2 * (w (m - 1) : ℤ) := by
    rw [gamma5_eq_interiorLenTwoCount]
    have hw1 : (if segs.getD 1 0 = 2 then (1 : ℤ) else 0) = 1 - (w 1 : ℤ) := by
      dsimp only [w]; split_ifs <;> omega
    have hwm2 : (if segs.getD (m - 2) 0 = 2 then (1 : ℤ) else 0) = 1 - (w (m - 2) : ℤ) := by
      dsimp only [w]; split_ifs <;> omega
    change 2 * (interiorLenTwoCount segs : ℤ) - (m : ℤ) +
      (if segs.getD 1 0 = 2 then (1 : ℤ) else 0) +
      (if segs.getD (m - 2) 0 = 2 then (1 : ℤ) else 0) + 3 = _
    rw [hw1, hwm2]
    omega
  have hl1_eq : segs.headD 0 = segs.getD 0 0 := by cases segs <;> rfl
  have hlm_eq : segs.getLastD 0 = segs.getD (m - 1) 0 :=
    list_getLastD_eq_getD_sub_one segs (by omega)
  have hw0_2 : (if segs.headD 0 = 2 then (1 : ℤ) else 0) = 1 - (w 0 : ℤ) := by
    rw [hl1_eq]; dsimp only [w]; split_ifs <;> omega
  have hwm_2 : (if segs.getLastD 0 = 2 then (1 : ℤ) else 0) = 1 - (w (m - 1) : ℤ) := by
    rw [hlm_eq]; dsimp only [w]; split_ifs <;> omega
  have hend0 : 4 * (if segs.headD 0 = 3 then (1 : ℤ) else 0) +
      2 * (if segs.headD 0 = 4 then (1 : ℤ) else 0) ≤ 4 * (w 0 : ℤ) := by
    rw [hl1_eq]; dsimp only [w]; split_ifs <;> omega
  have hendm : 4 * (if segs.getLastD 0 = 3 then (1 : ℤ) else 0) +
      2 * (if segs.getLastD 0 = 4 then (1 : ℤ) else 0) ≤ 4 * (w (m - 1) : ℤ) := by
    rw [hlm_eq]; dsimp only [w]; split_ifs <;> omega
  unfold zc2NonFixed
  change -9 * (gamma1 segs : ℤ) -
      6 * ((if segs.headD 0 = 2 then (1 : ℤ) else 0) +
        (if segs.getLastD 0 = 2 then 1 else 0)) -
      4 * ((if segs.headD 0 = 3 then (1 : ℤ) else 0) +
        (if segs.getLastD 0 = 3 then 1 else 0)) -
      2 * ((if segs.headD 0 = 4 then (1 : ℤ) else 0) +
        (if segs.getLastD 0 = 4 then 1 else 0)) -
      ((if 3 ≤ m ∧ segs.headD 0 = 2 ∧ segs.getD 1 0 = 2 ∧ segs.getD 2 0 = 2 then (1 : ℤ) else 0) +
        (if 3 ≤ m ∧ segs.getD (m - 3) 0 = 2 ∧ segs.getD (m - 2) 0 = 2 ∧
            segs.getLastD 0 = 2 then 1 else 0)) +
      (if 2 ≤ m ∧ segs.headD 0 = 2 ∧ 4 ≤ segs.getD 1 0 then (1 : ℤ) else 0) +
      (if 2 ≤ m ∧ segs.getLastD 0 = 2 ∧ 4 ≤ segs.getD (m - 2) 0 then 1 else 0) +
      (gamma3 segs : ℤ) + (gamma4 segs : ℤ) +
      (if 4 ≤ m then gamma5 segs else 0) ≥ _
  have hm4 : 4 ≤ m := by omega
  simp only [hm4, ↓reduceIte, hw0_2, hwm_2, hg5_eq]
  have h3a : (if 3 ≤ m ∧ segs.headD 0 = 2 ∧ segs.getD 1 0 = 2 ∧ segs.getD 2 0 = 2 then
      (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> omega
  have h3b : (if 3 ≤ m ∧ segs.getD (m - 3) 0 = 2 ∧ segs.getD (m - 2) 0 = 2 ∧
      segs.getLastD 0 = 2 then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> omega
  have hpos1 : 0 ≤ (if 2 ≤ m ∧ segs.headD 0 = 2 ∧ 4 ≤ segs.getD 1 0 then (1 : ℤ) else 0) := by
    split_ifs <;> omega
  have hpos2 : 0 ≤ (if 2 ≤ m ∧ segs.getLastD 0 = 2 ∧ 4 ≤ segs.getD (m - 2) 0 then
      (1 : ℤ) else 0) := by
    split_ifs <;> omega
  have hg1z : (gamma1 segs : ℤ) + (W : ℤ) = (m : ℤ) := by exact_mod_cast hg1
  have hWz : (2 : ℤ) ≤ (W : ℤ) := by exact_mod_cast hW
  linarith [hg1z, hWz, hg3_bound, hend0, hendm, h3a, h3b, hpos1, hpos2,
    Int.natCast_nonneg (gamma4 segs), Int.natCast_nonneg (w 0),
    Int.natCast_nonneg (w 1), Int.natCast_nonneg (w (m - 2)), Int.natCast_nonneg (w (m - 1))]

private lemma zc2NonFixed_two (a b : ℕ) :
    zc2NonFixed [a, b] =
      -15 * (if a = 2 then (1 : ℤ) else 0) - 15 * (if b = 2 then 1 else 0) -
        4 * (if a = 3 then 1 else 0) - 4 * (if b = 3 then 1 else 0) -
        (if a = 4 then 1 else 0) - (if b = 4 then 1 else 0) +
        (if a = 2 ∧ 4 ≤ b then 1 else 0) + (if b = 2 ∧ 4 ≤ a then 1 else 0) := by
  unfold zc2NonFixed; dsimp only
  have hg1 : (gamma1 [a, b] : ℤ) =
      (if a = 2 then (1 : ℤ) else 0) + (if b = 2 then 1 else 0) := by
    simp only [gamma1_def, List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
  have hg3 : gamma3 [a, b] = 0 := by simp [gamma3_def]
  have hg4 : (gamma4 [a, b] : ℤ) =
      (if a = 4 then (1 : ℤ) else 0) + (if b = 4 then 1 else 0) := by
    simp only [gamma4_def, List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
  have hlen : ([a, b] : List ℕ).length = 2 := rfl
  have hl1 : ([a, b] : List ℕ).headD 0 = a := rfl
  have hl2 : ([a, b] : List ℕ).getD 1 0 = b := rfl
  have hlm1 : ([a, b] : List ℕ).getD (2 - 2) 0 = a := rfl
  have hlm : ([a, b] : List ℕ).getLastD 0 = b := rfl
  rw [hg1, hg3, hg4, hlen, hl1, hl2, hlm1, hlm]
  simp only [Nat.cast_zero, show ¬(4 ≤ (2 : ℕ)) by decide, show ¬(3 ≤ (2 : ℕ)) by decide,
    show (2 : ℕ) ≤ 2 by decide, true_and, false_and, ↓reduceIte]
  ring

private lemma zc2NonFixed_three (a b c : ℕ) :
    zc2NonFixed [a, b, c] =
      -15 * (if a = 2 then (1 : ℤ) else 0) - 9 * (if b = 2 then 1 else 0) -
        15 * (if c = 2 then 1 else 0) -
        4 * (if a = 3 then 1 else 0) - 4 * (if c = 3 then 1 else 0) -
        (if a = 4 then 1 else 0) + (if b = 4 then 1 else 0) - (if c = 4 then 1 else 0) -
        2 * (if a = 2 ∧ b = 2 ∧ c = 2 then 1 else 0) +
        (if a = 2 ∧ 4 ≤ b then 1 else 0) + (if c = 2 ∧ 4 ≤ b then 1 else 0) := by
  unfold zc2NonFixed; dsimp only
  have hg1 : (gamma1 [a, b, c] : ℤ) =
      (if a = 2 then (1 : ℤ) else 0) + (if b = 2 then 1 else 0) + (if c = 2 then 1 else 0) := by
    simp only [gamma1_def, List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
  have hg3 : gamma3 [a, b, c] = 0 := by simp [gamma3_def]
  have hg4 : (gamma4 [a, b, c] : ℤ) =
      (if a = 4 then (1 : ℤ) else 0) + (if b = 4 then 1 else 0) + (if c = 4 then 1 else 0) := by
    simp only [gamma4_def, List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
  have hlen : ([a, b, c] : List ℕ).length = 3 := rfl
  have hl1 : ([a, b, c] : List ℕ).headD 0 = a := rfl
  have hl2 : ([a, b, c] : List ℕ).getD 1 0 = b := rfl
  have hl3 : ([a, b, c] : List ℕ).getD 2 0 = c := rfl
  have hlm2 : ([a, b, c] : List ℕ).getD (3 - 3) 0 = a := rfl
  have hlm : ([a, b, c] : List ℕ).getLastD 0 = c := rfl
  rw [hg1, hg3, hg4, hlen, hl1, hl2, hl3, hlm2, hlm]
  simp only [Nat.cast_zero, show ¬(4 ≤ (3 : ℕ)) by decide, show (3 : ℕ) ≤ 3 by decide,
    show (2 : ℕ) ≤ 3 by decide, true_and, ↓reduceIte]
  ring

private lemma zc2NonFixed_four (a b c e : ℕ) :
    zc2NonFixed [a, b, c, e] =
      -15 * (if a = 2 then (1 : ℤ) else 0) - 8 * (if b = 2 then 1 else 0) -
        8 * (if c = 2 then 1 else 0) - 15 * (if e = 2 then 1 else 0) -
        4 * (if a = 3 then 1 else 0) - 4 * (if e = 3 then 1 else 0) -
        (if a = 4 then 1 else 0) + (if b = 4 then 1 else 0) + (if c = 4 then 1 else 0) -
        (if e = 4 then 1 else 0) -
        (if a = 2 ∧ b = 2 ∧ c = 2 then 1 else 0) -
        (if b = 2 ∧ c = 2 ∧ e = 2 then 1 else 0) +
        (if a = 2 ∧ 4 ≤ b then 1 else 0) + (if e = 2 ∧ 4 ≤ c then 1 else 0) +
        (if c = 3 ∨ (b = 2 ∧ c = 2) ∨ (b ≠ 2 ∧ c ≠ 2) ∨ b = 3 then 1 else 0) - 1 := by
  unfold zc2NonFixed; dsimp only
  have hg1 : (gamma1 [a, b, c, e] : ℤ) =
      (if a = 2 then (1 : ℤ) else 0) + (if b = 2 then 1 else 0) +
      (if c = 2 then 1 else 0) + (if e = 2 then 1 else 0) := by
    simp only [gamma1_def, List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
  have hg4 : (gamma4 [a, b, c, e] : ℤ) =
      (if a = 4 then (1 : ℤ) else 0) + (if b = 4 then 1 else 0) +
      (if c = 4 then 1 else 0) + (if e = 4 then 1 else 0) := by
    simp only [gamma4_def, List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
  have hg5 : gamma5 [a, b, c, e] =
      (if b = 2 then (1 : ℤ) else 0) + (if c = 2 then 1 else 0) - 1 := by
    rw [gamma5_def]
    simp only [List.length_cons, List.length_nil, show 4 - 2 = 2 by rfl, Finset.Ico_self,
      Finset.filter_empty, Finset.card_empty, List.getD_cons_zero, List.getD_cons_succ]
    split_ifs <;> omega
  have hg3 : (gamma3 [a, b, c, e] : ℤ) =
      if c = 3 ∨ (b = 2 ∧ c = 2) ∨ (b ≠ 2 ∧ c ≠ 2) ∨ b = 3 then 1 else 0 := by
    have hnat : gamma3 [a, b, c, e] =
        if c = 3 ∨ (b = 2 ∧ c = 2) ∨ (b ≠ 2 ∧ c ≠ 2) ∨ b = 3 then 1 else 0 := by
      rw [gamma3_def]
      simp only [List.length_cons, List.length_nil, show 4 - 2 = 2 by rfl]
      have hico : Finset.Ico 1 2 = {1} := by decide
      rw [hico, Finset.filter_singleton]
      split_ifs <;> simp_all
    exact_mod_cast hnat
  have hlen : ([a, b, c, e] : List ℕ).length = 4 := rfl
  have hl1 : ([a, b, c, e] : List ℕ).headD 0 = a := rfl
  have hl2 : ([a, b, c, e] : List ℕ).getD 1 0 = b := rfl
  have hl3 : ([a, b, c, e] : List ℕ).getD 2 0 = c := rfl
  have hlm : ([a, b, c, e] : List ℕ).getLastD 0 = e := rfl
  rw [hg1, hg3, hg4, hg5, hlen, hl1, hl2, hl3, hlm]
  simp only [show (2 : ℕ) ≤ 4 by decide, show (3 : ℕ) ≤ 4 by decide,
    show (4 : ℕ) ≤ 4 by decide, true_and, ↓reduceIte]
  ring

private lemma zc2NonFixed_end_bounds (u v : ℕ) :
    -4 - 11 * (if u = 2 then (1 : ℤ) else 0) ≤
      -15 * (if u = 2 then (1 : ℤ) else 0) - 4 * (if u = 3 then 1 else 0) -
        (if u = 4 then 1 else 0) + (if u = 2 ∧ 4 ≤ v then 1 else 0) ∧
    -15 * (if u = 2 then (1 : ℤ) else 0) - 4 * (if u = 3 then 1 else 0) -
        (if u = 4 then 1 else 0) + (if u = 2 ∧ 4 ≤ v then 1 else 0) ≤ 0 := by
  split_ifs <;> omega

private lemma zc2NonFixed_two_comm (a b : ℕ) : zc2NonFixed [a, b] = zc2NonFixed [b, a] := by
  rw [zc2NonFixed_two, zc2NonFixed_two]; ring

private lemma zc2NonFixed_three_comm (a b c : ℕ) :
    zc2NonFixed [a, b, c] = zc2NonFixed [c, b, a] := by
  rw [zc2NonFixed_three, zc2NonFixed_three]
  have h3 : (a = 2 ∧ b = 2 ∧ c = 2) ↔ (c = 2 ∧ b = 2 ∧ a = 2) := by tauto
  simp only [h3]
  ring

private lemma zc2NonFixed_three_end {d : ℕ} (hd : 3 ≤ d) :
    zc2NonFixed [2, d, 2] ≤ zc2NonFixed [d, 2, 2] := by
  rcases (by omega : d = 3 ∨ d = 4 ∨ 5 ≤ d) with rfl | rfl | hd5
  · rw [zc2NonFixed_three, zc2NonFixed_three]; decide
  · rw [zc2NonFixed_three, zc2NonFixed_three]; decide
  · rw [zc2NonFixed_three, zc2NonFixed_three]
    simp only [show d ≠ 2 by omega, show d ≠ 3 by omega, show d ≠ 4 by omega,
      show 4 ≤ d by omega, show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide,
      show ¬(4 ≤ (2 : ℕ)) by decide, true_and, false_and, ↓reduceIte]
    norm_num

private lemma zc2NonFixed_four_rev (a b c e : ℕ) :
    zc2NonFixed [a, b, c, e] = zc2NonFixed [e, c, b, a] := by
  rw [zc2NonFixed_four, zc2NonFixed_four]
  have hc : (c = 3 ∨ (b = 2 ∧ c = 2) ∨ (b ≠ 2 ∧ c ≠ 2) ∨ b = 3) ↔
      (b = 3 ∨ (c = 2 ∧ b = 2) ∨ (c ≠ 2 ∧ b ≠ 2) ∨ c = 3) := by tauto
  have ha : (a = 2 ∧ b = 2 ∧ c = 2) ↔ (c = 2 ∧ b = 2 ∧ a = 2) := by tauto
  have he : (b = 2 ∧ c = 2 ∧ e = 2) ↔ (e = 2 ∧ c = 2 ∧ b = 2) := by tauto
  simp only [hc, ha, he]
  ring

private lemma zc2NonFixed_four_end {d : ℕ} (hd : 3 ≤ d) :
    zc2NonFixed [2, d, 2, 2] ≤ zc2NonFixed [d, 2, 2, 2] := by
  rcases (by omega : d = 3 ∨ d = 4 ∨ 5 ≤ d) with rfl | rfl | hd5
  · rw [zc2NonFixed_four, zc2NonFixed_four]; decide
  · rw [zc2NonFixed_four, zc2NonFixed_four]; decide
  · rw [zc2NonFixed_four, zc2NonFixed_four]
    simp only [show d ≠ 2 by omega, show d ≠ 3 by omega, show d ≠ 4 by omega,
      show 4 ≤ d by omega, show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide,
      show ¬(4 ≤ (2 : ℕ)) by decide, true_and, false_and, false_or, ↓reduceIte]
    norm_num

/-! ### Fixed-`(n, X_2)` Minimum for $ZC_2$ (`L936`) -/

/-- Fixed-`(n, X_2)` minimum for $ZC_2$ (`L936`). -/
theorem zc2Chain_minX2Links_le (links : List LinkType) {x₂ : ℕ} (hx : links.count .two = x₂) :
    zc2Chain (minX2Links (links.length + 2) x₂) ≤ zc2Chain links := by
  have hx_le : x₂ ≤ links.length := hx ▸ List.count_le_length
  by_cases hx0 : x₂ = 0
  · subst hx0
    rw [minX2Links_eq_of_zero, Nat.add_sub_cancel,
      ← link_eq_replicate_one_of_count_two_zero links hx]
  by_cases hxfull : x₂ = links.length
  · subst hxfull
    rw [minX2Links_eq_of_full, ← link_eq_replicate_two_of_count_two_eq_length links hx]
  have hxlt : x₂ < links.length := Nat.lt_of_le_of_ne hx_le hxfull
  by_cases hlen2 : links.length = 2
  · have hx1 : x₂ = 1 := by omega
    subst hx1
    rcases links with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen2
    cases a <;> cases b <;> simp only [List.count_cons, List.count_nil, beq_self_eq_true,
      ↓reduceIte] at hx
    · exfalso; revert hx; decide
    · rw [minX2Links_def]; norm_num [zc2Chain_four_12]
    · rw [minX2Links_def]; norm_num [zc2Chain_four_12, zc2Chain_four_21]
    · exfalso; revert hx; decide
  have hlen : 3 ≤ links.length := by omega
  have hmin_len : 3 ≤ (minX2Links (links.length + 2) x₂).length := by
    rw [length_minX2Links hx_le]; exact hlen
  apply Int.le_of_ofNat_le_ofNat
  have hcf1 := zc2Chain_closed_form_int links hlen
  have hcf2 := zc2Chain_closed_form_int (minX2Links (links.length + 2) x₂) hmin_len
  rw [zc2FormulaInt_eq_add_zc2NonFixed] at hcf1 hcf2
  rw [length_minX2Links hx_le, segmentsOfLinks_minX2Links (by omega), twoSegs_length,
    show x₂ / 2 + (x₂ + 1) / 2 + 1 = x₂ + 1 by omega,
    show links.length + 2 - 2 + 2 = links.length + 2 by omega] at hcf2
  set segs := segmentsOfLinks links
  have hm : segs.length = x₂ + 1 := by rw [length_segmentsOfLinks, hx]
  have hsum : segs.sum = links.length + 2 + x₂ := by
    have hs := sum_segmentsOfLinks links
    change segs.sum = links.length + 2 + segs.length - 1 at hs
    omega
  have hge2 : ∀ l ∈ segs, 2 ≤ l := fun _ hl ↦ two_le_of_mem_segmentsOfLinks hl
  set d := links.length + 2 - x₂
  have hd3 : 3 ≤ d := by omega
  have hgamma1_le : gamma1 segs ≤ x₂ := gamma1_le_count_two_lt_length hx hxlt
  suffices hnf : zc2NonFixed (twoSegs (x₂ / 2) d ((x₂ + 1) / 2)) ≤ zc2NonFixed segs by
    change ((zc2Chain (minX2Links (links.length + 2) x₂) : ℤ)) ≤ (zc2Chain links : ℤ)
    rw [hcf1, hcf2, hm]
    omega
  clear hcf1 hcf2
  by_cases hx4 : 4 ≤ x₂
  · set w : ℕ → ℕ := fun j ↦ if segs.getD j 0 = 2 then 0 else 1
    set W := ∑ j ∈ Finset.range segs.length, w j
    have hg1 : gamma1 segs + W = segs.length := by
      rw [gamma1_def, ← sum_range_count_eq segs 2]
      have hadd : ∑ j ∈ Finset.range segs.length,
          ((if segs.getD j 0 = 2 then 1 else 0) + w j) =
          ∑ _j ∈ Finset.range segs.length, 1 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [w]; split_ifs <;> omega
      rw [Finset.sum_add_distrib] at hadd
      simpa [W] using hadd
    have hW1 : 1 ≤ W := by omega
    by_cases hW2 : 2 ≤ W
    · have hlow := zc2NonFixed_ge_of_two_le_w (by omega) hW2
      have hup := zc2NonFixed_minTwoSegs_le_upper hd3 hx4
      rw [hm] at hlow
      omega
    · have hW_eq1 : W = 1 := by omega
      have hsum_d : segs.sum = d + 2 * (segs.length - 1) := by omega
      obtain ⟨i, j, hij, hsegs_eq⟩ := exists_twoSegs_of_sum_ne_two_eq_one (by omega) hge2 hsum_d
        hW_eq1
      have hij_eq : i + j = x₂ := by omega
      rw [hsegs_eq, ← hij_eq]
      exact zc2NonFixed_minTwoSegs_le_twoSegs hd3 (by omega)
  · have hcase : x₂ = 1 ∨ x₂ = 2 ∨ x₂ = 3 := by omega
    rcases hcase with rfl | rfl | rfl
    · have hd4 : 4 ≤ d := by omega
      have hlen2 : segs.length = 2 := hm
      obtain ⟨a, b, hab⟩ : ∃ a b, segs = [a, b] := by
        rcases segs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen2
        exact ⟨a, b, rfl⟩
      have ha : 2 ≤ a := hge2 a (by rw [hab]; simp)
      have hb : 2 ≤ b := hge2 b (by rw [hab]; simp)
      have hsum_ab : a + b = d + 2 := by rw [hab] at hsum; simp at hsum; omega
      rw [hab, show twoSegs (1 / 2) d ((1 + 1) / 2) = [d, 2] by rfl]
      by_cases ha2 : a = 2
      · subst ha2
        have hbd : b = d := by omega
        rw [hbd, zc2NonFixed_two_comm]
      · by_cases hb2 : b = 2
        · subst hb2
          have had : a = d := by omega
          rw [had]
        · have hlhs : zc2NonFixed [d, 2] ≤ -14 := by
            rw [zc2NonFixed_two]
            simp only [show d ≠ 2 by omega, show d ≠ 3 by omega, hd4,
              show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide,
              show ¬(4 ≤ (2 : ℕ)) by decide, and_false, and_true, ↓reduceIte]
            split_ifs <;> omega
          have ha2_0 : (if a = 2 then (1 : ℤ) else 0) = 0 := by simp [ha2]
          have hb2_0 : (if b = 2 then (1 : ℤ) else 0) = 0 := by simp [hb2]
          have hrhs : -14 ≤ zc2NonFixed [a, b] := by
            rw [zc2NonFixed_two]
            linarith [(zc2NonFixed_end_bounds a b).1, (zc2NonFixed_end_bounds b a).1,
              ha2_0, hb2_0]
          exact hlhs.trans hrhs
    · have hlen3 : segs.length = 3 := hm
      obtain ⟨a, b, c, habc⟩ : ∃ a b c, segs = [a, b, c] := by
        rcases segs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen3
        exact ⟨a, b, c, rfl⟩
      have ha : 2 ≤ a := hge2 a (by rw [habc]; simp)
      have hb : 2 ≤ b := hge2 b (by rw [habc]; simp)
      have hc : 2 ≤ c := hge2 c (by rw [habc]; simp)
      have hsum_abc : a + b + c = d + 4 := by rw [habc] at hsum; simp at hsum; omega
      have hsum_le : (if a = 2 then 1 else 0) + (if b = 2 then 1 else 0) +
          (if c = 2 then 1 else 0) ≤ 2 := by
        have h := hgamma1_le
        rw [habc, gamma1_def] at h
        simp only [List.count_cons, List.count_nil, beq_iff_eq] at h
        split_ifs at h ⊢ <;> omega
      rw [habc, show twoSegs (2 / 2) d ((2 + 1) / 2) = [2, d, 2] by rfl]
      have hlhs : zc2NonFixed [2, d, 2] ≤ -27 := by
        rw [zc2NonFixed_three]
        simp only [show d ≠ 2 by omega, show (2 : ℕ) ≠ 3 by decide,
          show (2 : ℕ) ≠ 4 by decide, false_and, true_and, ↓reduceIte]
        split_ifs <;> omega
      by_cases hsum1 : (if a = 2 then 1 else 0) + (if b = 2 then 1 else 0) +
          (if c = 2 then 1 else 0) ≤ 1
      · have hsum1z : (if a = 2 then (1 : ℤ) else 0) + (if b = 2 then 1 else 0) +
            (if c = 2 then 1 else 0) ≤ 1 := by
          split_ifs at hsum1 ⊢ <;> omega
        have h_b4 : 0 ≤ (if b = 4 then (1 : ℤ) else 0) := by split_ifs <;> omega
        have hb2_nn : 0 ≤ (if b = 2 then (1 : ℤ) else 0) := by split_ifs <;> omega
        have h_3t : (if a = 2 ∧ b = 2 ∧ c = 2 then (1 : ℤ) else 0) = 0 := by
          split_ifs with h <;> [exfalso; rfl]
          rcases h with ⟨rfl, rfl, rfl⟩; split_ifs at hsum1 <;> omega
        rw [zc2NonFixed_three a b c]
        linarith [hlhs, hsum1z, (zc2NonFixed_end_bounds a b).1, (zc2NonFixed_end_bounds c b).1,
          h_b4, hb2_nn, h_3t]
      · have hsum2 : (if a = 2 then 1 else 0) + (if b = 2 then 1 else 0) +
            (if c = 2 then 1 else 0) = 2 := by omega
        by_cases ha2 : a ≠ 2
        · have hb2 : b = 2 := by by_contra h; split_ifs at hsum2 <;> omega
          have hc2 : c = 2 := by by_contra h; split_ifs at hsum2 <;> omega
          have had : a = d := by omega
          subst hb2 hc2; rw [had]; exact zc2NonFixed_three_end hd3
        · have ha2' : a = 2 := by omega
          by_cases hb2 : b ≠ 2
          · have hc2 : c = 2 := by by_contra h; split_ifs at hsum2; omega
            have hbd : b = d := by omega
            subst hc2; rw [ha2', hbd]
          · have hb2' : b = 2 := by omega
            have hc2 : c ≠ 2 := by intro h; rw [ha2', hb2', h] at hsum2; simp at hsum2
            have hcd : c = d := by omega
            rw [ha2', hb2', hcd, zc2NonFixed_three_comm 2 2 d]
            exact zc2NonFixed_three_end hd3
    · have hlen4 : segs.length = 4 := hm
      obtain ⟨a, b, c, e, habce⟩ : ∃ a b c e, segs = [a, b, c, e] := by
        rcases segs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | _⟩⟩⟩⟩ <;> simp at hlen4
        exact ⟨a, b, c, e, rfl⟩
      have ha : 2 ≤ a := hge2 a (by rw [habce]; simp)
      have hb : 2 ≤ b := hge2 b (by rw [habce]; simp)
      have hc : 2 ≤ c := hge2 c (by rw [habce]; simp)
      have he : 2 ≤ e := hge2 e (by rw [habce]; simp)
      have hsum_abce : a + b + c + e = d + 6 := by rw [habce] at hsum; simp at hsum; omega
      have hsum_le : (if a = 2 then 1 else 0) + (if b = 2 then 1 else 0) +
          (if c = 2 then 1 else 0) + (if e = 2 then 1 else 0) ≤ 3 := by
        have h := hgamma1_le
        rw [habce, gamma1_def] at h
        simp only [List.count_cons, List.count_nil, beq_iff_eq] at h
        split_ifs at h ⊢ <;> omega
      rw [habce, show twoSegs (3 / 2) d ((3 + 1) / 2) = [2, d, 2, 2] by rfl]
      have hlhs : zc2NonFixed [2, d, 2, 2] ≤ -37 := by
        rw [zc2NonFixed_four]
        simp only [show d ≠ 2 by omega, show (2 : ℕ) ≠ 3 by decide,
          show (2 : ℕ) ≠ 4 by decide, show ¬(4 ≤ (2 : ℕ)) by decide,
          false_and, true_and, false_or, ↓reduceIte]
        split_ifs <;> omega
      by_cases hsum2 : (if a = 2 then 1 else 0) + (if b = 2 then 1 else 0) +
          (if c = 2 then 1 else 0) + (if e = 2 then 1 else 0) ≤ 2
      · have hsum2z : (if a = 2 then (1 : ℤ) else 0) + (if b = 2 then 1 else 0) +
            (if c = 2 then 1 else 0) + (if e = 2 then 1 else 0) ≤ 2 := by
          split_ifs at hsum2 ⊢ <;> omega
        have h_3abc : (if a = 2 ∧ b = 2 ∧ c = 2 then (1 : ℤ) else 0) = 0 := by
          split_ifs with h <;> [exfalso; rfl]
          rcases h with ⟨rfl, rfl, rfl⟩; split_ifs at hsum2 <;> omega
        have h_3bce : (if b = 2 ∧ c = 2 ∧ e = 2 then (1 : ℤ) else 0) = 0 := by
          split_ifs with h <;> [exfalso; rfl]
          rcases h with ⟨rfl, rfl, rfl⟩; split_ifs at hsum2 <;> omega
        have h_b4 : 0 ≤ (if b = 4 then (1 : ℤ) else 0) := by split_ifs <;> omega
        have h_c4 : 0 ≤ (if c = 4 then (1 : ℤ) else 0) := by split_ifs <;> omega
        have hb2_nn : 0 ≤ (if b = 2 then (1 : ℤ) else 0) := by split_ifs <;> omega
        have hc2_nn : 0 ≤ (if c = 2 then (1 : ℤ) else 0) := by split_ifs <;> omega
        have h_g3 : 0 ≤ (if c = 3 ∨ (b = 2 ∧ c = 2) ∨ (b ≠ 2 ∧ c ≠ 2) ∨ b = 3 then (1 : ℤ)
            else 0) := by split_ifs <;> omega
        rw [zc2NonFixed_four a b c e]
        linarith [hlhs, hsum2z, (zc2NonFixed_end_bounds a b).1, (zc2NonFixed_end_bounds e c).1,
          h_3abc, h_3bce, h_b4, h_c4, hb2_nn, hc2_nn, h_g3]
      · have hsum3 : (if a = 2 then 1 else 0) + (if b = 2 then 1 else 0) +
            (if c = 2 then 1 else 0) + (if e = 2 then 1 else 0) = 3 := by omega
        by_cases ha2 : a ≠ 2
        · have hb2 : b = 2 := by by_contra h; split_ifs at hsum3 <;> omega
          have hc2 : c = 2 := by by_contra h; split_ifs at hsum3 <;> omega
          have he2 : e = 2 := by by_contra h; split_ifs at hsum3 <;> omega
          have had : a = d := by omega
          subst hb2 hc2 he2; rw [had]; exact zc2NonFixed_four_end hd3
        · have ha2' : a = 2 := by omega
          by_cases hb2 : b ≠ 2
          · have hc2 : c = 2 := by by_contra h; split_ifs at hsum3 <;> omega
            have he2 : e = 2 := by by_contra h; split_ifs at hsum3; omega
            have hbd : b = d := by omega
            subst hc2 he2; rw [ha2', hbd]
          · have hb2' : b = 2 := by omega
            by_cases hc2 : c ≠ 2
            · have he2 : e = 2 := by by_contra h; split_ifs at hsum3; omega
              have hcd : c = d := by omega
              subst he2; rw [ha2', hb2', hcd, zc2NonFixed_four_rev 2 d 2 2]
            · have hc2' : c = 2 := by omega
              have he2 : e ≠ 2 := by
                intro h; rw [ha2', hb2', hc2', h] at hsum3; simp at hsum3
              have hed : e = d := by omega
              rw [ha2', hb2', hc2', hed, zc2NonFixed_four_rev 2 2 2 d]
              exact zc2NonFixed_four_end hd3

/-! ### Fixed-`(n, X_2)` Maximum for $ZC_2$ (`L942–943`) -/

private lemma zc2NonFixed_le_length_sub_two {segs : List ℕ} (hm : 2 ≤ segs.length) :
    zc2NonFixed segs ≤ (segs.length : ℤ) - 2 := by
  by_cases hm2 : segs.length = 2
  · obtain ⟨a, b, rfl⟩ : ∃ a b, segs = [a, b] := by
      rcases segs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hm2
      exact ⟨a, b, rfl⟩
    have htwo : (([a, b] : List ℕ).length : ℤ) - 2 = 0 := rfl
    rw [htwo, zc2NonFixed_two]
    linarith [(zc2NonFixed_end_bounds a b).2, (zc2NonFixed_end_bounds b a).2]
  by_cases hm3 : segs.length = 3
  · obtain ⟨a, b, c, rfl⟩ : ∃ a b c, segs = [a, b, c] := by
      rcases segs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hm3
      exact ⟨a, b, c, rfl⟩
    have hthree : (([a, b, c] : List ℕ).length : ℤ) - 2 = 1 := rfl
    rw [hthree, zc2NonFixed_three]
    have hb_bd : -9 * (if b = 2 then (1 : ℤ) else 0) + (if b = 4 then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    have h3_nn : 0 ≤ (if a = 2 ∧ b = 2 ∧ c = 2 then (1 : ℤ) else 0) := by
      split_ifs <;> omega
    linarith [(zc2NonFixed_end_bounds a b).2, (zc2NonFixed_end_bounds c b).2, hb_bd, h3_nn]
  have hm4 : 4 ≤ segs.length := by omega
  set m := segs.length
  let t : ℕ → ℕ := fun j ↦ if segs.getD j 0 = 2 then 1 else 0
  let f : ℕ → ℕ := fun j ↦ if segs.getD j 0 = 4 then 1 else 0
  have hg1z : (gamma1 segs : ℤ) = (t 0 : ℤ) + (t 1 : ℤ) +
      (∑ j ∈ Finset.Ico 2 (m - 2), (t j : ℤ)) + (t (m - 2) : ℤ) + (t (m - 1) : ℤ) := by
    have hg1 : gamma1 segs = t 0 + t 1 + (∑ j ∈ Finset.Ico 2 (m - 2), t j) + t (m - 2) +
        t (m - 1) := by
      rw [gamma1_def, ← sum_range_count_eq segs 2]
      exact sum_range_split_four_le t hm4
    exact_mod_cast hg1
  have hg4z : (gamma4 segs : ℤ) = (f 0 : ℤ) + (f 1 : ℤ) +
      (∑ j ∈ Finset.Ico 2 (m - 2), (f j : ℤ)) + (f (m - 2) : ℤ) + (f (m - 1) : ℤ) := by
    have hg4 : gamma4 segs = f 0 + f 1 + (∑ j ∈ Finset.Ico 2 (m - 2), f j) + f (m - 2) +
        f (m - 1) := by
      rw [gamma4_def, ← sum_range_count_eq segs 4]
      exact sum_range_split_four_le f hm4
    exact_mod_cast hg4
  have hg5 : gamma5 segs = 2 * (∑ j ∈ Finset.Ico 2 (m - 2), (t j : ℤ)) - (m : ℤ) +
      (t 1 : ℤ) + (t (m - 2) : ℤ) + 3 := by
    rw [gamma5_def, Finset.card_filter, Nat.cast_sum]
    dsimp only [t]
    simp only [apply_ite (Nat.cast (R := ℤ)), Nat.cast_one, Nat.cast_zero]
    ring
  have hg3z : (gamma3 segs : ℤ) ≤ (m : ℤ) - 3 := by
    have hg3 : gamma3 segs ≤ m - 3 := by
      rw [gamma3_def]
      calc ((Finset.Ico 1 (m - 2)).filter _).card ≤ (Finset.Ico 1 (m - 2)).card :=
            Finset.card_filter_le _ _
        _ = m - 3 := by rw [Nat.card_Ico]; omega
    omega
  have hmid_le : ∑ j ∈ Finset.Ico 2 (m - 2), (f j : ℤ) ≤
      (m : ℤ) - 4 + 7 * ∑ j ∈ Finset.Ico 2 (m - 2), (t j : ℤ) := by
    have hpt : ∑ j ∈ Finset.Ico 2 (m - 2), (f j : ℤ) ≤
        ∑ j ∈ Finset.Ico 2 (m - 2), (1 + 7 * (t j : ℤ)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [t, f]
      split_ifs <;> omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul] at hpt
    omega
  have hl1_eq : segs.headD 0 = segs.getD 0 0 := by cases segs <;> rfl
  have hlm_eq : segs.getLastD 0 = segs.getD (m - 1) 0 :=
    list_getLastD_eq_getD_sub_one segs (by omega)
  have ht0 : (if segs.headD 0 = 2 then (1 : ℤ) else 0) = (t 0 : ℤ) := by
    rw [hl1_eq]; dsimp only [t]; split_ifs <;> omega
  have htm : (if segs.getLastD 0 = 2 then (1 : ℤ) else 0) = (t (m - 1) : ℤ) := by
    rw [hlm_eq]; dsimp only [t]; split_ifs <;> omega
  have hf0 : (if segs.headD 0 = 4 then (1 : ℤ) else 0) = (f 0 : ℤ) := by
    rw [hl1_eq]; dsimp only [f]; split_ifs <;> omega
  have hfm : (if segs.getLastD 0 = 4 then (1 : ℤ) else 0) = (f (m - 1) : ℤ) := by
    rw [hlm_eq]; dsimp only [f]; split_ifs <;> omega
  have hpos0 : (if 2 ≤ m ∧ segs.headD 0 = 2 ∧ 4 ≤ segs.getD 1 0 then (1 : ℤ) else 0) ≤
      (t 0 : ℤ) := by
    rw [ht0.symm]; split_ifs <;> omega
  have hposm : (if 2 ≤ m ∧ segs.getLastD 0 = 2 ∧ 4 ≤ segs.getD (m - 2) 0 then (1 : ℤ) else 0) ≤
      (t (m - 1) : ℤ) := by
    rw [htm.symm]; split_ifs <;> omega
  have h1_le : (f 1 : ℤ) - 8 * (t 1 : ℤ) ≤ 1 := by dsimp only [t, f]; split_ifs <;> omega
  have hm2_le : (f (m - 2) : ℤ) - 8 * (t (m - 2) : ℤ) ≤ 1 := by
    dsimp only [t, f]; split_ifs <;> omega
  have h3a : 0 ≤ (if 3 ≤ m ∧ segs.headD 0 = 2 ∧ segs.getD 1 0 = 2 ∧ segs.getD 2 0 = 2 then
      (1 : ℤ) else 0) := by split_ifs <;> omega
  have h3b : 0 ≤ (if 3 ≤ m ∧ segs.getD (m - 3) 0 = 2 ∧ segs.getD (m - 2) 0 = 2 ∧
      segs.getLastD 0 = 2 then (1 : ℤ) else 0) := by split_ifs <;> omega
  have he3_0 : 0 ≤ (if segs.headD 0 = 3 then (1 : ℤ) else 0) := by split_ifs <;> omega
  have he3_m : 0 ≤ (if segs.getLastD 0 = 3 then (1 : ℤ) else 0) := by split_ifs <;> omega
  unfold zc2NonFixed
  change -9 * (gamma1 segs : ℤ) -
      6 * ((if segs.headD 0 = 2 then (1 : ℤ) else 0) +
        (if segs.getLastD 0 = 2 then 1 else 0)) -
      4 * ((if segs.headD 0 = 3 then (1 : ℤ) else 0) +
        (if segs.getLastD 0 = 3 then 1 else 0)) -
      2 * ((if segs.headD 0 = 4 then (1 : ℤ) else 0) +
        (if segs.getLastD 0 = 4 then 1 else 0)) -
      ((if 3 ≤ m ∧ segs.headD 0 = 2 ∧ segs.getD 1 0 = 2 ∧ segs.getD 2 0 = 2 then (1 : ℤ) else 0) +
        (if 3 ≤ m ∧ segs.getD (m - 3) 0 = 2 ∧ segs.getD (m - 2) 0 = 2 ∧
            segs.getLastD 0 = 2 then 1 else 0)) +
      (if 2 ≤ m ∧ segs.headD 0 = 2 ∧ 4 ≤ segs.getD 1 0 then (1 : ℤ) else 0) +
      (if 2 ≤ m ∧ segs.getLastD 0 = 2 ∧ 4 ≤ segs.getD (m - 2) 0 then 1 else 0) +
      (gamma3 segs : ℤ) + (gamma4 segs : ℤ) +
      (if 4 ≤ m then gamma5 segs else 0) ≤ (m : ℤ) - 2
  simp only [hm4, ↓reduceIte]
  rw [ht0, htm, hf0, hfm, hg1z, hg4z, hg5]
  linarith [hmid_le, hg3z, hpos0, hposm, h1_le, hm2_le, h3a, h3b, he3_0, he3_m,
    Int.natCast_nonneg (t 0), Int.natCast_nonneg (t (m - 1)),
    Int.natCast_nonneg (f 0), Int.natCast_nonneg (f (m - 1))]

/-- Fixed-`(n, X_2)` maximum for $ZC_2$ when $(n - 6)/3 \ge X_2$ (`L942–943`). -/
theorem zc2Chain_le_maxZC2X2Links (links : List LinkType) {x₂ : ℕ}
    (hx : links.count .two = x₂) (hb : 3 * x₂ + 4 ≤ links.length) :
    zc2Chain links ≤ zc2Chain (maxZC2X2Links (links.length + 2) x₂) := by
  by_cases hx0 : x₂ = 0
  · subst hx0
    rw [maxZC2X2Links_eq_of_zero (by omega), Nat.add_sub_cancel,
      ← link_eq_replicate_one_of_count_two_zero links hx]
  have hx1 : 1 ≤ x₂ := by omega
  have hlen : 3 ≤ links.length := by omega
  have hmax_len : 3 ≤ (maxZC2X2Links (links.length + 2) x₂).length := by
    rw [length_maxZC2X2Links (by omega)]; exact hlen
  apply Int.le_of_ofNat_le_ofNat
  have hcf1 := zc2Chain_closed_form_int links hlen
  have hcf2 := zc2Chain_closed_form_int (maxZC2X2Links (links.length + 2) x₂) hmax_len
  rw [zc2FormulaInt_eq_add_zc2NonFixed] at hcf1 hcf2
  rw [length_maxZC2X2Links (by omega), segmentsOfLinks_maxZC2X2Links hx1 (by omega),
    show links.length + 2 - 2 + 2 = links.length + 2 by omega] at hcf2
  set s := [5 + (links.length + 2 - 3 * x₂ - 6) / 2] ++ List.replicate (x₂ - 1) 4 ++
    [5 + (links.length + 2 - 3 * x₂ - 6 + 1) / 2]
  have hs_len : s.length = x₂ + 1 := by
    simp only [s, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  have hs_h : s.headD 0 = 5 + (links.length + 2 - 3 * x₂ - 6) / 2 := rfl
  have hs_l : s.getLastD 0 = 5 + (links.length + 2 - 3 * x₂ - 6 + 1) / 2 := by
    rw [show s = ([5 + (links.length + 2 - 3 * x₂ - 6) / 2] ++ List.replicate (x₂ - 1) 4) ++
      [5 + (links.length + 2 - 3 * x₂ - 6 + 1) / 2] by rfl]
    exact list_getLastD_append_singleton _ _ 0
  have hs_ge4 : ∀ y ∈ s, 4 ≤ y := by
    intro y hy
    simp only [s, List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil,
      or_false] at hy
    rcases hy with (rfl | ⟨_, rfl⟩) | rfl <;> omega
  have hs_g1 : gamma1 s = 0 := by
    rw [gamma1_def, List.count_eq_zero]
    intro hmem
    have := hs_ge4 2 hmem; omega
  have hs_g4 : gamma4 s = x₂ - 1 := by
    simp only [gamma4_def, s, List.count_append, List.count_cons, List.count_nil,
      List.count_replicate, beq_iff_eq]
    have h1 : 5 + (links.length + 2 - 3 * x₂ - 6) / 2 ≠ 4 := by omega
    have h2 : 5 + (links.length + 2 - 3 * x₂ - 6 + 1) / 2 ≠ 4 := by omega
    simp [h1, h2]
  have hs_g3 : gamma3 s = x₂ - 2 := by
    rw [gamma3_def, hs_len]
    have hfilt : ((Finset.Ico 1 (x₂ + 1 - 2)).filter fun idx ↦
        s.getD (idx + 1) 0 = 3 ∨
          (s.getD idx 0 = 2 ∧ s.getD (idx + 1) 0 = 2) ∨
          (s.getD idx 0 ≠ 2 ∧ s.getD (idx + 1) 0 ≠ 2) ∨
          s.getD idx 0 = 3) = Finset.Ico 1 (x₂ + 1 - 2) := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
      intro hidx
      have hmem1 : s.getD idx 0 ∈ s := by
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : idx < s.length), Option.getD_some]
        exact List.getElem_mem (by omega)
      have hmem2 : s.getD (idx + 1) 0 ∈ s := by
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : idx + 1 < s.length), Option.getD_some]
        exact List.getElem_mem (by omega)
      have h41 := hs_ge4 _ hmem1
      have h42 := hs_ge4 _ hmem2
      exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    rw [hfilt, Nat.card_Ico]
    omega
  have hs_g5 : gamma5 s = 3 - ((x₂ + 1 : ℕ) : ℤ) := by
    rw [gamma5_def, hs_len]
    have hget_ge4 : ∀ idx, idx < x₂ + 1 → 4 ≤ s.getD idx 0 := by
      intro idx hidx
      have hmem : s.getD idx 0 ∈ s := by
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : idx < s.length), Option.getD_some]
        exact List.getElem_mem (by omega)
      exact hs_ge4 _ hmem
    have hfilt : ((Finset.Ico 2 (x₂ + 1 - 2)).filter fun idx ↦ s.getD idx 0 = 2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro idx hidx
      rw [Finset.mem_Ico] at hidx
      have := hget_ge4 idx (by omega)
      omega
    rw [hfilt, Finset.card_empty]
    have h1 := hget_ge4 1 (by omega)
    have h2 := hget_ge4 (x₂ + 1 - 2) (by omega)
    simp only [show s.getD 1 0 ≠ 2 by omega, show s.getD (x₂ + 1 - 2) 0 ≠ 2 by omega,
      ↓reduceIte]
    omega
  have hnf_s : zc2NonFixed s = (x₂ : ℤ) - 1 := by
    unfold zc2NonFixed
    rw [hs_len, hs_h, hs_l, hs_g1, hs_g3, hs_g4, hs_g5]
    have hne2_h : 5 + (links.length + 2 - 3 * x₂ - 6) / 2 ≠ 2 := by omega
    have hne3_h : 5 + (links.length + 2 - 3 * x₂ - 6) / 2 ≠ 3 := by omega
    have hne4_h : 5 + (links.length + 2 - 3 * x₂ - 6) / 2 ≠ 4 := by omega
    have hne2_l : 5 + (links.length + 2 - 3 * x₂ - 6 + 1) / 2 ≠ 2 := by omega
    have hne3_l : 5 + (links.length + 2 - 3 * x₂ - 6 + 1) / 2 ≠ 3 := by omega
    have hne4_l : 5 + (links.length + 2 - 3 * x₂ - 6 + 1) / 2 ≠ 4 := by omega
    simp only [hne2_h, hne3_h, hne4_h, hne2_l, hne3_l, hne4_l, and_false, false_and, ↓reduceIte]
    by_cases hx3 : 3 ≤ x₂
    · have hm4 : 4 ≤ x₂ + 1 := by omega
      simp only [hm4, ↓reduceIte]
      omega
    · have hm4 : ¬(4 ≤ x₂ + 1) := by omega
      simp only [hm4, ↓reduceIte]
      omega
  set segs := segmentsOfLinks links
  have hm : segs.length = x₂ + 1 := by rw [length_segmentsOfLinks, hx]
  have hnf_segs := zc2NonFixed_le_length_sub_two (by omega : 2 ≤ segs.length)
  change ((zc2Chain links : ℤ)) ≤ (zc2Chain (maxZC2X2Links (links.length + 2) x₂) : ℤ)
  rw [hcf1, hcf2, hs_len, hnf_s, hm]
  omega

end Papers.arxiv_2405_12389
