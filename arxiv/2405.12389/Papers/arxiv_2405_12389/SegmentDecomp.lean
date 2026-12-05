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

public import Papers.arxiv_2405_12389.WordCount

/-!
# Segment Statistics and Structural Decompositions of Polyomino Chains

This module defines the five segment-length statistics $\gamma_1, \dots, \gamma_5$ appearing in
Theorems 1 and 2 of Sigarreta and Cruz-Suárez (`\label{t12}` and `\label{t13}`), together with
the segment-list append decompositions and interior-pair counting identities used to prove the
closed-form formulas under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_12389.gamma1`, `Papers.arxiv_2405_12389.gamma2`,
  `Papers.arxiv_2405_12389.gamma3`, `Papers.arxiv_2405_12389.gamma4`,
  `Papers.arxiv_2405_12389.gamma5`: segment-length statistics in the closed-form formulas for
  $ZC_1(PC_n)$ and $ZC_2(PC_n)$.
* `Papers.arxiv_2405_12389.interiorPairCount`,
  `Papers.arxiv_2405_12389.interiorLenTwoCount`: interior adjacent-pair and interior
  length-$2$ segment counters with boundary-splitting identities
  `interiorPairCount_append_shape` and `interiorLenTwoCount_append_shape`.
* `Papers.arxiv_2405_12389.segmentsOfLinks_two`,
  `Papers.arxiv_2405_12389.segmentsOfLinks_three`,
  `Papers.arxiv_2405_12389.exists_segmentsOfLinks_eq_append_singleton`,
  `Papers.arxiv_2405_12389.exists_init_shape`: segment-length decompositions of link prefixes
  and short link lists.

## Source correspondence

* `template.tex` (`arXiv:2405.12389v1`):
  * Section 2, Theorem `\label{t12}` (`L421–428`): `gamma1`, `gamma2`.
  * Section 2, Theorem `\label{t13}` (`L544–557`): `gamma3`, `gamma4`, `gamma5`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2405_12389

/-! ### Segment Statistics $\gamma_1, \dots, \gamma_5$ -/

/-- Number of segments of length $2$ in a segment-length decomposition ($\gamma_1$). -/
def gamma1 (segs : List ℕ) : ℕ :=
  segs.count 2

/-- Unfolding lemma for `gamma1`. -/
theorem gamma1_def (segs : List ℕ) : gamma1 segs = segs.count 2 := by
  unfold gamma1; rfl

/-- Number of adjacent interior pairs of length-$2$ segments ($\gamma_2$). -/
def gamma2 (segs : List ℕ) : ℕ :=
  ((Finset.Ico 1 (segs.length - 2)).filter fun idx ↦
    segs.getD idx 0 = 2 ∧ segs.getD (idx + 1) 0 = 2).card

/-- Unfolding lemma for `gamma2`. -/
theorem gamma2_def (segs : List ℕ) :
    gamma2 segs =
      ((Finset.Ico 1 (segs.length - 2)).filter fun idx ↦
        segs.getD idx 0 = 2 ∧ segs.getD (idx + 1) 0 = 2).card := by
  unfold gamma2; rfl

/-- Number of adjacent interior pairs $(l_i, l_{i+1})$ ($2 \le i \le m - 2$) satisfying
$l_{i+1} = 3 \lor l_i = l_{i+1} = 2 \lor (l_i \ne 2 \land l_{i+1} \ne 2) \lor l_i = 3$
($\gamma_3$). -/
def gamma3 (segs : List ℕ) : ℕ :=
  ((Finset.Ico 1 (segs.length - 2)).filter fun idx ↦
    segs.getD (idx + 1) 0 = 3 ∨
      (segs.getD idx 0 = 2 ∧ segs.getD (idx + 1) 0 = 2) ∨
      (segs.getD idx 0 ≠ 2 ∧ segs.getD (idx + 1) 0 ≠ 2) ∨
      segs.getD idx 0 = 3).card

/-- Unfolding lemma for `gamma3`. -/
theorem gamma3_def (segs : List ℕ) :
    gamma3 segs =
      ((Finset.Ico 1 (segs.length - 2)).filter fun idx ↦
        segs.getD (idx + 1) 0 = 3 ∨
          (segs.getD idx 0 = 2 ∧ segs.getD (idx + 1) 0 = 2) ∨
          (segs.getD idx 0 ≠ 2 ∧ segs.getD (idx + 1) 0 ≠ 2) ∨
          segs.getD idx 0 = 3).card := by
  unfold gamma3; rfl

/-- Number of segments of length $4$ in a segment-length decomposition ($\gamma_4$). -/
def gamma4 (segs : List ℕ) : ℕ :=
  segs.count 4

/-- Unfolding lemma for `gamma4`. -/
theorem gamma4_def (segs : List ℕ) : gamma4 segs = segs.count 4 := by
  unfold gamma4; rfl

/-- Boundary-corrected interior length-$2$ segment statistic ($\gamma_5$). -/
def gamma5 (segs : List ℕ) : ℤ :=
  2 * (((Finset.Ico 2 (segs.length - 2)).filter fun idx ↦ segs.getD idx 0 = 2).card : ℤ)
    - (segs.length : ℤ)
    + (if segs.getD 1 0 = 2 then 1 else 0)
    + (if segs.getD (segs.length - 2) 0 = 2 then 1 else 0)
    + 3

/-- Unfolding lemma for `gamma5`. -/
theorem gamma5_def (segs : List ℕ) :
    gamma5 segs =
      2 * (((Finset.Ico 2 (segs.length - 2)).filter fun idx ↦ segs.getD idx 0 = 2).card : ℤ)
        - (segs.length : ℤ)
        + (if segs.getD 1 0 = 2 then 1 else 0)
        + (if segs.getD (segs.length - 2) 0 = 2 then 1 else 0)
        + 3 := by
  unfold gamma5; rfl

/-! ### Interior Counting Decompositions -/

/-- Number of interior adjacent segment pairs `(segs.getD idx 0, segs.getD (idx + 1) 0)` for
`1 ≤ idx < segs.length - 2` satisfying a binary relation `P`. -/
def interiorPairCount (segs : List ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] : ℕ :=
  ((Finset.Ico 1 (segs.length - 2)).filter fun idx ↦
    P (segs.getD idx 0) (segs.getD (idx + 1) 0)).card

/-- Unfolding lemma for `interiorPairCount`. -/
theorem interiorPairCount_def (segs : List ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    interiorPairCount segs P =
      ((Finset.Ico 1 (segs.length - 2)).filter fun idx ↦
        P (segs.getD idx 0) (segs.getD (idx + 1) 0)).card := by
  unfold interiorPairCount; rfl

/-- Number of interior segments of length `2` at indices `2 ≤ idx < segs.length - 2`. -/
def interiorLenTwoCount (segs : List ℕ) : ℕ :=
  ((Finset.Ico 2 (segs.length - 2)).filter fun idx ↦ segs.getD idx 0 = 2).card

/-- Unfolding lemma for `interiorLenTwoCount`. -/
theorem interiorLenTwoCount_def (segs : List ℕ) :
    interiorLenTwoCount segs =
      ((Finset.Ico 2 (segs.length - 2)).filter fun idx ↦ segs.getD idx 0 = 2).card := by
  unfold interiorLenTwoCount; rfl

/-- Bridge expressing `gamma2` in terms of `interiorPairCount`. -/
theorem gamma2_eq_interiorPairCount (segs : List ℕ) :
    gamma2 segs = interiorPairCount segs (fun a b ↦ a = 2 ∧ b = 2) := by
  rw [gamma2_def, interiorPairCount_def]

/-- Bridge expressing `gamma3` in terms of `interiorPairCount`. -/
theorem gamma3_eq_interiorPairCount (segs : List ℕ) :
    gamma3 segs =
      interiorPairCount segs (fun a b ↦ b = 3 ∨ (a = 2 ∧ b = 2) ∨ (a ≠ 2 ∧ b ≠ 2) ∨ a = 3) := by
  rw [gamma3_def, interiorPairCount_def]

/-- Bridge expressing `gamma5` in terms of `interiorLenTwoCount`. -/
theorem gamma5_eq_interiorLenTwoCount (segs : List ℕ) :
    gamma5 segs =
      2 * (interiorLenTwoCount segs : ℤ) - (segs.length : ℤ)
        + (if segs.getD 1 0 = 2 then 1 else 0)
        + (if segs.getD (segs.length - 2) 0 = 2 then 1 else 0) + 3 := by
  rw [gamma5_def, interiorLenTwoCount_def]

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

/-- Splitting formula for `interiorPairCount` across a non-empty prefix `[h₁, h₂] ++ mid ++ [y]`
and a non-empty suffix `tail`. -/
theorem interiorPairCount_append_shape (h₁ h₂ : ℕ) (mid : List ℕ) (y : ℕ) (tail : List ℕ)
    (htail : 1 ≤ tail.length) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    interiorPairCount (([h₁, h₂] ++ mid ++ [y]) ++ tail) P =
      ((Finset.Ico 1 (mid.length + 2)).filter fun idx ↦
        P (([h₁, h₂] ++ mid ++ [y]).getD idx 0)
          (([h₁, h₂] ++ mid ++ [y]).getD (idx + 1) 0)).card +
        (if 2 ≤ tail.length ∧ P y (tail.headD 0) then 1 else 0) +
        ((Finset.range (tail.length - 2)).filter fun r ↦
          P (tail.getD r 0) (tail.getD (r + 1) 0)).card := by
  set p := [h₁, h₂] ++ mid ++ [y]
  set k := mid.length + 2
  have hk1 : 1 ≤ k := by simp [k]
  have hp_len : p.length = k + 1 := by simp [p, k]
  have htot_len : (p ++ tail).length - 2 = k + tail.length - 1 := by
    rw [List.length_append, hp_len]; omega
  rw [interiorPairCount_def, htot_len]
  by_cases htail2 : 2 ≤ tail.length
  · have hsplit1 : Finset.Ico 1 (k + tail.length - 1) =
        Finset.Ico 1 k ∪ Finset.Ico k (k + tail.length - 1) :=
      (Finset.Ico_union_Ico_eq_Ico hk1 (by omega)).symm
    have hdisj1 : Disjoint (Finset.Ico 1 k) (Finset.Ico k (k + tail.length - 1)) :=
      Finset.Ico_disjoint_Ico_consecutive 1 k (k + tail.length - 1)
    have hsplit2 : Finset.Ico k (k + tail.length - 1) =
        insert k (Finset.Ico (k + 1) (k + tail.length - 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : k ∉ Finset.Ico (k + 1) (k + tail.length - 1) := by simp
    have hpk : (p ++ tail).getD k 0 = y := by
      have hp_eq : p = ([h₁, h₂] ++ mid) ++ [y] := by simp [p]
      have hlen_pre : ([h₁, h₂] ++ mid).length = k := by simp [k]
      rw [hp_eq, List.append_assoc, list_getD_append_right _ _ _ (by omega), hlen_pre,
        Nat.sub_self]
      simp
    have hpk1 : (p ++ tail).getD (k + 1) 0 = tail.headD 0 := by
      rw [list_getD_append_right _ _ _ (by omega), hp_len, Nat.sub_self]
      cases tail <;> simp at htail ⊢
    rw [hsplit1, Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisj1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      hsplit2, Finset.filter_insert]
    have hcard_ins :
        ((if P ((p ++ tail).getD k 0) ((p ++ tail).getD (k + 1) 0) then
            insert k ((Finset.Ico (k + 1) (k + tail.length - 1)).filter fun idx ↦
              P ((p ++ tail).getD idx 0) ((p ++ tail).getD (idx + 1) 0))
          else
            (Finset.Ico (k + 1) (k + tail.length - 1)).filter fun idx ↦
              P ((p ++ tail).getD idx 0) ((p ++ tail).getD (idx + 1) 0))).card =
        (if 2 ≤ tail.length ∧ P y (tail.headD 0) then 1 else 0) +
          ((Finset.Ico (k + 1) (k + tail.length - 1)).filter fun idx ↦
            P ((p ++ tail).getD idx 0) ((p ++ tail).getD (idx + 1) 0)).card := by
      rw [hpk, hpk1]
      split_ifs <;> simp_all [Finset.card_insert_of_notMem, Nat.add_comm]
    rw [hcard_ins, ← Nat.add_assoc]
    congr 1
    · congr 1
      congr 1
      refine Finset.filter_congr fun idx hidx ↦ ?_
      rw [Finset.mem_Ico] at hidx
      rw [list_getD_append_left p tail 0 (by omega), list_getD_append_left p tail 0 (by omega)]
    · have himg : Finset.Ico (k + 1) (k + tail.length - 1) =
          (Finset.range (tail.length - 2)).image (fun r ↦ k + 1 + r) := by
        ext idx
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun hidx ↦ ⟨idx - (k + 1), by omega, by omega⟩, by rintro ⟨r, hr, rfl⟩; omega⟩
      rw [himg, Finset.filter_image, Finset.card_image_of_injective _ (fun a b hab ↦ by omega)]
      congr 1
      refine Finset.filter_congr fun r _ ↦ ?_
      rw [list_getD_append_right _ _ _ (by omega), list_getD_append_right _ _ _ (by omega), hp_len]
      have hs0 : k + 1 + r - (k + 1) = r := by omega
      have hs1 : k + 1 + r + 1 - (k + 1) = r + 1 := by omega
      rw [hs0, hs1]
  · have htail1 : tail.length = 1 := by omega
    have hsub1 : k + tail.length - 1 = k := by omega
    have hsub2 : tail.length - 2 = 0 := by omega
    rw [hsub1, hsub2]
    simp only [htail2, false_and, ↓reduceIte, Nat.add_zero, Finset.range_zero,
      Finset.filter_empty, Finset.card_empty]
    congr 1
    refine Finset.filter_congr fun idx hidx ↦ ?_
    rw [Finset.mem_Ico] at hidx
    rw [list_getD_append_left p tail 0 (by omega), list_getD_append_left p tail 0 (by omega)]

/-- Splitting formula for `interiorLenTwoCount` across `[h₁, h₂] ++ mid ++ [y]` and `tail`. -/
theorem interiorLenTwoCount_append_shape (h₁ h₂ : ℕ) (mid : List ℕ) (y : ℕ) (tail : List ℕ)
    (htail : 1 ≤ tail.length) :
    interiorLenTwoCount (([h₁, h₂] ++ mid ++ [y]) ++ tail) =
      ((Finset.Ico 2 (mid.length + 2)).filter fun idx ↦
        ([h₁, h₂] ++ mid ++ [y]).getD idx 0 = 2).card +
        (if 2 ≤ tail.length ∧ y = 2 then 1 else 0) +
        ((Finset.range (tail.length - 2)).filter fun r ↦ tail.getD r 0 = 2).card := by
  set p := [h₁, h₂] ++ mid ++ [y]
  set k := mid.length + 2
  have hk2 : 2 ≤ k := by simp [k]
  have hp_len : p.length = k + 1 := by simp [p, k]
  have htot_len : (p ++ tail).length - 2 = k + tail.length - 1 := by
    rw [List.length_append, hp_len]; omega
  rw [interiorLenTwoCount_def, htot_len]
  by_cases htail2 : 2 ≤ tail.length
  · have hsplit1 : Finset.Ico 2 (k + tail.length - 1) =
        Finset.Ico 2 k ∪ Finset.Ico k (k + tail.length - 1) :=
      (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj1 : Disjoint (Finset.Ico 2 k) (Finset.Ico k (k + tail.length - 1)) :=
      Finset.Ico_disjoint_Ico_consecutive 2 k (k + tail.length - 1)
    have hsplit2 : Finset.Ico k (k + tail.length - 1) =
        insert k (Finset.Ico (k + 1) (k + tail.length - 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : k ∉ Finset.Ico (k + 1) (k + tail.length - 1) := by simp
    have hpk : (p ++ tail).getD k 0 = y := by
      have hp_eq : p = ([h₁, h₂] ++ mid) ++ [y] := by simp [p]
      have hlen_pre : ([h₁, h₂] ++ mid).length = k := by simp [k]
      rw [hp_eq, List.append_assoc, list_getD_append_right _ _ _ (by omega), hlen_pre,
        Nat.sub_self]
      simp
    rw [hsplit1, Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisj1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      hsplit2, Finset.filter_insert]
    have hcard_ins :
        ((if (p ++ tail).getD k 0 = 2 then
            insert k ((Finset.Ico (k + 1) (k + tail.length - 1)).filter fun idx ↦
              (p ++ tail).getD idx 0 = 2)
          else
            (Finset.Ico (k + 1) (k + tail.length - 1)).filter fun idx ↦
              (p ++ tail).getD idx 0 = 2)).card =
        (if 2 ≤ tail.length ∧ y = 2 then 1 else 0) +
          ((Finset.Ico (k + 1) (k + tail.length - 1)).filter fun idx ↦
            (p ++ tail).getD idx 0 = 2).card := by
      rw [hpk]
      split_ifs <;> simp_all [Finset.card_insert_of_notMem, Nat.add_comm]
    rw [hcard_ins, ← Nat.add_assoc]
    congr 1
    · congr 1
      congr 1
      refine Finset.filter_congr fun idx hidx ↦ ?_
      rw [Finset.mem_Ico] at hidx
      rw [list_getD_append_left p tail 0 (by omega)]
    · have himg : Finset.Ico (k + 1) (k + tail.length - 1) =
          (Finset.range (tail.length - 2)).image (fun r ↦ k + 1 + r) := by
        ext idx
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun hidx ↦ ⟨idx - (k + 1), by omega, by omega⟩, by rintro ⟨r, hr, rfl⟩; omega⟩
      rw [himg, Finset.filter_image, Finset.card_image_of_injective _ (fun a b hab ↦ by omega)]
      congr 1
      refine Finset.filter_congr fun r _ ↦ ?_
      rw [list_getD_append_right _ _ _ (by omega), hp_len]
      have hs0 : k + 1 + r - (k + 1) = r := by omega
      rw [hs0]
  · have htail1 : tail.length = 1 := by omega
    have hsub1 : k + tail.length - 1 = k := by omega
    have hsub2 : tail.length - 2 = 0 := by omega
    rw [hsub1, hsub2]
    simp only [htail2, false_and, ↓reduceIte, Nat.add_zero, Finset.range_zero,
      Finset.filter_empty, Finset.card_empty]
    congr 1
    refine Finset.filter_congr fun idx hidx ↦ ?_
    rw [Finset.mem_Ico] at hidx
    rw [list_getD_append_left p tail 0 (by omega)]

/-! ### Segment-Length Prefix Decompositions -/

/-- Any `segmentsOfLinks pre` splits as `init ++ [x]` with `2 ≤ x`. -/
theorem exists_segmentsOfLinks_eq_append_singleton (pre : List LinkType) :
    ∃ (init : List ℕ) (x : ℕ), 2 ≤ x ∧ segmentsOfLinks pre = init ++ [x] := by
  have hne := segmentsOfLinks_ne_nil pre
  induction h : segmentsOfLinks pre using List.reverseRecOn with
  | nil => exact absurd h hne
  | append_singleton init x _ =>
    exact ⟨init, x, two_le_of_mem_segmentsOfLinks (by rw [h]; simp), rfl⟩

/-- Case decomposition of an arbitrary prefix list `init : List ℕ` into lengths `0`, `1`, `2`, or
`≥ 3`. -/
theorem exists_init_shape (init : List ℕ) :
    init = [] ∨ (∃ y, init = [y]) ∨ (∃ h₁ y, init = [h₁, y]) ∨
    (∃ h₁ h₂ mid y, init = [h₁, h₂] ++ mid ++ [y]) := by
  cases init with
  | nil => exact Or.inl rfl
  | cons h₁ r₁ =>
    cases r₁ with
    | nil => exact Or.inr (Or.inl ⟨h₁, rfl⟩)
    | cons h₂ r₂ =>
      induction r₂ using List.reverseRecOn with
      | nil => exact Or.inr (Or.inr (Or.inl ⟨h₁, h₂, rfl⟩))
      | append_singleton mid y _ => exact Or.inr (Or.inr (Or.inr ⟨h₁, h₂, mid, y, by simp⟩))

private lemma list_getLast_append_singleton {α : Type*} (xs : List α) (x : α)
    (hne : xs ++ [x] ≠ []) : (xs ++ [x]).getLast hne = x := by
  induction xs with
  | nil => rfl
  | cons a tl ih => simp [List.getLast_cons, ih]

/-- Appending link `.one` increments the final segment when `segmentsOfLinks pre = init ++ [x]`. -/
theorem segmentsOfLinks_append_one_of_eq {pre : List LinkType} {init : List ℕ} {x : ℕ}
    (h : segmentsOfLinks pre = init ++ [x]) :
    segmentsOfLinks (pre ++ [.one]) = init ++ [x + 1] := by
  simp only [segmentsOfLinks_append_one, h,
    List.dropLast_append_of_ne_nil (by simp : [x] ≠ []), List.dropLast_singleton,
    List.append_nil, list_getLast_append_singleton]

/-- Appending link `.two` appends a new segment `2` when `segmentsOfLinks pre = init ++ [x]`. -/
theorem segmentsOfLinks_append_two_of_eq {pre : List LinkType} {init : List ℕ} {x : ℕ}
    (h : segmentsOfLinks pre = init ++ [x]) :
    segmentsOfLinks (pre ++ [.two]) = init ++ [x, 2] := by
  rw [segmentsOfLinks_append_two, h, List.append_assoc]; rfl

/-- Middle-associated variant of `segmentsOfLinks_append_one_of_eq`. -/
theorem segmentsOfLinks_append_one_mid {pre : List LinkType} {init mid : List ℕ} {x : ℕ}
    (h : segmentsOfLinks pre = init ++ (mid ++ [x])) :
    segmentsOfLinks (pre ++ [.one]) = init ++ (mid ++ [x + 1]) := by
  rw [← List.append_assoc] at h ⊢; exact segmentsOfLinks_append_one_of_eq h

/-- Middle-associated variant of `segmentsOfLinks_append_two_of_eq`. -/
theorem segmentsOfLinks_append_two_mid {pre : List LinkType} {init mid : List ℕ} {x : ℕ}
    (h : segmentsOfLinks pre = init ++ (mid ++ [x])) :
    segmentsOfLinks (pre ++ [.two]) = init ++ (mid ++ [x, 2]) := by
  rw [← List.append_assoc] at h ⊢; exact segmentsOfLinks_append_two_of_eq h

/-- Explicit segment lengths for all two-link chains (`n = 4`). -/
theorem segmentsOfLinks_two (a b : LinkType) :
    segmentsOfLinks [a, b] =
      match a, b with
      | .one, .one => [4]
      | .one, .two => [3, 2]
      | .two, .one => [2, 3]
      | .two, .two => [2, 2, 2] := by
  have h1 := segmentsOfLinks_append_one_of_eq (by simp : segmentsOfLinks [] = [] ++ [2])
  have h2 := segmentsOfLinks_append_two_of_eq (by simp : segmentsOfLinks [] = [] ++ [2])
  cases a <;> cases b
  · simpa using segmentsOfLinks_append_one_of_eq h1
  · simpa using segmentsOfLinks_append_two_of_eq h1
  · have h2' : segmentsOfLinks [.two] = [2] ++ [2] := by simpa using h2
    simpa using segmentsOfLinks_append_one_of_eq h2'
  · have h2' : segmentsOfLinks [.two] = [2] ++ [2] := by simpa using h2
    simpa using segmentsOfLinks_append_two_of_eq h2'

/-- Explicit segment lengths for all three-link chains (`n = 5`). -/
theorem segmentsOfLinks_three (a b c : LinkType) :
    segmentsOfLinks [a, b, c] =
      match a, b, c with
      | .one, .one, .one => [5]
      | .one, .one, .two => [4, 2]
      | .one, .two, .one => [3, 3]
      | .one, .two, .two => [3, 2, 2]
      | .two, .one, .one => [2, 4]
      | .two, .one, .two => [2, 3, 2]
      | .two, .two, .one => [2, 2, 3]
      | .two, .two, .two => [2, 2, 2, 2] := by
  have hab := segmentsOfLinks_two a b
  cases a <;> cases b <;> cases c <;> simp only at hab
  · have hab' : segmentsOfLinks [.one, .one] = [] ++ [4] := by simpa using hab
    simpa using segmentsOfLinks_append_one_of_eq hab'
  · have hab' : segmentsOfLinks [.one, .one] = [] ++ [4] := by simpa using hab
    simpa using segmentsOfLinks_append_two_of_eq hab'
  · have hab' : segmentsOfLinks [.one, .two] = [3] ++ [2] := by simpa using hab
    simpa using segmentsOfLinks_append_one_of_eq hab'
  · have hab' : segmentsOfLinks [.one, .two] = [3] ++ [2] := by simpa using hab
    simpa using segmentsOfLinks_append_two_of_eq hab'
  · have hab' : segmentsOfLinks [.two, .one] = [2] ++ [3] := by simpa using hab
    simpa using segmentsOfLinks_append_one_of_eq hab'
  · have hab' : segmentsOfLinks [.two, .one] = [2] ++ [3] := by simpa using hab
    simpa using segmentsOfLinks_append_two_of_eq hab'
  · have hab' : segmentsOfLinks [.two, .two] = [2, 2] ++ [2] := by simpa using hab
    simpa using segmentsOfLinks_append_one_of_eq hab'
  · have hab' : segmentsOfLinks [.two, .two] = [2, 2] ++ [2] := by simpa using hab
    simpa using segmentsOfLinks_append_two_of_eq hab'

end Papers.arxiv_2405_12389
