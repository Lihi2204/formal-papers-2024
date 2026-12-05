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

public import Papers.arxiv_2405_12389.SegmentDecomp

/-!
# General Closed-Form Formula for $ZC_1(PC_n)$

This module proves Theorem 1 of Sigarreta and Cruz-Suárez under standard Lean
axioms, expressing the first Zagreb connection index $ZC_1(PC_n)$ ($n \ge 4$) in closed form in
terms of square count $n$, segment count $m$, and the segment statistics $\gamma_1, \gamma_2$.

## Main declarations

* `Papers.arxiv_2405_12389.zc1ChainReal_closed_form`: real-valued closed form for $ZC_1(PC_n)$
  ($n \ge 4$, Theorem `\label{t12}`).
* `Papers.arxiv_2405_12389.zc1Chain_closed_form`: natural-number closed form for $ZC_1(PC_n)$
  ($n \ge 4$, Theorem `\label{t12}`).

## Source correspondence

* `template.tex` (`arXiv:2405.12389v1`):
  * Section 2, Theorem `\label{t12}` (`L421–428`): `zc1ChainReal_closed_form`,
    `zc1Chain_closed_form`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2405_12389

/-! ### Helper Machinery for $ZC_1$ Closed-Form Step Verification -/

private def g1Int : LinkType → LinkType → LinkType → ℤ
  | .one, .one, .one => 32
  | .one, .one, .two => 46
  | .one, .two, .one => 36
  | .one, .two, .two => 48
  | .two, .one, .one => 34
  | .two, .one, .two => 48
  | .two, .two, .one => 36
  | .two, .two, .two => 50

private lemma natCast_g1_eq_g1Int (a b c : LinkType) : (g1 a b c : ℤ) = g1Int a b c := by
  cases a <;> cases b <;> cases c <;>
    simp only [g1Int, g1_111, g1_112, g1_121, g1_122, g1_211, g1_212, g1_221, g1_222] <;> rfl

private lemma exists_eq_append_two_of_two_le_length {α : Type*} (xs : List α)
    (h : 2 ≤ xs.length) : ∃ pre a b, xs = pre ++ [a, b] := by
  induction xs using List.reverseRecOn with
  | nil => simp at h
  | append_singleton ys b _ =>
    induction ys using List.reverseRecOn with
    | nil => simp at h
    | append_singleton pre a _ => exact ⟨pre, a, b, by simp⟩

private def tailSegs2 (x : ℕ) : LinkType → LinkType → List ℕ
  | .one, .one => [x + 2]
  | .one, .two => [x + 1, 2]
  | .two, .one => [x, 3]
  | .two, .two => [x, 2, 2]

private def tailSegs3 (x : ℕ) : LinkType → LinkType → LinkType → List ℕ
  | .one, .one, .one => [x + 3]
  | .one, .one, .two => [x + 2, 2]
  | .one, .two, .one => [x + 1, 3]
  | .one, .two, .two => [x + 1, 2, 2]
  | .two, .one, .one => [x, 4]
  | .two, .one, .two => [x, 3, 2]
  | .two, .two, .one => [x, 2, 3]
  | .two, .two, .two => [x, 2, 2, 2]

private lemma segmentsOfLinks_append2 {pre : List LinkType} {init : List ℕ} {x : ℕ}
    (h : segmentsOfLinks pre = init ++ [x]) (a b : LinkType) :
    segmentsOfLinks (pre ++ [a, b]) = init ++ tailSegs2 x a b := by
  have h1 := segmentsOfLinks_append_one_of_eq h
  have h2 := segmentsOfLinks_append_two_of_eq h
  cases a <;> cases b <;> simp only [tailSegs2]
  · simpa [List.append_assoc, Nat.add_assoc] using segmentsOfLinks_append_one_of_eq h1
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_of_eq h1
  · simpa [List.append_assoc] using segmentsOfLinks_append_one_mid (mid := [x]) h2
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_mid (mid := [x]) h2

private lemma segmentsOfLinks_append3 {pre : List LinkType} {init : List ℕ} {x : ℕ}
    (h : segmentsOfLinks pre = init ++ [x]) (a b c : LinkType) :
    segmentsOfLinks (pre ++ [a, b, c]) = init ++ tailSegs3 x a b c := by
  have hab := segmentsOfLinks_append2 h a b
  cases a <;> cases b <;> cases c <;> simp only [tailSegs2, tailSegs3] at hab ⊢
  · simpa [List.append_assoc, Nat.add_assoc] using segmentsOfLinks_append_one_of_eq hab
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_of_eq hab
  · simpa [List.append_assoc] using segmentsOfLinks_append_one_mid (mid := [x + 1]) hab
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_mid (mid := [x + 1]) hab
  · simpa [List.append_assoc] using segmentsOfLinks_append_one_mid (mid := [x]) hab
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_mid (mid := [x]) hab
  · simpa [List.append_assoc] using segmentsOfLinks_append_one_mid (mid := [x, 2]) hab
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_mid (mid := [x, 2]) hab

private lemma list_headD_append_of_ne_nil {α : Type*} {l₁ l₂ : List α} (d : α) (h : l₁ ≠ []) :
    (l₁ ++ l₂).headD d = l₁.headD d := by
  cases l₁ with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

private lemma list_getLastD_append_of_ne_nil {α : Type*} (l₁ : List α) {l₂ : List α} (d : α)
    (h : l₂ ≠ []) : (l₁ ++ l₂).getLastD d = l₂.getLastD d := by
  induction l₂ using List.reverseRecOn with
  | nil => exact absurd rfl h
  | append_singleton xs a _ => simp [← List.append_assoc]

private def canon5 (k : ℕ) : ℕ := if k < 2 then 1 else min k 5

private lemma canon5_idem (k : ℕ) : canon5 (canon5 k) = canon5 k := by
  simp only [canon5]; split_ifs <;> omega

private lemma canon5_eq_two (k : ℕ) : (canon5 k = 2) = (k = 2) := by
  simp only [canon5]; split_ifs <;> exact propext (by omega)

private lemma four_le_canon5 (k : ℕ) : (4 ≤ canon5 k) = (4 ≤ k) := by
  simp only [canon5]; split_ifs <;> exact propext (by omega)

private lemma canon5_add (x k : ℕ) (hx : 2 ≤ x) :
    canon5 (x + k) = canon5 (canon5 x + k) := by
  simp only [canon5]; split_ifs <;> omega

private lemma mem_canon5_all (k : ℕ) :
    canon5 k ∈ ([1, 2, 3, 4, 5] : List ℕ) := by
  simp only [canon5, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs <;> omega

private lemma mem_canon5_ge_two {x : ℕ} (hx : 2 ≤ x) :
    canon5 x ∈ ([2, 3, 4, 5] : List ℕ) := by
  simp only [canon5, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs <;> omega

private lemma list_getD_map_canon5_eq_two (segs : List ℕ) (i : ℕ) :
    ((segs.map canon5).getD i 0 = 2) = (segs.getD i 0 = 2) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases segs[i]? with
  | none => rfl
  | some v => simp [canon5_eq_two]

private lemma getD_map_canon5_beq_two (segs : List ℕ) (i : ℕ) :
    ((segs.map canon5).getD i 0 == 2) = (segs.getD i 0 == 2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, list_getD_map_canon5_eq_two]

private lemma list_headD_map_canon5_eq_two (segs : List ℕ) :
    ((segs.map canon5).headD 0 = 2) = (segs.headD 0 = 2) := by
  cases segs <;> simp [canon5_eq_two]

private lemma list_headD_map_canon5_four_le (segs : List ℕ) :
    (4 ≤ (segs.map canon5).headD 0) = (4 ≤ segs.headD 0) := by
  cases segs <;> simp [four_le_canon5]

private lemma list_getLastD_map_canon5_four_le (segs : List ℕ) :
    (4 ≤ (segs.map canon5).getLastD 0) = (4 ≤ segs.getLastD 0) := by
  induction segs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a _ => simp [four_le_canon5]

private lemma list_count_map_canon5_two (segs : List ℕ) :
    (segs.map canon5).count 2 = segs.count 2 := by
  induction segs with
  | nil => rfl
  | cons a tl ih => simp only [List.map_cons, List.count_cons, beq_iff_eq, canon5_eq_two, ih]

private lemma list_map_canon5_cons (y : ℕ) (tl : List ℕ) :
    canon5 y :: tl.map canon5 = (canon5 y :: tl).map canon5 := by
  rw [List.map_cons, canon5_idem]

private lemma list_map_canon5_cons₂ (h₁ y : ℕ) (tl : List ℕ) :
    canon5 h₁ :: canon5 y :: tl.map canon5 = (canon5 h₁ :: canon5 y :: tl).map canon5 := by
  rw [List.map_cons, List.map_cons, canon5_idem, canon5_idem]

private lemma list_countP_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.countP_cons, h a (by simp), ih fun x hx ↦ h x (by simp [hx])]

private lemma card_filter_range_eq_countP (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range n).filter P).card = (List.range n).countP (fun r ↦ decide (P r)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.countP_append,
      List.countP_cons, List.countP_nil]
    by_cases h : P n
    · simp only [h, ↓reduceIte, decide_true, zero_add]
      rw [Finset.card_insert_of_notMem (by simp), ih]
    · simp [h, ih]

private def countIco (lo hi : ℕ) (P : ℕ → Bool) : ℕ :=
  (List.range (hi - lo)).countP (fun r ↦ P (lo + r))

private lemma card_filter_ico_eq_countIco (lo hi : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Ico lo hi).filter P).card = countIco lo hi (fun i ↦ decide (P i)) := by
  have himg : Finset.Ico lo hi = (Finset.range (hi - lo)).image (fun r ↦ lo + r) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    exact ⟨fun hx ↦ ⟨x - lo, by omega, by omega⟩, by rintro ⟨r, hr, rfl⟩; omega⟩
  rw [himg, Finset.filter_image, Finset.card_image_of_injective _ (fun a b h ↦ by omega)]
  exact card_filter_range_eq_countP (hi - lo) (fun r ↦ P (lo + r))

private lemma tailSegs2_map_canon5 {x : ℕ} (hx : 2 ≤ x) (a b : LinkType) :
    (tailSegs2 x a b).map canon5 = (tailSegs2 (canon5 x) a b).map canon5 := by
  cases a <;> cases b <;> simp [tailSegs2, canon5_idem, canon5_add x _ hx]

private lemma tailSegs3_map_canon5 {x : ℕ} (hx : 2 ≤ x) (a b c : LinkType) :
    (tailSegs3 x a b c).map canon5 = (tailSegs3 (canon5 x) a b c).map canon5 := by
  cases a <;> cases b <;> cases c <;> simp [tailSegs3, canon5_idem, canon5_add x _ hx]

private lemma linkType_mem_list (x : LinkType) :
    x ∈ ([LinkType.one, .two] : List LinkType) := by
  cases x <;> simp

private def zc1FormulaInt (n : ℕ) (segs : List ℕ) : ℤ :=
  let m : ℕ := segs.length
  let l₁ : ℕ := segs.headD 0
  let lₘ : ℕ := segs.getLastD 0
  2 * (16 * (n : ℤ) + 10 * (m : ℤ) - 2 * (gamma1 segs : ℤ) + (gamma2 segs : ℤ)
    + (if 4 ≤ l₁ then 1 else 0) + (if 4 ≤ lₘ then 1 else 0) - 34)

private def zc1FormulaFast (n : ℕ) (segs : List ℕ) : ℤ :=
  let m : ℕ := segs.length
  let l₁ : ℕ := segs.headD 0
  let lₘ : ℕ := segs.getLastD 0
  let g2c : ℕ := countIco 1 (m - 2) (fun idx ↦
    (segs.getD idx 0 == 2) && (segs.getD (idx + 1) 0 == 2))
  2 * (16 * (n : ℤ) + 10 * (m : ℤ) - 2 * (segs.count 2 : ℤ) + (g2c : ℤ)
    + (if 4 ≤ l₁ then 1 else 0) + (if 4 ≤ lₘ then 1 else 0) - 34)

private lemma zc1FormulaInt_eq_fast (n : ℕ) (segs : List ℕ) :
    zc1FormulaInt n segs = zc1FormulaFast n segs := by
  have hpred : ∀ idx, decide (segs.getD idx 0 = 2 ∧ segs.getD (idx + 1) 0 = 2) =
      ((segs.getD idx 0 == 2) && (segs.getD (idx + 1) 0 == 2)) := fun idx ↦
    Bool.eq_iff_iff.mpr (by simp)
  dsimp only [zc1FormulaFast]
  simp only [zc1FormulaInt, gamma1_def, gamma2_def, card_filter_ico_eq_countIco, hpred]

private lemma zc1FormulaInt_succ_sub (n : ℕ) (s₁ s₂ : List ℕ) :
    zc1FormulaInt (n + 1) s₁ - zc1FormulaInt n s₂ = zc1FormulaInt 1 s₁ - zc1FormulaInt 0 s₂ := by
  simp only [zc1FormulaInt]; push_cast; ring

private lemma zc1FormulaFast_map_canon5 (n : ℕ) (segs : List ℕ) :
    zc1FormulaFast n (segs.map canon5) = zc1FormulaFast n segs := by
  have hg2 : countIco 1 ((segs.map canon5).length - 2) (fun idx ↦
      ((segs.map canon5).getD idx 0 == 2) && ((segs.map canon5).getD (idx + 1) 0 == 2)) =
      countIco 1 (segs.length - 2) (fun idx ↦
        (segs.getD idx 0 == 2) && (segs.getD (idx + 1) 0 == 2)) := by
    simp only [countIco, List.length_map]
    refine list_countP_congr fun r _ ↦ ?_
    simp only [getD_map_canon5_beq_two]
  dsimp only [zc1FormulaFast]
  rw [hg2]
  simp only [List.length_map, list_count_map_canon5_two,
    list_headD_map_canon5_four_le, list_getLastD_map_canon5_four_le]

private lemma zc1_shape0_table :
    (([2, 3, 4, 5] : List ℕ).all fun x ↦
      ([LinkType.one, .two] : List LinkType).all fun a ↦
      ([LinkType.one, .two] : List LinkType).all fun b ↦
      ([LinkType.one, .two] : List LinkType).all fun c ↦
        decide (zc1FormulaFast 1 (tailSegs3 x a b c) -
          zc1FormulaFast 0 (tailSegs2 x a b) = g1Int a b c)) = true := by
  decide

private lemma zc1_shape1_table :
    (([1, 2, 3, 4, 5] : List ℕ).all fun y ↦
      ([2, 3, 4, 5] : List ℕ).all fun x ↦
      ([LinkType.one, .two] : List LinkType).all fun a ↦
      ([LinkType.one, .two] : List LinkType).all fun b ↦
      ([LinkType.one, .two] : List LinkType).all fun c ↦
        decide (zc1FormulaFast 1 (y :: tailSegs3 x a b c) -
          zc1FormulaFast 0 (y :: tailSegs2 x a b) = g1Int a b c)) = true := by
  decide

private lemma zc1_shape2_table :
    (([1, 2, 3, 4, 5] : List ℕ).all fun h₁ ↦
      ([1, 2, 3, 4, 5] : List ℕ).all fun y ↦
      ([2, 3, 4, 5] : List ℕ).all fun x ↦
      ([LinkType.one, .two] : List LinkType).all fun a ↦
      ([LinkType.one, .two] : List LinkType).all fun b ↦
      ([LinkType.one, .two] : List LinkType).all fun c ↦
        decide (zc1FormulaFast 1 (h₁ :: y :: tailSegs3 x a b c) -
          zc1FormulaFast 0 (h₁ :: y :: tailSegs2 x a b) = g1Int a b c)) = true := by
  decide

private lemma zc1FormulaInt_step_shape0 (n₀ x : ℕ) (hx : 2 ≤ x) (a b c : LinkType) :
    zc1FormulaInt (n₀ + 1) (tailSegs3 x a b c) -
      zc1FormulaInt n₀ (tailSegs2 x a b) = (g1 a b c : ℤ) := by
  rw [natCast_g1_eq_g1Int, zc1FormulaInt_succ_sub, zc1FormulaInt_eq_fast, zc1FormulaInt_eq_fast,
    ← zc1FormulaFast_map_canon5 1, ← zc1FormulaFast_map_canon5 0,
    tailSegs3_map_canon5 hx, tailSegs2_map_canon5 hx,
    zc1FormulaFast_map_canon5, zc1FormulaFast_map_canon5]
  have hmem := zc1_shape0_table
  simp only [List.all_eq_true, decide_eq_true_eq] at hmem
  exact hmem (canon5 x) (mem_canon5_ge_two hx) a (linkType_mem_list a)
    b (linkType_mem_list b) c (linkType_mem_list c)

private lemma zc1FormulaInt_step_shape1 (n₀ y x : ℕ) (hx : 2 ≤ x) (a b c : LinkType) :
    zc1FormulaInt (n₀ + 1) (y :: tailSegs3 x a b c) -
      zc1FormulaInt n₀ (y :: tailSegs2 x a b) = (g1 a b c : ℤ) := by
  rw [natCast_g1_eq_g1Int, zc1FormulaInt_succ_sub, zc1FormulaInt_eq_fast, zc1FormulaInt_eq_fast,
    ← zc1FormulaFast_map_canon5 1, ← zc1FormulaFast_map_canon5 0,
    List.map_cons, List.map_cons, tailSegs3_map_canon5 hx, tailSegs2_map_canon5 hx,
    list_map_canon5_cons, list_map_canon5_cons,
    zc1FormulaFast_map_canon5, zc1FormulaFast_map_canon5]
  have hmem := zc1_shape1_table
  simp only [List.all_eq_true, decide_eq_true_eq] at hmem
  exact hmem (canon5 y) (mem_canon5_all y) (canon5 x) (mem_canon5_ge_two hx)
    a (linkType_mem_list a) b (linkType_mem_list b) c (linkType_mem_list c)

private lemma zc1FormulaInt_step_shape2 (n₀ h₁ y x : ℕ) (hx : 2 ≤ x) (a b c : LinkType) :
    zc1FormulaInt (n₀ + 1) (h₁ :: y :: tailSegs3 x a b c) -
      zc1FormulaInt n₀ (h₁ :: y :: tailSegs2 x a b) = (g1 a b c : ℤ) := by
  rw [natCast_g1_eq_g1Int, zc1FormulaInt_succ_sub, zc1FormulaInt_eq_fast, zc1FormulaInt_eq_fast,
    ← zc1FormulaFast_map_canon5 1, ← zc1FormulaFast_map_canon5 0,
    List.map_cons, List.map_cons, List.map_cons, List.map_cons,
    tailSegs3_map_canon5 hx, tailSegs2_map_canon5 hx,
    list_map_canon5_cons₂, list_map_canon5_cons₂,
    zc1FormulaFast_map_canon5, zc1FormulaFast_map_canon5]
  have hmem := zc1_shape2_table
  simp only [List.all_eq_true, decide_eq_true_eq] at hmem
  exact hmem (canon5 h₁) (mem_canon5_all h₁) (canon5 y) (mem_canon5_all y)
    (canon5 x) (mem_canon5_ge_two hx)
    a (linkType_mem_list a) b (linkType_mem_list b) c (linkType_mem_list c)

private def zc1Shape3Half (y : ℕ) (t : List ℕ) : ℤ :=
  let g2Tail : ℕ := (if 2 ≤ t.length ∧ y = 2 ∧ t.headD 0 = 2 then 1 else 0) +
    (List.range (t.length - 2)).countP (fun r ↦ (t.getD r 0 == 2) && (t.getD (r + 1) 0 == 2))
  2 * (10 * (t.length : ℤ) - 2 * (t.count 2 : ℤ) + (g2Tail : ℤ) +
    (if 4 ≤ t.getLastD 0 then 1 else 0))

private lemma zc1Shape3Half_map_canon5 (y : ℕ) (t : List ℕ) :
    zc1Shape3Half (canon5 y) (t.map canon5) = zc1Shape3Half y t := by
  have hc : (List.range ((t.map canon5).length - 2)).countP
      (fun r ↦ ((t.map canon5).getD r 0 == 2) && ((t.map canon5).getD (r + 1) 0 == 2)) =
      (List.range (t.length - 2)).countP
        (fun r ↦ (t.getD r 0 == 2) && (t.getD (r + 1) 0 == 2)) := by
    rw [List.length_map]
    refine list_countP_congr fun r _ ↦ ?_
    simp only [getD_map_canon5_beq_two]
  dsimp only [zc1Shape3Half]
  rw [hc]
  simp only [List.length_map, canon5_eq_two, list_headD_map_canon5_eq_two,
    list_count_map_canon5_two, list_getLastD_map_canon5_four_le]

private lemma zc1FormulaInt_shape3_sub (n₀ h₁ h₂ : ℕ) (mid : List ℕ) (y : ℕ)
    (t₃ t₂ : List ℕ) (ht₃ : 1 ≤ t₃.length) (ht₂ : 1 ≤ t₂.length) :
    let p := [h₁, h₂] ++ mid ++ [y]
    zc1FormulaInt (n₀ + 1) (p ++ t₃) - zc1FormulaInt n₀ (p ++ t₂) =
      32 + zc1Shape3Half y t₃ - zc1Shape3Half y t₂ := by
  intro p
  dsimp only [p]
  have hp_ne : [h₁, h₂] ++ mid ++ [y] ≠ [] := by simp
  have ht₃_ne : t₃ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have ht₂_ne : t₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpred : ∀ (t : List ℕ) (r : ℕ), decide (t.getD r 0 = 2 ∧ t.getD (r + 1) 0 = 2) =
      ((t.getD r 0 == 2) && (t.getD (r + 1) 0 == 2)) := fun _ _ ↦
    Bool.eq_iff_iff.mpr (by simp)
  simp only [zc1FormulaInt, gamma1_def, gamma2_eq_interiorPairCount,
    interiorPairCount_append_shape h₁ h₂ mid y t₃ ht₃,
    interiorPairCount_append_shape h₁ h₂ mid y t₂ ht₂,
    List.length_append, List.count_append,
    list_headD_append_of_ne_nil 0 hp_ne,
    list_getLastD_append_of_ne_nil _ 0 ht₃_ne,
    list_getLastD_append_of_ne_nil _ 0 ht₂_ne,
    card_filter_range_eq_countP, hpred, zc1Shape3Half]
  push_cast
  ring

private lemma zc1_shape3_table :
    (([1, 2, 3, 4, 5] : List ℕ).all fun y ↦
      ([2, 3, 4, 5] : List ℕ).all fun x ↦
      ([LinkType.one, .two] : List LinkType).all fun a ↦
      ([LinkType.one, .two] : List LinkType).all fun b ↦
      ([LinkType.one, .two] : List LinkType).all fun c ↦
        decide (32 + zc1Shape3Half y (tailSegs3 x a b c) -
          zc1Shape3Half y (tailSegs2 x a b) = g1Int a b c)) = true := by
  decide

private lemma zc1FormulaInt_step_shape3 (n₀ h₁ h₂ : ℕ) (mid : List ℕ) (y x : ℕ) (hx : 2 ≤ x)
    (a b c : LinkType) :
    let p := [h₁, h₂] ++ mid ++ [y]
    zc1FormulaInt (n₀ + 1) (p ++ tailSegs3 x a b c) -
      zc1FormulaInt n₀ (p ++ tailSegs2 x a b) = (g1 a b c : ℤ) := by
  intro p
  have ht₃ : 1 ≤ (tailSegs3 x a b c).length := by
    cases a <;> cases b <;> cases c <;> simp [tailSegs3]
  have ht₂ : 1 ≤ (tailSegs2 x a b).length := by
    cases a <;> cases b <;> simp [tailSegs2]
  rw [natCast_g1_eq_g1Int, zc1FormulaInt_shape3_sub n₀ h₁ h₂ mid y _ _ ht₃ ht₂,
    ← zc1Shape3Half_map_canon5 y (tailSegs3 x a b c),
    ← zc1Shape3Half_map_canon5 y (tailSegs2 x a b),
    tailSegs3_map_canon5 hx, tailSegs2_map_canon5 hx,
    ← canon5_idem y,
    zc1Shape3Half_map_canon5 (canon5 y), zc1Shape3Half_map_canon5 (canon5 y)]
  have hmem := zc1_shape3_table
  simp only [List.all_eq_true, decide_eq_true_eq] at hmem
  exact hmem (canon5 y) (mem_canon5_all y) (canon5 x) (mem_canon5_ge_two hx)
    a (linkType_mem_list a) b (linkType_mem_list b) c (linkType_mem_list c)

private lemma zc1FormulaInt_step (pre : List LinkType) (a b c : LinkType) :
    zc1FormulaInt (pre.length + 5) (segmentsOfLinks (pre ++ [a, b, c])) -
      zc1FormulaInt (pre.length + 4) (segmentsOfLinks (pre ++ [a, b])) =
    (g1 a b c : ℤ) := by
  obtain ⟨init, x, hx, hpre⟩ := exists_segmentsOfLinks_eq_append_singleton pre
  rw [segmentsOfLinks_append3 hpre, segmentsOfLinks_append2 hpre]
  have hn5 : pre.length + 5 = (pre.length + 4) + 1 := by omega
  rw [hn5]
  rcases exists_init_shape init with rfl | ⟨y, rfl⟩ | ⟨h₁, y, rfl⟩ | ⟨h₁, h₂, mid, y, rfl⟩
  · simpa using zc1FormulaInt_step_shape0 (pre.length + 4) x hx a b c
  · simpa using zc1FormulaInt_step_shape1 (pre.length + 4) y x hx a b c
  · simpa using zc1FormulaInt_step_shape2 (pre.length + 4) h₁ y x hx a b c
  · exact zc1FormulaInt_step_shape3 (pre.length + 4) h₁ h₂ mid y x hx a b c

private theorem zc1Chain_closed_form_int (links : List LinkType) (h : 2 ≤ links.length) :
    (zc1Chain links : ℤ) = zc1FormulaInt (links.length + 2) (segmentsOfLinks links) := by
  induction links using List.reverseRecOn with
  | nil => simp at h
  | append_singleton ls c ih =>
    by_cases hls : 2 ≤ ls.length
    · obtain ⟨pre, a, b, rfl⟩ := exists_eq_append_two_of_two_le_length ls hls
      have hstep : pre ++ [a, b] ++ [c] = pre ++ [a, b, c] := by simp
      have hlen1 : (pre ++ [a, b]).length + 2 = pre.length + 4 := by simp
      have hlen2 : (pre ++ [a, b, c]).length + 2 = pre.length + 5 := by simp
      have hrec : (zc1Chain (pre ++ [a, b, c]) : ℤ) =
          (zc1Chain (pre ++ [a, b]) : ℤ) + (g1 a b c : ℤ) := by
        exact_mod_cast zc1Chain_append pre a b c
      rw [hstep, hrec, ih hls, hlen1, hlen2]
      linarith [zc1FormulaInt_step pre a b c]
    · have hlen2 : (ls ++ [c]).length = 2 := by simp at h ⊢; omega
      obtain ⟨a, b, hab⟩ : ∃ a b, ls ++ [c] = [a, b] := by
        cases ls with
        | nil => simp at hlen2
        | cons a tl =>
          cases tl with
          | nil => exact ⟨a, c, rfl⟩
          | cons _ _ => simp at hlen2
      rw [hab]
      cases a <;> cases b <;>
        simp [zc1Chain_four_11, zc1Chain_four_12, zc1Chain_four_21, zc1Chain_four_22,
          zc1FormulaInt, segmentsOfLinks_two, gamma1_def, gamma2_eq_interiorPairCount,
          interiorPairCount_def]

/-! ### Theorem 1: General Closed-Form Formula for $ZC_1(PC_n)$ -/

/-- **Theorem 1** (real-valued): Closed-form expression for $ZC_1(PC_n)$ in terms of segment
lengths $(l_1, \dots, l_m)$ ($n \ge 4$). -/
theorem zc1ChainReal_closed_form (links : List LinkType) (h : 2 ≤ links.length) :
    let n : ℕ := links.length + 2; let segs := segmentsOfLinks links
    let m : ℕ := segs.length; let l₁ : ℕ := segs.headD 0; let lₘ : ℕ := segs.getLastD 0
    zc1ChainReal links =
      2 * (16 * (n : ℝ) + 10 * (m : ℝ) - 2 * (gamma1 segs : ℝ) + (gamma2 segs : ℝ)
        + (if 4 ≤ l₁ then 1 else 0) + (if 4 ≤ lₘ then 1 else 0) - 34) := by
  have hint := zc1Chain_closed_form_int links h
  have hr := congrArg (Int.cast (R := ℝ)) hint
  rw [Int.cast_natCast, natCast_zc1Chain] at hr
  rw [hr]
  simp only [zc1FormulaInt, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    Int.cast_ofNat]
  split_ifs <;> push_cast <;> ring

/-- **Theorem 1** (natural-number form): Closed-form expression for $ZC_1(PC_n)$ in terms of
segment lengths $(l_1, \dots, l_m)$ ($n \ge 4$). -/
theorem zc1Chain_closed_form (links : List LinkType) (h : 2 ≤ links.length) :
    let n : ℕ := links.length + 2; let segs := segmentsOfLinks links
    let m : ℕ := segs.length; let l₁ : ℕ := segs.headD 0; let lₘ : ℕ := segs.getLastD 0
    zc1Chain links =
      2 * (16 * n + 10 * m + gamma2 segs
        + (if 4 ≤ l₁ then 1 else 0) + (if 4 ≤ lₘ then 1 else 0) - 2 * gamma1 segs - 34) := by
  have hm : 1 ≤ (segmentsOfLinks links).length :=
    List.length_pos_of_ne_nil (segmentsOfLinks_ne_nil links)
  have hg1 : gamma1 (segmentsOfLinks links) ≤ (segmentsOfLinks links).length := by
    rw [gamma1_def]
    exact List.count_le_length
  apply Nat.cast_injective (R := ℝ)
  rw [natCast_zc1Chain, zc1ChainReal_closed_form links h]
  rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  split_ifs <;> ring

end Papers.arxiv_2405_12389
