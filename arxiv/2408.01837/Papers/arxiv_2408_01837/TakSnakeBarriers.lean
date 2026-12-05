module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Paul Ellis, Michael Richter,
   and Thotsaporn Aek Thanatipanonda, "The Penults of Tak: Adventures in impartial, normal-play,
   positional games", arXiv:2408.01837 (v1), https://arxiv.org/abs/2408.01837v1. Original paper
   copyright (c) 2024 Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek
   Thanatipanonda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2408_01837.TakSnakeDefs

/-!
# Horizontal and Combined Barriers for the Snake Diagrams

This module proves that for `6 ≤ n`, adding any single token to `takSnake n` cannot produce a
horizontal (nor vertical) winning road in **Impartial Tak**, completing the 1-move barrier side of
Proposition `\ref{prop:snake}` in Alexeev–Ellis–Richter–Thanatipanonda (`arXiv:2408.01837v1`).

## Main declarations

- `Papers.arxiv_2408_01837.not_isTakHorizWin_insert_takSnake`
- `Papers.arxiv_2408_01837.not_isTakWin_insert_takSnake`
- `Papers.arxiv_2408_01837.not_isTakWin_takSnake`

## Source correspondence

- `main.tex` (`arXiv:2408.01837v1`):
  - Section 3, Proposition `\ref{prop:snake}` and Figure `\ref{fig:snake diagram}` (lines 433–569).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01837

open Combinatorics.Grid

section SnakeHorizBarrier

private lemma ite_prop_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then 0 else 1) = if Q then 0 else 1 :=
  ite_congr (propext h) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma ite_pos_val {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hc ↦ absurd h hc

private lemma ite_neg_val {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hc ↦ absurd hc h

private lemma ite_mem_takSnake {n : ℕ} (u : Fin n × Fin n) :
    (if u ∈ takSnake n then 0 else 1) = if takSnakePred n u.1.val u.2.val then 0 else 1 :=
  ite_prop_congr mem_takSnake_iff

private lemma takSnakePred_mod5_zero {n y : ℕ} (hr : n % 6 = 5) :
    takSnakePred n 0 y ↔ y + 2 < n := by rw [takSnakePred_mod5 hr, ite_pos_val rfl]

private lemma takSnakePred_mod5_pos {n x y : ℕ} (hr : n % 6 = 5) (hx : x ≠ 0) :
    takSnakePred n x y ↔ takSnakeBand n (x + 2) y := by rw [takSnakePred_mod5 hr, ite_neg_val hx]

private lemma takSnakePred_mod3_y0 {n x : ℕ} (hr : n % 6 = 3) :
    takSnakePred n x 0 ↔ x + 2 < n := by rw [takSnakePred_mod3 hr, ite_pos_val rfl]

private lemma takSnakePred_mod3_hi {n x y : ℕ} (hr : n % 6 = 3) (hy : y ≠ 0) (hx : n ≤ x + 2) :
    takSnakePred n x y ↔ y = x := by rw [takSnakePred_mod3 hr, ite_neg_val hy, ite_pos_val hx]

private lemma takSnakePred_mod3_mid {n x y : ℕ} (hr : n % 6 = 3) (hy : y ≠ 0) (hx : x + 2 < n) :
    takSnakePred n x y ↔ takSnakeBand (n - 1) (x + 3) (y - 1) := by
  rw [takSnakePred_mod3 hr, ite_neg_val hy, ite_neg_val (by omega)]

private lemma takSnakePred_mod0_edge {n x y : ℕ} (hr : n % 6 = 0) (hy : y = 0 ∨ y + 1 = n) :
    takSnakePred n x y ↔ x + 2 < n := by rw [takSnakePred_mod0 hr, ite_pos_val hy]

private lemma takSnakePred_mod0_hi {n x y : ℕ} (hr : n % 6 = 0) (hy0 : y ≠ 0) (hyn : y + 1 ≠ n)
    (hx : n ≤ x + 2) : takSnakePred n x y ↔ y + 1 = x := by
  rw [takSnakePred_mod0 hr, ite_neg_val (by omega), ite_pos_val hx]

private lemma takSnakePred_mod0_mid {n x y : ℕ} (hr : n % 6 = 0) (hy0 : y ≠ 0) (hyn : y + 1 ≠ n)
    (hx : x + 2 < n) : takSnakePred n x y ↔ takSnakeBand (n - 2) x (y - 1) := by
  rw [takSnakePred_mod0 hr, ite_neg_val (by omega), ite_neg_val (by omega)]

private def barH14 (n x y : ℕ) : ℕ :=
  if x = 0 then if 2 ≤ y then 0 else 1
  else if x = 1 then if y + 1 = n then 0 else if 1 ≤ y then 1 else 2
  else if x = 2 then if n ≤ y + 2 then 1 else 2
  else 2

private lemma barH14_x0 {n y : ℕ} : barH14 n 0 y = if 2 ≤ y then 0 else 1 := rfl
private lemma barH14_x1 {n y : ℕ} :
    barH14 n 1 y = if y + 1 = n then 0 else if 1 ≤ y then 1 else 2 := rfl
private lemma barH14_x2 {n y : ℕ} : barH14 n 2 y = if n ≤ y + 2 then 1 else 2 := rfl
private lemma barH14_ge3 {n x y : ℕ} (hx : 3 ≤ x) : barH14 n x y = 2 := by
  rw [barH14, ite_neg_val (by omega), ite_neg_val (by omega), ite_neg_val (by omega)]

private lemma barH14_step {n ux uy vx vy : ℕ} (_hn : 6 ≤ n) (huy : uy < n) (hvy : vy < n)
    (hstep : (ux = vx ∧ (uy + 1 = vy ∨ vy + 1 = uy)) ∨
      (uy = vy ∧ (ux + 1 = vx ∨ vx + 1 = ux))) :
    barH14 n vx vy ≤ barH14 n ux uy + if takSnakeBand n vx vy then 0 else 1 := by
  rcases (by omega : vx = 0 ∨ vx = 1 ∨ vx = 2 ∨ 3 ≤ vx) with rfl | rfl | rfl | hv3 <;>
  rcases (by omega : ux = 0 ∨ ux = 1 ∨ ux = 2 ∨ 3 ≤ ux) with rfl | rfl | rfl | hu3
  · rw [barH14_x0, barH14_x0, ite_prop_congr (takSnakeBand_of_mod0 rfl)]; split_ifs <;> omega
  · rw [barH14_x0, barH14_x1, ite_prop_congr (takSnakeBand_of_mod0 rfl)]; split_ifs <;> omega
  · omega
  · omega
  · rw [barH14_x1, barH14_x0, ite_prop_congr (takSnakeBand_of_mod15 (.inl rfl))]
    split_ifs <;> omega
  · rw [barH14_x1, barH14_x1, ite_prop_congr (takSnakeBand_of_mod15 (.inl rfl))]
    split_ifs <;> omega
  · rw [barH14_x1, barH14_x2, ite_prop_congr (takSnakeBand_of_mod15 (.inl rfl))]
    split_ifs <;> omega
  · omega
  · omega
  · rw [barH14_x2, barH14_x1, ite_prop_congr (takSnakeBand_of_mod24 (.inl rfl))]
    split_ifs <;> omega
  · rw [barH14_x2, barH14_x2, ite_prop_congr (takSnakeBand_of_mod24 (.inl rfl))]
    split_ifs <;> omega
  · rw [barH14_x2, barH14_ge3 hu3, ite_prop_congr (takSnakeBand_of_mod24 (.inl rfl))]
    split_ifs <;> omega
  · omega
  · omega
  · have hv3_eq : vx = 3 := by omega
    subst hv3_eq
    rw [barH14_ge3 (le_refl 3), barH14_x2, ite_prop_congr (takSnakeBand_of_mod3 rfl)]
    split_ifs <;> omega
  · rw [barH14_ge3 hv3, barH14_ge3 hu3]; exact Nat.le_add_right 2 _

private def barH5 (n x y : ℕ) : ℕ :=
  if x ≤ 1 then if y + 2 < n then 0 else 1
  else if x = 2 then if y = 0 then 0 else if y + 2 ≤ n then 1 else 2
  else if x = 3 then if y ≤ 1 then 1 else 2
  else 2

private lemma barH5_le1 {n x y : ℕ} (hx : x ≤ 1) :
    barH5 n x y = if y + 2 < n then 0 else 1 := by rw [barH5, ite_pos_val hx]
private lemma barH5_x2 {n y : ℕ} :
    barH5 n 2 y = if y = 0 then 0 else if y + 2 ≤ n then 1 else 2 := by
  rw [barH5, ite_neg_val (by omega), ite_pos_val rfl]
private lemma barH5_x3 {n y : ℕ} : barH5 n 3 y = if y ≤ 1 then 1 else 2 := by
  rw [barH5, ite_neg_val (by omega), ite_neg_val (by omega), ite_pos_val rfl]
private lemma barH5_ge4 {n x y : ℕ} (hx : 4 ≤ x) : barH5 n x y = 2 := by
  rw [barH5, ite_neg_val (by omega), ite_neg_val (by omega), ite_neg_val (by omega)]

private lemma takSnakePred_mod5_le1 {n x y : ℕ} (hr : n % 6 = 5) (hx : x ≤ 1) :
    takSnakePred n x y ↔ y + 2 < n := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
  · exact takSnakePred_mod5_zero hr
  · exact (takSnakePred_mod5_pos hr one_ne_zero).trans (takSnakeBand_of_mod3 rfl)

private lemma barH5_step {n ux uy vx vy : ℕ} (hr : n % 6 = 5) (huy : uy < n) (hvy : vy < n)
    (hstep : (ux = vx ∧ (uy + 1 = vy ∨ vy + 1 = uy)) ∨
      (uy = vy ∧ (ux + 1 = vx ∨ vx + 1 = ux))) :
    barH5 n vx vy ≤ barH5 n ux uy + if takSnakePred n vx vy then 0 else 1 := by
  rcases (by omega : vx ≤ 1 ∨ vx = 2 ∨ vx = 3 ∨ 4 ≤ vx) with hv1 | rfl | rfl | hv4 <;>
  rcases (by omega : ux ≤ 1 ∨ ux = 2 ∨ ux = 3 ∨ 4 ≤ ux) with hu1 | rfl | rfl | hu4
  · rw [barH5_le1 hv1, barH5_le1 hu1, ite_prop_congr (takSnakePred_mod5_le1 hr hv1)]
    split_ifs <;> omega
  · rw [barH5_le1 hv1, barH5_x2, ite_prop_congr (takSnakePred_mod5_le1 hr hv1)]
    split_ifs <;> omega
  · omega
  · omega
  · rw [barH5_x2, barH5_le1 hu1, ite_prop_congr (takSnakePred_mod5_pos hr (by omega)),
      ite_prop_congr (takSnakeBand_of_mod24 (.inr rfl))]; split_ifs <;> omega
  · rw [barH5_x2, barH5_x2, ite_prop_congr (takSnakePred_mod5_pos hr (by omega)),
      ite_prop_congr (takSnakeBand_of_mod24 (.inr rfl))]; split_ifs <;> omega
  · rw [barH5_x2, barH5_x3, ite_prop_congr (takSnakePred_mod5_pos hr (by omega)),
      ite_prop_congr (takSnakeBand_of_mod24 (.inr rfl))]; split_ifs <;> omega
  · omega
  · omega
  · rw [barH5_x3, barH5_x2, ite_prop_congr (takSnakePred_mod5_pos hr (by omega)),
      ite_prop_congr (takSnakeBand_of_mod15 (.inr rfl))]; split_ifs <;> omega
  · rw [barH5_x3, barH5_x3, ite_prop_congr (takSnakePred_mod5_pos hr (by omega)),
      ite_prop_congr (takSnakeBand_of_mod15 (.inr rfl))]; split_ifs <;> omega
  · rw [barH5_x3, barH5_ge4 hu4, ite_prop_congr (takSnakePred_mod5_pos hr (by omega)),
      ite_prop_congr (takSnakeBand_of_mod15 (.inr rfl))]; split_ifs <;> omega
  · omega
  · omega
  · have hv4_eq : vx = 4 := by omega
    subst hv4_eq
    rw [barH5_ge4 (le_refl 4), barH5_x3, ite_prop_congr (takSnakePred_mod5_pos hr (by omega)),
      ite_prop_congr (takSnakeBand_of_mod0 rfl)]; split_ifs <;> omega
  · rw [barH5_ge4 hv4, barH5_ge4 hu4]; exact Nat.le_add_right 2 _

private def barH3 (n x y : ℕ) : ℕ :=
  if x + 1 = n then 2
  else if x + 2 = n then if y + 1 = n then 2 else 1
  else if x + 3 = n ∧ n ≤ y + 2 then 1
  else 0

private lemma barH3_le4 {n x y : ℕ} (hx : x + 4 ≤ n) : barH3 n x y = 0 := by
  rw [barH3, ite_neg_val (by omega), ite_neg_val (by omega), ite_neg_val (by omega)]
private lemma barH3_m3 {n x y : ℕ} (hx : x + 3 = n) :
    barH3 n x y = if n ≤ y + 2 then 1 else 0 := by
  rw [barH3, ite_neg_val (by omega), ite_neg_val (by omega)]; split_ifs <;> omega
private lemma barH3_m2 {n x y : ℕ} (hx : x + 2 = n) :
    barH3 n x y = if y + 1 = n then 2 else 1 := by
  rw [barH3, ite_neg_val (by omega), ite_pos_val hx]
private lemma barH3_m1 {n x y : ℕ} (hx : x + 1 = n) : barH3 n x y = 2 := by
  rw [barH3, ite_pos_val hx]

private lemma barH3_step {n ux uy vx vy : ℕ} (_hn : 6 ≤ n) (hr : n % 6 = 3)
    (_hux : ux < n) (_huy : uy < n) (hvx : vx < n) (hvy : vy < n)
    (hstep : (ux = vx ∧ (uy + 1 = vy ∨ vy + 1 = uy)) ∨
      (uy = vy ∧ (ux + 1 = vx ∨ vx + 1 = ux))) :
    barH3 n vx vy ≤ barH3 n ux uy + if takSnakePred n vx vy then 0 else 1 := by
  rcases (by omega : vx + 4 ≤ n ∨ vx + 3 = n ∨ vx + 2 = n ∨ vx + 1 = n) with
    hv4 | hv3 | hv2 | hv1
  · rw [barH3_le4 hv4]; exact Nat.zero_le _
  · rw [barH3_m3 hv3]
    by_cases hvy0 : vy = 0
    · subst hvy0; rw [ite_neg_val (by omega)]; exact Nat.zero_le _
    · have hm3 : (vx + 3) % 6 = 3 := by omega
      rw [ite_prop_congr (takSnakePred_mod3_mid hr hvy0 (by omega)),
        ite_prop_congr (takSnakeBand_of_mod3 hm3)]
      rcases (by omega : ux + 4 ≤ n ∨ ux + 3 = n ∨ ux + 2 = n) with hu4 | hu3 | hu2
      · rw [barH3_le4 hu4]; split_ifs <;> omega
      · rw [barH3_m3 hu3]; split_ifs <;> omega
      · rw [barH3_m2 hu2]; split_ifs <;> omega
  · rw [barH3_m2 hv2]
    by_cases hvy0 : vy = 0
    · subst hvy0; rw [ite_prop_congr (takSnakePred_mod3_y0 hr), ite_neg_val (by omega),
        ite_neg_val (by omega)]; exact le_add_of_le_right (le_refl 1)
    · rw [ite_prop_congr (takSnakePred_mod3_hi hr hvy0 (by omega))]
      rcases (by omega : ux + 3 = n ∨ ux + 2 = n ∨ ux + 1 = n) with hu3 | hu2 | hu1
      · rw [barH3_m3 hu3]; split_ifs <;> omega
      · rw [barH3_m2 hu2]; split_ifs <;> omega
      · rw [barH3_m1 hu1]; split_ifs <;> omega
  · rw [barH3_m1 hv1]
    by_cases hvy0 : vy = 0
    · subst hvy0; rw [ite_prop_congr (takSnakePred_mod3_y0 hr), ite_neg_val (by omega)]
      rcases (by omega : ux + 2 = n ∨ ux + 1 = n) with hu2 | hu1
      · rw [barH3_m2 hu2]; split_ifs <;> omega
      · rw [barH3_m1 hu1]; omega
    · rw [ite_prop_congr (takSnakePred_mod3_hi hr hvy0 (by omega))]
      rcases (by omega : ux + 2 = n ∨ ux + 1 = n) with hu2 | hu1
      · rw [barH3_m2 hu2]; split_ifs <;> omega
      · rw [barH3_m1 hu1]; omega

private def barH0 (n x y : ℕ) : ℕ :=
  if x + 1 = n then 2
  else if x + 2 = n then if y + 2 = n then 2 else 1
  else if x + 3 = n ∧ n ≤ y + 3 ∧ y + 1 < n then 1
  else 0

private lemma barH0_le4 {n x y : ℕ} (hx : x + 4 ≤ n) : barH0 n x y = 0 := by
  rw [barH0, ite_neg_val (by omega), ite_neg_val (by omega), ite_neg_val (by omega)]
private lemma barH0_m3 {n x y : ℕ} (hx : x + 3 = n) :
    barH0 n x y = if n ≤ y + 3 ∧ y + 1 < n then 1 else 0 := by
  rw [barH0, ite_neg_val (by omega), ite_neg_val (by omega)]; split_ifs <;> omega
private lemma barH0_m2 {n x y : ℕ} (hx : x + 2 = n) :
    barH0 n x y = if y + 2 = n then 2 else 1 := by
  rw [barH0, ite_neg_val (by omega), ite_pos_val hx]
private lemma barH0_m1 {n x y : ℕ} (hx : x + 1 = n) : barH0 n x y = 2 := by
  rw [barH0, ite_pos_val hx]

private lemma barH0_step {n ux uy vx vy : ℕ} (_hn : 6 ≤ n) (hr : n % 6 = 0)
    (_hux : ux < n) (_huy : uy < n) (hvx : vx < n) (hvy : vy < n)
    (hstep : (ux = vx ∧ (uy + 1 = vy ∨ vy + 1 = uy)) ∨
      (uy = vy ∧ (ux + 1 = vx ∨ vx + 1 = ux))) :
    barH0 n vx vy ≤ barH0 n ux uy + if takSnakePred n vx vy then 0 else 1 := by
  rcases (by omega : vx + 4 ≤ n ∨ vx + 3 = n ∨ vx + 2 = n ∨ vx + 1 = n) with
    hv4 | hv3 | hv2 | hv1
  · rw [barH0_le4 hv4]; exact Nat.zero_le _
  · rw [barH0_m3 hv3]
    by_cases hvy_e : vy = 0 ∨ vy + 1 = n
    · rw [ite_neg_val (by omega)]; exact Nat.zero_le _
    · have hm3 : vx % 6 = 3 := by omega
      rw [ite_prop_congr (takSnakePred_mod0_mid hr (by omega) (by omega) (by omega)),
        ite_prop_congr (takSnakeBand_of_mod3 hm3)]
      rcases (by omega : ux + 4 ≤ n ∨ ux + 3 = n ∨ ux + 2 = n) with hu4 | hu3 | hu2
      · rw [barH0_le4 hu4]; split_ifs <;> omega
      · rw [barH0_m3 hu3]; split_ifs <;> omega
      · rw [barH0_m2 hu2]; split_ifs <;> omega
  · rw [barH0_m2 hv2]
    by_cases hvy_e : vy = 0 ∨ vy + 1 = n
    · rw [ite_prop_congr (takSnakePred_mod0_edge hr hvy_e), ite_neg_val (by omega),
        ite_neg_val (by omega)]; exact le_add_of_le_right (le_refl 1)
    · rw [ite_prop_congr (takSnakePred_mod0_hi hr (by omega) (by omega) (by omega))]
      rcases (by omega : ux + 3 = n ∨ ux + 2 = n ∨ ux + 1 = n) with hu3 | hu2 | hu1
      · rw [barH0_m3 hu3]; split_ifs <;> omega
      · rw [barH0_m2 hu2]; split_ifs <;> omega
      · rw [barH0_m1 hu1]; split_ifs <;> omega
  · rw [barH0_m1 hv1]
    by_cases hvy_e : vy = 0 ∨ vy + 1 = n
    · rw [ite_prop_congr (takSnakePred_mod0_edge hr hvy_e), ite_neg_val (by omega)]
      rcases (by omega : ux + 2 = n ∨ ux + 1 = n) with hu2 | hu1
      · rw [barH0_m2 hu2]; split_ifs <;> omega
      · rw [barH0_m1 hu1]; omega
    · rw [ite_prop_congr (takSnakePred_mod0_hi hr (by omega) (by omega) (by omega))]
      rcases (by omega : ux + 2 = n ∨ ux + 1 = n) with hu2 | hu1
      · rw [barH0_m2 hu2]; split_ifs <;> omega
      · rw [barH0_m1 hu1]; omega

private lemma adj_coords {n : ℕ} {u v : Fin n × Fin n} (hadj : (rectGridGraph n n).Adj u v) :
    (u.1.val = v.1.val ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
      (u.2.val = v.2.val ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) := by
  rw [rectGridGraph_adj_iff, Fin.ext_iff, Fin.ext_iff] at hadj; exact hadj

/-- Adding any single cell `p` to `takSnake n` (`6 ≤ n`) never creates a horizontal Tak win. -/
theorem not_isTakHorizWin_insert_takSnake {n : ℕ} (hn : 6 ≤ n) (p : Fin n × Fin n) :
    ¬ IsTakHorizWin n (insert p (takSnake n)) := by
  rcases (by omega :
      n % 6 = 1 ∨ n % 6 = 4 ∨ n % 6 = 5 ∨ n % 6 = 3 ∨ n % 6 = 2 ∨ n % 6 = 0) with
    hr | hr | hr | hr | hr | hr
  · exact not_isTakHorizWin_insert_of_barrier (fun z ↦ barH14 n z.1.val z.2.val)
      (fun u hu ↦ by
        rw [ite_mem_takSnake, hu, barH14_x0, ite_prop_congr (takSnakePred_mod1 hr),
          ite_prop_congr (takSnakeBand_of_mod0 rfl)]
        have := u.2.isLt; split_ifs <;> omega)
      (fun u v hadj ↦ by
        rw [ite_mem_takSnake, ite_prop_congr (takSnakePred_mod1 hr)]
        exact barH14_step hn u.2.isLt v.2.isLt (adj_coords hadj))
      (fun v hv ↦ by rw [hv, barH14_ge3 (by omega)]) p
  · exact not_isTakHorizWin_insert_of_barrier (fun z ↦ barH14 n z.1.val z.2.val)
      (fun u hu ↦ by
        rw [ite_mem_takSnake, hu, barH14_x0, ite_prop_congr (takSnakePred_mod4 hr),
          ite_prop_congr (takSnakeBand_of_mod0 rfl)]
        have := u.2.isLt; split_ifs <;> omega)
      (fun u v hadj ↦ by
        rw [ite_mem_takSnake, ite_prop_congr (takSnakePred_mod4 hr)]
        exact barH14_step hn u.2.isLt v.2.isLt (adj_coords hadj))
      (fun v hv ↦ by rw [hv, barH14_ge3 (by omega)]) p
  · exact not_isTakHorizWin_insert_of_barrier (fun z ↦ barH5 n z.1.val z.2.val)
      (fun u hu ↦ by
        rw [ite_mem_takSnake, hu, barH5_le1 (Nat.zero_le 1),
          ite_prop_congr (takSnakePred_mod5_zero hr)])
      (fun u v hadj ↦ by
        rw [ite_mem_takSnake]
        exact barH5_step hr u.2.isLt v.2.isLt (adj_coords hadj))
      (fun v hv ↦ by rw [hv, barH5_ge4 (by omega)]) p
  · exact not_isTakHorizWin_insert_of_barrier (fun z ↦ barH3 n z.1.val z.2.val)
      (fun u hu ↦ by rw [hu, barH3_le4 (by omega)]; exact Nat.zero_le _)
      (fun u v hadj ↦ by
        rw [ite_mem_takSnake]
        exact barH3_step hn hr u.1.isLt u.2.isLt v.1.isLt v.2.isLt (adj_coords hadj))
      (fun v hv ↦ by rw [hv, barH3_m1 (by omega)]) p
  · exact not_isTakHorizWin_insert_takSnake_of_mod_eq_two hn hr p
  · exact not_isTakHorizWin_insert_of_barrier (fun z ↦ barH0 n z.1.val z.2.val)
      (fun u hu ↦ by rw [hu, barH0_le4 (by omega)]; exact Nat.zero_le _)
      (fun u v hadj ↦ by
        rw [ite_mem_takSnake]
        exact barH0_step hn hr u.1.isLt u.2.isLt v.1.isLt v.2.isLt (adj_coords hadj))
      (fun v hv ↦ by rw [hv, barH0_m1 (by omega)]) p

/-- Adding any single cell `p` to `takSnake n` (`6 ≤ n`) never wins **Impartial Tak**. -/
theorem not_isTakWin_insert_takSnake {n : ℕ} (hn : 6 ≤ n) (p : Fin n × Fin n) :
    ¬ IsTakWin n (insert p (takSnake n)) := by
  rw [isTakWin_iff, not_or]
  exact ⟨not_isTakHorizWin_insert_takSnake hn p, not_isTakVertWin_insert_takSnake hn p⟩

/-- For every `6 ≤ n`, `takSnake n` is not a winning configuration of **Impartial Tak**. -/
theorem not_isTakWin_takSnake {n : ℕ} (hn : 6 ≤ n) : ¬ IsTakWin n (takSnake n) := fun h ↦
  not_isTakWin_insert_takSnake hn (⟨0, by omega⟩, ⟨0, by omega⟩) (h.mono (Finset.subset_insert _ _))

end SnakeHorizBarrier

end Papers.arxiv_2408_01837
