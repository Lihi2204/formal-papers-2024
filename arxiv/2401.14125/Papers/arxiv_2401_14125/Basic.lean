module

/- Source paper attribution (adapted work):
   Adapted from: Hongnan Chen, Fenglin Huang, Sihui Zhang, "On the length of an
   arithmetic progression of the form 3^x+2^y", arXiv:2401.14125 (2024-01-25),
   https://arxiv.org/abs/2401.14125. Copyright (c) 2024 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.IntervalCases

/-!
# Arithmetic Progressions of the Form `3^x + 2^y`

Foundational definitions, arithmetic-progression normalizations, concrete witnesses, base-`3` and
base-`2` integer-logarithm bounds, and dominance predicates for arithmetic progressions of integers
of the form `3 ^ x + 2 ^ y` (`x, y : ℕ`).

## Main declarations

* `Papers.arxiv_2401_14125.IsThreePowAddTwoPow`, `Papers.arxiv_2401_14125.isThreePowAddTwoPow_def`,
  `Papers.arxiv_2401_14125.isThreePowAddTwoPow_iff`,
  `Papers.arxiv_2401_14125.isThreePowAddTwoPow_three_pow_add_two_pow`,
  `Papers.arxiv_2401_14125.two_le_of_isThreePowAddTwoPow`,
  `Papers.arxiv_2401_14125.odd_three_pow_add_two_pow_iff`,
  `Papers.arxiv_2401_14125.three_le_of_isThreePowAddTwoPow_of_odd`: predicate
  for natural numbers of the form `3 ^ x + 2 ^ y` and basic lower/parity bounds.
* `Papers.arxiv_2401_14125.ExistsThreePowAddTwoPowAP`,
  `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_def`,
  `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_iff`,
  `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_mono`,
  `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_of_int_ap`,
  `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_iff_descending`,
  `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_iff_sub`,
  `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_seven_iff`:
  length-`L` arithmetic progressions of the form `3 ^ x + 2 ^ y`, including reduction from
  arbitrary nonzero-step progressions in `ℤ` and descending indexing from `a₁ = a + (L - 1) * d`.
* `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_six`: explicit length-6 progression
  `3, 5, 7, 9, 11, 13`.
* `Papers.arxiv_2401_14125.three_pow_log_le_of_two_le`,
  `Papers.arxiv_2401_14125.lt_three_pow_succ_log_of_two_le`,
  `Papers.arxiv_2401_14125.two_pow_log_le_of_two_le`,
  `Papers.arxiv_2401_14125.lt_two_pow_succ_log_of_two_le`,
  `Papers.arxiv_2401_14125.nineteen_thousand_le_of_nine_le_log_three`,
  `Papers.arxiv_2401_14125.fourteen_le_log_two_of_nine_le_log_three`,
  `Papers.arxiv_2401_14125.le_log_three_of_three_pow_add_two_pow_le`,
  `Papers.arxiv_2401_14125.le_log_two_of_three_pow_add_two_pow_le`:
  integer-logarithm bounds for `m = Nat.log 3 a₁` and `n = Nat.log 2 a₁`.
* `Papers.arxiv_2401_14125.IsThreeDominated`, `Papers.arxiv_2401_14125.IsTwoDominated`,
  `Papers.arxiv_2401_14125.IsThreeWeakDominated`, `Papers.arxiv_2401_14125.IsTwoWeakDominated`
  (together with `_def`, `_iff`, and `.isThreePowAddTwoPow` lemmas):
  dominance and weak-dominance classifications relative to `m` and `n`.

## Source correspondence

* `On-the-length-of-an-arithmetic-progression.tex`
  (`arXiv:2401.14125`):
  * Section 1, Theorem 1.2: `Papers.arxiv_2401_14125.IsThreePowAddTwoPow`,
    `Papers.arxiv_2401_14125.ExistsThreePowAddTwoPowAP`,
    `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_of_int_ap`.
  * Section 2: `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_six` (`3, 5, 7, 9, 11, 13`),
    `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_iff_descending`,
    `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_seven_iff`,
    `Papers.arxiv_2401_14125.three_pow_log_le_of_two_le`,
    `Papers.arxiv_2401_14125.lt_three_pow_succ_log_of_two_le`,
    `Papers.arxiv_2401_14125.two_pow_log_le_of_two_le`,
    `Papers.arxiv_2401_14125.lt_two_pow_succ_log_of_two_le`,
    `Papers.arxiv_2401_14125.nineteen_thousand_le_of_nine_le_log_three`,
    `Papers.arxiv_2401_14125.fourteen_le_log_two_of_nine_le_log_three`,
    `Papers.arxiv_2401_14125.le_log_three_of_three_pow_add_two_pow_le`,
    `Papers.arxiv_2401_14125.le_log_two_of_three_pow_add_two_pow_le`.
  * Section 2.3: `Papers.arxiv_2401_14125.IsThreeDominated`,
    `Papers.arxiv_2401_14125.IsTwoDominated`, `Papers.arxiv_2401_14125.IsThreeWeakDominated`,
    `Papers.arxiv_2401_14125.IsTwoWeakDominated`.
-/

public section

namespace Papers.arxiv_2401_14125

/-! ### Numbers of the form `3 ^ x + 2 ^ y` -/

/-- A natural number `k` has the form `3 ^ x + 2 ^ y` for nonnegative integers `x` and `y`. -/
def IsThreePowAddTwoPow (k : ℕ) : Prop :=
  ∃ x y : ℕ, k = 3 ^ x + 2 ^ y

/-- Definitional characterization of `Nat.IsThreePowAddTwoPow`. -/
theorem isThreePowAddTwoPow_def (k : ℕ) :
    IsThreePowAddTwoPow k ↔ ∃ x y : ℕ, k = 3 ^ x + 2 ^ y :=
  Iff.rfl

/-- Simp characterization of `Nat.IsThreePowAddTwoPow`. -/
@[simp, grind =]
theorem isThreePowAddTwoPow_iff {k : ℕ} :
    IsThreePowAddTwoPow k ↔ ∃ x y : ℕ, k = 3 ^ x + 2 ^ y :=
  Iff.rfl

/-- Any sum `3 ^ x + 2 ^ y` satisfies `Nat.IsThreePowAddTwoPow`. -/
theorem isThreePowAddTwoPow_three_pow_add_two_pow (x y : ℕ) :
    IsThreePowAddTwoPow (3 ^ x + 2 ^ y) :=
  ⟨x, y, rfl⟩

/-- Every natural number of the form `3 ^ x + 2 ^ y` is at least `2`. -/
theorem two_le_of_isThreePowAddTwoPow {k : ℕ} (hk : IsThreePowAddTwoPow k) : 2 ≤ k := by
  rcases hk with ⟨x, y, rfl⟩
  have hx : 1 ≤ 3 ^ x := Nat.one_le_pow _ _ (by decide)
  have hy : 1 ≤ 2 ^ y := Nat.one_le_pow _ _ (by decide)
  omega

/-- A sum `3 ^ x + 2 ^ y` is odd if and only if `0 < y`. -/
theorem odd_three_pow_add_two_pow_iff {x y : ℕ} : Odd (3 ^ x + 2 ^ y) ↔ 0 < y := by
  have h3odd : Odd (3 ^ x) := (by decide : Odd (3 : ℕ)).pow
  constructor
  · intro hodd
    by_contra hy0
    have hy : y = 0 := Nat.eq_zero_of_not_pos hy0
    subst hy
    have heven : Even (3 ^ x + 2 ^ 0) := by
      simpa using h3odd.add_odd (by decide : Odd (1 : ℕ))
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  · intro hy
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hy)
    have h2even : Even (2 ^ (k + 1)) := by
      rw [pow_succ']
      exact even_two_mul (2 ^ k)
    simpa [Nat.add_comm] using h3odd.add_even h2even

/-- Every odd natural number of the form `3 ^ x + 2 ^ y` is at least `3`. -/
theorem three_le_of_isThreePowAddTwoPow_of_odd {k : ℕ} (hk : IsThreePowAddTwoPow k)
    (hodd : Odd k) : 3 ≤ k := by
  rcases hk with ⟨x, y, rfl⟩
  have hy : 0 < y := odd_three_pow_add_two_pow_iff.mp hodd
  have hx : 1 ≤ 3 ^ x := Nat.one_le_pow _ _ (by decide)
  have h2y : 2 ≤ 2 ^ y := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hy
  omega

/-! ### Arithmetic progressions in `3 ^ x + 2 ^ y` -/

/-- Existence of a strictly increasing natural-number arithmetic progression of length `L` whose
terms all have the form `3 ^ x + 2 ^ y`. -/
def ExistsThreePowAddTwoPowAP (L : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < L → IsThreePowAddTwoPow (a + i * d)

/-- Definitional characterization of `Nat.ExistsThreePowAddTwoPowAP`. -/
theorem existsThreePowAddTwoPowAP_def (L : ℕ) :
    ExistsThreePowAddTwoPowAP L ↔
      ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < L → IsThreePowAddTwoPow (a + i * d) :=
  Iff.rfl

/-- Simp characterization of `Nat.ExistsThreePowAddTwoPowAP`. -/
@[simp, grind =]
theorem existsThreePowAddTwoPowAP_iff {L : ℕ} :
    ExistsThreePowAddTwoPowAP L ↔
      ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < L → IsThreePowAddTwoPow (a + i * d) :=
  Iff.rfl

/-- Downward monotonicity of `Nat.ExistsThreePowAddTwoPowAP` in the progression length. -/
theorem existsThreePowAddTwoPowAP_mono {L₁ L₂ : ℕ} (h : L₁ ≤ L₂)
    (hAP : ExistsThreePowAddTwoPowAP L₂) : ExistsThreePowAddTwoPowAP L₁ := by
  rcases hAP with ⟨a, d, hd, hmem⟩
  exact ⟨a, d, hd, fun i hi ↦ hmem i (lt_of_lt_of_le hi h)⟩

/-- Any non-constant integer arithmetic progression of length `L` whose terms all have the form
`3 ^ x + 2 ^ y` yields a witness for `Nat.ExistsThreePowAddTwoPowAP L`. -/
theorem existsThreePowAddTwoPowAP_of_int_ap {L : ℕ} {a d : ℤ} (hd : d ≠ 0)
    (h : ∀ i : Fin L, ∃ x y : ℕ, a + (i : ℤ) * d = 3 ^ x + 2 ^ y) :
    ExistsThreePowAddTwoPowAP L := by
  rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
  · cases L with
    | zero => exact ⟨0, 1, Nat.one_pos, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
    | succ n =>
      obtain ⟨x₀, y₀, hx₀⟩ := h ⟨n, Nat.lt_succ_self n⟩
      dsimp only at hx₀
      have h30 : (0 : ℤ) ≤ 3 ^ x₀ := pow_nonneg (by decide) x₀
      have h20 : (0 : ℤ) ≤ 2 ^ y₀ := pow_nonneg (by decide) y₀
      have ha₀ : 0 ≤ a + (n : ℤ) * d := by omega
      refine ⟨(a + (n : ℤ) * d).toNat, (-d).toNat, by omega, fun i hi ↦ ?_⟩
      obtain ⟨x, y, hxy⟩ := h ⟨n - i, by omega⟩
      dsimp only at hxy
      refine ⟨x, y, (Nat.cast_inj (R := ℤ)).mp ?_⟩
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp hi
      have hcast_n : ((n - i : ℕ) : ℤ) = (n : ℤ) - (i : ℤ) := Int.ofNat_sub hi_le
      have ha' : ((a + (n : ℤ) * d).toNat : ℤ) = a + (n : ℤ) * d := Int.toNat_of_nonneg ha₀
      have hd' : ((-d).toNat : ℤ) = -d := Int.toNat_of_nonneg (by omega)
      push_cast
      rw [ha', hd']
      have hcalc : a + (n : ℤ) * d + (i : ℤ) * -d = a + ((n - i : ℕ) : ℤ) * d := by
        rw [hcast_n, Int.sub_mul, Int.mul_neg, Int.add_assoc, sub_eq_add_neg]
      rw [hcalc]
      exact hxy
  · cases L with
    | zero => exact ⟨0, 1, Nat.one_pos, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
    | succ n =>
      obtain ⟨x₀, y₀, hx₀⟩ := h ⟨0, Nat.zero_lt_succ n⟩
      simp only [Nat.cast_zero, zero_mul, add_zero] at hx₀
      have h30 : (0 : ℤ) ≤ 3 ^ x₀ := pow_nonneg (by decide) x₀
      have h20 : (0 : ℤ) ≤ 2 ^ y₀ := pow_nonneg (by decide) y₀
      have ha₀ : 0 ≤ a := by omega
      refine ⟨a.toNat, d.toNat, by omega, fun i hi ↦ ?_⟩
      obtain ⟨x, y, hxy⟩ := h ⟨i, hi⟩
      dsimp only at hxy
      refine ⟨x, y, (Nat.cast_inj (R := ℤ)).mp ?_⟩
      have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha₀
      have hd' : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
      push_cast
      rw [ha', hd']
      exact hxy

/-- Characterization of `Nat.ExistsThreePowAddTwoPowAP L` with descending indices
`a + (L - 1 - i) * d` (`0 ≤ i < L`), corresponding to `a₁ = a + (L - 1) * d` down to `a`. -/
theorem existsThreePowAddTwoPowAP_iff_descending {L : ℕ} :
    ExistsThreePowAddTwoPowAP L ↔
      ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < L → IsThreePowAddTwoPow (a + (L - 1 - i) * d) := by
  constructor
  · rintro ⟨a, d, hd, hmem⟩
    exact ⟨a, d, hd, fun i hi ↦ hmem (L - 1 - i) (by omega)⟩
  · rintro ⟨a, d, hd, hmem⟩
    refine ⟨a, d, hd, fun i hi ↦ ?_⟩
    have hidx : L - 1 - (L - 1 - i) = i := by omega
    simpa [hidx] using hmem (L - 1 - i) (by omega)

/-- Characterization of `Nat.ExistsThreePowAddTwoPowAP L` parameterized from the largest term
`a₁ = a + (L - 1) * d` downward by subtraction `a₁ - i * d`. -/
theorem existsThreePowAddTwoPowAP_iff_sub {L : ℕ} :
    ExistsThreePowAddTwoPowAP L ↔
      ∃ a₁ d : ℕ, 0 < d ∧ (L - 1) * d ≤ a₁ ∧
        ∀ i : ℕ, i < L → IsThreePowAddTwoPow (a₁ - i * d) := by
  constructor
  · rintro ⟨a, d, hd, hmem⟩
    refine ⟨a + (L - 1) * d, d, hd, Nat.le_add_left _ _, fun i hi ↦ ?_⟩
    have heq : a + (L - 1) * d - i * d = a + (L - 1 - i) * d := by
      have hmul : i * d ≤ (L - 1) * d := Nat.mul_le_mul_right d (by omega)
      have hsub : (L - 1 - i) * d + i * d = (L - 1) * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    rw [heq]
    exact hmem (L - 1 - i) (by omega)
  · rintro ⟨a₁, d, hd, hle, hmem⟩
    refine ⟨a₁ - (L - 1) * d, d, hd, fun i hi ↦ ?_⟩
    have heq : a₁ - (L - 1) * d + i * d = a₁ - (L - 1 - i) * d := by
      have hmul : i * d ≤ (L - 1) * d := Nat.mul_le_mul_right d (by omega)
      have hsub : (L - 1 - i) * d + i * d = (L - 1) * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    rw [heq]
    exact hmem (L - 1 - i) (by omega)

/-- Explicit seven-term unpacking of `Nat.ExistsThreePowAddTwoPowAP 7` as
`a + 6 * d, a + 5 * d, a + 4 * d, a + 3 * d, a + 2 * d, a + d, a`. -/
theorem existsThreePowAddTwoPowAP_seven_iff :
    ExistsThreePowAddTwoPowAP 7 ↔
      ∃ a d : ℕ, 0 < d ∧
        IsThreePowAddTwoPow (a + 6 * d) ∧
        IsThreePowAddTwoPow (a + 5 * d) ∧
        IsThreePowAddTwoPow (a + 4 * d) ∧
        IsThreePowAddTwoPow (a + 3 * d) ∧
        IsThreePowAddTwoPow (a + 2 * d) ∧
        IsThreePowAddTwoPow (a + d) ∧
        IsThreePowAddTwoPow a := by
  constructor
  · rintro ⟨a, d, hd, hmem⟩
    refine ⟨a, d, hd, hmem 6 (by decide), hmem 5 (by decide), hmem 4 (by decide),
      hmem 3 (by decide), hmem 2 (by decide), ?_, ?_⟩
    · simpa only [one_mul] using hmem 1 (by decide)
    · simpa only [zero_mul, add_zero] using hmem 0 (by decide)
  · rintro ⟨a, d, hd, h6, h5, h4, h3, h2, h1, h0⟩
    refine ⟨a, d, hd, fun i hi ↦ ?_⟩
    interval_cases i
    · simpa only [zero_mul, add_zero] using h0
    · simpa only [one_mul] using h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6

/-- Explicit length-6 arithmetic progression `3, 5, 7, 9, 11, 13` of the form `3 ^ x + 2 ^ y`. -/
theorem existsThreePowAddTwoPowAP_six : ExistsThreePowAddTwoPowAP 6 := by
  refine ⟨3, 2, Nat.zero_lt_two, fun i hi ↦ ?_⟩
  interval_cases i
  · exact ⟨0, 1, by decide⟩
  · exact ⟨0, 2, by decide⟩
  · exact ⟨1, 2, by decide⟩
  · exact ⟨0, 3, by decide⟩
  · exact ⟨2, 1, by decide⟩
  · exact ⟨2, 2, by decide⟩

/-! ### `Nat.log` bounds for `a₁ = a + 6 * d` -/

/-- If `2 ≤ N`, then `3 ^ Nat.log 3 N ≤ N`. -/
theorem three_pow_log_le_of_two_le {N : ℕ} (hN : 2 ≤ N) : 3 ^ Nat.log 3 N ≤ N :=
  Nat.pow_log_le_self 3 (by omega)

/-- If `2 ≤ N`, then `N < 3 ^ (Nat.log 3 N + 1)`. -/
theorem lt_three_pow_succ_log_of_two_le {N : ℕ} (hN : 2 ≤ N) : N < 3 ^ (Nat.log 3 N + 1) :=
  (Nat.log_lt_iff_lt_pow (by decide : 1 < 3) (by omega : N ≠ 0)).mp (Nat.lt_succ_self _)

/-- If `2 ≤ N`, then `2 ^ Nat.log 2 N ≤ N`. -/
theorem two_pow_log_le_of_two_le {N : ℕ} (hN : 2 ≤ N) : 2 ^ Nat.log 2 N ≤ N :=
  Nat.pow_log_le_self 2 (by omega)

/-- If `2 ≤ N`, then `N < 2 ^ (Nat.log 2 N + 1)`. -/
theorem lt_two_pow_succ_log_of_two_le {N : ℕ} (hN : 2 ≤ N) : N < 2 ^ (Nat.log 2 N + 1) :=
  (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : N ≠ 0)).mp (Nat.lt_succ_self _)

/-- If `9 ≤ Nat.log 3 N`, then `19683 ≤ N` (since `3 ^ 9 = 19683`). -/
theorem nineteen_thousand_le_of_nine_le_log_three {N : ℕ} (hN : 9 ≤ Nat.log 3 N) : 19683 ≤ N := by
  have hne : N ≠ 0 := by
    intro h0
    subst h0
    simp at hN
  exact le_trans (by decide : 19683 ≤ 3 ^ 9) (Nat.pow_le_of_le_log hne hN)

/-- If `9 ≤ Nat.log 3 N`, then `14 ≤ Nat.log 2 N` (since `2 ^ 14 = 16384 ≤ 19683 ≤ N`). -/
theorem fourteen_le_log_two_of_nine_le_log_three {N : ℕ} (hN : 9 ≤ Nat.log 3 N) :
    14 ≤ Nat.log 2 N := by
  have h19683 : 19683 ≤ N := nineteen_thousand_le_of_nine_le_log_three hN
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) (le_trans (by decide : 2 ^ 14 ≤ 19683) h19683)

/-- If `3 ^ x + 2 ^ y ≤ N` and `1 ≤ N`, then `x ≤ Nat.log 3 N`. -/
theorem le_log_three_of_three_pow_add_two_pow_le {x y N : ℕ} (h : 3 ^ x + 2 ^ y ≤ N)
    (hN : 1 ≤ N) : x ≤ Nat.log 3 N :=
  (Nat.le_log_iff_pow_le (by decide : 1 < 3) (by omega : N ≠ 0)).mpr
    (le_trans (Nat.le_add_right _ _) h)

/-- If `3 ^ x + 2 ^ y ≤ N` and `1 ≤ N`, then `y ≤ Nat.log 2 N`. -/
theorem le_log_two_of_three_pow_add_two_pow_le {x y N : ℕ} (h : 3 ^ x + 2 ^ y ≤ N)
    (hN : 1 ≤ N) : y ≤ Nat.log 2 N :=
  (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : N ≠ 0)).mpr
    (le_trans (Nat.le_add_left _ _) h)

/-! ### Dominance predicates -/

/-- `k` is `3`-dominated relative to `m` if `k = 3 ^ m + 2 ^ y` for some `y : ℕ`. -/
def IsThreeDominated (m k : ℕ) : Prop :=
  ∃ y : ℕ, k = 3 ^ m + 2 ^ y

/-- Definitional characterization of `Nat.IsThreeDominated`. -/
theorem isThreeDominated_def (m k : ℕ) : IsThreeDominated m k ↔ ∃ y : ℕ, k = 3 ^ m + 2 ^ y :=
  Iff.rfl

/-- Simp characterization of `Nat.IsThreeDominated`. -/
@[simp, grind =]
theorem isThreeDominated_iff {m k : ℕ} : IsThreeDominated m k ↔ ∃ y : ℕ, k = 3 ^ m + 2 ^ y :=
  Iff.rfl

/-- Every `3`-dominated number has the form `3 ^ x + 2 ^ y`. -/
theorem IsThreeDominated.isThreePowAddTwoPow {m k : ℕ} (h : IsThreeDominated m k) :
    IsThreePowAddTwoPow k := by
  rcases h with ⟨y, rfl⟩
  exact ⟨m, y, rfl⟩

/-- `k` is `2`-dominated relative to `n` if `k = 3 ^ x + 2 ^ n` for some `x : ℕ`. -/
def IsTwoDominated (n k : ℕ) : Prop :=
  ∃ x : ℕ, k = 3 ^ x + 2 ^ n

/-- Definitional characterization of `Nat.IsTwoDominated`. -/
theorem isTwoDominated_def (n k : ℕ) : IsTwoDominated n k ↔ ∃ x : ℕ, k = 3 ^ x + 2 ^ n :=
  Iff.rfl

/-- Simp characterization of `Nat.IsTwoDominated`. -/
@[simp, grind =]
theorem isTwoDominated_iff {n k : ℕ} : IsTwoDominated n k ↔ ∃ x : ℕ, k = 3 ^ x + 2 ^ n :=
  Iff.rfl

/-- Every `2`-dominated number has the form `3 ^ x + 2 ^ y`. -/
theorem IsTwoDominated.isThreePowAddTwoPow {n k : ℕ} (h : IsTwoDominated n k) :
    IsThreePowAddTwoPow k := by
  rcases h with ⟨x, rfl⟩
  exact ⟨x, n, rfl⟩

/-- `k` is `3`-weak dominated relative to `m` if `k = 3 ^ (m - 1) + 2 ^ y` for some `y : ℕ`. -/
def IsThreeWeakDominated (m k : ℕ) : Prop :=
  ∃ y : ℕ, k = 3 ^ (m - 1) + 2 ^ y

/-- Definitional characterization of `Nat.IsThreeWeakDominated`. -/
theorem isThreeWeakDominated_def (m k : ℕ) :
    IsThreeWeakDominated m k ↔ ∃ y : ℕ, k = 3 ^ (m - 1) + 2 ^ y :=
  Iff.rfl

/-- Simp characterization of `Nat.IsThreeWeakDominated`. -/
@[simp, grind =]
theorem isThreeWeakDominated_iff {m k : ℕ} :
    IsThreeWeakDominated m k ↔ ∃ y : ℕ, k = 3 ^ (m - 1) + 2 ^ y :=
  Iff.rfl

/-- Every `3`-weak-dominated number has the form `3 ^ x + 2 ^ y`. -/
theorem IsThreeWeakDominated.isThreePowAddTwoPow {m k : ℕ} (h : IsThreeWeakDominated m k) :
    IsThreePowAddTwoPow k := by
  rcases h with ⟨y, rfl⟩
  exact ⟨m - 1, y, rfl⟩

/-- `k` is `2`-weak dominated relative to `n` if `k = 3 ^ x + 2 ^ (n - 1)` for some `x : ℕ`. -/
def IsTwoWeakDominated (n k : ℕ) : Prop :=
  ∃ x : ℕ, k = 3 ^ x + 2 ^ (n - 1)

/-- Definitional characterization of `Nat.IsTwoWeakDominated`. -/
theorem isTwoWeakDominated_def (n k : ℕ) :
    IsTwoWeakDominated n k ↔ ∃ x : ℕ, k = 3 ^ x + 2 ^ (n - 1) :=
  Iff.rfl

/-- Simp characterization of `Nat.IsTwoWeakDominated`. -/
@[simp, grind =]
theorem isTwoWeakDominated_iff {n k : ℕ} :
    IsTwoWeakDominated n k ↔ ∃ x : ℕ, k = 3 ^ x + 2 ^ (n - 1) :=
  Iff.rfl

/-- Every `2`-weak-dominated number has the form `3 ^ x + 2 ^ y`. -/
theorem IsTwoWeakDominated.isThreePowAddTwoPow {n k : ℕ} (h : IsTwoWeakDominated n k) :
    IsThreePowAddTwoPow k := by
  rcases h with ⟨x, rfl⟩
  exact ⟨x, n - 1, rfl⟩

/-! ### Non-vacuity and benchmark examples -/

-- Positive examples for `IsThreePowAddTwoPow` (including duplicate representations `5`, `259`,
-- and the corrected `9 = 3 ^ 0 + 2 ^ 3` vs `3 ^ 2 + 2 ^ 0 ≠ 9`).
example : IsThreePowAddTwoPow 5 := ⟨0, 2, by decide⟩
example : IsThreePowAddTwoPow 5 := ⟨1, 1, by decide⟩
example : IsThreePowAddTwoPow 259 := ⟨5, 4, by decide⟩
example : (3 ^ 2 + 2 ^ 0 : ℕ) ≠ 9 := by decide

-- Negative examples for `IsThreePowAddTwoPow`.
example : ¬ IsThreePowAddTwoPow 1 := fun h ↦ by
  have h2 := two_le_of_isThreePowAddTwoPow h
  omega

example : ¬ IsThreePowAddTwoPow 6 := by
  rintro ⟨x, y, hxy⟩
  have hnot : ¬ Odd (3 ^ x + 2 ^ y) := by
    rw [← hxy]
    decide
  have hy0 : y = 0 := by
    by_contra hne
    exact hnot (odd_three_pow_add_two_pow_iff.mpr (Nat.pos_of_ne_zero hne))
  subst hy0
  have hx : 3 ^ x = 5 := by omega
  have hx_lt : x < 2 := by
    by_contra hge
    have h9 : 3 ^ 2 ≤ 3 ^ x := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    have h9val : (3 ^ 2 : ℕ) = 9 := by decide
    omega
  interval_cases x <;> contradiction

-- Non-vacuity of `9 ≤ Nat.log 3 N`.
example : 9 ≤ Nat.log 3 (3 ^ 9) := by
  rw [Nat.log_pow (by decide : 1 < 3) 9]

-- Positive and negative benchmarks for dominance predicates.
example : IsThreeDominated 2 13 := ⟨2, by decide⟩
example : IsTwoDominated 3 11 := ⟨1, by decide⟩
example : IsThreeWeakDominated 3 13 := ⟨2, by decide⟩
example : IsTwoWeakDominated 3 13 := ⟨2, by decide⟩

example : ¬ IsThreeDominated 2 7 := by
  rintro ⟨y, hy⟩
  have h9 : 9 ≤ 3 ^ 2 := by decide
  have hy1 : 1 ≤ 2 ^ y := Nat.one_le_pow _ _ (by decide)
  omega

example : ¬ IsTwoDominated 3 13 := by
  rintro ⟨x, hx⟩
  have hx_lt : x < 2 := by
    by_contra hge
    have h9 : 3 ^ 2 ≤ 3 ^ x := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    have h9val : (3 ^ 2 : ℕ) = 9 := by decide
    omega
  interval_cases x <;> contradiction

-- Sanity checks for `@[simp, grind =]` APIs.
example (k : ℕ) : IsThreePowAddTwoPow k ↔ ∃ x y : ℕ, k = 3 ^ x + 2 ^ y := by simp
example (k : ℕ) (h : IsThreeDominated 2 k) : ∃ y : ℕ, k = 3 ^ 2 + 2 ^ y := by simpa using h
example (k : ℕ) (h : IsThreeDominated 2 k) : ∃ y : ℕ, k = 3 ^ 2 + 2 ^ y := by grind

end Papers.arxiv_2401_14125
