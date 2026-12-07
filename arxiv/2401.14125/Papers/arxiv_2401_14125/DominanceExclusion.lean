module

/- Source paper attribution (adapted work):
   Adapted from: Hongnan Chen, Fenglin Huang, Sihui Zhang, "On the length of an
   arithmetic progression of the form 3^x+2^y", arXiv:2401.14125v1 (2024-01-25),
   https://arxiv.org/abs/2401.14125v1. Copyright (c) 2024 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2401_14125.Basic

import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2401_14125.Divisibility
import Papers.arxiv_2401_14125.Iannucci
import Papers.arxiv_2401_14125.TermTypes

/-!
# Dominance Exclusions for the Leading Four Terms

Dominance exclusion results for the largest four terms `a + 6 * d`, `a + 5 * d`, `a + 4 * d`, and
`a + 3 * d` of a strictly increasing arithmetic progression of integers of the form `3 ^ x + 2 ^ y`,
relative to `m = Nat.log 3 (a + 6 * d)` and `n = Nat.log 2 (a + 6 * d)`.

## Main declarations

* `prop2_4_no_three_threeDominated`, `prop2_4_of_ap7`:
  among the largest four terms `a + 3 * d`, `a + 4 * d`, `a + 5 * d`, `a + 6 * d`, no three are
  `3`-dominated when `0 < d`, `6 ≤ Nat.log 3 (a + 6 * d)`, and `a + 2 * d` has the form
  `3 ^ x + 2 ^ y`.
* `Papers.arxiv_2401_14125.prop2_5_no_three_twoDominated`, `Papers.arxiv_2401_14125.prop2_5_of_ap7`:
  among the largest four terms, no three are `2`-dominated whenever `0 < d`.
* `Papers.arxiv_2401_14125.prop2_6_of_ap7`, `Papers.arxiv_2401_14125.not_all_dominated_of_ap7`:
  when `9 ≤ Nat.log 3 (a + 6 * d)`, the largest four terms cannot consist of two `2`-dominated and
  two `3`-dominated terms, and hence cannot all be `3`-dominated or `2`-dominated.
* `Papers.arxiv_2401_14125.prop2_7_of_ap7`,
  `Papers.arxiv_2401_14125.leading_three_dominated_of_ap7`,
  `Papers.arxiv_2401_14125.prop2_7_fourth_weak_dominated_of_ap7`: when `6 ≤ Nat.log 3 (a + 6 * d)`,
  the third largest term `a + 4 * d` cannot equal `3 ^ (m - 1) + 2 ^ (n - 1)`, so all three leading
  terms `a + 4 * d`, `a + 5 * d`, `a + 6 * d` are `3`-dominated or `2`-dominated; consequently,
  when `9 ≤ Nat.log 3 (a + 6 * d)`, the fourth largest term `a + 3 * d` is neither `3`-dominated nor
  `2`-dominated, and must be `3`-weak dominated or `2`-weak dominated.

## Source correspondence

* `On-the-length-of-an-arithmetic-progression.tex`
  (`arXiv:2401.14125v1`), Section 2.3:
  * Proposition 2.8: `Papers.arxiv_2401_14125.prop2_4_no_three_threeDominated`,
    `Papers.arxiv_2401_14125.prop2_4_of_ap7`.
  * Proposition 2.9: `Papers.arxiv_2401_14125.prop2_5_no_three_twoDominated`,
    `Papers.arxiv_2401_14125.prop2_5_of_ap7`.
  * Proposition 2.10: `Papers.arxiv_2401_14125.prop2_6_of_ap7`,
    `Papers.arxiv_2401_14125.not_all_dominated_of_ap7`.
  * Proposition 2.11: `Papers.arxiv_2401_14125.prop2_7_of_ap7`,
    `Papers.arxiv_2401_14125.leading_three_dominated_of_ap7`,
    `Papers.arxiv_2401_14125.prop2_7_fourth_weak_dominated_of_ap7`.
-/

public section

namespace Papers.arxiv_2401_14125

/-! ### Private helper lemmas -/

private lemma two_pow_mod_nine (k : ℕ) :
    2 ^ k % 9 =
      match k % 6 with
      | 0 => 1
      | 1 => 2
      | 2 => 4
      | 3 => 8
      | 4 => 7
      | _ => 5 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    have h6 : (k + 1) % 6 = (k % 6 + 1) % 6 := Nat.add_mod k 1 6
    have hk : k % 6 < 6 := Nat.mod_lt k (by decide : 0 < 6)
    interval_cases hkm : k % 6 <;> simp [h6]

private lemma six_dvd_of_nine_dvd_two_pow_sub_one {k : ℕ} (h : 9 ∣ 2 ^ k - 1) : 6 ∣ k := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hmod0 : (2 ^ k - 1) % 9 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  have hmod1 : 2 ^ k % 9 = 1 := by omega
  rw [two_pow_mod_nine] at hmod1
  have hk : k % 6 < 6 := Nat.mod_lt k (by decide : 0 < 6)
  interval_cases hkm : k % 6
  · exact Nat.dvd_of_mod_eq_zero hkm
  · simp at hmod1
  · simp at hmod1
  · simp at hmod1
  · simp at hmod1
  · simp at hmod1

private lemma three_pow_mod_eight (k : ℕ) :
    3 ^ k % 8 = if k % 2 = 0 then 1 else 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk, Nat.add_mod]

private lemma seven_dvd_two_pow_six_mul (k : ℕ) : 7 ∣ 2 ^ (6 * k) - 1 := by
  have hmod : 2 ^ (6 * k) % 7 = 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      have hmul : 6 * (k + 1) = 6 * k + 6 := by omega
      rw [hmul, pow_add, Nat.mul_mod, ih]
      decide
  have h1 : 1 ≤ 2 ^ (6 * k) := Nat.one_le_two_pow
  exact Nat.dvd_of_mod_eq_zero (by omega)

private lemma not_three_dvd_two_pow (k : ℕ) : ¬ 3 ∣ 2 ^ k := by
  have hmod : 2 ^ k % 3 ≠ 0 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ', Nat.mul_mod]
      omega
  intro hdvd
  exact hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd)

private lemma not_seven_dvd_five_mul_three_pow (k : ℕ) : ¬ 7 ∣ 5 * 3 ^ k := by
  have hmod : (5 * 3 ^ k) % 7 ≠ 0 := by
    induction k with
    | zero => decide
    | succ k ih =>
      have hmul : 5 * 3 ^ (k + 1) = 3 * (5 * 3 ^ k) := by
        rw [pow_succ', Nat.mul_left_comm]
      rw [hmul, Nat.mul_mod]
      omega
  intro hdvd
  exact hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd)

private lemma eq_one_of_two_pow_mod_four_eq_two {y : ℕ} (hy : 2 ^ y % 4 = 2) : y = 1 := by
  rcases Nat.lt_trichotomy y 1 with hy0 | rfl | hy2
  · have : y = 0 := by omega
    subst this
    contradiction
  · rfl
  · have hpow : 2 ^ y = 4 * 2 ^ (y - 2) := by
      have hadd : 2 + (y - 2) = y := by omega
      calc
        2 ^ y = 2 ^ (2 + (y - 2)) := by rw [hadd]
        _ = 4 * 2 ^ (y - 2) := by rw [pow_add]; rfl
    rw [hpow, Nat.mul_mod_right] at hy
    contradiction

private lemma four_or_partition {P Q : ℕ → Prop}
    (h3 : P 3 ∨ Q 3) (h4 : P 4 ∨ Q 4) (h5 : P 5 ∨ Q 5) (h6 : P 6 ∨ Q 6) :
    (∃ i₁ i₂ i₃ : ℕ, 3 ≤ i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ ≤ 6 ∧ P i₁ ∧ P i₂ ∧ P i₃) ∨
    (∃ i₁ i₂ i₃ : ℕ, 3 ≤ i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ ≤ 6 ∧ Q i₁ ∧ Q i₂ ∧ Q i₃) ∨
    (∃ i₁ i₂ j₁ j₂ : ℕ, 3 ≤ i₁ ∧ i₁ < i₂ ∧ i₂ ≤ 6 ∧ 3 ≤ j₁ ∧ j₁ < j₂ ∧ j₂ ≤ 6 ∧
      i₁ ≠ j₁ ∧ i₁ ≠ j₂ ∧ i₂ ≠ j₁ ∧ i₂ ≠ j₂ ∧ Q i₁ ∧ Q i₂ ∧ P j₁ ∧ P j₂) := by
  rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
  rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6
  · exact Or.inl ⟨3, 4, 5, by decide, by decide, by decide, by decide, h3, h4, h5⟩
  · exact Or.inl ⟨3, 4, 5, by decide, by decide, by decide, by decide, h3, h4, h5⟩
  · exact Or.inl ⟨3, 4, 6, by decide, by decide, by decide, by decide, h3, h4, h6⟩
  · exact Or.inr (Or.inr ⟨5, 6, 3, 4, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, h5, h6, h3, h4⟩)
  · exact Or.inl ⟨3, 5, 6, by decide, by decide, by decide, by decide, h3, h5, h6⟩
  · exact Or.inr (Or.inr ⟨4, 6, 3, 5, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, h4, h6, h3, h5⟩)
  · exact Or.inr (Or.inr ⟨4, 5, 3, 6, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, h4, h5, h3, h6⟩)
  · exact Or.inr (Or.inl ⟨4, 5, 6, by decide, by decide, by decide, by decide, h4, h5, h6⟩)
  · exact Or.inl ⟨4, 5, 6, by decide, by decide, by decide, by decide, h4, h5, h6⟩
  · exact Or.inr (Or.inr ⟨3, 6, 4, 5, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, h3, h6, h4, h5⟩)
  · exact Or.inr (Or.inr ⟨3, 5, 4, 6, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, h3, h5, h4, h6⟩)
  · exact Or.inr (Or.inl ⟨3, 5, 6, by decide, by decide, by decide, by decide, h3, h5, h6⟩)
  · exact Or.inr (Or.inr ⟨3, 4, 5, 6, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, h3, h4, h5, h6⟩)
  · exact Or.inr (Or.inl ⟨3, 4, 6, by decide, by decide, by decide, by decide, h3, h4, h6⟩)
  · exact Or.inr (Or.inl ⟨3, 4, 5, by decide, by decide, by decide, by decide, h3, h4, h5⟩)
  · exact Or.inr (Or.inl ⟨3, 4, 5, by decide, by decide, by decide, by decide, h3, h4, h5⟩)

/-! ### Exclusion of three `3`-dominated or three `2`-dominated leading terms -/

/-- Among the four largest terms `a + 3 * d`, `a + 4 * d`, `a + 5 * d`, `a + 6 * d` of an
arithmetic progression with `0 < d`, `6 ≤ Nat.log 3 (a + 6 * d)`, and `a + 2 * d` of the form
`3 ^ x + 2 ^ y`, at most two can be `3`-dominated relative to `Nat.log 3 (a + 6 * d)`. -/
theorem prop2_4_no_three_threeDominated {a d : ℕ} (hd : 0 < d)
    (hm : 6 ≤ Nat.log 3 (a + 6 * d)) (ha5 : IsThreePowAddTwoPow (a + 2 * d)) :
    ¬ ∃ i₁ i₂ i₃ : ℕ, 3 ≤ i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ ≤ 6 ∧
      IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + i₁ * d) ∧
      IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + i₂ * d) ∧
      IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + i₃ * d) := by
  set m := Nat.log 3 (a + 6 * d)
  rintro ⟨i₁, i₂, i₃, hi₁, h12, h23, hi₃, hd₁, hd₂, hd₃⟩
  obtain ⟨r, hr⟩ := isThreeDominated_iff.mp hd₁
  obtain ⟨q, hq⟩ := isThreeDominated_iff.mp hd₂
  obtain ⟨p, hp⟩ := isThreeDominated_iff.mp hd₃
  have hlt12 : a + i₁ * d < a + i₂ * d :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h12 hd) a
  have hlt23 : a + i₂ * d < a + i₃ * d :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h23 hd) a
  have hrq : r < q := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hqp : q < p := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hdiff12 : 2 ^ q - 2 ^ r = (i₂ - i₁) * d := by
    have hmul : (i₂ - i₁) * d + i₁ * d = i₂ * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h12.le]
    omega
  have hdiff23 : 2 ^ p - 2 ^ q = (i₃ - i₂) * d := by
    have hmul : (i₃ - i₂) * d + i₂ * d = i₃ * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h23.le]
    omega
  have h2r_pos : 0 < 2 ^ r := Nat.two_pow_pos r
  have h2rq_lt : 2 ^ q - 2 ^ r < 2 ^ q := by omega
  have h2qp_ge : 2 ^ q ≤ 2 ^ p - 2 ^ q := by
    have hpow : 2 * 2 ^ q ≤ 2 ^ p := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hqp
    omega
  have hstep_lt : i₂ - i₁ < i₃ - i₂ :=
    Nat.lt_of_mul_lt_mul_right (by omega : (i₂ - i₁) * d < (i₃ - i₂) * d)
  have hi₁_eq : i₁ = 3 := by omega
  have hi₂_eq : i₂ = 4 := by omega
  have hi₃_eq : i₃ = 6 := by omega
  subst hi₁_eq hi₂_eq hi₃_eq
  have hd_eq : 2 ^ q - 2 ^ r = d := by simpa using hdiff12
  have h2d_eq : 2 ^ p - 2 ^ q = 2 * d := by simpa using hdiff23
  have hsum_eq : 2 ^ p + 2 ^ (r + 1) = 3 * 2 ^ q := by
    have h2r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
    have h2qr : 2 ^ r < 2 ^ q := Nat.pow_lt_pow_right (by decide : 1 < 2) hrq
    have h2pq : 2 ^ q < 2 ^ p := Nat.pow_lt_pow_right (by decide : 1 < 2) hqp
    omega
  have hq_eq : q = r + 1 := by
    by_contra hne
    have hr2q : r + 2 ≤ q := by omega
    have hr2p : r + 2 ≤ p := by omega
    have hdvd_q : 2 ^ (r + 2) ∣ 3 * 2 ^ q :=
      dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hr2q) 3
    have hdvd_p : 2 ^ (r + 2) ∣ 2 ^ p := Nat.pow_dvd_pow 2 hr2p
    have hdvd_r1 : 2 ^ (r + 2) ∣ 2 ^ (r + 1) := by
      have hsub : 2 ^ (r + 1) = 3 * 2 ^ q - 2 ^ p := by omega
      rw [hsub]
      exact Nat.dvd_sub hdvd_q hdvd_p
    have hle : 2 ^ (r + 2) ≤ 2 ^ (r + 1) :=
      Nat.le_of_dvd (Nat.two_pow_pos (r + 1)) hdvd_r1
    have hlt : 2 ^ (r + 1) < 2 ^ (r + 2) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    omega
  have hd_pow : d = 2 ^ r := by
    rw [hq_eq, pow_succ'] at hd_eq
    omega
  have ha5_eq : a + 2 * d = 3 ^ m := by omega
  obtain ⟨x₅, y₅, hxy₅⟩ := isThreePowAddTwoPow_iff.mp ha5
  have hxy₅' : 3 ^ m = 3 ^ x₅ + 2 ^ y₅ := ha5_eq.symm.trans hxy₅
  have hx₅ : x₅ = 0 := by
    by_contra hne
    have hdvd_m : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
    have hdvd_x : 3 ∣ 3 ^ x₅ := dvd_pow_self 3 hne
    have hdvd_y : 3 ∣ 2 ^ y₅ := by
      have hsub : 2 ^ y₅ = 3 ^ m - 3 ^ x₅ :=
        (Nat.sub_eq_of_eq_add (hxy₅'.trans (Nat.add_comm _ _))).symm
      rw [hsub]
      exact Nat.dvd_sub hdvd_m hdvd_x
    exact not_three_dvd_two_pow y₅ hdvd_y
  rw [hx₅, pow_zero] at hxy₅'
  have hian : 2 ^ y₅ + 3 ^ 1 = 3 ^ m + 2 ^ 1 := by omega
  rcases two_pow_add_three_pow_one_eq_iff.mp hian with ⟨_, hm1⟩ | ⟨_, hm2⟩ <;> omega

/-- Specialization of `Nat.prop2_4_no_three_threeDominated` to a strictly increasing length-7
arithmetic progression of the form `3 ^ x + 2 ^ y` with `6 ≤ Nat.log 3 (a + 6 * d)`. -/
theorem prop2_4_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d))
    (hm : 6 ≤ Nat.log 3 (a + 6 * d)) :
    ¬ ∃ i₁ i₂ i₃ : ℕ, 3 ≤ i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ ≤ 6 ∧
      IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + i₁ * d) ∧
      IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + i₂ * d) ∧
      IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + i₃ * d) :=
  prop2_4_no_three_threeDominated hd hm (hap 2 (by decide))

/-- Among the four terms `a + 3 * d`, `a + 4 * d`, `a + 5 * d`, `a + 6 * d` of any strictly
increasing arithmetic progression (`0 < d`), at most two can be `2`-dominated relative to any
fixed `n : ℕ`. -/
theorem prop2_5_no_three_twoDominated {a d n : ℕ} (hd : 0 < d) :
    ¬ ∃ i₁ i₂ i₃ : ℕ, 3 ≤ i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ ≤ 6 ∧
      IsTwoDominated n (a + i₁ * d) ∧
      IsTwoDominated n (a + i₂ * d) ∧
      IsTwoDominated n (a + i₃ * d) := by
  rintro ⟨i₁, i₂, i₃, hi₁, h12, h23, hi₃, hd₁, hd₂, hd₃⟩
  obtain ⟨r, hr⟩ := isTwoDominated_iff.mp hd₁
  obtain ⟨q, hq⟩ := isTwoDominated_iff.mp hd₂
  obtain ⟨p, hp⟩ := isTwoDominated_iff.mp hd₃
  have hlt12 : a + i₁ * d < a + i₂ * d :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h12 hd) a
  have hlt23 : a + i₂ * d < a + i₃ * d :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h23 hd) a
  have hrq : r < q := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by omega)
  have hqp : q < p := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by omega)
  have hupper : 3 ^ p - 3 ^ r ≤ 3 * d := by
    have hmul : (i₃ - i₁) * d ≤ 3 * d := Nat.mul_le_mul_right d (by omega)
    have hadd : (i₃ - i₁) * d + i₁ * d = i₃ * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : i₁ ≤ i₃)]
    omega
  have hlower : d ≤ 3 ^ q - 3 ^ r := by
    have hmul : d ≤ (i₂ - i₁) * d := Nat.le_mul_of_pos_left d (by omega)
    have hadd : (i₂ - i₁) * d + i₁ * d = i₂ * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h12.le]
    omega
  have h3d_le : 3 * d ≤ 3 * (3 ^ q - 3 ^ r) := Nat.mul_le_mul_left 3 hlower
  have h3pow_q : 3 * 3 ^ q = 3 ^ (q + 1) := by rw [pow_succ']
  have h3pow_r : 3 * 3 ^ r = 3 ^ (r + 1) := by rw [pow_succ']
  have h3qp : 3 ^ (q + 1) ≤ 3 ^ p := Nat.pow_le_pow_right (by decide : 0 < 3) hqp
  have h3rq : 3 ^ r < 3 ^ q := Nat.pow_lt_pow_right (by decide : 1 < 3) hrq
  have h3r_lt : 3 ^ r < 3 ^ (r + 1) := Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega)
  have hstrict : 3 * (3 ^ q - 3 ^ r) < 3 ^ p - 3 ^ r := by
    rw [Nat.mul_sub_left_distrib, h3pow_q, h3pow_r]
    omega
  omega

/-- Specialization of `Nat.prop2_5_no_three_twoDominated` to `n = Nat.log 2 (a + 6 * d)`. -/
theorem prop2_5_of_ap7 {a d : ℕ} (hd : 0 < d) :
    ¬ ∃ i₁ i₂ i₃ : ℕ, 3 ≤ i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ ≤ 6 ∧
      IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + i₁ * d) ∧
      IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + i₂ * d) ∧
      IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + i₃ * d) :=
  prop2_5_no_three_twoDominated hd

/-! ### Exclusion of two `2`-dominated and two `3`-dominated leading terms -/

/-- In any strictly increasing length-7 arithmetic progression of the form `3 ^ x + 2 ^ y` with
`9 ≤ Nat.log 3 (a + 6 * d)`, the four largest terms `a + 3 * d`, `a + 4 * d`, `a + 5 * d`,
`a + 6 * d` cannot consist of two `2`-dominated and two `3`-dominated terms. -/
theorem prop2_6_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d))
    (hm : 9 ≤ Nat.log 3 (a + 6 * d)) :
    ¬ ∃ i₁ i₂ j₁ j₂ : ℕ, 3 ≤ i₁ ∧ i₁ < i₂ ∧ i₂ ≤ 6 ∧
      3 ≤ j₁ ∧ j₁ < j₂ ∧ j₂ ≤ 6 ∧
      i₁ ≠ j₁ ∧ i₁ ≠ j₂ ∧ i₂ ≠ j₁ ∧ i₂ ≠ j₂ ∧
      IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + i₁ * d) ∧
      IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + i₂ * d) ∧
      IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + j₁ * d) ∧
      IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + j₂ * d) := by
  have hd500 : 500 ≤ d := five_hundred_le_of_ap7 hd hap hm
  rintro ⟨i₁, i₂, j₁, j₂, hi₁, h12, hi₂, hj₁, hj12, hj₂, h11, h12', h21, h22,
    htwo₁, htwo₂, hthr₁, hthr₂⟩
  obtain ⟨y, hy⟩ := isTwoDominated_iff.mp htwo₁
  obtain ⟨x, hx⟩ := isTwoDominated_iff.mp htwo₂
  obtain ⟨w, hw⟩ := isThreeDominated_iff.mp hthr₁
  obtain ⟨z, hz⟩ := isThreeDominated_iff.mp hthr₂
  have hlt_i : a + i₁ * d < a + i₂ * d :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h12 hd) a
  have hlt_j : a + j₁ * d < a + j₂ * d :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hj12 hd) a
  have hyx : y < x := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by omega)
  have hwz : w < z := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hdiff_i : 3 ^ x - 3 ^ y = (i₂ - i₁) * d := by
    have hmul : (i₂ - i₁) * d + i₁ * d = i₂ * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h12.le]
    omega
  have hdiff_j : 2 ^ z - 2 ^ w = (j₂ - j₁) * d := by
    have hmul : (j₂ - j₁) * d + j₁ * d = j₂ * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hj12.le]
    omega
  have hcases : (i₂ - i₁ = 1 ∧ j₂ - j₁ = 1) ∨ (i₂ - i₁ = 2 ∧ j₂ - j₁ = 2) ∨
      (i₂ - i₁ = 3 ∧ j₂ - j₁ = 1) ∨ (i₂ - i₁ = 1 ∧ j₂ - j₁ = 3) := by omega
  rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · rw [hi, one_mul] at hdiff_i
    rw [hj, one_mul] at hdiff_j
    have hlt := three_pow_sub_eq_two_pow_sub_lt hyx hwz (hdiff_i.trans hdiff_j.symm)
    omega
  · rw [hi] at hdiff_i
    rw [hj] at hdiff_j
    have hlt := three_pow_sub_eq_two_pow_sub_lt hyx hwz (hdiff_i.trans hdiff_j.symm)
    omega
  · rw [hi] at hdiff_i
    rw [hj, one_mul] at hdiff_j
    have hy1 : 1 ≤ y := by
      by_contra hy0
      have hy_eq : y = 0 := by omega
      subst hy_eq
      have hx1 : 1 ≤ x := by omega
      have hdvd_x : 3 ∣ 3 ^ x := dvd_pow_self 3 (by omega)
      have hdvd_sub : 3 ∣ 3 ^ x - 3 ^ 0 := Dvd.intro d hdiff_i.symm
      have h1_le : 1 ≤ 3 ^ x := Nat.one_le_pow x 3 (by decide)
      have hdvd_1 : 3 ∣ 1 := by
        have hsub : 3 ^ x - (3 ^ x - 3 ^ 0) = 1 := by simp only [pow_zero]; omega
        rw [← hsub]
        exact Nat.dvd_sub hdvd_x hdvd_sub
      omega
    have hx_sub : 3 ^ x = 3 * 3 ^ (x - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ x)]
    have hy_sub : 3 ^ y = 3 * 3 ^ (y - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hy1]
    have hdiff_div : 3 ^ (x - 1) - 3 ^ (y - 1) = d := by omega
    have hlt := three_pow_sub_eq_two_pow_sub_lt (by omega : y - 1 < x - 1) hwz
      (hdiff_div.trans hdiff_j.symm)
    omega
  · rw [hi, one_mul] at hdiff_i
    rw [hj] at hdiff_j
    have hx_succ : 3 ^ (x + 1) = 3 * 3 ^ x := by rw [pow_succ']
    have hy_succ : 3 ^ (y + 1) = 3 * 3 ^ y := by rw [pow_succ']
    have hdiff_mul : 3 ^ (x + 1) - 3 ^ (y + 1) = 3 * d := by omega
    have hlt := three_pow_sub_eq_two_pow_sub_lt (by omega : y + 1 < x + 1) hwz
      (hdiff_mul.trans hdiff_j.symm)
    omega

/-- In any strictly increasing length-7 arithmetic progression of the form `3 ^ x + 2 ^ y` with
`9 ≤ Nat.log 3 (a + 6 * d)`, the four largest terms `a + 3 * d`, `a + 4 * d`, `a + 5 * d`,
`a + 6 * d` cannot all be `3`-dominated or `2`-dominated. -/
theorem not_all_dominated_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d))
    (hm : 9 ≤ Nat.log 3 (a + 6 * d)) :
    ¬ ∀ i : ℕ, 3 ≤ i → i ≤ 6 →
      IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + i * d) ∨
        IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + i * d) := by
  intro hall
  rcases @four_or_partition
      (fun i ↦ IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + i * d))
      (fun i ↦ IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + i * d))
      (hall 3 (by decide) (by decide)) (hall 4 (by decide) (by decide))
      (hall 5 (by decide) (by decide)) (hall 6 (by decide) (by decide)) with h | h | h
  · exact prop2_4_of_ap7 hd hap (by omega) h
  · exact prop2_5_of_ap7 hd h
  · exact prop2_6_of_ap7 hd hap hm h

/-! ### Exclusion of `3 ^ (m - 1) + 2 ^ (n - 1)` for `a + 4 * d` -/

/-- In any strictly increasing length-7 arithmetic progression of the form `3 ^ x + 2 ^ y` with
`6 ≤ Nat.log 3 (a + 6 * d)`, the third largest term `a + 4 * d` cannot equal
`3 ^ (Nat.log 3 (a + 6 * d) - 1) + 2 ^ (Nat.log 2 (a + 6 * d) - 1)`. -/
theorem prop2_7_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d))
    (hm : 6 ≤ Nat.log 3 (a + 6 * d)) :
    a + 4 * d ≠ 3 ^ (Nat.log 3 (a + 6 * d) - 1) + 2 ^ (Nat.log 2 (a + 6 * d) - 1) := by
  intro ha3
  set m := Nat.log 3 (a + 6 * d)
  set n := Nat.log 2 (a + 6 * d)
  have ha1_ne : a + 6 * d ≠ 0 := by omega
  have ha1_ge729 : 729 ≤ a + 6 * d :=
    le_trans (by decide : 729 ≤ 3 ^ 6) (Nat.pow_le_of_le_log ha1_ne hm)
  have hn : 9 ≤ n :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (le_trans (by decide : 2 ^ 9 ≤ 729) ha1_ge729)
  have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by
    conv_lhs => rw [show m = m - 1 + 1 from by omega, pow_succ']
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = n - 1 + 1 from by omega, pow_succ']
  have h3m2 : 3 ^ (m - 1) = 3 * 3 ^ (m - 2) := by
    conv_lhs => rw [show m - 1 = m - 2 + 1 from by omega, pow_succ']
  have h2n3 : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
    have hadd : 2 + (n - 3) = n - 1 := by omega
    calc
      2 ^ (n - 1) = 2 ^ (2 + (n - 3)) := by rw [hadd]
      _ = 4 * 2 ^ (n - 3) := by rw [pow_add]; rfl
  have h2n4 : 2 ^ (n - 1) = 8 * 2 ^ (n - 4) := by
    have hadd : 3 + (n - 4) = n - 1 := by omega
    calc
      2 ^ (n - 1) = 2 ^ (3 + (n - 4)) := by rw [hadd]
      _ = 8 * 2 ^ (n - 4) := by rw [pow_add]; rfl
  have h2d : 2 ∣ d := two_dvd_of_ap7 hd hap
  have h3d : 3 ∣ d := three_dvd_of_ap7 hd hap
  have hodd3 : Odd (3 ^ (m - 1)) := (by decide : Odd (3 : ℕ)).pow
  have hmod3_2 : 3 ^ (m - 1) % 2 = 1 := Nat.odd_iff.mp hodd3
  have hdom1 : IsThreeDominated m (a + 6 * d) ∨ IsTwoDominated n (a + 6 * d) :=
    (prop2_2_of_ap7 hap).1
  have hdom2 : IsThreeDominated m (a + 5 * d) ∨ IsTwoDominated n (a + 5 * d) :=
    (prop2_2_of_ap7 hap).2
  rcases hdom1 with h1 | h1
  · obtain ⟨y₁, hy₁⟩ := isThreeDominated_iff.mp h1
    have h2d_eq : 2 * d + 2 ^ (n - 1) = 2 * 3 ^ (m - 1) + 2 ^ y₁ := by omega
    have h4_2d : 4 ∣ 2 * d := Nat.mul_dvd_mul_left 2 h2d
    have h4_2n1 : 4 ∣ 2 ^ (n - 1) := by
      rw [h2n3]
      exact dvd_mul_right 4 _
    have h4_sum : 4 ∣ 2 * 3 ^ (m - 1) + 2 ^ y₁ := by
      rw [← h2d_eq]
      exact Nat.dvd_add h4_2d h4_2n1
    have h4_mod : (2 * 3 ^ (m - 1) + 2 ^ y₁) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h4_sum
    have hy₁_eq : y₁ = 1 := eq_one_of_two_pow_mod_four_eq_two (by omega)
    rw [hy₁_eq, pow_one] at hy₁
    rcases hdom2 with h2 | h2
    · obtain ⟨y₂, hy₂⟩ := isThreeDominated_iff.mp h2
      have h1_le : 1 ≤ 2 ^ y₂ := Nat.one_le_two_pow
      have hy₂_zero : y₂ = 0 := by
        by_contra hne
        have h2_le : 2 ≤ 2 ^ y₂ := by
          simpa only [pow_one] using
            Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pos_of_ne_zero hne)
        omega
      have h1_le_y : 1 ≤ y₂ := one_le_two_exp_of_ap7 hd hap (by decide : 5 < 7) hy₂
      omega
    · obtain ⟨x₂, hx₂⟩ := isTwoDominated_iff.mp h2
      have hd_eq : d + 3 ^ (m - 1) = 3 ^ x₂ + 2 ^ (n - 1) := by omega
      have hx₂_eq : x₂ = 0 := by
        by_contra hne
        have hdvd_x : 3 ∣ 3 ^ x₂ := dvd_pow_self 3 hne
        have hdvd_m1 : 3 ∣ 3 ^ (m - 1) := dvd_pow_self 3 (by omega)
        have hdvd_2n1 : 3 ∣ 2 ^ (n - 1) := by
          have hsub : 2 ^ (n - 1) = (d + 3 ^ (m - 1)) - 3 ^ x₂ := by omega
          rw [hsub]
          exact Nat.dvd_sub (Nat.dvd_add h3d hdvd_m1) hdvd_x
        exact not_three_dvd_two_pow (n - 1) hdvd_2n1
      rw [hx₂_eq, pow_zero] at hx₂
      have hmid : 4 * 3 ^ (m - 1) = 3 * 2 ^ (n - 1) := by omega
      rw [h3m2, h2n3] at hmid
      have hpow_eq : 3 ^ (m - 2) = 2 ^ (n - 3) := by omega
      have hdvd_3 : 3 ∣ 3 ^ (m - 2) := dvd_pow_self 3 (by omega)
      rw [hpow_eq] at hdvd_3
      exact not_three_dvd_two_pow (n - 3) hdvd_3
  · obtain ⟨x₁, hx₁⟩ := isTwoDominated_iff.mp h1
    have h2d_eq : 2 * d + 3 ^ (m - 1) = 3 ^ x₁ + 2 ^ (n - 1) := by omega
    have hx₁_eq : x₁ = 0 := by
      by_contra hne
      have hdvd_x : 3 ∣ 3 ^ x₁ := dvd_pow_self 3 hne
      have hdvd_m1 : 3 ∣ 3 ^ (m - 1) := dvd_pow_self 3 (by omega)
      have hdvd_2n1 : 3 ∣ 2 ^ (n - 1) := by
        have hsub : 2 ^ (n - 1) = (2 * d + 3 ^ (m - 1)) - 3 ^ x₁ := by omega
        rw [hsub]
        exact Nat.dvd_sub (Nat.dvd_add (dvd_mul_of_dvd_right h3d 2) hdvd_m1) hdvd_x
      exact not_three_dvd_two_pow (n - 1) hdvd_2n1
    rw [hx₁_eq, pow_zero] at hx₁
    have h3m1_pos : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow (m - 1) 3 (by decide)
    have h4_sub : 4 ∣ 3 ^ (m - 1) - 1 := by
      have h4_2d : 4 ∣ 2 * d := Nat.mul_dvd_mul_left 2 h2d
      have h4_2n1 : 4 ∣ 2 ^ (n - 1) := by
        rw [h2n3]
        exact dvd_mul_right 4 _
      have hsub : 3 ^ (m - 1) - 1 = 2 ^ (n - 1) - 2 * d := by omega
      rw [hsub]
      exact Nat.dvd_sub h4_2n1 h4_2d
    have hm1_even : (m - 1) % 2 = 0 := by
      have hmod4 : (3 ^ (m - 1) - 1) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h4_sub
      have hmod8 := three_pow_mod_eight (m - 1)
      rcases Nat.mod_two_eq_zero_or_one (m - 1) with hpar | hpar
      · exact hpar
      · simp [hpar] at hmod8
        omega
    have h8_sub : 8 ∣ 3 ^ (m - 1) - 1 := by
      have hmod8 := three_pow_mod_eight (m - 1)
      simp [hm1_even] at hmod8
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have h8_2n1 : 8 ∣ 2 ^ (n - 1) := by
      rw [h2n4]
      exact dvd_mul_right 8 _
    have h8_2d : 8 ∣ 2 * d := by
      have hsub : 2 * d = 2 ^ (n - 1) - (3 ^ (m - 1) - 1) := by omega
      rw [hsub]
      exact Nat.dvd_sub h8_2n1 h8_sub
    have h4_d : 4 ∣ d := by
      rcases h8_2d with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    rcases hdom2 with h2 | h2
    · obtain ⟨y₂, hy₂⟩ := isThreeDominated_iff.mp h2
      have hd_eq : d + 2 ^ (n - 1) = 2 * 3 ^ (m - 1) + 2 ^ y₂ := by omega
      have h4_2n1 : 4 ∣ 2 ^ (n - 1) := by
        rw [h2n3]
        exact dvd_mul_right 4 _
      have h4_sum : 4 ∣ 2 * 3 ^ (m - 1) + 2 ^ y₂ := by
        rw [← hd_eq]
        exact Nat.dvd_add h4_d h4_2n1
      have h4_mod : (2 * 3 ^ (m - 1) + 2 ^ y₂) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h4_sum
      have hy₂_eq : y₂ = 1 := eq_one_of_two_pow_mod_four_eq_two (by omega)
      rw [hy₂_eq, pow_one] at hy₂
      have hmid : 2 ^ (n - 1) - 1 = 5 * 3 ^ (m - 2) := by omega
      have h9_m2 : 9 ∣ 3 ^ (m - 2) := by
        have hadd : 2 + (m - 4) = m - 2 := by omega
        calc
          9 = 3 ^ 2 := by decide
          _ ∣ 3 ^ (2 + (m - 4)) := Nat.pow_dvd_pow 3 (by omega)
          _ = 3 ^ (m - 2) := by rw [hadd]
      have h9_sub : 9 ∣ 2 ^ (n - 1) - 1 := by
        rw [hmid]
        exact dvd_mul_of_dvd_right h9_m2 5
      have h6_n1 : 6 ∣ n - 1 := six_dvd_of_nine_dvd_two_pow_sub_one h9_sub
      rcases h6_n1 with ⟨k, hk⟩
      have h7_sub : 7 ∣ 2 ^ (n - 1) - 1 := by
        rw [hk]
        exact seven_dvd_two_pow_six_mul k
      rw [hmid] at h7_sub
      exact not_seven_dvd_five_mul_three_pow (m - 2) h7_sub
    · obtain ⟨x₂, hx₂⟩ := isTwoDominated_iff.mp h2
      have h3x_pos : 1 ≤ 3 ^ x₂ := Nat.one_le_pow x₂ 3 (by decide)
      omega

/-- In any strictly increasing length-7 arithmetic progression of the form `3 ^ x + 2 ^ y` with
`6 ≤ Nat.log 3 (a + 6 * d)`, the three largest terms `a + 4 * d`, `a + 5 * d`, `a + 6 * d` are
each `3`-dominated or `2`-dominated. -/
theorem leading_three_dominated_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d))
    (hm : 6 ≤ Nat.log 3 (a + 6 * d)) :
    ∀ i : ℕ, 4 ≤ i → i ≤ 6 →
      IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + i * d) ∨
        IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + i * d) := by
  intro i hi4 hi6
  interval_cases i
  · rcases prop2_3_of_ap7 hap (by omega) with h3 | h2 | heq
    · exact Or.inl h3
    · exact Or.inr h2
    · exact False.elim (prop2_7_of_ap7 hd hap hm heq)
  · exact (prop2_2_of_ap7 hap).2
  · exact (prop2_2_of_ap7 hap).1

/-- In any strictly increasing length-7 arithmetic progression of the form `3 ^ x + 2 ^ y` with
`9 ≤ Nat.log 3 (a + 6 * d)`, the fourth largest term `a + 3 * d` is neither `3`-dominated nor
`2`-dominated, and must be `3`-weak dominated or `2`-weak dominated. -/
theorem prop2_7_fourth_weak_dominated_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d))
    (hm : 9 ≤ Nat.log 3 (a + 6 * d)) :
    ¬ IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + 3 * d) ∧
      ¬ IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + 3 * d) ∧
      (IsThreeWeakDominated (Nat.log 3 (a + 6 * d)) (a + 3 * d) ∨
        IsTwoWeakDominated (Nat.log 2 (a + 6 * d)) (a + 3 * d)) := by
  have hlead := leading_three_dominated_of_ap7 hd hap (by omega : 6 ≤ Nat.log 3 (a + 6 * d))
  have hnot_dom :
      ¬ (IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + 3 * d) ∨
          IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + 3 * d)) := by
    intro h3
    apply not_all_dominated_of_ap7 hd hap hm
    intro i hi3 hi6
    rcases eq_or_lt_of_le hi3 with rfl | hi4
    · exact h3
    · exact hlead i hi4 hi6
  have hnot3 : ¬ IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + 3 * d) :=
    fun h ↦ hnot_dom (Or.inl h)
  have hnot2 : ¬ IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + 3 * d) :=
    fun h ↦ hnot_dom (Or.inr h)
  rcases prop2_1_of_ap7 hap (by omega : 2 ≤ Nat.log 3 (a + 6 * d)) with h3 | h3w | h2w | h2
  · exact False.elim (hnot3 h3)
  · exact ⟨hnot3, hnot2, Or.inl h3w⟩
  · exact ⟨hnot3, hnot2, Or.inr h2w⟩
  · exact False.elim (hnot2 h2)

/-! ### Non-vacuity and sanity checks -/

-- Concrete witness inhabiting all hypotheses of `prop2_4_no_three_threeDominated`
-- (`a = 1`, `d = 128`, `a + 2 * d = 257 = 3 ^ 0 + 2 ^ 8`, `a + 6 * d = 769 ≥ 3 ^ 6`).
example :
    (0 : ℕ) < 128 ∧ 6 ≤ Nat.log 3 (1 + 6 * 128) ∧ IsThreePowAddTwoPow (1 + 2 * 128) ∧
      ¬ ∃ i₁ i₂ i₃ : ℕ, 3 ≤ i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ ≤ 6 ∧
        IsThreeDominated (Nat.log 3 (1 + 6 * 128)) (1 + i₁ * 128) ∧
        IsThreeDominated (Nat.log 3 (1 + 6 * 128)) (1 + i₂ * 128) ∧
        IsThreeDominated (Nat.log 3 (1 + 6 * 128)) (1 + i₃ * 128) := by
  have hd : (0 : ℕ) < 128 := by decide
  have hm : 6 ≤ Nat.log 3 (1 + 6 * 128) :=
    Nat.le_log_of_pow_le (by decide : 1 < 3) (by decide : 3 ^ 6 ≤ 1 + 6 * 128)
  have ha5 : IsThreePowAddTwoPow (1 + 2 * 128) := isThreePowAddTwoPow_iff.mpr ⟨0, 8, by decide⟩
  exact ⟨hd, hm, ha5, prop2_4_no_three_threeDominated hd hm ha5⟩

-- Concrete witness inhabiting `prop2_5_no_three_twoDominated`, alongside two `2`-dominated
-- terms in `{a + 3 * d, ..., a + 6 * d}` (`a = 3`, `d = 2`, `n = 3`: `9 = 3 ^ 0 + 2 ^ 3` and
-- `11 = 3 ^ 1 + 2 ^ 3`).
example :
    (0 : ℕ) < 2 ∧ IsTwoDominated 3 (3 + 3 * 2) ∧ IsTwoDominated 3 (3 + 4 * 2) ∧
      ¬ ∃ i₁ i₂ i₃ : ℕ, 3 ≤ i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ ≤ 6 ∧
        IsTwoDominated 3 (3 + i₁ * 2) ∧
        IsTwoDominated 3 (3 + i₂ * 2) ∧
        IsTwoDominated 3 (3 + i₃ * 2) :=
  ⟨by decide, isTwoDominated_iff.mpr ⟨0, by decide⟩, isTwoDominated_iff.mpr ⟨1, by decide⟩,
    prop2_5_no_three_twoDominated (by decide : (0 : ℕ) < 2)⟩

-- Sanity checks and concrete witnesses for the mod-9 lemma `∀ k, 9 ∣ 2 ^ k - 1 → 6 ∣ k`.
example : ∀ k, 9 ∣ 2 ^ k - 1 → 6 ∣ k := fun _ h ↦ six_dvd_of_nine_dvd_two_pow_sub_one h
example : 9 ∣ 2 ^ 6 - 1 ∧ 6 ∣ 6 := by decide
example : 9 ∣ 2 ^ 12 - 1 ∧ 6 ∣ 12 := by decide
example : ¬ 9 ∣ 2 ^ 1 - 1 ∧ ¬ 9 ∣ 2 ^ 2 - 1 ∧ ¬ 9 ∣ 2 ^ 3 - 1 ∧
    ¬ 9 ∣ 2 ^ 4 - 1 ∧ ¬ 9 ∣ 2 ^ 5 - 1 := by decide

end Papers.arxiv_2401_14125
