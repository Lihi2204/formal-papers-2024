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

import PaperLib.NumberTheory.Diophantine.ConsecutivePowers
import Papers.arxiv_2401_14125.Divisibility
import Papers.arxiv_2401_14125.DominanceExclusion
import Papers.arxiv_2401_14125.TermTypes

/-!
# Weak-Dominance Exclusions for the Fourth Largest Term

Exclusion of both weak-dominance possibilities (`Papers.arxiv_2401_14125.IsTwoWeakDominated` and
`Papers.arxiv_2401_14125.IsThreeWeakDominated`) for the fourth largest term `a + 3 * d` of a
strictly increasing length-`7` arithmetic progression of integers of the form `3 ^ x + 2 ^ y`
satisfying `9 ≤ Nat.log 3 (a + 6 * d)`, together with concrete witnesses and repaired bounds for
two arithmetical discrepancies in Case 3(2) of the `2`-weak-dominance exclusion.

## Main declarations

* `Papers.arxiv_2401_14125.fourth_ne_three_pred_add_two_pred_of_ap7`: when
  `9 ≤ Nat.log 3 (a + 6 * d)`, the fourth largest term `a + 3 * d` cannot equal
  `3 ^ (m - 1) + 2 ^ (n - 1)`, where `m = Nat.log 3 (a + 6 * d)` and `n = Nat.log 2 (a + 6 * d)`.
* `Papers.arxiv_2401_14125.prop2_8_of_ap7`: when `9 ≤ Nat.log 3 (a + 6 * d)`, `a + 3 * d` is not
  `2`-weak dominated relative to `Nat.log 2 (a + 6 * d)`.
* `Papers.arxiv_2401_14125.prop2_9_of_ap7`: when `9 ≤ Nat.log 3 (a + 6 * d)`, `a + 3 * d` is not
  `3`-weak dominated relative to `Nat.log 3 (a + 6 * d)`.
* `Papers.arxiv_2401_14125.prop2_8_eq2_4_and_eq2_5_satisfiable`,
  `Papers.arxiv_2401_14125.prop2_8_eq2_4_and_eq2_6_satisfiable`,
  `Papers.arxiv_2401_14125.prop2_8_repaired_ineq_false`: joint-satisfiability witnesses for the
  published inequalities in Case 3(2) of Proposition 2.12 (at `m = 11`, `n = 19`, `a₁ = 2 ^ 19 +
  1`),
  together with the repaired impossibility from `17 * 2 ^ (n - 2) < 6 * 3 ^ m`.

## Source correspondence

* `On-the-length-of-an-arithmetic-progression.tex`
  (`arXiv:2401.14125v1`), Section 2.3:
  * Proposition 2.12: `Papers.arxiv_2401_14125.fourth_ne_three_pred_add_two_pred_of_ap7`,
    `Papers.arxiv_2401_14125.prop2_8_of_ap7`.
  * Proposition 2.13: `Papers.arxiv_2401_14125.prop2_9_of_ap7`.
-/

public section

namespace Papers.arxiv_2401_14125

/-! ### Private arithmetic and setup helpers -/

private lemma pow_eq_pow_mul_pow_sub {b c k : ℕ} (hk : c ≤ k) :
    b ^ k = b ^ c * b ^ (k - c) := by
  rw [← pow_add, Nat.add_sub_cancel' hk]

private lemma log_eq_of_bounds {b k v : ℕ} (hb : 1 < b) (hv : v ≠ 0)
    (hlo : b ^ k ≤ v) (hhi : v < b ^ (k + 1)) : Nat.log b v = k :=
  le_antisymm (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow hb hv).mpr hhi))
    (Nat.le_log_of_pow_le hb hlo)

private lemma three_pow_mod_four (k : ℕ) :
    3 ^ k % 4 = if k % 2 = 0 then 1 else 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk, Nat.add_mod]

private lemma three_pow_mod_eight (k : ℕ) :
    3 ^ k % 8 = if k % 2 = 0 then 1 else 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk, Nat.add_mod]

private lemma three_pow_mod_sixteen (k : ℕ) :
    3 ^ k % 16 =
      match k % 4 with
      | 0 => 1
      | 1 => 3
      | 2 => 9
      | _ => 11 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    have h4 : (k + 1) % 4 = (k % 4 + 1) % 4 := Nat.add_mod k 1 4
    have hk : k % 4 < 4 := Nat.mod_lt k (by decide : 0 < 4)
    interval_cases hkm : k % 4 <;> simp [h4]

private lemma mod_four_eq_of_three_pow_mod_sixteen_eq {a b : ℕ}
    (h : 3 ^ a % 16 = 3 ^ b % 16) : a % 4 = b % 4 := by
  rw [three_pow_mod_sixteen, three_pow_mod_sixteen] at h
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide : 0 < 4)
  have hb : b % 4 < 4 := Nat.mod_lt b (by decide : 0 < 4)
  interval_cases ha4 : a % 4 <;> interval_cases hb4 : b % 4 <;> simp_all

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
      simpa using pow_eq_pow_mul_pow_sub (b := 2) (c := 2) hy2
    rw [hpow, Nat.mul_mod_right] at hy
    contradiction

private lemma eq_two_of_two_pow_mod_eight_eq_four {y : ℕ} (hy : 2 ^ y % 8 = 4) : y = 2 := by
  rcases Nat.lt_trichotomy y 2 with hy2 | rfl | hy3
  · interval_cases y <;> contradiction
  · rfl
  · have hpow : 2 ^ y = 8 * 2 ^ (y - 3) := by
      simpa using pow_eq_pow_mul_pow_sub (b := 2) (c := 3) hy3
    rw [hpow, Nat.mul_mod_right] at hy
    contradiction

private lemma mod_four_eq_two_of_two_dvd_of_mul_mod_four_eq_two {c d : ℕ} (h2d : 2 ∣ d)
    (h : (c * d) % 4 = 2) : d % 4 = 2 := by
  by_contra hne
  rcases h2d with ⟨k, rfl⟩
  have hk2 : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
  rcases hk2 with ⟨t, rfl⟩
  have h2t : 2 * (2 * t) = 4 * t := by omega
  rw [h2t, Nat.mul_left_comm, Nat.mul_mod_right] at h
  omega

private lemma ap7_bounds {a d m n : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d))
    (hm_def : m = Nat.log 3 (a + 6 * d)) (hn_def : n = Nat.log 2 (a + 6 * d))
    (hm : 9 ≤ m) :
    14 ≤ n ∧ 3 ≤ a ∧ 2 ∣ d ∧ 3 ∣ d ∧ 500 ≤ d ∧
      3 ^ m ≤ a + 6 * d ∧ 2 ^ n ≤ a + 6 * d ∧ a + 6 * d < 2 ^ (n + 1) := by
  subst hm_def hn_def
  have ha1_ge : 19683 ≤ a + 6 * d := nineteen_thousand_le_of_nine_le_log_three hm
  have ha1_2 : 2 ≤ a + 6 * d := le_trans (by decide : 2 ≤ 19683) ha1_ge
  have ha_mem : IsThreePowAddTwoPow a := by
    simpa only [zero_mul, add_zero] using hap 0 (by decide)
  have ha_odd : Odd a := by
    simpa only [zero_mul, add_zero] using odd_of_ap7 hd hap (by decide : 0 < 7)
  exact ⟨fourteen_le_log_two_of_nine_le_log_three hm,
    three_le_of_isThreePowAddTwoPow_of_odd ha_mem ha_odd,
    two_dvd_of_ap7 hd hap, three_dvd_of_ap7 hd hap, five_hundred_le_of_ap7 hd hap hm,
    three_pow_log_le_of_two_le ha1_2, two_pow_log_le_of_two_le ha1_2,
    lt_two_pow_succ_log_of_two_le ha1_2⟩

private lemma prop2_8_setup {a d m n : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d))
    (hm_def : m = Nat.log 3 (a + 6 * d)) (hn_def : n = Nat.log 2 (a + 6 * d))
    (hm : 9 ≤ m) {x₄ : ℕ} (hx₄ : a + 3 * d = 3 ^ x₄ + 2 ^ (n - 1)) :
    1 ≤ x₄ ∧ ∃ i : ℕ, 4 ≤ i ∧ i ≤ 6 ∧ a + i * d = 2 ^ n + 1 ∧
      ∀ j : ℕ, 4 ≤ j → j ≤ 6 → j ≠ i → IsThreeDominated m (a + j * d) := by
  obtain ⟨hn, ha3, _, h3d, _, _, h2n_le, _⟩ := ap7_bounds hd hap hm_def hn_def hm
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    simpa only [pow_one] using pow_eq_pow_mul_pow_sub (b := 2) (c := 1) (by omega : 1 ≤ n)
  have hx₄_pos : 1 ≤ x₄ := by
    by_contra hx0
    have hx_eq : x₄ = 0 := by omega
    rw [hx_eq, pow_zero] at hx₄
    omega
  have hlead : ∀ i : ℕ, 4 ≤ i → i ≤ 6 →
      IsThreeDominated m (a + i * d) ∨ IsTwoDominated n (a + i * d) := by
    rw [hm_def, hn_def]
    exact leading_three_dominated_of_ap7 hd hap (by omega : 6 ≤ Nat.log 3 (a + 6 * d))
  have hex_two : ∃ i : ℕ, 4 ≤ i ∧ i ≤ 6 ∧ IsTwoDominated n (a + i * d) := by
    by_contra hnone
    push Not at hnone
    have h4 : IsThreeDominated m (a + 4 * d) :=
      (hlead 4 (by decide) (by decide)).resolve_right (hnone 4 (by decide) (by decide))
    have h5 : IsThreeDominated m (a + 5 * d) :=
      (hlead 5 (by decide) (by decide)).resolve_right (hnone 5 (by decide) (by decide))
    have h6 : IsThreeDominated m (a + 6 * d) :=
      (hlead 6 (by decide) (by decide)).resolve_right (hnone 6 (by decide) (by decide))
    rw [hm_def] at h4 h5 h6
    exact prop2_4_of_ap7 hd hap (by omega : 6 ≤ Nat.log 3 (a + 6 * d))
      ⟨4, 5, 6, by decide, by decide, by decide, by decide, h4, h5, h6⟩
  have hform : ∀ k : ℕ, 4 ≤ k → k ≤ 6 → IsTwoDominated n (a + k * d) →
      a + k * d = 2 ^ n + 1 := by
    intro k hk4 _ hk_two
    obtain ⟨x, hx⟩ := isTwoDominated_iff.mp hk_two
    have hdvd_diff : 3 ∣ (k - 3) * d := dvd_mul_of_dvd_right h3d _
    rcases hdvd_diff with ⟨t, ht⟩
    have hstep : a + k * d = a + 3 * d + 3 * t := by
      have hmul : (k - 3) * d + 3 * d = k * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have h3x₄ : 3 ^ x₄ % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
    have hmod_eq : (3 ^ x + 2 ^ n) % 3 = (3 ^ x₄ + 2 ^ (n - 1)) % 3 := by
      rw [← hx, ← hx₄, hstep]
      omega
    have hx0 : x = 0 := by
      by_contra hx_ne
      have h3x : 3 ^ x % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 hx_ne)
      have hndvd : ¬ 3 ∣ 2 ^ (n - 1) := not_three_dvd_two_pow (n - 1)
      have hmod2 : 2 ^ (n - 1) % 3 ≠ 0 := fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
      have h2n_mod : 2 ^ n % 3 = 2 ^ (n - 1) % 3 := by omega
      rw [h2n, Nat.mul_mod] at h2n_mod
      omega
    rw [hx, hx0, pow_zero, Nat.add_comm]
  obtain ⟨i, hi4, hi6, hi_two⟩ := hex_two
  refine ⟨hx₄_pos, i, hi4, hi6, hform i hi4 hi6 hi_two, fun j hj4 hj6 hne ↦ ?_⟩
  rcases hlead j hj4 hj6 with hj3 | hj2
  · exact hj3
  · exfalso
    have hj_eq : a + j * d = 2 ^ n + 1 := hform j hj4 hj6 hj2
    have hi_eq : a + i * d = 2 ^ n + 1 := hform i hi4 hi6 hi_two
    have hij : j * d = i * d := by omega
    exact hne (Nat.eq_of_mul_eq_mul_right hd hij)

/-! ### Elimination of `3 ^ (m - 1) + 2 ^ (n - 1)` for `a + 3 * d` -/

/-- In any strictly increasing length-`7` arithmetic progression of the form `3 ^ x + 2 ^ y` with
`9 ≤ Nat.log 3 (a + 6 * d)`, the fourth largest term `a + 3 * d` cannot equal
`3 ^ (Nat.log 3 (a + 6 * d) - 1) + 2 ^ (Nat.log 2 (a + 6 * d) - 1)`. -/
theorem fourth_ne_three_pred_add_two_pred_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d))
    (hm : 9 ≤ Nat.log 3 (a + 6 * d)) :
    a + 3 * d ≠ 3 ^ (Nat.log 3 (a + 6 * d) - 1) + 2 ^ (Nat.log 2 (a + 6 * d) - 1) := by
  obtain ⟨m, hm_def⟩ : ∃ m, m = Nat.log 3 (a + 6 * d) := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n, n = Nat.log 2 (a + 6 * d) := ⟨_, rfl⟩
  rw [← hm_def, ← hn_def]
  have hm_ge : 9 ≤ m := hm_def ▸ hm
  intro ha4
  obtain ⟨hn, _, h2d, _, _, _, _, _⟩ := ap7_bounds hd hap hm_def hn_def hm_ge
  obtain ⟨_, i, hi4, hi6, hi_eq, hj_dom⟩ := prop2_8_setup hd hap hm_def hn_def hm_ge ha4
  have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by
    simpa only [pow_one] using pow_eq_pow_mul_pow_sub (b := 3) (c := 1) (by omega : 1 ≤ m)
  have h3m2 : 3 ^ (m - 1) = 3 * 3 ^ (m - 2) := by
    rw [show m - 1 = 1 + (m - 2) by omega, pow_add, pow_one]
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    simpa only [pow_one] using pow_eq_pow_mul_pow_sub (b := 2) (c := 1) (by omega : 1 ≤ n)
  have h2n3 : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
    rw [show n - 1 = 2 + (n - 3) by omega, pow_add]; rfl
  have h2n4 : 2 ^ (n - 1) = 8 * 2 ^ (n - 4) := by
    rw [show n - 1 = 3 + (n - 4) by omega, pow_add]; rfl
  have hodd3 : Odd (3 ^ (m - 1)) := (by decide : Odd (3 : ℕ)).pow
  have hmod3_2 : 3 ^ (m - 1) % 2 = 1 := Nat.odd_iff.mp hodd3
  interval_cases i
  · obtain ⟨y₂, hy₂⟩ := isThreeDominated_iff.mp (hj_dom 5 (by decide) (by decide) (by decide))
    have hmid : 4 * 3 ^ (m - 1) + 2 ^ y₂ + 2 ^ (n - 1) = 2 * (2 ^ n + 1) := by omega
    have h4_mod : (4 * 3 ^ (m - 1) + 2 ^ y₂ + 4 * 2 ^ (n - 3)) % 4 =
        (2 * (2 * (4 * 2 ^ (n - 3)) + 1)) % 4 := by
      rw [← h2n3, ← h2n, hmid]
    have hy₂_eq : y₂ = 1 := eq_one_of_two_pow_mod_four_eq_two (by omega)
    rw [hy₂_eq, pow_one] at hmid
    have heq : 4 * 3 ^ (m - 1) = 3 * 2 ^ (n - 1) := by omega
    rw [h3m2, h2n3] at heq
    have hpow_eq : 3 ^ (m - 2) = 2 ^ (n - 3) := by omega
    have hdvd : 3 ∣ 3 ^ (m - 2) := dvd_pow_self 3 (by omega)
    rw [hpow_eq] at hdvd
    exact not_three_dvd_two_pow (n - 3) hdvd
  · obtain ⟨y₃, hy₃⟩ := isThreeDominated_iff.mp (hj_dom 4 (by decide) (by decide) (by decide))
    have h2d_eq : 2 * d + 3 ^ (m - 1) = 2 ^ (n - 1) + 1 := by omega
    have hmod4 : (2 * d + 3 ^ (m - 1)) % 4 = (8 * 2 ^ (n - 4) + 1) % 4 := by
      rw [← h2n4, h2d_eq]
    have h3mod4 : 3 ^ (m - 1) % 4 = 1 := by
      rcases h2d with ⟨k, hk⟩
      rw [hk] at hmod4
      omega
    have h3mod8 := three_pow_mod_eight (m - 1)
    rcases Nat.mod_two_eq_zero_or_one (m - 1) with hm1_par | hm1_par
    · simp only [hm1_par, ↓reduceIte] at h3mod8
      have h8_2d : 8 ∣ 2 * d := by
        have hmod8 : (2 * d + 3 ^ (m - 1)) % 8 = (8 * 2 ^ (n - 4) + 1) % 8 := by
          rw [← h2n4, h2d_eq]
        exact Nat.dvd_of_mod_eq_zero (by omega)
      have h4d : 4 ∣ d := by
        rcases h8_2d with ⟨k, hk⟩
        exact ⟨k, by omega⟩
      have hd_eq : d + 2 ^ (n - 1) = 2 * 3 ^ (m - 1) + 2 ^ y₃ := by omega
      have h4_sum : (2 * 3 ^ (m - 1) + 2 ^ y₃) % 4 = (d + 4 * 2 ^ (n - 3)) % 4 := by
        rw [← h2n3, hd_eq]
      have hy₃_eq : y₃ = 1 := by
        rcases h4d with ⟨k, hk⟩
        rw [hk] at h4_sum
        exact eq_one_of_two_pow_mod_four_eq_two (by omega)
      rw [hy₃_eq, pow_one] at hy₃
      have hmid : 2 ^ (n - 1) - 1 = 5 * 3 ^ (m - 2) := by omega
      have h9_m2 : 9 ∣ 3 ^ (m - 2) :=
        dvd_trans (by decide : 9 ∣ 3 ^ 2) (Nat.pow_dvd_pow 3 (by omega : 2 ≤ m - 2))
      have h9_sub : 9 ∣ 2 ^ (n - 1) - 1 := hmid ▸ dvd_mul_of_dvd_right h9_m2 5
      rcases six_dvd_of_nine_dvd_two_pow_sub_one h9_sub with ⟨k, hk⟩
      have h7_sub : 7 ∣ 2 ^ (n - 1) - 1 := hk ▸ seven_dvd_two_pow_six_mul k
      rw [hmid] at h7_sub
      exact not_seven_dvd_five_mul_three_pow (m - 2) h7_sub
    · simp only [hm1_par, Nat.one_ne_zero, ↓reduceIte] at h3mod8
      omega
  · obtain ⟨y₂, hy₂⟩ := isThreeDominated_iff.mp (hj_dom 5 (by decide) (by decide) (by decide))
    obtain ⟨y₃, hy₃⟩ := isThreeDominated_iff.mp (hj_dom 4 (by decide) (by decide) (by decide))
    have hy₃_pos : 1 ≤ y₃ := one_le_two_exp_of_ap7 hd hap (by decide : 4 < 7) hy₃
    have hy₃_lt : y₃ < y₂ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have h4_y₂ : 4 ∣ 2 ^ y₂ :=
      dvd_trans (by decide : 4 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 (by omega : 2 ≤ y₂))
    have h2d_eq : 2 * d + 2 ^ (n - 1) = 2 * 3 ^ (m - 1) + 2 ^ y₂ := by omega
    have hmod4 : (2 * 3 ^ (m - 1) + 2 ^ y₂) % 4 = (2 * d + 4 * 2 ^ (n - 3)) % 4 := by
      rw [← h2n3, h2d_eq]
    rcases h2d with ⟨kd, hkd⟩
    rcases h4_y₂ with ⟨ky, hky⟩
    rw [hkd, hky] at hmod4
    omega

/-! ### Errata witnesses and repaired inequality for `2`-weak-dominance exclusion -/

/-- Joint satisfiability witness for the published inequalities `239 * 3 ^ (m - 4) < 2 ^ (n + 1)`
and `7 * 2 ^ (n - 2) < 6 * 3 ^ m` at `m = 11`, `n = 19`, `a₁ = 2 ^ 19 + 1`. -/
theorem prop2_8_eq2_4_and_eq2_5_satisfiable :
    ∃ m n a₁ : ℕ, 9 ≤ m ∧ m = Nat.log 3 a₁ ∧ n = Nat.log 2 a₁ ∧ a₁ = 2 ^ n + 1 ∧
      239 * 3 ^ (m - 4) < 2 ^ (n + 1) ∧ 7 * 2 ^ (n - 2) < 6 * 3 ^ m := by
  refine ⟨11, 19, 2 ^ 19 + 1, by decide, ?_, ?_, rfl, by decide, by decide⟩
  · exact (log_eq_of_bounds (by decide) (by decide) (by decide) (by decide)).symm
  · exact (log_eq_of_bounds (by decide) (by decide) (by decide) (by decide)).symm

/-- Joint satisfiability witness for `239 * 3 ^ (m - 4) < 2 ^ (n + 1)` and
`238 * 3 ^ (m - 4) < 2 ^ n`, together with
`5 * (3 ^ (m - 4) + 2 ^ (n - 1)) > 3 * (3 ^ m + 2 ^ (n - 1))` and
`3 * (3 ^ m + 2 ^ 1) < 4 * (3 ^ (m - 4) + 2 ^ (n - 1))`, at `m = 11`, `n = 19`,
`a₁ = 2 ^ 19 + 1`. -/
theorem prop2_8_eq2_4_and_eq2_6_satisfiable :
    ∃ m n a₁ : ℕ, 9 ≤ m ∧ m = Nat.log 3 a₁ ∧ n = Nat.log 2 a₁ ∧ a₁ = 2 ^ n + 1 ∧
      239 * 3 ^ (m - 4) < 2 ^ (n + 1) ∧ 238 * 3 ^ (m - 4) < 2 ^ n ∧
      5 * (3 ^ (m - 4) + 2 ^ (n - 1)) > 3 * (3 ^ m + 2 ^ (n - 1)) ∧
      3 * (3 ^ m + 2 ^ 1) < 4 * (3 ^ (m - 4) + 2 ^ (n - 1)) := by
  refine ⟨11, 19, 2 ^ 19 + 1, by decide, ?_, ?_, rfl, by decide, by decide, by decide, by decide⟩
  · exact (log_eq_of_bounds (by decide) (by decide) (by decide) (by decide)).symm
  · exact (log_eq_of_bounds (by decide) (by decide) (by decide) (by decide)).symm

/-- For `4 ≤ m` and `2 ≤ n`, the inequalities `239 * 3 ^ (m - 4) < 2 ^ (n + 1)` and
`17 * 2 ^ (n - 2) < 6 * 3 ^ m` are incompatible. -/
theorem prop2_8_repaired_ineq_false {m n : ℕ} (hm : 4 ≤ m) (hn : 2 ≤ n)
    (h24 : 239 * 3 ^ (m - 4) < 2 ^ (n + 1)) (h25 : 17 * 2 ^ (n - 2) < 6 * 3 ^ m) : False := by
  have h3pow : 3 ^ m = 81 * 3 ^ (m - 4) := by
    simpa using pow_eq_pow_mul_pow_sub (b := 3) (c := 4) hm
  have h2pow : 2 ^ (n + 1) = 8 * 2 ^ (n - 2) := by
    rw [show n + 1 = 3 + (n - 2) by omega, pow_add]; rfl
  rw [h2pow] at h24
  rw [h3pow] at h25
  have h1 : 17 * (239 * 3 ^ (m - 4)) < 17 * (8 * 2 ^ (n - 2)) :=
    Nat.mul_lt_mul_of_pos_left h24 (by decide)
  have h2 : 8 * (17 * 2 ^ (n - 2)) < 8 * (6 * (81 * 3 ^ (m - 4))) :=
    Nat.mul_lt_mul_of_pos_left h25 (by decide)
  omega

/-! ### Exclusion of `2`-weak and `3`-weak dominance for `a + 3 * d` -/

private lemma prop2_8_eight_dvd_of_four_dvd {a d n x₄ : ℕ} (hn : 14 ≤ n) (h4d : 4 ∣ d)
    (hx₄ : a + 3 * d = 3 ^ x₄ + 2 ^ (n - 1)) (hi_eq : a + 6 * d = 2 ^ n + 1) : 8 ∣ d := by
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    simpa only [pow_one] using pow_eq_pow_mul_pow_sub (b := 2) (c := 1) (by omega : 1 ≤ n)
  have h2n4 : 2 ^ (n - 1) = 8 * 2 ^ (n - 4) := by
    rw [show n - 1 = 3 + (n - 4) by omega, pow_add]; rfl
  have h3d_eq : 3 * d + 3 ^ x₄ = 8 * 2 ^ (n - 4) + 1 := by omega
  have hx₄_mod4 : 3 ^ x₄ % 4 = 1 := by
    rcases h4d with ⟨t, rfl⟩
    omega
  have hx₄_even : x₄ % 2 = 0 := by
    have h3m4' := three_pow_mod_four x₄
    rcases Nat.mod_two_eq_zero_or_one x₄ with hpar | hpar
    · exact hpar
    · simp only [hpar, Nat.one_ne_zero, ↓reduceIte] at h3m4'; omega
  have hx₄_mod8 : 3 ^ x₄ % 8 = 1 := by
    simpa [hx₄_even] using three_pow_mod_eight x₄
  have h8_3d : 8 ∣ 3 * d := Nat.dvd_of_mod_eq_zero (by omega)
  exact (by decide : Nat.Coprime 8 3).dvd_of_dvd_mul_left h8_3d

private lemma prop2_8_y2_ge_sub_four {a d m n x₄ y₂ y₃ : ℕ} (hm : 9 ≤ m) (hn : 14 ≤ n)
    (ha3 : 3 ≤ a) (hx₄_le : x₄ ≤ m - 2) (hx₄ : a + 3 * d = 3 ^ x₄ + 2 ^ (n - 1))
    (hi_eq : a + 6 * d = 2 ^ n + 1) (hy₂ : a + 5 * d = 3 ^ m + 2 ^ y₂)
    (hy₃ : a + 4 * d = 3 ^ m + 2 ^ y₃) : n - 4 ≤ y₂ := by
  by_contra hy₂_lt
  have h3m2 : 3 ^ m = 9 * 3 ^ (m - 2) := by
    simpa using pow_eq_pow_mul_pow_sub (b := 3) (c := 2) (by omega : 2 ≤ m)
  have h2n5 : 2 ^ n = 32 * 2 ^ (n - 5) := by
    simpa using pow_eq_pow_mul_pow_sub (b := 2) (c := 5) (by omega : 5 ≤ n)
  have h2n5_1 : 2 ^ (n - 1) = 16 * 2 ^ (n - 5) := by
    rw [show n - 1 = 4 + (n - 5) by omega, pow_add]; rfl
  have h3x₄_le : 3 ^ x₄ ≤ 3 ^ (m - 2) := Nat.pow_le_pow_right (by decide : 0 < 3) hx₄_le
  have h2y₂_le : 2 ^ y₂ ≤ 2 ^ (n - 5) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : y₂ ≤ n - 5)
  have h1y₃ : 1 ≤ 2 ^ y₃ := Nat.one_le_two_pow
  have h56 : 5 * (2 ^ n + 1) < 6 * (3 ^ m + 2 ^ y₂) := by
    rw [← hi_eq, ← hy₂]
    omega
  have h34 : 3 * (3 ^ m + 2 ^ y₃) < 4 * (3 ^ x₄ + 2 ^ (n - 1)) := by
    rw [← hy₃, ← hx₄]
    omega
  have hineq1 : 154 * 2 ^ (n - 5) < 54 * 3 ^ (m - 2) := by
    rw [h2n5, h3m2] at h56
    omega
  have hineq2 : 23 * 3 ^ (m - 2) < 64 * 2 ^ (n - 5) := by
    rw [h3m2, h2n5_1] at h34
    omega
  have hm1 : 23 * (154 * 2 ^ (n - 5)) < 23 * (54 * 3 ^ (m - 2)) :=
    Nat.mul_lt_mul_of_pos_left hineq1 (by decide)
  have hm2 : 54 * (23 * 3 ^ (m - 2)) < 54 * (64 * 2 ^ (n - 5)) :=
    Nat.mul_lt_mul_of_pos_left hineq2 (by decide)
  omega

private lemma prop2_8_x4_le_sub_four {a d m n x₄ y₂ : ℕ} (hn : 14 ≤ n) (h8_d : 8 ∣ d)
    (hy₂_ge : n - 4 ≤ y₂) (hx₄_le : x₄ ≤ m - 2)
    (hx₄ : a + 3 * d = 3 ^ x₄ + 2 ^ (n - 1)) (hy₂ : a + 5 * d = 3 ^ m + 2 ^ y₂) :
    x₄ ≤ m - 4 := by
  have h16_2y₂ : 16 ∣ 2 ^ y₂ :=
    dvd_trans (by decide : 16 ∣ 2 ^ 4) (Nat.pow_dvd_pow 2 (by omega : 4 ≤ y₂))
  have h16_2d : 16 ∣ 2 * d := dvd_trans (by decide : 16 ∣ 2 * 8) (Nat.mul_dvd_mul_left 2 h8_d)
  have h16_2n1 : 16 ∣ 2 ^ (n - 1) :=
    dvd_trans (by decide : 16 ∣ 2 ^ 4) (Nat.pow_dvd_pow 2 (by omega : 4 ≤ n - 1))
  have h2d_eq : 2 * d + 3 ^ x₄ + 2 ^ (n - 1) = 3 ^ m + 2 ^ y₂ := by omega
  have h16_eq : 3 ^ x₄ % 16 = 3 ^ m % 16 := by
    rcases h16_2d with ⟨k1, hk1⟩
    rcases h16_2n1 with ⟨k2, hk2⟩
    rcases h16_2y₂ with ⟨k3, hk3⟩
    rw [hk1, hk2, hk3] at h2d_eq
    omega
  have hmod4_eq : x₄ % 4 = m % 4 := mod_four_eq_of_three_pow_mod_sixteen_eq h16_eq
  omega

private lemma prop2_8_case3_four_dvd {a d m n x₄ y₂ y₃ : ℕ} (hd : 0 < d) (hm : 9 ≤ m) (hn : 14 ≤ n)
    (ha3 : 3 ≤ a) (h3d : 3 ∣ d) (h4d : 4 ∣ d) (hx₄_le : x₄ ≤ m - 2)
    (hx₄ : a + 3 * d = 3 ^ x₄ + 2 ^ (n - 1))
    (hi_eq : a + 6 * d = 2 ^ n + 1) (hy₂ : a + 5 * d = 3 ^ m + 2 ^ y₂)
    (hy₃ : a + 4 * d = 3 ^ m + 2 ^ y₃) : False := by
  have h8_d : 8 ∣ d := prop2_8_eight_dvd_of_four_dvd hn h4d hx₄ hi_eq
  have hy₂_ge : n - 4 ≤ y₂ :=
    prop2_8_y2_ge_sub_four hm hn ha3 hx₄_le hx₄ hi_eq hy₂ hy₃
  have hx₄_le4 : x₄ ≤ m - 4 := prop2_8_x4_le_sub_four hn h8_d hy₂_ge hx₄_le hx₄ hy₂
  have h24 : 239 * 3 ^ (m - 4) < 2 ^ (n + 1) := by
    have h3m4 : 3 ^ m = 81 * 3 ^ (m - 4) := by
      simpa using pow_eq_pow_mul_pow_sub (b := 3) (c := 4) (by omega : 4 ≤ m)
    have h2n1 : 2 ^ (n + 1) = 4 * 2 ^ (n - 1) := by
      rw [show n + 1 = 2 + (n - 1) by omega, pow_add]; rfl
    have h3x₄_le4 : 3 ^ x₄ ≤ 3 ^ (m - 4) := Nat.pow_le_pow_right (by decide : 0 < 3) hx₄_le4
    have h1y₃ : 1 ≤ 2 ^ y₃ := Nat.one_le_two_pow
    have h34_lt : 3 * (3 ^ m + 2 ^ y₃) < 4 * (3 ^ x₄ + 2 ^ (n - 1)) := by
      rw [← hy₃, ← hx₄]
      omega
    rw [h3m4] at h34_lt
    omega
  have hy₂_gt3 : n - 2 ≤ y₂ := by
    by_contra hy₂_le3
    have h2n_3 : 2 ^ n = 8 * 2 ^ (n - 3) := by
      simpa using pow_eq_pow_mul_pow_sub (b := 2) (c := 3) (by omega : 3 ≤ n)
    have h2n2_3 : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
      rw [show n - 2 = 1 + (n - 3) by omega, pow_add, pow_one]
    have h2y₂_le : 2 ^ y₂ ≤ 2 ^ (n - 3) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : y₂ ≤ n - 3)
    have h56_lt : 5 * (2 ^ n + 1) < 6 * (3 ^ m + 2 ^ y₂) := by
      rw [← hi_eq, ← hy₂]
      omega
    have h25 : 17 * 2 ^ (n - 2) < 6 * 3 ^ m := by omega
    exact prop2_8_repaired_ineq_false (by omega) (by omega) h24 h25
  have hy₂_lt_n : y₂ < n := by
    have hlt : 2 ^ y₂ < 2 ^ n := by
      have h3m1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
      have : a + 5 * d < a + 6 * d := by omega
      omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  rcases (by omega : y₂ = n - 2 ∨ y₂ = n - 1) with rfl | rfl
  · have h2n_2 : 2 ^ n = 4 * 2 ^ (n - 2) := by
      simpa using pow_eq_pow_mul_pow_sub (b := 2) (c := 2) (by omega : 2 ≤ n)
    have h3m_dvd : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
    have hd_3 : d + 3 ^ m = 3 * 2 ^ (n - 2) + 1 := by omega
    rcases h3d with ⟨td, htd⟩
    rcases h3m_dvd with ⟨tm, htm⟩
    rw [htd, htm] at hd_3
    omega
  · have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      simpa only [pow_one] using pow_eq_pow_mul_pow_sub (b := 2) (c := 1) (by omega : 1 ≤ n)
    have hsum_eq : (2 ^ n + 1) + (3 ^ m + 2 ^ y₃) = 2 * (3 ^ m + 2 ^ (n - 1)) := by
      rw [← hi_eq, ← hy₃, ← hy₂]
      omega
    have hsub_eq : 3 ^ m - 1 = 2 ^ y₃ := by omega
    have hm_eq :=
      (Nat.pow_sub_one_eq_two_pow_iff (by decide : 2 ≤ 3) (by omega : 2 ≤ m)).mp hsub_eq
    omega

private lemma prop2_8_case3_not_four_dvd {a d m n x₄ y₂ y₃ : ℕ} (hn : 14 ≤ n)
    (h2d : 2 ∣ d) (hd500 : 500 ≤ d) (h4d : ¬ 4 ∣ d)
    (hx₄ : a + 3 * d = 3 ^ x₄ + 2 ^ (n - 1))
    (hy₂ : a + 5 * d = 3 ^ m + 2 ^ y₂) (hy₃ : a + 4 * d = 3 ^ m + 2 ^ y₃)
    (hy₃_pos : 1 ≤ y₃) (hy₃_lt : y₃ < y₂) : False := by
  have hd_mod4 : d % 4 = 2 := by
    rcases h2d with ⟨k, hk⟩
    omega
  have h2n3 : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
    rw [show n - 1 = 2 + (n - 3) by omega, pow_add]; rfl
  have h2n4 : 2 ^ (n - 1) = 8 * 2 ^ (n - 4) := by
    rw [show n - 1 = 3 + (n - 4) by omega, pow_add]; rfl
  have h4_2y₂ : 4 ∣ 2 ^ y₂ :=
    dvd_trans (by decide : 4 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 (by omega : 2 ≤ y₂))
  have h2d_eq : 2 * d + 3 ^ x₄ + 2 ^ (n - 1) = 3 ^ m + 2 ^ y₂ := by omega
  have h4_eq : 3 ^ x₄ % 4 = 3 ^ m % 4 := by
    rcases h4_2y₂ with ⟨k1, hk1⟩
    rw [hk1, h2n3] at h2d_eq
    omega
  have hpar_eq : x₄ % 2 = m % 2 := by
    have h1 := three_pow_mod_four x₄
    have h2 := three_pow_mod_four m
    rcases Nat.mod_two_eq_zero_or_one x₄ with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one m with hm_p | hm_p
    · exact hx.trans hm_p.symm
    · simp only [hx, hm_p, ↓reduceIte, Nat.one_ne_zero] at h1 h2; omega
    · simp only [hx, hm_p, ↓reduceIte, Nat.one_ne_zero] at h1 h2; omega
    · exact hx.trans hm_p.symm
  have h8_eq : 3 ^ x₄ % 8 = 3 ^ m % 8 := by
    rw [three_pow_mod_eight, three_pow_mod_eight, hpar_eq]
  have hd_eq : d + 3 ^ x₄ + 2 ^ (n - 1) = 3 ^ m + 2 ^ y₃ := by omega
  have hy₃_mod4 : 2 ^ y₃ % 4 = 2 := by
    rw [h2n3] at hd_eq
    omega
  have hy₃_eq : y₃ = 1 := eq_one_of_two_pow_mod_four_eq_two hy₃_mod4
  have hy₂_mod8 : 2 ^ y₂ % 8 = 4 := by
    rw [h2n4] at h2d_eq
    omega
  have hy₂_eq : y₂ = 2 := eq_two_of_two_pow_mod_eight_eq_four hy₂_mod8
  rw [hy₂_eq] at hy₂
  rw [hy₃_eq] at hy₃
  omega

/-- In any strictly increasing length-`7` arithmetic progression of the form `3 ^ x + 2 ^ y` with
`9 ≤ Nat.log 3 (a + 6 * d)`, the fourth largest term `a + 3 * d` is not `2`-weak dominated
relative to `Nat.log 2 (a + 6 * d)`. -/
theorem prop2_8_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d))
    (hm : 9 ≤ Nat.log 3 (a + 6 * d)) :
    ¬ IsTwoWeakDominated (Nat.log 2 (a + 6 * d)) (a + 3 * d) := by
  obtain ⟨m, hm_def⟩ : ∃ m, m = Nat.log 3 (a + 6 * d) := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n, n = Nat.log 2 (a + 6 * d) := ⟨_, rfl⟩
  rw [← hn_def]
  have hm_ge : 9 ≤ m := hm_def ▸ hm
  intro h2w
  obtain ⟨hn, ha3, h2d, h3d, hd500, h3m_le, _, h2n1_lt⟩ :=
    ap7_bounds hd hap hm_def hn_def hm_ge
  obtain ⟨x₄, hx₄⟩ := isTwoWeakDominated_iff.mp h2w
  have hx₄_le_m : x₄ ≤ m := by
    rw [hm_def]
    exact le_log_three_of_three_pow_add_two_pow_le (by omega : 3 ^ x₄ + 2 ^ (n - 1) ≤ a + 6 * d)
      (by omega)
  have hnot3 : ¬ IsThreeDominated m (a + 3 * d) := by
    rw [hm_def]
    exact (prop2_7_fourth_weak_dominated_of_ap7 hd hap hm).1
  have hne_m : x₄ ≠ m := fun hxm ↦ hnot3 (isThreeDominated_iff.mpr ⟨n - 1, by rw [hx₄, hxm]⟩)
  have hne_m1 : x₄ ≠ m - 1 := by
    intro hxm1
    have h4 := fourth_ne_three_pred_add_two_pred_of_ap7 hd hap hm
    rw [← hm_def, ← hn_def] at h4
    exact h4 (by rw [hx₄, hxm1])
  have hx₄_le : x₄ ≤ m - 2 := by omega
  obtain ⟨_, i, hi4, hi6, hi_eq, hj_dom⟩ := prop2_8_setup hd hap hm_def hn_def hm_ge hx₄
  interval_cases i
  · have h3x₄_le : 3 ^ x₄ ≤ 3 ^ (m - 2) := Nat.pow_le_pow_right (by decide : 0 < 3) hx₄_le
    have h3m2 : 3 ^ m = 9 * 3 ^ (m - 2) := by
      simpa using pow_eq_pow_mul_pow_sub (b := 3) (c := 2) (by omega : 2 ≤ m)
    have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      simpa only [pow_one] using pow_eq_pow_mul_pow_sub (b := 2) (c := 1) (by omega : 1 ≤ n)
    have h2n1 : 2 ^ (n + 1) = 4 * 2 ^ (n - 1) := by
      rw [show n + 1 = 2 + (n - 1) by omega, pow_add]; rfl
    have h3m_lt : 3 ^ m < 2 ^ (n + 1) := lt_of_le_of_lt h3m_le h2n1_lt
    omega
  · obtain ⟨y₃, hy₃⟩ := isThreeDominated_iff.mp (hj_dom 4 (by decide) (by decide) (by decide))
    have h3x₄_le : 3 ^ x₄ ≤ 3 ^ (m - 2) := Nat.pow_le_pow_right (by decide : 0 < 3) hx₄_le
    have h3m2 : 3 ^ m = 9 * 3 ^ (m - 2) := by
      simpa using pow_eq_pow_mul_pow_sub (b := 3) (c := 2) (by omega : 2 ≤ m)
    have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      simpa only [pow_one] using pow_eq_pow_mul_pow_sub (b := 2) (c := 1) (by omega : 1 ≤ n)
    have h1y₃ : 1 ≤ 2 ^ y₃ := Nat.one_le_two_pow
    omega
  · obtain ⟨y₂, hy₂⟩ := isThreeDominated_iff.mp (hj_dom 5 (by decide) (by decide) (by decide))
    obtain ⟨y₃, hy₃⟩ := isThreeDominated_iff.mp (hj_dom 4 (by decide) (by decide) (by decide))
    have hy₃_pos : 1 ≤ y₃ := one_le_two_exp_of_ap7 hd hap (by decide : 4 < 7) hy₃
    have hy₃_lt : y₃ < y₂ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    by_cases h4d : 4 ∣ d
    · exact prop2_8_case3_four_dvd hd hm_ge hn ha3 h3d h4d hx₄_le hx₄ hi_eq hy₂ hy₃
    · exact prop2_8_case3_not_four_dvd hn h2d hd500 h4d hx₄ hy₂ hy₃ hy₃_pos hy₃_lt

private lemma prop2_9_y_eq_one {a d m n i₀ y₄ y : ℕ}
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d))
    (hm_def : m = Nat.log 3 (a + 6 * d)) (hn_def : n = Nat.log 2 (a + 6 * d))
    (hm : 9 ≤ m) (hn : 14 ≤ n) (h2d : 2 ∣ d) (hy₄_ge5 : 5 ≤ y₄)
    (hy₄ : a + 3 * d = 3 ^ (m - 1) + 2 ^ y₄) (hi₀4 : 4 ≤ i₀) (hi₀6 : i₀ ≤ 6)
    (hy : a + i₀ * d = 3 ^ m + 2 ^ y) (hy_pos : 1 ≤ y)
    (hi₀_min : ∀ j : ℕ, 4 ≤ j → j < i₀ → ¬ IsThreeDominated m (a + j * d)) : y = 1 := by
  by_contra hy_ne
  have hy2 : 2 ≤ y := by omega
  have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by
    simpa only [pow_one] using pow_eq_pow_mul_pow_sub (b := 3) (c := 1) (by omega : 1 ≤ m)
  have h4_y₄ : 4 ∣ 2 ^ y₄ :=
    dvd_trans (by decide : 4 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 (by omega : 2 ≤ y₄))
  have h8_y₄ : 8 ∣ 2 ^ y₄ :=
    dvd_trans (by decide : 8 ∣ 2 ^ 3) (Nat.pow_dvd_pow 2 (by omega : 3 ≤ y₄))
  have h8_2n : 8 ∣ 2 ^ n :=
    dvd_trans (by decide : 8 ∣ 2 ^ 3) (Nat.pow_dvd_pow 2 (by omega : 3 ≤ n))
  have h4_y : 4 ∣ 2 ^ y :=
    dvd_trans (by decide : 4 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 hy2)
  have hdiff : (i₀ - 3) * d + 2 ^ y₄ = 2 * 3 ^ (m - 1) + 2 ^ y := by
    have hmul : (i₀ - 3) * d + 3 * d = i₀ * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have h3m1_odd : 3 ^ (m - 1) % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow)
  have hmod4_step : ((i₀ - 3) * d) % 4 = 2 := by
    rcases h4_y₄ with ⟨k1, hk1⟩
    rcases h4_y with ⟨k2, hk2⟩
    rw [hk1, hk2] at hdiff
    omega
  have hd_mod4 : d % 4 = 2 := mod_four_eq_two_of_two_dvd_of_mul_mod_four_eq_two h2d hmod4_step
  have h5_dom : IsThreeDominated m (a + 5 * d) ∨ IsTwoDominated n (a + 5 * d) := by
    rw [hm_def, hn_def]
    exact (prop2_2_of_ap7 hap).2
  rcases h5_dom with h5_three | h5_two
  · obtain ⟨y₂, hy₂⟩ := isThreeDominated_iff.mp h5_three
    have hdiff5 : 2 * d + 2 ^ y₄ = 2 * 3 ^ (m - 1) + 2 ^ y₂ := by omega
    have hmod4_y₂ : 2 ^ y₂ % 4 = 2 := by
      rcases h4_y₄ with ⟨k1, hk1⟩
      rcases h2d with ⟨k2, hk2⟩
      rw [hk1, hk2] at hdiff5
      omega
    have hy₂_eq : y₂ = 1 := eq_one_of_two_pow_mod_four_eq_two hmod4_y₂
    have h2_lt : 2 ^ y₂ < 2 ^ y := by
      rw [hy₂_eq, pow_one]
      simpa only [pow_one] using Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 1 < y)
    have hi_gt5 : 5 < i₀ := Nat.lt_of_mul_lt_mul_right (by omega : 5 * d < i₀ * d)
    exact hi₀_min 5 (by decide) hi_gt5 h5_three
  · obtain ⟨x₂, hx₂⟩ := isTwoDominated_iff.mp h5_two
    have hdiff5 : 3 ^ x₂ + 2 ^ n = 3 ^ (m - 1) + 2 ^ y₄ + 2 * d := by omega
    have hmod8 : 3 ^ x₂ % 8 = (3 ^ (m - 1) + 4) % 8 := by
      rcases h8_2n with ⟨k1, hk1⟩
      rcases h8_y₄ with ⟨k2, hk2⟩
      rw [hk1, hk2] at hdiff5
      omega
    have h3x₂_8 := three_pow_mod_eight x₂
    have h3m1_8 := three_pow_mod_eight (m - 1)
    rcases Nat.mod_two_eq_zero_or_one x₂ with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one (m - 1) with hm1 | hm1
    · simp only [hx, ↓reduceIte] at h3x₂_8; simp only [hm1, ↓reduceIte] at h3m1_8; omega
    · simp only [hx, ↓reduceIte] at h3x₂_8
      simp only [hm1, Nat.one_ne_zero, ↓reduceIte] at h3m1_8; omega
    · simp only [hx, Nat.one_ne_zero, ↓reduceIte] at h3x₂_8
      simp only [hm1, ↓reduceIte] at h3m1_8; omega
    · simp only [hx, Nat.one_ne_zero, ↓reduceIte] at h3x₂_8
      simp only [hm1, Nat.one_ne_zero, ↓reduceIte] at h3m1_8
      omega

private lemma prop2_9_other_two_dominated {a d m n i₀ y₄ : ℕ} (hm : 9 ≤ m)
    (hn : 14 ≤ n) (h2d : 2 ∣ d) (hd500 : 500 ≤ d) (hy₄_ge5 : 5 ≤ y₄)
    (hy₄ : a + 3 * d = 3 ^ (m - 1) + 2 ^ y₄) (hi₀4 : 4 ≤ i₀)
    (hy : a + i₀ * d = 3 ^ m + 2)
    (hi₀_min : ∀ j : ℕ, 4 ≤ j → j < i₀ → ¬ IsThreeDominated m (a + j * d))
    (hlead : ∀ j : ℕ, 4 ≤ j → j ≤ 6 →
      IsThreeDominated m (a + j * d) ∨ IsTwoDominated n (a + j * d)) :
    ∀ j : ℕ, 4 ≤ j → j ≤ 6 → j ≠ i₀ → IsTwoDominated n (a + j * d) := by
  have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by
    simpa only [pow_one] using pow_eq_pow_mul_pow_sub (b := 3) (c := 1) (by omega : 1 ≤ m)
  have h4_y₄ : 4 ∣ 2 ^ y₄ :=
    dvd_trans (by decide : 4 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 (by omega : 2 ≤ y₄))
  have h8_y₄ : 8 ∣ 2 ^ y₄ :=
    dvd_trans (by decide : 8 ∣ 2 ^ 3) (Nat.pow_dvd_pow 2 (by omega : 3 ≤ y₄))
  have h8_2n : 8 ∣ 2 ^ n :=
    dvd_trans (by decide : 8 ∣ 2 ^ 3) (Nat.pow_dvd_pow 2 (by omega : 3 ≤ n))
  intro j hj4 hj6 hjne
  rcases hlead j hj4 hj6 with hj3 | hj2
  · exfalso
    have hi_lt_j : i₀ < j := by
      by_contra hle
      exact hi₀_min j hj4 (by omega : j < i₀) hj3
    obtain ⟨yj, hyj⟩ := isThreeDominated_iff.mp hj3
    have h2yj_ge : 502 ≤ 2 ^ yj := by
      have hstep : (j - i₀) * d + (a + i₀ * d) = a + j * d := by
        rw [Nat.add_comm ((j - i₀) * d), Nat.add_assoc, ← Nat.add_mul,
          Nat.add_sub_cancel' hi_lt_j.le]
      have hd_le : d ≤ (j - i₀) * d := Nat.le_mul_of_pos_left d (by omega)
      rw [hy, hyj] at hstep
      omega
    have hyj_ge9 : 9 ≤ yj := by
      by_contra hyj_lt
      have hle256 : 2 ^ yj ≤ 256 :=
        le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : yj ≤ 8))
          (by decide : 2 ^ 8 ≤ 256)
      omega
    have h4_yj : 4 ∣ 2 ^ yj :=
      dvd_trans (by decide : 4 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 (by omega : 2 ≤ yj))
    have h8_yj : 8 ∣ 2 ^ yj :=
      dvd_trans (by decide : 8 ∣ 2 ^ 3) (Nat.pow_dvd_pow 2 (by omega : 3 ≤ yj))
    have hdiff_j : (j - 3) * d + 2 ^ y₄ = 2 * 3 ^ (m - 1) + 2 ^ yj := by
      have hmul : (j - 3) * d + 3 * d = j * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have h3m1_odd : 3 ^ (m - 1) % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow)
    have hmod4_j : ((j - 3) * d) % 4 = 2 := by
      rcases h4_y₄ with ⟨k1, hk1⟩
      rcases h4_yj with ⟨k2, hk2⟩
      rw [hk1, hk2] at hdiff_j
      omega
    have hd_mod4 : d % 4 = 2 := mod_four_eq_two_of_two_dvd_of_mul_mod_four_eq_two h2d hmod4_j
    have hj_eq6 : j = 6 := by
      interval_cases j
      · omega
      · rcases h2d with ⟨k, hk⟩
        rw [hk] at hmod4_j
        omega
      · rfl
    subst hj_eq6
    have hdiff_i₀ : (i₀ - 3) * d + 2 ^ y₄ = 2 * 3 ^ (m - 1) + 2 := by
      have hmul : (i₀ - 3) * d + 3 * d = i₀ * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have h4_i₀ : 4 ∣ 2 * 3 ^ (m - 1) + 2 := Nat.dvd_of_mod_eq_zero (by omega)
    have hmod4_i₀ : ((i₀ - 3) * d) % 4 = 0 := by
      rcases h4_y₄ with ⟨k1, hk1⟩
      rcases h4_i₀ with ⟨k2, hk2⟩
      rw [hk1, hk2] at hdiff_i₀
      omega
    have hi₀_eq5 : i₀ = 5 := by
      interval_cases i₀
      · omega
      · rfl
    subst hi₀_eq5
    have h4_two : IsTwoDominated n (a + 4 * d) :=
      (hlead 4 (by decide) (by decide)).resolve_left (hi₀_min 4 (by decide) (by decide))
    obtain ⟨x₃, hx₃⟩ := isTwoDominated_iff.mp h4_two
    have h2d_eq : 2 * d + 2 ^ y₄ = 2 * 3 ^ (m - 1) + 2 := by omega
    have h3m1_mod4 : 3 ^ (m - 1) % 4 = 1 := by
      rcases h8_y₄ with ⟨k1, hk1⟩
      rw [hk1] at h2d_eq
      omega
    have h3m1_mod8 : 3 ^ (m - 1) % 8 = 1 := by
      have h8 := three_pow_mod_eight (m - 1)
      rcases Nat.mod_two_eq_zero_or_one (m - 1) with hpar | hpar
      · simp only [hpar, ↓reduceIte] at h8; exact h8
      · simp only [hpar, Nat.one_ne_zero, ↓reduceIte] at h8; omega
    have hmid : 3 ^ m + 2 ^ yj + (3 ^ x₃ + 2 ^ n) = 2 * (3 ^ m + 2) := by omega
    have h3x₃_mod8 : 3 ^ x₃ % 8 = 7 := by
      rcases h8_yj with ⟨k1, hk1⟩
      rcases h8_2n with ⟨k2, hk2⟩
      rw [hk1, hk2, h3m] at hmid
      omega
    have h8 := three_pow_mod_eight x₃
    rcases Nat.mod_two_eq_zero_or_one x₃ with hpar | hpar
    · simp only [hpar, ↓reduceIte] at h8; omega
    · simp only [hpar, Nat.one_ne_zero, ↓reduceIte] at h8; omega
  · exact hj2

/-- In any strictly increasing length-`7` arithmetic progression of the form `3 ^ x + 2 ^ y` with
`9 ≤ Nat.log 3 (a + 6 * d)`, the fourth largest term `a + 3 * d` is not `3`-weak dominated
relative to `Nat.log 3 (a + 6 * d)`. -/
theorem prop2_9_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d))
    (hm : 9 ≤ Nat.log 3 (a + 6 * d)) :
    ¬ IsThreeWeakDominated (Nat.log 3 (a + 6 * d)) (a + 3 * d) := by
  obtain ⟨m, hm_def⟩ : ∃ m, m = Nat.log 3 (a + 6 * d) := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n, n = Nat.log 2 (a + 6 * d) := ⟨_, rfl⟩
  rw [← hm_def]
  have hm_ge : 9 ≤ m := hm_def ▸ hm
  intro h3w
  obtain ⟨hn, ha3, h2d, _, hd500, h3m_le, _, _⟩ := ap7_bounds hd hap hm_def hn_def hm_ge
  obtain ⟨y₄, hy₄⟩ := isThreeWeakDominated_iff.mp h3w
  have hy₄_le_n : y₄ ≤ n := by
    rw [hn_def]
    exact le_log_two_of_three_pow_add_two_pow_le (by omega : 3 ^ (m - 1) + 2 ^ y₄ ≤ a + 6 * d)
      (by omega)
  have hnot2 : ¬ IsTwoDominated n (a + 3 * d) := by
    rw [hn_def]
    exact (prop2_7_fourth_weak_dominated_of_ap7 hd hap hm).2.1
  have hne_n : y₄ ≠ n := fun hyn ↦ hnot2 (isTwoDominated_iff.mpr ⟨m - 1, by rw [hy₄, hyn]⟩)
  have hne_n1 : y₄ ≠ n - 1 := by
    intro hyn1
    have h2w := prop2_8_of_ap7 hd hap hm
    rw [← hn_def] at h2w
    exact h2w (isTwoWeakDominated_iff.mpr ⟨m - 1, by rw [hy₄, hyn1]⟩)
  have hy₄_le : y₄ ≤ n - 2 := by omega
  have h2y₄_le : 2 ^ y₄ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide : 0 < 2) hy₄_le
  have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by
    simpa only [pow_one] using pow_eq_pow_mul_pow_sub (b := 3) (c := 1) (by omega : 1 ≤ m)
  have h2n_2 : 2 ^ n = 4 * 2 ^ (n - 2) := by
    simpa using pow_eq_pow_mul_pow_sub (b := 2) (c := 2) (by omega : 2 ≤ n)
  have h2n1_2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [show n - 1 = 1 + (n - 2) by omega, pow_add, pow_one]
  have h3m1_ge : 6561 ≤ 3 ^ (m - 1) :=
    le_trans (by decide : 6561 ≤ 3 ^ 8) (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega))
  have hy₄_ge5 : 5 ≤ y₄ := by
    by_contra hy₄_lt
    have h2y₄_16 : 2 ^ y₄ ≤ 16 :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : y₄ ≤ 4))
        (by decide : 2 ^ 4 ≤ 16)
    have hsum_ge : 3 + 3 * 3 ^ (m - 1) ≤ 2 * (3 ^ (m - 1) + 2 ^ y₄) := by
      have : a + (a + 6 * d) = 2 * (a + 3 * d) := by omega
      omega
    omega
  have hlead : ∀ i : ℕ, 4 ≤ i → i ≤ 6 →
      IsThreeDominated m (a + i * d) ∨ IsTwoDominated n (a + i * d) := by
    rw [hm_def, hn_def]
    exact leading_three_dominated_of_ap7 hd hap (by omega : 6 ≤ Nat.log 3 (a + 6 * d))
  have hex_three : ∃ i₀ : ℕ, 4 ≤ i₀ ∧ i₀ ≤ 6 ∧ IsThreeDominated m (a + i₀ * d) ∧
      ∀ j : ℕ, 4 ≤ j → j < i₀ → ¬ IsThreeDominated m (a + j * d) := by
    by_cases h4 : IsThreeDominated m (a + 4 * d)
    · exact ⟨4, by decide, by decide, h4, fun j hj4 hjlt ↦ by omega⟩
    · by_cases h5 : IsThreeDominated m (a + 5 * d)
      · refine ⟨5, by decide, by decide, h5, fun j hj4 hjlt ↦ ?_⟩
        have hj : j = 4 := by omega
        rwa [hj]
      · have h6 : IsThreeDominated m (a + 6 * d) := by
          by_contra h6n
          have h5_2 := (hlead 5 (by decide) (by decide)).resolve_left h5
          have h4_2 := (hlead 4 (by decide) (by decide)).resolve_left h4
          have h6_2 := (hlead 6 (by decide) (by decide)).resolve_left h6n
          rw [hn_def] at h4_2 h5_2 h6_2
          exact prop2_5_of_ap7 hd ⟨4, 5, 6, by decide, by decide, by decide, by decide,
            h4_2, h5_2, h6_2⟩
        refine ⟨6, by decide, by decide, h6, fun j hj4 hjlt ↦ ?_⟩
        rcases (by omega : j = 4 ∨ j = 5) with rfl | rfl <;> assumption
  obtain ⟨i₀, hi₀4, hi₀6, hi₀_dom, hi₀_min⟩ := hex_three
  obtain ⟨y, hy⟩ := isThreeDominated_iff.mp hi₀_dom
  have hy_pos : 1 ≤ y := one_le_two_exp_of_ap7 hd hap (by omega : i₀ < 7) hy
  have hy_eq : y = 1 :=
    prop2_9_y_eq_one hap hm_def hn_def hm_ge hn h2d hy₄_ge5 hy₄ hi₀4 hi₀6 hy hy_pos hi₀_min
  rw [hy_eq, pow_one] at hy
  have hj_two : ∀ j : ℕ, 4 ≤ j → j ≤ 6 → j ≠ i₀ → IsTwoDominated n (a + j * d) :=
    prop2_9_other_two_dominated hm_ge hn h2d hd500 hy₄_ge5 hy₄ hi₀4 hy hi₀_min hlead
  interval_cases i₀
  · obtain ⟨x₂, hx₂⟩ := isTwoDominated_iff.mp (hj_two 5 (by decide) (by decide) (by decide))
    have h3x₂ : 1 ≤ 3 ^ x₂ := Nat.one_le_pow x₂ 3 (by decide)
    omega
  · obtain ⟨x₃, hx₃⟩ := isTwoDominated_iff.mp (hj_two 4 (by decide) (by decide) (by decide))
    have h3x₃ : 1 ≤ 3 ^ x₃ := Nat.one_le_pow x₃ 3 (by decide)
    omega
  · obtain ⟨x₃, hx₃⟩ := isTwoDominated_iff.mp (hj_two 4 (by decide) (by decide) (by decide))
    have h3x₃ : 1 ≤ 3 ^ x₃ := Nat.one_le_pow x₃ 3 (by decide)
    omega

/-! ### Non-vacuity and concrete sanity checks -/

-- Concrete failure of `17 * 2 ^ (n - 2) < 6 * 3 ^ m` at the witness `(m, n) = (11, 19)` where
-- `239 * 3 ^ (m - 4) < 2 ^ (n + 1)` and `7 * 2 ^ (n - 2) < 6 * 3 ^ m` both hold.
example : 239 * 3 ^ (11 - 4) < 2 ^ (19 + 1) ∧ 7 * 2 ^ (19 - 2) < 6 * 3 ^ 11 ∧
    ¬ 17 * 2 ^ (19 - 2) < 6 * 3 ^ 11 := by
  decide

-- Concrete witness of `IsTwoWeakDominated` and `IsThreeWeakDominated` on a shorter progression
-- `a = 3, d = 1` (`a₁ = 9`, `a₄ = 7 = 3 ^ (2 - 1) + 2 ^ (3 - 1)`).
example : IsTwoWeakDominated (Nat.log 2 9) 7 ∧ IsThreeWeakDominated (Nat.log 3 9) 7 ∧
    7 = 3 ^ (Nat.log 3 9 - 1) + 2 ^ (Nat.log 2 9 - 1) := by
  have hlog3 : Nat.log 3 9 = 2 := log_eq_of_bounds (by decide) (by decide) (by decide) (by decide)
  have hlog2 : Nat.log 2 9 = 3 := log_eq_of_bounds (by decide) (by decide) (by decide) (by decide)
  rw [hlog3, hlog2]
  exact ⟨isTwoWeakDominated_iff.mpr ⟨1, by decide⟩,
    isThreeWeakDominated_iff.mpr ⟨2, by decide⟩, by decide⟩

end Papers.arxiv_2401_14125
