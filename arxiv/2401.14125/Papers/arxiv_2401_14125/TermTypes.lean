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

/-!
# Term-Type Classifications for the Leading Four Terms

Dominance and weak-dominance classifications for the largest four terms
`a₁ = a + 6 * d`, `a₂ = a + 5 * d`, `a₃ = a + 4 * d`, and `a₄ = a + 3 * d` of an arithmetic
progression of integers of the form `3 ^ x + 2 ^ y`, relative to `m = Nat.log 3 (a + 6 * d)` and
`n = Nat.log 2 (a + 6 * d)`.

## Main declarations

* `Papers.arxiv_2401_14125.prop2_1_fourth_term`, `Papers.arxiv_2401_14125.prop2_1_of_ap7`: when
  `2 ≤ Nat.log 3 (a + 6 * d)`, the fourth largest term `a + 3 * d` is `3`-dominated, `3`-weak
  dominated, `2`-weak dominated, or `2`-dominated.
* `Papers.arxiv_2401_14125.prop2_2_second_term`, `Papers.arxiv_2401_14125.prop2_2_first_term`,
  `Papers.arxiv_2401_14125.prop2_2_of_ap7`: the largest two terms `a + 6 * d` and `a + 5 * d` are
  each `3`-dominated or `2`-dominated.
* `Papers.arxiv_2401_14125.prop2_3_third_term`, `Papers.arxiv_2401_14125.prop2_3_of_ap7`: when
  `2 ≤ Nat.log 3 (a + 6 * d)`, the third largest term `a + 4 * d` is `3`-dominated, `2`-dominated,
  or equal to `3 ^ (m - 1) + 2 ^ (n - 1)`.

## Source correspondence

* `On-the-length-of-an-arithmetic-progression.tex`
  (`arXiv:2401.14125v1`):
  * Section 2.2, Proposition 2.5: `Papers.arxiv_2401_14125.prop2_1_fourth_term`,
    `Papers.arxiv_2401_14125.prop2_1_of_ap7`.
  * Section 2.2, Proposition 2.6: `Papers.arxiv_2401_14125.prop2_2_second_term`,
    `Papers.arxiv_2401_14125.prop2_2_first_term`, `Papers.arxiv_2401_14125.prop2_2_of_ap7`.
  * Section 2.2, Proposition 2.7: `Papers.arxiv_2401_14125.prop2_3_third_term`,
    `Papers.arxiv_2401_14125.prop2_3_of_ap7`.
-/

public section

namespace Papers.arxiv_2401_14125

private theorem two_le_log_two_of_two_le_log_three {N : ℕ} (h : 2 ≤ Nat.log 3 N) :
    2 ≤ Nat.log 2 N := by
  have hN : N ≠ 0 := by
    intro h0
    subst h0
    simp at h
  have h9 : 9 ≤ N := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_of_le_log hN h)
  have h3 : 3 ≤ Nat.log 2 N :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (le_trans (by decide : 2 ^ 3 ≤ 9) h9)
  omega

private theorem three_mul_three_pow_pred {m : ℕ} (hm : 1 ≤ m) : 3 * 3 ^ (m - 1) = 3 ^ m := by
  calc
    3 * 3 ^ (m - 1) = 3 ^ (m - 1 + 1) := by rw [pow_succ']
    _ = 3 ^ m := by rw [Nat.sub_add_cancel hm]

private theorem two_mul_two_pow_pred {n : ℕ} (hn : 1 ≤ n) : 2 * 2 ^ (n - 1) = 2 ^ n := by
  calc
    2 * 2 ^ (n - 1) = 2 ^ (n - 1 + 1) := by rw [pow_succ']
    _ = 2 ^ n := by rw [Nat.sub_add_cancel hn]

private theorem nine_mul_three_pow_sub_two {m : ℕ} (hm : 2 ≤ m) : 9 * 3 ^ (m - 2) = 3 ^ m := by
  calc
    9 * 3 ^ (m - 2) = 3 ^ 2 * 3 ^ (m - 2) := rfl
    _ = 3 ^ (2 + (m - 2)) := (pow_add 3 2 (m - 2)).symm
    _ = 3 ^ m := by rw [Nat.add_sub_cancel' hm]

private theorem four_mul_two_pow_sub_two {n : ℕ} (hn : 2 ≤ n) : 4 * 2 ^ (n - 2) = 2 ^ n := by
  calc
    4 * 2 ^ (n - 2) = 2 ^ 2 * 2 ^ (n - 2) := rfl
    _ = 2 ^ (2 + (n - 2)) := (pow_add 2 2 (n - 2)).symm
    _ = 2 ^ n := by rw [Nat.add_sub_cancel' hn]

private theorem six_mul_three_pow_pred_add_two_pow_pred_le {N : ℕ} (hm : 1 ≤ Nat.log 3 N)
    (hn : 1 ≤ Nat.log 2 N) (h2 : 2 ≤ N) :
    6 * (3 ^ (Nat.log 3 N - 1) + 2 ^ (Nat.log 2 N - 1)) ≤ 5 * N := by
  have h3pow := three_mul_three_pow_pred hm
  have h2pow := two_mul_two_pow_pred hn
  have h3le : 3 ^ Nat.log 3 N ≤ N := three_pow_log_le_of_two_le h2
  have h2le : 2 ^ Nat.log 2 N ≤ N := two_pow_log_le_of_two_le h2
  omega

private theorem three_pow_add_two_pow_dominated_of_le {k N : ℕ}
    (hk : IsThreePowAddTwoPow k) (hkN : k ≤ N) (h2N : 2 ≤ N) (hlt : 5 * N < 6 * k) :
    IsThreeDominated (Nat.log 3 N) k ∨ IsTwoDominated (Nat.log 2 N) k := by
  obtain ⟨x, y, hxy⟩ := isThreePowAddTwoPow_iff.mp hk
  have hx_le : x ≤ Nat.log 3 N :=
    le_log_three_of_three_pow_add_two_pow_le (hxy ▸ hkN) (le_trans (by decide : 1 ≤ 2) h2N)
  have hy_le : y ≤ Nat.log 2 N :=
    le_log_two_of_three_pow_add_two_pow_le (hxy ▸ hkN) (le_trans (by decide : 1 ≤ 2) h2N)
  by_cases hx : x = Nat.log 3 N
  · exact Or.inl (isThreeDominated_iff.mpr ⟨y, by rw [hxy, hx]⟩)
  · by_cases hy : y = Nat.log 2 N
    · exact Or.inr (isTwoDominated_iff.mpr ⟨x, by rw [hxy, hy]⟩)
    · exfalso
      have hm : 1 ≤ Nat.log 3 N := by omega
      have hn : 1 ≤ Nat.log 2 N := by omega
      have h3x : 3 ^ x ≤ 3 ^ (Nat.log 3 N - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
      have h2y : 2 ^ y ≤ 2 ^ (Nat.log 2 N - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hbound := six_mul_three_pow_pred_add_two_pow_pred_le hm hn h2N
      omega

private theorem threeDominated_or_twoDominated_of_isThreePowAddTwoPow {k : ℕ}
    (hk : IsThreePowAddTwoPow k) :
    IsThreeDominated (Nat.log 3 k) k ∨ IsTwoDominated (Nat.log 2 k) k :=
  three_pow_add_two_pow_dominated_of_le hk (le_refl k) (two_le_of_isThreePowAddTwoPow hk)
    (by have h2 := two_le_of_isThreePowAddTwoPow hk; omega)

private theorem mul_add_mul_lt_of_pos {a d c₁ c₂ k₁ k₂ : ℕ} (ha : 1 ≤ a) (hd : 0 < d)
    (hk : k₁ < k₂) (hc : k₁ * c₁ < k₂ * c₂) :
    k₁ * (a + c₁ * d) < k₂ * (a + c₂ * d) := by
  have ha' : k₁ * a < k₂ * a := Nat.mul_lt_mul_of_pos_right hk ha
  have hd' : k₁ * c₁ * d < k₂ * c₂ * d := Nat.mul_lt_mul_of_pos_right hc hd
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.add_lt_add ha' hd'

private theorem prop2_1_ineq {a d m n x y : ℕ} (hxy : a + 3 * d = 3 ^ x + 2 ^ y)
    (hx : x ≤ m - 2) (hy : y ≤ n - 2) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h3lt : 3 ^ m < 2 * 2 ^ n) (h2le : 2 ^ n ≤ a + 6 * d)
    (h17_36 : 17 * (a + 6 * d) < 36 * (a + 3 * d)) : False := by
  have h3x : 3 ^ x ≤ 3 ^ (m - 2) := Nat.pow_le_pow_right (by decide : 0 < 3) hx
  have h2y : 2 ^ y ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide : 0 < 2) hy
  have h3pow := nine_mul_three_pow_sub_two hm
  have h2pow := four_mul_two_pow_sub_two hn
  omega

private theorem prop2_3_left_ineq {a d m n x y : ℕ} (hxy : a + 4 * d = 3 ^ x + 2 ^ y)
    (hx : x ≤ m - 2) (hy : y ≤ n - 1) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (h3le : 3 ^ m ≤ a + 6 * d) (h2le : 2 ^ n ≤ a + 6 * d)
    (h11_18 : 11 * (a + 6 * d) < 18 * (a + 4 * d)) : False := by
  have h3x : 3 ^ x ≤ 3 ^ (m - 2) := Nat.pow_le_pow_right (by decide : 0 < 3) hx
  have h2y : 2 ^ y ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hy
  have h3pow := nine_mul_three_pow_sub_two hm
  have h2pow := two_mul_two_pow_pred hn
  omega

private theorem prop2_3_right_ineq {a d m n x y : ℕ} (hxy : a + 4 * d = 3 ^ x + 2 ^ y)
    (hx : x ≤ m - 1) (hy : y ≤ n - 2) (hm : 1 ≤ m) (hn : 2 ≤ n)
    (h3le : 3 ^ m ≤ a + 6 * d) (h2le : 2 ^ n ≤ a + 6 * d)
    (h7_12 : 7 * (a + 6 * d) < 12 * (a + 4 * d)) : False := by
  have h3x : 3 ^ x ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by decide : 0 < 3) hx
  have h2y : 2 ^ y ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide : 0 < 2) hy
  have h3pow := three_mul_three_pow_pred hm
  have h2pow := four_mul_two_pow_sub_two hn
  omega

/-- If `1 ≤ a`, `0 < d`, `2 ≤ Nat.log 3 (a + 6 * d)`, and `a + 3 * d` has the form
`3 ^ x + 2 ^ y`, then `a + 3 * d` is `3`-dominated, `3`-weak dominated, `2`-weak dominated,
or `2`-dominated relative to `Nat.log 3 (a + 6 * d)` and `Nat.log 2 (a + 6 * d)`. -/
theorem prop2_1_fourth_term {a d : ℕ} (ha : 1 ≤ a) (hd : 0 < d)
    (hm : 2 ≤ Nat.log 3 (a + 6 * d)) (ha4 : IsThreePowAddTwoPow (a + 3 * d)) :
    IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + 3 * d) ∨
      IsThreeWeakDominated (Nat.log 3 (a + 6 * d)) (a + 3 * d) ∨
      IsTwoWeakDominated (Nat.log 2 (a + 6 * d)) (a + 3 * d) ∨
      IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + 3 * d) := by
  obtain ⟨x, y, hxy⟩ := isThreePowAddTwoPow_iff.mp ha4
  have h17_36 : 17 * (a + 6 * d) < 36 * (a + 3 * d) :=
    mul_add_mul_lt_of_pos ha hd (by decide) (by decide)
  have h2 : 2 ≤ a + 6 * d := by
    have h7 : 7 ≤ a + 6 * d :=
      Nat.le_trans (by decide : 7 ≤ 1 + 6 * 1) (Nat.add_le_add ha (Nat.mul_le_mul_left 6 hd))
    exact le_trans (by decide : 2 ≤ 7) h7
  have hn : 2 ≤ Nat.log 2 (a + 6 * d) := two_le_log_two_of_two_le_log_three hm
  have h1 : 1 ≤ a + 6 * d := le_trans (by decide : 1 ≤ 2) h2
  have h36 : a + 3 * d ≤ a + 6 * d :=
    Nat.add_le_add_left (Nat.mul_le_mul_right d (by decide : 3 ≤ 6)) a
  have hx_le : x ≤ Nat.log 3 (a + 6 * d) :=
    le_log_three_of_three_pow_add_two_pow_le (hxy ▸ h36) h1
  have hy_le : y ≤ Nat.log 2 (a + 6 * d) :=
    le_log_two_of_three_pow_add_two_pow_le (hxy ▸ h36) h1
  by_cases hx : Nat.log 3 (a + 6 * d) - 1 ≤ x
  · have hx_cases : x = Nat.log 3 (a + 6 * d) ∨ x = Nat.log 3 (a + 6 * d) - 1 := by omega
    rcases hx_cases with hx_eq | hx_eq
    · exact Or.inl (isThreeDominated_iff.mpr ⟨y, by rw [hxy, hx_eq]⟩)
    · exact Or.inr (Or.inl (isThreeWeakDominated_iff.mpr ⟨y, by rw [hxy, hx_eq]⟩))
  · by_cases hy : Nat.log 2 (a + 6 * d) - 1 ≤ y
    · have hy_cases : y = Nat.log 2 (a + 6 * d) - 1 ∨ y = Nat.log 2 (a + 6 * d) := by omega
      rcases hy_cases with hy_eq | hy_eq
      · exact Or.inr (Or.inr (Or.inl (isTwoWeakDominated_iff.mpr ⟨x, by rw [hxy, hy_eq]⟩)))
      · exact Or.inr (Or.inr (Or.inr (isTwoDominated_iff.mpr ⟨x, by rw [hxy, hy_eq]⟩)))
    · exfalso
      have h3lt : 3 ^ Nat.log 3 (a + 6 * d) < 2 * 2 ^ Nat.log 2 (a + 6 * d) := by
        have h3le := three_pow_log_le_of_two_le h2
        have h2lt := lt_two_pow_succ_log_of_two_le h2
        rw [pow_succ'] at h2lt
        exact lt_of_le_of_lt h3le h2lt
      exact prop2_1_ineq hxy (by omega) (by omega) hm hn h3lt
        (two_pow_log_le_of_two_le h2) h17_36

/-- If every term `a + i * d` (`i < 7`) has the form `3 ^ x + 2 ^ y` and
`2 ≤ Nat.log 3 (a + 6 * d)`, then `a + 3 * d` is `3`-dominated, `3`-weak dominated,
`2`-weak dominated, or `2`-dominated relative to `Nat.log 3 (a + 6 * d)` and
`Nat.log 2 (a + 6 * d)`. -/
theorem prop2_1_of_ap7 {a d : ℕ} (hap : ∀ i < 7, IsThreePowAddTwoPow (a + i * d))
    (hm : 2 ≤ Nat.log 3 (a + 6 * d)) :
    IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + 3 * d) ∨
      IsThreeWeakDominated (Nat.log 3 (a + 6 * d)) (a + 3 * d) ∨
      IsTwoWeakDominated (Nat.log 2 (a + 6 * d)) (a + 3 * d) ∨
      IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + 3 * d) := by
  by_cases hd : 0 < d
  · have ha : 1 ≤ a := by
      have ha2 : 2 ≤ a := by simpa using two_le_of_isThreePowAddTwoPow (hap 0 (by decide))
      exact le_trans (by decide : 1 ≤ 2) ha2
    exact prop2_1_fourth_term ha hd hm (hap 3 (by decide))
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    simp only [Nat.mul_zero, Nat.add_zero]
    have ha0 : IsThreePowAddTwoPow a := by simpa using hap 0 (by decide)
    rcases threeDominated_or_twoDominated_of_isThreePowAddTwoPow ha0 with h3 | h2
    · exact Or.inl h3
    · exact Or.inr (Or.inr (Or.inr h2))

/-- If `1 ≤ a`, `0 < d`, and `a + 5 * d` has the form `3 ^ x + 2 ^ y`, then `a + 5 * d` is
`3`-dominated or `2`-dominated relative to `Nat.log 3 (a + 6 * d)` and
`Nat.log 2 (a + 6 * d)`. -/
theorem prop2_2_second_term {a d : ℕ} (ha : 1 ≤ a) (hd : 0 < d)
    (ha2 : IsThreePowAddTwoPow (a + 5 * d)) :
    IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + 5 * d) ∨
      IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + 5 * d) := by
  have hkN : a + 5 * d ≤ a + 6 * d :=
    Nat.add_le_add_left (Nat.mul_le_mul_right d (by decide : 5 ≤ 6)) a
  have h2N : 2 ≤ a + 6 * d := by
    have h2_5d : 2 ≤ a + 5 * d := two_le_of_isThreePowAddTwoPow ha2
    have h3 : 3 ≤ a + 6 * d := by
      have hsum : 2 + 1 ≤ a + 5 * d + d := Nat.add_le_add h2_5d hd
      rwa [show a + 5 * d + d = a + 6 * d from by omega] at hsum
    exact le_trans (by decide : 2 ≤ 3) h3
  have hlt : 5 * (a + 6 * d) < 6 * (a + 5 * d) := by
    have h5a : 5 * a < 6 * a := Nat.mul_lt_mul_of_pos_right (by decide : 5 < 6) ha
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.add_lt_add_right h5a (30 * d)
  exact three_pow_add_two_pow_dominated_of_le ha2 hkN h2N hlt

/-- If `1 ≤ a`, `0 < d`, and `a + 6 * d` has the form `3 ^ x + 2 ^ y`, then `a + 6 * d` is
`3`-dominated or `2`-dominated relative to `Nat.log 3 (a + 6 * d)` and
`Nat.log 2 (a + 6 * d)`. -/
theorem prop2_2_first_term {a d : ℕ} (ha : 1 ≤ a) (hd : 0 < d)
    (ha1 : IsThreePowAddTwoPow (a + 6 * d)) :
    IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + 6 * d) ∨
      IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + 6 * d) := by
  have h7 : 7 ≤ a + 6 * d :=
    Nat.le_trans (by decide : 7 ≤ 1 + 6 * 1) (Nat.add_le_add ha (Nat.mul_le_mul_left 6 hd))
  have h2N : 2 ≤ a + 6 * d := le_trans (by decide : 2 ≤ 7) h7
  have hlt : 5 * (a + 6 * d) < 6 * (a + 6 * d) := by
    have h1 : 1 ≤ a + 6 * d := le_trans (by decide : 1 ≤ 7) h7
    exact Nat.mul_lt_mul_of_pos_right (by decide : 5 < 6) h1
  exact three_pow_add_two_pow_dominated_of_le ha1 (le_refl _) h2N hlt

/-- If every term `a + i * d` (`i < 7`) has the form `3 ^ x + 2 ^ y`, then both `a + 6 * d` and
`a + 5 * d` are `3`-dominated or `2`-dominated relative to `Nat.log 3 (a + 6 * d)` and
`Nat.log 2 (a + 6 * d)`. -/
theorem prop2_2_of_ap7 {a d : ℕ} (hap : ∀ i < 7, IsThreePowAddTwoPow (a + i * d)) :
    (IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + 6 * d) ∨
      IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + 6 * d)) ∧
    (IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + 5 * d) ∨
      IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + 5 * d)) := by
  by_cases hd : 0 < d
  · have ha : 1 ≤ a := by
      have ha2 : 2 ≤ a := by simpa using two_le_of_isThreePowAddTwoPow (hap 0 (by decide))
      exact le_trans (by decide : 1 ≤ 2) ha2
    exact ⟨prop2_2_first_term ha hd (hap 6 (by decide)),
      prop2_2_second_term ha hd (hap 5 (by decide))⟩
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    simp only [Nat.mul_zero, Nat.add_zero]
    have ha0 : IsThreePowAddTwoPow a := by simpa using hap 0 (by decide)
    have hdom := threeDominated_or_twoDominated_of_isThreePowAddTwoPow ha0
    exact ⟨hdom, hdom⟩

/-- If `1 ≤ a`, `0 < d`, `2 ≤ Nat.log 3 (a + 6 * d)`, and `a + 4 * d` has the form
`3 ^ x + 2 ^ y`, then `a + 4 * d` is `3`-dominated, `2`-dominated, or equal to
`3 ^ (Nat.log 3 (a + 6 * d) - 1) + 2 ^ (Nat.log 2 (a + 6 * d) - 1)`. -/
theorem prop2_3_third_term {a d : ℕ} (ha : 1 ≤ a) (hd : 0 < d)
    (hm : 2 ≤ Nat.log 3 (a + 6 * d)) (ha3 : IsThreePowAddTwoPow (a + 4 * d)) :
    IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + 4 * d) ∨
      IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + 4 * d) ∨
      a + 4 * d = 3 ^ (Nat.log 3 (a + 6 * d) - 1) + 2 ^ (Nat.log 2 (a + 6 * d) - 1) := by
  obtain ⟨x, y, hxy⟩ := isThreePowAddTwoPow_iff.mp ha3
  have h11_18 : 11 * (a + 6 * d) < 18 * (a + 4 * d) :=
    mul_add_mul_lt_of_pos ha hd (by decide) (by decide)
  have h7_12 : 7 * (a + 6 * d) < 12 * (a + 4 * d) :=
    mul_add_mul_lt_of_pos ha hd (by decide) (by decide)
  have h2 : 2 ≤ a + 6 * d := by
    have h7 : 7 ≤ a + 6 * d :=
      Nat.le_trans (by decide : 7 ≤ 1 + 6 * 1) (Nat.add_le_add ha (Nat.mul_le_mul_left 6 hd))
    exact le_trans (by decide : 2 ≤ 7) h7
  have hn : 2 ≤ Nat.log 2 (a + 6 * d) := two_le_log_two_of_two_le_log_three hm
  have h1 : 1 ≤ a + 6 * d := le_trans (by decide : 1 ≤ 2) h2
  have h46 : a + 4 * d ≤ a + 6 * d :=
    Nat.add_le_add_left (Nat.mul_le_mul_right d (by decide : 4 ≤ 6)) a
  have hx_le : x ≤ Nat.log 3 (a + 6 * d) :=
    le_log_three_of_three_pow_add_two_pow_le (hxy ▸ h46) h1
  have hy_le : y ≤ Nat.log 2 (a + 6 * d) :=
    le_log_two_of_three_pow_add_two_pow_le (hxy ▸ h46) h1
  by_cases hx : x = Nat.log 3 (a + 6 * d)
  · exact Or.inl (isThreeDominated_iff.mpr ⟨y, by rw [hxy, hx]⟩)
  · by_cases hy : y = Nat.log 2 (a + 6 * d)
    · exact Or.inr (Or.inl (isTwoDominated_iff.mpr ⟨x, by rw [hxy, hy]⟩))
    · right
      right
      have h3le := three_pow_log_le_of_two_le h2
      have h2le := two_pow_log_le_of_two_le h2
      have hx_pred : x = Nat.log 3 (a + 6 * d) - 1 := by
        by_contra hx_ne
        exact prop2_3_left_ineq hxy (by omega) (by omega) hm (by omega) h3le h2le h11_18
      have hy_pred : y = Nat.log 2 (a + 6 * d) - 1 := by
        by_contra hy_ne
        exact prop2_3_right_ineq hxy (by omega) (by omega) (by omega) hn h3le h2le h7_12
      rw [hxy, hx_pred, hy_pred]

/-- If every term `a + i * d` (`i < 7`) has the form `3 ^ x + 2 ^ y` and
`2 ≤ Nat.log 3 (a + 6 * d)`, then `a + 4 * d` is `3`-dominated, `2`-dominated, or equal to
`3 ^ (Nat.log 3 (a + 6 * d) - 1) + 2 ^ (Nat.log 2 (a + 6 * d) - 1)`. -/
theorem prop2_3_of_ap7 {a d : ℕ} (hap : ∀ i < 7, IsThreePowAddTwoPow (a + i * d))
    (hm : 2 ≤ Nat.log 3 (a + 6 * d)) :
    IsThreeDominated (Nat.log 3 (a + 6 * d)) (a + 4 * d) ∨
      IsTwoDominated (Nat.log 2 (a + 6 * d)) (a + 4 * d) ∨
      a + 4 * d = 3 ^ (Nat.log 3 (a + 6 * d) - 1) + 2 ^ (Nat.log 2 (a + 6 * d) - 1) := by
  by_cases hd : 0 < d
  · have ha : 1 ≤ a := by
      have ha2 : 2 ≤ a := by simpa using two_le_of_isThreePowAddTwoPow (hap 0 (by decide))
      exact le_trans (by decide : 1 ≤ 2) ha2
    exact prop2_3_third_term ha hd hm (hap 4 (by decide))
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    simp only [Nat.mul_zero, Nat.add_zero]
    have ha0 : IsThreePowAddTwoPow a := by simpa using hap 0 (by decide)
    rcases threeDominated_or_twoDominated_of_isThreePowAddTwoPow ha0 with h3 | h2
    · exact Or.inl h3
    · exact Or.inr (Or.inl h2)

/-! ### Non-vacuity and benchmark examples -/

-- Joint satisfiability on `a = 1, d = 2` (`a₁ = 13`, `m = 2`, `n = 3`) across all four
-- leading term types (`prop2_1_fourth_term`, `prop2_2_second_term`, `prop2_2_first_term`,
-- `prop2_3_third_term`).
example :
    (IsThreeDominated (Nat.log 3 (1 + 6 * 2)) (1 + 3 * 2) ∨
      IsThreeWeakDominated (Nat.log 3 (1 + 6 * 2)) (1 + 3 * 2) ∨
      IsTwoWeakDominated (Nat.log 2 (1 + 6 * 2)) (1 + 3 * 2) ∨
      IsTwoDominated (Nat.log 2 (1 + 6 * 2)) (1 + 3 * 2)) ∧
    (IsThreeDominated (Nat.log 3 (1 + 6 * 2)) (1 + 5 * 2) ∨
      IsTwoDominated (Nat.log 2 (1 + 6 * 2)) (1 + 5 * 2)) ∧
    (IsThreeDominated (Nat.log 3 (1 + 6 * 2)) (1 + 6 * 2) ∨
      IsTwoDominated (Nat.log 2 (1 + 6 * 2)) (1 + 6 * 2)) ∧
    (IsThreeDominated (Nat.log 3 (1 + 6 * 2)) (1 + 4 * 2) ∨
      IsTwoDominated (Nat.log 2 (1 + 6 * 2)) (1 + 4 * 2) ∨
      1 + 4 * 2 = 3 ^ (Nat.log 3 (1 + 6 * 2) - 1) + 2 ^ (Nat.log 2 (1 + 6 * 2) - 1)) := by
  have hm : 2 ≤ Nat.log 3 (1 + 6 * 2) :=
    Nat.le_log_of_pow_le (by decide : 1 < 3) (by decide : 3 ^ 2 ≤ 1 + 6 * 2)
  exact ⟨prop2_1_fourth_term (by decide) (by decide) hm
      (isThreePowAddTwoPow_iff.mpr ⟨1, 2, by decide⟩),
    prop2_2_second_term (by decide) (by decide) (isThreePowAddTwoPow_iff.mpr ⟨2, 1, by decide⟩),
    prop2_2_first_term (by decide) (by decide) (isThreePowAddTwoPow_iff.mpr ⟨2, 2, by decide⟩),
    prop2_3_third_term (by decide) (by decide) hm (isThreePowAddTwoPow_iff.mpr ⟨0, 3, by decide⟩)⟩

-- Joint satisfiability on `a = 9, d = 2` (`a₁ = 21`, `m = 2`, `n = 4`) for `prop2_2_second_term`
-- and `prop2_3_third_term`.
example :
    (IsThreeDominated (Nat.log 3 (9 + 6 * 2)) (9 + 5 * 2) ∨
      IsTwoDominated (Nat.log 2 (9 + 6 * 2)) (9 + 5 * 2)) ∧
    (IsThreeDominated (Nat.log 3 (9 + 6 * 2)) (9 + 4 * 2) ∨
      IsTwoDominated (Nat.log 2 (9 + 6 * 2)) (9 + 4 * 2) ∨
      9 + 4 * 2 = 3 ^ (Nat.log 3 (9 + 6 * 2) - 1) + 2 ^ (Nat.log 2 (9 + 6 * 2) - 1)) := by
  have hm : 2 ≤ Nat.log 3 (9 + 6 * 2) :=
    Nat.le_log_of_pow_le (by decide : 1 < 3) (by decide : 3 ^ 2 ≤ 9 + 6 * 2)
  exact ⟨prop2_2_second_term (by decide) (by decide)
      (isThreePowAddTwoPow_iff.mpr ⟨1, 4, by decide⟩),
    prop2_3_third_term (by decide) (by decide) hm (isThreePowAddTwoPow_iff.mpr ⟨2, 3, by decide⟩)⟩

-- Concrete witness of the third branch `3 ^ (m - 1) + 2 ^ (n - 1)` in `prop2_3_third_term`
-- on `a = 3, d = 1` (`a₁ = 9`, `a + 4 * d = 7 = 3 ^ 1 + 2 ^ 2`).
example :
    IsThreeDominated (Nat.log 3 (3 + 6 * 1)) (3 + 4 * 1) ∨
      IsTwoDominated (Nat.log 2 (3 + 6 * 1)) (3 + 4 * 1) ∨
      3 + 4 * 1 = 3 ^ (Nat.log 3 (3 + 6 * 1) - 1) + 2 ^ (Nat.log 2 (3 + 6 * 1) - 1) := by
  have hm : 2 ≤ Nat.log 3 (3 + 6 * 1) :=
    Nat.le_log_of_pow_le (by decide : 1 < 3) (by decide : 3 ^ 2 ≤ 3 + 6 * 1)
  exact prop2_3_third_term (by decide) (by decide) hm
    (isThreePowAddTwoPow_iff.mpr ⟨1, 2, by decide⟩)

-- Joint satisfiability of `prop2_1_of_ap7`, `prop2_2_of_ap7`, and `prop2_3_of_ap7` on the
-- constant progression `a = 9, d = 0`.
example :
    (IsThreeDominated (Nat.log 3 (9 + 6 * 0)) (9 + 3 * 0) ∨
      IsThreeWeakDominated (Nat.log 3 (9 + 6 * 0)) (9 + 3 * 0) ∨
      IsTwoWeakDominated (Nat.log 2 (9 + 6 * 0)) (9 + 3 * 0) ∨
      IsTwoDominated (Nat.log 2 (9 + 6 * 0)) (9 + 3 * 0)) ∧
    ((IsThreeDominated (Nat.log 3 (9 + 6 * 0)) (9 + 6 * 0) ∨
        IsTwoDominated (Nat.log 2 (9 + 6 * 0)) (9 + 6 * 0)) ∧
      (IsThreeDominated (Nat.log 3 (9 + 6 * 0)) (9 + 5 * 0) ∨
        IsTwoDominated (Nat.log 2 (9 + 6 * 0)) (9 + 5 * 0))) ∧
    (IsThreeDominated (Nat.log 3 (9 + 6 * 0)) (9 + 4 * 0) ∨
      IsTwoDominated (Nat.log 2 (9 + 6 * 0)) (9 + 4 * 0) ∨
      9 + 4 * 0 = 3 ^ (Nat.log 3 (9 + 6 * 0) - 1) + 2 ^ (Nat.log 2 (9 + 6 * 0) - 1)) := by
  have hap : ∀ i < 7, IsThreePowAddTwoPow (9 + i * 0) :=
    fun i _ ↦ isThreePowAddTwoPow_iff.mpr ⟨0, 3, by simp⟩
  have hm : 2 ≤ Nat.log 3 (9 + 6 * 0) :=
    Nat.le_log_of_pow_le (by decide : 1 < 3) (by decide : 3 ^ 2 ≤ 9 + 6 * 0)
  exact ⟨prop2_1_of_ap7 hap hm, prop2_2_of_ap7 hap, prop2_3_of_ap7 hap hm⟩

end Papers.arxiv_2401_14125
