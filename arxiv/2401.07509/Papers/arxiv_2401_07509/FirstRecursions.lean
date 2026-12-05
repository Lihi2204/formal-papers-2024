module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Vivek Sahai, "On the discrete
   analogues of Appell function $F_3$", arXiv:2401.07509, https://arxiv.org/abs/2401.07509.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07509.Foundations
public import Papers.arxiv_2401_07509.Operators
public import Papers.arxiv_2401_07509.FirstDifferenceEqs

/-!
# Parameter-Shift Recursions and Contiguous Operator Algebra for `ℱ₃⁽¹⁾`

This module formalizes Section 5, Theorem 5.1 (eqs. (5.1)–(5.7) / `\label{e6.1}` ff.) of Dwivedi
and Sahai (`arXiv:2401.07509`, 2024-01-15) and develops the reusable first-order operator algebra
used to derive the 45 differential, 45 difference, and 17 difference–differential recursion
relations in Sections 5–6:

1. **Theorem 5.1 (eqs. (5.1)–(5.7) / `\label{e6.1}` ff.)**: all seven integer parameter-shift
   recursion relations for `a₁ ± s`, `a₂ ± s`, `b₁ ± s`, and `c - s`.
2. **First-order linear operators and pairwise elimination lemmas**: `linEulerOp`
   (`α₀ + α₁ θ + α₂ φ`), `linThetaDiffOp` (`α₀ + (α₁ / k₁) Θ_{t₁} + (α₂ / k₂) Θ_{t₂}`), and
   `linThetaTimeOp` (`α₀ + (α₁ / k) Θ_t`), together with linearity, congruence, commutation, and
   `PP`/`PM`/`MP`/`MM` pairwise combination lemmas.

## Main declarations (in `namespace Papers.arxiv_2401_07509`)

* `discreteF3First_a1_add_nat`, `discreteF3First_a1_sub_nat`, `discreteF3First_a2_add_nat`,
  `discreteF3First_a2_sub_nat`, `discreteF3First_b1_add_nat_shift`, `discreteF3First_b1_sub_nat`,
  `discreteF3First_c_sub_nat`: Theorem 5.1 (all 7 parameter-shift recursion formulas).
* `linEulerOp`, `linThetaDiffOp`, `linThetaTimeOp`: first-order linear combinations of `(θ, φ)`
  and `Θ`.
* `linEulerOp_pair_PP`, `linEulerOp_pair_PM`, `linEulerOp_pair_PM_rev`, `linEulerOp_pair_MP`,
  `linEulerOp_pair_MM`: pairwise elimination lemmas for `(θ, φ)` operators.
* `linThetaDiffOp_pair_PP`, `linThetaDiffOp_pair_PM`, `linThetaDiffOp_pair_PM_rev`,
  `linThetaDiffOp_pair_MP`, `linThetaDiffOp_pair_MM`: pairwise elimination lemmas for
  `(Θ_{t₁}, Θ_{t₂})` operators.
* `linEulerTimeOp_pair_PM`, `linEulerTimeOp_pair_PM_rev`, `linEulerTimeOp_pair_MP`,
  `linEulerTimeOp_pair_PP`, `linEulerTimeOp_pair_MM`, `linThetaTimeOp_pair_PM`: mixed `(θ, φ)`
  and `(1/k) Θ_t` pairwise elimination lemmas.

## Source correspondence

* `main.tex` (`arXiv:2401.07509`, 2024-01-15):
  - Section 5, Theorem 5.1 (`\label{e6.1}`–eq. (5.7)): `discreteF3First_a1_add_nat` through
    `discreteF3First_c_sub_nat`.

## Formalization Notes

None (the terminating regime `t₁ = N₁ : ℕ, t₂ = N₂ : ℕ` reflects the Section 2 convergence
erratum; the typographical omissions `a` vs `a₁` in (5.5) and missing `a₂` in (5.6) are repaired
silently in the Lean statements).
-/

@[expose] public section

noncomputable section

open scoped Nat BigOperators
open Finset

namespace Papers.arxiv_2401_07509

/-! ### 1. Theorem 5.1: Seven Parameter-Shift Recursion Formulae -/

private lemma discreteF3First_symm_a1_b1
    (a₁ a₂ b₁ b₂ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteF3First a₁ a₂ b₁ b₂ c t₁ t₂ k₁ k₂ x y =
      discreteF3First b₁ a₂ a₁ b₂ c t₁ t₂ k₁ k₂ x y := by
  rw [discreteF3First_def, discreteF3First_def]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  simp only [discreteF3FirstTerm_def]
  ring

private lemma discreteF3First_a1_add_one
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    discreteF3First (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      (-1 : ℂ) ^ k₁ * poch (-(N₁ : ℂ)) k₁ * b₁ * x / c *
        discreteF3First (a₁ + 1) a₂ (b₁ + 1) b₂ (c + 1)
          ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y := by
  rw [discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂,
    discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂,
    ← Finset.sum_sub_distrib, Finset.sum_product]
  by_cases hNk : N₁ < k₁
  · simp only [poch_neg_nat_eq_zero_of_lt hNk, mul_zero, zero_mul, zero_div]
    rw [Finset.sum_range_succ']
    have h0 : ∑ n ∈ Finset.range (N₂ + 1),
        (discreteF3FirstTerm (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y (0, n) -
          discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y (0, n)) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      simp [discreteF3FirstTerm_def]
    rw [h0, add_zero]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
    have hlt : N₁ < (m + 1) * k₁ := lt_of_lt_of_le hNk (Nat.le_mul_of_pos_left k₁ (Nat.succ_pos m))
    simp [discreteF3FirstTerm_def, poch_neg_nat_mul_eq_zero hlt]
  · push Not at hNk
    set M₁ : ℕ := N₁ - k₁
    have hM₁_cast : (N₁ : ℂ) - (k₁ : ℂ) = (M₁ : ℂ) := by rw [Nat.cast_sub hNk]
    have hk₁_pos : 1 ≤ k₁ := Nat.pos_of_ne_zero hk₁
    have hM₁_le : M₁ + 1 ≤ N₁ := by omega
    rw [Finset.sum_range_succ']
    have h0 : ∑ n ∈ Finset.range (N₂ + 1),
        (discreteF3FirstTerm (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y (0, n) -
          discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y (0, n)) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      simp [discreteF3FirstTerm_def]
    rw [h0, add_zero]
    have htrunc :
        (∑ m ∈ Finset.range N₁, ∑ n ∈ Finset.range (N₂ + 1),
          (discreteF3FirstTerm (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y (m + 1, n) -
            discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y (m + 1, n))) =
        ∑ m ∈ Finset.range (M₁ + 1), ∑ n ∈ Finset.range (N₂ + 1),
          (discreteF3FirstTerm (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y (m + 1, n) -
            discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y (m + 1, n)) := by
      symm
      refine Finset.sum_subset (Finset.range_mono hM₁_le) fun m _ hm ↦ ?_
      simp only [Finset.mem_range, not_lt] at hm
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hM1 : M₁ + k₁ = N₁ := Nat.sub_add_cancel hNk
      have hlt : N₁ < (m + 1) * k₁ := by nlinarith
      simp [discreteF3FirstTerm_def, poch_neg_nat_mul_eq_zero hlt]
    rw [htrunc, hM₁_cast, discreteF3First_eq_sum_of_nat _ _ _ _ _ M₁ N₂ k₁ k₂ hk₁ hk₂,
      Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [discreteF3FirstTerm_def]
    have hpa : poch (a₁ + 1) (m + 1) - poch a₁ (m + 1) =
        ((m + 1 : ℕ) : ℂ) * poch (a₁ + 1) m := by
      rw [poch_succ_right (a₁ + 1) m, poch_succ_left a₁ m]
      push_cast; ring
    have hpb : poch b₁ (m + 1) = b₁ * poch (b₁ + 1) m := poch_succ_left b₁ m
    have hpc : poch c (m + 1 + n) = c * poch (c + 1) (m + n) := by
      rw [show m + 1 + n = (m + n) + 1 by omega, poch_succ_left]
    have hpt : poch (-(N₁ : ℂ)) ((m + 1) * k₁) =
        poch (-(N₁ : ℂ)) k₁ * poch (-(M₁ : ℂ)) (m * k₁) := by
      rw [show (m + 1) * k₁ = k₁ + m * k₁ by ring, poch_add]
      congr 2
      rw [← hM₁_cast]; ring
    have hpow : (-1 : ℂ) ^ ((m + 1) * k₁) = (-1 : ℂ) ^ k₁ * (-1 : ℂ) ^ (m * k₁) := by
      rw [show (m + 1) * k₁ = k₁ + m * k₁ by ring, pow_add]
    have hfac : (((m + 1)! : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) * (m ! : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpx : x ^ (m + 1) = x * x ^ m := pow_succ' x m
    have hc0 : c ≠ 0 := hc.ne_zero
    have hpc1 : poch (c + 1) (m + n) ≠ 0 := hc.add_one.poch_ne_zero (m + n)
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    set R := poch a₂ n * poch (b₁ + 1) m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
      poch (-(M₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) *
      x ^ m * y ^ n
    have hsplit_lhs :
        poch (a₁ + 1) (m + 1) * poch a₂ n * poch b₁ (m + 1) * poch b₂ n *
            (-1 : ℂ) ^ ((m + 1) * k₁) * poch (-(N₁ : ℂ)) ((m + 1) * k₁) * (-1 : ℂ) ^ (n * k₂) *
            poch (-(N₂ : ℂ)) (n * k₂) /
            (poch c (m + 1 + n) * (((m + 1)! : ℕ) : ℂ) * (n ! : ℂ)) * x ^ (m + 1) * y ^ n -
          poch a₁ (m + 1) * poch a₂ n * poch b₁ (m + 1) * poch b₂ n *
            (-1 : ℂ) ^ ((m + 1) * k₁) * poch (-(N₁ : ℂ)) ((m + 1) * k₁) * (-1 : ℂ) ^ (n * k₂) *
            poch (-(N₂ : ℂ)) (n * k₂) /
            (poch c (m + 1 + n) * (((m + 1)! : ℕ) : ℂ) * (n ! : ℂ)) * x ^ (m + 1) * y ^ n =
        (poch (a₁ + 1) (m + 1) - poch a₁ (m + 1)) * poch b₁ (m + 1) *
          (-1 : ℂ) ^ ((m + 1) * k₁) * poch (-(N₁ : ℂ)) ((m + 1) * k₁) *
          (poch a₂ n * poch b₂ n * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) *
            x ^ (m + 1) * y ^ n) /
          (poch c (m + 1 + n) * (((m + 1)! : ℕ) : ℂ) * (n ! : ℂ)) := by ring
    rw [hsplit_lhs, hpa, hpb, hpc, hpt, hpow, hfac, hpx]
    calc
      ((m + 1 : ℕ) : ℂ) * poch (a₁ + 1) m * (b₁ * poch (b₁ + 1) m) *
            ((-1 : ℂ) ^ k₁ * (-1 : ℂ) ^ (m * k₁)) *
            (poch (-(N₁ : ℂ)) k₁ * poch (-(M₁ : ℂ)) (m * k₁)) *
            (poch a₂ n * poch b₂ n * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) *
              (x * x ^ m) * y ^ n) /
            (c * poch (c + 1) (m + n) * (((m + 1 : ℕ) : ℂ) * (m ! : ℂ)) * (n ! : ℂ))
          = ((m + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ k₁ * poch (-(N₁ : ℂ)) k₁ * b₁ * x *
              poch (a₁ + 1) m * R) /
            (((m + 1 : ℕ) : ℂ) * (c * (poch (c + 1) (m + n) * (m ! : ℂ) * (n ! : ℂ)))) := by
          simp only [R]; ring
      _ = (-1 : ℂ) ^ k₁ * poch (-(N₁ : ℂ)) k₁ * b₁ * x / c *
            (poch (a₁ + 1) m * R / (poch (c + 1) (m + n) * (m ! : ℂ) * (n ! : ℂ))) := by
          field_simp [hc0, hpc1, hm1, hmf, hnf]
      _ = _ := by simp only [R]; ring

/-- Integer parameter-shift recursion for `a₁ + s` in `ℱ₃⁽¹⁾` when `c ∉ -ℕ`, `t₁ = N₁ : ℕ`,
`t₂ = N₂ : ℕ`, and `k₁, k₂ ≠ 0`. -/
theorem discreteF3First_a1_add_nat
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ s : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    discreteF3First (a₁ + s) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y +
        (-1 : ℂ) ^ k₁ * poch (-(N₁ : ℂ)) k₁ * b₁ * x / c *
          ∑ r ∈ Finset.Icc 1 s,
            discreteF3First (a₁ + r) a₂ (b₁ + 1) b₂ (c + 1)
              ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := discreteF3First_a1_add_one (a₁ := a₁ + s) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
      (c := c) (x := x) (y := y) hc N₁ N₂ k₁ k₂ hk₁ hk₂
    have hadd : a₁ + ((s + 1 : ℕ) : ℂ) = a₁ + (s : ℂ) + 1 := by push_cast; ring
    have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem : s + 1 ∉ Finset.Icc 1 s := by simp
    rw [hadd, sub_eq_iff_eq_add.mp hstep, ih, hIcc, Finset.sum_insert hmem, hadd, mul_add]
    ring

/-- Integer parameter-shift recursion for `a₁ - s` in `ℱ₃⁽¹⁾` when `c ∉ -ℕ`, `t₁ = N₁ : ℕ`,
`t₂ = N₂ : ℕ`, and `k₁, k₂ ≠ 0`. -/
theorem discreteF3First_a1_sub_nat
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ s : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    discreteF3First (a₁ - s) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
        (-1 : ℂ) ^ k₁ * poch (-(N₁ : ℂ)) k₁ * b₁ * x / c *
          ∑ r ∈ Finset.range s,
            discreteF3First (a₁ - r) a₂ (b₁ + 1) b₂ (c + 1)
              ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := discreteF3First_a1_add_one (a₁ := a₁ - ((s + 1 : ℕ) : ℂ))
      (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) (c := c) (x := x) (y := y) hc N₁ N₂ k₁ k₂ hk₁ hk₂
    have hadd : a₁ - ((s + 1 : ℕ) : ℂ) + 1 = a₁ - (s : ℂ) := by push_cast; ring
    rw [hadd] at hstep
    rw [Finset.sum_range_succ, mul_add, ← sub_sub, ← ih]
    linear_combination -hstep

/-- Integer parameter-shift recursion for `a₂ + s` in `ℱ₃⁽¹⁾` when `c ∉ -ℕ`, `t₁ = N₁ : ℕ`,
`t₂ = N₂ : ℕ`, and `k₁, k₂ ≠ 0`. -/
theorem discreteF3First_a2_add_nat
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ s : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    discreteF3First a₁ (a₂ + s) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y +
        (-1 : ℂ) ^ k₂ * poch (-(N₂ : ℂ)) k₂ * b₂ * y / c *
          ∑ r ∈ Finset.Icc 1 s,
            discreteF3First a₁ (a₂ + r) b₁ (b₂ + 1) (c + 1)
              (N₁ : ℂ) ((N₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y := by
  rw [discreteF3First_swap, discreteF3First_a1_add_nat hc N₂ N₁ k₂ k₁ s hk₂ hk₁,
    discreteF3First_swap]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ discreteF3First_swap _ _ _ _ _ _ _ _ _ _ _

/-- Integer parameter-shift recursion for `a₂ - s` in `ℱ₃⁽¹⁾` when `c ∉ -ℕ`, `t₁ = N₁ : ℕ`,
`t₂ = N₂ : ℕ`, and `k₁, k₂ ≠ 0`. -/
theorem discreteF3First_a2_sub_nat
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ s : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    discreteF3First a₁ (a₂ - s) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
        (-1 : ℂ) ^ k₂ * poch (-(N₂ : ℂ)) k₂ * b₂ * y / c *
          ∑ r ∈ Finset.range s,
            discreteF3First a₁ (a₂ - r) b₁ (b₂ + 1) (c + 1)
              (N₁ : ℂ) ((N₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y := by
  rw [discreteF3First_swap, discreteF3First_a1_sub_nat hc N₂ N₁ k₂ k₁ s hk₂ hk₁,
    discreteF3First_swap]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ discreteF3First_swap _ _ _ _ _ _ _ _ _ _ _

/-- Integer parameter-shift recursion for `b₁ + s` in `ℱ₃⁽¹⁾` when `c ∉ -ℕ`, `t₁ = N₁ : ℕ`,
`t₂ = N₂ : ℕ`, and `k₁, k₂ ≠ 0`. -/
theorem discreteF3First_b1_add_nat_shift
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ s : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    discreteF3First a₁ a₂ (b₁ + s) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y +
        (-1 : ℂ) ^ k₁ * poch (-(N₁ : ℂ)) k₁ * a₁ * x / c *
          ∑ r ∈ Finset.Icc 1 s,
            discreteF3First (a₁ + 1) a₂ (b₁ + r) b₂ (c + 1)
              ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y := by
  rw [discreteF3First_symm_a1_b1, discreteF3First_a1_add_nat hc N₁ N₂ k₁ k₂ s hk₁ hk₂,
    discreteF3First_symm_a1_b1]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ discreteF3First_symm_a1_b1 _ _ _ _ _ _ _ _ _ _ _

/-- Integer parameter-shift recursion for `b₁ - s` in `ℱ₃⁽¹⁾` when `c ∉ -ℕ`, `t₁ = N₁ : ℕ`,
`t₂ = N₂ : ℕ`, and `k₁, k₂ ≠ 0`. -/
theorem discreteF3First_b1_sub_nat
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ s : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    discreteF3First a₁ a₂ (b₁ - s) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
        (-1 : ℂ) ^ k₁ * poch (-(N₁ : ℂ)) k₁ * a₁ * x / c *
          ∑ r ∈ Finset.range s,
            discreteF3First (a₁ + 1) a₂ (b₁ - r) b₂ (c + 1)
              ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y := by
  rw [discreteF3First_symm_a1_b1, discreteF3First_a1_sub_nat hc N₁ N₂ k₁ k₂ s hk₁ hk₂,
    discreteF3First_symm_a1_b1]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ discreteF3First_symm_a1_b1 _ _ _ _ _ _ _ _ _ _ _

private lemma discreteF3First_c_sub_one_left_piece
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (p.1 : ℂ) * poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
          (-1 : ℂ) ^ (p.1 * k₁) * poch (-(N₁ : ℂ)) (p.1 * k₁) *
          (-1 : ℂ) ^ (p.2 * k₂) * poch (-(N₂ : ℂ)) (p.2 * k₂) /
          (poch (c - 1) (p.1 + p.2) * (c + ((p.1 + p.2 : ℕ) : ℂ) - 1) *
            (p.1 ! : ℂ) * (p.2 ! : ℂ)) * x ^ p.1 * y ^ p.2) =
      (-1 : ℂ) ^ k₁ * poch (-(N₁ : ℂ)) k₁ * a₁ * b₁ * x *
        (discreteF3First (a₁ + 1) a₂ (b₁ + 1) b₂ (c + 1)
          ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y / ((c - 1) * c)) := by
  rw [Finset.sum_product]
  by_cases hNk : N₁ < k₁
  · simp only [poch_neg_nat_eq_zero_of_lt hNk, mul_zero, zero_mul]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, Finset.sum_const_zero, add_zero]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
    have hlt : N₁ < (m + 1) * k₁ := lt_of_lt_of_le hNk (Nat.le_mul_of_pos_left k₁ (Nat.succ_pos m))
    simp [poch_neg_nat_mul_eq_zero hlt]
  · push Not at hNk
    set M₁ : ℕ := N₁ - k₁
    have hM₁_cast : (N₁ : ℂ) - (k₁ : ℂ) = (M₁ : ℂ) := by rw [Nat.cast_sub hNk]
    have hk₁_pos : 1 ≤ k₁ := Nat.pos_of_ne_zero hk₁
    have hM₁_le : M₁ + 1 ≤ N₁ := by omega
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, Finset.sum_const_zero, add_zero]
    have htrunc :
        (∑ m ∈ Finset.range N₁, ∑ n ∈ Finset.range (N₂ + 1),
          ((m + 1 : ℕ) : ℂ) * poch a₁ (m + 1) * poch a₂ n * poch b₁ (m + 1) * poch b₂ n *
            (-1 : ℂ) ^ ((m + 1) * k₁) * poch (-(N₁ : ℂ)) ((m + 1) * k₁) *
            (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
            (poch (c - 1) (m + 1 + n) * (c + ((m + 1 + n : ℕ) : ℂ) - 1) *
              (((m + 1)! : ℕ) : ℂ) * (n ! : ℂ)) * x ^ (m + 1) * y ^ n) =
        ∑ m ∈ Finset.range (M₁ + 1), ∑ n ∈ Finset.range (N₂ + 1),
          ((m + 1 : ℕ) : ℂ) * poch a₁ (m + 1) * poch a₂ n * poch b₁ (m + 1) * poch b₂ n *
            (-1 : ℂ) ^ ((m + 1) * k₁) * poch (-(N₁ : ℂ)) ((m + 1) * k₁) *
            (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
            (poch (c - 1) (m + 1 + n) * (c + ((m + 1 + n : ℕ) : ℂ) - 1) *
              (((m + 1)! : ℕ) : ℂ) * (n ! : ℂ)) * x ^ (m + 1) * y ^ n := by
      symm
      refine Finset.sum_subset (Finset.range_mono hM₁_le) fun m _ hm ↦ ?_
      simp only [Finset.mem_range, not_lt] at hm
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hM1 : M₁ + k₁ = N₁ := Nat.sub_add_cancel hNk
      have hlt : N₁ < (m + 1) * k₁ := by nlinarith
      simp [poch_neg_nat_mul_eq_zero hlt]
    rw [htrunc, hM₁_cast, discreteF3First_eq_sum_of_nat _ _ _ _ _ M₁ N₂ k₁ k₂ hk₁ hk₂,
      Finset.sum_product, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [discreteF3FirstTerm_def]
    have hpa : poch a₁ (m + 1) = a₁ * poch (a₁ + 1) m := poch_succ_left a₁ m
    have hpb : poch b₁ (m + 1) = b₁ * poch (b₁ + 1) m := poch_succ_left b₁ m
    have hpc1_eq : poch (c - 1) (m + 1 + n) * (c + ((m + 1 + n : ℕ) : ℂ) - 1) =
        (c - 1) * c * poch (c + 1) (m + n) := by
      have h1 : poch (c - 1) (m + 1 + n) * (c + ((m + 1 + n : ℕ) : ℂ) - 1) =
          poch (c - 1) (m + 1 + n + 1) := by
        rw [poch_succ_right (c - 1) (m + 1 + n)]
        congr 1; push_cast; ring
      have h2 : poch (c - 1) (m + 1 + n + 1) = (c - 1) * poch c (m + n + 1) := by
        rw [show m + 1 + n + 1 = (m + n + 1) + 1 by omega, poch_succ_left]
        congr 2; ring
      rw [h1, h2, poch_succ_left, mul_assoc]
    have hpt : poch (-(N₁ : ℂ)) ((m + 1) * k₁) =
        poch (-(N₁ : ℂ)) k₁ * poch (-(M₁ : ℂ)) (m * k₁) := by
      rw [show (m + 1) * k₁ = k₁ + m * k₁ by ring, poch_add]
      congr 2
      rw [← hM₁_cast]; ring
    have hpow : (-1 : ℂ) ^ ((m + 1) * k₁) = (-1 : ℂ) ^ k₁ * (-1 : ℂ) ^ (m * k₁) := by
      rw [show (m + 1) * k₁ = k₁ + m * k₁ by ring, pow_add]
    have hfac : (((m + 1)! : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) * (m ! : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpx : x ^ (m + 1) = x * x ^ m := pow_succ' x m
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hc1_ne : c - 1 ≠ 0 := hc1.ne_zero
    have hc0_free : NonPosIntFree c := by simpa using hc1.add_one
    have hc0 : c ≠ 0 := hc0_free.ne_zero
    have hpc1 : poch (c + 1) (m + n) ≠ 0 := hc0_free.add_one.poch_ne_zero (m + n)
    have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    set P : ℂ := poch (c + 1) (m + n) * (m ! : ℂ) * (n ! : ℂ)
    have hP : P ≠ 0 := mul_ne_zero (mul_ne_zero hpc1 hmf) hnf
    set R : ℂ := poch (a₁ + 1) m * poch a₂ n * poch (b₁ + 1) m * poch b₂ n *
      (-1 : ℂ) ^ (m * k₁) * poch (-(M₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) *
      poch (-(N₂ : ℂ)) (n * k₂) * x ^ m * y ^ n
    rw [hpa, hpb, hpc1_eq, hpt, hpow, hfac, hpx]
    calc
      ((m + 1 : ℕ) : ℂ) * (a₁ * poch (a₁ + 1) m) * poch a₂ n * (b₁ * poch (b₁ + 1) m) *
            poch b₂ n * ((-1 : ℂ) ^ k₁ * (-1 : ℂ) ^ (m * k₁)) *
            (poch (-(N₁ : ℂ)) k₁ * poch (-(M₁ : ℂ)) (m * k₁)) * (-1 : ℂ) ^ (n * k₂) *
            poch (-(N₂ : ℂ)) (n * k₂) /
            ((c - 1) * c * poch (c + 1) (m + n) * (((m + 1 : ℕ) : ℂ) * (m ! : ℂ)) * (n ! : ℂ)) *
            (x * x ^ m) * y ^ n
          = ((m + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ k₁ * poch (-(N₁ : ℂ)) k₁ * a₁ * b₁ * x * R) /
              (((m + 1 : ℕ) : ℂ) * (((c - 1) * c) * P)) := by
            simp only [P, R]; ring
      _ = (-1 : ℂ) ^ k₁ * poch (-(N₁ : ℂ)) k₁ * a₁ * b₁ * x * (R / P / ((c - 1) * c)) := by
            field_simp [hc1_ne, hc0, hP, hm1]
      _ = _ := by simp only [P, R]; ring

private lemma poch_sub_one_inv_diff {c : ℂ} (hc1 : NonPosIntFree (c - 1)) (k : ℕ) :
    1 / poch (c - 1) k - 1 / poch c k =
      (k : ℂ) / (poch (c - 1) k * (c + (k : ℂ) - 1)) := by
  have hc0 : NonPosIntFree c := by simpa using hc1.add_one
  have hp1 : poch (c - 1) k ≠ 0 := hc1.poch_ne_zero k
  have hp0 : poch c k ≠ 0 := hc0.poch_ne_zero k
  have hck : c + (k : ℂ) - 1 ≠ 0 := by
    rw [show c + (k : ℂ) - 1 = (c - 1) + (k : ℂ) by ring]
    exact hc1 k
  have hsucc : poch (c - 1) k * (c + (k : ℂ) - 1) = (c - 1) * poch c k := by
    have hL : poch (c - 1) k * (c + (k : ℂ) - 1) = poch (c - 1) (k + 1) := by
      rw [poch_succ_right]; congr 1; ring
    have hR : poch (c - 1) (k + 1) = (c - 1) * poch c k := by
      rw [poch_succ_left]; congr 2; ring
    exact hL.trans hR
  have hc1_ne : c - 1 ≠ 0 := hc1.ne_zero
  rw [div_sub_div _ _ hp1 hp0, div_eq_div_iff (mul_ne_zero hp1 hp0) (mul_ne_zero hp1 hck)]
  have hmul : (1 * poch c k - poch (c - 1) k * 1) * (poch (c - 1) k * (c + (k : ℂ) - 1)) =
      (k : ℂ) * (poch (c - 1) k * poch c k) := by
    apply mul_left_cancel₀ hc1_ne
    calc
      (c - 1) * ((1 * poch c k - poch (c - 1) k * 1) * (poch (c - 1) k * (c + (k : ℂ) - 1)))
          = ((c - 1) * poch c k - (c - 1) * poch (c - 1) k) *
              (poch (c - 1) k * (c + (k : ℂ) - 1)) := by ring
      _ = (poch (c - 1) k * (c + (k : ℂ) - 1) - (c - 1) * poch (c - 1) k) *
              ((c - 1) * poch c k) := by rw [hsucc]
      _ = (c - 1) * ((k : ℂ) * (poch (c - 1) k * poch c k)) := by ring
  exact hmul

private lemma discreteF3First_c_sub_one
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    discreteF3First a₁ a₂ b₁ b₂ (c - 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y +
        (-1 : ℂ) ^ k₁ * poch (-(N₁ : ℂ)) k₁ * a₁ * b₁ * x *
          (discreteF3First (a₁ + 1) a₂ (b₁ + 1) b₂ (c + 1)
            ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y / ((c - 1) * c)) +
        (-1 : ℂ) ^ k₂ * poch (-(N₂ : ℂ)) k₂ * a₂ * b₂ * y *
          (discreteF3First a₁ (a₂ + 1) b₁ (b₂ + 1) (c + 1)
            (N₁ : ℂ) ((N₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y / ((c - 1) * c)) := by
  have hdiff : discreteF3First a₁ a₂ b₁ b₂ (c - 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      (∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (p.1 : ℂ) * poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
          (-1 : ℂ) ^ (p.1 * k₁) * poch (-(N₁ : ℂ)) (p.1 * k₁) *
          (-1 : ℂ) ^ (p.2 * k₂) * poch (-(N₂ : ℂ)) (p.2 * k₂) /
          (poch (c - 1) (p.1 + p.2) * (c + ((p.1 + p.2 : ℕ) : ℂ) - 1) *
            (p.1 ! : ℂ) * (p.2 ! : ℂ)) * x ^ p.1 * y ^ p.2) +
      (∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (p.2 : ℂ) * poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
          (-1 : ℂ) ^ (p.1 * k₁) * poch (-(N₁ : ℂ)) (p.1 * k₁) *
          (-1 : ℂ) ^ (p.2 * k₂) * poch (-(N₂ : ℂ)) (p.2 * k₂) /
          (poch (c - 1) (p.1 + p.2) * (c + ((p.1 + p.2 : ℕ) : ℂ) - 1) *
            (p.1 ! : ℂ) * (p.2 ! : ℂ)) * x ^ p.1 * y ^ p.2) := by
    rw [discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂,
      discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    have hpd := poch_sub_one_inv_diff hc1 (m + n)
    have hp1 : poch (c - 1) (m + n) ≠ 0 := hc1.poch_ne_zero (m + n)
    have hck : c + ((m + n : ℕ) : ℂ) - 1 ≠ 0 := by
      rw [show c + ((m + n : ℕ) : ℂ) - 1 = (c - 1) + ((m + n : ℕ) : ℂ) by ring]
      exact hc1 (m + n)
    have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp only [discreteF3FirstTerm_def]
    have hmn_cast : ((m + n : ℕ) : ℂ) = (m : ℂ) + (n : ℂ) := by push_cast; ring
    calc
      poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
            poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
            (poch (c - 1) (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n -
          poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
            poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
            (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n
          = (1 / poch (c - 1) (m + n) - 1 / poch c (m + n)) *
              (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
                poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
                ((m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) := by ring
      _ = (((m + n : ℕ) : ℂ) / (poch (c - 1) (m + n) * (c + ((m + n : ℕ) : ℂ) - 1))) *
              (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
                poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
                ((m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) := by rw [hpd]
      _ = ((m : ℂ) + (n : ℂ)) / (poch (c - 1) (m + n) * (c + ((m + n : ℕ) : ℂ) - 1)) *
              (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
                poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
                ((m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) := by rw [← hmn_cast]
      _ = _ := by field_simp [hp1, hck, hmf, hnf]
  have hleft := discreteF3First_c_sub_one_left_piece (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
    (x := x) (y := y) hc1 N₁ N₂ k₁ k₂ hk₁ hk₂
  have hright_raw := discreteF3First_c_sub_one_left_piece (a₁ := a₂) (a₂ := a₁) (b₁ := b₂)
    (b₂ := b₁) (x := y) (y := x) hc1 N₂ N₁ k₂ k₁ hk₂ hk₁
  have hright :
      (∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (p.2 : ℂ) * poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
          (-1 : ℂ) ^ (p.1 * k₁) * poch (-(N₁ : ℂ)) (p.1 * k₁) *
          (-1 : ℂ) ^ (p.2 * k₂) * poch (-(N₂ : ℂ)) (p.2 * k₂) /
          (poch (c - 1) (p.1 + p.2) * (c + ((p.1 + p.2 : ℕ) : ℂ) - 1) *
            (p.1 ! : ℂ) * (p.2 ! : ℂ)) * x ^ p.1 * y ^ p.2) =
      (-1 : ℂ) ^ k₂ * poch (-(N₂ : ℂ)) k₂ * a₂ * b₂ * y *
        (discreteF3First a₁ (a₂ + 1) b₁ (b₂ + 1) (c + 1)
          (N₁ : ℂ) ((N₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y / ((c - 1) * c)) := by
    have hcomm :
        (∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
          (p.2 : ℂ) * poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
            (-1 : ℂ) ^ (p.1 * k₁) * poch (-(N₁ : ℂ)) (p.1 * k₁) *
            (-1 : ℂ) ^ (p.2 * k₂) * poch (-(N₂ : ℂ)) (p.2 * k₂) /
            (poch (c - 1) (p.1 + p.2) * (c + ((p.1 + p.2 : ℕ) : ℂ) - 1) *
              (p.1 ! : ℂ) * (p.2 ! : ℂ)) * x ^ p.1 * y ^ p.2) =
        ∑ p ∈ Finset.range (N₂ + 1) ×ˢ Finset.range (N₁ + 1),
          (p.1 : ℂ) * poch a₂ p.1 * poch a₁ p.2 * poch b₂ p.1 * poch b₁ p.2 *
            (-1 : ℂ) ^ (p.1 * k₂) * poch (-(N₂ : ℂ)) (p.1 * k₂) *
            (-1 : ℂ) ^ (p.2 * k₁) * poch (-(N₁ : ℂ)) (p.2 * k₁) /
            (poch (c - 1) (p.1 + p.2) * (c + ((p.1 + p.2 : ℕ) : ℂ) - 1) *
              (p.1 ! : ℂ) * (p.2 ! : ℂ)) * y ^ p.1 * x ^ p.2 := by
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Nat.add_comm m n]
      ring
    rw [hcomm, hright_raw, discreteF3First_swap]
  rw [hleft, hright] at hdiff
  exact sub_eq_iff_eq_add.mp hdiff |>.trans (by ring)

/-- Integer parameter-shift recursion for `c - s` in `ℱ₃⁽¹⁾` when `c - s ∉ -ℕ`, `t₁ = N₁ : ℕ`,
`t₂ = N₂ : ℕ`, and `k₁, k₂ ≠ 0`. -/
theorem discreteF3First_c_sub_nat
    {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ s : ℕ) (hc : NonPosIntFree (c - (s : ℂ)))
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    discreteF3First a₁ a₂ b₁ b₂ (c - (s : ℂ)) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y +
        (-1 : ℂ) ^ k₁ * poch (-(N₁ : ℂ)) k₁ * a₁ * b₁ * x *
          (∑ r ∈ Finset.Icc 1 s,
            discreteF3First (a₁ + 1) a₂ (b₁ + 1) b₂ (c + 2 - (r : ℂ))
              ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y /
              ((c - (r : ℂ)) * (c - (r : ℂ) + 1))) +
        (-1 : ℂ) ^ k₂ * poch (-(N₂ : ℂ)) k₂ * a₂ * b₂ * y *
          (∑ r ∈ Finset.Icc 1 s,
            discreteF3First a₁ (a₂ + 1) b₁ (b₂ + 1) (c + 2 - (r : ℂ))
              (N₁ : ℂ) ((N₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y /
              ((c - (r : ℂ)) * (c - (r : ℂ) + 1))) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hc_s : NonPosIntFree (c - (s : ℂ)) := hc.of_sub_nat (Nat.le_succ s)
    have hcs1 : c - ((s + 1 : ℕ) : ℂ) = (c - (s : ℂ)) - 1 := by push_cast; ring
    have hc1' : NonPosIntFree ((c - (s : ℂ)) - 1) := by rw [← hcs1]; exact hc
    have hstep := discreteF3First_c_sub_one (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
      (c := c - (s : ℂ)) (x := x) (y := y) hc1' N₁ N₂ k₁ k₂ hk₁ hk₂
    have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem : s + 1 ∉ Finset.Icc 1 s := by simp
    have harg1 : (c - (s : ℂ)) + 1 = c + 2 - ((s + 1 : ℕ) : ℂ) := by push_cast; ring
    have harg2 : ((c - (s : ℂ)) - 1) * (c - (s : ℂ)) =
        (c - ((s + 1 : ℕ) : ℂ)) * (c - ((s + 1 : ℕ) : ℂ) + 1) := by push_cast; ring
    rw [hcs1, hstep, ih hc_s, hIcc, Finset.sum_insert hmem, Finset.sum_insert hmem, harg1, harg2]
    ring

/-! ### 2. Linear Operator Helpers `(θ, φ)` and `((1/k₁) Θ_{t₁}, (1/k₂) Θ_{t₂})` -/

/-- Linear first-order Euler differential operator `α₀ + α₁ θ + α₂ φ` where `θ = x ∂_x` and
`φ = y ∂_y`. -/
def linEulerOp (α₀ α₁ α₂ : ℂ) (G : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  α₀ * G x y + α₁ * eulerOp (fun u ↦ G u y) x + α₂ * eulerOp (fun v ↦ G x v) y

/-- Definitional unfolding of `linEulerOp`. -/
theorem linEulerOp_def (α₀ α₁ α₂ : ℂ) (G : ℂ → ℂ → ℂ) (x y : ℂ) :
    linEulerOp α₀ α₁ α₂ G x y =
      α₀ * G x y + α₁ * eulerOp (fun u ↦ G u y) x + α₂ * eulerOp (fun v ↦ G x v) y := rfl

@[simp, grind =]
theorem linEulerOp_apply (α₀ α₁ α₂ : ℂ) (G : ℂ → ℂ → ℂ) (x y : ℂ) :
    linEulerOp α₀ α₁ α₂ G x y =
      α₀ * G x y + α₁ * eulerOp (fun u ↦ G u y) x + α₂ * eulerOp (fun v ↦ G x v) y := rfl

/-- Linear first-order discrete difference operator `α₀ + (α₁ / k₁) Θ_{t₁} + (α₂ / k₂) Θ_{t₂}`. -/
def linThetaDiffOp (α₀ α₁ α₂ : ℂ) (k₁ k₂ : ℕ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) : ℂ :=
  α₀ * G t₁ t₂ +
    α₁ * ((1 / (k₁ : ℂ)) * thetaDiffOp (fun u ↦ G u t₂) t₁) +
    α₂ * ((1 / (k₂ : ℂ)) * thetaDiffOp (fun v ↦ G t₁ v) t₂)

/-- Definitional unfolding of `linThetaDiffOp`. -/
theorem linThetaDiffOp_def (α₀ α₁ α₂ : ℂ) (k₁ k₂ : ℕ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    linThetaDiffOp α₀ α₁ α₂ k₁ k₂ G t₁ t₂ =
      α₀ * G t₁ t₂ +
        α₁ * ((1 / (k₁ : ℂ)) * thetaDiffOp (fun u ↦ G u t₂) t₁) +
        α₂ * ((1 / (k₂ : ℂ)) * thetaDiffOp (fun v ↦ G t₁ v) t₂) := rfl

@[simp, grind =]
theorem linThetaDiffOp_apply (α₀ α₁ α₂ : ℂ) (k₁ k₂ : ℕ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    linThetaDiffOp α₀ α₁ α₂ k₁ k₂ G t₁ t₂ =
      α₀ * G t₁ t₂ +
        α₁ * ((1 / (k₁ : ℂ)) * thetaDiffOp (fun u ↦ G u t₂) t₁) +
        α₂ * ((1 / (k₂ : ℂ)) * thetaDiffOp (fun v ↦ G t₁ v) t₂) := rfl

/-- Linearity of `linEulerOp` under left scalar multiplication. -/
theorem linEulerOp_const_mul (c₀ α₀ α₁ α₂ : ℂ) (G : ℂ → ℂ → ℂ) (x y : ℂ) :
    linEulerOp α₀ α₁ α₂ (fun u v ↦ c₀ * G u v) x y = c₀ * linEulerOp α₀ α₁ α₂ G x y := by
  simp only [linEulerOp_apply, eulerOp_const_mul]
  ring

/-- Pointwise congruence for `linEulerOp`. -/
theorem linEulerOp_congr {G₁ G₂ : ℂ → ℂ → ℂ} (h : ∀ u v : ℂ, G₁ u v = G₂ u v)
    (α₀ α₁ α₂ x y : ℂ) :
    linEulerOp α₀ α₁ α₂ G₁ x y = linEulerOp α₀ α₁ α₂ G₂ x y := by
  have hfn : G₁ = G₂ := funext fun u ↦ funext fun v ↦ h u v
  rw [hfn]

/-- Evaluation of `linEulerOp` on a finite bivariate polynomial. -/
theorem linEulerOp_bivariate_sum (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℂ)
    (α₀ α₁ α₂ x y : ℂ) :
    linEulerOp α₀ α₁ α₂ (fun u v ↦ ∑ p ∈ S, w p * u ^ p.1 * v ^ p.2) x y =
      ∑ p ∈ S, ((α₀ + α₁ * (p.1 : ℂ) + α₂ * (p.2 : ℂ)) * w p) * x ^ p.1 * y ^ p.2 :=
  affineEulerOp_finset_sum_bivariate S w (fun u v ↦ ∑ p ∈ S, w p * u ^ p.1 * v ^ p.2)
    (fun _ _ ↦ rfl) α₀ α₁ α₂ x y

/-- Commutativity of two `linEulerOp` operators on a finite bivariate polynomial. -/
theorem linEulerOp_comm_bivariate_sum (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℂ)
    (G : ℂ → ℂ → ℂ) (hG : ∀ u v : ℂ, G u v = ∑ p ∈ S, w p * u ^ p.1 * v ^ p.2)
    (α₀ α₁ α₂ β₀ β₁ β₂ x y : ℂ) :
    linEulerOp β₀ β₁ β₂ (fun u v ↦ linEulerOp α₀ α₁ α₂ G u v) x y =
      linEulerOp α₀ α₁ α₂ (fun u v ↦ linEulerOp β₀ β₁ β₂ G u v) x y := by
  have hG' : G = fun u v ↦ ∑ p ∈ S, w p * u ^ p.1 * v ^ p.2 :=
    funext fun u ↦ funext fun v ↦ hG u v
  rw [hG']
  have h1 : (fun u v ↦ linEulerOp α₀ α₁ α₂ (fun u' v' ↦ ∑ p ∈ S, w p * u' ^ p.1 * v' ^ p.2) u v) =
      fun u v ↦ ∑ p ∈ S, ((α₀ + α₁ * (p.1 : ℂ) + α₂ * (p.2 : ℂ)) * w p) * u ^ p.1 * v ^ p.2 :=
    funext fun u ↦ funext fun v ↦ linEulerOp_bivariate_sum S w α₀ α₁ α₂ u v
  have h2 : (fun u v ↦ linEulerOp β₀ β₁ β₂ (fun u' v' ↦ ∑ p ∈ S, w p * u' ^ p.1 * v' ^ p.2) u v) =
      fun u v ↦ ∑ p ∈ S, ((β₀ + β₁ * (p.1 : ℂ) + β₂ * (p.2 : ℂ)) * w p) * u ^ p.1 * v ^ p.2 :=
    funext fun u ↦ funext fun v ↦ linEulerOp_bivariate_sum S w β₀ β₁ β₂ u v
  rw [h1, h2, linEulerOp_bivariate_sum, linEulerOp_bivariate_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- Pairwise elimination `(P, P)` for `linEulerOp`: from `c₁ F₁ = L₁ F₀` and `c₂ F₂ = L₂ F₀`,
deduce `c₁ L₂ F₁ - c₂ L₁ F₂ = 0`. -/
theorem linEulerOp_pair_PP {S : Finset (ℕ × ℕ)} {w : ℕ × ℕ → ℂ}
    {F₀ F₁ F₂ : ℂ → ℂ → ℂ} (hF₀ : ∀ u v : ℂ, F₀ u v = ∑ p ∈ S, w p * u ^ p.1 * v ^ p.2)
    {c₁ c₂ α₀ α₁ α₂ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ u v : ℂ, c₁ * F₁ u v = linEulerOp α₀ α₁ α₂ F₀ u v)
    (h2 : ∀ u v : ℂ, c₂ * F₂ u v = linEulerOp β₀ β₁ β₂ F₀ u v) (x y : ℂ) :
    c₁ * linEulerOp β₀ β₁ β₂ F₁ x y - c₂ * linEulerOp α₀ α₁ α₂ F₂ x y = 0 := by
  rw [← linEulerOp_const_mul, linEulerOp_congr h1,
    linEulerOp_comm_bivariate_sum S w F₀ hF₀, ← linEulerOp_congr h2, linEulerOp_const_mul,
    sub_self]

/-- Pairwise elimination `(P, M)` for `linEulerOp`: from `c₁ F₁ = L₁ F₀` and `L₂ F₂ = c₂ F₀`,
deduce `c₁ c₂ F₁ - L₁ (L₂ F₂) = 0`. -/
theorem linEulerOp_pair_PM
    {F₀ F₁ F₂ : ℂ → ℂ → ℂ}
    {c₁ c₂ α₀ α₁ α₂ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ u v : ℂ, c₁ * F₁ u v = linEulerOp α₀ α₁ α₂ F₀ u v)
    (h2 : ∀ u v : ℂ, linEulerOp β₀ β₁ β₂ F₂ u v = c₂ * F₀ u v) (x y : ℂ) :
    c₁ * c₂ * F₁ x y - linEulerOp α₀ α₁ α₂ (fun u v ↦ linEulerOp β₀ β₁ β₂ F₂ u v) x y = 0 := by
  rw [show c₁ * c₂ * F₁ x y = c₂ * (c₁ * F₁ x y) by ring, h1, ← linEulerOp_const_mul,
    linEulerOp_congr h2, sub_self]

/-- Reversed pairwise elimination `(P, M)` for `linEulerOp`: from `c₁ F₁ = L₁ F₀` and
`L₂ F₂ = c₂ F₀`, deduce `c₁ c₂ F₁ - L₂ (L₁ F₂) = 0`. -/
theorem linEulerOp_pair_PM_rev {S : Finset (ℕ × ℕ)} {w : ℕ × ℕ → ℂ}
    {F₀ F₁ F₂ : ℂ → ℂ → ℂ} (hF₂ : ∀ u v : ℂ, F₂ u v = ∑ p ∈ S, w p * u ^ p.1 * v ^ p.2)
    {c₁ c₂ α₀ α₁ α₂ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ u v : ℂ, c₁ * F₁ u v = linEulerOp α₀ α₁ α₂ F₀ u v)
    (h2 : ∀ u v : ℂ, linEulerOp β₀ β₁ β₂ F₂ u v = c₂ * F₀ u v) (x y : ℂ) :
    c₁ * c₂ * F₁ x y - linEulerOp β₀ β₁ β₂ (fun u v ↦ linEulerOp α₀ α₁ α₂ F₂ u v) x y = 0 := by
  rw [← linEulerOp_comm_bivariate_sum S w F₂ hF₂]
  exact linEulerOp_pair_PM h1 h2 x y

/-- Pairwise elimination `(M, P)` for `linEulerOp`: from `L₁ F₁ = c₁ F₀` and `c₂ F₂ = L₂ F₀`,
deduce `L₁ (L₂ F₁) - c₂ c₁ F₂ = 0`. -/
theorem linEulerOp_pair_MP {S : Finset (ℕ × ℕ)} {w : ℕ × ℕ → ℂ}
    {F₀ F₁ F₂ : ℂ → ℂ → ℂ} (hF₁ : ∀ u v : ℂ, F₁ u v = ∑ p ∈ S, w p * u ^ p.1 * v ^ p.2)
    {c₁ c₂ α₀ α₁ α₂ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ u v : ℂ, linEulerOp α₀ α₁ α₂ F₁ u v = c₁ * F₀ u v)
    (h2 : ∀ u v : ℂ, c₂ * F₂ u v = linEulerOp β₀ β₁ β₂ F₀ u v) (x y : ℂ) :
    linEulerOp α₀ α₁ α₂ (fun u v ↦ linEulerOp β₀ β₁ β₂ F₁ u v) x y - c₂ * c₁ * F₂ x y = 0 := by
  rw [linEulerOp_comm_bivariate_sum S w F₁ hF₁, linEulerOp_congr h1, linEulerOp_const_mul,
    ← h2]
  ring

/-- Pairwise elimination `(M, M)` for `linEulerOp`: from `L₁ F₁ = c₁ F₀` and `L₂ F₂ = c₂ F₀`,
deduce `c₂ L₁ F₁ - c₁ L₂ F₂ = 0`. -/
theorem linEulerOp_pair_MM
    {F₀ F₁ F₂ : ℂ → ℂ → ℂ}
    {c₁ c₂ α₀ α₁ α₂ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ u v : ℂ, linEulerOp α₀ α₁ α₂ F₁ u v = c₁ * F₀ u v)
    (h2 : ∀ u v : ℂ, linEulerOp β₀ β₁ β₂ F₂ u v = c₂ * F₀ u v) (x y : ℂ) :
    c₂ * linEulerOp α₀ α₁ α₂ F₁ x y - c₁ * linEulerOp β₀ β₁ β₂ F₂ x y = 0 := by
  rw [h1, h2]
  ring

/-- Linearity of `linThetaDiffOp` under left scalar multiplication. -/
theorem linThetaDiffOp_const_mul (c₀ α₀ α₁ α₂ : ℂ) (k₁ k₂ : ℕ)
    (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    linThetaDiffOp α₀ α₁ α₂ k₁ k₂ (fun u v ↦ c₀ * G u v) t₁ t₂ =
      c₀ * linThetaDiffOp α₀ α₁ α₂ k₁ k₂ G t₁ t₂ := by
  simp only [linThetaDiffOp_apply, thetaDiffOp_apply]
  ring

/-- Natural-number point congruence for `linThetaDiffOp` (at `0`, `t * (...) = 0`; at `M + 1`,
`t - 1 = M`). -/
theorem linThetaDiffOp_congr_nat {G₁ G₂ : ℂ → ℂ → ℂ}
    (h : ∀ M₁ M₂ : ℕ, G₁ (M₁ : ℂ) (M₂ : ℂ) = G₂ (M₁ : ℂ) (M₂ : ℂ))
    (α₀ α₁ α₂ : ℂ) (k₁ k₂ N₁ N₂ : ℕ) :
    linThetaDiffOp α₀ α₁ α₂ k₁ k₂ G₁ (N₁ : ℂ) (N₂ : ℂ) =
      linThetaDiffOp α₀ α₁ α₂ k₁ k₂ G₂ (N₁ : ℂ) (N₂ : ℂ) := by
  simp only [linThetaDiffOp_apply, thetaDiffOp_apply, h N₁ N₂]
  have hL : (N₁ : ℂ) * (G₂ (N₁ : ℂ) (N₂ : ℂ) - G₁ ((N₁ : ℂ) - 1) (N₂ : ℂ)) =
      (N₁ : ℂ) * (G₂ (N₁ : ℂ) (N₂ : ℂ) - G₂ ((N₁ : ℂ) - 1) (N₂ : ℂ)) := by
    cases N₁ with
    | zero => simp
    | succ M₁ =>
      have hcast : ((M₁ + 1 : ℕ) : ℂ) - 1 = (M₁ : ℂ) := by push_cast; ring
      rw [hcast, h M₁ N₂]
  have hR : (N₂ : ℂ) * (G₂ (N₁ : ℂ) (N₂ : ℂ) - G₁ (N₁ : ℂ) ((N₂ : ℂ) - 1)) =
      (N₂ : ℂ) * (G₂ (N₁ : ℂ) (N₂ : ℂ) - G₂ (N₁ : ℂ) ((N₂ : ℂ) - 1)) := by
    cases N₂ with
    | zero => simp
    | succ M₂ =>
      have hcast : ((M₂ + 1 : ℕ) : ℂ) - 1 = (M₂ : ℂ) := by push_cast; ring
      rw [hcast, h N₁ M₂]
  rw [hL, hR]

/-- Commutativity of two `linThetaDiffOp` operators. -/
theorem linThetaDiffOp_comm (α₀ α₁ α₂ β₀ β₁ β₂ : ℂ) (k₁ k₂ : ℕ)
    (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    linThetaDiffOp β₀ β₁ β₂ k₁ k₂ (fun u v ↦ linThetaDiffOp α₀ α₁ α₂ k₁ k₂ G u v) t₁ t₂ =
      linThetaDiffOp α₀ α₁ α₂ k₁ k₂ (fun u v ↦ linThetaDiffOp β₀ β₁ β₂ k₁ k₂ G u v) t₁ t₂ := by
  simp only [linThetaDiffOp_apply, thetaDiffOp_apply]
  ring

/-- Pairwise elimination `(P, P)` for `linThetaDiffOp` on `(ℕ, ℕ)`. -/
theorem linThetaDiffOp_pair_PP
    {F₀ F₁ F₂ : ℂ → ℂ → ℂ} {k₁ k₂ : ℕ} {c₁ c₂ α₀ α₁ α₂ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ M₁ M₂ : ℕ, c₁ * F₁ (M₁ : ℂ) (M₂ : ℂ) =
      linThetaDiffOp α₀ α₁ α₂ k₁ k₂ F₀ (M₁ : ℂ) (M₂ : ℂ))
    (h2 : ∀ M₁ M₂ : ℕ, c₂ * F₂ (M₁ : ℂ) (M₂ : ℂ) =
      linThetaDiffOp β₀ β₁ β₂ k₁ k₂ F₀ (M₁ : ℂ) (M₂ : ℂ))
    (N₁ N₂ : ℕ) :
    c₁ * linThetaDiffOp β₀ β₁ β₂ k₁ k₂ F₁ (N₁ : ℂ) (N₂ : ℂ) -
      c₂ * linThetaDiffOp α₀ α₁ α₂ k₁ k₂ F₂ (N₁ : ℂ) (N₂ : ℂ) = 0 := by
  rw [← linThetaDiffOp_const_mul,
    linThetaDiffOp_congr_nat (G₂ := fun u v ↦ linThetaDiffOp α₀ α₁ α₂ k₁ k₂ F₀ u v) h1,
    linThetaDiffOp_comm,
    linThetaDiffOp_congr_nat (G₁ := fun u v ↦ linThetaDiffOp β₀ β₁ β₂ k₁ k₂ F₀ u v)
      (G₂ := fun u v ↦ c₂ * F₂ u v) (fun M₁ M₂ ↦ (h2 M₁ M₂).symm),
    linThetaDiffOp_const_mul, sub_self]

/-- Pairwise elimination `(P, M)` for `linThetaDiffOp` on `(ℕ, ℕ)`. -/
theorem linThetaDiffOp_pair_PM
    {F₀ F₁ F₂ : ℂ → ℂ → ℂ} {k₁ k₂ : ℕ} {c₁ c₂ α₀ α₁ α₂ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ M₁ M₂ : ℕ, c₁ * F₁ (M₁ : ℂ) (M₂ : ℂ) =
      linThetaDiffOp α₀ α₁ α₂ k₁ k₂ F₀ (M₁ : ℂ) (M₂ : ℂ))
    (h2 : ∀ M₁ M₂ : ℕ, linThetaDiffOp β₀ β₁ β₂ k₁ k₂ F₂ (M₁ : ℂ) (M₂ : ℂ) =
      c₂ * F₀ (M₁ : ℂ) (M₂ : ℂ))
    (N₁ N₂ : ℕ) :
    c₁ * c₂ * F₁ (N₁ : ℂ) (N₂ : ℂ) -
      linThetaDiffOp α₀ α₁ α₂ k₁ k₂ (fun u v ↦ linThetaDiffOp β₀ β₁ β₂ k₁ k₂ F₂ u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 := by
  rw [show c₁ * c₂ * F₁ (N₁ : ℂ) (N₂ : ℂ) = c₂ * (c₁ * F₁ (N₁ : ℂ) (N₂ : ℂ)) by ring, h1,
    ← linThetaDiffOp_const_mul,
    linThetaDiffOp_congr_nat (G₂ := fun u v ↦ c₂ * F₀ u v) h2, sub_self]

/-- Reversed pairwise elimination `(P, M)` for `linThetaDiffOp` on `(ℕ, ℕ)`. -/
theorem linThetaDiffOp_pair_PM_rev
    {F₀ F₁ F₂ : ℂ → ℂ → ℂ} {k₁ k₂ : ℕ} {c₁ c₂ α₀ α₁ α₂ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ M₁ M₂ : ℕ, c₁ * F₁ (M₁ : ℂ) (M₂ : ℂ) =
      linThetaDiffOp α₀ α₁ α₂ k₁ k₂ F₀ (M₁ : ℂ) (M₂ : ℂ))
    (h2 : ∀ M₁ M₂ : ℕ, linThetaDiffOp β₀ β₁ β₂ k₁ k₂ F₂ (M₁ : ℂ) (M₂ : ℂ) =
      c₂ * F₀ (M₁ : ℂ) (M₂ : ℂ))
    (N₁ N₂ : ℕ) :
    c₁ * c₂ * F₁ (N₁ : ℂ) (N₂ : ℂ) -
      linThetaDiffOp β₀ β₁ β₂ k₁ k₂ (fun u v ↦ linThetaDiffOp α₀ α₁ α₂ k₁ k₂ F₂ u v)
        (N₁ : ℂ) (N₂ : ℂ) = 0 := by
  rw [linThetaDiffOp_comm]
  exact linThetaDiffOp_pair_PM h1 h2 N₁ N₂

/-- Pairwise elimination `(M, P)` for `linThetaDiffOp` on `(ℕ, ℕ)`. -/
theorem linThetaDiffOp_pair_MP
    {F₀ F₁ F₂ : ℂ → ℂ → ℂ} {k₁ k₂ : ℕ} {c₁ c₂ α₀ α₁ α₂ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ M₁ M₂ : ℕ, linThetaDiffOp α₀ α₁ α₂ k₁ k₂ F₁ (M₁ : ℂ) (M₂ : ℂ) =
      c₁ * F₀ (M₁ : ℂ) (M₂ : ℂ))
    (h2 : ∀ M₁ M₂ : ℕ, c₂ * F₂ (M₁ : ℂ) (M₂ : ℂ) =
      linThetaDiffOp β₀ β₁ β₂ k₁ k₂ F₀ (M₁ : ℂ) (M₂ : ℂ))
    (N₁ N₂ : ℕ) :
    linThetaDiffOp α₀ α₁ α₂ k₁ k₂ (fun u v ↦ linThetaDiffOp β₀ β₁ β₂ k₁ k₂ F₁ u v)
        (N₁ : ℂ) (N₂ : ℂ) -
      c₂ * c₁ * F₂ (N₁ : ℂ) (N₂ : ℂ) = 0 := by
  rw [linThetaDiffOp_comm,
    linThetaDiffOp_congr_nat (G₂ := fun u v ↦ c₁ * F₀ u v) h1,
    linThetaDiffOp_const_mul, ← h2]
  ring

/-- Pairwise elimination `(M, M)` for `linThetaDiffOp` on `(ℕ, ℕ)`. -/
theorem linThetaDiffOp_pair_MM
    {F₀ F₁ F₂ : ℂ → ℂ → ℂ} {k₁ k₂ : ℕ} {c₁ c₂ α₀ α₁ α₂ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ M₁ M₂ : ℕ, linThetaDiffOp α₀ α₁ α₂ k₁ k₂ F₁ (M₁ : ℂ) (M₂ : ℂ) =
      c₁ * F₀ (M₁ : ℂ) (M₂ : ℂ))
    (h2 : ∀ M₁ M₂ : ℕ, linThetaDiffOp β₀ β₁ β₂ k₁ k₂ F₂ (M₁ : ℂ) (M₂ : ℂ) =
      c₂ * F₀ (M₁ : ℂ) (M₂ : ℂ))
    (N₁ N₂ : ℕ) :
    c₂ * linThetaDiffOp α₀ α₁ α₂ k₁ k₂ F₁ (N₁ : ℂ) (N₂ : ℂ) -
      c₁ * linThetaDiffOp β₀ β₁ β₂ k₁ k₂ F₂ (N₁ : ℂ) (N₂ : ℂ) = 0 := by
  rw [h1, h2]
  ring

/-- Single-parameter discrete Euler difference operator `α₀ + (α₁ / k) Θ_t` acting on `G t x y`. -/
def linThetaTimeOp (α₀ α₁ : ℂ) (k : ℕ) (G : ℂ → ℂ → ℂ → ℂ) (t x y : ℂ) : ℂ :=
  α₀ * G t x y + α₁ * ((1 / (k : ℂ)) * thetaDiffOp (fun u ↦ G u x y) t)

/-- Definitional unfolding of `linThetaTimeOp`. -/
theorem linThetaTimeOp_def (α₀ α₁ : ℂ) (k : ℕ) (G : ℂ → ℂ → ℂ → ℂ) (t x y : ℂ) :
    linThetaTimeOp α₀ α₁ k G t x y =
      α₀ * G t x y + α₁ * ((1 / (k : ℂ)) * thetaDiffOp (fun u ↦ G u x y) t) := rfl

@[simp, grind =]
theorem linThetaTimeOp_apply (α₀ α₁ : ℂ) (k : ℕ) (G : ℂ → ℂ → ℂ → ℂ) (t x y : ℂ) :
    linThetaTimeOp α₀ α₁ k G t x y =
      α₀ * G t x y + α₁ * ((1 / (k : ℂ)) * thetaDiffOp (fun u ↦ G u x y) t) := rfl

private lemma linThetaTimeOp_const_mul (c₀ α₀ α₁ : ℂ) (k : ℕ)
    (G : ℂ → ℂ → ℂ → ℂ) (t x y : ℂ) :
    linThetaTimeOp α₀ α₁ k (fun s u v ↦ c₀ * G s u v) t x y =
      c₀ * linThetaTimeOp α₀ α₁ k G t x y := by
  simp only [linThetaTimeOp_apply, thetaDiffOp_apply]
  ring

private lemma linThetaTimeOp_congr_nat {G₁ G₂ : ℂ → ℂ → ℂ → ℂ}
    (h : ∀ M : ℕ, ∀ u v : ℂ, G₁ (M : ℂ) u v = G₂ (M : ℂ) u v)
    (α₀ α₁ : ℂ) (k N : ℕ) (x y : ℂ) :
    linThetaTimeOp α₀ α₁ k G₁ (N : ℂ) x y = linThetaTimeOp α₀ α₁ k G₂ (N : ℂ) x y := by
  simp only [linThetaTimeOp_apply, thetaDiffOp_apply, h N x y]
  have hdiff : (N : ℂ) * (G₂ (N : ℂ) x y - G₁ ((N : ℂ) - 1) x y) =
      (N : ℂ) * (G₂ (N : ℂ) x y - G₂ ((N : ℂ) - 1) x y) := by
    cases N with
    | zero => simp
    | succ M =>
      have hcast : ((M + 1 : ℕ) : ℂ) - 1 = (M : ℂ) := by push_cast; ring
      rw [hcast, h M x y]
  rw [hdiff]

private lemma linThetaTimeOp_comm_bivariate_sum (S : Finset (ℕ × ℕ)) (w : ℕ → ℕ × ℕ → ℂ)
    (G : ℂ → ℂ → ℂ → ℂ)
    (hG : ∀ M : ℕ, ∀ u v : ℂ, G (M : ℂ) u v = ∑ p ∈ S, w M p * u ^ p.1 * v ^ p.2)
    (α₀ α₁ : ℂ) (k : ℕ) (β₀ β₁ β₂ : ℂ) (N : ℕ) (x y : ℂ) :
    linThetaTimeOp α₀ α₁ k (fun s u v ↦ linEulerOp β₀ β₁ β₂ (G s) u v) (N : ℂ) x y =
      linEulerOp β₀ β₁ β₂ (fun u v ↦ linThetaTimeOp α₀ α₁ k G (N : ℂ) u v) x y := by
  cases N with
  | zero =>
    simp only [Nat.cast_zero]
    have hL : linThetaTimeOp α₀ α₁ k (fun s u v ↦ linEulerOp β₀ β₁ β₂ (G s) u v) 0 x y =
        α₀ * linEulerOp β₀ β₁ β₂ (G 0) x y := by
      simp [linThetaTimeOp_apply, thetaDiffOp_apply]
    have hR : (fun u v ↦ linThetaTimeOp α₀ α₁ k G 0 u v) = fun u v ↦ α₀ * G 0 u v := by
      ext u v; simp [linThetaTimeOp_apply, thetaDiffOp_apply]
    rw [hL, hR, linEulerOp_const_mul]
  | succ M =>
    have hcast : ((M + 1 : ℕ) : ℂ) - 1 = (M : ℂ) := by push_cast; ring
    let γ : ℂ := α₁ * ((1 / (k : ℂ)) * ((M + 1 : ℕ) : ℂ))
    have hL : linThetaTimeOp α₀ α₁ k (fun s u v ↦ linEulerOp β₀ β₁ β₂ (G s) u v)
          ((M + 1 : ℕ) : ℂ) x y =
        (α₀ + γ) * linEulerOp β₀ β₁ β₂ (G ((M + 1 : ℕ) : ℂ)) x y -
          γ * linEulerOp β₀ β₁ β₂ (G (M : ℂ)) x y := by
      simp only [linThetaTimeOp_apply, thetaDiffOp_apply, hcast, γ]
      ring
    have hRfn : (fun u v ↦ linThetaTimeOp α₀ α₁ k G ((M + 1 : ℕ) : ℂ) u v) =
        fun u v ↦ ∑ p ∈ S, ((α₀ + γ) * w (M + 1) p - γ * w M p) * u ^ p.1 * v ^ p.2 := by
      ext u v
      simp only [linThetaTimeOp_apply, thetaDiffOp_apply, hcast, γ, hG (M + 1) u v, hG M u v]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hL, hRfn, linEulerOp_bivariate_sum]
    have hG1 : (G ((M + 1 : ℕ) : ℂ)) = fun u v ↦ ∑ p ∈ S, w (M + 1) p * u ^ p.1 * v ^ p.2 :=
      funext fun u ↦ funext fun v ↦ hG (M + 1) u v
    have hG0 : (G (M : ℂ)) = fun u v ↦ ∑ p ∈ S, w M p * u ^ p.1 * v ^ p.2 :=
      funext fun u ↦ funext fun v ↦ hG M u v
    rw [hG1, hG0, linEulerOp_bivariate_sum, linEulerOp_bivariate_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring

/-- Mixed elimination `(P_euler, M_time)`: from `c₁ F₁ = linEulerOp β₀ β₁ β₂ F₀` and
`linThetaTimeOp α₀ α₁ k F₂ = c₂ F₀`, deduce `c₁ c₂ F₁ - linEulerOp (linThetaTimeOp F₂) = 0`. -/
theorem linEulerTimeOp_pair_PM
    {F₀ F₁ F₂ : ℂ → ℂ → ℂ → ℂ} {k : ℕ} {c₁ c₂ α₀ α₁ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ M : ℕ, ∀ u v : ℂ, c₁ * F₁ (M : ℂ) u v = linEulerOp β₀ β₁ β₂ (F₀ (M : ℂ)) u v)
    (h2 : ∀ M : ℕ, ∀ u v : ℂ, linThetaTimeOp α₀ α₁ k F₂ (M : ℂ) u v = c₂ * F₀ (M : ℂ) u v)
    (N : ℕ) (x y : ℂ) :
    c₁ * c₂ * F₁ (N : ℂ) x y -
      linEulerOp β₀ β₁ β₂ (fun u v ↦ linThetaTimeOp α₀ α₁ k F₂ (N : ℂ) u v) x y = 0 := by
  have h2' : ∀ u v : ℂ, linThetaTimeOp α₀ α₁ k F₂ (N : ℂ) u v = c₂ * F₀ (N : ℂ) u v := h2 N
  rw [show c₁ * c₂ * F₁ (N : ℂ) x y = c₂ * (c₁ * F₁ (N : ℂ) x y) by ring, h1 N x y,
    ← linEulerOp_const_mul, linEulerOp_congr h2', sub_self]

/-- Reversed mixed elimination `(P_euler, M_time)`: from `c₁ F₁ = linEulerOp β₀ β₁ β₂ F₀` and
`linThetaTimeOp α₀ α₁ k F₂ = c₂ F₀`, deduce `c₁ c₂ F₁ - linThetaTimeOp (linEulerOp F₂) = 0`. -/
theorem linEulerTimeOp_pair_PM_rev {S : Finset (ℕ × ℕ)} {w : ℕ → ℕ × ℕ → ℂ}
    {F₀ F₁ F₂ : ℂ → ℂ → ℂ → ℂ}
    (hF₂ : ∀ M : ℕ, ∀ u v : ℂ, F₂ (M : ℂ) u v = ∑ p ∈ S, w M p * u ^ p.1 * v ^ p.2)
    {k : ℕ} {c₁ c₂ α₀ α₁ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ M : ℕ, ∀ u v : ℂ, c₁ * F₁ (M : ℂ) u v = linEulerOp β₀ β₁ β₂ (F₀ (M : ℂ)) u v)
    (h2 : ∀ M : ℕ, ∀ u v : ℂ, linThetaTimeOp α₀ α₁ k F₂ (M : ℂ) u v = c₂ * F₀ (M : ℂ) u v)
    (N : ℕ) (x y : ℂ) :
    c₁ * c₂ * F₁ (N : ℂ) x y -
      linThetaTimeOp α₀ α₁ k (fun s u v ↦ linEulerOp β₀ β₁ β₂ (F₂ s) u v) (N : ℂ) x y = 0 := by
  rw [linThetaTimeOp_comm_bivariate_sum S w F₂ hF₂]
  exact linEulerTimeOp_pair_PM h1 h2 N x y

/-- Mixed elimination `(M_euler, P_time)`: from `linEulerOp β₀ β₁ β₂ F₁ = c₁ F₀` and
`c₂ F₂ = linThetaTimeOp α₀ α₁ k F₀`, deduce `linEulerOp (linThetaTimeOp F₁) - c₂ c₁ F₂ = 0`. -/
theorem linEulerTimeOp_pair_MP {S : Finset (ℕ × ℕ)} {w : ℕ → ℕ × ℕ → ℂ}
    {F₀ F₁ F₂ : ℂ → ℂ → ℂ → ℂ}
    (hF₁ : ∀ M : ℕ, ∀ u v : ℂ, F₁ (M : ℂ) u v = ∑ p ∈ S, w M p * u ^ p.1 * v ^ p.2)
    {k : ℕ} {c₁ c₂ α₀ α₁ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ M : ℕ, ∀ u v : ℂ, linEulerOp β₀ β₁ β₂ (F₁ (M : ℂ)) u v = c₁ * F₀ (M : ℂ) u v)
    (h2 : ∀ M : ℕ, ∀ u v : ℂ, c₂ * F₂ (M : ℂ) u v = linThetaTimeOp α₀ α₁ k F₀ (M : ℂ) u v)
    (N : ℕ) (x y : ℂ) :
    linEulerOp β₀ β₁ β₂ (fun u v ↦ linThetaTimeOp α₀ α₁ k F₁ (N : ℂ) u v) x y -
      c₂ * c₁ * F₂ (N : ℂ) x y = 0 := by
  rw [← linThetaTimeOp_comm_bivariate_sum S w F₁ hF₁,
    linThetaTimeOp_congr_nat (G₂ := fun s u v ↦ c₁ * F₀ s u v) h1,
    linThetaTimeOp_const_mul, ← h2 N x y]
  ring

/-- Mixed elimination `(P_euler, P_time)`: from `c₁ F₁ = linEulerOp β₀ β₁ β₂ F₀` and
`c₂ F₂ = linThetaTimeOp α₀ α₁ k F₀`, deduce `c₁ (linThetaTimeOp F₁) - c₂ (linEulerOp F₂) = 0`. -/
theorem linEulerTimeOp_pair_PP {S : Finset (ℕ × ℕ)} {w : ℕ → ℕ × ℕ → ℂ}
    {F₀ F₁ F₂ : ℂ → ℂ → ℂ → ℂ}
    (hF₀ : ∀ M : ℕ, ∀ u v : ℂ, F₀ (M : ℂ) u v = ∑ p ∈ S, w M p * u ^ p.1 * v ^ p.2)
    {k : ℕ} {c₁ c₂ α₀ α₁ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ M : ℕ, ∀ u v : ℂ, c₁ * F₁ (M : ℂ) u v = linEulerOp β₀ β₁ β₂ (F₀ (M : ℂ)) u v)
    (h2 : ∀ M : ℕ, ∀ u v : ℂ, c₂ * F₂ (M : ℂ) u v = linThetaTimeOp α₀ α₁ k F₀ (M : ℂ) u v)
    (N : ℕ) (x y : ℂ) :
    c₁ * linThetaTimeOp α₀ α₁ k F₁ (N : ℂ) x y -
      c₂ * linEulerOp β₀ β₁ β₂ (F₂ (N : ℂ)) x y = 0 := by
  rw [← linThetaTimeOp_const_mul,
    linThetaTimeOp_congr_nat (G₂ := fun s u v ↦ linEulerOp β₀ β₁ β₂ (F₀ s) u v) h1,
    linThetaTimeOp_comm_bivariate_sum S w F₀ hF₀, ← linEulerOp_const_mul,
    linEulerOp_congr (fun u v ↦ h2 N u v), sub_self]

/-- Mixed elimination `(M_euler, M_time)`: from `linEulerOp β₀ β₁ β₂ F₁ = c₁ F₀` and
`linThetaTimeOp α₀ α₁ k F₂ = c₂ F₀`, deduce `c₂ (linEulerOp F₁) - c₁ (linThetaTimeOp F₂) = 0`. -/
theorem linEulerTimeOp_pair_MM
    {F₀ F₁ F₂ : ℂ → ℂ → ℂ → ℂ} {k : ℕ} {c₁ c₂ α₀ α₁ β₀ β₁ β₂ : ℂ}
    (h1 : ∀ M : ℕ, ∀ u v : ℂ, linEulerOp β₀ β₁ β₂ (F₁ (M : ℂ)) u v = c₁ * F₀ (M : ℂ) u v)
    (h2 : ∀ M : ℕ, ∀ u v : ℂ, linThetaTimeOp α₀ α₁ k F₂ (M : ℂ) u v = c₂ * F₀ (M : ℂ) u v)
    (N : ℕ) (x y : ℂ) :
    c₂ * linEulerOp β₀ β₁ β₂ (F₁ (N : ℂ)) x y -
      c₁ * linThetaTimeOp α₀ α₁ k F₂ (N : ℂ) x y = 0 := by
  rw [h1 N x y, h2 N x y]
  ring

/-- Single-parameter time-operator pairwise elimination `(P, M)` for `linThetaTimeOp` (used for
the `(c - 1, c + 1)` pair). -/
theorem linThetaTimeOp_pair_PM
    {F₀ F₁ F₂ : ℂ → ℂ → ℂ → ℂ} {k : ℕ} {c₁ c₂ α₀ α₁ β₀ β₁ : ℂ}
    (h1 : ∀ M : ℕ, ∀ u v : ℂ, c₁ * F₁ (M : ℂ) u v = linThetaTimeOp α₀ α₁ k F₀ (M : ℂ) u v)
    (h2 : ∀ M : ℕ, ∀ u v : ℂ, linThetaTimeOp β₀ β₁ k F₂ (M : ℂ) u v = c₂ * F₀ (M : ℂ) u v)
    (N : ℕ) (x y : ℂ) :
    c₁ * c₂ * F₁ (N : ℂ) x y -
      linThetaTimeOp α₀ α₁ k (fun s u v ↦ linThetaTimeOp β₀ β₁ k F₂ s u v) (N : ℂ) x y = 0 := by
  rw [show c₁ * c₂ * F₁ (N : ℂ) x y = c₂ * (c₁ * F₁ (N : ℂ) x y) by ring, h1 N x y,
    ← linThetaTimeOp_const_mul,
    linThetaTimeOp_congr_nat (G₂ := fun s u v ↦ c₂ * F₀ s u v) h2, sub_self]

end Papers.arxiv_2401_07509
