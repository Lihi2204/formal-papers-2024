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
public import Papers.arxiv_2401_07509.FirstRecursions
public import Papers.arxiv_2401_07509.SecondBasicsAndIntegrals

/-!
# Parameter-Shift, First-Order Differential, and `Θ_t` Relations for `ℱ₃⁽²⁾`

This module formalizes the seven integer parameter-shift recursion formulas, the ten first-order
Euler differential relations (`θ = x ∂_x`, `φ = y ∂_y`), and the two additional first-order
discrete time-difference (`Θ_t`) relations for the second discrete Appell function `ℱ₃⁽²⁾` from
Section 6 of Dwivedi and Sahai (`arXiv:2401.07509`, 2024-01-15), proved in the terminating discrete
regime `t = (N : ℂ)`, `k ≠ 0` under standard Lean axioms.

## Main declarations (in `namespace Papers.arxiv_2401_07509`)

* `discreteF3Second_a1_add_nat`, `discreteF3Second_a1_sub_nat`, `discreteF3Second_a2_add_nat`,
  `discreteF3Second_a2_sub_nat`, `discreteF3Second_b1_add_nat_shift`,
  `discreteF3Second_b1_sub_nat`, `discreteF3Second_c_sub_nat`: the 7 integer parameter-shift
  recursion formulas for `a₁ ± s`, `a₂ ± s`, `b₁ ± s`, and `c - s`.
* `linEulerOp_discreteF3Second`, `linThetaTimeOp_discreteF3Second`,
  `linThetaTimeOp_eq_linEulerOp_discreteF3Second`: termwise action helpers for `linEulerOp` and
  `linThetaTimeOp` on `ℱ₃⁽²⁾`.
* `discreteF3Second_euler_a1_add_one` through `discreteF3Second_euler_c_add_one`: the 10
  first-order Euler differential relations for `ℱ₃⁽²⁾`.
* `discreteF3Second_thetaTime_c_sub_one`, `discreteF3Second_thetaTime_c_add_one`: the 2
  additional first-order `Θ_t` relations for `c - 1` and `c + 1`.

## Source correspondence

* `main.tex` (`arXiv:2401.07509`, 2024-01-15, Section 6):
  - Lines 803–826 (eqs. (6.18)–(6.24), 7 parameter-shift recursions):
    `discreteF3Second_a1_add_nat` through `discreteF3Second_c_sub_nat`.
  - Lines 828–839 (eqs. (6.25)–(6.34), 10 first-order differential relations):
    `discreteF3Second_euler_a1_add_one` through `discreteF3Second_euler_c_add_one`.
  - Lines 888–900 (2 additional `Θ_t` relations, as lines 890–897 repeat lines 829–836):
    `discreteF3Second_thetaTime_c_sub_one`, `discreteF3Second_thetaTime_c_add_one`.

## Formalization Notes

None (the terminating regime `t = N : ℕ` reflects the Section 2 convergence erratum documented in
`Foundations.lean`; the typographical omissions `a` vs `a₁` in line 818, missing `a₂` in line 821,
and `ℱ₃⁽¹⁾` vs `ℱ₃⁽²⁾` in lines 837–838 are repaired silently in the Lean statements).
-/

public section

noncomputable section

open scoped Nat BigOperators
open Finset

namespace Papers.arxiv_2401_07509

/-! ### 1. Seven Parameter-Shift Recursion Formulae for `ℱ₃⁽²⁾` -/

private lemma discreteF3Second_a1_add_one
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c) (N k : ℕ) (hk : k ≠ 0) :
    discreteF3Second (a₁ + 1) a₂ b₁ b₂ c (N : ℂ) k x y -
      discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y =
      (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * b₁ * x / c *
        discreteF3Second (a₁ + 1) a₂ (b₁ + 1) b₂ (c + 1) ((N : ℂ) - (k : ℂ)) k x y := by
  rw [discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk,
    discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk, ← Finset.sum_sub_distrib,
    Finset.sum_product, Finset.sum_range_succ']
  have h0 : ∑ n ∈ Finset.range (N + 1),
      (discreteF3SecondTerm (a₁ + 1) a₂ b₁ b₂ c (N : ℂ) k x y (0, n) -
        discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k x y (0, n)) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by simp [discreteF3SecondTerm_def]
  rw [h0, add_zero, ← Finset.sum_product']
  by_cases hNk : N < k
  · simp only [poch_neg_nat_eq_zero_of_lt hNk, mul_zero, zero_mul, zero_div]
    refine Finset.sum_eq_zero fun ⟨m, n⟩ _ ↦ ?_
    have hlt : N < (m + 1 + n) * k :=
      lt_of_lt_of_le hNk (Nat.le_mul_of_pos_left k (by omega))
    simp [discreteF3SecondTerm_def, poch_neg_nat_mul_eq_zero hlt]
  · push Not at hNk
    set M : ℕ := N - k
    have hM_cast : (N : ℂ) - (k : ℂ) = (M : ℂ) := by rw [Nat.cast_sub hNk]
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hMk : M + k = N := Nat.sub_add_cancel hNk
    have htrunc :
        (∑ p ∈ Finset.range N ×ˢ Finset.range (N + 1),
          (discreteF3SecondTerm (a₁ + 1) a₂ b₁ b₂ c (N : ℂ) k x y (p.1 + 1, p.2) -
            discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k x y (p.1 + 1, p.2))) =
        ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
          (discreteF3SecondTerm (a₁ + 1) a₂ b₁ b₂ c (N : ℂ) k x y (p.1 + 1, p.2) -
            discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k x y (p.1 + 1, p.2)) := by
      symm
      refine Finset.sum_subset (Finset.product_subset_product
        (Finset.range_mono (by omega)) (Finset.range_mono (by omega))) ?_
      rintro ⟨m, n⟩ _ hp
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      have hlt : N < (m + 1 + n) * k := by rcases hp with hm | hn <;> nlinarith
      simp [discreteF3SecondTerm_def, poch_neg_nat_mul_eq_zero hlt]
    rw [htrunc, hM_cast, discreteF3Second_eq_sum_of_nat _ _ _ _ _ M k hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    simp only [discreteF3SecondTerm_def]
    have hpa : poch (a₁ + 1) (m + 1) - poch a₁ (m + 1) =
        ((m + 1 : ℕ) : ℂ) * poch (a₁ + 1) m := by
      rw [poch_succ_right (a₁ + 1) m, poch_succ_left a₁ m]
      push_cast; ring
    have hpb : poch b₁ (m + 1) = b₁ * poch (b₁ + 1) m := poch_succ_left b₁ m
    have hpc : poch c (m + 1 + n) = c * poch (c + 1) (m + n) := by
      rw [show m + 1 + n = (m + n) + 1 by omega, poch_succ_left]
    have hpt : poch (-(N : ℂ)) ((m + 1 + n) * k) =
        poch (-(N : ℂ)) k * poch (-(M : ℂ)) ((m + n) * k) := by
      rw [show (m + 1 + n) * k = k + (m + n) * k by ring, poch_add]
      congr 2; rw [← hM_cast]; ring
    have hpow : (-1 : ℂ) ^ ((m + 1 + n) * k) = (-1 : ℂ) ^ k * (-1 : ℂ) ^ ((m + n) * k) := by
      rw [show (m + 1 + n) * k = k + (m + n) * k by ring, pow_add]
    have hfac : (((m + 1)! : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) * (m ! : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpx : x ^ (m + 1) = x * x ^ m := pow_succ' x m
    have hc0 : c ≠ 0 := hc.ne_zero
    have hpc1 : poch (c + 1) (m + n) ≠ 0 := hc.add_one.poch_ne_zero (m + n)
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    set R := poch a₂ n * poch (b₁ + 1) m * poch b₂ n * (-1 : ℂ) ^ ((m + n) * k) *
      poch (-(M : ℂ)) ((m + n) * k) * x ^ m * y ^ n
    have hsplit :
        poch (a₁ + 1) (m + 1) * poch a₂ n * poch b₁ (m + 1) * poch b₂ n *
            (-1 : ℂ) ^ ((m + 1 + n) * k) * poch (-(N : ℂ)) ((m + 1 + n) * k) /
            (poch c (m + 1 + n) * (((m + 1)! : ℕ) : ℂ) * (n ! : ℂ)) * x ^ (m + 1) * y ^ n -
          poch a₁ (m + 1) * poch a₂ n * poch b₁ (m + 1) * poch b₂ n *
            (-1 : ℂ) ^ ((m + 1 + n) * k) * poch (-(N : ℂ)) ((m + 1 + n) * k) /
            (poch c (m + 1 + n) * (((m + 1)! : ℕ) : ℂ) * (n ! : ℂ)) * x ^ (m + 1) * y ^ n =
        (poch (a₁ + 1) (m + 1) - poch a₁ (m + 1)) * poch b₁ (m + 1) *
          (-1 : ℂ) ^ ((m + 1 + n) * k) * poch (-(N : ℂ)) ((m + 1 + n) * k) *
          (poch a₂ n * poch b₂ n * x ^ (m + 1) * y ^ n) /
          (poch c (m + 1 + n) * (((m + 1)! : ℕ) : ℂ) * (n ! : ℂ)) := by ring
    rw [hsplit, hpa, hpb, hpc, hpt, hpow, hfac, hpx]
    calc
      ((m + 1 : ℕ) : ℂ) * poch (a₁ + 1) m * (b₁ * poch (b₁ + 1) m) *
            ((-1 : ℂ) ^ k * (-1 : ℂ) ^ ((m + n) * k)) *
            (poch (-(N : ℂ)) k * poch (-(M : ℂ)) ((m + n) * k)) *
            (poch a₂ n * poch b₂ n * (x * x ^ m) * y ^ n) /
            (c * poch (c + 1) (m + n) * (((m + 1 : ℕ) : ℂ) * (m ! : ℂ)) * (n ! : ℂ))
          = ((m + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ k * poch (-(N : ℂ)) k * b₁ * x *
              poch (a₁ + 1) m * R) /
            (((m + 1 : ℕ) : ℂ) * (c * (poch (c + 1) (m + n) * (m ! : ℂ) * (n ! : ℂ)))) := by
          simp only [R]; ring
      _ = (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * b₁ * x / c *
            (poch (a₁ + 1) m * R / (poch (c + 1) (m + n) * (m ! : ℂ) * (n ! : ℂ))) := by
          field_simp [hc0, hpc1, hm1, hmf, hnf]
      _ = _ := by simp only [R]; ring

/-- Parameter-shift recursion for `ℱ₃⁽²⁾` raising `a₁` by a natural number `s`. -/
theorem discreteF3Second_a1_add_nat
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k s : ℕ) (hk : k ≠ 0) :
    discreteF3Second (a₁ + s) a₂ b₁ b₂ c (N : ℂ) k x y =
      discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y +
        (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * b₁ * x / c *
          ∑ r ∈ Finset.Icc 1 s,
            discreteF3Second (a₁ + r) a₂ (b₁ + 1) b₂ (c + 1)
              ((N : ℂ) - (k : ℂ)) k x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := discreteF3Second_a1_add_one (a₁ := a₁ + s) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
      (c := c) (x := x) (y := y) hc N k hk
    have hadd : a₁ + ((s + 1 : ℕ) : ℂ) = a₁ + (s : ℂ) + 1 := by push_cast; ring
    have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem : s + 1 ∉ Finset.Icc 1 s := by simp
    rw [hadd, sub_eq_iff_eq_add.mp hstep, ih, hIcc, Finset.sum_insert hmem, hadd, mul_add]
    ring

/-- Parameter-shift recursion for `ℱ₃⁽²⁾` lowering `a₁` by a natural number `s`. -/
theorem discreteF3Second_a1_sub_nat
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k s : ℕ) (hk : k ≠ 0) :
    discreteF3Second (a₁ - s) a₂ b₁ b₂ c (N : ℂ) k x y =
      discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y -
        (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * b₁ * x / c *
          ∑ r ∈ Finset.range s,
            discreteF3Second (a₁ - r) a₂ (b₁ + 1) b₂ (c + 1)
              ((N : ℂ) - (k : ℂ)) k x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := discreteF3Second_a1_add_one (a₁ := a₁ - ((s + 1 : ℕ) : ℂ))
      (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) (c := c) (x := x) (y := y) hc N k hk
    have hadd : a₁ - ((s + 1 : ℕ) : ℂ) + 1 = a₁ - (s : ℂ) := by push_cast; ring
    rw [hadd] at hstep
    rw [Finset.sum_range_succ, mul_add, ← sub_sub, ← ih]
    linear_combination -hstep

/-- Parameter-shift recursion for `ℱ₃⁽²⁾` raising `a₂` by a natural number `s`. -/
theorem discreteF3Second_a2_add_nat
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k s : ℕ) (hk : k ≠ 0) :
    discreteF3Second a₁ (a₂ + s) b₁ b₂ c (N : ℂ) k x y =
      discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y +
        (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * b₂ * y / c *
          ∑ r ∈ Finset.Icc 1 s,
            discreteF3Second a₁ (a₂ + r) b₁ (b₂ + 1) (c + 1)
              ((N : ℂ) - (k : ℂ)) k x y := by
  rw [discreteF3Second_swap, discreteF3Second_a1_add_nat hc N k s hk, discreteF3Second_swap]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ discreteF3Second_swap _ _ _ _ _ _ _ _ _

/-- Parameter-shift recursion for `ℱ₃⁽²⁾` lowering `a₂` by a natural number `s`. -/
theorem discreteF3Second_a2_sub_nat
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k s : ℕ) (hk : k ≠ 0) :
    discreteF3Second a₁ (a₂ - s) b₁ b₂ c (N : ℂ) k x y =
      discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y -
        (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * b₂ * y / c *
          ∑ r ∈ Finset.range s,
            discreteF3Second a₁ (a₂ - r) b₁ (b₂ + 1) (c + 1)
              ((N : ℂ) - (k : ℂ)) k x y := by
  rw [discreteF3Second_swap, discreteF3Second_a1_sub_nat hc N k s hk, discreteF3Second_swap]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ discreteF3Second_swap _ _ _ _ _ _ _ _ _

/-- Parameter-shift recursion for `ℱ₃⁽²⁾` raising `b₁` by a natural number `s`. -/
theorem discreteF3Second_b1_add_nat_shift
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k s : ℕ) (hk : k ≠ 0) :
    discreteF3Second a₁ a₂ (b₁ + s) b₂ c (N : ℂ) k x y =
      discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y +
        (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * a₁ * x / c *
          ∑ r ∈ Finset.Icc 1 s,
            discreteF3Second (a₁ + 1) a₂ (b₁ + r) b₂ (c + 1)
              ((N : ℂ) - (k : ℂ)) k x y := by
  rw [discreteF3Second_symm_a1_b1, discreteF3Second_a1_add_nat hc N k s hk,
    discreteF3Second_symm_a1_b1]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ discreteF3Second_symm_a1_b1 _ _ _ _ _ _ _ _ _

/-- Parameter-shift recursion for `ℱ₃⁽²⁾` lowering `b₁` by a natural number `s`. -/
theorem discreteF3Second_b1_sub_nat
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k s : ℕ) (hk : k ≠ 0) :
    discreteF3Second a₁ a₂ (b₁ - s) b₂ c (N : ℂ) k x y =
      discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y -
        (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * a₁ * x / c *
          ∑ r ∈ Finset.range s,
            discreteF3Second (a₁ + 1) a₂ (b₁ - r) b₂ (c + 1)
              ((N : ℂ) - (k : ℂ)) k x y := by
  rw [discreteF3Second_symm_a1_b1, discreteF3Second_a1_sub_nat hc N k s hk,
    discreteF3Second_symm_a1_b1]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ discreteF3Second_symm_a1_b1 _ _ _ _ _ _ _ _ _

private lemma poch_sub_one_inv_diff' {c : ℂ} (hc1 : NonPosIntFree (c - 1)) (k : ℕ) :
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
  apply mul_left_cancel₀ hc1_ne
  calc
    (c - 1) * ((1 * poch c k - poch (c - 1) k * 1) * (poch (c - 1) k * (c + (k : ℂ) - 1)))
        = ((c - 1) * poch c k - (c - 1) * poch (c - 1) k) *
            (poch (c - 1) k * (c + (k : ℂ) - 1)) := by ring
    _ = (poch (c - 1) k * (c + (k : ℂ) - 1) - (c - 1) * poch (c - 1) k) *
            ((c - 1) * poch c k) := by rw [hsucc]
    _ = (c - 1) * ((k : ℂ) * (poch (c - 1) k * poch c k)) := by ring

private lemma discreteF3Second_c_sub_one_left_piece
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1)) (N k : ℕ) (hk : k ≠ 0) :
    (∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (p.1 : ℂ) * poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-(N : ℂ)) ((p.1 + p.2) * k) /
          (poch (c - 1) (p.1 + p.2) * (c + ((p.1 + p.2 : ℕ) : ℂ) - 1) *
            (p.1 ! : ℂ) * (p.2 ! : ℂ)) * x ^ p.1 * y ^ p.2) =
      (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * a₁ * b₁ * x *
        (discreteF3Second (a₁ + 1) a₂ (b₁ + 1) b₂ (c + 1)
          ((N : ℂ) - (k : ℂ)) k x y / ((c - 1) * c)) := by
  rw [Finset.sum_product, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_div, Finset.sum_const_zero, add_zero,
    ← Finset.sum_product']
  by_cases hNk : N < k
  · simp only [poch_neg_nat_eq_zero_of_lt hNk, mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun ⟨m, n⟩ _ ↦ ?_
    have hlt : N < (m + 1 + n) * k :=
      lt_of_lt_of_le hNk (Nat.le_mul_of_pos_left k (by omega))
    simp [poch_neg_nat_mul_eq_zero hlt]
  · push Not at hNk
    set M : ℕ := N - k
    have hM_cast : (N : ℂ) - (k : ℂ) = (M : ℂ) := by rw [Nat.cast_sub hNk]
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hMk : M + k = N := Nat.sub_add_cancel hNk
    have htrunc :
        (∑ p ∈ Finset.range N ×ˢ Finset.range (N + 1),
          ((p.1 + 1 : ℕ) : ℂ) * poch a₁ (p.1 + 1) * poch a₂ p.2 * poch b₁ (p.1 + 1) *
            poch b₂ p.2 * (-1 : ℂ) ^ ((p.1 + 1 + p.2) * k) *
            poch (-(N : ℂ)) ((p.1 + 1 + p.2) * k) /
            (poch (c - 1) (p.1 + 1 + p.2) * (c + ((p.1 + 1 + p.2 : ℕ) : ℂ) - 1) *
              (((p.1 + 1)! : ℕ) : ℂ) * (p.2 ! : ℂ)) * x ^ (p.1 + 1) * y ^ p.2) =
        ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
          ((p.1 + 1 : ℕ) : ℂ) * poch a₁ (p.1 + 1) * poch a₂ p.2 * poch b₁ (p.1 + 1) *
            poch b₂ p.2 * (-1 : ℂ) ^ ((p.1 + 1 + p.2) * k) *
            poch (-(N : ℂ)) ((p.1 + 1 + p.2) * k) /
            (poch (c - 1) (p.1 + 1 + p.2) * (c + ((p.1 + 1 + p.2 : ℕ) : ℂ) - 1) *
              (((p.1 + 1)! : ℕ) : ℂ) * (p.2 ! : ℂ)) * x ^ (p.1 + 1) * y ^ p.2 := by
      symm
      refine Finset.sum_subset (Finset.product_subset_product
        (Finset.range_mono (by omega)) (Finset.range_mono (by omega))) ?_
      rintro ⟨m, n⟩ _ hp
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      have hlt : N < (m + 1 + n) * k := by rcases hp with hm | hn <;> nlinarith
      simp [poch_neg_nat_mul_eq_zero hlt]
    rw [htrunc, hM_cast, discreteF3Second_eq_sum_of_nat _ _ _ _ _ M k hk,
      Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    simp only [discreteF3SecondTerm_def]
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
    have hpt : poch (-(N : ℂ)) ((m + 1 + n) * k) =
        poch (-(N : ℂ)) k * poch (-(M : ℂ)) ((m + n) * k) := by
      rw [show (m + 1 + n) * k = k + (m + n) * k by ring, poch_add]
      congr 2; rw [← hM_cast]; ring
    have hpow : (-1 : ℂ) ^ ((m + 1 + n) * k) = (-1 : ℂ) ^ k * (-1 : ℂ) ^ ((m + n) * k) := by
      rw [show (m + 1 + n) * k = k + (m + n) * k by ring, pow_add]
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
      (-1 : ℂ) ^ ((m + n) * k) * poch (-(M : ℂ)) ((m + n) * k) * x ^ m * y ^ n
    rw [hpa, hpb, hpc1_eq, hpt, hpow, hfac, hpx]
    calc
      ((m + 1 : ℕ) : ℂ) * (a₁ * poch (a₁ + 1) m) * poch a₂ n * (b₁ * poch (b₁ + 1) m) *
            poch b₂ n * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ ((m + n) * k)) *
            (poch (-(N : ℂ)) k * poch (-(M : ℂ)) ((m + n) * k)) /
            ((c - 1) * c * poch (c + 1) (m + n) * (((m + 1 : ℕ) : ℂ) * (m ! : ℂ)) * (n ! : ℂ)) *
            (x * x ^ m) * y ^ n
          = ((m + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ k * poch (-(N : ℂ)) k * a₁ * b₁ * x * R) /
              (((m + 1 : ℕ) : ℂ) * (((c - 1) * c) * P)) := by
            simp only [P, R]; ring
      _ = (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * a₁ * b₁ * x * (R / P / ((c - 1) * c)) := by
            field_simp [hc1_ne, hc0, hP, hm1]
      _ = _ := by simp only [P, R]; ring

private lemma discreteF3Second_c_sub_one
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1)) (N k : ℕ) (hk : k ≠ 0) :
    discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k x y =
      discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y +
        (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * a₁ * b₁ * x *
          (discreteF3Second (a₁ + 1) a₂ (b₁ + 1) b₂ (c + 1)
            ((N : ℂ) - (k : ℂ)) k x y / ((c - 1) * c)) +
        (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * a₂ * b₂ * y *
          (discreteF3Second a₁ (a₂ + 1) b₁ (b₂ + 1) (c + 1)
            ((N : ℂ) - (k : ℂ)) k x y / ((c - 1) * c)) := by
  have hdiff : discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k x y -
      discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y =
      (∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (p.1 : ℂ) * poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-(N : ℂ)) ((p.1 + p.2) * k) /
          (poch (c - 1) (p.1 + p.2) * (c + ((p.1 + p.2 : ℕ) : ℂ) - 1) *
            (p.1 ! : ℂ) * (p.2 ! : ℂ)) * x ^ p.1 * y ^ p.2) +
      (∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (p.2 : ℂ) * poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-(N : ℂ)) ((p.1 + p.2) * k) /
          (poch (c - 1) (p.1 + p.2) * (c + ((p.1 + p.2 : ℕ) : ℂ) - 1) *
            (p.1 ! : ℂ) * (p.2 ! : ℂ)) * x ^ p.1 * y ^ p.2) := by
    rw [discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk,
      discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    have hpd := poch_sub_one_inv_diff' hc1 (m + n)
    have hp1 : poch (c - 1) (m + n) ≠ 0 := hc1.poch_ne_zero (m + n)
    have hck : c + ((m + n : ℕ) : ℂ) - 1 ≠ 0 := by
      rw [show c + ((m + n : ℕ) : ℂ) - 1 = (c - 1) + ((m + n : ℕ) : ℂ) by ring]
      exact hc1 (m + n)
    have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp only [discreteF3SecondTerm_def]
    have hmn_cast : ((m + n : ℕ) : ℂ) = (m : ℂ) + (n : ℂ) := by push_cast; ring
    set A := poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n *
      (-1 : ℂ) ^ ((m + n) * k) * poch (-(N : ℂ)) ((m + n) * k)
    calc
      A / (poch (c - 1) (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n -
          A / (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n
          = (1 / poch (c - 1) (m + n) - 1 / poch c (m + n)) *
              (A / ((m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) := by ring
      _ = ((m : ℂ) + (n : ℂ)) / (poch (c - 1) (m + n) * (c + ((m + n : ℕ) : ℂ) - 1)) *
              (A / ((m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) := by rw [hpd, hmn_cast]
      _ = _ := by simp only [A]; field_simp [hp1, hck, hmf, hnf]
  have hleft := discreteF3Second_c_sub_one_left_piece (a₁ := a₁) (a₂ := a₂) (b₁ := b₁)
    (b₂ := b₂) (x := x) (y := y) hc1 N k hk
  have hright_raw := discreteF3Second_c_sub_one_left_piece (a₁ := a₂) (a₂ := a₁) (b₁ := b₂)
    (b₂ := b₁) (x := y) (y := x) hc1 N k hk
  have hright :
      (∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (p.2 : ℂ) * poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-(N : ℂ)) ((p.1 + p.2) * k) /
          (poch (c - 1) (p.1 + p.2) * (c + ((p.1 + p.2 : ℕ) : ℂ) - 1) *
            (p.1 ! : ℂ) * (p.2 ! : ℂ)) * x ^ p.1 * y ^ p.2) =
      (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * a₂ * b₂ * y *
        (discreteF3Second a₁ (a₂ + 1) b₁ (b₂ + 1) (c + 1)
          ((N : ℂ) - (k : ℂ)) k x y / ((c - 1) * c)) := by
    have hcomm :
        (∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
          (p.2 : ℂ) * poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
            (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-(N : ℂ)) ((p.1 + p.2) * k) /
            (poch (c - 1) (p.1 + p.2) * (c + ((p.1 + p.2 : ℕ) : ℂ) - 1) *
              (p.1 ! : ℂ) * (p.2 ! : ℂ)) * x ^ p.1 * y ^ p.2) =
        ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
          (p.1 : ℂ) * poch a₂ p.1 * poch a₁ p.2 * poch b₂ p.1 * poch b₁ p.2 *
            (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-(N : ℂ)) ((p.1 + p.2) * k) /
            (poch (c - 1) (p.1 + p.2) * (c + ((p.1 + p.2 : ℕ) : ℂ) - 1) *
              (p.1 ! : ℂ) * (p.2 ! : ℂ)) * y ^ p.1 * x ^ p.2 := by
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Nat.add_comm m n]; ring
    rw [hcomm, hright_raw, discreteF3Second_swap]
  rw [hleft, hright] at hdiff
  exact sub_eq_iff_eq_add.mp hdiff |>.trans (by ring)

/-- Parameter-shift recursion for `ℱ₃⁽²⁾` lowering `c` by a natural number `s`. -/
theorem discreteF3Second_c_sub_nat
    {a₁ a₂ b₁ b₂ c x y : ℂ} (N k s : ℕ) (hc : NonPosIntFree (c - (s : ℂ)))
    (hk : k ≠ 0) :
    discreteF3Second a₁ a₂ b₁ b₂ (c - (s : ℂ)) (N : ℂ) k x y =
      discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y +
        (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * a₁ * b₁ * x *
          (∑ r ∈ Finset.Icc 1 s,
            discreteF3Second (a₁ + 1) a₂ (b₁ + 1) b₂ (c + 2 - (r : ℂ))
              ((N : ℂ) - (k : ℂ)) k x y /
              ((c - (r : ℂ)) * (c - (r : ℂ) + 1))) +
        (-1 : ℂ) ^ k * poch (-(N : ℂ)) k * a₂ * b₂ * y *
          (∑ r ∈ Finset.Icc 1 s,
            discreteF3Second a₁ (a₂ + 1) b₁ (b₂ + 1) (c + 2 - (r : ℂ))
              ((N : ℂ) - (k : ℂ)) k x y /
              ((c - (r : ℂ)) * (c - (r : ℂ) + 1))) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hc_s : NonPosIntFree (c - (s : ℂ)) := hc.of_sub_nat (Nat.le_succ s)
    have hcs1 : c - ((s + 1 : ℕ) : ℂ) = (c - (s : ℂ)) - 1 := by push_cast; ring
    have hc1' : NonPosIntFree ((c - (s : ℂ)) - 1) := by rw [← hcs1]; exact hc
    have hstep := discreteF3Second_c_sub_one (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
      (c := c - (s : ℂ)) (x := x) (y := y) hc1' N k hk
    have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem : s + 1 ∉ Finset.Icc 1 s := by simp
    have harg1 : (c - (s : ℂ)) + 1 = c + 2 - ((s + 1 : ℕ) : ℂ) := by push_cast; ring
    have harg2 : ((c - (s : ℂ)) - 1) * (c - (s : ℂ)) =
        (c - ((s + 1 : ℕ) : ℂ)) * (c - ((s + 1 : ℕ) : ℂ) + 1) := by push_cast; ring
    rw [hcs1, hstep, ih hc_s, hIcc, Finset.sum_insert hmem, Finset.sum_insert hmem, harg1, harg2]
    ring

/-! ### 2. Termwise Operator Helpers and Ten First-Order Differential Relations -/

/-- Termwise action of `linEulerOp α₀ α₁ α₂` on `ℱ₃⁽²⁾` in the terminating discrete regime. -/
theorem linEulerOp_discreteF3Second
    (a₁ a₂ b₁ b₂ c : ℂ) (N k : ℕ) (hk : k ≠ 0) (α₀ α₁ α₂ x y : ℂ) :
    linEulerOp α₀ α₁ α₂
        (fun u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u v) x y =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (α₀ + α₁ * (p.1 : ℂ) + α₂ * (p.2 : ℂ)) *
          discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k x y p := by
  have hfn : (fun u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u v) =
      fun u v ↦ ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-(N : ℂ)) ((p.1 + p.2) * k) /
          (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ))) * u ^ p.1 * v ^ p.2 :=
    funext fun u ↦ funext fun v ↦ discreteF3Second_eq_sum_poly a₁ a₂ b₁ b₂ c N k hk u v
  rw [hfn, linEulerOp_bivariate_sum]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  simp only [discreteF3SecondTerm_def]; ring

private lemma linEulerOp_swap' (G : ℂ → ℂ → ℂ) (α₀ α₁ α₂ x y : ℂ) :
    linEulerOp α₀ α₁ α₂ (fun u v ↦ G v u) x y = linEulerOp α₀ α₂ α₁ G y x := by
  simp only [linEulerOp_apply]
  ring

/-- First-order Euler relation shifting `a₁` to `a₁ + 1` via `a₁ + θ`. -/
theorem discreteF3Second_euler_a1_add_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    a₁ * discreteF3Second (a₁ + 1) a₂ b₁ b₂ c (N : ℂ) k x y =
      linEulerOp a₁ 1 0
        (fun u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u v) x y := by
  rw [discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk,
    linEulerOp_discreteF3Second _ _ _ _ _ N k hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  have hp : a₁ * poch (a₁ + 1) m = poch a₁ m * (a₁ + (m : ℂ)) := by
    rw [← poch_succ_left, poch_succ_right]
  simp only [discreteF3SecondTerm_def]
  rw [show a₁ * (poch (a₁ + 1) m * poch a₂ n * poch b₁ m * poch b₂ n *
        (-1 : ℂ) ^ ((m + n) * k) * poch (-(N : ℂ)) ((m + n) * k) /
        (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) =
      (a₁ * poch (a₁ + 1) m) * poch a₂ n * poch b₁ m * poch b₂ n *
        (-1 : ℂ) ^ ((m + n) * k) * poch (-(N : ℂ)) ((m + n) * k) /
        (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n by ring, hp]
  ring

/-- First-order Euler relation relating `(a₁ + θ - 1) ℱ₃⁽²⁾(a₁ - 1)` to `(a₁ - 1) ℱ₃⁽²⁾`. -/
theorem discreteF3Second_euler_a1_sub_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    linEulerOp (a₁ - 1) 1 0
        (fun u v ↦ discreteF3Second (a₁ - 1) a₂ b₁ b₂ c (N : ℂ) k u v) x y =
      (a₁ - 1) * discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y := by
  rw [linEulerOp_discreteF3Second _ _ _ _ _ N k hk,
    discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  have hp : (a₁ - 1 + (m : ℂ)) * poch (a₁ - 1) m = (a₁ - 1) * poch a₁ m := by
    rw [mul_comm, ← poch_succ_right, poch_succ_left, sub_add_cancel]
  simp only [discreteF3SecondTerm_def]
  rw [show (a₁ - 1 + 1 * (m : ℂ) + 0 * (n : ℂ)) *
        (poch (a₁ - 1) m * poch a₂ n * poch b₁ m * poch b₂ n *
          (-1 : ℂ) ^ ((m + n) * k) * poch (-(N : ℂ)) ((m + n) * k) /
          (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) =
      ((a₁ - 1 + (m : ℂ)) * poch (a₁ - 1) m) * poch a₂ n * poch b₁ m * poch b₂ n *
        (-1 : ℂ) ^ ((m + n) * k) * poch (-(N : ℂ)) ((m + n) * k) /
        (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n by ring, hp]
  ring

/-- First-order Euler relation shifting `a₂` to `a₂ + 1` via `a₂ + φ`. -/
theorem discreteF3Second_euler_a2_add_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    a₂ * discreteF3Second a₁ (a₂ + 1) b₁ b₂ c (N : ℂ) k x y =
      linEulerOp a₂ 0 1
        (fun u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u v) x y := by
  have hswap : ∀ α u v : ℂ, discreteF3Second a₁ α b₁ b₂ c (N : ℂ) k u v =
      discreteF3Second α a₁ b₂ b₁ c (N : ℂ) k v u :=
    fun α u v ↦ discreteF3Second_swap a₁ α b₁ b₂ c (N : ℂ) k u v
  simp_rw [hswap]
  rw [linEulerOp_swap']
  exact discreteF3Second_euler_a1_add_one N k hk y x

/-- First-order Euler relation relating `(a₂ + φ - 1) ℱ₃⁽²⁾(a₂ - 1)` to `(a₂ - 1) ℱ₃⁽²⁾`. -/
theorem discreteF3Second_euler_a2_sub_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    linEulerOp (a₂ - 1) 0 1
        (fun u v ↦ discreteF3Second a₁ (a₂ - 1) b₁ b₂ c (N : ℂ) k u v) x y =
      (a₂ - 1) * discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y := by
  have hswap : ∀ α u v : ℂ, discreteF3Second a₁ α b₁ b₂ c (N : ℂ) k u v =
      discreteF3Second α a₁ b₂ b₁ c (N : ℂ) k v u :=
    fun α u v ↦ discreteF3Second_swap a₁ α b₁ b₂ c (N : ℂ) k u v
  simp_rw [hswap]
  rw [linEulerOp_swap']
  exact discreteF3Second_euler_a1_sub_one N k hk y x

/-- First-order Euler relation shifting `b₁` to `b₁ + 1` via `b₁ + θ`. -/
theorem discreteF3Second_euler_b1_add_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    b₁ * discreteF3Second a₁ a₂ (b₁ + 1) b₂ c (N : ℂ) k x y =
      linEulerOp b₁ 1 0
        (fun u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u v) x y := by
  have hsymm : ∀ β u v : ℂ, discreteF3Second a₁ a₂ β b₂ c (N : ℂ) k u v =
      discreteF3Second β a₂ a₁ b₂ c (N : ℂ) k u v :=
    fun β u v ↦ discreteF3Second_symm_a1_b1 a₁ a₂ β b₂ c (N : ℂ) k u v
  simp_rw [hsymm]
  exact discreteF3Second_euler_a1_add_one N k hk x y

/-- First-order Euler relation relating `(b₁ + θ - 1) ℱ₃⁽²⁾(b₁ - 1)` to `(b₁ - 1) ℱ₃⁽²⁾`. -/
theorem discreteF3Second_euler_b1_sub_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    linEulerOp (b₁ - 1) 1 0
        (fun u v ↦ discreteF3Second a₁ a₂ (b₁ - 1) b₂ c (N : ℂ) k u v) x y =
      (b₁ - 1) * discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y := by
  have hsymm : ∀ β u v : ℂ, discreteF3Second a₁ a₂ β b₂ c (N : ℂ) k u v =
      discreteF3Second β a₂ a₁ b₂ c (N : ℂ) k u v :=
    fun β u v ↦ discreteF3Second_symm_a1_b1 a₁ a₂ β b₂ c (N : ℂ) k u v
  simp_rw [hsymm]
  exact discreteF3Second_euler_a1_sub_one N k hk x y

/-- First-order Euler relation shifting `b₂` to `b₂ + 1` via `b₂ + φ`. -/
theorem discreteF3Second_euler_b2_add_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    b₂ * discreteF3Second a₁ a₂ b₁ (b₂ + 1) c (N : ℂ) k x y =
      linEulerOp b₂ 0 1
        (fun u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u v) x y := by
  have hswap : ∀ β u v : ℂ, discreteF3Second a₁ a₂ b₁ β c (N : ℂ) k u v =
      discreteF3Second a₂ a₁ β b₁ c (N : ℂ) k v u :=
    fun β u v ↦ discreteF3Second_swap a₁ a₂ b₁ β c (N : ℂ) k u v
  simp_rw [hswap]
  rw [linEulerOp_swap']
  exact discreteF3Second_euler_b1_add_one N k hk y x

/-- First-order Euler relation relating `(b₂ + φ - 1) ℱ₃⁽²⁾(b₂ - 1)` to `(b₂ - 1) ℱ₃⁽²⁾`. -/
theorem discreteF3Second_euler_b2_sub_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    linEulerOp (b₂ - 1) 0 1
        (fun u v ↦ discreteF3Second a₁ a₂ b₁ (b₂ - 1) c (N : ℂ) k u v) x y =
      (b₂ - 1) * discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y := by
  have hswap : ∀ β u v : ℂ, discreteF3Second a₁ a₂ b₁ β c (N : ℂ) k u v =
      discreteF3Second a₂ a₁ β b₁ c (N : ℂ) k v u :=
    fun β u v ↦ discreteF3Second_swap a₁ a₂ b₁ β c (N : ℂ) k u v
  simp_rw [hswap]
  rw [linEulerOp_swap']
  exact discreteF3Second_euler_b1_sub_one N k hk y x

/-- First-order Euler relation shifting `c` to `c - 1` via `c + θ + φ - 1`. -/
theorem discreteF3Second_euler_c_sub_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N k : ℕ) (hk : k ≠ 0)
    (hc1 : NonPosIntFree (c - 1)) (x y : ℂ) :
    (c - 1) * discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k x y =
      linEulerOp (c - 1) 1 1
        (fun u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u v) x y := by
  rw [discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk,
    linEulerOp_discreteF3Second _ _ _ _ _ N k hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  have hc0 : NonPosIntFree c := by simpa using hc1.add_one
  have hp1 : poch (c - 1) (m + n) ≠ 0 := hc1.poch_ne_zero (m + n)
  have hp0 : poch c (m + n) ≠ 0 := hc0.poch_ne_zero (m + n)
  have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrat : (c - 1) / poch (c - 1) (m + n) = (c - 1 + (m : ℂ) + (n : ℂ)) / poch c (m + n) := by
    have hL : (c - 1) * poch c (m + n) = poch (c - 1) (m + n + 1) := by
      rw [poch_succ_left]; congr 2; ring
    rw [div_eq_div_iff hp1 hp0, hL, poch_succ_right]
    push_cast; ring
  simp only [discreteF3SecondTerm_def]
  set A := poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n *
    (-1 : ℂ) ^ ((m + n) * k) * poch (-(N : ℂ)) ((m + n) * k)
  have hLHS : (c - 1) * (A / (poch (c - 1) (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) =
      ((c - 1) / poch (c - 1) (m + n)) * (A / ((m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) := by
    field_simp [hp1, hmf, hnf]
  rw [hLHS, hrat]
  field_simp [hp0, hmf, hnf]

/-- First-order Euler relation relating `(c + θ + φ) ℱ₃⁽²⁾(c + 1)` to `c ℱ₃⁽²⁾`. -/
theorem discreteF3Second_euler_c_add_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N k : ℕ) (hk : k ≠ 0)
    (hc : NonPosIntFree c) (x y : ℂ) :
    linEulerOp c 1 1
        (fun u v ↦ discreteF3Second a₁ a₂ b₁ b₂ (c + 1) (N : ℂ) k u v) x y =
      c * discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y := by
  have h := discreteF3Second_euler_c_sub_one (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
    (c := c + 1) N k hk (by simpa [add_sub_cancel_right] using hc) x y
  simpa [add_sub_cancel_right] using h.symm

/-! ### 3. Two Additional First-Order `Θ_t` Relations for `ℱ₃⁽²⁾` -/

/-- Termwise action of `linThetaTimeOp α₀ α₁ k` on `ℱ₃⁽²⁾` in the terminating discrete regime. -/
theorem linThetaTimeOp_discreteF3Second
    (α₀ α₁ a₁ a₂ b₁ b₂ c : ℂ) (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    linThetaTimeOp α₀ α₁ k
        (fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c s k u v) (N : ℂ) x y =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (α₀ + α₁ * ((p.1 + p.2 : ℕ) : ℂ)) *
          discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k x y p := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [linThetaTimeOp_apply, discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk,
    thetaDiffOp_discreteF3Second _ _ _ _ _ N k hk x y, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  push_cast
  field_simp [hkC]

/-- On `ℱ₃⁽²⁾` in the terminating regime, `α₀ + (α₁ / k) Θ_t` coincides with
`α₀ + α₁ θ + α₁ φ`. -/
theorem linThetaTimeOp_eq_linEulerOp_discreteF3Second
    (α₀ α₁ a₁ a₂ b₁ b₂ c : ℂ) (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    linThetaTimeOp α₀ α₁ k
        (fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c s k u v) (N : ℂ) x y =
      linEulerOp α₀ α₁ α₁
        (fun u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u v) x y := by
  rw [linThetaTimeOp_discreteF3Second _ _ _ _ _ _ _ N k hk,
    linEulerOp_discreteF3Second _ _ _ _ _ N k hk]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  push_cast; ring

/-- First-order `Θ_t` relation shifting `c` to `c - 1` via `c + (1/k) Θ_t - 1`. -/
theorem discreteF3Second_thetaTime_c_sub_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N k : ℕ) (hk : k ≠ 0)
    (hc1 : NonPosIntFree (c - 1)) (x y : ℂ) :
    (c - 1) * discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k x y =
      linThetaTimeOp (c - 1) 1 k
        (fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c s k u v) (N : ℂ) x y := by
  rw [linThetaTimeOp_eq_linEulerOp_discreteF3Second _ _ _ _ _ _ _ N k hk]
  exact discreteF3Second_euler_c_sub_one N k hk hc1 x y

/-- First-order `Θ_t` relation relating `(c + (1/k) Θ_t) ℱ₃⁽²⁾(c + 1)` to `c ℱ₃⁽²⁾`. -/
theorem discreteF3Second_thetaTime_c_add_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N k : ℕ) (hk : k ≠ 0)
    (hc : NonPosIntFree c) (x y : ℂ) :
    linThetaTimeOp c 1 k
        (fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ (c + 1) s k u v) (N : ℂ) x y =
      c * discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y := by
  have h := discreteF3Second_thetaTime_c_sub_one (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
    (c := c + 1) N k hk (by simpa [add_sub_cancel_right] using hc) x y
  simpa [add_sub_cancel_right] using h.symm

end Papers.arxiv_2401_07509
