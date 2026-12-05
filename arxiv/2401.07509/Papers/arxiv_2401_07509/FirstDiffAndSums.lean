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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2401_07509.Foundations
public import Papers.arxiv_2401_07509.Operators
public import Papers.arxiv_2401_07509.FirstDifferenceEqs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Difference–Differential Formulae and Summation Identities for `ℱ₃⁽¹⁾`

This module formalizes Sections 3 and 4 of Dwivedi and Sahai (`arXiv:2401.07509`, 2024-01-15):

1. **Section 3 (Theorem 3.1, eqs. (3.1)–(3.4) / `\label{4.1}`–`\label{4.2}`)**:
   - Iterated forward-difference identities `Δ_{t₁}^r` (at `k₁ = 1`) and `Δ_{t₂}^r` (at `k₂ = 1`).
   - Repaired `r`-th derivative identities `∂_x^r` and `x^r ∂_x^r` (and `∂_y^r`, `y^r ∂_y^r`),
     together with explicit `r = 2` counterexamples showing that literal `θ^r` and `φ^r` in
     eqs. (3.3)–(3.4) do not hold for `r ≥ 2`.
2. **Section 3 (eqs. (3.8)–(3.13) / `\label{4.14}` ff.)**:
   all six `r`-th power-weighted partial derivative formulas in `x` and `y` on `Complex.slitPlane`.
3. **Section 4 (Theorem 4.1, eqs. (4.1)–(4.3) / `\label{5.1}`–`\label{5.3}`)**:
   the two finite binomial-shift summation formulas for `b₁ + r` and `b₂ + r`, and the infinite
   parameter-shift generating series in `a₁` on `‖z‖ < 1` (established for general `(k₁, k₂)`).

## Main declarations (in `namespace Papers.arxiv_2401_07509`)

* `deltaOp_iter_first_discreteF3First`, `deltaOp_iter_second_discreteF3First`:
  Theorem 3.1, eqs. `\label{4.1}`–`\label{4.2}`.
* `iteratedDeriv_x_discreteF3First`, `x_pow_mul_iteratedDeriv_x_discreteF3First`,
  `iteratedDeriv_y_discreteF3First`, `y_pow_mul_iteratedDeriv_y_discreteF3First`: repaired
  eqs. (3.3)–(3.4).
* `eulerOp_sq_x_discreteF3First_ne`, `eulerOp_sq_y_discreteF3First_ne`: disproofs of literal
  `θ^2` and `φ^2` in eqs. (3.3)–(3.4).
* `iteratedDeriv_x_cpow_mul_discreteF3First_b1`, `iteratedDeriv_y_cpow_mul_discreteF3First_b2`,
  `iteratedDeriv_x_cpow_mul_discreteF3First_a1`, `iteratedDeriv_y_cpow_mul_discreteF3First_a2`,
  `iteratedDeriv_x_cpow_mul_discreteF3First_c`, `iteratedDeriv_y_cpow_mul_discreteF3First_c`:
  eqs. (3.8)–(3.13).
* `discreteF3First_b1_add_nat`, `discreteF3First_b2_add_nat`, `hasSum_discreteF3First_a1_add`,
  `tsum_discreteF3First_a1_add`: Theorem 4.1 (`\label{5.1}`–`\label{5.3}`).

## Source correspondence

* `main.tex` (`arXiv:2401.07509`, 2024-01-15):
  - Section 3, Theorem 3.1: `deltaOp_iter_first_discreteF3First`,
    `deltaOp_iter_second_discreteF3First`, `x_pow_mul_iteratedDeriv_x_discreteF3First`,
    `y_pow_mul_iteratedDeriv_y_discreteF3First`, `eulerOp_sq_x_discreteF3First_ne`,
    `eulerOp_sq_y_discreteF3First_ne`.
  - Section 3, eqs. (3.8)–(3.13) (`\label{4.14}` ff.):
    `iteratedDeriv_x_cpow_mul_discreteF3First_b1` through
    `iteratedDeriv_y_cpow_mul_discreteF3First_c`.
  - Section 4, Theorem 4.1:
    `discreteF3First_b1_add_nat`, `discreteF3First_b2_add_nat`,
    `hasSum_discreteF3First_a1_add`, `tsum_discreteF3First_a1_add`.

## Formalization Notes

* Section 3 (eqs. (3.3)–(3.4)) writes `θ^r ℱ₃⁽¹⁾` and `φ^r ℱ₃⁽¹⁾` where `θ = x ∂_x` and
  `φ = y ∂_y`. While true for `r = 0, 1`, for `r ≥ 2` the right-hand side equals `x^r ∂_x^r ℱ₃⁽¹⁾`
  (resp. `y^r ∂_y^r ℱ₃⁽¹⁾`), not `θ^r` (resp. `φ^r`), as disproved at `r = 2` in
  `eulerOp_sq_x_discreteF3First_ne` and `eulerOp_sq_y_discreteF3First_ne`.
-/

@[expose] public section

noncomputable section

open scoped Nat BigOperators Topology
open Filter Finset

namespace Papers.arxiv_2401_07509

/-! ### 1. Iterated Forward-Difference Formulae -/

private lemma deltaOp_iter_congr_nat {g₁ g₂ : ℂ → ℂ}
    (h : ∀ M : ℕ, g₁ (M : ℂ) = g₂ (M : ℂ)) (r M : ℕ) :
    (deltaOp^[r] g₁) (M : ℂ) = (deltaOp^[r] g₂) (M : ℂ) := by
  induction r generalizing M with
  | zero => exact h M
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', deltaOp_apply, deltaOp_apply,
      show (M : ℂ) + 1 = ((M + 1 : ℕ) : ℂ) by push_cast; ring, ih (M + 1), ih M]

private lemma deltaOp_first_discreteF3First_one
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₂ : ℕ) (hk₂ : k₂ ≠ 0) :
    deltaOp (fun u ↦ discreteF3First a₁ a₂ b₁ b₂ c u (N₂ : ℂ) 1 k₂ x y) (N₁ : ℂ) =
      (a₁ * b₁ * x / c) *
        discreteF3First (a₁ + 1) a₂ (b₁ + 1) b₂ (c + 1) (N₁ : ℂ) (N₂ : ℂ) 1 k₂ x y := by
  rw [deltaOp_apply, show (N₁ : ℂ) + 1 = ((N₁ + 1 : ℕ) : ℂ) by push_cast; ring,
    discreteF3First_eq_sum_of_nat _ _ _ _ _ (N₁ + 1) N₂ 1 k₂ one_ne_zero hk₂]
  have hsub : discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) 1 k₂ x y =
      ∑ p ∈ Finset.range (N₁ + 2) ×ˢ Finset.range (N₂ + 1),
        discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) 1 k₂ x y p := by
    rw [discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ 1 k₂ one_ne_zero hk₂]
    refine Finset.sum_subset (Finset.product_subset_product_left (Finset.range_mono (by omega)))
      fun p _ hp ↦ discreteF3FirstTerm_eq_zero_of_nat_of_not_mem _ _ _ _ _ N₁ N₂ 1 k₂
        one_ne_zero hk₂ x y hp
  rw [hsub, ← Finset.sum_sub_distrib, Finset.sum_product, Finset.sum_range_succ']
  have hzero : ∑ n ∈ Finset.range (N₂ + 1),
      (discreteF3FirstTerm a₁ a₂ b₁ b₂ c ((N₁ + 1 : ℕ) : ℂ) (N₂ : ℂ) 1 k₂ x y (0, n) -
        discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) 1 k₂ x y (0, n)) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    simp [discreteF3FirstTerm_def]
  rw [hzero, add_zero, discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ 1 k₂ one_ne_zero hk₂,
    Finset.mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hΔ := deltaOp_neg_one_pow_poch (m + 1) (N₁ : ℂ)
  rw [deltaOp_apply, show (N₁ : ℂ) + 1 = ((N₁ + 1 : ℕ) : ℂ) by push_cast; ring] at hΔ
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hΔ
  simp only [discreteF3FirstTerm_def, mul_one]
  have hdiff : (-1 : ℂ) ^ (m + 1) * poch (-((N₁ + 1 : ℕ) : ℂ)) (m + 1) -
      (-1 : ℂ) ^ (m + 1) * poch (-(N₁ : ℂ)) (m + 1) =
      ((m + 1 : ℕ) : ℂ) * (-1 : ℂ) ^ m * poch (-(N₁ : ℂ)) m := by
    simpa [mul_assoc] using hΔ
  have hfac : (((m + 1)! : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) * (m ! : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpa₁ : poch a₁ (m + 1) = a₁ * poch (a₁ + 1) m := poch_succ_left a₁ m
  have hpb₁ : poch b₁ (m + 1) = b₁ * poch (b₁ + 1) m := poch_succ_left b₁ m
  have hpc : poch c (m + 1 + n) = c * poch (c + 1) (m + n) := by
    rw [show m + 1 + n = (m + n) + 1 by omega, poch_succ_left]
  have hc0 : c ≠ 0 := hc.ne_zero
  have hpc1 : poch (c + 1) (m + n) ≠ 0 := hc.add_one.poch_ne_zero (m + n)
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow_x : x ^ (m + 1) = x * x ^ m := pow_succ' x m
  calc
    poch a₁ (m + 1) * poch a₂ n * poch b₁ (m + 1) * poch b₂ n * (-1 : ℂ) ^ (m + 1) *
        poch (-((N₁ + 1 : ℕ) : ℂ)) (m + 1) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
        (poch c (m + 1 + n) * (((m + 1)! : ℕ) : ℂ) * (n ! : ℂ)) * x ^ (m + 1) * y ^ n -
      poch a₁ (m + 1) * poch a₂ n * poch b₁ (m + 1) * poch b₂ n * (-1 : ℂ) ^ (m + 1) *
        poch (-(N₁ : ℂ)) (m + 1) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
        (poch c (m + 1 + n) * (((m + 1)! : ℕ) : ℂ) * (n ! : ℂ)) * x ^ (m + 1) * y ^ n
        = poch a₁ (m + 1) * poch a₂ n * poch b₁ (m + 1) * poch b₂ n *
            ((-1 : ℂ) ^ (m + 1) * poch (-((N₁ + 1 : ℕ) : ℂ)) (m + 1) -
              (-1 : ℂ) ^ (m + 1) * poch (-(N₁ : ℂ)) (m + 1)) *
            (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
            (poch c (m + 1 + n) * (((m + 1)! : ℕ) : ℂ) * (n ! : ℂ)) * x ^ (m + 1) * y ^ n := by
          ring
    _ = poch a₁ (m + 1) * poch a₂ n * poch b₁ (m + 1) * poch b₂ n *
            (((m + 1 : ℕ) : ℂ) * (-1 : ℂ) ^ m * poch (-(N₁ : ℂ)) m) *
            (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
            (poch c (m + 1 + n) * (((m + 1)! : ℕ) : ℂ) * (n ! : ℂ)) * x ^ (m + 1) * y ^ n := by
          rw [hdiff]
    _ = _ := by
          rw [hpa₁, hpb₁, hpc, hfac, hpow_x]
          field_simp [hc0, hpc1, hm1, hmf, hnf]

/-- Iterated `r`-fold forward difference of `ℱ₃⁽¹⁾` in `t₁` at `k₁ = 1` for `c ∉ -ℕ`, `t₁ = N₁ : ℕ`,
`t₂ = N₂ : ℕ`, and `k₂ ≠ 0`. -/
theorem deltaOp_iter_first_discreteF3First
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₂ r : ℕ) (hk₂ : k₂ ≠ 0) :
    (deltaOp^[r] (fun u ↦ discreteF3First a₁ a₂ b₁ b₂ c u (N₂ : ℂ) 1 k₂ x y)) (N₁ : ℂ) =
      poch a₁ r * poch b₁ r * x ^ r / poch c r *
        discreteF3First (a₁ + r) a₂ (b₁ + r) b₂ (c + r) (N₁ : ℂ) (N₂ : ℂ) 1 k₂ x y := by
  induction r generalizing a₁ b₁ c with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply,
      deltaOp_iter_congr_nat
        (g₂ := fun u ↦ (a₁ * b₁ * x / c) *
          discreteF3First (a₁ + 1) a₂ (b₁ + 1) b₂ (c + 1) u (N₂ : ℂ) 1 k₂ x y)
        (fun M ↦ deltaOp_first_discreteF3First_one (a₁ := a₁) (a₂ := a₂) (b₁ := b₁)
          (b₂ := b₂) (x := x) (y := y) hc M N₂ k₂ hk₂) r N₁,
      deltaOp_iter_const_mul, ih hc.add_one]
    have hpa : poch a₁ (r + 1) = a₁ * poch (a₁ + 1) r := poch_succ_left a₁ r
    have hpb : poch b₁ (r + 1) = b₁ * poch (b₁ + 1) r := poch_succ_left b₁ r
    have hpc : poch c (r + 1) = c * poch (c + 1) r := poch_succ_left c r
    have hc0 : c ≠ 0 := hc.ne_zero
    have hpc1 : poch (c + 1) r ≠ 0 := hc.add_one.poch_ne_zero r
    have hpow : x ^ (r + 1) = x * x ^ r := pow_succ' x r
    have hadd_a : a₁ + 1 + (r : ℂ) = a₁ + ((r + 1 : ℕ) : ℂ) := by push_cast; ring
    have hadd_b : b₁ + 1 + (r : ℂ) = b₁ + ((r + 1 : ℕ) : ℂ) := by push_cast; ring
    have hadd_c : c + 1 + (r : ℂ) = c + ((r + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hadd_a, hadd_b, hadd_c, hpa, hpb, hpc, hpow]
    field_simp [hc0, hpc1]

/-- `r`-fold forward difference of `ℱ₃⁽¹⁾` in `t₂` at `k₂ = 1` when `c ∉ -ℕ`, `t₁ = N₁ : ℕ`,
`t₂ = N₂ : ℕ`, and `k₁ ≠ 0`. -/
theorem deltaOp_iter_second_discreteF3First
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ r : ℕ) (hk₁ : k₁ ≠ 0) :
    (deltaOp^[r] (fun v ↦ discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) v k₁ 1 x y)) (N₂ : ℂ) =
      poch a₂ r * poch b₂ r * y ^ r / poch c r *
        discreteF3First a₁ (a₂ + r) b₁ (b₂ + r) (c + r) (N₁ : ℂ) (N₂ : ℂ) k₁ 1 x y := by
  have hswap : ∀ v : ℂ, discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) v k₁ 1 x y =
      discreteF3First a₂ a₁ b₂ b₁ c v (N₁ : ℂ) 1 k₁ y x :=
    fun v ↦ discreteF3First_swap a₁ a₂ b₁ b₂ c (N₁ : ℂ) v k₁ 1 x y
  simp_rw [hswap]
  rw [deltaOp_iter_first_discreteF3First hc N₂ N₁ k₁ r hk₁, discreteF3First_swap]

/-! ### 2. Higher Derivatives in `x` and `y` (Repaired Derivatives and `θ^2` Disproofs) -/

/-- `r`-th partial derivative `(∂/∂x)^r ℱ₃⁽¹⁾` in the terminating discrete regime (`c ∉ -ℕ`,
`t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`, `k₁, k₂ ≠ 0`). -/
theorem iteratedDeriv_x_discreteF3First
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ r : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    iteratedDeriv r (fun u ↦ discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u y) x =
      (-1 : ℂ) ^ (r * k₁) * poch a₁ r * poch b₁ r * poch (-(N₁ : ℂ)) (r * k₁) / poch c r *
        discreteF3First (a₁ + r) a₂ (b₁ + r) b₂ (c + r)
          ((N₁ : ℂ) - ((r * k₁ : ℕ) : ℂ)) (N₂ : ℂ) k₁ k₂ x y := by
  have hsum : (fun u : ℂ ↦ discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u y) =
      fun u ↦ ∑ m ∈ Finset.range (N₁ + 1),
        (∑ n ∈ Finset.range (N₂ + 1),
          poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n *
            (-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁) *
            (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
            (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * y ^ n) * u ^ m := by
    ext u
    rw [discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [discreteF3FirstTerm_def]
    ring
  rw [hsum, iteratedDeriv_finset_sum_pow]
  by_cases hNr : N₁ < r * k₁
  · have hpoch0 : poch (-(N₁ : ℂ)) (r * k₁) = 0 := poch_neg_nat_mul_eq_zero hNr
    rw [hpoch0, mul_zero, zero_div, zero_mul]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : m < r
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hm]
    · push Not at hm
      have hlt : N₁ < m * k₁ :=
        lt_of_lt_of_le hNr (Nat.mul_le_mul_right k₁ hm)
      simp [poch_neg_nat_mul_eq_zero hlt]
  · push Not at hNr
    set M₁ : ℕ := N₁ - r * k₁
    have hM₁_cast : (N₁ : ℂ) - ((r * k₁ : ℕ) : ℂ) = (M₁ : ℂ) := by
      rw [Nat.cast_sub hNr]
    have hk₁_pos : 1 ≤ k₁ := Nat.pos_of_ne_zero hk₁
    have hr_le : r ≤ N₁ := le_trans (Nat.le_mul_of_pos_right r hk₁_pos) hNr
    have hM₁_le : M₁ + 1 ≤ N₁ + 1 - r := by
      have : r ≤ r * k₁ := Nat.le_mul_of_pos_right r hk₁_pos
      omega
    have hsplit : N₁ + 1 = r + (N₁ + 1 - r) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hlow : ∑ m ∈ Finset.range r,
        (∑ n ∈ Finset.range (N₂ + 1),
          poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n *
            (-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁) *
            (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
            (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * y ^ n) *
          (m.descFactorial r : ℂ) * x ^ (m - r) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hm)]
    rw [hlow, zero_add]
    have htrunc :
        (∑ m ∈ Finset.range (N₁ + 1 - r),
          (∑ n ∈ Finset.range (N₂ + 1),
            poch a₁ (r + m) * poch a₂ n * poch b₁ (r + m) * poch b₂ n *
              (-1 : ℂ) ^ ((r + m) * k₁) * poch (-(N₁ : ℂ)) ((r + m) * k₁) *
              (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (r + m + n) * ((r + m)! : ℂ) * (n ! : ℂ)) * y ^ n) *
            (((r + m).descFactorial r : ℕ) : ℂ) * x ^ (r + m - r)) =
        ∑ m ∈ Finset.range (M₁ + 1),
          (∑ n ∈ Finset.range (N₂ + 1),
            poch a₁ (r + m) * poch a₂ n * poch b₁ (r + m) * poch b₂ n *
              (-1 : ℂ) ^ ((r + m) * k₁) * poch (-(N₁ : ℂ)) ((r + m) * k₁) *
              (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (r + m + n) * ((r + m)! : ℂ) * (n ! : ℂ)) * y ^ n) *
            (((r + m).descFactorial r : ℕ) : ℂ) * x ^ m := by
      symm
      rw [← Finset.sum_subset (Finset.range_mono hM₁_le)]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Nat.add_sub_cancel_left]
      · intro m _ hm
        simp only [Finset.mem_range, not_lt] at hm
        have hlt : N₁ < (r + m) * k₁ := by
          rw [Nat.add_mul]
          have : M₁ < m * k₁ := lt_of_lt_of_le (Nat.lt_of_succ_le hm)
            (Nat.le_mul_of_pos_right m hk₁_pos)
          omega
        simp [poch_neg_nat_mul_eq_zero hlt]
    rw [htrunc, hM₁_cast, discreteF3First_eq_sum_of_nat _ _ _ _ _ M₁ N₂ k₁ k₂ hk₁ hk₂,
      Finset.mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [discreteF3FirstTerm_def]
    have hdesc : ((r + m).descFactorial r : ℕ) * m ! = (r + m)! := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (r !)]
      simpa [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r m)
    have hdescC : (((r + m).descFactorial r : ℕ) : ℂ) * (m ! : ℂ) = ((r + m)! : ℂ) := by
      exact_mod_cast hdesc
    have hrf : ((r + m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + m))
    have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfrac : (((r + m).descFactorial r : ℕ) : ℂ) / ((r + m)! : ℂ) = 1 / (m ! : ℂ) := by
      rw [div_eq_div_iff hrf hmf, one_mul, hdescC]
    have hpa₁ : poch a₁ (r + m) = poch a₁ r * poch (a₁ + r) m := poch_add a₁ r m
    have hpb₁ : poch b₁ (r + m) = poch b₁ r * poch (b₁ + r) m := poch_add b₁ r m
    have hpc : poch c (r + m + n) = poch c r * poch (c + r) (m + n) := by
      rw [Nat.add_assoc, poch_add]
    have hpt₁ : poch (-(N₁ : ℂ)) ((r + m) * k₁) =
        poch (-(N₁ : ℂ)) (r * k₁) * poch (-(M₁ : ℂ)) (m * k₁) := by
      rw [Nat.add_mul, poch_add]
      congr 2
      rw [← hM₁_cast]
      ring
    have hpow : (-1 : ℂ) ^ ((r + m) * k₁) = (-1 : ℂ) ^ (r * k₁) * (-1 : ℂ) ^ (m * k₁) := by
      rw [Nat.add_mul, pow_add]
    have hpcr : poch c r ≠ 0 := hc.poch_ne_zero r
    have hpcm : poch (c + r) (m + n) ≠ 0 := (hc.add_nat r).poch_ne_zero (m + n)
    have hdiv_poch : (1 : ℂ) / (poch c r * poch (c + r) (m + n)) =
        (1 / poch c r) * (1 / poch (c + r) (m + n)) := by
      field_simp [hpcr, hpcm]
    rw [hpa₁, hpb₁, hpc, hpt₁, hpow]
    calc
      poch a₁ r * poch (a₁ + r) m * poch a₂ n * (poch b₁ r * poch (b₁ + r) m) * poch b₂ n *
            ((-1 : ℂ) ^ (r * k₁) * (-1 : ℂ) ^ (m * k₁)) *
            (poch (-(N₁ : ℂ)) (r * k₁) * poch (-(M₁ : ℂ)) (m * k₁)) *
            (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
            (poch c r * poch (c + r) (m + n) * ((r + m)! : ℂ) * (n ! : ℂ)) * y ^ n *
          (((r + m).descFactorial r : ℕ) : ℂ) * x ^ m
          = ((((r + m).descFactorial r : ℕ) : ℂ) / ((r + m)! : ℂ)) *
              (1 / (poch c r * poch (c + r) (m + n))) *
              ((-1 : ℂ) ^ (r * k₁) * poch a₁ r * poch b₁ r * poch (-(N₁ : ℂ)) (r * k₁) *
                (poch (a₁ + r) m * poch a₂ n * poch (b₁ + r) m * poch b₂ n *
                  (-1 : ℂ) ^ (m * k₁) * poch (-(M₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) *
                  poch (-(N₂ : ℂ)) (n * k₂) / (n ! : ℂ) * x ^ m * y ^ n)) := by
            ring
      _ = (1 / (m ! : ℂ)) * ((1 / poch c r) * (1 / poch (c + r) (m + n))) *
              ((-1 : ℂ) ^ (r * k₁) * poch a₁ r * poch b₁ r * poch (-(N₁ : ℂ)) (r * k₁) *
                (poch (a₁ + r) m * poch a₂ n * poch (b₁ + r) m * poch b₂ n *
                  (-1 : ℂ) ^ (m * k₁) * poch (-(M₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) *
                  poch (-(N₂ : ℂ)) (n * k₂) / (n ! : ℂ) * x ^ m * y ^ n)) := by
            rw [hfrac, hdiv_poch]
      _ = _ := by ring

/-- Repaired `x^r (∂/∂x)^r` derivative formula for `ℱ₃⁽¹⁾` in the terminating discrete regime. -/
theorem x_pow_mul_iteratedDeriv_x_discreteF3First
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ r : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    x ^ r * iteratedDeriv r
        (fun u ↦ discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u y) x =
      (-1 : ℂ) ^ (r * k₁) * poch a₁ r * poch b₁ r * poch (-(N₁ : ℂ)) (r * k₁) * x ^ r /
        poch c r *
        discreteF3First (a₁ + r) a₂ (b₁ + r) b₂ (c + r)
          ((N₁ : ℂ) - ((r * k₁ : ℕ) : ℂ)) (N₂ : ℂ) k₁ k₂ x y := by
  rw [iteratedDeriv_x_discreteF3First hc N₁ N₂ k₁ k₂ r hk₁ hk₂]
  ring

/-- `r`-th partial derivative `(∂/∂y)^r ℱ₃⁽¹⁾` in the terminating discrete regime (`c ∉ -ℕ`,
`t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`, `k₁, k₂ ≠ 0`). -/
theorem iteratedDeriv_y_discreteF3First
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ r : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    iteratedDeriv r (fun v ↦ discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x v) y =
      (-1 : ℂ) ^ (r * k₂) * poch a₂ r * poch b₂ r * poch (-(N₂ : ℂ)) (r * k₂) / poch c r *
        discreteF3First a₁ (a₂ + r) b₁ (b₂ + r) (c + r)
          (N₁ : ℂ) ((N₂ : ℂ) - ((r * k₂ : ℕ) : ℂ)) k₁ k₂ x y := by
  have hswap : ∀ v : ℂ, discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x v =
      discreteF3First a₂ a₁ b₂ b₁ c (N₂ : ℂ) (N₁ : ℂ) k₂ k₁ v x :=
    fun v ↦ discreteF3First_swap a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x v
  simp_rw [hswap]
  rw [iteratedDeriv_x_discreteF3First hc N₂ N₁ k₂ k₁ r hk₂ hk₁, discreteF3First_swap]

/-- Repaired `y^r (∂/∂y)^r` derivative formula for `ℱ₃⁽¹⁾` in the terminating discrete regime. -/
theorem y_pow_mul_iteratedDeriv_y_discreteF3First
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ r : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    y ^ r * iteratedDeriv r
        (fun v ↦ discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x v) y =
      (-1 : ℂ) ^ (r * k₂) * poch a₂ r * poch b₂ r * poch (-(N₂ : ℂ)) (r * k₂) * y ^ r /
        poch c r *
        discreteF3First a₁ (a₂ + r) b₁ (b₂ + r) (c + r)
          (N₁ : ℂ) ((N₂ : ℂ) - ((r * k₂ : ℕ) : ℂ)) k₁ k₂ x y := by
  rw [iteratedDeriv_y_discreteF3First hc N₁ N₂ k₁ k₂ r hk₁ hk₂]
  ring

private lemma discreteF3First_one_one_poly (u v : ℂ) :
    discreteF3First 1 1 1 1 1 (1 : ℂ) (1 : ℂ) 1 1 u v = 1 + u + v + (1 / 2 : ℂ) * u * v := by
  have hsum := discreteF3First_eq_sum_of_nat 1 1 1 1 1 1 1 1 1 one_ne_zero one_ne_zero u v
  norm_num at hsum
  rw [hsum, Finset.sum_product]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, discreteF3FirstTerm_def]
  norm_num [poch_zero, poch_one, poch_nat_one]
  ring

/-- Counterexample at `r = 2` showing that literal `θ^2 ℱ₃⁽¹⁾` does not match the right-hand
side of the higher-derivative formula in `x`: at `a₁ = a₂ = b₁ = b₂ = c = 1`, `t₁ = t₂ = 1`,
`k₁ = k₂ = 1`, `x = y = 1/2`, we have `θ^2 ℱ₃⁽¹⁾ = 5/8 ≠ 0`, whereas `(-1)₂ = 0`. -/
theorem eulerOp_sq_x_discreteF3First_ne :
    eulerOp (fun u ↦ eulerOp
        (fun w ↦ discreteF3First 1 1 1 1 1 (1 : ℂ) (1 : ℂ) 1 1 w (1 / 2 : ℂ)) u)
        (1 / 2 : ℂ) ≠
      (-1 : ℂ) ^ (2 * 1) * poch 1 2 * poch 1 2 * poch (-(1 : ℂ)) (2 * 1) *
          (1 / 2 : ℂ) ^ 2 / poch 1 2 *
        discreteF3First (1 + 2) 1 (1 + 2) 1 (1 + 2)
          ((1 : ℂ) - ((2 * 1 : ℕ) : ℂ)) (1 : ℂ) 1 1 (1 / 2 : ℂ) (1 / 2 : ℂ) := by
  have hpoch0 : poch (-(1 : ℂ)) (2 * 1) = 0 := by
    simpa using poch_neg_nat_mul_eq_zero (N := 1) (m := 2) (k := 1) (by omega)
  rw [hpoch0]
  simp only [mul_zero, zero_mul, zero_div]
  have hfn : (fun w : ℂ ↦ discreteF3First 1 1 1 1 1 (1 : ℂ) (1 : ℂ) 1 1 w (1 / 2 : ℂ)) =
      fun w ↦ (3 / 2 : ℂ) + (5 / 4 : ℂ) * w := by
    ext w
    rw [discreteF3First_one_one_poly]
    ring
  have h1 : (fun u : ℂ ↦ eulerOp
      (fun w ↦ discreteF3First 1 1 1 1 1 (1 : ℂ) (1 : ℂ) 1 1 w (1 / 2 : ℂ)) u) =
      fun u ↦ (5 / 4 : ℂ) * u := by
    ext u
    rw [hfn, eulerOp_apply]
    have hd : HasDerivAt (fun w : ℂ ↦ (3 / 2 : ℂ) + (5 / 4 : ℂ) * w) ((5 / 4 : ℂ) * 1) u :=
      ((hasDerivAt_id u).const_mul (5 / 4 : ℂ)).const_add (3 / 2 : ℂ)
    rw [hd.deriv]
    ring
  rw [h1, eulerOp_apply]
  have hd2 : HasDerivAt (fun u : ℂ ↦ (5 / 4 : ℂ) * u) ((5 / 4 : ℂ) * 1) (1 / 2 : ℂ) :=
    (hasDerivAt_id (1 / 2 : ℂ)).const_mul (5 / 4 : ℂ)
  rw [hd2.deriv]
  norm_num

/-- Counterexample at `r = 2` showing that literal `φ^2 ℱ₃⁽¹⁾` does not match the right-hand
side of the higher-derivative formula in `y` at `a₁ = a₂ = b₁ = b₂ = c = 1`, `t₁ = t₂ = 1`,
`k₁ = k₂ = 1`, `x = y = 1/2`. -/
theorem eulerOp_sq_y_discreteF3First_ne :
    eulerOp (fun v ↦ eulerOp
        (fun w ↦ discreteF3First 1 1 1 1 1 (1 : ℂ) (1 : ℂ) 1 1 (1 / 2 : ℂ) w) v)
        (1 / 2 : ℂ) ≠
      (-1 : ℂ) ^ (2 * 1) * poch 1 2 * poch 1 2 * poch (-(1 : ℂ)) (2 * 1) *
          (1 / 2 : ℂ) ^ 2 / poch 1 2 *
        discreteF3First 1 (1 + 2) 1 (1 + 2) (1 + 2)
          (1 : ℂ) ((1 : ℂ) - ((2 * 1 : ℕ) : ℂ)) 1 1 (1 / 2 : ℂ) (1 / 2 : ℂ) := by
  have hpoch0 : poch (-(1 : ℂ)) (2 * 1) = 0 := by
    simpa using poch_neg_nat_mul_eq_zero (N := 1) (m := 2) (k := 1) (by omega)
  rw [hpoch0]
  simp only [mul_zero, zero_mul, zero_div]
  have hswap : ∀ w : ℂ, discreteF3First 1 1 1 1 1 (1 : ℂ) (1 : ℂ) 1 1 (1 / 2 : ℂ) w =
      discreteF3First 1 1 1 1 1 (1 : ℂ) (1 : ℂ) 1 1 w (1 / 2 : ℂ) :=
    fun w ↦ discreteF3First_swap 1 1 1 1 1 1 1 1 1 (1 / 2) w
  simp_rw [hswap]
  have h0 := eulerOp_sq_x_discreteF3First_ne
  rw [hpoch0] at h0
  simpa only [mul_zero, zero_mul, zero_div] using h0

/-! ### 3. Power-Weighted Higher Derivatives (Eqs. (3.8)–(3.13) / `\label{4.14}` ff.) -/

/-- Power-weighted `r`-th partial derivative of `x^{b₁ + r - 1} ℱ₃⁽¹⁾` with respect to `x` on
`Complex.slitPlane`: `∂_x^r [x^{b₁ + r - 1} ℱ₃⁽¹⁾] = x^{b₁ - 1} (b₁)_r ℱ₃⁽¹⁾(b₁ + r)`. -/
theorem iteratedDeriv_x_cpow_mul_discreteF3First_b1
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hx : x ∈ Complex.slitPlane)
    (N₁ N₂ k₁ k₂ r : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    iteratedDeriv r (fun u : ℂ ↦
        u ^ (b₁ + (r : ℂ) - 1) * discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u y) x =
      x ^ (b₁ - 1) * poch b₁ r *
        discreteF3First a₁ a₂ (b₁ + r) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y := by
  let g : ℕ → ℂ := fun m ↦ ∑ n ∈ Finset.range (N₂ + 1),
    poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n *
      (-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁) *
      (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
      (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * y ^ n
  have hev : (fun u : ℂ ↦
      u ^ (b₁ + (r : ℂ) - 1) * discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u y)
      =ᶠ[𝓝 x] fun u : ℂ ↦ ∑ m ∈ Finset.range (N₁ + 1), g m * u ^ (b₁ + (r : ℂ) - 1 + (m : ℂ)) := by
    refine eventuallyEq_iff_exists_mem.mpr
      ⟨Complex.slitPlane, Complex.isOpen_slitPlane.mem_nhds hx, fun u hu ↦ ?_⟩
    have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero hu
    dsimp only
    rw [discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂, Finset.sum_product,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hpow : u ^ (b₁ + (r : ℂ) - 1) * u ^ m = u ^ (b₁ + (r : ℂ) - 1 + (m : ℂ)) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hu0]
    have hpull : ∑ n ∈ Finset.range (N₂ + 1),
        discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u y (m, n) =
        g m * u ^ m := by
      dsimp only [g]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [discreteF3FirstTerm_def]
      ring
    rw [hpull, mul_left_comm, hpow]
  have hderiv := iteratedDeriv_finset_sum_cpow_add (Finset.range (N₁ + 1))
    (b₁ + (r : ℂ) - 1) id g r hx
  simp only [id_eq] at hderiv
  rw [hev.iteratedDeriv_eq r, hderiv]
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  rw [discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂, Finset.sum_product,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpoch : (-1 : ℂ) ^ r * poch (-(b₁ + (r : ℂ) - 1 + (m : ℂ))) r = poch (b₁ + m) r := by
    rw [poch_neg_eq_neg_one_pow_mul_poch_sub, ← mul_assoc, ← mul_pow]
    have harg : b₁ + (r : ℂ) - 1 + (m : ℂ) - (r : ℂ) + 1 = b₁ + (m : ℂ) := by ring
    simp [harg]
  have hpow : x ^ (b₁ + (r : ℂ) - 1 + (m : ℂ) - (r : ℂ)) = x ^ (b₁ - 1) * x ^ m := by
    rw [← Complex.cpow_natCast x m, ← Complex.cpow_add _ _ hx0]
    congr 1; ring
  rw [hpoch, hpow]
  dsimp only [g]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [discreteF3FirstTerm_def]
  have hpb : poch b₁ m * poch (b₁ + m) r = poch b₁ r * poch (b₁ + r) m := by
    rw [← poch_add, ← poch_add_comm]
  calc
    poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
          poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
          (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * y ^ n *
        (poch (b₁ + m) r * (x ^ (b₁ - 1) * x ^ m))
        = poch a₁ m * poch a₂ n * (poch b₁ m * poch (b₁ + m) r) * poch b₂ n *
            (-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁) *
            (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
            (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * (x ^ (b₁ - 1) * x ^ m) * y ^ n := by ring
    _ = _ := by rw [hpb]; ring

/-- Power-weighted `r`-th partial derivative of `y^{b₂ + r - 1} ℱ₃⁽¹⁾` with respect to `y` on
`Complex.slitPlane`: `∂_y^r [y^{b₂ + r - 1} ℱ₃⁽¹⁾] = y^{b₂ - 1} (b₂)_r ℱ₃⁽¹⁾(b₂ + r)`. -/
theorem iteratedDeriv_y_cpow_mul_discreteF3First_b2
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hy : y ∈ Complex.slitPlane)
    (N₁ N₂ k₁ k₂ r : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    iteratedDeriv r (fun v : ℂ ↦
        v ^ (b₂ + (r : ℂ) - 1) * discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x v) y =
      y ^ (b₂ - 1) * poch b₂ r *
        discreteF3First a₁ a₂ b₁ (b₂ + r) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y := by
  have hswap : ∀ v : ℂ, discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x v =
      discreteF3First a₂ a₁ b₂ b₁ c (N₂ : ℂ) (N₁ : ℂ) k₂ k₁ v x :=
    fun v ↦ discreteF3First_swap a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x v
  simp_rw [hswap]
  rw [iteratedDeriv_x_cpow_mul_discreteF3First_b1 hy N₂ N₁ k₂ k₁ r hk₂ hk₁, discreteF3First_swap]

private lemma discreteF3First_symm_a1_b1
    (a₁ a₂ b₁ b₂ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteF3First a₁ a₂ b₁ b₂ c t₁ t₂ k₁ k₂ x y =
      discreteF3First b₁ a₂ a₁ b₂ c t₁ t₂ k₁ k₂ x y := by
  rw [discreteF3First_def, discreteF3First_def]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  simp only [discreteF3FirstTerm_def]
  ring

/-- Power-weighted `r`-th partial derivative of `x^{a₁ + r - 1} ℱ₃⁽¹⁾` with respect to `x` on
`Complex.slitPlane`: `∂_x^r [x^{a₁ + r - 1} ℱ₃⁽¹⁾] = x^{a₁ - 1} (a₁)_r ℱ₃⁽¹⁾(a₁ + r)`. -/
theorem iteratedDeriv_x_cpow_mul_discreteF3First_a1
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hx : x ∈ Complex.slitPlane)
    (N₁ N₂ k₁ k₂ r : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    iteratedDeriv r (fun u : ℂ ↦
        u ^ (a₁ + (r : ℂ) - 1) * discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u y) x =
      x ^ (a₁ - 1) * poch a₁ r *
        discreteF3First (a₁ + r) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y := by
  simp_rw [discreteF3First_symm_a1_b1 a₁ a₂ b₁ b₂]
  rw [iteratedDeriv_x_cpow_mul_discreteF3First_b1 hx N₁ N₂ k₁ k₂ r hk₁ hk₂,
    discreteF3First_symm_a1_b1 (a₁ + r) a₂ b₁ b₂]

/-- Power-weighted `r`-th partial derivative of `y^{a₂ + r - 1} ℱ₃⁽¹⁾` with respect to `y` on
`Complex.slitPlane`: `∂_y^r [y^{a₂ + r - 1} ℱ₃⁽¹⁾] = y^{a₂ - 1} (a₂)_r ℱ₃⁽¹⁾(a₂ + r)`. -/
theorem iteratedDeriv_y_cpow_mul_discreteF3First_a2
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hy : y ∈ Complex.slitPlane)
    (N₁ N₂ k₁ k₂ r : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    iteratedDeriv r (fun v : ℂ ↦
        v ^ (a₂ + (r : ℂ) - 1) * discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x v) y =
      y ^ (a₂ - 1) * poch a₂ r *
        discreteF3First a₁ (a₂ + r) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y := by
  have hswap : ∀ v : ℂ, discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x v =
      discreteF3First a₂ a₁ b₂ b₁ c (N₂ : ℂ) (N₁ : ℂ) k₂ k₁ v x :=
    fun v ↦ discreteF3First_swap a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x v
  simp_rw [hswap]
  rw [iteratedDeriv_x_cpow_mul_discreteF3First_a1 hy N₂ N₁ k₂ k₁ r hk₂ hk₁, discreteF3First_swap]

private lemma neg_one_pow_poch_c_ratio {c : ℂ} {r k : ℕ}
    (hcr : NonPosIntFree (c - (r : ℂ))) :
    (-1 : ℂ) ^ r * poch (-(c - 1 + (k : ℂ))) r / poch c k =
      (-1 : ℂ) ^ r * poch (1 - c) r / poch (c - (r : ℂ)) k := by
  have hc0 : NonPosIntFree c := by simpa using hcr.of_sub_nat (Nat.zero_le r)
  have hpc : poch c k ≠ 0 := hc0.poch_ne_zero k
  have hpcr : poch (c - (r : ℂ)) k ≠ 0 := hcr.poch_ne_zero k
  have hL : (-1 : ℂ) ^ r * poch (-(c - 1 + (k : ℂ))) r = poch (c - (r : ℂ) + k) r := by
    rw [poch_neg_eq_neg_one_pow_mul_poch_sub, ← mul_assoc, ← mul_pow]
    have harg : c - 1 + (k : ℂ) - (r : ℂ) + 1 = c - (r : ℂ) + (k : ℂ) := by ring
    simp [harg]
  have hR : (-1 : ℂ) ^ r * poch (1 - c) r = poch (c - (r : ℂ)) r := by
    rw [poch_one_sub_eq_neg_one_pow_mul_poch, ← mul_assoc, ← mul_pow]
    simp
  rw [hL, hR, div_eq_div_iff hpc hpcr, mul_comm (poch (c - (r : ℂ) + k) r) _,
    ← poch_add (c - (r : ℂ)) k r, Nat.add_comm k r, poch_add (c - (r : ℂ)) r k,
    show c - (r : ℂ) + (r : ℂ) = c by ring]

/-- Power-weighted `r`-th partial derivative lowering `c` to `c - r` in `(x, x y)`:
`∂_x^r [x^{c - 1} ℱ₃⁽¹⁾(..., x, x y)] =`
`(-1)^r (1 - c)_r x^{c - r - 1} ℱ₃⁽¹⁾(...; c - r; ..., x, x y)`. -/
theorem iteratedDeriv_x_cpow_mul_discreteF3First_c
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hx : x ∈ Complex.slitPlane)
    (N₁ N₂ k₁ k₂ r : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hcr : NonPosIntFree (c - (r : ℂ))) :
    iteratedDeriv r (fun u : ℂ ↦
        u ^ (c - 1) * discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u (u * y)) x =
      (-1 : ℂ) ^ r * poch (1 - c) r * x ^ (c - (r : ℂ) - 1) *
        discreteF3First a₁ a₂ b₁ b₂ (c - (r : ℂ)) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x (x * y) := by
  let S : Finset (ℕ × ℕ) := Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1)
  let g : ℕ × ℕ → ℂ := fun p ↦
    poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
      (-1 : ℂ) ^ (p.1 * k₁) * poch (-(N₁ : ℂ)) (p.1 * k₁) *
      (-1 : ℂ) ^ (p.2 * k₂) * poch (-(N₂ : ℂ)) (p.2 * k₂) /
      (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) * y ^ p.2
  have hev : (fun u : ℂ ↦
      u ^ (c - 1) * discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u (u * y))
      =ᶠ[𝓝 x] fun u : ℂ ↦ ∑ p ∈ S, g p * u ^ (c - 1 + ((p.1 + p.2 : ℕ) : ℂ)) := by
    refine eventuallyEq_iff_exists_mem.mpr
      ⟨Complex.slitPlane, Complex.isOpen_slitPlane.mem_nhds hx, fun u hu ↦ ?_⟩
    have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero hu
    dsimp only
    rw [discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    simp only [discreteF3FirstTerm_def, g]
    have hpow : u ^ (c - 1) * u ^ (m + n) = u ^ (c - 1 + ((m + n : ℕ) : ℂ)) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hu0]
    rw [mul_pow]
    calc
      u ^ (c - 1) *
          (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
            poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
            (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * u ^ m * (u ^ n * y ^ n))
          = (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
              poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * y ^ n) *
            (u ^ (c - 1) * (u ^ m * u ^ n)) := by ring
      _ = _ := by rw [← pow_add, hpow]
  rw [hev.iteratedDeriv_eq r,
    iteratedDeriv_finset_sum_cpow_add S (c - 1) (fun p ↦ p.1 + p.2) g r hx]
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  rw [discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  simp only [discreteF3FirstTerm_def, g]
  have hpow : x ^ (c - 1 + ((m + n : ℕ) : ℂ) - (r : ℂ)) =
      x ^ (c - (r : ℂ) - 1) * (x ^ m * x ^ n) := by
    rw [← pow_add, ← Complex.cpow_natCast x (m + n), ← Complex.cpow_add _ _ hx0]
    congr 1; ring
  have hrat := neg_one_pow_poch_c_ratio (c := c) (r := r) (k := m + n) hcr
  rw [hpow, mul_pow]
  calc
    poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
          poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
          (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * y ^ n *
        ((-1 : ℂ) ^ r * poch (-(c - 1 + ((m + n : ℕ) : ℂ))) r *
          (x ^ (c - (r : ℂ) - 1) * (x ^ m * x ^ n)))
        = ((-1 : ℂ) ^ r * poch (-(c - 1 + ((m + n : ℕ) : ℂ))) r / poch c (m + n)) *
            (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
              poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              ((m ! : ℂ) * (n ! : ℂ)) * x ^ (c - (r : ℂ) - 1) * x ^ m * (x ^ n * y ^ n)) := by
          ring
    _ = _ := by
          rw [hrat]
          ring

/-- Power-weighted `r`-th partial derivative lowering `c` to `c - r` in `(x y, y)`:
`∂_y^r [y^{c - 1} ℱ₃⁽¹⁾(..., x y, y)] =`
`(-1)^r (1 - c)_r y^{c - r - 1} ℱ₃⁽¹⁾(...; c - r; ..., x y, y)`. -/
theorem iteratedDeriv_y_cpow_mul_discreteF3First_c
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hy : y ∈ Complex.slitPlane)
    (N₁ N₂ k₁ k₂ r : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hcr : NonPosIntFree (c - (r : ℂ))) :
    iteratedDeriv r (fun v : ℂ ↦
        v ^ (c - 1) * discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (x * v) v) y =
      (-1 : ℂ) ^ r * poch (1 - c) r * y ^ (c - (r : ℂ) - 1) *
        discreteF3First a₁ a₂ b₁ b₂ (c - (r : ℂ)) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (x * y) y := by
  have hswap : ∀ v : ℂ, discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (x * v) v =
      discreteF3First a₂ a₁ b₂ b₁ c (N₂ : ℂ) (N₁ : ℂ) k₂ k₁ v (v * x) := by
    intro v
    rw [discreteF3First_swap, mul_comm v x]
  simp_rw [hswap]
  rw [iteratedDeriv_x_cpow_mul_discreteF3First_c hy N₂ N₁ k₂ k₁ r hk₂ hk₁ hcr,
    discreteF3First_swap, mul_comm y x]

/-! ### 4. Finite and Infinite Summation Formulae (Theorem 4.1, `\label{5.1}`–`\label{5.3}`) -/

private lemma sum_choose_descFactorial_poch (r m : ℕ) (b : ℂ) :
    ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) * (m.descFactorial s : ℂ) * poch (b + s) (m - s) =
      poch (b + r) m := by
  induction r generalizing b m with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.descFactorial_zero, mul_one,
      Nat.cast_zero, add_zero, Nat.sub_zero, one_mul, Nat.choose_succ_succ, Nat.cast_add]
    simp_rw [add_mul, Finset.sum_add_distrib]
    have hshift : poch b m + ∑ s ∈ Finset.range (r + 1),
        (r.choose (s + 1) : ℂ) * (m.descFactorial (s + 1) : ℂ) *
          poch (b + ((s : ℂ) + 1)) (m - (s + 1)) =
        ∑ s ∈ Finset.range (r + 1),
          (r.choose s : ℂ) * (m.descFactorial s : ℂ) * poch (b + s) (m - s) := by
      rw [Finset.sum_range_succ' (fun s ↦ (r.choose s : ℂ) * (m.descFactorial s : ℂ) *
          poch (b + s) (m - s)) r]
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.descFactorial_zero, one_mul,
        Nat.cast_zero, add_zero, Nat.sub_zero]
      rw [add_comm (poch b m), Finset.sum_range_succ (fun s ↦ (r.choose (s + 1) : ℂ) *
          (m.descFactorial (s + 1) : ℂ) * poch (b + ((s : ℂ) + 1)) (m - (s + 1))) r,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r), Nat.cast_zero, zero_mul, zero_mul, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      push_cast
      rfl
    rw [show (∑ s ∈ Finset.range (r + 1), (r.choose s : ℂ) * (m.descFactorial (s + 1) : ℂ) *
            poch (b + ((s : ℂ) + 1)) (m - (s + 1))) +
          (∑ s ∈ Finset.range (r + 1), (r.choose (s + 1) : ℂ) * (m.descFactorial (s + 1) : ℂ) *
            poch (b + ((s : ℂ) + 1)) (m - (s + 1))) + poch b m =
        (poch b m + ∑ s ∈ Finset.range (r + 1), (r.choose (s + 1) : ℂ) *
            (m.descFactorial (s + 1) : ℂ) * poch (b + ((s : ℂ) + 1)) (m - (s + 1))) +
          ∑ s ∈ Finset.range (r + 1), (r.choose s : ℂ) * (m.descFactorial (s + 1) : ℂ) *
            poch (b + ((s : ℂ) + 1)) (m - (s + 1)) by ring,
      hshift, ih m b]
    cases m with
    | zero => simp
    | succ m =>
      have hdesc : ∀ s : ℕ, ((m + 1).descFactorial (s + 1) : ℂ) =
          ((m + 1 : ℕ) : ℂ) * (m.descFactorial s : ℂ) := by
        intro s
        exact_mod_cast Nat.succ_descFactorial_succ m s
      have hsec : ∑ s ∈ Finset.range (r + 1),
          (r.choose s : ℂ) * (((m + 1).descFactorial (s + 1) : ℕ) : ℂ) *
            poch (b + ((s : ℂ) + 1)) (m + 1 - (s + 1)) =
          ((m + 1 : ℕ) : ℂ) * ∑ s ∈ Finset.range (r + 1),
            (r.choose s : ℂ) * (m.descFactorial s : ℂ) * poch (b + 1 + s) (m - s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hdesc s, Nat.add_sub_add_right]
        have hb : b + ((s : ℂ) + 1) = b + 1 + (s : ℂ) := by ring
        rw [hb]
        ring
      rw [hsec, ih m (b + 1), poch_succ_left (b + r) m,
        show b + 1 + r = b + r + 1 by ring,
        show b + ((r : ℂ) + 1) = b + r + 1 by ring,
        poch_succ_right (b + r + 1) m]
      push_cast
      ring

/-- Finite binomial-shift summation formula in `b₁ + r` for `ℱ₃⁽¹⁾` in the terminating discrete
regime (`c ∉ -ℕ`, `t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`, `k₁, k₂ ≠ 0`). -/
theorem discreteF3First_b1_add_nat
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ r : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    discreteF3First a₁ a₂ (b₁ + r) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) *
          (poch a₁ s * (-1 : ℂ) ^ (s * k₁) * poch (-(N₁ : ℂ)) (s * k₁) / poch c s) *
          x ^ s *
          discreteF3First (a₁ + s) a₂ (b₁ + s) b₂ (c + s)
            ((N₁ : ℂ) - ((s * k₁ : ℕ) : ℂ)) (N₂ : ℂ) k₁ k₂ x y := by
  have hrhs_s : ∀ s ∈ Finset.range (r + 1),
      (r.choose s : ℂ) * (poch a₁ s * (-1 : ℂ) ^ (s * k₁) * poch (-(N₁ : ℂ)) (s * k₁) / poch c s) *
          x ^ s *
          discreteF3First (a₁ + s) a₂ (b₁ + s) b₂ (c + s)
            ((N₁ : ℂ) - ((s * k₁ : ℕ) : ℂ)) (N₂ : ℂ) k₁ k₂ x y =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        if s ≤ p.1 then
          (r.choose s : ℂ) * (p.1.descFactorial s : ℂ) * poch (b₁ + s) (p.1 - s) *
            (poch a₁ p.1 * poch a₂ p.2 * poch b₂ p.2 *
              (-1 : ℂ) ^ (p.1 * k₁) * poch (-(N₁ : ℂ)) (p.1 * k₁) *
              (-1 : ℂ) ^ (p.2 * k₂) * poch (-(N₂ : ℂ)) (p.2 * k₂) /
              (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) * x ^ p.1 * y ^ p.2)
        else 0 := by
    intro s _
    by_cases hNs : N₁ < s * k₁
    · have hpoch0 : poch (-(N₁ : ℂ)) (s * k₁) = 0 := poch_neg_nat_mul_eq_zero hNs
      rw [hpoch0, mul_zero, zero_div, mul_zero, zero_mul, zero_mul]
      symm
      refine Finset.sum_eq_zero fun ⟨m, n⟩ _ ↦ ?_
      split_ifs with hsm
      · have hlt : N₁ < m * k₁ := lt_of_lt_of_le hNs (Nat.mul_le_mul_right k₁ hsm)
        simp [poch_neg_nat_mul_eq_zero hlt]
      · rfl
    · push Not at hNs
      set M₁ : ℕ := N₁ - s * k₁
      have hM₁_cast : (N₁ : ℂ) - ((s * k₁ : ℕ) : ℂ) = (M₁ : ℂ) := by
        rw [Nat.cast_sub hNs]
      have hk₁_pos : 1 ≤ k₁ := Nat.pos_of_ne_zero hk₁
      have hs_le : s ≤ N₁ := le_trans (Nat.le_mul_of_pos_right s hk₁_pos) hNs
      have hM₁_le : M₁ + 1 ≤ N₁ + 1 - s := by
        have : s ≤ s * k₁ := Nat.le_mul_of_pos_right s hk₁_pos
        omega
      rw [hM₁_cast, discreteF3First_eq_sum_of_nat _ _ _ _ _ M₁ N₂ k₁ k₂ hk₁ hk₂,
        Finset.mul_sum, Finset.sum_product, Finset.sum_product]
      have hsplit : N₁ + 1 = s + (N₁ + 1 - s) := by omega
      have hsplit_sum := Finset.sum_range_add (fun m ↦ ∑ n ∈ Finset.range (N₂ + 1),
        if s ≤ m then
          (r.choose s : ℂ) * (m.descFactorial s : ℂ) * poch (b₁ + s) (m - s) *
            (poch a₁ m * poch a₂ n * poch b₂ n *
              (-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁) *
              (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n)
        else 0) s (N₁ + 1 - s)
      rw [← hsplit] at hsplit_sum
      rw [hsplit_sum]
      have hzero : ∑ m ∈ Finset.range s, ∑ n ∈ Finset.range (N₂ + 1),
          (if s ≤ m then
            (r.choose s : ℂ) * (m.descFactorial s : ℂ) * poch (b₁ + s) (m - s) *
              (poch a₁ m * poch a₂ n * poch b₂ n *
                (-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁) *
                (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
                (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n _ ↦ ?_
        have hlt : ¬ s ≤ m := by have := Finset.mem_range.mp hm; omega
        simp [hlt]
      rw [hzero, zero_add]
      have htrunc :
          (∑ m ∈ Finset.range (N₁ + 1 - s), ∑ n ∈ Finset.range (N₂ + 1),
            if s ≤ s + m then
              (r.choose s : ℂ) * ((s + m).descFactorial s : ℂ) * poch (b₁ + s) (s + m - s) *
                (poch a₁ (s + m) * poch a₂ n * poch b₂ n *
                  (-1 : ℂ) ^ ((s + m) * k₁) * poch (-(N₁ : ℂ)) ((s + m) * k₁) *
                  (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
                  (poch c (s + m + n) * ((s + m)! : ℂ) * (n ! : ℂ)) * x ^ (s + m) * y ^ n)
            else 0) =
          ∑ m ∈ Finset.range (M₁ + 1), ∑ n ∈ Finset.range (N₂ + 1),
            (r.choose s : ℂ) * ((s + m).descFactorial s : ℂ) * poch (b₁ + s) m *
              (poch a₁ (s + m) * poch a₂ n * poch b₂ n *
                (-1 : ℂ) ^ ((s + m) * k₁) * poch (-(N₁ : ℂ)) ((s + m) * k₁) *
                (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
                (poch c (s + m + n) * ((s + m)! : ℂ) * (n ! : ℂ)) * x ^ (s + m) * y ^ n) := by
        symm
        rw [← Finset.sum_subset (Finset.range_mono hM₁_le)]
        · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          simp
        · intro m _ hm
          simp only [Finset.mem_range, not_lt] at hm
          refine Finset.sum_eq_zero fun n _ ↦ ?_
          have hlt : N₁ < (s + m) * k₁ := by
            rw [Nat.add_mul]
            have : M₁ < m * k₁ := lt_of_lt_of_le (Nat.lt_of_succ_le hm)
              (Nat.le_mul_of_pos_right m hk₁_pos)
            omega
          simp [poch_neg_nat_mul_eq_zero hlt]
      rw [htrunc]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [discreteF3FirstTerm_def]
      have hdesc : ((s + m).descFactorial s : ℕ) * m ! = (s + m)! := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (s !)]
        simpa [Nat.add_sub_cancel_left] using
          Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right s m)
      have hdescC : (((s + m).descFactorial s : ℕ) : ℂ) * (m ! : ℂ) = ((s + m)! : ℂ) := by
        exact_mod_cast hdesc
      have hsf : ((s + m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s + m))
      have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hfrac : (((s + m).descFactorial s : ℕ) : ℂ) / ((s + m)! : ℂ) = 1 / (m ! : ℂ) := by
        rw [div_eq_div_iff hsf hmf, one_mul, hdescC]
      have hpcs : poch c s ≠ 0 := hc.poch_ne_zero s
      have hpcm : poch (c + s) (m + n) ≠ 0 := (hc.add_nat s).poch_ne_zero (m + n)
      have hdiv_poch : (1 : ℂ) / (poch c s * poch (c + s) (m + n)) =
          (1 / poch c s) * (1 / poch (c + s) (m + n)) := by
        field_simp [hpcs, hpcm]
      have hpa₁ : poch a₁ (s + m) = poch a₁ s * poch (a₁ + s) m := poch_add a₁ s m
      have hpc : poch c (s + m + n) = poch c s * poch (c + s) (m + n) := by
        rw [Nat.add_assoc, poch_add]
      have hpt₁ : poch (-(N₁ : ℂ)) ((s + m) * k₁) =
          poch (-(N₁ : ℂ)) (s * k₁) * poch (-(M₁ : ℂ)) (m * k₁) := by
        rw [Nat.add_mul, poch_add]
        congr 2
        rw [← hM₁_cast]
        ring
      have hpow1 : (-1 : ℂ) ^ ((s + m) * k₁) = (-1 : ℂ) ^ (s * k₁) * (-1 : ℂ) ^ (m * k₁) := by
        rw [Nat.add_mul, pow_add]
      have hpowx : x ^ (s + m) = x ^ s * x ^ m := pow_add x s m
      rw [hpa₁, hpc, hpt₁, hpow1, hpowx]
      calc
        (r.choose s : ℂ) *
            (poch a₁ s * (-1 : ℂ) ^ (s * k₁) * poch (-(N₁ : ℂ)) (s * k₁) / poch c s) * x ^ s *
            (poch (a₁ + s) m * poch a₂ n * poch (b₁ + s) m * poch b₂ n *
              (-1 : ℂ) ^ (m * k₁) * poch (-(M₁ : ℂ)) (m * k₁) *
              (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch (c + s) (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n)
            = (1 / (m ! : ℂ)) * ((1 / poch c s) * (1 / poch (c + s) (m + n))) *
                ((r.choose s : ℂ) * poch (b₁ + s) m *
                  (poch a₁ s * poch (a₁ + s) m * poch a₂ n * poch b₂ n *
                    ((-1 : ℂ) ^ (s * k₁) * (-1 : ℂ) ^ (m * k₁)) *
                    (poch (-(N₁ : ℂ)) (s * k₁) * poch (-(M₁ : ℂ)) (m * k₁)) *
                    (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) / (n ! : ℂ) *
                    (x ^ s * x ^ m) * y ^ n)) := by ring
        _ = ((((s + m).descFactorial s : ℕ) : ℂ) / ((s + m)! : ℂ)) *
                (1 / (poch c s * poch (c + s) (m + n))) *
                ((r.choose s : ℂ) * poch (b₁ + s) m *
                  (poch a₁ s * poch (a₁ + s) m * poch a₂ n * poch b₂ n *
                    ((-1 : ℂ) ^ (s * k₁) * (-1 : ℂ) ^ (m * k₁)) *
                    (poch (-(N₁ : ℂ)) (s * k₁) * poch (-(M₁ : ℂ)) (m * k₁)) *
                    (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) / (n ! : ℂ) *
                    (x ^ s * x ^ m) * y ^ n)) := by rw [hfrac, hdiv_poch]
        _ = _ := by ring
  rw [Finset.sum_congr rfl hrhs_s, Finset.sum_comm,
    discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  have hdesc_zero : ∀ s ∈ Finset.range (r + 1),
      (if s ≤ m then
        (r.choose s : ℂ) * (m.descFactorial s : ℂ) * poch (b₁ + s) (m - s) *
          (poch a₁ m * poch a₂ n * poch b₂ n *
            (-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁) *
            (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
            (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n)
      else 0) =
      (r.choose s : ℂ) * (m.descFactorial s : ℂ) * poch (b₁ + s) (m - s) *
        (poch a₁ m * poch a₂ n * poch b₂ n *
          (-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁) *
          (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
          (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) := by
    intro s _
    split_ifs with hsm
    · rfl
    · have hm_lt : m < s := lt_of_not_ge hsm
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hm_lt]
  rw [Finset.sum_congr rfl hdesc_zero, ← Finset.sum_mul, sum_choose_descFactorial_poch]
  simp only [discreteF3FirstTerm_def]
  ring

/-- Finite binomial-shift summation formula in `b₂ + r` for `ℱ₃⁽¹⁾` in the terminating discrete
regime (`c ∉ -ℕ`, `t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`, `k₁, k₂ ≠ 0`). -/
theorem discreteF3First_b2_add_nat
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ r : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    discreteF3First a₁ a₂ b₁ (b₂ + r) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) *
          (poch a₂ s * (-1 : ℂ) ^ (s * k₂) * poch (-(N₂ : ℂ)) (s * k₂) / poch c s) *
          y ^ s *
          discreteF3First a₁ (a₂ + s) b₁ (b₂ + s) (c + s)
            (N₁ : ℂ) ((N₂ : ℂ) - ((s * k₂ : ℕ) : ℂ)) k₁ k₂ x y := by
  rw [discreteF3First_swap, discreteF3First_b1_add_nat hc N₂ N₁ k₂ k₁ r hk₂ hk₁]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [discreteF3First_swap]

/-- Infinite parameter-shift generating series for `ℱ₃⁽¹⁾` in `HasSum` form for `‖z‖ < 1` in
the terminating discrete regime (`t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`, `k₁, k₂ ≠ 0`):
`∑_{r = 0}^∞ ((a₁)_r / r!) z^r ℱ₃⁽¹⁾(a₁ + r, ...) =`
`(1 - z)^{-a₁} ℱ₃⁽¹⁾(a₁, ...; x / (1 - z), y)`. -/
theorem hasSum_discreteF3First_a1_add
    {a₁ a₂ b₁ b₂ c x y z : ℂ} (hz : ‖z‖ < 1)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    HasSum
      (fun r : ℕ ↦ (poch a₁ r / (r ! : ℂ)) * z ^ r *
        discreteF3First (a₁ + r) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y)
      ((1 - z) ^ (-a₁) *
        discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (x / (1 - z)) y) := by
  let S : Finset (ℕ × ℕ) := Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1)
  have hterm : ∀ r : ℕ,
      (poch a₁ r / (r ! : ℂ)) * z ^ r *
        discreteF3First (a₁ + r) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      ∑ p ∈ S,
        (poch (a₁ + (p.1 : ℂ)) r / (r ! : ℂ) * z ^ r) *
          discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p := by
    intro r
    rw [discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    simp only [discreteF3FirstTerm_def]
    have hpa : poch a₁ r * poch (a₁ + r) m = poch a₁ m * poch (a₁ + m) r := by
      rw [← poch_add, ← poch_add_comm]
    calc
      (poch a₁ r / (r ! : ℂ)) * z ^ r *
          (poch (a₁ + r) m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
            poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
            (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n)
          = ((poch a₁ r * poch (a₁ + r) m) / (r ! : ℂ) * z ^ r) *
              (poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
                poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
                (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) := by ring
      _ = ((poch a₁ m * poch (a₁ + m) r) / (r ! : ℂ) * z ^ r) *
              (poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
                poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
                (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) := by rw [hpa]
      _ = _ := by ring
  simp_rw [hterm]
  have hsum_p : ∀ p ∈ S, HasSum
      (fun r : ℕ ↦ (poch (a₁ + (p.1 : ℂ)) r / (r ! : ℂ) * z ^ r) *
        discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p)
      ((1 - z) ^ (-(a₁ + (p.1 : ℂ))) *
        discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p) :=
    fun p _ ↦ (hasSum_poch_div_factorial_mul_pow hz).mul_right _
  have hsum := hasSum_sum hsum_p
  have heq :
      ((1 - z) ^ (-a₁) *
        discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (x / (1 - z)) y) =
      ∑ p ∈ S, (1 - z) ^ (-(a₁ + (p.1 : ℂ))) *
        discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p := by
    rw [discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    have h1z : 1 - z ≠ 0 := by
      intro h
      have : ‖z‖ = 1 := by
        have hz1 : z = 1 := sub_eq_zero.mp h |>.symm
        simp [hz1]
      linarith
    have hpow1z : (1 - z) ^ (-(a₁ + (m : ℂ))) = (1 - z) ^ (-a₁) * (1 - z) ^ (-(m : ℂ)) := by
      rw [show -(a₁ + (m : ℂ)) = -a₁ + (-(m : ℂ)) by ring, Complex.cpow_add _ _ h1z]
    have hpow_div : (1 - z) ^ (-(m : ℂ)) * x ^ m = (x / (1 - z)) ^ m := by
      rw [Complex.cpow_neg, Complex.cpow_natCast, div_pow]
      ring
    simp only [discreteF3FirstTerm_def]
    rw [hpow1z]
    calc
      (1 - z) ^ (-a₁) *
          (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
            poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
            (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * (x / (1 - z)) ^ m * y ^ n)
          = (1 - z) ^ (-a₁) *
              (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
                poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
                (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) *
                ((1 - z) ^ (-(m : ℂ)) * x ^ m) * y ^ n) := by rw [hpow_div]
      _ = _ := by ring
  rwa [← heq] at hsum

/-- Infinite parameter-shift generating series for `ℱ₃⁽¹⁾` in `tsum` form for `‖z‖ < 1` in the
terminating discrete regime (`t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`, `k₁, k₂ ≠ 0`). -/
theorem tsum_discreteF3First_a1_add
    {a₁ a₂ b₁ b₂ c x y z : ℂ} (hz : ‖z‖ < 1)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (∑' r : ℕ, (poch a₁ r / (r ! : ℂ)) * z ^ r *
        discreteF3First (a₁ + r) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y) =
      (1 - z) ^ (-a₁) *
        discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (x / (1 - z)) y :=
  (hasSum_discreteF3First_a1_add hz N₁ N₂ k₁ k₂ hk₁ hk₂).tsum_eq

end Papers.arxiv_2401_07509
