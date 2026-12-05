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
public import Papers.arxiv_2401_07509.SecondBasicsAndIntegrals

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Differential Formulae and Summation Identities for `ℱ₃⁽²⁾`

This module formalizes the differential formulae and finite/infinite summation identities for the
second discrete Appell function `ℱ₃⁽²⁾` from Section 6 (`main.tex` lines 729–800) of Dwivedi and
Sahai (`arXiv:2401.07509`, 2024-01-15), in the terminating discrete regime `t = N : ℕ`, `k ≠ 0`,
under standard Lean axioms.

## Source correspondence (`main.tex`, Section 6)

* Subsection "Differential formulae", lines 739–742 (eq. (6.8) and following `φ^r` display):
  - `iteratedDeriv_x_discreteF3Second`, `x_pow_mul_iteratedDeriv_x_discreteF3Second`,
    `iteratedDeriv_y_discreteF3Second`, `y_pow_mul_iteratedDeriv_y_discreteF3Second`: repaired
    `r`-th partial derivative identities in `x` and `y`.
  - `eulerOp_sq_x_discreteF3Second_ne`, `eulerOp_sq_y_discreteF3Second_ne`: explicit `r = 2`
    counterexamples disproving literal `θ^2` and `φ^2`.
* Lines 743–755 (eqs. (6.9)–(6.14)): all six power-weighted `r`-th derivative identities on
  `Complex.slitPlane`:
  - `iteratedDeriv_x_cpow_mul_discreteF3Second_b1`, `iteratedDeriv_y_cpow_mul_discreteF3Second_b2`,
    `iteratedDeriv_x_cpow_mul_discreteF3Second_a1`, `iteratedDeriv_y_cpow_mul_discreteF3Second_a2`,
    `iteratedDeriv_x_cpow_mul_discreteF3Second_c`, `iteratedDeriv_y_cpow_mul_discreteF3Second_c`.
* Subsection "Finite and infinite sums", Theorem 6.2 (lines 788–795, eqs. (6.15)–(6.16)):
  - `discreteF3Second_b1_add_nat`, `discreteF3Second_b2_add_nat`: finite binomial-shift sums.
* Lines 797–800 (eq. (6.17)):
  - `hasSum_discreteF3Second_a1_add`, `tsum_discreteF3Second_a1_add`: infinite parameter-shift
    transformation in `a₁` for `‖z‖ < 1`.

## Formalization Notes

* Section 6 (lines 739–742, eq. (6.8) and following display) writes `θ^r ℱ₃⁽²⁾` and `φ^r ℱ₃⁽²⁾`
  for `θ = x ∂_x` and `φ = y ∂_y`. While valid for `r = 0, 1`, for `r ≥ 2` the right-hand sides
  equal `x^r ∂_x^r ℱ₃⁽²⁾` and `y^r ∂_y^r ℱ₃⁽²⁾`, not `θ^r` and `φ^r`, as disproved at `r = 2`
  in `eulerOp_sq_x_discreteF3Second_ne` and `eulerOp_sq_y_discreteF3Second_ne`.
-/

public section

noncomputable section

open scoped Nat BigOperators Topology
open Filter Finset

namespace Papers.arxiv_2401_07509

/-! ### 1. Shared Finite-Sum Helpers and Higher Derivatives in `x` and `y` -/

private lemma descFactorial_div_poch_mul_fac {c : ℂ} (hc : NonPosIntFree c) (s m n : ℕ) :
    (((s + m).descFactorial s : ℕ) : ℂ) /
        (poch c s * poch (c + s) (m + n) * ((s + m)! : ℂ) * (n ! : ℂ)) =
      (1 / poch c s) * (1 / (poch (c + s) (m + n) * (m ! : ℂ) * (n ! : ℂ))) := by
  have hdesc : (((s + m).descFactorial s : ℕ) : ℂ) * (m ! : ℂ) = ((s + m)! : ℂ) := by
    exact_mod_cast (by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (s !)]
      simpa [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right s m))
  have hsf : ((s + m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s + m))
  have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpcs : poch c s ≠ 0 := hc.poch_ne_zero s
  have hpcm : poch (c + s) (m + n) ≠ 0 := (hc.add_nat s).poch_ne_zero (m + n)
  field_simp [hpcs, hpcm, hsf, hmf, hnf]
  linear_combination hdesc

private lemma poch_neg_nat_shift_mul {N k s m n : ℕ} (hNs : s * k ≤ N) :
    poch (-(N : ℂ)) ((s + m + n) * k) =
      poch (-(N : ℂ)) (s * k) * poch (-((N - s * k : ℕ) : ℂ)) ((m + n) * k) := by
  rw [show (s + m + n) * k = s * k + (m + n) * k by ring, poch_add, Nat.cast_sub hNs]
  congr 2; ring

private lemma sum_range_shift_trunc {N k s : ℕ} (hk : 1 ≤ k) (hNs : s * k ≤ N)
    (f : ℕ → ℕ → ℂ)
    (hlow : ∀ m < s, ∀ n, f m n = 0)
    (hhigh : ∀ m n, N < (s + m + n) * k → f (s + m) n = 0) :
    (∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), f m n) =
      ∑ p ∈ Finset.range (N - s * k + 1) ×ˢ Finset.range (N - s * k + 1), f (s + p.1) p.2 := by
  have hs_le : s ≤ N := le_trans (Nat.le_mul_of_pos_right s hk) hNs
  have hM_le : N - s * k + 1 ≤ N + 1 - s := by
    have : s ≤ s * k := Nat.le_mul_of_pos_right s hk; omega
  have hsplit : N + 1 = s + (N + 1 - s) := by omega
  let inner : ℕ → ℂ := fun m ↦ ∑ n ∈ Finset.range (N + 1), f m n
  have hsplit_sum := Finset.sum_range_add inner s (N + 1 - s)
  rw [← hsplit] at hsplit_sum
  have hzero : ∑ m ∈ Finset.range s, inner m = 0 :=
    Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n _ ↦ hlow m (Finset.mem_range.mp hm) n
  change ∑ m ∈ Finset.range (N + 1), inner m = _
  rw [hsplit_sum, hzero, zero_add]
  dsimp only [inner]
  rw [show (∑ x ∈ Finset.range (N + 1 - s), ∑ y ∈ Finset.range (N + 1), f (s + x) y) =
      ∑ p ∈ Finset.range (N + 1 - s) ×ˢ Finset.range (N + 1), f (s + p.1) p.2 by
    rw [Finset.sum_product]]
  symm
  refine Finset.sum_subset (Finset.product_subset_product
    (Finset.range_mono hM_le) (Finset.range_mono (by omega))) ?_
  rintro ⟨m, n⟩ _ hp
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  have hMn : N - s * k < m + n := by rcases hp with hm | hn <;> omega
  have hMk : N - s * k < (m + n) * k := lt_of_lt_of_le hMn (Nat.le_mul_of_pos_right _ hk)
  have hNk : s * k + (N - s * k) = N := Nat.add_sub_of_le hNs
  exact hhigh m n (by rw [show (s + m + n) * k = s * k + (m + n) * k by ring]; omega)

/-- Repaired `r`-th partial derivative `(∂/∂x)^r ℱ₃⁽²⁾` in the terminating discrete regime. -/
theorem iteratedDeriv_x_discreteF3Second
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c) (N k r : ℕ) (hk : k ≠ 0) :
    iteratedDeriv r (fun u ↦ discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u y) x =
      (-1 : ℂ) ^ (r * k) * poch a₁ r * poch b₁ r * poch (-(N : ℂ)) (r * k) / poch c r *
        discreteF3Second (a₁ + r) a₂ (b₁ + r) b₂ (c + r)
          ((N : ℂ) - ((r * k : ℕ) : ℂ)) k x y := by
  have hsum : (fun u : ℂ ↦ discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u y) =
      fun u ↦ ∑ m ∈ Finset.range (N + 1),
        (∑ n ∈ Finset.range (N + 1),
          poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n *
            (-1 : ℂ) ^ ((m + n) * k) * poch (-(N : ℂ)) ((m + n) * k) /
            (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * y ^ n) * u ^ m := by
    ext u
    rw [discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [discreteF3SecondTerm_def]; ring
  rw [hsum, iteratedDeriv_finset_sum_pow]
  by_cases hNr : N < r * k
  · rw [poch_neg_nat_mul_eq_zero hNr, mul_zero, zero_div, zero_mul]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : m < r
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hm]
    · push Not at hm
      have h0 : ∀ n : ℕ, poch (-(N : ℂ)) ((m + n) * k) = 0 := fun n ↦
        poch_neg_nat_mul_eq_zero (lt_of_lt_of_le hNr (Nat.mul_le_mul_right k (by omega)))
      simp [h0]
  · push Not at hNr
    set M : ℕ := N - r * k
    have hM_cast : (N : ℂ) - ((r * k : ℕ) : ℂ) = (M : ℂ) := Nat.cast_sub hNr |>.symm
    simp_rw [Finset.sum_mul]
    rw [sum_range_shift_trunc (Nat.pos_of_ne_zero hk) hNr
      (fun m n ↦ poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n *
          (-1 : ℂ) ^ ((m + n) * k) * poch (-(N : ℂ)) ((m + n) * k) /
          (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * y ^ n *
        (m.descFactorial r : ℂ) * x ^ (m - r))
      (fun m hm n ↦ by simp [Nat.descFactorial_eq_zero_iff_lt.mpr hm])
      (fun m n hlt ↦ by simp [poch_neg_nat_mul_eq_zero hlt]),
      hM_cast, discreteF3Second_eq_sum_of_nat _ _ _ _ _ M k hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    simp only [discreteF3SecondTerm_def, Nat.add_sub_cancel_left]
    have hpow : (-1 : ℂ) ^ ((r + m + n) * k) = (-1 : ℂ) ^ (r * k) * (-1 : ℂ) ^ ((m + n) * k) := by
      rw [show (r + m + n) * k = r * k + (m + n) * k by ring, pow_add]
    have hdiv := descFactorial_div_poch_mul_fac hc r m n
    rw [poch_add a₁ r m, poch_add b₁ r m, poch_neg_nat_shift_mul hNr, hpow,
      show r + m + n = r + (m + n) by omega, poch_add c r (m + n)]
    let num := poch (a₁ + r) m * poch a₂ n * poch (b₁ + r) m * poch b₂ n *
      (-1 : ℂ) ^ ((m + n) * k) * poch (-(M : ℂ)) ((m + n) * k) * x ^ m * y ^ n
    rw [show poch a₁ r * poch (a₁ + r) m * poch a₂ n * (poch b₁ r * poch (b₁ + r) m) * poch b₂ n *
          ((-1 : ℂ) ^ (r * k) * (-1 : ℂ) ^ ((m + n) * k)) *
          (poch (-(N : ℂ)) (r * k) * poch (-(M : ℂ)) ((m + n) * k)) /
          (poch c r * poch (c + r) (m + n) * ((r + m)! : ℂ) * (n ! : ℂ)) * y ^ n *
          (((r + m).descFactorial r : ℕ) : ℂ) * x ^ m =
        ((((r + m).descFactorial r : ℕ) : ℂ) /
          (poch c r * poch (c + r) (m + n) * ((r + m)! : ℂ) * (n ! : ℂ))) *
          ((-1 : ℂ) ^ (r * k) * poch a₁ r * poch b₁ r * poch (-(N : ℂ)) (r * k) * num) by ring,
      hdiv]
    dsimp only [num]; ring

/-- Repaired `x^r (∂/∂x)^r` derivative formula for `ℱ₃⁽²⁾` in the terminating discrete regime. -/
theorem x_pow_mul_iteratedDeriv_x_discreteF3Second
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c) (N k r : ℕ) (hk : k ≠ 0) :
    x ^ r * iteratedDeriv r
        (fun u ↦ discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u y) x =
      (-1 : ℂ) ^ (r * k) * poch a₁ r * poch b₁ r * poch (-(N : ℂ)) (r * k) * x ^ r / poch c r *
        discreteF3Second (a₁ + r) a₂ (b₁ + r) b₂ (c + r)
          ((N : ℂ) - ((r * k : ℕ) : ℂ)) k x y := by
  rw [iteratedDeriv_x_discreteF3Second hc N k r hk]; ring

/-- Repaired `r`-th partial derivative `(∂/∂y)^r ℱ₃⁽²⁾` in the terminating discrete regime. -/
theorem iteratedDeriv_y_discreteF3Second
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c) (N k r : ℕ) (hk : k ≠ 0) :
    iteratedDeriv r (fun v ↦ discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x v) y =
      (-1 : ℂ) ^ (r * k) * poch a₂ r * poch b₂ r * poch (-(N : ℂ)) (r * k) / poch c r *
        discreteF3Second a₁ (a₂ + r) b₁ (b₂ + r) (c + r)
          ((N : ℂ) - ((r * k : ℕ) : ℂ)) k x y := by
  simp_rw [discreteF3Second_swap a₁ a₂ b₁ b₂]
  rw [iteratedDeriv_x_discreteF3Second hc N k r hk, discreteF3Second_swap]

/-- Repaired `y^r (∂/∂y)^r` derivative formula for `ℱ₃⁽²⁾` in the terminating discrete regime. -/
theorem y_pow_mul_iteratedDeriv_y_discreteF3Second
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c) (N k r : ℕ) (hk : k ≠ 0) :
    y ^ r * iteratedDeriv r
        (fun v ↦ discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x v) y =
      (-1 : ℂ) ^ (r * k) * poch a₂ r * poch b₂ r * poch (-(N : ℂ)) (r * k) * y ^ r / poch c r *
        discreteF3Second a₁ (a₂ + r) b₁ (b₂ + r) (c + r)
          ((N : ℂ) - ((r * k : ℕ) : ℂ)) k x y := by
  rw [iteratedDeriv_y_discreteF3Second hc N k r hk]; ring

private lemma discreteF3Second_one_one_poly (u v : ℂ) :
    discreteF3Second 1 1 1 1 1 (1 : ℂ) 1 u v = 1 + u + v := by
  have hsum := discreteF3Second_eq_sum_of_nat 1 1 1 1 1 1 1 one_ne_zero u v
  norm_num at hsum
  rw [hsum, Finset.sum_product]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, discreteF3SecondTerm_def]
  have h2 : poch (-1 : ℂ) 2 = 0 := by
    simpa using poch_neg_nat_mul_eq_zero (N := 1) (m := 2) (k := 1) (by omega)
  norm_num [poch_zero, poch_one, poch_nat_one, h2]
  ring

/-- Counterexample at `r = 2` showing that literal `θ^2 ℱ₃⁽²⁾` does not match the right-hand
side of the higher-derivative formula in `x`: at `a₁ = a₂ = b₁ = b₂ = c = 1`, `N = 1`, `k = 1`,
`x = y = 1/2`, we have `ℱ₃⁽²⁾(u, v) = 1 + u + v`, so `θ^2 ℱ₃⁽²⁾ = 1/2 ≠ 0` while `(-1)₂ = 0`. -/
theorem eulerOp_sq_x_discreteF3Second_ne :
    eulerOp (fun u ↦ eulerOp
        (fun w ↦ discreteF3Second 1 1 1 1 1 (1 : ℂ) 1 w (1 / 2 : ℂ)) u) (1 / 2 : ℂ) ≠
      (-1 : ℂ) ^ (2 * 1) * poch 1 2 * poch 1 2 * poch (-(1 : ℂ)) (2 * 1) *
          (1 / 2 : ℂ) ^ 2 / poch 1 2 *
        discreteF3Second (1 + 2) 1 (1 + 2) 1 (1 + 2)
          ((1 : ℂ) - ((2 * 1 : ℕ) : ℂ)) 1 (1 / 2 : ℂ) (1 / 2 : ℂ) := by
  have hpoch0 : poch (-(1 : ℂ)) (2 * 1) = 0 := by
    simpa using poch_neg_nat_mul_eq_zero (N := 1) (m := 2) (k := 1) (by omega)
  rw [hpoch0]
  simp only [mul_zero, zero_mul, zero_div]
  have hfn : (fun w : ℂ ↦ discreteF3Second 1 1 1 1 1 (1 : ℂ) 1 w (1 / 2 : ℂ)) =
      fun w ↦ (3 / 2 : ℂ) + w := by
    ext w; rw [discreteF3Second_one_one_poly]; ring
  have h1 : (fun u : ℂ ↦ eulerOp
      (fun w ↦ discreteF3Second 1 1 1 1 1 (1 : ℂ) 1 w (1 / 2 : ℂ)) u) = fun u ↦ u := by
    ext u
    have hd : HasDerivAt (fun w : ℂ ↦ (3 / 2 : ℂ) + w) 1 u := by
      simpa using (hasDerivAt_id u).const_add (3 / 2 : ℂ)
    rw [hfn, eulerOp_apply, hd.deriv]
    ring
  have hd2 : HasDerivAt (fun u : ℂ ↦ u) 1 (1 / 2 : ℂ) := hasDerivAt_id (1 / 2 : ℂ)
  rw [h1, eulerOp_apply, hd2.deriv]
  norm_num

/-- Counterexample at `r = 2` showing that literal `φ^2 ℱ₃⁽²⁾` does not match the right-hand
side of the higher-derivative formula in `y` at `a₁ = a₂ = b₁ = b₂ = c = 1`, `N = 1`, `k = 1`,
`x = y = 1/2`. -/
theorem eulerOp_sq_y_discreteF3Second_ne :
    eulerOp (fun v ↦ eulerOp
        (fun w ↦ discreteF3Second 1 1 1 1 1 (1 : ℂ) 1 (1 / 2 : ℂ) w) v) (1 / 2 : ℂ) ≠
      (-1 : ℂ) ^ (2 * 1) * poch 1 2 * poch 1 2 * poch (-(1 : ℂ)) (2 * 1) *
          (1 / 2 : ℂ) ^ 2 / poch 1 2 *
        discreteF3Second 1 (1 + 2) 1 (1 + 2) (1 + 2)
          ((1 : ℂ) - ((2 * 1 : ℕ) : ℂ)) 1 (1 / 2 : ℂ) (1 / 2 : ℂ) := by
  have hpoch0 : poch (-(1 : ℂ)) (2 * 1) = 0 := by
    simpa using poch_neg_nat_mul_eq_zero (N := 1) (m := 2) (k := 1) (by omega)
  rw [hpoch0]
  simp only [mul_zero, zero_mul, zero_div]
  simp_rw [discreteF3Second_swap 1 1 1 1 1 (1 : ℂ) 1 (1 / 2 : ℂ)]
  have h0 := eulerOp_sq_x_discreteF3Second_ne
  rw [hpoch0] at h0
  simpa only [mul_zero, zero_mul, zero_div] using h0

/-! ### 2. Six Power-Weighted Higher Derivative Formulae on `Complex.slitPlane` -/

/-- Power-weighted `r`-th partial derivative of `x^{b₁ + r - 1} ℱ₃⁽²⁾` with respect to `x` on
`Complex.slitPlane`. -/
theorem iteratedDeriv_x_cpow_mul_discreteF3Second_b1
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hx : x ∈ Complex.slitPlane) (N k r : ℕ) (hk : k ≠ 0) :
    iteratedDeriv r (fun u : ℂ ↦
        u ^ (b₁ + (r : ℂ) - 1) * discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u y) x =
      x ^ (b₁ - 1) * poch b₁ r *
        discreteF3Second a₁ a₂ (b₁ + r) b₂ c (N : ℂ) k x y := by
  let g : ℕ → ℂ := fun m ↦ ∑ n ∈ Finset.range (N + 1),
    poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n *
      (-1 : ℂ) ^ ((m + n) * k) * poch (-(N : ℂ)) ((m + n) * k) /
      (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * y ^ n
  have hev : (fun u : ℂ ↦
      u ^ (b₁ + (r : ℂ) - 1) * discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u y)
      =ᶠ[𝓝 x] fun u : ℂ ↦ ∑ m ∈ Finset.range (N + 1), g m * u ^ (b₁ + (r : ℂ) - 1 + (m : ℂ)) := by
    refine eventuallyEq_iff_exists_mem.mpr
      ⟨Complex.slitPlane, Complex.isOpen_slitPlane.mem_nhds hx, fun u hu ↦ ?_⟩
    have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero hu
    dsimp only
    rw [discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hpow : u ^ (b₁ + (r : ℂ) - 1) * u ^ m = u ^ (b₁ + (r : ℂ) - 1 + (m : ℂ)) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hu0]
    have hpull : ∑ n ∈ Finset.range (N + 1),
        discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k u y (m, n) = g m * u ^ m := by
      dsimp only [g]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [discreteF3SecondTerm_def]; ring
    rw [hpull, mul_left_comm, hpow]
  have hderiv := iteratedDeriv_finset_sum_cpow_add (Finset.range (N + 1))
    (b₁ + (r : ℂ) - 1) id g r hx
  simp only [id_eq] at hderiv
  rw [hev.iteratedDeriv_eq r, hderiv]
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  rw [discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpoch : (-1 : ℂ) ^ r * poch (-(b₁ + (r : ℂ) - 1 + (m : ℂ))) r = poch (b₁ + m) r := by
    rw [poch_neg_eq_neg_one_pow_mul_poch_sub, ← mul_assoc, ← mul_pow]
    simp [show b₁ + (r : ℂ) - 1 + (m : ℂ) - (r : ℂ) + 1 = b₁ + (m : ℂ) by ring]
  have hpow : x ^ (b₁ + (r : ℂ) - 1 + (m : ℂ) - (r : ℂ)) = x ^ (b₁ - 1) * x ^ m := by
    rw [← Complex.cpow_natCast x m, ← Complex.cpow_add _ _ hx0]; congr 1; ring
  rw [hpoch, hpow]
  dsimp only [g]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [discreteF3SecondTerm_def]
  have hpb : poch b₁ m * poch (b₁ + m) r = poch b₁ r * poch (b₁ + r) m := by
    rw [← poch_add, ← poch_add_comm]
  rw [show poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ ((m + n) * k) *
        poch (-(N : ℂ)) ((m + n) * k) / (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * y ^ n *
        (poch (b₁ + m) r * (x ^ (b₁ - 1) * x ^ m)) =
      poch a₁ m * poch a₂ n * (poch b₁ m * poch (b₁ + m) r) * poch b₂ n *
        (-1 : ℂ) ^ ((m + n) * k) * poch (-(N : ℂ)) ((m + n) * k) /
        (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * (x ^ (b₁ - 1) * x ^ m) * y ^ n by ring,
    hpb]
  ring

/-- Power-weighted `r`-th partial derivative of `y^{b₂ + r - 1} ℱ₃⁽²⁾` with respect to `y` on
`Complex.slitPlane`. -/
theorem iteratedDeriv_y_cpow_mul_discreteF3Second_b2
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hy : y ∈ Complex.slitPlane) (N k r : ℕ) (hk : k ≠ 0) :
    iteratedDeriv r (fun v : ℂ ↦
        v ^ (b₂ + (r : ℂ) - 1) * discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x v) y =
      y ^ (b₂ - 1) * poch b₂ r *
        discreteF3Second a₁ a₂ b₁ (b₂ + r) c (N : ℂ) k x y := by
  simp_rw [discreteF3Second_swap a₁ a₂ b₁ b₂]
  rw [iteratedDeriv_x_cpow_mul_discreteF3Second_b1 hy N k r hk, discreteF3Second_swap]

/-- Power-weighted `r`-th partial derivative of `x^{a₁ + r - 1} ℱ₃⁽²⁾` with respect to `x` on
`Complex.slitPlane`. -/
theorem iteratedDeriv_x_cpow_mul_discreteF3Second_a1
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hx : x ∈ Complex.slitPlane) (N k r : ℕ) (hk : k ≠ 0) :
    iteratedDeriv r (fun u : ℂ ↦
        u ^ (a₁ + (r : ℂ) - 1) * discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u y) x =
      x ^ (a₁ - 1) * poch a₁ r *
        discreteF3Second (a₁ + r) a₂ b₁ b₂ c (N : ℂ) k x y := by
  simp_rw [discreteF3Second_symm_a1_b1 a₁ a₂ b₁ b₂]
  rw [iteratedDeriv_x_cpow_mul_discreteF3Second_b1 hx N k r hk,
    discreteF3Second_symm_a1_b1 (a₁ + r) a₂ b₁ b₂]

/-- Power-weighted `r`-th partial derivative of `y^{a₂ + r - 1} ℱ₃⁽²⁾` with respect to `y` on
`Complex.slitPlane`. -/
theorem iteratedDeriv_y_cpow_mul_discreteF3Second_a2
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hy : y ∈ Complex.slitPlane) (N k r : ℕ) (hk : k ≠ 0) :
    iteratedDeriv r (fun v : ℂ ↦
        v ^ (a₂ + (r : ℂ) - 1) * discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x v) y =
      y ^ (a₂ - 1) * poch a₂ r *
        discreteF3Second a₁ (a₂ + r) b₁ b₂ c (N : ℂ) k x y := by
  simp_rw [discreteF3Second_symm_a2_b2 a₁ a₂ b₁ b₂]
  rw [iteratedDeriv_y_cpow_mul_discreteF3Second_b2 hy N k r hk,
    discreteF3Second_symm_a2_b2 a₁ (a₂ + r) b₁ b₂]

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
    rw [poch_one_sub_eq_neg_one_pow_mul_poch, ← mul_assoc, ← mul_pow]; simp
  rw [hL, hR, div_eq_div_iff hpc hpcr, mul_comm (poch (c - (r : ℂ) + k) r) _,
    ← poch_add (c - (r : ℂ)) k r, Nat.add_comm k r, poch_add (c - (r : ℂ)) r k,
    show c - (r : ℂ) + (r : ℂ) = c by ring]

/-- Power-weighted `r`-th partial derivative of `x^{c - 1} ℱ₃⁽²⁾(..., x, x y)` with respect to `x`
on `Complex.slitPlane` when `c - r ∉ -ℕ`. -/
theorem iteratedDeriv_x_cpow_mul_discreteF3Second_c
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hx : x ∈ Complex.slitPlane)
    (N k r : ℕ) (hk : k ≠ 0) (hcr : NonPosIntFree (c - (r : ℂ))) :
    iteratedDeriv r (fun u : ℂ ↦
        u ^ (c - 1) * discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u (u * y)) x =
      (-1 : ℂ) ^ r * poch (1 - c) r * x ^ (c - (r : ℂ) - 1) *
        discreteF3Second a₁ a₂ b₁ b₂ (c - (r : ℂ)) (N : ℂ) k x (x * y) := by
  let S : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  let g : ℕ × ℕ → ℂ := fun p ↦
    poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
      (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-(N : ℂ)) ((p.1 + p.2) * k) /
      (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) * y ^ p.2
  have hev : (fun u : ℂ ↦
      u ^ (c - 1) * discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u (u * y))
      =ᶠ[𝓝 x] fun u : ℂ ↦ ∑ p ∈ S, g p * u ^ (c - 1 + ((p.1 + p.2 : ℕ) : ℂ)) := by
    refine eventuallyEq_iff_exists_mem.mpr
      ⟨Complex.slitPlane, Complex.isOpen_slitPlane.mem_nhds hx, fun u hu ↦ ?_⟩
    have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero hu
    dsimp only
    rw [discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    simp only [discreteF3SecondTerm_def, g]
    have hpow : u ^ (c - 1) * u ^ (m + n) = u ^ (c - 1 + ((m + n : ℕ) : ℂ)) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hu0]
    rw [mul_pow, ← hpow, pow_add]
    ring
  rw [hev.iteratedDeriv_eq r,
    iteratedDeriv_finset_sum_cpow_add S (c - 1) (fun p ↦ p.1 + p.2) g r hx]
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  rw [discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  simp only [discreteF3SecondTerm_def, g]
  have hpow : x ^ (c - 1 + ((m + n : ℕ) : ℂ) - (r : ℂ)) =
      x ^ (c - (r : ℂ) - 1) * (x ^ m * x ^ n) := by
    rw [← pow_add, ← Complex.cpow_natCast x (m + n), ← Complex.cpow_add _ _ hx0]
    congr 1; ring
  have hrat := neg_one_pow_poch_c_ratio (c := c) (r := r) (k := m + n) hcr
  rw [hpow, mul_pow, show poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n *
        (-1 : ℂ) ^ ((m + n) * k) * poch (-(N : ℂ)) ((m + n) * k) /
        (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * y ^ n *
        ((-1 : ℂ) ^ r * poch (-(c - 1 + ((m + n : ℕ) : ℂ))) r *
          (x ^ (c - (r : ℂ) - 1) * (x ^ m * x ^ n))) =
      ((-1 : ℂ) ^ r * poch (-(c - 1 + ((m + n : ℕ) : ℂ))) r / poch c (m + n)) *
        (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ ((m + n) * k) *
          poch (-(N : ℂ)) ((m + n) * k) / ((m ! : ℂ) * (n ! : ℂ)) *
          x ^ (c - (r : ℂ) - 1) * x ^ m * (x ^ n * y ^ n)) by ring,
    hrat]
  ring

/-- Power-weighted `r`-th partial derivative of `y^{c - 1} ℱ₃⁽²⁾(..., x y, y)` with respect to `y`
on `Complex.slitPlane` when `c - r ∉ -ℕ`. -/
theorem iteratedDeriv_y_cpow_mul_discreteF3Second_c
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hy : y ∈ Complex.slitPlane)
    (N k r : ℕ) (hk : k ≠ 0) (hcr : NonPosIntFree (c - (r : ℂ))) :
    iteratedDeriv r (fun v : ℂ ↦
        v ^ (c - 1) * discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k (x * v) v) y =
      (-1 : ℂ) ^ r * poch (1 - c) r * y ^ (c - (r : ℂ) - 1) *
        discreteF3Second a₁ a₂ b₁ b₂ (c - (r : ℂ)) (N : ℂ) k (x * y) y := by
  have hswap : ∀ v : ℂ, discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k (x * v) v =
      discreteF3Second a₂ a₁ b₂ b₁ c (N : ℂ) k v (v * x) := by
    intro v; rw [discreteF3Second_swap, mul_comm v x]
  simp_rw [hswap]
  rw [iteratedDeriv_x_cpow_mul_discreteF3Second_c hy N k r hk hcr,
    discreteF3Second_swap, mul_comm y x]

/-! ### 3. Finite and Infinite Summation Formulae -/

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
      congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_; push_cast; rfl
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
      have hsec : ∑ s ∈ Finset.range (r + 1),
          (r.choose s : ℂ) * (((m + 1).descFactorial (s + 1) : ℕ) : ℂ) *
            poch (b + ((s : ℂ) + 1)) (m + 1 - (s + 1)) =
          ((m + 1 : ℕ) : ℂ) * ∑ s ∈ Finset.range (r + 1),
            (r.choose s : ℂ) * (m.descFactorial s : ℂ) * poch (b + 1 + s) (m - s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hdesc : (((m + 1).descFactorial (s + 1) : ℕ) : ℂ) =
            ((m + 1 : ℕ) : ℂ) * (m.descFactorial s : ℂ) := by
          exact_mod_cast Nat.succ_descFactorial_succ m s
        rw [hdesc, Nat.add_sub_add_right, show b + ((s : ℂ) + 1) = b + 1 + (s : ℂ) by ring]
        ring
      rw [hsec, ih m (b + 1), poch_succ_left (b + r) m,
        show b + 1 + r = b + r + 1 by ring, show b + ((r : ℂ) + 1) = b + r + 1 by ring,
        poch_succ_right (b + r + 1) m]
      push_cast; ring

/-- Finite binomial-shift summation formula in `b₁ + r` for `ℱ₃⁽²⁾` in the terminating discrete
regime when `c ∉ -ℕ`. -/
theorem discreteF3Second_b1_add_nat
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c) (N k r : ℕ) (hk : k ≠ 0) :
    discreteF3Second a₁ a₂ (b₁ + r) b₂ c (N : ℂ) k x y =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) *
          (poch a₁ s * (-1 : ℂ) ^ (s * k) * poch (-(N : ℂ)) (s * k) / poch c s) * x ^ s *
          discreteF3Second (a₁ + s) a₂ (b₁ + s) b₂ (c + s)
            ((N : ℂ) - ((s * k : ℕ) : ℂ)) k x y := by
  let rest : ℕ → ℕ → ℂ := fun m n ↦
    poch a₁ m * poch a₂ n * poch b₂ n * (-1 : ℂ) ^ ((m + n) * k) *
      poch (-(N : ℂ)) ((m + n) * k) / (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n
  have hrhs_s : ∀ s ∈ Finset.range (r + 1),
      (r.choose s : ℂ) * (poch a₁ s * (-1 : ℂ) ^ (s * k) * poch (-(N : ℂ)) (s * k) / poch c s) *
          x ^ s *
          discreteF3Second (a₁ + s) a₂ (b₁ + s) b₂ (c + s)
            ((N : ℂ) - ((s * k : ℕ) : ℂ)) k x y =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        if s ≤ p.1 then
          (r.choose s : ℂ) * (p.1.descFactorial s : ℂ) * poch (b₁ + s) (p.1 - s) * rest p.1 p.2
        else 0 := by
    intro s _
    by_cases hNs : N < s * k
    · rw [poch_neg_nat_mul_eq_zero hNs, mul_zero, zero_div, mul_zero, zero_mul, zero_mul]
      refine (Finset.sum_eq_zero fun ⟨m, n⟩ _ ↦ ?_).symm
      split_ifs with hsm
      · simp [rest, poch_neg_nat_mul_eq_zero
          (lt_of_lt_of_le hNs (Nat.mul_le_mul_right k (Nat.le_add_right_of_le hsm)))]
      · rfl
    · push Not at hNs
      set M : ℕ := N - s * k
      have hM_cast : (N : ℂ) - ((s * k : ℕ) : ℂ) = (M : ℂ) := Nat.cast_sub hNs |>.symm
      rw [hM_cast, discreteF3Second_eq_sum_of_nat _ _ _ _ _ M k hk, Finset.mul_sum]
      conv_rhs =>
        rw [Finset.sum_product, sum_range_shift_trunc (Nat.pos_of_ne_zero hk) hNs
          (fun m n ↦ if s ≤ m then
              (r.choose s : ℂ) * (m.descFactorial s : ℂ) * poch (b₁ + s) (m - s) * rest m n
            else 0)
          (fun m hm n ↦ by simp [not_le.mpr hm])
          (fun m n hlt ↦ by simp [rest, poch_neg_nat_mul_eq_zero hlt])]
      refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
      simp only [discreteF3SecondTerm_def, le_add_iff_nonneg_right, zero_le, ↓reduceIte,
        Nat.add_sub_cancel_left]
      dsimp only [rest]
      have hpow : (-1 : ℂ) ^ ((s + m + n) * k) = (-1 : ℂ) ^ (s * k) * (-1 : ℂ) ^ ((m + n) * k) := by
        rw [show (s + m + n) * k = s * k + (m + n) * k by ring, pow_add]
      have hdiv := descFactorial_div_poch_mul_fac hc s m n
      rw [poch_add a₁ s m, poch_neg_nat_shift_mul hNs, hpow, pow_add x s m,
        show s + m + n = s + (m + n) by omega, poch_add c s (m + n)]
      have hrearr :
          (r.choose s : ℂ) * ((s + m).descFactorial s : ℂ) * poch (b₁ + s) m *
            (poch a₁ s * poch (a₁ + s) m * poch a₂ n * poch b₂ n *
              ((-1 : ℂ) ^ (s * k) * (-1 : ℂ) ^ ((m + n) * k)) *
              (poch (-(N : ℂ)) (s * k) * poch (-(M : ℂ)) ((m + n) * k)) /
              (poch c s * poch (c + s) (m + n) * ((s + m)! : ℂ) * (n ! : ℂ)) *
              (x ^ s * x ^ m) * y ^ n) =
          ((((s + m).descFactorial s : ℕ) : ℂ) /
            (poch c s * poch (c + s) (m + n) * ((s + m)! : ℂ) * (n ! : ℂ))) *
            ((r.choose s : ℂ) * poch (b₁ + s) m * poch a₁ s * poch (a₁ + s) m * poch a₂ n *
              poch b₂ n * (-1 : ℂ) ^ (s * k) * (-1 : ℂ) ^ ((m + n) * k) *
              poch (-(N : ℂ)) (s * k) * poch (-(M : ℂ)) ((m + n) * k) *
              x ^ s * x ^ m * y ^ n) := by ring
      rw [hrearr, hdiv]; ring
  rw [Finset.sum_congr rfl hrhs_s, Finset.sum_comm,
    discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  rw [show (∑ s ∈ Finset.range (r + 1), if s ≤ m then
        (r.choose s : ℂ) * (m.descFactorial s : ℂ) * poch (b₁ + s) (m - s) * rest m n else 0) =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) * (m.descFactorial s : ℂ) * poch (b₁ + s) (m - s) * rest m n by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with hsm
    · rfl
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hsm)],
    ← Finset.sum_mul, sum_choose_descFactorial_poch]
  dsimp only [rest]; simp only [discreteF3SecondTerm_def]; ring

/-- Finite binomial-shift summation formula in `b₂ + r` for `ℱ₃⁽²⁾` in the terminating discrete
regime when `c ∉ -ℕ`. -/
theorem discreteF3Second_b2_add_nat
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c) (N k r : ℕ) (hk : k ≠ 0) :
    discreteF3Second a₁ a₂ b₁ (b₂ + r) c (N : ℂ) k x y =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) *
          (poch a₂ s * (-1 : ℂ) ^ (s * k) * poch (-(N : ℂ)) (s * k) / poch c s) * y ^ s *
          discreteF3Second a₁ (a₂ + s) b₁ (b₂ + s) (c + s)
            ((N : ℂ) - ((s * k : ℕ) : ℂ)) k x y := by
  rw [discreteF3Second_swap, discreteF3Second_b1_add_nat hc N k r hk]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [discreteF3Second_swap]

/-- Infinite parameter-shift summation identity (`HasSum` form) for `ℱ₃⁽²⁾` in the terminating
discrete regime when `‖z‖ < 1`. -/
theorem hasSum_discreteF3Second_a1_add
    {a₁ a₂ b₁ b₂ c x y z : ℂ} (hz : ‖z‖ < 1) (N k : ℕ) (hk : k ≠ 0) :
    HasSum
      (fun r : ℕ ↦ (poch a₁ r / (r ! : ℂ)) * z ^ r *
        discreteF3Second (a₁ + r) a₂ b₁ b₂ c (N : ℂ) k x y)
      ((1 - z) ^ (-a₁) *
        discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k (x / (1 - z)) y) := by
  let S : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hterm : ∀ r : ℕ,
      (poch a₁ r / (r ! : ℂ)) * z ^ r *
        discreteF3Second (a₁ + r) a₂ b₁ b₂ c (N : ℂ) k x y =
      ∑ p ∈ S,
        (poch (a₁ + (p.1 : ℂ)) r / (r ! : ℂ) * z ^ r) *
          discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k x y p := by
    intro r
    rw [discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    simp only [discreteF3SecondTerm_def]
    have hpa : poch a₁ r * poch (a₁ + r) m = poch a₁ m * poch (a₁ + m) r := by
      rw [← poch_add, ← poch_add_comm]
    linear_combination (z ^ r / (r ! : ℂ) *
      (poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ ((m + n) * k) *
        poch (-(N : ℂ)) ((m + n) * k) / (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) *
        x ^ m * y ^ n)) * hpa
  simp_rw [hterm]
  have hsum := hasSum_sum fun p (_ : p ∈ S) ↦
    (hasSum_poch_div_factorial_mul_pow hz (a := a₁ + (p.1 : ℂ))).mul_right
      (discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k x y p)
  have heq :
      ((1 - z) ^ (-a₁) *
        discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k (x / (1 - z)) y) =
      ∑ p ∈ S, (1 - z) ^ (-(a₁ + (p.1 : ℂ))) *
        discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k x y p := by
    rw [discreteF3Second_eq_sum_of_nat _ _ _ _ _ N k hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hz)
    have hpow1z : (1 - z) ^ (-(a₁ + (m : ℂ))) = (1 - z) ^ (-a₁) * (1 - z) ^ (-(m : ℂ)) := by
      rw [show -(a₁ + (m : ℂ)) = -a₁ + (-(m : ℂ)) by ring, Complex.cpow_add _ _ h1z]
    have hpow_div : (1 - z) ^ (-(m : ℂ)) * x ^ m = (x / (1 - z)) ^ m := by
      rw [Complex.cpow_neg, Complex.cpow_natCast, div_pow]; ring
    simp only [discreteF3SecondTerm_def]
    rw [hpow1z, ← hpow_div]; ring
  rwa [← heq] at hsum

/-- Infinite parameter-shift summation identity (`tsum` form) for `ℱ₃⁽²⁾` in the terminating
discrete regime when `‖z‖ < 1`. -/
theorem tsum_discreteF3Second_a1_add
    {a₁ a₂ b₁ b₂ c x y z : ℂ} (hz : ‖z‖ < 1) (N k : ℕ) (hk : k ≠ 0) :
    (∑' r : ℕ, (poch a₁ r / (r ! : ℂ)) * z ^ r *
        discreteF3Second (a₁ + r) a₂ b₁ b₂ c (N : ℂ) k x y) =
      (1 - z) ^ (-a₁) *
        discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k (x / (1 - z)) y :=
  (hasSum_discreteF3Second_a1_add hz N k hk).tsum_eq

end Papers.arxiv_2401_07509
