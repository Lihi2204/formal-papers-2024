module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke and Robert Frontczak,
"New harmonic number series", arXiv:2411.11849 (v1), https://arxiv.org/abs/2411.11849.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import PaperLib.Analysis.SpecialFunctions.GammaBinomial

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Complex Generalized Binomial Coefficients, Half-Integer Identities, and Finite Sums

This module defines complex generalized binomial coefficients via Euler's Gamma function
(`gammaChoose`), establishes their symmetry, real and natural-number specializations, factorial
product expansions, half-integer evaluations (`Lemma 2` of `arXiv:2411.11849v1`), Rockett's finite
summation formula (`Eq. (10)`), and Frisch's binomial identity (`Eq. (7)`), all proved under
standard Lean axioms.

## Main declarations

- `gammaChoose`, `gammaChoose_def`, `gammaChoose_sub`, `gammaChoose_ofReal`,
  `gammaChoose_natCast`, `gammaChoose_natCast_add_natCast`: complex Gamma-binomial coefficient and
  basic symmetries/specializations.
- `gammaChoose_natCast_add_ne_zero`, `inv_gammaChoose_natCast_add_eq_factorial_div_prod`,
  `inv_gammaChoose_natCast_add_succ`, `inv_gammaChoose_natCast_add_zero`,
  `inv_gammaChoose_natCast_add_one`: factorial product representations of $1 / \binom{n + z}{n}$.
- `gamma_natCast_add_half`, `gamma_neg_natCast_add_half`: half-integer Gamma evaluations.
- `gammaChoose_natCast_sub_half`, `gammaChoose_natCast_one_half`, `gammaChoose_natCast_half_sub`,
  `gammaChoose_natCast_add_half_of_le`, `gammaChoose_natCast_add_half_of_lt`,
  `gammaChoose_neg_three_halves`: the six half-integer binomial identities of Lemma 2.
- `inv_gammaChoose_natCast_add_natCast_sub_half`, `inv_gammaChoose_natCast_sub_half`:
  half-integer reciprocal specializations at $z = m - 1/2$.
- `sum_Icc_inv_gammaChoose`: Rockett's finite summation identity.
- `sum_range_choose_mul_neg_one_pow_div_add`, `sum_Icc_choose_mul_neg_one_pow_div_add`: Euler
  partial-fraction and Frisch binomial identities.

## Source correspondence

- `arXiv:2411.11849v1`:
  - Section 2 (`line 177`, `line 186`): `sum_range_choose_mul_neg_one_pow_div_add`,
    `sum_Icc_choose_mul_neg_one_pow_div_add`.
  - Section 3 (`\label{bs}`, `line 226`, `line 230`): `gammaChoose`,
    `sum_Icc_inv_gammaChoose`, `gamma_natCast_add_half`, `gamma_neg_natCast_add_half`,
    `gammaChoose_natCast_sub_half`, `gammaChoose_natCast_one_half`, `gammaChoose_natCast_half_sub`,
    `gammaChoose_natCast_add_half_of_le`, `gammaChoose_natCast_add_half_of_lt`,
    `gammaChoose_neg_three_halves`.
  - Section 4 (`\label{thm.f6brbmb}`, `line 255`):
    `inv_gammaChoose_natCast_add_natCast_sub_half`, `inv_gammaChoose_natCast_sub_half`.

## Formalization Notes

- In Lemma 2 (`\label{lem.bin}`, line 216 of `arXiv:2411.11849v1`), the third identity omits the
  factor $1 / \pi$ on the right-hand side (`gammaChoose_natCast_half_sub` restores $1 / \pi$, and
  requires $1 \le v$).
-/

@[expose] public section

open Finset
open scoped Nat

namespace Papers.arxiv_2411_11849

/-! ### Complex generalized binomial coefficients -/

/-- The generalized complex binomial coefficient defined via Euler's Gamma function:
`gammaChoose u v = Complex.Gamma (u + 1) / (Complex.Gamma (v + 1) * Complex.Gamma (u - v + 1))`. -/
noncomputable def gammaChoose (u v : ℂ) : ℂ :=
  Complex.Gamma (u + 1) / (Complex.Gamma (v + 1) * Complex.Gamma (u - v + 1))

/-- Definitional unfolding of `gammaChoose`. -/
theorem gammaChoose_def (u v : ℂ) :
    gammaChoose u v =
      Complex.Gamma (u + 1) / (Complex.Gamma (v + 1) * Complex.Gamma (u - v + 1)) :=
  rfl

/-- Symmetry of `gammaChoose`: $\binom{u}{u - v} = \binom{u}{v}$ for all $u, v \in \mathbb{C}$. -/
theorem gammaChoose_sub (u v : ℂ) : gammaChoose u (u - v) = gammaChoose u v := by
  rw [gammaChoose_def, gammaChoose_def, sub_sub_cancel, mul_comm (Complex.Gamma (u - v + 1))]

/-- Compatibility of `gammaChoose` with `Real.gammaChoose` on real arguments. -/
theorem gammaChoose_ofReal (a b : ℝ) :
    gammaChoose (a : ℂ) (b : ℂ) = (Real.gammaChoose a b : ℂ) := by
  rw [gammaChoose_def, Real.gammaChoose_def, Complex.ofReal_div, Complex.ofReal_mul]
  simp only [← Complex.Gamma_ofReal, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]

/-- Compatibility with `Nat.choose`: for all $n, k \in \mathbb{N}$ (without requiring $k \le n$),
`gammaChoose (n : ℂ) (k : ℂ) = (n.choose k : ℂ)`. -/
@[simp, grind =]
theorem gammaChoose_natCast (n k : ℕ) : gammaChoose (n : ℂ) (k : ℂ) = (n.choose k : ℂ) := by
  rw [← Complex.ofReal_natCast n, ← Complex.ofReal_natCast k, gammaChoose_ofReal,
    Real.gammaChoose_natCast, Complex.ofReal_natCast]

/-- Lower-index symmetry $\binom{n + z}{n} = \binom{n + z}{z}$ for $n \in \mathbb{N}$ and
$z \in \mathbb{C}$. -/
theorem gammaChoose_natCast_add_natCast (n : ℕ) (z : ℂ) :
    gammaChoose ((n : ℂ) + z) (n : ℂ) = gammaChoose ((n : ℂ) + z) z := by
  rw [← gammaChoose_sub, add_sub_cancel_left]

/-! ### Factorial product representations of $1 / \binom{n + z}{n}$ -/

/-- Any complex number with `-1 < z.re` avoids all negative integers `-(k + 1)`. -/
theorem not_neg_natCast_of_neg_one_lt_re {z : ℂ} (hz : -1 < z.re) (k : ℕ) :
    z + (k : ℂ) + 1 ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

private lemma gamma_add_one_ne_zero_of_not_neg_natCast {z : ℂ}
    (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) : Complex.Gamma (z + 1) ≠ 0 := by
  refine Complex.Gamma_ne_zero fun m hm ↦ hz m ?_
  linear_combination hm

private lemma prod_Icc_add_ne_zero (n : ℕ) {z : ℂ} (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    (∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hk_eq : k = (k - 1) + 1 := by omega
  have hcast : (k : ℂ) = ((k - 1 : ℕ) : ℂ) + 1 := by exact_mod_cast hk_eq
  rw [hcast, ← add_assoc]
  exact hz (k - 1)

private lemma gamma_natCast_add_add_one (n : ℕ) {z : ℂ} (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    Complex.Gamma ((n : ℂ) + z + 1) =
      (∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))) * Complex.Gamma (z + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hne : (n : ℂ) + z + 1 ≠ 0 := fun h0 ↦ hz n (by linear_combination h0)
    have harg : (((n + 1 : ℕ) : ℂ) + z + 1) = ((n : ℂ) + z + 1) + 1 := by
      push_cast
      ring
    rw [harg, Complex.Gamma_add_one _ hne, ih, hIcc, Finset.prod_insert hnotmem]
    push_cast
    ring

/-- Nonvanishing of $\binom{n + z}{n}$ for $n \in \mathbb{N}$ and $z \in \mathbb{C} \setminus
\mathbb{Z}^-$. -/
theorem gammaChoose_natCast_add_ne_zero (n : ℕ) {z : ℂ} (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    gammaChoose ((n : ℂ) + z) (n : ℂ) ≠ 0 := by
  rw [gammaChoose_def, add_sub_cancel_left, gamma_natCast_add_add_one n hz,
    Complex.Gamma_nat_eq_factorial]
  have hprod : (∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))) ≠ 0 := prod_Icc_add_ne_zero n hz
  have hgamma : Complex.Gamma (z + 1) ≠ 0 := gamma_add_one_ne_zero_of_not_neg_natCast hz
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact div_ne_zero (mul_ne_zero hprod hgamma) (mul_ne_zero hfac hgamma)

/-- Product formula for the reciprocal binomial coefficient:
$\frac{1}{\binom{n + z}{n}} = \frac{n!}{\prod_{k=1}^n (z + k)}$ for $n \in \mathbb{N}$ and
$z \in \mathbb{C} \setminus \mathbb{Z}^-$. -/
theorem inv_gammaChoose_natCast_add_eq_factorial_div_prod (n : ℕ) {z : ℂ}
    (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    1 / gammaChoose ((n : ℂ) + z) (n : ℂ) =
      (n.factorial : ℂ) / ∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ)) := by
  rw [gammaChoose_def, add_sub_cancel_left, gamma_natCast_add_add_one n hz,
    Complex.Gamma_nat_eq_factorial, one_div_div]
  have hprod : (∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))) ≠ 0 := prod_Icc_add_ne_zero n hz
  have hgamma : Complex.Gamma (z + 1) ≠ 0 := gamma_add_one_ne_zero_of_not_neg_natCast hz
  rw [div_eq_div_iff (mul_ne_zero hprod hgamma) hprod]
  ring

/-- Step recurrence for $1 / \binom{n + z}{n}$ as $n \mapsto n + 1$. -/
theorem inv_gammaChoose_natCast_add_succ (n : ℕ) {z : ℂ} (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    1 / gammaChoose (((n + 1 : ℕ) : ℂ) + z) ((n + 1 : ℕ) : ℂ) =
      ((n : ℂ) + 1) / (z + (n : ℂ) + 1) * (1 / gammaChoose ((n : ℂ) + z) (n : ℂ)) := by
  rw [inv_gammaChoose_natCast_add_eq_factorial_div_prod (n + 1) hz,
    inv_gammaChoose_natCast_add_eq_factorial_div_prod n hz, div_mul_div_comm]
  have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hz_eq : z + ((n + 1 : ℕ) : ℂ) = z + (n : ℂ) + 1 := by
    push_cast
    ring
  rw [hIcc, Finset.prod_insert hnotmem, hz_eq, Nat.factorial_succ]
  push_cast
  ring

/-- Base evaluation $1 / \binom{0 + z}{0} = 1$ for $z \in \mathbb{C} \setminus \mathbb{Z}^-$. -/
theorem inv_gammaChoose_natCast_add_zero {z : ℂ} (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    1 / gammaChoose (((0 : ℕ) : ℂ) + z) ((0 : ℕ) : ℂ) = 1 := by
  rw [inv_gammaChoose_natCast_add_eq_factorial_div_prod 0 hz]
  simp

/-- Evaluation $1 / \binom{1 + z}{1} = 1 / (z + 1)$ for
$z \in \mathbb{C} \setminus \mathbb{Z}^-$. -/
theorem inv_gammaChoose_natCast_add_one {z : ℂ} (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    1 / gammaChoose (((1 : ℕ) : ℂ) + z) ((1 : ℕ) : ℂ) = 1 / (z + 1) := by
  rw [inv_gammaChoose_natCast_add_succ 0 hz, inv_gammaChoose_natCast_add_zero hz]
  simp

/-! ### Half-integer Gamma and binomial identities (Lemma 2 of `arXiv:2411.11849v1`) -/

private lemma two_mul_factorial_eq_centralBinom_mul_sq (u : ℕ) :
    ((2 * u).factorial : ℂ) =
      (Nat.centralBinom u : ℂ) * (u.factorial : ℂ) * (u.factorial : ℂ) := by
  have hnat : (2 * u).factorial = Nat.centralBinom u * u.factorial * u.factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left u zero_lt_two)
    rw [show 2 * u - u = u by omega] at h
    exact h.symm
  exact_mod_cast hnat

private lemma centralBinom_succ_mul_succ_cast (u : ℕ) :
    (Nat.centralBinom (u + 1) : ℂ) * ((u : ℂ) + 1) =
      2 * (2 * (u : ℂ) + 1) * (Nat.centralBinom u : ℂ) := by
  have hnat : Nat.centralBinom (u + 1) * (u + 1) = 2 * (2 * u + 1) * Nat.centralBinom u := by
    rw [mul_comm]
    exact Nat.succ_mul_centralBinom_succ u
  have hcast :
      ((Nat.centralBinom (u + 1) * (u + 1) : ℕ) : ℂ) =
        ((2 * (2 * u + 1) * Nat.centralBinom u : ℕ) : ℂ) := by
    exact_mod_cast hnat
  push_cast at hcast
  exact hcast

/-- Half-integer Gamma identity at $u + 1/2$ for $u \in \mathbb{N}$:
$\Gamma(u + 1/2) = \frac{\sqrt{\pi}}{2^{2u}} \binom{2u}{u} \Gamma(u + 1)$. -/
theorem gamma_natCast_add_half (u : ℕ) :
    Complex.Gamma ((u : ℂ) + 1 / 2) =
      (Real.sqrt Real.pi : ℂ) / (2 : ℂ) ^ (2 * u) * (Nat.centralBinom u : ℂ) *
        Complex.Gamma ((u : ℂ) + 1) := by
  have hreal : Complex.Gamma ((u : ℂ) + 1 / 2) = (Real.Gamma ((u : ℝ) + 1 / 2) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [hreal, Real.Gamma_nat_add_half_eq_factorial u, Complex.Gamma_nat_eq_factorial]
  push_cast
  rw [two_mul_factorial_eq_centralBinom_mul_sq u]
  have h4 : (4 : ℂ) ^ u = (2 : ℂ) ^ (2 * u) := by
    rw [pow_mul]
    norm_num
  have h2u : (2 : ℂ) ^ (2 * u) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac : (u.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
  rw [h4, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero h2u hfac) h2u]
  ring

/-- Reflected half-integer Gamma identity at $-u + 1/2$ for $u \in \mathbb{N}$:
$\Gamma(-u + 1/2) = (-1)^u 2^{2u} \binom{2u}{u}^{-1} \frac{\sqrt{\pi}}{\Gamma(u + 1)}$. -/
theorem gamma_neg_natCast_add_half (u : ℕ) :
    Complex.Gamma (-(u : ℂ) + 1 / 2) =
      (-1 : ℂ) ^ u * (2 : ℂ) ^ (2 * u) * (Nat.centralBinom u : ℂ)⁻¹ *
        (Real.sqrt Real.pi : ℂ) / Complex.Gamma ((u : ℂ) + 1) := by
  induction u with
  | zero =>
    have h0 := gamma_natCast_add_half 0
    simp only [Nat.cast_zero, zero_add, neg_zero, mul_zero, pow_zero, div_one,
      Nat.centralBinom_zero, Nat.cast_one, mul_one, Complex.Gamma_one, inv_one, one_mul] at h0 ⊢
    exact h0
  | succ u ih =>
    have hs : -((u + 1 : ℕ) : ℂ) + 1 / 2 ≠ 0 := by
      intro h
      have hre := congr_arg Complex.re h
      have h2 : (-((u + 1 : ℕ) : ℂ) + 1 / 2).re = -((u : ℝ) + 1) + 1 / 2 := by norm_num
      rw [h2, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) u]
    have harg : (-(u : ℂ) + 1 / 2) = (-((u + 1 : ℕ) : ℂ) + 1 / 2) + 1 := by
      push_cast
      ring
    have hrec := Complex.Gamma_add_one (-((u + 1 : ℕ) : ℂ) + 1 / 2) hs
    rw [← harg, ih, Complex.Gamma_nat_eq_factorial u] at hrec
    have hcb_succ : (Nat.centralBinom (u + 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (u + 1)).ne'
    have hcb_u : (Nat.centralBinom u : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_pos u).ne'
    have hu1 : (u : ℂ) + 1 ≠ 0 := by exact_mod_cast (show u + 1 ≠ 0 by omega)
    have h2u1 : 2 * (u : ℂ) + 1 ≠ 0 := by exact_mod_cast (show 2 * u + 1 ≠ 0 by omega)
    have hfac : (u.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
    have hstep : (-((u + 1 : ℕ) : ℂ) + 1 / 2) = -(2 * (u : ℂ) + 1) / 2 := by
      push_cast
      ring
    have hmul :
        -(2 * (u : ℂ) + 1) * Complex.Gamma (-((u + 1 : ℕ) : ℂ) + 1 / 2) *
            (Nat.centralBinom u : ℂ) * (u.factorial : ℂ) =
          2 * (-1 : ℂ) ^ u * (2 : ℂ) ^ (2 * u) * (Real.sqrt Real.pi : ℂ) := by
      have h' := congr_arg (· * (2 * (Nat.centralBinom u : ℂ) * (u.factorial : ℂ))) hrec
      have hc1 : (Nat.centralBinom u : ℂ)⁻¹ * (Nat.centralBinom u : ℂ) = 1 :=
        inv_mul_cancel₀ hcb_u
      calc
        -(2 * (u : ℂ) + 1) * Complex.Gamma (-((u + 1 : ℕ) : ℂ) + 1 / 2) *
            (Nat.centralBinom u : ℂ) * (u.factorial : ℂ)
          = ((-(2 * (u : ℂ) + 1) / 2) * Complex.Gamma (-((u + 1 : ℕ) : ℂ) + 1 / 2)) *
              (2 * (Nat.centralBinom u : ℂ) * (u.factorial : ℂ)) := by ring
        _ = ((-((u + 1 : ℕ) : ℂ) + 1 / 2) * Complex.Gamma (-((u + 1 : ℕ) : ℂ) + 1 / 2)) *
              (2 * (Nat.centralBinom u : ℂ) * (u.factorial : ℂ)) := by rw [← hstep]
        _ = ((-1 : ℂ) ^ u * (2 : ℂ) ^ (2 * u) * (Nat.centralBinom u : ℂ)⁻¹ *
              (Real.sqrt Real.pi : ℂ) / (u.factorial : ℂ)) *
              (2 * (Nat.centralBinom u : ℂ) * (u.factorial : ℂ)) := by rw [← h']
        _ = 2 * (-1 : ℂ) ^ u * (2 : ℂ) ^ (2 * u) * (Real.sqrt Real.pi : ℂ) *
              ((Nat.centralBinom u : ℂ)⁻¹ * (Nat.centralBinom u : ℂ)) *
              ((u.factorial : ℂ) / (u.factorial : ℂ)) := by ring
        _ = 2 * (-1 : ℂ) ^ u * (2 : ℂ) ^ (2 * u) * (Real.sqrt Real.pi : ℂ) := by
            rw [hc1, div_self hfac, mul_one, mul_one]
    have hcb_rel := centralBinom_succ_mul_succ_cast u
    have hc_succ : (Nat.centralBinom (u + 1) : ℂ)⁻¹ * (Nat.centralBinom (u + 1) : ℂ) = 1 :=
      inv_mul_cancel₀ hcb_succ
    rw [Complex.Gamma_nat_eq_factorial (u + 1), Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, eq_div_iff (mul_ne_zero hu1 hfac),
      show 2 * (u + 1) = 2 * u + 2 by omega, pow_add, pow_succ]
    apply mul_left_cancel₀ (mul_ne_zero h2u1 (mul_ne_zero hcb_succ hcb_u))
    push_cast at hmul
    calc
      (2 * (u : ℂ) + 1) * ((Nat.centralBinom (u + 1) : ℂ) * (Nat.centralBinom u : ℂ)) *
          (Complex.Gamma (-((u : ℂ) + 1) + 1 / 2) * (((u : ℂ) + 1) * (u.factorial : ℂ)))
        = -((u : ℂ) + 1) * (Nat.centralBinom (u + 1) : ℂ) *
            (-(2 * (u : ℂ) + 1) * Complex.Gamma (-((u : ℂ) + 1) + 1 / 2) *
              (Nat.centralBinom u : ℂ) * (u.factorial : ℂ)) := by ring
      _ = -((u : ℂ) + 1) * (Nat.centralBinom (u + 1) : ℂ) *
            (2 * (-1 : ℂ) ^ u * (2 : ℂ) ^ (2 * u) * (Real.sqrt Real.pi : ℂ)) := by rw [hmul]
      _ = -2 * (-1 : ℂ) ^ u * (2 : ℂ) ^ (2 * u) * (Real.sqrt Real.pi : ℂ) *
            ((Nat.centralBinom (u + 1) : ℂ) * ((u : ℂ) + 1)) := by ring
      _ = -2 * (-1 : ℂ) ^ u * (2 : ℂ) ^ (2 * u) * (Real.sqrt Real.pi : ℂ) *
            (2 * (2 * (u : ℂ) + 1) * (Nat.centralBinom u : ℂ)) *
            ((Nat.centralBinom (u + 1) : ℂ)⁻¹ * (Nat.centralBinom (u + 1) : ℂ)) := by
          rw [hcb_rel, hc_succ, mul_one]
      _ = (2 * (u : ℂ) + 1) * ((Nat.centralBinom (u + 1) : ℂ) * (Nat.centralBinom u : ℂ)) *
            ((-1 : ℂ) ^ u * ((-1 : ℂ) ^ 0 * -1) * (2 : ℂ) ^ (2 * u + 2) *
              (Nat.centralBinom (u + 1) : ℂ)⁻¹ * (Real.sqrt Real.pi : ℂ)) := by
          rw [pow_add]
          norm_num
          ring

private lemma sqrt_pi_ne_zero : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'

private lemma sqrt_pi_mul_sqrt_pi :
    (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
  exact_mod_cast Real.mul_self_sqrt Real.pi_nonneg

private lemma pi_ne_zero : (Real.pi : ℂ) ≠ 0 := by
  exact_mod_cast Real.pi_ne_zero

/-- Lemma 2(1) of `arXiv:2411.11849v1`: for integers $0 \le v \le u$,
$\binom{u - 1/2}{v} = \binom{2u}{u} \binom{u}{v} 2^{-2v} \binom{2(u - v)}{u - v}^{-1}$. -/
theorem gammaChoose_natCast_sub_half {u v : ℕ} (hvu : v ≤ u) :
    gammaChoose ((u : ℂ) - 1 / 2) (v : ℂ) =
      (Nat.centralBinom u : ℂ) * (u.choose v : ℂ) * (2 : ℂ) ^ (-(2 * (v : ℤ))) *
        (Nat.centralBinom (u - v) : ℂ)⁻¹ := by
  rw [gammaChoose_def]
  have h1 : (u : ℂ) - 1 / 2 + 1 = (u : ℂ) + 1 / 2 := by ring
  have h2 : (u : ℂ) - 1 / 2 - (v : ℂ) + 1 = ((u - v : ℕ) : ℂ) + 1 / 2 := by
    rw [Nat.cast_sub hvu]
    ring
  rw [h1, h2, gamma_natCast_add_half u, gamma_natCast_add_half (u - v),
    Complex.Gamma_nat_eq_factorial u, Complex.Gamma_nat_eq_factorial v,
    Complex.Gamma_nat_eq_factorial (u - v)]
  have hchoose : (u.choose v : ℂ) * (v.factorial : ℂ) * ((u - v).factorial : ℂ) =
      (u.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hvu
  have h2u : (2 : ℂ) ^ (2 * u) = (2 : ℂ) ^ (2 * (u - v)) * (2 : ℂ) ^ (2 * v) := by
    rw [← pow_add, show 2 * (u - v) + 2 * v = 2 * u by omega]
  have hzp : (2 : ℂ) ^ (-(2 * (v : ℤ))) = ((2 : ℂ) ^ (2 * v))⁻¹ := by
    have hz : -(2 * (v : ℤ)) = -((2 * v : ℕ) : ℤ) := by push_cast; ring
    rw [hz, zpow_neg, zpow_natCast]
  have hsq := sqrt_pi_ne_zero
  have hcb_uv : (Nat.centralBinom (u - v) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (u - v)).ne'
  have h2v : (2 : ℂ) ^ (2 * v) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2uv : (2 : ℂ) ^ (2 * (u - v)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hv_fac : (v.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero v)
  have huv_fac : ((u - v).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (u - v))
  rw [h2u, hzp]
  simp only [inv_eq_one_div, mul_div_assoc', div_mul_eq_mul_div, div_div, div_div_eq_mul_div]
  rw [div_eq_div_iff]
  · calc
      (Real.sqrt Real.pi : ℂ) * (Nat.centralBinom u : ℂ) * (u.factorial : ℂ) *
          (2 : ℂ) ^ (2 * (u - v)) * ((2 : ℂ) ^ (2 * v) * (Nat.centralBinom (u - v) : ℂ))
        = (Real.sqrt Real.pi : ℂ) * (Nat.centralBinom u : ℂ) *
            ((u.choose v : ℂ) * (v.factorial : ℂ) * ((u - v).factorial : ℂ)) *
            (2 : ℂ) ^ (2 * (u - v)) * (2 : ℂ) ^ (2 * v) * (Nat.centralBinom (u - v) : ℂ) := by
          rw [hchoose]
          ring
      _ = (Nat.centralBinom u : ℂ) * (u.choose v : ℂ) * 1 * 1 *
            ((2 : ℂ) ^ (2 * (u - v)) * (2 : ℂ) ^ (2 * v) *
              ((v.factorial : ℂ) *
                ((Real.sqrt Real.pi : ℂ) * (Nat.centralBinom (u - v) : ℂ) *
                  ((u - v).factorial : ℂ)))) := by ring
  · simp [h2uv, h2v, hv_fac, hsq, hcb_uv, huv_fac]
  · simp [h2v, hcb_uv]

/-- Lemma 2(2) of `arXiv:2411.11849v1`: for any integer $u \ge 0$,
$\binom{u}{1/2} = \frac{2^{2u + 1}}{\pi} \binom{2u}{u}^{-1}$. -/
theorem gammaChoose_natCast_one_half (u : ℕ) :
    gammaChoose (u : ℂ) (1 / 2) =
      (2 : ℂ) ^ (2 * u + 1) / (Real.pi : ℂ) * (Nat.centralBinom u : ℂ)⁻¹ := by
  rw [gammaChoose_def]
  have h1 : (1 / 2 : ℂ) + 1 = ((1 : ℕ) : ℂ) + 1 / 2 := by norm_num
  have h2 : (u : ℂ) - 1 / 2 + 1 = (u : ℂ) + 1 / 2 := by ring
  rw [h1, h2, gamma_natCast_add_half 1, gamma_natCast_add_half u,
    Complex.Gamma_nat_eq_factorial 1, Complex.Gamma_nat_eq_factorial u]
  have hcb1 : (Nat.centralBinom 1 : ℂ) = 2 := by norm_num [Nat.centralBinom]
  rw [hcb1]
  have hpi := pi_ne_zero
  have hsq := sqrt_pi_ne_zero
  have hcb_u : (Nat.centralBinom u : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos u).ne'
  have hu_fac : (u.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
  have h2u : (2 : ℂ) ^ (2 * u) ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [Nat.factorial_one, Nat.cast_one, mul_one, inv_eq_one_div, mul_div_assoc',
    div_mul_eq_mul_div, div_div, div_div_eq_mul_div]
  rw [div_eq_div_iff]
  · calc
      (u.factorial : ℂ) * ((2 : ℂ) ^ (2 * 1) * (2 : ℂ) ^ (2 * u)) *
          ((Real.pi : ℂ) * (Nat.centralBinom u : ℂ))
        = (u.factorial : ℂ) * (4 * (2 : ℂ) ^ (2 * u)) *
            ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) * (Nat.centralBinom u : ℂ) := by
          rw [sqrt_pi_mul_sqrt_pi]
          norm_num
          ring
      _ = (2 : ℂ) ^ (2 * u + 1) *
            ((Real.sqrt Real.pi : ℂ) * 2 *
              ((Real.sqrt Real.pi : ℂ) * (Nat.centralBinom u : ℂ) * (u.factorial : ℂ))) := by
          rw [pow_succ]
          ring
  · simp [hsq, hcb_u, hu_fac]
  · simp [hpi, hcb_u]

/-- Lemma 2(3) of `arXiv:2411.11849v1` (with restored $1 / \pi$ factor): for integers $u \ge 0$
and $v \ge 1$,
$\binom{u}{1/2 - v} = \frac{(-1)^{v - 1}}{v \pi} \binom{u + v}{v}^{-1} \binom{2(u + v)}{u + v}^{-1}
\binom{2(v - 1)}{v - 1} 2^{2u + 2}$. -/
theorem gammaChoose_natCast_half_sub (u : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    gammaChoose (u : ℂ) (1 / 2 - (v : ℂ)) =
      (-1 : ℂ) ^ (v - 1) / ((v : ℂ) * (Real.pi : ℂ)) *
        ((u + v).choose v : ℂ)⁻¹ * (Nat.centralBinom (u + v) : ℂ)⁻¹ *
        (Nat.centralBinom (v - 1) : ℂ) * (2 : ℂ) ^ (2 * u + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : v ≠ 0)
  rw [gammaChoose_def]
  have h1 : 1 / 2 - ((m + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) + 1 / 2 := by
    push_cast
    ring
  have h2 : (u : ℂ) - (1 / 2 - ((m + 1 : ℕ) : ℂ)) + 1 = ((u + (m + 1) : ℕ) : ℂ) + 1 / 2 := by
    push_cast
    ring
  rw [h1, h2, gamma_neg_natCast_add_half m, gamma_natCast_add_half (u + (m + 1)),
    Complex.Gamma_nat_eq_factorial u, Complex.Gamma_nat_eq_factorial m,
    Complex.Gamma_nat_eq_factorial (u + (m + 1))]
  simp only [Nat.add_sub_cancel, inv_eq_one_div]
  have hchoose : ((u + (m + 1)).choose (m + 1) : ℂ) * ((m + 1).factorial : ℂ) *
      (u.factorial : ℂ) = ((u + (m + 1)).factorial : ℂ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ u + (m + 1) by omega)
    rw [show u + (m + 1) - (m + 1) = u by omega] at h
    exact_mod_cast h
  have hm1_fac : ((m + 1).factorial : ℂ) = ((m : ℂ) + 1) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have h2pow : (2 : ℂ) ^ (2 * (u + (m + 1))) = (2 : ℂ) ^ (2 * m) * (2 : ℂ) ^ (2 * u + 2) := by
    rw [← pow_add, show 2 * m + (2 * u + 2) = 2 * (u + (m + 1)) by omega]
  have hpi := pi_ne_zero
  have hsq := sqrt_pi_ne_zero
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
  have hch_ne : ((u + (m + 1)).choose (m + 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hcb_um : (Nat.centralBinom (u + (m + 1)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (u + (m + 1))).ne'
  have hum_fac : ((u + (m + 1)).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [mul_div_assoc', div_mul_eq_mul_div, div_div, div_div_eq_mul_div]
  rw [div_eq_div_iff]
  · calc
      (u.factorial : ℂ) * ((Nat.centralBinom m : ℂ) * (m.factorial : ℂ) *
          (2 : ℂ) ^ (2 * (u + (m + 1)))) *
          (((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * ((u + (m + 1)).choose (m + 1) : ℂ) *
            (Nat.centralBinom (u + (m + 1)) : ℂ))
        = ((u + (m + 1)).choose (m + 1) : ℂ) * (((m : ℂ) + 1) * (m.factorial : ℂ)) *
            (u.factorial : ℂ) * (2 : ℂ) ^ (2 * (u + (m + 1))) * (Real.pi : ℂ) *
            (Nat.centralBinom m : ℂ) * (Nat.centralBinom (u + (m + 1)) : ℂ) := by
          push_cast
          ring
      _ = ((u + (m + 1)).factorial : ℂ) * ((2 : ℂ) ^ (2 * m) * (2 : ℂ) ^ (2 * u + 2)) *
            ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) *
            (Nat.centralBinom m : ℂ) * (Nat.centralBinom (u + (m + 1)) : ℂ) := by
          rw [← hm1_fac, hchoose, h2pow, sqrt_pi_mul_sqrt_pi]
      _ = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((u + (m + 1)).factorial : ℂ) * (2 : ℂ) ^ (2 * m) *
            (2 : ℂ) ^ (2 * u + 2) * (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) *
            (Nat.centralBinom m : ℂ) * (Nat.centralBinom (u + (m + 1)) : ℂ) := by
          rw [hsign]
          ring
      _ = (-1 : ℂ) ^ m * 1 * 1 * (Nat.centralBinom m : ℂ) * (2 : ℂ) ^ (2 * u + 2) *
            ((-1 : ℂ) ^ m * (2 : ℂ) ^ (2 * m) * 1 * (Real.sqrt Real.pi : ℂ) *
              ((Real.sqrt Real.pi : ℂ) * (Nat.centralBinom (u + (m + 1)) : ℂ) *
                ((u + (m + 1)).factorial : ℂ))) := by
          ring
  · simp [hsq, hcb_um, hum_fac]
  · simp [hm1, hpi, hch_ne, hcb_um]

private lemma centralBinom_add_one_mul_factorial_nat (u v : ℕ) (hvu : v ≤ u) :
    Nat.centralBinom (u + 1) * (u + 1).factorial * u.choose v =
      v.factorial * Nat.centralBinom (u - v + 1) * (u - v + 1).factorial *
        (2 * u + 1).choose (2 * v) * Nat.centralBinom v := by
  have h1 : Nat.centralBinom (u + 1) * (u + 1).factorial * (u + 1).factorial =
      (2 * u + 2).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (u + 1) = 2 * u + 2 by omega]
    have h := Nat.choose_mul_factorial_mul_factorial (show u + 1 ≤ 2 * u + 2 by omega)
    rw [show 2 * u + 2 - (u + 1) = u + 1 by omega] at h
    exact h
  have h2 : Nat.centralBinom (u - v + 1) * (u - v + 1).factorial * (u - v + 1).factorial =
      (2 * (u - v) + 2).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (u - v + 1) = 2 * (u - v) + 2 by omega]
    have h := Nat.choose_mul_factorial_mul_factorial
      (show u - v + 1 ≤ 2 * (u - v) + 2 by omega)
    rw [show 2 * (u - v) + 2 - (u - v + 1) = u - v + 1 by omega] at h
    exact h
  have h3 : Nat.centralBinom v * v.factorial * v.factorial = (2 * v).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left v zero_lt_two)
    rw [show 2 * v - v = v by omega] at h
    exact h
  have h4 : u.choose v * v.factorial * (u - v).factorial = u.factorial :=
    Nat.choose_mul_factorial_mul_factorial hvu
  have h5 : (2 * u + 1).choose (2 * v) * (2 * v).factorial * (2 * u + 1 - 2 * v).factorial =
      (2 * u + 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hpos : 0 < (u + 1).factorial * (u - v + 1).factorial * v.factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    Nat.centralBinom (u + 1) * (u + 1).factorial * u.choose v *
        ((u + 1).factorial * (u - v + 1).factorial * v.factorial)
      = (Nat.centralBinom (u + 1) * (u + 1).factorial * (u + 1).factorial) *
          (u.choose v * v.factorial) * ((u - v + 1) * (u - v).factorial) := by
        rw [Nat.factorial_succ (u - v)]
        ring
    _ = (2 * u + 2).factorial * (u.choose v * v.factorial * (u - v).factorial) *
          (u - v + 1) := by
        rw [h1]
        ring
    _ = 2 * (u + 1) * (u - v + 1) * (2 * u + 1).factorial * u.factorial := by
        rw [h4, Nat.factorial_succ (2 * u + 1)]
        ring
    _ = 2 * (u - v + 1) *
          ((2 * u + 1).choose (2 * v) * (2 * v).factorial * (2 * u + 1 - 2 * v).factorial) *
          ((u + 1) * u.factorial) := by
        rw [h5]
        ring
    _ = (2 * (u - v + 1) * (2 * u + 1 - 2 * v).factorial) *
          ((2 * u + 1).choose (2 * v) * (2 * v).factorial) * (u + 1).factorial := by
        rw [← Nat.factorial_succ u]
        ring
    _ = (2 * (u - v) + 2).factorial * (2 * u + 1).choose (2 * v) *
          (Nat.centralBinom v * v.factorial * v.factorial) * (u + 1).factorial := by
        have hdiff : 2 * (u - v + 1) = 2 * u + 1 - 2 * v + 1 := by omega
        rw [hdiff, ← Nat.factorial_succ (2 * u + 1 - 2 * v),
          show 2 * u + 1 - 2 * v + 1 = 2 * (u - v) + 2 by omega, h3]
        ring
    _ = v.factorial * Nat.centralBinom (u - v + 1) * (u - v + 1).factorial *
          (2 * u + 1).choose (2 * v) * Nat.centralBinom v *
          ((u + 1).factorial * (u - v + 1).factorial * v.factorial) := by
        rw [← h2]
        ring

/-- Lemma 2(4) of `arXiv:2411.11849v1`: for integers $0 \le v \le u$,
$\binom{u + 1/2}{v} = \binom{u}{v}^{-1} \binom{2u + 1}{2v} 2^{-2v} \binom{2v}{v}$. -/
theorem gammaChoose_natCast_add_half_of_le {u v : ℕ} (hvu : v ≤ u) :
    gammaChoose ((u : ℂ) + 1 / 2) (v : ℂ) =
      (u.choose v : ℂ)⁻¹ * ((2 * u + 1).choose (2 * v) : ℂ) *
        (2 : ℂ) ^ (-(2 * (v : ℤ))) * (Nat.centralBinom v : ℂ) := by
  rw [gammaChoose_def]
  have h1 : (u : ℂ) + 1 / 2 + 1 = ((u + 1 : ℕ) : ℂ) + 1 / 2 := by
    push_cast
    ring
  have h2 : (u : ℂ) + 1 / 2 - (v : ℂ) + 1 = ((u - v + 1 : ℕ) : ℂ) + 1 / 2 := by
    rw [Nat.cast_add, Nat.cast_sub hvu]
    push_cast
    ring
  rw [h1, h2, gamma_natCast_add_half (u + 1), gamma_natCast_add_half (u - v + 1),
    Complex.Gamma_nat_eq_factorial (u + 1), Complex.Gamma_nat_eq_factorial v,
    Complex.Gamma_nat_eq_factorial (u - v + 1)]
  have h2pow : (2 : ℂ) ^ (2 * (u + 1)) = (2 : ℂ) ^ (2 * (u - v + 1)) * (2 : ℂ) ^ (2 * v) := by
    rw [← pow_add, show 2 * (u - v + 1) + 2 * v = 2 * (u + 1) by omega]
  have hzp : (2 : ℂ) ^ (-(2 * (v : ℤ))) = ((2 : ℂ) ^ (2 * v))⁻¹ := by
    have hz : -(2 * (v : ℤ)) = -((2 * v : ℕ) : ℤ) := by push_cast; ring
    rw [hz, zpow_neg, zpow_natCast]
  have hnat_cast :
      (Nat.centralBinom (u + 1) : ℂ) * ((u + 1).factorial : ℂ) * (u.choose v : ℂ) =
        (v.factorial : ℂ) * (Nat.centralBinom (u - v + 1) : ℂ) * ((u - v + 1).factorial : ℂ) *
          ((2 * u + 1).choose (2 * v) : ℂ) * (Nat.centralBinom v : ℂ) := by
    exact_mod_cast centralBinom_add_one_mul_factorial_nat u v hvu
  have hsq := sqrt_pi_ne_zero
  have hch_ne : (u.choose v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hvu).ne'
  have h2v : (2 : ℂ) ^ (2 * v) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2uv : (2 : ℂ) ^ (2 * (u - v + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hv_fac : (v.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero v)
  have hcb_uv : (Nat.centralBinom (u - v + 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (u - v + 1)).ne'
  have huv_fac : ((u - v + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (u - v + 1))
  rw [h2pow, hzp]
  simp only [inv_eq_one_div, mul_div_assoc', div_mul_eq_mul_div, div_div, div_div_eq_mul_div]
  rw [div_eq_div_iff]
  · calc
      (Real.sqrt Real.pi : ℂ) * (Nat.centralBinom (u + 1) : ℂ) * ((u + 1).factorial : ℂ) *
          (2 : ℂ) ^ (2 * (u - v + 1)) * ((u.choose v : ℂ) * (2 : ℂ) ^ (2 * v))
        = (Real.sqrt Real.pi : ℂ) *
            ((Nat.centralBinom (u + 1) : ℂ) * ((u + 1).factorial : ℂ) * (u.choose v : ℂ)) *
            (2 : ℂ) ^ (2 * (u - v + 1)) * (2 : ℂ) ^ (2 * v) := by ring
      _ = 1 * ((2 * u + 1).choose (2 * v) : ℂ) * 1 * (Nat.centralBinom v : ℂ) *
            ((2 : ℂ) ^ (2 * (u - v + 1)) * (2 : ℂ) ^ (2 * v) *
              ((v.factorial : ℂ) *
                ((Real.sqrt Real.pi : ℂ) * (Nat.centralBinom (u - v + 1) : ℂ) *
                  ((u - v + 1).factorial : ℂ)))) := by
          rw [hnat_cast]
          ring
  · simp [h2uv, h2v, hv_fac, hsq, hcb_uv, huv_fac]
  · simp [hch_ne, h2v]

/-- Lemma 2(5) of `arXiv:2411.11849v1`: for integers $0 \le u < v$,
$\binom{u + 1/2}{v} = \frac{(-1)^{v - u - 1}}{2^{2v - 1}} \frac{2u + 1}{v - u}
\binom{v}{u}^{-1} \binom{2u}{u} \binom{2(v - u - 1)}{v - u - 1}$. -/
theorem gammaChoose_natCast_add_half_of_lt {u v : ℕ} (huv : u < v) :
    gammaChoose ((u : ℂ) + 1 / 2) (v : ℂ) =
      (-1 : ℂ) ^ (v - u - 1) / (2 : ℂ) ^ (2 * v - 1) *
        ((2 * (u : ℂ) + 1) / ((v : ℂ) - (u : ℂ))) * (v.choose u : ℂ)⁻¹ *
        (Nat.centralBinom u : ℂ) * (Nat.centralBinom (v - u - 1) : ℂ) := by
  rw [gammaChoose_def]
  set k := v - u - 1
  have hv_eq : v = u + k + 1 := by omega
  have h1 : (u : ℂ) + 1 / 2 + 1 = ((u + 1 : ℕ) : ℂ) + 1 / 2 := by
    push_cast
    ring
  have h2 : (u : ℂ) + 1 / 2 - (v : ℂ) + 1 = -(k : ℂ) + 1 / 2 := by
    have : (v : ℂ) = (u : ℂ) + (k : ℂ) + 1 := by exact_mod_cast hv_eq
    rw [this]
    ring
  rw [h1, h2, gamma_natCast_add_half (u + 1), gamma_neg_natCast_add_half k,
    Complex.Gamma_nat_eq_factorial (u + 1), Complex.Gamma_nat_eq_factorial v,
    Complex.Gamma_nat_eq_factorial k]
  have hchoose : (v.choose u : ℂ) * (u.factorial : ℂ) * ((k + 1).factorial : ℂ) =
      (v.factorial : ℂ) := by
    have h := Nat.choose_mul_factorial_mul_factorial huv.le
    rw [show v - u = k + 1 by omega] at h
    exact_mod_cast h
  have hk1_fac : ((k + 1).factorial : ℂ) = ((v : ℂ) - (u : ℂ)) * (k.factorial : ℂ) := by
    rw [Nat.factorial_succ]
    have : ((k + 1 : ℕ) : ℂ) = (v : ℂ) - (u : ℂ) := by
      have h : u + (k + 1) = v := by omega
      have hc : (u : ℂ) + ((k + 1 : ℕ) : ℂ) = (v : ℂ) := by exact_mod_cast h
      linear_combination hc
    push_cast at this ⊢
    rw [this]
  have hcb_succ := centralBinom_succ_mul_succ_cast u
  have hu1_fac : ((u + 1).factorial : ℂ) = ((u : ℂ) + 1) * (u.factorial : ℂ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have h2pow : (2 : ℂ) ^ (2 * (u + 1)) * (2 : ℂ) ^ (2 * k) =
      2 * (2 : ℂ) ^ (2 * v - 1) := by
    rw [← pow_add, ← pow_succ', show 2 * v - 1 + 1 = 2 * (u + 1) + 2 * k by omega]
  have hsq := sqrt_pi_ne_zero
  have hv_fac : (v.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero v)
  have h2u1 : (2 : ℂ) ^ (2 * (u + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2v : (2 : ℂ) ^ (2 * v - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hvu_ne : (v : ℂ) - (u : ℂ) ≠ 0 := by
    intro h
    have : (v : ℝ) = (u : ℝ) := by exact_mod_cast sub_eq_zero.mp h
    have : v = u := Nat.cast_injective this
    omega
  have hch_ne : (v.choose u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos huv.le).ne'
  simp only [inv_eq_one_div, mul_div_assoc', div_mul_eq_mul_div, div_div, div_div_eq_mul_div]
  rw [div_eq_div_iff]
  · calc
      (Real.sqrt Real.pi : ℂ) * (Nat.centralBinom (u + 1) : ℂ) * ((u + 1).factorial : ℂ) *
          ((Nat.centralBinom k : ℂ) * (k.factorial : ℂ)) *
          ((2 : ℂ) ^ (2 * v - 1) * ((v : ℂ) - (u : ℂ)) * (v.choose u : ℂ))
        = (Real.sqrt Real.pi : ℂ) * ((Nat.centralBinom (u + 1) : ℂ) * ((u : ℂ) + 1)) *
            ((v.choose u : ℂ) * (u.factorial : ℂ) * (((v : ℂ) - (u : ℂ)) * (k.factorial : ℂ))) *
            (Nat.centralBinom k : ℂ) * (2 : ℂ) ^ (2 * v - 1) := by
          rw [hu1_fac]
          ring
      _ = (Real.sqrt Real.pi : ℂ) * (2 * (2 * (u : ℂ) + 1) * (Nat.centralBinom u : ℂ)) *
            (v.factorial : ℂ) * (Nat.centralBinom k : ℂ) * (2 : ℂ) ^ (2 * v - 1) := by
          rw [hcb_succ, ← hk1_fac, hchoose]
      _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (2 * (2 : ℂ) ^ (2 * v - 1)) * (2 * (u : ℂ) + 1) *
            (Nat.centralBinom u : ℂ) * (Nat.centralBinom k : ℂ) * (Real.sqrt Real.pi : ℂ) *
            (v.factorial : ℂ) := by
          rw [hsign]
          ring
      _ = (-1 : ℂ) ^ k * (2 * (u : ℂ) + 1) * 1 * (Nat.centralBinom u : ℂ) *
            (Nat.centralBinom k : ℂ) *
            ((2 : ℂ) ^ (2 * (u + 1)) *
              ((v.factorial : ℂ) *
                ((-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) * 1 * (Real.sqrt Real.pi : ℂ)))) := by
          rw [← h2pow]
          ring
  · simp [h2u1, hsq, hv_fac]
  · simp [h2v, hvu_ne, hch_ne]

/-- Lemma 2(6) of `arXiv:2411.11849v1`: for any integer $u \ge 0$,
$\binom{-3/2}{u} = (-1)^u (2u + 1) 2^{-2u} \binom{2u}{u}$. -/
theorem gammaChoose_neg_three_halves (u : ℕ) :
    gammaChoose (-3 / 2) (u : ℂ) =
      (-1 : ℂ) ^ u * (2 * (u : ℂ) + 1) * (2 : ℂ) ^ (-(2 * (u : ℤ))) * (Nat.centralBinom u : ℂ) := by
  rw [gammaChoose_def]
  have h1 : (-3 / 2 : ℂ) + 1 = -((1 : ℕ) : ℂ) + 1 / 2 := by norm_num
  have h2 : (-3 / 2 : ℂ) - (u : ℂ) + 1 = -((u + 1 : ℕ) : ℂ) + 1 / 2 := by
    push_cast
    ring
  rw [h1, h2, gamma_neg_natCast_add_half 1, gamma_neg_natCast_add_half (u + 1),
    Complex.Gamma_nat_eq_factorial 1, Complex.Gamma_nat_eq_factorial u,
    Complex.Gamma_nat_eq_factorial (u + 1)]
  have hcb1 : (Nat.centralBinom 1 : ℂ) = 2 := by norm_num [Nat.centralBinom]
  rw [hcb1]
  have hcb_succ := centralBinom_succ_mul_succ_cast u
  have hu1_fac : ((u + 1).factorial : ℂ) = ((u : ℂ) + 1) * (u.factorial : ℂ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hsign : (-1 : ℂ) ^ u * (-1 : ℂ) ^ u = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hzp : (2 : ℂ) ^ (-(2 * (u : ℤ))) = ((2 : ℂ) ^ (2 * u))⁻¹ := by
    have hz : -(2 * (u : ℤ)) = -((2 * u : ℕ) : ℤ) := by push_cast; ring
    rw [hz, zpow_neg, zpow_natCast]
  have hsq := sqrt_pi_ne_zero
  have hu_fac : (u.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
  have h2u : (2 : ℂ) ^ (2 * u) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hzp, show 2 * (u + 1) = 2 * u + 2 by omega, pow_add, pow_succ]
  simp only [Nat.factorial_one, Nat.cast_one, inv_eq_one_div, mul_div_assoc',
    div_mul_eq_mul_div, div_div, div_div_eq_mul_div]
  rw [div_eq_div_iff]
  · calc
      (-1 : ℂ) ^ 1 * (2 : ℂ) ^ (2 * 1) * 1 * (Real.sqrt Real.pi : ℂ) *
          ((Nat.centralBinom (u + 1) : ℂ) * ((u + 1).factorial : ℂ)) * (2 : ℂ) ^ (2 * u)
        = -4 * (Real.sqrt Real.pi : ℂ) *
            (((Nat.centralBinom (u + 1) : ℂ) * ((u : ℂ) + 1)) * (u.factorial : ℂ)) *
            (2 : ℂ) ^ (2 * u) := by
          rw [hu1_fac]
          ring
      _ = -4 * (Real.sqrt Real.pi : ℂ) *
            ((2 * (2 * (u : ℂ) + 1) * (Nat.centralBinom u : ℂ)) * (u.factorial : ℂ)) *
            (2 : ℂ) ^ (2 * u) := by
          rw [hcb_succ]
      _ = ((-1 : ℂ) ^ u * (-1 : ℂ) ^ u) *
            (-8 * (Real.sqrt Real.pi : ℂ) * (2 * (u : ℂ) + 1) * (Nat.centralBinom u : ℂ) *
              (u.factorial : ℂ) * (2 : ℂ) ^ (2 * u)) := by
          rw [hsign]
          ring
      _ = (-1 : ℂ) ^ u * (2 * (u : ℂ) + 1) * 1 * (Nat.centralBinom u : ℂ) *
            (2 * 1 *
              ((u.factorial : ℂ) *
                ((-1 : ℂ) ^ u * ((-1 : ℂ) ^ 0 * -1) * (2 : ℂ) ^ (2 * u + 2) * 1 *
                  (Real.sqrt Real.pi : ℂ)))) := by
          rw [pow_add]
          norm_num
          ring
  · simp [hsq, hu_fac]
  · simp [h2u]

/-! ### Half-integer reciprocal specialization at $z = m - 1/2$ -/

/-- Reciprocal specialization at $z = m - 1/2$ (`line 255` of `arXiv:2411.11849v1`):
$\frac{1}{\binom{n + m - 1/2}{n}} = \frac{2^{2n} \binom{2m}{m}}{\binom{2(n + m)}{n + m}
\binom{n + m}{m}}$. -/
theorem inv_gammaChoose_natCast_add_natCast_sub_half (n m : ℕ) :
    1 / gammaChoose ((n : ℂ) + ((m : ℂ) - 1 / 2)) (n : ℂ) =
      (2 : ℂ) ^ (2 * n) * (Nat.centralBinom m : ℂ) /
        ((Nat.centralBinom (n + m) : ℂ) * ((n + m).choose m : ℂ)) := by
  have harg : (n : ℂ) + ((m : ℂ) - 1 / 2) = ((n + m : ℕ) : ℂ) - 1 / 2 := by
    push_cast
    ring
  rw [harg, gammaChoose_natCast_sub_half (Nat.le_add_right n m),
    ← Nat.choose_symm (Nat.le_add_right n m), Nat.add_sub_cancel_left]
  have hzp : (2 : ℂ) ^ (-(2 * (n : ℤ))) = ((2 : ℂ) ^ (2 * n))⁻¹ := by
    have hz : -(2 * (n : ℤ)) = -((2 * n : ℕ) : ℤ) := by push_cast; ring
    rw [hz, zpow_neg, zpow_natCast]
  rw [hzp]
  simp only [inv_eq_one_div, mul_div_assoc', div_div, div_div_eq_mul_div, one_mul, mul_one]

/-- Reciprocal specialization at $m = 0$ (`z = -1/2`):
$\frac{1}{\binom{n - 1/2}{n}} = \frac{2^{2n}}{\binom{2n}{n}}$. -/
theorem inv_gammaChoose_natCast_sub_half (n : ℕ) :
    1 / gammaChoose ((n : ℂ) - 1 / 2) (n : ℂ) =
      (2 : ℂ) ^ (2 * n) / (Nat.centralBinom n : ℂ) := by
  have h := inv_gammaChoose_natCast_add_natCast_sub_half n 0
  have harg : (n : ℂ) + (((0 : ℕ) : ℂ) - 1 / 2) = (n : ℂ) - 1 / 2 := by
    push_cast
    ring
  rw [harg, Nat.centralBinom_zero, Nat.cast_one, mul_one, add_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one] at h
  exact h

/-! ### Rockett's identity and Frisch's identity -/

private lemma gamma_ne_zero_of_ne_zero_of_not_neg_natCast {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) : Complex.Gamma z ≠ 0 := by
  refine Complex.Gamma_ne_zero fun m hm ↦ ?_
  cases m with
  | zero =>
    simp only [Nat.cast_zero, neg_zero] at hm
    exact hz0 hm
  | succ m =>
    apply hz m
    push_cast at hm
    linear_combination hm

private lemma inv_gammaChoose_natCast_add_natCast_add_one (m : ℕ) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    1 / gammaChoose ((m : ℂ) + z) ((m + 1 : ℕ) : ℂ) =
      ((m + 1).factorial : ℂ) / (z * ∏ k ∈ Finset.Icc 1 m, (z + (k : ℂ))) := by
  rw [gammaChoose_def]
  have hsub : (m : ℂ) + z - ((m + 1 : ℕ) : ℂ) + 1 = z := by
    push_cast
    ring
  have hGamma_z1 : Complex.Gamma (z + 1) = z * Complex.Gamma z := Complex.Gamma_add_one z hz0
  rw [hsub, gamma_natCast_add_add_one m hz, hGamma_z1, Complex.Gamma_nat_eq_factorial (m + 1),
    one_div_div]
  have hprod : (∏ k ∈ Finset.Icc 1 m, (z + (k : ℂ))) ≠ 0 := prod_Icc_add_ne_zero m hz
  have hgamma : Complex.Gamma z ≠ 0 := gamma_ne_zero_of_ne_zero_of_not_neg_natCast hz0 hz
  rw [div_eq_div_iff (mul_ne_zero hprod (mul_ne_zero hz0 hgamma)) (mul_ne_zero hz0 hprod)]
  ring

/-- Rockett's finite summation identity (`Eq. (10)` / `\label{bs}` of `arXiv:2411.11849v1`):
for $m \in \mathbb{N}$ and $z \in \mathbb{C} \setminus (\{0, 1\} \cup \mathbb{Z}^-)$,
$\sum_{k=1}^m \frac{1}{\binom{k + z}{k}} = \frac{1}{z - 1} - \frac{z}{z - 1}
\frac{1}{\binom{m + z}{m + 1}}$. -/
theorem sum_Icc_inv_gammaChoose (m : ℕ) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    ∑ k ∈ Finset.Icc 1 m, 1 / gammaChoose ((k : ℂ) + z) (k : ℂ) =
      1 / (z - 1) - z / (z - 1) * (1 / gammaChoose ((m : ℂ) + z) ((m + 1 : ℕ) : ℂ)) := by
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  induction m with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty,
      inv_gammaChoose_natCast_add_natCast_add_one 0 hz0 hz]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one,
      Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.prod_empty, mul_one, div_mul_div_comm]
    rw [eq_comm, sub_eq_zero, div_eq_div_iff hz1' (mul_ne_zero hz1' hz0)]
    ring
  | succ m ih =>
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, ih,
      inv_gammaChoose_natCast_add_eq_factorial_div_prod (m + 1) hz,
      inv_gammaChoose_natCast_add_natCast_add_one m hz0 hz,
      inv_gammaChoose_natCast_add_natCast_add_one (m + 1) hz0 hz,
      hIcc, Finset.prod_insert hnotmem, Nat.factorial_succ (m + 1)]
    have hprod : (∏ k ∈ Finset.Icc 1 m, (z + (k : ℂ))) ≠ 0 := prod_Icc_add_ne_zero m hz
    have hzm : z + ((m + 1 : ℕ) : ℂ) ≠ 0 := fun h0 ↦
      hz m (by push_cast at h0; linear_combination h0)
    simp only [div_mul_div_comm]
    have hden1 : (z - 1) * (z * ∏ k ∈ Finset.Icc 1 m, (z + (k : ℂ))) ≠ 0 :=
      mul_ne_zero hz1' (mul_ne_zero hz0 hprod)
    have hden2 : (z + ((m + 1 : ℕ) : ℂ)) * ∏ k ∈ Finset.Icc 1 m, (z + (k : ℂ)) ≠ 0 :=
      mul_ne_zero hzm hprod
    have hden3 : (z - 1) * (z * ((z + ((m + 1 : ℕ) : ℂ)) *
        ∏ k ∈ Finset.Icc 1 m, (z + (k : ℂ)))) ≠ 0 :=
      mul_ne_zero hz1' (mul_ne_zero hz0 hden2)
    rw [add_sub_left_comm, sub_eq_add_neg (1 / (z - 1)), add_right_inj, div_sub_div _ _ hden2 hden1,
      ← neg_div, div_eq_div_iff (mul_ne_zero hden2 hden1) hden3]
    push_cast
    ring

private lemma sum_range_choose_mul_neg_one_pow {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k = 0 := by
  have h := (Commute.add_pow (Commute.one_right (-1 : ℂ)) n).symm
  simp only [one_pow, mul_one, neg_add_cancel, zero_pow (by omega : n ≠ 0)] at h
  calc
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k
      = ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = 0 := h

/-- Euler's partial-fraction identity (`line 177` of `arXiv:2411.11849v1`): for $n \in \mathbb{N}$
and $z \in \mathbb{C} \setminus (\{0\} \cup \mathbb{Z}^-)$,
$\sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{z + k} = \frac{1}{z \binom{n + z}{n}}$. -/
theorem sum_range_choose_mul_neg_one_pow_div_add (n : ℕ) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (z + (k : ℂ))) =
      1 / (z * gammaChoose ((n : ℂ) + z) (n : ℂ)) := by
  induction n generalizing z with
  | zero =>
    have h0 : gammaChoose (((0 : ℕ) : ℂ) + z) ((0 : ℕ) : ℂ) = 1 := by
      have h := inv_gammaChoose_natCast_add_zero hz
      rw [one_div, inv_eq_one] at h
      exact h
    rw [Finset.range_one, Finset.sum_singleton, h0]
    simp
  | succ n ih =>
    have hz1_all : ∀ k : ℕ, (z + 1) + (k : ℂ) + 1 ≠ 0 := fun k h0 ↦
      hz (k + 1) (by push_cast at h0 ⊢; linear_combination h0)
    have hz1 : z + 1 ≠ 0 := fun h0 ↦ hz 0 (by linear_combination h0)
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.cast_zero, add_zero, one_mul]
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
            ((n + 1).choose (k + 1) : ℂ) * ((-1 : ℂ) ^ (k + 1) / (z + ((k + 1 : ℕ) : ℂ))) =
          ∑ k ∈ Finset.range (n + 1),
              (n.choose (k + 1) : ℂ) * ((-1 : ℂ) ^ (k + 1) / (z + ((k + 1 : ℕ) : ℂ))) +
            ∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℂ) * ((-1 : ℂ) ^ (k + 1) / (z + ((k + 1 : ℕ) : ℂ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    have hfirst :
        ∑ k ∈ Finset.range (n + 1),
            (n.choose (k + 1) : ℂ) * ((-1 : ℂ) ^ (k + 1) / (z + ((k + 1 : ℕ) : ℂ))) + 1 / z =
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (z + (k : ℂ))) := by
      rw [Finset.sum_range_succ' (fun k ↦ (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (z + (k : ℂ)))) n,
        Finset.sum_range_succ (fun k ↦
          (n.choose (k + 1) : ℂ) * ((-1 : ℂ) ^ (k + 1) / (z + ((k + 1 : ℕ) : ℂ)))) n]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.cast_zero, add_zero, one_mul,
        Nat.choose_succ_self, zero_mul, add_zero]
    have hsecond :
        ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℂ) * ((-1 : ℂ) ^ (k + 1) / (z + ((k + 1 : ℕ) : ℂ))) =
          -(∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℂ) * ((-1 : ℂ) ^ k / ((z + 1) + (k : ℂ)))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hden : z + ((k + 1 : ℕ) : ℂ) = (z + 1) + (k : ℂ) := by
        push_cast
        ring
      rw [hden, pow_succ]
      ring
    have hreassoc :
        (∑ k ∈ Finset.range (n + 1),
              (n.choose (k + 1) : ℂ) * ((-1 : ℂ) ^ (k + 1) / (z + ((k + 1 : ℕ) : ℂ))) +
            ∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℂ) * ((-1 : ℂ) ^ (k + 1) / (z + ((k + 1 : ℕ) : ℂ)))) + 1 / z =
          (∑ k ∈ Finset.range (n + 1),
              (n.choose (k + 1) : ℂ) * ((-1 : ℂ) ^ (k + 1) / (z + ((k + 1 : ℕ) : ℂ))) + 1 / z) +
            ∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℂ) * ((-1 : ℂ) ^ (k + 1) / (z + ((k + 1 : ℕ) : ℂ))) := by
      ring
    rw [hsplit, hreassoc, hfirst, hsecond, ih hz0 hz, ih hz1 hz1_all]
    have hstep1 :
        1 / (z * gammaChoose ((n : ℂ) + z) (n : ℂ)) =
          1 / z * (1 / gammaChoose ((n : ℂ) + z) (n : ℂ)) := by
      rw [div_mul_div_comm, one_mul]
    have hstep2 :
        1 / ((z + 1) * gammaChoose ((n : ℂ) + (z + 1)) (n : ℂ)) =
          1 / (z + 1) * (1 / gammaChoose ((n : ℂ) + (z + 1)) (n : ℂ)) := by
      rw [div_mul_div_comm, one_mul]
    have hstep3 :
        1 / (z * gammaChoose (((n + 1 : ℕ) : ℂ) + z) ((n + 1 : ℕ) : ℂ)) =
          1 / z * (1 / gammaChoose (((n + 1 : ℕ) : ℂ) + z) ((n + 1 : ℕ) : ℂ)) := by
      rw [div_mul_div_comm, one_mul]
    rw [hstep1, hstep2, hstep3, inv_gammaChoose_natCast_add_succ n hz,
      inv_gammaChoose_natCast_add_eq_factorial_div_prod n hz,
      inv_gammaChoose_natCast_add_eq_factorial_div_prod n hz1_all]
    have hprod_eq :
        (z + 1) * ∏ k ∈ Finset.Icc 1 n, ((z + 1) + (k : ℂ)) =
          ∏ k ∈ Finset.Icc 1 (n + 1), (z + (k : ℂ)) := by
      have hshift :
          ∏ k ∈ Finset.Icc 1 n, ((z + 1) + (k : ℂ)) =
            ∏ j ∈ Finset.Icc 2 (n + 1), (z + (j : ℂ)) := by
        refine Finset.prod_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk ⊢
          omega
        · intro a _ b _ hab
          omega
        · intro j hj
          rw [Finset.mem_Icc] at hj
          refine ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k _
          push_cast
          ring
      have hIcc : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : 1 ∉ Finset.Icc 2 (n + 1) := by simp
      rw [hshift, hIcc, Finset.prod_insert hnotmem, Nat.cast_one]
    have hprod_n : (∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))) ≠ 0 := prod_Icc_add_ne_zero n hz
    have hprod_n1 : (∏ k ∈ Finset.Icc 1 n, ((z + 1) + (k : ℂ))) ≠ 0 :=
      prod_Icc_add_ne_zero n hz1_all
    have hzn : z + (n : ℂ) + 1 ≠ 0 := hz n
    have hnum_eq :
        (z + 1) * ∏ k ∈ Finset.Icc 1 n, ((z + 1) + (k : ℂ)) =
          (z + (n : ℂ) + 1) * ∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ)) := by
      rw [hprod_eq]
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.prod_insert hnotmem]
      push_cast
      ring
    simp only [div_mul_div_comm, one_mul, ← sub_eq_add_neg]
    have hd1 : z * ∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ)) ≠ 0 := mul_ne_zero hz0 hprod_n
    have hd2 : (z + 1) * ∏ k ∈ Finset.Icc 1 n, ((z + 1) + (k : ℂ)) ≠ 0 :=
      mul_ne_zero hz1 hprod_n1
    have hd3 : z * ((z + (n : ℂ) + 1) * ∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))) ≠ 0 :=
      mul_ne_zero hz0 (mul_ne_zero hzn hprod_n)
    rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
    calc
      ((n.factorial : ℂ) * ((z + 1) * ∏ k ∈ Finset.Icc 1 n, ((z + 1) + (k : ℂ))) -
          (z * ∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))) * (n.factorial : ℂ)) *
          (z * ((z + (n : ℂ) + 1) * ∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))))
        = ((n.factorial : ℂ) * ((z + (n : ℂ) + 1) * ∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))) -
            (z * ∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))) * (n.factorial : ℂ)) *
            (z * ((z + (n : ℂ) + 1) * ∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ)))) := by rw [hnum_eq]
      _ = ((n : ℂ) + 1) * (n.factorial : ℂ) *
            ((z * ∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))) *
              ((z + (n : ℂ) + 1) * ∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ)))) := by ring
      _ = ((n : ℂ) + 1) * (n.factorial : ℂ) *
            ((z * ∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))) *
              ((z + 1) * ∏ k ∈ Finset.Icc 1 n, ((z + 1) + (k : ℂ)))) := by rw [← hnum_eq]

private lemma prod_Icc_natCast (n : ℕ) : ∏ k ∈ Finset.Icc 1 n, (k : ℂ) = (n.factorial : ℂ) := by
  have h : ∏ k ∈ Finset.Icc 1 n, k = n.factorial := by
    induction n with
    | zero => simp
    | succ m ihm =>
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.prod_insert hnotmem, ihm, Nat.factorial_succ]
  rw [← Nat.cast_prod]
  exact_mod_cast h

/-- Frisch's binomial identity (`line 186` of `arXiv:2411.11849v1`): for integers $n \ge 1$ and
$z \in \mathbb{C} \setminus \mathbb{Z}^-$,
$\sum_{k=1}^n \binom{n}{k} \frac{(-1)^{k - 1} k}{z + k} = \frac{1}{\binom{n + z}{n}}$. -/
theorem sum_Icc_choose_mul_neg_one_pow_div_add {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * ((-1 : ℂ) ^ (k - 1) * (k : ℂ) / (z + (k : ℂ))) =
      1 / gammaChoose ((n : ℂ) + z) (n : ℂ) := by
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      (n.choose k : ℂ) * ((-1 : ℂ) ^ (k - 1) * (k : ℂ) / (z + (k : ℂ))) =
        z * ((n.choose k : ℂ) * ((-1 : ℂ) ^ k / (z + (k : ℂ)))) -
          (n.choose k : ℂ) * (-1 : ℂ) ^ k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    have hzk : z + ((m + 1 : ℕ) : ℂ) ≠ 0 := fun h0 ↦
      hz m (by push_cast at h0; linear_combination h0)
    simp only [Nat.add_sub_cancel]
    rw [pow_succ', eq_sub_iff_add_eq]
    field_simp [hzk]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hIcc_range : ∀ f : ℕ → ℂ,
      ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range (n + 1), f k - f 0 := by
    intro f
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnotmem : 0 ∉ Finset.Icc 1 n := by simp
    rw [hsplit, Finset.sum_insert hnotmem, add_sub_cancel_left]
  by_cases hz0 : z = 0
  · subst hz0
    simp only [zero_mul, zero_sub, hIcc_range, sum_range_choose_mul_neg_one_pow hn,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, zero_add, neg_neg]
    rw [inv_gammaChoose_natCast_add_eq_factorial_div_prod n hz]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp only [zero_add, prod_Icc_natCast n, div_self hfac]
  · rw [hIcc_range (fun k ↦ (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (z + (k : ℂ)))),
      sum_range_choose_mul_neg_one_pow_div_add n hz0 hz,
      hIcc_range (fun k ↦ (n.choose k : ℂ) * (-1 : ℂ) ^ k),
      sum_range_choose_mul_neg_one_pow hn]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.cast_zero, add_zero,
      zero_sub, sub_neg_eq_add, mul_sub]
    field_simp [hz0]
    ring

end Papers.arxiv_2411_11849
