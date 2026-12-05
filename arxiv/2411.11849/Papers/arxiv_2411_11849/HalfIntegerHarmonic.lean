module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke and Robert Frontczak,
"New harmonic number series", arXiv:2411.11849 (v1), https://arxiv.org/abs/2411.11849.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_11849.ComplexHarmonic

import PaperLib.NumberTheory.Harmonic.EulerSum

/-!
# Half-Integer Harmonic Identities, Finite Harmonic Sums, and Euler Sum Benchmarks

This module establishes the half-integer harmonic and odd harmonic identities of Lemma 1, finite
weighted harmonic summation identities used in Section 4, and the
classical symmetric stuffle and diagonal Euler sum identities remarked in Section 4 of
Adegoke–Frontczak (`arXiv:2411.11849v1`).

## Main declarations

- `genHarmonic_sub_half_sub`, `genHarmonic_neg_one_half`, `re_genHarmonic_neg_one_half`,
  `genHarmonic_one_neg_one_half`, `genHarmonic_one_intCast_sub_half`,
  `genHarmonic_succ_intCast_sub_half`, `genHarmonic_two_intCast_sub_half`,
  `genHarmonic_three_neg_one_half`, `genHarmonic_four_neg_one_half` (and `ℕ` / `ℝ` versions):
  half-integer harmonic and odd harmonic evaluations.
- `sum_Icc_genHarmonic_two`, `two_mul_sum_Icc_mul_genHarmonic_two`,
  `sum_Icc_sq_mul_genHarmonic_two`: finite weighted sums of $H_z^{(2)}$ over $\{1, \dots, r\}$.
- `hasSum_genHarmonic_stuffle`, `tsum_genHarmonic_add_symm`, `hasSum_genHarmonic_div_pow_self`,
  `tsum_genHarmonic_div_pow_self`, `hasSum_genHarmonic_two_div_sq`, `tsum_genHarmonic_two_div_sq`,
  `hasSum_genHarmonic_two_div_mul_add_one`, `tsum_genHarmonic_two_div_mul_add_one`: classical
  Euler sum identities and Xu's identity.

## Source correspondence

* `arXiv:2411.11849v1`:
  - Section 3: `genHarmonic_one_intCast_sub_half`,
    `genHarmonic_two_intCast_sub_half`, `genHarmonic_three_neg_one_half`,
    `genHarmonic_four_neg_one_half`, `genHarmonic_succ_intCast_sub_half`.
  - Section 4 (`\label{eq.izgpi03}`, lines 316, 320, 324, 343, 455, 592):
    `sum_Icc_genHarmonic_two`, `two_mul_sum_Icc_mul_genHarmonic_two`,
    `sum_Icc_sq_mul_genHarmonic_two`, `tsum_genHarmonic_add_symm`,
    `tsum_genHarmonic_div_pow_self`, `tsum_genHarmonic_two_div_sq`,
    `hasSum_genHarmonic_two_div_mul_add_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_11849

open Complex Filter Finset
open scoped Topology

/-! ### Half-Integer Harmonic and Odd Harmonic Identities -/

/-- General half-integer shift difference for arbitrary `r : ℕ` and `z : ℂ`:
`H_{z - 1/2}^{(r)} - H_{-1/2}^{(r)} = 2^r O_z^{(r)}`. -/
theorem genHarmonic_sub_half_sub (r : ℕ) (z : ℂ) :
    genHarmonic r (z - 1 / 2) - genHarmonic r (-1 / 2) = (2 : ℂ) ^ r * oddGenHarmonic r z := by
  cases r with
  | zero =>
    rw [genHarmonic_def_zero, genHarmonic_def_zero, oddGenHarmonic_def_zero, pow_zero, one_mul]
    ring
  | succ r =>
    have hsub := (summable_genHarmonicTerm (Nat.succ_pos r) (z - 1 / 2)).tsum_sub
      (summable_genHarmonicTerm (Nat.succ_pos r) (-1 / 2))
    rw [genHarmonic_def_succ, genHarmonic_def_succ, oddGenHarmonic_def_succ, ← hsub,
      ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have h1 : (j : ℂ) + (-1 / 2 : ℂ) + 1 = 1 / 2 * (2 * (j : ℂ) + 1) := by ring
    have h2 : (j : ℂ) + (z - 1 / 2) + 1 = 1 / 2 * (2 * ((j : ℂ) + z) + 1) := by ring
    have hscale (u : ℂ) :
        (2 : ℂ) ^ (r + 1) * (1 / u ^ (r + 1)) = 1 / ((1 / 2 : ℂ) * u) ^ (r + 1) := by
      rw [mul_pow, div_pow, one_pow, one_div, one_div, one_div, mul_inv_rev, inv_inv,
        mul_comm ((u ^ (r + 1))⁻¹) ((2 : ℂ) ^ (r + 1))]
    rw [h1, h2, ← hscale (2 * (j : ℂ) + 1), ← hscale (2 * ((j : ℂ) + z) + 1)]
    ring

/-- Half-integer origin value `H_{-1/2}^{(r)} = (2 - 2^r) ζ(r)` for every `r ≥ 2`. -/
theorem genHarmonic_neg_one_half {r : ℕ} (hr : 2 ≤ r) :
    genHarmonic r (-1 / 2) = (2 - (2 : ℂ) ^ r) * riemannZeta (r : ℂ) := by
  have hz : ∀ j : ℕ, (-1 / 2 : ℂ) + ((j : ℂ) + 1) ≠ 0 := fun j ↦ by
    intro h
    have hre := congrArg Complex.re h
    simp only [add_re, div_ofNat_re, neg_re, one_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hhalf := tsum_one_div_nat_add_cpow_eq_riemannZeta_sub_genHarmonic hr hz
  have hodd_real := Harmonic.hasSum_one_div_two_mul_add_one_pow hr
  have hodd_c : (∑' j : ℕ, 1 / (2 * (j : ℂ) + 1) ^ r) =
      (1 - 1 / (2 : ℂ) ^ r) * riemannZeta (r : ℂ) := by
    have hcast : (fun j : ℕ ↦ 1 / (2 * (j : ℂ) + 1) ^ r) =
        fun j : ℕ ↦ ((1 / (2 * (j : ℝ) + 1) ^ r : ℝ) : ℂ) := by
      ext j; push_cast; rfl
    rw [hcast, ← Complex.ofReal_tsum, hodd_real.tsum_eq, Complex.ofReal_mul,
      ← Harmonic.coe_re_riemannZeta_nat hr]
    push_cast; rfl
  have hrel : (∑' j : ℕ, 1 / ((j : ℂ) + (-1 / 2 : ℂ) + 1) ^ r) =
      (2 : ℂ) ^ r * ∑' j : ℕ, 1 / (2 * (j : ℂ) + 1) ^ r := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hden : (j : ℂ) + (-1 / 2 : ℂ) + 1 = (1 / 2 : ℂ) * (2 * (j : ℂ) + 1) := by ring
    rw [hden, mul_pow, div_pow, one_pow, one_div, one_div, one_div, mul_inv_rev, inv_inv,
      mul_comm]
  rw [hhalf, hodd_c] at hrel
  have h2ne : (2 : ℂ) ^ r ≠ 0 := pow_ne_zero r two_ne_zero
  have hmul : (2 : ℂ) ^ r * (1 - 1 / (2 : ℂ) ^ r) = (2 : ℂ) ^ r - 1 := by
    rw [mul_sub, mul_one, mul_one_div_cancel h2ne]
  rw [← mul_assoc, hmul] at hrel
  linear_combination -hrel

/-- Real-part half-integer origin value `Re(H_{-1/2}^{(r)}) = (2 - 2^r) Re(ζ(r))` for `r ≥ 2`. -/
theorem re_genHarmonic_neg_one_half {r : ℕ} (hr : 2 ≤ r) :
    (genHarmonic r (-1 / 2)).re = (2 - (2 : ℝ) ^ r) * (riemannZeta (r : ℂ)).re := by
  have h := congrArg Complex.re (genHarmonic_neg_one_half hr)
  have hpow : (2 - (2 : ℂ) ^ r) = ((2 - (2 : ℝ) ^ r : ℝ) : ℂ) := by push_cast; rfl
  rw [hpow, Complex.re_ofReal_mul] at h
  exact h

/-- Half-integer origin value at order `1`: `H_{-1/2}^{(1)} = -2 log 2`. -/
theorem genHarmonic_one_neg_one_half :
    genHarmonic 1 (-1 / 2) = -2 * (Real.log 2 : ℂ) := by
  have hz : ∀ j : ℕ, (-1 / 2 : ℂ) + ((j : ℂ) + 1) ≠ 0 := fun j ↦ by
    intro h
    have hre := congrArg Complex.re h
    simp only [add_re, div_ofNat_re, neg_re, one_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [genHarmonic_one_eq_digamma hz, show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num,
    digamma_one_half, ← ofReal_ofNat, ← ofReal_log zero_le_two]
  ring

/-- Order-1 half-integer identity for `k : ℤ`: `H_{k - 1/2} = 2 O_k - 2 log 2`. -/
theorem genHarmonic_one_intCast_sub_half (k : ℤ) :
    genHarmonic 1 ((k : ℂ) - 1 / 2) = 2 * oddGenHarmonic 1 (k : ℂ) - 2 * (Real.log 2 : ℂ) := by
  have h := genHarmonic_sub_half_sub 1 (k : ℂ)
  rw [pow_one, genHarmonic_one_neg_one_half] at h
  linear_combination h

/-- Order-`(m + 1)` half-integer difference identity for `k : ℤ`:
`H_{k - 1/2}^{(m+1)} - H_{-1/2}^{(m+1)} = 2^{m+1} O_k^{(m+1)}`. -/
theorem genHarmonic_succ_intCast_sub_half (m : ℕ) (k : ℤ) :
    genHarmonic (m + 1) ((k : ℂ) - 1 / 2) - genHarmonic (m + 1) (-1 / 2) =
      (2 : ℂ) ^ (m + 1) * oddGenHarmonic (m + 1) (k : ℂ) :=
  genHarmonic_sub_half_sub (m + 1) (k : ℂ)

/-- Order-2 half-integer identity for `k : ℤ`: `H_{k - 1/2}^{(2)} = -2 ζ(2) + 4 O_k^{(2)}`. -/
theorem genHarmonic_two_intCast_sub_half (k : ℤ) :
    genHarmonic 2 ((k : ℂ) - 1 / 2) = -2 * riemannZeta 2 + 4 * oddGenHarmonic 2 (k : ℂ) := by
  have h := genHarmonic_sub_half_sub 2 (k : ℂ)
  have h0 := genHarmonic_neg_one_half (r := 2) (by decide)
  norm_num at h0 h
  linear_combination h + h0

/-- Order-3 half-integer origin value: `H_{-1/2}^{(3)} = -6 ζ(3)`. -/
theorem genHarmonic_three_neg_one_half :
    genHarmonic 3 (-1 / 2) = -6 * riemannZeta 3 := by
  have h := genHarmonic_neg_one_half (r := 3) (by decide)
  rw [h]; norm_num

/-- Order-4 half-integer origin value: `H_{-1/2}^{(4)} = -14 ζ(4)`. -/
theorem genHarmonic_four_neg_one_half :
    genHarmonic 4 (-1 / 2) = -14 * riemannZeta 4 := by
  have h := genHarmonic_neg_one_half (r := 4) (by decide)
  rw [h]; norm_num

/-- Order-1 half-integer identity for `k : ℕ`: `H_{k - 1/2} = 2 h_{k,1} - 2 log 2`. -/
theorem genHarmonic_one_natCast_sub_half (k : ℕ) :
    genHarmonic 1 ((k : ℂ) - 1 / 2) =
      2 * (Harmonic.oddHarmonic k 1 : ℂ) - 2 * (Real.log 2 : ℂ) := by
  simpa only [Int.cast_natCast, oddGenHarmonic_natCast_eq_real, Nat.cast_one] using
    genHarmonic_one_intCast_sub_half (k : ℤ)

/-- Order-2 half-integer identity for `k : ℕ`: `H_{k - 1/2}^{(2)} = -2 ζ(2) + 4 h_{k,2}`. -/
theorem genHarmonic_two_natCast_sub_half (k : ℕ) :
    genHarmonic 2 ((k : ℂ) - 1 / 2) =
      -2 * riemannZeta 2 + 4 * (Harmonic.oddHarmonic k 2 : ℂ) := by
  simpa only [Int.cast_natCast, oddGenHarmonic_natCast_eq_real, Nat.cast_ofNat] using
    genHarmonic_two_intCast_sub_half (k : ℤ)

/-- Order-`(m + 1)` half-integer difference identity for `k : ℕ`:
`H_{k - 1/2}^{(m+1)} - H_{-1/2}^{(m+1)} = 2^{m+1} h_{k,m+1}`. -/
theorem genHarmonic_succ_natCast_sub_half (m k : ℕ) :
    genHarmonic (m + 1) ((k : ℂ) - 1 / 2) - genHarmonic (m + 1) (-1 / 2) =
      (2 : ℂ) ^ (m + 1) * (Harmonic.oddHarmonic k ((m + 1 : ℕ) : ℝ) : ℂ) := by
  simpa only [Int.cast_natCast, oddGenHarmonic_natCast_eq_real] using
    genHarmonic_succ_intCast_sub_half m (k : ℤ)

/-- Real-part order-1 half-integer identity for `k : ℕ`. -/
theorem re_genHarmonic_one_natCast_sub_half (k : ℕ) :
    (genHarmonic 1 ((k : ℂ) - 1 / 2)).re = 2 * Harmonic.oddHarmonic k 1 - 2 * Real.log 2 := by
  have h := congrArg Complex.re (genHarmonic_one_natCast_sub_half k)
  have hre : (2 * (Harmonic.oddHarmonic k 1 : ℂ) - 2 * (Real.log 2 : ℂ)) =
      ((2 * Harmonic.oddHarmonic k 1 - 2 * Real.log 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hre, Complex.ofReal_re] at h
  exact h

/-- Real-part order-2 half-integer identity for `k : ℕ`. -/
theorem re_genHarmonic_two_natCast_sub_half (k : ℕ) :
    (genHarmonic 2 ((k : ℂ) - 1 / 2)).re =
      -2 * (riemannZeta 2).re + 4 * Harmonic.oddHarmonic k 2 := by
  simpa using congrArg Complex.re (genHarmonic_two_natCast_sub_half k)

/-- Real-part order-3 half-integer origin identity: `Re(H_{-1/2}^{(3)}) = -6 Re(ζ(3))`. -/
theorem re_genHarmonic_three_neg_one_half :
    (genHarmonic 3 (-1 / 2)).re = -6 * (riemannZeta 3).re := by
  simpa using congrArg Complex.re genHarmonic_three_neg_one_half

/-- Real-part order-4 half-integer origin identity: `Re(H_{-1/2}^{(4)}) = -14 Re(ζ(4))`. -/
theorem re_genHarmonic_four_neg_one_half :
    (genHarmonic 4 (-1 / 2)).re = -14 * (riemannZeta 4).re := by
  simpa using congrArg Complex.re genHarmonic_four_neg_one_half

/-- Real-part order-`(m + 1)` half-integer difference identity for `k : ℕ`. -/
theorem re_genHarmonic_succ_natCast_sub_half (m k : ℕ) :
    (genHarmonic (m + 1) ((k : ℂ) - 1 / 2)).re - (genHarmonic (m + 1) (-1 / 2)).re =
      (2 : ℝ) ^ (m + 1) * Harmonic.oddHarmonic k ((m + 1 : ℕ) : ℝ) := by
  have h := congrArg Complex.re (genHarmonic_succ_natCast_sub_half m k)
  have hre : ((2 : ℂ) ^ (m + 1) * (Harmonic.oddHarmonic k ((m + 1 : ℕ) : ℝ) : ℂ)) =
      (((2 : ℝ) ^ (m + 1) * Harmonic.oddHarmonic k ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [Complex.sub_re, hre, Complex.ofReal_re] at h
  exact h

/-! ### Finite Harmonic Sums and Classical Euler Sum Remarks -/

private lemma genHarmonic_succ_two (r : ℕ) :
    Harmonic.genHarmonic (r + 1) 2 = Harmonic.genHarmonic r 2 + 1 / ((r : ℝ) + 1) ^ 2 := by
  rw [Harmonic.genHarmonic_succ, show ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 by push_cast; rfl,
    Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, one_div]

/-- Finite sum of second-order harmonic numbers:
`∑_{z=1}^r H_z^{(2)} = (r + 1) H_r^{(2)} - H_r`. -/
theorem sum_Icc_genHarmonic_two (r : ℕ) :
    ∑ z ∈ Icc 1 r, Harmonic.genHarmonic z 2 =
      ((r : ℝ) + 1) * Harmonic.genHarmonic r 2 - (harmonic r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos r), ih, genHarmonic_succ_two, harmonic_succ,
      Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hr1]; ring

/-- First-moment finite sum of second-order harmonic numbers:
`2 ∑_{z=1}^r z H_z^{(2)} = r(r + 1) H_r^{(2)} + H_r - r`. -/
theorem two_mul_sum_Icc_mul_genHarmonic_two (r : ℕ) :
    2 * ∑ z ∈ Icc 1 r, (z : ℝ) * Harmonic.genHarmonic z 2 =
      (r : ℝ) * ((r : ℝ) + 1) * Harmonic.genHarmonic r 2 + (harmonic r : ℝ) - (r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos r), mul_add, ih, genHarmonic_succ_two, harmonic_succ,
      Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hr1]; ring

/-- Second-moment finite sum of second-order harmonic numbers:
`∑_{z=1}^r z^2 H_z^{(2)} = (r(r + 1)(2r + 1)/6) H_r^{(2)} - H_r/6 + r/3 - r^2/6`. -/
theorem sum_Icc_sq_mul_genHarmonic_two (r : ℕ) :
    ∑ z ∈ Icc 1 r, (z : ℝ) ^ 2 * Harmonic.genHarmonic z 2 =
      ((r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 6) * Harmonic.genHarmonic r 2 -
        (1 / 6) * (harmonic r : ℝ) + (r : ℝ) / 3 - (r : ℝ) ^ 2 / 6 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos r), ih, genHarmonic_succ_two, harmonic_succ,
      Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hr1]; ring

/-- Symmetric stuffle identity in `HasSum` form for `p, q ≥ 2`:
`∑_{n=0}^∞ (H_{n+1,p} / (n + 1)^q + H_{n+1,q} / (n + 1)^p) =
Re(ζ(p)) Re(ζ(q)) + Re(ζ(p + q))`. -/
theorem hasSum_genHarmonic_stuffle {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    HasSum (fun n : ℕ ↦
        Harmonic.genHarmonic (n + 1) (p : ℝ) / ((n : ℝ) + 1) ^ q +
          Harmonic.genHarmonic (n + 1) (q : ℝ) / ((n : ℝ) + 1) ^ p)
      ((riemannZeta (p : ℂ)).re * (riemannZeta (q : ℂ)).re +
        (riemannZeta (((p + q : ℕ) : ℂ))).re) := by
  have hp1 : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq1 : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsum := (Harmonic.summable_genHarmonic_div_pow hq hp1).hasSum.add
    (Harmonic.summable_genHarmonic_div_pow hp hq1).hasSum
  rwa [Harmonic.tsum_genHarmonic_stuffle hp hq] at hsum

/-- Symmetric stuffle identity in `tsum` form for `p, q ≥ 2`. -/
theorem tsum_genHarmonic_add_symm {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (∑' n : ℕ, Harmonic.genHarmonic (n + 1) (p : ℝ) / ((n : ℝ) + 1) ^ q) +
        (∑' n : ℕ, Harmonic.genHarmonic (n + 1) (q : ℝ) / ((n : ℝ) + 1) ^ p) =
      (riemannZeta (p : ℂ)).re * (riemannZeta (q : ℂ)).re +
        (riemannZeta (((p + q : ℕ) : ℂ))).re :=
  Harmonic.tsum_genHarmonic_stuffle hp hq

/-- Diagonal Euler sum `∑_{n=0}^∞ H_{n+1,p} / (n + 1)^p = (Re(ζ(p))^2 + Re(ζ(2p))) / 2` in
`HasSum` form for `p ≥ 2`. -/
theorem hasSum_genHarmonic_div_pow_self {p : ℕ} (hp : 2 ≤ p) :
    HasSum (fun n : ℕ ↦ Harmonic.genHarmonic (n + 1) (p : ℝ) / ((n : ℝ) + 1) ^ p)
      (((riemannZeta (p : ℂ)).re ^ 2 + (riemannZeta ((2 * p : ℕ) : ℂ)).re) / 2) := by
  have h := Harmonic.linearEulerSum_diag hp
  rw [Harmonic.linearEulerSum_def] at h
  have hp1 : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  simpa [h] using (Harmonic.summable_genHarmonic_div_pow hp hp1).hasSum

/-- Diagonal Euler sum in `tsum` form for `p ≥ 2`. -/
theorem tsum_genHarmonic_div_pow_self {p : ℕ} (hp : 2 ≤ p) :
    (∑' n : ℕ, Harmonic.genHarmonic (n + 1) (p : ℝ) / ((n : ℝ) + 1) ^ p) =
      ((riemannZeta (p : ℂ)).re ^ 2 + (riemannZeta ((2 * p : ℕ) : ℂ)).re) / 2 :=
  (hasSum_genHarmonic_div_pow_self hp).tsum_eq

/-- Weight-4 diagonal Euler sum `HasSum` evaluation:
`∑_{n=0}^∞ H_{n+1,2} / (n + 1)^2 = (7 / 4) Re(ζ(4))`. -/
theorem hasSum_genHarmonic_two_div_sq :
    HasSum (fun n : ℕ ↦ Harmonic.genHarmonic (n + 1) 2 / ((n : ℝ) + 1) ^ 2)
      (7 / 4 * (riemannZeta 4).re) := by
  have h : (∑' n : ℕ, Harmonic.genHarmonic (n + 1) 2 / ((n : ℝ) + 1) ^ 2) =
      7 / 4 * (riemannZeta 4).re := by
    simpa [Harmonic.linearEulerSum_def] using Harmonic.linearEulerSum_two_two
  have hs : Summable (fun n : ℕ ↦ Harmonic.genHarmonic (n + 1) 2 / ((n : ℝ) + 1) ^ 2) := by
    simpa using Harmonic.summable_genHarmonic_div_pow (m := 2) (s := 2) (by decide) (by norm_num)
  exact h ▸ hs.hasSum

/-- Weight-4 diagonal Euler sum `tsum` evaluation:
`∑_{n=0}^∞ H_{n+1,2} / (n + 1)^2 = (7 / 4) Re(ζ(4))`. -/
theorem tsum_genHarmonic_two_div_sq :
    (∑' n : ℕ, Harmonic.genHarmonic (n + 1) 2 / ((n : ℝ) + 1) ^ 2) = 7 / 4 * (riemannZeta 4).re :=
  hasSum_genHarmonic_two_div_sq.tsum_eq

/-- Xu's Euler sum identity in `HasSum` form:
`∑_{n=0}^∞ H_{n+1,2} / ((n + 1)(n + 2)) = Re(ζ(3))`. -/
theorem hasSum_genHarmonic_two_div_mul_add_one :
    HasSum (fun n : ℕ ↦ Harmonic.genHarmonic (n + 1) 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
      (riemannZeta 3).re := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦
    div_nonneg (Harmonic.genHarmonic_nonneg _ _) (by positivity)]
  have hpart (N : ℕ) :
      (∑ n ∈ Finset.range N,
        Harmonic.genHarmonic (n + 1) 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) =
        (∑ k ∈ Finset.range (N + 1), 1 / ((k : ℝ) + 1) ^ 3) -
          Harmonic.genHarmonic (N + 1) 2 / ((N : ℝ) + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := N + 1),
        genHarmonic_succ_two (N + 1)]
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
      have hcast : ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by push_cast; ring
      rw [hcast]; field_simp [hN1, hN2]; ring
  simp_rw [hpart]
  have hz3 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), 1 / ((k : ℝ) + 1) ^ 3)
      atTop (𝓝 (riemannZeta 3).re) := by
    have h3 : (3 : ℂ) = (((3 : ℕ) : ℂ)) := by norm_num
    rw [h3]
    exact (Harmonic.hasSum_one_div_nat_add_one_pow (n := 3) (by decide)).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
  have htail : Tendsto
      (fun N : ℕ ↦ Harmonic.genHarmonic (N + 1) 2 / ((N : ℝ) + 1)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun N : ℕ ↦ (riemannZeta 2).re / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    refine squeeze_zero (fun N ↦ div_nonneg (Harmonic.genHarmonic_nonneg _ _) (by positivity))
      (fun N ↦ ?_) hupper
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Harmonic.genHarmonic_natCast_eq_sum_range]
    have h2 : (2 : ℂ) = (((2 : ℕ) : ℂ)) := by norm_num
    rw [h2, ← Harmonic.tsum_one_div_nat_add_one_pow (n := 2) (by decide)]
    exact (Harmonic.summable_one_div_nat_add_one_pow (n := 2) (by decide)).sum_le_tsum
      (Finset.range (N + 1)) fun k _ ↦ by positivity
  simpa using hz3.sub htail

/-- Xu's Euler sum identity in `tsum` form:
`∑_{n=0}^∞ H_{n+1,2} / ((n + 1)(n + 2)) = Re(ζ(3))`. -/
theorem tsum_genHarmonic_two_div_mul_add_one :
    (∑' n : ℕ, Harmonic.genHarmonic (n + 1) 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) =
      (riemannZeta 3).re :=
  hasSum_genHarmonic_two_div_mul_add_one.tsum_eq

end Papers.arxiv_2411_11849
