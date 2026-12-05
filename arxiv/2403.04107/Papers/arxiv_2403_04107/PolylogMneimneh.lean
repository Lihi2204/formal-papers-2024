module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ende Pan, Ce Xu, "General Mneimneh-type
   Binomial Sum involving Harmonic Numbers", arXiv:2403.04107, https://arxiv.org/abs/2403.04107.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04107.Defs

import Papers.arxiv_2403_04107.IntegralsAndSums

/-!
# Generating and Alternating Harmonic Mneimneh-Type Sums

Section 4 results, power-harmonic Mneimneh identity, and alternating harmonic specializations from
*General Mneimneh-type Binomial Sum involving Harmonic Numbers* (`arXiv:2403.04107`,
`main.tex`, dated 2024-03-06):

1. Section 4 logarithmic integral steps:
   $\int_0^z t^{n-1} \log(1-t)\,dt$,
   $\sum_{j=1}^n \frac{z^j}{j} = (z^n - 1)\log(1-z) - n\int_0^z t^{n-1}\log(1-t)\,dt$,
   and the parameter-shifted integral representation
   `sum_binom_mul_polylog_sum_eq_integral`.
2. Power-harmonic Mneimneh identity under the nonnegativity hypothesis
   (`theorem_mneimneh_pow_of_nonneg`) and its unrestricted polynomial extension
   (`theorem_mneimneh_pow`) valid for all $x, y, z \in \mathbb{R}$ and $n \in \mathbb{N}$.
3. Alternating harmonic Mneimneh identity (`corollary_mneimneh_altHarmonic`) and its `(p, 1 - p)`
   specialization (`corollary_mneimneh_altHarmonic_case`) for $\bar{H}_k$.

## Main declarations

- `Papers.arxiv_2403_04107.integral_pow_mul_log_one_sub_one`,
  `Papers.arxiv_2403_04107.sum_pow_div_eq_sub_mul_integral`,
  `Papers.arxiv_2403_04107.sum_binom_mul_polylog_sum_eq_integral`: Section 4 integral steps.
- `Papers.arxiv_2403_04107.theorem_mneimneh_pow_of_nonneg`: power-harmonic Mneimneh identity
  under $x / (x + y) \ge 0$, $x + y \ne 0$, $z < 1$, and $1 \le n$.
- `Papers.arxiv_2403_04107.theorem_mneimneh_pow`: unrestricted power-harmonic Mneimneh identity
  for all $x, y, z \in \mathbb{R}$ and $n \in \mathbb{N}$.
- `Papers.arxiv_2403_04107.corollary_mneimneh_altHarmonic`,
  `Papers.arxiv_2403_04107.corollary_mneimneh_altHarmonic_case`: alternating harmonic Mneimneh
  identities.

## Source correspondence

Corresponds to `main.tex` (Section 1 and Section 4):
- Power-harmonic Mneimneh identity (`\label{thm:Mneimneh-type-G}`, `\eqref{equ:Mneimneh-type-G}`,
  lines 248–252) and unrestricted real-parameter conjecture (lines 278–280):
  `theorem_mneimneh_pow_of_nonneg`, `theorem_mneimneh_pow`.
- Alternating harmonic corollary (`\label{cor:Mneimneh-type-AHN}`, `\eqref{equ:Mneimneh-type-AHN}`,
  `\eqref{equ:Mneimneh-type-AHN-case}`, lines 255–268):
  `corollary_mneimneh_altHarmonic`, `corollary_mneimneh_altHarmonic_case`.
- Section 4 proof steps (lines 467–490): `integral_pow_mul_log_one_sub_one`,
  `sum_pow_div_eq_sub_mul_integral`, `sum_binom_mul_polylog_sum_eq_integral`.

## Formalization Notes

None directly contradicted inside these repaired statements; the typographical `x^n` in place of
`z^n` at `main.tex:467` is formalized with a counterexample in `Errata.lean`.
-/

public section

namespace Papers.arxiv_2403_04107

open Filter MeasureTheory Set

/-! ### Section 4 Intermediate Steps and Theorem 1.3 -/

section Section4Pow

/-- Logarithmic integral evaluation for $n \ge 1$ and $z < 1$:
$\int_0^z t^{n - 1} \log(1 - t)\,dt = \frac{1}{n}\left((z^n - 1)\log(1 - z) -
\sum_{j = 1}^n \frac{z^j}{j}\right)$. -/
theorem integral_pow_mul_log_one_sub_one {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : z < 1) :
    ∫ t in (0 : ℝ)..z, t ^ (n - 1) * Real.log (1 - t) =
      (1 / (n : ℝ)) *
        ((z ^ n - 1) * Real.log (1 - z) - ∑ j ∈ Finset.Icc 1 n, z ^ j / (j : ℝ)) := by
  have h1 := integral_zero_to_x_pow_mul_log_one_sub hn le_rfl hz
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul, Finset.sum_range_one,
    pow_zero, Nat.choose_zero_right, Nat.sub_zero, weightedMhssUnit_zero_right,
    List.replicate_zero, mhss_nil, Nat.factorial_zero] at h1
  have hw1 : weightedMhssUnit n 1 z = ∑ j ∈ Finset.Icc 1 n, z ^ j / (j : ℝ) := by
    rw [weightedMhssUnit_succ_right]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [weightedMhssUnit_zero_right]
  rw [hw1] at h1
  rw [h1]
  ring

/-- Finite power-harmonic sum identity for $n \ge 1$ and $z < 1$:
$\sum_{j = 1}^n \frac{z^j}{j} = (z^n - 1)\log(1 - z) -
n \int_0^z t^{n - 1} \log(1 - t)\,dt$. -/
theorem sum_pow_div_eq_sub_mul_integral {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : z < 1) :
    ∑ j ∈ Finset.Icc 1 n, z ^ j / (j : ℝ) =
      (z ^ n - 1) * Real.log (1 - z) -
        (n : ℝ) * ∫ t in (0 : ℝ)..z, t ^ (n - 1) * Real.log (1 - t) := by
  have h := integral_pow_mul_log_one_sub_one hn hz
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hmul := congrArg ((n : ℝ) * ·) h
  rw [← mul_assoc, mul_one_div_cancel hn_ne, one_mul] at hmul
  linarith

/-- Shifted logarithmic integral representation for power-harmonic binomial sums: for
$x, y \in \mathbb{R}$ with $x / (x + y) > 0$, $z < 1$, and $n \ge 1$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \sum_{j=1}^k \frac{z^j}{j} =
-\log\!\left(\frac{x + y}{x}\right)((x z + y)^n - y^n)
+ \log(1 - z)((x z + y)^n - (x + y)^n)
- n (x + y)^n \int_{y/(x+y)}^{(x z + y)/(x + y)} v^{n-1} \log(1 - v)\,dv$. -/
theorem sum_binom_mul_polylog_sum_eq_integral (x y z : ℝ) (n : ℕ)
    (hx : 0 < x / (x + y)) (hz : z < 1) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * y ^ (n - k) * (n.choose k : ℝ) * ∑ j ∈ Finset.Icc 1 k, z ^ j / (j : ℝ) =
      -Real.log ((x + y) / x) * ((x * z + y) ^ n - y ^ n) +
        Real.log (1 - z) * ((x * z + y) ^ n - (x + y) ^ n) -
        (n : ℝ) * (x + y) ^ n *
          ∫ v in (y / (x + y))..((x * z + y) / (x + y)), v ^ (n - 1) * Real.log (1 - v) := by
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hx
    exact lt_irrefl 0 hx
  have hxy_ne : x + y ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hx
    exact lt_irrefl 0 hx
  let r : ℝ := x / (x + y)
  let a : ℝ := y / (x + y)
  let b : ℝ := (x * z + y) / (x + y)
  have hr_pos : 0 < r := hx
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hra : r + a = 1 := by dsimp only [r, a]; rw [← add_div, div_self hxy_ne]
  have h1z : 0 < 1 - z := sub_pos.mpr hz
  have hb_lt : b < 1 := by
    have hdiff : 1 - b = r * (1 - z) := by
      dsimp only [b, r]
      field_simp [hxy_ne]
      ring
    linarith [mul_pos hr_pos h1z]
  have ha_lt : a < 1 := by linarith
  have hdrop0 :
      (∑ k ∈ Finset.range (n + 1),
          x ^ k * y ^ (n - k) * (n.choose k : ℝ) * ∑ j ∈ Finset.Icc 1 k, z ^ j / (j : ℝ)) =
        ∑ m ∈ Finset.range n,
          x ^ (m + 1) * y ^ (n - (m + 1)) * (n.choose (m + 1) : ℝ) *
            ∑ j ∈ Finset.Icc 1 (m + 1), z ^ j / (j : ℝ) := by
    rw [Finset.sum_range_succ']
    simp
  have hstep1 :
      (∑ m ∈ Finset.range n,
          x ^ (m + 1) * y ^ (n - (m + 1)) * (n.choose (m + 1) : ℝ) *
            ∑ j ∈ Finset.Icc 1 (m + 1), z ^ j / (j : ℝ)) =
        Real.log (1 - z) * ((x * z + y) ^ n - (x + y) ^ n) -
          (n : ℝ) * x * ∫ t in (0 : ℝ)..z, Real.log (1 - t) * (x * t + y) ^ (n - 1) := by
    have hsplit_term : ∀ m ∈ Finset.range n,
        x ^ (m + 1) * y ^ (n - (m + 1)) * (n.choose (m + 1) : ℝ) *
            ∑ j ∈ Finset.Icc 1 (m + 1), z ^ j / (j : ℝ) =
          Real.log (1 - z) *
              ((n.choose (m + 1) : ℝ) * (x * z) ^ (m + 1) * y ^ (n - (m + 1)) -
                (n.choose (m + 1) : ℝ) * x ^ (m + 1) * y ^ (n - (m + 1))) -
            ∫ t in (0 : ℝ)..z,
              (x ^ (m + 1) * y ^ (n - (m + 1)) * (n.choose (m + 1) : ℝ) *
                ((m + 1 : ℕ) : ℝ)) * (t ^ m * Real.log (1 - t)) := by
      intro m _
      have hpow_z := sum_pow_div_eq_sub_mul_integral (Nat.succ_pos m) hz
      rw [Nat.succ_sub_one] at hpow_z
      rw [hpow_z, mul_sub, intervalIntegral.integral_const_mul, mul_pow,
        show m.succ = m + 1 from rfl]
      push_cast
      ring
    have hint_m : ∀ m ∈ Finset.range n,
        IntervalIntegrable (fun t : ℝ ↦
          (x ^ (m + 1) * y ^ (n - (m + 1)) * (n.choose (m + 1) : ℝ) *
            ((m + 1 : ℕ) : ℝ)) * (t ^ m * Real.log (1 - t))) volume 0 z := by
      intro m _
      have h0 := intervalIntegrable_pow_mul_log_one_sub_of_lt_one (n := m + 1) (m := 1)
        (Nat.succ_pos m) hz
      simp only [Nat.add_sub_cancel, pow_one] at h0
      exact h0.const_mul _
    rw [Finset.sum_congr rfl hsplit_term, Finset.sum_sub_distrib,
      ← intervalIntegral.integral_finsetSum hint_m]
    have hbin1 :
        (∑ m ∈ Finset.range n,
            Real.log (1 - z) *
              ((n.choose (m + 1) : ℝ) * (x * z) ^ (m + 1) * y ^ (n - (m + 1)) -
                (n.choose (m + 1) : ℝ) * x ^ (m + 1) * y ^ (n - (m + 1)))) =
          Real.log (1 - z) * ((x * z + y) ^ n - (x + y) ^ n) := by
      rw [← Finset.mul_sum]
      congr 1
      have hxz : (x * z + y) ^ n = y ^ n +
          ∑ m ∈ Finset.range n,
            (n.choose (m + 1) : ℝ) * (x * z) ^ (m + 1) * y ^ (n - (m + 1)) := by
        rw [add_pow, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        rw [add_comm]
        congr 1
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      have hxy_pow : (x + y) ^ n = y ^ n +
          ∑ m ∈ Finset.range n,
            (n.choose (m + 1) : ℝ) * x ^ (m + 1) * y ^ (n - (m + 1)) := by
        rw [add_pow, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        rw [add_comm]
        congr 1
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [Finset.sum_sub_distrib]
      linarith
    have hsum_fn : ∀ t : ℝ,
        (∑ m ∈ Finset.range n,
            (x ^ (m + 1) * y ^ (n - (m + 1)) * (n.choose (m + 1) : ℝ) *
              ((m + 1 : ℕ) : ℝ)) * (t ^ m * Real.log (1 - t))) =
          ((n : ℝ) * x) * (Real.log (1 - t) * (x * t + y) ^ (n - 1)) := by
      intro t
      have hbin : (x * t + y) ^ (n - 1) =
          ∑ m ∈ Finset.range n, (x * t) ^ m * y ^ (n - 1 - m) * ((n - 1).choose m : ℝ) := by
        rw [add_pow, Nat.sub_add_cancel hn]
      rw [hbin, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hch_nat : n * (n - 1).choose m = n.choose (m + 1) * (m + 1) := by
        have h := Nat.add_one_mul_choose_eq (n - 1) m
        rwa [Nat.sub_add_cancel hn] at h
      have hchR : (n : ℝ) * ((n - 1).choose m : ℝ) =
          (n.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hch_nat
      have hsub_eq : n - (m + 1) = n - 1 - m := by omega
      rw [hsub_eq, mul_pow, pow_succ']
      linear_combination -(Real.log (1 - t) * (x * x ^ m) * t ^ m * y ^ (n - 1 - m)) * hchR
    rw [hbin1]
    simp_rw [hsum_fn, intervalIntegral.integral_const_mul]
  let v : ℝ → ℝ := fun t ↦ r * t + a
  have hv_lin : ∀ t : ℝ, x * t + y = (x + y) * v t := by
    intro t
    dsimp only [v, r, a]
    field_simp
  have hv_one_sub : ∀ t : ℝ, 1 - v t = r * (1 - t) := by
    intro t
    dsimp only [v]
    linarith [hra]
  have hlog_eq : ∀ t ∈ Set.uIcc (0 : ℝ) z,
      Real.log (1 - t) = Real.log ((x + y) / x) + Real.log (1 - v t) := by
    intro t ht
    have ht1 : 0 < 1 - t := by
      have hmax : max 0 z < 1 := max_lt zero_lt_one hz
      linarith [ht.2]
    have hpos1 : 0 < (x + y) / x := by
      rw [← inv_div]
      exact inv_pos.mpr hr_pos
    have hpos2 : 0 < 1 - v t := by rw [hv_one_sub]; exact mul_pos hr_pos ht1
    have hprod : ((x + y) / x) * (1 - v t) = 1 - t := by
      rw [hv_one_sub]
      dsimp only [r]
      field_simp [hx_ne, hxy_ne]
    rw [← Real.log_mul hpos1.ne' hpos2.ne', hprod]
  have hv_int : IntervalIntegrable (fun t : ℝ ↦ v t ^ (n - 1) * Real.log (1 - v t)) volume 0 z := by
    have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (n - 1) * Real.log (1 - u)) volume a b := by
      have ha1 := intervalIntegrable_pow_mul_log_one_sub_of_lt_one (m := 1) hn ha_lt
      have hb1 := intervalIntegrable_pow_mul_log_one_sub_of_lt_one (m := 1) hn hb_lt
      simpa only [pow_one] using ha1.symm.trans hb1
    have h2 : IntervalIntegrable
        (fun u : ℝ ↦ (u + a) ^ (n - 1) * Real.log (1 - (u + a))) volume 0 (b - a) := by
      simpa only [sub_self] using h1.comp_add_right a
    have h3 := h2.comp_mul_left (c := r)
    have hba : (b - a) / r = z := by
      dsimp only [a, b, r]
      field_simp [hx_ne, hxy_ne]
      ring
    simpa only [zero_div, hba, v] using h3
  have hterm1_int : IntervalIntegrable
      (fun t : ℝ ↦ (x + y) ^ (n - 1) * Real.log ((x + y) / x) * v t ^ (n - 1)) volume 0 z :=
    (((continuous_pow (n - 1)).comp
      ((continuous_const.mul continuous_id).add continuous_const)).continuousOn.intervalIntegrable
      ).const_mul _
  have hterm2_int : IntervalIntegrable
      (fun t : ℝ ↦ (x + y) ^ (n - 1) * (v t ^ (n - 1) * Real.log (1 - v t))) volume 0 z :=
    hv_int.const_mul _
  have hint_expand :
      (∫ t in (0 : ℝ)..z, Real.log (1 - t) * (x * t + y) ^ (n - 1)) =
        (∫ t in (0 : ℝ)..z, (x + y) ^ (n - 1) * Real.log ((x + y) / x) * v t ^ (n - 1)) +
          ∫ t in (0 : ℝ)..z, (x + y) ^ (n - 1) * (v t ^ (n - 1) * Real.log (1 - v t)) := by
    rw [← intervalIntegral.integral_add hterm1_int hterm2_int]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [hlog_eq t ht, hv_lin, mul_pow]
    ring
  have hv_pow_eval :
      (∫ t in (0 : ℝ)..z, v t ^ (n - 1)) = r⁻¹ * (((b ^ n - a ^ n) / (n : ℝ))) := by
    have hcomp := intervalIntegral.integral_comp_mul_add
      (fun u : ℝ ↦ u ^ (n - 1)) (a := (0 : ℝ)) (b := z) hr_ne a
    have hrz : r * z + a = b := by
      dsimp only [r, a, b]
      field_simp [hxy_ne]
    simp only [mul_zero, zero_add, hrz, smul_eq_mul] at hcomp
    rw [show (fun t : ℝ ↦ v t ^ (n - 1)) = fun t : ℝ ↦ (r * t + a) ^ (n - 1) from rfl, hcomp]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hderiv : ∀ u ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ ↦ s ^ n / (n : ℝ)) (u ^ (n - 1)) u := by
      intro u _
      refine ((hasDerivAt_pow n u).div_const (n : ℝ)).congr_deriv ?_
      rw [mul_div_cancel_left₀ _ hn_ne]
    have hint_pow : IntervalIntegrable (fun u : ℝ ↦ u ^ (n - 1)) volume a b :=
      ((continuous_pow (n - 1)).continuousOn).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_pow, sub_div]
  have hv_log_eval :
      (∫ t in (0 : ℝ)..z, v t ^ (n - 1) * Real.log (1 - v t)) =
        r⁻¹ * ∫ u in a..b, u ^ (n - 1) * Real.log (1 - u) := by
    have hcomp := intervalIntegral.integral_comp_mul_add
      (fun u : ℝ ↦ u ^ (n - 1) * Real.log (1 - u)) (a := (0 : ℝ)) (b := z) hr_ne a
    have hrz : r * z + a = b := by
      dsimp only [r, a, b]
      field_simp [hxy_ne]
    simp only [mul_zero, zero_add, hrz, smul_eq_mul] at hcomp
    exact hcomp
  have hpow_xy : (x + y) ^ (n - 1) * (x + y) = (x + y) ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hxr : x * (x + y) ^ (n - 1) * r⁻¹ = (x + y) ^ n := by
    dsimp only [r]
    rw [inv_div]
    field_simp [hx_ne]
    rw [mul_comm, hpow_xy]
  have hpow_ba : (x + y) ^ n * (b ^ n - a ^ n) = (x * z + y) ^ n - y ^ n := by
    dsimp only [a, b]
    rw [mul_sub, div_pow, div_pow, mul_div_cancel₀ _ (pow_ne_zero n hxy_ne),
      mul_div_cancel₀ _ (pow_ne_zero n hxy_ne)]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [hdrop0, hstep1, hint_expand, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hv_pow_eval, hv_log_eval]
  have hterm1_simp :
      (n : ℝ) * x * ((x + y) ^ (n - 1) * Real.log ((x + y) / x) *
          (r⁻¹ * ((b ^ n - a ^ n) / (n : ℝ)))) =
        Real.log ((x + y) / x) * ((x * z + y) ^ n - y ^ n) := by
    calc (n : ℝ) * x * ((x + y) ^ (n - 1) * Real.log ((x + y) / x) *
            (r⁻¹ * ((b ^ n - a ^ n) / (n : ℝ))))
        = ((n : ℝ) / (n : ℝ)) * Real.log ((x + y) / x) *
            ((x * (x + y) ^ (n - 1) * r⁻¹) * (b ^ n - a ^ n)) := by ring
      _ = Real.log ((x + y) / x) * ((x * z + y) ^ n - y ^ n) := by
          rw [div_self hn_ne, one_mul, hxr, hpow_ba]
  have hterm2_simp :
      (n : ℝ) * x * ((x + y) ^ (n - 1) * (r⁻¹ * ∫ u in a..b, u ^ (n - 1) * Real.log (1 - u))) =
        (n : ℝ) * (x + y) ^ n * ∫ u in a..b, u ^ (n - 1) * Real.log (1 - u) := by
    calc (n : ℝ) * x * ((x + y) ^ (n - 1) *
            (r⁻¹ * ∫ u in a..b, u ^ (n - 1) * Real.log (1 - u)))
        = (n : ℝ) * (x * (x + y) ^ (n - 1) * r⁻¹) *
            ∫ u in a..b, u ^ (n - 1) * Real.log (1 - u) := by ring
      _ = (n : ℝ) * (x + y) ^ n * ∫ u in a..b, u ^ (n - 1) * Real.log (1 - u) := by rw [hxr]
  rw [mul_add, hterm1_simp, hterm2_simp]
  dsimp only [a, b]
  ring

/-- Power-harmonic Mneimneh identity under the nonnegativity condition: for $x, y \in \mathbb{R}$
with $x + y \ne 0$, $x / (x + y) \ge 0$, $z < 1$, and $n \ge 1$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \sum_{j=1}^k \frac{z^j}{j} =
\sum_{j=1}^n \frac{(y + z x)^j - y^j}{j} (x + y)^{n - j}$. -/
theorem theorem_mneimneh_pow_of_nonneg (x y z : ℝ) (n : ℕ)
    (hxy : x + y ≠ 0) (hx : 0 ≤ x / (x + y)) (hz : z < 1) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * y ^ (n - k) * (n.choose k : ℝ) * ∑ j ∈ Finset.Icc 1 k, z ^ j / (j : ℝ) =
      ∑ j ∈ Finset.Icc 1 n, ((y + z * x) ^ j - y ^ j) / (j : ℝ) * (x + y) ^ (n - j) := by
  rcases hx.eq_or_lt with hx0 | hx_pos
  · have hx_zero : x = 0 := by
      cases div_eq_zero_iff.mp hx0.symm with
      | inl h => exact h
      | inr h => exact absurd h hxy
    subst hx_zero
    have hlhs :
        (∑ k ∈ Finset.range (n + 1),
            (0 : ℝ) ^ k * y ^ (n - k) * (n.choose k : ℝ) *
              ∑ j ∈ Finset.Icc 1 k, z ^ j / (j : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      cases k with
      | zero => simp
      | succ k => simp
    have hrhs :
        (∑ j ∈ Finset.Icc 1 n, ((y + z * (0 : ℝ)) ^ j - y ^ j) / (j : ℝ) *
            ((0 : ℝ) + y) ^ (n - j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp
    rw [hlhs, hrhs]
  · have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hx_pos
      exact lt_irrefl 0 hx_pos
    let a : ℝ := y / (x + y)
    let b : ℝ := (x * z + y) / (x + y)
    have hr_pos : 0 < x / (x + y) := hx_pos
    have h1z : 0 < 1 - z := sub_pos.mpr hz
    have hb_lt : b < 1 := by
      have hdiff : 1 - b = (x / (x + y)) * (1 - z) := by
        dsimp only [b]
        field_simp [hxy]
        ring
      linarith [mul_pos hr_pos h1z]
    have ha_lt : a < 1 := by
      have hdiff : 1 - a = x / (x + y) := by
        dsimp only [a]
        field_simp [hxy]
        ring
      linarith
    have hint_split :
        (∫ v in a..b, v ^ (n - 1) * Real.log (1 - v)) =
          (∫ v in (0 : ℝ)..b, v ^ (n - 1) * Real.log (1 - v)) -
            ∫ v in (0 : ℝ)..a, v ^ (n - 1) * Real.log (1 - v) := by
      have hba := intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_pow_mul_log_one_sub_of_lt_one (m := 1) hn hb_lt)
        (intervalIntegrable_pow_mul_log_one_sub_of_lt_one (m := 1) hn ha_lt)
      simpa only [pow_one] using hba.symm
    have h0b := integral_pow_mul_log_one_sub_one hn hb_lt
    have h0a := integral_pow_mul_log_one_sub_one hn ha_lt
    have hlog_1b : Real.log (1 - b) = Real.log (1 - z) - Real.log ((x + y) / x) := by
      have hpos1 : 0 < (x + y) / x := by
        rw [← inv_div]
        exact inv_pos.mpr hr_pos
      have h1b : 1 - b = (1 - z) / ((x + y) / x) := by
        dsimp only [b]
        field_simp [hx_ne, hxy]
        ring
      rw [h1b, Real.log_div h1z.ne' hpos1.ne']
    have hlog_1a : Real.log (1 - a) = -Real.log ((x + y) / x) := by
      have hpos1 : 0 < (x + y) / x := by
        rw [← inv_div]
        exact inv_pos.mpr hr_pos
      have h1a : 1 - a = ((x + y) / x)⁻¹ := by
        dsimp only [a]
        field_simp [hx_ne, hxy]
        ring
      rw [h1a, Real.log_inv]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hpow_xy_b : (x + y) ^ n * (b ^ n - 1) = (x * z + y) ^ n - (x + y) ^ n := by
      dsimp only [b]
      rw [mul_sub, div_pow, mul_div_cancel₀ _ (pow_ne_zero n hxy), mul_one]
    have hpow_xy_a : (x + y) ^ n * (a ^ n - 1) = y ^ n - (x + y) ^ n := by
      dsimp only [a]
      rw [mul_sub, div_pow, mul_div_cancel₀ _ (pow_ne_zero n hxy), mul_one]
    rw [sum_binom_mul_polylog_sum_eq_integral x y z n hx_pos hz hn, hint_split, h0b, h0a]
    have hsum_sub :
        (∑ j ∈ Finset.Icc 1 n, b ^ j / (j : ℝ)) - ∑ j ∈ Finset.Icc 1 n, a ^ j / (j : ℝ) =
          ∑ j ∈ Finset.Icc 1 n, (b ^ j - a ^ j) / (j : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_div]
    have hn_mul : (n : ℝ) * (x + y) ^ n *
        ((1 / (n : ℝ)) *
            ((b ^ n - 1) * Real.log (1 - b) - ∑ j ∈ Finset.Icc 1 n, b ^ j / (j : ℝ)) -
          (1 / (n : ℝ)) *
            ((a ^ n - 1) * Real.log (1 - a) - ∑ j ∈ Finset.Icc 1 n, a ^ j / (j : ℝ))) =
        ((x + y) ^ n * (b ^ n - 1)) * Real.log (1 - b) -
          ((x + y) ^ n * (a ^ n - 1)) * Real.log (1 - a) -
          (x + y) ^ n * ∑ j ∈ Finset.Icc 1 n, (b ^ j - a ^ j) / (j : ℝ) := by
      rw [← hsum_sub]
      calc (n : ℝ) * (x + y) ^ n *
            ((1 / (n : ℝ)) *
                ((b ^ n - 1) * Real.log (1 - b) - ∑ j ∈ Finset.Icc 1 n, b ^ j / (j : ℝ)) -
              (1 / (n : ℝ)) *
                ((a ^ n - 1) * Real.log (1 - a) - ∑ j ∈ Finset.Icc 1 n, a ^ j / (j : ℝ)))
          = ((n : ℝ) * (1 / (n : ℝ))) *
              (((x + y) ^ n * (b ^ n - 1)) * Real.log (1 - b) -
                ((x + y) ^ n * (a ^ n - 1)) * Real.log (1 - a) -
                (x + y) ^ n * ((∑ j ∈ Finset.Icc 1 n, b ^ j / (j : ℝ)) -
                  ∑ j ∈ Finset.Icc 1 n, a ^ j / (j : ℝ))) := by ring
        _ = ((x + y) ^ n * (b ^ n - 1)) * Real.log (1 - b) -
              ((x + y) ^ n * (a ^ n - 1)) * Real.log (1 - a) -
              (x + y) ^ n * ((∑ j ∈ Finset.Icc 1 n, b ^ j / (j : ℝ)) -
                ∑ j ∈ Finset.Icc 1 n, a ^ j / (j : ℝ)) := by
            rw [mul_one_div_cancel hn_ne, one_mul]
    have hmain :
        -Real.log ((x + y) / x) * ((x * z + y) ^ n - y ^ n) +
            Real.log (1 - z) * ((x * z + y) ^ n - (x + y) ^ n) -
            (n : ℝ) * (x + y) ^ n *
              ((1 / (n : ℝ)) *
                  ((b ^ n - 1) * Real.log (1 - b) - ∑ j ∈ Finset.Icc 1 n, b ^ j / (j : ℝ)) -
                (1 / (n : ℝ)) *
                  ((a ^ n - 1) * Real.log (1 - a) - ∑ j ∈ Finset.Icc 1 n, a ^ j / (j : ℝ))) =
          (x + y) ^ n * ∑ j ∈ Finset.Icc 1 n, (b ^ j - a ^ j) / (j : ℝ) := by
      rw [hn_mul, hpow_xy_b, hpow_xy_a, hlog_1b, hlog_1a]
      ring
    rw [hmain, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hpow_j : (x + y) ^ n = (x + y) ^ (n - j) * (x + y) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjn]
    have hpow_j_ne : (x + y) ^ j ≠ 0 := pow_ne_zero j hxy
    dsimp only [a, b]
    rw [div_pow, div_pow, hpow_j]
    have hcomm : y + z * x = x * z + y := by ring
    rw [hcomm]
    field_simp [hpow_j_ne]

/-- Unrestricted power-harmonic Mneimneh identity valid for all $x, y, z \in \mathbb{R}$ and
$n \in \mathbb{N}$:
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \sum_{j=1}^k \frac{z^j}{j} =
\sum_{j=1}^n \frac{(y + z x)^j - y^j}{j} (x + y)^{n - j}$. -/
theorem theorem_mneimneh_pow (x y z : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * y ^ (n - k) * (n.choose k : ℝ) * ∑ j ∈ Finset.Icc 1 k, z ^ j / (j : ℝ) =
      ∑ j ∈ Finset.Icc 1 n, ((y + z * x) ^ j - y ^ j) / (j : ℝ) * (x + y) ^ (n - j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hxy_pos_z : ∀ a b t : ℝ, 0 < a → 0 < b → t < 1 →
        ∑ k ∈ Finset.range (n + 1),
            a ^ k * b ^ (n - k) * (n.choose k : ℝ) * ∑ j ∈ Finset.Icc 1 k, t ^ j / (j : ℝ) =
          ∑ j ∈ Finset.Icc 1 n, ((b + t * a) ^ j - b ^ j) / (j : ℝ) * (a + b) ^ (n - j) := by
      intro a b t ha hb ht
      exact theorem_mneimneh_pow_of_nonneg a b t n (by positivity) (by positivity) ht hn
    have hxy_pos : ∀ a b t : ℝ, 0 < a → 0 < b →
        ∑ k ∈ Finset.range (n + 1),
            a ^ k * b ^ (n - k) * (n.choose k : ℝ) * ∑ j ∈ Finset.Icc 1 k, t ^ j / (j : ℝ) =
          ∑ j ∈ Finset.Icc 1 n, ((b + t * a) ^ j - b ^ j) / (j : ℝ) * (a + b) ^ (n - j) := by
      intro a b t ha hb
      let P : Polynomial ℝ :=
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (a ^ k * b ^ (n - k) * (n.choose k : ℝ)) *
            ∑ j ∈ Finset.Icc 1 k, Polynomial.C (1 / (j : ℝ)) * Polynomial.X ^ j
      let Q : Polynomial ℝ :=
        ∑ j ∈ Finset.Icc 1 n,
          Polynomial.C ((1 / (j : ℝ)) * (a + b) ^ (n - j)) *
            ((Polynomial.C b + Polynomial.C a * Polynomial.X) ^ j - Polynomial.C (b ^ j))
      have hP : ∀ u : ℝ, P.eval u =
          ∑ k ∈ Finset.range (n + 1),
            a ^ k * b ^ (n - k) * (n.choose k : ℝ) * ∑ j ∈ Finset.Icc 1 k, u ^ j / (j : ℝ) := by
        intro u
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hQ : ∀ u : ℝ, Q.eval u =
          ∑ j ∈ Finset.Icc 1 n, ((b + u * a) ^ j - b ^ j) / (j : ℝ) * (a + b) ^ (n - j) := by
        intro u
        simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have heq : P = Q := by
        refine Polynomial.eq_of_infinite_eval_eq P Q ((Set.Iio_infinite (1 : ℝ)).mono ?_)
        intro u hu
        rw [Set.mem_ofPred_eq, hP u, hQ u]
        exact hxy_pos_z a b u ha hb hu
      have heval := congrArg (Polynomial.eval t) heq
      rwa [hP t, hQ t] at heval
    have hy_pos : ∀ a b : ℝ, 0 < b →
        ∑ k ∈ Finset.range (n + 1),
            a ^ k * b ^ (n - k) * (n.choose k : ℝ) * ∑ j ∈ Finset.Icc 1 k, z ^ j / (j : ℝ) =
          ∑ j ∈ Finset.Icc 1 n, ((b + z * a) ^ j - b ^ j) / (j : ℝ) * (a + b) ^ (n - j) := by
      intro a b hb
      let c : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * ∑ j ∈ Finset.Icc 1 k, z ^ j / (j : ℝ)
      let P : Polynomial ℝ :=
        ∑ k ∈ Finset.range (n + 1), Polynomial.C (b ^ (n - k) * c k) * Polynomial.X ^ k
      let Q : Polynomial ℝ :=
        ∑ j ∈ Finset.Icc 1 n,
          Polynomial.C (1 / (j : ℝ)) *
            ((Polynomial.C b + Polynomial.C z * Polynomial.X) ^ j - Polynomial.C (b ^ j)) *
            (Polynomial.X + Polynomial.C b) ^ (n - j)
      have hP : ∀ u : ℝ, P.eval u =
          ∑ k ∈ Finset.range (n + 1),
            u ^ k * b ^ (n - k) * (n.choose k : ℝ) * ∑ j ∈ Finset.Icc 1 k, z ^ j / (j : ℝ) := by
        intro u
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, c]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      have hQ : ∀ u : ℝ, Q.eval u =
          ∑ j ∈ Finset.Icc 1 n, ((b + z * u) ^ j - b ^ j) / (j : ℝ) * (u + b) ^ (n - j) := by
        intro u
        simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have heq : P = Q := by
        refine Polynomial.eq_of_infinite_eval_eq P Q ((Set.Ioi_infinite (0 : ℝ)).mono ?_)
        intro u hu
        rw [Set.mem_ofPred_eq, hP u, hQ u]
        exact hxy_pos u b z hu hb
      have heval := congrArg (Polynomial.eval a) heq
      rwa [hP a, hQ a] at heval
    let c : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * ∑ j ∈ Finset.Icc 1 k, z ^ j / (j : ℝ)
    let P' : Polynomial ℝ :=
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (x ^ k * c k) * Polynomial.X ^ (n - k)
    let Q' : Polynomial ℝ :=
      ∑ j ∈ Finset.Icc 1 n,
        Polynomial.C (1 / (j : ℝ)) *
          ((Polynomial.X + Polynomial.C (z * x)) ^ j - Polynomial.X ^ j) *
          (Polynomial.C x + Polynomial.X) ^ (n - j)
    have hP' : ∀ v : ℝ, P'.eval v =
        ∑ k ∈ Finset.range (n + 1),
          x ^ k * v ^ (n - k) * (n.choose k : ℝ) * ∑ j ∈ Finset.Icc 1 k, z ^ j / (j : ℝ) := by
      intro v
      simp only [P', Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, c]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hQ' : ∀ v : ℝ, Q'.eval v =
        ∑ j ∈ Finset.Icc 1 n, ((v + z * x) ^ j - v ^ j) / (j : ℝ) * (x + v) ^ (n - j) := by
      intro v
      simp only [Q', Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have heq' : P' = Q' := by
      refine Polynomial.eq_of_infinite_eval_eq P' Q' ((Set.Ioi_infinite (0 : ℝ)).mono ?_)
      intro v hv
      rw [Set.mem_ofPred_eq, hP' v, hQ' v]
      exact hy_pos x v hv
    have heval' := congrArg (Polynomial.eval y) heq'
    rwa [hP' y, hQ' y] at heval'

end Section4Pow

/-! ### Alternating Harmonic Mneimneh Identities -/

section AltHarmonicMneimneh

/-- Alternating harmonic Mneimneh identity for all $x, y \in \mathbb{R}$ and $n \in \mathbb{N}$:
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \bar{H}_k =
\sum_{j=1}^n \frac{y^j - (y - x)^j}{j} (x + y)^{n - j}$. -/
theorem corollary_mneimneh_altHarmonic (x y : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * y ^ (n - k) * (n.choose k : ℝ) * (altHarmonic k : ℝ) =
      ∑ j ∈ Finset.Icc 1 n, (y ^ j - (y - x) ^ j) / (j : ℝ) * (x + y) ^ (n - j) := by
  have h := theorem_mneimneh_pow x y (-1) n
  have hlhs :
      (∑ k ∈ Finset.range (n + 1),
          x ^ k * y ^ (n - k) * (n.choose k : ℝ) * (altHarmonic k : ℝ)) =
        -∑ k ∈ Finset.range (n + 1),
          x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
            ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ j / (j : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [altHarmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hsign : ((-1 : ℝ) ^ j) = -((-1 : ℝ) ^ (j - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ]
      ring
    simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
    rw [hsign]
    ring
  rw [hlhs, h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : y + (-1 : ℝ) * x = y - x := by ring
  rw [hsub]
  ring

/-- Alternating harmonic specialization at $(x, y) = (p, 1 - p)$ for all $p \in \mathbb{R}$ and
$n \in \mathbb{N}$:
$\sum_{k=0}^n \bar{H}_k \binom{n}{k} p^k (1 - p)^{n-k} =
\sum_{j=1}^n \frac{(1 - p)^j - (1 - 2 p)^j}{j}$. -/
theorem corollary_mneimneh_altHarmonic_case (p : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (altHarmonic k : ℝ) * (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) =
      ∑ j ∈ Finset.Icc 1 n, ((1 - p) ^ j - (1 - 2 * p) ^ j) / (j : ℝ) := by
  have h := corollary_mneimneh_altHarmonic p (1 - p) n
  have h1 :
      (∑ k ∈ Finset.range (n + 1),
          (altHarmonic k : ℝ) * (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) =
        ∑ k ∈ Finset.range (n + 1),
          p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) * (altHarmonic k : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [h1, h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : p + (1 - p) = 1 := by ring
  have hdiff : (1 - p) - p = 1 - 2 * p := by ring
  rw [hsum, one_pow, mul_one, hdiff]

end AltHarmonicMneimneh

end Papers.arxiv_2403_04107

end
