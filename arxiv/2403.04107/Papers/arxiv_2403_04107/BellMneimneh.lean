module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ende Pan, Ce Xu, "General Mneimneh-type
   Binomial Sum involving Harmonic Numbers", arXiv:2403.04107v2, https://arxiv.org/abs/2403.04107.
   Original paper copyright (c) 2024 Ende Pan, Ce Xu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04107.Defs

import Papers.arxiv_2403_04107.IntegralsAndSums

/-!
# General Mneimneh-Type Binomial Sums Involving Harmonic Bell Numbers

Section 3 proof and Theorem 1.1 (with its polynomial extension and classical specializations) from
*General Mneimneh-type Binomial Sum involving Harmonic Numbers* (`arXiv:2403.04107v2`,
`main.tex`, dated 2024-03-06):

1. Section 3 integral derivation transforming the binomial harmonic Bell sum into a combination of
   shifted logarithmic integrals (`sum_binom_mul_harmonicBell_eq_integral`), and thence into a
   difference of unweighted and weighted repeated-unit multiple harmonic star sums
   (`sum_binom_mul_harmonicBell_eq_mhss_sub`).
2. Shifted antitone-tuple grouping evaluating
   $\zeta_n^\star(\{1\}_p) - \zeta_n^\star(\{1\}_p; z)$ in terms of harmonic Bell numbers and
   unsigned Stirling numbers of the first kind (`mhss_sub_weightedMhssUnit_eq_shifted_sum`).
3. Theorem 1.1 under the source nonnegativity hypothesis (`theorem_mneimneh_bell_of_nonneg`), its
   denominator-free polynomial extension across all `x, y : ℝ` (`theorem_mneimneh_bell_poly`,
   settling the Theorem 1.1 half of Conjecture 1.6), and the unrestricted nonzero-sum form
   (`theorem_mneimneh_bell`).
4. Classical and quadratic Mneimneh specializations for $p = 1$ and $p = 2$
   (`mneimneh_generalized_identity`, `mneimneh_generalized_identity_poly`, `mneimneh_identity`,
   `mneimneh_bell_two_eq`, `mneimneh_bell_two_poly`).

## Main declarations

- `Papers.arxiv_2403_04107.sum_binom_mul_harmonicBell_eq_integral`: Section 3 integral
  representation.
- `Papers.arxiv_2403_04107.sum_binom_mul_harmonicBell_eq_mhss_sub`: Section 3 MHSS reduction.
- `Papers.arxiv_2403_04107.mhss_sub_weightedMhssUnit_eq_shifted_sum`: Section 3 shifted-sum
  evaluation of $\zeta_n^\star(\{1\}_p) - \zeta_n^\star(\{1\}_p; z)$.
- `Papers.arxiv_2403_04107.theorem_mneimneh_bell_of_nonneg`: general Mneimneh-type identity under
  $x / (x + y) \ge 0$ and $n, p \ge 1$.
- `Papers.arxiv_2403_04107.theorem_mneimneh_bell_poly`: denominator-free polynomial extension
  valid for all $x, y \in \mathbb{R}$, $n \in \mathbb{N}$, and $p \ge 1$.
- `Papers.arxiv_2403_04107.theorem_mneimneh_bell`: general Mneimneh-type identity for all
  $x, y \in \mathbb{R}$ with $x + y \ne 0$, $n \in \mathbb{N}$, and $p \ge 1$.
- `Papers.arxiv_2403_04107.mneimneh_generalized_identity`,
  `Papers.arxiv_2403_04107.mneimneh_generalized_identity_poly`: Campbell's generalized Mneimneh
  identity ($p = 1$).
- `Papers.arxiv_2403_04107.mneimneh_identity`: Mneimneh's classical harmonic binomial identity
  for any $p \in \mathbb{R}$.
- `Papers.arxiv_2403_04107.mneimneh_bell_two_eq`,
  `Papers.arxiv_2403_04107.mneimneh_bell_two_poly`: second-order harmonic Bell binomial identity
  ($p = 2$).

## Source correspondence

Corresponds to `main.tex` (Section 1 and Section 3):
- Mneimneh's identity (equation (1.1)): `mneimneh_identity`.
- Campbell's generalized Mneimneh identity (equation (1.2)):
  `mneimneh_generalized_identity`, `mneimneh_generalized_identity_poly`.
- Theorem 1.1 (equation (1.3)):
  `theorem_mneimneh_bell_of_nonneg`, `theorem_mneimneh_bell`.
- Second-order specialization (equation (1.4)):
  `mneimneh_bell_two_eq`, `mneimneh_bell_two_poly`.
- Conjecture 1.6 (Theorem 1.1 half): `theorem_mneimneh_bell_poly`,
  `theorem_mneimneh_bell`.
- Section 3 integral step (equation (3.1)):
  `sum_binom_mul_harmonicBell_eq_integral`.
- Section 3 MHSS difference (equation (3.4)):
  `sum_binom_mul_harmonicBell_eq_mhss_sub`.
- Section 3 shifted-sum evaluation (equation (3.6)):
  `mhss_sub_weightedMhssUnit_eq_shifted_sum`.
-/

public section

namespace Papers.arxiv_2403_04107

open Filter MeasureTheory Set

/-! ### Auxiliary Helpers -/

private lemma mul_pow_sub_eq_pow_mul_div_pow {a b : ℝ} {n i : ℕ}
    (hab : a + b ≠ 0) (hin : i ≤ n) :
    b ^ i * (a + b) ^ (n - i) = (a + b) ^ n * (b / (a + b)) ^ i := by
  have hpow : (a + b) ^ n = (a + b) ^ (n - i) * (a + b) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hin]
  have hpow_ne : (a + b) ^ i ≠ 0 := pow_ne_zero i hab
  rw [div_pow, hpow]
  field_simp [hpow_ne]

private lemma pow_sub_mul_pow_eq_mul_one_sub_div_pow {a b : ℝ} {n j : ℕ}
    (hab : a + b ≠ 0) (hjn : j ≤ n) :
    (a + b) ^ n - b ^ j * (a + b) ^ (n - j) =
      (a + b) ^ n * (1 - (b / (a + b)) ^ j) := by
  rw [mul_sub, mul_one, ← mul_pow_sub_eq_pow_mul_div_pow hab hjn]

private lemma sum_Icc_one_div_eq_harmonic (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) = (harmonic n : ℝ) := by
  rw [← Harmonic.genHarmonic_one, Harmonic.genHarmonic_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_neg_one, one_div]

private lemma stirlingFirst_one_div_factorial {j : ℕ} (hj : 1 ≤ j) :
    (Nat.stirlingFirst j 1 : ℝ) / (j.factorial : ℝ) = 1 / (j : ℝ) := by
  rw [stirlingFirst_one_right_eval hj, ← Nat.mul_factorial_pred (by omega : j ≠ 0), Nat.cast_mul]
  have hj_ne : (j : ℝ) ≠ 0 := by positivity
  have hfac_ne : ((j - 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma stirlingFirst_two_div_factorial {j : ℕ} (hj : 1 ≤ j) :
    (Nat.stirlingFirst j 2 : ℝ) / (j.factorial : ℝ) = (harmonic (j - 1) : ℝ) / (j : ℝ) := by
  rw [stirlingFirst_two_right_eval hj, ← Nat.mul_factorial_pred (by omega : j ≠ 0), Nat.cast_mul]
  have hj_ne : (j : ℝ) ≠ 0 := by positivity
  have hfac_ne : ((j - 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### Section 3 Integral and Multiple Harmonic Star Sum Derivation -/

section Section3Proof

/-- Integral representation for binomial sums of harmonic Bell numbers: for $x, y \in \mathbb{R}$
with $x / (x + y) > 0$ and $n, p \ge 1$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} Y_p(k) =
(-1)^p n (x + y)^n \sum_{l=1}^p \binom{p}{l} \log^{p-l}\!\left(\frac{x+y}{x}\right)
  \int_{y/(x+y)}^1 v^{n-1} \log^l(1 - v)\,dv
+ (-1)^p ((x + y)^n - y^n) \log^p\!\left(\frac{x+y}{x}\right)$. -/
theorem sum_binom_mul_harmonicBell_eq_integral (x y : ℝ) (n p : ℕ)
    (hx : 0 < x / (x + y)) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) * harmonicBell p k =
      (-1 : ℝ) ^ p * (n : ℝ) * (x + y) ^ n *
          (∑ l ∈ Finset.Icc 1 p, (p.choose l : ℝ) * Real.log ((x + y) / x) ^ (p - l) *
            ∫ v in (y / (x + y))..1, v ^ (n - 1) * Real.log (1 - v) ^ l) +
        (-1 : ℝ) ^ p * ((x + y) ^ n - y ^ n) * Real.log ((x + y) / x) ^ p := by
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hx
    exact lt_irrefl 0 hx
  have hxy_ne : x + y ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hx
    exact lt_irrefl 0 hx
  let r : ℝ := x / (x + y)
  let z : ℝ := y / (x + y)
  have hr_pos : 0 < r := hx
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hrz : r + z = 1 := by
    dsimp only [r, z]
    rw [← add_div, div_self hxy_ne]
  have hz_lt : z < 1 := by linarith
  have hdrop0 :
      (∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) * harmonicBell p k) =
        ∑ m ∈ Finset.range n,
          x ^ (m + 1) * y ^ (n - (m + 1)) * (n.choose (m + 1) : ℝ) *
            harmonicBell p (m + 1) := by
    rw [Finset.sum_range_succ', harmonicBell_zero_right hp, mul_zero, add_zero]
  have hstep1 :
      (∑ m ∈ Finset.range n,
          x ^ (m + 1) * y ^ (n - (m + 1)) * (n.choose (m + 1) : ℝ) *
            harmonicBell p (m + 1)) =
        (-1 : ℝ) ^ p * (n : ℝ) * x *
          ∫ t in (0 : ℝ)..1, Real.log (1 - t) ^ p * (x * t + y) ^ (n - 1) := by
    have hterm : ∀ m ∈ Finset.range n,
        x ^ (m + 1) * y ^ (n - (m + 1)) * (n.choose (m + 1) : ℝ) * harmonicBell p (m + 1) =
          ∫ t in (0 : ℝ)..1,
            ((-1 : ℝ) ^ p * x ^ (m + 1) * y ^ (n - (m + 1)) *
              (n.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
              (t ^ m * Real.log (1 - t) ^ p) := by
      intro m _
      have hint := integral_pow_mul_log_one_sub_eq_harmonicBell (by omega : 1 ≤ m + 1) p
      rw [Nat.add_sub_cancel] at hint
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hsq : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      have hbell : harmonicBell p (m + 1) =
          (-1 : ℝ) ^ p * ((m + 1 : ℕ) : ℝ) *
            ∫ t in (0 : ℝ)..1, t ^ m * Real.log (1 - t) ^ p := by
        rw [hint]
        have hmul_div :
            (-1 : ℝ) ^ p * ((m + 1 : ℕ) : ℝ) *
                ((-1 : ℝ) ^ p * harmonicBell p (m + 1) / ((m + 1 : ℕ) : ℝ)) =
              ((-1 : ℝ) ^ p * (-1 : ℝ) ^ p) * (((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
                harmonicBell p (m + 1) := by ring
        rw [hmul_div, hsq, div_self hm1, one_mul, one_mul]
      rw [hbell, intervalIntegral.integral_const_mul]
      ring
    have hint_m : ∀ m ∈ Finset.range n,
        IntervalIntegrable (fun t : ℝ ↦
          ((-1 : ℝ) ^ p * x ^ (m + 1) * y ^ (n - (m + 1)) *
            (n.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
            (t ^ m * Real.log (1 - t) ^ p)) volume 0 1 := by
      intro m _
      have hb := intervalIntegrable_pow_mul_log_one_sub (by omega : 1 ≤ m + 1) p
      rw [Nat.add_sub_cancel] at hb
      exact hb.const_mul _
    rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum hint_m]
    have hsum_fn : ∀ t : ℝ,
        (∑ m ∈ Finset.range n,
          ((-1 : ℝ) ^ p * x ^ (m + 1) * y ^ (n - (m + 1)) *
            (n.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
            (t ^ m * Real.log (1 - t) ^ p)) =
          ((-1 : ℝ) ^ p * (n : ℝ) * x) * (Real.log (1 - t) ^ p * (x * t + y) ^ (n - 1)) := by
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
          (n.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast hch_nat
      have hsub_eq : n - (m + 1) = n - 1 - m := by omega
      rw [hsub_eq, mul_pow, pow_succ']
      linear_combination
        -((-1 : ℝ) ^ p * Real.log (1 - t) ^ p * (x * x ^ m) * t ^ m * y ^ (n - 1 - m)) * hchR
    simp_rw [hsum_fn, intervalIntegral.integral_const_mul]
  let v : ℝ → ℝ := fun t ↦ r * t + z
  have hv_lin : ∀ t : ℝ, x * t + y = (x + y) * v t := by
    intro t
    dsimp only [v, r, z]
    field_simp
  have hv_one_sub : ∀ t : ℝ, 1 - v t = r * (1 - t) := by
    intro t
    dsimp only [v]
    linarith [hrz]
  have hcongr_Ioo :
      (∫ t in (0 : ℝ)..1, Real.log (1 - t) ^ p * (x * t + y) ^ (n - 1)) =
        ∫ t in (0 : ℝ)..1, (x + y) ^ (n - 1) * ∑ l ∈ Finset.range (p + 1),
          (p.choose l : ℝ) * Real.log ((x + y) / x) ^ (p - l) *
            (v t ^ (n - 1) * Real.log (1 - v t) ^ l) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hlog_eq : Real.log (1 - t) = Real.log ((x + y) / x) + Real.log (1 - v t) := by
      have hpos1 : 0 < (x + y) / x := by
        rw [← inv_div]
        exact inv_pos.mpr hr_pos
      have hpos2 : 0 < 1 - v t := by rw [hv_one_sub]; exact mul_pos hr_pos ht1
      have hprod : ((x + y) / x) * (1 - v t) = 1 - t := by
        rw [hv_one_sub]
        dsimp only [r]
        field_simp [hx_ne, hxy_ne]
      rw [← Real.log_mul hpos1.ne' hpos2.ne', hprod]
    rw [hlog_eq, add_comm (Real.log ((x + y) / x)), add_pow, hv_lin, mul_pow,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hv_int : ∀ l : ℕ, IntervalIntegrable
      (fun t : ℝ ↦ v t ^ (n - 1) * Real.log (1 - v t) ^ l) volume 0 1 := by
    intro l
    have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (n - 1) * Real.log (1 - u) ^ l) volume z 1 :=
      (intervalIntegrable_pow_mul_log_one_sub_of_lt_one hn hz_lt).symm.trans
        (intervalIntegrable_pow_mul_log_one_sub hn l)
    have h2 : IntervalIntegrable
        (fun u : ℝ ↦ (u + z) ^ (n - 1) * Real.log (1 - (u + z)) ^ l) volume 0 r := by
      simpa only [sub_self, show 1 - z = r by linarith] using h1.comp_add_right z
    have h3 := h2.comp_mul_left (c := r)
    simpa only [zero_div, div_self hr_ne, v] using h3
  have hterm_int : ∀ l ∈ Finset.range (p + 1),
      IntervalIntegrable (fun t : ℝ ↦
        (p.choose l : ℝ) * Real.log ((x + y) / x) ^ (p - l) *
          (v t ^ (n - 1) * Real.log (1 - v t) ^ l)) volume 0 1 :=
    fun l _ ↦ (hv_int l).const_mul _
  have hv_eval : ∀ l : ℕ,
      (∫ t in (0 : ℝ)..1, v t ^ (n - 1) * Real.log (1 - v t) ^ l) =
        r⁻¹ * ∫ u in z..1, u ^ (n - 1) * Real.log (1 - u) ^ l := by
    intro l
    have hcomp := intervalIntegral.integral_comp_mul_add
      (fun u : ℝ ↦ u ^ (n - 1) * Real.log (1 - u) ^ l) (a := (0 : ℝ)) (b := 1) hr_ne z
    simpa only [v, mul_zero, zero_add, mul_one, hrz, smul_eq_mul] using hcomp
  rw [hdrop0, hstep1, hcongr_Ioo, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum hterm_int]
  have hpref :
      (-1 : ℝ) ^ p * (n : ℝ) * x *
          ((x + y) ^ (n - 1) *
            ∑ l ∈ Finset.range (p + 1),
              ∫ t in (0 : ℝ)..1,
                (p.choose l : ℝ) * Real.log ((x + y) / x) ^ (p - l) *
                  (v t ^ (n - 1) * Real.log (1 - v t) ^ l)) =
        (-1 : ℝ) ^ p * (n : ℝ) * (x + y) ^ n *
          ∑ l ∈ Finset.range (p + 1),
            (p.choose l : ℝ) * Real.log ((x + y) / x) ^ (p - l) *
              ∫ u in z..1, u ^ (n - 1) * Real.log (1 - u) ^ l := by
    have hpow_xy : (x + y) ^ (n - 1) * (x + y) = (x + y) ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    have hxr : x * (x + y) ^ (n - 1) * r⁻¹ = (x + y) ^ n := by
      dsimp only [r]
      rw [inv_div]
      field_simp [hx_ne]
      rw [mul_comm, hpow_xy]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, hv_eval l]
    have hl_reassoc :
        (-1 : ℝ) ^ p * (n : ℝ) * x *
            ((x + y) ^ (n - 1) *
              ((p.choose l : ℝ) * Real.log ((x + y) / x) ^ (p - l) *
                (r⁻¹ * ∫ u in z..1, u ^ (n - 1) * Real.log (1 - u) ^ l))) =
          (-1 : ℝ) ^ p * (n : ℝ) * (x * (x + y) ^ (n - 1) * r⁻¹) *
            ((p.choose l : ℝ) * Real.log ((x + y) / x) ^ (p - l) *
              ∫ u in z..1, u ^ (n - 1) * Real.log (1 - u) ^ l) := by ring
    rw [hl_reassoc, hxr]
  rw [hpref, Finset.sum_range_succ']
  have hl0 :
      ∫ u in z..1, u ^ (n - 1) * Real.log (1 - u) ^ 0 =
        (1 - z ^ n) / (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hderiv : ∀ u ∈ Set.uIcc z 1,
        HasDerivAt (fun s : ℝ ↦ s ^ n / (n : ℝ)) (u ^ (n - 1) * Real.log (1 - u) ^ 0) u := by
      intro u _
      simp only [pow_zero, mul_one]
      refine ((hasDerivAt_pow n u).div_const (n : ℝ)).congr_deriv ?_
      rw [mul_div_cancel_left₀ _ hn_ne]
    have hint0 :
        IntervalIntegrable (fun u : ℝ ↦ u ^ (n - 1) * Real.log (1 - u) ^ 0) volume z 1 := by
      simp only [pow_zero, mul_one]
      exact ((continuous_pow (n - 1)).continuousOn).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint0, one_pow, sub_div]
  have hsum_icc :
      (∑ k ∈ Finset.range p,
          (p.choose (k + 1) : ℝ) * Real.log ((x + y) / x) ^ (p - (k + 1)) *
            ∫ u in z..1, u ^ (n - 1) * Real.log (1 - u) ^ (k + 1)) =
        ∑ l ∈ Finset.Icc 1 p, (p.choose l : ℝ) * Real.log ((x + y) / x) ^ (p - l) *
          ∫ v in z..1, v ^ (n - 1) * Real.log (1 - v) ^ l := by
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
      (fun a _ b _ hab ↦ Nat.succ.inj hab)
      (fun l hl ↦ ⟨l - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hl; omega),
        Nat.sub_add_cancel (Finset.mem_Icc.mp hl).1⟩)
      (fun _ _ ↦ rfl)
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hpow_z : (x + y) ^ n * (1 - z ^ n) = (x + y) ^ n - y ^ n := by
    dsimp only [z]
    rw [← pow_sub_mul_pow_eq_mul_one_sub_div_pow hxy_ne le_rfl, Nat.sub_self, pow_zero, mul_one]
  rw [mul_add, hsum_icc, hl0, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  congr 1
  have hlast :
      (-1 : ℝ) ^ p * (n : ℝ) * (x + y) ^ n *
          (Real.log ((x + y) / x) ^ p * ((1 - z ^ n) / (n : ℝ))) =
        (-1 : ℝ) ^ p * ((n : ℝ) / (n : ℝ)) * ((x + y) ^ n * (1 - z ^ n)) *
          Real.log ((x + y) / x) ^ p := by ring
  rw [hlast, div_self hn_ne, mul_one, hpow_z]

/-- Multiple harmonic star sum reduction for binomial sums of harmonic Bell numbers: for
$x, y \in \mathbb{R}$ with $x + y \ne 0$, $x / (x + y) \ge 0$, and $n, p \ge 1$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} Y_p(k) =
p!\, (x + y)^n \left(\zeta_n^\star(\{1\}_p) - \zeta_n^\star(\{1\}_p; y / (x + y))\right)$. -/
theorem sum_binom_mul_harmonicBell_eq_mhss_sub (x y : ℝ) (n p : ℕ)
    (hxy : x + y ≠ 0) (hx : 0 ≤ x / (x + y)) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) * harmonicBell p k =
      (p.factorial : ℝ) * (x + y) ^ n *
        (mhss n (List.replicate p 1) - weightedMhssUnit n p (y / (x + y))) := by
  rcases hx.eq_or_lt with hx0 | hx_pos
  · have hx_zero : x = 0 := by
      cases div_eq_zero_iff.mp hx0.symm with
      | inl h => exact h
      | inr h => exact absurd h hxy
    subst hx_zero
    have hy_ne : y ≠ 0 := by simpa using hxy
    have hlhs :
        (∑ k ∈ Finset.range (n + 1),
            (0 : ℝ) ^ k * y ^ (n - k) * (n.choose k : ℝ) * harmonicBell p k) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      cases k with
      | zero => simp [harmonicBell_zero_right hp]
      | succ k => simp
    rw [hlhs, zero_add, div_self hy_ne, weightedMhssUnit_one_eq_mhss, sub_self, mul_zero]
  · let z : ℝ := y / (x + y)
    have h1z : 1 - z = x / (x + y) := by
      dsimp only [z]
      field_simp [hxy]
      ring
    have hz_lt : z < 1 := by linarith
    have hlog_eq : Real.log ((x + y) / x) = -Real.log (1 - z) := by
      have hx_ne : x ≠ 0 := by
        intro h0
        rw [h0, zero_div] at hx_pos
        exact lt_irrefl 0 hx_pos
      have hinv : (x + y) / x = (1 - z)⁻¹ := by
        rw [h1z, inv_div]
      rw [hinv, Real.log_inv]
    have hint_z_one : ∀ l : ℕ, 1 ≤ l →
        (n : ℝ) * ∫ v in z..1, v ^ (n - 1) * Real.log (1 - v) ^ l =
          ∑ i ∈ Finset.range (l + 1),
            (-1 : ℝ) ^ i * (i.factorial : ℝ) * (l.choose i : ℝ) * Real.log (1 - z) ^ (l - i) *
              (mhss n (List.replicate i 1) - weightedMhssUnit n i z) := by
      intro l hl
      have hsub := intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_pow_mul_log_one_sub hn l)
        (intervalIntegrable_pow_mul_log_one_sub_of_lt_one hn hz_lt)
      have h01 := integral_pow_mul_log_one_sub_eq_harmonicBell hn l
      have hbell := mhss_replicate_one_eq_harmonicBell_div_factorial n l
      have h0z := integral_zero_to_x_pow_mul_log_one_sub hn hl hz_lt
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hl_fac : (l.factorial : ℝ) * mhss n (List.replicate l 1) = harmonicBell l n := by
        rw [hbell, mul_div_cancel₀ _ (by positivity)]
      rw [← hsub, h01, h0z, mul_sub, mul_add]
      have hfirst :
          (n : ℝ) * ((-1 : ℝ) ^ l * harmonicBell l n / (n : ℝ)) -
              (n : ℝ) * ((l.factorial : ℝ) * (-1 : ℝ) ^ l / (n : ℝ) * weightedMhssUnit n l z) =
            (-1 : ℝ) ^ l * (l.factorial : ℝ) *
              (mhss n (List.replicate l 1) - weightedMhssUnit n l z) := by
        rw [← hl_fac]
        field_simp [hn_ne]
      have hrest :
          -( (n : ℝ) * (1 / (n : ℝ) * ∑ i ∈ Finset.range l,
              (-1 : ℝ) ^ i * (i.factorial : ℝ) * (l.choose i : ℝ) * Real.log (1 - z) ^ (l - i) *
                (weightedMhssUnit n i z - mhss n (List.replicate i 1)))) =
            ∑ i ∈ Finset.range l,
              (-1 : ℝ) ^ i * (i.factorial : ℝ) * (l.choose i : ℝ) * Real.log (1 - z) ^ (l - i) *
                (mhss n (List.replicate i 1) - weightedMhssUnit n i z) := by
        rw [← mul_assoc, mul_one_div_cancel hn_ne, one_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
        mul_one, ← hfirst, ← hrest]
      ring
    have htri : ∀ (f : ℕ → ℕ → ℝ),
        (∑ l ∈ Finset.range (p + 1), ∑ i ∈ Finset.range (l + 1), f l i) =
          ∑ i ∈ Finset.range (p + 1), ∑ l ∈ Finset.Icc i p, f l i := by
      intro f
      have h1 : ∀ l ∈ Finset.range (p + 1),
          ∑ i ∈ Finset.range (l + 1), f l i =
            ∑ i ∈ Finset.range (p + 1), if i ≤ l then f l i else 0 := by
        intro l hl
        have hlp : l ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [← Finset.sum_filter]
        congr 1; ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hip : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← Finset.sum_filter]
      congr 1; ext l; simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_filter]; omega
    let D : ℕ → ℝ := fun i ↦ mhss n (List.replicate i 1) - weightedMhssUnit n i z
    have hD0 : (x + y) ^ n - y ^ n = (x + y) ^ n * D 0 := by
      dsimp only [D, z]
      rw [List.replicate_zero, mhss_nil, weightedMhssUnit_zero_right]
      conv_lhs => rw [← mul_one (y ^ n), ← pow_zero (x + y), ← Nat.sub_self n]
      exact pow_sub_mul_pow_eq_mul_one_sub_div_pow hxy (le_refl n)
    rw [sum_binom_mul_harmonicBell_eq_integral x y n p hx_pos hn hp]
    have hexpand :
        (-1 : ℝ) ^ p * (n : ℝ) * (x + y) ^ n *
            (∑ l ∈ Finset.Icc 1 p, (p.choose l : ℝ) * Real.log ((x + y) / x) ^ (p - l) *
              ∫ v in z..1, v ^ (n - 1) * Real.log (1 - v) ^ l) +
          (-1 : ℝ) ^ p * ((x + y) ^ n - y ^ n) * Real.log ((x + y) / x) ^ p =
          (x + y) ^ n * ∑ l ∈ Finset.range (p + 1), ∑ i ∈ Finset.range (l + 1),
            (-1 : ℝ) ^ p * (p.choose l : ℝ) * (-Real.log (1 - z)) ^ (p - l) *
              ((-1 : ℝ) ^ i * (i.factorial : ℝ) * (l.choose i : ℝ) *
                Real.log (1 - z) ^ (l - i) * D i) := by
      have hreidx :
          (∑ l ∈ Finset.Icc 1 p, (p.choose l : ℝ) * Real.log ((x + y) / x) ^ (p - l) *
              ((n : ℝ) * ∫ v in z..1, v ^ (n - 1) * Real.log (1 - v) ^ l)) =
            ∑ k ∈ Finset.range p,
              (p.choose (k + 1) : ℝ) * (-Real.log (1 - z)) ^ (p - (k + 1)) *
                ∑ i ∈ Finset.range (k + 1 + 1),
                  (-1 : ℝ) ^ i * (i.factorial : ℝ) * ((k + 1).choose i : ℝ) *
                    Real.log (1 - z) ^ (k + 1 - i) * D i := by
        symm
        refine Finset.sum_bij (fun k _ ↦ k + 1)
          (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
          (fun a _ b _ hab ↦ Nat.succ.inj hab)
          (fun l hl ↦ ⟨l - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hl; omega),
            Nat.sub_add_cancel (Finset.mem_Icc.mp hl).1⟩)
          fun k _ ↦ ?_
        rw [hlog_eq, hint_z_one (k + 1) (Nat.succ_pos k)]
      have hpull :
          (-1 : ℝ) ^ p * (n : ℝ) * (x + y) ^ n *
              (∑ l ∈ Finset.Icc 1 p, (p.choose l : ℝ) * Real.log ((x + y) / x) ^ (p - l) *
                ∫ v in z..1, v ^ (n - 1) * Real.log (1 - v) ^ l) =
            (x + y) ^ n * ∑ l ∈ Finset.Icc 1 p,
              (-1 : ℝ) ^ p * ((p.choose l : ℝ) * Real.log ((x + y) / x) ^ (p - l) *
                ((n : ℝ) * ∫ v in z..1, v ^ (n - 1) * Real.log (1 - v) ^ l)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      have hextra :
          (-1 : ℝ) ^ p * ((x + y) ^ n - y ^ n) * Real.log ((x + y) / x) ^ p =
            (x + y) ^ n * ∑ i ∈ Finset.range (0 + 1),
              (-1 : ℝ) ^ p * (p.choose 0 : ℝ) * (-Real.log (1 - z)) ^ (p - 0) *
                ((-1 : ℝ) ^ i * (i.factorial : ℝ) * ((0 : ℕ).choose i : ℝ) *
                  Real.log (1 - z) ^ (0 - i) * D i) := by
        rw [hD0, hlog_eq, Finset.sum_range_one]
        simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero,
          Nat.factorial_zero, mul_one, one_mul]
        ring
      rw [hpull]
      have hpull2 :
          (x + y) ^ n * ∑ l ∈ Finset.Icc 1 p,
              (-1 : ℝ) ^ p * ((p.choose l : ℝ) * Real.log ((x + y) / x) ^ (p - l) *
                ((n : ℝ) * ∫ v in z..1, v ^ (n - 1) * Real.log (1 - v) ^ l)) =
            (x + y) ^ n * ∑ k ∈ Finset.range p, ∑ i ∈ Finset.range (k + 1 + 1),
              (-1 : ℝ) ^ p * (p.choose (k + 1) : ℝ) * (-Real.log (1 - z)) ^ (p - (k + 1)) *
                ((-1 : ℝ) ^ i * (i.factorial : ℝ) * ((k + 1).choose i : ℝ) *
                  Real.log (1 - z) ^ (k + 1 - i) * D i) := by
        congr 1
        rw [← Finset.mul_sum, hreidx, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc ((-1 : ℝ) ^ p), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hpull2, hextra, ← mul_add, ← Finset.sum_range_succ'
        (f := fun l ↦ ∑ i ∈ Finset.range (l + 1),
          (-1 : ℝ) ^ p * (p.choose l : ℝ) * (-Real.log (1 - z)) ^ (p - l) *
            ((-1 : ℝ) ^ i * (i.factorial : ℝ) * (l.choose i : ℝ) *
              Real.log (1 - z) ^ (l - i) * D i))]
    rw [hexpand, htri]
    have hswap_inner :
        (∑ i ∈ Finset.range (p + 1), ∑ l ∈ Finset.Icc i p,
            (-1 : ℝ) ^ p * (p.choose l : ℝ) * (-Real.log (1 - z)) ^ (p - l) *
              ((-1 : ℝ) ^ i * (i.factorial : ℝ) * (l.choose i : ℝ) *
                Real.log (1 - z) ^ (l - i) * D i)) =
          ∑ i ∈ Finset.range (p + 1),
            ((-1 : ℝ) ^ i * (i.factorial : ℝ) * Real.log (1 - z) ^ (p - i) * D i) *
              ∑ l ∈ Finset.Icc i p, (-1 : ℝ) ^ l * (l.choose i : ℝ) * (p.choose l : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hil : i ≤ l := (Finset.mem_Icc.mp hl).1
      have hlp : l ≤ p := (Finset.mem_Icc.mp hl).2
      have hlog_pow :
          (-Real.log (1 - z)) ^ (p - l) * Real.log (1 - z) ^ (l - i) =
            (-1 : ℝ) ^ (p - l) * Real.log (1 - z) ^ (p - i) := by
        rw [neg_eq_neg_one_mul, mul_pow, mul_assoc, ← pow_add,
          show p - l + (l - i) = p - i by omega]
      have hsign : (-1 : ℝ) ^ p * (-1 : ℝ) ^ (p - l) = (-1 : ℝ) ^ l := by
        have h1 : (-1 : ℝ) ^ p = (-1 : ℝ) ^ l * (-1 : ℝ) ^ (p - l) := by
          rw [← pow_add, Nat.add_sub_cancel' hlp]
        have hsq : (-1 : ℝ) ^ (p - l) * (-1 : ℝ) ^ (p - l) = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        rw [h1, mul_assoc, hsq, mul_one]
      have hreord :
          (-1 : ℝ) ^ p * (p.choose l : ℝ) * (-Real.log (1 - z)) ^ (p - l) *
              ((-1 : ℝ) ^ i * (i.factorial : ℝ) * (l.choose i : ℝ) *
                Real.log (1 - z) ^ (l - i) * D i) =
            ((-1 : ℝ) ^ i * (i.factorial : ℝ) * D i) * (p.choose l : ℝ) * (l.choose i : ℝ) *
              ((-1 : ℝ) ^ p * ((-Real.log (1 - z)) ^ (p - l) * Real.log (1 - z) ^ (l - i))) := by
        ring
      rw [hreord, hlog_pow, ← mul_assoc ((-1 : ℝ) ^ p), hsign]
      ring
    rw [hswap_inner]
    have hdiag :
        (∑ i ∈ Finset.range (p + 1),
            ((-1 : ℝ) ^ i * (i.factorial : ℝ) * Real.log (1 - z) ^ (p - i) * D i) *
              ∑ l ∈ Finset.Icc i p, (-1 : ℝ) ^ l * (l.choose i : ℝ) * (p.choose l : ℝ)) =
          (p.factorial : ℝ) * D p := by
      have hcongr_sum :
          (∑ i ∈ Finset.range (p + 1),
              ((-1 : ℝ) ^ i * (i.factorial : ℝ) * Real.log (1 - z) ^ (p - i) * D i) *
                ∑ l ∈ Finset.Icc i p, (-1 : ℝ) ^ l * (l.choose i : ℝ) * (p.choose l : ℝ)) =
            ∑ i ∈ Finset.range (p + 1),
              if i = p then (p.factorial : ℝ) * D p else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hip : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [sum_Icc_alternating_choose_mul_choose i p hip]
        by_cases hpi : i = p
        · subst hpi
          have hsq : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
            rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
          simp only [↓reduceIte, Nat.sub_self, pow_zero, mul_one]
          linear_combination ((i.factorial : ℝ) * D i) * hsq
        · have hne : p ≠ i := Ne.symm hpi
          simp [hpi, hne]
      rw [hcongr_sum, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_self p))).elim]
    rw [hdiag]
    dsimp only [D, z]
    ring

/-- Shifted-sum decomposition of $\zeta_n^\star(\{1\}_p) - \zeta_n^\star(\{1\}_p; z)$: for
$n \in \mathbb{N}$, $p \ge 1$, and $z \in \mathbb{R}$,
$\zeta_n^\star(\{1\}_p) - \zeta_n^\star(\{1\}_p; z) =
(-1)^{p-1} \sum_{j=1}^n (1 - z^j) \sum_{i=0}^{p-1} (-1)^i \frac{Y_i(n)}{i!}
\frac{s(j, p-i)}{j!}$. -/
theorem mhss_sub_weightedMhssUnit_eq_shifted_sum (n p : ℕ) (hp : 1 ≤ p) (z : ℝ) :
    mhss n (List.replicate p 1) - weightedMhssUnit n p z =
      (-1 : ℝ) ^ (p - 1) * ∑ j ∈ Finset.Icc 1 n, (1 - z ^ j) *
        ∑ i ∈ Finset.range p,
          (-1 : ℝ) ^ i * (harmonicBell i n / (i.factorial : ℝ)) *
            ((Nat.stirlingFirst j (p - i) : ℝ) / (j.factorial : ℝ)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hp
  clear hp
  rw [Nat.add_sub_cancel, ← weightedMhssUnit_one_eq_mhss,
    weightedMhssUnit_eq_sum_antitone n (Nat.succ_pos r) 1,
    weightedMhssUnit_eq_sum_antitone n (Nat.succ_pos r) z, ← Finset.sum_sub_distrib]
  have hterm_sub :
      (∑ k : {k : Fin (r + 1) → Fin n // Antitone k},
          ((1 : ℝ) ^ ((k.1 ⟨r + 1 - 1, Nat.sub_lt (Nat.succ_pos r) Nat.one_pos⟩ : ℕ) + 1) /
              ∏ i : Fin (r + 1), ((k.1 i : ℕ) + 1 : ℝ) -
            z ^ ((k.1 ⟨r + 1 - 1, Nat.sub_lt (Nat.succ_pos r) Nat.one_pos⟩ : ℕ) + 1) /
              ∏ i : Fin (r + 1), ((k.1 i : ℕ) + 1 : ℝ))) =
        ∑ k : {k : Fin (r + 1) → Fin n // Antitone k},
          (1 - z ^ ((k.1 (Fin.last r) : ℕ) + 1)) /
            ∏ i : Fin (r + 1), ((k.1 i : ℕ) + 1 : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlast : (⟨r + 1 - 1, Nat.sub_lt (Nat.succ_pos r) Nat.one_pos⟩ : Fin (r + 1)) =
        Fin.last r := by ext; simp
    rw [hlast, one_pow, sub_div]
  rw [hterm_sub]
  have hfib :=
    Finset.sum_fiberwise (s := (Finset.univ : Finset {k : Fin (r + 1) → Fin n // Antitone k}))
      (fun k ↦ k.1 (Fin.last r))
      (fun k ↦ (1 - z ^ ((k.1 (Fin.last r) : ℕ) + 1)) /
        ∏ i : Fin (r + 1), ((k.1 i : ℕ) + 1 : ℝ))
  rw [← hfib]
  have hby_m : ∀ m : Fin n,
      (∑ k ∈ Finset.univ.filter (fun k : {k : Fin (r + 1) → Fin n // Antitone k} ↦
          k.1 (Fin.last r) = m),
          (1 - z ^ ((k.1 (Fin.last r) : ℕ) + 1)) /
            ∏ i : Fin (r + 1), ((k.1 i : ℕ) + 1 : ℝ)) =
        ((1 - z ^ (m.1 + 1)) / (m.1 + 1 : ℝ)) *
          ∑ u : {u : Fin r → Fin (n - (m.1 + 1) + 1) // Antitone u},
            ∏ i : Fin r, 1 / (((u.1 i : ℕ) + (m.1 + 1) : ℕ) : ℝ) := by
    intro m
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij
      (fun u _ ↦ ⟨Fin.snoc (fun i ↦ ⟨(u.1 i : ℕ) + m.1,
        by have := (u.1 i).2; have := m.2; omega⟩) m, fun i₁ i₂ h ↦ by
          revert h
          refine Fin.lastCases ?_ (fun i₂' ↦ ?_) i₂ <;>
            refine Fin.lastCases ?_ (fun i₁' ↦ ?_) i₁
          · intro _; exact le_rfl
          · intro _; simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact Nat.le_add_left _ _
          · intro hbad; exfalso; exact Nat.not_lt_of_ge (Fin.le_iff_val_le_val.mp hbad) i₂'.isLt
          · intro hcast
            simp only [Fin.snoc_castSucc]
            have hi : i₁' ≤ i₂' := Fin.castSucc_le_castSucc_iff.mp hcast
            exact Nat.add_le_add_right (u.2 hi) m.1⟩)
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun u₁ _ u₂ _ hu ↦ by
        ext i
        have hval := congrArg (fun k : {k : Fin (r + 1) → Fin n // Antitone k} ↦
          (k.1 i.castSucc : ℕ)) hu
        simp only [Fin.snoc_castSucc] at hval
        omega)
      (fun k hk ↦ by
        have hm_eq : k.1 (Fin.last r) = m := (Finset.mem_filter.mp hk).2
        refine ⟨⟨fun i ↦ ⟨(k.1 i.castSucc : ℕ) - m.1, by
            have := (k.1 i.castSucc).2; have := m.2; omega⟩, fun a b hab ↦ ?_⟩,
          Finset.mem_univ _, ?_⟩
        · have hle := k.2 (Fin.castSucc_le_castSucc_iff.mpr hab)
          exact Nat.sub_le_sub_right hle m.1
        · ext i
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simp [hm_eq]
          · have hge : m ≤ k.1 i'.castSucc := hm_eq ▸ k.2 (Fin.le_last i'.castSucc)
            simp only [Fin.snoc_castSucc]
            exact Nat.sub_add_cancel hge)
      fun u _ ↦ ?_
    simp only [Fin.snoc_last, Fin.prod_univ_castSucc, Fin.snoc_castSucc]
    have hprod_inv :
        (∏ i : Fin r, (1 : ℝ) / (((u.1 i : ℕ) + (m.1 + 1) : ℕ) : ℝ)) =
          1 / ∏ i : Fin r, (((u.1 i : ℕ) + m.1 : ℕ) + 1 : ℝ) := by
      rw [one_div (∏ i : Fin r, (((u.1 i : ℕ) + m.1 : ℕ) + 1 : ℝ)), ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [one_div]
      congr 2
      push_cast
      ring
    rw [hprod_inv, div_mul_div_comm, mul_one, mul_comm (m.1 + 1 : ℝ)]
  simp_rw [hby_m]
  have hfin_eq_Icc :
      (∑ m : Fin n,
          ((1 - z ^ (m.1 + 1)) / (m.1 + 1 : ℝ)) *
            ∑ u : {u : Fin r → Fin (n - (m.1 + 1) + 1) // Antitone u},
              ∏ i : Fin r, 1 / (((u.1 i : ℕ) + (m.1 + 1) : ℕ) : ℝ)) =
        ∑ j ∈ Finset.Icc 1 n,
          ((1 - z ^ j) / (j : ℝ)) *
            ∑ u : {u : Fin r → Fin (n - j + 1) // Antitone u},
              ∏ i : Fin r, 1 / (((u.1 i : ℕ) + j : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun m : ℕ ↦ ((1 - z ^ (m + 1)) / (m + 1 : ℝ)) *
        ∑ u : {u : Fin r → Fin (n - (m + 1) + 1) // Antitone u},
          ∏ i : Fin r, 1 / (((u.1 i : ℕ) + (m + 1) : ℕ) : ℝ))]
    refine Finset.sum_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos m, Finset.mem_range.mp hm⟩)
      (fun a _ b _ hab ↦ Nat.succ.inj hab)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩)
      fun m _ ↦ by push_cast; rfl
  rw [hfin_eq_Icc]
  have hshifted : ∀ j ∈ Finset.Icc 1 n,
      ((1 - z ^ j) / (j : ℝ)) *
          (∑ u : {u : Fin r → Fin (n - j + 1) // Antitone u},
            ∏ i : Fin r, 1 / (((u.1 i : ℕ) + j : ℕ) : ℝ)) =
        (-1 : ℝ) ^ r * ((1 - z ^ j) *
          ∑ i ∈ Finset.range (r + 1),
            (-1 : ℝ) ^ i * (harmonicBell i n / (i.factorial : ℝ)) *
              ((Nat.stirlingFirst j (r + 1 - i) : ℝ) / (j.factorial : ℝ))) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hsum_rep := sum_shifted_replicate_one_eq (n := n) (j := j) (p := r + 1)
      hj1 hjn (Nat.succ_pos r)
    rw [Nat.add_sub_cancel] at hsum_rep
    rw [hsum_rep]
    have hinner :
        (1 / (j : ℝ)) * ∑ i ∈ Finset.range (r + 1),
            (-1 : ℝ) ^ i * mhss n (List.replicate i 1) *
              mhs (j - 1) (List.replicate (r - i) 1) =
          ∑ i ∈ Finset.range (r + 1),
            (-1 : ℝ) ^ i * (harmonicBell i n / (i.factorial : ℝ)) *
              ((Nat.stirlingFirst j (r + 1 - i) : ℝ) / (j.factorial : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hstr := stirlingFirst_eq_factorial_mul_mhs_replicate_one (n := j) (k := r + 1 - i)
        hj1 (by omega)
      rw [show r + 1 - i - 1 = r - i by omega] at hstr
      have hfac_pred : (j : ℝ) * ((j - 1).factorial : ℝ) = (j.factorial : ℝ) := by
        exact_mod_cast Nat.mul_factorial_pred (by omega : j ≠ 0)
      have hj_ne : (j : ℝ) ≠ 0 := by positivity
      have hpred_ne : ((j - 1).factorial : ℝ) ≠ 0 := by positivity
      have hmhs_eq : (1 / (j : ℝ)) * mhs (j - 1) (List.replicate (r - i) 1) =
          (Nat.stirlingFirst j (r + 1 - i) : ℝ) / (j.factorial : ℝ) := by
        rw [hstr, ← hfac_pred]
        field_simp
      rw [mhss_replicate_one_eq_harmonicBell_div_factorial, ← hmhs_eq]
      ring
    rw [← hinner]
    ring
  rw [Finset.sum_congr rfl hshifted, ← Finset.mul_sum]

end Section3Proof

/-! ### Theorem 1.1 and Polynomial Extension -/

section MainTheorems

/-- General Mneimneh-type binomial identity involving harmonic Bell numbers under the
nonnegativity condition $x / (x + y) \ge 0$ and $n, p \ge 1$:
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} Y_p(k) =
(-1)^{p-1} p!\, (x + y)^n \sum_{j=1}^n \left(1 - \left(\frac{y}{x+y}\right)^j\right)
  \sum_{i=0}^{p-1} (-1)^i \frac{Y_i(n)}{i!} \frac{s(j, p-i)}{j!}$. -/
theorem theorem_mneimneh_bell_of_nonneg (x y : ℝ) (n p : ℕ)
    (hxy : x + y ≠ 0) (hx : 0 ≤ x / (x + y)) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) * harmonicBell p k =
      (-1 : ℝ) ^ (p - 1) * (p.factorial : ℝ) * (x + y) ^ n *
        ∑ j ∈ Finset.Icc 1 n, (1 - (y / (x + y)) ^ j) *
          ∑ i ∈ Finset.range p,
            (-1 : ℝ) ^ i * (harmonicBell i n / (i.factorial : ℝ)) *
              ((Nat.stirlingFirst j (p - i) : ℝ) / (j.factorial : ℝ)) := by
  rw [sum_binom_mul_harmonicBell_eq_mhss_sub x y n p hxy hx hn hp,
    mhss_sub_weightedMhssUnit_eq_shifted_sum n p hp (y / (x + y))]
  ring

/-- Denominator-free polynomial extension of the general Mneimneh-type harmonic Bell identity,
valid for all $x, y \in \mathbb{R}$, $n \in \mathbb{N}$, and $p \ge 1$:
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} Y_p(k) =
(-1)^{p-1} p! \sum_{j=1}^n ((x + y)^n - y^j (x + y)^{n-j})
  \sum_{i=0}^{p-1} (-1)^i \frac{Y_i(n)}{i!} \frac{s(j, p-i)}{j!}$. -/
theorem theorem_mneimneh_bell_poly (x y : ℝ) (n p : ℕ) (hp : 1 ≤ p) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) * harmonicBell p k =
      (-1 : ℝ) ^ (p - 1) * (p.factorial : ℝ) *
        ∑ j ∈ Finset.Icc 1 n, ((x + y) ^ n - y ^ j * (x + y) ^ (n - j)) *
          ∑ i ∈ Finset.range p,
            (-1 : ℝ) ^ i * (harmonicBell i n / (i.factorial : ℝ)) *
              ((Nat.stirlingFirst j (p - i) : ℝ) / (j.factorial : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [harmonicBell_zero_right hp]
  · have hpos : ∀ a b : ℝ, 0 < a → 0 < b →
        ∑ k ∈ Finset.range (n + 1),
            a ^ k * b ^ (n - k) * (n.choose k : ℝ) * harmonicBell p k =
          (-1 : ℝ) ^ (p - 1) * (p.factorial : ℝ) *
            ∑ j ∈ Finset.Icc 1 n, ((a + b) ^ n - b ^ j * (a + b) ^ (n - j)) *
              ∑ i ∈ Finset.range p,
                (-1 : ℝ) ^ i * (harmonicBell i n / (i.factorial : ℝ)) *
                  ((Nat.stirlingFirst j (p - i) : ℝ) / (j.factorial : ℝ)) := by
      intro a b ha hb
      have hab_ne : a + b ≠ 0 := by positivity
      have ha_div : 0 ≤ a / (a + b) := by positivity
      rw [theorem_mneimneh_bell_of_nonneg a b n p hab_ne ha_div hn hp, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      rw [← mul_assoc, ← pow_sub_mul_pow_eq_mul_one_sub_div_pow hab_ne hjn]
    let c : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * harmonicBell p k
    let d : ℕ → ℝ := fun j ↦
      ∑ i ∈ Finset.range p,
        (-1 : ℝ) ^ i * (harmonicBell i n / (i.factorial : ℝ)) *
          ((Nat.stirlingFirst j (p - i) : ℝ) / (j.factorial : ℝ))
    have hy_pos : ∀ a b : ℝ, 0 < b →
        ∑ k ∈ Finset.range (n + 1),
            a ^ k * b ^ (n - k) * (n.choose k : ℝ) * harmonicBell p k =
          (-1 : ℝ) ^ (p - 1) * (p.factorial : ℝ) *
            ∑ j ∈ Finset.Icc 1 n, ((a + b) ^ n - b ^ j * (a + b) ^ (n - j)) * d j := by
      intro a b hb
      let P : Polynomial ℝ :=
        ∑ k ∈ Finset.range (n + 1), Polynomial.C (b ^ (n - k) * c k) * Polynomial.X ^ k
      let Q : Polynomial ℝ :=
        Polynomial.C ((-1 : ℝ) ^ (p - 1) * (p.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc 1 n,
            ((Polynomial.X + Polynomial.C b) ^ n -
              Polynomial.C (b ^ j) * (Polynomial.X + Polynomial.C b) ^ (n - j)) *
              Polynomial.C (d j)
      have hP : ∀ t : ℝ, P.eval t =
          ∑ k ∈ Finset.range (n + 1),
            t ^ k * b ^ (n - k) * (n.choose k : ℝ) * harmonicBell p k := by
        intro t
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, c]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      have hQ : ∀ t : ℝ, Q.eval t =
          (-1 : ℝ) ^ (p - 1) * (p.factorial : ℝ) *
            ∑ j ∈ Finset.Icc 1 n, ((t + b) ^ n - b ^ j * (t + b) ^ (n - j)) * d j := by
        intro t
        simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
      have heq : P = Q := by
        refine Polynomial.eq_of_infinite_eval_eq P Q ((Set.Ioi_infinite (0 : ℝ)).mono ?_)
        intro u hu
        rw [Set.mem_ofPred_eq, hP u, hQ u]
        exact hpos u b hu hb
      have heval := congrArg (Polynomial.eval a) heq
      rwa [hP a, hQ a] at heval
    let P' : Polynomial ℝ :=
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (x ^ k * c k) * Polynomial.X ^ (n - k)
    let Q' : Polynomial ℝ :=
      Polynomial.C ((-1 : ℝ) ^ (p - 1) * (p.factorial : ℝ)) *
        ∑ j ∈ Finset.Icc 1 n,
          ((Polynomial.C x + Polynomial.X) ^ n -
            Polynomial.X ^ j * (Polynomial.C x + Polynomial.X) ^ (n - j)) *
            Polynomial.C (d j)
    have hP' : ∀ t : ℝ, P'.eval t =
        ∑ k ∈ Finset.range (n + 1),
          x ^ k * t ^ (n - k) * (n.choose k : ℝ) * harmonicBell p k := by
      intro t
      simp only [P', Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, c]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hQ' : ∀ t : ℝ, Q'.eval t =
        (-1 : ℝ) ^ (p - 1) * (p.factorial : ℝ) *
          ∑ j ∈ Finset.Icc 1 n, ((x + t) ^ n - t ^ j * (x + t) ^ (n - j)) * d j := by
      intro t
      simp only [Q', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
    have heq' : P' = Q' := by
      refine Polynomial.eq_of_infinite_eval_eq P' Q' ((Set.Ioi_infinite (0 : ℝ)).mono ?_)
      intro v hv
      rw [Set.mem_ofPred_eq, hP' v, hQ' v]
      exact hy_pos x v hv
    have heval' := congrArg (Polynomial.eval y) heq'
    rwa [hP' y, hQ' y] at heval'

/-- Unrestricted general Mneimneh-type binomial identity involving harmonic Bell numbers for all
$x, y \in \mathbb{R}$ with $x + y \ne 0$, $n \in \mathbb{N}$, and $p \ge 1$ (without requiring
$x / (x + y) \ge 0$ or $n \ge 1$). -/
theorem theorem_mneimneh_bell (x y : ℝ) (n p : ℕ) (hxy : x + y ≠ 0) (hp : 1 ≤ p) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) * harmonicBell p k =
      (-1 : ℝ) ^ (p - 1) * (p.factorial : ℝ) * (x + y) ^ n *
        ∑ j ∈ Finset.Icc 1 n, (1 - (y / (x + y)) ^ j) *
          ∑ i ∈ Finset.range p,
            (-1 : ℝ) ^ i * (harmonicBell i n / (i.factorial : ℝ)) *
              ((Nat.stirlingFirst j (p - i) : ℝ) / (j.factorial : ℝ)) := by
  rw [theorem_mneimneh_bell_poly x y n p hp,
    mul_assoc ((-1 : ℝ) ^ (p - 1) * (p.factorial : ℝ)) ((x + y) ^ n)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  rw [← mul_assoc, pow_sub_mul_pow_eq_mul_one_sub_div_pow hxy hjn]

end MainTheorems

/-! ### Section 1 Specializations (`p = 1, 2` and Mneimneh's Identity) -/

section Specializations

/-- Polynomial form of Campbell's generalized Mneimneh identity for all $x, y \in \mathbb{R}$
and $n \in \mathbb{N}$:
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} H_k =
(x + y)^n H_n - \sum_{i=1}^n \frac{y^i (x + y)^{n - i}}{i}$. -/
theorem mneimneh_generalized_identity_poly (x y : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) * (harmonic k : ℝ) =
      (x + y) ^ n * (harmonic n : ℝ) -
        ∑ i ∈ Finset.Icc 1 n, y ^ i * (x + y) ^ (n - i) / (i : ℝ) := by
  have h1 := theorem_mneimneh_bell_poly x y n 1 le_rfl
  simp only [harmonicBell_one, Nat.sub_self, pow_zero, Nat.factorial_one, Nat.cast_one,
    mul_one, one_mul, Finset.sum_range_one, harmonicBell_zero, Nat.factorial_zero, div_one] at h1
  rw [h1]
  have hterm : ∀ j ∈ Finset.Icc 1 n,
      ((x + y) ^ n - y ^ j * (x + y) ^ (n - j)) *
          ((Nat.stirlingFirst j 1 : ℝ) / (j.factorial : ℝ)) =
        (x + y) ^ n * ((1 : ℝ) / (j : ℝ)) - y ^ j * (x + y) ^ (n - j) / (j : ℝ) := by
    intro j hj
    rw [stirlingFirst_one_div_factorial (Finset.mem_Icc.mp hj).1]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_Icc_one_div_eq_harmonic]

/-- Campbell's generalized Mneimneh identity for all $x, y \in \mathbb{R}$ with $x + y \ne 0$
and $n \in \mathbb{N}$:
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} H_k =
(x + y)^n \left(H_n - \sum_{i=1}^n \frac{(y / (x + y))^i}{i}\right)$. -/
theorem mneimneh_generalized_identity (x y : ℝ) (n : ℕ) (hxy : x + y ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) * (harmonic k : ℝ) =
      (x + y) ^ n * ((harmonic n : ℝ) - ∑ i ∈ Finset.Icc 1 n, (y / (x + y)) ^ i / (i : ℝ)) := by
  rw [mneimneh_generalized_identity_poly x y n, mul_sub]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mul_div_assoc', mul_pow_sub_eq_pow_mul_div_pow hxy (Finset.mem_Icc.mp hi).2]

/-- Mneimneh's binomial harmonic identity for any $p \in \mathbb{R}$ and $n \in \mathbb{N}$:
$\sum_{k=0}^n H_k \binom{n}{k} p^k (1 - p)^{n-k} = \sum_{i=1}^n \frac{1 - (1 - p)^i}{i}$. -/
theorem mneimneh_identity (p : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (harmonic k : ℝ) * (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) =
      ∑ i ∈ Finset.Icc 1 n, (1 - (1 - p) ^ i) / (i : ℝ) := by
  have hgen := mneimneh_generalized_identity_poly p (1 - p) n
  have hsum1 : p + (1 - p) = 1 := by ring
  rw [hsum1, one_pow, one_mul, ← sum_Icc_one_div_eq_harmonic n] at hgen
  have hlhs :
      (∑ k ∈ Finset.range (n + 1),
          (harmonic k : ℝ) * (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) =
        ∑ k ∈ Finset.range (n + 1),
          p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) * (harmonic k : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hlhs, hgen, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_pow, mul_one, sub_div]

/-- Polynomial form of the second-order harmonic Bell binomial identity ($p = 2$) for all
$x, y \in \mathbb{R}$ and $n \in \mathbb{N}$:
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} (H_k^2 + H_k^{(2)}) =
2 \sum_{j=1}^n ((x + y)^n - y^j (x + y)^{n-j}) \frac{H_n - H_{j-1}}{j}$. -/
theorem mneimneh_bell_two_poly (x y : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
          ((harmonic k : ℝ) ^ 2 + Harmonic.genHarmonic k 2) =
      2 * ∑ j ∈ Finset.Icc 1 n, ((x + y) ^ n - y ^ j * (x + y) ^ (n - j)) *
        (((harmonic n : ℝ) - (harmonic (j - 1) : ℝ)) / (j : ℝ)) := by
  have h2 := theorem_mneimneh_bell_poly x y n 2 (by decide)
  have hlhs :
      (∑ k ∈ Finset.range (n + 1),
          x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
            ((harmonic k : ℝ) ^ 2 + Harmonic.genHarmonic k 2)) =
        ∑ k ∈ Finset.range (n + 1),
          x ^ k * y ^ (n - k) * (n.choose k : ℝ) * harmonicBell 2 k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [harmonicBell_two]
  rw [hlhs, h2, show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.factorial_two, Nat.cast_two,
    show (-1 : ℝ) * 2 = -2 by norm_num, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, one_mul, harmonicBell_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Nat.sub_zero, pow_one, neg_mul, harmonicBell_one, Nat.factorial_one,
    stirlingFirst_two_div_factorial hj1, stirlingFirst_one_div_factorial hj1]
  ring

/-- Second-order harmonic Bell binomial identity ($p = 2$) for all $x, y \in \mathbb{R}$ with
$x + y \ne 0$ and $n \in \mathbb{N}$:
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} (H_k^2 + H_k^{(2)}) =
2 (x + y)^n \sum_{j=1}^n \left(1 - \left(\frac{y}{x+y}\right)^j\right)
  \frac{H_n - H_{j-1}}{j}$. -/
theorem mneimneh_bell_two_eq (x y : ℝ) (n : ℕ) (hxy : x + y ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
          ((harmonic k : ℝ) ^ 2 + Harmonic.genHarmonic k 2) =
      2 * (x + y) ^ n * ∑ j ∈ Finset.Icc 1 n, (1 - (y / (x + y)) ^ j) *
        (((harmonic n : ℝ) - (harmonic (j - 1) : ℝ)) / (j : ℝ)) := by
  rw [mneimneh_bell_two_poly x y n, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  rw [← mul_assoc, pow_sub_mul_pow_eq_mul_one_sub_div_pow hxy hjn]

end Specializations

end Papers.arxiv_2403_04107

end
