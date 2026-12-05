module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Mangerel, "On a Goldbach-Type
   Problem for the Liouville Function", arXiv:2404.12117, https://arxiv.org/abs/2404.12117, DOI:
   https://doi.org/10.1093/imrn/rnae149. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2404_12117.LegendreAgreement
public import Papers.arxiv_2404_12117.RieszMellin

import PaperLib.NumberTheory.LSeries.WeylSubconvexity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2404_12117.CharEstimates
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.LFunction

/-!
# Linnik–Vinogradov Smoothed Convolution Estimate and Upper Bound on $L(1, \chi_p)$

This module combines the Riesz–Mellin contour shift (`RieszMellin`), the Pólya–Vinogradov tail
and critical-line character-sum bounds (`CharEstimates`), and the Weyl subconvexity bound on the
critical line (`PaperLib.NumberTheory.LSeries.WeylSubconvexity`) to prove the sharpened
Linnik–Vinogradov asymptotic for the Riesz-smoothed divisor convolution of the Legendre symbol
$\chi_p$, and deduces the upper bound $L(1, \chi_p) \le C_1 (\log p) / p^{1/6}$ whenever a prime
$p$ satisfies $|\mathcal{L}_\lambda(p)| = p - 1$.

## Main declarations

- `Papers.arxiv_2404_12117.legendreChar_LFunction_one_im_eq_zero`,
  `Papers.arxiv_2404_12117.legendreChar_LFunction_one_re_pos`,
  `Papers.arxiv_2404_12117.norm_legendreChar_LFunction_one`: positivity and reality of
  $L(1, \chi_p)$ for odd primes $p$.
- `Papers.arxiv_2404_12117.sum_divisors_liouville`: the classical divisor-sum identity
  $\sum_{d \mid n} \lambda(d) = \mathbf{1}_{\mathrm{IsSquare}(n)}$ for $n \ge 1$.
- `Papers.arxiv_2404_12117.exists_smoothedConvSum_legendreChar_sub_LFunction_le`,
  `Papers.arxiv_2404_12117.exists_abs_smoothedConvSum_legendreSym_sub_LFunction_re_le`:
  the Linnik–Vinogradov asymptotic
  $\left|\sum_{1 \le n < p} (1 - n / p) \sum_{d \mid n} \chi_p(d) - \frac{p}{2} L(1, \chi_p)\right|
  \le C_2 p^{5/6} \log p$.
- `Papers.arxiv_2404_12117.exists_LFunction_one_re_le_of_abs_liouvilleConvSum_eq`,
  `Papers.arxiv_2404_12117.exists_norm_LFunction_one_le_of_abs_liouvilleConvSum_eq`:
  the upper bound $L(1, \chi_p) \le C_1 (\log p) / p^{1/6}$ for primes $p \ge p_1$ satisfying
  $|\mathcal{L}_\lambda(p)| = p - 1$.

## Source correspondence

- `LGConjV5.tex` (`arXiv:2404.12117`):
  - Lemma: `exists_smoothedConvSum_legendreChar_sub_LFunction_le`,
    `exists_abs_smoothedConvSum_legendreSym_sub_LFunction_re_le`.
  - Proposition: `exists_LFunction_one_re_le_of_abs_liouvilleConvSum_eq`,
    `exists_norm_LFunction_one_le_of_abs_liouvilleConvSum_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_12117

open ArithmeticFunction Complex Finset MeasureTheory Real

/-! ### Positivity and reality of $L(1, \chi_p)$ for odd primes -/

private lemma legendreChar_LFunction_one_re_pos_and_im_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    0 < ((legendreChar p).LFunction 1).re ∧ ((legendreChar p).LFunction 1).im = 0 := by
  have hp : p.Prime := Fact.out
  set D : ℤ := TauCeti.Multiquadratic.oddPrimeDiscriminant p
  have hD : Int.IsFundamentalDiscr D := isFundamentalDiscr_oddPrimeDiscriminant hp hp2
  have hnat : D.natAbs = p := natAbs_oddPrimeDiscriminant hp hp2
  have : NeZero D.natAbs := hD.neZero_natAbs
  have hD1 : D ≠ 1 := by
    intro h1
    have : D.natAbs = 1 := by simp [h1]
    exact hp.ne_one (hnat.symm.trans this)
  have hpos := TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_LFunction_pos hD hD1
    (s := (1 : ℝ)) le_rfl
  rw [Complex.lt_def] at hpos
  rw [legendreChar_LFunction_eq_fundamentalDiscriminantCharCast hp2 1]
  exact ⟨by simpa using hpos.1, by simpa using hpos.2.symm⟩

/-- For an odd prime $p$, the imaginary part of $L(1, \chi_p)$ vanishes. -/
theorem legendreChar_LFunction_one_im_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((legendreChar p).LFunction 1).im = 0 :=
  (legendreChar_LFunction_one_re_pos_and_im_zero hp2).2

/-- For an odd prime $p$, the real part of $L(1, \chi_p)$ is strictly positive. -/
theorem legendreChar_LFunction_one_re_pos {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    0 < ((legendreChar p).LFunction 1).re :=
  (legendreChar_LFunction_one_re_pos_and_im_zero hp2).1

/-- For an odd prime $p$, `‖L(1, χ_p)‖ = (L(1, χ_p)).re`. -/
theorem norm_legendreChar_LFunction_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ‖(legendreChar p).LFunction 1‖ = ((legendreChar p).LFunction 1).re := by
  have hre : 0 < ((legendreChar p).LFunction 1).re := legendreChar_LFunction_one_re_pos hp2
  have him : ((legendreChar p).LFunction 1).im = 0 := legendreChar_LFunction_one_im_eq_zero hp2
  have hreal : (legendreChar p).LFunction 1 = (((legendreChar p).LFunction 1).re : ℂ) :=
    Complex.ext (Complex.ofReal_re _).symm (by rw [him, Complex.ofReal_im])
  conv_lhs => rw [hreal]
  rw [Complex.norm_real, Real.norm_of_nonneg hre.le]

/-! ### Divisor sum of the Liouville function -/

private lemma sum_neg_one_pow_range_succ (a : ℕ) :
    ∑ j ∈ Finset.range (a + 1), (-1 : ℤ) ^ j = if Even a then 1 else 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases he : Even a
    · have hne : ¬ Even (a + 1) := by
        obtain ⟨k, rfl⟩ := he
        intro ⟨m, hm⟩
        omega
      have hpow : (-1 : ℤ) ^ (a + 1) = -1 := by
        obtain ⟨k, rfl⟩ := he
        rw [pow_succ, ← two_mul, pow_mul]
        norm_num
      simp [he, hne, hpow]
    · have he' : Even (a + 1) := by
        rcases Nat.even_or_odd a with h | ⟨k, rfl⟩
        · exact absurd h he
        · exact ⟨k + 1, by omega⟩
      have hpow : (-1 : ℤ) ^ (a + 1) = 1 := by
        obtain ⟨k, hk⟩ := he'
        rw [hk, ← two_mul, pow_mul]
        norm_num
      simp [he, he', hpow]

private lemma liouville_prime_pow {q : ℕ} (hq : q.Prime) (j : ℕ) :
    liouville (q ^ j) = (-1 : ℤ) ^ j := by
  induction j with
  | zero => simp [liouville_apply_one]
  | succ j ih =>
    rw [pow_succ, liouville_apply_mul, ih, liouville_apply_prime hq, pow_succ]

private lemma sum_divisors_prime_pow_liouville {q : ℕ} (hq : q.Prime) (a : ℕ) :
    ∑ d ∈ (q ^ a).divisors, liouville d = if Even a then 1 else 0 := by
  rw [Nat.divisors_prime_pow hq, Finset.sum_map]
  simpa using (Finset.sum_congr rfl fun j _ ↦ liouville_prime_pow hq j).trans
    (sum_neg_one_pow_range_succ a)

private lemma sum_divisors_mul_liouville {a b : ℕ} (hab : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, liouville d =
      (∑ d ∈ a.divisors, liouville d) * ∑ d ∈ b.divisors, liouville d := by
  have hprod : (∑ d ∈ a.divisors, liouville d) * ∑ d ∈ b.divisors, liouville d =
      ∑ x ∈ a.divisors ×ˢ b.divisors, liouville (x.1 * x.2) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ ↦ (liouville_apply_mul d₁ d₂).symm
  rw [hprod]
  symm
  refine Finset.sum_nbij (fun x : ℕ × ℕ ↦ x.1 * x.2) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hx
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hx.1.1 hx.2.1, mul_ne_zero hx.1.2 hx.2.2⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hx hy
    have hcop1 : x.1.Coprime y.2 := (hab.coprime_dvd_left hx.1.1).coprime_dvd_right hy.2.1
    have hcop2 : y.1.Coprime x.2 := (hab.coprime_dvd_left hy.1.1).coprime_dvd_right hx.2.1
    have hd1 : x.1 ∣ y.1 := hcop1.dvd_of_dvd_mul_right ⟨x.2, hxy.symm⟩
    have hd2 : y.1 ∣ x.1 := hcop2.dvd_of_dvd_mul_right ⟨y.2, hxy⟩
    have h1 : x.1 = y.1 := Nat.dvd_antisymm hd1 hd2
    have hx1_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos hx.1.1 (Nat.pos_of_ne_zero hx.1.2)
    dsimp only at hxy
    rw [h1] at hxy
    exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left (by omega) hxy)
  · intro d hd
    simp only [Finset.mem_coe, Nat.mem_divisors] at hd
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hd.1
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hd.2
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hd.2
    exact ⟨(d₁, d₂), Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd₁, ha0⟩, Nat.mem_divisors.mpr ⟨hd₂, hb0⟩⟩), rfl⟩
  · intro _ _; rfl

private lemma isSquare_prime_pow_mul_iff {q a m : ℕ} (hq : q.Prime) (hm : m ≠ 0) (hndvd : ¬ q ∣ m) :
    IsSquare (q ^ a * m) ↔ Even a ∧ IsSquare m := by
  constructor
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp only [mul_zero] at hr
      exact mul_ne_zero (pow_ne_zero a hq.ne_zero) hm hr
    have hfac := congrArg (fun x ↦ x.factorization q) hr
    rw [Nat.factorization_mul (pow_ne_zero a hq.ne_zero) hm,
      Nat.factorization_mul hr0 hr0, Finsupp.add_apply, Finsupp.add_apply,
      Nat.Prime.factorization_pow hq, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero] at hfac
    set k : ℕ := r.factorization q
    have ha_eq : a = k + k := hfac
    have hqk_dvd : q ^ k ∣ r := Nat.ordProj_dvd r q
    obtain ⟨s, hs⟩ := hqk_dvd
    have hms : q ^ a * m = q ^ a * (s * s) := by
      calc
        q ^ a * m = r * r := hr
        _ = (q ^ k * s) * (q ^ k * s) := by rw [hs]
        _ = q ^ (k + k) * (s * s) := by rw [pow_add]; ring
        _ = q ^ a * (s * s) := by rw [← ha_eq]
    exact ⟨⟨k, ha_eq⟩, ⟨s, Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos a) hms⟩⟩
  · rintro ⟨⟨k, rfl⟩, ⟨s, rfl⟩⟩
    exact ⟨q ^ k * s, by rw [pow_add]; ring⟩

/-- The divisor sum of the Liouville function is the indicator function of perfect squares:
$\sum_{d \mid n} \lambda(d) = 1$ if $n$ is a perfect square and $0$ otherwise, for all $n \ge 1$. -/
theorem sum_divisors_liouville {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, liouville d = if IsSquare n then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn1
    · simp [liouville_apply_one]
    · set q : ℕ := n.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      set a : ℕ := n.factorization q
      have ha_pos : 1 ≤ a := by
        have hq_dvd : q ∣ n := Nat.minFac_dvd n
        exact Nat.pos_of_ne_zero fun h0 ↦
          (Nat.Prime.dvd_iff_one_le_factorization hq (by omega)).mp hq_dvd |> fun h ↦ by omega
      set m : ℕ := n / q ^ a
      have hqa_dvd : q ^ a ∣ n := Nat.ordProj_dvd n q
      have hn_eq : q ^ a * m = n := Nat.mul_div_cancel' hqa_dvd
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, mul_zero] at hn_eq; omega
      have hqa_gt : 1 < q ^ a := one_lt_pow₀ hq.one_lt (by omega)
      have hm_lt : m < n := by
        calc
          m = 1 * m := (one_mul m).symm
          _ < q ^ a * m := Nat.mul_lt_mul_of_pos_right hqa_gt hm_pos
          _ = n := hn_eq
      have hndvd_m : ¬ q ∣ m := Nat.not_dvd_ordCompl hq (by omega)
      have hcop : (q ^ a).Coprime m := (hq.coprime_iff_not_dvd.mpr hndvd_m).pow_left a
      rw [← hn_eq, sum_divisors_mul_liouville hcop, sum_divisors_prime_pow_liouville hq a,
        ih m hm_lt hm_pos]
      have hiff := isSquare_prime_pow_mul_iff (a := a) hq (by omega : m ≠ 0) hndvd_m
      by_cases ha : Even a <;> by_cases hm : IsSquare m <;> simp [ha, hm, hiff]

/-! ### Elementary real-analytic bounds for the critical-line integral -/

private lemma log_le_three_mul_rpow_third {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 3 * u ^ (1 / 3 : ℝ) := by
  have h1 : Real.log (u ^ (1 / 3 : ℝ)) ≤ u ^ (1 / 3 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu _)
  rw [Real.log_rpow hu] at h1
  linarith

private lemma log_le_six_mul_rpow_sixth {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 6 * u ^ (1 / 6 : ℝ) := by
  have h1 : Real.log (u ^ (1 / 6 : ℝ)) ≤ u ^ (1 / 6 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu _)
  rw [Real.log_rpow hu] at h1
  linarith

private lemma integral_rpow_neg_three_halves_le {p : ℝ} (hp : 0 ≤ p) :
    ∫ t in (-p)..p, (|t| + 2) ^ (-(3 / 2 : ℝ)) ≤ 4 := by
  have hcont : Continuous (fun t : ℝ ↦ (|t| + 2) ^ (-(3 / 2 : ℝ))) :=
    Continuous.rpow (continuous_abs.add continuous_const) continuous_const
      (fun t ↦ Or.inl (by positivity))
  have hsplit : ∫ t in (-p)..p, (|t| + 2) ^ (-(3 / 2 : ℝ)) =
      (∫ t in (-p)..0, (|t| + 2) ^ (-(3 / 2 : ℝ))) +
        ∫ t in (0 : ℝ)..p, (|t| + 2) ^ (-(3 / 2 : ℝ)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-p) 0) (hcont.intervalIntegrable 0 p)).symm
  have hsymm : ∫ t in (-p)..0, (|t| + 2) ^ (-(3 / 2 : ℝ)) =
      ∫ t in (0 : ℝ)..p, (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -p) (b := 0)
      (f := fun t : ℝ ↦ (|t| + 2) ^ (-(3 / 2 : ℝ)))
    simpa [abs_neg] using hcomp
  have hpos_eq : ∫ t in (0 : ℝ)..p, (|t| + 2) ^ (-(3 / 2 : ℝ)) =
      ∫ t in (0 : ℝ)..p, (t + 2) ^ (-(3 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hp] at ht
    rw [abs_of_nonneg ht.1]
  have hftc : ∫ t in (0 : ℝ)..p, (t + 2) ^ (-(3 / 2 : ℝ)) =
      (-2 * (p + 2) ^ (-(1 / 2 : ℝ))) - (-2 * ((0 : ℝ) + 2) ^ (-(1 / 2 : ℝ))) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ -2 * (t + 2) ^ (-(1 / 2 : ℝ))) ?_ ?_
    · intro t ht
      rw [Set.uIcc_of_le hp] at ht
      have ht_pos : 0 < t + 2 := by linarith [ht.1]
      have hd1 : HasDerivAt (fun x : ℝ ↦ x + 2) 1 t := (hasDerivAt_id t).add_const 2
      have hd2 := (hd1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ht_pos.ne')).const_mul (-2 : ℝ)
      convert hd2 using 1
      norm_num
      ring
    · exact (ContinuousOn.rpow (f := fun t : ℝ ↦ t + 2) (g := fun _ ↦ -(3 / 2 : ℝ))
        (continuousOn_id.add continuousOn_const) continuousOn_const
        (fun t ht ↦ by
          rw [Set.uIcc_of_le hp] at ht
          exact Or.inl (by linarith [ht.1]))).intervalIntegrable
  have h2_le : ((0 : ℝ) + 2) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [zero_add, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by norm_num))
  have hp2_nn : 0 ≤ (p + 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  rw [hsplit, hsymm, hpos_eq, hftc]
  linarith

private lemma integral_rpow_neg_five_sixths_le {p : ℝ} (hp : 1 ≤ p) :
    ∫ t in (-p)..p, (|t| + 2) ^ (-(5 / 6 : ℝ)) ≤ 24 * p ^ (1 / 6 : ℝ) := by
  have hp0 : 0 ≤ p := by linarith
  have hcont : Continuous (fun t : ℝ ↦ (|t| + 2) ^ (-(5 / 6 : ℝ))) :=
    Continuous.rpow (continuous_abs.add continuous_const) continuous_const
      (fun t ↦ Or.inl (by positivity))
  have hsplit : ∫ t in (-p)..p, (|t| + 2) ^ (-(5 / 6 : ℝ)) =
      (∫ t in (-p)..0, (|t| + 2) ^ (-(5 / 6 : ℝ))) +
        ∫ t in (0 : ℝ)..p, (|t| + 2) ^ (-(5 / 6 : ℝ)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-p) 0) (hcont.intervalIntegrable 0 p)).symm
  have hsymm : ∫ t in (-p)..0, (|t| + 2) ^ (-(5 / 6 : ℝ)) =
      ∫ t in (0 : ℝ)..p, (|t| + 2) ^ (-(5 / 6 : ℝ)) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -p) (b := 0)
      (f := fun t : ℝ ↦ (|t| + 2) ^ (-(5 / 6 : ℝ)))
    simpa [abs_neg] using hcomp
  have hpos_eq : ∫ t in (0 : ℝ)..p, (|t| + 2) ^ (-(5 / 6 : ℝ)) =
      ∫ t in (0 : ℝ)..p, (t + 2) ^ (-(5 / 6 : ℝ)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hp0] at ht
    rw [abs_of_nonneg ht.1]
  have hftc : ∫ t in (0 : ℝ)..p, (t + 2) ^ (-(5 / 6 : ℝ)) =
      6 * (p + 2) ^ (1 / 6 : ℝ) - 6 * ((0 : ℝ) + 2) ^ (1 / 6 : ℝ) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ 6 * (t + 2) ^ (1 / 6 : ℝ)) ?_ ?_
    · intro t ht
      rw [Set.uIcc_of_le hp0] at ht
      have ht_pos : 0 < t + 2 := by linarith [ht.1]
      have hd1 : HasDerivAt (fun x : ℝ ↦ x + 2) 1 t := (hasDerivAt_id t).add_const 2
      have hd2 := (hd1.rpow_const (p := (1 / 6 : ℝ)) (Or.inl ht_pos.ne')).const_mul (6 : ℝ)
      convert hd2 using 1
      norm_num
      ring
    · exact (ContinuousOn.rpow (f := fun t : ℝ ↦ t + 2) (g := fun _ ↦ -(5 / 6 : ℝ))
        (continuousOn_id.add continuousOn_const) continuousOn_const
        (fun t ht ↦ by
          rw [Set.uIcc_of_le hp0] at ht
          exact Or.inl (by linarith [ht.1]))).intervalIntegrable
  have h64 : (p + 2) ^ (1 / 6 : ℝ) ≤ 2 * p ^ (1 / 6 : ℝ) := by
    have hle : p + 2 ≤ 64 * p := by linarith
    have h64_eq : (64 : ℝ) ^ (1 / 6 : ℝ) = 2 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc
      (p + 2) ^ (1 / 6 : ℝ) ≤ (64 * p) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hle (by norm_num)
      _ = (64 : ℝ) ^ (1 / 6 : ℝ) * p ^ (1 / 6 : ℝ) := Real.mul_rpow (by norm_num) hp0
      _ = 2 * p ^ (1 / 6 : ℝ) := by rw [h64_eq]
  have h2_nn : 0 ≤ ((0 : ℝ) + 2) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (by norm_num) _
  rw [hsplit, hsymm, hpos_eq, hftc]
  linarith

private lemma norm_half_add_I_mul_three_halves_ge (t : ℝ) :
    (|t| + 2) ^ 2 / 24 ≤
      ‖((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set s₁ : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  set s₂ : ℂ := (3 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs₁_sq : ‖s₁‖ ^ 2 = 1 / 4 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [s₁, add_re, div_ofNat_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im,
      I_im, mul_one, sub_self, add_zero, add_im, div_ofNat_im, one_im, zero_div, mul_im,
      zero_add]
    ring
  have hs₂_sq : ‖s₂‖ ^ 2 = 9 / 4 + t ^ 2 := by
    have hs₂_re : s₂.re = 3 / 2 := by simp [s₂]
    have hs₂_im : s₂.im = t := by simp [s₂]
    rw [Complex.sq_norm, Complex.normSq_apply, hs₂_re, hs₂_im]
    ring
  have hs₁_le_s₂ : ‖s₁‖ ≤ ‖s₂‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg s₂) ?_
    rw [hs₁_sq, hs₂_sq]
    linarith
  have hquad : (|t| + 2) ^ 2 / 24 ≤ 1 / 4 + t ^ 2 := by
    have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [sq_nonneg (|t| - 1)]
  rw [norm_mul]
  calc
    (|t| + 2) ^ 2 / 24 ≤ 1 / 4 + t ^ 2 := hquad
    _ = ‖s₁‖ * ‖s₁‖ := by rw [← sq, hs₁_sq]
    _ ≤ ‖s₁‖ * ‖s₂‖ := mul_le_mul_of_nonneg_left hs₁_le_s₂ (norm_nonneg s₁)

private lemma continuous_critical_integrand (p : ℕ) (f : ℕ → ℂ) (hp : 3 ≤ p) :
    Continuous fun t : ℝ ↦
      (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
        riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        dirichletPoly p f ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hline : Continuous (fun t : ℝ ↦ (1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have hpow : Continuous (fun t : ℝ ↦ (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have hrew : (fun t : ℝ ↦ (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦ Complex.exp (Complex.log (p : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
      funext fun t ↦ Complex.cpow_def_of_ne_zero hp_ne _
    rw [hrew]
    exact Complex.continuous_exp.comp (continuous_const.mul hline)
  have hden : Continuous (fun t : ℝ ↦
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by fun_prop
  have hden_ne : ∀ t : ℝ,
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := fun t ↦ by
    have hge := norm_half_add_I_mul_three_halves_ge t
    intro h0
    rw [h0, norm_zero] at hge
    have hpos : 0 < (|t| + 2) ^ 2 / 24 := by positivity
    linarith
  have hzeta : Continuous (fun t : ℝ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hne1 : (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h
      simp at this
    exact (differentiableAt_riemannZeta hne1).continuousAt.comp
      (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * Complex.I) hline.continuousAt
  have hpoly : Continuous (fun t : ℝ ↦ dirichletPoly p f ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have hrew : (fun t : ℝ ↦ dirichletPoly p f ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦ ∑ d ∈ Finset.Ico 1 p,
          f d * Complex.exp (Complex.log (d : ℂ) * (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) := by
      ext t
      rw [dirichletPoly_def]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ico.mp hd).1; omega)
      rw [Complex.cpow_def_of_ne_zero hd_ne]
    rw [hrew]
    fun_prop
  exact ((hpow.div hden hden_ne).mul hzeta).mul hpoly

private lemma norm_critical_integral_legendreChar_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-(p : ℝ))..(p : ℝ),
          (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
            (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
            riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
            dirichletPoly p (fun d ↦ legendreChar p d) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p := by
  obtain ⟨Cw, hCw_pos, hWeyl⟩ := RiemannZeta.exists_norm_riemannZeta_half_le
  refine ⟨5760 * Cw, by positivity, fun p _ hp3 ↦ ?_⟩
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hlog_gt : 1 < Real.log p := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      (lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast hp3))
  have hlog_pos : 0 < Real.log p := zero_lt_one.trans hlog_gt
  have h1log : 1 + Real.log p ≤ 2 * Real.log p := by linarith
  set Y : ℝ := (p : ℝ) ^ (2 / 3 : ℝ) * (1 + Real.log p) ^ 2
  have hY_ge_one : 1 ≤ Y := by
    have hp23 : 1 ≤ (p : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hp1 (by norm_num)
    have hl2 : 1 ≤ (1 + Real.log p) ^ 2 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le hp23 hl2
  set y : ℕ := Nat.ceil Y
  have hy_ge1 : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have : Y ≤ 0 := by simpa [y, h0] using Nat.le_ceil Y
    linarith
  have hY_le_y : Y ≤ (y : ℝ) := Nat.le_ceil Y
  have hy_le_2Y : (y : ℝ) ≤ 2 * Y := by
    have hlt : (y : ℝ) < Y + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hsqrtY_eq : Real.sqrt Y = (p : ℝ) ^ (1 / 3 : ℝ) * (1 + Real.log p) := by
    have hsq : ((p : ℝ) ^ (1 / 3 : ℝ) * (1 + Real.log p)) ^ 2 = Y := by
      rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (1 / 3 : ℝ)) 2,
        ← Real.rpow_mul hp_pos.le]
      norm_num [Y]
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hsqrt_y_le : Real.sqrt y ≤ 4 * (p : ℝ) ^ (1 / 3 : ℝ) * Real.log p := by
    calc
      Real.sqrt y ≤ Real.sqrt (2 * Y) := Real.sqrt_le_sqrt hy_le_2Y
      _ = Real.sqrt 2 * Real.sqrt Y := Real.sqrt_mul (by norm_num) Y
      _ ≤ 2 * Real.sqrt Y := mul_le_mul_of_nonneg_right
            (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg Y)
      _ = 2 * ((p : ℝ) ^ (1 / 3 : ℝ) * (1 + Real.log p)) := by rw [hsqrtY_eq]
      _ ≤ 2 * ((p : ℝ) ^ (1 / 3 : ℝ) * (2 * Real.log p)) := by gcongr
      _ = 4 * (p : ℝ) ^ (1 / 3 : ℝ) * Real.log p := by ring
  have hsqrt_y_ge : (p : ℝ) ^ (1 / 3 : ℝ) * (1 + Real.log p) ≤ Real.sqrt y := by
    rw [← hsqrtY_eq]
    exact Real.sqrt_le_sqrt hY_le_y
  have htail_coeff :
      Real.sqrt p * (1 + Real.log p) / Real.sqrt y ≤ (p : ℝ) ^ (1 / 6 : ℝ) := by
    have hden_pos : 0 < (p : ℝ) ^ (1 / 3 : ℝ) * (1 + Real.log p) := by positivity
    calc
      Real.sqrt p * (1 + Real.log p) / Real.sqrt y
        ≤ Real.sqrt p * (1 + Real.log p) / ((p : ℝ) ^ (1 / 3 : ℝ) * (1 + Real.log p)) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hsqrt_y_ge
      _ = (p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ^ (1 / 3 : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            have hl_ne : (1 + Real.log p) ≠ 0 := by linarith
            field_simp [hl_ne]
      _ = (p : ℝ) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_sub hp_pos]
            norm_num
  set g : ℝ → ℂ := fun t ↦
    (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
      (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
      riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
      dirichletPoly p (fun d ↦ legendreChar p d) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)
  set A₁ : ℝ := 576 * Cw * ((p : ℝ) ^ (5 / 6 : ℝ) * Real.log p)
  set A₂ : ℝ := 144 * Cw * ((p : ℝ) ^ (2 / 3 : ℝ) * Real.log p)
  set bound : ℝ → ℝ := fun t ↦
    A₁ * (|t| + 2) ^ (-(3 / 2 : ℝ)) + A₂ * (|t| + 2) ^ (-(5 / 6 : ℝ))
  have hpt : ∀ t ∈ Set.Icc (-(p : ℝ)) (p : ℝ), ‖g t‖ ≤ bound t := by
    intro t ht
    have ht_abs : |t| ≤ p := abs_le.mpr ht
    have ht2_pos : 0 < |t| + 2 := by positivity
    have hpow_norm : ‖(p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ = (p : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
      simp
    have hden_inv :
        ‖((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤
          24 * (|t| + 2) ^ (-2 : ℝ) := by
      have hge := norm_half_add_I_mul_three_halves_ge t
      have hpos : 0 < (|t| + 2) ^ 2 / 24 := by positivity
      calc
        ‖((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I)‖⁻¹
          ≤ ((|t| + 2) ^ 2 / 24)⁻¹ := inv_anti₀ hpos hge
        _ = 24 * ((|t| + 2) ^ (2 : ℝ))⁻¹ := by
            rw [inv_div, div_eq_mul_inv, Real.rpow_two]
        _ = 24 * (|t| + 2) ^ (-2 : ℝ) := by rw [← Real.rpow_neg ht2_pos.le]
    have hpoly_le :
        ‖dirichletPoly p (fun d ↦ legendreChar p d) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          8 * (p : ℝ) ^ (1 / 3 : ℝ) * Real.log p + 3 * (|t| + 2) * (p : ℝ) ^ (1 / 6 : ℝ) := by
      have hpv := norm_sum_Ico_cpow_neg_half_sub_I_le (d := p) (by omega)
        (legendreChar_isPrimitive hp2) t hy_ge1
      rw [← dirichletPoly_def] at hpv
      have h1 : 2 * Real.sqrt y ≤ 8 * (p : ℝ) ^ (1 / 3 : ℝ) * Real.log p := by linarith
      have h2 : 3 * (1 + |t|) * (Real.sqrt p * (1 + Real.log p)) / Real.sqrt y ≤
          3 * (|t| + 2) * (p : ℝ) ^ (1 / 6 : ℝ) := by
        rw [mul_div_assoc]
        exact mul_le_mul (by linarith) htail_coeff (by positivity) (by positivity)
      linarith
    have hzeta_le := hWeyl t
    have hlog_t2_le : Real.log (|t| + 2) ≤ 2 * Real.log p := by
      have hle : |t| + 2 ≤ (p : ℝ) ^ 2 := by
        have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
        nlinarith
      calc
        Real.log (|t| + 2) ≤ Real.log ((p : ℝ) ^ 2) := Real.log_le_log ht2_pos hle
        _ = 2 * Real.log p := by rw [Real.log_pow]; norm_num
    have hterm1 :
        (p : ℝ) ^ (1 / 2 : ℝ) * (24 * (|t| + 2) ^ (-2 : ℝ)) *
          (Cw * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2)) *
          (8 * (p : ℝ) ^ (1 / 3 : ℝ) * Real.log p) ≤
          A₁ * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
      have hrp : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 3 : ℝ) = (p : ℝ) ^ (5 / 6 : ℝ) := by
        rw [← Real.rpow_add hp_pos]; norm_num
      have hrt : (|t| + 2) ^ (-2 : ℝ) * (|t| + 2) ^ (1 / 6 : ℝ) * (|t| + 2) ^ (1 / 3 : ℝ) =
          (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add ht2_pos, ← Real.rpow_add ht2_pos]; norm_num
      have hlog3 := log_le_three_mul_rpow_third ht2_pos
      calc
        (p : ℝ) ^ (1 / 2 : ℝ) * (24 * (|t| + 2) ^ (-2 : ℝ)) *
            (Cw * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2)) *
            (8 * (p : ℝ) ^ (1 / 3 : ℝ) * Real.log p)
          ≤ (p : ℝ) ^ (1 / 2 : ℝ) * (24 * (|t| + 2) ^ (-2 : ℝ)) *
              (Cw * (|t| + 2) ^ (1 / 6 : ℝ) * (3 * (|t| + 2) ^ (1 / 3 : ℝ))) *
              (8 * (p : ℝ) ^ (1 / 3 : ℝ) * Real.log p) := by gcongr
        _ = 576 * Cw * (((p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 3 : ℝ)) * Real.log p) *
              ((|t| + 2) ^ (-2 : ℝ) * (|t| + 2) ^ (1 / 6 : ℝ) * (|t| + 2) ^ (1 / 3 : ℝ)) := by
            ring
        _ = A₁ * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by rw [hrp, hrt]
    have hterm2 :
        (p : ℝ) ^ (1 / 2 : ℝ) * (24 * (|t| + 2) ^ (-2 : ℝ)) *
          (Cw * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2)) *
          (3 * (|t| + 2) * (p : ℝ) ^ (1 / 6 : ℝ)) ≤
          A₂ * (|t| + 2) ^ (-(5 / 6 : ℝ)) := by
      have hrp : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 6 : ℝ) = (p : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hp_pos]; norm_num
      have hrt : (|t| + 2) ^ (-2 : ℝ) * (|t| + 2) ^ (1 / 6 : ℝ) * (|t| + 2) =
          (|t| + 2) ^ (-(5 / 6 : ℝ)) := by
        calc
          (|t| + 2) ^ (-2 : ℝ) * (|t| + 2) ^ (1 / 6 : ℝ) * (|t| + 2)
            = (|t| + 2) ^ (-2 : ℝ) * (|t| + 2) ^ (1 / 6 : ℝ) * (|t| + 2) ^ (1 : ℝ) := by
                rw [Real.rpow_one]
          _ = (|t| + 2) ^ (-(5 / 6 : ℝ)) := by
                rw [← Real.rpow_add ht2_pos, ← Real.rpow_add ht2_pos]; norm_num
      calc
        (p : ℝ) ^ (1 / 2 : ℝ) * (24 * (|t| + 2) ^ (-2 : ℝ)) *
            (Cw * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2)) *
            (3 * (|t| + 2) * (p : ℝ) ^ (1 / 6 : ℝ))
          ≤ (p : ℝ) ^ (1 / 2 : ℝ) * (24 * (|t| + 2) ^ (-2 : ℝ)) *
              (Cw * (|t| + 2) ^ (1 / 6 : ℝ) * (2 * Real.log p)) *
              (3 * (|t| + 2) * (p : ℝ) ^ (1 / 6 : ℝ)) := by gcongr
        _ = 144 * Cw * (((p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 6 : ℝ)) * Real.log p) *
              ((|t| + 2) ^ (-2 : ℝ) * (|t| + 2) ^ (1 / 6 : ℝ) * (|t| + 2)) := by ring
        _ = A₂ * (|t| + 2) ^ (-(5 / 6 : ℝ)) := by rw [hrp, hrt]
    have hgt : ‖g t‖ =
        ‖(p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ *
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖dirichletPoly p (fun d ↦ legendreChar p d) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
      dsimp only [g]
      rw [norm_mul, norm_mul, norm_div, div_eq_mul_inv]
    rw [hgt, hpow_norm]
    have hlog_nn : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
    calc
      (p : ℝ) ^ (1 / 2 : ℝ) *
          ‖((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ *
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖dirichletPoly p (fun d ↦ legendreChar p d) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (p : ℝ) ^ (1 / 2 : ℝ) * (24 * (|t| + 2) ^ (-2 : ℝ)) *
            (Cw * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2)) *
            (8 * (p : ℝ) ^ (1 / 3 : ℝ) * Real.log p + 3 * (|t| + 2) * (p : ℝ) ^ (1 / 6 : ℝ)) := by
            gcongr
      _ = (p : ℝ) ^ (1 / 2 : ℝ) * (24 * (|t| + 2) ^ (-2 : ℝ)) *
            (Cw * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2)) *
            (8 * (p : ℝ) ^ (1 / 3 : ℝ) * Real.log p) +
          (p : ℝ) ^ (1 / 2 : ℝ) * (24 * (|t| + 2) ^ (-2 : ℝ)) *
            (Cw * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2)) *
            (3 * (|t| + 2) * (p : ℝ) ^ (1 / 6 : ℝ)) := by ring
      _ ≤ bound t := add_le_add hterm1 hterm2
  have hg_int : IntervalIntegrable (fun t ↦ ‖g t‖) volume (-(p : ℝ)) (p : ℝ) :=
    ((continuous_critical_integrand p (fun d ↦ legendreChar p d) hp3).norm).intervalIntegrable _ _
  have hb1_cont : Continuous (fun t : ℝ ↦ A₁ * (|t| + 2) ^ (-(3 / 2 : ℝ))) :=
    continuous_const.mul (Continuous.rpow (continuous_abs.add continuous_const) continuous_const
      (fun _ ↦ Or.inl (by positivity)))
  have hb2_cont : Continuous (fun t : ℝ ↦ A₂ * (|t| + 2) ^ (-(5 / 6 : ℝ))) :=
    continuous_const.mul (Continuous.rpow (continuous_abs.add continuous_const) continuous_const
      (fun _ ↦ Or.inl (by positivity)))
  have hpi_inv : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hint_le :
      ‖∫ t in (-(p : ℝ))..(p : ℝ), g t‖ ≤ 5760 * Cw * (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p := by
    have h1 : ‖∫ t in (-(p : ℝ))..(p : ℝ), g t‖ ≤ ∫ t in (-(p : ℝ))..(p : ℝ), ‖g t‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    have h2 : ∫ t in (-(p : ℝ))..(p : ℝ), ‖g t‖ ≤ ∫ t in (-(p : ℝ))..(p : ℝ), bound t :=
      intervalIntegral.integral_mono_on (by linarith) hg_int
        ((hb1_cont.add hb2_cont).intervalIntegrable _ _) hpt
    have h3 : ∫ t in (-(p : ℝ))..(p : ℝ), bound t =
        A₁ * (∫ t in (-(p : ℝ))..(p : ℝ), (|t| + 2) ^ (-(3 / 2 : ℝ))) +
          A₂ * (∫ t in (-(p : ℝ))..(p : ℝ), (|t| + 2) ^ (-(5 / 6 : ℝ))) := by
      simp only [bound]
      rw [intervalIntegral.integral_add (hb1_cont.intervalIntegrable _ _)
        (hb2_cont.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h4 : A₁ * (∫ t in (-(p : ℝ))..(p : ℝ), (|t| + 2) ^ (-(3 / 2 : ℝ))) ≤
        2304 * Cw * (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p := by
      calc
        A₁ * (∫ t in (-(p : ℝ))..(p : ℝ), (|t| + 2) ^ (-(3 / 2 : ℝ)))
          ≤ A₁ * 4 := mul_le_mul_of_nonneg_left
              (integral_rpow_neg_three_halves_le hp_pos.le) (by positivity)
        _ = 2304 * Cw * (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p := by simp only [A₁]; ring
    have h5 : A₂ * (∫ t in (-(p : ℝ))..(p : ℝ), (|t| + 2) ^ (-(5 / 6 : ℝ))) ≤
        3456 * Cw * (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p := by
      have hrp : (p : ℝ) ^ (2 / 3 : ℝ) * (p : ℝ) ^ (1 / 6 : ℝ) = (p : ℝ) ^ (5 / 6 : ℝ) := by
        rw [← Real.rpow_add hp_pos]; norm_num
      calc
        A₂ * (∫ t in (-(p : ℝ))..(p : ℝ), (|t| + 2) ^ (-(5 / 6 : ℝ)))
          ≤ A₂ * (24 * (p : ℝ) ^ (1 / 6 : ℝ)) := mul_le_mul_of_nonneg_left
              (integral_rpow_neg_five_sixths_le hp1) (by positivity)
        _ = 3456 * Cw * ((p : ℝ) ^ (2 / 3 : ℝ) * (p : ℝ) ^ (1 / 6 : ℝ)) * Real.log p := by
            simp only [A₂]; ring
        _ = 3456 * Cw * (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p := by rw [hrp]
    linarith
  rw [norm_mul]
  exact (mul_le_mul hpi_inv hint_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-! ### Linnik–Vinogradov asymptotic (`lem:LiVigen`) -/

/-- **Linnik–Vinogradov smoothed convolution asymptotic (complex form)**: there exist explicit
constants $p_2 \ge 3$ and $C_2 > 0$ such that every prime $p \ge p_2$ satisfies
$\left\|\sum_{1 \le n < p} (1 - n / p) \sum_{d \mid n} \chi_p(d) - \frac{p}{2} L(1, \chi_p)\right\|
\le C_2 p^{5/6} \log p$. -/
theorem exists_smoothedConvSum_legendreChar_sub_LFunction_le :
    ∃ (p₂ : ℕ) (C₂ : ℝ), 3 ≤ p₂ ∧ 0 < C₂ ∧
      ∀ (p : ℕ) [Fact p.Prime], p₂ ≤ p →
        ‖smoothedConvSum p (fun d ↦ legendreChar p d) -
          ((p : ℂ) / 2) * (legendreChar p).LFunction 1‖ ≤
          C₂ * (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p := by
  obtain ⟨Cr, hCr_pos, hRiesz⟩ := exists_norm_smoothedConvSum_sub_residue_sub_critical_le
  obtain ⟨Cc, hCc_pos, hCrit⟩ := norm_critical_integral_legendreChar_le
  refine ⟨3, 24 * Cr + 1 + Cc, le_rfl, by positivity, fun p _ hp3 ↦ ?_⟩
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hlog_gt : 1 < Real.log p := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      (lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast hp3))
  have hlog_pos : 0 < Real.log p := zero_lt_one.trans hlog_gt
  have h1log : 1 + Real.log p ≤ 2 * Real.log p := by linarith
  set f : ℕ → ℂ := fun d ↦ legendreChar p d
  set I_crit : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (-(p : ℝ))..(p : ℝ),
      (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
        riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        dirichletPoly p f ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)
  have hstep1 : ‖smoothedConvSum p f - ((p : ℂ) / 2) * dirichletPoly p f 1 - I_crit‖ ≤
      24 * Cr * (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p := by
    have hR := hRiesz p f hp3 (fun d ↦ norm_legendreChar_le_one p d)
    have hlog_le_p : Real.log p ≤ 6 * (p : ℝ) ^ (5 / 6 : ℝ) :=
      (log_le_six_mul_rpow_sixth hp_pos).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num))
          (by norm_num))
    calc
      ‖smoothedConvSum p f - ((p : ℂ) / 2) * dirichletPoly p f 1 - I_crit‖
        ≤ Cr * (1 + Real.log p) ^ 2 := hR
      _ ≤ Cr * (2 * Real.log p) ^ 2 := by gcongr
      _ = 4 * Cr * Real.log p * Real.log p := by ring
      _ ≤ 4 * Cr * (6 * (p : ℝ) ^ (5 / 6 : ℝ)) * Real.log p := by gcongr
      _ = 24 * Cr * (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p := by ring
  have hstep2 :
      ‖((p : ℂ) / 2) * dirichletPoly p f 1 - ((p : ℂ) / 2) * (legendreChar p).LFunction 1‖ ≤
        (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p := by
    have hdp_eq : dirichletPoly p f 1 = ∑ d ∈ Finset.Icc 1 p, legendreChar p d / (d : ℂ) := by
      rw [dirichletPoly_def]
      have hsplit : Finset.Icc 1 p = insert p (Finset.Ico 1 p) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have hp_not : p ∉ Finset.Ico 1 p := by simp
      have hchip : legendreChar p (p : ZMod p) = 0 := by
        rw [ZMod.natCast_self]
        exact DirichletCharacter.map_zero' (legendreChar p) hp.ne_one
      rw [hsplit, Finset.sum_insert hp_not, hchip, zero_div, zero_add]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Complex.cpow_neg_one, div_eq_mul_inv]
    have hpv := norm_sum_Icc_div_sub_LFunction_one_le (d := p) (by omega)
      (legendreChar_isPrimitive hp2) (M := p) (by omega)
    rw [← hdp_eq] at hpv
    rw [← mul_sub, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_ofNat]
    have hsqrt_le : Real.sqrt p ≤ (p : ℝ) ^ (5 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
    calc
      (p : ℝ) / 2 * ‖dirichletPoly p f 1 - (legendreChar p).LFunction 1‖
        ≤ (p : ℝ) / 2 * (Real.sqrt p * (1 + Real.log p) / (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hpv (by positivity)
      _ = Real.sqrt p * ((1 + Real.log p) / 2) := by
            field_simp [hp_pos.ne']
      _ ≤ (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p := by
            have hhalf : (1 + Real.log p) / 2 ≤ Real.log p := by linarith
            exact mul_le_mul hsqrt_le hhalf (by positivity) (by positivity)
  have hstep3 : ‖I_crit‖ ≤ Cc * (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p := hCrit p hp3
  have hdecomp :
      smoothedConvSum p f - ((p : ℂ) / 2) * (legendreChar p).LFunction 1 =
        (smoothedConvSum p f - ((p : ℂ) / 2) * dirichletPoly p f 1 - I_crit) +
          ((((p : ℂ) / 2) * dirichletPoly p f 1 - ((p : ℂ) / 2) * (legendreChar p).LFunction 1) +
            I_crit) := by ring
  rw [hdecomp]
  calc
    ‖(smoothedConvSum p f - ((p : ℂ) / 2) * dirichletPoly p f 1 - I_crit) +
        ((((p : ℂ) / 2) * dirichletPoly p f 1 - ((p : ℂ) / 2) * (legendreChar p).LFunction 1) +
          I_crit)‖
      ≤ ‖smoothedConvSum p f - ((p : ℂ) / 2) * dirichletPoly p f 1 - I_crit‖ +
          (‖((p : ℂ) / 2) * dirichletPoly p f 1 - ((p : ℂ) / 2) * (legendreChar p).LFunction 1‖ +
            ‖I_crit‖) := (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ 24 * Cr * (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p +
          ((p : ℝ) ^ (5 / 6 : ℝ) * Real.log p + Cc * (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p) := by
        linarith
    _ = (24 * Cr + 1 + Cc) * (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p := by ring

/-- Real-valued identification of `smoothedConvSum p (fun d ↦ legendreChar p d)`. -/
theorem smoothedConvSum_legendreChar_eq_ofReal (p : ℕ) [Fact p.Prime] :
    smoothedConvSum p (fun d ↦ legendreChar p d) =
      ((∑ n ∈ Finset.Ico 1 p,
        (1 - (n : ℝ) / p) * ∑ d ∈ n.divisors, (legendreSym p d : ℝ) : ℝ) : ℂ) := by
  rw [smoothedConvSum_def]
  push_cast
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [legendreChar_natCast]

/-- **Linnik–Vinogradov smoothed convolution asymptotic (real form)**: there exist explicit
constants $p_2 \ge 3$ and $C_2 > 0$ such that every prime $p \ge p_2$ satisfies
$\left|\sum_{1 \le n < p} (1 - n / p) \sum_{d \mid n} \chi_p(d) -
\frac{p}{2} \mathrm{Re}(L(1, \chi_p))\right| \le C_2 p^{5/6} \log p$. -/
theorem exists_abs_smoothedConvSum_legendreSym_sub_LFunction_re_le :
    ∃ (p₂ : ℕ) (C₂ : ℝ), 3 ≤ p₂ ∧ 0 < C₂ ∧
      ∀ (p : ℕ) [Fact p.Prime], p₂ ≤ p →
        |(∑ n ∈ Finset.Ico 1 p, (1 - (n : ℝ) / p) * ∑ d ∈ n.divisors, (legendreSym p d : ℝ)) -
          ((p : ℝ) / 2) * ((legendreChar p).LFunction 1).re| ≤
          C₂ * (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p := by
  obtain ⟨p₂, C₂, hp₂, hC₂, hbd⟩ := exists_smoothedConvSum_legendreChar_sub_LFunction_le
  refine ⟨p₂, C₂, hp₂, hC₂, fun p _ hpp ↦ ?_⟩
  have hp2 : p ≠ 2 := by omega
  have him : ((legendreChar p).LFunction 1).im = 0 := legendreChar_LFunction_one_im_eq_zero hp2
  have hreal : (legendreChar p).LFunction 1 = (((legendreChar p).LFunction 1).re : ℂ) :=
    Complex.ext rfl (by simp [him])
  have h := hbd p hpp
  rw [smoothedConvSum_legendreChar_eq_ofReal p, hreal] at h
  have hcast :
      ((∑ n ∈ Finset.Ico 1 p,
        (1 - (n : ℝ) / p) * ∑ d ∈ n.divisors, (legendreSym p d : ℝ) : ℝ) : ℂ) -
        ((p : ℂ) / 2) * (((legendreChar p).LFunction 1).re : ℂ) =
      (((∑ n ∈ Finset.Ico 1 p,
        (1 - (n : ℝ) / p) * ∑ d ∈ n.divisors, (legendreSym p d : ℝ)) -
        ((p : ℝ) / 2) * ((legendreChar p).LFunction 1).re : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-! ### Upper bound on $L(1, \chi_p)$ when $|\mathcal{L}_\lambda(p)| = p - 1$ (`prop:LlamBd`) -/

private lemma card_filter_isSquare_Ico_le (p : ℕ) :
    (((Finset.Ico 1 p).filter IsSquare).card : ℝ) ≤ Real.sqrt p := by
  have hsub : (Finset.Ico 1 p).filter IsSquare ⊆
      (Finset.Icc 1 (Nat.sqrt p)).image (fun m ↦ m * m) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    obtain ⟨⟨hn1, hnp⟩, ⟨m, rfl⟩⟩ := hn
    refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hn1
    · exact Nat.le_sqrt.mpr hnp.le
  have hcard : ((Finset.Ico 1 p).filter IsSquare).card ≤ Nat.sqrt p := by
    calc
      ((Finset.Ico 1 p).filter IsSquare).card
        ≤ ((Finset.Icc 1 (Nat.sqrt p)).image (fun m ↦ m * m)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (Nat.sqrt p)).card := Finset.card_image_le
      _ = Nat.sqrt p := by simp [Nat.card_Icc]
  have hsqrt : (Nat.sqrt p : ℝ) ≤ Real.sqrt p := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le p
  exact (Nat.cast_le.mpr hcard).trans hsqrt

/-- **Upper bound on $L(1, \chi_p)$ from extremal Liouville convolution sum**: there exist
explicit constants $p_1 \ge 3$ and $C_1 > 0$ such that every prime $p \ge p_1$ satisfying
$|\mathcal{L}_\lambda(p)| = p - 1$ obeys $\mathrm{Re}(L(1, \chi_p)) \le C_1 (\log p) / p^{1/6}$. -/
theorem exists_LFunction_one_re_le_of_abs_liouvilleConvSum_eq :
    ∃ (p₁ : ℕ) (C₁ : ℝ), 3 ≤ p₁ ∧ 0 < C₁ ∧
      ∀ (p : ℕ) [Fact p.Prime], p₁ ≤ p →
        |liouvilleConvSum p| = (p : ℤ) - 1 →
          ((legendreChar p).LFunction 1).re ≤ C₁ * Real.log p / (p : ℝ) ^ (1 / 6 : ℝ) := by
  obtain ⟨p₂, C₂, hp₂, hC₂, hLV⟩ := exists_abs_smoothedConvSum_legendreSym_sub_LFunction_re_le
  refine ⟨p₂, 2 * (1 + C₂), hp₂, by positivity, fun p _ hpp hEq ↦ ?_⟩
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hlog_gt : 1 < Real.log p := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      (lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast (by omega : 3 ≤ p)))
  have hagree : ∀ d < p, liouville d = legendreSym p d := fun d hd ↦
    liouville_eq_legendreSym_of_abs_liouvilleConvSum_eq (by omega) hEq hd
  have hS_le :
      ∑ n ∈ Finset.Ico 1 p, (1 - (n : ℝ) / p) * ∑ d ∈ n.divisors, (legendreSym p d : ℝ) ≤
        Real.sqrt p := by
    have hrew :
        ∑ n ∈ Finset.Ico 1 p, (1 - (n : ℝ) / p) * ∑ d ∈ n.divisors, (legendreSym p d : ℝ) =
          ∑ n ∈ Finset.Ico 1 p,
            (1 - (n : ℝ) / p) * (if IsSquare n then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Ico] at hn
      congr 1
      have hsum : ∑ d ∈ n.divisors, (legendreSym p d : ℤ) = ∑ d ∈ n.divisors, liouville d := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hdn : d ≤ n := Nat.le_of_dvd hn.1 (Nat.mem_divisors.mp hd).1
        exact (hagree d (lt_of_le_of_lt hdn hn.2)).symm
      have hsumR : ∑ d ∈ n.divisors, (legendreSym p d : ℝ) =
          ((∑ d ∈ n.divisors, liouville d : ℤ) : ℝ) := by
        rw [← hsum]
        push_cast
        rfl
      rw [hsumR, sum_divisors_liouville hn.1]
      split_ifs <;> simp
    rw [hrew]
    calc
      ∑ n ∈ Finset.Ico 1 p, (1 - (n : ℝ) / p) * (if IsSquare n then (1 : ℝ) else 0)
        ≤ ∑ n ∈ Finset.Ico 1 p, (if IsSquare n then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            split_ifs
            · have hnn : 0 ≤ (n : ℝ) / p := by positivity
              linarith
            · simp
      _ = (((Finset.Ico 1 p).filter IsSquare).card : ℝ) := by
            rw [Finset.sum_boole]
      _ ≤ Real.sqrt p := card_filter_isSquare_Ico_le p
  have hLV_p := hLV p hpp
  have hsub : ((p : ℝ) / 2) * ((legendreChar p).LFunction 1).re -
      ∑ n ∈ Finset.Ico 1 p, (1 - (n : ℝ) / p) * ∑ d ∈ n.divisors, (legendreSym p d : ℝ) ≤
      C₂ * (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p :=
    (le_abs_self _).trans (by rwa [abs_sub_comm])
  have hsqrt_le : Real.sqrt p ≤ (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p := by
    calc
      Real.sqrt p = (p : ℝ) ^ (1 / 2 : ℝ) * 1 := by rw [Real.sqrt_eq_rpow, mul_one]
      _ ≤ (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)) hlog_gt.le
            zero_le_one (by positivity)
  have hmul : ((p : ℝ) / 2) * ((legendreChar p).LFunction 1).re ≤
      (1 + C₂) * (p : ℝ) ^ (5 / 6 : ℝ) * Real.log p := by
    linarith
  have hdiv : ((legendreChar p).LFunction 1).re ≤
      2 * (1 + C₂) * ((p : ℝ) ^ (5 / 6 : ℝ) / (p : ℝ)) * Real.log p := by
    have hpos2 : (0 : ℝ) < (p : ℝ) / 2 := by positivity
    rw [← le_div_iff₀' hpos2] at hmul
    convert hmul using 1
    field_simp [hp_pos.ne']
  have hpow : (p : ℝ) ^ (5 / 6 : ℝ) / (p : ℝ) = ((p : ℝ) ^ (1 / 6 : ℝ))⁻¹ := by
    calc
      (p : ℝ) ^ (5 / 6 : ℝ) / (p : ℝ)
        = (p : ℝ) ^ (5 / 6 : ℝ) / (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (p : ℝ) ^ ((5 / 6 : ℝ) - 1) := (Real.rpow_sub hp_pos _ _).symm
      _ = (p : ℝ) ^ (-(1 / 6 : ℝ)) := by norm_num
      _ = ((p : ℝ) ^ (1 / 6 : ℝ))⁻¹ := Real.rpow_neg hp_pos.le _
  rw [hpow] at hdiv
  rw [div_eq_mul_inv]
  linarith

/-- Norm form of the upper bound on $L(1, \chi_p)$ for primes $p \ge p_1$ with
$|\mathcal{L}_\lambda(p)| = p - 1$. -/
theorem exists_norm_LFunction_one_le_of_abs_liouvilleConvSum_eq :
    ∃ (p₁ : ℕ) (C₁ : ℝ), 3 ≤ p₁ ∧ 0 < C₁ ∧
      ∀ (p : ℕ) [Fact p.Prime], p₁ ≤ p →
        |liouvilleConvSum p| = (p : ℤ) - 1 →
          ‖(legendreChar p).LFunction 1‖ ≤ C₁ * Real.log p / (p : ℝ) ^ (1 / 6 : ℝ) := by
  obtain ⟨p₁, C₁, hp₁, hC₁, hbd⟩ := exists_LFunction_one_re_le_of_abs_liouvilleConvSum_eq
  refine ⟨p₁, C₁, hp₁, hC₁, fun p _ hpp hEq ↦ ?_⟩
  rw [norm_legendreChar_LFunction_one (by omega)]
  exact hbd p hpp hEq

end Papers.arxiv_2404_12117
