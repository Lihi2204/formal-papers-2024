module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal, Manu Isaacs,
   "An Elementary Method For Fast Modular Exponentiation With Factored Modulus",
   arXiv:2401.10497, https://arxiv.org/abs/2401.10497. Original paper copyright (c) 2024
   Anay Aggarwal, Manu Isaacs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.Radical.NatInt

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Radical Quotient Summatory Function and Prime Number Theorem Abel Summation Helpers

This module defines the radical quotient summatory function
$$\sum_{1 \le m \le x} \frac{m}{\mathrm{rad}(m)},$$
establishes its foundational API (`Nat.sumDivRadical_def`, `Nat.sumDivRadical_zero`,
`Nat.sumDivRadical_one`, `Nat.sumDivRadical_succ`, `Nat.sumDivRadical_four`,
`Nat.sumDivRadical_mono`, `Nat.natCast_le_sumDivRadical`), and provides Prime Number Theorem
bridges (via `TauCeti.primeIdealTheorem ℚ`) and Abel-summation prime-series estimates used by the
upper- and lower-bound asymptotics in `Papers.arxiv_2401_10497.RadicalSummatoryUpper` and
`Papers.arxiv_2401_10497.RadicalSummatoryLower`.

## Main declarations

- `Nat.sumDivRadical`: the radical quotient sum $\sum_{m \in [1, x]} m / \mathrm{rad}(m)$.
- `Nat.sumDivRadical_def`, `Nat.sumDivRadical_zero`, `Nat.sumDivRadical_one`,
  `Nat.sumDivRadical_succ`, `Nat.sumDivRadical_four`, `Nat.sumDivRadical_mono`,
  `Nat.sumDivRadical_nonneg`, `Nat.natCast_le_sumDivRadical`, `Nat.sumDivRadical_pos`,
  `Nat.one_le_sumDivRadical_div_natCast`: foundational API for `Nat.sumDivRadical`.
- `Nat.exists_theta_bounds`, `Nat.exists_card_primesLE_floor_le`,
  `Nat.sum_Ioc_prime_inv_mul_log_le`, `Nat.sum_Ioc_prime_inv_mul_log_ge`,
  `Nat.sum_Ioc_prime_log_div_rpow_le`, `Nat.tendsto_sqrt_mul_log_div_log_log`: Prime Number Theorem
  and Abel summation estimates for primes.

## Source correspondence

Foundational summatory function and prime-sum estimates supporting Section 4 of `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory UniqueFactorizationMonoid
open scoped Asymptotics Nat NumberField Topology

namespace Papers.arxiv_2401_10497



/-! ### Summatory Function `Nat.sumDivRadical` and Basic API -/

/-- The radical quotient summatory function
$\sum_{m=1}^{x} \frac{m}{\mathrm{rad}(m)}$, where $\mathrm{rad}(m)$ is the product of the
distinct prime factors of $m$. -/
noncomputable def Nat.sumDivRadical (x : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 x, (m : ℝ) / ((UniqueFactorizationMonoid.radical m : ℕ) : ℝ)

/-- Explicit definition of `Nat.sumDivRadical` as a sum over `Finset.Icc 1 x`. -/
theorem Nat.sumDivRadical_def (x : ℕ) :
    sumDivRadical x =
      ∑ m ∈ Finset.Icc 1 x, (m : ℝ) / ((UniqueFactorizationMonoid.radical m : ℕ) : ℝ) :=
  rfl

@[simp, grind =]
theorem Nat.sumDivRadical_zero : sumDivRadical 0 = 0 := by
  simp [sumDivRadical]

@[simp, grind =]
theorem Nat.sumDivRadical_one : sumDivRadical 1 = 1 := by
  simp [sumDivRadical]

/-- Stepwise recurrence for `Nat.sumDivRadical` at `x + 1`. -/
theorem Nat.sumDivRadical_succ (x : ℕ) :
    sumDivRadical (x + 1) =
      sumDivRadical x +
        ((x + 1 : ℕ) : ℝ) / ((UniqueFactorizationMonoid.radical (x + 1) : ℕ) : ℝ) := by
  rw [sumDivRadical, sumDivRadical, Finset.sum_Icc_succ_top (Nat.le_add_left 1 x)]

/-- Benchmark evaluation at $x = 4$, where $4 / \mathrm{rad}(4) = 2$ makes the sum strictly exceed
$x$: $\sum_{m=1}^{4} m / \mathrm{rad}(m) = 1 + 1 + 1 + 2 = 5$. -/
theorem Nat.sumDivRadical_four : sumDivRadical 4 = 5 := by
  have h2 : UniqueFactorizationMonoid.radical (2 : ℕ) = 2 := by
    simpa using UniqueFactorizationMonoid.radical_of_prime Nat.prime_two.prime
  have h3 : UniqueFactorizationMonoid.radical (3 : ℕ) = 3 := by
    simpa using UniqueFactorizationMonoid.radical_of_prime Nat.prime_three.prime
  have h4 : UniqueFactorizationMonoid.radical (4 : ℕ) = 2 := by
    change UniqueFactorizationMonoid.radical ((2 : ℕ) ^ 2) = 2
    simpa using UniqueFactorizationMonoid.radical_pow_of_prime Nat.prime_two.prime two_ne_zero
  rw [sumDivRadical_succ 3, sumDivRadical_succ 2, sumDivRadical_succ 1, sumDivRadical_one]
  norm_num [h2, h3, h4]

/-- `Nat.sumDivRadical` is monotone on `ℕ`. -/
theorem Nat.sumDivRadical_mono : Monotone sumDivRadical := by
  refine monotone_nat_of_le_succ fun x ↦ ?_
  rw [sumDivRadical_succ]
  have hrad : (0 : ℝ) < ((UniqueFactorizationMonoid.radical (x + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.radical_pos (x + 1))
  linarith [div_nonneg (Nat.cast_nonneg (x + 1)) hrad.le]

/-- `Nat.sumDivRadical x` is nonnegative for every `x : ℕ`. -/
theorem Nat.sumDivRadical_nonneg (x : ℕ) : 0 ≤ sumDivRadical x := by
  simpa using sumDivRadical_mono (Nat.zero_le x)

/-- Every positive integer `m` satisfies `(x : ℝ) ≤ sumDivRadical x` because
`radical m ≤ m` for all `1 ≤ m`. -/
theorem Nat.natCast_le_sumDivRadical (x : ℕ) : (x : ℝ) ≤ sumDivRadical x := by
  induction x with
  | zero => simp
  | succ n ih =>
    rw [sumDivRadical_succ, Nat.cast_add, Nat.cast_one]
    have hrad_pos : (0 : ℝ) < ((UniqueFactorizationMonoid.radical (n + 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.radical_pos (n + 1))
    have hrad_le :
        ((UniqueFactorizationMonoid.radical (n + 1) : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.radical_le_self_iff.mpr (Nat.succ_ne_zero n))
    have hterm :
        1 ≤ ((n + 1 : ℕ) : ℝ) / ((UniqueFactorizationMonoid.radical (n + 1) : ℕ) : ℝ) :=
      (one_le_div hrad_pos).mpr hrad_le
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    rw [hcast] at hterm
    linarith

/-- `Nat.sumDivRadical x` is strictly positive for `1 ≤ x`. -/
theorem Nat.sumDivRadical_pos {x : ℕ} (hx : 1 ≤ x) : 0 < sumDivRadical x := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  exact hx_pos.trans_le (natCast_le_sumDivRadical x)

/-- For `1 ≤ x`, the normalized ratio `sumDivRadical x / x` is at least `1`. -/
theorem Nat.one_le_sumDivRadical_div_natCast {x : ℕ} (hx : 1 ≤ x) :
    1 ≤ sumDivRadical x / (x : ℝ) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  exact (one_le_div hx_pos).mpr (natCast_le_sumDivRadical x)

/-! ### Prime Number Theorem Bridges and Abel Summation Prime-Series Estimates -/

private lemma Nat.rat_primeSummatory_eq_sum_primesLE (f : ℕ → ℝ) (x : ℝ) :
    TauCeti.primeSummatory ℚ (fun v ↦ f (Ideal.absNorm v.asIdeal)) x =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p := by
  classical
  rw [TauCeti.primeSummatory_apply]
  refine Finset.sum_bij (fun v _ ↦ Ideal.absNorm v.asIdeal) ?_ ?_ ?_ ?_
  · intro v hv
    rw [TauCeti.mem_normLE] at hv
    have hp : (Ideal.absNorm v.asIdeal).Prime := by
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact Rat.HeightOneSpectrum.prime_natGenerator v
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hv, hp⟩
  · intro v₁ _ v₂ _ h
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at h
    exact (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective (Subtype.ext h)
  · intro p hp
    rw [Nat.mem_primesLE] at hp
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp.2
    refine ⟨v, ?_, hv⟩
    rw [TauCeti.mem_normLE, hv]
    have hx0 : 0 ≤ x := by
      by_contra hlt
      push Not at hlt
      have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (hlt.trans zero_lt_one)
      exact hp.2.ne_zero (Nat.eq_zero_of_le_zero (hfl ▸ hp.1))
    exact (Nat.le_floor_iff hx0).mp hp.1
  · intro _ _; rfl

private lemma Nat.rat_primeTheta_eq_chebyshev_theta (x : ℝ) :
    TauCeti.primeTheta ℚ Set.univ x = Chebyshev.theta x := by
  rw [TauCeti.primeTheta_apply, Chebyshev.theta_eq_sum_primesLE, ← TauCeti.primeSummatory_apply]
  simpa [Set.indicator_univ] using rat_primeSummatory_eq_sum_primesLE (fun p ↦ Real.log (p : ℝ)) x

private lemma Nat.rat_primeCount_eq_primeCounting (x : ℝ) :
    TauCeti.primeCount ℚ Set.univ x = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  rw [TauCeti.primeCount_apply]
  have h := rat_primeSummatory_eq_sum_primesLE (fun _ ↦ (1 : ℝ)) x
  rw [TauCeti.primeSummatory_apply] at h
  have hcard : (Nat.primesLE ⌊x⌋₊).card = Nat.primeCounting ⌊x⌋₊ := by
    rw [Nat.primesLE, Nat.primeCounting, Nat.primeCounting',
      Nat.count_eq_card_filter_range, Nat.primesBelow_eq_filter_range]
  simpa [Set.indicator_univ, hcard] using h

private lemma Nat.theta_isEquivalent_id :
    Chebyshev.theta ~[atTop] (fun x : ℝ ↦ x) := by
  have h := (TauCeti.primeIdealTheorem ℚ).2.1
  rwa [show TauCeti.primeTheta ℚ Set.univ = Chebyshev.theta from
    funext rat_primeTheta_eq_chebyshev_theta] at h

private lemma Nat.primeCounting_floor_isEquivalent_div_log :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (fun x : ℝ ↦ x / Real.log x) := by
  have h := TauCeti.primeCount_univ_isEquivalent_div_log ℚ
  rwa [show TauCeti.primeCount ℚ Set.univ = (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) from
    funext rat_primeCount_eq_primeCounting] at h

/-- Effective PNT Chebyshev $\vartheta(t) = (1 + o(1)) t$ bounds above threshold $A_0 \ge 3$. -/
theorem Nat.exists_theta_bounds {δ : ℝ} (hδ : 0 < δ) :
    ∃ A₀ : ℝ, 3 ≤ A₀ ∧ ∀ t : ℝ, A₀ ≤ t →
      (1 - δ) * t ≤ Chebyshev.theta t ∧ Chebyshev.theta t ≤ (1 + δ) * t := by
  have htheta : Chebyshev.theta ~[atTop] (fun x : ℝ ↦ x) := theta_isEquivalent_id
  have hlim : Tendsto (fun t : ℝ ↦ Chebyshev.theta t / t) atTop (𝓝 1) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one] at htheta
    · exact htheta
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using ht.ne'
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hlim δ hδ
  refine ⟨max X₀ 3, le_max_right X₀ 3, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) ((le_max_right X₀ 3).trans ht)
  have hdist := hX₀ t ((le_max_left X₀ 3).trans ht)
  rw [Real.dist_eq, abs_lt] at hdist
  constructor
  · exact (le_div_iff₀ ht_pos).mp (by linarith)
  · exact (div_le_iff₀ ht_pos).mp (by linarith)

/-- Prime-counting upper bound $\pi(z) \le 2 z / \log z$ for sufficiently large $z \ge Z_0 \ge 3$.
-/
theorem Nat.exists_card_primesLE_floor_le :
    ∃ Z₀ : ℝ, 3 ≤ Z₀ ∧ ∀ z : ℝ, Z₀ ≤ z →
      ((Nat.primesLE ⌊z⌋₊).card : ℝ) ≤ 2 * z / Real.log z := by
  have hpi :
      (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (fun x : ℝ ↦ x / Real.log x) :=
    primeCounting_floor_isEquivalent_div_log
  have hlim : Tendsto
      (fun z : ℝ ↦ (Nat.primeCounting ⌊z⌋₊ : ℝ) / (z / Real.log z)) atTop (𝓝 1) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one] at hpi
    · exact hpi
    · filter_upwards [eventually_ge_atTop (3 : ℝ)] with z hz
      have hz0 : (0 : ℝ) < z := lt_of_lt_of_le (by norm_num) hz
      have hlz : (0 : ℝ) < Real.log z := Real.log_pos (lt_of_lt_of_le (by norm_num) hz)
      exact div_ne_zero hz0.ne' hlz.ne'
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  refine ⟨max X₀ 3, le_max_right X₀ 3, fun z hz ↦ ?_⟩
  have hz3 : (3 : ℝ) ≤ z := (le_max_right X₀ 3).trans hz
  have hz0 : (0 : ℝ) < z := lt_of_lt_of_le (by norm_num) hz3
  have hlz : (0 : ℝ) < Real.log z := Real.log_pos (lt_of_lt_of_le (by norm_num) hz3)
  have hdiv_pos : (0 : ℝ) < z / Real.log z := _root_.div_pos hz0 hlz
  have hdist := hX₀ z ((le_max_left X₀ 3).trans hz)
  rw [Real.dist_eq, abs_lt] at hdist
  have hcard : (Nat.primesLE ⌊z⌋₊).card = Nat.primeCounting ⌊z⌋₊ := by
    rw [Nat.primesLE, Nat.primeCounting, Nat.primeCounting',
      Nat.count_eq_card_filter_range, Nat.primesBelow_eq_filter_range]
  rw [hcard]
  have hle : (Nat.primeCounting ⌊z⌋₊ : ℝ) ≤ 2 * (z / Real.log z) :=
    (div_le_iff₀ hdiv_pos).mp (by linarith)
  linarith [mul_div_assoc (2 : ℝ) z (Real.log z)]

private lemma Nat.primeThetaIndicator_sum_eq (t : ℝ) :
    ∑ k ∈ Finset.Icc 0 ⌊t⌋₊,
        Set.indicator (Set.ofPred Nat.Prime) (fun n ↦ Real.log (n : ℝ)) k =
      Chebyshev.theta t := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Set.indicator_apply]

private lemma Nat.hasDerivAt_inv_id_mul_log_sq {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun x : ℝ ↦ (x * (Real.log x) ^ 2)⁻¹)
      (-((Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3))) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  have hlog0 : Real.log t ≠ 0 := hlog.ne'
  have hden0 : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog0)
  have h1 : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 2) (2 * Real.log t * t⁻¹) t := by
    have h := (Real.hasDerivAt_log ht0).pow 2
    convert h using 1
    ring
  have h2 : HasDerivAt (fun x : ℝ ↦ x * (Real.log x) ^ 2)
      (1 * (Real.log t) ^ 2 + t * (2 * Real.log t * t⁻¹)) t :=
    (hasDerivAt_id t).mul h1
  convert h2.inv hden0 using 1
  field_simp

private lemma Nat.abel_sum_prime_inv_mul_log_eq {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1 / ((p : ℝ) * Real.log (p : ℝ))) =
      Chebyshev.theta b / (b * (Real.log b) ^ 2) -
        Chebyshev.theta a / (a * (Real.log a) ^ 2) +
        ∫ t in a..b, ((Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3)) * Chebyshev.theta t := by
  let c : ℕ → ℝ := Set.indicator (Set.ofPred Nat.Prime) (fun n ↦ Real.log (n : ℝ))
  let f : ℝ → ℝ := fun t ↦ (t * (Real.log t) ^ 2)⁻¹
  let g : ℝ → ℝ := fun t ↦ -((Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3))
  have hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t :=
    fun t ht ↦ (hasDerivAt_inv_id_mul_log_sq (ha.trans ht.1)).differentiableAt
  have hf_deriv : ∀ t ∈ Set.Icc a b, deriv f t = g t :=
    fun t ht ↦ (hasDerivAt_inv_id_mul_log_sq (ha.trans ht.1)).deriv
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    intro t ht
    have ht2 : 2 ≤ t := ha.trans ht.1
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hden0 : t ^ 2 * (Real.log t) ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 3 hlog0)
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hf_int : IntegrableOn (deriv f) (Set.Icc a b) :=
    hg_cont.integrableOn_Icc.congr_fun (fun t ht ↦ (hf_deriv t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c (by linarith : 0 ≤ a) hab hf_diff hf_int
  have hsum_lhs :
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (k : ℝ) * c k =
        ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1 / ((p : ℝ) * Real.log (p : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkp : k.Prime
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hkp.two_le
      have hlog0 : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
      simp only [c, f, Set.indicator_of_mem (Set.mem_ofPred_eq.mpr hkp), hkp, ↓reduceIte]
      field_simp
    · simp [c, Set.indicator_of_notMem, hkp]
  have hint_eq :
      ∫ t in Set.Ioc a b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
        -∫ t in a..b, ((Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3)) * Chebyshev.theta t := by
    rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    rw [hf_deriv t ht, primeThetaIndicator_sum_eq t]
    simp only [g, neg_mul]
  rw [hsum_lhs, primeThetaIndicator_sum_eq b, primeThetaIndicator_sum_eq a, hint_eq] at habel
  rw [habel]
  simp only [f]
  ring

private lemma Nat.intervalIntegrable_log_add_two_div_id_mul_log_cube {a b : ℝ} (ha : 2 ≤ a)
    (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.log t + 2) / (t * (Real.log t) ^ 3)) volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
  rw [Set.uIcc_of_le hab] at ht
  have ht2 : 2 ≤ t := ha.trans ht.1
  have ht0 : t ≠ 0 := by linarith
  have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hden0 : t * (Real.log t) ^ 3 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 3 hlog0)
  exact ContinuousAt.continuousWithinAt (by fun_prop)

private lemma Nat.integral_log_add_two_div_id_mul_log_cube {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, (Real.log t + 2) / (t * (Real.log t) ^ 3) =
      1 / Real.log a + 1 / (Real.log a) ^ 2 - 1 / Real.log b - 1 / (Real.log b) ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ -(1 / Real.log t) - 1 / (Real.log t) ^ 2
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt F ((Real.log t + 2) / (t * (Real.log t) ^ 3)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht2 : 2 ≤ t := ha.trans ht.1
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ (Real.log x)⁻¹) (-(t⁻¹ / (Real.log t) ^ 2)) t := by
      have h := (Real.hasDerivAt_log ht0).inv hlog0
      convert h using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ ↦ ((Real.log x) ^ 2)⁻¹)
        (-(2 * Real.log t * t⁻¹ / ((Real.log t) ^ 2) ^ 2)) t := by
      have h := (Real.hasDerivAt_log ht0).pow 2
      have h' : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 2) (2 * Real.log t * t⁻¹) t := by
        convert h using 1
        ring
      have hi := h'.inv (pow_ne_zero 2 hlog0)
      convert hi using 1
      ring
    have hF : HasDerivAt (fun x : ℝ ↦ -(Real.log x)⁻¹ - ((Real.log x) ^ 2)⁻¹)
        (-(-(t⁻¹ / (Real.log t) ^ 2)) - -(2 * Real.log t * t⁻¹ / ((Real.log t) ^ 2) ^ 2)) t :=
      h1.neg.sub h2
    convert hF using 1
    · ext x; simp [F, one_div]
    · field_simp; ring
  have hint := intervalIntegrable_log_add_two_div_id_mul_log_cube ha hab
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  ring

private lemma Nat.intervalIntegrable_theta_mul_log_add_two {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun t : ℝ ↦ ((Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3)) * Chebyshev.theta t)
      volume a b := by
  let c : ℕ → ℝ := Set.indicator (Set.ofPred Nat.Prime) (fun n ↦ Real.log (n : ℝ))
  let g : ℝ → ℝ := fun t ↦ (Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3)
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    intro t ht
    have ht2 : 2 ≤ t := ha.trans ht.1
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hden0 : t ^ 2 * (Real.log t) ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 3 hlog0)
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hint_on : IntegrableOn (fun t ↦ g t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) (Set.Icc a b) volume :=
    integrableOn_mul_sum_Icc (m := 0) c (by linarith : 0 ≤ a) hg_cont.integrableOn_Icc
  have hint_eq : IntegrableOn
      (fun t : ℝ ↦ ((Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3)) * Chebyshev.theta t)
      (Set.Icc a b) volume := by
    refine hint_on.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
    dsimp only [g]
    rw [primeThetaIndicator_sum_eq t]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hint_eq

/-- Abel-summation upper bound on $\sum_{a < p \le b} \frac{1}{p \log p}$ from
$\vartheta(t) \le C t$. -/
theorem Nat.sum_Ioc_prime_inv_mul_log_le {a b C : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hC : 0 ≤ C)
    (htheta : ∀ t ∈ Set.Icc a b, Chebyshev.theta t ≤ C * t) :
    (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1 / ((p : ℝ) * Real.log (p : ℝ))) ≤
      C * (1 / Real.log a + 1 / (Real.log a) ^ 2) := by
  rw [abel_sum_prime_inv_mul_log_eq ha hab]
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have hterm1 : Chebyshev.theta b / (b * (Real.log b) ^ 2) ≤ C / (Real.log b) ^ 2 := by
    have hb_le := htheta b ⟨hab, le_rfl⟩
    calc Chebyshev.theta b / (b * (Real.log b) ^ 2)
        ≤ (C * b) / (b * (Real.log b) ^ 2) :=
          div_le_div_of_nonneg_right hb_le (by positivity)
      _ = C / (Real.log b) ^ 2 := by field_simp
  have hterm2 : 0 ≤ Chebyshev.theta a / (a * (Real.log a) ^ 2) := by
    have := Chebyshev.theta_nonneg a
    positivity
  have hint_const :
      IntervalIntegrable (fun t : ℝ ↦ C * ((Real.log t + 2) / (t * (Real.log t) ^ 3)))
        volume a b :=
    (intervalIntegrable_log_add_two_div_id_mul_log_cube ha hab).const_mul C
  have hterm3 :
      ∫ t in a..b, ((Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3)) * Chebyshev.theta t ≤
        C * (1 / Real.log a + 1 / (Real.log a) ^ 2 - 1 / Real.log b - 1 / (Real.log b) ^ 2) := by
    rw [← integral_log_add_two_div_id_mul_log_cube ha hab, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (intervalIntegrable_theta_mul_log_add_two ha hab)
      hint_const fun t ht ↦ ?_
    have ht2 : 2 ≤ t := ha.trans ht.1
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have hnum_nn : 0 ≤ (Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3) := by positivity
    calc ((Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3)) * Chebyshev.theta t
        ≤ ((Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3)) * (C * t) :=
          mul_le_mul_of_nonneg_left (htheta t ht) hnum_nn
      _ = C * ((Real.log t + 2) / (t * (Real.log t) ^ 3)) := by field_simp
  have hlb_nn : 0 ≤ C / Real.log b := by positivity
  linarith [show C / (Real.log b) ^ 2 +
      C * (1 / Real.log a + 1 / (Real.log a) ^ 2 - 1 / Real.log b - 1 / (Real.log b) ^ 2) =
      C * (1 / Real.log a + 1 / (Real.log a) ^ 2) - C / Real.log b by ring]

/-- Abel-summation lower bound on $\sum_{a < p \le b} \frac{1}{p \log p}$ from
$c_0 t \le \vartheta(t) \le C_0 t$. -/
theorem Nat.sum_Ioc_prime_inv_mul_log_ge {a b c₀ C₀ : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (htheta : ∀ t ∈ Set.Icc a b, c₀ * t ≤ Chebyshev.theta t ∧ Chebyshev.theta t ≤ C₀ * t) :
    c₀ / Real.log a - (C₀ - c₀) / (Real.log a) ^ 2 - c₀ / Real.log b ≤
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1 / ((p : ℝ) * Real.log (p : ℝ)) := by
  rw [abel_sum_prime_inv_mul_log_eq ha hab]
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have hterm1 : c₀ / (Real.log b) ^ 2 ≤ Chebyshev.theta b / (b * (Real.log b) ^ 2) := by
    calc c₀ / (Real.log b) ^ 2 = (c₀ * b) / (b * (Real.log b) ^ 2) := by field_simp
      _ ≤ Chebyshev.theta b / (b * (Real.log b) ^ 2) :=
          div_le_div_of_nonneg_right (htheta b ⟨hab, le_rfl⟩).1 (by positivity)
  have hterm2 : Chebyshev.theta a / (a * (Real.log a) ^ 2) ≤ C₀ / (Real.log a) ^ 2 := by
    calc Chebyshev.theta a / (a * (Real.log a) ^ 2)
        ≤ (C₀ * a) / (a * (Real.log a) ^ 2) :=
          div_le_div_of_nonneg_right (htheta a ⟨le_rfl, hab⟩).2 (by positivity)
      _ = C₀ / (Real.log a) ^ 2 := by field_simp
  have hint_const :
      IntervalIntegrable (fun t : ℝ ↦ c₀ * ((Real.log t + 2) / (t * (Real.log t) ^ 3)))
        volume a b :=
    (intervalIntegrable_log_add_two_div_id_mul_log_cube ha hab).const_mul c₀
  have hterm3 :
      c₀ * (1 / Real.log a + 1 / (Real.log a) ^ 2 - 1 / Real.log b - 1 / (Real.log b) ^ 2) ≤
        ∫ t in a..b, ((Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3)) * Chebyshev.theta t := by
    rw [← integral_log_add_two_div_id_mul_log_cube ha hab, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab hint_const
      (intervalIntegrable_theta_mul_log_add_two ha hab) fun t ht ↦ ?_
    have ht2 : 2 ≤ t := ha.trans ht.1
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have hnum_nn : 0 ≤ (Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3) := by positivity
    calc c₀ * ((Real.log t + 2) / (t * (Real.log t) ^ 3))
        = ((Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3)) * (c₀ * t) := by field_simp
      _ ≤ ((Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3)) * Chebyshev.theta t :=
          mul_le_mul_of_nonneg_left (htheta t ht).1 hnum_nn
  linarith [show c₀ / Real.log a - (C₀ - c₀) / (Real.log a) ^ 2 - c₀ / Real.log b =
    c₀ / (Real.log b) ^ 2 - C₀ / (Real.log a) ^ 2 +
      c₀ * (1 / Real.log a + 1 / (Real.log a) ^ 2 - 1 / Real.log b - 1 / (Real.log b) ^ 2) by
    ring]

/-- Abel-summation upper bound on $\sum_{a < p \le b} \frac{\log p}{p^{1 + \sigma}}$ for
$\sigma > 0$. -/
theorem Nat.sum_Ioc_prime_log_div_rpow_le {a b σ : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hσ : 0 < σ) :
    (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ^ (1 + σ)) ≤
      Real.log 4 * (b ^ (-σ) + ((1 + σ) / σ) * a ^ (-σ)) := by
  let c : ℕ → ℝ := Set.indicator (Set.ofPred Nat.Prime) (fun n ↦ Real.log (n : ℝ))
  let f : ℝ → ℝ := fun t ↦ t ^ (-(1 + σ))
  let g : ℝ → ℝ := fun t ↦ -(1 + σ) * t ^ (-(2 + σ))
  have hf_hasDeriv : ∀ t ∈ Set.Icc a b, HasDerivAt f (g t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ha.trans ht.1]
    have h := Real.hasDerivAt_rpow_const (p := -(1 + σ)) (Or.inl ht0)
    convert h using 1
    simp only [g]
    ring_nf
  have hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t :=
    fun t ht ↦ (hf_hasDeriv t ht).differentiableAt
  have hf_deriv : ∀ t ∈ Set.Icc a b, deriv f t = g t :=
    fun t ht ↦ (hf_hasDeriv t ht).deriv
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ha.trans ht.1]
    exact ((Real.continuousAt_rpow_const t (-(2 + σ)) (Or.inl ht0)).const_mul
      (-(1 + σ))).continuousWithinAt
  have hf_int : IntegrableOn (deriv f) (Set.Icc a b) :=
    hg_cont.integrableOn_Icc.congr_fun (fun t ht ↦ (hf_deriv t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c (by linarith : 0 ≤ a) hab hf_diff hf_int
  have hsum_lhs :
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (k : ℝ) * c k =
        ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ^ (1 + σ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkp : k.Prime
    · have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkp.pos
      simp only [c, f, Set.indicator_of_mem (Set.mem_ofPred_eq.mpr hkp), hkp, ↓reduceIte]
      rw [Real.rpow_neg hk0.le, inv_mul_eq_div]
    · simp [c, Set.indicator_of_notMem, hkp]
  have hint_eq :
      ∫ t in Set.Ioc a b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
        -∫ t in a..b, ((1 + σ) * t ^ (-(2 + σ))) * Chebyshev.theta t := by
    rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    rw [hf_deriv t ht, primeThetaIndicator_sum_eq t]
    simp only [g, neg_mul]
  have hint_th_rpow :
      IntervalIntegrable (fun t : ℝ ↦ ((1 + σ) * t ^ (-(2 + σ))) * Chebyshev.theta t)
        volume a b := by
    have hg_pos_cont : ContinuousOn (fun t : ℝ ↦ (1 + σ) * t ^ (-(2 + σ))) (Set.Icc a b) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ha.trans ht.1]
      exact ((Real.continuousAt_rpow_const t (-(2 + σ)) (Or.inl ht0)).const_mul
        (1 + σ)).continuousWithinAt
    have hint_on := integrableOn_mul_sum_Icc (m := 0) c (by linarith : 0 ≤ a)
      hg_pos_cont.integrableOn_Icc
    have hint_eq : IntegrableOn
        (fun t : ℝ ↦ ((1 + σ) * t ^ (-(2 + σ))) * Chebyshev.theta t) (Set.Icc a b) volume := by
      refine hint_on.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
      dsimp only
      rw [primeThetaIndicator_sum_eq t]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hint_eq
  have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 + σ))) volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ha.trans ht.1]
    exact (Real.continuousAt_rpow_const t (-(1 + σ)) (Or.inl ht0)).continuousWithinAt
  have hint_val :
      ∫ t in a..b, t ^ (-(1 + σ)) = (1 / σ) * (a ^ (-σ) - b ^ (-σ)) := by
    have hderivF : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ ↦ -(1 / σ) * x ^ (-σ)) (t ^ (-(1 + σ))) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht0 : t ≠ 0 := by linarith [ha.trans ht.1]
      have h := (Real.hasDerivAt_rpow_const (p := -σ) (Or.inl ht0)).const_mul (-(1 / σ))
      convert h using 1
      have hexp : -σ - 1 = -(1 + σ) := by ring
      rw [hexp]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderivF hint_rpow]
    ring
  have hterm1 : f b * Chebyshev.theta b ≤ Real.log 4 * b ^ (-σ) := by
    have hb0 : 0 < b := by linarith
    have hth := Chebyshev.theta_le_log4_mul_x hb0.le
    calc f b * Chebyshev.theta b
        ≤ f b * (Real.log 4 * b) :=
          mul_le_mul_of_nonneg_left hth (Real.rpow_nonneg hb0.le _)
      _ = Real.log 4 * (b ^ (-(1 + σ)) * b ^ (1 : ℝ)) := by simp [f]; ring
      _ = Real.log 4 * b ^ (-σ) := by
          rw [← Real.rpow_add hb0, show -(1 + σ) + 1 = -σ by ring]
  have hterm2 : 0 ≤ f a * Chebyshev.theta a := by
    have ha0 : 0 ≤ a := by linarith
    have := Chebyshev.theta_nonneg a
    exact mul_nonneg (Real.rpow_nonneg ha0 _) this
  have hterm3 :
      ∫ t in a..b, ((1 + σ) * t ^ (-(2 + σ))) * Chebyshev.theta t ≤
        Real.log 4 * (1 + σ) * ((1 / σ) * (a ^ (-σ) - b ^ (-σ))) := by
    rw [← hint_val, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab hint_th_rpow
      (hint_rpow.const_mul (Real.log 4 * (1 + σ))) fun t ht ↦ ?_
    have ht0 : 0 < t := by linarith [ha.trans ht.1]
    have hth := Chebyshev.theta_le_log4_mul_x ht0.le
    have hcoeff : 0 ≤ (1 + σ) * t ^ (-(2 + σ)) := by positivity
    calc ((1 + σ) * t ^ (-(2 + σ))) * Chebyshev.theta t
        ≤ ((1 + σ) * t ^ (-(2 + σ))) * (Real.log 4 * t) :=
          mul_le_mul_of_nonneg_left hth hcoeff
      _ = Real.log 4 * (1 + σ) * (t ^ (-(2 + σ)) * t ^ (1 : ℝ)) := by simp; ring
      _ = Real.log 4 * (1 + σ) * t ^ (-(1 + σ)) := by
          rw [← Real.rpow_add ht0, show -(2 + σ) + 1 = -(1 + σ) by ring]
  have hb_neg_nn : 0 ≤ b ^ (-σ) := Real.rpow_nonneg (by linarith) _
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [hsum_lhs, primeThetaIndicator_sum_eq b, primeThetaIndicator_sum_eq a, hint_eq] at habel
  calc (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ^ (1 + σ))
      = f b * Chebyshev.theta b - f a * Chebyshev.theta a +
          ∫ t in a..b, ((1 + σ) * t ^ (-(2 + σ))) * Chebyshev.theta t := by
          rw [habel]; ring
    _ ≤ Real.log 4 * b ^ (-σ) - 0 +
          Real.log 4 * (1 + σ) * ((1 / σ) * (a ^ (-σ) - b ^ (-σ))) := by linarith
    _ ≤ Real.log 4 * b ^ (-σ) + Real.log 4 * (1 + σ) * ((1 / σ) * a ^ (-σ)) := by
          have hsub_le : a ^ (-σ) - b ^ (-σ) ≤ a ^ (-σ) := sub_le_self _ hb_neg_nn
          have hmul_nn : 0 ≤ Real.log 4 * (1 + σ) * (1 / σ) := by positivity
          nlinarith
    _ = Real.log 4 * (b ^ (-σ) + ((1 + σ) / σ) * a ^ (-σ)) := by ring

/-- Divergence of $\sqrt{c \log x / \log \log x}$ as $x \to \infty$ for $c > 0$. -/
theorem Nat.tendsto_sqrt_mul_log_div_log_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℕ ↦ Real.sqrt (c * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))))
      atTop atTop := by
  have hl₁_top : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun u : ℝ ↦ u / Real.log u) atTop atTop := by
    have hlo : Real.log =o[atTop] (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      hlo.tendsto_div_nhds_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with u hu1 hle
    have hlog_pos : 0 < Real.log u := Real.log_pos hu1
    have hrpow_pos : 0 < u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hlog_le : Real.log u ≤ u ^ (1 / 2 : ℝ) := (div_le_one hrpow_pos).mp hle
    rw [le_div_iff₀ hlog_pos]
    calc u ^ (1 / 2 : ℝ) * Real.log u
        ≤ u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hlog_le hrpow_pos.le
      _ = u := by rw [← Real.rpow_add (by linarith)]; norm_num
  have hmul : Tendsto (fun x : ℕ ↦ c * (Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))))
      atTop atTop :=
    Tendsto.const_mul_atTop hc (hdiv.comp hl₁_top)
  refine (Real.tendsto_sqrt_atTop.comp hmul).congr fun x ↦ ?_
  simp only [Function.comp_apply, mul_div_assoc]




end Papers.arxiv_2401_10497

end
