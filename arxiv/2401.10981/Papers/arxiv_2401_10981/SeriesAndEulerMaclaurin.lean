module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Padilla, Robert G. C. Smith,
   "Smoothed asymptotics: from number theory to QFT", arXiv:2401.10981 (v1),
   https://arxiv.org/abs/2401.10981. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Papers.arxiv_2401_10981.Defs

import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ZetaValues

/-!
# Divergent Series, Bernoulli Numbers, and Euler–Maclaurin / Ramanujan Summation

This module formalizes Sections 2 and 2.1 of Padilla and Smith (`arXiv:2401.10981v1`), covering
small power sums and Nicomachus's identity, Faulhaber's formula, Bernoulli recursion and
exponential generating functions, the Basel problem, Stirling asymptotics for $B_{2n}$ and
divergence of the untruncated Euler–Maclaurin Bernoulli series, periodic Bernoulli polynomials,
the finite Euler–Maclaurin summation formula, and the Ramanujan constant approximation
$C_m(f, a)$ together with its linearity, polynomial evaluations, stabilization, base-point
shift formula, and convergent-series limit.

## Main declarations

- `sum_Icc_one_id`, `sum_Icc_one_sq`, `sum_Icc_one_cube`, `nicomachus_sum_cubes`:
  closed-form power sums for $1, 2, 3$ and Nicomachus's identity.
- `faulhaber_sum_pow`, `bernoulli'_recursion`, `bernoulli'PowerSeries_egf`,
  `bernoulli'_hasSum_egf`, `bernoulli'_tsum_egf`, `bernoulliPolyPowerSeries_egf`,
  `bernoulliPoly_hasSum_egf`, `bernoulliPoly_tsum_egf`: Faulhaber's formula, the Bernoulli
  recursion, and exponential generating functions for Bernoulli numbers and polynomials.
- `tsum_one_div_sq_eq`, `bernoulli'_two_mul_isEquivalent`, `invAddOneSmooth`,
  `not_convergent_euler_maclaurin_inv_add_one`: Basel problem $\sum_{n=1}^\infty n^{-2} = \pi^2/6$,
  Stirling asymptotic for $B_{2n}$, and Euler–Maclaurin `m → ∞` divergence.
- `periodicBernoulli_eq_bernoulli_aeval`, `sum_Icc_euler_maclaurin`: periodic Bernoulli polynomial
  representation and the finite all-orders Euler–Maclaurin summation formula on $[a, b]$.
- `ramanujanApprox`, `ramanujanApprox_add`, `ramanujanApprox_const_mul`,
  `eulerMaclaurin_ramanujan_finite`, `ramanujanApprox_succ_eq`,
  `ramanujanApprox_eq_of_iteratedDeriv_zero`, `ramanujanApprox_monomial`,
  `ramanujanApprox_monomial_zero`, `ramanujanApprox_sub`, `ramanujanApprox_one_convergent`,
  `ramanujanApprox_tendsto_atTop`: Ramanujan's constant approximation $C_m(f, a)$ and its core
  identities.

## Source correspondence

- `QFT1PRDv1revised.tex` (`arXiv:2401.10981v1`):
  Section 2 (`\label{sec:seriesrev}`, lines 130–169) and Section 2.1 (`\label{sec:EM}`,
  lines 170–220).

## Formalization Notes

- In equation `(198)` of `QFT1PRDv1revised.tex` (line 198), the paper prints
  $f^{(2k-1)}(N)$ in the finite Bernoulli sum and $(2m)!$ in the remainder integral denominator,
  instead of $f^{(k-1)}(N)$ and $m!$ (compare equations `(175)` and `(202)`). The theorem
  `eulerMaclaurin_ramanujan_finite` formalizes the corrected identity, and
  `not_literal_eq_198` exhibits a smooth exponentially decaying counterexample showing the
  uncorrected `(2k-1)` / `(2m)!` formula fails.
-/

public section

namespace Papers.arxiv_2401_10981

open MeasureTheory Filter Set Real Asymptotics
open scoped Topology ContDiff

/-! ### 1. Small Power Sums and Nicomachus's Identity -/

private lemma Icc_one_succ (N : ℕ) :
    Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- Sum of the first `N` positive integers: $\sum_{n=1}^N n = \frac{N}{2} + \frac{N^2}{2}$. -/
theorem sum_Icc_one_id (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ)) = (N : ℝ) / 2 + (N : ℝ) ^ 2 / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih]
    push_cast
    ring

/-- Sum of squares: $\sum_{n=1}^N n^2 = \frac{N}{6} + \frac{N^2}{2} + \frac{N^3}{3}$. -/
theorem sum_Icc_one_sq (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2) =
      (N : ℝ) / 6 + (N : ℝ) ^ 2 / 2 + (N : ℝ) ^ 3 / 3 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih]
    push_cast
    ring

/-- Sum of cubes: $\sum_{n=1}^N n^3 = \frac{N^2}{4} + \frac{N^3}{2} + \frac{N^4}{4}$. -/
theorem sum_Icc_one_cube (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 3) =
      (N : ℝ) ^ 2 / 4 + (N : ℝ) ^ 3 / 2 + (N : ℝ) ^ 4 / 4 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih]
    push_cast
    ring

/-- Nicomachus's identity: $\sum_{n=1}^N n^3 = \left(\sum_{n=1}^N n\right)^2$. -/
theorem nicomachus_sum_cubes (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 3) = (∑ n ∈ Finset.Icc 1 N, (n : ℝ)) ^ 2 := by
  rw [sum_Icc_one_cube, sum_Icc_one_id]
  ring

/-! ### 2. Faulhaber's Formula and Bernoulli Generating Functions -/

/-- Faulhaber's formula for sums of $z$-th powers in terms of `bernoulli'` ($B_1 = 1/2$). -/
theorem faulhaber_sum_pow (N z : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ z) =
      (1 / (z + 1 : ℝ)) *
        ∑ k ∈ Finset.range (z + 1),
          ((z + 1).choose k : ℝ) * (bernoulli' k : ℝ) * (N : ℝ) ^ (z - k + 1) := by
  have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hq := congrArg ((↑) : ℚ → ℝ) (sum_Ico_pow N z)
  rw [hIcc]
  push_cast at hq
  rw [hq, ← Finset.sum_div, one_div_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkz : k ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show z + 1 - k = z - k + 1 by omega]
  ring

/-- Bernoulli number recursion relation $\sum_{n=0}^z \binom{z+1}{n} B_n = z + 1$ with
$B_0 = 1$. -/
theorem bernoulli'_recursion (z : ℕ) :
    (∑ n ∈ Finset.range (z + 1), ((z + 1).choose n : ℚ) * bernoulli' n) = z + 1 := by
  simp

/-- Formal exponential generating function identity for `bernoulli'PowerSeries`:
`bernoulli'PowerSeries A * (PowerSeries.exp A - 1) = PowerSeries.X * PowerSeries.exp A`. -/
theorem bernoulli'PowerSeries_egf (A : Type*) [CommRing A] [Algebra ℚ A] :
    bernoulli'PowerSeries A * (PowerSeries.exp A - 1) = PowerSeries.X * PowerSeries.exp A :=
  bernoulli'PowerSeries_mul_exp_sub_one A

/-- Formal exponential generating function identity in the $1 - e^{-t}$ form:
`bernoulli'PowerSeries A * (1 - PowerSeries.evalNegHom (PowerSeries.exp A)) = PowerSeries.X`. -/
theorem bernoulli'PowerSeries_mul_one_sub_exp_neg (A : Type*) [CommRing A] [Algebra ℚ A] :
    bernoulli'PowerSeries A * (1 - PowerSeries.evalNegHom (PowerSeries.exp A)) =
      PowerSeries.X := by
  have hexp : PowerSeries.exp A * PowerSeries.evalNegHom (PowerSeries.exp A) = 1 := by
    simpa using PowerSeries.exp_mul_exp_neg_eq_one (A := A)
  have h1 : PowerSeries.exp A - 1 =
      PowerSeries.exp A * (1 - PowerSeries.evalNegHom (PowerSeries.exp A)) := by
    calc PowerSeries.exp A - 1
        = PowerSeries.exp A - PowerSeries.exp A * PowerSeries.evalNegHom (PowerSeries.exp A) := by
          rw [hexp]
      _ = PowerSeries.exp A * (1 - PowerSeries.evalNegHom (PowerSeries.exp A)) := by ring
  have hegf := bernoulli'PowerSeries_egf A
  rw [h1, mul_left_comm] at hegf
  have hmul := congrArg (PowerSeries.evalNegHom (PowerSeries.exp A) * ·) hegf
  have hexp' : PowerSeries.evalNegHom (PowerSeries.exp A) * PowerSeries.exp A = 1 := by
    rw [mul_comm, hexp]
  calc bernoulli'PowerSeries A * (1 - PowerSeries.evalNegHom (PowerSeries.exp A))
      = (PowerSeries.evalNegHom (PowerSeries.exp A) * PowerSeries.exp A) *
          (bernoulli'PowerSeries A * (1 - PowerSeries.evalNegHom (PowerSeries.exp A))) := by
        rw [hexp', one_mul]
    _ = PowerSeries.evalNegHom (PowerSeries.exp A) * (PowerSeries.X * PowerSeries.exp A) := by
        simpa [mul_assoc] using hmul
    _ = PowerSeries.X := by rw [← mul_assoc, mul_comm _ PowerSeries.X, mul_assoc, hexp', mul_one]

/-- Formal exponential generating function identity for Bernoulli polynomials
(`QFT1PRDv1revised.tex`, Section 2.1, line 183):
`∑ B_n(t) X^n / n! * (exp A - 1) = X * rescale t (exp A)`. -/
theorem bernoulliPolyPowerSeries_egf (A : Type*) [CommRing A] [Algebra ℚ A] (t : A) :
    (PowerSeries.mk fun n ↦
        Polynomial.aeval t ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n)) *
        (PowerSeries.exp A - 1) =
      PowerSeries.X * PowerSeries.rescale t (PowerSeries.exp A) :=
  Polynomial.bernoulli_generating_function t

/-- Value of the Riemann zeta function at $-1$: $\zeta(-1) = -1/12$. -/
theorem riemannZeta_neg_one_eq : riemannZeta (-1 : ℂ) = -1 / 12 := by
  have h := riemannZeta_neg_nat_eq_bernoulli' 1
  norm_num [bernoulli'_two] at h
  simpa [neg_div] using h

/-- Solution to the Basel problem (`QFT1PRDv1revised.tex`, Section 2.1, line 171):
$\sum_{n=1}^\infty \frac{1}{n^2} = \frac{\pi^2}{6}$. -/
theorem tsum_one_div_sq_eq :
    (∑' n : ℕ+, (1 : ℝ) / (n : ℝ) ^ 2) = Real.pi ^ 2 / 6 := by
  have hz := hasSum_zeta_two
  have h0 := hz.summable.tsum_eq_zero_add
  rw [hz.tsum_eq] at h0
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    div_zero, zero_add] at h0
  rw [← Equiv.pnatEquivNat.symm.tsum_eq (f := fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ) ^ 2)]
  exact h0.symm

private lemma abs_bernoulli'_div_factorial_le (n : ℕ) :
    |(bernoulli' n : ℝ) / (n.factorial : ℝ)| ≤
      (Real.pi ^ 2 / 3) * (2 * Real.pi)⁻¹ ^ n := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rcases n with _ | _ | n
  · simp only [bernoulli'_zero, Rat.cast_one, Nat.factorial_zero, Nat.cast_one,
      div_one, abs_one, pow_zero, mul_one]; nlinarith [hpi3]
  · have h2 : |(bernoulli' 1 : ℝ) / ((1 : ℕ).factorial : ℝ)| = 1 / 2 := by
      rw [bernoulli'_one]; norm_num
    rw [h2, pow_one]
    have hle : (1 / 2 : ℝ) * (2 * Real.pi) ≤ Real.pi ^ 2 / 3 := by nlinarith [hpi3]
    calc (1 / 2 : ℝ) = (1 / 2 * (2 * Real.pi)) * (2 * Real.pi)⁻¹ := by field_simp
      _ ≤ (Real.pi ^ 2 / 3) * (2 * Real.pi)⁻¹ := by gcongr
  · have hge2 : 1 < n + 2 := by omega
    rcases Nat.even_or_odd (n + 2) with ⟨k, hk⟩ | hodd
    · have hk_eq : n + 2 = 2 * k := by omega
      have hk0 : k ≠ 0 := by omega
      have hzeta := hasSum_zeta_nat hk0
      have hle : (∑' m : ℕ, 1 / (m : ℝ) ^ (2 * k)) ≤ ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2 := by
        refine Summable.tsum_le_tsum (fun m ↦ ?_) hzeta.summable hasSum_zeta_two.summable
        rcases m with _ | m
        · simp [zero_pow (by omega : 2 * k ≠ 0)]
        · have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
          simpa using one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ hm1 (by omega : 2 ≤ 2 * k))
      have hnonneg : 0 ≤ ∑' m : ℕ, 1 / (m : ℝ) ^ (2 * k) := tsum_nonneg fun m ↦ by positivity
      rw [hzeta.tsum_eq] at hle hnonneg; rw [hasSum_zeta_two.tsum_eq] at hle
      have hbeq : (bernoulli' (2 * k) : ℝ) = (bernoulli (2 * k) : ℝ) := by
        exact_mod_cast (bernoulli_eq_bernoulli'_of_ne_one (by omega)).symm
      have heq : (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
          |(bernoulli' (2 * k) : ℝ) / ((2 * k).factorial : ℝ)| =
          |(-1 : ℝ) ^ (k + 1) * 2 ^ (2 * k - 1) * Real.pi ^ (2 * k) *
            (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)| := by
        rw [hbeq, ← abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k))]
        rw [show |(-1 : ℝ) ^ (k + 1) * 2 ^ (2 * k - 1) * Real.pi ^ (2 * k) *
            (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)| =
            |(-1 : ℝ) ^ (k + 1)| * |2 ^ (2 * k - 1) * Real.pi ^ (2 * k)| *
              |(bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)| by
          rw [← abs_mul, ← abs_mul]; congr 1; ring]
        simp [abs_pow]
      have hnorm : (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
          |(bernoulli' (2 * k) : ℝ) / ((2 * k).factorial : ℝ)| ≤ Real.pi ^ 2 / 6 := by
        rw [heq, abs_of_nonneg hnonneg]; exact hle
      have h2 : (2 : ℝ) ^ (2 * k - 1) = (2 : ℝ) ^ (2 * k) / 2 := by
        rw [eq_div_iff (by norm_num), ← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
      rw [h2, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)] at hnorm
      rw [show n + 1 + 1 = 2 * k by omega, inv_pow, mul_pow]
      have hpos : 0 < (2 : ℝ) ^ (2 * k) * Real.pi ^ (2 * k) := by positivity
      calc |(bernoulli' (2 * k) : ℝ) / ((2 * k).factorial : ℝ)|
          ≤ (Real.pi ^ 2 / 6 * 2) / ((2 : ℝ) ^ (2 * k) * Real.pi ^ (2 * k)) :=
            (le_div_iff₀ hpos).mpr (by linarith)
        _ = (Real.pi ^ 2 / 3) * ((2 : ℝ) ^ (2 * k) * Real.pi ^ (2 * k))⁻¹ := by ring
    · rw [bernoulli'_eq_zero_of_odd hodd hge2, Rat.cast_zero, zero_div, abs_zero]; positivity

/-- Absolute summability of the Bernoulli exponential generating series for $|t| < 2\pi$. -/
theorem summable_norm_bernoulli'_mul_pow_div_factorial {t : ℝ} (ht : |t| < 2 * Real.pi) :
    Summable (fun n : ℕ ↦ ‖(bernoulli' n : ℝ) * t ^ n / (n.factorial : ℝ)‖) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hr : |t| * (2 * Real.pi)⁻¹ < 1 := by rwa [← div_eq_mul_inv, div_lt_one (by positivity)]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) hr).mul_left (Real.pi ^ 2 / 3))
  calc ‖(bernoulli' n : ℝ) * t ^ n / (n.factorial : ℝ)‖
      = |(bernoulli' n : ℝ) / (n.factorial : ℝ)| * |t| ^ n := by
        rw [Real.norm_eq_abs, mul_div_right_comm, abs_mul, abs_pow]
    _ ≤ ((Real.pi ^ 2 / 3) * (2 * Real.pi)⁻¹ ^ n) * |t| ^ n :=
        mul_le_mul_of_nonneg_right (abs_bernoulli'_div_factorial_le n) (by positivity)
    _ = (Real.pi ^ 2 / 3) * (|t| * (2 * Real.pi)⁻¹) ^ n := by rw [mul_pow]; ring

/-- Summability of the Bernoulli exponential generating series for $|t| < 2\pi$. -/
theorem summable_bernoulli'_mul_pow_div_factorial {t : ℝ} (ht : |t| < 2 * Real.pi) :
    Summable (fun n : ℕ ↦ (bernoulli' n : ℝ) * t ^ n / (n.factorial : ℝ)) :=
  (summable_norm_bernoulli'_mul_pow_div_factorial ht).of_norm

/-- Analytic exponential generating function identity for $|t| < 2\pi$:
$(1 - e^{-t}) \sum_{n=0}^\infty \frac{B_n t^n}{n!} = t$. -/
theorem bernoulli'_hasSum_egf {t : ℝ} (ht : |t| < 2 * Real.pi) :
    (1 - Real.exp (-t)) * (∑' n : ℕ, (bernoulli' n : ℝ) * t ^ n / (n.factorial : ℝ)) = t := by
  let f : ℕ → ℝ := fun n ↦ (bernoulli' n : ℝ) * t ^ n / (n.factorial : ℝ)
  let g : ℕ → ℝ := fun n ↦ (if n = 0 then (1 : ℝ) else 0) - (-t) ^ n / (n.factorial : ℝ)
  have hexp_sum : HasSum (fun n : ℕ ↦ (-t) ^ n / (n.factorial : ℝ)) (Real.exp (-t)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-t)
  have hg_sum : HasSum g (1 - Real.exp (-t)) := (hasSum_ite_eq 0 (1 : ℝ)).sub hexp_sum
  have hg_norm : Summable (fun n ↦ ‖g n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_sub_le _ _)
      ((hasSum_ite_eq 0 (1 : ℝ)).summable.norm.add (Real.summable_pow_div_factorial (-t)).norm)
  have hmul : (∑' n, f n) * (1 - Real.exp (-t)) =
      ∑' n, ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2 := by
    rw [← hg_sum.tsum_eq]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_bernoulli'_mul_pow_div_factorial ht) hg_norm
  have hegf := bernoulli'PowerSeries_mul_one_sub_exp_neg ℝ
  have hcoeff : ∀ n : ℕ, (∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2) =
      if n = 1 then t else 0 := by
    intro n
    have hcn := congrArg (PowerSeries.coeff n) hegf
    rw [PowerSeries.coeff_mul] at hcn
    have hterm : ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2 =
        (∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 (bernoulli'PowerSeries ℝ) *
            PowerSeries.coeff p.2 (1 - PowerSeries.evalNegHom (PowerSeries.exp ℝ))) * t ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hf_eq : f p.1 = PowerSeries.coeff p.1 (bernoulli'PowerSeries ℝ) * t ^ p.1 := by
        simp [f, bernoulli'PowerSeries, mul_div_right_comm]
      have hg_eq : g p.2 =
          PowerSeries.coeff p.2 (1 - PowerSeries.evalNegHom (PowerSeries.exp ℝ)) * t ^ p.2 := by
        dsimp [g]
        rw [map_sub, PowerSeries.coeff_one, PowerSeries.evalNegHom, PowerSeries.coeff_rescale,
          PowerSeries.coeff_exp]
        simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
        by_cases hp0 : p.2 = 0
        · rw [hp0]; simp
        · rw [ite_eq_right_iff.mpr fun h ↦ (hp0 h).elim, zero_sub, zero_sub, neg_pow t]; ring
      rw [hf_eq, hg_eq, ← Finset.mem_antidiagonal.mp hp, pow_add]; ring
    rw [hterm, hcn, PowerSeries.coeff_X]
    split_ifs with hn <;> simp [hn]
  have htsum_eq : (∑' n, ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2) = t := by
    simp_rw [hcoeff]; exact (hasSum_ite_eq 1 t).tsum_eq
  rw [htsum_eq] at hmul; linarith [hmul]

/-- Analytic exponential generating function formula for $0 < |t| < 2\pi$:
$\frac{t}{1 - e^{-t}} = \sum_{n=0}^\infty \frac{B_n t^n}{n!}$. -/
theorem bernoulli'_tsum_egf {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi) :
    t / (1 - Real.exp (-t)) = ∑' n : ℕ, (bernoulli' n : ℝ) * t ^ n / (n.factorial : ℝ) := by
  have hne : 1 - Real.exp (-t) ≠ 0 := fun h ↦ ht0 (by
    have : -t = 0 := Real.exp_injective (by linarith [Real.exp_zero]); linarith)
  have h := (bernoulli'_hasSum_egf ht).symm; rw [mul_comm] at h; exact div_eq_of_eq_mul hne h

private lemma summable_norm_bernoulli_mul_pow_div_factorial {t : ℝ} (ht : |t| < 2 * Real.pi) :
    Summable (fun n : ℕ ↦ ‖(_root_.bernoulli n : ℝ) * t ^ n / (n.factorial : ℝ)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_norm_bernoulli'_mul_pow_div_factorial ht).add (hasSum_ite_eq 1 (-t)).summable.norm)
  by_cases hn : n = 1
  · subst hn
    simp only [Nat.factorial_one, Nat.cast_one, pow_one, div_one, _root_.bernoulli_one,
      bernoulli'_one, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, ↓reduceIte]
    rw [show (-1 / 2 : ℝ) * t = (1 / 2 : ℝ) * t + -t by ring]; exact norm_add_le _ _
  · simp [bernoulli_eq_bernoulli'_of_ne_one hn, hn]

private lemma bernoulliPoly_cauchy_term (x t : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        ((_root_.bernoulli k : ℝ) * t ^ k / (k.factorial : ℝ)) *
          ((x * t) ^ (n - k) / ((n - k).factorial : ℝ))) =
      Polynomial.aeval x (Polynomial.bernoulli n) * (t ^ n / (n.factorial : ℝ)) := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((_root_.bernoulli k : ℝ) * t ^ k / (k.factorial : ℝ)) *
          ((x * t) ^ (n - k) / ((n - k).factorial : ℝ)) =
        ((n.choose k : ℝ) * (_root_.bernoulli k : ℝ) * x ^ (n - k)) *
          (t ^ n / (n.factorial : ℝ)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hnkf : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hpow : t ^ k * t ^ (n - k) = t ^ n := by rw [← pow_add, add_tsub_cancel_of_le hkn]
    have hchnz : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    have h_eq : ((_root_.bernoulli k : ℝ) * t ^ k / (k.factorial : ℝ)) *
          ((x * t) ^ (n - k) / ((n - k).factorial : ℝ)) =
        ((n.choose k : ℝ) * (_root_.bernoulli k : ℝ) * x ^ (n - k)) *
          ((t ^ k * t ^ (n - k)) /
            ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ))) := by
      rw [mul_pow]; field_simp
    rw [h_eq, hpow, hch]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← bernoulliFun_eq_sum_bernoulli,
    bernoulliFun_eq_aeval]

/-- Absolute summability of the Bernoulli polynomial exponential generating series for
$|t| < 2\pi$. -/
theorem summable_norm_bernoulliPoly_mul_pow_div_factorial (x : ℝ) {t : ℝ}
    (ht : |t| < 2 * Real.pi) :
    Summable (fun n : ℕ ↦
      ‖Polynomial.aeval x (Polynomial.bernoulli n) * (t ^ n / (n.factorial : ℝ))‖) :=
  (summable_norm_sum_mul_range_of_summable_norm
    (summable_norm_bernoulli_mul_pow_div_factorial ht)
    (Real.summable_pow_div_factorial (x * t)).norm).congr fun n ↦ by
    rw [bernoulliPoly_cauchy_term x t n]

/-- Summability of the Bernoulli polynomial exponential generating series for $|t| < 2\pi$. -/
theorem summable_bernoulliPoly_mul_pow_div_factorial (x : ℝ) {t : ℝ}
    (ht : |t| < 2 * Real.pi) :
    Summable (fun n : ℕ ↦
      Polynomial.aeval x (Polynomial.bernoulli n) * (t ^ n / (n.factorial : ℝ))) :=
  (summable_norm_bernoulliPoly_mul_pow_div_factorial x ht).of_norm

/-- Analytic exponential generating function identity for Bernoulli polynomials for $|t| < 2\pi$:
$(e^t - 1) \sum_{n=0}^\infty B_n(x) \frac{t^n}{n!} = t e^{xt}$. -/
theorem bernoulliPoly_hasSum_egf (x : ℝ) {t : ℝ} (ht : |t| < 2 * Real.pi) :
    (Real.exp t - 1) *
        (∑' n : ℕ, Polynomial.aeval x (Polynomial.bernoulli n) * (t ^ n / (n.factorial : ℝ))) =
      t * Real.exp (x * t) := by
  let f : ℕ → ℝ := fun k ↦ (_root_.bernoulli k : ℝ) * t ^ k / (k.factorial : ℝ)
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (summable_norm_bernoulli_mul_pow_div_factorial ht)
    (Real.summable_pow_div_factorial (x * t)).norm
  have hsum_eq :
      (∑' n : ℕ, Polynomial.aeval x (Polynomial.bernoulli n) * (t ^ n / (n.factorial : ℝ))) =
        (∑' k, f k) * Real.exp (x * t) := by
    rw [Real.exp_eq_exp_ℝ, ← (NormedSpace.expSeries_div_hasSum_exp (x * t)).tsum_eq]
    exact (hprod.trans (tsum_congr fun n ↦ bernoulliPoly_cauchy_term x t n)).symm
  have hf_sub : (∑' k, f k) = (∑' k : ℕ, (bernoulli' k : ℝ) * t ^ k / (k.factorial : ℝ)) - t := by
    have hsplit : f = fun k : ℕ ↦
        (bernoulli' k : ℝ) * t ^ k / (k.factorial : ℝ) - (if k = 1 then t else 0) := by
      funext k
      by_cases hk : k = 1
      · subst hk; simp [f, _root_.bernoulli_one, bernoulli'_one]; ring
      · simp [f, bernoulli_eq_bernoulli'_of_ne_one hk, hk]
    rw [hsplit, Summable.tsum_sub (summable_bernoulli'_mul_pow_div_factorial ht)
      (hasSum_ite_eq 1 t).summable, (hasSum_ite_eq 1 t).tsum_eq]
  have hrel : (Real.exp t - 1) * (∑' k, f k) = t := by
    rw [hf_sub, show Real.exp t - 1 = Real.exp t * (1 - Real.exp (-t)) by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero],
      mul_assoc, mul_sub, bernoulli'_hasSum_egf ht]
    calc Real.exp t * (t - (1 - Real.exp (-t)) * t) = (Real.exp t * Real.exp (-t)) * t := by ring
      _ = t := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hsum_eq, ← mul_assoc, hrel]

/-- `HasSum` exponential generating function identity for Bernoulli polynomials on
$0 < |t| < 2\pi$ (`QFT1PRDv1revised.tex`, Section 2.1, line 183). -/
theorem hasSum_bernoulliPoly_egf (x : ℝ) {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval x (Polynomial.bernoulli n) * (t ^ n / (n.factorial : ℝ)))
      (t * Real.exp (x * t) / (Real.exp t - 1)) := by
  have hne : Real.exp t - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ ht0 (Real.exp_injective (by simpa using h))
  rw [← eq_div_of_mul_eq hne (by rw [mul_comm]; exact bernoulliPoly_hasSum_egf x ht)]
  exact (summable_bernoulliPoly_mul_pow_div_factorial x ht).hasSum

/-- Analytic exponential generating function formula for Bernoulli polynomials on $0 < |t| < 2\pi$:
$\frac{t e^{xt}}{e^t - 1} = \sum_{n=0}^\infty B_n(x) \frac{t^n}{n!}$. -/
theorem bernoulliPoly_tsum_egf (x : ℝ) {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi) :
    t * Real.exp (x * t) / (Real.exp t - 1) =
      ∑' n : ℕ, Polynomial.aeval x (Polynomial.bernoulli n) * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_bernoulliPoly_egf x ht0 ht).tsum_eq.symm

private lemma tendsto_zeta_two_mul_one :
    Tendsto (fun n : ℕ ↦ ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (2 * n)) atTop (𝓝 1) := by
  have hgeom : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (2 * n - 2) *
      (∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (2 * n - 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩)
    simpa using hpow.mul tendsto_const_nhds
  have htail : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ (2 * n))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ by positivity) ?_ hgeom
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 2).mpr hasSum_zeta_two.summable
    have h2n : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ (2 * n)) :=
      (summable_nat_add_iff 2).mpr (hasSum_zeta_nat (by omega : n ≠ 0)).summable
    rw [← tsum_mul_left]
    refine h2n.tsum_le_tsum (fun k ↦ ?_) (h2.mul_left _)
    have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    rw [show ((k + 2 : ℕ) : ℝ) ^ (2 * n) =
      ((k + 2 : ℕ) : ℝ) ^ (2 * n - 2) * ((k + 2 : ℕ) : ℝ) ^ 2 by
      rw [← pow_add, show 2 * n - 2 + 2 = 2 * n by omega]]
    calc (1 : ℝ) / (((k + 2 : ℕ) : ℝ) ^ (2 * n - 2) * ((k + 2 : ℕ) : ℝ) ^ 2)
        = (1 / ((k + 2 : ℕ) : ℝ) ^ (2 * n - 2)) * (1 / ((k + 2 : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ (1 / 2 : ℝ) ^ (2 * n - 2) * (1 / ((k + 2 : ℕ) : ℝ) ^ 2) := by
          rw [one_div_pow]; gcongr
  have h1 : Tendsto (fun n : ℕ ↦ 1 + ∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ (2 * n))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add htail
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs := (hasSum_zeta_nat (by omega : n ≠ 0)).summable
  rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
  simp [zero_pow (by omega : 2 * n ≠ 0), add_assoc]

/-- Stirling asymptotic for the even Bernoulli numbers (`QFT1PRDv1revised.tex`, Section 2.1,
line 177): $B_{2n} \sim (-1)^{n+1} 4 n^{2n} (\pi e)^{-2n} \sqrt{\pi n}$ as $n \to \infty$. -/
theorem bernoulli'_two_mul_isEquivalent :
    Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (bernoulli' (2 * n) : ℝ))
      (fun n : ℕ ↦
        (-1 : ℝ) ^ (n + 1) * 4 * (n : ℝ) ^ (2 * n) *
          (Real.pi * Real.exp 1) ^ (-(2 * n : ℤ)) * Real.sqrt (Real.pi * n)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim : Tendsto (fun n : ℕ ↦ (Stirling.stirlingSeq (2 * n) / Real.sqrt Real.pi) *
      (∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (2 * n))) atTop (𝓝 1) := by
    have hs := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp
      (tendsto_id.const_mul_atTop' two_pos)).div_const (Real.sqrt Real.pi)
    rw [div_self (Real.sqrt_ne_zero'.mpr Real.pi_pos)] at hs
    simpa using hs.mul tendsto_zeta_two_mul_one
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hzeta := (hasSum_zeta_nat (by omega : n ≠ 0)).tsum_eq
  have hbeq : (_root_.bernoulli (2 * n) : ℝ) = (bernoulli' (2 * n) : ℝ) := by
    exact_mod_cast bernoulli_eq_bernoulli'_of_ne_one (by omega)
  rw [hbeq] at hzeta
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hbern : (bernoulli' (2 * n) : ℝ) =
      (-1 : ℝ) ^ (n + 1) * ((2 * n).factorial : ℝ) /
        ((2 : ℝ) ^ (2 * n - 1) * Real.pi ^ (2 * n)) *
        (∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (2 * n)) := by
    rw [hzeta]
    have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
      rw [← pow_add, show n + 1 + (n + 1) = 2 * (n + 1) by omega, pow_mul, neg_one_sq, one_pow]
    have hden : (2 : ℝ) ^ (2 * n - 1) * Real.pi ^ (2 * n) ≠ 0 := by positivity
    have hfac : (((2 * n).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp; rw [sq, hsign, mul_one]
  rw [Pi.div_apply, hbern, Stirling.stirlingSeq, zpow_neg,
    show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by omega, zpow_natCast, mul_pow]
  simp only [Nat.cast_mul, Nat.cast_ofNat]; rw [div_pow, mul_pow]
  have hnz1 : Real.sqrt (Real.pi * n) ≠ 0 := by positivity
  have hnz2 : Real.sqrt (2 * (2 * (n : ℝ))) ≠ 0 := by positivity
  have hnz3 : (Real.exp 1) ^ (2 * n) ≠ 0 := by positivity
  have hnz4 : Real.pi ^ (2 * n) ≠ 0 := by positivity
  have hnz5 : (n : ℝ) ^ (2 * n) ≠ 0 := by positivity
  have hnz6 : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := by positivity
  have hnz7 : Real.sqrt Real.pi ≠ 0 := by positivity
  have h2' : (2 : ℝ) ^ (2 * n) = 2 * (2 : ℝ) ^ (2 * n - 1) := by
    rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega]
  have hs' : Real.sqrt ((2 : ℝ) ^ 2 * (n : ℝ)) = 2 * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hs'' : Real.sqrt ((n : ℝ) * Real.pi) = Real.sqrt (n : ℝ) * Real.sqrt Real.pi :=
    Real.sqrt_mul hn_pos.le Real.pi
  field_simp; rw [h2', hs', hs'']; ring

/-- Explicit smooth function agreeing with $(x + 1)^{-1}$ on $[-1/4, \infty)$ and vanishing for
$x \le -3/4$, constructed to witness divergence of the untruncated Euler–Maclaurin Bernoulli
series (`QFT1PRDv1revised.tex`, Section 2.1, line 177). -/
@[expose] noncomputable def invAddOneSmooth (x : ℝ) : ℝ :=
  if x ≤ -3 / 4 then 0 else Real.smoothTransition (2 * x + 3 / 2) * (x + 1)⁻¹

/-- Definitional unfolding of `invAddOneSmooth`. -/
theorem invAddOneSmooth_def :
    invAddOneSmooth = fun x : ℝ ↦
      if x ≤ -3 / 4 then 0 else Real.smoothTransition (2 * x + 3 / 2) * (x + 1)⁻¹ :=
  rfl

/-- Evaluation formula for `invAddOneSmooth`. -/
@[simp] theorem invAddOneSmooth_apply (x : ℝ) :
    invAddOneSmooth x =
      if x ≤ -3 / 4 then 0 else Real.smoothTransition (2 * x + 3 / 2) * (x + 1)⁻¹ :=
  rfl

/-- `invAddOneSmooth` agrees with $(x + 1)^{-1}$ for all $x \ge -1/4$. -/
theorem invAddOneSmooth_eq_of_le {x : ℝ} (hx : -1 / 4 ≤ x) :
    invAddOneSmooth x = (x + 1)⁻¹ := by
  rw [invAddOneSmooth_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- `invAddOneSmooth` is smooth (`ContDiff ℝ ∞`) on `ℝ`. -/
theorem contDiff_invAddOneSmooth : ContDiff ℝ ∞ invAddOneSmooth := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x < -3 / 4
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [invAddOneSmooth_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hy.le)]
  · have hx1 : -1 < x := by linarith
    have hev : invAddOneSmooth =ᶠ[𝓝 x]
        fun y : ℝ ↦ Real.smoothTransition (2 * y + 3 / 2) * (y + 1)⁻¹ := by
      filter_upwards [Ioi_mem_nhds hx1] with y _
      rw [invAddOneSmooth_apply]
      split_ifs with hy
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      · rfl
    have hst : ContDiffAt ℝ ∞ (fun y : ℝ ↦ Real.smoothTransition (2 * y + 3 / 2)) x :=
      Real.smoothTransition.contDiffAt.comp x
        ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)
    exact (hst.mul ((contDiffAt_id.add contDiffAt_const).inv
      (by dsimp; linarith))).congr_of_eventuallyEq hev

private lemma iteratedDeriv_invAddOneSmooth (r : ℕ) {x : ℝ} (hx : -1 / 4 < x) :
    iteratedDeriv r invAddOneSmooth x =
      (-1 : ℝ) ^ r * (r.factorial : ℝ) * (x + 1) ^ (-(r + 1 : ℤ)) := by
  induction r generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
      Nat.cast_zero, zero_add, zpow_neg_one]
    exact invAddOneSmooth_eq_of_le hx.le
  | succ r ih =>
    have hev : iteratedDeriv r invAddOneSmooth =ᶠ[𝓝 x]
        fun y : ℝ ↦ (-1 : ℝ) ^ r * (r.factorial : ℝ) * (y + 1) ^ (-(r + 1 : ℤ)) :=
      Filter.Eventually.mono (Ioi_mem_nhds hx) fun _ hy ↦ ih hy
    have h1 := (hasDerivAt_zpow (-(r + 1 : ℤ)) (x + 1) (Or.inl (by linarith))).comp x
      ((hasDerivAt_id x).add_const 1)
    have hder : HasDerivAt
        (fun y : ℝ ↦ (-1 : ℝ) ^ r * (r.factorial : ℝ) * (y + 1) ^ (-(r + 1 : ℤ)))
        ((-1 : ℝ) ^ (r + 1) * ((r + 1).factorial : ℝ) * (x + 1) ^ (-(r + 1 + 1 : ℤ))) x := by
      refine (h1.const_mul ((-1 : ℝ) ^ r * (r.factorial : ℝ))).congr_deriv ?_
      have hexp : (-(r + 1 : ℤ) - 1 : ℤ) = -((r + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hexp, Nat.factorial_succ, pow_succ]
      push_cast; ring
    rw [iteratedDeriv_succ]
    exact (hder.congr_of_eventuallyEq hev).deriv

/-- Divergence of the untruncated Euler–Maclaurin Bernoulli series as $m \to \infty$
(`QFT1PRDv1revised.tex`, Section 2.1, line 177), witnessed by `invAddOneSmooth`. -/
theorem not_convergent_euler_maclaurin_inv_add_one (L : ℝ) :
    ¬ Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Icc 2 m,
      ((bernoulli' k : ℝ) / (k.factorial : ℝ)) *
        (iteratedDeriv (k - 1) invAddOneSmooth 1 - iteratedDeriv (k - 1) invAddOneSmooth 0))
      atTop (𝓝 L) := by
  intro ht
  let S : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Icc 2 m,
    ((bernoulli' k : ℝ) / (k.factorial : ℝ)) *
      (iteratedDeriv (k - 1) invAddOneSmooth 1 - iteratedDeriv (k - 1) invAddOneSmooth 0)
  have hdiff_zero : Tendsto (fun n : ℕ ↦ |S (2 * n) - S (2 * n - 1)|) atTop (𝓝 0) := by
    have h1 := ht.comp (tendsto_id.const_mul_atTop' two_pos)
    have h2 := ht.comp (f := fun n : ℕ ↦ 2 * n - 1)
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩)
    simpa [sub_self, abs_zero] using (h1.sub h2).abs
  have hle1 : ∀ᶠ n : ℕ in atTop, |S (2 * n) - S (2 * n - 1)| ≤ 1 :=
    ((tendsto_order.mp hdiff_zero).2 1 one_pos).mono fun _ h ↦ h.le
  let g : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ (n + 1) * 4 * (n : ℝ) ^ (2 * n) *
    (Real.pi * Real.exp 1) ^ (-(2 * n : ℤ)) * Real.sqrt (Real.pi * n)
  have hg_ne : ∀ᶠ n : ℕ in atTop, g n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpi : 0 < Real.pi := Real.pi_pos
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [g]; positivity
  have hhalf : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * |g n| ≤ |(bernoulli' (2 * n) : ℝ)| := by
    have ht1 := (Asymptotics.isEquivalent_iff_tendsto_one hg_ne).mp
      bernoulli'_two_mul_isEquivalent
    refine (((tendsto_order.mp ht1).1 (1 / 2) (by norm_num)).and hg_ne).mono
      fun n ⟨hgt, hgn⟩ ↦ ?_
    exact (le_div_iff₀ (abs_pos.mpr hgn)).mp (by rw [← abs_div]; exact hgt.le.trans (le_abs_self _))
  have hpi_exp_lt : Real.pi * Real.exp 1 < 16 := by
    have h12 : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2))⁻¹ := by
      rw [← Real.exp_neg, show -(1 / 2 : ℝ) = -1 / 2 by ring]
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hinv : Real.exp (1 / 2) ≤ 2 := (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mp h12
    have hexp_le4 : Real.exp 1 ≤ 4 := by
      calc Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
            rw [← Real.exp_add]; congr 1; norm_num
        _ ≤ 2 * 2 := mul_le_mul hinv hinv (Real.exp_pos _).le (by norm_num)
        _ = 4 := by norm_num
    nlinarith [Real.pi_lt_four, Real.pi_pos, Real.exp_pos (1 : ℝ)]
  have htwo_pow : ∀ k : ℕ, (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih => have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; rw [pow_succ']; push_cast; linarith
  rcases (hle1.and (hhalf.and (eventually_ge_atTop 32))).exists with ⟨n, hn1, hnhalf, hn32⟩
  have hn_pos : 1 ≤ n := by omega
  have hIcc_ins : Finset.Icc 2 (2 * n) = insert (2 * n) (Finset.Icc 2 (2 * n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hodd : (-1 : ℝ) ^ (2 * n - 1) = -1 := by
    have h1 : (-1 : ℝ) ^ (2 * n - 1) * (-1 : ℝ) = (-1 : ℝ) ^ (2 * n) := by
      rw [← pow_succ, show 2 * n - 1 + 1 = 2 * n by omega]
    rw [pow_mul, neg_one_sq, one_pow] at h1; linarith
  have hS_diff : S (2 * n) - S (2 * n - 1) =
      ((bernoulli' (2 * n) : ℝ) / (2 * (n : ℝ))) * (1 - (2 : ℝ) ^ (-(2 * n : ℤ))) := by
    have hs : S (2 * n) - S (2 * n - 1) =
        ((bernoulli' (2 * n) : ℝ) / ((2 * n).factorial : ℝ)) *
          (iteratedDeriv (2 * n - 1) invAddOneSmooth 1 -
            iteratedDeriv (2 * n - 1) invAddOneSmooth 0) := by
      dsimp only [S]; rw [hIcc_ins, Finset.sum_insert (by simp; omega), add_sub_cancel_right]
    rw [hs, iteratedDeriv_invAddOneSmooth (2 * n - 1) (by norm_num),
      iteratedDeriv_invAddOneSmooth (2 * n - 1) (by norm_num), hodd, zero_add, one_zpow,
      show (1 : ℝ) + 1 = 2 by norm_num, show ((2 * n - 1 : ℕ) + 1 : ℤ) = 2 * n by omega]
    have hfac : ((2 * n).factorial : ℝ) = (2 * (n : ℝ)) * ((2 * n - 1).factorial : ℝ) := by
      have hmul : (2 * n).factorial = (2 * n) * (2 * n - 1).factorial := by
        have h2n : 2 * n = (2 * n - 1) + 1 := by omega
        conv_lhs => rw [h2n, Nat.factorial_succ, ← h2n]
      exact_mod_cast hmul
    have hnf : ((2 * n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnr : (2 * (n : ℝ)) ≠ 0 := by have : 0 < n := hn_pos; positivity
    rw [hfac, show (-1 * ((2 * n - 1).factorial : ℝ) * (2 : ℝ) ^ (-(2 * n : ℤ)) -
      -1 * ((2 * n - 1).factorial : ℝ) * 1) =
      ((2 * n - 1).factorial : ℝ) * (1 - (2 : ℝ) ^ (-(2 * n : ℤ))) by ring]
    field_simp
  have h1sub : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(2 * n : ℤ)) := by
    rw [zpow_neg, show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by omega, zpow_natCast]
    have hinv : ((2 : ℝ) ^ (2 * n))⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num)
        (calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega))
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hg_abs : |g n| = 4 * (n : ℝ) ^ (2 * n) * (Real.pi * Real.exp 1) ^ (-(2 * n : ℤ)) *
      Real.sqrt (Real.pi * n) := by
    simp only [g, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 4),
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ (2 * n)),
      abs_of_pos (by positivity : (0 : ℝ) < (Real.pi * Real.exp 1) ^ (-(2 * n : ℤ))),
      abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt (Real.pi * n))]
  have hpow_ge : (2 : ℝ) ^ (2 * n) ≤
      (n : ℝ) ^ (2 * n) * (Real.pi * Real.exp 1) ^ (-(2 * n : ℤ)) := by
    rw [zpow_neg, show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by omega, zpow_natCast,
      ← div_eq_mul_inv, ← div_pow]
    refine pow_le_pow_left₀ (by norm_num) ?_ (2 * n)
    rw [le_div_iff₀ (mul_pos hpi hexp)]
    have : (32 : ℝ) ≤ n := by exact_mod_cast hn32
    linarith
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.pi * n) :=
    Real.one_le_sqrt.mpr (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
                             nlinarith [Real.pi_gt_three])
  have hpow_div : 4 * (n : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
    rw [show (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← pow_add, two_mul]]
    have : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn32
    have h32_n : (32 : ℝ) ≤ (2 : ℝ) ^ n := by linarith [htwo_pow n]
    nlinarith [htwo_pow n]
  have hB_ge : 8 * (n : ℝ) ≤ |(bernoulli' (2 * n) : ℝ)| := by
    rw [hg_abs] at hnhalf
    have hmul := mul_le_mul hpow_ge hsqrt_ge1 (by norm_num) (by positivity)
    linarith
  have hdiv4 : 4 ≤ |(bernoulli' (2 * n) : ℝ)| / (2 * (n : ℝ)) :=
    (le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mpr (by linarith)
  have h1sub_nn : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * n : ℤ)) := by linarith
  rw [hS_diff, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * (n : ℝ)),
    abs_of_nonneg h1sub_nn] at hn1
  nlinarith

/-! ### 3. Finite Euler–Maclaurin Summation Formula -/

/-- Relation between the periodic Bernoulli kernel and Bernoulli polynomials
(`QFT1PRDv1revised.tex`, Section 2.1, line 181):
$\tilde{B}_m(x) = B_m(x - \lfloor x \rfloor)$. -/
theorem periodicBernoulli_eq_bernoulli_aeval (m : ℕ) (x : ℝ) :
    Asymptotics.periodicBernoulli m x =
      Polynomial.aeval (x - (⌊x⌋ : ℝ)) (Polynomial.bernoulli m) := by
  rw [Asymptotics.periodicBernoulli_def, bernoulliFun_eq_aeval, Int.fract]

/-- All-orders finite Euler–Maclaurin summation formula on $[a, b]$ ($a, b \in \mathbb{Z}$,
$a \le b$, $m \ge 2$) matching `\eqref{EulerMaclaurinfinal}` with `bernoulli'` ($B_1 = 1/2$). -/
theorem sum_Icc_euler_maclaurin {f : ℝ → ℝ} {m : ℕ} (hm : 2 ≤ m) {a b : ℤ} (hab : a ≤ b)
    (hf : ContDiff ℝ m f) :
    ∑ n ∈ Finset.Icc a b, f n =
      (∫ x in (a : ℝ)..(b : ℝ), f x) + (f b + f a) / 2 +
      (∑ k ∈ Finset.Icc 2 m,
        ((bernoulli' k : ℝ) / (k.factorial : ℝ)) *
          (iteratedDeriv (k - 1) f b - iteratedDeriv (k - 1) f a)) +
      ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        ∫ x in (a : ℝ)..(b : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m f x := by
  have hIoc := Asymptotics.sum_Ioc_euler_maclaurin_iteratedDeriv (by omega : 1 ≤ m) hab hf
  have hIcc : Finset.Icc a b = insert a (Finset.Ioc a b) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  have hsum_eq :
      (∑ r ∈ Finset.Icc 2 m,
        ((-1 : ℝ) ^ r * (_root_.bernoulli r : ℝ) / (r.factorial : ℝ)) *
          (iteratedDeriv (r - 1) f b - iteratedDeriv (r - 1) f a)) =
      ∑ k ∈ Finset.Icc 2 m,
        ((bernoulli' k : ℝ) / (k.factorial : ℝ)) *
          (iteratedDeriv (k - 1) f b - iteratedDeriv (k - 1) f a) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hbk : (-1 : ℝ) ^ k * (_root_.bernoulli k : ℝ) = (bernoulli' k : ℝ) := by
      exact_mod_cast (bernoulli'_eq_bernoulli k).symm
    rw [hbk]
  rw [hIcc, Finset.sum_insert (by simp)]
  rw [hsum_eq] at hIoc
  linarith

/-! ### 4. Ramanujan Constant $C_m(f, a)$ -/

/-- The order-$m$ Ramanujan constant approximation $C_m(f, a)$ defined via Euler–Maclaurin:
$$C_m(f, a) = -\int_a^1 f(x)\,dx + \frac{f(1)}{2} - \sum_{k=2}^m \frac{B_k}{k!} f^{(k-1)}(1)
+ \frac{(-1)^{m+1}}{m!} \int_1^\infty \tilde{B}_m(x) f^{(m)}(x)\,dx.$$ -/
@[expose] noncomputable def ramanujanApprox (m : ℕ) (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  -(∫ x in a..(1 : ℝ), f x) + f 1 / 2 -
    (∑ k ∈ Finset.Icc 2 m,
      ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) f 1) +
    ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
      ∫ x in Ioi (1 : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m f x

/-- Unapplied definitional unfolding of `ramanujanApprox m f`. -/
theorem ramanujanApprox_def (m : ℕ) (f : ℝ → ℝ) :
    ramanujanApprox m f = fun a ↦
      -(∫ x in a..(1 : ℝ), f x) + f 1 / 2 -
        (∑ k ∈ Finset.Icc 2 m,
          ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) f 1) +
        ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          ∫ x in Ioi (1 : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m f x :=
  rfl

/-- Evaluation formula for `ramanujanApprox m f a`. -/
theorem ramanujanApprox_apply (m : ℕ) (f : ℝ → ℝ) (a : ℝ) :
    ramanujanApprox m f a =
      -(∫ x in a..(1 : ℝ), f x) + f 1 / 2 -
        (∑ k ∈ Finset.Icc 2 m,
          ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) f 1) +
        ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          ∫ x in Ioi (1 : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m f x :=
  rfl

/-- Homogeneity of the Ramanujan constant approximation: $C_m(c f, a) = c\, C_m(f, a)$. -/
theorem ramanujanApprox_const_mul (m : ℕ) (c : ℝ) (f : ℝ → ℝ) (a : ℝ) :
    ramanujanApprox m (fun x ↦ c * f x) a = c * ramanujanApprox m f a := by
  simp only [ramanujanApprox_apply, intervalIntegral.integral_const_mul,
    iteratedDeriv_const_mul_field]
  have hrem : (∫ x in Ioi (1 : ℝ),
      Asymptotics.periodicBernoulli m x * (c * iteratedDeriv m f x)) =
      c * ∫ x in Ioi (1 : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m f x := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  have hsum : (∑ k ∈ Finset.Icc 2 m,
      ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * (c * iteratedDeriv (k - 1) f 1)) =
      ∑ k ∈ Finset.Icc 2 m,
        c * (((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) f 1) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrem, hsum, ← Finset.mul_sum]; ring

/-- Additivity of the Ramanujan constant approximation: $C_m(f + g, a) = C_m(f, a) + C_m(g, a)$. -/
theorem ramanujanApprox_add {m : ℕ} {f g : ℝ → ℝ} {a : ℝ}
    (hf_int : IntervalIntegrable f volume a 1) (hg_int : IntervalIntegrable g volume a 1)
    (hf_cd : ∀ x ∈ Ici (1 : ℝ), ContDiffAt ℝ m f x)
    (hg_cd : ∀ x ∈ Ici (1 : ℝ), ContDiffAt ℝ m g x)
    (hrem_f : IntegrableOn
      (fun x ↦ Asymptotics.periodicBernoulli m x * iteratedDeriv m f x) (Ioi (1 : ℝ)))
    (hrem_g : IntegrableOn
      (fun x ↦ Asymptotics.periodicBernoulli m x * iteratedDeriv m g x) (Ioi (1 : ℝ))) :
    ramanujanApprox m (fun x ↦ f x + g x) a = ramanujanApprox m f a + ramanujanApprox m g a := by
  have hint_a1 : (∫ x in a..(1 : ℝ), (f + g) x) =
      (∫ x in a..(1 : ℝ), f x) + ∫ x in a..(1 : ℝ), g x :=
    intervalIntegral.integral_add hf_int hg_int
  have hsum : (∑ k ∈ Finset.Icc 2 m,
      ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) (f + g) 1) =
      (∑ k ∈ Finset.Icc 2 m,
        ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) f 1) +
      (∑ k ∈ Finset.Icc 2 m,
        ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) g 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : ((k - 1 : ℕ) : ℕ∞ω) ≤ (m : ℕ∞ω) :=
      Nat.cast_le.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
    rw [iteratedDeriv_add ((hf_cd 1 (by simp)).of_le hkm) ((hg_cd 1 (by simp)).of_le hkm)]
    ring
  have hrem_fg :
      (∫ x in Ioi (1 : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m (f + g) x) =
      (∫ x in Ioi (1 : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m f x) +
      (∫ x in Ioi (1 : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m g x) := by
    rw [← integral_add hrem_f hrem_g]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [iteratedDeriv_add (hf_cd x hx.le) (hg_cd x hx.le), mul_add]
  change ramanujanApprox m (f + g) a = ramanujanApprox m f a + ramanujanApprox m g a
  rw [ramanujanApprox_apply, ramanujanApprox_apply, ramanujanApprox_apply,
    hint_a1, hsum, hrem_fg]
  simp only [Pi.add_apply]; ring

/-- Repaired Euler–Maclaurin / Ramanujan finite summation identity (equation `(198)` of the source
with corrected $f^{(k-1)}(N)$ and $m!$) for $1 \le N$, $2 \le m$, and integrable remainder on
$(1, \infty)$. -/
theorem eulerMaclaurin_ramanujan_finite {f : ℝ → ℝ} {m : ℕ} (hm : 2 ≤ m) {N : ℤ} (hN : 1 ≤ N)
    (a : ℝ) (hf : ContDiff ℝ m f)
    (hint : IntegrableOn
      (fun x ↦ Asymptotics.periodicBernoulli m x * iteratedDeriv m f x) (Ioi (1 : ℝ))) :
    ∑ n ∈ Finset.Icc (1 : ℤ) N, f n =
      (∫ x in a..(N : ℝ), f x) + f N / 2 +
      (∑ k ∈ Finset.Icc 2 m,
        ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) f N) +
      ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
        (∫ x in Ioi (N : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m f x) +
      ramanujanApprox m f a := by
  have hEM := sum_Icc_euler_maclaurin hm hN hf
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hf_int_a1 : IntervalIntegrable f volume a (1 : ℝ) := hf.continuous.intervalIntegrable a 1
  have hf_int_1N : IntervalIntegrable f volume (1 : ℝ) (N : ℝ) :=
    hf.continuous.intervalIntegrable 1 N
  have hint_f : (∫ x in (1 : ℝ)..(N : ℝ), f x) =
      (∫ x in a..(N : ℝ), f x) - (∫ x in a..(1 : ℝ), f x) := by
    linarith [intervalIntegral.integral_add_adjacent_intervals hf_int_a1 hf_int_1N]
  let g : ℝ → ℝ := fun x ↦ Asymptotics.periodicBernoulli m x * iteratedDeriv m f x
  have hrem_split :
      ∫ x in Ioi (1 : ℝ), g x = (∫ x in Ioc (1 : ℝ) (N : ℝ), g x) + ∫ x in Ioi (N : ℝ), g x := by
    rw [← Ioc_union_Ioi_eq_Ioi hN_real]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hN_real))
  have hrem_1N : ∫ x in (1 : ℝ)..(N : ℝ), g x = ∫ x in Ioc (1 : ℝ) (N : ℝ), g x :=
    intervalIntegral.integral_of_le hN_real
  have hsum_split :
      (∑ k ∈ Finset.Icc 2 m,
        ((bernoulli' k : ℝ) / (k.factorial : ℝ)) *
          (iteratedDeriv (k - 1) f (N : ℝ) - iteratedDeriv (k - 1) f (1 : ℝ))) =
      (∑ k ∈ Finset.Icc 2 m,
        ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) f N) -
      (∑ k ∈ Finset.Icc 2 m,
        ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) f 1) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hsign : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
  rw [ramanujanApprox_apply]
  change ∑ n ∈ Finset.Icc (1 : ℤ) N, f n = _
  rw [hEM, Int.cast_one, hint_f, hsum_split]
  have hrem_eq : ∫ x in (1 : ℝ)..(N : ℝ), g x =
      (∫ x in Ioi (1 : ℝ), g x) - ∫ x in Ioi (N : ℝ), g x := by linarith
  change (∫ x in (1 : ℝ)..(N : ℝ), g x) = _ at hrem_eq
  rw [show (∫ x in (1 : ℝ)..(N : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m f x) =
    (∫ x in Ioi (1 : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m f x) -
      ∫ x in Ioi (N : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m f x from hrem_eq]
  rw [hsign]; ring

/-- Counterexample to the literal misprinted equation `(198)` of `QFT1PRDv1revised.tex`
(with $f^{(2k-1)}(N)$ and $(2m)!$ instead of $f^{(k-1)}(N)$ and $m!$), for $f(x) = e^{-2x}$,
$m = 2$, $N = 1$, $a = 1$. -/
theorem not_literal_eq_198 :
    ∃ (f : ℝ → ℝ) (m : ℕ) (N : ℤ) (a : ℝ),
      2 ≤ m ∧ 1 ≤ N ∧ ContDiff ℝ ∞ f ∧
      (∀ r : ℕ, 2 ≤ r →
        IntegrableOn (fun x ↦ Asymptotics.periodicBernoulli r x * iteratedDeriv r f x)
          (Ioi (1 : ℝ))) ∧
      ∑ n ∈ Finset.Icc (1 : ℤ) N, f n ≠
        (∫ x in a..(N : ℝ), f x) + f N / 2 +
        (∑ k ∈ Finset.Icc 2 m,
          ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (2 * k - 1) f N) +
        ((-1 : ℝ) ^ m / ((2 * m).factorial : ℝ)) *
          (∫ x in Ioi (N : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m f x) +
        ramanujanApprox m f a := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-2 * x)
  have hf_cd : ContDiff ℝ ∞ f := (contDiff_const.mul contDiff_id).exp
  have hf_deriv : ∀ n : ℕ, ∀ x : ℝ, iteratedDeriv n f x = (-2 : ℝ) ^ n * Real.exp (-2 * x) := by
    intro n
    induction n with
    | zero => intro x; simp [f]
    | succ n ih =>
      intro x
      rw [iteratedDeriv_succ, show iteratedDeriv n f = fun y ↦ (-2 : ℝ) ^ n * Real.exp (-2 * y)
        from funext ih]
      have h1 : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) x := by
        simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
      have h2 := ((Real.hasDerivAt_exp _).comp x h1).const_mul ((-2 : ℝ) ^ n)
      exact (h2.congr_deriv (by rw [pow_succ']; ring)).deriv
  have hint_exp : IntegrableOn (fun x : ℝ ↦ Real.exp (-2 * x)) (Ioi (1 : ℝ)) :=
    integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) (1 : ℝ)
  have hint_all : ∀ r : ℕ, 2 ≤ r → IntegrableOn
      (fun x ↦ Asymptotics.periodicBernoulli r x * iteratedDeriv r f x) (Ioi (1 : ℝ)) := by
    intro r _
    have hmeas : AEStronglyMeasurable
        (fun x ↦ Asymptotics.periodicBernoulli r x * iteratedDeriv r f x)
        (volume.restrict (Ioi (1 : ℝ))) :=
      ((Asymptotics.measurable_periodicBernoulli r).mul
        ((hf_cd.of_le (by simp)).continuous_iteratedDeriv r le_rfl).measurable
        ).aestronglyMeasurable
    refine (hint_exp.const_mul (Asymptotics.bernoulliPolyBound r * (2 : ℝ) ^ r)).mono' hmeas ?_
    filter_upwards with x
    rw [hf_deriv r x, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _)]
    have hb := Asymptotics.abs_periodicBernoulli_le_bernoulliPolyBound r x
    calc |Asymptotics.periodicBernoulli r x| * ((2 : ℝ) ^ r * Real.exp (-2 * x))
        ≤ Asymptotics.bernoulliPolyBound r * ((2 : ℝ) ^ r * Real.exp (-2 * x)) := by gcongr
      _ = Asymptotics.bernoulliPolyBound r * (2 : ℝ) ^ r * Real.exp (-2 * x) := by ring
  have hint := hint_all 2 le_rfl
  refine ⟨f, 2, 1, 1, le_rfl, le_rfl, hf_cd, hint_all, ?_⟩
  have hrep := eulerMaclaurin_ramanujan_finite (f := f) (m := 2) le_rfl (N := 1) le_rfl 1
    (hf_cd.of_le (by simp)) hint
  intro heq
  have hdiff :
      ((bernoulli' 2 : ℝ) / ((2 : ℕ).factorial : ℝ)) *
          (iteratedDeriv 3 f 1 - iteratedDeriv 1 f 1) +
        ((-1 : ℝ) ^ 2 / ((4 : ℕ).factorial : ℝ) - (-1 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ)) *
          (∫ x in Ioi (1 : ℝ), Asymptotics.periodicBernoulli 2 x * iteratedDeriv 2 f x) = 0 := by
    have h1 := hrep.symm.trans heq
    simp only [Int.cast_one, Finset.Icc_self, Finset.sum_singleton] at h1
    norm_num at h1; rw [bernoulli'_two, iteratedDeriv_one]; norm_num; linarith
  have hrem_bd :
      |∫ x in Ioi (1 : ℝ), Asymptotics.periodicBernoulli 2 x * iteratedDeriv 2 f x| ≤
        (1 / 3 : ℝ) * Real.exp (-2) := by
    have h1 : |∫ x in Ioi (1 : ℝ), Asymptotics.periodicBernoulli 2 x * iteratedDeriv 2 f x| ≤
        ∫ x in Ioi (1 : ℝ), |Asymptotics.periodicBernoulli 2 x * iteratedDeriv 2 f x| := by
      simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
        (fun x ↦ Asymptotics.periodicBernoulli 2 x * iteratedDeriv 2 f x)
    have h2 : ∫ x in Ioi (1 : ℝ), |Asymptotics.periodicBernoulli 2 x * iteratedDeriv 2 f x| ≤
        ∫ x in Ioi (1 : ℝ), (2 / 3 : ℝ) * Real.exp (-2 * x) := by
      refine setIntegral_mono_on hint.norm (hint_exp.const_mul (2 / 3)) measurableSet_Ioi
        fun x _ ↦ ?_
      rw [hf_deriv 2 x, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hb := Asymptotics.abs_periodicBernoulli_two_le x
      norm_num at hb ⊢
      have he : 0 < Real.exp (-(2 * x)) := Real.exp_pos _
      nlinarith [hb, he]
    have hexp_val : ∫ x in Ioi (1 : ℝ), Real.exp (-2 * x) = Real.exp (-2) / 2 := by
      have hsub : (fun x : ℝ ↦ Real.exp (-2 * x)) = fun x ↦ Real.exp (-(2 * x)) := by
        ext x; ring_nf
      rw [hsub, integral_comp_mul_left_Ioi (fun y ↦ Real.exp (-y)) 1 (by norm_num : (0 : ℝ) < 2),
        mul_one, smul_eq_mul, integral_exp_neg_Ioi]; ring
    rw [integral_const_mul, hexp_val] at h2; linarith
  have h1_val : iteratedDeriv 1 f 1 = -2 * Real.exp (-2) := by simpa using hf_deriv 1 1
  have h3_val : iteratedDeriv 3 f 1 = -8 * Real.exp (-2) := by
    simpa [show (-2 : ℝ) ^ 3 = -8 by norm_num] using hf_deriv 3 1
  rw [h1_val, h3_val, bernoulli'_two] at hdiff; norm_num at hdiff
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  have hI_abs : (1 / 2 : ℝ) * Real.exp (-2) ≤ (11 / 24 : ℝ) *
      |∫ x in Ioi (1 : ℝ), Asymptotics.periodicBernoulli 2 x * iteratedDeriv 2 f x| := by
    have heq' : (1 / 2 : ℝ) * Real.exp (-2) = -(11 / 24 : ℝ) *
        ∫ x in Ioi (1 : ℝ), Asymptotics.periodicBernoulli 2 x * iteratedDeriv 2 f x := by linarith
    have hle := congrArg abs heq'
    rw [abs_of_pos (by positivity), abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 11 / 24)] at hle
    exact hle.le
  linarith [hrem_bd]

private lemma tendsto_setIntegral_Ioi_nat_zero {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi (1 : ℝ))) :
    Tendsto (fun N : ℕ ↦ ∫ x in Ioi (N : ℝ), g x) atTop (𝓝 0) := by
  let F : ℕ → ℝ → ℝ := fun N x ↦ (Ioi (N : ℝ)).indicator g x
  have hF_lim : ∀ᵐ x ∂(volume.restrict (Ioi (1 : ℝ))), Tendsto (fun N : ℕ ↦ F N x) atTop (𝓝 0) := by
    filter_upwards with x
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hxN : ¬ ((N : ℝ) < x) := not_lt.mpr (hN₀.trans (by exact_mod_cast hN))
    simp [F, Set.indicator_of_notMem, hxN]
  have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
    (fun N ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioi) hg.norm
    (fun N ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self g x) hF_lim
  simp only [integral_zero] at hdom
  refine hdom.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  change ∫ x in Ioi (1 : ℝ), (Ioi (N : ℝ)).indicator g x = ∫ x in Ioi (N : ℝ), g x
  rw [setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi (by exact_mod_cast hN))]

private lemma bernoulli_two_mul_ne_zero {r : ℕ} (hr : 1 ≤ r) :
    (_root_.bernoulli (2 * r) : ℝ) ≠ 0 := by
  have hz := hasSum_zeta_nat (by omega : r ≠ 0)
  have hge1 : 1 ≤ ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (2 * r) := by
    have h1 : (1 : ℝ) / (1 : ℝ) ^ (2 * r) = 1 := by simp
    simpa [h1] using hz.summable.le_tsum 1 (fun _ _ ↦ by positivity)
  rw [hz.tsum_eq] at hge1
  intro h0; rw [h0, mul_zero, zero_div] at hge1; linarith

private lemma tendsto_iteratedDeriv_nat_zero_of_odd {f : ℝ → ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hodd : Odd m) (hf : ContDiff ℝ (m + 1) f)
    (hint_m : IntegrableOn
      (fun x ↦ Asymptotics.periodicBernoulli m x * iteratedDeriv m f x) (Ioi (1 : ℝ)))
    (hint_succ : IntegrableOn
      (fun x ↦ Asymptotics.periodicBernoulli (m + 1) x * iteratedDeriv (m + 1) f x)
      (Ioi (1 : ℝ))) :
    Tendsto (fun N : ℕ ↦ iteratedDeriv m f N) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := hodd
  have hk1 : 1 ≤ k := by omega
  have hb1 : (_root_.bernoulli (m + 1) : ℝ) ≠ 0 := by
    rw [show m + 1 = 2 * (k + 1) by omega]; exact bernoulli_two_mul_ne_zero (by omega)
  have hb0 : (_root_.bernoulli (m - 1) : ℝ) ≠ 0 := by
    rw [show m - 1 = 2 * k by omega]; exact bernoulli_two_mul_ne_zero hk1
  set c₁ : ℝ := |(_root_.bernoulli (m + 1) : ℝ)| / 2
  have hc₁ : 0 < c₁ := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.tendsto_nhds_nhds.mp
    (continuous_bernoulliFun (m + 1)).continuousAt c₁ hc₁
  set d : ℝ := (m : ℝ) * (_root_.bernoulli (m - 1) : ℝ)
  have hd_ne : d ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hb0
  have hd : HasDerivAt (bernoulliFun m) d 0 := by
    have h0 := hasDerivAt_bernoulliFun (m - 1 + 1) 0
    rw [show m - 1 + 1 = m by omega, bernoulliFun_eval_zero] at h0
    simpa [d] using h0
  have hm0 : bernoulliFun m 0 = 0 := by
    rw [bernoulliFun_eval_zero, bernoulli_eq_bernoulli'_of_ne_one (by omega),
      bernoulli'_eq_zero_of_odd ⟨k, hk⟩ (by omega), Rat.cast_zero]
  obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    hd.tendsto_slope_zero (|d| / 2) (by positivity)
  set v : ℝ := min (1 / 2) (min (δ₁ / 2) (δ₂ / 2))
  set u : ℝ := v / 2
  have hv_pos : 0 < v := by positivity
  have hu_pos : 0 < u := by positivity
  have huv : u < v := half_lt_self hv_pos
  have hv_lt1 : v < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hv_lt1' : v < δ₁ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hv_lt2 : v < δ₂ := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  set c₂ : ℝ := (|d| / 2) * u
  have hc₂ : 0 < c₂ := by positivity
  have hc₁_bd : ∀ N : ℕ, ∀ x ∈ Icc (N : ℝ) (N + v),
      c₁ ≤ |Asymptotics.periodicBernoulli (m + 1) x| := by
    intro N x hx
    have hmem : x ∈ Ico ((N : ℤ) : ℝ) ((N : ℤ) + 1) :=
      ⟨by exact_mod_cast hx.1, by simp only [Int.cast_natCast]; linarith [hx.2]⟩
    rw [Asymptotics.periodicBernoulli_eq_of_mem_Ico (m + 1) hmem, Int.cast_natCast]
    have hdist : dist (x - N) 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    have hbd := hδ₁_bd hdist
    rw [Real.dist_eq, bernoulliFun_eval_zero] at hbd
    dsimp only [c₁] at hbd ⊢
    linarith [abs_sub_abs_le_abs_sub (_root_.bernoulli (m + 1) : ℝ) (bernoulliFun (m + 1) (x - N)),
      abs_sub_comm (bernoulliFun (m + 1) (x - N)) (_root_.bernoulli (m + 1) : ℝ)]
  have hc₂_bd : ∀ N : ℕ, ∀ x ∈ Icc ((N : ℝ) + u) ((N : ℝ) + v),
      c₂ ≤ |Asymptotics.periodicBernoulli m x| := by
    intro N x hx
    have hmem : x ∈ Ico ((N : ℤ) : ℝ) ((N : ℤ) + 1) :=
      ⟨by simp only [Int.cast_natCast]; linarith [hx.1],
       by simp only [Int.cast_natCast]; linarith [hx.2]⟩
    rw [Asymptotics.periodicBernoulli_eq_of_mem_Ico m hmem, Int.cast_natCast]
    have ht0 : 0 < x - N := by linarith [hx.1]
    have hbd := hδ₂_bd (mem_compl_singleton_iff.mpr ht0.ne') (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; linarith [hx.2])
    rw [zero_add, hm0, sub_zero, smul_eq_mul, Real.dist_eq] at hbd
    have hinv : |d| / 2 ≤ |(x - N)⁻¹ * bernoulliFun m (x - N)| := by
      linarith [abs_sub_abs_le_abs_sub d ((x - N)⁻¹ * bernoulliFun m (x - N)),
        abs_sub_comm ((x - N)⁻¹ * bernoulliFun m (x - N)) d]
    rw [abs_mul (x - N)⁻¹, abs_of_pos (inv_pos.mpr ht0)] at hinv
    have hmul : (|d| / 2) * (x - N) ≤ |bernoulliFun m (x - N)| := by
      calc (|d| / 2) * (x - N) ≤ ((x - N)⁻¹ * |bernoulliFun m (x - N)|) * (x - N) := by gcongr
        _ = |bernoulliFun m (x - N)| := by field_simp [ht0.ne']
    exact (mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by positivity)).trans hmul
  let I₁ : ℕ → ℝ := fun N ↦ ∫ x in Ioi (N : ℝ),
    ‖Asymptotics.periodicBernoulli m x * iteratedDeriv m f x‖
  let I₂ : ℕ → ℝ := fun N ↦ ∫ x in Ioi (N : ℝ),
    ‖Asymptotics.periodicBernoulli (m + 1) x * iteratedDeriv (m + 1) f x‖
  have hfm : ContDiff ℝ m f := hf.of_le (by exact_mod_cast Nat.le_succ m)
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖iteratedDeriv m f N‖ ≤ (c₂ * (v - u))⁻¹ * I₁ N + c₁⁻¹ * I₂ N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    obtain ⟨ξ, hξ_mem, hξ_min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by linarith : (N : ℝ) + u ≤ N + v))
      (hfm.continuous_iteratedDeriv' m).abs.continuousOn
    have h1 : (v - u) * (c₂ * |iteratedDeriv m f ξ|) ≤ I₁ N := by
      have hint_sub : IntegrableOn
          (fun x ↦ ‖Asymptotics.periodicBernoulli m x * iteratedDeriv m f x‖)
          (Ioc ((N : ℝ) + u) ((N : ℝ) + v)) :=
        IntegrableOn.mono_set hint_m.norm fun x hx ↦ lt_of_le_of_lt (by linarith) hx.1
      calc (v - u) * (c₂ * |iteratedDeriv m f ξ|)
          = ∫ _ in ((N : ℝ) + u)..((N : ℝ) + v), c₂ * |iteratedDeriv m f ξ| := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ x in ((N : ℝ) + u)..((N : ℝ) + v),
              ‖Asymptotics.periodicBernoulli m x * iteratedDeriv m f x‖ := by
            refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hint_sub)
              fun x hx ↦ ?_
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hc₂_bd N x hx) (hξ_min hx) (abs_nonneg _) (by positivity)
        _ ≤ I₁ N := by
            rw [intervalIntegral.integral_of_le (by linarith)]
            exact setIntegral_mono_set (IntegrableOn.mono_set hint_m.norm (Ioi_subset_Ioi hN1))
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun x hx ↦ lt_of_le_of_lt (by linarith) hx.1)
    have hξ_ge : (N : ℝ) ≤ ξ := by linarith [hξ_mem.1]
    have hftc : iteratedDeriv m f ξ - iteratedDeriv m f N =
        ∫ x in (N : ℝ)..ξ, iteratedDeriv (m + 1) f x := by
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ ?_)
        ((hf.continuous_iteratedDeriv' (m + 1)).intervalIntegrable N ξ)
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv' m x).hasDerivAt
    have h2 : c₁ * |iteratedDeriv m f ξ - iteratedDeriv m f N| ≤ I₂ N := by
      have hle_int : |iteratedDeriv m f ξ - iteratedDeriv m f N| ≤
          ∫ x in (N : ℝ)..ξ, |iteratedDeriv (m + 1) f x| := by
        rw [hftc, ← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_integral_norm hξ_ge
      have hint_sub2 : IntegrableOn
          (fun x ↦ ‖Asymptotics.periodicBernoulli (m + 1) x * iteratedDeriv (m + 1) f x‖)
          (Ioc (N : ℝ) ξ) :=
        IntegrableOn.mono_set hint_succ.norm fun x hx ↦ lt_of_le_of_lt hN1 hx.1
      calc c₁ * |iteratedDeriv m f ξ - iteratedDeriv m f N|
          ≤ c₁ * ∫ x in (N : ℝ)..ξ, |iteratedDeriv (m + 1) f x| := by gcongr
        _ = ∫ x in (N : ℝ)..ξ, c₁ * |iteratedDeriv (m + 1) f x| :=
            (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ ∫ x in (N : ℝ)..ξ,
              ‖Asymptotics.periodicBernoulli (m + 1) x * iteratedDeriv (m + 1) f x‖ := by
            refine intervalIntegral.integral_mono_on hξ_ge
              (((hf.continuous_iteratedDeriv' (m + 1)).abs.const_mul c₁).intervalIntegrable _ _)
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hξ_ge).mpr hint_sub2)
              fun x hx ↦ ?_
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hc₁_bd N x ⟨hx.1, hx.2.trans hξ_mem.2⟩) (abs_nonneg _)
        _ ≤ I₂ N := by
            rw [intervalIntegral.integral_of_le hξ_ge]
            exact setIntegral_mono_set (IntegrableOn.mono_set hint_succ.norm (Ioi_subset_Ioi hN1))
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun x hx ↦ hx.1)
    have htri : |iteratedDeriv m f N| ≤
        |iteratedDeriv m f ξ| + |iteratedDeriv m f ξ - iteratedDeriv m f N| := by
      simpa [add_comm, abs_sub_comm] using abs_sub_le (iteratedDeriv m f N) (iteratedDeriv m f ξ) 0
    have hc₂v : 0 < c₂ * (v - u) := mul_pos hc₂ (sub_pos.mpr huv)
    have hξ_bd : |iteratedDeriv m f ξ| ≤ (c₂ * (v - u))⁻¹ * I₁ N := by
      rw [← div_eq_inv_mul, le_div_iff₀ hc₂v]; linarith
    have hdiff_bd : |iteratedDeriv m f ξ - iteratedDeriv m f N| ≤ c₁⁻¹ * I₂ N := by
      rw [← div_eq_inv_mul, le_div_iff₀ hc₁]; linarith
    rw [Real.norm_eq_abs]; linarith
  have hlim0 : Tendsto (fun N : ℕ ↦ (c₂ * (v - u))⁻¹ * I₁ N + c₁⁻¹ * I₂ N) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds (x := (c₂ * (v - u))⁻¹)).mul
        (tendsto_setIntegral_Ioi_nat_zero hint_m.norm)).add
      ((tendsto_const_nhds (x := c₁⁻¹)).mul (tendsto_setIntegral_Ioi_nat_zero hint_succ.norm))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim0)

/-- Stabilization of $C_m(f, a)$: if $f \in C^{m+1}$ and both remainder integrals are integrable
on $(1, \infty)$, then $C_{m+1}(f, a) = C_m(f, a)$. -/
theorem ramanujanApprox_succ_eq {f : ℝ → ℝ} {m : ℕ} (hm : 2 ≤ m) (a : ℝ)
    (hf : ContDiff ℝ (m + 1) f)
    (hint_m : IntegrableOn
      (fun x ↦ Asymptotics.periodicBernoulli m x * iteratedDeriv m f x) (Ioi (1 : ℝ)))
    (hint_succ : IntegrableOn
      (fun x ↦ Asymptotics.periodicBernoulli (m + 1) x * iteratedDeriv (m + 1) f x)
      (Ioi (1 : ℝ))) :
    ramanujanApprox (m + 1) f a = ramanujanApprox m f a := by
  have hfm : ContDiff ℝ m f := hf.of_le (by exact_mod_cast Nat.le_succ m)
  have heq : ∀ N : ℕ, 1 ≤ N → ramanujanApprox (m + 1) f a - ramanujanApprox m f a =
      -((bernoulli' (m + 1) : ℝ) / ((m + 1).factorial : ℝ)) * iteratedDeriv m f N -
        ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) * (∫ x in Ioi (N : ℝ),
          Asymptotics.periodicBernoulli (m + 1) x * iteratedDeriv (m + 1) f x) +
        ((-1 : ℝ) ^ m / (m.factorial : ℝ)) * (∫ x in Ioi (N : ℝ),
          Asymptotics.periodicBernoulli m x * iteratedDeriv m f x) := fun N hN ↦ by
    have h1 := eulerMaclaurin_ramanujan_finite hm (N := (N : ℤ)) (by exact_mod_cast hN) a hfm hint_m
    have h2 := eulerMaclaurin_ramanujan_finite (by omega : 2 ≤ m + 1) (N := (N : ℤ))
      (by exact_mod_cast hN) a hf hint_succ
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)] at h2
    simp only [Int.cast_natCast, Nat.add_sub_cancel] at h1 h2; linarith
  have h1 : Tendsto (fun N : ℕ ↦ -((bernoulli' (m + 1) : ℝ) / ((m + 1).factorial : ℝ)) *
      iteratedDeriv m f N) atTop (𝓝 0) := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
    · have hm1 : bernoulli' (m + 1) = 0 := bernoulli'_eq_zero_of_odd ⟨k, by omega⟩ (by omega)
      simp [hm1]
    · have htend := tendsto_iteratedDeriv_nat_zero_of_odd hm hodd hf hint_m hint_succ
      simpa using ((tendsto_const_nhds (x := (bernoulli' (m + 1) : ℝ) /
        ((m + 1).factorial : ℝ))).mul htend).neg
  have h2 := (tendsto_const_nhds (x := (-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ))).mul
    (tendsto_setIntegral_Ioi_nat_zero hint_succ)
  have h3 := (tendsto_const_nhds (x := (-1 : ℝ) ^ m / (m.factorial : ℝ))).mul
    (tendsto_setIntegral_Ioi_nat_zero hint_m)
  have hlim : Tendsto (fun N : ℕ ↦
      -((bernoulli' (m + 1) : ℝ) / ((m + 1).factorial : ℝ)) * iteratedDeriv m f N -
        ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) * (∫ x in Ioi (N : ℝ),
          Asymptotics.periodicBernoulli (m + 1) x * iteratedDeriv (m + 1) f x) +
        ((-1 : ℝ) ^ m / (m.factorial : ℝ)) * (∫ x in Ioi (N : ℝ),
          Asymptotics.periodicBernoulli m x * iteratedDeriv m f x)) atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero, add_zero] using (h1.sub h2).add h3
  have hconst : Tendsto (fun _ : ℕ ↦ ramanujanApprox (m + 1) f a - ramanujanApprox m f a)
      atTop (𝓝 0) :=
    hlim.congr' (by filter_upwards [eventually_ge_atTop 1] with N hN; exact (heq N hN).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst)

private lemma iteratedDeriv_eq_zero_of_le {f : ℝ → ℝ} {n m : ℕ} (hnm : n ≤ m)
    (hf : iteratedDeriv n f = 0) : iteratedDeriv m f = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm; clear hnm
  induction d with
  | zero => simpa using hf
  | succ d ih => rw [← add_assoc, iteratedDeriv_succ, ih]; simp

/-- Stabilization of $C_m(f, a)$ when $f^{(n)} = 0$: for all $m \ge n$,
$C_m(f, a) = C_n(f, a)$. -/
theorem ramanujanApprox_eq_of_iteratedDeriv_zero {f : ℝ → ℝ} {n m : ℕ} (hnm : n ≤ m)
    (hf : iteratedDeriv n f = 0) (a : ℝ) :
    ramanujanApprox m f a = ramanujanApprox n f a := by
  rw [ramanujanApprox_apply, ramanujanApprox_apply]
  have hdm : iteratedDeriv m f = 0 := iteratedDeriv_eq_zero_of_le hnm hf
  simp only [hdm, hf, Pi.zero_apply, mul_zero, integral_zero]
  congr 1; congr 1
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hnm)]
  intro k hk hkn
  have hk_gt : n < k := by simp only [Finset.mem_Icc, not_and, not_le] at hk hkn; exact hkn hk.1
  have hdk : iteratedDeriv (k - 1) f = 0 := iteratedDeriv_eq_zero_of_le (by omega) hf
  simp [hdk]

private lemma iteratedDeriv_pow_eq (z k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦ y ^ z) x = (Nat.descFactorial z k : ℝ) * x ^ (z - k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun y : ℝ ↦ y ^ z) =
      fun y : ℝ ↦ (Nat.descFactorial z k : ℝ) * y ^ (z - k) from funext ih]
    have hd : HasDerivAt (fun y : ℝ ↦ (Nat.descFactorial z k : ℝ) * y ^ (z - k))
        ((Nat.descFactorial z k : ℝ) * ((z - k : ℕ) : ℝ) * x ^ (z - k - 1)) x := by
      convert ((hasDerivAt_pow (z - k) x).const_mul (Nat.descFactorial z k : ℝ)) using 1; ring
    rw [hd.deriv, Nat.descFactorial_succ]
    push_cast; rw [show z - (k + 1) = z - k - 1 by omega]; ring

/-- Polynomial evaluation `\eqref{Intnz}`: for any $z \in \mathbb{N}$ and $m \ge z + 1$,
$$C_m(x \mapsto x^z, a) = \frac{a^{z+1}}{z+1} - \frac{B_{z+1}}{z+1}.$$ -/
theorem ramanujanApprox_monomial (z : ℕ) {m : ℕ} (hmz : z + 1 ≤ m) (a : ℝ) :
    ramanujanApprox m (fun x ↦ x ^ z) a =
      a ^ (z + 1) / (z + 1 : ℝ) - (bernoulli' (z + 1) : ℝ) / (z + 1 : ℝ) := by
  have hzero : iteratedDeriv (z + 1) (fun x : ℝ ↦ x ^ z) = 0 := by
    ext x; rw [iteratedDeriv_pow_eq, Nat.descFactorial_of_lt (Nat.lt_succ_self z),
      Nat.cast_zero, zero_mul, Pi.zero_apply]
  rw [ramanujanApprox_eq_of_iteratedDeriv_zero hmz hzero a, ramanujanApprox_apply, hzero]
  simp only [Pi.zero_apply, mul_zero, integral_zero, add_zero, one_pow]
  have hint : ∫ x in a..(1 : ℝ), x ^ z = (1 - a ^ (z + 1)) / (z + 1 : ℝ) := by
    have hd : ∀ x ∈ uIcc a (1 : ℝ), HasDerivAt (fun y : ℝ ↦ y ^ (z + 1) / (z + 1 : ℝ)) (x ^ z) x :=
      fun x _ ↦ by
        convert (hasDerivAt_pow (z + 1) x).div_const (z + 1 : ℝ) using 1
        have hz1 : (z : ℝ) + 1 ≠ 0 := by positivity
        rw [Nat.add_sub_cancel]; push_cast; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_pow z).intervalIntegrable a 1)]; ring
  have hterm :
      (∑ k ∈ Finset.Icc 2 (z + 1),
        ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) (fun x ↦ x ^ z) 1) =
      (1 / (z + 1 : ℝ)) *
        ∑ k ∈ Finset.Icc 2 (z + 1), ((z + 1).choose k : ℝ) * (bernoulli' k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_mem := Finset.mem_Icc.mp hk
    rw [iteratedDeriv_pow_eq, one_pow, mul_one]
    have hdesc : (z + 1) * Nat.descFactorial z (k - 1) = (z + 1).choose k * k.factorial := by
      rw [← Nat.succ_descFactorial_succ z (k - 1), show k - 1 + 1 = k by omega,
        Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have hkfact : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hz1 : (z + 1 : ℝ) ≠ 0 := by positivity
    have hdesc_r : ((z + 1 : ℝ) * (Nat.descFactorial z (k - 1) : ℝ)) =
        ((z + 1).choose k : ℝ) * (k.factorial : ℝ) := by exact_mod_cast hdesc
    calc ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * (Nat.descFactorial z (k - 1) : ℝ)
        = ((bernoulli' k : ℝ) * ((z + 1 : ℝ) * (Nat.descFactorial z (k - 1) : ℝ))) /
            ((z + 1 : ℝ) * (k.factorial : ℝ)) := by field_simp
      _ = ((bernoulli' k : ℝ) * (((z + 1).choose k : ℝ) * (k.factorial : ℝ))) /
            ((z + 1 : ℝ) * (k.factorial : ℝ)) := by rw [hdesc_r]
      _ = (1 / (z + 1 : ℝ)) * (((z + 1).choose k : ℝ) * (bernoulli' k : ℝ)) := by field_simp
  rw [hint, hterm]
  rcases z with _ | z
  · simp; ring
  · have hrec := congrArg ((↑) : ℚ → ℝ) (bernoulli'_recursion (z + 1))
    push_cast at hrec
    have hrange : Finset.range (z + 2) = insert 0 (insert 1 (Finset.Icc 2 (z + 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hsplit : (∑ n ∈ Finset.range (z + 1 + 1),
        ((z + 1 + 1).choose n : ℝ) * (bernoulli' n : ℝ)) = 1 + (z + 2 : ℝ) * (1 / 2 : ℝ) +
          ∑ k ∈ Finset.Icc 2 (z + 1), ((z + 1 + 1).choose k : ℝ) * (bernoulli' k : ℝ) := by
      rw [show z + 1 + 1 = z + 2 by omega, hrange, Finset.sum_insert (by simp),
        Finset.sum_insert (by simp)]
      simp only [Nat.choose_zero_right, Nat.cast_one, bernoulli'_zero, Rat.cast_one, mul_one,
        Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat, bernoulli'_one, Rat.cast_div,
        Rat.cast_one, Rat.cast_ofNat]; ring
    have hIcc_ins : Finset.Icc 2 (z + 1 + 1) = insert (z + 1 + 1) (Finset.Icc 2 (z + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit] at hrec
    rw [hIcc_ins, Finset.sum_insert (by simp), Nat.choose_self, Nat.cast_one, one_mul,
      show ∑ k ∈ Finset.Icc 2 (z + 1), ((z + 1 + 1).choose k : ℝ) * (bernoulli' k : ℝ) =
        (z + 2 : ℝ) / 2 - 1 by linarith]
    have hz_pos : (z + 1 + 1 : ℝ) ≠ 0 := by positivity
    field_simp; push_cast; ring

/-- Connection to the Riemann zeta function at non-positive integers: for $m \ge z + 1$,
$C_m(x \mapsto x^z, 0) = \mathrm{Re}\,\zeta(-z)$. -/
theorem ramanujanApprox_monomial_zero (z : ℕ) {m : ℕ} (hmz : z + 1 ≤ m) :
    ramanujanApprox m (fun x ↦ x ^ z) 0 = (riemannZeta (-(z : ℂ))).re := by
  rw [ramanujanApprox_monomial z hmz 0, zero_pow (Nat.succ_ne_zero z), zero_div, zero_sub,
    riemannZeta_neg_nat_eq_bernoulli' z]
  have hcast : (-(bernoulli' (z + 1) : ℂ) / ((z : ℂ) + 1)) =
      ((-(bernoulli' (z + 1) : ℝ) / ((z : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.ofReal_re]; ring

/-- Base-point shift formula for `ramanujanApprox` under interval integrability. -/
theorem ramanujanApprox_sub_of_intervalIntegrable {m : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (ha : IntervalIntegrable f volume a 1) (hb : IntervalIntegrable f volume b 1) :
    ramanujanApprox m f b - ramanujanApprox m f a = ∫ x in a..b, f x := by
  have hab : IntervalIntegrable f volume a b := (hb.trans ha.symm).symm
  have hadd := intervalIntegral.integral_add_adjacent_intervals hab hb
  rw [ramanujanApprox_apply, ramanujanApprox_apply]; linarith

/-- Base-point shift formula for `ramanujanApprox` (equation `(213)`):
$C_m(f, b) - C_m(f, a) = \int_a^b f(x)\,dx$ for continuous $f$. -/
theorem ramanujanApprox_sub {m : ℕ} {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    ramanujanApprox m f b - ramanujanApprox m f a = ∫ x in a..b, f x :=
  ramanujanApprox_sub_of_intervalIntegrable (hf.intervalIntegrable a 1) (hf.intervalIntegrable b 1)

/-- Convergent-series evaluation of $C_m(f, 1)$ (equation `(217)`):
$C_m(f, 1) = \sum_{n=1}^\infty f(n) - \int_1^\infty f(x)\,dx$. -/
theorem ramanujanApprox_one_convergent {f : ℝ → ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hf : ContDiff ℝ m f)
    (hf_int : IntegrableOn f (Ioi (1 : ℝ)))
    (hf_sum : Summable (fun n : ℕ+ ↦ f n))
    (hderiv_tend : ∀ k ∈ Finset.Icc 2 m,
      Tendsto (fun N : ℕ ↦ iteratedDeriv (k - 1) f N) atTop (𝓝 0))
    (hrem_int : IntegrableOn
      (fun x ↦ Asymptotics.periodicBernoulli m x * iteratedDeriv m f x) (Ioi (1 : ℝ))) :
    ramanujanApprox m f 1 = (∑' n : ℕ+, f n) - ∫ x in Ioi (1 : ℝ), f x := by
  have hf_tend : Tendsto (fun N : ℕ ↦ f N) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mp
    (((Equiv.pnatEquivNat.symm.summable_iff (f := fun n : ℕ+ ↦ f n)).mpr
      hf_sum).tendsto_atTop_zero.congr fun _ ↦ rfl)
  have hsum_eq : ∀ N : ℕ, ∑ n ∈ Finset.Icc (1 : ℤ) N, f n =
      ∑ k ∈ Finset.range N, f ((⟨k + 1, Nat.succ_pos k⟩ : ℕ+) : ℕ) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hIcc : Finset.Icc (1 : ℤ) (N + 1 : ℕ) =
          insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) (N : ℕ)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, Finset.sum_range_succ]; push_cast; ring
  have hlhs : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (1 : ℤ) N, f n) atTop (𝓝 (∑' n : ℕ+, f n)) :=
    ((Equiv.pnatEquivNat.symm.hasSum_iff (f := fun n : ℕ+ ↦ f n)).mpr hf_sum.hasSum).congr_fun
      (fun _ ↦ rfl) |>.tendsto_sum_nat.congr fun N ↦ (hsum_eq N).symm
  have hint_tend : Tendsto (fun N : ℕ ↦ ∫ x in (1 : ℝ)..(N : ℝ), f x) atTop
      (𝓝 (∫ x in Ioi (1 : ℝ), f x)) :=
    (intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hf_int tendsto_natCast_atTop_atTop).congr'
      (by filter_upwards with N; rfl)
  have hderiv_sum_tend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 2 m,
      ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) f N) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _k ∈ Finset.Icc 2 m, (0 : ℝ) by simp]
    exact tendsto_finsetSum _ fun k hk ↦ by
      simpa using (tendsto_const_nhds (x := (bernoulli' k : ℝ) / (k.factorial : ℝ))).mul
        (hderiv_tend k hk)
  have hrem_tend : Tendsto (fun N : ℕ ↦ ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
      (∫ x in Ioi (N : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m f x))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (-1 : ℝ) ^ m / (m.factorial : ℝ))).mul
      (tendsto_setIntegral_Ioi_nat_zero hrem_int)
  have hrhs : Tendsto (fun N : ℕ ↦ (∫ x in (1 : ℝ)..(N : ℝ), f x) + f N / 2 +
        (∑ k ∈ Finset.Icc 2 m,
          ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) f N) +
        ((-1 : ℝ) ^ m / (m.factorial : ℝ)) * (∫ x in Ioi (N : ℝ),
          Asymptotics.periodicBernoulli m x * iteratedDeriv m f x) + ramanujanApprox m f 1)
      atTop (𝓝 ((∫ x in Ioi (1 : ℝ), f x) + ramanujanApprox m f 1)) := by
    have hf2 : Tendsto (fun N : ℕ ↦ f N / 2) atTop (𝓝 0) := by simpa using hf_tend.div_const 2
    simpa only [add_zero] using
      (((hint_tend.add hf2).add hderiv_sum_tend).add hrem_tend).add tendsto_const_nhds
  have hev : (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (1 : ℤ) N, f n) =ᶠ[atTop]
      (fun N : ℕ ↦ (∫ x in (1 : ℝ)..(N : ℝ), f x) + f N / 2 +
        (∑ k ∈ Finset.Icc 2 m,
          ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) f N) +
        ((-1 : ℝ) ^ m / (m.factorial : ℝ)) * (∫ x in Ioi (N : ℝ),
          Asymptotics.periodicBernoulli m x * iteratedDeriv m f x) + ramanujanApprox m f 1) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    simpa only [Int.cast_natCast] using
      eulerMaclaurin_ramanujan_finite hm (N := (N : ℤ)) (by exact_mod_cast hN) 1 hf hrem_int
  linarith [tendsto_nhds_unique (hlhs.congr' hev) hrhs]

/-- Limiting Ramanujan constant $C_m(f, \infty) = \sum_{n=1}^\infty f(n)$ for convergent series. -/
theorem ramanujanApprox_tendsto_atTop {f : ℝ → ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hf : ContDiff ℝ m f)
    (hf_int : IntegrableOn f (Ioi (1 : ℝ)))
    (hf_sum : Summable (fun n : ℕ+ ↦ f n))
    (hderiv_tend : ∀ k ∈ Finset.Icc 2 m,
      Tendsto (fun N : ℕ ↦ iteratedDeriv (k - 1) f N) atTop (𝓝 0))
    (hrem_int : IntegrableOn
      (fun x ↦ Asymptotics.periodicBernoulli m x * iteratedDeriv m f x) (Ioi (1 : ℝ))) :
    Tendsto (fun b : ℝ ↦ ramanujanApprox m f b) atTop (𝓝 (∑' n : ℕ+, f n)) := by
  have heq : ∀ b : ℝ, ramanujanApprox m f b = ramanujanApprox m f 1 + ∫ x in (1 : ℝ)..b, f x :=
    fun b ↦ by linarith [ramanujanApprox_sub (m := m) hf.continuous 1 b]
  have h1 := ramanujanApprox_one_convergent hm hf hf_int hf_sum hderiv_tend hrem_int
  have hlim : Tendsto (fun b : ℝ ↦ ramanujanApprox m f 1 + ∫ x in (1 : ℝ)..b, f x) atTop
      (𝓝 (ramanujanApprox m f 1 + ∫ x in Ioi (1 : ℝ), f x)) :=
    tendsto_const_nhds.add (intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hf_int tendsto_id)
  rw [h1, sub_add_cancel] at hlim
  exact hlim.congr fun b ↦ by rw [heq b, h1]

end Papers.arxiv_2401_10981
