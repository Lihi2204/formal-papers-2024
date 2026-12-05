module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maja Petrovic, Branko Malesevic, "The area
   of H\"ugelsch\"affer curves via Taylor series", arXiv:2403.04944,
   https://arxiv.org/abs/2403.04944. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Maja Petrović and Branko Malešević,
"The area of Hügelschäffer curves via Taylor series", arXiv:2403.04944 (v1),
https://arxiv.org/abs/2403.04944. Original paper copyright (c) 2024 Maja Petrović and Branko
Malešević (figures: (c) First Author), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2403_04944/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import PaperLib.Data.Nat.DoubleFactorial
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Complete Elliptic Integral Series, the `D`-Elliptic Integral, and the Egg-Curve Area Series

This module formalizes the power-series expansions of the complete elliptic integrals `K(x)`,
`E(x)`, and `D(x)` together with the area function `A(k)` of the egg-shaped Hügelschäffer curve
and the resulting series representation of `1 / π` from Sections 3.1, 3.2, and 4 of Maja Petrović
and Branko Malešević, *"The area of Hügelschäffer curves via Taylor series"*, `arXiv:2403.04944v1`.

## Main declarations

* `HugelschafferCurve.oddDoubleFactorial`,
  `HugelschafferCurve.oddDoubleFactorial_div_evenDoubleFactorial`,
  `HugelschafferCurve.doubleFactorial_succ_div`: subtraction-free odd double-factorial sequence and
  its exact ratio identity with `Real.centralBinomHalf`.
* `HugelschafferCurve.hasSum_legendreK`, `HugelschafferCurve.hasSum_legendreK_centralBinomHalf`,
  `HugelschafferCurve.legendreK_eq_tsum`, `HugelschafferCurve.not_summable_legendreK_series_one`:
  Maclaurin series of `K(x)` on `(-1, 1)` and divergence at `x = 1`.
* `HugelschafferCurve.eSeriesCoeff`, `HugelschafferCurve.hasSum_legendreEc_sub`,
  `HugelschafferCurve.legendreEc_eq_pi_div_two_sub_tsum`,
  `HugelschafferCurve.hasSum_legendreEc_even`,
  `HugelschafferCurve.summable_legendreEc_series_one`: Maclaurin series of `E(x)` on the closed
  interval `[-1, 1]` and boundary summability at `x = 1`.
* `HugelschafferCurve.ellipticD`, `HugelschafferCurve.ellipticD_eq_integral`,
  `HugelschafferCurve.hasSum_ellipticD`, `HugelschafferCurve.ellipticD_eq_tsum`,
  `HugelschafferCurve.continuousOn_ellipticD`, `HugelschafferCurve.tendsto_ellipticD_zero`,
  `HugelschafferCurve.not_summable_ellipticD_series_one`: complete `D`-elliptic integral, its
  trigonometric integral representation, Maclaurin series and continuity on `(-1, 1)`, and
  divergence at `x = 1`.
* `HugelschafferCurve.ellipticDRaw`, `HugelschafferCurve.ellipticDRaw_zero_ne_series`,
  `HugelschafferCurve.not_pi_div_four_le_ellipticDRaw_zero`,
  `HugelschafferCurve.not_continuousAt_ellipticDRaw_zero`: verbatim piecewise formula at `x = 0`
  and formal verification of the origin value discrepancy.
* `HugelschafferCurve.eggArea`, `HugelschafferCurve.eggArea_of_mem_Ioo`,
  `HugelschafferCurve.eggAreaSeriesCoeff`, `HugelschafferCurve.hasSum_eggArea_sub`,
  `HugelschafferCurve.eggArea_eq_sub_tsum`, `HugelschafferCurve.hasSum_eggArea_even`,
  `HugelschafferCurve.continuousOn_eggArea`, `HugelschafferCurve.strictAntiOn_eggArea`: egg-curve
  area function, its series representation on `[-1, 1]`, continuity, and strict anti-monotonicity
  on `[0, 1]`.
* `HugelschafferCurve.eggArea_one_eq_series`,
  `HugelschafferCurve.hasSum_series_one_eq_one_sub_eight_div_three_pi`,
  `HugelschafferCurve.one_div_pi_eq_three_div_eight_mul`: evaluation at `k = 1` and the resulting
  infinite-series formula for `1 / π`.

## Source correspondence

* Section 3.1 (`\label{K_series}`, `\label{E_series}`, lines 745–766):
  `HugelschafferCurve.hasSum_legendreK`, `HugelschafferCurve.legendreK_eq_tsum`,
  `HugelschafferCurve.not_summable_legendreK_series_one`,
  `HugelschafferCurve.hasSum_legendreEc_sub`,
  `HugelschafferCurve.legendreEc_eq_pi_div_two_sub_tsum`,
  `HugelschafferCurve.hasSum_legendreEc_even`,
  `HugelschafferCurve.summable_legendreEc_series_one`.
* Section 3.2 (`\label{D_def}`, `\label{D_series}`, lines 945–974):
  `HugelschafferCurve.ellipticD`, `HugelschafferCurve.ellipticD_eq_integral`,
  `HugelschafferCurve.ellipticDRaw`, `HugelschafferCurve.hasSum_ellipticD`,
  `HugelschafferCurve.ellipticD_eq_tsum`, `HugelschafferCurve.continuousOn_ellipticD`,
  `HugelschafferCurve.not_summable_ellipticD_series_one`.
* Section 4 (`\label{3_putica}`, `\label{A_series}`, `\label{EPi1}`, `\label{EPi2}`,
  `\label{EPi}`, lines 1077–1153; monotonicity used at line 1307):
  `HugelschafferCurve.eggArea`, `HugelschafferCurve.eggArea_of_mem_Ioo`,
  `HugelschafferCurve.hasSum_eggArea_sub`, `HugelschafferCurve.eggArea_eq_sub_tsum`,
  `HugelschafferCurve.hasSum_eggArea_even`, `HugelschafferCurve.continuousOn_eggArea`,
  `HugelschafferCurve.strictAntiOn_eggArea`, `HugelschafferCurve.eggArea_one_eq_series`,
  `HugelschafferCurve.hasSum_series_one_eq_one_sub_eight_div_three_pi`,
  `HugelschafferCurve.one_div_pi_eq_three_div_eight_mul`.
-/

public section

namespace Papers.arxiv_2403_04944.HugelschafferCurve

open Filter Polynomial Set
open scoped Nat Real Topology

/-! ### 1. Double-factorial ratio bridge -/

/-- The odd double-factorial sequence `(2i - 1)‼` with standard convention `(-1)‼ = 1` at `i = 0`,
defined by pattern matching without truncated natural-number subtraction. -/
def oddDoubleFactorial : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 1)‼

/-- Defining equation for `oddDoubleFactorial`. -/
theorem oddDoubleFactorial_def (i : ℕ) :
    oddDoubleFactorial i = match i with | 0 => 1 | m + 1 => (2 * m + 1)‼ := (rfl)

@[simp, grind =]
theorem oddDoubleFactorial_zero : oddDoubleFactorial 0 = 1 := (rfl)

@[simp, grind =]
theorem oddDoubleFactorial_succ (m : ℕ) : oddDoubleFactorial (m + 1) = (2 * m + 1)‼ := (rfl)

/-- For `1 ≤ i`, `oddDoubleFactorial i` agrees with `(2 * i - 1)‼`. -/
theorem oddDoubleFactorial_of_pos {i : ℕ} (hi : 1 ≤ i) :
    oddDoubleFactorial i = (2 * i - 1)‼ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have h : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [oddDoubleFactorial_succ, h]

/-- `oddDoubleFactorial i` agrees for every `i : ℕ` (including `i = 0`, where `(-1)‼ = 1`) with the
canonical integer double factorial `Int.doubleFactorial (2 * (i : ℤ) - 1)`. -/
theorem oddDoubleFactorial_eq_intDoubleFactorial (i : ℕ) :
    oddDoubleFactorial i = Int.doubleFactorial (2 * (i : ℤ) - 1) := by
  cases i with
  | zero => simp
  | succ m =>
    rw [oddDoubleFactorial_succ, Nat.intDoubleFactorial_two_mul_sub_one (m + 1),
      Nat.doubleFactorial_two_mul_succ_sub_one]

/-- Every term of `oddDoubleFactorial` is strictly positive. -/
theorem oddDoubleFactorial_pos (i : ℕ) : 0 < oddDoubleFactorial i := by
  cases i with
  | zero => exact Nat.zero_lt_one
  | succ m => exact Nat.doubleFactorial_pos _

private lemma oddDoubleFactorial_succ_eq_mul (m : ℕ) :
    oddDoubleFactorial (m + 1) = (2 * m + 1) * oddDoubleFactorial m := by
  cases m with
  | zero => simp
  | succ k =>
    simp only [oddDoubleFactorial_succ]
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, Nat.doubleFactorial_add_two]

/-- The ratio `(2i - 1)‼ / (2i)‼` equals the normalized central binomial coefficient
`Real.centralBinomHalf i`. -/
theorem oddDoubleFactorial_div_evenDoubleFactorial (i : ℕ) :
    (oddDoubleFactorial i : ℝ) / ((2 * i)‼ : ℝ) = Real.centralBinomHalf i := by
  induction i with
  | zero => simp
  | succ m ih =>
    rw [oddDoubleFactorial_succ_eq_mul, show 2 * (m + 1) = 2 * m + 2 by ring,
      Nat.doubleFactorial_add_two, Real.centralBinomHalf_succ, ← ih]
    push_cast
    rw [div_mul_div_comm]
    congr 2
    ring

/-- The shifted double-factorial ratio `(2i + 1)‼ / (2i + 2)‼` equals
`Real.centralBinomHalf (i + 1)`. -/
theorem doubleFactorial_succ_div (i : ℕ) :
    (((2 * i + 1)‼ : ℝ) / ((2 * i + 2)‼ : ℝ)) = Real.centralBinomHalf (i + 1) := by
  simpa [oddDoubleFactorial_succ, Nat.mul_add] using
    oddDoubleFactorial_div_evenDoubleFactorial (i + 1)

noncomputable section

/-! ### 2. Hypergeometric and boundary-convergence helpers -/

private lemma hasSum_pi_div_two_mul_hypergeometric (a : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun i : ℕ ↦
        π / 2 * ((ascPochhammer ℝ i).eval a / (i ! : ℝ)) * Real.centralBinomHalf i * x ^ (2 * i))
      (π / 2 * ₂F₁ a (1 / 2) 1 (x ^ 2)) := by
  have hx_sq : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx)
  let p := ordinaryHypergeometricSeries ℝ a (1 / 2) 1
  have hmem : x ^ 2 ∈ Metric.eball (0 : ℝ) p.radius := by
    refine Metric.eball_subset_eball (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ a
      (1 / 2) 1) ?_
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg x)]
    exact ENNReal.ofReal_lt_one.mpr hx_sq
  have hp : HasSum (fun i : ℕ ↦ π / 2 * (p i fun _ ↦ x ^ 2))
      (π / 2 * ₂F₁ a (1 / 2) 1 (x ^ 2)) := by
    have hs := (p.hasSum hmem).mul_left (π / 2)
    rwa [ordinaryHypergeometric_sum_eq,
      ← congr_fun (ordinaryHypergeometric_eq_tsum a (1 / 2) 1) (x ^ 2)] at hs
  refine hp.congr_fun fun i ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, ascPochhammer_eval_one, smul_eq_mul,
    Real.centralBinomHalf_eq_ascPochhammer_div_factorial, ← pow_mul]
  have hfac : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  field_simp [hfac]

private lemma ascPochhammer_eval_neg_one_half_div_factorial (i : ℕ) :
    (ascPochhammer ℝ i).eval (-1 / 2 : ℝ) / (i ! : ℝ) =
      -Real.centralBinomHalf i / (2 * (i : ℝ) - 1) := by
  have hpoch := ascPochhammer_eval_succ (S := ℝ) i (-1 / 2 : ℝ)
  have h1 : (-1 / 2 + 1 : ℝ) = 1 / 2 := by norm_num
  rw [h1] at hpoch
  have hne : (2 * (i : ℝ) - 1) ≠ 0 := fun h ↦ by
    have : (2 * i : ℤ) = 1 := by exact_mod_cast (by linarith : 2 * (i : ℝ) = 1)
    omega
  have hfac : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  rw [Real.centralBinomHalf_eq_ascPochhammer_div_factorial]
  field_simp [hne, hfac]
  linarith

private lemma hasSum_even_Icc_of_Ioo {c : ℕ → ℝ} {F : ℝ → ℝ}
    (hc_nonneg : ∀ m, 0 ≤ c m) (hc_sum : Summable c)
    (heven : ∀ x, F (-x) = F x)
    (hIoo : ∀ x ∈ Ioo (-1 : ℝ) 1, HasSum (fun m : ℕ ↦ c m * x ^ (2 * (m + 1))) (F x))
    (hlim : Tendsto F (𝓝[<] 1) (𝓝 (F 1)))
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ c m * x ^ (2 * (m + 1))) (F x) := by
  have hF1 : HasSum c (F 1) := by
    have hdom : Tendsto (fun y : ℝ ↦ ∑' m : ℕ, c m * y ^ (2 * (m + 1))) (𝓝[<] 1)
        (𝓝 (∑' m : ℕ, c m)) := by
      refine tendsto_tsum_of_dominated_convergence hc_sum (fun m ↦ ?_) ?_
      · have hcont : Continuous fun y : ℝ ↦ c m * y ^ (2 * (m + 1)) := by fun_prop
        simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with y hy m
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nonneg m), abs_pow]
        exact mul_le_of_le_one_right (hc_nonneg m)
          (pow_le_one₀ (abs_nonneg y) (abs_lt.mpr hy).le)
    have hcongr : Tendsto (fun y : ℝ ↦ ∑' m : ℕ, c m * y ^ (2 * (m + 1))) (𝓝[<] 1) (𝓝 (F 1)) := by
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with y hy
      exact (hIoo y hy).tsum_eq.symm
    have heq : (∑' m : ℕ, c m) = F 1 := tendsto_nhds_unique hdom hcongr
    exact heq ▸ hc_sum.hasSum
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
  · rw [heven 1]
    refine hF1.congr_fun fun m ↦ ?_
    rw [pow_mul, neg_one_sq, one_pow, mul_one]
  · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · simpa using hF1
    · exact hIoo x ⟨hx_gt, hx_lt⟩

private lemma not_summable_one_div_succ : ¬ Summable fun m : ℕ ↦ 1 / ((m : ℝ) + 1) := by
  intro h
  exact Real.not_summable_natCast_inv <| (summable_nat_add_iff 1).mp <|
    h.congr fun m ↦ by push_cast; simp [one_div]

private lemma summable_one_div_succ_sq : Summable fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2 := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  exact h.congr fun m ↦ by push_cast; rfl

/-! ### 3. Section 3.1 — Power series of `K(x)` and `E(x)` -/

/-- Power-series expansion of the complete elliptic integral of the first kind `K(x)` on `(-1, 1)`
in terms of `Real.centralBinomHalf`. -/
theorem hasSum_legendreK_centralBinomHalf {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun i : ℕ ↦ π / 2 * Real.centralBinomHalf i ^ 2 * x ^ (2 * i))
      (TauCeti.Real.legendreK x) := by
  have hx_sq : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx)
  rw [TauCeti.Real.legendreK_eq_ordinaryHypergeometric hx_sq]
  refine (hasSum_pi_div_two_mul_hypergeometric (1 / 2) hx).congr_fun fun i ↦ ?_
  rw [← Real.centralBinomHalf_eq_ascPochhammer_div_factorial]
  ring

/-- Power-series expansion of the complete elliptic integral of the first kind `K(x)` on `(-1, 1)`
in double-factorial form. -/
theorem hasSum_legendreK {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun i : ℕ ↦ π / 2 * ((oddDoubleFactorial i : ℝ) / ((2 * i)‼ : ℝ)) ^ 2 * x ^ (2 * i))
      (TauCeti.Real.legendreK x) := by
  refine (hasSum_legendreK_centralBinomHalf hx).congr_fun fun i ↦ ?_
  rw [oddDoubleFactorial_div_evenDoubleFactorial]

/-- `tsum` form of the Maclaurin series of `K(x)` for `x ∈ (-1, 1)`. -/
theorem legendreK_eq_tsum {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    TauCeti.Real.legendreK x =
      ∑' i : ℕ, π / 2 * ((oddDoubleFactorial i : ℝ) / ((2 * i)‼ : ℝ)) ^ 2 * x ^ (2 * i) :=
  (hasSum_legendreK hx).tsum_eq.symm

/-- At the boundary `x = 1`, the Maclaurin series of `K` diverges. -/
theorem not_summable_legendreK_series_one :
    ¬ Summable fun i : ℕ ↦ π / 2 * ((oddDoubleFactorial i : ℝ) / ((2 * i)‼ : ℝ)) ^ 2 := by
  intro hsum
  have hshift := (summable_nat_add_iff 1).mpr hsum
  have hlow : ∀ m : ℕ, π / 8 * (1 / ((m : ℝ) + 1)) ≤
      π / 2 * ((oddDoubleFactorial (m + 1) : ℝ) / ((2 * (m + 1))‼ : ℝ)) ^ 2 := fun m ↦ by
    rw [oddDoubleFactorial_div_evenDoubleFactorial]
    have hm : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have h1 := Real.inv_two_mul_sqrt_le_centralBinomHalf hm
    have hpos : 0 < 2 * √((m + 1 : ℕ) : ℝ) := by positivity
    have hsq : (1 / (2 * √((m + 1 : ℕ) : ℝ))) ^ 2 ≤ Real.centralBinomHalf (m + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hsimp : (1 / (2 * √((m + 1 : ℕ) : ℝ))) ^ 2 = 1 / (4 * ((m : ℝ) + 1)) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
      push_cast
      ring
    rw [hsimp] at hsq
    calc π / 8 * (1 / ((m : ℝ) + 1))
        = π / 2 * (1 / (4 * ((m : ℝ) + 1))) := by field_simp; ring
      _ ≤ π / 2 * Real.centralBinomHalf (m + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  have hdiv : Summable fun m : ℕ ↦ π / 8 * (1 / ((m : ℝ) + 1)) :=
    Summable.of_nonneg_of_le (fun m ↦ by positivity) hlow hshift
  exact not_summable_one_div_succ ((hdiv.mul_left (8 / π)).congr fun m ↦ by
    field_simp [Real.pi_ne_zero])

/-- Even-degree Maclaurin coefficient sequence of the complete elliptic integral of the second kind
`E(x) = ∑_{i=0}^∞ eSeriesCoeff i * x^{2i}`. -/
def eSeriesCoeff : ℕ → ℝ
  | 0 => π / 2
  | m + 1 =>
    -(π / 2 * (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2 * (1 / (2 * (m : ℝ) + 1)))

/-- Defining equation for `eSeriesCoeff`. -/
theorem eSeriesCoeff_def (i : ℕ) :
    eSeriesCoeff i = match i with
      | 0 => π / 2
      | m + 1 =>
        -(π / 2 * (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2 * (1 / (2 * (m : ℝ) + 1))) :=
  (rfl)

@[simp, grind =]
theorem eSeriesCoeff_zero : eSeriesCoeff 0 = π / 2 := (rfl)

@[simp, grind =]
theorem eSeriesCoeff_succ (m : ℕ) :
    eSeriesCoeff (m + 1) =
      -(π / 2 * (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2 * (1 / (2 * (m : ℝ) + 1))) :=
  (rfl)

/-- Every higher even Maclaurin coefficient `eSeriesCoeff (m + 1)` of `E` is strictly negative. -/
theorem eSeriesCoeff_succ_neg (m : ℕ) : eSeriesCoeff (m + 1) < 0 := by
  rw [eSeriesCoeff_succ, neg_lt_zero]
  positivity

/-- At the boundary `x = 1`, the series in the expansion of `E(x)` is summable. -/
theorem summable_legendreEc_series_one :
    Summable fun m : ℕ ↦
      π / 2 * (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2 * (1 / (2 * (m : ℝ) + 1)) := by
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    (summable_one_div_succ_sq.mul_left (π / 2))
  rw [doubleFactorial_succ_div]
  have h1 := Real.centralBinomHalf_le_inv_sqrt (m + 1)
  have hsq : Real.centralBinomHalf (m + 1) ^ 2 ≤ 1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
    have h := pow_le_pow_left₀ (Real.centralBinomHalf_pos (m + 1)).le h1 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h
  have hprod : Real.centralBinomHalf (m + 1) ^ 2 * (1 / (2 * (m : ℝ) + 1)) ≤
      1 / ((m : ℝ) + 1) ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hsq (by positivity)).trans ?_
    push_cast
    rw [one_div_mul_one_div, one_div_le_one_div (by positivity) (by positivity)]
    nlinarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hprod (by positivity)

private lemma hasSum_legendreEc_sub_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun m : ℕ ↦
        π / 2 * (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2 *
          (1 / (2 * (m : ℝ) + 1)) * x ^ (2 * (m + 1)))
      (π / 2 - TauCeti.Real.legendreEc x) := by
  have hx_sq : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx)
  have h0 : HasSum (fun i : ℕ ↦ eSeriesCoeff i * x ^ (2 * i)) (TauCeti.Real.legendreEc x) := by
    rw [TauCeti.Real.legendreEc_eq_ordinaryHypergeometric hx_sq]
    refine (hasSum_pi_div_two_mul_hypergeometric (-1 / 2) hx).congr_fun fun i ↦ ?_
    rw [ascPochhammer_eval_neg_one_half_div_factorial]
    cases i with
    | zero => simp
    | succ m =>
      simp only [eSeriesCoeff_succ, doubleFactorial_succ_div]
      push_cast
      ring
  have h1 := (hasSum_nat_add_iff' (f := fun i : ℕ ↦ eSeriesCoeff i * x ^ (2 * i)) 1).mpr h0
  simp only [Finset.range_one, Finset.sum_singleton, eSeriesCoeff_zero, mul_zero, pow_zero,
    mul_one, eSeriesCoeff_succ] at h1
  simpa only [neg_sub] using h1.neg.congr_fun fun m ↦ by ring

/-- On the full closed interval `[-1, 1]`, the series
`∑_{m=0}^∞ (π / 2) ((2m + 1)‼ / (2m + 2)‼)² (1 / (2m + 1)) x^{2(m + 1)}` converges to
`π / 2 - E(x)`. -/
theorem hasSum_legendreEc_sub {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun m : ℕ ↦
        π / 2 * (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2 *
          (1 / (2 * (m : ℝ) + 1)) * x ^ (2 * (m + 1)))
      (π / 2 - TauCeti.Real.legendreEc x) := by
  refine hasSum_even_Icc_of_Ioo (fun m ↦ by positivity) summable_legendreEc_series_one
    (fun y ↦ by simp) (fun y hy ↦ hasSum_legendreEc_sub_Ioo hy) ?_ hx
  exact ((continuous_const.sub TauCeti.Real.continuous_legendreEc).tendsto 1).mono_left
    nhdsWithin_le_nhds

/-- `tsum` expansion of the complete elliptic integral of the second kind `E(x)` on the closed
interval `[-1, 1]`. -/
theorem legendreEc_eq_pi_div_two_sub_tsum {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    TauCeti.Real.legendreEc x = π / 2 - ∑' m : ℕ,
      π / 2 * (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2 *
        (1 / (2 * (m : ℝ) + 1)) * x ^ (2 * (m + 1)) := by
  linarith [(hasSum_legendreEc_sub hx).tsum_eq]

/-- Even power-series expansion `E(x) = ∑_{i=0}^∞ eSeriesCoeff i * x^{2i}` on `[-1, 1]`. -/
theorem hasSum_legendreEc_even {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun i : ℕ ↦ eSeriesCoeff i * x ^ (2 * i)) (TauCeti.Real.legendreEc x) := by
  rw [← hasSum_nat_add_iff' (f := fun i : ℕ ↦ eSeriesCoeff i * x ^ (2 * i)) 1]
  simp only [Finset.range_one, Finset.sum_singleton, eSeriesCoeff_zero, mul_zero, pow_zero,
    mul_one, eSeriesCoeff_succ]
  simpa only [neg_sub] using (hasSum_legendreEc_sub hx).neg.congr_fun fun m ↦ by ring

/-- `tsum` form of the even power-series expansion of `E(x)` on `[-1, 1]`. -/
theorem legendreEc_eq_tsum_even {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    TauCeti.Real.legendreEc x = ∑' i : ℕ, eSeriesCoeff i * x ^ (2 * i) :=
  (hasSum_legendreEc_even hx).tsum_eq.symm

/-! ### 4. Section 3.2 — Complete `D`-elliptic integral, origin discrepancy, and power series -/

/-- The complete `D`-elliptic integral `D(x) = (K(x) - E(x)) / x²` for `x ≠ 0`, continuously
completed by `D(0) = π / 4`. -/
def ellipticD (x : ℝ) : ℝ :=
  if x = 0 then π / 4 else (TauCeti.Real.legendreK x - TauCeti.Real.legendreEc x) / x ^ 2

/-- Defining equation for `ellipticD`. -/
theorem ellipticD_def (x : ℝ) :
    ellipticD x =
      if x = 0 then π / 4 else (TauCeti.Real.legendreK x - TauCeti.Real.legendreEc x) / x ^ 2 :=
  (rfl)

@[simp, grind =]
theorem ellipticD_zero : ellipticD 0 = π / 4 := by simp [ellipticD]

/-- Away from `x = 0`, `ellipticD x = (K(x) - E(x)) / x²`. -/
theorem ellipticD_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    ellipticD x = (TauCeti.Real.legendreK x - TauCeti.Real.legendreEc x) / x ^ 2 := by
  simp [ellipticD_def, hx]

@[simp]
theorem ellipticD_neg (x : ℝ) : ellipticD (-x) = ellipticD x := by
  simp [ellipticD_def]

/-- Integral representation `D(x) = ∫_0^{π/2} sin² θ / √(1 - x² sin² θ) dθ` for all
`x ∈ (-1, 1)`, including `x = 0`. -/
theorem ellipticD_eq_integral {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ellipticD x = ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ 2 / √(1 - x ^ 2 * Real.sin θ ^ 2) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [ellipticD_zero, zero_pow two_ne_zero, zero_mul, sub_zero, Real.sqrt_one, div_one]
    have hw := TauCeti.integral_sin_pow_even_eq_ascPochhammer 1
    simp only [mul_one, ascPochhammer_one, eval_X, Nat.factorial_one, Nat.cast_one,
      div_one] at hw
    linarith
  · have hx_sq : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx)
    have hrel := TauCeti.Real.legendreE_eq_legendreF_sub (k := x)
      (by positivity : (0 : ℝ) ≤ π / 2) le_rfl (by simpa using hx_sq)
    rw [← TauCeti.Real.legendreEc_def, ← TauCeti.Real.legendreK_def] at hrel
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
    rw [ellipticD_of_ne_zero hx0,
      show TauCeti.Real.legendreK x - TauCeti.Real.legendreEc x =
        x ^ 2 * ∫ θ in (0 : ℝ)..(π / 2),
          (1 - x ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2 by linarith,
      mul_div_cancel_left₀ _ hx2]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [TauCeti.Real.legendreF_integrand_eq_inv_sqrt, inv_mul_eq_div]

/-- Maclaurin series expansion of the complete `D`-elliptic integral on `(-1, 1)` (including
`x = 0`). -/
theorem hasSum_ellipticD {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun i : ℕ ↦
        π * (((i : ℝ) + 1) / (2 * (i : ℝ) + 1)) *
          (((2 * i + 1)‼ : ℝ) / ((2 * i + 2)‼ : ℝ)) ^ 2 * x ^ (2 * i))
      (ellipticD x) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [ellipticD_zero]
    have h0 := hasSum_single (f := fun i : ℕ ↦
      π * (((i : ℝ) + 1) / (2 * (i : ℝ) + 1)) *
        (((2 * i + 1)‼ : ℝ) / ((2 * i + 2)‼ : ℝ)) ^ 2 * (0 : ℝ) ^ (2 * i)) 0 fun i hi ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      simp [pow_mul]
    refine h0.trans_eq ?_
    rw [doubleFactorial_succ_div 0, Real.centralBinomHalf_one]
    norm_num
    ring
  · have hK1 := (hasSum_nat_add_iff' (f := fun i : ℕ ↦
      π / 2 * Real.centralBinomHalf i ^ 2 * x ^ (2 * i)) 1).mpr
      (hasSum_legendreK_centralBinomHalf hx)
    simp only [Finset.range_one, Finset.sum_singleton, Real.centralBinomHalf_zero, one_pow,
      mul_one, mul_zero, pow_zero] at hK1
    have hE := (hasSum_legendreEc_sub (Ioo_subset_Icc_self hx)).congr_fun fun i ↦ by
      rw [doubleFactorial_succ_div]
    have hadd := hK1.add hE
    rw [show TauCeti.Real.legendreK x - π / 2 + (π / 2 - TauCeti.Real.legendreEc x) =
      TauCeti.Real.legendreK x - TauCeti.Real.legendreEc x by ring] at hadd
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
    rw [ellipticD_of_ne_zero hx0]
    refine (hadd.div_const (x ^ 2)).congr_fun fun i ↦ ?_
    rw [doubleFactorial_succ_div, show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]
    have h2i : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hx2, h2i]
    ring

/-- `tsum` form of the Maclaurin series of `ellipticD` on `(-1, 1)`. -/
theorem ellipticD_eq_tsum {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ellipticD x = ∑' i : ℕ,
      π * (((i : ℝ) + 1) / (2 * (i : ℝ) + 1)) *
        (((2 * i + 1)‼ : ℝ) / ((2 * i + 2)‼ : ℝ)) ^ 2 * x ^ (2 * i) :=
  (hasSum_ellipticD hx).tsum_eq.symm

private lemma continuousAt_ellipticD {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt ellipticD x := by
  set r := (|x| + 1) / 2 with hr_def
  have hx_abs : |x| < 1 := abs_lt.mpr hx
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by linarith [hr_def]
  have hx_lt_r : |x| < r := by linarith [hr_def]
  have hsub : Ioo (-r) r ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo (by linarith) hr_lt.le
  have hgeom : Summable fun i : ℕ ↦ π * (r ^ 2) ^ i :=
    (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left π
  have hcont : ContinuousOn (fun y : ℝ ↦ ∑' i : ℕ,
      π * (((i : ℝ) + 1) / (2 * (i : ℝ) + 1)) *
        (((2 * i + 1)‼ : ℝ) / ((2 * i + 2)‼ : ℝ)) ^ 2 * y ^ (2 * i)) (Ioo (-r) r) := by
    refine continuousOn_tsum (fun i ↦ by fun_prop) hgeom fun i y hy ↦ ?_
    have hy_abs : |y| ≤ r := (abs_lt.mpr hy).le
    rw [doubleFactorial_succ_div, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity), abs_pow, pow_mul]
    have h1 : ((i : ℝ) + 1) / (2 * (i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h2 : Real.centralBinomHalf (i + 1) ^ 2 ≤ 1 :=
      pow_le_one₀ (Real.centralBinomHalf_pos _).le (Real.centralBinomHalf_le_one _)
    have h3 : (|y| ^ 2) ^ i ≤ (r ^ 2) ^ i :=
      pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg y) hy_abs 2) i
    calc π * (((i : ℝ) + 1) / (2 * (i : ℝ) + 1)) * Real.centralBinomHalf (i + 1) ^ 2 *
          (|y| ^ 2) ^ i
        ≤ π * 1 * 1 * (r ^ 2) ^ i := by gcongr
      _ = π * (r ^ 2) ^ i := by ring
  have hcongr : ContinuousOn ellipticD (Ioo (-r) r) :=
    hcont.congr fun y hy ↦ ellipticD_eq_tsum (hsub hy)
  exact hcongr.continuousAt (isOpen_Ioo.mem_nhds (abs_lt.mp hx_lt_r))

/-- The complete `D`-elliptic integral is continuous on `(-1, 1)`. -/
theorem continuousOn_ellipticD : ContinuousOn ellipticD (Ioo (-1) 1) :=
  fun _ hx ↦ (continuousAt_ellipticD hx).continuousWithinAt

/-- As `x → 0`, `ellipticD x` converges to `π / 4`. -/
theorem tendsto_ellipticD_zero : Tendsto ellipticD (𝓝 0) (𝓝 (π / 4)) :=
  ellipticD_zero ▸ (continuousAt_ellipticD (by norm_num)).tendsto

/-- At the boundary `x = 1`, the Maclaurin series of `D` diverges. -/
theorem not_summable_ellipticD_series_one :
    ¬ Summable fun i : ℕ ↦
      π * (((i : ℝ) + 1) / (2 * (i : ℝ) + 1)) *
        (((2 * i + 1)‼ : ℝ) / ((2 * i + 2)‼ : ℝ)) ^ 2 := by
  intro hsum
  have hlow : ∀ i : ℕ, π / 8 * (1 / ((i : ℝ) + 1)) ≤
      π * (((i : ℝ) + 1) / (2 * (i : ℝ) + 1)) *
        (((2 * i + 1)‼ : ℝ) / ((2 * i + 2)‼ : ℝ)) ^ 2 := fun i ↦ by
    rw [doubleFactorial_succ_div]
    have h1 : (1 / 2 : ℝ) ≤ ((i : ℝ) + 1) / (2 * (i : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hi1 : 1 ≤ i + 1 := Nat.le_add_left 1 i
    have hcb := Real.inv_two_mul_sqrt_le_centralBinomHalf hi1
    have hsq : 1 / (4 * ((i : ℝ) + 1)) ≤ Real.centralBinomHalf (i + 1) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hcb 2
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity), Nat.cast_add,
        Nat.cast_one, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
      exact h
    have hprod : (1 / 2 : ℝ) * (1 / (4 * ((i : ℝ) + 1))) ≤
        (((i : ℝ) + 1) / (2 * (i : ℝ) + 1)) * Real.centralBinomHalf (i + 1) ^ 2 :=
      mul_le_mul h1 hsq (by positivity) (by positivity)
    rw [mul_assoc]
    calc π / 8 * (1 / ((i : ℝ) + 1))
        = π * ((1 / 2 : ℝ) * (1 / (4 * ((i : ℝ) + 1)))) := by field_simp; ring
      _ ≤ π * ((((i : ℝ) + 1) / (2 * (i : ℝ) + 1)) * Real.centralBinomHalf (i + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
  have hdiv : Summable fun i : ℕ ↦ π / 8 * (1 / ((i : ℝ) + 1)) :=
    Summable.of_nonneg_of_le (fun i ↦ by positivity) hlow hsum
  exact not_summable_one_div_succ ((hdiv.mul_left (8 / π)).congr fun i ↦ by
    field_simp [Real.pi_ne_zero])

/-- Raw verbatim piecewise formula setting the value at `x = 0` to `0`, recorded to verify the
origin value discrepancy against the series and integral formulas. -/
def ellipticDRaw (x : ℝ) : ℝ :=
  if x = 0 then 0 else (TauCeti.Real.legendreK x - TauCeti.Real.legendreEc x) / x ^ 2

/-- Defining equation for `ellipticDRaw`. -/
theorem ellipticDRaw_def (x : ℝ) :
    ellipticDRaw x =
      if x = 0 then 0 else (TauCeti.Real.legendreK x - TauCeti.Real.legendreEc x) / x ^ 2 :=
  (rfl)

@[simp, grind =]
theorem ellipticDRaw_zero : ellipticDRaw 0 = 0 := by simp [ellipticDRaw]

/-- Away from `x = 0`, `ellipticDRaw` agrees with `(K(x) - E(x)) / x²`. -/
theorem ellipticDRaw_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    ellipticDRaw x = (TauCeti.Real.legendreK x - TauCeti.Real.legendreEc x) / x ^ 2 := by
  simp [ellipticDRaw_def, hx]

/-- Setting the origin value to `0` contradicts the Maclaurin series of `D` at `x = 0`, whose sum
is `π / 4`. -/
theorem ellipticDRaw_zero_ne_series :
    ellipticDRaw 0 ≠ ∑' i : ℕ,
      π * (((i : ℝ) + 1) / (2 * (i : ℝ) + 1)) *
        (((2 * i + 1)‼ : ℝ) / ((2 * i + 2)‼ : ℝ)) ^ 2 * (0 : ℝ) ^ (2 * i) := by
  rw [ellipticDRaw_zero, ← ellipticD_eq_tsum (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1), ellipticD_zero]
  linarith [Real.pi_pos]

/-- Setting the origin value to `0` refutes the lower bound `π / 4 ≤ D(0)`. -/
theorem not_pi_div_four_le_ellipticDRaw_zero : ¬ (π / 4 ≤ ellipticDRaw 0) := by
  rw [ellipticDRaw_zero]
  linarith [Real.pi_pos]

/-- Setting the origin value to `0` makes `ellipticDRaw` discontinuous at `0`. -/
theorem not_continuousAt_ellipticDRaw_zero : ¬ ContinuousAt ellipticDRaw 0 := by
  intro hcont
  have h1 : Tendsto ellipticDRaw (𝓝[≠] 0) (𝓝 0) := by
    simpa [ellipticDRaw_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto ellipticDRaw (𝓝[≠] 0) (𝓝 (π / 4)) := by
    refine (tendsto_ellipticD_zero.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [ellipticD_of_ne_zero hx, ellipticDRaw_of_ne_zero hx]
  have heq : (0 : ℝ) = π / 4 := tendsto_nhds_unique h1 h2
  linarith [Real.pi_pos]

/-! ### 5. Section 4 — Egg-curve area function, series on `[-1, 1]`, monotonicity, and `1 / π` -/

/-- Area `A(k)` of the egg-shaped Hügelschäffer curve as a function of the modulus `k`, completed
by the ellipse area `a * b * q * π` at `k = 0` and the parabolic segment area `8 / 3 * a * b * q`
at `k = ±1`. -/
def eggArea (a b q k : ℝ) : ℝ :=
  if k = 0 then a * b * q * π
  else if k ^ 2 = 1 then 8 / 3 * a * b * q
  else 4 / 3 * a * b * q *
    (TauCeti.Real.legendreK k + TauCeti.Real.legendreEc k - ellipticD k)

/-- Defining equation for `eggArea`. -/
theorem eggArea_def (a b q k : ℝ) :
    eggArea a b q k =
      if k = 0 then a * b * q * π
      else if k ^ 2 = 1 then 8 / 3 * a * b * q
      else 4 / 3 * a * b * q *
        (TauCeti.Real.legendreK k + TauCeti.Real.legendreEc k - ellipticD k) := (rfl)

@[simp, grind =]
theorem eggArea_zero (a b q : ℝ) : eggArea a b q 0 = a * b * q * π := by simp [eggArea]

@[simp, grind =]
theorem eggArea_one (a b q : ℝ) : eggArea a b q 1 = 8 / 3 * a * b * q := by simp [eggArea]

@[simp]
theorem eggArea_neg (a b q k : ℝ) : eggArea a b q (-k) = eggArea a b q k := by
  simp [eggArea_def]

/-- For every `k ∈ (-1, 1)` (including `k = 0`), `eggArea a b q k` equals
`4 / 3 * a * b * q * (K(k) + E(k) - D(k))`. -/
theorem eggArea_of_mem_Ioo (a b q : ℝ) {k : ℝ} (hk : k ∈ Ioo (-1 : ℝ) 1) :
    eggArea a b q k =
      4 / 3 * a * b * q *
        (TauCeti.Real.legendreK k + TauCeti.Real.legendreEc k - ellipticD k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [eggArea_zero, TauCeti.Real.legendreK_zero, TauCeti.Real.legendreEc_zero,
      ellipticD_zero]
    ring
  · have hk2 : k ^ 2 ≠ 1 := ((sq_lt_one_iff_abs_lt_one k).mpr (abs_lt.mpr hk)).ne
    simp [eggArea_def, hk0, hk2]

private lemma eggArea_eq_mul_unit (a b q k : ℝ) :
    eggArea a b q k = a * b * q * eggArea 1 1 1 k := by
  simp only [eggArea_def]
  split_ifs <;> ring

/-- Summability at `k = 1` of the normalized series appearing in the expansion of `eggArea` and
`1 / π`. -/
theorem summable_series_one_div_pi :
    Summable fun m : ℕ ↦
      1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2)) *
        (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) summable_one_div_succ_sq
  rw [doubleFactorial_succ_div]
  have hcb : Real.centralBinomHalf (m + 1) ^ 2 ≤ 1 :=
    pow_le_one₀ (Real.centralBinomHalf_pos _).le (Real.centralBinomHalf_le_one _)
  have hden : 1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2)) ≤ 1 / ((m : ℝ) + 1) ^ 2 := by
    rw [one_div_le_one_div (by positivity) (by positivity)]
    nlinarith
  exact (mul_le_of_le_one_right (by positivity) hcb).trans hden

private lemma hasSum_eggArea_unit_sub_Ioo {k : ℝ} (hk : k ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun m : ℕ ↦
        π * (1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2))) *
          (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2 * k ^ (2 * (m + 1)))
      (π - eggArea 1 1 1 k) := by
  have hK := (hasSum_nat_add_iff' (f := fun i : ℕ ↦
    π / 2 * Real.centralBinomHalf i ^ 2 * k ^ (2 * i)) 1).mpr
    (hasSum_legendreK_centralBinomHalf hk)
  simp only [Finset.range_one, Finset.sum_singleton, Real.centralBinomHalf_zero, one_pow,
    mul_one, mul_zero, pow_zero] at hK
  have hE := (hasSum_legendreEc_sub (Ioo_subset_Icc_self hk)).congr_fun fun m ↦ by
    rw [doubleFactorial_succ_div]
  have hD0 := (hasSum_ellipticD hk).congr_fun fun i ↦ by
    rw [doubleFactorial_succ_div]
  have hD := (hasSum_nat_add_iff' (f := fun i : ℕ ↦
    π * (((i : ℝ) + 1) / (2 * (i : ℝ) + 1)) *
      Real.centralBinomHalf (i + 1) ^ 2 * k ^ (2 * i)) 1).mpr hD0
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, mul_zero, pow_zero, mul_one,
    Real.centralBinomHalf_one] at hD
  have hD' : HasSum (fun m : ℕ ↦
      π * (((m : ℝ) + 2) / (2 * (m : ℝ) + 3)) *
        Real.centralBinomHalf (m + 2) ^ 2 * k ^ (2 * (m + 1)))
      (ellipticD k - π / 4) := by
    refine (hD.congr_fun fun m ↦ ?_).trans_eq ?_
    · push_cast; ring
    · norm_num; ring
  have hcomb := ((hK.mul_left (-4 / 3)).add (hE.mul_left (4 / 3))).add (hD'.mul_left (4 / 3))
  have hval : -4 / 3 * (TauCeti.Real.legendreK k - π / 2) +
      4 / 3 * (π / 2 - TauCeti.Real.legendreEc k) +
      4 / 3 * (ellipticD k - π / 4) = π - eggArea 1 1 1 k := by
    rw [eggArea_of_mem_Ioo 1 1 1 hk]
    ring
  rw [hval] at hcomb
  refine hcomb.congr_fun fun m ↦ ?_
  rw [doubleFactorial_succ_div, Real.centralBinomHalf_succ (m + 1)]
  push_cast
  have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((m : ℝ) + 2) ≠ 0 := by positivity
  have h3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  have h4 : (2 * ((m : ℝ) + 1 + 1)) ≠ 0 := by positivity
  field_simp [h1, h2, h3, h4]
  ring

private lemma tendsto_eggArea_unit_nhdsLT_one :
    Tendsto (eggArea 1 1 1) (𝓝[<] 1) (𝓝 (eggArea 1 1 1 1)) := by
  rw [eggArea_one]
  norm_num
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hK_lim : Tendsto (fun k : ℝ ↦ (1 - k ^ 2) * TauCeti.Real.legendreK k) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun k : ℝ ↦ π / 2 * √(1 - k ^ 2)) ?_ ?_ ?_
    · have hc : Continuous fun k : ℝ ↦ π / 2 * √(1 - k ^ 2) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem] with k hk
      have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
      exact mul_nonneg (by linarith) (TauCeti.Real.legendreK_pos hk2).le
    · filter_upwards [hmem] with k hk
      have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
      have hpos : 0 < 1 - k ^ 2 := by linarith
      calc (1 - k ^ 2) * TauCeti.Real.legendreK k
          ≤ (1 - k ^ 2) * (π / 2 / √(1 - k ^ 2)) :=
            mul_le_mul_of_nonneg_left (TauCeti.Real.legendreK_le_pi_div_two_div_sqrt hk2) hpos.le
        _ = π / 2 * √(1 - k ^ 2) := by
            have hsq := Real.sq_sqrt hpos.le
            have hsr : √(1 - k ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
            field_simp [hsr]
            linarith
  have h1 : Tendsto (fun k : ℝ ↦ -((1 - k ^ 2) * TauCeti.Real.legendreK k) / k ^ 2)
      (𝓝[<] 1) (𝓝 0) := by
    have hd := hK_lim.neg.div
      (((continuous_pow 2).tendsto 1).mono_left nhdsWithin_le_nhds) (by norm_num)
    simpa only [Pi.div_def, neg_zero, zero_div] using hd
  have h2 : Tendsto (fun k : ℝ ↦ (1 + k ^ 2) / k ^ 2 * TauCeti.Real.legendreEc k)
      (𝓝[<] 1) (𝓝 2) := by
    have hc : ContinuousAt (fun k : ℝ ↦ (1 + k ^ 2) / k ^ 2 * TauCeti.Real.legendreEc k) 1 :=
      (((continuousAt_const.add (continuous_pow 2).continuousAt).div
        (continuous_pow 2).continuousAt (by norm_num)).mul
        TauCeti.Real.continuous_legendreEc.continuousAt)
    have ht : Tendsto (fun k : ℝ ↦ (1 + k ^ 2) / k ^ 2 * TauCeti.Real.legendreEc k) (𝓝[<] 1)
        (𝓝 ((1 + 1 ^ 2) / 1 ^ 2 * TauCeti.Real.legendreEc 1)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [TauCeti.Real.legendreEc_one] at ht
    norm_num at ht
    exact ht
  have hsum := (h1.add h2).const_mul (4 / 3 : ℝ)
  norm_num at hsum
  refine hsum.congr' ?_
  filter_upwards [hmem] with k hk
  have hk_Ioo : k ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hk.1], hk.2⟩
  have hk0 : k ≠ 0 := hk.1.ne'
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk0
  rw [eggArea_of_mem_Ioo 1 1 1 hk_Ioo, ellipticD_of_ne_zero hk0]
  field_simp [hk2]
  ring

private lemma hasSum_eggArea_unit_sub {k : ℝ} (hk : k ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun m : ℕ ↦
        π * (1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2))) *
          (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2 * k ^ (2 * (m + 1)))
      (π - eggArea 1 1 1 k) := by
  have hsum : Summable fun m : ℕ ↦
      π * (1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2))) *
        (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2 := by
    simpa only [mul_assoc] using summable_series_one_div_pi.mul_left π
  exact hasSum_even_Icc_of_Ioo (fun m ↦ by positivity) hsum (fun x ↦ by simp)
    (fun x hx ↦ hasSum_eggArea_unit_sub_Ioo hx)
    (tendsto_const_nhds.sub tendsto_eggArea_unit_nhdsLT_one) hk

/-- On the full closed interval `[-1, 1]` (including `k = 0` and `k = ±1`), the series
`∑_{m=0}^∞ a b q π (1 / ((2m + 1)(m + 2))) ((2m + 1)‼ / (2m + 2)‼)² k^{2(m + 1)}` converges to
`a * b * q * π - eggArea a b q k`. -/
theorem hasSum_eggArea_sub (a b q : ℝ) {k : ℝ} (hk : k ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun m : ℕ ↦
        a * b * q * π * (1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2))) *
          (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2 * k ^ (2 * (m + 1)))
      (a * b * q * π - eggArea a b q k) := by
  rw [eggArea_eq_mul_unit, show a * b * q * π - a * b * q * eggArea 1 1 1 k =
    a * b * q * (π - eggArea 1 1 1 k) by ring]
  exact ((hasSum_eggArea_unit_sub hk).mul_left (a * b * q)).congr_fun fun m ↦ by ring

/-- `tsum` expansion of `eggArea a b q k` on the closed interval `[-1, 1]`. -/
theorem eggArea_eq_sub_tsum (a b q : ℝ) {k : ℝ} (hk : k ∈ Icc (-1 : ℝ) 1) :
    eggArea a b q k = a * b * q * π - ∑' m : ℕ,
      a * b * q * π * (1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2))) *
        (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2 * k ^ (2 * (m + 1)) := by
  linarith [(hasSum_eggArea_sub a b q hk).tsum_eq]

/-- Even-degree Maclaurin coefficient sequence of `eggArea a b q`. -/
def eggAreaSeriesCoeff (a b q : ℝ) : ℕ → ℝ
  | 0 => a * b * q * π
  | m + 1 =>
    -(a * b * q * π * (1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2))) *
      (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2)

/-- Defining equation for `eggAreaSeriesCoeff`. -/
theorem eggAreaSeriesCoeff_def (a b q : ℝ) (i : ℕ) :
    eggAreaSeriesCoeff a b q i = match i with
      | 0 => a * b * q * π
      | m + 1 =>
        -(a * b * q * π * (1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2))) *
          (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2) := (rfl)

@[simp, grind =]
theorem eggAreaSeriesCoeff_zero (a b q : ℝ) : eggAreaSeriesCoeff a b q 0 = a * b * q * π := (rfl)

@[simp, grind =]
theorem eggAreaSeriesCoeff_succ (a b q : ℝ) (m : ℕ) :
    eggAreaSeriesCoeff a b q (m + 1) =
      -(a * b * q * π * (1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2))) *
        (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2) := (rfl)

/-- For positive geometric parameters `a, b, q > 0`, every higher even Maclaurin coefficient
`eggAreaSeriesCoeff a b q (m + 1)` is strictly negative. -/
theorem eggAreaSeriesCoeff_succ_neg {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (m : ℕ) : eggAreaSeriesCoeff a b q (m + 1) < 0 := by
  rw [eggAreaSeriesCoeff_succ, neg_lt_zero]
  positivity

/-- Even power-series expansion `eggArea a b q k = ∑_{i=0}^∞ eggAreaSeriesCoeff a b q i * k^{2i}`
on `[-1, 1]`. -/
theorem hasSum_eggArea_even (a b q : ℝ) {k : ℝ} (hk : k ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun i : ℕ ↦ eggAreaSeriesCoeff a b q i * k ^ (2 * i)) (eggArea a b q k) := by
  rw [← hasSum_nat_add_iff' (f := fun i : ℕ ↦ eggAreaSeriesCoeff a b q i * k ^ (2 * i)) 1]
  simp only [Finset.range_one, Finset.sum_singleton, eggAreaSeriesCoeff_zero, mul_zero, pow_zero,
    mul_one, eggAreaSeriesCoeff_succ]
  simpa only [neg_sub] using (hasSum_eggArea_sub a b q hk).neg.congr_fun fun m ↦ by ring

/-- `tsum` form of the even power-series expansion of `eggArea a b q` on `[-1, 1]`. -/
theorem eggArea_eq_tsum_even (a b q : ℝ) {k : ℝ} (hk : k ∈ Icc (-1 : ℝ) 1) :
    eggArea a b q k = ∑' i : ℕ, eggAreaSeriesCoeff a b q i * k ^ (2 * i) :=
  (hasSum_eggArea_even a b q hk).tsum_eq.symm

/-- The area function `eggArea a b q` is continuous on the closed interval `[-1, 1]`. -/
theorem continuousOn_eggArea (a b q : ℝ) : ContinuousOn (eggArea a b q) (Icc (-1) 1) := by
  have hsum : Summable fun m : ℕ ↦
      |a * b * q * π| *
        (1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2)) *
          (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2) :=
    summable_series_one_div_pi.mul_left |a * b * q * π|
  have hcont : ContinuousOn (fun k : ℝ ↦ ∑' m : ℕ,
      a * b * q * π * (1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2))) *
        (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2 * k ^ (2 * (m + 1))) (Icc (-1) 1) := by
    refine continuousOn_tsum (fun m ↦ by fun_prop) hsum fun m k hk ↦ ?_
    have hc0 : 0 ≤ 1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2)) *
        (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2 := by positivity
    rw [show a * b * q * π * (1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2))) *
        (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2 * k ^ (2 * (m + 1)) =
      (a * b * q * π) * (1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2)) *
        (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2) * k ^ (2 * (m + 1)) by ring,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hc0, abs_pow]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg k) (abs_le.mpr hk))
  exact (continuousOn_const.sub hcont).congr fun k hk ↦ eggArea_eq_sub_tsum a b q hk

/-- For positive geometric parameters `a, b, q > 0`, `eggArea a b q` is strictly decreasing on
`[0, 1]`. -/
theorem strictAntiOn_eggArea {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) :
    StrictAntiOn (eggArea a b q) (Icc 0 1) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  have hk₁' : k₁ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hk₁.1], hk₁.2⟩
  have hk₂' : k₂ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hk₂.1], hk₂.2⟩
  have hs₁ := hasSum_eggArea_sub a b q hk₁'
  have hs₂ := hasSum_eggArea_sub a b q hk₂'
  have hlt_sum : a * b * q * π - eggArea a b q k₁ < a * b * q * π - eggArea a b q k₂ := by
    refine hasSum_lt (i := 0) (fun m ↦ ?_) ?_ hs₁ hs₂
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk₁.1 hlt.le _) (by positivity)
    · refine mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hk₁.1 (by norm_num)) ?_
      positivity
  linarith

/-- At `k = 1`, `eggArea a b q 1` agrees with its series representation evaluated at `1`. -/
theorem eggArea_one_eq_series (a b q : ℝ) :
    eggArea a b q 1 = a * b * q * π - ∑' m : ℕ,
      a * b * q * π * (1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2))) *
        (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2 := by
  simpa using eggArea_eq_sub_tsum a b q (k := 1) (by norm_num)

/-- The infinite series `∑_{m=0}^∞ 1 / ((2m + 1)(m + 2)) * ((2m + 1)‼ / (2m + 2)‼)²` converges to
`1 - 8 / (3π)`. -/
theorem hasSum_series_one_eq_one_sub_eight_div_three_pi :
    HasSum (fun m : ℕ ↦
        1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2)) *
          (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2)
      (1 - 8 / (3 * π)) := by
  have h1 := (hasSum_eggArea_unit_sub (k := 1) (by norm_num)).div_const π
  rw [eggArea_one] at h1
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hval : (π - 8 / 3 * 1 * 1 * 1) / π = 1 - 8 / (3 * π) := by
    field_simp [hpi]
  rw [hval] at h1
  exact h1.congr_fun fun m ↦ by
    simp only [one_pow, mul_one]
    field_simp [hpi]

/-- Infinite-series representation of `1 / π` obtained by equating the parabolic boundary value
`A(1) = 8 / 3 * a * b * q` with the Maclaurin series of `A(k)` at `k = 1`. -/
theorem one_div_pi_eq_three_div_eight_mul :
    1 / π = 3 / 8 * (1 - ∑' m : ℕ,
      1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2)) *
        (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2) := by
  rw [hasSum_series_one_eq_one_sub_eight_div_three_pi.tsum_eq]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Shifted-index form of the `1 / π` series writing `i = m + 1 ≥ 1`. -/
theorem one_div_pi_eq_three_div_eight_mul_succ :
    1 / π = 3 / 8 * (1 - ∑' m : ℕ,
      1 / ((2 * ((m + 1 : ℕ) : ℝ) - 1) * (((m + 1 : ℕ) : ℝ) + 1)) *
        ((oddDoubleFactorial (m + 1) : ℝ) / ((2 * (m + 1))‼ : ℝ)) ^ 2) := by
  have htsum : (∑' m : ℕ,
      1 / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 2)) *
        (((2 * m + 1)‼ : ℝ) / ((2 * m + 2)‼ : ℝ)) ^ 2) =
    (∑' m : ℕ,
      1 / ((2 * ((m + 1 : ℕ) : ℝ) - 1) * (((m + 1 : ℕ) : ℝ) + 1)) *
        ((oddDoubleFactorial (m + 1) : ℝ) / ((2 * (m + 1))‼ : ℝ)) ^ 2) := by
    refine tsum_congr fun m ↦ ?_
    simp only [oddDoubleFactorial_succ, Nat.mul_add]
    push_cast
    ring_nf
  rw [one_div_pi_eq_three_div_eight_mul, htsum]

end

end Papers.arxiv_2403_04944.HugelschafferCurve
