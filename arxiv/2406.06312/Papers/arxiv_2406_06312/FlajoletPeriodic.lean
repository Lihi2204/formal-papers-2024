module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Papers.arxiv_2406_06312.MorrisCounter
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Periodic Fluctuations of Flajolet's Poissonized Morris Counter Series

Formalization of Flajolet's constant `flajoletMu`, the Poissonized expectation series
`flajoletPoisson`, and the 1-periodic Mellin–Fourier fluctuation function `flajoletOsc`
appearing in Flajolet's expectation asymptotics for the Morris approximate counter in
Tomer Berg, Or Ordentlich, and Ofer Shayevitz, *Memory Complexity of Estimating Entropy and Mutual
Information* (`EntropyPaper.tex`, `arXiv:2406.06312`).

Using dyadic integral substitutions, Sweeney's exponential-integral identity, integration by parts
against Euler's Gamma integral, Euler's reflection formula on the imaginary axis, and absolute
Fourier convergence on `AddCircle 1`, we prove periodicity (`flajoletOsc_periodic`), the uniform
amplitude bound `|flajoletOsc u| < 10 ^ (-5)` (`abs_flajoletOsc_lt`), and a global Lipschitz bound
(`abs_flajoletOsc_sub_le`).

## Main declarations

* `Papers.arxiv_2406_06312.flajoletMu`, `Papers.arxiv_2406_06312.flajoletMu_gt`,
  `Papers.arxiv_2406_06312.flajoletMu_lt`: Flajolet's constant `μ` and enclosure
  `-0.28 < flajoletMu < -0.25`.
* `Papers.arxiv_2406_06312.flajoletPoisson`,
  `Papers.arxiv_2406_06312.flajoletPoisson_two_mul`: Poissonized expectation series and exact
  functional equation `F(2x) = F(x) + 1` for `0 < x`.
* `Papers.arxiv_2406_06312.flajoletOsc`,
  `Papers.arxiv_2406_06312.flajoletOsc_periodic`,
  `Papers.arxiv_2406_06312.abs_flajoletOsc_lt`,
  `Papers.arxiv_2406_06312.abs_flajoletOsc_sub_le`: 1-periodic fluctuation `g(u)`, amplitude
  bound `10 ^ (-5)`, and Lipschitz increment bound `10 ^ (-4) * |u - v|`.

## Source correspondence

Source file: `EntropyPaper.tex` (`arXiv:2406.06312`):

* Section 2.2: `flajoletMu`, `flajoletPoisson`, `flajoletOsc`,
  `flajoletOsc_periodic`, `abs_flajoletOsc_lt`.

## Formalization Notes

None in this module (small-`m` boundary analysis for Theorem 4 (`thm:morris`) is proved in
`Papers/arxiv_2406_06312/FlajoletAsymptotics.lean`).
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ENNReal NNReal Topology

open Filter MeasureTheory Set

namespace Papers.arxiv_2406_06312

section FlajoletMu

/-- Flajolet's constant `μ = γ / ln 2 + 1 / 2 - ∑_{i=1}^∞ 1 / (2 ^ i - 1)` in the Morris counter
expectation asymptotics. -/
def flajoletMu : ℝ :=
  Real.eulerMascheroniConstant / Real.log 2 + 1 / 2 -
    ∑' i : ℕ, 1 / ((2 : ℝ) ^ (i + 1) - 1)

theorem flajoletMu_def :
    flajoletMu =
      Real.eulerMascheroniConstant / Real.log 2 + 1 / 2 -
        ∑' i : ℕ, 1 / ((2 : ℝ) ^ (i + 1) - 1) := by rfl

/-- Flajolet's constant expressed via `qProdInf / qProd r` using Euler's `q`-series identity. -/
theorem flajoletMu_eq_tsum_qProd :
    flajoletMu =
      Real.eulerMascheroniConstant / Real.log 2 + 1 / 2 -
        ∑' r : ℕ, (1 - qProdInf / qProd r) := by
  rw [flajoletMu_def, tsum_one_sub_qProdInf_div_qProd]

private lemma tsum_inv_two_pow_sub_one_bounds :
    (1590 / 1000 : ℝ) < ∑' i : ℕ, 1 / ((2 : ℝ) ^ (i + 1) - 1) ∧
      (∑' i : ℕ, 1 / ((2 : ℝ) ^ (i + 1) - 1)) < 1607 / 1000 := by
  let f : ℕ → ℝ := fun i ↦ 1 / ((2 : ℝ) ^ (i + 1) - 1)
  have hf_nonneg (i : ℕ) : 0 ≤ f i := by
    refine div_nonneg zero_le_one ?_
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos i)
    linarith
  have hsum6 : ∑ i ∈ Finset.range 6, f i = 15536 / 9765 := by
    norm_num [Finset.sum_range_succ, f]
  constructor
  · have hle : ∑ i ∈ Finset.range 6, f i ≤ ∑' i : ℕ, f i :=
      summable_inv_two_pow_sub_one.sum_le_tsum (Finset.range 6) (fun i _ ↦ hf_nonneg i)
    rw [hsum6] at hle
    exact lt_of_lt_of_le (by norm_num) hle
  · have hsplit : Summable fun j : ℕ ↦ f (j + 6) :=
      (summable_nat_add_iff 6).mpr summable_inv_two_pow_sub_one
    have heq : (∑ i ∈ Finset.range 6, f i) + (∑' j : ℕ, f (j + 6)) = ∑' i : ℕ, f i :=
      summable_inv_two_pow_sub_one.sum_add_tsum_nat_add 6
    have hterm (j : ℕ) : f (j + 6) ≤ (1 / 127 : ℝ) * (1 / 2 : ℝ) ^ j := by
      dsimp [f]
      have hpow : (2 : ℝ) ^ (j + 6 + 1) = 128 * (2 : ℝ) ^ j := by ring
      have hge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hden : (2 : ℝ) ^ j * 127 ≤ (2 : ℝ) ^ (j + 6 + 1) - 1 := by linarith
      rw [one_div_pow, div_mul_div_comm, one_mul, mul_comm (127 : ℝ)]
      exact one_div_le_one_div_of_le (by positivity) hden
    have htail : ∑' j : ℕ, f (j + 6) ≤ (1 / 127 : ℝ) * 2 := by
      have h1 := hsplit.tsum_le_tsum hterm
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
          (1 / 127))
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h1
      linarith
    rw [hsum6] at heq
    change (∑' i : ℕ, f i) < 1607 / 1000
    linarith

/-- Strict lower bound `-0.28 < flajoletMu` (hence `-0.35 < flajoletMu`). -/
theorem flajoletMu_gt : (-28 / 100 : ℝ) < flajoletMu := by
  rw [flajoletMu_def]
  have hγ := Real.eulerMascheroniConstant_gt_d6
  have hln := Real.log_two_lt_d9
  have hln_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv : (577215 / 1000000 : ℝ) / 0.6931471808 <
      Real.eulerMascheroniConstant / Real.log 2 := by
    calc (577215 / 1000000 : ℝ) / 0.6931471808
        < Real.eulerMascheroniConstant / 0.6931471808 := by gcongr
      _ < Real.eulerMascheroniConstant / Real.log 2 := by
          exact div_lt_div_of_pos_left (by linarith) hln_pos hln
  linarith [tsum_inv_two_pow_sub_one_bounds.2]

/-- Strict upper bound `flajoletMu < -0.25` (in fact `flajoletMu < -0.257`). -/
theorem flajoletMu_lt : flajoletMu < (-25 / 100 : ℝ) := by
  rw [flajoletMu_def]
  have hγ := Real.eulerMascheroniConstant_lt_d6
  have hln := Real.log_two_gt_d9
  have hdiv : Real.eulerMascheroniConstant / Real.log 2 <
      (577216 / 1000000 : ℝ) / 0.6931471803 := by
    calc Real.eulerMascheroniConstant / Real.log 2
        < (577216 / 1000000 : ℝ) / Real.log 2 := by
          exact div_lt_div_of_pos_right hγ (Real.log_pos one_lt_two)
      _ < (577216 / 1000000 : ℝ) / 0.6931471803 := by
          exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hln
  linarith [tsum_inv_two_pow_sub_one_bounds.1]

end FlajoletMu

section FlajoletPoisson

/-- Flajolet's Poissonized Morris counter expectation series
`F(x) = ∑_{r=0}^∞ (1 - exp (-x * 2^{-r})) - ∑_{k=0}^∞ exp (-x * 2^{k+1})`. -/
def flajoletPoisson (x : ℝ) : ℝ :=
  (∑' r : ℕ, (1 - Real.exp (-x * (2 : ℝ) ^ (-(r : ℤ))))) -
    ∑' k : ℕ, Real.exp (-x * (2 : ℝ) ^ (k + 1 : ℤ))

theorem flajoletPoisson_def (x : ℝ) :
    flajoletPoisson x =
      (∑' r : ℕ, (1 - Real.exp (-x * (2 : ℝ) ^ (-(r : ℤ))))) -
        ∑' k : ℕ, Real.exp (-x * (2 : ℝ) ^ (k + 1 : ℤ)) := by rfl

theorem summable_flajoletPoisson_head (x : ℝ) :
    Summable fun r : ℕ ↦ 1 - Real.exp (-x * (2 : ℝ) ^ (-(r : ℤ))) := by
  refine Summable.of_norm_bounded
      (g := fun r : ℕ ↦ |x| * Real.exp |x| * (1 / 2 : ℝ) ^ r) ?_ fun r ↦ ?_
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  · set t : ℝ := -x * (2 : ℝ) ^ (-(r : ℤ))
    have ht_abs : |t| ≤ |x| * (1 / 2 : ℝ) ^ r := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (-(r : ℤ))),
        zpow_neg, zpow_natCast, one_div_pow, inv_eq_one_div]
    have ht_le_x : |t| ≤ |x| := by
      refine ht_abs.trans (mul_le_of_le_one_right (abs_nonneg x) ?_)
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have hexp_bound : |1 - Real.exp t| ≤ |t| * Real.exp |x| := by
      rcases le_or_gt 0 t with ht0 | ht0
      · have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht0
        have h2 : Real.exp t - 1 ≤ t * Real.exp t := by
          have := Real.add_one_le_exp (-t)
          have hmul := mul_le_mul_of_nonneg_right this (Real.exp_pos t).le
          rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
          linarith
        rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ht0)
        exact (le_abs_self t).trans ht_le_x
      · have h1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht0.le
        have h2 : 1 - Real.exp t ≤ -t := by linarith [Real.add_one_le_exp t]
        rw [abs_of_nonneg (by linarith), abs_of_neg ht0]
        exact h2.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_exp (abs_nonneg x)))
    rw [Real.norm_eq_abs]
    calc |1 - Real.exp t| ≤ |t| * Real.exp |x| := hexp_bound
      _ ≤ (|x| * (1 / 2 : ℝ) ^ r) * Real.exp |x| := by gcongr
      _ = |x| * Real.exp |x| * (1 / 2 : ℝ) ^ r := by ring

theorem summable_flajoletPoisson_tail {x : ℝ} (hx : 0 < x) :
    Summable fun k : ℕ ↦ Real.exp (-x * (2 : ℝ) ^ (k + 1 : ℤ)) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ (Real.exp (-x)) ^ (k + 1)) ?_ fun k ↦ ?_
  · have hlt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).comp_injective Nat.succ_injective
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hk : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1 : ℤ) := by
      rw [show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by omega, zpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
    nlinarith

/-- Exact functional equation `flajoletPoisson (2 * x) = flajoletPoisson x + 1` for `0 < x`. -/
theorem flajoletPoisson_two_mul {x : ℝ} (hx : 0 < x) :
    flajoletPoisson (2 * x) = flajoletPoisson x + 1 := by
  rw [flajoletPoisson_def, flajoletPoisson_def]
  have hs_head2 := summable_flajoletPoisson_head (2 * x)
  have hs_tail := summable_flajoletPoisson_tail hx
  have hhead_split :
      (∑' r : ℕ, (1 - Real.exp (-(2 * x) * (2 : ℝ) ^ (-(r : ℤ))))) =
        (1 - Real.exp (-2 * x)) + ∑' r : ℕ, (1 - Real.exp (-x * (2 : ℝ) ^ (-(r : ℤ)))) := by
    rw [hs_head2.tsum_eq_zero_add]
    congr 1
    · simp
    · refine tsum_congr fun r ↦ ?_
      congr 2
      have hpow : (2 : ℝ) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(r : ℤ)) := by
        rw [show (2 : ℝ) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) =
          (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) by simp,
          ← zpow_add₀ (by norm_num)]
        congr 1; omega
      calc -(2 * x) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))
          = -x * ((2 : ℝ) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) := by ring
        _ = -x * (2 : ℝ) ^ (-(r : ℤ)) := by rw [hpow]
  have htail_split :
      (∑' k : ℕ, Real.exp (-x * (2 : ℝ) ^ (k + 1 : ℤ))) =
        Real.exp (-2 * x) + ∑' k : ℕ, Real.exp (-(2 * x) * (2 : ℝ) ^ (k + 1 : ℤ)) := by
    rw [hs_tail.tsum_eq_zero_add]
    congr 1
    · congr 1; simp; ring
    · refine tsum_congr fun k ↦ ?_
      congr 1
      have hpow : (2 : ℝ) ^ (((k + 1 : ℕ) : ℤ) + 1) = (2 : ℝ) * (2 : ℝ) ^ (k + 1 : ℤ) := by
        rw [show ((k + 1 : ℕ) : ℤ) + 1 = 1 + (k + 1 : ℤ) by omega, zpow_add₀ (by norm_num),
          zpow_one]
      rw [hpow]; ring
  linarith

/-- Periodic fluctuation `g(u) = F(2^u) - u - (γ / ln 2 + 1 / 2)` from Flajolet's analysis of the
Morris counter. -/
def flajoletOsc (u : ℝ) : ℝ :=
  flajoletPoisson ((2 : ℝ) ^ u) - u - (Real.eulerMascheroniConstant / Real.log 2 + 1 / 2)

theorem flajoletOsc_def (u : ℝ) :
    flajoletOsc u =
      flajoletPoisson ((2 : ℝ) ^ u) - u -
        (Real.eulerMascheroniConstant / Real.log 2 + 1 / 2) := by rfl

/-- `flajoletOsc` has period `1`. -/
theorem flajoletOsc_periodic : Function.Periodic flajoletOsc 1 := by
  intro u
  rw [flajoletOsc_def, flajoletOsc_def, Real.rpow_add two_pos, Real.rpow_one,
    mul_comm ((2 : ℝ) ^ u) 2, flajoletPoisson_two_mul (Real.rpow_pos_of_pos two_pos u)]
  ring

end FlajoletPoisson

section FlajoletFourier

private lemma continuous_flajoletOsc : Continuous flajoletOsc := by
  suffices hIcc : ContinuousOn flajoletOsc (Icc 0 1) by
    have hlift : Continuous (AddCircle.liftIco (1 : ℝ) 0 flajoletOsc) :=
      AddCircle.liftIco_zero_continuous (by simpa using (flajoletOsc_periodic 0).symm) hIcc
    have heq : flajoletOsc =
        fun u : ℝ ↦ AddCircle.liftIco (1 : ℝ) 0 flajoletOsc (u : AddCircle (1 : ℝ)) := by
      ext u
      let k : ℤ := ⌊u⌋
      have hk : u - (k : ℝ) ∈ Ico (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le u), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one u)⟩
      have hper : flajoletOsc (u - k) = flajoletOsc u := by
        simpa [sub_eq_add_neg] using flajoletOsc_periodic.int_mul (-k) u
      have hcoe : ((u - (k : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (u : AddCircle (1 : ℝ)) := by
        rw [sub_eq_add_neg, QuotientAddGroup.eq]
        simp [AddSubgroup.mem_zmultiples_iff]
      rw [← hper, ← hcoe, AddCircle.liftIco_zero_coe_apply hk]
    rw [heq]
    exact hlift.comp continuous_quotient_mk'
  unfold flajoletOsc flajoletPoisson
  refine ((ContinuousOn.sub ?_ ?_).sub continuousOn_id).sub continuousOn_const
  · refine continuousOn_tsum (u := fun r : ℕ ↦ 2 * (1 / 2 : ℝ) ^ r)
      (fun r ↦ by fun_prop)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2) fun r u hu ↦ ?_
    have h2u_pos : 0 < (2 : ℝ) ^ u := Real.rpow_pos_of_pos two_pos u
    have h2u_le : (2 : ℝ) ^ u ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hu.2
    set a : ℝ := (2 : ℝ) ^ u * (2 : ℝ) ^ (-(r : ℤ))
    have ha_eq : -(2 : ℝ) ^ u * (2 : ℝ) ^ (-(r : ℤ)) = -a := by dsimp [a]; ring
    rw [ha_eq]
    have ha_pos : 0 < a := by positivity
    have h1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 - Real.exp (-a) ≤ a := by linarith [Real.add_one_le_exp (-a)]
    rw [Real.norm_of_nonneg (by linarith)]
    calc 1 - Real.exp (-a) ≤ a := h2
      _ = (2 : ℝ) ^ u * (1 / 2 : ℝ) ^ r := by
          dsimp [a]; rw [zpow_neg, zpow_natCast, one_div_pow, inv_eq_one_div]
      _ ≤ 2 * (1 / 2 : ℝ) ^ r := by gcongr
  · refine continuousOn_tsum (u := fun k : ℕ ↦ (Real.exp (-1)) ^ (k + 1))
      (fun k ↦ by fun_prop)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))).comp_injective Nat.succ_injective)
      fun k u hu ↦ ?_
    have h2u_ge : (1 : ℝ) ≤ (2 : ℝ) ^ u :=
      Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hu.1
    have hk : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1 : ℤ) := by
      rw [show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by omega, zpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr
      (by nlinarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1 : ℤ))])

/-- Change-of-variables helper `t = 2 ^ (u + m)` on `(0, 1]`. -/
private lemma integral_Ioc_rpow_two_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℤ) (g : ℝ → E) :
    ∫ u in Ioc (0 : ℝ) 1, g ((2 : ℝ) ^ (u + (m : ℝ))) =
      (Real.log 2)⁻¹ • ∫ t in Ioc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), t⁻¹ • g t := by
  let f : ℝ → ℝ := fun u ↦ (2 : ℝ) ^ (u + (m : ℝ))
  let f' : ℝ → ℝ := fun u ↦ Real.log 2 * f u
  have hf_deriv : ∀ u ∈ Ioc (0 : ℝ) 1, HasDerivWithinAt f (f' u) (Ioc 0 1) u := fun u _ ↦ by
    have hd : HasDerivAt f (f' u) u := by
      simpa [f, f', mul_comm] using
        ((hasDerivAt_id u).add_const (m : ℝ)).const_rpow two_pos
    exact hd.hasDerivWithinAt
  have hf_inj : InjOn f (Ioc 0 1) := fun u₁ _ u₂ _ h ↦ by
    have h1 := congrArg Real.log h
    simp only [f, Real.log_rpow two_pos] at h1
    have hln : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    exact add_right_cancel (mul_right_cancel₀ hln h1)
  have himg : f '' Ioc 0 1 = Ioc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)) := by
    ext t
    simp only [mem_image, mem_Ioc, f]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      constructor
      · rw [← Real.rpow_intCast]
        exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      · rw [← Real.rpow_intCast, Int.cast_add, Int.cast_one]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    · rintro ⟨ht0, ht1⟩
      have ht_pos : 0 < t := lt_trans (by positivity) ht0
      refine ⟨Real.logb 2 t - m, ⟨?_, ?_⟩, ?_⟩
      · rw [sub_pos, Real.lt_logb_iff_rpow_lt one_lt_two ht_pos, Real.rpow_intCast]
        exact ht0
      · rw [sub_le_iff_le_add, Real.logb_le_iff_le_rpow one_lt_two ht_pos,
          ← Int.cast_one, ← Int.cast_add, Real.rpow_intCast, add_comm 1 m]
        exact ht1
      · rw [sub_add_cancel, Real.rpow_logb two_pos (by norm_num) ht_pos]
  have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hf_deriv hf_inj
    (fun t ↦ t⁻¹ • g t)
  rw [himg] at hjac
  rw [hjac, ← integral_smul]
  have hln_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  have hfu_pos : 0 < f u := by dsimp [f]; positivity
  have hf'_pos : 0 < f' u := mul_pos hln_pos hfu_pos
  rw [abs_of_pos hf'_pos, smul_smul, smul_smul]
  have hcancel : (Real.log 2)⁻¹ * f' u * (f u)⁻¹ = 1 := by
    dsimp [f']
    field_simp [hln_pos.ne', hfu_pos.ne']
  rw [hcancel, one_smul]

/-- Dyadic union `(0, 2] = ⋃_{r : ℕ} (2^{-r}, 2^{1 - r}]`. -/
private lemma biUnion_dyadic_Ioc_head :
    (⋃ r : ℕ, Ioc ((2 : ℝ) ^ (-(r : ℤ))) ((2 : ℝ) ^ (-(r : ℤ) + 1))) = Ioc 0 2 := by
  ext t
  simp only [mem_iUnion, mem_Ioc]
  constructor
  · rintro ⟨r, h1, h2⟩
    refine ⟨lt_trans (by positivity) h1, h2.trans ?_⟩
    have : -(r : ℤ) + 1 ≤ (1 : ℤ) := by omega
    exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this).trans_eq (zpow_one 2)
  · rintro ⟨ht0, ht2⟩
    let r : ℕ := ⌊1 - Real.logb 2 t⌋₊
    refine ⟨r, ?_, ?_⟩
    · have hlt : 1 - Real.logb 2 t < (r : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [← Real.rpow_intCast, ← Real.lt_logb_iff_rpow_lt one_lt_two ht0]
      push_cast; linarith
    · have hsub_nn : 0 ≤ 1 - Real.logb 2 t :=
        sub_nonneg.mpr ((Real.logb_le_iff_le_rpow one_lt_two ht0).mpr (by simpa using ht2))
      have hle : (r : ℝ) ≤ 1 - Real.logb 2 t := Nat.floor_le hsub_nn
      rw [← Real.rpow_intCast, ← Real.logb_le_iff_le_rpow one_lt_two ht0]
      push_cast; linarith

/-- Dyadic union `(2, ∞) = ⋃_{k : ℕ} (2^{k + 1}, 2^{k + 2}]`. -/
private lemma biUnion_dyadic_Ioc_tail :
    (⋃ k : ℕ, Ioc ((2 : ℝ) ^ (k + 1 : ℤ)) ((2 : ℝ) ^ ((k + 1 : ℤ) + 1))) = Ioi 2 := by
  ext t
  simp only [mem_iUnion, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨k, h1, -⟩
    have : (1 : ℤ) ≤ (k + 1 : ℤ) := by omega
    exact lt_of_le_of_lt ((zpow_one (2 : ℝ)).symm.trans_le
      (zpow_le_zpow_right₀ (by norm_num) this)) h1
  · intro ht2
    have ht0 : 0 < t := lt_trans two_pos ht2
    have hlog1 : 1 < Real.logb 2 t :=
      (Real.lt_logb_iff_rpow_lt one_lt_two ht0).mpr (by simpa using ht2)
    let k : ℕ := ⌈Real.logb 2 t - 2⌉₊
    refine ⟨k, ?_, ?_⟩
    · rw [← Real.rpow_intCast, ← Real.lt_logb_iff_rpow_lt one_lt_two ht0]
      rcases le_or_gt (Real.logb 2 t - 2) 0 with hle0 | hgt0
      · have hk0 : k = 0 := Nat.ceil_eq_zero.mpr hle0
        simp [hk0, hlog1]
      · have hlt : (k : ℝ) < Real.logb 2 t - 2 + 1 := Nat.ceil_lt_add_one hgt0.le
        push_cast; linarith
    · have hle : Real.logb 2 t - 2 ≤ (k : ℝ) := Nat.le_ceil _
      rw [← Real.rpow_intCast, ← Real.logb_le_iff_le_rpow one_lt_two ht0]
      push_cast; linarith

private lemma pairwise_disjoint_dyadic_head :
    Pairwise (Function.onFun Disjoint fun r : ℕ ↦
      Ioc ((2 : ℝ) ^ (-(r : ℤ))) ((2 : ℝ) ^ (-(r : ℤ) + 1))) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_iff]
  rintro t ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : -(j : ℤ) + 1 ≤ -(i : ℤ) := by omega
    have hp := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    linarith
  · have hle : -(i : ℤ) + 1 ≤ -(j : ℤ) := by omega
    have hp := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    linarith

private lemma pairwise_disjoint_dyadic_tail :
    Pairwise (Function.onFun Disjoint fun k : ℕ ↦
      Ioc ((2 : ℝ) ^ (k + 1 : ℤ)) ((2 : ℝ) ^ ((k + 1 : ℤ) + 1))) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_iff]
  rintro t ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : (i + 1 : ℤ) + 1 ≤ (j + 1 : ℤ) := by omega
    have hp := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    linarith
  · have hle : (j + 1 : ℤ) + 1 ≤ (i + 1 : ℤ) := by omega
    have hp := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    linarith

private lemma tendsto_intervalIntegral_left_nhdsGT_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {b : ℝ} (hb : 0 < b)
    (hint : IntervalIntegrable f volume 0 b) :
    Tendsto (fun δ : ℝ ↦ ∫ t in δ..b, f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..b, f t)) := by
  have hIcc : IntegrableOn f (uIcc 0 b) volume := by
    rw [uIcc_of_le hb.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp hint).congr_set_ae
      Ioc_ae_eq_Icc.symm
  have hcont := intervalIntegral.continuousOn_primitive_interval_left hIcc
  have hsub : Ioo 0 b ⊆ uIcc 0 b := by rw [uIcc_of_le hb.le]; exact Ioo_subset_Icc_self
  have h1 := (hcont 0 left_mem_uIcc).mono_left (nhdsWithin_mono 0 hsub)
  exact h1.mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hb))

private lemma integrableOn_one_sub_exp_neg_div_Ioc_two :
    IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) (Ioc 0 2) := by
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hle1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  have hge : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  rw [Real.norm_of_nonneg (div_nonneg (by linarith) ht.1.le), div_le_one ht.1]
  linarith

private lemma abs_one_sub_exp_neg_dyadic_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (r : ℕ) :
    |1 - Real.exp (-(2 : ℝ) ^ u * (2 : ℝ) ^ (-(r : ℤ)))| ≤ 2 * (1 / 2 : ℝ) ^ r := by
  set t : ℝ := (2 : ℝ) ^ u * (2 : ℝ) ^ (-(r : ℤ))
  have ht_eq : -(2 : ℝ) ^ u * (2 : ℝ) ^ (-(r : ℤ)) = -t := by dsimp [t]; ring
  rw [ht_eq]
  have ht_pos : 0 < t := by positivity
  have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have h2u : (2 : ℝ) ^ u ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hu.2
  rw [abs_of_nonneg (by linarith)]
  calc 1 - Real.exp (-t) ≤ t := h2
    _ = (2 : ℝ) ^ u * (1 / 2 : ℝ) ^ r := by
        dsimp [t]; rw [zpow_neg, zpow_natCast, one_div_pow, inv_eq_one_div]
    _ ≤ 2 * (1 / 2 : ℝ) ^ r := by gcongr

private lemma abs_exp_neg_dyadic_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    |Real.exp (-(2 : ℝ) ^ u * (2 : ℝ) ^ (k + 1 : ℤ))| ≤ (Real.exp (-1)) ^ (k + 1) := by
  have h2u : (1 : ℝ) ≤ (2 : ℝ) ^ u := Real.one_le_rpow (by norm_num) hu.1
  have hk : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1 : ℤ) := by
    rw [show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by omega, zpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
  rw [abs_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr
    (by nlinarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1 : ℤ))])

private lemma integral_flajoletPoisson_rpow_Ioc_zero_one :
    ∫ u in Ioc (0 : ℝ) 1, flajoletPoisson ((2 : ℝ) ^ u) =
      Real.eulerMascheroniConstant / Real.log 2 + 1 := by
  let a : ℕ → ℝ → ℝ := fun r u ↦ 1 - Real.exp (-(2 : ℝ) ^ u * (2 : ℝ) ^ (-(r : ℤ)))
  let b : ℕ → ℝ → ℝ := fun k u ↦ Real.exp (-(2 : ℝ) ^ u * (2 : ℝ) ^ (k + 1 : ℤ))
  have ha_int (r : ℕ) : IntegrableOn (a r) (Ioc 0 1) :=
    (Continuous.continuousOn (by dsimp [a]; fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hb_int (k : ℕ) : IntegrableOn (b k) (Ioc 0 1) :=
    (Continuous.continuousOn (by dsimp [b]; fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ha_sum_norm : Summable fun r : ℕ ↦ ∫ u in Ioc (0 : ℝ) 1, ‖a r u‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun r ↦ ?_) ((summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 2)
    have hle : ∀ᵐ u ∂volume.restrict (Ioc 0 1), ‖a r u‖ ≤ 2 * (1 / 2 : ℝ) ^ r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact abs_one_sub_exp_neg_dyadic_le ⟨hu.1.le, hu.2⟩ r
    calc ∫ u in Ioc (0 : ℝ) 1, ‖a r u‖
        ≤ ∫ _ in Ioc (0 : ℝ) 1, (2 * (1 / 2 : ℝ) ^ r) :=
          integral_mono_ae (ha_int r).norm (integrableOn_const measure_Ioc_lt_top.ne) hle
      _ = 2 * (1 / 2 : ℝ) ^ r := by simp
  have hb_sum_norm : Summable fun k : ℕ ↦ ∫ u in Ioc (0 : ℝ) 1, ‖b k u‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))).comp_injective Nat.succ_injective)
    have hle : ∀ᵐ u ∂volume.restrict (Ioc 0 1), ‖b k u‖ ≤ (Real.exp (-1)) ^ (k + 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact abs_exp_neg_dyadic_le ⟨hu.1.le, hu.2⟩ k
    calc ∫ u in Ioc (0 : ℝ) 1, ‖b k u‖
        ≤ ∫ _ in Ioc (0 : ℝ) 1, (Real.exp (-1)) ^ (k + 1) :=
          integral_mono_ae (hb_int k).norm (integrableOn_const measure_Ioc_lt_top.ne) hle
      _ = (Real.exp (-1)) ^ (k + 1) := by simp
  have ha_tsum_int : IntegrableOn (fun u ↦ ∑' r : ℕ, a r u) (Ioc 0 1) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_tsum (u := fun r : ℕ ↦ 2 * (1 / 2 : ℝ) ^ r)
      (fun r ↦ by dsimp [a]; fun_prop)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)
      fun r u hu ↦ abs_one_sub_exp_neg_dyadic_le hu r
  have hb_tsum_int : IntegrableOn (fun u ↦ ∑' k : ℕ, b k u) (Ioc 0 1) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_tsum (u := fun k : ℕ ↦ (Real.exp (-1)) ^ (k + 1))
      (fun k ↦ by dsimp [b]; fun_prop)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))).comp_injective Nat.succ_injective)
      fun k u hu ↦ abs_exp_neg_dyadic_le hu k
  have hsplit_int : ∫ u in Ioc (0 : ℝ) 1, flajoletPoisson ((2 : ℝ) ^ u) =
      (∑' r : ℕ, ∫ u in Ioc (0 : ℝ) 1, a r u) -
        ∑' k : ℕ, ∫ u in Ioc (0 : ℝ) 1, b k u := by
    unfold flajoletPoisson
    rw [integral_sub ha_tsum_int hb_tsum_int,
      ← integral_tsum_of_summable_integral_norm ha_int ha_sum_norm,
      ← integral_tsum_of_summable_integral_norm hb_int hb_sum_norm]
  rw [hsplit_int]
  have ha_eval (r : ℕ) : ∫ u in Ioc (0 : ℝ) 1, a r u =
      (Real.log 2)⁻¹ * ∫ t in Ioc ((2 : ℝ) ^ (-(r : ℤ))) ((2 : ℝ) ^ (-(r : ℤ) + 1)),
        (1 - Real.exp (-t)) / t := by
    have heq : a r = fun u ↦ 1 - Real.exp (-((2 : ℝ) ^ (u + ((-(r : ℤ) : ℤ) : ℝ)))) := by
      ext u; dsimp [a]
      rw [Real.rpow_add two_pos, Real.rpow_intCast]; ring_nf
    rw [heq, integral_Ioc_rpow_two_shift (-(r : ℤ)) (fun t ↦ 1 - Real.exp (-t)), smul_eq_mul]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by simp [div_eq_inv_mul]
  have hb_eval (k : ℕ) : ∫ u in Ioc (0 : ℝ) 1, b k u =
      (Real.log 2)⁻¹ * ∫ t in Ioc ((2 : ℝ) ^ (k + 1 : ℤ)) ((2 : ℝ) ^ ((k + 1 : ℤ) + 1)),
        Real.exp (-t) / t := by
    have heq : b k = fun u ↦ Real.exp (-((2 : ℝ) ^ (u + (((k + 1 : ℤ) : ℤ) : ℝ)))) := by
      ext u; dsimp [b]
      rw [Real.rpow_add two_pos, Real.rpow_intCast]; ring_nf
    rw [heq, integral_Ioc_rpow_two_shift (k + 1 : ℤ) (fun t ↦ Real.exp (-t)), smul_eq_mul]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by simp [div_eq_inv_mul]
  simp_rw [ha_eval, hb_eval, tsum_mul_left]
  have hhead_union :
      (∑' r : ℕ, ∫ t in Ioc ((2 : ℝ) ^ (-(r : ℤ))) ((2 : ℝ) ^ (-(r : ℤ) + 1)),
        (1 - Real.exp (-t)) / t) =
      ∫ t in Ioc (0 : ℝ) 2, (1 - Real.exp (-t)) / t := by
    rw [← biUnion_dyadic_Ioc_head,
      integral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_dyadic_head
        (by rw [biUnion_dyadic_Ioc_head]; exact integrableOn_one_sub_exp_neg_div_Ioc_two)]
  have htail_union :
      (∑' k : ℕ, ∫ t in Ioc ((2 : ℝ) ^ (k + 1 : ℤ)) ((2 : ℝ) ^ ((k + 1 : ℤ) + 1)),
        Real.exp (-t) / t) =
      ∫ t in Ioi (2 : ℝ), Real.exp (-t) / t := by
    rw [← biUnion_dyadic_Ioc_tail,
      integral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_dyadic_tail
        (by rw [biUnion_dyadic_Ioc_tail]; exact Real.integrableOn_exp_neg_div_Ioi two_pos)]
  rw [hhead_union, htail_union]
  have hint_02 : IntervalIntegrable (fun t : ℝ ↦ (Real.exp (-t) - 1) / t) volume 0 2 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le two_pos.le]
    exact integrableOn_one_sub_exp_neg_div_Ioc_two.neg.congr_fun
      (fun _ _ ↦ by dsimp; ring) measurableSet_Ioc
  have hlim1 := tendsto_intervalIntegral_left_nhdsGT_zero two_pos hint_02
  have hlim2 : Tendsto (fun δ : ℝ ↦ ∫ t in δ..2, (Real.exp (-t) - 1) / t) (𝓝[>] 0)
      (𝓝 (Real.expIntegralSeries (-2))) := by
    have hcont : Tendsto (fun δ : ℝ ↦ Real.expIntegralSeries (-2) - Real.expIntegralSeries (-δ))
        (𝓝[>] 0) (𝓝 (Real.expIntegralSeries (-2) - Real.expIntegralSeries (-0))) :=
      (tendsto_const_nhds.sub
        (((Real.differentiable_expIntegralSeries.continuous.comp
          continuous_neg).continuousAt.tendsto).congr fun _ ↦ rfl)).mono_left nhdsWithin_le_nhds
    rw [neg_zero, Real.expIntegralSeries_zero, sub_zero] at hcont
    refine hcont.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT two_pos] with δ hδ
    have hderiv : ∀ t ∈ uIcc δ 2,
        HasDerivAt (fun u : ℝ ↦ Real.expIntegralSeries (-u)) ((Real.exp (-t) - 1) / t) t := by
      intro t ht
      rw [uIcc_of_le hδ.2.le] at ht
      have ht0 : t ≠ 0 := (hδ.1.trans_le ht.1).ne'
      have hd := (Real.differentiable_expIntegralSeries (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
      refine hd.congr_deriv ?_
      have hm := Real.mul_deriv_expIntegralSeries (-t)
      have hne : -t ≠ 0 := neg_ne_zero.mpr ht0
      have hdeq : deriv Real.expIntegralSeries (-t) = (Real.exp (-t) - 1) / (-t) :=
        eq_div_of_mul_eq hne (by linarith)
      rw [hdeq]; field_simp [ht0]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hint_02.mono_set (by
        rw [uIcc_of_le hδ.2.le, uIcc_of_le two_pos.le]; exact Icc_subset_Icc_left hδ.1.le))).symm
  have heval_02 : ∫ t in Ioc (0 : ℝ) 2, (1 - Real.exp (-t)) / t =
      -Real.expIntegralSeries (-2) := by
    have heq := tendsto_nhds_unique hlim1 hlim2
    rw [intervalIntegral.integral_of_le two_pos.le] at heq
    have hneg : ∫ t in Ioc (0 : ℝ) 2, (1 - Real.exp (-t)) / t =
        -∫ t in Ioc (0 : ℝ) 2, (Real.exp (-t) - 1) / t := by
      rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    linarith
  have heval_tail : ∫ t in Ioi (2 : ℝ), Real.exp (-t) / t =
      -Real.eulerMascheroniConstant - Real.log 2 - Real.expIntegralSeries (-2) := by
    rw [← Real.expIntegralE1_apply, Real.expIntegralE1_eq_series two_pos]
  rw [heval_02, heval_tail]
  have hln : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hln]; ring

/-- Mean zero: `∫ u in 0..1, flajoletOsc u = 0`. -/
private lemma integral_flajoletOsc_zero_one :
    ∫ u in (0 : ℝ)..1, flajoletOsc u = 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  unfold flajoletOsc
  have h1 : IntegrableOn (fun u : ℝ ↦ flajoletPoisson ((2 : ℝ) ^ u)) (Ioc 0 1) volume := by
    have hcont : ContinuousOn (fun u : ℝ ↦ flajoletPoisson ((2 : ℝ) ^ u)) (Icc 0 1) := by
      have hc := continuous_flajoletOsc.continuousOn (s := Icc 0 1)
      have heq : (fun u : ℝ ↦ flajoletPoisson ((2 : ℝ) ^ u)) =
          fun u : ℝ ↦ flajoletOsc u + u +
            (Real.eulerMascheroniConstant / Real.log 2 + 1 / 2) := by
        ext u; rw [flajoletOsc_def]; ring
      rw [heq]
      exact (hc.add continuousOn_id).add continuousOn_const
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun u : ℝ ↦ u) (Ioc 0 1) volume :=
    continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h3 : IntegrableOn (fun _ : ℝ ↦ Real.eulerMascheroniConstant / Real.log 2 + 1 / 2)
      (Ioc 0 1) volume := integrableOn_const measure_Ioc_lt_top.ne
  have h12 : IntegrableOn (fun u : ℝ ↦ flajoletPoisson ((2 : ℝ) ^ u) - u) (Ioc 0 1) volume :=
    h1.sub h2
  rw [integral_sub h12 h3, integral_sub h1 h2, integral_flajoletPoisson_rpow_Ioc_zero_one]
  have hu : ∫ u in Ioc (0 : ℝ) 1, u = 1 / 2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    norm_num [integral_id]
  rw [hu]
  simp; ring

private lemma fourierCoeff_flajoletOsc_zero :
    fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun u ↦ (flajoletOsc u : ℂ))) 0 = 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
  simp only [zero_add, sub_zero, div_one, one_smul, neg_zero, fourier_zero, one_smul]
  rw [intervalIntegral.integral_ofReal, integral_flajoletOsc_zero_one, Complex.ofReal_zero]

/-- Integration-by-parts evaluation of the `n`-th complex Fourier coefficient (`n ≠ 0`) of
`flajoletOsc` on `AddCircle 1`. -/
private lemma fourierCoeff_flajoletOsc_ne_zero {n : ℤ} (hn : n ≠ 0) :
    fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun u ↦ (flajoletOsc u : ℂ))) n =
      -((Real.log 2 : ℂ))⁻¹ *
        Complex.Gamma (-(2 * ↑Real.pi * Complex.I * (n : ℂ) / Real.log 2)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  set s : ℂ := -(2 * ↑Real.pi * Complex.I * (n : ℂ) / Real.log 2)
  have hln_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hln_ne : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hln_pos.ne'
  have hs_re : s.re = 0 := by
    have hseq : s = Complex.I * ((-(2 * Real.pi * (n : ℝ) / Real.log 2) : ℝ) : ℂ) := by
      dsimp [s]; push_cast; ring
    rw [hseq, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  have hs_ne : s ≠ 0 := by
    change -(2 * ↑Real.pi * Complex.I * (n : ℂ) / ↑(Real.log 2)) ≠ 0
    rw [neg_ne_zero]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hn)) hln_ne
  have hchar_shift (m : ℤ) (u : ℝ) :
      @fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) =
        (((2 : ℝ) ^ (u + (m : ℝ)) : ℝ) : ℂ) ^ s := by
    rw [fourier_coe_apply]
    have hpos : 0 < (2 : ℝ) ^ (u + (m : ℝ)) := Real.rpow_pos_of_pos two_pos _
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.ofReal_log hpos.le, Real.log_rpow two_pos, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_intCast]
    have hexp : ((u : ℂ) + (m : ℂ)) * ↑(Real.log 2) * s =
        2 * ↑Real.pi * Complex.I * ↑(-n) * ↑u / ↑(1 : ℝ) +
          (-(m : ℤ) * n : ℤ) * (2 * ↑Real.pi * Complex.I) := by
      dsimp [s]; push_cast; field_simp [hln_ne]; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
  simp only [zero_add, sub_zero, div_one, one_smul, smul_eq_mul]
  have hper : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by simp
  have hconst_zero :
      ∫ u in (0 : ℝ)..1, @fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) *
        ((Real.eulerMascheroniConstant / Real.log 2 + 1 / 2 : ℝ) : ℂ) = 0 := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (fun x _ ↦ has_antideriv_at_fourier_neg (T := (1 : ℝ)) ⟨zero_lt_one⟩ hn x)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp [hper]
  have hu_int :
      ∫ u in (0 : ℝ)..1, @fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) * (u : ℂ) =
        1 / (-2 * ↑Real.pi * Complex.I * (n : ℂ)) := by
    set d : ℂ := -2 * ↑Real.pi * Complex.I * (n : ℂ)
    let G : ℝ → ℂ := fun y ↦ (1 / d * (y : ℂ) - 1 / d ^ 2) *
      @fourier (1 : ℝ) (-n) (y : AddCircle (1 : ℝ))
    have hd_ne : d ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hn)
    have hG_deriv : ∀ y ∈ uIcc (0 : ℝ) 1,
        HasDerivAt G (@fourier (1 : ℝ) (-n) (y : AddCircle (1 : ℝ)) * (y : ℂ)) y := by
      intro y _
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 / d * (x : ℂ) - 1 / d ^ 2) (1 / d) y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (1 / d)).sub_const
          (1 / d ^ 2)
      refine (hd1.mul (hasDerivAt_fourier_neg (T := (1 : ℝ)) n y)).congr_deriv ?_
      simp only [Complex.ofReal_one, div_one]; dsimp [d]; field_simp [hd_ne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hf1 : @fourier (1 : ℝ) (-n) ((1 : ℝ) : AddCircle (1 : ℝ)) = 1 := by
      rw [hper, QuotientAddGroup.mk_zero, fourier_eval_zero]
    have hf0 : @fourier (1 : ℝ) (-n) ((0 : ℝ) : AddCircle (1 : ℝ)) = 1 := by
      rw [QuotientAddGroup.mk_zero, fourier_eval_zero]
    change (1 / d * ((1 : ℝ) : ℂ) - 1 / d ^ 2) *
        @fourier (1 : ℝ) (-n) ((1 : ℝ) : AddCircle (1 : ℝ)) -
      (1 / d * ((0 : ℝ) : ℂ) - 1 / d ^ 2) *
        @fourier (1 : ℝ) (-n) ((0 : ℝ) : AddCircle (1 : ℝ)) = 1 / d
    rw [hf1, hf0]; simp
  have hfP_cont : ContinuousOn (fun u : ℝ ↦ (flajoletPoisson ((2 : ℝ) ^ u) : ℂ)) (Icc 0 1) := by
    have heq : (fun u : ℝ ↦ (flajoletPoisson ((2 : ℝ) ^ u) : ℂ)) =
        fun u : ℝ ↦ (flajoletOsc u : ℂ) + (u : ℂ) +
          ((Real.eulerMascheroniConstant / Real.log 2 + 1 / 2 : ℝ) : ℂ) := by
      ext u; norm_cast; rw [flajoletOsc_def]; ring
    rw [heq]
    exact (((Complex.continuous_ofReal.comp continuous_flajoletOsc).continuousOn).add
      Complex.continuous_ofReal.continuousOn).add continuousOn_const
  have hint_P : IntervalIntegrable
      (fun u : ℝ ↦ @fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) *
        (flajoletPoisson ((2 : ℝ) ^ u) : ℂ)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((Continuous.continuousOn (by fun_prop)).mul hfP_cont).integrableOn_Icc
  have hsplit_osc :
      (∫ u in (0 : ℝ)..1, @fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) * (flajoletOsc u : ℂ)) =
        (∫ u in (0 : ℝ)..1, @fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) *
          (flajoletPoisson ((2 : ℝ) ^ u) : ℂ)) -
        1 / (-2 * ↑Real.pi * Complex.I * (n : ℂ)) := by
    have hfun : (fun u : ℝ ↦ @fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) * (flajoletOsc u : ℂ)) =
        (fun u : ℝ ↦ (@fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) *
            (flajoletPoisson ((2 : ℝ) ^ u) : ℂ) -
          @fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) * (u : ℂ)) -
          @fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) *
            ((Real.eulerMascheroniConstant / Real.log 2 + 1 / 2 : ℝ) : ℂ)) := by
      ext u; rw [flajoletOsc_def]; push_cast; ring
    rw [hfun,
      intervalIntegral.integral_sub
        (hint_P.sub (Continuous.intervalIntegrable (by fun_prop) 0 1))
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_sub hint_P (Continuous.intervalIntegrable (by fun_prop) 0 1),
      hconst_zero, sub_zero, hu_int]
  have hnorm_T :
      (∫ x in (0 : ℝ)..1, @fourier (0 + 1 - 0 : ℝ) (-n) (x : AddCircle (0 + 1 - 0 : ℝ)) *
        (flajoletOsc x : ℂ)) =
      ∫ u in (0 : ℝ)..1, @fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) * (flajoletOsc u : ℂ) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [fourier_coe_apply, fourier_coe_apply]
    simp only [zero_add, sub_zero]
  rw [hnorm_T, hsplit_osc, intervalIntegral.integral_of_le zero_le_one]
  let A : ℕ → ℝ → ℂ := fun r u ↦
    @fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) *
      ((1 - Real.exp (-(2 : ℝ) ^ u * (2 : ℝ) ^ (-(r : ℤ))) : ℝ) : ℂ)
  let B : ℕ → ℝ → ℂ := fun k u ↦
    @fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) *
      (Real.exp (-(2 : ℝ) ^ u * (2 : ℝ) ^ (k + 1 : ℤ)) : ℂ)
  have hA_int (r : ℕ) : IntegrableOn (A r) (Ioc 0 1) :=
    (Continuous.continuousOn (by dsimp [A]; fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hB_int (k : ℕ) : IntegrableOn (B k) (Ioc 0 1) :=
    (Continuous.continuousOn (by dsimp [B]; fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hfour_norm (u : ℝ) : ‖@fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ))‖ = 1 := by
    rw [fourier_apply]; exact Circle.norm_coe _
  have hA_bound (r : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : ‖A r u‖ ≤ 2 * (1 / 2 : ℝ) ^ r := by
    change ‖@fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) *
      ((1 - Real.exp (-(2 : ℝ) ^ u * (2 : ℝ) ^ (-(r : ℤ))) : ℝ) : ℂ)‖ ≤ 2 * (1 / 2 : ℝ) ^ r
    rw [norm_mul, hfour_norm, one_mul, Complex.norm_real]
    exact abs_one_sub_exp_neg_dyadic_le hu r
  have hB_bound (k : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : ‖B k u‖ ≤ (Real.exp (-1)) ^ (k + 1) := by
    change ‖@fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) *
      (Real.exp (-(2 : ℝ) ^ u * (2 : ℝ) ^ (k + 1 : ℤ)) : ℂ)‖ ≤ (Real.exp (-1)) ^ (k + 1)
    rw [norm_mul, hfour_norm, one_mul, Complex.norm_real]
    exact abs_exp_neg_dyadic_le hu k
  have hgeoA : Summable fun r : ℕ ↦ 2 * (1 / 2 : ℝ) ^ r :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  have hgeoB : Summable fun k : ℕ ↦ (Real.exp (-1)) ^ (k + 1) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).comp_injective Nat.succ_injective
  have hA_sum_norm : Summable fun r : ℕ ↦ ∫ u in Ioc (0 : ℝ) 1, ‖A r u‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun r ↦ by
      calc ∫ u in Ioc (0 : ℝ) 1, ‖A r u‖
          ≤ ∫ _ in Ioc (0 : ℝ) 1, (2 * (1 / 2 : ℝ) ^ r) :=
            integral_mono_ae (hA_int r).norm (integrableOn_const measure_Ioc_lt_top.ne)
              (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                  exact hA_bound r ⟨hu.1.le, hu.2⟩)
        _ = 2 * (1 / 2 : ℝ) ^ r := by simp) hgeoA
  have hB_sum_norm : Summable fun k : ℕ ↦ ∫ u in Ioc (0 : ℝ) 1, ‖B k u‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ by
      calc ∫ u in Ioc (0 : ℝ) 1, ‖B k u‖
          ≤ ∫ _ in Ioc (0 : ℝ) 1, (Real.exp (-1)) ^ (k + 1) :=
            integral_mono_ae (hB_int k).norm (integrableOn_const measure_Ioc_lt_top.ne)
              (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                  exact hB_bound k ⟨hu.1.le, hu.2⟩)
        _ = (Real.exp (-1)) ^ (k + 1) := by simp) hgeoB
  have hA_tsum_int : IntegrableOn (fun u ↦ ∑' r : ℕ, A r u) (Ioc 0 1) :=
    (continuousOn_tsum (fun r ↦ by dsimp [A]; fun_prop) hgeoA
      (fun r _ hu ↦ hA_bound r hu)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hB_tsum_int : IntegrableOn (fun u ↦ ∑' k : ℕ, B k u) (Ioc 0 1) :=
    (continuousOn_tsum (fun k ↦ by dsimp [B]; fun_prop) hgeoB
      (fun k _ hu ↦ hB_bound k hu)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hP_eq :
      (∫ u in Ioc (0 : ℝ) 1, @fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) *
        (flajoletPoisson ((2 : ℝ) ^ u) : ℂ)) =
      (∑' r : ℕ, ∫ u in Ioc (0 : ℝ) 1, A r u) -
        ∑' k : ℕ, ∫ u in Ioc (0 : ℝ) 1, B k u := by
    have hpt (u : ℝ) : @fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) *
        (flajoletPoisson ((2 : ℝ) ^ u) : ℂ) =
        (∑' r : ℕ, A r u) - ∑' k : ℕ, B k u := by
      rw [flajoletPoisson_def, Complex.ofReal_sub, mul_sub,
        Complex.ofReal_tsum, Complex.ofReal_tsum, ← tsum_mul_left, ← tsum_mul_left]
    simp_rw [hpt]
    rw [integral_sub hA_tsum_int hB_tsum_int,
      ← integral_tsum_of_summable_integral_norm hA_int hA_sum_norm,
      ← integral_tsum_of_summable_integral_norm hB_int hB_sum_norm]
  rw [hP_eq]
  have hA_eval (r : ℕ) : ∫ u in Ioc (0 : ℝ) 1, A r u =
      ((Real.log 2 : ℂ))⁻¹ * ∫ t in Ioc ((2 : ℝ) ^ (-(r : ℤ))) ((2 : ℝ) ^ (-(r : ℤ) + 1)),
        ((1 - Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) := by
    have heq : A r = fun u ↦ (fun t : ℝ ↦ (t : ℂ) ^ s * ((1 - Real.exp (-t) : ℝ) : ℂ))
        ((2 : ℝ) ^ (u + ((-(r : ℤ) : ℤ) : ℝ))) := by
      ext u
      change @fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) *
          ((1 - Real.exp (-(2 : ℝ) ^ u * (2 : ℝ) ^ (-(r : ℤ))) : ℝ) : ℂ) =
        (((2 : ℝ) ^ (u + ((-(r : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ) ^ s *
          ((1 - Real.exp (-((2 : ℝ) ^ (u + ((-(r : ℤ) : ℤ) : ℝ)))) : ℝ) : ℂ)
      rw [hchar_shift (-(r : ℤ)) u, Real.rpow_add two_pos, Real.rpow_intCast]
      congr 2; ring_nf
    rw [heq, integral_Ioc_rpow_two_shift (-(r : ℤ))
      (fun t : ℝ ↦ (t : ℂ) ^ s * ((1 - Real.exp (-t) : ℝ) : ℂ)), Complex.real_smul,
      Complex.ofReal_inv]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := lt_trans (by positivity) ht.1
    have hinv : ((t : ℂ))⁻¹ = (t : ℂ) ^ (-1 : ℂ) := by rw [Complex.cpow_neg_one]
    rw [Complex.real_smul, Complex.ofReal_inv, hinv,
      show (t : ℂ) ^ (-1 : ℂ) * ((t : ℂ) ^ s * ((1 - Real.exp (-t) : ℝ) : ℂ)) =
        ((1 - Real.exp (-t) : ℝ) : ℂ) * ((t : ℂ) ^ s * (t : ℂ) ^ (-1 : ℂ)) by ring,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne'), ← sub_eq_add_neg]
  have hB_eval (k : ℕ) : ∫ u in Ioc (0 : ℝ) 1, B k u =
      ((Real.log 2 : ℂ))⁻¹ * ∫ t in Ioc ((2 : ℝ) ^ (k + 1 : ℤ)) ((2 : ℝ) ^ ((k + 1 : ℤ) + 1)),
        (Real.exp (-t) : ℂ) * (t : ℂ) ^ (s - 1) := by
    have heq : B k = fun u ↦ (fun t : ℝ ↦ (t : ℂ) ^ s * (Real.exp (-t) : ℂ))
        ((2 : ℝ) ^ (u + (((k + 1 : ℤ) : ℤ) : ℝ))) := by
      ext u
      change @fourier (1 : ℝ) (-n) (u : AddCircle (1 : ℝ)) *
          (Real.exp (-(2 : ℝ) ^ u * (2 : ℝ) ^ (k + 1 : ℤ)) : ℂ) =
        (((2 : ℝ) ^ (u + (((k + 1 : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ) ^ s *
          (Real.exp (-((2 : ℝ) ^ (u + (((k + 1 : ℤ) : ℤ) : ℝ)))) : ℂ)
      rw [hchar_shift (k + 1 : ℤ) u, Real.rpow_add two_pos, Real.rpow_intCast]
      congr 2; ring_nf
    rw [heq, integral_Ioc_rpow_two_shift (k + 1 : ℤ)
      (fun t : ℝ ↦ (t : ℂ) ^ s * (Real.exp (-t) : ℂ)), Complex.real_smul, Complex.ofReal_inv]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := lt_trans (by positivity) ht.1
    have hinv : ((t : ℂ))⁻¹ = (t : ℂ) ^ (-1 : ℂ) := by rw [Complex.cpow_neg_one]
    rw [Complex.real_smul, Complex.ofReal_inv, hinv,
      show (t : ℂ) ^ (-1 : ℂ) * ((t : ℂ) ^ s * (Real.exp (-t) : ℂ)) =
        (Real.exp (-t) : ℂ) * ((t : ℂ) ^ s * (t : ℂ) ^ (-1 : ℂ)) by ring,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne'), ← sub_eq_add_neg]
  simp_rw [hA_eval, hB_eval, tsum_mul_left]
  have hint_mellin_head :
      IntegrableOn (fun t : ℝ ↦ ((1 - Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) (Ioc 0 2) := by
    refine integrableOn_one_sub_exp_neg_div_Ioc_two.mono' ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc)
      refine (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn.mul ?_
      refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
      exact (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr ht.1)).comp
        Complex.continuous_ofReal.continuousAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hle1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
      simp [hs_re, Real.rpow_neg_one, div_eq_mul_inv]
  have hint_mellin_tail :
      IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (s - 1)) (Ioi 2) := by
    refine (Real.integrableOn_exp_neg_div_Ioi two_pos).mono' ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      refine (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn.mul ?_
      refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
      exact (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr (lt_trans two_pos ht))).comp
        Complex.continuous_ofReal.continuousAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans two_pos ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp [hs_re, Real.rpow_neg_one, div_eq_mul_inv]
  have hhead_union :
      (∑' r : ℕ, ∫ t in Ioc ((2 : ℝ) ^ (-(r : ℤ))) ((2 : ℝ) ^ (-(r : ℤ) + 1)),
        ((1 - Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) =
      ∫ t in Ioc (0 : ℝ) 2, ((1 - Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) := by
    rw [← biUnion_dyadic_Ioc_head,
      integral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_dyadic_head
        (by rw [biUnion_dyadic_Ioc_head]; exact hint_mellin_head)]
  have htail_union :
      (∑' k : ℕ, ∫ t in Ioc ((2 : ℝ) ^ (k + 1 : ℤ)) ((2 : ℝ) ^ ((k + 1 : ℤ) + 1)),
        (Real.exp (-t) : ℂ) * (t : ℂ) ^ (s - 1)) =
      ∫ t in Ioi (2 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (s - 1) := by
    rw [← biUnion_dyadic_Ioc_tail,
      integral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_dyadic_tail
        (by rw [biUnion_dyadic_Ioc_tail]; exact hint_mellin_tail)]
  rw [hhead_union, htail_union]
  have hs1_re : 0 < (s + 1).re := by simp [hs_re]
  have hGamma_int := Complex.GammaIntegral_convergent hs1_re
  have hGamma_02 : IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ s) (Ioc 0 2) := by
    simpa [add_sub_cancel_right] using hGamma_int.mono_set Ioc_subset_Ioi_self
  have hGamma_2inf : IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ s) (Ioi 2) := by
    simpa [add_sub_cancel_right] using hGamma_int.mono_set (Ioi_subset_Ioi two_pos.le)
  have hderiv_cpow {t : ℝ} (ht0 : 0 < t) :
      HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ s) (s * (t : ℂ) ^ (s - 1)) t := by
    have h1 : HasDerivAt (fun z : ℂ ↦ z ^ s) (s * (t : ℂ) ^ (s - 1)) (t : ℂ) := by
      have h := HasDerivAt.cpow_const (c := s) (hasDerivAt_id (t : ℂ))
        (Complex.ofReal_mem_slitPlane.mpr ht0)
      simpa only [id_eq, mul_one] using h
    have h2 := h1.comp t Complex.ofRealCLM.hasDerivAt
    exact h2.congr_deriv (by simp)
  have hibp_02 :
      (∫ t in Ioc (0 : ℝ) 2, ((1 - Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) =
        ((1 - Real.exp (-2) : ℝ) : ℂ) * (2 : ℂ) ^ s / s -
          s⁻¹ * ∫ t in Ioc (0 : ℝ) 2, (Real.exp (-t) : ℂ) * (t : ℂ) ^ s := by
    let F₁ : ℝ → ℂ := fun t ↦
      ((1 - Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) +
        s⁻¹ * ((Real.exp (-t) : ℂ) * (t : ℂ) ^ s)
    have hF₁_int : IntervalIntegrable F₁ volume 0 2 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le two_pos.le]
      exact hint_mellin_head.add (hGamma_02.const_mul s⁻¹)
    have hlim1 := tendsto_intervalIntegral_left_nhdsGT_zero two_pos hF₁_int
    have hlim2 : Tendsto (fun δ : ℝ ↦ ∫ t in δ..2, F₁ t) (𝓝[>] 0)
        (𝓝 (((1 - Real.exp (-2) : ℝ) : ℂ) * (2 : ℂ) ^ s / s)) := by
      have h0 : Tendsto (fun δ : ℝ ↦ ((1 - Real.exp (-δ) : ℝ) : ℂ) * (δ : ℂ) ^ s / s)
          (𝓝[>] 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hcont0 : Tendsto (fun δ : ℝ ↦ |1 - Real.exp (-δ)| / ‖s‖) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun δ : ℝ ↦ |1 - Real.exp (-δ)| / ‖s‖) := by fun_prop
          have h0' : Tendsto (fun δ : ℝ ↦ |1 - Real.exp (-δ)| / ‖s‖) (𝓝 (0 : ℝ))
              (𝓝 (|1 - Real.exp (-0)| / ‖s‖)) := hc.continuousAt.tendsto
          simpa using h0'.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        refine hcont0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hδ, hs_re, Real.rpow_zero, mul_one]
      have hsub := (tendsto_const_nhds
        (x := ((1 - Real.exp (-2) : ℝ) : ℂ) * (2 : ℂ) ^ s / s)).sub h0
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT two_pos] with δ hδ
      have hderiv : ∀ t ∈ uIcc δ 2,
          HasDerivAt (fun u : ℝ ↦ ((1 - Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ s / s) (F₁ t) t := by
        intro t ht
        rw [uIcc_of_le hδ.2.le] at ht
        have ht0 : 0 < t := hδ.1.trans_le ht.1
        have hd1 : HasDerivAt (fun u : ℝ ↦ ((1 - Real.exp (-u) : ℝ) : ℂ))
            (Real.exp (-t) : ℂ) t := by
          have hr : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-t)) t := by
            simpa using ((hasDerivAt_neg t).exp).const_sub (1 : ℝ)
          exact hr.ofReal_comp
        refine ((hd1.mul (hderiv_cpow ht0)).div_const s).congr_deriv ?_
        dsimp [F₁]
        field_simp [hs_ne]
        ring
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hF₁_int.mono_set (by
          rw [uIcc_of_le hδ.2.le, uIcc_of_le two_pos.le]; exact Icc_subset_Icc_left hδ.1.le))).symm
    have heq := tendsto_nhds_unique hlim1 hlim2
    rw [intervalIntegral.integral_of_le two_pos.le,
      integral_add hint_mellin_head (hGamma_02.const_mul s⁻¹), integral_const_mul] at heq
    exact eq_sub_of_add_eq heq
  have hibp_2inf :
      (∫ t in Ioi (2 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (s - 1)) =
        -(Real.exp (-2) : ℂ) * (2 : ℂ) ^ s / s +
          s⁻¹ * ∫ t in Ioi (2 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ s := by
    let F₂ : ℝ → ℂ := fun t ↦
      (Real.exp (-t) : ℂ) * (t : ℂ) ^ (s - 1) -
        s⁻¹ * ((Real.exp (-t) : ℂ) * (t : ℂ) ^ s)
    have hF₂_int : IntegrableOn F₂ (Ioi 2) :=
      hint_mellin_tail.sub (hGamma_2inf.const_mul s⁻¹)
    have hlim1 := intervalIntegral_tendsto_integral_Ioi (2 : ℝ) hF₂_int tendsto_id
    have hlim2 : Tendsto (fun R : ℝ ↦ ∫ t in (2 : ℝ)..R, F₂ t) atTop
        (𝓝 (-(Real.exp (-2) : ℂ) * (2 : ℂ) ^ s / s)) := by
      have hR0 : Tendsto (fun R : ℝ ↦ (Real.exp (-R) : ℂ) * (R : ℂ) ^ s / s) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have he0 : Tendsto (fun R : ℝ ↦ Real.exp (-R) / ‖s‖) atTop (𝓝 0) := by
          simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).div_const ‖s‖
        refine he0.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_cpow_eq_rpow_re_of_pos hR, hs_re, Real.rpow_zero, mul_one]
      have hsub := hR0.sub (tendsto_const_nhds (x := (Real.exp (-2) : ℂ) * (2 : ℂ) ^ s / s))
      have hsub' : Tendsto
          (fun R : ℝ ↦
            (Real.exp (-R) : ℂ) * (R : ℂ) ^ s / s - (Real.exp (-2) : ℂ) * (2 : ℂ) ^ s / s)
          atTop (𝓝 (-(Real.exp (-2) : ℂ) * (2 : ℂ) ^ s / s)) := by
        simpa only [zero_sub, neg_mul, neg_div] using hsub
      refine hsub'.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
      have hderiv : ∀ t ∈ uIcc (2 : ℝ) R,
          HasDerivAt (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (u : ℂ) ^ s / s) (F₂ t) t := by
        intro t ht
        rw [uIcc_of_le hR] at ht
        have ht0 : 0 < t := lt_of_lt_of_le two_pos ht.1
        have hd1 : HasDerivAt (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) (-(Real.exp (-t) : ℂ)) t := by
          have hr : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
            simpa using (hasDerivAt_neg t).exp
          simpa using hr.ofReal_comp
        refine ((hd1.mul (hderiv_cpow ht0)).div_const s).congr_deriv ?_
        dsimp [F₂]
        field_simp [hs_ne]
        ring
      have hint_2R : IntervalIntegrable F₂ volume 2 R :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
          (hF₂_int.mono_set Ioc_subset_Ioi_self)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_2R).symm
    have heq := tendsto_nhds_unique hlim1 hlim2
    rw [integral_sub hint_mellin_tail (hGamma_2inf.const_mul s⁻¹), integral_const_mul] at heq
    exact eq_add_of_sub_eq heq
  rw [hibp_02, hibp_2inf]
  have h2s : (2 : ℂ) ^ s = 1 := by
    have h := hchar_shift 1 0
    have hf0 : @fourier (1 : ℝ) (-n) ((0 : ℝ) : AddCircle (1 : ℝ)) = 1 := by
      rw [QuotientAddGroup.mk_zero, fourier_eval_zero]
    rw [hf0] at h
    simpa only [zero_add, Int.cast_one, Real.rpow_one, Complex.ofReal_ofNat] using h.symm
  have hGamma_union :
      (∫ t in Ioc (0 : ℝ) 2, (Real.exp (-t) : ℂ) * (t : ℂ) ^ s) +
        (∫ t in Ioi (2 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ s) =
      s * Complex.Gamma s := by
    have hunion : Ioc (0 : ℝ) 2 ∪ Ioi 2 = Ioi 0 := Ioc_union_Ioi_eq_Ioi two_pos.le
    have hsum := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hGamma_02 hGamma_2inf
    rw [hunion] at hsum
    rw [← hsum]
    have hGI : (∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ s) =
        Complex.GammaIntegral (s + 1) := by
      simp [Complex.GammaIntegral]
    rw [hGI, ← Complex.Gamma_eq_integral hs1_re, Complex.Gamma_add_one s hs_ne]
  rw [h2s]
  have hbnd_cancel :
      ((Real.log 2 : ℂ))⁻¹ * (((1 - Real.exp (-2) : ℝ) : ℂ) * 1 / s -
          s⁻¹ * ∫ t in Ioc (0 : ℝ) 2, (Real.exp (-t) : ℂ) * (t : ℂ) ^ s) -
        ((Real.log 2 : ℂ))⁻¹ * (-(Real.exp (-2) : ℂ) * 1 / s +
          s⁻¹ * ∫ t in Ioi (2 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ s) -
        1 / (-2 * ↑Real.pi * Complex.I * (n : ℂ)) =
      -((Real.log 2 : ℂ))⁻¹ * s⁻¹ *
        ((∫ t in Ioc (0 : ℝ) 2, (Real.exp (-t) : ℂ) * (t : ℂ) ^ s) +
          ∫ t in Ioi (2 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ s) := by
    have hs_inv : ((Real.log 2 : ℂ))⁻¹ * (1 / s) = 1 / (-2 * ↑Real.pi * Complex.I * (n : ℂ)) := by
      dsimp [s]
      have hden_ne : (-2 * ↑Real.pi * Complex.I * (n : ℂ) : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero)
          (Int.cast_ne_zero.mpr hn)
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hln_ne, hden_ne]
    push_cast
    linear_combination hs_inv
  rw [hbnd_cancel, hGamma_union]
  field_simp [hln_ne, hs_ne]

/-- Norm squared of `Complex.Gamma (I * y)` on the positive imaginary axis (`0 < y`):
`‖Complex.Gamma (Complex.I * y)‖ ^ 2 = π / (y * sinh (π * y))`. -/
private lemma norm_sq_Gamma_mul_I_of_pos {y : ℝ} (hy : 0 < y) :
    ‖Complex.Gamma (Complex.I * (y : ℂ))‖ ^ 2 = Real.pi / (y * Real.sinh (Real.pi * y)) := by
  set z : ℂ := Complex.I * (y : ℂ)
  have hz_ne : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')
  have h1z : Complex.Gamma (1 - z) = -z * conj (Complex.Gamma z) := by
    have hconj : -z = conj z := by dsimp [z]; simp
    have hrec := Complex.Gamma_add_one (-z) (neg_ne_zero.mpr hz_ne)
    rw [show -z + 1 = 1 - z by ring] at hrec
    rw [hrec, hconj, Complex.Gamma_conj, ← hconj]
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  rw [h1z] at hrefl
  have hnorm := congrArg (‖·‖) hrefl
  have hnorm_lhs : ‖Complex.Gamma z * (-z * conj (Complex.Gamma z))‖ =
      y * ‖Complex.Gamma z‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_conj]
    have hz_norm : ‖z‖ = y := by
      dsimp [z]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hy.le]
    rw [hz_norm]; ring
  have hsin : Complex.sin (↑Real.pi * z) = ↑(Real.sinh (Real.pi * y)) * Complex.I := by
    dsimp [z]
    rw [show (↑Real.pi : ℂ) * (Complex.I * (y : ℂ)) = ↑(Real.pi * y) * Complex.I by
      push_cast; ring, Complex.sin_mul_I, Complex.ofReal_sinh]
  have hsinh_pos : 0 < Real.sinh (Real.pi * y) := by
    rw [Real.sinh_eq]
    have hpy : 0 < Real.pi * y := mul_pos Real.pi_pos hy
    have h1 : Real.exp (-(Real.pi * y)) < Real.exp (Real.pi * y) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hnorm_rhs : ‖(↑Real.pi : ℂ) / Complex.sin (↑Real.pi * z)‖ =
      Real.pi / Real.sinh (Real.pi * y) := by
    rw [hsin, norm_div, Complex.norm_of_nonneg Real.pi_pos.le, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg hsinh_pos.le]
  rw [hnorm_lhs, hnorm_rhs] at hnorm
  field_simp [hy.ne', hsinh_pos.ne'] at hnorm ⊢
  linarith

private lemma norm_fourierCoeff_flajoletOsc_neg (n : ℤ) :
    ‖fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun u ↦ (flajoletOsc u : ℂ))) (-n)‖ =
      ‖fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun u ↦ (flajoletOsc u : ℂ))) n‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [fourierCoeff_flajoletOsc_ne_zero (neg_ne_zero.mpr hn),
      fourierCoeff_flajoletOsc_ne_zero hn]
    have hconj :
        -(2 * ↑Real.pi * Complex.I * ((-n : ℤ) : ℂ) / ↑(Real.log 2)) =
          conj (-(2 * ↑Real.pi * Complex.I * (n : ℂ) / ↑(Real.log 2))) := by
      simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_intCast, Int.cast_neg]
      ring
    rw [hconj, Complex.Gamma_conj, norm_mul, norm_mul, Complex.norm_conj]

/-- Geometric bound `‖c_{k+1}‖ ≤ 2 * 10⁻⁶ * (1/4)^k` on positive Fourier coefficients. -/
private lemma norm_fourierCoeff_flajoletOsc_pos_le (k : ℕ) :
    ‖fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun u ↦ (flajoletOsc u : ℂ))) (k + 1 : ℕ)‖ ≤
      2 * (10 : ℝ) ^ (-6 : ℤ) * (1 / 4 : ℝ) ^ k := by
  have hk_ne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  rw [fourierCoeff_flajoletOsc_ne_zero hk_ne]
  have hln_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set y : ℝ := 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.log 2
  have hy_pos : 0 < y := by positivity
  have hs_eq : -(2 * ↑Real.pi * Complex.I * (((k + 1 : ℕ) : ℤ) : ℂ) / ↑(Real.log 2)) =
      conj (Complex.I * (y : ℂ)) := by
    dsimp [y]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  rw [hs_eq, Complex.Gamma_conj, norm_mul, norm_neg, norm_inv, Complex.norm_of_nonneg hln_pos.le,
    Complex.norm_conj]
  have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
  have hln_lt : Real.log 2 < 0.6932 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hln_gt : 0.6931 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hpi_y_ge : 28 * ((k + 1 : ℕ) : ℝ) ≤ Real.pi * y := by
    dsimp [y]
    rw [mul_div_assoc', le_div_iff₀ hln_pos]
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    nlinarith [sq_nonneg (Real.pi - 3.1415)]
  have hy_ge : 9 ≤ y := by
    dsimp [y]
    rw [le_div_iff₀ hln_pos]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith
  have hpy_ge_28 : 28 ≤ Real.pi * y := by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith
  have hsinh_lb : Real.exp (28 * ((k + 1 : ℕ) : ℝ)) / 4 ≤ Real.sinh (Real.pi * y) := by
    have hexp_mono : Real.exp (28 * ((k + 1 : ℕ) : ℝ)) ≤ Real.exp (Real.pi * y) :=
      Real.exp_le_exp.mpr hpi_y_ge
    have hexp_neg : Real.exp (-(Real.pi * y)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have hexp_big : 2 ≤ Real.exp (Real.pi * y) := by
      calc (2 : ℝ) ≤ 1 + Real.pi * y := by linarith
        _ ≤ Real.exp (Real.pi * y) := by linarith [Real.add_one_le_exp (Real.pi * y)]
    rw [Real.sinh_eq]
    linarith
  have hexp1 : (27 / 10 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have hexp28 : (10 : ℝ) ^ 12 ≤ Real.exp 28 := by
    have hpow : ((27 / 10 : ℝ) ^ 28) ≤ (Real.exp 1) ^ 28 :=
      pow_le_pow_left₀ (by norm_num) hexp1 28
    rw [← Real.exp_nat_mul] at hpow
    have hnum : (10 : ℝ) ^ 12 ≤ (27 / 10 : ℝ) ^ 28 := by norm_num
    exact hnum.trans (by simpa using hpow)
  have hexp28_16 : (16 : ℝ) ^ k ≤ Real.exp (28 * (k : ℝ)) := by
    have h16 : (16 : ℝ) ≤ Real.exp 28 := le_trans (by norm_num) hexp28
    calc (16 : ℝ) ^ k ≤ (Real.exp 28) ^ k := pow_le_pow_left₀ (by norm_num) h16 k
      _ = Real.exp (28 * (k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hsinh_k : (10 : ℝ) ^ 12 / 4 * (16 : ℝ) ^ k ≤ Real.sinh (Real.pi * y) := by
    have hsplit_exp :
        Real.exp (28 * ((k + 1 : ℕ) : ℝ)) = Real.exp 28 * Real.exp (28 * (k : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hmul : (10 : ℝ) ^ 12 * (16 : ℝ) ^ k ≤ Real.exp (28 * ((k + 1 : ℕ) : ℝ)) := by
      rw [hsplit_exp]
      exact mul_le_mul hexp28 hexp28_16 (by positivity) (Real.exp_pos _).le
    linarith
  have hsq_lhs : ((Real.log 2)⁻¹ * ‖Complex.Gamma (Complex.I * (y : ℂ))‖) ^ 2 =
      Real.pi / ((Real.log 2) ^ 2 * y * Real.sinh (Real.pi * y)) := by
    rw [mul_pow, inv_pow, norm_sq_Gamma_mul_I_of_pos hy_pos]
    field_simp [hln_pos.ne']
  have hden_lb : (10 : ℝ) ^ 12 * (16 : ℝ) ^ k ≤
      (Real.log 2) ^ 2 * y * Real.sinh (Real.pi * y) := by
    have hln_y : 4 ≤ (Real.log 2) ^ 2 * y := by
      have hsq : (0.6931 : ℝ) ^ 2 ≤ (Real.log 2) ^ 2 :=
        sq_le_sq' (by linarith) hln_gt.le
      nlinarith
    have hprod := mul_le_mul hln_y hsinh_k (by positivity) (by positivity)
    linarith
  have hden_pos : 0 < (Real.log 2) ^ 2 * y * Real.sinh (Real.pi * y) :=
    lt_of_lt_of_le (by positivity) hden_lb
  have hsq_le : ((Real.log 2)⁻¹ * ‖Complex.Gamma (Complex.I * (y : ℂ))‖) ^ 2 ≤
      (2 * (10 : ℝ) ^ (-6 : ℤ) * (1 / 4 : ℝ) ^ k) ^ 2 := by
    rw [hsq_lhs]
    have h16 : ((4 : ℝ) ^ k) ^ 2 = (16 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hrhs : (2 * (10 : ℝ) ^ (-6 : ℤ) * (1 / 4 : ℝ) ^ k) ^ 2 =
        4 / ((10 : ℝ) ^ 12 * (16 : ℝ) ^ k) := by
      rw [mul_pow, mul_pow, one_div_pow, div_pow, one_pow, h16,
        show ((10 : ℝ) ^ (-6 : ℤ)) ^ 2 = ((10 : ℝ) ^ 12)⁻¹ by norm_num]
      field_simp; norm_num
    rw [hrhs]
    calc Real.pi / ((Real.log 2) ^ 2 * y * Real.sinh (Real.pi * y))
        ≤ 4 / ((Real.log 2) ^ 2 * y * Real.sinh (Real.pi * y)) :=
          div_le_div_of_nonneg_right Real.pi_lt_four.le hden_pos.le
      _ ≤ 4 / ((10 : ℝ) ^ 12 * (16 : ℝ) ^ k) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_lb
  exact le_of_sq_le_sq hsq_le (by positivity)

private lemma summable_norm_fourierCoeff_flajoletOsc :
    Summable (fun n : ℤ ↦
      ‖fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun u ↦ (flajoletOsc u : ℂ))) n‖) := by
  let g : ℤ → ℝ := fun n ↦
    ‖fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun u ↦ (flajoletOsc u : ℂ))) n‖
  have hgeo : Summable fun k : ℕ ↦ 2 * (10 : ℝ) ^ (-6 : ℤ) * (1 / 4 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left _
  have hnat : Summable fun m : ℕ ↦ g (m : ℤ) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by
        simpa [g, Nat.cast_add, Nat.cast_one] using norm_fourierCoeff_flajoletOsc_pos_le k)
      hgeo
  have hneg : Summable fun m : ℕ ↦ g (-((m : ℤ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeo
    have h1 : g (-((k : ℤ) + 1)) = g ((k + 1 : ℕ) : ℤ) := by
      dsimp [g]
      rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
        norm_fourierCoeff_flajoletOsc_neg, Nat.cast_add, Nat.cast_one]
    rw [h1]
    exact norm_fourierCoeff_flajoletOsc_pos_le k
  exact Summable.of_nat_of_neg_add_one hnat hneg

private lemma flajoletOsc_eq_tsum_fourier (u : ℝ) :
    (flajoletOsc u : ℂ) =
      ∑' n : ℤ, fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun t ↦ (flajoletOsc t : ℂ))) n *
        @fourier (1 : ℝ) n (u : AddCircle (1 : ℝ)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let F : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 (fun t ↦ (flajoletOsc t : ℂ)),
      AddCircle.liftIco_zero_continuous
        (by simpa using congrArg ((↑) : ℝ → ℂ) (flajoletOsc_periodic 0).symm)
        (Complex.continuous_ofReal.comp continuous_flajoletOsc).continuousOn⟩
  have hsum := has_pointwise_sum_fourier_series_of_summable (f := F)
    summable_norm_fourierCoeff_flajoletOsc.of_norm (u : AddCircle (1 : ℝ))
  have hval : F (u : AddCircle (1 : ℝ)) = (flajoletOsc u : ℂ) := by
    let k : ℤ := ⌊u⌋
    have hk : u - (k : ℝ) ∈ Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le u), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one u)⟩
    have hper : flajoletOsc (u - k) = flajoletOsc u := by
      simpa [sub_eq_add_neg] using flajoletOsc_periodic.int_mul (-k) u
    have hcoe : ((u - (k : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (u : AddCircle (1 : ℝ)) := by
      rw [sub_eq_add_neg, QuotientAddGroup.eq]
      simp [AddSubgroup.mem_zmultiples_iff]
    dsimp [F]
    rw [← hcoe, AddCircle.liftIco_zero_coe_apply hk, hper]
  rw [← hval, ← hsum.tsum_eq]
  exact tsum_congr fun _ ↦ rfl

/-- Uniform amplitude bound `|flajoletOsc u| < 10 ^ (-5)`. -/
theorem abs_flajoletOsc_lt (u : ℝ) : |flajoletOsc u| < (10 : ℝ) ^ (-5 : ℤ) := by
  let c : ℤ → ℂ := fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun t ↦ (flajoletOsc t : ℂ)))
  have hsum_norm : Summable fun n : ℤ ↦ ‖c n * @fourier (1 : ℝ) n (u : AddCircle (1 : ℝ))‖ := by
    refine summable_norm_fourierCoeff_flajoletOsc.congr fun n ↦ ?_
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  have hle : |flajoletOsc u| ≤ ∑' n : ℤ, ‖c n‖ := by
    have h1 : |flajoletOsc u| = ‖(flajoletOsc u : ℂ)‖ := by simp
    rw [h1, flajoletOsc_eq_tsum_fourier u]
    refine (norm_tsum_le_tsum_norm hsum_norm).trans_eq (tsum_congr fun n ↦ ?_)
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  have htsum_split :
      (∑' n : ℤ, ‖c n‖) = 2 * ∑' k : ℕ, ‖c (k + 1 : ℕ)‖ := by
    have hnat : Summable fun m : ℕ ↦ ‖c (m : ℤ)‖ :=
      summable_norm_fourierCoeff_flajoletOsc.comp_injective Int.ofNat_injective
    have hneg : Summable fun m : ℕ ↦ ‖c (-((m : ℤ) + 1))‖ :=
      summable_norm_fourierCoeff_flajoletOsc.comp_injective fun a b h ↦ by omega
    rw [tsum_of_nat_of_neg_add_one hnat hneg, hnat.tsum_eq_zero_add]
    have hc0 : ‖c 0‖ = 0 := by simp [c, fourierCoeff_flajoletOsc_zero]
    have hneg_eq : (∑' m : ℕ, ‖c (-((m : ℤ) + 1))‖) = ∑' m : ℕ, ‖c (m + 1 : ℕ)‖ :=
      tsum_congr fun m ↦ by
        rw [show (-((m : ℤ) + 1)) = -((m + 1 : ℕ) : ℤ) by push_cast; ring]
        exact norm_fourierCoeff_flajoletOsc_neg (m + 1 : ℕ)
    rw [Nat.cast_zero, hc0, zero_add, hneg_eq]
    ring
  have hpos_sum : Summable fun k : ℕ ↦ ‖c (k + 1 : ℕ)‖ :=
    summable_norm_fourierCoeff_flajoletOsc.comp_injective fun a b h ↦ by omega
  have hgeom_sum : ∑' k : ℕ, 2 * (10 : ℝ) ^ (-6 : ℤ) * (1 / 4 : ℝ) ^ k =
      8 / 3 * (10 : ℝ) ^ (-6 : ℤ) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hbound : ∑' k : ℕ, ‖c (k + 1 : ℕ)‖ ≤ 8 / 3 * (10 : ℝ) ^ (-6 : ℤ) := by
    rw [← hgeom_sum]
    exact hpos_sum.tsum_le_tsum norm_fourierCoeff_flajoletOsc_pos_le
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  have hfinal : |flajoletOsc u| ≤ 16 / 3 * (10 : ℝ) ^ (-6 : ℤ) := by linarith
  exact lt_of_le_of_lt hfinal (by norm_num)

private lemma tsum_nat_succ_mul_quarter_pow :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k) ∧
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k) = 16 / 9 := by
  have hs : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 2)
    have hpow : ((k + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
      have hber := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) k
      have : (1 + (k : ℝ) * 1) ≤ (2 : ℝ) ^ k := by
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hber
      push_cast; linarith
    calc ((k + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k
        ≤ (2 * (2 : ℝ) ^ k) * (1 / 4 : ℝ) ^ k := by gcongr
      _ = 2 * ((2 : ℝ) * (1 / 4 : ℝ)) ^ k := by rw [mul_assoc, mul_pow]
      _ = 2 * (1 / 2 : ℝ) ^ k := by norm_num
  refine ⟨hs, ?_⟩
  have hshift : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k) =
      1 + ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by
    rw [hs.tsum_eq_zero_add]
    simp only [Nat.zero_add, Nat.cast_one, pow_zero, mul_one]
  have hquarter : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) =
      (1 / 4 : ℝ) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k) +
        (1 / 4 : ℝ) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← (hs.mul_left (1 / 4 : ℝ)).tsum_add
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4 : ℝ))]
    refine tsum_congr fun k ↦ ?_
    rw [pow_succ]; push_cast; ring
  have hgeo : ∑' k : ℕ, (1 / 4 : ℝ) ^ k = 4 / 3 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  linarith

private lemma summable_and_tsum_abs_mul_norm_fourierCoeff_flajoletOsc :
    Summable (fun n : ℤ ↦ |(n : ℝ)| *
        ‖fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun t ↦ (flajoletOsc t : ℂ))) n‖) ∧
      (∑' n : ℤ, |(n : ℝ)| *
        ‖fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun t ↦ (flajoletOsc t : ℂ))) n‖) ≤
        64 / 9 * (10 : ℝ) ^ (-6 : ℤ) := by
  let c : ℤ → ℂ := fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun t ↦ (flajoletOsc t : ℂ)))
  have hlip := tsum_nat_succ_mul_quarter_pow
  have hdom : Summable fun k : ℕ ↦
      2 * (10 : ℝ) ^ (-6 : ℤ) * (((k + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k) :=
    hlip.1.mul_left _
  have hpos_le_term (k : ℕ) :
      ((k + 1 : ℕ) : ℝ) * ‖c (k + 1 : ℕ)‖ ≤
        2 * (10 : ℝ) ^ (-6 : ℤ) * (((k + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k) := by
    calc ((k + 1 : ℕ) : ℝ) * ‖c (k + 1 : ℕ)‖
        ≤ ((k + 1 : ℕ) : ℝ) * (2 * (10 : ℝ) ^ (-6 : ℤ) * (1 / 4 : ℝ) ^ k) := by
          gcongr; exact norm_fourierCoeff_flajoletOsc_pos_le k
      _ = 2 * (10 : ℝ) ^ (-6 : ℤ) * (((k + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k) := by ring
  have hpos_sum : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖c (k + 1 : ℕ)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpos_le_term hdom
  have hnat : Summable fun m : ℕ ↦ |((m : ℤ) : ℝ)| * ‖c (m : ℤ)‖ := by
    rw [← summable_nat_add_iff 1]
    exact hpos_sum.congr fun k ↦ by
      rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
  have hneg_eq (k : ℕ) :
      |((-(k + 1 : ℤ) : ℤ) : ℝ)| * ‖c (-(k + 1 : ℤ))‖ = ((k + 1 : ℕ) : ℝ) * ‖c (k + 1 : ℕ)‖ := by
    rw [show (-(k + 1 : ℤ)) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
      norm_fourierCoeff_flajoletOsc_neg, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (by positivity)]
  have hneg : Summable fun m : ℕ ↦ |((-(m + 1 : ℤ) : ℤ) : ℝ)| * ‖c (-(m + 1 : ℤ))‖ :=
    hpos_sum.congr fun k ↦ (hneg_eq k).symm
  have hsum : Summable fun n : ℤ ↦ |(n : ℝ)| * ‖c n‖ :=
    Summable.of_nat_of_neg_add_one hnat hneg
  refine ⟨hsum, ?_⟩
  change (∑' n : ℤ, |(n : ℝ)| * ‖c n‖) ≤ 64 / 9 * (10 : ℝ) ^ (-6 : ℤ)
  rw [tsum_of_nat_of_neg_add_one hnat hneg, hnat.tsum_eq_zero_add]
  have hpos_eq : (∑' k : ℕ, |(((k + 1 : ℕ) : ℤ) : ℝ)| * ‖c ((k + 1 : ℕ) : ℤ)‖) =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖c (k + 1 : ℕ)‖ :=
    tsum_congr fun k ↦ by rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
  have hneg_tsum : (∑' k : ℕ, |((-(k + 1 : ℤ) : ℤ) : ℝ)| * ‖c (-(k + 1 : ℤ))‖) =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖c (k + 1 : ℕ)‖ :=
    tsum_congr hneg_eq
  have hzero : |(((0 : ℕ) : ℤ) : ℝ)| * ‖c ((0 : ℕ) : ℤ)‖ = 0 := by simp
  rw [hzero, zero_add, hpos_eq, hneg_tsum]
  have hbound : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖c (k + 1 : ℕ)‖ ≤
      32 / 9 * (10 : ℝ) ^ (-6 : ℤ) := by
    have h1 := hpos_sum.tsum_le_tsum hpos_le_term hdom
    rw [tsum_mul_left, hlip.2] at h1
    linarith
  linarith

/-- Global Lipschitz bound `|flajoletOsc u - flajoletOsc v| ≤ 10 ^ (-4) * |u - v|`. -/
theorem abs_flajoletOsc_sub_le (u v : ℝ) :
    |flajoletOsc u - flajoletOsc v| ≤ (10 : ℝ) ^ (-4 : ℤ) * |u - v| := by
  let c : ℤ → ℂ := fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun t ↦ (flajoletOsc t : ℂ)))
  have hsum_u : Summable fun n : ℤ ↦ c n * @fourier (1 : ℝ) n (u : AddCircle (1 : ℝ)) :=
    (summable_norm_fourierCoeff_flajoletOsc.congr fun n ↦ by
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]).of_norm
  have hsum_v : Summable fun n : ℤ ↦ c n * @fourier (1 : ℝ) n (v : AddCircle (1 : ℝ)) :=
    (summable_norm_fourierCoeff_flajoletOsc.congr fun n ↦ by
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]).of_norm
  have hdiff_eq : ((flajoletOsc u - flajoletOsc v : ℝ) : ℂ) =
      ∑' n : ℤ, c n * (@fourier (1 : ℝ) n (u : AddCircle (1 : ℝ)) -
        @fourier (1 : ℝ) n (v : AddCircle (1 : ℝ))) := by
    rw [Complex.ofReal_sub, flajoletOsc_eq_tsum_fourier u, flajoletOsc_eq_tsum_fourier v,
      ← hsum_u.tsum_sub hsum_v]
    exact tsum_congr fun n ↦ by ring
  have hfour_lip (n : ℤ) :
      ‖@fourier (1 : ℝ) n (u : AddCircle (1 : ℝ)) -
        @fourier (1 : ℝ) n (v : AddCircle (1 : ℝ))‖ ≤
        2 * Real.pi * |(n : ℝ)| * |u - v| := by
    rw [fourier_coe_apply, fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one]
    set a : ℝ := 2 * Real.pi * (n : ℝ) * u
    set b : ℝ := 2 * Real.pi * (n : ℝ) * v
    have h1 (x : ℝ) : (2 * ↑Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) =
        Complex.I * ↑(2 * Real.pi * (n : ℝ) * x) := by push_cast; ring
    rw [h1 u, h1 v]
    have hfac : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
        Complex.exp (Complex.I * (b : ℂ)) *
          (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      have harg : Complex.I * (b : ℂ) + Complex.I * ((a - b : ℝ) : ℂ) = Complex.I * (a : ℂ) := by
        rw [Complex.ofReal_sub]; ring
      rw [harg]
    rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)).trans_eq ?_
    rw [Real.norm_eq_abs]
    dsimp [a, b]
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
  have hnc := summable_and_tsum_abs_mul_norm_fourierCoeff_flajoletOsc
  have hdom : Summable fun n : ℤ ↦ 2 * Real.pi * (|(n : ℝ)| * ‖c n‖) * |u - v| :=
    (hnc.1.mul_left (2 * Real.pi)).mul_right |u - v|
  have hterm_le (n : ℤ) :
      ‖c n * (@fourier (1 : ℝ) n (u : AddCircle (1 : ℝ)) -
          @fourier (1 : ℝ) n (v : AddCircle (1 : ℝ)))‖ ≤
        2 * Real.pi * (|(n : ℝ)| * ‖c n‖) * |u - v| := by
    rw [norm_mul]
    calc ‖c n‖ * ‖@fourier (1 : ℝ) n (u : AddCircle (1 : ℝ)) -
            @fourier (1 : ℝ) n (v : AddCircle (1 : ℝ))‖
        ≤ ‖c n‖ * (2 * Real.pi * |(n : ℝ)| * |u - v|) := by gcongr; exact hfour_lip n
      _ = 2 * Real.pi * (|(n : ℝ)| * ‖c n‖) * |u - v| := by ring
  have hsum_diff_norm : Summable fun n : ℤ ↦
      ‖c n * (@fourier (1 : ℝ) n (u : AddCircle (1 : ℝ)) -
        @fourier (1 : ℝ) n (v : AddCircle (1 : ℝ)))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom
  have hle1 : |flajoletOsc u - flajoletOsc v| ≤
      2 * Real.pi * (∑' n : ℤ, |(n : ℝ)| * ‖c n‖) * |u - v| := by
    have h1 : |flajoletOsc u - flajoletOsc v| = ‖((flajoletOsc u - flajoletOsc v : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1, hdiff_eq]
    refine (norm_tsum_le_tsum_norm hsum_diff_norm).trans ?_
    rw [← tsum_mul_left, ← tsum_mul_right]
    exact hsum_diff_norm.tsum_le_tsum hterm_le hdom
  have hcoeff : 2 * Real.pi * (∑' n : ℤ, |(n : ℝ)| * ‖c n‖) ≤ (10 : ℝ) ^ (-4 : ℤ) := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hnn : 0 ≤ ∑' n : ℤ, |(n : ℝ)| * ‖c n‖ := tsum_nonneg fun _ ↦ by positivity
    calc 2 * Real.pi * (∑' n : ℤ, |(n : ℝ)| * ‖c n‖)
        ≤ 2 * 3.15 * (64 / 9 * (10 : ℝ) ^ (-6 : ℤ)) := by gcongr; exact hnc.2
      _ ≤ (10 : ℝ) ^ (-4 : ℤ) := by norm_num
  exact hle1.trans (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _))

end FlajoletFourier

end Papers.arxiv_2406_06312

end
