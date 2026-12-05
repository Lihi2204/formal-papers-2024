module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Bhandari, S. D. Pathak, Manabendra
   Sharma, Maxim Yu Khlopov, "Quantum Gravity Corrections to Hawking Radiation via GUP",
   arXiv:2407.19268 (v1), https://arxiv.org/abs/2407.19268. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19268.Defs
public import Papers.arxiv_2407_19268.Thermodynamics
public import Papers.arxiv_2407_19268.Tunneling

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Source Discrepancy Counterexamples for Bhandari--Pathak--Sharma--Khlopov

Compiling counterexamples under the standing assumptions of `arXiv:2407.19268v1` (`0 < M`,
`0 ≤ alpha ≤ 4 M^2`, `0 < omega`, `0 < M - omega`, `alpha ≤ 4 (M - omega)^2`) witnessing the
compiled statement discrepancies documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.«arxiv-2407.19268».printedHorizonDiscriminant_neg_counterexample`,
  `Papers.«arxiv-2407.19268».printedOuterHorizon_not_root_counterexample`,
  `Papers.«arxiv-2407.19268».printedInnerHorizon_not_root_counterexample`: counterexamples to
  `\label{eq:inner}` and `\label{eq:outer}` (`sqrt (4 M - alpha)` vs `sqrt (4 M^2 - alpha)`).
* `Papers.«arxiv-2407.19268».shellOut_ne_shellIn_witness`: witness separating the two tunneling
  endpoints mislabeled identically as `r_{in}` in Section `\ref{2}`.
* `Papers.«arxiv-2407.19268».printedIntegrand_mismatch_counterexample`,
  `Papers.«arxiv-2407.19268».tunnelingProbPaper_ne_exp_deltaSBH_counterexample`,
  `Papers.«arxiv-2407.19268».hawkingTempPaper_ne_classical_counterexample`: counterexamples to
  the Section `\ref{2}` intermediate integrand, `\label{Im}`/`\label{final}` factor-of-2
  identity, and `\label{haw}` Hawking temperature formula.
* `Papers.«arxiv-2407.19268».rnCharge_alpha_eq_Q_sq_counterexample`: counterexample to
  `\label{eq}` (`alpha = Q^2` vs `alpha = 4 Q^2`).
* `Papers.«arxiv-2407.19268».remnantMass_temp_lt_maxHawkingTemp_witness` and
  `Papers.«arxiv-2407.19268».exists_chi_eq_zero_counterexample`: counterexamples to the
  Section `\ref{3}` claims that the remnant carries the maximum temperature and that the pair
  correlation function `chi` is everywhere nonzero for positive emitted energies.

## Source correspondence

* `main.tex` (`arXiv:2407.19268v1`): lines 122--125, 160--161,
  182--196, 199, 218--220, and 233.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2407_19268

/-! ### 1. Printed Horizon Discriminant Discrepancy -/

/-- Printed inner horizon formula `(2 M - sqrt (4 M - alpha)) / 2` from the source horizon
display. -/
def printedInnerHorizon (M alpha : ℝ) : ℝ :=
  (2 * M - Real.sqrt (4 * M - alpha)) / 2

/-- Definitional equation for `printedInnerHorizon`. -/
theorem printedInnerHorizon_def (M alpha : ℝ) :
    printedInnerHorizon M alpha = (2 * M - Real.sqrt (4 * M - alpha)) / 2 := by
  rfl

/-- Printed outer horizon formula `(2 M + sqrt (4 M - alpha)) / 2` from the source horizon
display. -/
def printedOuterHorizon (M alpha : ℝ) : ℝ :=
  (2 * M + Real.sqrt (4 * M - alpha)) / 2

/-- Definitional equation for `printedOuterHorizon`. -/
theorem printedOuterHorizon_def (M alpha : ℝ) :
    printedOuterHorizon M alpha = (2 * M + Real.sqrt (4 * M - alpha)) / 2 := by
  rfl

/-- Sub-extremal witness `(M, alpha) = (2, 9)` where `0 < alpha ≤ 4 M^2` holds and genuine
horizons satisfy `gupLapse 2 9 r = 0`, yet the printed discriminant `4 M - alpha` is negative. -/
theorem printedHorizonDiscriminant_neg_counterexample :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 9 ∧ (9 : ℝ) ≤ 4 * 2 ^ 2 ∧
      4 * (2 : ℝ) - 9 < 0 ∧
      gupLapse 2 9 (outerHorizon 2 9) = 0 ∧
      gupLapse 2 9 (innerHorizon 2 9) = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact gupLapse_outerHorizon (by norm_num) (by norm_num)
  · exact gupLapse_innerHorizon (by norm_num) (by norm_num) (by norm_num)

/-- Sub-extremal witness `(M, alpha) = (2, 1)` where `4 M - alpha > 0` yet `printedOuterHorizon`
is not a root of `gupLapse 2 1`, whereas `outerHorizon 2 1` is. -/
theorem printedOuterHorizon_not_root_counterexample :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 4 * 2 ^ 2 ∧ 0 < 4 * (2 : ℝ) - 1 ∧
      gupLapse 2 1 (printedOuterHorizon 2 1) ≠ 0 ∧
      gupLapse 2 1 (outerHorizon 2 1) = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    gupLapse_outerHorizon (by norm_num) (by norm_num)⟩
  rw [printedOuterHorizon_def, ne_eq, gupLapse_eq_zero_iff]
  · rintro (h | h)
    · rw [innerHorizon_def] at h
      field_simp at h; norm_num at h
      have h1 : 0 ≤ Real.sqrt 15 := Real.sqrt_nonneg _
      have h2 : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    · rw [outerHorizon_def] at h
      field_simp at h; norm_num at h
  · have hnn : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg _
    intro h0
    field_simp at h0; norm_num at h0
    linarith
  · norm_num

/-- Sub-extremal witness `(M, alpha) = (2, 1)` where `printedInnerHorizon` is not a root of
`gupLapse 2 1`, whereas `innerHorizon 2 1` is. -/
theorem printedInnerHorizon_not_root_counterexample :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 4 * 2 ^ 2 ∧
      gupLapse 2 1 (printedInnerHorizon 2 1) ≠ 0 ∧
      gupLapse 2 1 (innerHorizon 2 1) = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_,
    gupLapse_innerHorizon (by norm_num) (by norm_num) (by norm_num)⟩
  rw [printedInnerHorizon_def, ne_eq, gupLapse_eq_zero_iff]
  · rintro (h | h)
    · rw [innerHorizon_def] at h
      field_simp at h; norm_num at h
    · rw [outerHorizon_def] at h
      field_simp at h; norm_num at h
      have h1 : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg _
      have h2 : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
      linarith
  · have hlt : Real.sqrt 7 < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    intro h0
    field_simp at h0; norm_num at h0
    linarith
  · norm_num

/-! ### 2. Shell Endpoint Label Collision and Tunneling Factor-of-2 Discrepancies -/

/-- Witness `(M, alpha, omega, zeta) = (2, 1, 1/2, 1/10)` showing the upper tunneling endpoint
`shellOut` is strictly smaller than `shellIn` (unlike the repeated `r_{in}` label in source). -/
theorem shellOut_ne_shellIn_witness :
    shellOut 2 1 (1 / 2 : ℝ) (1 / 10 : ℝ) < shellIn 2 1 (1 / 10 : ℝ) ∧
      shellOut 2 1 (1 / 2 : ℝ) (1 / 10 : ℝ) ≠ shellIn 2 1 (1 / 10 : ℝ) := by
  have hlt : shellOut 2 1 (1 / 2 : ℝ) (1 / 10 : ℝ) < shellIn 2 1 (1 / 10 : ℝ) := by
    rw [shellOut_def, shellIn_def, outerHorizon_def, outerHorizon_def]
    have h8 : Real.sqrt (4 * (2 - 1 / 2 : ℝ) ^ 2 - 1) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h15 : (38 / 10 : ℝ) < Real.sqrt (4 * (2 : ℝ) ^ 2 - 1) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  exact ⟨hlt, hlt.ne⟩

/-- Integrand written in the intermediate tunneling contour formula (with denominator
`4 m (2 m + sqrt (4 m^2 - alpha)) - 2 alpha`). -/
def printedIntermediateIntegrand (m alpha : ℝ) : ℝ :=
  2 * Real.pi * (2 * m + Real.sqrt (4 * m ^ 2 - alpha)) /
    (4 * m * (2 * m + Real.sqrt (4 * m ^ 2 - alpha)) - 2 * alpha)

/-- Definitional equation for `printedIntermediateIntegrand`. -/
theorem printedIntermediateIntegrand_def (m alpha : ℝ) :
    printedIntermediateIntegrand m alpha =
      2 * Real.pi * (2 * m + Real.sqrt (4 * m ^ 2 - alpha)) /
        (4 * m * (2 * m + Real.sqrt (4 * m ^ 2 - alpha)) - 2 * alpha) := by
  rfl

/-- At `(M, alpha, omega) = (1, 0, 1/2)`, integrating `printedIntermediateIntegrand` over
`x ∈ [0, 1/2]` gives `(pi / 2) * log 2`, which differs strictly from both `imActionCorrected`
(`3 pi / 2`) and `imActionPaper` (`3 pi`). -/
theorem printedIntegrand_mismatch_counterexample :
    (∫ x in (0 : ℝ)..(1 / 2 : ℝ), printedIntermediateIntegrand (1 - x) 0) =
        (Real.pi / 2) * Real.log 2 ∧
      (∫ x in (0 : ℝ)..(1 / 2 : ℝ), printedIntermediateIntegrand (1 - x) 0) <
        imActionCorrected 1 0 (1 / 2 : ℝ) ∧
      imActionCorrected 1 0 (1 / 2 : ℝ) < imActionPaper 1 0 (1 / 2 : ℝ) := by
  have heq : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2 : ℝ),
      printedIntermediateIntegrand (1 - x) 0 = (Real.pi / 2) * (1 - x)⁻¹ := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hm : 0 < 1 - x := by linarith [hx.2]
    rw [printedIntermediateIntegrand_def, sub_zero, mul_zero, sub_zero,
      show 4 * (1 - x) ^ 2 = (2 * (1 - x)) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    field_simp [hm.ne']
    ring
  have hint_eq : (∫ x in (0 : ℝ)..(1 / 2 : ℝ), printedIntermediateIntegrand (1 - x) 0) =
      (Real.pi / 2) * Real.log 2 := by
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2 : ℝ),
        HasDerivAt (fun y : ℝ ↦ -Real.log (1 - y)) (1 - x)⁻¹ x := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hm : 1 - x ≠ 0 := by linarith [hx.2]
      have hd : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
      exact (hd.log hm).neg.congr_deriv (by rw [div_eq_mul_inv]; ring)
    have hcont : ContinuousOn (fun x : ℝ ↦ (1 - x)⁻¹) (Set.uIcc 0 (1 / 2 : ℝ)) := by
      refine ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      linarith [hx.2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have hlog2 : -Real.log (1 - (1 / 2 : ℝ)) = Real.log 2 := by
      rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    rw [sub_zero, Real.log_one, neg_zero, sub_zero, hlog2]
  have him_corr : imActionCorrected 1 0 (1 / 2 : ℝ) = (3 / 2 : ℝ) * Real.pi := by
    rw [imActionCorrected_def]
    have hs4 : Real.sqrt (4 * (1 : ℝ) ^ 2 - 0) = 2 := by
      rw [show 4 * (1 : ℝ) ^ 2 - 0 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs1 : Real.sqrt (4 * (1 - 1 / 2 : ℝ) ^ 2 - 0) = 1 := by norm_num
    rw [hs4, hs1]; ring
  have him_pap : imActionPaper 1 0 (1 / 2 : ℝ) = 3 * Real.pi := by
    rw [imActionPaper_def, him_corr]; ring
  have hlog_lt : Real.log 2 < 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2
      _ = 1 := Real.log_exp 1
  refine ⟨hint_eq, ?_, ?_⟩
  · rw [hint_eq, him_corr]
    nlinarith [Real.pi_pos, hlog_lt]
  · rw [him_corr, him_pap]
    linarith [Real.pi_pos]

/-- Explicit counterexample at `(M, alpha, omega) = (2, 1, 1/2)` showing `tunnelingProbPaper`
does not equal `exp (deltaSBH)`, whereas `tunnelingProbCorrected` does. -/
theorem tunnelingProbPaper_ne_exp_deltaSBH_counterexample :
    (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 2 - 1 / 2 ∧ (1 : ℝ) < 4 * (2 - 1 / 2) ^ 2 ∧
      tunnelingProbPaper 2 1 (1 / 2 : ℝ) < Real.exp (deltaSBH 2 1 (1 / 2 : ℝ)) ∧
      tunnelingProbPaper 2 1 (1 / 2 : ℝ) ≠ Real.exp (deltaSBH 2 1 (1 / 2 : ℝ)) ∧
      tunnelingProbCorrected 2 1 (1 / 2 : ℝ) = Real.exp (deltaSBH 2 1 (1 / 2 : ℝ)) := by
  have hlt := tunnelingProbPaper_lt_tunnelingProbCorrected (M := 2) (alpha := 1)
    (omega := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have heq := tunnelingProbCorrected_eq_exp_deltaSBH (M := 2) (alpha := 1) (omega := 1 / 2)
    (by norm_num) (by norm_num)
  rw [heq] at hlt
  exact ⟨by norm_num, by norm_num, by norm_num, hlt, hlt.ne, heq⟩

/-- Classical (`M = 1, alpha = 0`) counterexample showing `hawkingTempPaper` gives `1 / (16 pi)`
rather than the standard Schwarzschild temperature `1 / (8 pi)` (`surfaceGravity / 2 pi`). -/
theorem hawkingTempPaper_ne_classical_counterexample :
    hawkingTempPaper 1 0 = 1 / (16 * Real.pi) ∧
      hawkingTemp 1 0 = 1 / (8 * Real.pi) ∧
      hawkingTempPaper 1 0 < surfaceGravity 1 0 / (2 * Real.pi) ∧
      hawkingTempPaper 1 0 ≠ 1 / (8 * Real.pi) := by
  have h1 : hawkingTempPaper 1 0 = 1 / (16 * Real.pi) := by
    have h := hawkingTempPaper_zero_alpha (M := 1) one_pos
    rwa [mul_one] at h
  have h2 : hawkingTemp 1 0 = 1 / (8 * Real.pi) := by
    have h := hawkingTemp_zero_alpha (M := 1) one_pos
    rwa [mul_one] at h
  have hsg := hawkingTemp_eq_surfaceGravity_div_two_pi (M := 1) (alpha := 0) one_pos (by norm_num)
  have hlt : hawkingTempPaper 1 0 < hawkingTemp 1 0 := by
    rw [h1, h2]
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine ⟨h1, h2, ?_, ?_⟩
  · rwa [← hsg]
  · rw [← h2]; exact hlt.ne

/-! ### 3. Reissner-Nordström Identification -/

/-- Counterexample `(M, Q, r) = (2, 1, 4)` showing that `alpha = Q^2` fails to match the
Reissner-Nordström lapse, outer horizon, and Hawking temperature, whereas `alpha = 4 Q^2`
matches all three identically. -/
theorem rnCharge_alpha_eq_Q_sq_counterexample :
    (0 : ℝ) < 2 ∧ (1 : ℝ) ^ 2 < 2 ^ 2 ∧ 4 * (1 : ℝ) ^ 2 ≤ 4 * 2 ^ 2 ∧
      rnOuterHorizon 2 1 < 4 ∧
      gupLapse 2 (1 ^ 2) 4 ≠ rnLapse 2 1 4 ∧
      outerHorizon 2 (1 ^ 2) ≠ rnOuterHorizon 2 1 ∧
      hawkingTemp 2 (1 ^ 2) ≠ rnHawkingTemp 2 1 ∧
      hawkingTempPaper 2 (1 ^ 2) ≠ rnHawkingTemp 2 1 ∧
      gupLapse 2 (4 * 1 ^ 2) 4 = rnLapse 2 1 4 ∧
      outerHorizon 2 (4 * 1 ^ 2) = rnOuterHorizon 2 1 ∧
      hawkingTemp 2 (4 * 1 ^ 2) = rnHawkingTemp 2 1 := by
  have houter_lt : rnOuterHorizon 2 1 < 4 := by
    rw [rnOuterHorizon_def]
    have hlt : Real.sqrt (2 ^ 2 - 1 ^ 2 : ℝ) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  have h_lapse : gupLapse 2 (1 ^ 2) 4 ≠ rnLapse 2 1 4 := by
    rw [gupLapse_def, rnLapse_def]; norm_num
  have h_hor : outerHorizon 2 (1 ^ 2) ≠ rnOuterHorizon 2 1 := by
    rw [← outerHorizon_four_mul_sq_eq_rnOuterHorizon 2 1]
    intro h
    rw [outerHorizon_def, outerHorizon_def] at h
    field_simp at h; norm_num at h
  have h_temp : hawkingTemp 2 (1 ^ 2) ≠ rnHawkingTemp 2 1 := by
    rw [← hawkingTemp_four_mul_sq_eq_rnHawkingTemp 2 1, hawkingTemp_def, hawkingTemp_def]
    intro h
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hs1 : Real.sqrt (4 * (2 : ℝ) ^ 2 - 1 ^ 2) = Real.sqrt 15 := by norm_num
    have hs2 : Real.sqrt (4 * (2 : ℝ) ^ 2 - 4 * 1 ^ 2) = Real.sqrt 12 := by norm_num
    rw [hs1, hs2] at h
    have hden1 : 0 < Real.pi * (2 * 2 + Real.sqrt 15) ^ 2 := by positivity
    have hden2 : 0 < Real.pi * (2 * 2 + Real.sqrt 12) ^ 2 := by positivity
    have hcross : Real.sqrt 15 * (Real.pi * (2 * 2 + Real.sqrt 12) ^ 2) =
        Real.sqrt 12 * (Real.pi * (2 * 2 + Real.sqrt 15) ^ 2) :=
      (div_eq_div_iff hden1.ne' hden2.ne').mp h
    have hdiv : Real.sqrt 15 * (2 * 2 + Real.sqrt 12) ^ 2 =
        Real.sqrt 12 * (2 * 2 + Real.sqrt 15) ^ 2 := by
      apply mul_left_cancel₀ hpi
      linarith [hcross]
    have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    have h12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
    have hlin : 28 * Real.sqrt 15 = 31 * Real.sqrt 12 := by nlinarith [hdiv, h15, h12]
    have hsq : (28 * Real.sqrt 15) ^ 2 = (31 * Real.sqrt 12) ^ 2 := congr_arg (· ^ 2) hlin
    rw [mul_pow, mul_pow, h15, h12] at hsq
    norm_num at hsq
  have h_temp_paper : hawkingTempPaper 2 (1 ^ 2) ≠ rnHawkingTemp 2 1 := by
    rw [← hawkingTemp_four_mul_sq_eq_rnHawkingTemp 2 1, hawkingTempPaper_def, hawkingTemp_def]
    intro h
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hs1 : Real.sqrt (4 * (2 : ℝ) ^ 2 - 1 ^ 2) = Real.sqrt 15 := by norm_num
    have hs2 : Real.sqrt (4 * (2 : ℝ) ^ 2 - 4 * 1 ^ 2) = Real.sqrt 12 := by norm_num
    rw [hs1, hs2] at h
    have h15_lo : (38 / 10 : ℝ) < Real.sqrt 15 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h15_hi : Real.sqrt 15 < 39 / 10 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h12_lo : (34 / 10 : ℝ) < Real.sqrt 12 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h12_hi : Real.sqrt 12 < 35 / 10 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hden1 : 0 < 2 * Real.pi * (2 * 2 + Real.sqrt 15) ^ 2 := by positivity
    have hden2 : 0 < Real.pi * (2 * 2 + Real.sqrt 12) ^ 2 := by positivity
    have hcross : Real.sqrt 15 * (Real.pi * (2 * 2 + Real.sqrt 12) ^ 2) =
        Real.sqrt 12 * (2 * Real.pi * (2 * 2 + Real.sqrt 15) ^ 2) :=
      (div_eq_div_iff hden1.ne' hden2.ne').mp h
    have hdiv : Real.sqrt 15 * (2 * 2 + Real.sqrt 12) ^ 2 =
        2 * Real.sqrt 12 * (2 * 2 + Real.sqrt 15) ^ 2 := by
      apply mul_left_cancel₀ hpi
      linarith [hcross]
    nlinarith
  exact ⟨by norm_num, by norm_num, by norm_num, houter_lt, h_lapse, h_hor, h_temp, h_temp_paper,
    gupLapse_four_mul_sq_eq_rnLapse 2 1 4,
    outerHorizon_four_mul_sq_eq_rnOuterHorizon 2 1,
    hawkingTemp_four_mul_sq_eq_rnHawkingTemp 2 1⟩

/-! ### 4. Remnant Temperature and Pair Correlation Sign -/

/-- For any `alpha > 0`, the Hawking temperature at the minimal remnant mass `remnantMass alpha`
is `0`, strictly below the maximum temperature `maxHawkingTemp alpha` attained at
`peakTempMass alpha > remnantMass alpha`. -/
theorem remnantMass_temp_lt_maxHawkingTemp_witness {alpha : ℝ} (ha : 0 < alpha) :
    remnantMass alpha < peakTempMass alpha ∧
      hawkingTemp (remnantMass alpha) alpha = 0 ∧
      hawkingTemp (remnantMass alpha) alpha < maxHawkingTemp alpha ∧
      hawkingTempPaper (remnantMass alpha) alpha < maxHawkingTempPaper alpha := by
  have hlt := remnantMass_lt_peakTempMass ha
  have hz := hawkingTemp_remnantMass ha.le
  have hmax_pos : 0 < maxHawkingTemp alpha := by
    rw [maxHawkingTemp_def]; positivity
  have hmaxp_pos : 0 < maxHawkingTempPaper alpha := by
    rw [maxHawkingTempPaper_def]; linarith
  have hzp : hawkingTempPaper (remnantMass alpha) alpha = 0 := by
    rw [hawkingTempPaper_eq_half_hawkingTemp, hz, zero_div]
  exact ⟨hlt, hz, by linarith, by linarith⟩

/-- Explicit counterexample to the unconditional non-vanishing claim for the pair correlation `chi`:
at `alpha = 1`, `w1 = w2 = 1 / 50`, there exists `M₀ ∈ (56 / 100, 70 / 100)` satisfying all
physical sub-extremal bounds (`remnantMass 1 < M₀ - w1 - w2`) for which `chiCorrected = 0` and
`chiPaper = 0`. -/
theorem exists_chi_eq_zero_counterexample :
    ∃ M₀ : ℝ, M₀ ∈ Set.Ioo (56 / 100 : ℝ) (70 / 100) ∧
      remnantMass 1 < M₀ - (1 / 50 : ℝ) - (1 / 50 : ℝ) ∧
      chiCorrected M₀ 1 (1 / 50 : ℝ) (1 / 50 : ℝ) = 0 ∧
      chiPaper M₀ 1 (1 / 50 : ℝ) (1 / 50 : ℝ) = 0 := by
  let f : ℝ → ℝ := fun M ↦ chiCorrected M 1 (1 / 50 : ℝ) (1 / 50 : ℝ)
  have hcont : Continuous f := by
    have hfun : f = fun M : ℝ ↦ 2 * Real.pi *
        (entropyPrimitive 1 M - entropyPrimitive 1 (M - 1 / 50) -
          entropyPrimitive 1 (M - 1 / 50) + entropyPrimitive 1 (M - 1 / 50 - 1 / 50)) :=
      funext fun M ↦ chiCorrected_eq_entropyPrimitive M 1 (1 / 50) (1 / 50)
    rw [hfun]
    have hc := continuous_entropyPrimitive (1 : ℝ)
    exact continuous_const.mul
      ((((hc.sub (hc.comp (continuous_id.sub continuous_const))).sub
        (hc.comp (continuous_id.sub continuous_const))).add
        (hc.comp ((continuous_id.sub continuous_const).sub continuous_const))))
  have hrem_eq : remnantMass 1 = 1 / 2 := by rw [remnantMass_def, Real.sqrt_one]
  have hpeak_lo : (57 / 100 : ℝ) < peakTempMass 1 := by
    rw [peakTempMass_def]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hpeak_hi : peakTempMass 1 < (60 / 100 : ℝ) := by
    rw [peakTempMass_def, Real.sqrt_lt' (by norm_num)]; norm_num
  have hneg : f (56 / 100) < 0 :=
    chiCorrected_neg_of_subPeak (M := 56 / 100) (alpha := 1) (w1 := 1 / 50) (w2 := 1 / 50)
      one_pos (by rw [hrem_eq]; norm_num) (by linarith) (by norm_num) (by norm_num)
  have hpos : 0 < f (70 / 100) :=
    chiCorrected_pos_of_superPeak (M := 70 / 100) (alpha := 1) (w1 := 1 / 50) (w2 := 1 / 50)
      one_pos (by linarith) (by norm_num) (by norm_num)
  have h0 : (0 : ℝ) ∈ Set.Ioo (f (56 / 100)) (f (70 / 100)) := ⟨hneg, hpos⟩
  obtain ⟨M₀, hM₀_mem, hM₀_eq⟩ := intermediate_value_Ioo (by norm_num : (56 / 100 : ℝ) ≤ 70 / 100)
    hcont.continuousOn h0
  refine ⟨M₀, hM₀_mem, ?_, hM₀_eq, ?_⟩
  · rw [hrem_eq]; linarith [hM₀_mem.1]
  · dsimp only [f] at hM₀_eq
    rw [chiPaper_eq_two_mul_chiCorrected, hM₀_eq, mul_zero]

end Papers.arxiv_2407_19268

end

end
