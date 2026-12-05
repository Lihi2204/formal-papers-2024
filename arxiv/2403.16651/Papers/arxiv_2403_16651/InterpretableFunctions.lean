module

/- Source paper attribution (adapted work):
   Adapted from: Henry W J Reeve, "A short proof of the
   Dvoretzky--Kiefer--Wolfowitz--Massart inequality", arXiv:2403.16651 (v1),
   https://arxiv.org/abs/2403.16651v1. Copyright (c) 2024 Henry W J Reeve,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied. -/

public import PaperLib.InformationTheory.KullbackLeibler.RefinedPinsker
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.CDF
public import Papers.arxiv_2403_16651.ImplicitModulus

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Interpretable Local Variance Bounds, Refined Pinsker Tails, and Confidence Inversion

This module develops the interpretable analytic envelope functions, monotonicity and strict
concavity properties, Kullback–Leibler modulus dominance bounds, Fedotov–Harremoës–Topsøe refined
Pinsker tail scales, and Bartl–Mendelson simultaneous lower-confidence inversions from Henry W. J.
Reeve, *A short proof of the Dvoretzky–Kiefer–Wolfowitz–Massart inequality* (`arXiv:2403.16651v1`).

## Main declarations

* `Papers.arxiv_2403_16651.bernoulliStdDev`, `Papers.arxiv_2403_16651.dkwmRho`,
  `Papers.arxiv_2403_16651.sq_div_bernoulliStdDev_dkwmRho`,
  `Papers.arxiv_2403_16651.div_bernoulliStdDev_dkwmRho`,
  `Papers.arxiv_2403_16651.tendsto_dkwmRho_nhdsWithin_zero`,
  `tendsto_bernoulliStdDev_dkwmRho_nhdsWithin_zero`: Bernoulli standard deviation
  and sample-adaptive scale parameter `ρ_ε = 9 / (9 + 2 * ε)`.
* `Papers.arxiv_2403_16651.dkwmPhi0`, `Papers.arxiv_2403_16651.dkwmPhi0_eq_add_sign_mul_sqrt`,
  `Papers.arxiv_2403_16651.dkwmPhi0_pos`, `Papers.arxiv_2403_16651.dkwmPhi0_le_one`,
  `dkwmPhi0_argmax_eq_one`, `sSup_image_dkwmPhi0_Icc`,
  `strictConcaveOn_dkwmPhi0_fst`, `strictMonoOn_dkwmPhi0_fst`,
  `Papers.arxiv_2403_16651.strictAntiOn_dkwmPhi0_fst`,
  `tendsto_dkwmPhi0_nhdsWithin_zero`: pointwise Massart–Dudley variance-adaptive
  envelope, sign representation, sharp upper bound, strict concavity, unimodality, and small-`ε`
  limit.
* `massartShiftedKLBound`, `dudley_massart_kl_lower_bound`,
  `Papers.arxiv_2403_16651.dudley_massart_kl_strict_lower_bound`,
  `Papers.arxiv_2403_16651.klModulus_lt_dkwmPhi0_mul_sqrt`,
  `Papers.arxiv_2403_16651.klModulus_le_dkwmPhi0_mul_sqrt`: shifted Massart rational binary KL lower
  bound and pointwise dominance over `klModulus`.
* `Papers.arxiv_2403_16651.dkwmPhiInterval`, `Papers.arxiv_2403_16651.dkwmPhiInterval_eq_sSup_Icc`,
  `Papers.arxiv_2403_16651.dkwmPhiInterval_pos_of_sInf_lt_one`,
  `Papers.arxiv_2403_16651.dkwmPhiInterval_pos_of_empty`,
  `Papers.arxiv_2403_16651.sSup_Icc_klModulus_le_dkwmPhiInterval_mul_sqrt`,
  `sSup_Icc_klModulus_lt_dkwmPhiInterval_mul_sqrt`: closed-form interval envelope
  and uniform dominance over the binary KL modulus on CDF range intervals.
* `dkwmRefinedPinskerTail`, `dkwmRefinedPinskerTail_mem_Ioo`,
  `klModulus_le_div_sqrt_of_dkwmRefinedPinskerTail`: eighth-order refined Pinsker
  tail probability and uniform `klModulus` bound.
* `Papers.arxiv_2403_16651.dkwmEpsBeta`, `Papers.arxiv_2403_16651.one_le_ceil_logb`,
  `Papers.arxiv_2403_16651.dkwmEpsBeta_eq_dkwmEps`, `Papers.arxiv_2403_16651.dkwmEpsBeta_pos`,
  `zpow_neg_ceil_logb_le_one_div`, `dkwmLowerConfWidth`,
  `Papers.arxiv_2403_16651.dkwmLowerConfWidth_nonneg`,
  `Papers.arxiv_2403_16651.sub_dkwmLowerConfWidth_lt_of_sub_lt_dkwmPhi0`,
  `sub_dkwmLowerConfWidth_le_of_sub_le_dkwmPhi0`: logarithmic union-bound scale
  and exact quadratic inversion for simultaneous lower-confidence bands.

## Source correspondence

* `main.tex`:
  * `\label{def:interpretableBoundFormulaMassartDudleyType}`:
    `bernoulliStdDev`, `dkwmRho`, `dkwmPhi0`,
    `Papers.arxiv_2403_16651.dkwmPhi0_eq_add_sign_mul_sqrt`, `Papers.arxiv_2403_16651.dkwmPhi0_pos`,
    `Papers.arxiv_2403_16651.dkwmPhi0_le_one`, `Papers.arxiv_2403_16651.dkwmPhi0_argmax_mem_Icc`,
    `Papers.arxiv_2403_16651.dkwmPhi0_argmax_eq_one`, `Papers.arxiv_2403_16651.dkwmPhi0_eq_one_iff`,
    `sSup_image_dkwmPhi0_Icc`, `strictConcaveOn_dkwmPhi0_fst`,
    `strictMonoOn_dkwmPhi0_fst`, `strictAntiOn_dkwmPhi0_fst`,
    `Papers.arxiv_2403_16651.tendsto_dkwmPhi0_nhdsWithin_zero`.
  * `\label{lemma:dudleyMassartKLLBLemma}`:
    `Papers.arxiv_2403_16651.massartShiftedKLBound`,
    `Papers.arxiv_2403_16651.massartShiftedKLBound_eq_massartKLBound`,
    `Papers.arxiv_2403_16651.dudley_massart_kl_lower_bound`,
    `Papers.arxiv_2403_16651.dudley_massart_kl_strict_lower_bound`.
  * `\label{corr:interpretable_dkw_m_inequality}`:
    `Papers.arxiv_2403_16651.klModulus_lt_dkwmPhi0_mul_sqrt`,
    `klModulus_le_dkwmPhi0_mul_sqrt`, `dkwmPhiInterval`,
    `Papers.arxiv_2403_16651.dkwmPhiInterval_eq_sSup_Icc`,
    `Papers.arxiv_2403_16651.dkwmPhiInterval_pos_of_sInf_lt_one`,
    `Papers.arxiv_2403_16651.dkwmPhiInterval_pos_of_empty`,
    `Papers.arxiv_2403_16651.sSup_Icc_klModulus_le_dkwmPhiInterval_mul_sqrt`,
    `Papers.arxiv_2403_16651.sSup_Icc_klModulus_lt_dkwmPhiInterval_mul_sqrt`.
  * `\label{corr:dkw_m_inequality_refined_pinsker_strengthening}`:
    `dkwmRefinedPinskerTail`, `dkwmRefinedPinskerTail_mem_Ioo`,
    `Papers.arxiv_2403_16651.klModulus_le_div_sqrt_of_dkwmRefinedPinskerTail`.
  * `\label{corr:bartl_mendelson_type}`:
    `Papers.arxiv_2403_16651.dkwmEpsBeta`, `Papers.arxiv_2403_16651.one_le_ceil_logb`,
    `Papers.arxiv_2403_16651.dkwmEpsBeta_eq_dkwmEps`, `Papers.arxiv_2403_16651.dkwmEpsBeta_pos`,
    `zpow_neg_ceil_logb_le_one_div`, `dkwmLowerConfWidth`,
    `Papers.arxiv_2403_16651.dkwmLowerConfWidth_nonneg`,
    `Papers.arxiv_2403_16651.sub_dkwmLowerConfWidth_lt_of_sub_lt_dkwmPhi0`,
    `Papers.arxiv_2403_16651.sub_dkwmLowerConfWidth_le_of_sub_le_dkwmPhi0`.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set Topology

namespace Papers.arxiv_2403_16651

/-! ### 1. Bernoulli Standard Deviation `bernoulliStdDev` and Scale `dkwmRho` -/

section BernoulliScale

/-- Bernoulli standard deviation `σ(p) = √(p * (1 - p))` (extended by `0` outside `[0, 1]` via
`Real.sqrt`). -/
noncomputable def bernoulliStdDev (p : ℝ) : ℝ :=
  √(p * (1 - p))

/-- Definitional formula for `bernoulliStdDev`. -/
theorem bernoulliStdDev_def (p : ℝ) : bernoulliStdDev p = √(p * (1 - p)) := by rfl

@[simp, grind =]
theorem bernoulliStdDev_zero : bernoulliStdDev 0 = 0 := by
  simp [bernoulliStdDev_def]

@[simp, grind =]
theorem bernoulliStdDev_one : bernoulliStdDev 1 = 0 := by
  simp [bernoulliStdDev_def]

/-- Symmetry `σ(1 - p) = σ(p)` of the Bernoulli standard deviation around `1 / 2`. -/
theorem bernoulliStdDev_one_sub (p : ℝ) : bernoulliStdDev (1 - p) = bernoulliStdDev p := by
  rw [bernoulliStdDev_def, bernoulliStdDev_def, sub_sub_cancel, mul_comm]

/-- Nonnegativity `0 ≤ bernoulliStdDev p` for all `p : ℝ`. -/
theorem bernoulliStdDev_nonneg (p : ℝ) : 0 ≤ bernoulliStdDev p :=
  Real.sqrt_nonneg _

/-- Strict positivity `0 < bernoulliStdDev p` for `p ∈ (0, 1)`. -/
theorem bernoulliStdDev_pos {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : 0 < bernoulliStdDev p :=
  Real.sqrt_pos.mpr (mul_pos hp.1 (sub_pos.mpr hp.2))

/-- Squared Bernoulli standard deviation `bernoulliStdDev p ^ 2 = p * (1 - p)` on `[0, 1]`. -/
theorem sq_bernoulliStdDev {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    bernoulliStdDev p ^ 2 = p * (1 - p) := by
  rw [bernoulliStdDev_def, Real.sq_sqrt (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))]

private lemma continuous_bernoulliStdDev : Continuous bernoulliStdDev :=
  Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))

/-- Scale parameter `ρ_ε = 9 / (9 + 2 * ε)` in the Massart–Dudley local variance envelope. -/
noncomputable def dkwmRho (ε : ℝ) : ℝ :=
  9 / (9 + 2 * ε)

/-- Definitional formula for `dkwmRho`. -/
theorem dkwmRho_def (ε : ℝ) : dkwmRho ε = 9 / (9 + 2 * ε) := by rfl

@[simp, grind =]
theorem dkwmRho_zero : dkwmRho 0 = 1 := by
  norm_num [dkwmRho_def]

/-- For `0 < ε`, `dkwmRho ε` lies strictly between `0` and `1`. -/
theorem dkwmRho_mem_Ioo {ε : ℝ} (hε : 0 < ε) : dkwmRho ε ∈ Set.Ioo 0 1 := by
  rw [dkwmRho_def]
  exact ⟨div_pos (by norm_num) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma dkwmRho_mem_Ioc {ε : ℝ} (hε : 0 ≤ ε) : dkwmRho ε ∈ Set.Ioc 0 1 := by
  rw [dkwmRho_def]
  exact ⟨div_pos (by norm_num) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

private lemma dkwmRho_mem_Icc {ε : ℝ} (hε : 0 ≤ ε) : dkwmRho ε ∈ Set.Icc 0 1 :=
  ⟨(dkwmRho_mem_Ioc hε).1.le, (dkwmRho_mem_Ioc hε).2⟩

/-- Squared coefficient-of-variation identity `(σ(ρ_ε) / ρ_ε) ^ 2 = 2 * ε / 9` for `0 ≤ ε`. -/
theorem sq_div_bernoulliStdDev_dkwmRho {ε : ℝ} (hε : 0 ≤ ε) :
    (bernoulliStdDev (dkwmRho ε) / dkwmRho ε) ^ 2 = 2 * ε / 9 := by
  have hρ := dkwmRho_mem_Ioc hε
  rw [div_pow, sq_bernoulliStdDev ⟨hρ.1.le, hρ.2⟩]
  rw [dkwmRho_def]
  have hden : (9 + 2 * ε : ℝ) ≠ 0 := by linarith
  field_simp [hden]
  ring

/-- Coefficient-of-variation identity `σ(ρ_ε) / ρ_ε = √(2 * ε / 9)` for `0 ≤ ε`. -/
theorem div_bernoulliStdDev_dkwmRho {ε : ℝ} (hε : 0 ≤ ε) :
    bernoulliStdDev (dkwmRho ε) / dkwmRho ε = √(2 * ε / 9) := by
  have hnn : 0 ≤ bernoulliStdDev (dkwmRho ε) / dkwmRho ε :=
    div_nonneg (bernoulliStdDev_nonneg _) (dkwmRho_mem_Ioc hε).1.le
  rw [← Real.sqrt_sq hnn, sq_div_bernoulliStdDev_dkwmRho hε]

/-- Right-hand limit `lim_{ε → 0⁺} ρ_ε = 1`. -/
theorem tendsto_dkwmRho_nhdsWithin_zero : Tendsto dkwmRho (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt dkwmRho 0 := by
    rw [funext dkwmRho_def]
    exact continuousAt_const.div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by norm_num)
  exact dkwmRho_zero ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Right-hand limit `lim_{ε → 0⁺} σ(ρ_ε) = 0`. -/
theorem tendsto_bernoulliStdDev_dkwmRho_nhdsWithin_zero :
    Tendsto (fun ε ↦ bernoulliStdDev (dkwmRho ε)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [bernoulliStdDev_one, Function.comp_def] using
    (continuous_bernoulliStdDev.tendsto 1).comp tendsto_dkwmRho_nhdsWithin_zero

end BernoulliScale

/-! ### 2. Pointwise Massart–Dudley Variance Envelope `dkwmPhi0` -/

section PointwiseBound

/-- Pointwise Massart–Dudley local variance envelope
`φ_0(p, ε) = √(4 * σ(p)^2 * ρ_ε^2 + σ(ρ_ε)^2) + σ(ρ_ε) * (1 - 2 * p)`. -/
noncomputable def dkwmPhi0 (p ε : ℝ) : ℝ :=
  √(4 * bernoulliStdDev p ^ 2 * dkwmRho ε ^ 2 + bernoulliStdDev (dkwmRho ε) ^ 2) +
    bernoulliStdDev (dkwmRho ε) * (1 - 2 * p)

/-- Definitional formula for `dkwmPhi0`. -/
theorem dkwmPhi0_def (p ε : ℝ) :
    dkwmPhi0 p ε =
      √(4 * bernoulliStdDev p ^ 2 * dkwmRho ε ^ 2 + bernoulliStdDev (dkwmRho ε) ^ 2) +
        bernoulliStdDev (dkwmRho ε) * (1 - 2 * p) := by rfl

@[simp]
theorem dkwmPhi0_one_left {ε : ℝ} (hε : 0 ≤ ε) : dkwmPhi0 1 ε = 0 := by
  rw [dkwmPhi0_def, bernoulliStdDev_one, sq_bernoulliStdDev (dkwmRho_mem_Icc hε)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, zero_add,
    ← bernoulliStdDev_def]
  ring

/-- Evaluation at the left endpoint `dkwmPhi0 0 ε = 2 * σ(ρ_ε)` for `0 ≤ ε`. -/
theorem dkwmPhi0_zero_left {ε : ℝ} (hε : 0 ≤ ε) :
    dkwmPhi0 0 ε = 2 * bernoulliStdDev (dkwmRho ε) := by
  rw [dkwmPhi0_def, bernoulliStdDev_zero, sq_bernoulliStdDev (dkwmRho_mem_Icc hε)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, zero_add,
    ← bernoulliStdDev_def]
  ring

private lemma sign_mul_abs (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
  · simp
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring

/-- Equivalent sign representation of `dkwmPhi0` on `[0, 1]`:
`φ_0(p, ε) = √(4 * σ(p)^2 * ρ_ε^2 + σ(ρ_ε)^2) + σ(ρ_ε) * sign (1 - 2 * p) * √(1 - 4 * σ(p)^2)`. -/
theorem dkwmPhi0_eq_add_sign_mul_sqrt {p : ℝ} (hp : p ∈ Set.Icc 0 1) (ε : ℝ) :
    dkwmPhi0 p ε =
      √(4 * bernoulliStdDev p ^ 2 * dkwmRho ε ^ 2 + bernoulliStdDev (dkwmRho ε) ^ 2) +
        bernoulliStdDev (dkwmRho ε) * Real.sign (1 - 2 * p) *
          √(1 - 4 * bernoulliStdDev p ^ 2) := by
  rw [dkwmPhi0_def, sq_bernoulliStdDev hp,
    show 1 - 4 * (p * (1 - p)) = (1 - 2 * p) ^ 2 by ring, Real.sqrt_sq_eq_abs,
    mul_assoc (bernoulliStdDev (dkwmRho ε)), sign_mul_abs]

/-- Strict positivity `0 < dkwmPhi0 p ε` for `p ∈ [0, 1)` and `0 < ε`. -/
theorem dkwmPhi0_pos {p ε : ℝ} (hp : p ∈ Set.Ico 0 1) (hε : 0 < ε) : 0 < dkwmPhi0 p ε := by
  have hρ := dkwmRho_mem_Ioo hε
  have hs_pos : 0 < bernoulliStdDev (dkwmRho ε) := bernoulliStdDev_pos hρ
  rcases hp.1.eq_or_lt with rfl | hp0
  · rw [dkwmPhi0_zero_left hε.le]; positivity
  · rw [dkwmPhi0_def, sq_bernoulliStdDev ⟨hp0.le, hp.2.le⟩]
    have hp_prod : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp.2)
    have hrad_gt : (bernoulliStdDev (dkwmRho ε) * (2 * p - 1)) ^ 2 <
        4 * (p * (1 - p)) * dkwmRho ε ^ 2 + bernoulliStdDev (dkwmRho ε) ^ 2 := by
      have hle1 : (2 * p - 1) ^ 2 ≤ 1 := by nlinarith [hp0, hp.2]
      have hsq_le : (bernoulliStdDev (dkwmRho ε) * (2 * p - 1)) ^ 2 ≤
          bernoulliStdDev (dkwmRho ε) ^ 2 := by
        nlinarith [hle1, sq_nonneg (bernoulliStdDev (dkwmRho ε))]
      have hpos_term : 0 < 4 * (p * (1 - p)) * dkwmRho ε ^ 2 := by
        positivity [hρ.1]
      linarith
    have hlt_sqrt : bernoulliStdDev (dkwmRho ε) * (2 * p - 1) <
        √(4 * (p * (1 - p)) * dkwmRho ε ^ 2 + bernoulliStdDev (dkwmRho ε) ^ 2) := by
      rcases le_or_gt (bernoulliStdDev (dkwmRho ε) * (2 * p - 1)) 0 with hle | hgt
      · exact hle.trans_lt (Real.sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg _) hrad_gt))
      · exact (Real.lt_sqrt hgt.le).mpr hrad_gt
    linarith

/-- Nonnegativity `0 ≤ dkwmPhi0 p ε` for `p ∈ [0, 1]` and `0 ≤ ε`. -/
theorem dkwmPhi0_nonneg {p ε : ℝ} (hp : p ∈ Set.Icc 0 1) (hε : 0 ≤ ε) : 0 ≤ dkwmPhi0 p ε := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · rw [dkwmPhi0_def, dkwmRho_zero, bernoulliStdDev_one, zero_mul, add_zero]
    exact Real.sqrt_nonneg _
  · rcases hp.2.eq_or_lt with rfl | hp1
    · exact (dkwmPhi0_one_left hε).ge
    · exact (dkwmPhi0_pos ⟨hp.1, hp1⟩ hε_pos).le

private lemma dkwmPhi0_radicand_eq {p ε : ℝ} (hp : p ∈ Set.Icc 0 1) (hε : 0 ≤ ε) :
    4 * bernoulliStdDev p ^ 2 * dkwmRho ε ^ 2 + bernoulliStdDev (dkwmRho ε) ^ 2 =
      dkwmRho ε - dkwmRho ε ^ 2 * (1 - 2 * p) ^ 2 := by
  rw [sq_bernoulliStdDev hp, sq_bernoulliStdDev (dkwmRho_mem_Icc hε)]
  ring

/-- Upper bound `dkwmPhi0 p ε ≤ 1` for all `p ∈ [0, 1]` and `0 < ε`. -/
theorem dkwmPhi0_le_one {p ε : ℝ} (hp : p ∈ Set.Icc 0 1) (hε : 0 < ε) : dkwmPhi0 p ε ≤ 1 := by
  set ρ := dkwmRho ε
  set s := bernoulliStdDev ρ
  set u := 1 - 2 * p
  have hρ := dkwmRho_mem_Ioo hε
  have hs_sq : s ^ 2 = ρ * (1 - ρ) := sq_bernoulliStdDev ⟨hρ.1.le, hρ.2.le⟩
  have hs_le : s ≤ 1 / 2 := by
    have h4 : s ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hs_sq, sq_nonneg (ρ - 1 / 2)]
    nlinarith [bernoulliStdDev_nonneg ρ, h4]
  have hu_le : u ≤ 1 := by dsimp [u]; linarith [hp.1]
  have h1su : 0 ≤ 1 - s * u := by nlinarith [bernoulliStdDev_nonneg ρ, hs_le, hu_le]
  have hid : ρ * ((1 - s * u) ^ 2 - (ρ - ρ ^ 2 * u ^ 2)) = (s - ρ * u) ^ 2 := by
    calc ρ * ((1 - s * u) ^ 2 - (ρ - ρ ^ 2 * u ^ 2))
        = ρ * (1 - ρ) + (-2 * ρ * s * u + ρ * s ^ 2 * u ^ 2 + ρ ^ 3 * u ^ 2) := by ring
      _ = s ^ 2 + (-2 * ρ * s * u + ρ * (ρ * (1 - ρ)) * u ^ 2 + ρ ^ 3 * u ^ 2) := by rw [hs_sq]
      _ = (s - ρ * u) ^ 2 := by ring
  have hrad_le : ρ - ρ ^ 2 * u ^ 2 ≤ (1 - s * u) ^ 2 := by
    have hprod_nn : 0 ≤ ρ * ((1 - s * u) ^ 2 - (ρ - ρ ^ 2 * u ^ 2)) :=
      hid ▸ sq_nonneg (s - ρ * u)
    linarith [nonneg_of_mul_nonneg_right hprod_nn hρ.1]
  rw [dkwmPhi0_def, dkwmPhi0_radicand_eq hp hε.le]
  linarith [Real.sqrt_le_iff.mpr ⟨h1su, hrad_le⟩]

/-- For `0 < ε` and `ε ≤ 9 / 2`, the maximizer `p_⋆ = (1 - σ(ρ_ε) / ρ_ε) / 2` lies in
`[0, 1 / 2]`. -/
theorem dkwmPhi0_argmax_mem_Icc {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 9 / 2) :
    (1 - bernoulliStdDev (dkwmRho ε) / dkwmRho ε) / 2 ∈ Set.Icc 0 (1 / 2) := by
  have hρ := dkwmRho_mem_Ioo hε0
  have hdiv_pos : 0 < bernoulliStdDev (dkwmRho ε) / dkwmRho ε :=
    div_pos (bernoulliStdDev_pos hρ) hρ.1
  have hdiv_le : bernoulliStdDev (dkwmRho ε) / dkwmRho ε ≤ 1 := by
    rw [div_bernoulliStdDev_dkwmRho hε0.le]
    exact Real.sqrt_le_one.mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- For `0 < ε` and `ε ≤ 9 / 2`, `dkwmPhi0` attains the value `1` at
`p_⋆ = (1 - σ(ρ_ε) / ρ_ε) / 2`. -/
theorem dkwmPhi0_argmax_eq_one {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 9 / 2) :
    dkwmPhi0 ((1 - bernoulliStdDev (dkwmRho ε) / dkwmRho ε) / 2) ε = 1 := by
  set pStar := (1 - bernoulliStdDev (dkwmRho ε) / dkwmRho ε) / 2
  have hp_half := dkwmPhi0_argmax_mem_Icc hε0 hε
  have hp_mem : pStar ∈ Set.Icc 0 1 := ⟨hp_half.1, hp_half.2.trans (by norm_num)⟩
  have hρ := dkwmRho_mem_Ioo hε0
  have hs_sq := sq_bernoulliStdDev ⟨hρ.1.le, hρ.2.le⟩
  have hu : 1 - 2 * pStar = bernoulliStdDev (dkwmRho ε) / dkwmRho ε := by dsimp [pStar]; ring
  rw [dkwmPhi0_def, dkwmPhi0_radicand_eq hp_mem hε0.le, hu]
  have hrad : dkwmRho ε - dkwmRho ε ^ 2 * (bernoulliStdDev (dkwmRho ε) / dkwmRho ε) ^ 2 =
      dkwmRho ε ^ 2 := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hρ.1.ne'), hs_sq]; ring
  rw [hrad, Real.sqrt_sq hρ.1.le]
  calc dkwmRho ε + bernoulliStdDev (dkwmRho ε) * (bernoulliStdDev (dkwmRho ε) / dkwmRho ε)
      = dkwmRho ε + bernoulliStdDev (dkwmRho ε) ^ 2 / dkwmRho ε := by ring
    _ = dkwmRho ε + dkwmRho ε * (1 - dkwmRho ε) / dkwmRho ε := by rw [hs_sq]
    _ = 1 := by field_simp [hρ.1.ne']; ring

/-- Characterization of the unit-value locus of `dkwmPhi0` on `[0, 1]` for `0 < ε`:
`dkwmPhi0 p ε = 1 ↔ 1 - 2 * p = σ(ρ_ε) / ρ_ε`. -/
theorem dkwmPhi0_eq_one_iff {p ε : ℝ} (hp : p ∈ Set.Icc 0 1) (hε : 0 < ε) :
    dkwmPhi0 p ε = 1 ↔ 1 - 2 * p = bernoulliStdDev (dkwmRho ε) / dkwmRho ε := by
  set ρ := dkwmRho ε
  set s := bernoulliStdDev ρ
  set u := 1 - 2 * p
  have hρ := dkwmRho_mem_Ioo hε
  have hs_sq : s ^ 2 = ρ * (1 - ρ) := sq_bernoulliStdDev ⟨hρ.1.le, hρ.2.le⟩
  refine ⟨fun heq ↦ ?_, fun hu_eq ↦ ?_⟩
  · rw [dkwmPhi0_def, dkwmPhi0_radicand_eq hp hε.le] at heq
    have hsqrt_eq : √(ρ - ρ ^ 2 * u ^ 2) = 1 - s * u := by linarith
    have hrad_nn : 0 ≤ ρ - ρ ^ 2 * u ^ 2 := by
      rw [← dkwmPhi0_radicand_eq hp hε.le]; positivity
    have hsq_eq : ρ - ρ ^ 2 * u ^ 2 = (1 - s * u) ^ 2 := by
      rw [← hsqrt_eq, Real.sq_sqrt hrad_nn]
    have hid : (s - ρ * u) ^ 2 = 0 := by
      calc (s - ρ * u) ^ 2
          = s ^ 2 - 2 * ρ * s * u + ρ ^ 2 * u ^ 2 := by ring
        _ = ρ * (1 - ρ) - 2 * ρ * s * u + ρ ^ 2 * u ^ 2 := by rw [hs_sq]
        _ = ρ * ((1 - s * u) ^ 2 - (ρ - ρ ^ 2 * u ^ 2)) - ρ * s ^ 2 * u ^ 2 +
              ρ * (ρ * (1 - ρ)) * u ^ 2 := by ring
        _ = ρ * ((1 - s * u) ^ 2 - (ρ - ρ ^ 2 * u ^ 2)) := by rw [hs_sq]; ring
        _ = 0 := by rw [hsq_eq, sub_self, mul_zero]
    have hsub : s - ρ * u = 0 := sq_eq_zero_iff.mp hid
    rw [eq_div_iff hρ.1.ne', mul_comm]
    linarith
  · have hp_eq : p = (1 - s / ρ) / 2 := by dsimp [u] at hu_eq; linarith
    have hε_le : ε ≤ 9 / 2 := by
      have hu_le1 : s / ρ ≤ 1 := by rw [← hu_eq]; dsimp [u]; linarith [hp.1]
      have hsq_le : (s / ρ) ^ 2 ≤ 1 := by
        nlinarith [hu_le1, div_nonneg (bernoulliStdDev_nonneg ρ) hρ.1.le]
      rw [sq_div_bernoulliStdDev_dkwmRho hε.le] at hsq_le
      linarith
    rw [hp_eq]
    exact dkwmPhi0_argmax_eq_one hε hε_le

/-- For `0 < ε` and `ε ≤ 9 / 2`, the supremum of `dkwmPhi0 · ε` over `[0, 1]` equals `1`. -/
theorem sSup_image_dkwmPhi0_Icc {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 9 / 2) :
    sSup ((fun p ↦ dkwmPhi0 p ε) '' Set.Icc 0 1) = 1 := by
  have hp_half := dkwmPhi0_argmax_mem_Icc hε0 hε
  have hp_mem : (1 - bernoulliStdDev (dkwmRho ε) / dkwmRho ε) / 2 ∈ Set.Icc 0 1 :=
    ⟨hp_half.1, hp_half.2.trans (by norm_num)⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro y ⟨p, hp, rfl⟩
    exact dkwmPhi0_le_one hp hε0
  · calc (1 : ℝ) = dkwmPhi0 ((1 - bernoulliStdDev (dkwmRho ε) / dkwmRho ε) / 2) ε :=
          (dkwmPhi0_argmax_eq_one hε0 hε).symm
      _ ≤ sSup ((fun p ↦ dkwmPhi0 p ε) '' Set.Icc 0 1) := by
          refine le_csSup ⟨1, ?_⟩ (Set.mem_image_of_mem _ hp_mem)
          rintro y ⟨p, hp, rfl⟩
          exact dkwmPhi0_le_one hp hε0

/-- Continuity of `p ↦ dkwmPhi0 p ε` on `ℝ` for every `ε : ℝ`. -/
@[fun_prop]
theorem continuous_dkwmPhi0_fst (ε : ℝ) : Continuous (fun p ↦ dkwmPhi0 p ε) := by
  rw [funext fun p ↦ dkwmPhi0_def p ε]
  exact (Real.continuous_sqrt.comp
    (((continuous_const.mul (continuous_bernoulliStdDev.pow 2)).mul continuous_const).add
      continuous_const)).add
    (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id)))

/-- Continuity of `p ↦ dkwmPhi0 p ε` on `[0, 1]` for every `ε : ℝ`. -/
theorem continuousOn_dkwmPhi0_fst (ε : ℝ) :
    ContinuousOn (fun p ↦ dkwmPhi0 p ε) (Set.Icc 0 1) :=
  (continuous_dkwmPhi0_fst ε).continuousOn

private lemma rad_pos_of_mem_Icc {p ε : ℝ} (hp : p ∈ Set.Icc 0 1) (hε : 0 < ε) :
    0 < dkwmRho ε - dkwmRho ε ^ 2 * (1 - 2 * p) ^ 2 := by
  rw [← dkwmPhi0_radicand_eq hp hε.le]
  have h1 : 0 < bernoulliStdDev (dkwmRho ε) := bernoulliStdDev_pos (dkwmRho_mem_Ioo hε)
  positivity

private lemma hasDerivAt_dkwmPhi0_fst {p ε : ℝ} (hp : p ∈ Set.Ioo 0 1) (hε : 0 < ε) :
    HasDerivAt (fun x ↦ dkwmPhi0 x ε)
      (2 * dkwmRho ε ^ 2 * (1 - 2 * p) / √(dkwmRho ε - dkwmRho ε ^ 2 * (1 - 2 * p) ^ 2) -
        2 * bernoulliStdDev (dkwmRho ε)) p := by
  set ρ := dkwmRho ε
  set s := bernoulliStdDev ρ
  have hrad_pos : 0 < ρ - ρ ^ 2 * (1 - 2 * p) ^ 2 :=
    rad_pos_of_mem_Icc ⟨hp.1.le, hp.2.le⟩ hε
  let G : ℝ → ℝ := fun x ↦ √(ρ - ρ ^ 2 * (1 - 2 * x) ^ 2) + s * (1 - 2 * x)
  have hd_lin : HasDerivAt (fun x ↦ 1 - 2 * x) (-2) p :=
    (((hasDerivAt_id p).const_mul 2).const_sub 1).congr_deriv (by ring)
  have hd_sq : HasDerivAt (fun x ↦ (1 - 2 * x) ^ 2) (-4 * (1 - 2 * p)) p :=
    (hd_lin.pow 2).congr_deriv (by ring)
  have hd_rad : HasDerivAt (fun x ↦ ρ - ρ ^ 2 * (1 - 2 * x) ^ 2)
      (4 * ρ ^ 2 * (1 - 2 * p)) p :=
    ((hd_sq.const_mul (ρ ^ 2)).const_sub ρ).congr_deriv (by ring)
  have hd_sqrt : HasDerivAt (fun x ↦ √(ρ - ρ ^ 2 * (1 - 2 * x) ^ 2))
      (2 * ρ ^ 2 * (1 - 2 * p) / √(ρ - ρ ^ 2 * (1 - 2 * p) ^ 2)) p :=
    ((Real.hasDerivAt_sqrt hrad_pos.ne').comp p hd_rad).congr_deriv
      (by field_simp [(Real.sqrt_pos.mpr hrad_pos).ne']; ring)
  have hd_G : HasDerivAt G
      (2 * ρ ^ 2 * (1 - 2 * p) / √(ρ - ρ ^ 2 * (1 - 2 * p) ^ 2) - 2 * s) p :=
    (hd_sqrt.fun_add (hd_lin.const_mul s)).congr_deriv (by ring)
  refine hd_G.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hp] with x hx
  dsimp [G]
  rw [dkwmPhi0_def, dkwmPhi0_radicand_eq ⟨hx.1.le, hx.2.le⟩ hε.le]

private lemma strictAntiOn_derivFormula_dkwmPhi0 {ε : ℝ} (hε : 0 < ε) :
    StrictAntiOn
      (fun p ↦ 2 * dkwmRho ε ^ 2 * (1 - 2 * p) /
        √(dkwmRho ε - dkwmRho ε ^ 2 * (1 - 2 * p) ^ 2) - 2 * bernoulliStdDev (dkwmRho ε))
      (Set.Ioo 0 1) := by
  set ρ := dkwmRho ε
  have hρ := dkwmRho_mem_Ioo hε
  let D : ℝ → ℝ := fun p ↦ 2 * ρ ^ 2 * (1 - 2 * p) / √(ρ - ρ ^ 2 * (1 - 2 * p) ^ 2) -
    2 * bernoulliStdDev ρ
  have hD_deriv : ∀ p ∈ Set.Ioo 0 1,
      HasDerivAt D (-4 * ρ ^ 3 / (√(ρ - ρ ^ 2 * (1 - 2 * p) ^ 2)) ^ 3) p := by
    intro p hp
    have hrad_pos : 0 < ρ - ρ ^ 2 * (1 - 2 * p) ^ 2 :=
      rad_pos_of_mem_Icc ⟨hp.1.le, hp.2.le⟩ hε
    set S := √(ρ - ρ ^ 2 * (1 - 2 * p) ^ 2)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hrad_pos
    have hS2 : S ^ 2 = ρ - ρ ^ 2 * (1 - 2 * p) ^ 2 := Real.sq_sqrt hrad_pos.le
    have hd_lin : HasDerivAt (fun x ↦ 1 - 2 * x) (-2) p :=
      (((hasDerivAt_id p).const_mul 2).const_sub 1).congr_deriv (by ring)
    have hd_num : HasDerivAt (fun x ↦ 2 * ρ ^ 2 * (1 - 2 * x)) (-4 * ρ ^ 2) p :=
      (hd_lin.const_mul (2 * ρ ^ 2)).congr_deriv (by ring)
    have hd_sq : HasDerivAt (fun x ↦ (1 - 2 * x) ^ 2) (-4 * (1 - 2 * p)) p :=
      (hd_lin.pow 2).congr_deriv (by ring)
    have hd_rad : HasDerivAt (fun x ↦ ρ - ρ ^ 2 * (1 - 2 * x) ^ 2)
        (4 * ρ ^ 2 * (1 - 2 * p)) p :=
      ((hd_sq.const_mul (ρ ^ 2)).const_sub ρ).congr_deriv (by ring)
    have hd_den : HasDerivAt (fun x ↦ √(ρ - ρ ^ 2 * (1 - 2 * x) ^ 2))
        (2 * ρ ^ 2 * (1 - 2 * p) / S) p :=
      ((Real.hasDerivAt_sqrt hrad_pos.ne').comp p hd_rad).congr_deriv
        (by dsimp [S]; field_simp [(Real.sqrt_pos.mpr hrad_pos).ne']; ring)
    refine ((hd_num.fun_div hd_den hS_pos.ne').sub_const (2 * bernoulliStdDev ρ)).congr_deriv ?_
    have hnum_id : (-4 * ρ ^ 2 * S ^ 2 - 4 * ρ ^ 4 * (1 - 2 * p) ^ 2) = -4 * ρ ^ 3 := by
      rw [hS2]; ring
    calc (-4 * ρ ^ 2 * S - 2 * ρ ^ 2 * (1 - 2 * p) * (2 * ρ ^ 2 * (1 - 2 * p) / S)) / S ^ 2
        = (-4 * ρ ^ 2 * S ^ 2 - 4 * ρ ^ 4 * (1 - 2 * p) ^ 2) / S ^ 3 := by
            field_simp [hS_pos.ne']; ring
      _ = -4 * ρ ^ 3 / S ^ 3 := by rw [hnum_id]
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun p hp ↦ (hD_deriv p hp).continuousAt.continuousWithinAt) fun p hp ↦ ?_
  rw [interior_Ioo] at hp
  rw [(hD_deriv p hp).deriv]
  have hrad_pos : 0 < ρ - ρ ^ 2 * (1 - 2 * p) ^ 2 :=
    rad_pos_of_mem_Icc ⟨hp.1.le, hp.2.le⟩ hε
  have hsqrt_pos : 0 < √(ρ - ρ ^ 2 * (1 - 2 * p) ^ 2) := Real.sqrt_pos.mpr hrad_pos
  exact div_neg_of_neg_of_pos (by nlinarith [pow_pos hρ.1 3]) (pow_pos hsqrt_pos 3)

/-- Strict concavity of `p ↦ dkwmPhi0 p ε` on `[0, 1]` for every `0 < ε`. -/
theorem strictConcaveOn_dkwmPhi0_fst {ε : ℝ} (hε : 0 < ε) :
    StrictConcaveOn ℝ (Set.Icc 0 1) (fun p ↦ dkwmPhi0 p ε) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1) (continuousOn_dkwmPhi0_fst ε) ?_
  rw [interior_Icc]
  exact (strictAntiOn_derivFormula_dkwmPhi0 hε).congr fun p hp ↦
    ((hasDerivAt_dkwmPhi0_fst hp hε).deriv).symm

private lemma deriv_dkwmPhi0_pos_of_lt {p ε : ℝ} (hp : p ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (hlt : 2 * p < 1 - bernoulliStdDev (dkwmRho ε) / dkwmRho ε) :
    0 < deriv (fun x ↦ dkwmPhi0 x ε) p := by
  rw [(hasDerivAt_dkwmPhi0_fst hp hε).deriv]
  set ρ := dkwmRho ε
  set s := bernoulliStdDev ρ
  set u := 1 - 2 * p
  have hρ := dkwmRho_mem_Ioo hε
  have hs_pos : 0 < s := bernoulliStdDev_pos hρ
  have hs_sq : s ^ 2 = ρ * (1 - ρ) := sq_bernoulliStdDev ⟨hρ.1.le, hρ.2.le⟩
  have hrad_pos : 0 < ρ - ρ ^ 2 * u ^ 2 := rad_pos_of_mem_Icc ⟨hp.1.le, hp.2.le⟩ hε
  have hsqrt_pos : 0 < √(ρ - ρ ^ 2 * u ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hu_gt : s / ρ < u := by dsimp [u]; linarith
  have hru_gt : s < ρ * u := by linarith [(div_lt_iff₀ hρ.1).mp hu_gt]
  have hsq_gt : s ^ 2 * (ρ - ρ ^ 2 * u ^ 2) < (ρ ^ 2 * u) ^ 2 := by
    have hdiff : (ρ ^ 2 * u) ^ 2 - s ^ 2 * (ρ - ρ ^ 2 * u ^ 2) =
        ρ * ((ρ * u) ^ 2 - s ^ 2) := by
      calc (ρ ^ 2 * u) ^ 2 - s ^ 2 * (ρ - ρ ^ 2 * u ^ 2)
          = ρ ^ 4 * u ^ 2 - s ^ 2 * ρ + (ρ * (1 - ρ)) * ρ ^ 2 * u ^ 2 := by rw [← hs_sq]; ring
        _ = ρ * ((ρ * u) ^ 2 - s ^ 2) := by rw [hs_sq]; ring
    have hsq_u : s ^ 2 < (ρ * u) ^ 2 := by nlinarith [hs_pos, hru_gt]
    linarith [hdiff, mul_pos hρ.1 (sub_pos.mpr hsq_u)]
  have hlt_num : s * √(ρ - ρ ^ 2 * u ^ 2) < ρ ^ 2 * u := by
    have hsq_lhs : (s * √(ρ - ρ ^ 2 * u ^ 2)) ^ 2 = s ^ 2 * (ρ - ρ ^ 2 * u ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hrad_pos.le]
    nlinarith [hsq_gt, hsq_lhs, mul_pos hs_pos hsqrt_pos, mul_pos hρ.1 (hs_pos.trans hru_gt)]
  have hdiv_gt : 2 * s < 2 * ρ ^ 2 * u / √(ρ - ρ ^ 2 * u ^ 2) := by
    rw [lt_div_iff₀ hsqrt_pos]; linarith
  linarith

private lemma deriv_dkwmPhi0_neg_of_gt {p ε : ℝ} (hp : p ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (hgt : 1 - bernoulliStdDev (dkwmRho ε) / dkwmRho ε < 2 * p) :
    deriv (fun x ↦ dkwmPhi0 x ε) p < 0 := by
  rw [(hasDerivAt_dkwmPhi0_fst hp hε).deriv]
  set ρ := dkwmRho ε
  set s := bernoulliStdDev ρ
  set u := 1 - 2 * p
  have hρ := dkwmRho_mem_Ioo hε
  have hs_pos : 0 < s := bernoulliStdDev_pos hρ
  have hs_sq : s ^ 2 = ρ * (1 - ρ) := sq_bernoulliStdDev ⟨hρ.1.le, hρ.2.le⟩
  have hrad_pos : 0 < ρ - ρ ^ 2 * u ^ 2 := rad_pos_of_mem_Icc ⟨hp.1.le, hp.2.le⟩ hε
  have hsqrt_pos : 0 < √(ρ - ρ ^ 2 * u ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hu_lt : u < s / ρ := by dsimp [u]; linarith
  have hlt_num : ρ ^ 2 * u < s * √(ρ - ρ ^ 2 * u ^ 2) := by
    rcases le_or_gt u 0 with hu_np | hu_pos
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ρ) hu_np).trans_lt (mul_pos hs_pos hsqrt_pos)
    · have hru_lt : ρ * u < s := by
        have h1 := mul_lt_mul_of_pos_left hu_lt hρ.1
        rwa [mul_div_cancel₀ _ hρ.1.ne'] at h1
      have hsq_lt : (ρ ^ 2 * u) ^ 2 < (s * √(ρ - ρ ^ 2 * u ^ 2)) ^ 2 := by
        rw [mul_pow s, Real.sq_sqrt hrad_pos.le]
        have hdiff : s ^ 2 * (ρ - ρ ^ 2 * u ^ 2) - (ρ ^ 2 * u) ^ 2 =
            ρ * (s ^ 2 - (ρ * u) ^ 2) := by
          calc s ^ 2 * (ρ - ρ ^ 2 * u ^ 2) - (ρ ^ 2 * u) ^ 2
              = s ^ 2 * ρ - (ρ * (1 - ρ)) * ρ ^ 2 * u ^ 2 - ρ ^ 4 * u ^ 2 := by rw [← hs_sq]; ring
            _ = ρ * (s ^ 2 - (ρ * u) ^ 2) := by rw [hs_sq]; ring
        have hsq_u : (ρ * u) ^ 2 < s ^ 2 := by nlinarith [mul_pos hρ.1 hu_pos, hru_lt]
        linarith [hdiff, mul_pos hρ.1 (sub_pos.mpr hsq_u)]
      nlinarith [hsq_lt, mul_pos hs_pos hsqrt_pos, mul_pos (sq_pos_of_pos hρ.1) hu_pos]
  have hdiv_lt : 2 * ρ ^ 2 * u / √(ρ - ρ ^ 2 * u ^ 2) < 2 * s := by
    rw [div_lt_iff₀ hsqrt_pos]; linarith
  linarith

/-- Strict monotonicity of `p ↦ dkwmPhi0 p ε` on
`{p ∈ [0, 1] | 2 * p ≤ 1 - σ(ρ_ε) / ρ_ε}` for `0 < ε`. -/
theorem strictMonoOn_dkwmPhi0_fst {ε : ℝ} (hε : 0 < ε) :
    StrictMonoOn (fun p ↦ dkwmPhi0 p ε)
      {p ∈ Set.Icc 0 1 | 2 * p ≤ 1 - bernoulliStdDev (dkwmRho ε) / dkwmRho ε} := by
  intro p₁ hp₁ p₂ hp₂ h12
  refine strictMonoOn_of_deriv_pos (convex_Icc p₁ p₂) (continuous_dkwmPhi0_fst ε).continuousOn
    (fun x hx ↦ ?_) (Set.left_mem_Icc.mpr h12.le) (Set.right_mem_Icc.mpr h12.le) h12
  rw [interior_Icc] at hx
  exact deriv_dkwmPhi0_pos_of_lt ⟨hp₁.1.1.trans_lt hx.1, hx.2.trans_le hp₂.1.2⟩ hε
    (by linarith [hx.2, hp₂.2])

/-- Strict antitonicity of `p ↦ dkwmPhi0 p ε` on
`{p ∈ [0, 1] | 1 - σ(ρ_ε) / ρ_ε ≤ 2 * p}` for `0 < ε`. -/
theorem strictAntiOn_dkwmPhi0_fst {ε : ℝ} (hε : 0 < ε) :
    StrictAntiOn (fun p ↦ dkwmPhi0 p ε)
      {p ∈ Set.Icc 0 1 | 1 - bernoulliStdDev (dkwmRho ε) / dkwmRho ε ≤ 2 * p} := by
  intro p₁ hp₁ p₂ hp₂ h12
  refine strictAntiOn_of_deriv_neg (convex_Icc p₁ p₂) (continuous_dkwmPhi0_fst ε).continuousOn
    (fun x hx ↦ ?_) (Set.left_mem_Icc.mpr h12.le) (Set.right_mem_Icc.mpr h12.le) h12
  rw [interior_Icc] at hx
  exact deriv_dkwmPhi0_neg_of_gt ⟨hp₁.1.1.trans_lt hx.1, hx.2.trans_le hp₂.1.2⟩ hε
    (by linarith [hx.1, hp₁.2])

/-- Right-hand limit `lim_{ε → 0⁺} dkwmPhi0 p ε = 2 * σ(p)` for `p ∈ [0, 1]`. -/
theorem tendsto_dkwmPhi0_nhdsWithin_zero {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    Tendsto (fun ε ↦ dkwmPhi0 p ε) (𝓝[>] 0) (𝓝 (2 * bernoulliStdDev p)) := by
  have hrad : Tendsto
      (fun ε ↦ 4 * (p * (1 - p)) * dkwmRho ε ^ 2 + bernoulliStdDev (dkwmRho ε) ^ 2)
      (𝓝[>] 0) (𝓝 ((2 * bernoulliStdDev p) ^ 2)) := by
    have h1 := ((tendsto_const_nhds (x := 4 * (p * (1 - p)))).mul
      (tendsto_dkwmRho_nhdsWithin_zero.pow 2)).add
      (tendsto_bernoulliStdDev_dkwmRho_nhdsWithin_zero.pow 2)
    have htarget : 4 * (p * (1 - p)) * (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 =
        (2 * bernoulliStdDev p) ^ 2 := by
      rw [mul_pow, sq_bernoulliStdDev hp]; ring
    rwa [htarget] at h1
  have hmain := ((Real.continuous_sqrt.tendsto _).comp hrad).add
    (tendsto_bernoulliStdDev_dkwmRho_nhdsWithin_zero.mul_const (1 - 2 * p))
  rw [Real.sqrt_sq (by positivity [bernoulliStdDev_nonneg p]), zero_mul, add_zero] at hmain
  exact hmain.congr fun ε ↦ by
    dsimp only [Function.comp_apply]
    rw [dkwmPhi0_def, sq_bernoulliStdDev hp]

end PointwiseBound

/-! ### 3. Massart Rational Binary KL Lower Bound and Pointwise Modulus Dominance -/

section MassartDominance

/-- Shifted Massart rational binary KL lower bound
`h_m(p, η) = η ^ 2 / (2 * (p + η / 3) * (1 - p - η / 3))`. -/
noncomputable def massartShiftedKLBound (p η : ℝ) : ℝ :=
  η ^ 2 / (2 * (p + η / 3) * (1 - p - η / 3))

/-- Definitional formula for `massartShiftedKLBound`. -/
theorem massartShiftedKLBound_def (p η : ℝ) :
    massartShiftedKLBound p η = η ^ 2 / (2 * (p + η / 3) * (1 - p - η / 3)) := by rfl

@[simp, grind =]
theorem massartShiftedKLBound_zero_right (p : ℝ) : massartShiftedKLBound p 0 = 0 := by
  simp [massartShiftedKLBound_def]

/-- Bridge between `massartShiftedKLBound p η` and `InformationTheory.massartKLBound (p + η) p`. -/
theorem massartShiftedKLBound_eq_massartKLBound (p η : ℝ) :
    massartShiftedKLBound p η = InformationTheory.massartKLBound (p + η) p := by
  rw [massartShiftedKLBound_def, InformationTheory.massartKLBound_def]
  congr 1 <;> ring

/-- Shifted Massart rational lower bound on binary KL divergence: for `p ∈ (0, 1)` and
`η ∈ [0, 1 - p]`, `massartShiftedKLBound p η ≤ binaryKLDiv (p + η) p`. -/
theorem dudley_massart_kl_lower_bound {p η : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hη : η ∈ Set.Icc 0 (1 - p)) :
    massartShiftedKLBound p η ≤ InformationTheory.binaryKLDiv (p + η) p := by
  rw [massartShiftedKLBound_eq_massartKLBound]
  exact InformationTheory.massartKLBound_le_binaryKLDiv
    ⟨by linarith [hp.1, hη.1], by linarith [hη.2]⟩ hp

/-- Strict shifted Massart rational lower bound on binary KL divergence: for `p ∈ (0, 1)` and
`η ∈ (0, 1 - p]`, `massartShiftedKLBound p η < binaryKLDiv (p + η) p`. -/
theorem dudley_massart_kl_strict_lower_bound {p η : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hη : η ∈ Set.Ioc 0 (1 - p)) :
    massartShiftedKLBound p η < InformationTheory.binaryKLDiv (p + η) p := by
  rw [massartShiftedKLBound_eq_massartKLBound]
  exact InformationTheory.massartKLBound_lt_binaryKLDiv
    ⟨by linarith [hp.1, hη.1], by linarith [hη.2]⟩ hp (by linarith [hη.1])

private lemma dkwmPhi0_mul_sqrt_eq {p ε : ℝ} (hp : p ∈ Set.Icc 0 1) (hε : 0 < ε) :
    dkwmPhi0 p ε * √(ε / 2) =
      3 * (√(ε * (ε + 18 * (p * (1 - p)))) + ε * (1 - 2 * p)) / (9 + 2 * ε) := by
  have hden_pos : 0 < 9 + 2 * ε := by linarith
  have hρ := dkwmRho_mem_Ioo hε
  have hs_eq : bernoulliStdDev (dkwmRho ε) = 3 * √(2 * ε) / (9 + 2 * ε) := by
    have hsq : bernoulliStdDev (dkwmRho ε) ^ 2 = (3 * √(2 * ε) / (9 + 2 * ε)) ^ 2 := by
      rw [sq_bernoulliStdDev ⟨hρ.1.le, hρ.2.le⟩, dkwmRho_def, div_pow, mul_pow,
        Real.sq_sqrt (by positivity)]
      field_simp [hden_pos.ne']
      ring
    rw [← Real.sqrt_sq (bernoulliStdDev_nonneg _), hsq, Real.sqrt_sq (by positivity)]
  have hrad_eq :
      √(4 * bernoulliStdDev p ^ 2 * dkwmRho ε ^ 2 + bernoulliStdDev (dkwmRho ε) ^ 2) =
        3 * √(2 * (ε + 18 * (p * (1 - p)))) / (9 + 2 * ε) := by
    have hp_nn : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
    have hsq : 4 * bernoulliStdDev p ^ 2 * dkwmRho ε ^ 2 + bernoulliStdDev (dkwmRho ε) ^ 2 =
        (3 * √(2 * (ε + 18 * (p * (1 - p)))) / (9 + 2 * ε)) ^ 2 := by
      have hrhs : (3 * √(2 * (ε + 18 * (p * (1 - p)))) / (9 + 2 * ε)) ^ 2 =
          9 * (2 * (ε + 18 * (p * (1 - p)))) / (9 + 2 * ε) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hrhs, sq_bernoulliStdDev hp, sq_bernoulliStdDev ⟨hρ.1.le, hρ.2.le⟩, dkwmRho_def]
      field_simp [hden_pos.ne']
      ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have h1 : √(2 * (ε + 18 * (p * (1 - p)))) * √(ε / 2) = √(ε * (ε + 18 * (p * (1 - p)))) := by
    have hp_nn : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have h2 : √(2 * ε) * √(ε / 2) = ε := by
    rw [← Real.sqrt_mul (by positivity), show 2 * ε * (ε / 2) = ε ^ 2 by ring,
      Real.sqrt_sq hε.le]
  rw [dkwmPhi0_def, hrad_eq, hs_eq, add_mul, div_mul_eq_mul_div, mul_assoc 3, h1,
    mul_assoc, mul_comm (1 - 2 * p), ← mul_assoc (3 * √(2 * ε) / (9 + 2 * ε)),
    div_mul_eq_mul_div, mul_assoc 3, h2]
  ring

/-- Strict pointwise dominance `klModulus p ε < dkwmPhi0 p ε * √(ε / 2)` for `p ∈ [0, 1)` and
`0 < ε`. -/
theorem klModulus_lt_dkwmPhi0_mul_sqrt {p ε : ℝ} (hp : p ∈ Set.Ico 0 1) (hε : 0 < ε) :
    klModulus p ε < dkwmPhi0 p ε * √(ε / 2) := by
  rcases hp.1.eq_or_lt with rfl | hp0
  · rw [klModulus_zero_left]
    exact mul_pos (dkwmPhi0_pos hp hε) (Real.sqrt_pos.mpr (by positivity))
  · have hp_ioo : p ∈ Set.Ioo 0 1 := ⟨hp0, hp.2⟩
    set η := klModulus p ε
    have hη_pos : 0 < η := klModulus_pos hε hp_ioo
    have hη_le : η ≤ 1 - p := klModulus_le_one_sub hp.2.le ε
    have hkl_le : InformationTheory.binaryKLDiv (p + η) p ≤ ε := by
      rcases le_or_gt p (Real.exp (-ε)) with hle | hgt
      · exact (binaryKLDiv_add_klModulus_eq hε.le ⟨hp0, hle⟩).le
      · exact (binaryKLDiv_add_lt_of_exp_neg_lt ⟨hgt, hp.2.le⟩ ⟨hη_pos.le, hη_le⟩).le
    have hmass_lt : massartShiftedKLBound p η < ε :=
      (dudley_massart_kl_strict_lower_bound hp_ioo ⟨hη_pos, hη_le⟩).trans_le hkl_le
    rw [massartShiftedKLBound_def] at hmass_lt
    have hden_pos : 0 < 2 * (p + η / 3) * (1 - p - η / 3) :=
      mul_pos (by linarith) (by linarith)
    have hquad_lt : η ^ 2 < ε * (2 * (p + η / 3) * (1 - p - η / 3)) :=
      (div_lt_iff₀ hden_pos).mp hmass_lt
    have hsq_lt : ((9 + 2 * ε) * η - 3 * ε * (1 - 2 * p)) ^ 2 <
        (3 * √(ε * (ε + 18 * (p * (1 - p))))) ^ 2 := by
      have hp_nn : 0 ≤ p * (1 - p) := mul_nonneg hp0.le (sub_nonneg.mpr hp.2.le)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hid : 9 * (ε * (ε + 18 * (p * (1 - p)))) -
          ((9 + 2 * ε) * η - 3 * ε * (1 - 2 * p)) ^ 2 =
          9 * (9 + 2 * ε) * (ε * (2 * (p + η / 3) * (1 - p - η / 3)) - η ^ 2) := by ring
      nlinarith [hquad_lt, hε, hid]
    have hlin_lt : (9 + 2 * ε) * η - 3 * ε * (1 - 2 * p) <
        3 * √(ε * (ε + 18 * (p * (1 - p)))) := by
      have hrhs_nn : 0 ≤ 3 * √(ε * (ε + 18 * (p * (1 - p)))) := by positivity
      by_contra hge
      push Not at hge
      nlinarith [hsq_lt, hrhs_nn, hge]
    rw [dkwmPhi0_mul_sqrt_eq ⟨hp0.le, hp.2.le⟩ hε, lt_div_iff₀ (by linarith)]
    linarith

/-- Pointwise dominance `klModulus p ε ≤ dkwmPhi0 p ε * √(ε / 2)` for all `p ∈ [0, 1]` and
`0 < ε`. -/
theorem klModulus_le_dkwmPhi0_mul_sqrt {p ε : ℝ} (hp : p ∈ Set.Icc 0 1) (hε : 0 < ε) :
    klModulus p ε ≤ dkwmPhi0 p ε * √(ε / 2) := by
  rcases hp.2.eq_or_lt with rfl | hp1
  · simp [hε.le]
  · exact (klModulus_lt_dkwmPhi0_mul_sqrt ⟨hp.1, hp1⟩ hε).le

end MassartDominance

/-! ### 4. Closed-Form Interval Envelope `dkwmPhiInterval` -/

section IntervalBound

/-- Closed-form interval Massart–Dudley variance envelope `φ(I, ε)` for a real measure `Q`,
subset `I : Set ℝ`, and scale `ε : ℝ`. -/
noncomputable def dkwmPhiInterval (Q : Measure ℝ) (I : Set ℝ) (ε : ℝ) : ℝ :=
  let pMin := sInf (cdf Q '' I)
  let pMax := sSup (cdf Q '' I)
  let c := 1 - bernoulliStdDev (dkwmRho ε) / dkwmRho ε
  if 2 * pMax < c then
    dkwmPhi0 pMax ε
  else if 2 * pMin ≤ c ∧ c ≤ 2 * pMax then
    1
  else
    dkwmPhi0 pMin ε

/-- Definitional formula for `dkwmPhiInterval`. -/
theorem dkwmPhiInterval_def (Q : Measure ℝ) (I : Set ℝ) (ε : ℝ) :
    dkwmPhiInterval Q I ε =
      let pMin := sInf (cdf Q '' I)
      let pMax := sSup (cdf Q '' I)
      let c := 1 - bernoulliStdDev (dkwmRho ε) / dkwmRho ε
      if 2 * pMax < c then
        dkwmPhi0 pMax ε
      else if 2 * pMin ≤ c ∧ c ≤ 2 * pMax then
        1
      else
        dkwmPhi0 pMin ε := by rfl

private lemma cdf_image_bounds {Q : Measure ℝ} [IsProbabilityMeasure Q] {I : Set ℝ}
    (hI_ne : I.Nonempty) :
    0 ≤ sInf (cdf Q '' I) ∧ sInf (cdf Q '' I) ≤ sSup (cdf Q '' I) ∧
      sSup (cdf Q '' I) ≤ 1 := by
  rcases hI_ne with ⟨t₀, ht₀⟩
  have himg_ne : (cdf Q '' I).Nonempty := ⟨cdf Q t₀, Set.mem_image_of_mem _ ht₀⟩
  have hmem_Icc : ∀ p ∈ cdf Q '' I, p ∈ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨t, _, rfl⟩
    rw [cdf_eq_real]
    exact ⟨measureReal_nonneg, probReal_univ (μ := Q) ▸ measureReal_mono (Set.subset_univ _)⟩
  have hbdd_below : BddBelow (cdf Q '' I) := ⟨0, fun p hp ↦ (hmem_Icc p hp).1⟩
  have hbdd_above : BddAbove (cdf Q '' I) := ⟨1, fun p hp ↦ (hmem_Icc p hp).2⟩
  exact ⟨le_csInf himg_ne fun p hp ↦ (hmem_Icc p hp).1,
    (csInf_le hbdd_below (Set.mem_image_of_mem _ ht₀)).trans
      (le_csSup hbdd_above (Set.mem_image_of_mem _ ht₀)),
    csSup_le himg_ne fun p hp ↦ (hmem_Icc p hp).2⟩

/-- For any probability measure `Q`, nonempty `I : Set ℝ`, and `0 < ε`, `dkwmPhiInterval Q I ε`
equals the supremum of `dkwmPhi0 · ε` over `[sInf (cdf Q '' I), sSup (cdf Q '' I)]`. -/
theorem dkwmPhiInterval_eq_sSup_Icc {Q : Measure ℝ} [IsProbabilityMeasure Q] {I : Set ℝ}
    (hI_ne : I.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    dkwmPhiInterval Q I ε =
      sSup ((fun p ↦ dkwmPhi0 p ε) '' Set.Icc (sInf (cdf Q '' I)) (sSup (cdf Q '' I))) := by
  obtain ⟨hpMin0, hMinMax, hpMax1⟩ := cdf_image_bounds (Q := Q) hI_ne
  set pMin := sInf (cdf Q '' I)
  set pMax := sSup (cdf Q '' I)
  set c := 1 - bernoulliStdDev (dkwmRho ε) / dkwmRho ε
  have hIcc_ne : (Set.Icc pMin pMax).Nonempty := Set.nonempty_Icc.mpr hMinMax
  have hIcc_sub : Set.Icc pMin pMax ⊆ Set.Icc 0 1 :=
    fun p hp ↦ ⟨hpMin0.trans hp.1, hp.2.trans hpMax1⟩
  have hbdd : BddAbove ((fun p ↦ dkwmPhi0 p ε) '' Set.Icc pMin pMax) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact dkwmPhi0_le_one (hIcc_sub hp) hε
  rw [dkwmPhiInterval_def]
  dsimp only
  split_ifs with h1 h2
  · refine le_antisymm ?_ ?_
    · exact le_csSup hbdd (Set.mem_image_of_mem _ ⟨hMinMax, le_rfl⟩)
    · refine csSup_le (hIcc_ne.image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (strictMonoOn_dkwmPhi0_fst hε).monotoneOn
        ⟨hIcc_sub hp, by linarith [hp.2, h1]⟩ ⟨hIcc_sub ⟨hMinMax, le_rfl⟩, h1.le⟩ hp.2
  · have hc0 : 0 ≤ c := by linarith [hpMin0, h2.1]
    have hε_le : ε ≤ 9 / 2 := by
      have hle1 : bernoulliStdDev (dkwmRho ε) / dkwmRho ε ≤ 1 := by dsimp [c] at hc0; linarith
      have hsq_le : (bernoulliStdDev (dkwmRho ε) / dkwmRho ε) ^ 2 ≤ 1 := by
        nlinarith [hle1, div_nonneg (bernoulliStdDev_nonneg (dkwmRho ε))
          (dkwmRho_mem_Ioo hε).1.le]
      rw [sq_div_bernoulliStdDev_dkwmRho hε.le] at hsq_le
      linarith
    have hpStar_mem : c / 2 ∈ Set.Icc pMin pMax := ⟨by linarith [h2.1], by linarith [h2.2]⟩
    refine le_antisymm ?_ ?_
    · rw [← dkwmPhi0_argmax_eq_one hε hε_le]
      exact le_csSup hbdd (Set.mem_image_of_mem _ hpStar_mem)
    · refine csSup_le (hIcc_ne.image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact dkwmPhi0_le_one (hIcc_sub hp) hε
  · have hc_lt : c < 2 * pMin := by
      have hc_le : c ≤ 2 * pMax := le_of_not_gt h1
      by_contra hge
      exact h2 ⟨le_of_not_gt hge, hc_le⟩
    refine le_antisymm ?_ ?_
    · exact le_csSup hbdd (Set.mem_image_of_mem _ ⟨le_rfl, hMinMax⟩)
    · refine csSup_le (hIcc_ne.image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (strictAntiOn_dkwmPhi0_fst hε).antitoneOn
        ⟨hIcc_sub ⟨le_rfl, hMinMax⟩, hc_lt.le⟩ ⟨hIcc_sub hp, by linarith [hp.1, hc_lt]⟩ hp.1

/-- Strict positivity `0 < dkwmPhiInterval Q I ε` whenever `I` is nonempty, `0 < ε`, and
`sInf (cdf Q '' I) < 1`. -/
theorem dkwmPhiInterval_pos_of_sInf_lt_one {Q : Measure ℝ} [IsProbabilityMeasure Q] {I : Set ℝ}
    (hI_ne : I.Nonempty) (hsInf : sInf (cdf Q '' I) < 1) {ε : ℝ} (hε : 0 < ε) :
    0 < dkwmPhiInterval Q I ε := by
  obtain ⟨hpMin0, hMinMax, hpMax1⟩ := cdf_image_bounds (Q := Q) hI_ne
  rw [dkwmPhiInterval_eq_sSup_Icc hI_ne hε]
  refine (dkwmPhi0_pos ⟨hpMin0, hsInf⟩ hε).trans_le ?_
  refine le_csSup ⟨1, ?_⟩ (Set.mem_image_of_mem _ ⟨le_rfl, hMinMax⟩)
  rintro _ ⟨p, hp, rfl⟩
  exact dkwmPhi0_le_one ⟨hpMin0.trans hp.1, hp.2.trans hpMax1⟩ hε

/-- Strict positivity `0 < dkwmPhiInterval Q ∅ ε` on the empty interval for `0 < ε`. -/
theorem dkwmPhiInterval_pos_of_empty (Q : Measure ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < dkwmPhiInterval Q ∅ ε := by
  rw [dkwmPhiInterval_def]
  simp only [Set.image_empty, Real.sInf_empty, Real.sSup_empty, mul_zero]
  split_ifs
  · exact dkwmPhi0_pos ⟨le_rfl, zero_lt_one⟩ hε
  · exact zero_lt_one
  · exact dkwmPhi0_pos ⟨le_rfl, zero_lt_one⟩ hε

/-- Uniform dominance of `dkwmPhiInterval Q I ε * √(ε / 2)` over `klModulus · ε` on
`[sInf (cdf Q '' I), sSup (cdf Q '' I)]` for nonempty `I` and `0 < ε`. -/
theorem sSup_Icc_klModulus_le_dkwmPhiInterval_mul_sqrt {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {I : Set ℝ} (hI_ne : I.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    sSup ((fun p ↦ klModulus p ε) '' Set.Icc (sInf (cdf Q '' I)) (sSup (cdf Q '' I))) ≤
      dkwmPhiInterval Q I ε * √(ε / 2) := by
  obtain ⟨hpMin0, hMinMax, hpMax1⟩ := cdf_image_bounds (Q := Q) hI_ne
  set pMin := sInf (cdf Q '' I)
  set pMax := sSup (cdf Q '' I)
  rw [dkwmPhiInterval_eq_sSup_Icc hI_ne hε]
  have hbdd_phi : BddAbove ((fun p ↦ dkwmPhi0 p ε) '' Set.Icc pMin pMax) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact dkwmPhi0_le_one ⟨hpMin0.trans hp.1, hp.2.trans hpMax1⟩ hε
  refine csSup_le ((Set.nonempty_Icc.mpr hMinMax).image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact (klModulus_le_dkwmPhi0_mul_sqrt ⟨hpMin0.trans hp.1, hp.2.trans hpMax1⟩ hε).trans
    (mul_le_mul_of_nonneg_right (le_csSup hbdd_phi (Set.mem_image_of_mem _ hp))
      (Real.sqrt_nonneg _))

/-- Strict uniform dominance of `dkwmPhiInterval Q I ε * √(ε / 2)` over `klModulus · ε` on
`[sInf (cdf Q '' I), sSup (cdf Q '' I)]` when `sInf (cdf Q '' I) < 1` and `0 < ε`. -/
theorem sSup_Icc_klModulus_lt_dkwmPhiInterval_mul_sqrt {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {I : Set ℝ} (hI_ne : I.Nonempty) (hsInf : sInf (cdf Q '' I) < 1) {ε : ℝ} (hε : 0 < ε) :
    sSup ((fun p ↦ klModulus p ε) '' Set.Icc (sInf (cdf Q '' I)) (sSup (cdf Q '' I))) <
      dkwmPhiInterval Q I ε * √(ε / 2) := by
  obtain ⟨hpMin0, hMinMax, hpMax1⟩ := cdf_image_bounds (Q := Q) hI_ne
  set pMin := sInf (cdf Q '' I)
  set pMax := sSup (cdf Q '' I)
  have hIcc_ne : (Set.Icc pMin pMax).Nonempty := Set.nonempty_Icc.mpr hMinMax
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn hIcc_ne (continuous_klModulus ε).continuousOn
  have hsSup_eq : sSup ((fun p ↦ klModulus p ε) '' Set.Icc pMin pMax) = klModulus p₀ ε := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hIcc_ne.image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hp₀_max hp
    · refine le_csSup ⟨klModulus p₀ ε, ?_⟩ (Set.mem_image_of_mem _ hp₀_mem)
      rintro _ ⟨p, hp, rfl⟩
      exact hp₀_max hp
  rw [hsSup_eq]
  have hp₀_Icc : p₀ ∈ Set.Icc 0 1 := ⟨hpMin0.trans hp₀_mem.1, hp₀_mem.2.trans hpMax1⟩
  rcases hp₀_Icc.2.eq_or_lt with rfl | hp₀_lt1
  · rw [klModulus_one_left]
    exact mul_pos (dkwmPhiInterval_pos_of_sInf_lt_one hI_ne hsInf hε)
      (Real.sqrt_pos.mpr (by positivity))
  · refine (klModulus_lt_dkwmPhi0_mul_sqrt ⟨hp₀_Icc.1, hp₀_lt1⟩ hε).trans_le ?_
    rw [dkwmPhiInterval_eq_sSup_Icc hI_ne hε]
    refine mul_le_mul_of_nonneg_right (le_csSup ⟨1, ?_⟩ (Set.mem_image_of_mem _ hp₀_mem))
      (Real.sqrt_nonneg _)
    rintro _ ⟨p, hp, rfl⟩
    exact dkwmPhi0_le_one ⟨hpMin0.trans hp.1, hp.2.trans hpMax1⟩ hε

end IntervalBound

/-! ### 5. Eighth-Order Refined Pinsker Tail Probability and Modulus Bound -/

section RefinedPinskerTail

/-- Refined Pinsker tail probability
`exp (-2 * ξ ^ 2 - ζ ^ 2 / n * (1 + 4 * ζ / (5 * n) + 425 * ζ ^ 2 / (525 * n ^ 2)))` with
`ζ = 2 * ξ ^ 2 / 3`. -/
noncomputable def dkwmRefinedPinskerTail (n : ℕ) (ξ : ℝ) : ℝ :=
  let ζ := 2 * ξ ^ 2 / 3
  Real.exp (-2 * ξ ^ 2 -
    ζ ^ 2 / (n : ℝ) * (1 + 4 * ζ / (5 * (n : ℝ)) + 425 * ζ ^ 2 / (525 * (n : ℝ) ^ 2)))

/-- Definitional formula for `dkwmRefinedPinskerTail`. -/
theorem dkwmRefinedPinskerTail_def (n : ℕ) (ξ : ℝ) :
    dkwmRefinedPinskerTail n ξ =
      let ζ := 2 * ξ ^ 2 / 3
      Real.exp (-2 * ξ ^ 2 -
        ζ ^ 2 / (n : ℝ) * (1 + 4 * ζ / (5 * (n : ℝ)) + 425 * ζ ^ 2 / (525 * (n : ℝ) ^ 2))) := by
  rfl

@[simp, grind =]
theorem dkwmRefinedPinskerTail_zero (n : ℕ) : dkwmRefinedPinskerTail n 0 = 1 := by
  simp [dkwmRefinedPinskerTail_def]

/-- For `0 < n` and `0 < ξ`, `dkwmRefinedPinskerTail n ξ` lies in `(0, 1)`. -/
theorem dkwmRefinedPinskerTail_mem_Ioo {n : ℕ} (hn : 0 < n) {ξ : ℝ} (hξ : 0 < ξ) :
    dkwmRefinedPinskerTail n ξ ∈ Set.Ioo 0 1 := by
  rw [dkwmRefinedPinskerTail_def]
  dsimp only
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  set ζ := 2 * ξ ^ 2 / 3
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hextra : 0 ≤ ζ ^ 2 / (n : ℝ) *
      (1 + 4 * ζ / (5 * (n : ℝ)) + 425 * ζ ^ 2 / (525 * (n : ℝ) ^ 2)) := by positivity
  nlinarith [sq_pos_of_pos hξ, hextra]

/-- Uniform binary KL modulus bound under the refined Pinsker tail probability: for `0 < n`,
`0 < ξ`, `ξ ≤ √n`, and `p ∈ [0, 1]`,
`klModulus p (dkwmEps n (dkwmRefinedPinskerTail n ξ)) ≤ ξ / √n`. -/
theorem klModulus_le_div_sqrt_of_dkwmRefinedPinskerTail {n : ℕ} (hn : 0 < n) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ : ξ ≤ √(n : ℝ)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    klModulus p (dkwmEps n (dkwmRefinedPinskerTail n ξ)) ≤ ξ / √(n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set η := ξ / √(n : ℝ)
  have hη0 : 0 < η := div_pos hξ0 hsqrt_pos
  have hη1 : η ≤ 1 := (div_le_one hsqrt_pos).mpr hξ
  set ε := dkwmEps n (dkwmRefinedPinskerTail n ξ)
  have hε_le_poly : ε ≤ InformationTheory.fedotovPinskerPoly η := by
    have hξ_sq : ξ ^ 2 = (n : ℝ) * η ^ 2 := by
      dsimp [η]; rw [div_pow, Real.sq_sqrt hn_pos.le, mul_div_cancel₀ _ hn_pos.ne']
    have hε_eq : ε = 2 * η ^ 2 + 4 / 9 * η ^ 4 + 32 / 135 * η ^ 6 + 272 / 1701 * η ^ 8 := by
      dsimp [ε]
      rw [dkwmEps_def, dkwmRefinedPinskerTail_def]
      dsimp only
      rw [one_div, Real.log_inv, Real.log_exp]
      set ζ := 2 * ξ ^ 2 / 3
      have hζ_eq : ζ = 2 / 3 * (n : ℝ) * η ^ 2 := by dsimp [ζ]; rw [hξ_sq]; ring
      rw [hξ_sq, hζ_eq]
      field_simp [hn_pos.ne']
      ring
    rw [hε_eq, InformationTheory.fedotovPinskerPoly_def]
    have hdiff : (2 * η ^ 2 + 4 / 9 * η ^ 4 + 32 / 135 * η ^ 6 + 7072 / 42525 * η ^ 8) -
        (2 * η ^ 2 + 4 / 9 * η ^ 4 + 32 / 135 * η ^ 6 + 272 / 1701 * η ^ 8) =
        272 / 42525 * η ^ 8 := by ring
    linarith [hdiff, show (0 : ℝ) ≤ 272 / 42525 * η ^ 8 by positivity]
  have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 - η) ∪ Set.Icc (1 - η) 1 :=
    (Set.Icc_union_Icc_eq_Icc (sub_nonneg.mpr hη1) (sub_le_self 1 hη0.le)).symm
  rcases (hunion ▸ hp) with hp_left | hp_right
  · rcases hp_left.1.eq_or_lt with rfl | hp0
    · rw [klModulus_zero_left]; exact hη0.le
    · have hp_ioo : p ∈ Set.Ioo 0 1 := ⟨hp0, by linarith [hp_left.2, hη0]⟩
      have hkl : ε ≤ InformationTheory.binaryKLDiv (p + η) p := by
        calc ε ≤ InformationTheory.fedotovPinskerPoly η := hε_le_poly
          _ = InformationTheory.fedotovPinskerPoly (p + η - p) := by ring_nf
          _ ≤ InformationTheory.binaryKLDiv (p + η) p :=
            InformationTheory.fedotovPinskerPoly_sub_le_binaryKLDiv
              ⟨by linarith [hp0, hη0], by linarith [hp_left.2]⟩ hp_ioo
      exact klModulus_le_of_mem_Icc_of_le_binaryKLDiv ⟨hη0.le, by linarith [hp_left.2]⟩ hkl
  · exact (klModulus_le_one_sub hp_right.2 ε).trans (by linarith [hp_right.1])

end RefinedPinskerTail

/-! ### 6. Bartl–Mendelson Logarithmic Scale and Simultaneous Lower-Confidence Width -/

section BartlMendelsonConfidence

/-- Bartl–Mendelson union-bound scale parameter
`ε_β(n, δ) = log (2 * ⌈log_β n⌉ / δ) / n`. -/
noncomputable def dkwmEpsBeta (β : ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  Real.log (2 * (⌈Real.logb β (n : ℝ)⌉ : ℝ) / δ) / (n : ℝ)

/-- Definitional formula for `dkwmEpsBeta`. -/
theorem dkwmEpsBeta_def (β : ℝ) (n : ℕ) (δ : ℝ) :
    dkwmEpsBeta β n δ = Real.log (2 * (⌈Real.logb β (n : ℝ)⌉ : ℝ) / δ) / (n : ℝ) := by rfl

/-- For `1 < β` and `2 ≤ n`, `1 ≤ ⌈log_β n⌉`. -/
theorem one_le_ceil_logb {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ ⌈Real.logb β (n : ℝ)⌉ := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num : 1 < 2) hn)
  exact Int.one_le_ceil_iff.mpr (Real.logb_pos hβ hn1)

/-- Reduction of `dkwmEpsBeta` to `dkwmEps`:
`dkwmEpsBeta β n δ = dkwmEps n (δ / (2 * ⌈log_β n⌉))`. -/
theorem dkwmEpsBeta_eq_dkwmEps (β : ℝ) (n : ℕ) (δ : ℝ) :
    dkwmEpsBeta β n δ = dkwmEps n (δ / (2 * (⌈Real.logb β (n : ℝ)⌉ : ℝ))) := by
  rw [dkwmEpsBeta_def, dkwmEps_def, one_div_div]

/-- Strict positivity `0 < dkwmEpsBeta β n δ` for `1 < β`, `2 ≤ n`, and `δ ∈ (0, 1)`. -/
theorem dkwmEpsBeta_pos {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) : 0 < dkwmEpsBeta β n δ := by
  have hceil : (1 : ℝ) ≤ (⌈Real.logb β (n : ℝ)⌉ : ℝ) := by exact_mod_cast one_le_ceil_logb hβ hn
  rw [dkwmEpsBeta_eq_dkwmEps]
  refine dkwmEps_pos (Nat.lt_of_lt_of_le zero_lt_two hn) ⟨?_, ?_⟩
  · exact div_pos hδ.1 (by linarith)
  · exact (div_lt_one (by linarith)).mpr (by linarith [hδ.2])

/-- Geometric grid tail bound `β ^ (-⌈log_β n⌉) ≤ 1 / n` for `1 < β` and `0 < n`. -/
theorem zpow_neg_ceil_logb_le_one_div {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 0 < n) :
    β ^ (-⌈Real.logb β (n : ℝ)⌉) ≤ 1 / (n : ℝ) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.rpow_intCast, Int.cast_neg, Real.rpow_neg hβ0.le, one_div]
  refine inv_anti₀ hn_pos ?_
  calc (n : ℝ) = β ^ Real.logb β (n : ℝ) := (Real.rpow_logb hβ0 hβ.ne' hn_pos).symm
    _ ≤ β ^ (⌈Real.logb β (n : ℝ)⌉ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hβ.le (Int.le_ceil _)

/-- Simultaneous lower-confidence width
`U(q, ε) = 3 * β * ((2 * q - 1) * (3 * β - 1) * ε + √(ε * (18 * σ(q)^2 + ε * (3 * β - 1)^2))) /
(9 + 2 * ε * (3 * β - 1)^2)`. -/
noncomputable def dkwmLowerConfWidth (β q ε : ℝ) : ℝ :=
  3 * β * ((2 * q - 1) * (3 * β - 1) * ε +
    √(ε * (18 * bernoulliStdDev q ^ 2 + ε * (3 * β - 1) ^ 2))) /
    (9 + 2 * ε * (3 * β - 1) ^ 2)

/-- Definitional formula for `dkwmLowerConfWidth`. -/
theorem dkwmLowerConfWidth_def (β q ε : ℝ) :
    dkwmLowerConfWidth β q ε =
      3 * β * ((2 * q - 1) * (3 * β - 1) * ε +
        √(ε * (18 * bernoulliStdDev q ^ 2 + ε * (3 * β - 1) ^ 2))) /
        (9 + 2 * ε * (3 * β - 1) ^ 2) := by rfl

@[simp, grind =]
theorem dkwmLowerConfWidth_zero_right (β q : ℝ) : dkwmLowerConfWidth β q 0 = 0 := by
  simp [dkwmLowerConfWidth_def]

/-- Nonnegativity `0 ≤ dkwmLowerConfWidth β q ε` for `1 < β`, `0 < ε`, and `q ∈ [0, 1]`. -/
theorem dkwmLowerConfWidth_nonneg {β q ε : ℝ} (hβ : 1 < β) (hε : 0 < ε) (hq : q ∈ Set.Icc 0 1) :
    0 ≤ dkwmLowerConfWidth β q ε := by
  rw [dkwmLowerConfWidth_def, sq_bernoulliStdDev hq]
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have h3β : 0 < 3 * β - 1 := by linarith
  have hq_nn : 0 ≤ q * (1 - q) := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
  have hsq_le : ((1 - 2 * q) * (3 * β - 1) * ε) ^ 2 ≤
      ε * (18 * (q * (1 - q)) + ε * (3 * β - 1) ^ 2) := by
    have hid : ε * (18 * (q * (1 - q)) + ε * (3 * β - 1) ^ 2) -
        ((1 - 2 * q) * (3 * β - 1) * ε) ^ 2 =
        q * (1 - q) * (18 * ε + 4 * ε ^ 2 * (3 * β - 1) ^ 2) := by ring
    have hrhs_nn : 0 ≤ q * (1 - q) * (18 * ε + 4 * ε ^ 2 * (3 * β - 1) ^ 2) :=
      mul_nonneg hq_nn (by positivity)
    linarith
  have hle_sqrt : (1 - 2 * q) * (3 * β - 1) * ε ≤
      √(ε * (18 * (q * (1 - q)) + ε * (3 * β - 1) ^ 2)) :=
    Real.le_sqrt_of_sq_le hsq_le
  have hnum_nn : 0 ≤ (2 * q - 1) * (3 * β - 1) * ε +
      √(ε * (18 * (q * (1 - q)) + ε * (3 * β - 1) ^ 2)) := by linarith
  exact div_nonneg (mul_nonneg (by positivity) hnum_nn) (by positivity)

private lemma lowerConfWidth_quad_identity (β p q ε : ℝ) :
    let A := 9 + 2 * ε * (3 * β - 1) ^ 2
    let B := 3 * β * ε * (2 * q - 1) * (3 * β - 1)
    let L := (9 + 2 * ε) * (q - p) - 3 * β * ε * (1 - 2 * p)
    let R2 := 9 * β ^ 2 * ε * (ε + 18 * (p * (1 - p)))
    let C2 := 9 * β ^ 2 * ε * (18 * (q * (1 - q)) + ε * (3 * β - 1) ^ 2)
    A * (L ^ 2 - R2) = (9 + 2 * ε) * ((A * (q - p) - B) ^ 2 - C2) := by
  dsimp only
  ring

private lemma sqrt_term_sub_linear_nonneg {p ε : ℝ} (hp : p ∈ Set.Icc 0 1) (hε : 0 < ε) :
    0 ≤ √(ε * (ε + 18 * (p * (1 - p)))) - ε * (1 - 2 * p) := by
  have hp_nn : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have hsq_le : (ε * (1 - 2 * p)) ^ 2 ≤ ε * (ε + 18 * (p * (1 - p))) := by
    have hid : ε * (ε + 18 * (p * (1 - p))) - (ε * (1 - 2 * p)) ^ 2 =
        p * (1 - p) * (18 * ε + 4 * ε ^ 2) := by ring
    nlinarith [hp_nn, hε, hid]
  linarith [Real.le_sqrt_of_sq_le hsq_le]

private lemma sqrt_term_sub_linear_pos {p ε : ℝ} (hp : p ∈ Set.Ioo 0 1) (hε : 0 < ε) :
    0 < √(ε * (ε + 18 * (p * (1 - p)))) - ε * (1 - 2 * p) := by
  have hp_pos : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hsq_lt : (ε * (1 - 2 * p)) ^ 2 < ε * (ε + 18 * (p * (1 - p))) := by
    have hid : ε * (ε + 18 * (p * (1 - p))) - (ε * (1 - 2 * p)) ^ 2 =
        p * (1 - p) * (18 * ε + 4 * ε ^ 2) := by ring
    nlinarith [hp_pos, hε, hid]
  rcases le_or_gt (ε * (1 - 2 * p)) 0 with hnp | hpos
  · linarith [Real.sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg _) hsq_lt)]
  · linarith [(Real.lt_sqrt hpos.le).mpr hsq_lt]

/-- Strict quadratic inversion for the simultaneous lower-confidence band: for `1 < β`, `0 < ε`,
`p ∈ (0, 1)`, and `q ∈ [0, 1]`, if `q - p < β * dkwmPhi0 p ε * √(ε / 2)`, then
`q - dkwmLowerConfWidth β q ε < p`. -/
theorem sub_dkwmLowerConfWidth_lt_of_sub_lt_dkwmPhi0 {β p q ε : ℝ} (hβ : 1 < β) (hε : 0 < ε)
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Icc 0 1)
    (h : q - p < β * dkwmPhi0 p ε * √(ε / 2)) :
    q - dkwmLowerConfWidth β q ε < p := by
  by_contra hge
  push Not at hge
  have hw_ge_U : dkwmLowerConfWidth β q ε ≤ q - p := by linarith
  have hw_nn : 0 ≤ q - p := (dkwmLowerConfWidth_nonneg hβ hε hq).trans hw_ge_U
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hden9 : 0 < 9 + 2 * ε := by linarith
  rw [mul_assoc, dkwmPhi0_mul_sqrt_eq ⟨hp.1.le, hp.2.le⟩ hε, mul_div_assoc',
    lt_div_iff₀ hden9] at h
  set A := 9 + 2 * ε * (3 * β - 1) ^ 2
  set B := 3 * β * ε * (2 * q - 1) * (3 * β - 1)
  set C := 3 * β * √(ε * (18 * (q * (1 - q)) + ε * (3 * β - 1) ^ 2))
  set L := (9 + 2 * ε) * (q - p) - 3 * β * ε * (1 - 2 * p)
  set R := 3 * β * √(ε * (ε + 18 * (p * (1 - p))))
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hL_lt_R : L < R := by dsimp [L, R]; linarith
  have hLR_pos : 0 < L + R := by
    have h1 : L + R = (9 + 2 * ε) * (q - p) +
        3 * β * (√(ε * (ε + 18 * (p * (1 - p)))) - ε * (1 - 2 * p)) := by dsimp [L, R]; ring
    rw [h1]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hden9.le hw_nn)
      (mul_pos (by positivity) (sqrt_term_sub_linear_pos hp hε))
  have hL2_lt_R2 : L ^ 2 - R ^ 2 < 0 := by nlinarith [hL_lt_R, hLR_pos]
  have hU_eq : dkwmLowerConfWidth β q ε = (B + C) / A := by
    rw [dkwmLowerConfWidth_def, sq_bernoulliStdDev hq]
    dsimp [A, B, C]; ring
  have hAB_ge_C : C ≤ A * (q - p) - B := by
    rw [hU_eq, div_le_iff₀ hA_pos] at hw_ge_U
    linarith
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hAB2_ge_C2 : 0 ≤ (A * (q - p) - B) ^ 2 - C ^ 2 := by nlinarith [hAB_ge_C, hC_nn]
  have hR_sq : R ^ 2 = 9 * β ^ 2 * ε * (ε + 18 * (p * (1 - p))) := by
    dsimp [R]
    have hp_nn : 0 ≤ p * (1 - p) := mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hC_sq : C ^ 2 = 9 * β ^ 2 * ε * (18 * (q * (1 - q)) + ε * (3 * β - 1) ^ 2) := by
    dsimp [C]
    have hq_nn : 0 ≤ q * (1 - q) := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hid := lowerConfWidth_quad_identity β p q ε
  dsimp only at hid
  rw [← hR_sq, ← hC_sq] at hid
  have hlhs_neg : A * (L ^ 2 - R ^ 2) < 0 := mul_neg_of_pos_of_neg hA_pos hL2_lt_R2
  have hrhs_nn : 0 ≤ (9 + 2 * ε) * ((A * (q - p) - B) ^ 2 - C ^ 2) :=
    mul_nonneg hden9.le hAB2_ge_C2
  linarith

/-- Non-strict quadratic inversion for the simultaneous lower-confidence band: for `1 < β`,
`0 < ε`, and `p, q ∈ [0, 1]`, if `q - p ≤ β * dkwmPhi0 p ε * √(ε / 2)`, then
`q - dkwmLowerConfWidth β q ε ≤ p`. -/
theorem sub_dkwmLowerConfWidth_le_of_sub_le_dkwmPhi0 {β p q ε : ℝ} (hβ : 1 < β) (hε : 0 < ε)
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (h : q - p ≤ β * dkwmPhi0 p ε * √(ε / 2)) :
    q - dkwmLowerConfWidth β q ε ≤ p := by
  by_contra hgt
  push Not at hgt
  have hw_gt_U : dkwmLowerConfWidth β q ε < q - p := by linarith
  have hw_pos : 0 < q - p := (dkwmLowerConfWidth_nonneg hβ hε hq).trans_lt hw_gt_U
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have h3β : 0 < 3 * β - 1 := by linarith
  have hden9 : 0 < 9 + 2 * ε := by linarith
  rw [mul_assoc, dkwmPhi0_mul_sqrt_eq hp hε, mul_div_assoc', le_div_iff₀ hden9] at h
  set A := 9 + 2 * ε * (3 * β - 1) ^ 2
  set B := 3 * β * ε * (2 * q - 1) * (3 * β - 1)
  set C := 3 * β * √(ε * (18 * (q * (1 - q)) + ε * (3 * β - 1) ^ 2))
  set L := (9 + 2 * ε) * (q - p) - 3 * β * ε * (1 - 2 * p)
  set R := 3 * β * √(ε * (ε + 18 * (p * (1 - p))))
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hL_le_R : L ≤ R := by dsimp [L, R]; linarith
  have hLR_pos : 0 < L + R := by
    have h1 : L + R = (9 + 2 * ε) * (q - p) +
        3 * β * (√(ε * (ε + 18 * (p * (1 - p)))) - ε * (1 - 2 * p)) := by dsimp [L, R]; ring
    rw [h1]
    exact add_pos_of_pos_of_nonneg (mul_pos hden9 hw_pos)
      (mul_nonneg (by positivity) (sqrt_term_sub_linear_nonneg hp hε))
  have hL2_le_R2 : L ^ 2 - R ^ 2 ≤ 0 := by nlinarith [hL_le_R, hLR_pos]
  have hU_eq : dkwmLowerConfWidth β q ε = (B + C) / A := by
    rw [dkwmLowerConfWidth_def, sq_bernoulliStdDev hq]
    dsimp [A, B, C]; ring
  have hAB_gt_C : C < A * (q - p) - B := by
    rw [hU_eq, div_lt_iff₀ hA_pos] at hw_gt_U
    linarith
  have hC_pos : 0 < C := by
    dsimp [C]
    have hq_nn : 0 ≤ q * (1 - q) := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hAB2_gt_C2 : 0 < (A * (q - p) - B) ^ 2 - C ^ 2 := by nlinarith [hAB_gt_C, hC_pos]
  have hR_sq : R ^ 2 = 9 * β ^ 2 * ε * (ε + 18 * (p * (1 - p))) := by
    dsimp [R]
    have hp_nn : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hC_sq : C ^ 2 = 9 * β ^ 2 * ε * (18 * (q * (1 - q)) + ε * (3 * β - 1) ^ 2) := by
    dsimp [C]
    have hq_nn : 0 ≤ q * (1 - q) := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hid := lowerConfWidth_quad_identity β p q ε
  dsimp only at hid
  rw [← hR_sq, ← hC_sq] at hid
  have hlhs_np : A * (L ^ 2 - R ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA_pos.le hL2_le_R2
  have hrhs_pos : 0 < (9 + 2 * ε) * ((A * (q - p) - B) ^ 2 - C ^ 2) := mul_pos hden9 hAB2_gt_C2
  linarith

end BartlMendelsonConfidence

end Papers.arxiv_2403_16651
