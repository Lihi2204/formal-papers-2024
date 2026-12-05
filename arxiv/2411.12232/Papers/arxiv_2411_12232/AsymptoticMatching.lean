module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhui Chen, Michael C. Dallaston,
   "Wavespeed selection and interstitial gap formation in an acid-mediated cancer invasion
   model", arXiv:2411.12232 (v1), https://arxiv.org/abs/2411.12232v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12232.Model
public import Papers.arxiv_2411_12232.OuterIntermediate
public import Papers.arxiv_2411_12232.IntermediateRegion
public import Papers.arxiv_2411_12232.InnerProblem
public import Papers.arxiv_2411_12232.InnerAsymptotics
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Intermediate-to-Inner Asymptotic Matching, Two-Term Wavespeed Expansion, and Gap Width

This module formalizes under standard Lean axioms the intermediate-to-inner asymptotic matching,
the two-term logarithmic wavespeed expansion, the first-order residual `δ₁`, branch ordering in
the inner prefactor `A_I`, the slow-wave Gatenby--Gawlinski gap comparison, and the end-to-end
asymptotic wavespeed and interstitial gap theorem combining the canonical outer Fisher--KPP front
and canonical inner fast-mode branch in Section 4.3 and Section 5 of Chen and Dallaston
(`arXiv:2411.12232v1`).

## Main declarations

* `Papers.arxiv_2411_12232.matchedGapWidth`,
  `Papers.arxiv_2411_12232.matchedInnerShift`,
  `Papers.arxiv_2411_12232.matchedWaveSpeedCorrection`,
  `Papers.arxiv_2411_12232.matchedWaveSpeed`: leading-order interstitial gap width
  `z_I - z₀ = π δ^{-1/2}` (`\eqref{eq:intermediateRegionSize}`), inner reference shift
  `z_I = z₀ + π δ^{-1/2}`, matched wavespeed correction `δ = π² [log((A₀ / A_I) γ)]⁻²`, and
  matched wavespeed `c = 2 - δ`.
* `Papers.arxiv_2411_12232.matched_prefactor_iff`,
  `Papers.arxiv_2411_12232.matchedGapWidth_eq_log`,
  `Papers.arxiv_2411_12232.tendsto_matchedGapWidth_div_log`: exact prefactor matching equivalence
  `A₀ exp(-π / √δ) = A_I γ⁻¹ ↔ δ = π² [log((A₀ / A_I) γ)]⁻²` and logarithmic gap scaling
  `z_I - z₀ ~ log γ` (`\eqref{eq:intermediateRegionSizeInGamma}`).
* `Papers.arxiv_2411_12232.twoTermLogSpeedCorrection`,
  `Papers.arxiv_2411_12232.matchedWaveSpeedCorrection_sub_twoTerm_eq`,
  `Papers.arxiv_2411_12232.matchedWaveSpeedCorrection_sub_twoTerm_isBigO`,
  `Papers.arxiv_2411_12232.matchedWaveSpeedCorrection_sub_twoTerm_isLittleO`,
  `Papers.arxiv_2411_12232.tendsto_log_sq_mul_matchedWaveSpeedCorrection`,
  `Papers.arxiv_2411_12232.matchedWaveSpeed_sub_fkppCutoff_isBigO`: two-term logarithmic
  wavespeed expansion (`\eqref{eq:asymptoticDelta}`), exact algebraic remainder identity, sharp
  `O((log γ)⁻⁴)` and `o((log γ)⁻³)` error bounds, leading-order universality, and comparison
  with the Brunet--Derrida cutoff wavespeed `fkppCutoffAsymptoticSpeed γ⁻¹`.
* `Papers.arxiv_2411_12232.matchedWaveSpeed_lt_two`,
  `Papers.arxiv_2411_12232.matchedWaveSpeed_pos`,
  `Papers.arxiv_2411_12232.tendsto_matchedWaveSpeed_atTop`: subcritical wavespeed bounds
  `0 < c < 2` for large `γ` and convergence `c → 2` as `γ → +∞`.
* `Papers.arxiv_2411_12232.speedCorrectionResidual`,
  `Papers.arxiv_2411_12232.tendsto_log_cube_mul_speedCorrectionResidual`,
  `Papers.arxiv_2411_12232.matchedWaveSpeedCorrection_lt_of_lt`,
  `Papers.arxiv_2411_12232.matchedWaveSpeed_lt_of_lt`: first-order speed residual
  `δ₁ = 2 - c - π² / [log γ]²`, its `(log γ)³ δ₁ → 2 π² log(A_I / A₀)` limit, and strict
  monotonicity across branches (`A_I₁ < A_I₂` gives larger correction `δ` and smaller speed `c`).
* `Papers.arxiv_2411_12232.ggSlowInterstitialGapWidth`,
  `Papers.arxiv_2411_12232.ggSlowInterstitialGapWidth_div_log_alpha`,
  `Papers.arxiv_2411_12232.tendsto_ggSlowInterstitialGapWidth_nhdsGT_zero`: slow-wave
  Gatenby--Gawlinski gap width `z₊ = γ₂^{-1/2} log α` and divergence as `γ₂ → 0⁺`.
* `Papers.arxiv_2411_12232.canonical_asymptotic_wavespeed_and_gap`: end-to-end asymptotic
  wavespeed and interstitial gap theorem combining the canonical outer critical Fisher--KPP front
  and canonical inner fast-mode branch for every `V_∞ ∈ (0, 1)`.

## Source correspondence

* Section 4.3 (`article.tex`, lines 460--498):
  - `\eqref{eq:intermediateRegionSize}` (`article.tex:460--468`): `matchedGapWidth`,
    `matchedInnerShift`, `intermediateProfile_at_matchedInnerShift`,
    `isLeast_intermediateProfile_zero_gt_matchedInnerShift`,
    `tendsto_exp_mul_intermediateProfile_matchedInnerShift_add`.
  - `\eqref{eq:asymptoticDelta}` (`article.tex:469--478`): `matchedWaveSpeedCorrection`,
    `matchedWaveSpeed`, `matched_prefactor_iff`, `twoTermLogSpeedCorrection`,
    `matchedWaveSpeedCorrection_sub_twoTerm_eq`, `matchedWaveSpeedCorrection_sub_twoTerm_isBigO`,
    `matchedWaveSpeedCorrection_sub_twoTerm_isLittleO`,
    `tendsto_log_sq_mul_matchedWaveSpeedCorrection`, `matchedWaveSpeed_sub_fkppCutoff_isBigO`.
  - First-order residual `δ₁` and branch ordering (`article.tex:480--491`):
    `speedCorrectionResidual`, `tendsto_log_cube_mul_speedCorrectionResidual`,
    `matchedWaveSpeedCorrection_lt_of_lt`, `matchedWaveSpeed_lt_of_lt`.
  - `\eqref{eq:intermediateRegionSizeInGamma}` (`article.tex:493--498`):
    `matchedGapWidth_eq_log`, `tendsto_matchedGapWidth_div_log`.
* Section 5 (`article.tex`, lines 507--511):
  - Slow-wave Gatenby--Gawlinski gap width: `ggSlowInterstitialGapWidth`,
    `ggSlowInterstitialGapWidth_div_log_alpha`, `tendsto_ggSlowInterstitialGapWidth_nhdsGT_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_12232

open Filter Set Topology
open scoped Asymptotics

/-! ### 1. Intermediate-to-Inner Prefactor Matching and Gap Width
(`\eqref{eq:intermediateRegionSize}`) -/

/-- Leading-order interstitial gap width `z_I - z₀ = π δ^{-1/2}`
(`\eqref{eq:intermediateRegionSize}`) between the outer front reference point `z₀` and the
inner front shift `z_I`. -/
def matchedGapWidth (δ : ℝ) : ℝ := Real.pi / Real.sqrt δ

theorem matchedGapWidth_def (δ : ℝ) : matchedGapWidth δ = Real.pi / Real.sqrt δ := by rfl

/-- Matched inner reference shift `z_I = z₀ + π δ^{-1/2}` locating the first zero past `z₀` of the
leading-order intermediate profile (`\eqref{eq:intermediateRegionSize}`). -/
def matchedInnerShift (z₀ δ : ℝ) : ℝ := z₀ + matchedGapWidth δ

theorem matchedInnerShift_def (z₀ δ : ℝ) :
    matchedInnerShift z₀ δ = z₀ + matchedGapWidth δ := by rfl

@[simp, grind =]
theorem matchedInnerShift_sub (z₀ δ : ℝ) :
    matchedInnerShift z₀ δ - z₀ = matchedGapWidth δ := by
  rw [matchedInnerShift_def]; ring

/-- For `δ > 0`, `matchedGapWidth δ` is strictly positive. -/
theorem matchedGapWidth_pos {δ : ℝ} (hδ : 0 < δ) : 0 < matchedGapWidth δ := by
  rw [matchedGapWidth_def]
  exact div_pos Real.pi_pos (Real.sqrt_pos.mpr hδ)

/-- Vanishing of `intermediateProfile` at `z = matchedInnerShift z₀ δ`. -/
@[simp, grind =]
theorem intermediateProfile_at_matchedInnerShift (A₀ z₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    intermediateProfile A₀ z₀ δ (matchedInnerShift z₀ δ) = 0 := by
  rw [matchedInnerShift_def, matchedGapWidth_def]
  exact intermediateProfile_at_firstZero A₀ z₀ hδ

/-- `matchedInnerShift z₀ δ` is the least zero of `intermediateProfile A₀ z₀ δ` strictly to the
right of `z₀` when `A₀ > 0` and `δ > 0`. -/
theorem isLeast_intermediateProfile_zero_gt_matchedInnerShift {A₀ : ℝ} (hA₀ : 0 < A₀) (z₀ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    IsLeast {z : ℝ | z₀ < z ∧ intermediateProfile A₀ z₀ δ z = 0} (matchedInnerShift z₀ δ) := by
  rw [matchedInnerShift_def, matchedGapWidth_def]
  exact isLeast_intermediateProfile_zero_gt hA₀ z₀ hδ

/-- Intermediate-to-inner matching limit written in terms of `matchedGapWidth` and
`matchedInnerShift`: as `δ → 0⁺`,
`exp (matchedGapWidth δ) * intermediateProfile A₀ z₀ δ (matchedInnerShift z₀ δ + ξ) → -A₀ ξ e^{-ξ}`.
-/
theorem tendsto_exp_mul_intermediateProfile_matchedInnerShift_add (A₀ z₀ ξ : ℝ) :
    Tendsto
      (fun δ ↦ Real.exp (matchedGapWidth δ) *
        intermediateProfile A₀ z₀ δ (matchedInnerShift z₀ δ + ξ))
      (𝓝[>] 0) (𝓝 (-A₀ * ξ * Real.exp (-ξ))) := by
  simpa only [matchedInnerShift_def, matchedGapWidth_def] using
    tendsto_exp_mul_intermediateProfile_firstZero_add A₀ z₀ ξ

/-- Matched asymptotic wavespeed correction `δ = π² [log((A₀ / A_I) γ)]⁻²`
(`\eqref{eq:asymptoticDelta}`). -/
def matchedWaveSpeedCorrection (A₀ A_I γ : ℝ) : ℝ :=
  Real.pi ^ 2 / (Real.log ((A₀ / A_I) * γ)) ^ 2

theorem matchedWaveSpeedCorrection_def (A₀ A_I γ : ℝ) :
    matchedWaveSpeedCorrection A₀ A_I γ = Real.pi ^ 2 / (Real.log ((A₀ / A_I) * γ)) ^ 2 := by rfl

/-- Matched subcritical traveling-wave speed `c = 2 - δ` (`\eqref{eq:asymptoticDelta}`). -/
def matchedWaveSpeed (A₀ A_I γ : ℝ) : ℝ :=
  2 - matchedWaveSpeedCorrection A₀ A_I γ

theorem matchedWaveSpeed_def (A₀ A_I γ : ℝ) :
    matchedWaveSpeed A₀ A_I γ = 2 - matchedWaveSpeedCorrection A₀ A_I γ := by rfl

/-- Helper: for `0 < A₀`, `0 < A_I`, and `A_I / A₀ < γ`, we have `1 < (A₀ / A_I) * γ` and hence
`0 < Real.log ((A₀ / A_I) * γ)`. -/
private lemma one_lt_ratio_mul_and_log_pos {A₀ A_I γ : ℝ} (hA₀ : 0 < A₀) (hA_I : 0 < A_I)
    (hγ : A_I / A₀ < γ) :
    1 < (A₀ / A_I) * γ ∧ 0 < Real.log ((A₀ / A_I) * γ) := by
  have hratio_pos : 0 < A₀ / A_I := div_pos hA₀ hA_I
  have hone_lt : 1 < (A₀ / A_I) * γ := by
    have hmul := mul_lt_mul_of_pos_left hγ hratio_pos
    have hid : (A₀ / A_I) * (A_I / A₀) = 1 := by field_simp [hA₀.ne', hA_I.ne']
    rwa [hid] at hmul
  exact ⟨hone_lt, Real.log_pos hone_lt⟩

/-- **Exact prefactor-matching equivalence (`article.tex:469--476`)**: for `A₀ > 0`, `A_I > 0`,
`δ > 0`, and `γ > A_I / A₀`, the intermediate-to-inner prefactor matching relation
`A₀ exp(-π / √δ) = A_I γ⁻¹` holds if and only if `δ = matchedWaveSpeedCorrection A₀ A_I γ`. -/
theorem matched_prefactor_iff {A₀ A_I δ γ : ℝ} (hA₀ : 0 < A₀) (hA_I : 0 < A_I) (hδ : 0 < δ)
    (hγ : A_I / A₀ < γ) :
    A₀ * Real.exp (-Real.pi / Real.sqrt δ) = A_I * γ⁻¹ ↔
      δ = matchedWaveSpeedCorrection A₀ A_I γ := by
  obtain ⟨hone_lt, hlog_pos⟩ := one_lt_ratio_mul_and_log_pos hA₀ hA_I hγ
  have hγ_pos : 0 < γ := lt_trans (div_pos hA_I hA₀) hγ
  have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  rw [matchedWaveSpeedCorrection_def]
  constructor
  · intro hmatch
    have hexp_eq : Real.exp (Real.pi / Real.sqrt δ) = (A₀ / A_I) * γ := by
      have hexp_mul : Real.exp (Real.pi / Real.sqrt δ) * Real.exp (-Real.pi / Real.sqrt δ) = 1 := by
        rw [← Real.exp_add, show Real.pi / Real.sqrt δ + -Real.pi / Real.sqrt δ = 0 by ring,
          Real.exp_zero]
      calc Real.exp (Real.pi / Real.sqrt δ)
          = Real.exp (Real.pi / Real.sqrt δ) * (A_I * γ⁻¹) * (A_I⁻¹ * γ) := by
              field_simp [hA_I.ne', hγ_pos.ne']
        _ = Real.exp (Real.pi / Real.sqrt δ) * (A₀ * Real.exp (-Real.pi / Real.sqrt δ)) *
              (A_I⁻¹ * γ) := by rw [← hmatch]
        _ = A₀ * (Real.exp (Real.pi / Real.sqrt δ) * Real.exp (-Real.pi / Real.sqrt δ)) *
              (A_I⁻¹ * γ) := by ring
        _ = (A₀ / A_I) * γ := by rw [hexp_mul]; field_simp [hA_I.ne']
    have hlog_eq : Real.pi / Real.sqrt δ = Real.log ((A₀ / A_I) * γ) := by
      rw [← hexp_eq, Real.log_exp]
    have hsq_eq : (Real.pi / Real.sqrt δ) ^ 2 = (Real.log ((A₀ / A_I) * γ)) ^ 2 :=
      congrArg (fun x : ℝ ↦ x ^ 2) hlog_eq
    rw [div_pow, Real.sq_sqrt hδ.le] at hsq_eq
    have hmul_eq : δ * (Real.log ((A₀ / A_I) * γ)) ^ 2 = Real.pi ^ 2 := by
      rw [mul_comm]
      exact ((div_eq_iff hδ.ne').mp hsq_eq).symm
    exact (eq_div_iff (sq_pos_of_pos hlog_pos).ne').mpr hmul_eq
  · intro hδ_eq
    set L : ℝ := Real.log ((A₀ / A_I) * γ)
    have hL_pos : 0 < L := hlog_pos
    have hsqrt_eq : Real.sqrt δ = Real.pi / L := by
      rw [hδ_eq, ← div_pow, Real.sqrt_sq (div_pos Real.pi_pos hL_pos).le]
    have hdiv_eq : -Real.pi / Real.sqrt δ = -L := by
      rw [hsqrt_eq]
      field_simp [Real.pi_pos.ne', hL_pos.ne']
    rw [hdiv_eq, Real.exp_neg, show Real.exp L = (A₀ / A_I) * γ from Real.exp_log (by positivity)]
    field_simp [hA₀.ne', hA_I.ne', hγ_pos.ne']

/-- Specialization of `matched_prefactor_iff` to the canonical critical Fisher--KPP outer
prefactor `outerPrefactorA0`. -/
theorem matched_prefactor_outerPrefactorA0_iff {A_I δ γ : ℝ} (hA_I : 0 < A_I) (hδ : 0 < δ)
    (hγ : A_I / outerPrefactorA0 < γ) :
    outerPrefactorA0 * Real.exp (-Real.pi / Real.sqrt δ) = A_I * γ⁻¹ ↔
      δ = matchedWaveSpeedCorrection outerPrefactorA0 A_I γ :=
  matched_prefactor_iff outerPrefactorA0_pos hA_I hδ hγ

/-- **Exact interstitial gap width formula (`\eqref{eq:intermediateRegionSize}` +
`\eqref{eq:asymptoticDelta}`)**: for `A₀ > 0`, `A_I > 0`, and `γ > A_I / A₀`,
`matchedGapWidth (matchedWaveSpeedCorrection A₀ A_I γ) = log ((A₀ / A_I) * γ)`. -/
theorem matchedGapWidth_eq_log {A₀ A_I γ : ℝ} (hA₀ : 0 < A₀) (hA_I : 0 < A_I)
    (hγ : A_I / A₀ < γ) :
    matchedGapWidth (matchedWaveSpeedCorrection A₀ A_I γ) = Real.log ((A₀ / A_I) * γ) := by
  obtain ⟨_, hlog_pos⟩ := one_lt_ratio_mul_and_log_pos hA₀ hA_I hγ
  set L : ℝ := Real.log ((A₀ / A_I) * γ)
  rw [matchedGapWidth_def, matchedWaveSpeedCorrection_def, ← div_pow,
    Real.sqrt_sq (div_pos Real.pi_pos hlog_pos).le]
  field_simp [Real.pi_pos.ne', hlog_pos.ne']

/-- Additive logarithmic form `matchedGapWidth (matchedWaveSpeedCorrection A₀ A_I γ) =
log γ + log (A₀ / A_I)` for `γ > A_I / A₀`. -/
theorem matchedGapWidth_eq_log_add {A₀ A_I γ : ℝ} (hA₀ : 0 < A₀) (hA_I : 0 < A_I)
    (hγ : A_I / A₀ < γ) :
    matchedGapWidth (matchedWaveSpeedCorrection A₀ A_I γ) =
      Real.log γ + Real.log (A₀ / A_I) := by
  have hγ_pos : 0 < γ := lt_trans (div_pos hA_I hA₀) hγ
  rw [matchedGapWidth_eq_log hA₀ hA_I hγ,
    Real.log_mul (div_pos hA₀ hA_I).ne' hγ_pos.ne', add_comm]

/-- **Leading-order logarithmic gap growth (`\eqref{eq:intermediateRegionSizeInGamma}`,
`article.tex:494--498`)**: for fixed `A₀ > 0` and `A_I > 0`,
`matchedGapWidth (matchedWaveSpeedCorrection A₀ A_I γ) / log γ → 1` as `γ → +∞`. -/
theorem tendsto_matchedGapWidth_div_log {A₀ A_I : ℝ} (hA₀ : 0 < A₀) (hA_I : 0 < A_I) :
    Tendsto (fun γ ↦ matchedGapWidth (matchedWaveSpeedCorrection A₀ A_I γ) / Real.log γ)
      atTop (𝓝 1) := by
  have hdiv0 : Tendsto (fun γ : ℝ ↦ Real.log (A₀ / A_I) / Real.log γ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlim : Tendsto (fun γ : ℝ ↦ 1 + Real.log (A₀ / A_I) / Real.log γ) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv0
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (A_I / A₀))] with γ hγ
  have hγ1 : 1 < γ := lt_of_le_of_lt (le_max_left _ _) hγ
  have hγ_ratio : A_I / A₀ < γ := lt_of_le_of_lt (le_max_right _ _) hγ
  have hlog_ne : Real.log γ ≠ 0 := (Real.log_pos hγ1).ne'
  rw [matchedGapWidth_eq_log_add hA₀ hA_I hγ_ratio, add_div, div_self hlog_ne]

/-! ### 2. Two-Term Logarithmic Wavespeed Expansion (`\eqref{eq:asymptoticDelta}`) -/

/-- Two-term logarithmic wavespeed correction `\eqref{eq:asymptoticDelta}`:
`π² / [log γ]² + 2 π² log(A_I / A₀) / [log γ]³`. -/
def twoTermLogSpeedCorrection (A₀ A_I γ : ℝ) : ℝ :=
  Real.pi ^ 2 / (Real.log γ) ^ 2 + 2 * Real.pi ^ 2 * Real.log (A_I / A₀) / (Real.log γ) ^ 3

theorem twoTermLogSpeedCorrection_def (A₀ A_I γ : ℝ) :
    twoTermLogSpeedCorrection A₀ A_I γ =
      Real.pi ^ 2 / (Real.log γ) ^ 2 +
        2 * Real.pi ^ 2 * Real.log (A_I / A₀) / (Real.log γ) ^ 3 := by rfl

/-- **Exact two-term remainder identity (`\eqref{eq:asymptoticDelta}`, `article.tex:474--478`)**:
for `A₀ > 0`, `A_I > 0`, and `γ > max 1 (A_I / A₀)`, the difference between
`matchedWaveSpeedCorrection A₀ A_I γ` and `twoTermLogSpeedCorrection A₀ A_I γ` equals
`π² (log (A₀ / A_I))² (3 log γ + 2 log (A₀ / A_I)) / ((log γ)³ (log ((A₀ / A_I) γ))²)`. -/
theorem matchedWaveSpeedCorrection_sub_twoTerm_eq {A₀ A_I γ : ℝ} (hA₀ : 0 < A₀) (hA_I : 0 < A_I)
    (hγ : max 1 (A_I / A₀) < γ) :
    matchedWaveSpeedCorrection A₀ A_I γ - twoTermLogSpeedCorrection A₀ A_I γ =
      Real.pi ^ 2 * Real.log (A₀ / A_I) ^ 2 * (3 * Real.log γ + 2 * Real.log (A₀ / A_I)) /
        ((Real.log γ) ^ 3 * (Real.log ((A₀ / A_I) * γ)) ^ 2) := by
  have hγ1 : 1 < γ := lt_of_le_of_lt (le_max_left _ _) hγ
  have hγ_ratio : A_I / A₀ < γ := lt_of_le_of_lt (le_max_right _ _) hγ
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
  have hx_ne : Real.log γ ≠ 0 := (Real.log_pos hγ1).ne'
  obtain ⟨_, hlog_pos⟩ := one_lt_ratio_mul_and_log_pos hA₀ hA_I hγ_ratio
  have hxa_ne : Real.log ((A₀ / A_I) * γ) ≠ 0 := hlog_pos.ne'
  have hlog_prod : Real.log ((A₀ / A_I) * γ) = Real.log γ + Real.log (A₀ / A_I) := by
    rw [Real.log_mul (div_pos hA₀ hA_I).ne' hγ_pos.ne', add_comm]
  have hlog_inv : Real.log (A_I / A₀) = -Real.log (A₀ / A_I) := by
    rw [show A_I / A₀ = (A₀ / A_I)⁻¹ by field_simp [hA₀.ne', hA_I.ne'], Real.log_inv]
  rw [matchedWaveSpeedCorrection_def, twoTermLogSpeedCorrection_def, hlog_prod, hlog_inv]
  have hx_add_ne : Real.log γ + Real.log (A₀ / A_I) ≠ 0 := by rwa [← hlog_prod]
  field_simp [hx_ne, hx_add_ne]
  ring

/-- **Sharp `O((log γ)⁻⁴)` remainder bound for the two-term wavespeed expansion**: as `γ → +∞`,
`matchedWaveSpeedCorrection A₀ A_I γ - twoTermLogSpeedCorrection A₀ A_I γ = O(1 / (log γ)⁴)`. -/
theorem matchedWaveSpeedCorrection_sub_twoTerm_isBigO {A₀ A_I : ℝ} (hA₀ : 0 < A₀) (hA_I : 0 < A_I) :
    (fun γ ↦ matchedWaveSpeedCorrection A₀ A_I γ - twoTermLogSpeedCorrection A₀ A_I γ) =O[atTop]
      (fun γ ↦ 1 / (Real.log γ) ^ 4) := by
  set a : ℝ := Real.log (A₀ / A_I)
  refine Asymptotics.IsBigO.of_bound (16 * Real.pi ^ 2 * a ^ 2) ?_
  have hlarge : ∀ᶠ γ : ℝ in atTop, max 2 (2 * |a| + 1) ≤ Real.log γ :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (max 1 (A_I / A₀)), hlarge] with γ hγ hx_ge
  have hx2 : 2 ≤ Real.log γ := le_trans (le_max_left _ _) hx_ge
  have hxa_ge : 2 * |a| + 1 ≤ Real.log γ := le_trans (le_max_right _ _) hx_ge
  have hx_pos : 0 < Real.log γ := by linarith
  have hxa_lower : Real.log γ / 2 ≤ Real.log ((A₀ / A_I) * γ) := by
    have hγ_pos : 0 < γ := zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) hγ)
    rw [Real.log_mul (div_pos hA₀ hA_I).ne' hγ_pos.ne']
    have ha_lower : -|a| ≤ a := neg_abs_le a
    change -|a| ≤ Real.log (A₀ / A_I) at ha_lower
    linarith
  have hxa_pos : 0 < Real.log ((A₀ / A_I) * γ) := lt_of_lt_of_le (half_pos hx_pos) hxa_lower
  have hnum_abs : |3 * Real.log γ + 2 * a| ≤ 4 * Real.log γ := by
    have habs : |3 * Real.log γ + 2 * a| ≤ |3 * Real.log γ| + |2 * a| := abs_add_le _ _
    rw [abs_of_pos (by positivity : 0 < 3 * Real.log γ), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
    linarith
  have hden_lower : (Real.log γ) ^ 5 / 4 ≤ (Real.log γ) ^ 3 * (Real.log ((A₀ / A_I) * γ)) ^ 2 := by
    have hsq : (Real.log γ / 2) ^ 2 ≤ (Real.log ((A₀ / A_I) * γ)) ^ 2 :=
      pow_le_pow_left₀ (half_pos hx_pos).le hxa_lower 2
    have hmul := mul_le_mul_of_nonneg_left hsq (pow_nonneg hx_pos.le 3)
    linarith [show (Real.log γ) ^ 3 * (Real.log γ / 2) ^ 2 = (Real.log γ) ^ 5 / 4 by ring]
  rw [matchedWaveSpeedCorrection_sub_twoTerm_eq hA₀ hA_I hγ, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_div, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg Real.pi), abs_of_nonneg (sq_nonneg a),
    abs_of_pos (mul_pos (pow_pos hx_pos 3) (sq_pos_of_pos hxa_pos)),
    abs_of_pos (one_div_pos.mpr (pow_pos hx_pos 4))]
  calc Real.pi ^ 2 * a ^ 2 * |3 * Real.log γ + 2 * a| /
        ((Real.log γ) ^ 3 * (Real.log ((A₀ / A_I) * γ)) ^ 2)
      ≤ Real.pi ^ 2 * a ^ 2 * (4 * Real.log γ) / ((Real.log γ) ^ 5 / 4) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_abs (by positivity))
            (by positivity) hden_lower
    _ = 16 * Real.pi ^ 2 * a ^ 2 * (1 / (Real.log γ) ^ 4) := by
          field_simp [hx_pos.ne']; ring

/-- Corollary: `o((log γ)⁻³)` remainder bound for the two-term logarithmic wavespeed expansion. -/
theorem matchedWaveSpeedCorrection_sub_twoTerm_isLittleO {A₀ A_I : ℝ} (hA₀ : 0 < A₀)
    (hA_I : 0 < A_I) :
    (fun γ ↦ matchedWaveSpeedCorrection A₀ A_I γ - twoTermLogSpeedCorrection A₀ A_I γ) =o[atTop]
      (fun γ ↦ 1 / (Real.log γ) ^ 3) := by
  refine (matchedWaveSpeedCorrection_sub_twoTerm_isBigO hA₀ hA_I).trans_isLittleO ?_
  rw [Asymptotics.isLittleO_iff_tendsto' ?_]
  · have hlim : Tendsto (fun γ : ℝ ↦ (Real.log γ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ
    have hx_ne : Real.log γ ≠ 0 := (Real.log_pos hγ).ne'
    field_simp [hx_ne]
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ h0
    have hx_pos : 0 < Real.log γ := Real.log_pos hγ
    exact absurd h0 (one_div_ne_zero (pow_ne_zero 3 hx_pos.ne'))

/-- **Leading-order universality (`article.tex:478`)**: for any `A₀ > 0` and `A_I > 0`,
`(log γ)² * matchedWaveSpeedCorrection A₀ A_I γ → π²` as `γ → +∞`, independent of `A₀` and `A_I`.
-/
theorem tendsto_log_sq_mul_matchedWaveSpeedCorrection {A₀ A_I : ℝ} (hA₀ : 0 < A₀) (hA_I : 0 < A_I) :
    Tendsto (fun γ ↦ (Real.log γ) ^ 2 * matchedWaveSpeedCorrection A₀ A_I γ)
      atTop (𝓝 (Real.pi ^ 2)) := by
  have hdiv0 : Tendsto (fun γ : ℝ ↦ Real.log (A₀ / A_I) / Real.log γ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hden : Tendsto (fun γ : ℝ ↦ (1 + Real.log (A₀ / A_I) / Real.log γ) ^ 2) atTop (𝓝 1) := by
    simpa only [add_zero, one_pow] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv0).pow 2
  have hlim : Tendsto
      (fun γ : ℝ ↦ Real.pi ^ 2 / (1 + Real.log (A₀ / A_I) / Real.log γ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2)) := by
    have hdiv := (tendsto_const_nhds (x := Real.pi ^ 2)).div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (A_I / A₀))] with γ hγ
  have hγ1 : 1 < γ := lt_of_le_of_lt (le_max_left _ _) hγ
  have hγ_ratio : A_I / A₀ < γ := lt_of_le_of_lt (le_max_right _ _) hγ
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
  have hx_ne : Real.log γ ≠ 0 := (Real.log_pos hγ1).ne'
  obtain ⟨_, hlog_pos⟩ := one_lt_ratio_mul_and_log_pos hA₀ hA_I hγ_ratio
  have hxa_ne : Real.log ((A₀ / A_I) * γ) ≠ 0 := hlog_pos.ne'
  have hlog_prod : Real.log ((A₀ / A_I) * γ) = Real.log γ + Real.log (A₀ / A_I) := by
    rw [Real.log_mul (div_pos hA₀ hA_I).ne' hγ_pos.ne', add_comm]
  rw [matchedWaveSpeedCorrection_def, hlog_prod]
  have hx_add_ne : Real.log γ + Real.log (A₀ / A_I) ≠ 0 := by rwa [← hlog_prod]
  field_simp [hx_ne, hx_add_ne]

/-- Comparison with the Brunet--Derrida Fisher--KPP cutoff wavespeed `fkppCutoffAsymptoticSpeed γ⁻¹`
(`Model.lean`, `article.tex:478`): `matchedWaveSpeed A₀ A_I γ` agrees with
`fkppCutoffAsymptoticSpeed γ⁻¹` up to `O(1 / (log γ)³)` as `γ → +∞`. -/
theorem matchedWaveSpeed_sub_fkppCutoff_isBigO {A₀ A_I : ℝ} (hA₀ : 0 < A₀) (hA_I : 0 < A_I) :
    (fun γ ↦ matchedWaveSpeed A₀ A_I γ - fkppCutoffAsymptoticSpeed γ⁻¹) =O[atTop]
      (fun γ ↦ 1 / (Real.log γ) ^ 3) := by
  have hsub_eq : ∀ γ : ℝ,
      matchedWaveSpeed A₀ A_I γ - fkppCutoffAsymptoticSpeed γ⁻¹ =
        -(2 * Real.pi ^ 2 * Real.log (A_I / A₀) / (Real.log γ) ^ 3 +
          (matchedWaveSpeedCorrection A₀ A_I γ - twoTermLogSpeedCorrection A₀ A_I γ)) := by
    intro γ
    rw [matchedWaveSpeed_def, fkppCutoffAsymptoticSpeed_def, twoTermLogSpeedCorrection_def,
      Real.log_inv, neg_sq]
    ring
  have hlead : (fun γ : ℝ ↦ 2 * Real.pi ^ 2 * Real.log (A_I / A₀) / (Real.log γ) ^ 3) =O[atTop]
      (fun γ ↦ 1 / (Real.log γ) ^ 3) := by
    refine Asymptotics.IsBigO.of_bound |2 * Real.pi ^ 2 * Real.log (A_I / A₀)|
      (Eventually.of_forall fun γ ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_one_div, div_eq_mul_inv, one_div]
  have hrem : (fun γ ↦ matchedWaveSpeedCorrection A₀ A_I γ - twoTermLogSpeedCorrection A₀ A_I γ)
      =O[atTop] (fun γ ↦ 1 / (Real.log γ) ^ 3) :=
    (matchedWaveSpeedCorrection_sub_twoTerm_isLittleO hA₀ hA_I).isBigO
  simpa only [funext hsub_eq] using (hlead.add hrem).neg_left

/-- Subcritical upper bound: for `A₀ > 0`, `A_I > 0`, and `γ > A_I / A₀`, the matched wavespeed
satisfies `matchedWaveSpeed A₀ A_I γ < 2`. -/
theorem matchedWaveSpeed_lt_two {A₀ A_I γ : ℝ} (hA₀ : 0 < A₀) (hA_I : 0 < A_I)
    (hγ : A_I / A₀ < γ) :
    matchedWaveSpeed A₀ A_I γ < 2 := by
  obtain ⟨_, hlog_pos⟩ := one_lt_ratio_mul_and_log_pos hA₀ hA_I hγ
  rw [matchedWaveSpeed_def, matchedWaveSpeedCorrection_def]
  have hpos : 0 < Real.pi ^ 2 / (Real.log ((A₀ / A_I) * γ)) ^ 2 :=
    div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hlog_pos)
  linarith

/-- Strict positivity: for `A₀ > 0`, `A_I > 0`, and `γ > (A_I / A₀) * exp (π / √2)`, the matched
wavespeed satisfies `0 < matchedWaveSpeed A₀ A_I γ`. -/
theorem matchedWaveSpeed_pos {A₀ A_I γ : ℝ} (hA₀ : 0 < A₀) (hA_I : 0 < A_I)
    (hγ : (A_I / A₀) * Real.exp (Real.pi / Real.sqrt 2) < γ) :
    0 < matchedWaveSpeed A₀ A_I γ := by
  have hpi_div_pos : 0 < Real.pi / Real.sqrt 2 :=
    div_pos Real.pi_pos (Real.sqrt_pos.mpr zero_lt_two)
  have hexp_pos : 0 < Real.exp (Real.pi / Real.sqrt 2) := Real.exp_pos _
  have hratio_pos : 0 < A₀ / A_I := div_pos hA₀ hA_I
  have hexp_lt : Real.exp (Real.pi / Real.sqrt 2) < (A₀ / A_I) * γ := by
    have hmul := mul_lt_mul_of_pos_left hγ hratio_pos
    have hid : (A₀ / A_I) * ((A_I / A₀) * Real.exp (Real.pi / Real.sqrt 2)) =
        Real.exp (Real.pi / Real.sqrt 2) := by field_simp [hA₀.ne', hA_I.ne']
    rwa [hid] at hmul
  have hlog_gt : Real.pi / Real.sqrt 2 < Real.log ((A₀ / A_I) * γ) := by
    simpa only [Real.log_exp] using Real.log_lt_log hexp_pos hexp_lt
  have hsq : (Real.pi / Real.sqrt 2) ^ 2 < (Real.log ((A₀ / A_I) * γ)) ^ 2 :=
    pow_lt_pow_left₀ hlog_gt hpi_div_pos.le (by norm_num)
  rw [div_pow, Real.sq_sqrt zero_le_two] at hsq
  have hlog_sq_pos : 0 < (Real.log ((A₀ / A_I) * γ)) ^ 2 := lt_trans (by positivity) hsq
  have hdiv_lt : Real.pi ^ 2 / (Real.log ((A₀ / A_I) * γ)) ^ 2 < 2 :=
    (div_lt_iff₀ hlog_sq_pos).mpr (by linarith)
  rw [matchedWaveSpeed_def, matchedWaveSpeedCorrection_def]
  linarith

/-- Convergence of the matched wavespeed to the critical Fisher--KPP speed `2` as `γ → +∞`. -/
theorem tendsto_matchedWaveSpeed_atTop {A₀ A_I : ℝ} (hA₀ : 0 < A₀) (hA_I : 0 < A_I) :
    Tendsto (matchedWaveSpeed A₀ A_I) atTop (𝓝 2) := by
  have hprod : Tendsto (fun γ : ℝ ↦ (A₀ / A_I) * γ) atTop atTop :=
    Tendsto.const_mul_atTop (div_pos hA₀ hA_I) tendsto_id
  have hsq : Tendsto (fun γ : ℝ ↦ (Real.log ((A₀ / A_I) * γ)) ^ 2) atTop atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (Real.tendsto_log_atTop.comp hprod)
  have hcorr : Tendsto (matchedWaveSpeedCorrection A₀ A_I) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop hsq).congr fun γ ↦ (matchedWaveSpeedCorrection_def A₀ A_I γ).symm
  have hsub : Tendsto (fun γ : ℝ ↦ 2 - matchedWaveSpeedCorrection A₀ A_I γ) atTop (𝓝 2) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub hcorr
  exact hsub.congr fun γ ↦ (matchedWaveSpeed_def A₀ A_I γ).symm

/-- Specialization of `tendsto_matchedWaveSpeed_atTop` to `outerPrefactorA0`. -/
theorem tendsto_matchedWaveSpeed_outerPrefactorA0_atTop {A_I : ℝ} (hA_I : 0 < A_I) :
    Tendsto (matchedWaveSpeed outerPrefactorA0 A_I) atTop (𝓝 2) :=
  tendsto_matchedWaveSpeed_atTop outerPrefactorA0_pos hA_I

/-! ### 3. First-Order Speed Residual `δ₁` and Branch Ordering (`article.tex:480--491`) -/

/-- First-order wavespeed correction residual `δ₁ = 2 - c - π² / [log γ]²` (`article.tex:482`). -/
def speedCorrectionResidual (c γ : ℝ) : ℝ :=
  2 - c - Real.pi ^ 2 / (Real.log γ) ^ 2

theorem speedCorrectionResidual_def (c γ : ℝ) :
    speedCorrectionResidual c γ = 2 - c - Real.pi ^ 2 / (Real.log γ) ^ 2 := by rfl

/-- Evaluation of `speedCorrectionResidual` along `c = matchedWaveSpeed A₀ A_I γ`. -/
theorem speedCorrectionResidual_matchedWaveSpeed (A₀ A_I γ : ℝ) :
    speedCorrectionResidual (matchedWaveSpeed A₀ A_I γ) γ =
      matchedWaveSpeedCorrection A₀ A_I γ - Real.pi ^ 2 / (Real.log γ) ^ 2 := by
  rw [speedCorrectionResidual_def, matchedWaveSpeed_def]; ring

/-- **Second-term coefficient limit (`article.tex:480--485`)**: for `A₀ > 0` and `A_I > 0`,
`(log γ)³ * speedCorrectionResidual (matchedWaveSpeed A₀ A_I γ) γ → 2 π² log(A_I / A₀)` as
`γ → +∞`, isolating the `V_∞`-dependent `O((log γ)⁻³)` correction. -/
theorem tendsto_log_cube_mul_speedCorrectionResidual {A₀ A_I : ℝ} (hA₀ : 0 < A₀) (hA_I : 0 < A_I) :
    Tendsto
      (fun γ ↦ (Real.log γ) ^ 3 * speedCorrectionResidual (matchedWaveSpeed A₀ A_I γ) γ)
      atTop (𝓝 (2 * Real.pi ^ 2 * Real.log (A_I / A₀))) := by
  have hrem_o :
      (fun γ ↦ (Real.log γ) ^ 3 *
        (matchedWaveSpeedCorrection A₀ A_I γ - twoTermLogSpeedCorrection A₀ A_I γ)) =o[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    have h1 := (Asymptotics.isBigO_refl (fun γ : ℝ ↦ (Real.log γ) ^ 3) atTop).mul_isLittleO
      (matchedWaveSpeedCorrection_sub_twoTerm_isLittleO hA₀ hA_I)
    refine h1.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ
    have hx_ne : Real.log γ ≠ 0 := (Real.log_pos hγ).ne'
    field_simp [hx_ne]
  have hrem0 :
      Tendsto
        (fun γ ↦ (Real.log γ) ^ 3 *
          (matchedWaveSpeedCorrection A₀ A_I γ - twoTermLogSpeedCorrection A₀ A_I γ))
        atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp hrem_o
  have hlim :
      Tendsto
        (fun γ ↦ 2 * Real.pi ^ 2 * Real.log (A_I / A₀) +
          (Real.log γ) ^ 3 *
            (matchedWaveSpeedCorrection A₀ A_I γ - twoTermLogSpeedCorrection A₀ A_I γ))
        atTop (𝓝 (2 * Real.pi ^ 2 * Real.log (A_I / A₀))) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := 2 * Real.pi ^ 2 * Real.log (A_I / A₀))).add hrem0
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ
  have hx_ne : Real.log γ ≠ 0 := (Real.log_pos hγ).ne'
  rw [speedCorrectionResidual_matchedWaveSpeed, twoTermLogSpeedCorrection_def]
  field_simp [hx_ne]
  ring

/-- **Branch ordering of wavespeed corrections (`article.tex:484--491`)**: for fixed `A₀ > 0` and
`0 < A_I₁ < A_I₂`, for all `γ > A_I₂ / A₀`, the branch with larger `A_I` has strictly larger
wavespeed correction `δ`. -/
theorem matchedWaveSpeedCorrection_lt_of_lt {A₀ A_I₁ A_I₂ γ : ℝ} (hA₀ : 0 < A₀) (hA_I₁ : 0 < A_I₁)
    (hA_I₁₂ : A_I₁ < A_I₂) (hγ : A_I₂ / A₀ < γ) :
    matchedWaveSpeedCorrection A₀ A_I₁ γ < matchedWaveSpeedCorrection A₀ A_I₂ γ := by
  have hA_I₂ : 0 < A_I₂ := lt_trans hA_I₁ hA_I₁₂
  obtain ⟨hone_lt₂, hlog_pos₂⟩ := one_lt_ratio_mul_and_log_pos hA₀ hA_I₂ hγ
  have hγ_pos : 0 < γ := lt_trans (div_pos hA_I₂ hA₀) hγ
  have hratio_lt : A₀ / A_I₂ < A₀ / A_I₁ := div_lt_div_of_pos_left hA₀ hA_I₁ hA_I₁₂
  have hprod_lt : (A₀ / A_I₂) * γ < (A₀ / A_I₁) * γ := mul_lt_mul_of_pos_right hratio_lt hγ_pos
  have hlog_lt : Real.log ((A₀ / A_I₂) * γ) < Real.log ((A₀ / A_I₁) * γ) :=
    Real.log_lt_log (zero_lt_one.trans hone_lt₂) hprod_lt
  have hsq_lt : (Real.log ((A₀ / A_I₂) * γ)) ^ 2 < (Real.log ((A₀ / A_I₁) * γ)) ^ 2 :=
    pow_lt_pow_left₀ hlog_lt hlog_pos₂.le (by norm_num)
  rw [matchedWaveSpeedCorrection_def, matchedWaveSpeedCorrection_def]
  exact div_lt_div_of_pos_left (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hlog_pos₂) hsq_lt

/-- **Branch ordering of selected wavespeeds (`article.tex:484--491`)**: for fixed `A₀ > 0` and
`0 < A_I₁ < A_I₂`, for all `γ > A_I₂ / A₀`, larger `A_I` yields a strictly smaller traveling-wave
speed `c = 2 - δ`. -/
theorem matchedWaveSpeed_lt_of_lt {A₀ A_I₁ A_I₂ γ : ℝ} (hA₀ : 0 < A₀) (hA_I₁ : 0 < A_I₁)
    (hA_I₁₂ : A_I₁ < A_I₂) (hγ : A_I₂ / A₀ < γ) :
    matchedWaveSpeed A₀ A_I₂ γ < matchedWaveSpeed A₀ A_I₁ γ := by
  rw [matchedWaveSpeed_def, matchedWaveSpeed_def]
  linarith [matchedWaveSpeedCorrection_lt_of_lt hA₀ hA_I₁ hA_I₁₂ hγ]

/-! ### 4. Slow-Wave Gatenby--Gawlinski Interstitial Gap Comparison (`article.tex:507--511`) -/

/-- Leading-order slow-wave interstitial gap width `z₊ = γ₂^{-1/2} log α` in the distinguished
vanishing-diffusivity limit `d → 0`, `γ₂ = O(d)` of the Gatenby--Gawlinski model
(`article.tex:509`). -/
def ggSlowInterstitialGapWidth (γ₂ α : ℝ) : ℝ :=
  Real.log α / Real.sqrt γ₂

theorem ggSlowInterstitialGapWidth_def (γ₂ α : ℝ) :
    ggSlowInterstitialGapWidth γ₂ α = Real.log α / Real.sqrt γ₂ := by rfl

/-- Positivity of `ggSlowInterstitialGapWidth γ₂ α` for `γ₂ > 0` and `α > 1`. -/
theorem ggSlowInterstitialGapWidth_pos {γ₂ α : ℝ} (hγ₂ : 0 < γ₂) (hα : 1 < α) :
    0 < ggSlowInterstitialGapWidth γ₂ α := by
  rw [ggSlowInterstitialGapWidth_def]
  exact div_pos (Real.log_pos hα) (Real.sqrt_pos.mpr hγ₂)

/-- Ratio identity `z₊ / log α = γ₂^{-1/2}` (`article.tex:509`) isolating the `γ₂^{-1/2}` scaling
from the `log α` factor when `α > 0` and `α ≠ 1`. -/
theorem ggSlowInterstitialGapWidth_div_log_alpha (γ₂ : ℝ) {α : ℝ} (hα_pos : 0 < α) (hα_ne : α ≠ 1) :
    ggSlowInterstitialGapWidth γ₂ α / Real.log α = (Real.sqrt γ₂)⁻¹ := by
  have hlog_ne : Real.log α ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hα_pos hα_ne
  rw [ggSlowInterstitialGapWidth_def, div_eq_mul_inv, div_eq_mul_inv, mul_comm (Real.log α),
    mul_assoc, mul_inv_cancel₀ hlog_ne, mul_one]

/-- Divergence of the slow-wave Gatenby--Gawlinski interstitial gap width `z₊ → +∞` as `γ₂ → 0⁺`
for every `α > 1` (`article.tex:507--511`). -/
theorem tendsto_ggSlowInterstitialGapWidth_nhdsGT_zero {α : ℝ} (hα : 1 < α) :
    Tendsto (fun γ₂ ↦ ggSlowInterstitialGapWidth γ₂ α) (𝓝[>] 0) atTop := by
  have hsqrt_gt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun γ₂ hγ₂ ↦ Real.sqrt_pos.mpr hγ₂
  have hinv : Tendsto (fun γ₂ : ℝ ↦ (Real.sqrt γ₂)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsqrt_gt
  have hmul : Tendsto (fun γ₂ : ℝ ↦ Real.log α * (Real.sqrt γ₂)⁻¹) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (Real.log_pos hα) hinv
  exact hmul.congr fun γ₂ ↦ by rw [ggSlowInterstitialGapWidth_def, div_eq_mul_inv]

/-! ### 5. End-to-End Canonical Outer--Intermediate--Inner Matching Theorem -/

/-- **Main Large-Death-Rate Asymptotic Wavespeed and Interstitial Gap Theorem
(`\eqref{eq:asymptoticDelta}`, `\eqref{eq:intermediateRegionSize}`,
`\eqref{eq:intermediateRegionSizeInGamma}`, `article.tex:460--498`)**:
for every far-field resident population `V_∞ ∈ (0, 1)`, combining the canonical outer critical
Fisher--KPP traveling front (`outerPrefactorA0 > 0`) and the canonical repaired fast-mode inner
branch (`innerPrefactorAI V_inf > 0`) determines the matched wavespeed correction
`δ(γ) = matchedWaveSpeedCorrection outerPrefactorA0 (innerPrefactorAI V_inf) γ` and wavespeed
`c(γ) = 2 - δ(γ)` satisfying:
1. `0 < outerPrefactorA0` and `0 < innerPrefactorAI V_inf`;
2. exact prefactor matching `A₀ exp(-π / √(δ(γ))) = A_I(V_∞) γ⁻¹` for all `γ > A_I(V_∞) / A₀`;
3. two-term logarithmic wavespeed expansion
   `δ(γ) - (π² / [log γ]² + 2 π² log(A_I(V_∞) / A₀) / [log γ]³) = O(1 / (log γ)⁴)` as `γ → +∞`;
4. second-term residual limit `(log γ)³ δ₁(γ) → 2 π² log(A_I(V_∞) / A₀)` and wavespeed limit
   `c(γ) → 2` as `γ → +∞`;
5. exact interstitial gap width `z_I(γ) - z₀ = π / √(δ(γ)) = log γ + log(A₀ / A_I(V_∞))` and
   leading-order logarithmic scaling `(z_I(γ) - z₀) / log γ → 1` as `γ → +∞`. -/
theorem canonical_asymptotic_wavespeed_and_gap {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    let A₀ := outerPrefactorA0
    let A_I := innerPrefactorAI V_inf
    let δ := matchedWaveSpeedCorrection A₀ A_I
    let c := matchedWaveSpeed A₀ A_I
    (0 < A₀ ∧ 0 < A_I) ∧
      (∀ γ : ℝ, A_I / A₀ < γ → 0 < δ γ ∧ A₀ * Real.exp (-Real.pi / Real.sqrt (δ γ)) = A_I * γ⁻¹) ∧
      ((fun γ ↦ δ γ - twoTermLogSpeedCorrection A₀ A_I γ) =O[atTop]
        fun γ ↦ 1 / (Real.log γ) ^ 4) ∧
      Tendsto (fun γ ↦ (Real.log γ) ^ 3 * speedCorrectionResidual (c γ) γ)
        atTop (𝓝 (2 * Real.pi ^ 2 * Real.log (A_I / A₀))) ∧
      Tendsto c atTop (𝓝 2) ∧
      (∀ γ : ℝ, A_I / A₀ < γ →
        matchedGapWidth (δ γ) = Real.log γ + Real.log (A₀ / A_I)) ∧
      Tendsto (fun γ ↦ matchedGapWidth (δ γ) / Real.log γ) atTop (𝓝 1) := by
  intro A₀ A_I δ c
  have hA₀ : 0 < A₀ := outerPrefactorA0_pos
  have hAI : 0 < A_I := innerPrefactorAI_pos hV0 hV1
  refine ⟨⟨hA₀, hAI⟩, fun γ hγ ↦ ?_,
    matchedWaveSpeedCorrection_sub_twoTerm_isBigO hA₀ hAI,
    tendsto_log_cube_mul_speedCorrectionResidual hA₀ hAI,
    tendsto_matchedWaveSpeed_atTop hA₀ hAI,
    fun γ hγ ↦ matchedGapWidth_eq_log_add hA₀ hAI hγ,
    tendsto_matchedGapWidth_div_log hA₀ hAI⟩
  obtain ⟨_, hlog_pos⟩ := one_lt_ratio_mul_and_log_pos hA₀ hAI hγ
  have hδ_pos : 0 < δ γ := by
    dsimp only [δ, matchedWaveSpeedCorrection]
    exact div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hlog_pos)
  exact ⟨hδ_pos, (matched_prefactor_iff hA₀ hAI hδ_pos hγ).mpr rfl⟩

end Papers.arxiv_2411_12232
