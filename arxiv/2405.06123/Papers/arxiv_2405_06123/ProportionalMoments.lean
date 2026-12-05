module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Paola Paraggio,
   "Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous
   birth-death process", arXiv:2405.06123v1, https://arxiv.org/abs/2405.06123. Original paper
   copyright (c) 2024 the author(s); accepted in Mathematical Methods in the Applied Sciences,
   copyright John Wiley & Sons Ltd., licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06123.ProportionalRates
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Proportional Intensities: `Y(t)` Moments and Correlation (`arXiv:2405.06123v1`, Sections 6.2–6.3)

This module formalizes Sections 6.2 and 6.3 of Di Crescenzo and Paraggio (`arXiv:2405.06123v1`)
for proportional time-inhomogeneous rates `λ(t) = ρ μ(t)` (`ρ > 0`) under standard Lean axioms:

1. **Conditional Moments, Convexity, and Dispersion for `Y(t)` (Section 6.2, `\label{mYprop}`,
   `\label{tab:Tabella2}`, `\label{m2Yprop}`)**:
   Closed forms `phiYFun_prop`, `meanY_prop`, `secondMomentY_prop`, `varY_prop`, `fanoY_prop`,
   `cvY_prop`, strict monotonicity, second derivative `hasDerivWithinAt_deriv_meanY_prop`,
   convexity/concavity criteria `convexOn_meanY_prop` and `concaveOn_meanY_prop`, the sharp
   Table 2 equivalence `meanX_gt_meanY_iff_prop` and `meanY_lt_meanX_prop`, finite and infinite
   cumulative-intensity limits, and canonical-process counterexamples to Erratum #8 (Table 2
   inequality direction for `0 < ρ < 1`) and Erratum #9 (the `m_{2,Y}` limit numerator for
   `ρ < 1`).
2. **Mixed Moment, Covariance, and Adimensional Correlation Index (Section 6.3)**:
   Closed forms `mixedMoment_prop`, `covXY_prop`, `hasDerivWithinAt_covXY_prop_zero`, and
   `corrIndex_prop`, large-`j`, finite-`M`, infinite-`M`, and right-hand `t → 0⁺` limits
   (`tendsto_corrIndex_prop_nhdsGT_zero` giving `1 - 1 / j < 1` for all `ρ > 0` and `j ≥ 1`),
   and canonical-process counterexamples to Erratum #10 (missing `1 / j` factor in `2 / (j(ρ - 1))`)
   and Erratum #11 (claiming `r(0⁺; j) > 1` for `ρ > 1`).

## Source correspondence

* `Paper-MMAS-arXiv.tex`, Section 6 (`\label{Section9}`):
  - Section 6.2 (`\label{mYprop}`, `\label{tab:Tabella2}`, `\label{m2Yprop}`): `meanY_prop`,
    `hasDerivWithinAt_deriv_meanY_prop`, `convexOn_meanY_prop`, `concaveOn_meanY_prop`,
    `meanX_gt_meanY_iff_prop`, `meanY_lt_meanX_prop`, `secondMomentY_prop`, `varY_prop`,
    `fanoY_prop`, `cvY_prop`, `tendsto_Y_moments_prop_of_tendsto`,
    `tendsto_meanY_secondMomentY_prop_atTop`, `tendsto_varY_fanoY_cvY_prop_atTop`.
  - Section 6.3: `mixedMoment_prop`, `covXY_prop`, `hasDerivWithinAt_covXY_prop_zero`,
    `corrIndex_prop`, `tendsto_corrIndex_prop_atTop_j`,
    `tendsto_mixedMoment_corrIndex_prop_of_tendsto`, `tendsto_mixedMoment_corrIndex_prop_atTop`,
    `tendsto_corrIndex_prop_nhdsGT_zero`.

## Formalization notes

* Erratum #8 (Table 2, `\label{tab:Tabella2}`): for `0 < ρ < 1`, `m_X(t; j) > m_Y(t; j)` is
  equivalent to `M(t) < log(1 / (2 - ρ)) / (ρ - 1)`, not `>` (`erratum_prop_table2_counterexample`).
* Erratum #9 (Section 6.2): for `0 < ρ < 1`, `lim_{t → ∞} m_{2,Y}(t; j)` has numerator
  `j (j (ρ - 1) - ρ (ρ + 1))`, not `j (j (ρ - 1) + (3 - 5 ρ) ρ)`
  (`erratum_prop_secondMomentY_limit_counterexample`).
* Erratum #10 (Section 6.3): `r(t; j)` and `lim_{t → ∞} r(t; j)` (`ρ > 1`) have term
  `2 / (j (ρ - 1))`, missing `1 / j` in the source (`erratum_prop_corrIndex_counterexample`).
* Erratum #11 (Section 6.3): `lim_{t → 0⁺} r(t; j) = 1 - 1 / j < 1` for all `ρ > 0` and `j ≥ 1`,
  refuting the claim `r(0, j) > 1` for `ρ > 1` (`erratum_prop_corrIndex_rightLimit_counterexample`).
-/

public section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2405_06123

section SharedHelpers

private lemma eq_on_Ici_zero {f : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f 0 (Set.Ici 0) s)
    (hf0 : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) : f t = 0 := by
  rw [eq_on_Ici_of_hasDerivWithinAt_zero hf ht, hf0]

private lemma tendsto_exp_mul_atTop_of_neg {mu : ℝ → ℝ} {c : ℝ} (hc : c < 0)
    (htend : Tendsto (cumInact mu) atTop atTop) :
    Tendsto (fun t ↦ Real.exp (c * cumInact mu t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (htend.const_mul_atTop_of_neg hc)

private lemma tendsto_exp_mul_atTop_of_pos {mu : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (htend : Tendsto (cumInact mu) atTop atTop) :
    Tendsto (fun t ↦ Real.exp (c * cumInact mu t)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hc htend)

private lemma tendsto_cumInact_mul_exp_atTop_of_neg {mu : ℝ → ℝ} {c : ℝ} (hc : c < 0)
    (htend : Tendsto (cumInact mu) atTop atTop) :
    Tendsto (fun t ↦ cumInact mu t * Real.exp (c * cumInact mu t)) atTop (𝓝 0) := by
  have hc_pos : 0 < -c := neg_pos.mpr hc
  have h0 : Tendsto (fun t ↦ (-c)⁻¹ * ((-c * cumInact mu t) ^ 1 *
      Real.exp (-(-c * cumInact mu t)))) atTop (𝓝 ((-c)⁻¹ * 0)) :=
    tendsto_const_nhds.mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Tendsto.const_mul_atTop hc_pos htend))
  rw [mul_zero] at h0
  refine h0.congr fun t ↦ ?_
  rw [pow_one, show -(-c * cumInact mu t) = c * cumInact mu t by ring]
  have hc0 : c ≠ 0 := hc.ne
  have hne : -c ≠ 0 := hc_pos.ne'
  field_simp

end SharedHelpers

/-! ### 1. Section 6.2: Conditional moments, convexity, Table 2, and dispersion for `Y(t)` -/

section InactivesMoments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Closed-form `φ_Y(t)` for proportional intensities `λ(t) = ρ μ(t)`. -/
theorem phiYFun_prop {mu : ℝ → ℝ} (rho : ℝ) (hmu : ContinuousOn mu (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    phiYFun (fun s ↦ rho * mu s) mu t =
      if rho ≠ 1 then rho / (rho - 1) * (Real.exp ((rho - 1) * cumInact mu t) - 1)
      else cumInact mu t := by
  have hlam : ContinuousOn (fun s ↦ rho * mu s) (Set.Ici 0) := continuousOn_const.mul hmu
  by_cases hne : rho ≠ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hne).elim]
    let g : ℝ → ℝ := fun s ↦ phiYFun (fun τ ↦ rho * mu τ) mu s -
      rho / (rho - 1) * (Real.exp ((rho - 1) * cumInact mu s) - 1)
    have hg : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs ↦ by
      have h2 := ((hasDerivWithinAt_cumInact hmu hs).const_mul (rho - 1)).exp.sub
        (hasDerivWithinAt_const s (Set.Ici 0) 1)
      refine ((hasDerivWithinAt_phiYFun hlam hmu hs).sub
        (h2.const_mul (rho / (rho - 1)))).congr_deriv ?_
      rw [etaFun_prop rho hmu hs]
      have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
      field_simp; ring
    exact sub_eq_zero.mp (eq_on_Ici_zero hg (by simp [g]) ht)
  · push Not at hne; subst hne
    rw [ite_eq_right_iff.mpr (fun h ↦ (h rfl).elim), phiYFun_apply, cumInact_apply]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht] at hτ
    rw [etaFun_prop 1 hmu hτ.1, sub_self, zero_mul, Real.exp_zero, mul_one, one_mul]

/-- **Eq. `\label{mYprop}`**: closed-form conditional expected value `m_Y(t; j)` for `t ≥ 0`. -/
theorem meanY_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t = if rho ≠ 1 then
        (j : ℝ) / (rho - 1) * (Real.exp ((rho - 1) * cumInact mu t) - 1)
      else (j : ℝ) * cumInact mu t := by
  have hlam : ContinuousOn (fun s ↦ rho * mu s) (Set.Ici 0) := continuousOn_const.mul hmu
  have hlam_nn : ∀ s ≥ 0, 0 ≤ rho * mu s := fun s hs ↦ mul_nonneg hrho.le (hmu_nn s hs)
  rw [meanY_eq P X Y hlam hmu hlam_nn hmu_nn j ht, phiYFun_prop rho hmu ht, etaFun_prop rho hmu ht]
  split_ifs with hne
  · have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne; field_simp; ring
  · push Not at hne; subst hne; simp

/-- Strict positivity of `meanY P Y t` whenever `1 ≤ j`, `t ≥ 0`, and `0 < M(t)`. -/
theorem meanY_prop_pos (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) (hM : 0 < cumInact mu t) :
    0 < meanY P Y t := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  rw [meanY_prop P X Y hrho hmu hmu_nn j ht]
  split_ifs with hne
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hexp : Real.exp ((rho - 1) * cumInact mu t) < 1 :=
        Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hM)
      exact mul_pos_of_neg_of_neg
        (div_neg_of_pos_of_neg hj_pos (sub_neg.mpr hlt)) (sub_neg.mpr hexp)
    · have hexp : 1 < Real.exp ((rho - 1) * cumInact mu t) :=
        Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hgt) hM)
      exact mul_pos (div_pos hj_pos (sub_pos.mpr hgt)) (sub_pos.mpr hexp)
  · exact mul_pos hj_pos hM

/-- Derivative of `m_Y(t; j)` within `[0, ∞)`. -/
theorem hasDerivWithinAt_meanY_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (meanY P Y)
      ((j : ℝ) * mu t * Real.exp ((rho - 1) * cumInact mu t)) (Set.Ici 0) t := by
  have hlam : ContinuousOn (fun s ↦ rho * mu s) (Set.Ici 0) := continuousOn_const.mul hmu
  have hlam_nn : ∀ s ≥ 0, 0 ≤ rho * mu s := fun s hs ↦ mul_nonneg hrho.le (hmu_nn s hs)
  refine (hasDerivWithinAt_meanY P X Y hlam hmu hlam_nn hmu_nn j ht).congr_deriv ?_
  rw [meanX_prop P X Y hrho hmu hmu_nn j ht]; ring

/-- Strict monotonicity of `m_Y(t; j)` on `[0, ∞)` when `1 ≤ j` and `μ > 0`. -/
theorem strictMonoOn_meanY_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_pos : ∀ t ≥ 0, 0 < mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j] :
    StrictMonoOn (meanY P Y) (Set.Ici 0) := by
  have hmu_nn : ∀ t ≥ 0, 0 ≤ mu t := fun t ht ↦ (hmu_pos t ht).le
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun _ ht ↦ (hasDerivWithinAt_meanY_prop P X Y hrho hmu hmu_nn j ht).continuousWithinAt)
    (fun _ ht ↦ (hasDerivWithinAt_meanY_prop P X Y hrho hmu hmu_nn j
      (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ ?_)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  exact mul_pos (mul_pos hj_pos (hmu_pos t (interior_subset ht))) (Real.exp_pos _)

/-- Second derivative formula for `m_Y(t; j)` (Section 6.2). -/
theorem hasDerivWithinAt_deriv_meanY_prop {mu : ℝ → ℝ} {rho mu' : ℝ}
    (hmu : ContinuousOn mu (Set.Ici 0)) (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hmu' : HasDerivWithinAt mu mu' (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ (j : ℝ) * mu s * Real.exp ((rho - 1) * cumInact mu s))
      ((j : ℝ) * Real.exp ((rho - 1) * cumInact mu t) * (mu' + mu t ^ 2 * (rho - 1)))
      (Set.Ici 0) t := by
  have hexp := ((hasDerivWithinAt_cumInact hmu ht).const_mul (rho - 1)).exp
  refine ((hmu'.const_mul (j : ℝ)).mul hexp).congr_deriv ?_
  ring

/-- Convexity of `m_Y(t; j)` on `[0, ∞)` when `1 ≤ ρ` and `μ` is monotone on `[0, ∞)`. -/
theorem convexOn_meanY_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (h1 : 1 ≤ rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (hmono : MonotoneOn mu (Set.Ici 0)) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j] :
    ConvexOn ℝ (Set.Ici 0) (meanY P Y) := by
  have hrho : 0 < rho := by linarith
  have hder : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt (meanY P Y) ((j : ℝ) * mu s * Real.exp ((rho - 1) * cumInact mu s)) s := by
    intro s hs; rw [interior_Ici] at hs
    exact (hasDerivWithinAt_meanY_prop P X Y hrho hmu hmu_nn j hs.le).hasDerivAt (Ici_mem_nhds hs)
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0)
    (fun _ ht ↦ (hasDerivWithinAt_meanY_prop P X Y hrho hmu hmu_nn j ht).continuousWithinAt)
    (fun s hs ↦ (hder s hs).differentiableAt.differentiableWithinAt) ?_
  intro a ha b hb hab
  rw [(hder a ha).deriv, (hder b hb).deriv]
  rw [interior_Ici] at ha hb
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (hmono ha.le hb.le hab) (Nat.cast_nonneg _))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (monotoneOn_cumInact hmu hmu_nn ha.le hb.le hab) (sub_nonneg.mpr h1)))
    (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg _) (hmu_nn b hb.le))

/-- Concavity of `m_Y(t; j)` on `[0, ∞)` when `0 < ρ ≤ 1` and `μ` is antitone on `[0, ∞)`. -/
theorem concaveOn_meanY_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (h1 : rho ≤ 1)
    (hmu : ContinuousOn mu (Set.Ici 0)) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (hanti : AntitoneOn mu (Set.Ici 0)) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j] :
    ConcaveOn ℝ (Set.Ici 0) (meanY P Y) := by
  have hder : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt (meanY P Y) ((j : ℝ) * mu s * Real.exp ((rho - 1) * cumInact mu s)) s := by
    intro s hs; rw [interior_Ici] at hs
    exact (hasDerivWithinAt_meanY_prop P X Y hrho hmu hmu_nn j hs.le).hasDerivAt (Ici_mem_nhds hs)
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
    (fun _ ht ↦ (hasDerivWithinAt_meanY_prop P X Y hrho hmu hmu_nn j ht).continuousWithinAt)
    (fun s hs ↦ (hder s hs).differentiableAt.differentiableWithinAt) ?_
  intro a ha b hb hab
  rw [(hder a ha).deriv, (hder b hb).deriv]
  rw [interior_Ici] at ha hb
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (hanti ha.le hb.le hab) (Nat.cast_nonneg _))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (monotoneOn_cumInact hmu hmu_nn ha.le hb.le hab) (sub_nonpos.mpr h1)))
    (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg _) (hmu_nn a ha.le))

/-- **Sharp Table 2 equivalence (`\label{tab:Tabella2}`, fixing Erratum #8)**: for `0 < ρ < 2`,
`1 ≤ j`, and `t ≥ 0`, `m_X(t; j) > m_Y(t; j)` iff `M(t) < log(1 / (2 - ρ)) / (ρ - 1)` (`ρ ≠ 1`)
or `M(t) < 1` (`ρ = 1`). -/
theorem meanX_gt_meanY_iff_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hlt2 : rho < 2)
    (hmu : ContinuousOn mu (Set.Ici 0)) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t > meanY P Y t ↔
      if rho ≠ 1 then cumInact mu t < Real.log (1 / (2 - rho)) / (rho - 1)
      else cumInact mu t < 1 := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  rw [meanX_prop P X Y hrho hmu hmu_nn j ht, meanY_prop P X Y hrho hmu hmu_nn j ht]
  split_ifs with hne
  · have h2r : 0 < 2 - rho := sub_pos.mpr hlt2
    have hinv : 0 < 1 / (2 - rho) := div_pos one_pos h2r
    rw [show (j : ℝ) / (rho - 1) * (Real.exp ((rho - 1) * cumInact mu t) - 1) =
        (j : ℝ) * ((Real.exp ((rho - 1) * cumInact mu t) - 1) / (rho - 1)) by ring,
      gt_iff_lt, mul_lt_mul_iff_right₀ hj_pos]
    rcases lt_or_gt_of_ne hne with hlt1 | hgt1
    · have hr1 : rho - 1 < 0 := sub_neg.mpr hlt1
      rw [div_lt_iff_of_neg hr1, lt_div_iff_of_neg hr1, Real.log_lt_iff_lt_exp hinv,
        div_lt_iff₀ h2r, mul_comm (cumInact mu t) (rho - 1)]
      constructor <;> intro h <;> linarith
    · have hr1 : 0 < rho - 1 := sub_pos.mpr hgt1
      rw [div_lt_iff₀ hr1, lt_div_iff₀ hr1, Real.lt_log_iff_exp_lt hinv,
        lt_div_iff₀ h2r, mul_comm (cumInact mu t) (rho - 1)]
      constructor <;> intro h <;> linarith
  · push Not at hne; subst hne
    simp only [sub_self, zero_mul, Real.exp_zero, mul_one, gt_iff_lt,
      mul_lt_iff_lt_one_right hj_pos]

/-- Second regime of Table 2 (`\label{tab:Tabella2}`): when `2 ≤ ρ`, `m_Y(t; j) < m_X(t; j)` for
all `t ≥ 0` (`1 ≤ j`). -/
theorem meanY_lt_meanX_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hle2 : 2 ≤ rho)
    (hmu : ContinuousOn mu (Set.Ici 0)) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t < meanX P X t := by
  have hrho : 0 < rho := by linarith
  have hne : rho ≠ 1 := by linarith
  have hr1 : 0 < rho - 1 := by linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  rw [meanY_prop P X Y hrho hmu hmu_nn j ht, meanX_prop P X Y hrho hmu hmu_nn j ht,
    ite_eq_left_iff.mpr fun h ↦ (h hne).elim]
  have hdiff : (j : ℝ) * Real.exp ((rho - 1) * cumInact mu t) -
      (j : ℝ) / (rho - 1) * (Real.exp ((rho - 1) * cumInact mu t) - 1) =
      (j : ℝ) / (rho - 1) * ((rho - 2) * Real.exp ((rho - 1) * cumInact mu t) + 1) := by
    field_simp; ring
  rw [← sub_pos, hdiff]
  exact mul_pos (div_pos hj_pos hr1) (by nlinarith [Real.exp_pos ((rho - 1) * cumInact mu t)])

/-- **Erratum #8 counterexample (Table 2, `\label{tab:Tabella2}`)**: for `ρ = 1 / 2`, `μ ≡ 1`,
`j = 1`, `t = 3`, `M(3) > log(1 / (2 - ρ)) / (ρ - 1)` holds yet `m_X(3; 1) ≤ m_Y(3; 1)`. -/
theorem erratum_prop_table2_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun _ ↦ (1 / 2 : ℝ) * 1) (fun _ ↦ 1) 1),
      cumInact (fun _ ↦ (1 : ℝ)) 3 >
        1 / ((1 / 2 : ℝ) - 1) * Real.log (1 / (2 - (1 / 2 : ℝ))) ∧
      ¬ (meanX P canonicalSpreaders 3 > meanY P canonicalInactives 3) := by
  let P := canonicalMeasure (fun _ : ℝ ↦ (1 / 2 : ℝ) * 1) (fun _ ↦ 1)
    continuousOn_const continuousOn_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ zero_le_one) 1
  have hM3 : cumInact (fun _ ↦ (1 : ℝ)) 3 = 3 := by simp [cumInact_apply]
  have hlog_le : Real.log (3 / 2) ≤ 1 / 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2); linarith
  refine ⟨P, inferInstance, inferInstance, ?_, ?_⟩
  · have hlog_eq : 1 / ((1 / 2 : ℝ) - 1) * Real.log (1 / (2 - (1 / 2 : ℝ))) =
        2 * Real.log (3 / 2) := by
      rw [show (1 / (2 - (1 / 2 : ℝ)) : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
    rw [hM3, hlog_eq]; linarith
  · rw [meanX_gt_meanY_iff_prop (rho := 1 / 2) P canonicalSpreaders canonicalInactives
      (by norm_num) (by norm_num) continuousOn_const (fun _ _ ↦ zero_le_one) le_rfl
      (by norm_num : (0 : ℝ) ≤ 3), ite_eq_left_iff.mpr (by norm_num)]
    have hlog_eq : Real.log (1 / (2 - (1 / 2 : ℝ))) / ((1 / 2 : ℝ) - 1) =
        2 * Real.log (3 / 2) := by
      rw [show (1 / (2 - (1 / 2 : ℝ)) : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
    rw [hM3, hlog_eq]; linarith

/-- Closed-form `γ(t)` for proportional intensities `λ(t) = ρ μ(t)`. -/
theorem gammaFun_prop {mu : ℝ → ℝ} (rho : ℝ) (hmu : ContinuousOn mu (Set.Ici 0))
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    gammaFun (fun s ↦ rho * mu s) mu j t =
      if rho ≠ 1 then
        ((j : ℝ) - 1 + 2 * rho / (rho - 1)) * (Real.exp ((rho - 1) * cumInact mu t) - 1) /
          (rho - 1) - 2 * rho / (rho - 1) * cumInact mu t
      else cumInact mu t * ((j : ℝ) - 1 + cumInact mu t) := by
  have hlam : ContinuousOn (fun s ↦ rho * mu s) (Set.Ici 0) := continuousOn_const.mul hmu
  by_cases hne : rho ≠ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hne).elim]
    let g : ℝ → ℝ := fun s ↦ gammaFun (fun τ ↦ rho * mu τ) mu j s -
      (((j : ℝ) - 1 + 2 * rho / (rho - 1)) * (Real.exp ((rho - 1) * cumInact mu s) - 1) /
        (rho - 1) - 2 * rho / (rho - 1) * cumInact mu s)
    have hg : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs ↦ by
      have hM := hasDerivWithinAt_cumInact hmu hs
      have hexp := ((hM.const_mul (rho - 1)).exp.sub (hasDerivWithinAt_const s (Set.Ici 0) 1))
      have h1 := (hexp.const_mul ((j : ℝ) - 1 + 2 * rho / (rho - 1))).div_const (rho - 1)
      have h2 := hM.const_mul (2 * rho / (rho - 1))
      refine ((hasDerivWithinAt_gammaFun hlam hmu j hs).sub (h1.sub h2)).congr_deriv ?_
      rw [etaFun_prop rho hmu hs, phiXFun_prop rho hmu hs,
        ite_eq_left_iff.mpr fun h ↦ (h hne).elim, Real.exp_neg]
      have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hexp0 : Real.exp ((rho - 1) * cumInact mu s) ≠ 0 := Real.exp_ne_zero _
      field_simp; ring
    exact sub_eq_zero.mp (eq_on_Ici_zero hg (by simp [g]) ht)
  · push Not at hne; subst hne
    rw [ite_eq_right_iff.mpr fun h ↦ (h rfl).elim]
    let g : ℝ → ℝ := fun s ↦ gammaFun (fun τ ↦ 1 * mu τ) mu j s -
      cumInact mu s * ((j : ℝ) - 1 + cumInact mu s)
    have hg : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs ↦ by
      have hM := hasDerivWithinAt_cumInact hmu hs
      have h2 := hM.mul ((hasDerivWithinAt_const s (Set.Ici 0) ((j : ℝ) - 1)).add hM)
      refine ((hasDerivWithinAt_gammaFun hlam hmu j hs).sub h2).congr_deriv ?_
      rw [etaFun_prop 1 hmu hs, phiXFun_prop 1 hmu hs,
        ite_eq_right_iff.mpr fun h ↦ (h rfl).elim]
      simp; ring
    exact sub_eq_zero.mp (eq_on_Ici_zero hg (by simp [g]) ht)

/-- **Eq. `\label{m2Yprop}`**: closed-form conditional second moment `m_{2,Y}(t; j)` for `t ≥ 0`. -/
theorem secondMomentY_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) :
    secondMomentY P Y t =
      if rho ≠ 1 then
        (j : ℝ) * (rho + 1 - 2 * (j : ℝ)) / (rho - 1) ^ 2 *
            (Real.exp ((rho - 1) * cumInact mu t) - 1) -
          4 * rho * (j : ℝ) / (rho - 1) ^ 2 * cumInact mu t *
            Real.exp ((rho - 1) * cumInact mu t) +
          (j : ℝ) * (1 + (j : ℝ) * (rho - 1) + rho) / (rho - 1) ^ 3 *
            (Real.exp (2 * (rho - 1) * cumInact mu t) - 1)
      else
        (j : ℝ) / 3 * cumInact mu t *
          (3 + 3 * ((j : ℝ) - 1) * cumInact mu t + 2 * cumInact mu t ^ 2) := by
  have hlam : ContinuousOn (fun s ↦ rho * mu s) (Set.Ici 0) := continuousOn_const.mul hmu
  have hlam_nn : ∀ s ≥ 0, 0 ≤ rho * mu s := fun s hs ↦ mul_nonneg hrho.le (hmu_nn s hs)
  have hm20 : secondMomentY P Y 0 = 0 := by
    rw [secondMomentY_def]
    have hcongr : (fun ω ↦ (Y 0 ω : ℝ) ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      (IsTwoDimBirthDeathProcess.init_Y (P := P) (X := X) (Y := Y)
        (lam := fun s ↦ rho * mu s) (mu := mu) (j := j)).mono fun ω hω ↦ by simp [hω]
    rw [integral_congr_ae hcongr, integral_zero]
  by_cases hne : rho ≠ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hne).elim]
    let rhs : ℝ → ℝ := fun s ↦
      (j : ℝ) * (rho + 1 - 2 * (j : ℝ)) / (rho - 1) ^ 2 *
          (Real.exp ((rho - 1) * cumInact mu s) - 1) -
        4 * rho * (j : ℝ) / (rho - 1) ^ 2 * cumInact mu s *
          Real.exp ((rho - 1) * cumInact mu s) +
        (j : ℝ) * (1 + (j : ℝ) * (rho - 1) + rho) / (rho - 1) ^ 3 *
          (Real.exp (2 * (rho - 1) * cumInact mu s) - 1)
    let g : ℝ → ℝ := fun s ↦ secondMomentY P Y s - rhs s
    have hg : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs ↦ by
      have hM := hasDerivWithinAt_cumInact hmu hs
      have hE1 := (hM.const_mul (rho - 1)).exp
      have hE2 := (hM.const_mul (2 * (rho - 1))).exp
      have hT1 := (hE1.sub_const 1).const_mul ((j : ℝ) * (rho + 1 - 2 * (j : ℝ)) / (rho - 1) ^ 2)
      have hT2 := (hM.const_mul (4 * rho * (j : ℝ) / (rho - 1) ^ 2)).mul hE1
      have hT3 := (hE2.sub_const 1).const_mul ((j : ℝ) * (1 + (j : ℝ) * (rho - 1) + rho) /
        (rho - 1) ^ 3)
      have hR := (hT1.sub hT2).add hT3
      have hL := hasDerivWithinAt_secondMomentY P X Y hlam hmu hlam_nn hmu_nn j hs
      refine (hL.sub hR).congr_deriv ?_
      rw [mixedMoment_eq P X Y hlam hmu hlam_nn hmu_nn j hs,
        meanX_prop P X Y hrho hmu hmu_nn j hs, gammaFun_prop rho hmu j hs,
        ite_eq_left_iff.mpr fun h ↦ (h hne).elim,
        show 2 * (rho - 1) * cumInact mu s = (2 : ℕ) * ((rho - 1) * cumInact mu s) by
          push_cast; ring,
        Real.exp_nat_mul]
      have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
      field_simp; ring
    exact sub_eq_zero.mp (eq_on_Ici_zero hg (by simp [g, rhs, hm20]) ht)
  · push Not at hne; subst hne
    rw [ite_eq_right_iff.mpr fun h ↦ (h rfl).elim]
    let rhs : ℝ → ℝ := fun s ↦ (j : ℝ) / 3 * cumInact mu s *
      (3 + 3 * ((j : ℝ) - 1) * cumInact mu s + 2 * cumInact mu s ^ 2)
    let g : ℝ → ℝ := fun s ↦ secondMomentY P Y s - rhs s
    have hg : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs ↦ by
      have hM := hasDerivWithinAt_cumInact hmu hs
      have hpoly := ((hasDerivWithinAt_const s (Set.Ici 0) (3 : ℝ)).add
        (hM.const_mul (3 * ((j : ℝ) - 1)))).add ((hM.pow 2).const_mul 2)
      have hR := (hM.const_mul ((j : ℝ) / 3)).mul hpoly
      have hL := hasDerivWithinAt_secondMomentY P X Y hlam hmu hlam_nn hmu_nn j hs
      refine (hL.sub hR).congr_deriv ?_
      rw [mixedMoment_eq P X Y hlam hmu hlam_nn hmu_nn j hs,
        meanX_prop P X Y hrho hmu hmu_nn j hs, gammaFun_prop 1 hmu j hs,
        ite_eq_right_iff.mpr fun h ↦ (h rfl).elim]
      simp; ring
    exact sub_eq_zero.mp (eq_on_Ici_zero hg (by simp [g, rhs, hm20]) ht)

/-- Closed-form conditional variance `Var_Y(t; j)` for proportional intensities (`t ≥ 0`), showing
exact linearity in `j`. -/
theorem varY_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) :
    varY P Y t = if rho ≠ 1 then
        let L := (rho - 1) * cumInact mu t
        (j : ℝ) * ((rho + 1) * Real.exp (2 * L) + (rho ^ 2 - 4 * rho * L - 1) * Real.exp L -
          rho * (rho + 1)) / (rho - 1) ^ 3
      else (j : ℝ) * cumInact mu t * (3 - 3 * cumInact mu t + 2 * cumInact mu t ^ 2) / 3 := by
  have hlam : ContinuousOn (fun s ↦ rho * mu s) (Set.Ici 0) := continuousOn_const.mul hmu
  have hlam_nn : ∀ s ≥ 0, 0 ≤ rho * mu s := fun s hs ↦ mul_nonneg hrho.le (hmu_nn s hs)
  rw [varY_eq_secondMoment_sub P X Y hlam hmu hlam_nn hmu_nn j ht,
    secondMomentY_prop P X Y hrho hmu hmu_nn j ht, meanY_prop P X Y hrho hmu hmu_nn j ht]
  split_ifs with hne
  · dsimp only
    rw [show 2 * ((rho - 1) * cumInact mu t) =
          (2 : ℕ) * ((rho - 1) * cumInact mu t) by push_cast; ring,
      show 2 * (rho - 1) * cumInact mu t =
          (2 : ℕ) * ((rho - 1) * cumInact mu t) by push_cast; ring,
      Real.exp_nat_mul]
    have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
    field_simp; ring
  · ring

/-- Closed-form Fano factor `D_Y(t; j)` for `1 ≤ j`, `t ≥ 0`, and `0 < M(t)`. -/
theorem fanoY_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) (hM : 0 < cumInact mu t) :
    fanoY P Y t = if rho ≠ 1 then
        let L := (rho - 1) * cumInact mu t
        ((rho + 1) * Real.exp (2 * L) + (rho ^ 2 - 4 * rho * L - 1) * Real.exp L -
          rho * (rho + 1)) / ((rho - 1) ^ 2 * (Real.exp L - 1))
      else (3 - 3 * cumInact mu t + 2 * cumInact mu t ^ 2) / 3 := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fanoY_eq, varY_prop P X Y hrho hmu hmu_nn j ht, meanY_prop P X Y hrho hmu hmu_nn j ht]
  split_ifs with hne
  · dsimp only
    have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hexp1 : Real.exp ((rho - 1) * cumInact mu t) - 1 ≠ 0 :=
      sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp (mul_ne_zero hr1 hM.ne'))
    field_simp
  · have hM0 : cumInact mu t ≠ 0 := hM.ne'; field_simp

/-- Closed-form coefficient of variation `σ_Y(t; j)` for `1 ≤ j`, `t ≥ 0`, and `0 < M(t)`. -/
theorem cvY_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) (hM : 0 < cumInact mu t) :
    cvY P Y t = if rho ≠ 1 then
        let L := (rho - 1) * cumInact mu t
        Real.sqrt (((rho + 1) * Real.exp (2 * L) + (rho ^ 2 - 4 * rho * L - 1) * Real.exp L -
          rho * (rho + 1)) / ((j : ℝ) * (rho - 1) * (Real.exp L - 1) ^ 2))
      else Real.sqrt ((3 - 3 * cumInact mu t + 2 * cumInact mu t ^ 2) /
        (3 * (j : ℝ) * cumInact mu t)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hvar_nn : 0 ≤ varY P Y t := by rw [varY_def]; exact ProbabilityTheory.variance_nonneg _ _
  have hmY_pos : 0 < meanY P Y t := meanY_prop_pos P X Y hrho hmu hmu_nn hj ht hM
  rw [cvY_eq, ← Real.sqrt_sq hmY_pos.le, ← Real.sqrt_div hvar_nn,
    varY_prop P X Y hrho hmu hmu_nn j ht, meanY_prop P X Y hrho hmu hmu_nn j ht]
  split_ifs with hne
  · congr 1; dsimp only
    have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hexp1 : Real.exp ((rho - 1) * cumInact mu t) - 1 ≠ 0 :=
      sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp (mul_ne_zero hr1 hM.ne'))
    field_simp
  · congr 1; have hM0 : cumInact mu t ≠ 0 := hM.ne'; field_simp

/-- Finite cumulative-intensity limits of `m_Y`, `m_{2,Y}`, `Var_Y` when `M(t) → M ∈ [0, ∞)`. -/
theorem tendsto_Y_moments_prop_of_tendsto (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {mu : ℝ → ℝ} {rho M : ℝ} (hrho : 0 < rho)
    (hmu : ContinuousOn mu (Set.Ici 0)) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    (htend : Tendsto (cumInact mu) atTop (𝓝 M)) :
    Tendsto (meanY P Y) atTop (𝓝 (if rho ≠ 1 then
      (j : ℝ) / (rho - 1) * (Real.exp ((rho - 1) * M) - 1) else (j : ℝ) * M)) ∧
    Tendsto (secondMomentY P Y) atTop (𝓝 (if rho ≠ 1 then
      (j : ℝ) * (rho + 1 - 2 * (j : ℝ)) / (rho - 1) ^ 2 * (Real.exp ((rho - 1) * M) - 1) -
        4 * rho * (j : ℝ) / (rho - 1) ^ 2 * M * Real.exp ((rho - 1) * M) +
        (j : ℝ) * (1 + (j : ℝ) * (rho - 1) + rho) / (rho - 1) ^ 3 *
          (Real.exp (2 * (rho - 1) * M) - 1)
      else (j : ℝ) / 3 * M * (3 + 3 * ((j : ℝ) - 1) * M + 2 * M ^ 2))) ∧
    Tendsto (varY P Y) atTop (𝓝 (if rho ≠ 1 then
      let L := (rho - 1) * M
      (j : ℝ) * ((rho + 1) * Real.exp (2 * L) + (rho ^ 2 - 4 * rho * L - 1) * Real.exp L -
        rho * (rho + 1)) / (rho - 1) ^ 3
      else (j : ℝ) * M * (3 - 3 * M + 2 * M ^ 2) / 3)) := by
  let hev := Filter.eventually_ge_atTop (0 : ℝ)
  have hexp1 : Tendsto (fun t ↦ Real.exp ((rho - 1) * cumInact mu t)) atTop
      (𝓝 (Real.exp ((rho - 1) * M))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp htend
  have hexp2 : Tendsto (fun t ↦ Real.exp (2 * (rho - 1) * cumInact mu t)) atTop
      (𝓝 (Real.exp (2 * (rho - 1) * M))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp htend
  by_cases hne : rho ≠ 1
  · have hite (a b : ℝ) : (if rho ≠ 1 then a else b) = a := ite_eq_left_iff.mpr fun h ↦ (h hne).elim
    simp_rw [hite]
    refine ⟨((tendsto_const_nhds (x := (j : ℝ) / (rho - 1))).mul
        (hexp1.sub (tendsto_const_nhds (x := (1 : ℝ))))).congr'
        (hev.mono fun t ht ↦ by rw [meanY_prop P X Y hrho hmu hmu_nn j ht, hite]),
      (((((tendsto_const_nhds (x := (j : ℝ) * (rho + 1 - 2 * (j : ℝ)) /
          (rho - 1) ^ 2)).mul (hexp1.sub (tendsto_const_nhds (x := (1 : ℝ))))).sub
          (((tendsto_const_nhds (x := 4 * rho * (j : ℝ) / (rho - 1) ^ 2)).mul htend).mul
            hexp1)).add
          ((tendsto_const_nhds (x := (j : ℝ) * (1 + (j : ℝ) * (rho - 1) + rho) /
            (rho - 1) ^ 3)).mul (hexp2.sub (tendsto_const_nhds (x := (1 : ℝ))))))).congr'
        (hev.mono fun t ht ↦ by rw [secondMomentY_prop P X Y hrho hmu hmu_nn j ht, hite]), ?_⟩
    rw [← mul_assoc 2 (rho - 1) M]
    exact (((tendsto_const_nhds (x := (j : ℝ))).mul
        ((((tendsto_const_nhds (x := rho + 1)).mul hexp2).add
          ((((tendsto_const_nhds (x := rho ^ 2)).sub
            ((tendsto_const_nhds (x := 4 * rho)).mul
              ((tendsto_const_nhds (x := rho - 1)).mul htend))).sub
            (tendsto_const_nhds (x := (1 : ℝ)))).mul hexp1)).sub
          (tendsto_const_nhds (x := rho * (rho + 1))))).div_const ((rho - 1) ^ 3)).congr'
      (hev.mono fun t ht ↦ by
        rw [varY_prop P X Y hrho hmu hmu_nn j ht, hite]
        dsimp only; rw [← mul_assoc 2 (rho - 1) (cumInact mu t)])
  · push Not at hne
    have hite (a b : ℝ) : (if rho ≠ 1 then a else b) = b :=
      ite_eq_right_iff.mpr fun h ↦ (h hne).elim
    simp_rw [hite]
    refine ⟨((tendsto_const_nhds (x := (j : ℝ))).mul htend).congr'
        (hev.mono fun t ht ↦ by rw [meanY_prop P X Y hrho hmu hmu_nn j ht, hite]),
      (((tendsto_const_nhds (x := (j : ℝ) / 3)).mul htend).mul
        (((tendsto_const_nhds (x := (3 : ℝ))).add
          ((tendsto_const_nhds (x := 3 * ((j : ℝ) - 1))).mul htend)).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul (htend.pow 2)))).congr'
        (hev.mono fun t ht ↦ by rw [secondMomentY_prop P X Y hrho hmu hmu_nn j ht, hite]),
      ((((tendsto_const_nhds (x := (j : ℝ))).mul htend).mul
        (((tendsto_const_nhds (x := (3 : ℝ))).sub
          ((tendsto_const_nhds (x := (3 : ℝ))).mul htend)).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul (htend.pow 2)))).div_const 3).congr'
        (hev.mono fun t ht ↦ by rw [varY_prop P X Y hrho hmu hmu_nn j ht, hite])⟩

/-- Finite cumulative-intensity limits of `D_Y` and `σ_Y` when `M(t) → M > 0` (`1 ≤ j`). -/
theorem tendsto_fanoY_cvY_prop_of_tendsto (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {mu : ℝ → ℝ} {rho M : ℝ} (hrho : 0 < rho)
    (hmu : ContinuousOn mu (Set.Ici 0)) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    (hM : 0 < M) (htend : Tendsto (cumInact mu) atTop (𝓝 M)) :
    Tendsto (fanoY P Y) atTop (𝓝 (if rho ≠ 1 then
      let L := (rho - 1) * M
      ((rho + 1) * Real.exp (2 * L) + (rho ^ 2 - 4 * rho * L - 1) * Real.exp L -
        rho * (rho + 1)) / ((rho - 1) ^ 2 * (Real.exp L - 1))
      else (3 - 3 * M + 2 * M ^ 2) / 3)) ∧
    Tendsto (cvY P Y) atTop (𝓝 (if rho ≠ 1 then
      let L := (rho - 1) * M
      Real.sqrt (((rho + 1) * Real.exp (2 * L) + (rho ^ 2 - 4 * rho * L - 1) * Real.exp L -
        rho * (rho + 1)) / ((j : ℝ) * (rho - 1) * (Real.exp L - 1) ^ 2))
      else Real.sqrt ((3 - 3 * M + 2 * M ^ 2) / (3 * (j : ℝ) * M)))) := by
  have hmom := tendsto_Y_moments_prop_of_tendsto P X Y hrho hmu hmu_nn j htend
  have hmY_lim := hmom.1
  have hvar_lim := hmom.2.2
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hmY_pos : 0 < if rho ≠ 1 then
      (j : ℝ) / (rho - 1) * (Real.exp ((rho - 1) * M) - 1) else (j : ℝ) * M := by
    split_ifs with hne
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg hj_pos (sub_neg.mpr hlt))
          (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hM)))
      · exact mul_pos (div_pos hj_pos (sub_pos.mpr hgt))
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hgt) hM)))
    · exact mul_pos hj_pos hM
  have hfano_lim : Tendsto (fun t ↦ fanoY P Y t) atTop (𝓝 ((if rho ≠ 1 then
      let L := (rho - 1) * M
      (j : ℝ) * ((rho + 1) * Real.exp (2 * L) + (rho ^ 2 - 4 * rho * L - 1) * Real.exp L -
        rho * (rho + 1)) / (rho - 1) ^ 3 else (j : ℝ) * M * (3 - 3 * M + 2 * M ^ 2) / 3) /
      (if rho ≠ 1 then
        (j : ℝ) / (rho - 1) * (Real.exp ((rho - 1) * M) - 1) else (j : ℝ) * M))) :=
    (hvar_lim.div hmY_lim hmY_pos.ne').congr (fun t ↦ (fanoY_eq P Y t).symm)
  have hcv_lim : Tendsto (fun t ↦ cvY P Y t) atTop (𝓝 (Real.sqrt (if rho ≠ 1 then
      let L := (rho - 1) * M
      (j : ℝ) * ((rho + 1) * Real.exp (2 * L) + (rho ^ 2 - 4 * rho * L - 1) * Real.exp L -
        rho * (rho + 1)) / (rho - 1) ^ 3 else (j : ℝ) * M * (3 - 3 * M + 2 * M ^ 2) / 3) /
      (if rho ≠ 1 then
        (j : ℝ) / (rho - 1) * (Real.exp ((rho - 1) * M) - 1) else (j : ℝ) * M))) :=
    ((Real.continuous_sqrt.continuousAt.tendsto.comp hvar_lim).div hmY_lim hmY_pos.ne').congr
      (fun t ↦ (cvY_eq P Y t).symm)
  refine ⟨?_, ?_⟩
  · convert hfano_lim using 2
    split_ifs with hne
    · have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hj0 : (j : ℝ) ≠ 0 := hj_pos.ne'
      have hexp1 : Real.exp ((rho - 1) * M) - 1 ≠ 0 :=
        sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp (mul_ne_zero hr1 hM.ne'))
      field_simp
    · have hj0 : (j : ℝ) ≠ 0 := hj_pos.ne'; have hM0 : M ≠ 0 := hM.ne'; field_simp
  · convert hcv_lim using 2
    have hlim_nn : 0 ≤ if rho ≠ 1 then
        let L := (rho - 1) * M
        (j : ℝ) * ((rho + 1) * Real.exp (2 * L) + (rho ^ 2 - 4 * rho * L - 1) * Real.exp L -
          rho * (rho + 1)) / (rho - 1) ^ 3 else (j : ℝ) * M * (3 - 3 * M + 2 * M ^ 2) / 3 :=
      ge_of_tendsto hvar_lim (Filter.Eventually.of_forall fun t ↦ by
        rw [varY_def]; exact ProbabilityTheory.variance_nonneg _ _)
    rw [← Real.sqrt_sq hmY_pos.le, ← Real.sqrt_div hlim_nn]
    split_ifs with hne
    · have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hexp1 : Real.exp ((rho - 1) * M) - 1 ≠ 0 :=
        sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp (mul_ne_zero hr1 hM.ne'))
      field_simp
    · have hM0 : M ≠ 0 := hM.ne'; field_simp

/-- Infinite cumulative-intensity limits of `m_Y(t; j)` and `m_{2,Y}(t; j)` (fixing Erratum #9
numerator `-ρ(ρ + 1)` when `ρ < 1`). -/
theorem tendsto_meanY_secondMomentY_prop_atTop (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hmu : ContinuousOn mu (Set.Ici 0)) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    (htend : Tendsto (cumInact mu) atTop atTop) :
    (rho < 1 → Tendsto (meanY P Y) atTop (𝓝 ((j : ℝ) / (1 - rho))) ∧
      Tendsto (secondMomentY P Y) atTop
        (𝓝 ((j : ℝ) * ((j : ℝ) * (rho - 1) - rho * (rho + 1)) / (rho - 1) ^ 3))) ∧
    (1 ≤ rho → Tendsto (meanY P Y) atTop atTop ∧ Tendsto (secondMomentY P Y) atTop atTop) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  let hev := Filter.eventually_ge_atTop (0 : ℝ)
  refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · have hr1 : rho - 1 < 0 := sub_neg.mpr hlt
    have he1 := tendsto_exp_mul_atTop_of_neg hr1 htend
    have he2 := tendsto_exp_mul_atTop_of_neg (by linarith : 2 * (rho - 1) < 0) htend
    have hme := tendsto_cumInact_mul_exp_atTop_of_neg hr1 htend
    have h1 : (j : ℝ) / (rho - 1) * (0 - 1) = (j : ℝ) / (1 - rho) := by
      have := hr1.ne; have := (sub_pos.mpr hlt).ne'; field_simp; ring
    have h2 : (j : ℝ) * (rho + 1 - 2 * (j : ℝ)) / (rho - 1) ^ 2 * (0 - 1) -
        4 * rho * (j : ℝ) / (rho - 1) ^ 2 * 0 +
        (j : ℝ) * (1 + (j : ℝ) * (rho - 1) + rho) / (rho - 1) ^ 3 * (0 - 1) =
        (j : ℝ) * ((j : ℝ) * (rho - 1) - rho * (rho + 1)) / (rho - 1) ^ 3 := by
      have := hr1.ne; field_simp; ring
    have hite (a b : ℝ) : (if rho ≠ 1 then a else b) = a :=
      ite_eq_left_iff.mpr fun h ↦ (h hlt.ne).elim
    refine ⟨(h1 ▸ (tendsto_const_nhds.mul (he1.sub tendsto_const_nhds))).congr'
        (hev.mono fun t ht ↦ by rw [meanY_prop P X Y hrho hmu hmu_nn j ht, hite]),
      (h2 ▸ ((tendsto_const_nhds.mul (he1.sub tendsto_const_nhds)).sub
        (tendsto_const_nhds.mul hme)).add
        (tendsto_const_nhds.mul (he2.sub tendsto_const_nhds))).congr'
        (hev.mono fun t ht ↦ by
          rw [secondMomentY_prop P X Y hrho hmu hmu_nn j ht, hite]; ring)⟩
  · have hmY_top : Tendsto (meanY P Y) atTop atTop := by
      rcases eq_or_lt_of_le hle with rfl | hgt
      · exact (Tendsto.const_mul_atTop hj_pos htend).congr' (hev.mono fun t ht ↦ by
          rw [meanY_prop P X Y hrho hmu hmu_nn j ht, ite_eq_right_iff.mpr fun h ↦ (h rfl).elim])
      · have hexp_top := tendsto_exp_mul_atTop_of_pos (sub_pos.mpr hgt) htend
        exact (Tendsto.const_mul_atTop (div_pos hj_pos (sub_pos.mpr hgt))
          (hexp_top.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))).congr'
          (hev.mono fun t ht ↦ by
            rw [meanY_prop P X Y hrho hmu hmu_nn j ht, ite_eq_left_iff.mpr fun h ↦ (h hgt.ne').elim]
            ring)
    have hm2_ge : ∀ t ≥ 0, meanY P Y t ≤ secondMomentY P Y t := fun t ht ↦ by
      rw [meanY_def, secondMomentY_def]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg _)
        ?_ (Filter.Eventually.of_forall fun ω ↦ by
          rcases Nat.eq_zero_or_pos (Y t ω) with h0 | hpos
          · simp [h0]
          · have h1 : (1 : ℝ) ≤ (Y t ω : ℝ) := by exact_mod_cast hpos
            nlinarith)
      · have hlam : ContinuousOn (fun s ↦ rho * mu s) (Set.Ici 0) := continuousOn_const.mul hmu
        have hlam_nn : ∀ s ≥ 0, 0 ≤ rho * mu s := fun s hs ↦ mul_nonneg hrho.le (hmu_nn s hs)
        exact (memLp_inactives P X Y hlam hmu hlam_nn hmu_nn j 2 ht).integrable_sq
    exact ⟨hmY_top, tendsto_atTop_mono' atTop (hev.mono hm2_ge) hmY_top⟩

/-- **Erratum #9 counterexample (Section 6.2)**: at `ρ = 1 / 2`, `μ ≡ 1`, `j = 1`,
`lim_{t → ∞} m_{2,Y}(t; 1) = 10`, whereas the paper's numerator `j(j(ρ - 1) + (3 - 5ρ)ρ)` gives `2`
(which even violates `E[Y²] ≥ E[Y]² = 4`). -/
theorem erratum_prop_secondMomentY_limit_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun _ ↦ (1 / 2 : ℝ) * 1) (fun _ ↦ 1) 1),
      Tendsto (secondMomentY P canonicalInactives) atTop (𝓝 10) ∧
      ¬ Tendsto (secondMomentY P canonicalInactives) atTop
        (𝓝 ((1 : ℝ) * ((1 : ℝ) * (1 / 2 - 1) + (3 - 5 * (1 / 2)) * (1 / 2)) /
          (1 / 2 - 1) ^ 3)) := by
  let P := canonicalMeasure (fun _ : ℝ ↦ (1 / 2 : ℝ) * 1) (fun _ ↦ 1)
    continuousOn_const continuousOn_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ zero_le_one) 1
  have htend : Tendsto (cumInact (fun _ : ℝ ↦ 1)) atTop atTop := by
    rw [show cumInact (fun _ : ℝ ↦ 1) = fun t ↦ t by ext t; simp [cumInact_apply]]; exact tendsto_id
  have htrue := (tendsto_meanY_secondMomentY_prop_atTop (rho := 1 / 2) P canonicalSpreaders
    canonicalInactives (by norm_num) continuousOn_const (fun _ _ ↦ zero_le_one) le_rfl
    htend).1 (by norm_num)
  have h10 : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) * ((1 / 2 : ℝ) - 1) - (1 / 2 : ℝ) * (1 / 2 + 1)) /
      ((1 / 2 : ℝ) - 1) ^ 3 = 10 := by norm_num
  have hlim10 : Tendsto (secondMomentY P canonicalInactives) atTop (𝓝 10) := h10 ▸ htrue.2
  refine ⟨P, inferInstance, inferInstance, hlim10, fun hbad ↦ ?_⟩
  have heq := tendsto_nhds_unique hlim10 hbad
  norm_num at heq

/-- Infinite cumulative-intensity limits of `Var_Y`, `D_Y`, and `σ_Y` when `M(t) → +∞` (`1 ≤ j`). -/
theorem tendsto_varY_fanoY_cvY_prop_atTop (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hmu : ContinuousOn mu (Set.Ici 0)) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    (htend : Tendsto (cumInact mu) atTop atTop) :
    (rho < 1 → Tendsto (varY P Y) atTop (𝓝 ((j : ℝ) * rho * (rho + 1) / (1 - rho) ^ 3)) ∧
      Tendsto (fanoY P Y) atTop (𝓝 (rho * (rho + 1) / (1 - rho) ^ 2)) ∧
      Tendsto (cvY P Y) atTop (𝓝 (Real.sqrt (rho * (rho + 1) / ((j : ℝ) * (1 - rho)))))) ∧
    (rho = 1 → Tendsto (varY P Y) atTop atTop ∧ Tendsto (fanoY P Y) atTop atTop ∧
      Tendsto (cvY P Y) atTop atTop) ∧
    (1 < rho → Tendsto (varY P Y) atTop atTop ∧ Tendsto (fanoY P Y) atTop atTop ∧
      Tendsto (cvY P Y) atTop (𝓝 (Real.sqrt ((rho + 1) / ((j : ℝ) * (rho - 1)))))) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  let hev := Filter.eventually_ge_atTop (0 : ℝ)
  have hev_M : ∀ᶠ t in atTop, 0 < cumInact mu t :=
    (Filter.tendsto_atTop.mp htend 1).mono fun _ ht ↦ by linarith
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have hr1 : rho - 1 < 0 := sub_neg.mpr hlt
    have he1 := tendsto_exp_mul_atTop_of_neg hr1 htend
    have he2 := tendsto_exp_mul_atTop_of_neg (by linarith : 2 * (rho - 1) < 0) htend
    have hme := tendsto_cumInact_mul_exp_atTop_of_neg hr1 htend
    have hnum : Tendsto (fun t ↦ (rho + 1) * Real.exp (2 * ((rho - 1) * cumInact mu t)) +
        (rho ^ 2 - 4 * rho * ((rho - 1) * cumInact mu t) - 1) *
          Real.exp ((rho - 1) * cumInact mu t) - rho * (rho + 1))
        atTop (𝓝 (-(rho * (rho + 1)))) := by
      have h0 : (rho + 1) * 0 + ((rho ^ 2 - 1) * 0 - 4 * rho * (rho - 1) * 0) -
          rho * (rho + 1) = -(rho * (rho + 1)) := by ring
      have h2' := (tendsto_const_nhds (x := rho + 1)).mul (he2.congr fun t ↦ by rw [mul_assoc])
      have h1' := ((tendsto_const_nhds (x := rho ^ 2 - 1)).mul he1).sub
        ((tendsto_const_nhds (x := 4 * rho * (rho - 1))).mul hme)
      exact h0 ▸ ((h2'.add h1').sub (tendsto_const_nhds (x := rho * (rho + 1)))).congr fun t ↦
        by ring
    have hvar_eq : (j : ℝ) * -(rho * (rho + 1)) / (rho - 1) ^ 3 =
        (j : ℝ) * rho * (rho + 1) / (1 - rho) ^ 3 := by
      have := hr1.ne; have := (sub_pos.mpr hlt).ne'; field_simp; ring
    have hvar : Tendsto (varY P Y) atTop (𝓝 ((j : ℝ) * rho * (rho + 1) / (1 - rho) ^ 3)) :=
      (hvar_eq ▸ ((tendsto_const_nhds.mul hnum).div_const ((rho - 1) ^ 3))).congr'
        (hev.mono fun t ht ↦ by
          rw [varY_prop P X Y hrho hmu hmu_nn j ht, ite_eq_left_iff.mpr fun h ↦ (h hlt.ne).elim])
    have hfano_eq : -(rho * (rho + 1)) / ((rho - 1) ^ 2 * (0 - 1)) =
        rho * (rho + 1) / (1 - rho) ^ 2 := by
      have := hr1.ne; have := (sub_pos.mpr hlt).ne'; field_simp; ring
    have hfano : Tendsto (fanoY P Y) atTop (𝓝 (rho * (rho + 1) / (1 - rho) ^ 2)) :=
      (hfano_eq ▸ (hnum.div ((tendsto_const_nhds (x := (rho - 1) ^ 2)).mul
        (he1.sub tendsto_const_nhds)) (by have := hr1.ne; positivity))).congr'
        ((hev.and hev_M).mono fun t ⟨ht, hM⟩ ↦ by
          rw [Pi.div_apply, fanoY_prop P X Y hrho hmu hmu_nn hj ht hM,
            ite_eq_left_iff.mpr fun h ↦ (h hlt.ne).elim])
    have hcv_eq : -(rho * (rho + 1)) / ((j : ℝ) * (rho - 1) * (0 - 1) ^ 2) =
        rho * (rho + 1) / ((j : ℝ) * (1 - rho)) := by
      have := hr1.ne; have := (sub_pos.mpr hlt).ne'; have := hj_pos.ne'; field_simp; ring
    have hcv : Tendsto (cvY P Y) atTop
        (𝓝 (Real.sqrt (rho * (rho + 1) / ((j : ℝ) * (1 - rho))))) :=
      (hcv_eq ▸ (Real.continuous_sqrt.continuousAt.tendsto.comp
        (hnum.div ((tendsto_const_nhds (x := (j : ℝ) * (rho - 1))).mul
          ((he1.sub tendsto_const_nhds).pow 2)) (by
            have := hr1.ne; have := hj_pos.ne'; positivity)))).congr'
        ((hev.and hev_M).mono fun t ⟨ht, hM⟩ ↦ by
          dsimp only [Function.comp_def]
          rw [Pi.div_apply, cvY_prop P X Y hrho hmu hmu_nn hj ht hM,
            ite_eq_left_iff.mpr fun h ↦ (h hlt.ne).elim])
    exact ⟨hvar, hfano, hcv⟩
  · subst heq
    have hquad_top : Tendsto (fun t ↦ 3 - 3 * cumInact mu t + 2 * cumInact mu t ^ 2)
        atTop atTop :=
      tendsto_atTop_mono' atTop (hev_M.mono fun t hM ↦ by
        change (2 : ℝ) * cumInact mu t - 3 ≤ 3 - 3 * cumInact mu t + 2 * cumInact mu t ^ 2
        nlinarith [sq_nonneg (cumInact mu t - 5 / 4)])
        ((Tendsto.const_mul_atTop two_pos htend).atTop_add tendsto_const_nhds)
    have hvar : Tendsto (varY P Y) atTop atTop :=
      tendsto_atTop_mono' atTop (hev.mono fun t ht ↦ by
        rw [varY_prop P X Y hrho hmu hmu_nn j ht, ite_eq_right_iff.mpr fun h ↦ (h rfl).elim]
        have hq : (15 : ℝ) / 8 ≤ 3 - 3 * cumInact mu t + 2 * cumInact mu t ^ 2 := by
          nlinarith [sq_nonneg (cumInact mu t - 3 / 4)]
        have hM0 := cumInact_nonneg hmu_nn ht
        calc (j : ℝ) * 5 / 8 * cumInact mu t
            = (j : ℝ) * cumInact mu t * (15 / 8) / 3 := by ring
          _ ≤ (j : ℝ) * cumInact mu t * (3 - 3 * cumInact mu t + 2 * cumInact mu t ^ 2) / 3 := by
              gcongr)
        (Tendsto.const_mul_atTop (by positivity : 0 < (j : ℝ) * 5 / 8) htend)
    have hfano : Tendsto (fanoY P Y) atTop atTop :=
      (hquad_top.atTop_div_const (by norm_num : (0 : ℝ) < 3)).congr'
        ((hev.and hev_M).mono fun t ⟨ht, hM⟩ ↦ by
          rw [fanoY_prop P X Y hrho hmu hmu_nn hj ht hM, ite_eq_right_iff.mpr fun h ↦ (h rfl).elim])
    have hinside : Tendsto (fun t ↦ (3 - 3 * cumInact mu t + 2 * cumInact mu t ^ 2) /
        (3 * (j : ℝ) * cumInact mu t)) atTop atTop :=
      tendsto_atTop_mono' atTop (hev_M.mono fun t hM ↦ by
        rw [le_div_iff₀ (by positivity)]
        have hj0 : (j : ℝ) ≠ 0 := hj_pos.ne'
        calc 1 / (6 * (j : ℝ)) * cumInact mu t * (3 * (j : ℝ) * cumInact mu t)
            = cumInact mu t ^ 2 / 2 := by field_simp; ring
          _ ≤ 3 - 3 * cumInact mu t + 2 * cumInact mu t ^ 2 := by
              nlinarith [sq_nonneg (cumInact mu t - 1)])
        (Tendsto.const_mul_atTop (by positivity : 0 < 1 / (6 * (j : ℝ))) htend)
    have hcv : Tendsto (cvY P Y) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp hinside).congr'
        ((hev.and hev_M).mono fun t ⟨ht, hM⟩ ↦ by
          dsimp only [Function.comp_def]
          rw [cvY_prop P X Y hrho hmu hmu_nn hj ht hM, ite_eq_right_iff.mpr fun h ↦ (h rfl).elim])
    exact ⟨hvar, hfano, hcv⟩
  · have hr1 : 0 < rho - 1 := sub_pos.mpr hgt
    have he1_neg := tendsto_exp_mul_atTop_of_neg (by linarith : -(rho - 1) < 0) htend
    have he2_neg := tendsto_exp_mul_atTop_of_neg (by linarith : -(2 * (rho - 1)) < 0) htend
    have hme_neg := tendsto_cumInact_mul_exp_atTop_of_neg (by linarith : -(rho - 1) < 0) htend
    have he1_top := tendsto_exp_mul_atTop_of_pos hr1 htend
    have he2_top := tendsto_exp_mul_atTop_of_pos (by linarith : 0 < 2 * (rho - 1)) htend
    have hq_lim : Tendsto (fun t ↦ (rho + 1) +
        (rho ^ 2 - 1) * Real.exp (-(rho - 1) * cumInact mu t) -
        4 * rho * (rho - 1) * (cumInact mu t * Real.exp (-(rho - 1) * cumInact mu t)) -
        rho * (rho + 1) * Real.exp (-(2 * (rho - 1)) * cumInact mu t)) atTop (𝓝 (rho + 1)) := by
      have hlim := (((tendsto_const_nhds (x := rho + 1)).add
        ((tendsto_const_nhds (x := rho ^ 2 - 1)).mul he1_neg)).sub
        ((tendsto_const_nhds (x := 4 * rho * (rho - 1))).mul hme_neg)).sub
        ((tendsto_const_nhds (x := rho * (rho + 1))).mul he2_neg)
      rwa [show rho + 1 + (rho ^ 2 - 1) * 0 - 4 * rho * (rho - 1) * 0 -
        rho * (rho + 1) * 0 = rho + 1 by ring] at hlim
    have hvar : Tendsto (varY P Y) atTop atTop := by
      have hprod' := he2_top.atTop_mul_pos
        (div_pos (mul_pos (by positivity : 0 < rho + 1) hj_pos) (pow_pos hr1 3))
        ((hq_lim.mul_const (j : ℝ)).div_const ((rho - 1) ^ 3))
      refine hprod'.congr' (hev.mono fun t ht ↦ ?_)
      rw [varY_prop P X Y hrho hmu hmu_nn j ht, ite_eq_left_iff.mpr fun h ↦ (h hgt.ne').elim]
      dsimp only
      have he_inv : Real.exp (-(rho - 1) * cumInact mu t) =
          (Real.exp ((rho - 1) * cumInact mu t))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have he2_inv : Real.exp (-(2 * (rho - 1)) * cumInact mu t) =
          (Real.exp ((rho - 1) * cumInact mu t) ^ 2)⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
      have he2_sq : Real.exp (2 * ((rho - 1) * cumInact mu t)) =
          Real.exp ((rho - 1) * cumInact mu t) ^ 2 := by
        rw [← Real.exp_nat_mul]; push_cast; ring
      have he2_sq' : Real.exp (2 * (rho - 1) * cumInact mu t) =
          Real.exp ((rho - 1) * cumInact mu t) ^ 2 := by
        rw [show 2 * (rho - 1) * cumInact mu t =
          (2 : ℕ) * ((rho - 1) * cumInact mu t) by push_cast; ring, Real.exp_nat_mul]
      have hexp0 : Real.exp ((rho - 1) * cumInact mu t) ≠ 0 := Real.exp_ne_zero _
      have hr1_0 : (rho - 1) ^ 3 ≠ 0 := (pow_pos hr1 3).ne'
      rw [he_inv, he2_inv, he2_sq, he2_sq']
      field_simp; ring
    have hfano : Tendsto (fanoY P Y) atTop atTop := by
      have hden_lim : Tendsto (fun t ↦ (rho - 1) ^ 2 *
          (1 - Real.exp (-(rho - 1) * cumInact mu t))) atTop (𝓝 ((rho - 1) ^ 2)) := by
        simpa using (tendsto_const_nhds (x := (rho - 1) ^ 2)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub he1_neg)
      have hratio := hq_lim.div hden_lim (pow_pos hr1 2).ne'
      have hprod := he1_top.atTop_mul_pos
        (div_pos (by positivity : 0 < rho + 1) (pow_pos hr1 2)) hratio
      refine hprod.congr' ((hev.and hev_M).mono fun t ⟨ht, hM⟩ ↦ ?_)
      rw [Pi.div_apply, fanoY_prop P X Y hrho hmu hmu_nn hj ht hM,
        ite_eq_left_iff.mpr fun h ↦ (h hgt.ne').elim]
      dsimp only
      have hexp_pos : 0 < Real.exp ((rho - 1) * cumInact mu t) := Real.exp_pos _
      have hexp1 : Real.exp ((rho - 1) * cumInact mu t) - 1 ≠ 0 :=
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr1 hM))).ne'
      have he_inv : Real.exp (-(rho - 1) * cumInact mu t) =
          (Real.exp ((rho - 1) * cumInact mu t))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have he2_inv : Real.exp (-(2 * (rho - 1)) * cumInact mu t) =
          (Real.exp ((rho - 1) * cumInact mu t) ^ 2)⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
      have he2_sq : Real.exp (2 * ((rho - 1) * cumInact mu t)) =
          Real.exp ((rho - 1) * cumInact mu t) ^ 2 := by
        rw [← Real.exp_nat_mul]; push_cast; ring
      have h1e : 1 - (Real.exp ((rho - 1) * cumInact mu t))⁻¹ ≠ 0 := by
        intro h; apply hexp1
        have : (Real.exp ((rho - 1) * cumInact mu t))⁻¹ = 1 := by linarith
        rw [inv_eq_one] at this; linarith
      rw [he_inv, he2_inv, he2_sq]
      have he0 := hexp_pos.ne'
      have hr20 : (rho - 1) ^ 2 ≠ 0 := (pow_pos hr1 2).ne'
      field_simp; ring
    have hcv : Tendsto (cvY P Y) atTop (𝓝 (Real.sqrt ((rho + 1) / ((j : ℝ) * (rho - 1))))) := by
      have hden_lim : Tendsto (fun t ↦ (j : ℝ) * (rho - 1) *
          (1 - Real.exp (-(rho - 1) * cumInact mu t)) ^ 2) atTop (𝓝 ((j : ℝ) * (rho - 1))) := by
        simpa using (tendsto_const_nhds (x := (j : ℝ) * (rho - 1))).mul
          (((tendsto_const_nhds (x := (1 : ℝ))).sub he1_neg).pow 2)
      have hlim := Real.continuous_sqrt.continuousAt.tendsto.comp
        (hq_lim.div hden_lim (mul_pos hj_pos hr1).ne')
      refine hlim.congr' ((hev.and hev_M).mono fun t ⟨ht, hM⟩ ↦ ?_)
      dsimp only [Function.comp_def]
      rw [Pi.div_apply, cvY_prop P X Y hrho hmu hmu_nn hj ht hM,
        ite_eq_left_iff.mpr fun h ↦ (h hgt.ne').elim]
      congr 1
      have hexp_pos : 0 < Real.exp ((rho - 1) * cumInact mu t) := Real.exp_pos _
      have hexp1 : Real.exp ((rho - 1) * cumInact mu t) - 1 ≠ 0 :=
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr1 hM))).ne'
      have he_inv : Real.exp (-(rho - 1) * cumInact mu t) =
          (Real.exp ((rho - 1) * cumInact mu t))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have he2_inv : Real.exp (-(2 * (rho - 1)) * cumInact mu t) =
          (Real.exp ((rho - 1) * cumInact mu t) ^ 2)⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
      have he2_sq : Real.exp (2 * ((rho - 1) * cumInact mu t)) =
          Real.exp ((rho - 1) * cumInact mu t) ^ 2 := by
        rw [← Real.exp_nat_mul]; push_cast; ring
      have h1e : 1 - (Real.exp ((rho - 1) * cumInact mu t))⁻¹ ≠ 0 := by
        intro h; apply hexp1
        have : (Real.exp ((rho - 1) * cumInact mu t))⁻¹ = 1 := by linarith
        rw [inv_eq_one] at this; linarith
      rw [he_inv, he2_inv, he2_sq]
      have he0 := hexp_pos.ne'
      have hj0 := hj_pos.ne'
      have hr10 := hr1.ne'
      field_simp; ring
    exact ⟨hvar, hfano, hcv⟩

end InactivesMoments

/-! ### 2. Section 6.3: Mixed moment, covariance, and correlation index `r(t; j)` -/

section CorrelationMoments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Closed-form mixed moment `m_{X·Y}(t; j)` for proportional intensities (`t ≥ 0`). -/
theorem mixedMoment_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) :
    mixedMoment P X Y t = if rho ≠ 1 then
        (j : ℝ) * Real.exp ((rho - 1) * cumInact mu t) *
          (2 * rho / (1 - rho) * cumInact mu t +
            ((j : ℝ) - 1 - 2 * rho / (1 - rho)) *
              (Real.exp ((rho - 1) * cumInact mu t) - 1) / (rho - 1))
      else (j : ℝ) * cumInact mu t * ((j : ℝ) - 1 + cumInact mu t) := by
  have hlam : ContinuousOn (fun s ↦ rho * mu s) (Set.Ici 0) := continuousOn_const.mul hmu
  have hlam_nn : ∀ s ≥ 0, 0 ≤ rho * mu s := fun s hs ↦ mul_nonneg hrho.le (hmu_nn s hs)
  rw [mixedMoment_eq P X Y hlam hmu hlam_nn hmu_nn j ht, meanX_prop P X Y hrho hmu hmu_nn j ht,
    gammaFun_prop rho hmu j ht]
  split_ifs with hne
  · have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
    have h1r : 1 - rho ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp; ring
  · push Not at hne; subst hne; simp; ring

/-- Closed-form covariance `Cov(X(t), Y(t))` for proportional intensities (`t ≥ 0`), showing exact
linearity in `j`. -/
theorem covXY_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) :
    covXY P X Y t = if rho ≠ 1 then
        let L := (rho - 1) * cumInact mu t
        (j : ℝ) * Real.exp L * ((rho + 1) * Real.exp L - 1 - rho * (1 + 2 * L)) / (rho - 1) ^ 2
      else (j : ℝ) * cumInact mu t * (cumInact mu t - 1) := by
  have hlam : ContinuousOn (fun s ↦ rho * mu s) (Set.Ici 0) := continuousOn_const.mul hmu
  have hlam_nn : ∀ s ≥ 0, 0 ≤ rho * mu s := fun s hs ↦ mul_nonneg hrho.le (hmu_nn s hs)
  rw [covXY_eq P X Y hlam hmu hlam_nn hmu_nn j ht,
    mixedMoment_prop P X Y hrho hmu hmu_nn j ht,
    meanX_prop P X Y hrho hmu hmu_nn j ht, meanY_prop P X Y hrho hmu hmu_nn j ht]
  split_ifs with hne
  · dsimp only
    have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
    have h1r : 1 - rho ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp; ring
  · push Not at hne; subst hne; simp; ring

/-- Initial right-hand derivative of `Cov(X(t), Y(t))` at `t = 0`:
`d/dt|_{t=0⁺} Cov(X(t), Y(t)) = -j μ(0)`. -/
theorem hasDerivWithinAt_covXY_prop_zero (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j] :
    HasDerivWithinAt (covXY P X Y) (-(j : ℝ) * mu 0) (Set.Ici 0) 0 := by
  have hlam : ContinuousOn (fun s ↦ rho * mu s) (Set.Ici 0) := continuousOn_const.mul hmu
  have hlam_nn : ∀ s ≥ 0, 0 ≤ rho * mu s := fun s hs ↦ mul_nonneg hrho.le (hmu_nn s hs)
  have h1 := hasDerivWithinAt_mixedMoment P X Y hlam hmu hlam_nn hmu_nn j (le_refl 0)
  have h2 := (hasDerivWithinAt_meanX P X Y hlam hmu hlam_nn hmu_nn j (le_refl 0)).mul
    (hasDerivWithinAt_meanY P X Y hlam hmu hlam_nn hmu_nn j (le_refl 0))
  refine ((h1.sub h2).congr (fun s hs ↦ covXY_eq P X Y hlam hmu hlam_nn hmu_nn j hs)
    (covXY_eq P X Y hlam hmu hlam_nn hmu_nn j (le_refl 0))).congr_deriv ?_
  have hmX0 : meanX P X 0 = (j : ℝ) := by
    rw [meanX_prop P X Y hrho hmu hmu_nn j (le_refl 0)]; simp
  have hmY0 : meanY P Y 0 = 0 := by
    rw [meanY_prop P X Y hrho hmu hmu_nn j (le_refl 0)]; simp
  have hm2X0 : secondMomentX P X 0 = (j : ℝ) ^ 2 := by
    rw [secondMomentX_eq P X Y hlam hmu hlam_nn hmu_nn j (le_refl 0)]; simp
  have hmXY0 : mixedMoment P X Y 0 = 0 := by
    rw [mixedMoment_prop P X Y hrho hmu hmu_nn j (le_refl 0)]; simp
  rw [hmX0, hmY0, hm2X0, hmXY0]; ring

/-- **Definition `\label{coeffr}` (fixing Erratum #10)**: closed-form adimensional correlation
index `r(t; j)` for `1 ≤ j`, `t ≥ 0`, and `0 < M(t)`, with `2 / (j(ρ - 1))` when `ρ ≠ 1`. -/
theorem corrIndex_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) (hM : 0 < cumInact mu t) :
    corrIndex P X Y t = if rho ≠ 1 then
        1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1)) -
          2 * cumInact mu t * rho / ((j : ℝ) * (Real.exp ((rho - 1) * cumInact mu t) - 1))
      else 1 + (cumInact mu t - 1) / (j : ℝ) := by
  have hlam : ContinuousOn (fun s ↦ rho * mu s) (Set.Ici 0) := continuousOn_const.mul hmu
  have hlam_nn : ∀ s ≥ 0, 0 ≤ rho * mu s := fun s hs ↦ mul_nonneg hrho.le (hmu_nn s hs)
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [corrIndex_eq_gammaFun_div P X Y hlam hmu hlam_nn hmu_nn hj ht,
    gammaFun_prop rho hmu j ht, meanY_prop P X Y hrho hmu hmu_nn j ht]
  split_ifs with hne
  · have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hexp1 : Real.exp ((rho - 1) * cumInact mu t) - 1 ≠ 0 :=
      sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp (mul_ne_zero hr1 hM.ne'))
    field_simp; ring
  · have hM0 : cumInact mu t ≠ 0 := hM.ne'
    field_simp; ring

/-- **Erratum #10 counterexample (Section 6.3)**: at `ρ = 2`, `μ ≡ 1`, `j = 2`, both `r(1; 2)` and
`lim_{t → ∞} r(t; 2)` have `2 / (j(ρ - 1))` rather than `2 / (ρ - 1)`. -/
theorem erratum_prop_corrIndex_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun _ ↦ (2 : ℝ) * 1) (fun _ ↦ 1) 2),
      corrIndex P canonicalSpreaders canonicalInactives 1 ≠
        1 + 1 / (2 : ℝ) + 2 / ((2 : ℝ) - 1) -
          2 * cumInact (fun _ ↦ (1 : ℝ)) 1 * 2 /
            (2 * (Real.exp ((2 - 1) * cumInact (fun _ ↦ (1 : ℝ)) 1) - 1)) ∧
      Tendsto (corrIndex P canonicalSpreaders canonicalInactives) atTop
        (𝓝 (1 + 1 / (2 : ℝ) + 2 / ((2 : ℝ) * (2 - 1)))) ∧
      ¬ Tendsto (corrIndex P canonicalSpreaders canonicalInactives) atTop
        (𝓝 (1 + 1 / (2 : ℝ) + 2 / ((2 : ℝ) - 1))) := by
  let P := canonicalMeasure (fun _ : ℝ ↦ (2 : ℝ) * 1) (fun _ ↦ 1)
    continuousOn_const continuousOn_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ zero_le_one) 2
  have hM1 : cumInact (fun _ ↦ (1 : ℝ)) 1 = 1 := by simp [cumInact_apply]
  have h1 : corrIndex P canonicalSpreaders canonicalInactives 1 =
      5 / 2 - 2 / (Real.exp 1 - 1) := by
    rw [corrIndex_prop (rho := 2) (j := 2) P canonicalSpreaders canonicalInactives (by norm_num)
      continuousOn_const (fun _ _ ↦ zero_le_one) (by omega) zero_le_one
      (by rw [hM1]; norm_num), ite_eq_left_iff.mpr (by norm_num), hM1]
    have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have h1 : Real.exp 1 - 1 ≠ 0 := by linarith
    have h2 : (2 : ℝ) * (Real.exp 1 - 1) ≠ 0 := by linarith
    push_cast; norm_num; field_simp; ring
  have hlim : Tendsto (corrIndex P canonicalSpreaders canonicalInactives) atTop
      (𝓝 (1 + 1 / (2 : ℝ) + 2 / ((2 : ℝ) * (2 - 1)))) := by
    have hev : ∀ᶠ t in atTop, corrIndex P canonicalSpreaders canonicalInactives t =
        5 / 2 - 2 * t / (Real.exp t - 1) :=
      (Filter.eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ by
        have ht0 : 0 ≤ t := by linarith
        have hMt : 0 < cumInact (fun _ ↦ (1 : ℝ)) t := by simp [cumInact_apply]; linarith
        rw [corrIndex_prop (rho := 2) (j := 2) P canonicalSpreaders canonicalInactives
          (by norm_num) continuousOn_const (fun _ _ ↦ zero_le_one) (by omega) ht0 hMt,
          ite_eq_left_iff.mpr (by norm_num)]
        simp only [cumInact_apply, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
        have hexpt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr (by linarith)
        have h1 : Real.exp t - 1 ≠ 0 := by linarith
        have h2 : (2 : ℝ) * (Real.exp t - 1) ≠ 0 := by linarith
        push_cast; norm_num; field_simp
    have hq : Tendsto (fun t : ℝ ↦ 2 * t / (Real.exp t - 1)) atTop (𝓝 0) := by
      have heneg : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
      have hratio : Tendsto (fun t : ℝ ↦ 2 * (t * Real.exp (-t)) / (1 - Real.exp (-t)))
          atTop (𝓝 (2 * 0 / (1 - 0))) :=
        ((tendsto_const_nhds.mul
          (by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).div
          ((tendsto_const_nhds (x := (1 : ℝ))).sub heneg) (by norm_num))
      rw [mul_zero, zero_div] at hratio
      refine hratio.congr' ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
      have hexp0 : Real.exp t ≠ 0 := Real.exp_ne_zero t
      have hexp1 : Real.exp t - 1 ≠ 0 :=
        sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (by linarith)).ne'
      rw [Real.exp_neg]; field_simp
    have hsub := (tendsto_const_nhds (x := (5 / 2 : ℝ))).sub hq
    have h52 : (5 / 2 : ℝ) - 0 = 1 + 1 / (2 : ℝ) + 2 / ((2 : ℝ) * (2 - 1)) := by norm_num
    exact (h52 ▸ hsub).congr' (hev.mono fun _ h ↦ h.symm)
  refine ⟨P, inferInstance, inferInstance, ?_, hlim, fun hbad ↦ ?_⟩
  · rw [h1, hM1]
    intro heq
    have hexp1_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
    have hexp1 : Real.exp 1 - 1 ≠ 0 := hexp1_pos.ne'
    norm_num at heq; field_simp at heq; linarith
  · have heq := tendsto_nhds_unique hlim hbad
    norm_num at heq

/-- Large-initial-spreader limit `lim_{j → ∞} r(t; j) = 1` for fixed `t ≥ 0` with `0 < M(t)`. -/
theorem tendsto_corrIndex_prop_atTop_j (P : ℕ → Measure Ω) [∀ j, IsProbabilityMeasure (P j)]
    (X Y : ℕ → ℝ → Ω → ℕ) {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hmu : ContinuousOn mu (Set.Ici 0)) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    [∀ j, IsTwoDimBirthDeathProcess (P j) (X j) (Y j) (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) (hM : 0 < cumInact mu t) :
    Tendsto (fun j : ℕ ↦ corrIndex (P j) (X j) (Y j) t) atTop (𝓝 1) := by
  have hj_lim : Tendsto (fun j : ℕ ↦ (1 : ℝ) / (j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  by_cases hne : rho ≠ 1
  · have hite (a b : ℝ) : (if rho ≠ 1 then a else b) = a := ite_eq_left_iff.mpr fun h ↦ (h hne).elim
    have h0 : (1 : ℝ) + 0 + 2 / (rho - 1) * 0 -
        (2 * cumInact mu t * rho / (Real.exp ((rho - 1) * cumInact mu t) - 1)) * 0 = 1 := by ring
    have hlim := h0 ▸ ((((tendsto_const_nhds (x := (1 : ℝ))).add hj_lim).add
      ((tendsto_const_nhds (x := 2 / (rho - 1))).mul hj_lim)).sub
      ((tendsto_const_nhds (x := 2 * cumInact mu t * rho /
        (Real.exp ((rho - 1) * cumInact mu t) - 1))).mul hj_lim))
    refine hlim.congr' ((Filter.eventually_ge_atTop 1).mono fun j hj ↦ ?_)
    dsimp only
    rw [corrIndex_prop (P j) (X j) (Y j) hrho hmu hmu_nn hj ht hM, hite]
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hexp1 : Real.exp ((rho - 1) * cumInact mu t) - 1 ≠ 0 :=
      sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp (mul_ne_zero hr1 hM.ne'))
    field_simp
  · push Not at hne; subst hne
    have hlim : Tendsto (fun j : ℕ ↦ (1 : ℝ) + (cumInact mu t - 1) * ((1 : ℝ) / (j : ℝ)))
        atTop (𝓝 (1 + (cumInact mu t - 1) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hj_lim)
    rw [mul_zero, add_zero] at hlim
    refine hlim.congr' ((Filter.eventually_ge_atTop 1).mono fun j hj ↦ ?_)
    dsimp only
    rw [corrIndex_prop (rho := 1) (P j) (X j) (Y j) hrho hmu hmu_nn hj ht hM,
      ite_eq_right_iff.mpr fun h ↦ (h rfl).elim]; ring

/-- Finite cumulative-intensity limits of `m_{X·Y}` (`M ≥ 0`) and `r(t; j)` (`M > 0, 1 ≤ j`). -/
theorem tendsto_mixedMoment_corrIndex_prop_of_tendsto (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {mu : ℝ → ℝ} {rho M : ℝ} (hrho : 0 < rho)
    (hmu : ContinuousOn mu (Set.Ici 0)) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    (hM : 0 < M) (htend : Tendsto (cumInact mu) atTop (𝓝 M)) :
    Tendsto (mixedMoment P X Y) atTop (𝓝 (if rho ≠ 1 then
      (j : ℝ) * Real.exp ((rho - 1) * M) * (2 * rho / (1 - rho) * M +
        ((j : ℝ) - 1 - 2 * rho / (1 - rho)) * (Real.exp ((rho - 1) * M) - 1) / (rho - 1))
      else (j : ℝ) * M * ((j : ℝ) - 1 + M))) ∧
    Tendsto (corrIndex P X Y) atTop (𝓝 (if rho ≠ 1 then
      1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1)) -
        2 * M * rho / ((j : ℝ) * (Real.exp ((rho - 1) * M) - 1))
      else 1 + (M - 1) / (j : ℝ))) := by
  let hev := Filter.eventually_ge_atTop (0 : ℝ)
  have hev_M : ∀ᶠ t in atTop, 0 < cumInact mu t := htend (Ioi_mem_nhds hM)
  have hexp : Tendsto (fun t ↦ Real.exp ((rho - 1) * cumInact mu t)) atTop
      (𝓝 (Real.exp ((rho - 1) * M))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp htend
  by_cases hne : rho ≠ 1
  · have hite (a b : ℝ) : (if rho ≠ 1 then a else b) = a :=
      ite_eq_left_iff.mpr fun h ↦ (h hne).elim
    simp_rw [hite]
    have hden0 : (j : ℝ) * (Real.exp ((rho - 1) * M) - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp (mul_ne_zero (sub_ne_zero.mpr hne) hM.ne')))
    refine ⟨(((tendsto_const_nhds (x := (j : ℝ))).mul hexp).mul
        (((tendsto_const_nhds (x := 2 * rho / (1 - rho))).mul htend).add
          (((tendsto_const_nhds (x := (j : ℝ) - 1 - 2 * rho / (1 - rho))).mul
            (hexp.sub (tendsto_const_nhds (x := (1 : ℝ))))).div_const (rho - 1)))).congr'
        (hev.mono fun t ht ↦ by rw [mixedMoment_prop P X Y hrho hmu hmu_nn j ht, hite]),
      ((tendsto_const_nhds (x := 1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1)))).sub
        (((htend.const_mul 2).mul_const rho).div
          ((tendsto_const_nhds (x := (j : ℝ))).mul
            (hexp.sub (tendsto_const_nhds (x := (1 : ℝ))))) hden0)).congr'
        ((hev.and hev_M).mono fun t ⟨ht, hMt⟩ ↦ by
          rw [Pi.div_apply, corrIndex_prop P X Y hrho hmu hmu_nn hj ht hMt, hite])⟩
  · push Not at hne
    have hite (a b : ℝ) : (if rho ≠ 1 then a else b) = b :=
      ite_eq_right_iff.mpr fun h ↦ (h hne).elim
    simp_rw [hite]
    refine ⟨(((tendsto_const_nhds (x := (j : ℝ))).mul htend).mul
        ((tendsto_const_nhds (x := (j : ℝ) - 1)).add htend)).congr'
        (hev.mono fun t ht ↦ by rw [mixedMoment_prop P X Y hrho hmu hmu_nn j ht, hite]),
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((htend.sub (tendsto_const_nhds (x := (1 : ℝ)))).div_const (j : ℝ))).congr'
        ((hev.and hev_M).mono fun t ⟨ht, hMt⟩ ↦ by
          rw [corrIndex_prop P X Y hrho hmu hmu_nn hj ht hMt, hite])⟩

/-- Infinite cumulative-intensity limits of `m_{X·Y}(t; j)` and `r(t; j)` when `M(t) → +∞`
(fixing Erratum #10's missing `1 / j` in `2 / (j(ρ - 1))` when `ρ > 1`). -/
theorem tendsto_mixedMoment_corrIndex_prop_atTop (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hmu : ContinuousOn mu (Set.Ici 0)) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    (htend : Tendsto (cumInact mu) atTop atTop) :
    (rho < 1 → Tendsto (mixedMoment P X Y) atTop (𝓝 0) ∧
      Tendsto (corrIndex P X Y) atTop atTop) ∧
    (rho = 1 → Tendsto (mixedMoment P X Y) atTop atTop ∧
      Tendsto (corrIndex P X Y) atTop atTop) ∧
    (1 < rho → Tendsto (mixedMoment P X Y) atTop atTop ∧
      Tendsto (corrIndex P X Y) atTop (𝓝 (1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1))))) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  let hev := Filter.eventually_ge_atTop (0 : ℝ)
  have hev_M : ∀ᶠ t in atTop, 0 < cumInact mu t :=
    (Filter.tendsto_atTop.mp htend 1).mono fun _ ht ↦ by linarith
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have hr1 : rho - 1 < 0 := sub_neg.mpr hlt
    have he1 := tendsto_exp_mul_atTop_of_neg hr1 htend
    have he2 := tendsto_exp_mul_atTop_of_neg (by linarith : 2 * (rho - 1) < 0) htend
    have hme := tendsto_cumInact_mul_exp_atTop_of_neg hr1 htend
    have hite (a b : ℝ) : (if rho ≠ 1 then a else b) = a :=
      ite_eq_left_iff.mpr fun h ↦ (h hlt.ne).elim
    have h0 : (j : ℝ) * (2 * rho / (1 - rho)) * 0 +
        (j : ℝ) * ((j : ℝ) - 1 - 2 * rho / (1 - rho)) / (rho - 1) * (0 - 0) = 0 := by ring
    have hm_lim : Tendsto (mixedMoment P X Y) atTop (𝓝 0) :=
      (h0 ▸ ((tendsto_const_nhds.mul hme).add (tendsto_const_nhds.mul (he2.sub he1)))).congr'
        (hev.mono fun t ht ↦ by
          rw [mixedMoment_prop P X Y hrho hmu hmu_nn j ht, hite]
          rw [show 2 * (rho - 1) * cumInact mu t =
            (rho - 1) * cumInact mu t + (rho - 1) * cumInact mu t by ring, Real.exp_add]; ring)
    have hr_lim : Tendsto (corrIndex P X Y) atTop atTop := by
      have hden_lim : Tendsto (fun t ↦ 1 - Real.exp ((rho - 1) * cumInact mu t)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub he1
      have hfrac : Tendsto (fun t ↦ (2 * rho / (j : ℝ)) *
          (cumInact mu t * (1 - Real.exp ((rho - 1) * cumInact mu t))⁻¹)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity)
          (htend.atTop_mul_pos one_pos (by simpa using hden_lim.inv₀ one_ne_zero))
      exact ((tendsto_const_nhds (x := 1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1)))).add_atTop
        hfrac).congr' ((hev.and hev_M).mono fun t ⟨ht, hMt⟩ ↦ by
          rw [corrIndex_prop P X Y hrho hmu hmu_nn hj ht hMt, hite]
          have hj0 := hj_pos.ne'
          have hexp1 : Real.exp ((rho - 1) * cumInact mu t) - 1 ≠ 0 :=
            sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp (mul_ne_zero hr1.ne hMt.ne'))
          have hexp1' : 1 - Real.exp ((rho - 1) * cumInact mu t) ≠ 0 := by
            intro h; apply hexp1; linarith
          field_simp; ring)
    exact ⟨hm_lim, hr_lim⟩
  · subst heq
    have hite (a b : ℝ) : (if (1 : ℝ) ≠ 1 then a else b) = b :=
      ite_eq_right_iff.mpr fun h ↦ (h rfl).elim
    have hm_top : Tendsto (mixedMoment P X Y) atTop atTop :=
      tendsto_atTop_mono' atTop
        ((hev.and (Filter.tendsto_atTop.mp htend 1)).mono fun t ⟨ht0, ht⟩ ↦ by
          rw [mixedMoment_prop P X Y hrho hmu hmu_nn j ht0, hite]
          have hj1 : (0 : ℝ) ≤ (j : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hj)
          have hjM : 0 ≤ (j : ℝ) * cumInact mu t := by positivity
          nlinarith) (Tendsto.const_mul_atTop hj_pos htend)
    have hr_top : Tendsto (corrIndex P X Y) atTop atTop :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
        ((htend.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_div_const hj_pos)).congr'
        ((hev.and hev_M).mono fun t ⟨ht, hMt⟩ ↦ by
          rw [corrIndex_prop P X Y hrho hmu hmu_nn hj ht hMt, hite]; ring)
    exact ⟨hm_top, hr_top⟩
  · have hr1 : 0 < rho - 1 := sub_pos.mpr hgt
    have he_neg := tendsto_exp_mul_atTop_of_neg (by linarith : -(rho - 1) < 0) htend
    have hme_neg := tendsto_cumInact_mul_exp_atTop_of_neg (by linarith : -(rho - 1) < 0) htend
    have he2_top := tendsto_exp_mul_atTop_of_pos (by linarith : 0 < 2 * (rho - 1)) htend
    have hite (a b : ℝ) : (if rho ≠ 1 then a else b) = a :=
      ite_eq_left_iff.mpr fun h ↦ (h hgt.ne').elim
    have hm_top : Tendsto (mixedMoment P X Y) atTop atTop := by
      have hc_pos : 0 < (j : ℝ) * ((j : ℝ) - 1 + 2 * rho / (rho - 1)) / (rho - 1) := by
        have : (0 : ℝ) ≤ (j : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hj)
        positivity
      have hratio : Tendsto (fun t ↦ (j : ℝ) * (2 * rho / (1 - rho) *
          (cumInact mu t * Real.exp (-(rho - 1) * cumInact mu t)) +
          ((j : ℝ) - 1 - 2 * rho / (1 - rho)) * (1 - Real.exp (-(rho - 1) * cumInact mu t)) /
            (rho - 1))) atTop
          (𝓝 ((j : ℝ) * ((j : ℝ) - 1 + 2 * rho / (rho - 1)) / (rho - 1))) := by
        have hlim := (tendsto_const_nhds (x := (j : ℝ))).mul
          (((tendsto_const_nhds (x := 2 * rho / (1 - rho))).mul hme_neg).add
            (((tendsto_const_nhds (x := (j : ℝ) - 1 - 2 * rho / (1 - rho))).mul
              ((tendsto_const_nhds (x := (1 : ℝ))).sub he_neg)).div_const (rho - 1)))
        rwa [show (j : ℝ) * (2 * rho / (1 - rho) * 0 +
          ((j : ℝ) - 1 - 2 * rho / (1 - rho)) * (1 - 0) / (rho - 1)) =
          (j : ℝ) * ((j : ℝ) - 1 + 2 * rho / (rho - 1)) / (rho - 1) by
          have := hr1.ne'; have := (sub_neg.mpr hgt).ne'; field_simp; ring] at hlim
      refine (he2_top.atTop_mul_pos hc_pos hratio).congr' (hev.mono fun t ht ↦ ?_)
      rw [mixedMoment_prop P X Y hrho hmu hmu_nn j ht, hite]
      have he_inv : Real.exp (-(rho - 1) * cumInact mu t) =
          (Real.exp ((rho - 1) * cumInact mu t))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have he2_sq : Real.exp (2 * (rho - 1) * cumInact mu t) =
          Real.exp ((rho - 1) * cumInact mu t) ^ 2 := by
        rw [show 2 * (rho - 1) * cumInact mu t =
          (2 : ℕ) * ((rho - 1) * cumInact mu t) by push_cast; ring, Real.exp_nat_mul]
      have hexp0 : Real.exp ((rho - 1) * cumInact mu t) ≠ 0 := Real.exp_ne_zero _
      have hr10 := hr1.ne'; have h1r0 := (sub_neg.mpr hgt).ne'
      rw [he_inv, he2_sq]; field_simp
    have hr_lim : Tendsto (corrIndex P X Y) atTop
        (𝓝 (1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1)))) := by
      have hden_lim : Tendsto (fun t ↦ 1 - Real.exp (-(rho - 1) * cumInact mu t))
          atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub he_neg
      have hq_lim : Tendsto (fun t ↦ (2 * rho / (j : ℝ)) *
          ((cumInact mu t * Real.exp (-(rho - 1) * cumInact mu t)) /
            (1 - Real.exp (-(rho - 1) * cumInact mu t)))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 2 * rho / (j : ℝ))).mul
          (hme_neg.div hden_lim one_ne_zero)
      exact (sub_zero (1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1))) ▸
        (tendsto_const_nhds.sub hq_lim)).congr' ((hev.and hev_M).mono fun t ⟨ht, hMt⟩ ↦ by
          rw [corrIndex_prop P X Y hrho hmu hmu_nn hj ht hMt, hite]
          have hj0 := hj_pos.ne'
          have hexp1 : Real.exp ((rho - 1) * cumInact mu t) - 1 ≠ 0 :=
            sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr1 hMt)).ne'
          have hexp0 : Real.exp ((rho - 1) * cumInact mu t) ≠ 0 := Real.exp_ne_zero _
          have he_inv : Real.exp (-(rho - 1) * cumInact mu t) =
              (Real.exp ((rho - 1) * cumInact mu t))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          have h1e : 1 - (Real.exp ((rho - 1) * cumInact mu t))⁻¹ ≠ 0 := by
            intro h; apply hexp1
            have : (Real.exp ((rho - 1) * cumInact mu t))⁻¹ = 1 := by linarith
            rw [inv_eq_one] at this; linarith
          rw [he_inv]; field_simp [hj0, hexp0, hexp1, h1e])
    exact ⟨hm_top, hr_lim⟩

/-- Right-hand limit `lim_{t → 0⁺} r(t; j) = 1 - 1 / j < 1` for all `ρ > 0` and `1 ≤ j`
(fixing Erratum #11). -/
theorem tendsto_corrIndex_prop_nhdsGT_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hmu : ContinuousOn mu (Set.Ici 0)) (hmu_pos : ∀ t ≥ 0, 0 < mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j] :
    Tendsto (corrIndex P X Y) (𝓝[>] 0) (𝓝 (1 - 1 / (j : ℝ))) := by
  have hmu_nn : ∀ t ≥ 0, 0 ≤ mu t := fun t ht ↦ (hmu_pos t ht).le
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t ∧ 0 < cumInact mu t :=
    eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun t (ht : 0 < t) ↦
      ⟨ht.le, cumInact_pos hmu hmu_pos ht⟩)
  have hM0 := tendsto_cumInact_zero_nhdsWithin hmu hmu_pos
  by_cases hne : rho ≠ 1
  · have hite (a b : ℝ) : (if rho ≠ 1 then a else b) = a := ite_eq_left_iff.mpr fun h ↦ (h hne).elim
    have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hM_ne : Tendsto (cumInact mu) (𝓝[>] 0) (𝓝[≠] 0) :=
      hM0.mono_right (nhdsWithin_mono 0 fun _ hx ↦ hx.ne')
    have hratio : Tendsto (fun t ↦ cumInact mu t / (Real.exp ((rho - 1) * cumInact mu t) - 1))
        (𝓝[>] 0) (𝓝 (1 / (rho - 1))) := by
      have hinv := ((Real.tendsto_exp_mul_sub_one_div (rho - 1)).inv₀ hr1).comp hM_ne
      rw [one_div]; exact hinv.congr fun t ↦ by dsimp only [Function.comp_def]; rw [inv_div]
    have h0 : 1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1)) -
        (2 * rho / (j : ℝ)) * (1 / (rho - 1)) = 1 - 1 / (j : ℝ) := by field_simp; ring
    exact (h0 ▸ (tendsto_const_nhds.sub (tendsto_const_nhds.mul hratio))).congr'
      (hev.mono fun t ⟨ht, hMt⟩ ↦ by
        rw [corrIndex_prop P X Y hrho hmu hmu_nn hj ht hMt, hite]
        have hexp1 : Real.exp ((rho - 1) * cumInact mu t) - 1 ≠ 0 :=
          sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp (mul_ne_zero hr1 hMt.ne'))
        field_simp)
  · push Not at hne; subst hne
    have hite (a b : ℝ) : (if (1 : ℝ) ≠ 1 then a else b) = b :=
      ite_eq_right_iff.mpr fun h ↦ (h rfl).elim
    have h0 : (1 : ℝ) + (0 - 1) / (j : ℝ) = 1 - 1 / (j : ℝ) := by ring
    exact (h0 ▸ (tendsto_const_nhds.add
        (((hM0.mono_right nhdsWithin_le_nhds).sub tendsto_const_nhds).div_const (j : ℝ)))).congr'
      (hev.mono fun t ⟨ht, hMt⟩ ↦ by rw [corrIndex_prop P X Y hrho hmu hmu_nn hj ht hMt, hite])

/-- **Erratum #11 counterexample (Section 6.3)**: at `ρ = 2`, `μ ≡ 1`, `j = 1`, `r(t; 1) → 0 < 1`
as `t → 0⁺` and `r(1 / 4; 1) < 1`, refuting the paper's claim `r(0, j) > 1` for `ρ > 1`. -/
theorem erratum_prop_corrIndex_rightLimit_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun _ ↦ (2 : ℝ) * 1) (fun _ ↦ 1) 1),
      Tendsto (corrIndex P canonicalSpreaders canonicalInactives) (𝓝[>] 0) (𝓝 0) ∧
      corrIndex P canonicalSpreaders canonicalInactives (1 / 4) < 1 := by
  let P := canonicalMeasure (fun _ : ℝ ↦ (2 : ℝ) * 1) (fun _ ↦ 1)
    continuousOn_const continuousOn_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ zero_le_one) 1
  have hlim := tendsto_corrIndex_prop_nhdsGT_zero (rho := 2) P canonicalSpreaders canonicalInactives
    (by norm_num) continuousOn_const (fun _ _ ↦ zero_lt_one) le_rfl
  norm_num at hlim
  refine ⟨P, inferInstance, inferInstance, hlim, ?_⟩
  have hM : cumInact (fun _ ↦ (1 : ℝ)) (1 / 4) = 1 / 4 := by simp [cumInact_apply]
  rw [corrIndex_prop (rho := 2) P canonicalSpreaders canonicalInactives (by norm_num)
    continuousOn_const (fun _ _ ↦ zero_le_one) le_rfl (by norm_num) (by rw [hM]; norm_num),
    ite_eq_left_iff.mpr (by norm_num), hM]
  have h_low : (3 : ℝ) / 4 < Real.exp (-(1 / 4 : ℝ)) := by
    have h := Real.add_one_lt_exp (by norm_num : -(1 / 4 : ℝ) ≠ 0)
    linarith
  have hexp_lt : Real.exp (1 / 4 : ℝ) < 4 / 3 := by
    rw [Real.exp_neg] at h_low
    have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
    have : 3 / 4 * Real.exp (1 / 4 : ℝ) < 1 := by
      have := mul_lt_mul_of_pos_right h_low hpos
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    linarith
  have hexp1 : 0 < Real.exp (1 / 4 : ℝ) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have h3 : (3 : ℝ) < 1 / (Real.exp (1 / 4 : ℝ) - 1) := by
    rw [lt_div_iff₀ hexp1]; linarith
  have hval : 1 + 1 / ((1 : ℕ) : ℝ) + 2 / (((1 : ℕ) : ℝ) * (2 - 1)) -
      2 * (1 / 4 : ℝ) * 2 / (((1 : ℕ) : ℝ) * (Real.exp ((2 - 1) * (1 / 4 : ℝ)) - 1)) =
      4 - 1 / (Real.exp (1 / 4) - 1) := by norm_num
  rw [hval]; linarith

end CorrelationMoments

end Papers.arxiv_2405_06123
