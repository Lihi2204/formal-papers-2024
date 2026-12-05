module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Duerr, J. Ziehn, R. Kohlhaas, M.
   Roschani, M. Ruf, J. Beyerer, "Realtime Global Optimization of a Fail-Safe Emergency Stop
   Maneuver for Arbitrary Electrical / Electronical Failures in Automated Driving",
   arXiv:2405.08401 (v1), https://arxiv.org/abs/2405.08401v1, DOI:
   https://doi.org/10.1109/ITSC45102.2020.9294578. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2405_08401.Kinematics
public import Papers.arxiv_2405_08401.FubiniDecomposition
public import Papers.arxiv_2405_08401.SubstitutionCalculus
public import Papers.arxiv_2405_08401.PushforwardLimits
public import Papers.arxiv_2405_08401.MultiparameterLimits
public import Papers.arxiv_2405_08401.DiscretizationAndComplexity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Discrepancies and Physical Witnesses (`Papers/arxiv_2405_08401/ErrataAndWitnesses`)

Formal Lean 4 counterexamples, sharp repaired theorems, and non-degenerate intended-domain
instantiations for F. Duerr, J. Ziehn, R. Kohlhaas, M. Roschani, M. Ruf, and J. Beyerer,
*"Realtime Global Optimization of a Fail-Safe Emergency Stop Maneuver for Arbitrary Electrical /
Electronical Failures in Automated Driving"*, `arXiv:2405.08401v1` (2020 IEEE 23rd International
Conference on Intelligent Transportation Systems).

All results are proved in Lean with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Repaired general lemmas & literal source expressions**:
  `rawGammaBStop`, `rawTauBStopAlpha0`, `rawDerivTauBPlay`, `paperSigmaMin`, `paperSigmaMax`,
  `benchmarkRiskField`, `continuous_stoppingVelocity`, `hasDerivAt_tauCPlay_eq_derivTauC`,
  `familyTiming_mem_globalEnvelope`, `familyTiming_firstStep_error_le`.
* **Compiled-source discrepancy counterexamples (`arXiv:2405.08401v1`)**:
  `erratum_stoppingTiming_middleBranch`, `erratum_valveTransitionTime_factor`,
  `erratum_tauB_outerSqrt`, `erratum_singInterval_BStop`, `erratum_derivTauCPlay_sign`,
  `erratum_derivTauBPlay_missingSquare`, `erratum_regionC_upperLimit`,
  `erratum_firstStepBound_sign`, `erratum_sigmaMinMax_bounds`,
  `erratum_antiderivB_pointSubtraction`.
* **Non-degenerate intended-domain witnesses (Table I, Fig. 3, Fig. 7(a), Fig. 7(b))**:
  `witness_figure2_transition`, `witness_figure5a_constantValve`,
  `witness_figure5b_strongerBraking`, `witness_tableI_discreteGrid`,
  `witness_nonsingular_B_and_evalCandidateTotal`.

## Source correspondence

* Table I: reference bounds $v_0 \le 45\,\mathrm{m/s}$,
  $a \in [-9, -1]\,\mathrm{m/s^2}$, $t_{\mathrm{hzn}} = 10\,\mathrm{s}$,
  $\Delta t_{\mathrm{plan}} = 0.25\,\mathrm{s}$, $\kappa = 100\,\mathrm{m\,s^{-3}}$, and
  $\Delta t_{\mathrm{valve}} \le 0.08\,\mathrm{s}$.
* Fig. 3: transition scenario with $v_0 = 15\,\mathrm{m/s}$,
  $a_{\mathrm{prev}} = -4\,\mathrm{m/s^2}$, and $a_{\mathrm{next}} = -2\,\mathrm{m/s^2}$
  (`witness_figure2_transition`).
* Fig. 7(a): constant-valve scenario with $v_0 = 30\,\mathrm{m/s}$ and
  $a_{\mathrm{prev}} = a_{\mathrm{next}} = -5.5\,\mathrm{m/s^2}$
  (`witness_figure5a_constantValve`).
* Fig. 7(b)--(c): stronger-braking transition with $v_0 = 15\,\mathrm{m/s}$,
  $a_{\mathrm{prev}} = -2.2\,\mathrm{m/s^2}$, and $a_{\mathrm{next}} = -3.0\,\mathrm{m/s^2}$
  (`witness_figure5b_strongerBraking`).
* Section V-A--C ("Problem Solution"): short-horizon discretization
  ($\hat{\Delta} t = 0.1\,\mathrm{s}$) and grid precomputation (`witness_tableI_discreteGrid`).

## Formalization Notes

All items below refer strictly to compiled equations and inline text in `arXiv:2405.08401v1`:

1. **Middle branch of $\sigma(t, v_0, t_{\mathrm{fail}}, a)$ (Section III-B)**:
   The piecewise display writes $v_0 t_{\mathrm{fail}} + \frac{1}{2} a (t - t_{\mathrm{fail}})^2$
   for $t_{\mathrm{fail}} < t < t_\blacksquare$ (`rawStoppingTiming`), omitting $v_0 (t -
   t_{\mathrm{fail}})$ and causing a jump discontinuity of $v_0^2 / a$ at $t_\blacksquare$
   (`erratum_stoppingTiming_middleBranch`).
2. **Valve transition time formula (Section III-C)**:
   The inline text writes $t_{\mathrm{valve}} = t_{\mathrm{now}} + \kappa (a_{\mathrm{next}} -
   a_{\mathrm{prev}})$ (`rawValveTransitionTime`), multiplying by $\kappa$ instead of dividing by
   the valve speed $\kappa$ (`erratum_valveTransitionTime_factor`).
3. **Upper integration limits in $\langle P \rangle^{\mathbf{C}}_{\boldsymbol{\varepsilon}}$
   (Section IV, and Section V-A)**:
   The inner $s$-integrals over $\mathbf{C}_1$ and $\mathbf{C}_2$ write upper limits
   $\sigma^{\mathbf{B}}(t, t - \varepsilon_4)$ and $\sigma^{\mathbf{B}}(t, t_{\mathrm{plan}})$
   instead of $\sigma^{\mathbf{C}}(t, t - \varepsilon_4)$ and
   $\sigma^{\mathbf{C}}(t, t_{\mathrm{plan}})$ (`erratum_regionC_upperLimit`).
4. **Quadratic root parenthesization and $\alpha_0$ symbol in $\tau_{\mathrm{fail}}^{\mathbf{B}}$
   (Sections IV-A1 and IV-A2)**:
   Both displays place $\sqrt{D}$ outside the fraction multiplying
   $-\beta \pm \mathrm{sign}(\kappa)$ (`rawTauBPlay`, `rawTauBStop`), and
   $\gamma_\blacksquare = -v_0^2 - 2\alpha_0 s$ (`rawGammaBStop`) uses $\alpha_0$ instead of
   $a_{\mathrm{prev}}$ (`erratum_tauB_outerSqrt`).
5. **Singular failure-time interval in $\mathbf{B}_\blacksquare$ (Section IV-A2)**:
   For $\kappa < 0$ and $a_{\mathrm{prev}} < 0$, $t_{\mathrm{fail}}^+ < 0$ always, while
   $t_{\mathrm{fail}}^- \in [0, (a_{\mathrm{next}} - a_{\mathrm{prev}})/\kappa]$ iff
   $-2 a_{\mathrm{prev}}^2 / \kappa \le v_0 \le -2 a_{\mathrm{next}}^2 / \kappa$, omitting the
   lower bound $-2 a_{\mathrm{prev}}^2 / \kappa$ and attributing the interval to
   $t_{\mathrm{fail}}^+$ (`erratum_singInterval_BStop`).
6. **Partial derivatives $\partial \tau_{\mathrm{fail}}^{\mathbf{B}} / \partial s$ and
   $\partial \tau_{\mathrm{fail}}^{\mathbf{C}} / \partial s$ (Section IV-A5, `\label{eq:dtau-b-ds}`
   and `\label{eq:dtau-c-ds}`)**:
   The $\mathbf{B}_\blacktriangleright$ branch omits the square on $\beta_\blacktriangleright$
   (`erratum_derivTauBPlay_missingSquare`), and the $\mathbf{C}_\blacktriangleright$ branch writes
   $\sqrt{2 v_0 t + 2 s}$ with $+2s$ instead of $-2s$ (`erratum_derivTauCPlay_sign`).
7. **Grid trajectory bounds $\sigma_{\min}, \sigma_{\max}$, first-step deviation bound, and
   $\mathcal{I}^{\mathbf{B}}$ point subtraction (Sections V-A and V-B)**:
   The grid envelope formulas swap $a_{\min}$ and $a_{\max}$ (`erratum_sigmaMinMax_bounds`), the
   first-step deviation bound writes $\frac{1}{2} a_{\max} \hat{\Delta} t^2 = 4.5\,\mathrm{cm}$
   with $a_{\max} = -1\,\mathrm{m/s^2}$ (giving $-0.005\,\mathrm{m} < 0$) instead of
   $\frac{1}{2} (-a_{\min}) \hat{\Delta} t^2 = 0.045\,\mathrm{m} = 4.5\,\mathrm{cm}$ with
   $a_{\min} = -9\,\mathrm{m/s^2}$ (`erratum_firstStepBound_sign`), and $\mathcal{I}^{\mathbf{B}}$
   subtracts the single grid value at $\sigma(\hat{t}, t_{\mathrm{now}})$ rather than the prefix
   sum up to $\sigma(\hat{t}, t_{\mathrm{now}})$ (`erratum_antiderivB_pointSubtraction`).
-/

@[expose] public section

namespace Papers.arxiv_2405_08401

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### Literal Source Expressions and General Repaired Theorems -/

/-- Literal constant coefficient `γ_■ = -v₀ ^ 2 - 2 * α₀ * s` from Section IV-A2 of
`arXiv:2405.08401v1`, which writes `α₀` in place of `aPrev`. -/
noncomputable def rawGammaBStop (v₀ α₀ s : ℝ) : ℝ :=
  -v₀ ^ 2 - 2 * α₀ * s

/-- Definitional unfolding of `rawGammaBStop`. -/
theorem rawGammaBStop_def (v₀ α₀ s : ℝ) :
    rawGammaBStop v₀ α₀ s = -v₀ ^ 2 - 2 * α₀ * s :=
  rfl

/-- Inverse failure-time formula on `B_■` using the literal source coefficient
`rawGammaBStop v₀ α₀ s`. -/
noncomputable def rawTauBStopAlpha0 (v₀ aPrev α₀ κ signBranch s : ℝ) : ℝ :=
  (-betaBStop v₀ aPrev κ s + signBranch * √(betaBStop v₀ aPrev κ s ^ 2 -
    4 * alphaBStop v₀ κ * rawGammaBStop v₀ α₀ s)) / (2 * alphaBStop v₀ κ)

/-- Definitional unfolding of `rawTauBStopAlpha0`. -/
theorem rawTauBStopAlpha0_def (v₀ aPrev α₀ κ signBranch s : ℝ) :
    rawTauBStopAlpha0 v₀ aPrev α₀ κ signBranch s =
      (-betaBStop v₀ aPrev κ s + signBranch * √(betaBStop v₀ aPrev κ s ^ 2 -
        4 * alphaBStop v₀ κ * rawGammaBStop v₀ α₀ s)) / (2 * alphaBStop v₀ κ) :=
  rfl

/-- Literal partial derivative `∂τ^B_▶ / ∂s` from Section IV-A5 of `arXiv:2405.08401v1`,
omitting the square on `betaBPlay aPrev κ t`. -/
noncomputable def rawDerivTauBPlay (v₀ aPrev κ signBranch t s : ℝ) : ℝ :=
  signBranch / √(betaBPlay aPrev κ t - 4 * alphaBPlay aPrev κ t * gammaBPlay v₀ aPrev t +
    4 * alphaBPlay aPrev κ t * s)

/-- Definitional unfolding of `rawDerivTauBPlay`. -/
theorem rawDerivTauBPlay_def (v₀ aPrev κ signBranch t s : ℝ) :
    rawDerivTauBPlay v₀ aPrev κ signBranch t s = signBranch /
      √(betaBPlay aPrev κ t - 4 * alphaBPlay aPrev κ t * gammaBPlay v₀ aPrev t +
        4 * alphaBPlay aPrev κ t * s) :=
  rfl

/-- Literal lower trajectory envelope `σ_min(t)` from Section V-A of `arXiv:2405.08401v1`,
evaluated at `aMax` rather than `aMin`. -/
noncomputable def paperSigmaMin (v₀ aPrev aMax κ t : ℝ) : ℝ :=
  stoppingTiming v₀ ((aMax - aPrev) / κ) aMax t

/-- Definitional unfolding of `paperSigmaMin`. -/
theorem paperSigmaMin_def (v₀ aPrev aMax κ t : ℝ) :
    paperSigmaMin v₀ aPrev aMax κ t = stoppingTiming v₀ ((aMax - aPrev) / κ) aMax t :=
  rfl

/-- Literal upper trajectory envelope `σ_max(t)` from Section V-A of `arXiv:2405.08401v1`,
evaluated at `aMin` with signed `κSigned` rather than `aMax`. -/
noncomputable def paperSigmaMax (v₀ aPrev aMin κSigned t : ℝ) : ℝ :=
  stoppingTiming v₀ ((aMin - aPrev) / κSigned) aMin t

/-- Definitional unfolding of `paperSigmaMax`. -/
theorem paperSigmaMax_def (v₀ aPrev aMin κSigned t : ℝ) :
    paperSigmaMax v₀ aPrev aMin κSigned t =
      stoppingTiming v₀ ((aMin - aPrev) / κSigned) aMin t :=
  rfl

/-- Smooth strictly positive benchmark risk field `W(t, s) = 1 + (s - 50) ^ 2 / 100`. -/
noncomputable def benchmarkRiskField (_t s : ℝ) : ℝ :=
  1 + (s - 50) ^ 2 / 100

/-- Definitional unfolding of `benchmarkRiskField`. -/
theorem benchmarkRiskField_def (t s : ℝ) :
    benchmarkRiskField t s = 1 + (s - 50) ^ 2 / 100 :=
  rfl

/-- `benchmarkRiskField` is strictly positive everywhere and jointly continuous on `ℝ × ℝ`. -/
theorem benchmarkRiskField_pos_and_continuous :
    (∀ t s : ℝ, 0 < benchmarkRiskField t s) ∧
      Continuous (Function.uncurry benchmarkRiskField) := by
  refine ⟨fun t s => ?_, ?_⟩
  · rw [benchmarkRiskField_def]
    positivity
  · have heq : Function.uncurry benchmarkRiskField =
        fun p : ℝ × ℝ => (1 : ℝ) + (p.2 - 50) ^ 2 / 100 := by
      ext p
      exact benchmarkRiskField_def p.1 p.2
    rw [heq]
    fun_prop

/-- Global continuity of `stoppingVelocity v₀ tFail a` when `0 ≤ v₀` and `a < 0`, establishing that
`stoppingTiming v₀ tFail a` is globally `C¹`. -/
theorem continuous_stoppingVelocity {v₀ tFail a : ℝ} (hv : 0 ≤ v₀) (ha : a < 0) :
    Continuous (stoppingVelocity v₀ tFail a) := by
  have heq : stoppingVelocity v₀ tFail a =
      fun t => max 0 (min v₀ (v₀ + a * (t - tFail))) := by
    ext t
    have ha0 : a ≠ 0 := ha.ne
    rcases le_total t tFail with ht1 | ht1
    · have hge : v₀ ≤ v₀ + a * (t - tFail) := by
        nlinarith [mul_nonneg_of_nonpos_of_nonpos ha.le (sub_nonpos.mpr ht1)]
      rw [stoppingVelocity_of_le ht1, min_eq_left hge, max_eq_right hv]
    · rcases le_total t (stoppingTime v₀ tFail a) with ht2 | ht2
      · have hle : v₀ + a * (t - tFail) ≤ v₀ := by
          nlinarith [mul_nonpos_of_nonpos_of_nonneg ha.le (sub_nonneg.mpr ht1)]
        have hmul : -v₀ ≤ a * (t - tFail) := by
          rw [stoppingTime_def] at ht2
          calc
            -v₀ = a * (-(v₀ / a)) := by field_simp
            _ ≤ a * (t - tFail) := mul_le_mul_of_nonpos_left (by linarith) ha.le
        have hnonneg : 0 ≤ v₀ + a * (t - tFail) := by linarith
        rw [stoppingVelocity_of_between ht1 ht2, min_eq_right hle, max_eq_right hnonneg]
      · have hmul : a * (t - tFail) ≤ -v₀ := by
          rw [stoppingTime_def] at ht2
          calc
            a * (t - tFail) ≤ a * (-(v₀ / a)) := mul_le_mul_of_nonpos_left (by linarith) ha.le
            _ = -v₀ := by field_simp
        have hle0 : v₀ + a * (t - tFail) ≤ 0 := by linarith
        rw [stoppingVelocity_of_stoppingTime_le hv ha ht2, min_eq_right (le_trans hle0 hv),
          max_eq_left hle0]
  rw [heq]
  fun_prop

/-- Repaired derivative identity on `C_▶`: whenever `aNext < 0` and
`v₀ * t + v₀ ^ 2 / (2 * aNext) < s < v₀ * t`, `tauCPlay v₀ aNext t` has derivative
`derivTauC v₀ aNext t s` at `s`. -/
theorem hasDerivAt_tauCPlay_eq_derivTauC {v₀ aNext t s : ℝ}
    (ha : aNext < 0) (hsLow : v₀ * t + v₀ ^ 2 / (2 * aNext) < s) (hsHigh : s < v₀ * t) :
    HasDerivAt (tauCPlay v₀ aNext t) (derivTauC v₀ aNext t s) s := by
  rw [derivTauC_def]
  split_ifs
  exact hasDerivAt_tauCPlay ha hsHigh

/-- Global trajectory envelope: for `0 ≤ v₀`, `aMin ≤ aPrev ≤ aMax`, `aMin ≤ aNext ≤ aMax`,
`aMax < 0`, and `tFail ∈ [tNow, tPlan]`, `familyTiming` is enclosed between the shortest trajectory
`stoppingTiming v₀ tNow aMin t` and the longest trajectory `stoppingTiming v₀ tPlan aMax t`. -/
theorem familyTiming_mem_globalEnvelope
    {v₀ tNow tPlan κ aPrev aNext aMin aMax t tFail : ℝ}
    (hv : 0 ≤ v₀) (haPrev : aPrev ∈ Icc aMin aMax) (haNext : aNext ∈ Icc aMin aMax)
    (haMax : aMax < 0) (htFail : tFail ∈ Icc tNow tPlan) :
    stoppingTiming v₀ tNow aMin t ≤ familyTiming v₀ tNow κ aPrev aNext t tFail ∧
      familyTiming v₀ tNow κ aPrev aNext t tFail ≤ stoppingTiming v₀ tPlan aMax t := by
  set a := effectiveAccel tNow κ aPrev aNext tFail
  have haMem := effectiveAccel_mem_Icc tNow κ aPrev aNext tFail
  have haMinLe : aMin ≤ a := le_trans (le_min haPrev.1 haNext.1) haMem.1
  have haLeMax : a ≤ aMax := le_trans haMem.2 (max_le haPrev.2 haNext.2)
  have haNeg : a < 0 := lt_of_le_of_lt haLeMax haMax
  have haMinNeg : aMin < 0 := lt_of_le_of_lt haMinLe haNeg
  rw [familyTiming_def]
  constructor
  · calc
      stoppingTiming v₀ tNow aMin t ≤ stoppingTiming v₀ tFail aMin t :=
        stoppingTiming_mono_tFail hv haMinNeg htFail.1 t
      _ ≤ stoppingTiming v₀ tFail a t :=
        stoppingTiming_mono_accel hv (mem_Iio.mpr haMinNeg) (mem_Iio.mpr haNeg) haMinLe
  · calc
      stoppingTiming v₀ tFail a t ≤ stoppingTiming v₀ tPlan a t :=
        stoppingTiming_mono_tFail hv haNeg htFail.2 t
      _ ≤ stoppingTiming v₀ tPlan aMax t :=
        stoppingTiming_mono_accel hv (mem_Iio.mpr haNeg) (mem_Iio.mpr haMax) haLeMax

/-- Repaired first-step positional deviation bound from Section V-A: for `0 ≤ v₀`,
`aPrev, aNext ∈ [aMin, aMax]` with `aMax < 0`, `t ∈ [tNow, tNow + dtHat]`, and `tNow ≤ tFail`,
the deviation `v₀ * t - familyTiming v₀ tNow κ aPrev aNext t tFail` lies in
`[0, (1 / 2) * (-aMin) * dtHat ^ 2]`. -/
theorem familyTiming_firstStep_error_le
    {v₀ tNow dtHat κ aPrev aNext aMin aMax t tFail : ℝ}
    (hv : 0 ≤ v₀) (haPrev : aPrev ∈ Icc aMin aMax) (haNext : aNext ∈ Icc aMin aMax)
    (haMax : aMax < 0) (_ht0 : tNow ≤ t) (ht1 : t ≤ tNow + dtHat) (htFail : tNow ≤ tFail) :
    0 ≤ v₀ * t - familyTiming v₀ tNow κ aPrev aNext t tFail ∧
      v₀ * t - familyTiming v₀ tNow κ aPrev aNext t tFail ≤
        (1 / 2 : ℝ) * (-aMin) * dtHat ^ 2 := by
  set a := effectiveAccel tNow κ aPrev aNext tFail
  have haMem := effectiveAccel_mem_Icc tNow κ aPrev aNext tFail
  have haMinLe : aMin ≤ a := le_trans (le_min haPrev.1 haNext.1) haMem.1
  have haLeMax : a ≤ aMax := le_trans haMem.2 (max_le haPrev.2 haNext.2)
  have haNeg : a < 0 := lt_of_le_of_lt haLeMax haMax
  have hBoundMax : (1 / 2 : ℝ) * (-aMin) * dtHat ^ 2 ≥ 0 :=
    mul_nonneg (by linarith) (sq_nonneg dtHat)
  rw [familyTiming_def]
  rcases le_total t tFail with h1 | h1
  · rw [stoppingTiming_of_le h1, sub_self]
    exact ⟨le_rfl, hBoundMax⟩
  · have hdt : (t - tFail) ^ 2 ≤ dtHat ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr h1) (by linarith) 2
    have hQuadLe : (1 / 2 : ℝ) * (-a) * (t - tFail) ^ 2 ≤
        (1 / 2 : ℝ) * (-aMin) * dtHat ^ 2 := by
      calc
        (1 / 2 : ℝ) * (-a) * (t - tFail) ^ 2
            ≤ (1 / 2 : ℝ) * (-aMin) * (t - tFail) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ ≤ (1 / 2 : ℝ) * (-aMin) * dtHat ^ 2 :=
          mul_le_mul_of_nonneg_left hdt (by linarith)
    rcases le_total t (stoppingTime v₀ tFail a) with h2 | h2
    · rw [stoppingTiming_of_between h1 h2]
      have hexp : v₀ * t - (v₀ * t + a * (t - tFail) ^ 2 / 2) =
          (1 / 2 : ℝ) * (-a) * (t - tFail) ^ 2 := by ring
      rw [hexp]
      exact ⟨mul_nonneg (by linarith) (sq_nonneg _), hQuadLe⟩
    · rw [stoppingTiming_of_stoppingTime_le hv haNeg h2, stoppingDist_def]
      have ha0 : a ≠ 0 := haNeg.ne
      have hmul : -(v₀ ^ 2 / a) ≤ v₀ * (t - tFail) := by
        rw [stoppingTime_def] at h2
        calc
          -(v₀ ^ 2 / a) = v₀ * (-(v₀ / a)) := by field_simp
          _ ≤ v₀ * (t - tFail) := mul_le_mul_of_nonneg_left (by linarith) hv
      have hle0 : 0 ≤ -(v₀ ^ 2 / (2 * a)) :=
        neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos (sq_nonneg v₀) (by linarith))
      have hnonneg : 0 ≤ v₀ * t - (v₀ * tFail - v₀ ^ 2 / (2 * a)) := by
        calc
          (0 : ℝ) ≤ -(v₀ ^ 2 / (2 * a)) := hle0
          _ = -(v₀ ^ 2 / a) + v₀ ^ 2 / (2 * a) := by ring
          _ ≤ v₀ * (t - tFail) + v₀ ^ 2 / (2 * a) := add_le_add_left hmul _
          _ = v₀ * t - (v₀ * tFail - v₀ ^ 2 / (2 * a)) := by ring
      have hdiffNonneg : 0 ≤ ((-a) * (t - tFail) - v₀) ^ 2 / (2 * (-a)) :=
        div_nonneg (sq_nonneg _) (by linarith)
      have hupper : v₀ * t - (v₀ * tFail - v₀ ^ 2 / (2 * a)) ≤
          (1 / 2 : ℝ) * (-a) * (t - tFail) ^ 2 := by
        calc
          v₀ * t - (v₀ * tFail - v₀ ^ 2 / (2 * a))
              ≤ v₀ * t - (v₀ * tFail - v₀ ^ 2 / (2 * a)) +
                  ((-a) * (t - tFail) - v₀) ^ 2 / (2 * (-a)) := by linarith
          _ = (1 / 2 : ℝ) * (-a) * (t - tFail) ^ 2 := by
            field_simp
            ring
      exact ⟨hnonneg, le_trans hupper hQuadLe⟩

/-! ### Compiled-Source Discrepancy Counterexamples (`arXiv:2405.08401v1`) -/

/-- Counterexample and repair for the middle branch of `σ(t, v₀, tFail, a)` in Section III-B
(`arXiv:2405.08401v1`). At `v₀ = 15`, `tFail = 0`, `a = -4`, `rawStoppingTiming` approaches
`-225 / 8` from the left of `stoppingTime 15 0 (-4) = 15 / 4` while jumping to
`225 / 8 = stoppingDist 15 0 (-4)` at `15 / 4`, whereas `stoppingTiming` matches `stoppingDist`
and is globally `C¹`. -/
theorem erratum_stoppingTiming_middleBranch :
    stoppingTime 15 0 (-4) = 15 / 4 ∧
      stoppingDist 15 0 (-4) = 225 / 8 ∧
      Tendsto (rawStoppingTiming 15 0 (-4)) (𝓝[<] (stoppingTime 15 0 (-4))) (𝓝 (-225 / 8)) ∧
      rawStoppingTiming 15 0 (-4) (stoppingTime 15 0 (-4)) = 225 / 8 ∧
      ¬ ContinuousAt (rawStoppingTiming 15 0 (-4)) (stoppingTime 15 0 (-4)) ∧
      stoppingTiming 15 0 (-4) (stoppingTime 15 0 (-4)) = stoppingDist 15 0 (-4) ∧
      ContinuousAt (stoppingTiming 15 0 (-4)) (stoppingTime 15 0 (-4)) ∧
      (∀ t : ℝ, HasDerivAt (stoppingTiming 15 0 (-4)) (stoppingVelocity 15 0 (-4) t) t) ∧
      Continuous (stoppingVelocity 15 0 (-4)) := by
  have htStop : stoppingTime 15 0 (-4) = 15 / 4 := by
    rw [stoppingTime_def]
    norm_num
  have hsStop : stoppingDist 15 0 (-4) = 225 / 8 := by
    rw [stoppingDist_def]
    norm_num
  refine ⟨htStop, hsStop, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hquad : Continuous (fun s : ℝ => 15 * (0 : ℝ) + (-4) * (s - 0) ^ 2 / 2) := by
      fun_prop
    have htend : Tendsto (fun s : ℝ => 15 * (0 : ℝ) + (-4) * (s - 0) ^ 2 / 2)
        (𝓝[<] (15 / 4 : ℝ)) (𝓝 (-225 / 8)) := by
      have hev : (15 : ℝ) * 0 + (-4) * ((15 / 4 : ℝ) - 0) ^ 2 / 2 = -225 / 8 := by norm_num
      rw [← hev]
      exact hquad.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [htStop]
    refine htend.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 15 / 4)] with s hs
    rw [rawStoppingTiming_def, htStop]
    split_ifs <;> linarith [hs.1, hs.2]
  · rw [rawStoppingTiming_def, htStop, hsStop]
    split_ifs with h1 h2
    · linarith
    · rfl
    · exact absurd le_rfl h2
  · exact not_continuousAt_rawStoppingTiming (by norm_num) (by norm_num)
  · exact stoppingTiming_of_stoppingTime_le (by norm_num) (by norm_num) le_rfl
  · exact (continuous_stoppingTiming (by norm_num) (by norm_num)).continuousAt
  · exact hasDerivAt_stoppingTiming (by norm_num) (by norm_num)
  · exact continuous_stoppingVelocity (by norm_num) (by norm_num)

/-- Counterexample and repair for the valve transition time in Section III-C (`arXiv:2405.08401v1`)
on Table I parameters (`tNow = 0`, `aPrev = -1`, `aNext = -9`, `κ = 100`). The literal product
formula gives `-800` (or `+800` with signed `-100`), violating `0 ≤ tValve - tNow ≤ 0.08`,
whereas `valveTransitionTime 0 100 (-1) (-9) = 0.08`. -/
theorem erratum_valveTransitionTime_factor :
    rawValveTransitionTime 0 100 (-1) (-9) = -800 ∧
      rawValveTransitionTime 0 (-100) (-1) (-9) = 800 ∧
      rawValveTransitionTime 0 100 (-1) (-9) - 0 ∉ Icc (0 : ℝ) 0.08 ∧
      rawValveTransitionTime 0 (-100) (-1) (-9) - 0 ∉ Icc (0 : ℝ) 0.08 ∧
      valveTransitionTime 0 100 (-1) (-9) = 0.08 ∧
      valveTransitionTime 0 100 (-1) (-9) - 0 ∈ Icc (0 : ℝ) 0.08 ∧
      valveTransitionTime 0 100 (-1) (-9) / 0.25 = 0.32 := by
  have h1 : rawValveTransitionTime 0 100 (-1) (-9) = -800 := by
    rw [rawValveTransitionTime_def]
    norm_num
  have h2 : rawValveTransitionTime 0 (-100) (-1) (-9) = 800 := by
    rw [rawValveTransitionTime_def]
    norm_num
  have h3 : valveTransitionTime 0 100 (-1) (-9) = 0.08 := by
    rw [valveTransitionTime_def]
    norm_num
  rw [h1, h2, h3]
  refine ⟨rfl, rfl, ?_, ?_, rfl, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · simp only [mem_Icc, not_and, not_le]
    intro h
    linarith
  · simp only [mem_Icc, not_and, not_le]
    intro _
    linarith

/-- Counterexample and repair for the inverse failure-time formulas `τ^B_▶` and `τ^B_■` in
Sections IV-A1 and IV-A2 (`arXiv:2405.08401v1`) on Figure 3 / Table I parameters (`v₀ = 15`,
`aPrev = -4`, `κ = 100`). Placing `√D` outside the fraction (`rawTauBPlay`, `rawTauBStop`) or
substituting `α₀` in `rawGammaBStop` fails right-inversion, whereas `tauBPlay` and `tauBStop`
satisfy `approxSigmaBPlay_tauBPlay` and `sigmaBStop_tauBStop`. -/
theorem erratum_tauB_outerSqrt :
    approxSigmaBPlay 15 (-4) 100 (rawTauBPlay 15 (-4) 100 1 2 28) 2 ≠ 28 ∧
      approxSigmaBPlay 15 (-4) 100 (rawTauBPlay 15 (-4) 100 (-1) 2 28) 2 ≠ 28 ∧
      approxSigmaBPlay 15 (-4) 100 (tauBPlay 15 (-4) 100 1 2 28) 2 = 28 ∧
      approxSigmaBPlay 15 (-4) 100 (tauBPlay 15 (-4) 100 (-1) 2 28) 2 = 28 ∧
      sigmaBStop 15 (-4) 100 (rawTauBStop 15 (-4) 100 (-1) (753 / 20)) ≠ 753 / 20 ∧
      sigmaBStop 15 (-4) 100 (rawTauBStop 15 (-4) 100 1 (753 / 20)) ≠ 753 / 20 ∧
      rawGammaBStop 15 0 (753 / 20) ≠ gammaBStop 15 (-4) (753 / 20) ∧
      sigmaBStop 15 (-4) 100 (rawTauBStopAlpha0 15 (-4) 0 100 (-1) (753 / 20)) ≠ 753 / 20 ∧
      sigmaBStop 15 (-4) 100 (tauBStop 15 (-4) 100 (-1) (753 / 20)) = 753 / 20 ∧
      sigmaBStop 15 (-4) 100 (tauBStop 15 (-4) 100 1 (753 / 20)) = 753 / 20 := by
  have hDPlay : 0 ≤ betaBPlay (-4) 100 2 ^ 2 -
      4 * alphaBPlay (-4) 100 2 * gammaBPlay 15 (-4) 2 +
      4 * alphaBPlay (-4) 100 2 * 28 := by
    rw [alphaBPlay_def, betaBPlay_def, gammaBPlay_def]
    norm_num
  have hαPlay : alphaBPlay (-4) 100 2 ≠ 0 := by
    rw [alphaBPlay_def]
    norm_num
  have hDStop : 0 ≤ betaBStop 15 (-4) 100 (753 / 20) ^ 2 -
      4 * alphaBStop 15 100 * gammaBStop 15 (-4) (753 / 20) := by
    rw [alphaBStop_def, betaBStop_def, gammaBStop_def]
    norm_num
  refine ⟨?_, ?_, approxSigmaBPlay_tauBPlay hαPlay (by norm_num) hDPlay,
    approxSigmaBPlay_tauBPlay hαPlay (by norm_num) hDPlay, ?_, ?_, ?_, ?_,
    sigmaBStop_tauBStop (by norm_num) (by norm_num) (by norm_num) hDStop,
    sigmaBStop_tauBStop (by norm_num) (by norm_num) (by norm_num) hDStop⟩
  · rw [approxSigmaBPlay_def, rawTauBPlay_def, alphaBPlay_def, betaBPlay_def, gammaBPlay_def]
    norm_num
  · rw [approxSigmaBPlay_def, rawTauBPlay_def, alphaBPlay_def, betaBPlay_def, gammaBPlay_def]
    norm_num
  · rw [sigmaBStop_def, rawTauBStop_def, alphaBStop_def, betaBStop_def, gammaBStop_def]
    norm_num
  · rw [sigmaBStop_def, rawTauBStop_def, alphaBStop_def, betaBStop_def, gammaBStop_def]
    norm_num
  · rw [rawGammaBStop_def, gammaBStop_def]
    norm_num
  · intro heq
    set τ := rawTauBStopAlpha0 15 (-4) 0 100 (-1) (753 / 20)
    set A := alphaBStop 15 100
    set B := betaBStop 15 (-4) 100 (753 / 20)
    set G0 := rawGammaBStop 15 0 (753 / 20)
    set R := √(B ^ 2 - 4 * A * G0)
    have hD0 : 0 ≤ B ^ 2 - 4 * A * G0 := by
      dsimp [A, B, G0]
      rw [alphaBStop_def, betaBStop_def, rawGammaBStop_def]
      norm_num
    have hsq0 : R ^ 2 = B ^ 2 - 4 * A * G0 := Real.sq_sqrt hD0
    have hA0 : A ≠ 0 := by
      dsimp [A]
      rw [alphaBStop_def]
      norm_num
    have hτ : τ = (-B - R) / (2 * A) := by
      dsimp [τ, A, B, G0, R]
      rw [rawTauBStopAlpha0_def]
      ring
    have hquad0 : A * τ ^ 2 + B * τ + G0 = 0 := by
      calc
        A * τ ^ 2 + B * τ + G0
            = A * ((-B - R) / (2 * A)) ^ 2 + B * ((-B - R) / (2 * A)) + G0 := by rw [hτ]
        _ = (R ^ 2 - (B ^ 2 - 4 * A * G0)) / (4 * A) := by field_simp; ring
        _ = 0 := by rw [hsq0, sub_self, zero_div]
    rw [sigmaBStop_def] at heq
    have hden : 2 * (-4 : ℝ) + 2 * 100 * τ ≠ 0 := by
      intro hzero
      have hτval : τ = 4 / 100 := by linarith
      rw [hτval] at hquad0
      dsimp [A, B, G0] at hquad0
      rw [alphaBStop_def, betaBStop_def, rawGammaBStop_def] at hquad0
      norm_num at hquad0
    have hrel : 15 ^ 2 / (2 * (-4 : ℝ) + 2 * 100 * τ) = 15 * τ - 753 / 20 := by linarith
    have hmul : (15 * τ - 753 / 20) * (2 * (-4 : ℝ) + 2 * 100 * τ) = 15 ^ 2 :=
      ((div_eq_iff hden).mp hrel).symm
    have hexp : A * τ ^ 2 + B * τ + gammaBStop 15 (-4) (753 / 20) =
        (15 * τ - 753 / 20) * (2 * (-4 : ℝ) + 2 * 100 * τ) - 15 ^ 2 := by
      dsimp [A, B]
      rw [alphaBStop_def, betaBStop_def, gammaBStop_def]
      ring
    have hquad1 : A * τ ^ 2 + B * τ + gammaBStop 15 (-4) (753 / 20) = 0 := by linarith
    have hgam : G0 = gammaBStop 15 (-4) (753 / 20) := by linarith
    dsimp [G0] at hgam
    rw [rawGammaBStop_def, gammaBStop_def] at hgam
    norm_num at hgam

/-- Counterexample and sharp characterization for singular failure times in `B_■` (Section IV-A2,
`arXiv:2405.08401v1`) on Table I parameters (`aPrev = -5`, `aNext = -9`, `κ = -100`). For
`v₀ = 0.1 < 1.62 = -2 * aNext ^ 2 / κ`, neither `tauBStopSingPlus` nor `tauBStopSingMinus` lies in
`[0, 0.04]`, whereas for `v₀ = 1.0`, `tauBStopSingPlus < 0` while `tauBStopSingMinus ∈ [0, 0.04]`.
The exact membership condition for `tauBStopSingMinus` is `0.5 ≤ v₀ ≤ 1.62`. -/
theorem erratum_singInterval_BStop :
    -2 * (-9 : ℝ) ^ 2 / (-100) = 1.62 ∧
      (0.1 : ℝ) < -2 * (-9 : ℝ) ^ 2 / (-100) ∧
      tauBStopSingPlus 0.1 (-5) (-100) ∉ Icc (0 : ℝ) 0.04 ∧
      tauBStopSingMinus 0.1 (-5) (-100) ∉ Icc (0 : ℝ) 0.04 ∧
      tauBStopSingPlus 1.0 (-5) (-100) < 0 ∧
      tauBStopSingMinus 1.0 (-5) (-100) ∈ Icc (0 : ℝ) 0.04 ∧
      (∀ v₀ : ℝ, 0 ≤ v₀ →
        (tauBStopSingMinus v₀ (-5) (-100) ∈ Icc (0 : ℝ) 0.04 ↔ 0.5 ≤ v₀ ∧ v₀ ≤ 1.62)) := by
  have hIcc : (0.04 : ℝ) = ((-9 : ℝ) - (-5)) / (-100) := by norm_num
  have hiff : ∀ v₀ : ℝ, 0 ≤ v₀ →
      (tauBStopSingMinus v₀ (-5) (-100) ∈ Icc (0 : ℝ) 0.04 ↔ 0.5 ≤ v₀ ∧ v₀ ≤ 1.62) := by
    intro v₀ hv
    rw [hIcc, tauBStopSingMinus_mem_Icc_iff hv (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, hiff⟩
  · intro hmem
    exact absurd hmem.1 (not_le_of_gt (tauBStopSingPlus_neg_of_neg (by norm_num) (by norm_num)))
  · rw [hiff 0.1 (by norm_num)]
    norm_num
  · exact tauBStopSingPlus_neg_of_neg (by norm_num) (by norm_num)
  · rw [hiff 1.0 (by norm_num)]
    norm_num

/-- Counterexample and repair for `∂τ^C_▶ / ∂s` in Section IV-A5 (`arXiv:2405.08401v1`) on Figure 3
parameters (`v₀ = 15`, `aNext = -4`, `t = 2`, `s = 28 = sigmaCPlay 15 (-4) 1 2`). The literal source
formula `rawDerivTauCPlay` uses `+ 2 * s` under the second radical and disagrees with `derivTauC`,
whereas `tauCPlay 15 (-4) 2` has derivative `derivTauC 15 (-4) 2 28 = 1 / 4` at `s = 28`. -/
theorem erratum_derivTauCPlay_sign :
    rawDerivTauCPlay 15 (-4) 2 28 ≠ derivTauC 15 (-4) 2 28 ∧
      derivTauC 15 (-4) 2 28 = 1 / 4 ∧
      HasDerivAt (tauCPlay 15 (-4) 2) (derivTauC 15 (-4) 2 28) 28 := by
  have hderiv : HasDerivAt (tauCPlay 15 (-4) 2) (derivTauC 15 (-4) 2 28) 28 :=
    hasDerivAt_tauCPlay_eq_derivTauC (by norm_num) (by norm_num) (by norm_num)
  have hval : derivTauC 15 (-4) 2 28 = 1 / 4 := by
    rw [derivTauC_def]
    split_ifs with h
    · norm_num
    · norm_num at h
  refine ⟨?_, hval, hderiv⟩
  rw [rawDerivTauCPlay_def, hval]
  intro heq
  have hsqrt4 : √(4 : ℝ) = 2 := by norm_num
  have h1 : (2 : ℝ) * 15 * 2 + 2 * 28 = 116 := by norm_num
  have h2 : -(-4 : ℝ) = 4 := by norm_num
  rw [h1, h2, hsqrt4] at heq
  have hmul : (1 : ℝ) / (2 * √116) * (4 * √116) = (1 / 4) * (4 * √116) :=
    congrArg (· * (4 * √116)) heq
  have hne : √(116 : ℝ) ≠ 0 := by positivity
  have hsqrtEq : √(116 : ℝ) = 2 := by
    field_simp at hmul
    linarith
  have hsq : (√(116 : ℝ)) ^ 2 = 116 := Real.sq_sqrt (by norm_num)
  rw [hsqrtEq] at hsq
  norm_num at hsq

/-- Counterexample and repair for `∂τ^B_▶ / ∂s` in Section IV-A5 (`arXiv:2405.08401v1`) on Figure 3
parameters (`v₀ = 15`, `aPrev = -4`, `κ = 100`, `t = 2`, `s = 28`). Omitting the square on
`betaBPlay` produces a negative radicand `-4640`, whereas
`derivTauBPlay 15 (-4) 100 1 2 28 = 1 / 196` is the exact derivative of `tauBPlay 15 (-4) 100 1 2`
at `s = 28`. -/
theorem erratum_derivTauBPlay_missingSquare :
    betaBPlay (-4) 100 2 - 4 * alphaBPlay (-4) 100 2 * gammaBPlay 15 (-4) 2 +
        4 * alphaBPlay (-4) 100 2 * 28 = -4640 ∧
      rawDerivTauBPlay 15 (-4) 100 1 2 28 ≠ derivTauBPlay 15 (-4) 100 1 2 28 ∧
      derivTauBPlay 15 (-4) 100 1 2 28 = 1 / 196 ∧
      HasDerivAt (tauBPlay 15 (-4) 100 1 2) (derivTauBPlay 15 (-4) 100 1 2 28) 28 := by
  have hval : derivTauBPlay 15 (-4) 100 1 2 28 = 1 / 196 := by
    rw [derivTauBPlay_def, alphaBPlay_def, betaBPlay_def, gammaBPlay_def]
    norm_num
  have hderiv : HasDerivAt (tauBPlay 15 (-4) 100 1 2) (derivTauBPlay 15 (-4) 100 1 2 28) 28 := by
    rw [derivTauBPlay_def]
    refine hasDerivAt_tauBPlay ?_ ?_
    · rw [alphaBPlay_def]
      norm_num
    · rw [alphaBPlay_def, betaBPlay_def, gammaBPlay_def]
      norm_num
  refine ⟨?_, ?_, hval, hderiv⟩
  · rw [alphaBPlay_def, betaBPlay_def, gammaBPlay_def]
    norm_num
  · rw [rawDerivTauBPlay_def, hval, alphaBPlay_def, betaBPlay_def, gammaBPlay_def]
    norm_num

/-- Counterexample and repair for the upper spatial integration limit of region `C` in Section IV
and Section V-A (`arXiv:2405.08401v1`) on Figure 3 parameters (`v₀ = 15`, `aPrev = -4`,
`aNext = -2`, `κ = 100`, `tPlan = 0.25`, `t = 2`). Evaluating `sigmaBPlay` at `tPlan = 0.25 >
tValve = 0.02` yields `497.25 / 8 > 30 = v₀ * t`, whereas the true upper boundary is
`sigmaCPlay 15 (-2) 0.25 2 = 431 / 16 < 30`. -/
theorem erratum_regionC_upperLimit :
    sigmaBPlay 15 (-4) 100 0.25 2 = 497.25 / 8 ∧
      15 * (2 : ℝ) < sigmaBPlay 15 (-4) 100 0.25 2 ∧
      sigmaCPlay 15 (-2) 0.25 2 = 431 / 16 ∧
      sigmaCPlay 15 (-2) 0.25 2 < 15 * (2 : ℝ) ∧
      sigmaBPlay 15 (-4) 100 0.25 2 ≠ sigmaCPlay 15 (-2) 0.25 2 := by
  rw [sigmaBPlay_def, sigmaCPlay_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Counterexample and repair for the first-step positional deviation bound in Section V-A
(`arXiv:2405.08401v1`) on Table I parameters (`aMax = -1`, `aMin = -9`, `dtHat = 0.1`). The
literal expression `(1 / 2) * aMax * dtHat ^ 2` evaluates to `-0.005 < 0`, whereas the true bound
`(1 / 2) * (-aMin) * dtHat ^ 2` equals `0.045` (`4.5 cm`) and uniformly bounds
`v₀ * t - familyTiming v₀ 0 100 aPrev aNext t tFail` for all `t ∈ [0, 0.1]`,
`tFail ∈ [0, 0.25]`, and `aPrev, aNext ∈ [-9, -1]`. -/
theorem erratum_firstStepBound_sign :
    (1 / 2 : ℝ) * (-1 : ℝ) * (0.1 : ℝ) ^ 2 = -0.005 ∧
      (1 / 2 : ℝ) * (-1 : ℝ) * (0.1 : ℝ) ^ 2 < 0 ∧
      (1 / 2 : ℝ) * (-(-9 : ℝ)) * (0.1 : ℝ) ^ 2 = 0.045 ∧
      (∀ t ∈ Icc (0 : ℝ) 0.1, ∀ tFail ∈ Icc (0 : ℝ) 0.25,
        ∀ aPrev ∈ Icc (-9 : ℝ) (-1), ∀ aNext ∈ Icc (-9 : ℝ) (-1),
          0 ≤ 15 * t - familyTiming 15 0 100 aPrev aNext t tFail ∧
            15 * t - familyTiming 15 0 100 aPrev aNext t tFail ≤
              (1 / 2 : ℝ) * (-(-9 : ℝ)) * (0.1 : ℝ) ^ 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro t ht tFail htFail aPrev haPrev aNext haNext
  exact familyTiming_firstStep_error_le
    (by norm_num) haPrev haNext (by norm_num) ht.1 (by linarith [ht.2]) htFail.1

/-- Counterexample and repair for the grid trajectory bounds `σ_min(t)` and `σ_max(t)` in
Section V-A (`arXiv:2405.08401v1`) on Table I + Figure 3 parameters (`v₀ = 15`, `aPrev = -4`,
`aMin = -9`, `aMax = -1`, `κ = 100`, `tPlan = 0.25`). The paper's formulas evaluate
`paperSigmaMin` at `aMax = -1` (`100.29955 m` at `t = 10`) and `paperSigmaMax` at `aMin = -9`
(`13.25 m` at `t = 10`), inverting the inequality, whereas the true global envelope over
`[tNow, tPlan] × [aMin, aMax]` is
`[stoppingTiming 15 0 (-9) t, stoppingTiming 15 0.25 (-1) t]`
(reaching stopping distances `12.5 m` and `116.25 m` for `t ≥ 15.25`). -/
theorem erratum_sigmaMinMax_bounds :
    paperSigmaMax 15 (-4) (-9) (-100) 10 = 13.25 ∧
      paperSigmaMin 15 (-4) (-1) 100 10 = 100.29955 ∧
      paperSigmaMax 15 (-4) (-9) (-100) 10 < paperSigmaMin 15 (-4) (-1) 100 10 ∧
      stoppingTiming 15 0 (-9) 16 = 12.5 ∧
      stoppingTiming 15 0.25 (-1) 16 = 116.25 ∧
      (∀ aPrev ∈ Icc (-9 : ℝ) (-1), ∀ aNext ∈ Icc (-9 : ℝ) (-1),
        ∀ tFail ∈ Icc (0 : ℝ) 0.25, ∀ t : ℝ,
          stoppingTiming 15 0 (-9) t ≤ familyTiming 15 0 100 aPrev aNext t tFail ∧
            familyTiming 15 0 100 aPrev aNext t tFail ≤ stoppingTiming 15 0.25 (-1) t) := by
  have htStopMax : stoppingTime 15 (((-9 : ℝ) - (-4)) / (-100)) (-9) ≤ 10 := by
    rw [stoppingTime_def]
    norm_num
  have hmax : paperSigmaMax 15 (-4) (-9) (-100) 10 = 13.25 := by
    rw [paperSigmaMax_def,
      stoppingTiming_of_stoppingTime_le (by norm_num) (by norm_num) htStopMax, stoppingDist_def]
    norm_num
  have ht1Min : (((-1 : ℝ) - (-4)) / 100) ≤ 10 := by norm_num
  have ht2Min : (10 : ℝ) ≤ stoppingTime 15 (((-1 : ℝ) - (-4)) / 100) (-1) := by
    rw [stoppingTime_def]
    norm_num
  have hmin : paperSigmaMin 15 (-4) (-1) 100 10 = 100.29955 := by
    rw [paperSigmaMin_def, stoppingTiming_of_between ht1Min ht2Min]
    norm_num
  have htStopLow : stoppingTime 15 0 (-9) ≤ 16 := by
    rw [stoppingTime_def]
    norm_num
  have hlow : stoppingTiming 15 0 (-9) 16 = 12.5 := by
    rw [stoppingTiming_of_stoppingTime_le (by norm_num) (by norm_num) htStopLow, stoppingDist_def]
    norm_num
  have htStopHigh : stoppingTime 15 0.25 (-1) ≤ 16 := by
    rw [stoppingTime_def]
    norm_num
  have hhigh : stoppingTiming 15 0.25 (-1) 16 = 116.25 := by
    rw [stoppingTiming_of_stoppingTime_le (by norm_num) (by norm_num) htStopHigh, stoppingDist_def]
    norm_num
  refine ⟨hmax, hmin, by linarith, hlow, hhigh, ?_⟩
  intro aPrev haPrev aNext haNext tFail htFail t
  exact familyTiming_mem_globalEnvelope (by norm_num) haPrev haNext (by norm_num) htFail

/-! ### Non-Degenerate Intended-Domain Physical Witnesses -/

/-- Non-degenerate intended-domain witness on the Figure 3 transition scenario (`v₀ = 15 m/s`,
`aPrev = -4 m/s²`, `aNext = -2 m/s²`, `κ = 100 m/s³`, `tNow = 0 s`, `tPlan = 0.25 s`,
`tHzn = 10 s`) with the smooth strictly positive risk field `W(t, s) = 1 + (s - 50) ^ 2 / 100`.
Verifies joint satisfiability of:
1. Smoothness and strict positivity of `W`;
2. Valve transition time `0.02 s` and five-region Fubini decomposition
   `expectedPenalty_eq_penaltyA_add_penaltyB_add_penaltyC`;
3. `A`-invariance over the Table I deceleration interval `[-9, -1]`
   (`isOptimalDeceleration_iff_isMinOn_penaltyB_add_penaltyC`);
4. Short-horizon remainder identity (`penaltyB_add_penaltyC_sub_short` with `dtHat = 0.1 s`);
5. Pushforward substitution `integral_stoppingTiming_C_eq` across `C_▶`, the `C_■`/`C_▶` split,
   and `C_■`, plus `ε → 0⁺` convergence (`tendsto_eps_integral_C`, `tendsto_eps_integral_BStop`);
6. Cubic truncation error bound `100 / 2 * 0.08 ^ 3 = 0.0256 < 0.026` and uniform error
   `|sigmaBPlay - approxSigmaBPlay| ≤ 100 * 0.02 ^ 3 / 2` on `[0, 0.02]`. -/
theorem witness_figure2_transition :
    let W := benchmarkRiskField
    (∀ t s : ℝ, 0 < W t s) ∧
      Continuous (Function.uncurry W) ∧
      valveTransitionTime 0 100 (-4) (-2) = 0.02 ∧
      expectedPenalty W 0 0.25 10 15 100 (-4) (-2) =
        penaltyA W 0 0.25 15 +
          penaltyB W 0 10 100 15 (-4) (-2) +
          penaltyC W 0 0.25 10 100 15 (-4) (-2) ∧
      (∀ aStar : ℝ,
        IsOptimalDeceleration W 0 0.25 10 15 100 (-4) (Icc (-9) (-1)) aStar ↔
          aStar ∈ Icc (-9 : ℝ) (-1) ∧
            IsMinOn (fun aNext =>
              penaltyB W 0 10 100 15 (-4) aNext +
                penaltyC W 0 0.25 10 100 15 (-4) aNext) (Icc (-9) (-1)) aStar) ∧
      penaltyB W 0 10 100 15 (-4) (-2) +
          penaltyC W 0 0.25 10 100 15 (-4) (-2) -
          (penaltyBShort W 0 0.1 10 100 15 (-4) (-2) +
            penaltyCShort W 0 0.1 0.25 10 100 15 (-4) (-2)) =
        ∫ t in (0 : ℝ)..(0 + 0.1),
          ∫ tFail in (0 : ℝ)..t, W t (familyTiming 15 0 100 (-4) (-2) t tFail) ∧
      (∀ t ∈ Icc (0.02 : ℝ) 10,
        ∫ tFail in (0.02 : ℝ)..(min t 0.25), W t (stoppingTiming 15 tFail (-2) t) =
          ∫ s in (stoppingTiming 15 0.02 (-2) t)..(stoppingTiming 15 (min t 0.25) (-2) t),
            W t s * derivTauC 15 (-2) t s) ∧
      (∫ tFail in (0 : ℝ)..0.02, W 2 (approxSigmaBPlay 15 (-4) 100 tFail 2) =
        ∫ s in (approxSigmaBPlay 15 (-4) 100 0 2)..(approxSigmaBPlay 15 (-4) 100 0.02 2),
          W 2 s * derivTauBPlay 15 (-4) 100 1 2 s) ∧
      (∫ tFail in (0 : ℝ)..0.02, W 8 (sigmaBStop 15 (-4) 100 tFail) =
        ∫ s in (sigmaBStop 15 (-4) 100 0)..(sigmaBStop 15 (-4) 100 0.02),
          W 8 s * derivTauBStop 15 (-4) 100 (-1) s) ∧
      Tendsto (epsIntegralC W 15 (-2) 0.02 0.25 10) (𝓝[>] 0)
        (𝓝 (expectedPenaltyC W 15 (-2) 0.02 0.25 10)) ∧
      Tendsto (epsIntegralBStop W 15 (-4) 100 (-1) 0.02 7.5 10) (𝓝[>] 0)
        (𝓝 (expectedPenaltyBStop W 15 (-4) 100 0.02 7.5 10)) ∧
      ((100 : ℝ) / 2 * (0.08 : ℝ) ^ 3 = 0.0256 ∧ (0.0256 : ℝ) < 0.026) ∧
      (∀ tFail ∈ Icc (0 : ℝ) 0.02, ∀ t : ℝ,
        |sigmaBPlay 15 (-4) 100 tFail t - approxSigmaBPlay 15 (-4) 100 tFail t| ≤
          (100 : ℝ) * (0.02 : ℝ) ^ 3 / 2) := by
  intro W
  obtain ⟨hWpos, hWcont⟩ := benchmarkRiskField_pos_and_continuous
  have htValve : valveTransitionTime 0 100 (-4) (-2) = 0.02 := by
    rw [valveTransitionTime_def]
    norm_num
  have htValveLe : valveTransitionTime 0 100 (-4) (-2) ≤ 0.25 := by linarith
  have htValveShort : valveTransitionTime 0 100 (-4) (-2) ≤ 0 + 0.1 := by linarith
  have htValveS : ∀ aNext ∈ Icc (-9 : ℝ) (-1),
      valveTransitionTime 0 100 (-4) aNext ≤ 0.25 := by
    intro aNext ha
    rw [valveTransitionTime_def]
    have habs : |aNext - (-4)| ≤ 5 := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
    linarith
  refine ⟨hWpos, hWcont, htValve, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · exact expectedPenalty_eq_penaltyA_add_penaltyB_add_penaltyC W le_rfl htValveLe
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hWcont.continuousOn
  · intro aStar
    exact isOptimalDeceleration_iff_isMinOn_penaltyB_add_penaltyC W Subset.rfl (by norm_num)
      le_rfl htValveS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hWcont.continuousOn
  · exact penaltyB_add_penaltyC_sub_short W le_rfl htValveShort (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hWcont.continuousOn
  · intro t ht
    have hWt : Continuous (W t) := by
      have heq : W t = fun s : ℝ => (1 : ℝ) + (s - 50) ^ 2 / 100 := by
        ext s
        exact benchmarkRiskField_def t s
      rw [heq]
      fun_prop
    exact integral_stoppingTiming_C_eq W (by norm_num) (by norm_num)
      (le_min ht.1 (by norm_num)) (min_le_left _ _) hWt
  · simp_rw [derivTauBPlay_def]
    refine integral_approxSigmaBPlay_eq W (by norm_num) (by norm_num) fun tFail ht => ?_
    rw [alphaBPlay_def, betaBPlay_def]
    linarith [ht.1, ht.2]
  · simp_rw [derivTauBStop_def]
    refine integral_sigmaBStop_eq W (by norm_num) (by norm_num) (by norm_num)
      (fun tFail ht => by linarith [ht.1, ht.2]) fun tFail ht => ?_
    have hpos : 0 < 2 * (-4 + 100 * tFail) ^ 2 + 100 * (15 : ℝ) := by positivity
    linarith
  · exact tendsto_eps_integral_C W (by norm_num) (by norm_num) (by norm_num) (by norm_num) hWcont
  · refine tendsto_eps_integral_BStop W (by norm_num) (by norm_num) (by norm_num)
      (fun tFail ht => by linarith [ht.1, ht.2]) (fun tFail ht => ?_) hWcont
    have hpos : 0 < 2 * (-4 + 100 * tFail) ^ 2 + 100 * (15 : ℝ) := by positivity
    linarith
  · intro tFail htFail t
    have hbound := abs_sigmaBPlay_sub_approxSigmaBPlay_le
      (v₀ := 15) (aPrev := -4) (κ := 100) (t := t) htFail.1 htFail.2
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 100)] at hbound

/-- Non-degenerate intended-domain witness on the Figure 7(a) constant-valve scenario
(`v₀ = 30 m/s`, `aPrev = -5.5 m/s²`, `aNext = -5.5 m/s²`, `κ = 100 m/s³`, `tNow = 0 s`,
`tPlan = 0.25 s`, `tHzn = 10 s`) with `W(t, s) = 1 + (s - 50) ^ 2 / 100`: verifies
`valveTransitionTime = 0`, `penaltyB = 0`, collapse of `expectedPenalty` to
`penaltyA + penaltyC`, and `ε → 0⁺` convergence on region `C`. -/
theorem witness_figure5a_constantValve :
    let W := benchmarkRiskField
    valveTransitionTime 0 100 (-5.5) (-5.5) = 0 ∧
      penaltyB W 0 10 100 30 (-5.5) (-5.5) = 0 ∧
      expectedPenalty W 0 0.25 10 30 100 (-5.5) (-5.5) =
        penaltyA W 0 0.25 30 + penaltyC W 0 0.25 10 100 30 (-5.5) (-5.5) ∧
      Tendsto (epsIntegralC W 30 (-5.5) 0 0.25 10) (𝓝[>] 0)
        (𝓝 (expectedPenaltyC W 30 (-5.5) 0 0.25 10)) ∧
      stoppingDist 30 0 (-5.5) = 900 / 11 ∧
      stoppingDist 30 0.25 (-5.5) = 1965 / 22 := by
  intro W
  obtain ⟨_, hWcont⟩ := benchmarkRiskField_pos_and_continuous
  have htValve : valveTransitionTime 0 100 (-5.5) (-5.5) = 0 := by
    rw [valveTransitionTime_def]
    norm_num
  have hpenB : penaltyB W 0 10 100 30 (-5.5) (-5.5) = 0 :=
    penaltyB_eq_zero_of_eq W rfl
  have hdecomp := expectedPenalty_eq_penaltyA_add_penaltyB_add_penaltyC W
    (tNow := 0) (tPlan := 0.25) (tHzn := 10) (v₀ := 30) (κ := 100)
    (aPrev := -5.5) (aNext := -5.5) le_rfl
    (by linarith : valveTransitionTime 0 100 (-5.5) (-5.5) ≤ 0.25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hWcont.continuousOn
  rw [hpenB, add_zero] at hdecomp
  refine ⟨htValve, hpenB, hdecomp, ?_, ?_, ?_⟩
  · exact tendsto_eps_integral_C W (v₀ := 30) (aNext := -5.5) (tValve := 0)
      (tPlan := 0.25) (tHzn := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hWcont
  · rw [stoppingDist_def]
    norm_num
  · rw [stoppingDist_def]
    norm_num

/-- Non-degenerate intended-domain witness on the Figure 7(b)--(c) stronger-braking scenario
(`v₀ = 15 m/s`, `aPrev = -2.2 m/s²`, `aNext = -3.0 m/s²`, `κ = 100 m/s³`, `tNow = 0 s`,
`tPlan = 0.25 s`, `tHzn = 10 s`) with `W(t, s) = 1 + (s - 50) ^ 2 / 100`: verifies
`valveTransitionTime = 0.008` (`3.2%` of `0.25`), shorter stopping distance
`stoppingDist 15 0.008 (-3.0) < stoppingDist 15 0 (-2.2)` (and even at `tFail = 0.25`), the
five-region decomposition, `ε → 0⁺` convergence on both `C` and `B_■`, and double attainment of
`s = 40 m` in `B_■` and `C_■`. -/
theorem witness_figure5b_strongerBraking :
    let W := benchmarkRiskField
    valveTransitionTime 0 100 (-2.2) (-3.0) = 0.008 ∧
      valveTransitionTime 0 100 (-2.2) (-3.0) / 0.25 = 0.032 ∧
      stoppingDist 15 0.008 (-3.0) < stoppingDist 15 0 (-2.2) ∧
      stoppingDist 15 0.25 (-3.0) < stoppingDist 15 0 (-2.2) ∧
      expectedPenalty W 0 0.25 10 15 100 (-2.2) (-3.0) =
        penaltyA W 0 0.25 15 +
          penaltyB W 0 10 100 15 (-2.2) (-3.0) +
          penaltyC W 0 0.25 10 100 15 (-2.2) (-3.0) ∧
      Tendsto (epsIntegralC W 15 (-3.0) 0.008 0.25 10) (𝓝[>] 0)
        (𝓝 (expectedPenaltyC W 15 (-3.0) 0.008 0.25 10)) ∧
      Tendsto (epsIntegralBStop W 15 (-2.2) (-100) 1 0.008 7.5 10) (𝓝[>] 0)
        (𝓝 (expectedPenaltyBStop W 15 (-2.2) (-100) 0.008 7.5 10)) ∧
      (tauBStop 15 (-2.2) (-100) 1 40 ∈ Ioo (0 : ℝ) 0.008 ∧
        sigmaBStop 15 (-2.2) (-100) (tauBStop 15 (-2.2) (-100) 1 40) = 40 ∧
        tauCStop 15 (-3.0) 40 ∈ Ioo (0.008 : ℝ) 0.25 ∧
        sigmaCStop 15 (-3.0) (tauCStop 15 (-3.0) 40) = 40) := by
  intro W
  obtain ⟨_, hWcont⟩ := benchmarkRiskField_pos_and_continuous
  have htValve : valveTransitionTime 0 100 (-2.2) (-3.0) = 0.008 := by
    rw [valveTransitionTime_def]
    norm_num
  refine ⟨htValve, by rw [htValve]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stoppingDist_def, stoppingDist_def]
    norm_num
  · rw [stoppingDist_def, stoppingDist_def]
    norm_num
  · exact expectedPenalty_eq_penaltyA_add_penaltyB_add_penaltyC W le_rfl
      (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hWcont.continuousOn
  · exact tendsto_eps_integral_C W (by norm_num) (by norm_num) (by norm_num) (by norm_num) hWcont
  · refine tendsto_eps_integral_BStop W (by norm_num) (by norm_num) (by norm_num)
      (fun tFail ht => by linarith [ht.1, ht.2]) (fun tFail ht => ?_) hWcont
    have hsq : (-2.2 + -100 * tFail) ^ 2 ≤ (-3.0 : ℝ) ^ 2 := by
      have h1 : (-3.0 : ℝ) ≤ -2.2 + -100 * tFail := by linarith [ht.2]
      have h2 : -2.2 + -100 * tFail ≤ 0 := by linarith [ht.1]
      nlinarith
    linarith
  · have hD : betaBStop 15 (-2.2) (-100) 40 ^ 2 -
        4 * alphaBStop 15 (-100) * gammaBStop 15 (-2.2) 40 = 62360356 := by
      rw [alphaBStop_def, betaBStop_def, gammaBStop_def]
      norm_num
    have hBeta : betaBStop 15 (-2.2) (-100) 40 = 7934 := by
      rw [betaBStop_def]
      norm_num
    have hAlpha : 2 * alphaBStop 15 (-100) = -6000 := by
      rw [alphaBStop_def]
      norm_num
    have hSqrtLt : √(62360356 : ℝ) < 7934 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hLtSqrt : (7886 : ℝ) < √(62360356 : ℝ) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hTauB : tauBStop 15 (-2.2) (-100) 1 40 ∈ Ioo (0 : ℝ) 0.008 := by
      rw [tauBStop_def, hD, hBeta, hAlpha]
      constructor <;> linarith
    have hTauC : tauCStop 15 (-3.0) 40 ∈ Ioo (0.008 : ℝ) 0.25 := by
      rw [tauCStop_def]
      constructor <;> norm_num
    refine ⟨hTauB, sigmaBStop_tauBStop (by norm_num) (by norm_num) (by norm_num) (by linarith),
      hTauC, sigmaCStop_tauCStop (by norm_num)⟩

/-- Non-degenerate intended-domain witness verifying the Table I discrete grid and precomputation
hypotheses (`dtHat = 0.1 s`, `tNow = 0 s`, `tPlan = 0.25 s`, `tHzn = 10 s`, `κ = 100 m/s³`,
`aMin = -9 m/s²`, `aMax = -1 m/s²`, `v₀ = 15 m/s`, `aPrev = -4 m/s²`) on
`W(t, s) = 1 + (s - 50) ^ 2 / 100`: uniform short-horizon condition `tValve ≤ 0.08 ≤ 0.1`,
uniform `penaltyB_add_penaltyC_sub_short` decomposition for all `aNext ∈ [-9, -1]`, discrete grid
enclosure inside `[0, 116.25]` for all `tHat = m * 0.1`, and `aNext`-independent precomputation
scaling on `C_▶`. -/
theorem witness_tableI_discreteGrid :
    let W := benchmarkRiskField
    (∀ a₁ ∈ Icc (-9 : ℝ) (-1), ∀ a₂ ∈ Icc (-9 : ℝ) (-1),
      valveTransitionTime 0 100 a₁ a₂ ≤ 0.08 ∧ 0.08 ≤ (0 : ℝ) + 0.1) ∧
      (∀ aNext ∈ Icc (-9 : ℝ) (-1),
        penaltyB W 0 10 100 15 (-4) aNext +
            penaltyC W 0 0.25 10 100 15 (-4) aNext -
            (penaltyBShort W 0 0.1 10 100 15 (-4) aNext +
              penaltyCShort W 0 0.1 0.25 10 100 15 (-4) aNext) =
          ∫ t in (0 : ℝ)..(0 + 0.1),
            ∫ tFail in (0 : ℝ)..t, W t (familyTiming 15 0 100 (-4) aNext t tFail)) ∧
      (∀ m : ℕ, (m : ℝ) * 0.1 ≤ 10 →
        ∀ aNext ∈ Icc (-9 : ℝ) (-1), ∀ tFail ∈ Icc (0 : ℝ) 0.25,
          familyTiming 15 0 100 (-4) aNext ((m : ℝ) * 0.1) tFail ∈ Icc (0 : ℝ) 116.25) ∧
      (∀ aNext ∈ Icc (-9 : ℝ) (-1), ∀ t ∈ Icc (0.25 : ℝ) 10,
        (∫ tFail in (0.08 : ℝ)..0.25, W t (sigmaCPlay 15 aNext tFail t)) =
          (√(-aNext))⁻¹ *
            ∫ s in (sigmaCPlay 15 aNext 0.08 t)..(sigmaCPlay 15 aNext 0.25 t),
              W t s / √(2 * 15 * t - 2 * s)) := by
  intro W
  obtain ⟨_, hWcont⟩ := benchmarkRiskField_pos_and_continuous
  have hValveAll : ∀ a₁ ∈ Icc (-9 : ℝ) (-1), ∀ a₂ ∈ Icc (-9 : ℝ) (-1),
      valveTransitionTime 0 100 a₁ a₂ ≤ 0.08 ∧ 0.08 ≤ (0 : ℝ) + 0.1 := by
    intro a₁ ha₁ a₂ ha₂
    rw [valveTransitionTime_def]
    have habs : |a₂ - a₁| ≤ 8 := abs_le.mpr ⟨by linarith [ha₁.2, ha₂.1],
      by linarith [ha₁.1, ha₂.2]⟩
    exact ⟨by linarith, by norm_num⟩
  refine ⟨hValveAll, ?_, ?_, ?_⟩
  · intro aNext haNext
    have htValve : valveTransitionTime 0 100 (-4) aNext ≤ 0 + 0.1 :=
      le_trans (hValveAll (-4) ⟨by norm_num, by norm_num⟩ aNext haNext).1
        (hValveAll (-4) ⟨by norm_num, by norm_num⟩ aNext haNext).2
    have haNeg : aNext < 0 := lt_of_le_of_lt haNext.2 (by norm_num)
    exact penaltyB_add_penaltyC_sub_short W le_rfl htValve (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) haNeg hWcont.continuousOn
  · intro m hm aNext haNext tFail htFail
    have ht0 : (0 : ℝ) ≤ (m : ℝ) * 0.1 := by positivity
    have hbox := familyTiming_mem_spaceTimeBox
      (v₀ := 15) (tNow := 0) (tPlan := 0.25) (tHzn := 10) (κ := 100)
      (aPrev := -4) (aNext := aNext) (t := (m : ℝ) * 0.1) (tFail := tFail)
      ⟨ht0, hm⟩ htFail (by norm_num) (by norm_num) (lt_of_le_of_lt haNext.2 (by norm_num))
    have hmin : min (0 : ℝ) (15 * 0) = 0 := by norm_num
    have hmax : stoppingDist 15 0.25 (max (-4) aNext) ≤ 116.25 := by
      have haLe : max (-4) aNext ≤ -1 := max_le (by norm_num) haNext.2
      have hdist : stoppingDist 15 0.25 (max (-4) aNext) ≤ stoppingDist 15 0.25 (-1) := by
        rcases eq_or_lt_of_le haLe with heq | hlt
        · rw [heq]
        · exact (stoppingDist_strictMonoOn_accel (by norm_num)
            (mem_Iio.mpr (max_lt (by norm_num) (lt_of_le_of_lt haNext.2 (by norm_num))))
            (mem_Iio.mpr (by norm_num)) hlt).le
      have hval : stoppingDist 15 0.25 (-1) = 116.25 := by
        rw [stoppingDist_def]
        norm_num
      linarith
    rw [hmin] at hbox
    exact ⟨hbox.1, le_trans hbox.2 hmax⟩
  · intro aNext haNext t ht
    exact integral_sigmaCPlay_eq W (lt_of_le_of_lt haNext.2 (by norm_num))
      (by norm_num) (le_trans (by norm_num) ht.1)

/-- Counterexample and repair for the discrete `B`-antiderivative `I^B(t̂, ŝ)` in Section V-B
(`arXiv:2405.08401v1`) on Figure 3 / Table I parameters (`v₀ = 15`, `aPrev = -4`, `κ = 100`,
`t = 2`, `sNow = stoppingTiming 15 0 (-4) 2 = 22`) using `benchmarkRiskField`, `derivTauB`, and
`activeSpaceGrid (spaceGrid 1 35) 0 30`: the literal formula `rawAntiderivB` subtracts only the
single grid weight at `sNow = 22` instead of the cumulative prefix sum up to `22`, so it is
strictly positive at `sHat = sNow = 22`, whereas `antiderivB` vanishes identically at `sNow`. -/
theorem erratum_antiderivB_pointSubtraction :
    let W := benchmarkRiskField
    let dTauB := derivTauB 15 (-4) 100
    let S_t := activeSpaceGrid (spaceGrid 1 35) 0 30
    stoppingTiming 15 0 (-4) 2 = 22 ∧
      0 < rawAntiderivB S_t W dTauB 2 22 22 ∧
      rawAntiderivB S_t W dTauB 2 22 22 ≠ 0 ∧
      antiderivB S_t W dTauB 2 22 22 = 0 := by
  intro W dTauB S_t
  obtain ⟨hWpos, _⟩ := benchmarkRiskField_pos_and_continuous
  have hsNow : stoppingTiming 15 0 (-4) 2 = 22 := by
    have htStop : (2 : ℝ) ≤ stoppingTime 15 0 (-4) := by rw [stoppingTime_def]; norm_num
    rw [stoppingTiming_of_between (by norm_num) htStop]; norm_num
  have hmem20 : (20 : ℝ) ∈ S_t.filter (fun s => s ≤ 22) := by
    dsimp only [S_t]
    rw [Finset.mem_filter, activeSpaceGrid_def, Finset.mem_filter, spaceGrid_def, Finset.mem_image]
    refine ⟨⟨⟨20, Finset.mem_range.mpr (by norm_num), by norm_num⟩, by norm_num, by norm_num⟩,
      by norm_num⟩
  have hmem22 : (22 : ℝ) ∈ S_t.filter (fun s => s ≤ 22) := by
    dsimp only [S_t]
    rw [Finset.mem_filter, activeSpaceGrid_def, Finset.mem_filter, spaceGrid_def, Finset.mem_image]
    refine ⟨⟨⟨22, Finset.mem_range.mpr (by norm_num), by norm_num⟩, by norm_num, by norm_num⟩,
      by norm_num⟩
  have h20ne22 : (20 : ℝ) ∉ ({22} : Finset ℝ) := by simp
  have hsub : ({22} : Finset ℝ) ⊆ S_t.filter (fun s => s ≤ 22) :=
    Finset.singleton_subset_iff.mpr hmem22
  have hd20 : 0 < dTauB 2 20 := by
    dsimp only [dTauB]
    have hstop2 : stopDistThresholdB 15 (-4) 100 2 < 20 := by
      obtain ⟨hτA, hτEq⟩ := tauStopCurveB_spec (v₀ := 15) (aPrev := -4) (κSigned := 100)
        (t := 2) (by norm_num) (by norm_num)
      set τ := tauStopCurveB 15 (-4) 100 2
      have hτlt0 : τ < 0 := by
        rw [stoppingTime_def] at hτEq
        have hdiv : 15 / (-4 + 100 * τ) = τ - 2 := by linarith
        have hprod : 15 = (τ - 2) * (-4 + 100 * τ) := (div_eq_iff hτA.ne).mp hdiv
        nlinarith
      rw [stopDistThresholdB_def, sigmaBStop_def]
      rw [stoppingTime_def] at hτEq
      have hdiv : 15 / (-4 + 100 * τ) = τ - 2 := by linarith
      have hval : 15 ^ 2 / (2 * -4 + 2 * 100 * τ) = (15 / 2) * (15 / (-4 + 100 * τ)) := by
        have hden2 : 2 * (-4 : ℝ) + 2 * 100 * τ = 2 * (-4 + 100 * τ) := by ring
        rw [hden2]
        field_simp [hτA.ne]
      linarith
    rw [derivTauB_eq_play (Or.inr hstop2), Real.sign_of_pos (by norm_num), derivTauBPlay_def]
    refine div_pos one_pos (Real.sqrt_pos.mpr ?_)
    rw [alphaBPlay_def, betaBPlay_def, gammaBPlay_def]; norm_num
  have hw20 : 0 < weightB W dTauB 2 20 := by
    rw [weightB_def]; exact mul_pos (hWpos 2 20) hd20
  have hwNonneg : ∀ s ∈ (S_t.filter (fun s => s ≤ 22)) \ {22}, 0 ≤ weightB W dTauB 2 s :=
    fun s _ => by
      rw [weightB_def]
      exact mul_nonneg (hWpos 2 s).le (derivTauB_nonneg (by norm_num) (by norm_num))
  have hrawPos : 0 < rawAntiderivB S_t W dTauB 2 22 22 := by
    rw [rawAntiderivB_def, prefixSum_def, ← Finset.sum_sdiff hsub, Finset.sum_singleton]
    have hmemSdiff : (20 : ℝ) ∈ (S_t.filter (fun s => s ≤ 22)) \ {22} :=
      Finset.mem_sdiff.mpr ⟨hmem20, h20ne22⟩
    have hge := Finset.single_le_sum hwNonneg hmemSdiff
    linarith
  exact ⟨hsNow, hrawPos, hrawPos.ne', by rw [antiderivB_def, sub_self]⟩

/-- Non-degenerate intended-domain witness verifying joint satisfiability of:
1. Multiparameter `(ε₃, ε₄, ε₆) → 0⁺` convergence `tendsto_epsIntegralCMulti_eq_penaltyC` on
   region `C` (`v₀ = 15`, `aPrev = -4`, `aNext = -2`, `κ = 100`, `tPlan = 0.25`, `tHzn = 10`);
2. Sound three-phase multiparameter `(ε₁, ε₂, ε₅) → 0⁺` convergence
   `tendsto_epsIntegralBThreeZone_eq_quadApprox` to `expectedPenaltyBQuadApprox` across the full
   Table I horizon `tHzn = 10` on Figure 3 (`v₀ = 15`, `aPrev = -4`, `aNext = -2`, `κ = 100`,
   `tValve = 0.02`, pure play `[0, 3.74]`, mixed stopping band `[3.74, 7.53]`, pure stop
   `[7.53, 10]`), plus two-piece `tendsto_epsIntegralBMulti` / `tendsto_eps_integral_B`;
3. Exact Lipschitz cubic-truncation error bound `abs_penaltyB_sub_expectedPenaltyBQuadApprox_le`
   between `penaltyB` and `expectedPenaltyBQuadApprox` across the full Table I horizon `tHzn = 10`;
4. Exact discrete-sum equivalence `evalCandidateTotal_eq_sum` wired to the canonical piecewise
   derivative `derivTauB 15 (-4) 100` (proved nonnegative via `derivTauB_nonneg`) on the
   discretized grids (`timeGrid 0 0.1 5`, `activeSpaceGrid (spaceGrid 0.5 40) 0 (15 * t)`) for
   the Figure 3 transition parameters (`v₀ = 15`, `aPrev = -4`, `aNext = -2`, `κ = 100`). -/
theorem witness_nonsingular_B_and_evalCandidateTotal :
    let W := benchmarkRiskField
    let W_lip : ℝ → ℝ → ℝ := fun _ s => 2 + max (-1) (min 1 (s / 100))
    let T_hat := timeGrid 0 0.1 5
    let S_of_t : ℝ → Finset ℝ := fun t => activeSpaceGrid (spaceGrid 0.5 40) 0 (15 * t)
    let dTauB : ℝ → ℝ → ℝ := derivTauB 15 (-4) 100
    Tendsto (fun p : ℝ × ℝ × ℝ =>
        epsIntegralCMulti W 15 (-2) (valveTransitionTime 0 100 (-4) (-2)) 0.25 10
          p.1 p.2.1 p.2.2)
        epsFilter3 (𝓝 (penaltyC W 0 0.25 10 100 15 (-4) (-2))) ∧
      Tendsto (fun p : ℝ × ℝ × ℝ =>
        epsIntegralBPlaySplitMulti W 15 (-4) 100 1 (-1) 0.02 3.74
            (fun t => (50 * t ^ 2 + 4 * t) / (4 + 200 * t)) p.1 p.2.1 p.2.2 +
          epsIntegralBBandMulti W 15 (-4) 100 1 (-1) 0.02 3.74 7.53 p.2.2 +
          epsIntegralBStopMulti W 15 (-4) 100 (-1) 0.02 7.53 10 p.2.2)
        epsFilter3 (𝓝 (expectedPenaltyBQuadApprox W 15 (-4) 100 0.02 10)) ∧
      Tendsto (fun p : ℝ × ℝ × ℝ =>
        epsIntegralBPlayMulti W 15 (-9) (-1) 1 0.08 1.8 p.1 p.2.1 p.2.2 +
          epsIntegralBStopMulti W 15 (-9) (-1) (-1) 0.08 1.8 10 p.2.2)
        epsFilter3
        (𝓝 (expectedPenaltyBPlay W 15 (-9) (-1) 0.08 1.8 +
          expectedPenaltyBStop W 15 (-9) (-1) 0.08 1.8 10)) ∧
      Tendsto (fun ε : ℝ => epsIntegralBPlay W 15 (-9) (-1) 1 0.08 1.8 ε +
          epsIntegralBStop W 15 (-9) (-1) (-1) 0.08 1.8 10 ε) (𝓝[>] 0)
        (𝓝 (expectedPenaltyBPlay W 15 (-9) (-1) 0.08 1.8 +
          expectedPenaltyBStop W 15 (-9) (-1) 0.08 1.8 10)) ∧
      (|penaltyB W_lip 0 10 |(100 : ℝ)| 15 (-4) (-2) -
          expectedPenaltyBQuadApprox W_lip 15 (-4) 100 0.02 10| ≤
        (1 / 100 : ℝ) * (|(100 : ℝ)| * (0.02 : ℝ) ^ 3 / 2) *
          (0.02 * (10 - 0.02 / 2))) ∧
      evalCandidateTotal T_hat S_of_t W dTauB 0 0.25 100 15 (-4) (-2) =
        ∑ t ∈ T_hat,
          ((∑ s ∈ (S_of_t t).filter (fun s =>
              min (familyTiming 15 0 100 (-4) (-2) t 0)
                (familyTiming 15 0 100 (-4) (-2) t
                  (valveTransitionTime 0 100 (-4) (-2))) < s ∧
              s ≤ max (familyTiming 15 0 100 (-4) (-2) t 0)
                (familyTiming 15 0 100 (-4) (-2) t
                  (valveTransitionTime 0 100 (-4) (-2)))),
            weightB W dTauB t s) +
          (∑ s ∈ (S_of_t t).filter (fun s =>
              familyTiming 15 0 100 (-4) (-2) t
                (valveTransitionTime 0 100 (-4) (-2)) < s ∧
              s ≤ familyTiming 15 0 100 (-4) (-2) t 0.25),
            W t s * derivTauC 15 (-2) t s)) := by
  intro W W_lip T_hat S_of_t dTauB
  obtain ⟨hWpos, hWcont⟩ := benchmarkRiskField_pos_and_continuous
  have hderivPlay : ∀ t ∈ Icc (0 : ℝ) 1.8, ∀ tFail ∈ Ioo (0 : ℝ) (min t 0.08),
      0 < (1 : ℝ) * (2 * alphaBPlay (-9) (-1) t * tFail + betaBPlay (-9) (-1) t) := by
    intro t ht tFail htFail
    rw [alphaBPlay_def, betaBPlay_def]
    have htLt : tFail < t := lt_of_lt_of_le htFail.2 (min_le_left _ _)
    have hneg : (-9 : ℝ) + 2 * t < 0 := by linarith [ht.2]
    have hlin : (-9 + 2 * t) * t < (-9 + 2 * t) * tFail :=
      mul_lt_mul_of_neg_left htLt hneg
    have htPos : 0 < t := lt_trans htFail.1 htLt
    have hsq : 0 < (3 / 2 : ℝ) * t ^ 2 := by positivity
    nlinarith
  have hA : ∀ tFail ∈ Icc (0 : ℝ) 0.08, (-9 : ℝ) + (-1) * tFail < 0 :=
    fun _ htFail => by linarith [htFail.1]
  have hderivStop : ∀ tFail ∈ Ioo (0 : ℝ) 0.08,
      (-1 : ℝ) * (2 * (-9 + (-1) * tFail) ^ 2 + (-1) * 15) < 0 := by
    intro tFail htFail
    have hle : (-9 : ℝ) + (-1) * tFail ≤ -9 := by linarith [htFail.1]
    have hsq : (81 : ℝ) ≤ (-9 + (-1) * tFail) ^ 2 := by nlinarith
    linarith
  have hWlip_cont : Continuous (Function.uncurry W_lip) := by
    have heq : Function.uncurry W_lip =
        fun p : ℝ × ℝ => (2 : ℝ) + max (-1) (min 1 (p.2 / 100)) := rfl
    rw [heq]; fun_prop
  have hWlip_lip : ∀ t s₁ s₂ : ℝ, |W_lip t s₁ - W_lip t s₂| ≤ (1 / 100 : ℝ) * |s₁ - s₂| := by
    intro _ s₁ s₂
    dsimp only [W_lip]
    rw [show (2 + max (-1) (min 1 (s₁ / 100))) - (2 + max (-1) (min 1 (s₂ / 100))) =
        max (-1) (min 1 (s₁ / 100)) - max (-1) (min 1 (s₂ / 100)) by ring]
    set u₁ := s₁ / 100
    set u₂ := s₂ / 100
    have hclamp : |max (-1) (min 1 u₁) - max (-1) (min 1 u₂)| ≤ |u₁ - u₂| := by
      have hmin : |min 1 u₁ - min 1 u₂| ≤ |u₁ - u₂| := by
        rcases le_total 1 u₁ with h1 | h1 <;> rcases le_total 1 u₂ with h2 | h2
        · rw [min_eq_left h1, min_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
        · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]; linarith
        · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]; linarith
        · rw [min_eq_right h1, min_eq_right h2]
      rcases le_total (-1) (min 1 u₁) with h1 | h1 <;> rcases le_total (-1) (min 1 u₂) with h2 | h2
      · rw [max_eq_right h1, max_eq_right h2]; exact hmin
      · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (by linarith)]
        linarith [le_abs_self (min 1 u₁ - min 1 u₂)]
      · rw [max_eq_left h1, max_eq_right h2, abs_of_nonpos (by linarith)]
        linarith [neg_abs_le (min 1 u₁ - min 1 u₂)]
      · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
    have hdiv : |u₁ - u₂| = (1 / 100 : ℝ) * |s₁ - s₂| := by
      dsimp only [u₁, u₂]
      rw [show s₁ / 100 - s₂ / 100 = (1 / 100 : ℝ) * (s₁ - s₂) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
    linarith
  have hStopMono : ∀ {x y : ℝ}, -4 + 100 * x < 0 → -4 + 100 * y < 0 → x < y →
      stoppingTime 15 x (-4 + 100 * x) < stoppingTime 15 y (-4 + 100 * y) := by
    intro x y hx hy hxy
    rw [stoppingTime_def, stoppingTime_def]
    have hprod : 0 < (-4 + 100 * x) * (-4 + 100 * y) := mul_pos_of_neg_of_neg hx hy
    have hdiff : 15 / (-4 + 100 * x) - 15 / (-4 + 100 * y) =
        1500 * (y - x) / ((-4 + 100 * x) * (-4 + 100 * y)) := by
      field_simp [hx.ne, hy.ne]; ring
    have hpos : 0 < 15 / (-4 + 100 * x) - 15 / (-4 + 100 * y) := by
      rw [hdiff]; exact div_pos (by linarith) hprod
    linarith
  have hA3 : ∀ x ∈ Icc (0 : ℝ) 0.02, -4 + 100 * x < 0 := fun _ hx => by linarith [hx.2]
  have hExtFact : ∀ {t x : ℝ}, 0 ≤ t →
      2 * alphaBPlay (-4) 100 t * x + betaBPlay (-4) 100 t =
        (4 + 200 * t) * ((50 * t ^ 2 + 4 * t) / (4 + 200 * t) - x) := by
    intro t x ht
    have hden : (4 + 200 * t : ℝ) ≠ 0 := by linarith
    rw [alphaBPlay_def, betaBPlay_def]
    field_simp [hden]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have htV : valveTransitionTime 0 100 (-4) (-2) < 0.25 := by
      rw [valveTransitionTime_def]; norm_num
    exact tendsto_epsIntegralCMulti_eq_penaltyC W (by norm_num) (by norm_num) htV (by norm_num)
      hWcont
  · refine tendsto_epsIntegralBThreeZone_eq_quadApprox W (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA3
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hWcont
    · intro t ht x hx
      have hx_le : x ≤ 0.02 := le_trans hx.2 (min_le_right _ _)
      have hminStop : (3.75 : ℝ) ≤ stoppingTime 15 x (-4 + 100 * x) := by
        have h0 : stoppingTime 15 (0 : ℝ) (-4 + 100 * (0 : ℝ)) = 3.75 := by
          rw [stoppingTime_def]; norm_num
        rcases eq_or_lt_of_le hx.1 with rfl | hxpos
        · exact h0.symm.le
        · have hlt := hStopMono (by norm_num : (-4 : ℝ) + 100 * (0 : ℝ) < 0)
            (hA3 x ⟨hx.1, hx_le⟩) hxpos
          rw [h0] at hlt; exact hlt.le
      linarith [ht.2]
    · intro t ht x hx
      have hmaxStop : stoppingTime 15 x (-4 + 100 * x) ≤ 7.52 := by
        have h02 : stoppingTime 15 (0.02 : ℝ) (-4 + 100 * (0.02 : ℝ)) = 7.52 := by
          rw [stoppingTime_def]; norm_num
        rcases eq_or_lt_of_le hx.2 with rfl | hxlt
        · exact h02.le
        · have hlt := hStopMono (hA3 x hx)
            (by norm_num : (-4 : ℝ) + 100 * (0.02 : ℝ) < 0) hxlt
          rw [h02] at hlt; exact hlt.le
      linarith [ht.1]
    · intro t _ht x hx
      obtain ⟨hτA, hτEq⟩ := tauStopCurveB_spec (v₀ := 15) (aPrev := -4) (κSigned := 100)
        (t := t) (by norm_num) (by norm_num)
      have hx_lt_τ : x < tauStopCurveB 15 (-4) 100 t := by
        rcases le_or_gt 0 (tauStopCurveB 15 (-4) 100 t) with hτ0 | hτneg
        · have h2 : x < max (0 : ℝ) (min 0.02 (tauStopCurveB 15 (-4) 100 t)) := hx.2
          rw [max_eq_right (le_min (by norm_num) hτ0)] at h2
          exact lt_of_lt_of_le h2 (min_le_right _ _)
        · have h2 : x < max (0 : ℝ) (min 0.02 (tauStopCurveB 15 (-4) 100 t)) := hx.2
          rw [max_eq_left (le_trans (min_le_right _ _) hτneg.le)] at h2
          exact absurd h2 (not_lt_of_ge hx.1.le)
      have hx_le_02 : x ≤ 0.02 := le_trans hx.2.le (max_le (by norm_num) (min_le_left _ _))
      exact (hStopMono (hA3 x ⟨hx.1.le, hx_le_02⟩) hτA hx_lt_τ).le.trans hτEq.le
    · intro t _ht x hx
      obtain ⟨hτA, hτEq⟩ := tauStopCurveB_spec (v₀ := 15) (aPrev := -4) (κSigned := 100)
        (t := t) (by norm_num) (by norm_num)
      have hτ_lt_x : tauStopCurveB 15 (-4) 100 t < x := by
        rcases le_or_gt (tauStopCurveB 15 (-4) 100 t) 0.02 with hle | hgt
        · exact lt_of_le_of_lt (le_trans (le_min hle le_rfl) (le_max_right 0 _)) hx.1
        · have hm : max (0 : ℝ) (min 0.02 (tauStopCurveB 15 (-4) 100 t)) = 0.02 := by
            rw [min_eq_left hgt.le, max_eq_right (by norm_num)]
          exact absurd hx.2 (not_le_of_gt (hm ▸ hx.1))
      exact hτEq ▸ hStopMono hτA (hA3 x ⟨le_trans (le_max_left _ _) hx.1.le, hx.2⟩) hτ_lt_x
    · intro t ht
      exact div_nonneg (by nlinarith [ht.1, sq_nonneg t]) (by linarith [ht.1])
    · intro t ht x hx
      rw [hExtFact ht.1, one_mul]
      have hxlt : x < (50 * t ^ 2 + 4 * t) / (4 + 200 * t) :=
        lt_of_lt_of_le hx.2 (min_le_left _ _)
      exact mul_pos (by linarith [ht.1]) (sub_pos.mpr hxlt)
    · intro t ht x hx
      rw [hExtFact ht.1]
      have hxgt : (50 * t ^ 2 + 4 * t) / (4 + 200 * t) < x := by
        rcases le_total ((50 * t ^ 2 + 4 * t) / (4 + 200 * t)) (min t 0.02) with hle | hge
        · have h1 := hx.1; rwa [min_eq_left hle] at h1
        · have h1 := hx.1; rw [min_eq_right hge] at h1
          exact absurd hx.2 (not_lt_of_gt h1)
      have hneg : (50 * t ^ 2 + 4 * t) / (4 + 200 * t) - x < 0 := sub_neg.mpr hxgt
      nlinarith [ht.1, mul_neg_of_pos_of_neg (by linarith [ht.1] : (0 : ℝ) < 4 + 200 * t) hneg]
    · intro t ht x hx
      rw [alphaBPlay_def, betaBPlay_def, one_mul]
      have hx_le : x ≤ 0.02 := hx.2.le
      have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hx.1.le
      nlinarith [ht.1]
    · intro x _hx; have hsq : 0 ≤ (-4 + 100 * x) ^ 2 := sq_nonneg _; linarith
  · exact tendsto_epsIntegralBMulti W (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hderivPlay hA hderivStop hWcont
  · exact tendsto_eps_integral_B W (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hderivPlay hA hderivStop hWcont
  · exact abs_penaltyB_sub_expectedPenaltyBQuadApprox_le W_lip (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hWlip_cont hWlip_lip
  · refine evalCandidateTotal_eq_sum T_hat S_of_t W dTauB
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · rw [valveTransitionTime_def]
      norm_num
    · intro t _ s _
      rw [weightB_def]
      exact mul_nonneg (hWpos t s).le (derivTauB_nonneg (by norm_num) (by norm_num))

end Papers.arxiv_2405_08401
