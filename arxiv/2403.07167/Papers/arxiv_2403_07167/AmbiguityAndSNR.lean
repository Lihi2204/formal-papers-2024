module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyue Elita Li, Feng Zhu, Jizhong Yang,
   "Stationary phase analysis of ambient noise cross-correlations: Focusing on non-ballistic
   arrivals", arXiv:2403.07167 (v1), https://arxiv.org/abs/2403.07167v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2403_07167.UncorrelatedNoise
public import Papers.arxiv_2403_07167.CorrelatedSources
public import Papers.arxiv_2403_07167.PointScatter
public import Papers.arxiv_2403_07167.PlanarInterface

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arrival Classification, SNR Thresholds, and Source–Medium Ambiguity

This module synthesizes Sections 2.1, 2.2, 2.3.1, and 2.3.2 and formalizes Section 2.3.3
("Scattering in random media", Table 1 `\label{tab:OriginXCF}`) and Section 3 ("Discussion":
source–medium non-uniqueness and apparent velocity-shift fallacy) of Yunyue Elita Li, Feng Zhu,
and Jizhong Yang, *Stationary phase analysis of ambient noise cross-correlations: Focusing on
non-ballistic arrivals* (`arXiv:2403.07167v1`).

## Main Contents

- **Table 1 classification and amplitudes**: `MathOrigin`,
  `ArrivalOrigin`, `ArrivalTiming`, `mathOrigin`, `isGreenFunctionComponent`, `arrivalWindow`,
  and `tableAmplitude`, matching all five rows of Table 1 (`table1_classification`).
- **SNR observability thresholds & stack scaling**: connections to `UncorrelatedNoise` RMS
  bounds (`crossTalk_stack_rms_le_tableAmplitude`, `crossTalk_overlapping_rms_le_tableAmplitude`)
  and `CorrelatedSources` amplitudes (`singleScatterCrossCorr_norm_eq_tableAmplitude`), exact
  observability equivalence `scattering_exceeds_crosstalk_iff`, required stack count
  `minStack_for_snr`, quadratic scattering-coefficient sensitivity `planar_vs_point_stack_ratio`,
  numerical `1 / √N_stk` scaling for `N_stk ∈ {2812, 11250, 45000, 180000}`
  (`stackPower_numeric_scaling`), and non-decay of statistically stable cross-talk
  (`persistentCrossTalk_no_stack_decay`).
- **Random-media superposition**: `randomMedia_pointScatter_ensemble_crosstalk` and
  `randomMedia_firstOrder_stationary_postBallistic`, showing that every off-axis point
  scatterer in a finite ensemble contributes a post-ballistic rotating-SPZ Green's function
  arrival together with an all-angle stationary, strictly precursory cross-talk artifact.
- **Source–medium ambiguity & deterministic recovery**: `source_medium_ambiguity` (for any
  homogeneous wave speed `v > 0` and prescribed causal post-ballistic lag `τ > (x₂ - x₁) / v`
  or precursory lag `|τ| < (x₂ - x₁) / v`, both a correlated primary source in the homogeneous
  medium and an uncorrelated primary source with a genuine off-axis point scatterer or planar
  reflector match the exact stationary arrival lag `τ` and complex Fourier amplitude),
  `apparent_shift_from_source_time_shift` (`Δv = 0` with invariant ballistic lag while
  non-ballistic arrivals shift by `Δτ = Δt_c`), and
  `velocity_ratio_from_scattered_lag_when_uncorrelated` (`τ₁ / τ₂ = v₂ / v₁` when `t_c = 0`).

## Source correspondence

- `agujournaltemplate.tex` (`arXiv:2403.07167v1`), Section
  2.3.3 (lines 389–438, Table 1 `\label{tab:OriginXCF}`, Figure `fig:stackpower`) and Section 3
  (lines 440–485, Figures `fig:GFneqXCF`, `fig:srcshift`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2403_07167

open scoped BigOperators

/-! ### 1. Table 1 Arrival Classification and Amplitudes -/

/-- Mathematical origin categories in Column 1 of Table 1. -/
inductive MathOrigin : Type
  | sameSources
  | correlatedSources
  | differentSources
  deriving DecidableEq, Repr

/-- Physical arrival origins in Column 2 of Table 1. -/
inductive ArrivalOrigin : Type
  | samePrimary
  | pointScattering
  | planarScattering
  | overlappingPrimary
  | primaryOtherScattering
  deriving DecidableEq, Repr

/-- Arrival time-window categories relative to the ballistic wave in Column 3 of Table 1. -/
inductive ArrivalTiming : Type
  | ballistic
  | postBallistic
  | preAndPost
  deriving DecidableEq, Repr

/-- Mapping from physical arrival origin to mathematical origin (Table 1, Column 1). -/
def mathOrigin : ArrivalOrigin → MathOrigin
  | .samePrimary => .sameSources
  | .pointScattering => .correlatedSources
  | .planarScattering => .correlatedSources
  | .overlappingPrimary => .differentSources
  | .primaryOtherScattering => .differentSources

/-- Definitional equation for `mathOrigin`. -/
theorem mathOrigin_def :
    mathOrigin = fun o ↦
      match o with
      | .samePrimary => .sameSources
      | .pointScattering => .correlatedSources
      | .planarScattering => .correlatedSources
      | .overlappingPrimary => .differentSources
      | .primaryOtherScattering => .differentSources := by rfl

@[simp] theorem mathOrigin_samePrimary : mathOrigin .samePrimary = .sameSources := by rfl
@[simp] theorem mathOrigin_pointScattering :
    mathOrigin .pointScattering = .correlatedSources := by rfl
@[simp] theorem mathOrigin_planarScattering :
    mathOrigin .planarScattering = .correlatedSources := by rfl
@[simp] theorem mathOrigin_overlappingPrimary :
    mathOrigin .overlappingPrimary = .differentSources := by rfl
@[simp] theorem mathOrigin_primaryOtherScattering :
    mathOrigin .primaryOtherScattering = .differentSources := by rfl

/-- Whether an arrival belongs to the actual Green's function (Table 1, Column 5). -/
def isGreenFunctionComponent : ArrivalOrigin → Bool
  | .samePrimary => true
  | .pointScattering => true
  | .planarScattering => true
  | .overlappingPrimary => false
  | .primaryOtherScattering => false

/-- Definitional equation for `isGreenFunctionComponent`. -/
theorem isGreenFunctionComponent_def :
    isGreenFunctionComponent = fun o ↦
      match o with
      | .samePrimary => true
      | .pointScattering => true
      | .planarScattering => true
      | .overlappingPrimary => false
      | .primaryOtherScattering => false := by rfl

@[simp] theorem isGreenFunctionComponent_samePrimary :
    isGreenFunctionComponent .samePrimary = true := by rfl
@[simp] theorem isGreenFunctionComponent_pointScattering :
    isGreenFunctionComponent .pointScattering = true := by rfl
@[simp] theorem isGreenFunctionComponent_planarScattering :
    isGreenFunctionComponent .planarScattering = true := by rfl
@[simp] theorem isGreenFunctionComponent_overlappingPrimary :
    isGreenFunctionComponent .overlappingPrimary = false := by rfl
@[simp] theorem isGreenFunctionComponent_primaryOtherScattering :
    isGreenFunctionComponent .primaryOtherScattering = false := by rfl

/-- Arrival time window relative to the ballistic arrival (Table 1, Column 3). -/
def arrivalWindow : ArrivalOrigin → ArrivalTiming
  | .samePrimary => .ballistic
  | .pointScattering => .postBallistic
  | .planarScattering => .postBallistic
  | .overlappingPrimary => .preAndPost
  | .primaryOtherScattering => .preAndPost

/-- Definitional equation for `arrivalWindow`. -/
theorem arrivalWindow_def :
    arrivalWindow = fun o ↦
      match o with
      | .samePrimary => .ballistic
      | .pointScattering => .postBallistic
      | .planarScattering => .postBallistic
      | .overlappingPrimary => .preAndPost
      | .primaryOtherScattering => .preAndPost := by rfl

@[simp] theorem arrivalWindow_samePrimary :
    arrivalWindow .samePrimary = .ballistic := by rfl
@[simp] theorem arrivalWindow_pointScattering :
    arrivalWindow .pointScattering = .postBallistic := by rfl
@[simp] theorem arrivalWindow_planarScattering :
    arrivalWindow .planarScattering = .postBallistic := by rfl
@[simp] theorem arrivalWindow_overlappingPrimary :
    arrivalWindow .overlappingPrimary = .preAndPost := by rfl
@[simp] theorem arrivalWindow_primaryOtherScattering :
    arrivalWindow .primaryOtherScattering = .preAndPost := by rfl

noncomputable section

/-- Amplitude formulas in Column 4 of Table 1 parameterized by
stationary-phase-zone source counts `N_dw, N_ps, N_pl`, overlapping source count `N_ol`,
stack count `N_stk`, scattering coefficients `α_ps, α_pl, α_other`, and average source
amplitude `A_bar`. -/
def tableAmplitude (N_dw N_ps N_pl N_ol N_stk : ℕ)
    (α_ps α_pl α_other A_bar : ℝ) : ArrivalOrigin → ℝ
  | .samePrimary => (N_dw : ℝ) * A_bar ^ 2
  | .pointScattering => (N_ps : ℝ) * α_ps * A_bar ^ 2
  | .planarScattering => (N_pl : ℝ) * α_pl * A_bar ^ 2
  | .overlappingPrimary => (N_ol : ℝ) * A_bar ^ 2 / Real.sqrt (N_stk : ℝ)
  | .primaryOtherScattering =>
      (N_ol : ℝ) * α_other * A_bar ^ 2 / Real.sqrt (N_stk : ℝ)

/-- Definitional equation for `tableAmplitude`. -/
theorem tableAmplitude_def :
    tableAmplitude = fun (N_dw N_ps N_pl N_ol N_stk : ℕ)
        (α_ps α_pl α_other A_bar : ℝ) (o : ArrivalOrigin) ↦
      match o with
      | .samePrimary => (N_dw : ℝ) * A_bar ^ 2
      | .pointScattering => (N_ps : ℝ) * α_ps * A_bar ^ 2
      | .planarScattering => (N_pl : ℝ) * α_pl * A_bar ^ 2
      | .overlappingPrimary => (N_ol : ℝ) * A_bar ^ 2 / Real.sqrt (N_stk : ℝ)
      | .primaryOtherScattering =>
          (N_ol : ℝ) * α_other * A_bar ^ 2 / Real.sqrt (N_stk : ℝ) := by rfl

@[simp] theorem tableAmplitude_samePrimary (N_dw N_ps N_pl N_ol N_stk : ℕ)
    (α_ps α_pl α_other A_bar : ℝ) :
    tableAmplitude N_dw N_ps N_pl N_ol N_stk α_ps α_pl α_other A_bar .samePrimary =
      (N_dw : ℝ) * A_bar ^ 2 := by rfl

@[simp] theorem tableAmplitude_pointScattering (N_dw N_ps N_pl N_ol N_stk : ℕ)
    (α_ps α_pl α_other A_bar : ℝ) :
    tableAmplitude N_dw N_ps N_pl N_ol N_stk α_ps α_pl α_other A_bar .pointScattering =
      (N_ps : ℝ) * α_ps * A_bar ^ 2 := by rfl

@[simp] theorem tableAmplitude_planarScattering (N_dw N_ps N_pl N_ol N_stk : ℕ)
    (α_ps α_pl α_other A_bar : ℝ) :
    tableAmplitude N_dw N_ps N_pl N_ol N_stk α_ps α_pl α_other A_bar .planarScattering =
      (N_pl : ℝ) * α_pl * A_bar ^ 2 := by rfl

@[simp] theorem tableAmplitude_overlappingPrimary (N_dw N_ps N_pl N_ol N_stk : ℕ)
    (α_ps α_pl α_other A_bar : ℝ) :
    tableAmplitude N_dw N_ps N_pl N_ol N_stk α_ps α_pl α_other A_bar .overlappingPrimary =
      (N_ol : ℝ) * A_bar ^ 2 / Real.sqrt (N_stk : ℝ) := by rfl

@[simp] theorem tableAmplitude_primaryOtherScattering (N_dw N_ps N_pl N_ol N_stk : ℕ)
    (α_ps α_pl α_other A_bar : ℝ) :
    tableAmplitude N_dw N_ps N_pl N_ol N_stk α_ps α_pl α_other A_bar
        .primaryOtherScattering =
      (N_ol : ℝ) * α_other * A_bar ^ 2 / Real.sqrt (N_stk : ℝ) := by rfl

/-- An arrival origin belongs to the actual Green's function if and only if it does not arise
from different uncorrelated overlapping sources (`Table 1`, Column 5). -/
theorem isGreenFunctionComponent_iff_mathOrigin_ne_differentSources (o : ArrivalOrigin) :
    isGreenFunctionComponent o = true ↔ mathOrigin o ≠ .differentSources := by
  cases o <;> simp

/-- Complete verification of all five rows of Table 1. -/
theorem table1_classification (N_dw N_ps N_pl N_ol N_stk : ℕ)
    (α_ps α_pl α_other A_bar : ℝ) :
    (mathOrigin .samePrimary = .sameSources ∧
        arrivalWindow .samePrimary = .ballistic ∧
        tableAmplitude N_dw N_ps N_pl N_ol N_stk α_ps α_pl α_other A_bar .samePrimary =
          (N_dw : ℝ) * A_bar ^ 2 ∧
        isGreenFunctionComponent .samePrimary = true) ∧
      (mathOrigin .pointScattering = .correlatedSources ∧
        arrivalWindow .pointScattering = .postBallistic ∧
        tableAmplitude N_dw N_ps N_pl N_ol N_stk α_ps α_pl α_other A_bar .pointScattering =
          (N_ps : ℝ) * α_ps * A_bar ^ 2 ∧
        isGreenFunctionComponent .pointScattering = true) ∧
      (mathOrigin .planarScattering = .correlatedSources ∧
        arrivalWindow .planarScattering = .postBallistic ∧
        tableAmplitude N_dw N_ps N_pl N_ol N_stk α_ps α_pl α_other A_bar .planarScattering =
          (N_pl : ℝ) * α_pl * A_bar ^ 2 ∧
        isGreenFunctionComponent .planarScattering = true) ∧
      (mathOrigin .overlappingPrimary = .differentSources ∧
        arrivalWindow .overlappingPrimary = .preAndPost ∧
        tableAmplitude N_dw N_ps N_pl N_ol N_stk α_ps α_pl α_other A_bar
            .overlappingPrimary =
          (N_ol : ℝ) * A_bar ^ 2 / Real.sqrt (N_stk : ℝ) ∧
        isGreenFunctionComponent .overlappingPrimary = false) ∧
      (mathOrigin .primaryOtherScattering = .differentSources ∧
        arrivalWindow .primaryOtherScattering = .preAndPost ∧
        tableAmplitude N_dw N_ps N_pl N_ol N_stk α_ps α_pl α_other A_bar
            .primaryOtherScattering =
          (N_ol : ℝ) * α_other * A_bar ^ 2 / Real.sqrt (N_stk : ℝ) ∧
        isGreenFunctionComponent .primaryOtherScattering = false) := by
  simp

/-! ### 2. SNR Observability Thresholds, Stack Scaling, and Persistent Cross-Talk -/

private lemma norm_exp_neg_I_mul (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  have harg : -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Exact modulus of the forward stationary ballistic arrival from `UncorrelatedNoise` equals
`tableAmplitude ... .samePrimary` when all sources in the ballistic stationary phase zone `T`
have spectral amplitude `A_bar`. -/
theorem stationarySameSourceCrossCorr_norm_eq_tableAmplitude
    (T : Finset ℝ) (A : ℝ → ℝ → ℂ) (v ω x₁ x₂ : ℝ)
    (N_ps N_pl N_ol N_stk : ℕ) (α_ps α_pl α_other A_bar : ℝ)
    (hamp : ∀ t ∈ T, ‖A t (Real.pi / 2)‖ = A_bar) :
    ‖∑ t ∈ T, ((‖A t (Real.pi / 2)‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) *
          (sameSourcePhase v x₁ x₂ (Real.pi / 2) : ℂ))‖ =
      tableAmplitude T.card N_ps N_pl N_ol N_stk α_ps α_pl α_other A_bar .samePrimary := by
  have hsum :
      (∑ t ∈ T, ((‖A t (Real.pi / 2)‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ω : ℂ) *
            (sameSourcePhase v x₁ x₂ (Real.pi / 2) : ℂ))) =
        (((T.card : ℝ) * A_bar ^ 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ω : ℂ) *
            (sameSourcePhase v x₁ x₂ (Real.pi / 2) : ℂ)) := by
    rw [← Finset.sum_mul]
    congr 1
    have hcongr : ∀ t ∈ T, ((‖A t (Real.pi / 2)‖ ^ 2 : ℝ) : ℂ) = ((A_bar ^ 2 : ℝ) : ℂ) := by
      intro t ht
      rw [hamp t ht]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    push_cast
    rfl
  have hexp_norm :
      ‖Complex.exp (-Complex.I * (ω : ℂ) *
          (sameSourcePhase v x₁ x₂ (Real.pi / 2) : ℂ))‖ = 1 := by
    rw [mul_assoc, ← Complex.ofReal_mul]
    exact norm_exp_neg_I_mul _
  rw [hsum, norm_mul, hexp_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    tableAmplitude_samePrimary]

/-- Exact modulus of `singleScatterCrossCorr` matches `tableAmplitude ... .pointScattering`
(or `.planarScattering`) when all sources in the stationary phase zone `S` have spectral
amplitude `A_bar` and scattering coefficient `α ≥ 0`. -/
theorem singleScatterCrossCorr_norm_eq_tableAmplitude {ι : Type*}
    (S : Finset ι) (A : ι → ℂ) (ω φcs : ℝ)
    (N_dw N_pl N_ol N_stk : ℕ) (α α_pl α_other A_bar : ℝ)
    (hα : 0 ≤ α) (hamp : ∀ t ∈ S, ‖A t‖ = A_bar) :
    ‖singleScatterCrossCorr S A (α : ℂ) ω φcs‖ =
      tableAmplitude N_dw S.card N_pl N_ol N_stk α α_pl α_other A_bar .pointScattering := by
  rw [singleScatterCrossCorr_factor]
  have hsum : ∑ t ∈ S, ‖A t‖ ^ 2 = (S.card : ℝ) * A_bar ^ 2 := by
    calc
      ∑ t ∈ S, ‖A t‖ ^ 2 = ∑ _t ∈ S, A_bar ^ 2 :=
        Finset.sum_congr rfl fun t ht ↦ by rw [hamp t ht]
      _ = (S.card : ℝ) * A_bar ^ 2 := by simp
  have hexp_norm : ‖Complex.exp (-Complex.I * (ω : ℂ) * (φcs : ℂ))‖ = 1 := by
    rw [mul_assoc, ← Complex.ofReal_mul]
    exact norm_exp_neg_I_mul _
  rw [norm_mul, norm_mul, hsum, hexp_norm, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hα, Real.norm_of_nonneg (by positivity), tableAmplitude_pointScattering]
  ring

/-- Connection between `crossTalk_stack_rms_bound` (`UncorrelatedNoise`) and Table 1
(`primaryOtherScattering`, and `overlappingPrimary` at `α = 1`). -/
theorem crossTalk_stack_rms_le_tableAmplitude {κ Ω : Type*}
    (M : Finset κ) (hM : M.Nonempty) (W : Finset Ω) (p : Ω → ℝ) (X : κ → Ω → ℂ)
    (N_dw N_ps N_pl N_ol : ℕ) (α_ps α_pl α A_bar : ℝ) (hα : 0 ≤ α)
    (h_orth : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' →
      ∑ k ∈ W, (p k : ℂ) * (star (X m k) * X m' k) = 0)
    (h_var : ∀ m ∈ M,
      ∑ k ∈ W, p k * ‖X m k‖ ^ 2 ≤ ((N_ol : ℝ) * α * A_bar ^ 2) ^ 2) :
    Real.sqrt (∑ k ∈ W, p k * ‖stackedAvg M X k‖ ^ 2) ≤
      tableAmplitude N_dw N_ps N_pl N_ol M.card α_ps α_pl α A_bar
        .primaryOtherScattering := by
  rw [tableAmplitude_primaryOtherScattering]
  exact crossTalk_stack_rms_bound M hM W p X N_ol α A_bar hα h_orth h_var

/-- Connection between `crossTalk_overlapping_stack_rms_bound` (`UncorrelatedNoise`) and
Table 1 (`overlappingPrimary` and `primaryOtherScattering`). -/
theorem crossTalk_overlapping_rms_le_tableAmplitude {κ ν Ω : Type*}
    (M : Finset κ) (hM : M.Nonempty) (P : Finset ν) (W : Finset Ω)
    (p : Ω → ℝ) (hp : ∀ k ∈ W, 0 ≤ p k) (Y : κ → ν → Ω → ℂ)
    (N_dw N_ps N_pl : ℕ) (α_ps α_pl α A_bar : ℝ) (hα : 0 ≤ α)
    (h_orth : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' →
      ∑ k ∈ W, (p k : ℂ) * (star (∑ q ∈ P, Y m q k) * (∑ q ∈ P, Y m' q k)) = 0)
    (h_pair_var : ∀ m ∈ M, ∀ q ∈ P,
      ∑ k ∈ W, p k * ‖Y m q k‖ ^ 2 ≤ (α * A_bar ^ 2) ^ 2) :
    Real.sqrt (∑ k ∈ W, p k * ‖stackedAvg M (fun m k ↦ ∑ q ∈ P, Y m q k) k‖ ^ 2) ≤
      tableAmplitude N_dw N_ps N_pl P.card M.card α_ps α_pl α A_bar
        .primaryOtherScattering := by
  rw [tableAmplitude_primaryOtherScattering]
  exact crossTalk_overlapping_stack_rms_bound M hM P W p hp Y α A_bar hα h_orth h_pair_var

/-- Observability criterion (Section 2.3.3, line 435): for `A_bar > 0` and `N_stk > 0`,
first-order point-scattering or planar-scattering arrivals exceed overlapping primary
cross-talk if and only if `N_spz * α > N_ol / √N_stk` (equivalently
`N_spz * α * √N_stk > N_ol`). -/
theorem scattering_exceeds_crosstalk_iff
    (N_dw N_ps N_pl N_ol N_stk : ℕ) (α_ps α_pl α_other A_bar : ℝ)
    (hA : 0 < A_bar) (hN : 0 < N_stk) :
    (tableAmplitude N_dw N_ps N_pl N_ol N_stk α_ps α_pl α_other A_bar .pointScattering >
        tableAmplitude N_dw N_ps N_pl N_ol N_stk α_ps α_pl α_other A_bar
          .overlappingPrimary ↔
      (N_ps : ℝ) * α_ps > (N_ol : ℝ) / Real.sqrt (N_stk : ℝ)) ∧
    (tableAmplitude N_dw N_ps N_pl N_ol N_stk α_ps α_pl α_other A_bar .planarScattering >
        tableAmplitude N_dw N_ps N_pl N_ol N_stk α_ps α_pl α_other A_bar
          .overlappingPrimary ↔
      (N_pl : ℝ) * α_pl > (N_ol : ℝ) / Real.sqrt (N_stk : ℝ)) ∧
    ((N_ps : ℝ) * α_ps > (N_ol : ℝ) / Real.sqrt (N_stk : ℝ) ↔
      (N_ps : ℝ) * α_ps * Real.sqrt (N_stk : ℝ) > (N_ol : ℝ)) := by
  have hA2 : 0 < A_bar ^ 2 := sq_pos_of_pos hA
  have hs_pos : 0 < Real.sqrt (N_stk : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  refine ⟨?_, ?_, ?_⟩
  · rw [tableAmplitude_pointScattering, tableAmplitude_overlappingPrimary, gt_iff_lt, gt_iff_lt,
      show (N_ol : ℝ) * A_bar ^ 2 / Real.sqrt (N_stk : ℝ) =
        ((N_ol : ℝ) / Real.sqrt (N_stk : ℝ)) * A_bar ^ 2 by ring]
    exact mul_lt_mul_iff_left₀ hA2
  · rw [tableAmplitude_planarScattering, tableAmplitude_overlappingPrimary, gt_iff_lt, gt_iff_lt,
      show (N_ol : ℝ) * A_bar ^ 2 / Real.sqrt (N_stk : ℝ) =
        ((N_ol : ℝ) / Real.sqrt (N_stk : ℝ)) * A_bar ^ 2 by ring]
    exact mul_lt_mul_iff_left₀ hA2
  · rw [gt_iff_lt, gt_iff_lt, div_lt_iff₀ hs_pos]

/-- Real-valued stack-threshold equivalence: for `N_spz > 0`, `α > 0`, `N_ol ≥ 0`, and
`N_stk > 0`, `N_spz * α > N_ol / √N_stk` holds if and only if
`N_stk > (N_ol / (N_spz * α)) ^ 2`. -/
theorem minStack_for_snr_real (N_spz α N_ol : ℝ) (N_stk : ℕ)
    (hNspz : 0 < N_spz) (hα : 0 < α) (hNol : 0 ≤ N_ol) (hN : 0 < N_stk) :
    N_spz * α > N_ol / Real.sqrt (N_stk : ℝ) ↔ (N_ol / (N_spz * α)) ^ 2 < (N_stk : ℝ) := by
  have hprod : 0 < N_spz * α := mul_pos hNspz hα
  have hN_pos : (0 : ℝ) < (N_stk : ℝ) := Nat.cast_pos.mpr hN
  have hs_pos : 0 < Real.sqrt (N_stk : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hr_nonneg : 0 ≤ N_ol / (N_spz * α) := div_nonneg hNol hprod.le
  rw [gt_iff_lt, div_lt_iff₀ hs_pos, ← div_lt_iff₀' hprod,
    ← sq_lt_sq₀ hr_nonneg hs_pos.le, Real.sq_sqrt hN_pos.le]

/-- Required stack count for SNR `> 1` (`Table 1`, line 435): for `N_ps > 0`, `α > 0`, and
`N_stk > 0`, `N_ps * α > N_ol / √N_stk ↔ (N_ol / (N_ps * α)) ^ 2 < N_stk`. -/
theorem minStack_for_snr (N_ps N_ol N_stk : ℕ) (α : ℝ)
    (hNps : 0 < N_ps) (hα : 0 < α) (hN : 0 < N_stk) :
    (N_ps : ℝ) * α > (N_ol : ℝ) / Real.sqrt (N_stk : ℝ) ↔
      ((N_ol : ℝ) / ((N_ps : ℝ) * α)) ^ 2 < (N_stk : ℝ) :=
  minStack_for_snr_real (N_ps : ℝ) α (N_ol : ℝ) N_stk
    (Nat.cast_pos.mpr hNps) hα (Nat.cast_nonneg N_ol) hN

/-- Quadratic scattering-coefficient sensitivity (line 435): if planar scattering coefficient
`α_pl = c * α_ps` with `c ≠ 0`, the minimum stack threshold for point scattering scales by
`c ^ 2` relative to planar scattering (e.g. `100×` larger when `c = 10`). -/
theorem planar_vs_point_stack_ratio (N_spz N_ol α_ps c : ℝ) (hc : c ≠ 0) :
    (N_ol / (N_spz * α_ps)) ^ 2 = c ^ 2 * (N_ol / (N_spz * (c * α_ps))) ^ 2 := by
  calc
    (N_ol / (N_spz * α_ps)) ^ 2
      = (c * (N_ol / (N_spz * (c * α_ps)))) ^ 2 := by
          congr 1
          field_simp [hc]
    _ = c ^ 2 * (N_ol / (N_spz * (c * α_ps))) ^ 2 := by ring

/-- Numerical `1 / √N_stk` scaling across the four stack powers
`N_stk ∈ {2812, 11250, 45000, 180000}` (`fig:stackpower`, line 393), together with sub-`1:1`
non-ballistic SNR whenever `N_ps * α_ps ≤ N_ol / √180000`. -/
theorem stackPower_numeric_scaling
    (N_dw N_ps N_pl N_ol : ℕ) (α_ps α_pl α_other A_bar : ℝ)
    (hweak : (N_ps : ℝ) * α_ps ≤ (N_ol : ℝ) / Real.sqrt (180000 : ℝ)) :
    1 / Real.sqrt (45000 : ℝ) = (1 / 2) * (1 / Real.sqrt (11250 : ℝ)) ∧
      1 / Real.sqrt (180000 : ℝ) = (1 / 2) * (1 / Real.sqrt (45000 : ℝ)) ∧
      1 / Real.sqrt (180000 : ℝ) = (1 / 4) * (1 / Real.sqrt (11250 : ℝ)) ∧
      1 / Real.sqrt (180000 : ℝ) < 1 / Real.sqrt (45000 : ℝ) ∧
      1 / Real.sqrt (45000 : ℝ) < 1 / Real.sqrt (11250 : ℝ) ∧
      1 / Real.sqrt (11250 : ℝ) < 1 / Real.sqrt (2812 : ℝ) ∧
      2 * (1 / Real.sqrt (11250 : ℝ)) < 1 / Real.sqrt (2812 : ℝ) ∧
      ∀ N_stk ∈ ({2812, 11250, 45000, 180000} : Finset ℕ),
        tableAmplitude N_dw N_ps N_pl N_ol N_stk α_ps α_pl α_other A_bar .pointScattering ≤
          tableAmplitude N_dw N_ps N_pl N_ol N_stk α_ps α_pl α_other A_bar
            .overlappingPrimary := by
  have hs11250 : 0 < Real.sqrt (11250 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs45000 : 0 < Real.sqrt (45000 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs2812 : 0 < Real.sqrt (2812 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt45000 : Real.sqrt (45000 : ℝ) = 2 * Real.sqrt (11250 : ℝ) := by
    rw [show (45000 : ℝ) = 2 ^ 2 * 11250 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsqrt180000 : Real.sqrt (180000 : ℝ) = 2 * Real.sqrt (45000 : ℝ) := by
    rw [show (180000 : ℝ) = 2 ^ 2 * 45000 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h1 : 1 / Real.sqrt (45000 : ℝ) = (1 / 2) * (1 / Real.sqrt (11250 : ℝ)) := by
    rw [hsqrt45000]; ring
  have h2 : 1 / Real.sqrt (180000 : ℝ) = (1 / 2) * (1 / Real.sqrt (45000 : ℝ)) := by
    rw [hsqrt180000]; ring
  have h3 : 1 / Real.sqrt (180000 : ℝ) = (1 / 4) * (1 / Real.sqrt (11250 : ℝ)) := by
    rw [h2, h1]; ring
  have h4 : 1 / Real.sqrt (180000 : ℝ) < 1 / Real.sqrt (45000 : ℝ) :=
    one_div_lt_one_div_of_lt hs45000 (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have h5 : 1 / Real.sqrt (45000 : ℝ) < 1 / Real.sqrt (11250 : ℝ) :=
    one_div_lt_one_div_of_lt hs11250 (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have h6 : 1 / Real.sqrt (11250 : ℝ) < 1 / Real.sqrt (2812 : ℝ) :=
    one_div_lt_one_div_of_lt hs2812 (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have h7 : 2 * (1 / Real.sqrt (11250 : ℝ)) < 1 / Real.sqrt (2812 : ℝ) := by
    have hsq : 2 * Real.sqrt (2812 : ℝ) < Real.sqrt (11250 : ℝ) := by
      have h2812 : 2 * Real.sqrt (2812 : ℝ) = Real.sqrt (11248 : ℝ) := by
        rw [show (11248 : ℝ) = 2 ^ 2 * 2812 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      rw [h2812]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [show (2 : ℝ) * (1 / Real.sqrt (11250 : ℝ)) = 2 / Real.sqrt (11250 : ℝ) by ring,
      div_lt_div_iff₀ hs11250 hs2812]
    linarith
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun N_stk hmem ↦ ?_⟩
  have hle_sqrt : Real.sqrt (N_stk : ℝ) ≤ Real.sqrt (180000 : ℝ) := by
    refine Real.sqrt_le_sqrt ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> norm_num
  have hN_pos : 0 < Real.sqrt (N_stk : ℝ) := by
    refine Real.sqrt_pos.mpr ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> norm_num
  have hratio : (N_ol : ℝ) / Real.sqrt (180000 : ℝ) ≤ (N_ol : ℝ) / Real.sqrt (N_stk : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg N_ol) hN_pos hle_sqrt
  rw [tableAmplitude_pointScattering, tableAmplitude_overlappingPrimary,
    show (N_ol : ℝ) * A_bar ^ 2 / Real.sqrt (N_stk : ℝ) =
      ((N_ol : ℝ) / Real.sqrt (N_stk : ℝ)) * A_bar ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (hweak.trans hratio) (sq_nonneg A_bar)

/-- Non-decay of statistically stable cross-talk (lines 407, 479): when cross-talk is
constant across `M.Nonempty` stacks (`∀ m ∈ M, X m k = c`), `stackedAvg M X k` equals `c`
and retains full norm `‖c‖` with zero `1 / √N_stk` decay. -/
theorem persistentCrossTalk_no_stack_decay {κ Ω : Type*}
    (M : Finset κ) (hM : M.Nonempty) (X : κ → Ω → ℂ) (k : Ω) (c : ℂ)
    (hstable : ∀ m ∈ M, X m k = c) :
    stackedAvg M X k = c ∧ ‖stackedAvg M X k‖ = ‖c‖ := by
  have hsum : ∑ m ∈ M, X m k = ((M.card : ℝ) : ℂ) * c := by
    calc
      ∑ m ∈ M, X m k = ∑ _m ∈ M, c := Finset.sum_congr rfl hstable
      _ = ((M.card : ℝ) : ℂ) * c := by simp
  have hcard_ne : ((M.card : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hM.card_pos.ne'
  have havg : stackedAvg M X k = c := by
    rw [stackedAvg_apply, hsum, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
  exact ⟨havg, congrArg norm havg⟩

/-- Ensemble RMS version of `persistentCrossTalk_no_stack_decay`: across any weighted realization
set `W`, a stack-invariant cross-talk residual `c k` suffers zero `1 / √N_stk` reduction. -/
theorem persistentCrossTalk_ensembleRms_no_decay {κ Ω : Type*}
    (M : Finset κ) (hM : M.Nonempty) (W : Finset Ω) (p : Ω → ℝ)
    (X : κ → Ω → ℂ) (c : Ω → ℂ) (hstable : ∀ m ∈ M, ∀ k ∈ W, X m k = c k) :
    Real.sqrt (∑ k ∈ W, p k * ‖stackedAvg M X k‖ ^ 2) =
      Real.sqrt (∑ k ∈ W, p k * ‖c k‖ ^ 2) := by
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [(persistentCrossTalk_no_stack_decay M hM X k (c k) fun m hm ↦ hstable m hm k hk).2]

/-! ### 3. Random-Media Point-Scatterer Ensemble Cross-Talk -/

/-- Random-media superposition of a finite ensemble `F` of off-axis point scatterers (`y_k ≠ 0`,
Section 2.3.3, lines 391–392): every scatterer generates a scattered-wave self-interference
cross-talk phase `(d_{s_k, R₂} - d_{s_k, R₁}) / v` that is independent of and stationary for
all primary wavefront angles `θ : ℝ`, strictly precursory to the ballistic arrival `|x₂ - x₁| / v`,
and coherently sums across the ensemble `F`. -/
theorem randomMedia_pointScatter_ensemble_crosstalk {ι : Type*}
    (F : Finset ι) (xs ys : ι → ℝ) (αs : ι → ℂ)
    (v ω x₁ x₂ t τ : ℝ) (hv : 0 < v) (hx : x₁ ≠ x₂) (hoff : ∀ k ∈ F, ys k ≠ 0) :
    (∀ k ∈ F, ∀ θ : ℝ,
      scatterCrossTalkPhase v x₁ x₂ (xs k) (ys k) θ =
        planarDist (xs k) (ys k) x₂ 0 / v - planarDist (xs k) (ys k) x₁ 0 / v ∧
      deriv (scatterCrossTalkPhase v x₁ x₂ (xs k) (ys k)) θ = 0 ∧
      |scatterCrossTalkPhase v x₁ x₂ (xs k) (ys k) θ| < |x₂ - x₁| / v) ∧
    (∀ θ : ℝ,
      ∑ k ∈ F, starRingEnd ℂ (sctCircularWave (αs k) ω v (xs k) (ys k) x₁ 0 θ t) *
          sctCircularWave (αs k) ω v (xs k) (ys k) x₂ 0 θ (t + τ) =
        ∑ k ∈ F, ↑(‖αs k‖ ^ 2) *
          Complex.exp (-Complex.I * ↑ω *
            ↑(τ - (planarDist (xs k) (ys k) x₂ 0 / v -
              planarDist (xs k) (ys k) x₁ 0 / v)))) := by
  refine ⟨fun k hk θ ↦ ?_, fun θ ↦ ?_⟩
  · exact ⟨scatterCrossTalkPhase_eq v x₁ x₂ (xs k) (ys k) θ,
      (hasDerivAt_scatterCrossTalkPhase v x₁ x₂ (xs k) (ys k) θ).deriv,
      abs_scatterCrossTalkPhase_lt_ballistic hv hx (hoff k hk) (xs k) θ⟩
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sctCrossTalkCorr_eq, scatterCrossTalkPhase_eq]

/-- For every off-axis point scatterer `k ∈ F`, its first-order Green's function arrival has
its stationary phase zone oriented along the scatterer-dependent polar ray `θ = ψ + π / 2`
(`fig:Pt_SPZ`) and arrives strictly after the direct ballistic arrival. -/
theorem randomMedia_firstOrder_stationary_postBallistic {ι : Type*}
    (F : Finset ι) (xs ys : ι → ℝ) (v x₁ x₂ : ℝ)
    (hv : 0 < v) (hoff : ∀ k ∈ F, ys k ≠ 0) :
    ∀ k ∈ F, ∀ ψ : ℝ,
      xs k - x₁ = planarDist (xs k) (ys k) x₁ 0 * Real.cos ψ →
      ys k = planarDist (xs k) (ys k) x₁ 0 * Real.sin ψ →
      deriv (pointScatterPhase v x₁ x₂ (xs k) (ys k)) (ψ + Real.pi / 2) = 0 ∧
      pointScatterPhase v x₁ x₂ (xs k) (ys k) (ψ + Real.pi / 2) =
        (planarDist (xs k) (ys k) x₁ 0 + planarDist (xs k) (ys k) x₂ 0) / v ∧
      |x₂ - x₁| / v < pointScatterPhase v x₁ x₂ (xs k) (ys k) (ψ + Real.pi / 2) := by
  intro k hk ψ hpx hpy
  have hst := pointScatterPhase_stationary_at_angle (v := v) (x₂ := x₂) hpx hpy
  refine ⟨hst.2.1, hst.2.2, ?_⟩
  rw [hst.2.2]
  exact ballistic_lt_pointScatterPhase_stationary hv (hoff k hk) x₁ x₂ (xs k)

/-! ### 4. Source–Medium Ambiguity and Apparent Velocity-Shift Fallacy (Section 3) -/

private lemma midpoint_scatter_geometry {v x₁ x₂ τ : ℝ}
    (hv : 0 < v) (hx : x₁ < x₂) (hτ : (x₂ - x₁) / v < τ) :
    let xₘ := (x₁ + x₂) / 2
    let yₛ := (1 / 2) * Real.sqrt ((v * τ) ^ 2 - (x₂ - x₁) ^ 2)
    0 < yₛ ∧
      planarDist xₘ yₛ x₁ 0 = v * τ / 2 ∧
      planarDist xₘ yₛ x₂ 0 = v * τ / 2 ∧
      ∃ ψ : ℝ,
        xₘ - x₁ = planarDist xₘ yₛ x₁ 0 * Real.cos ψ ∧
        yₛ = planarDist xₘ yₛ x₁ 0 * Real.sin ψ := by
  intro xₘ yₛ
  have hL_pos : 0 < x₂ - x₁ := sub_pos.mpr hx
  have hvτ_gt : x₂ - x₁ < v * τ := (div_lt_iff₀' hv).mp hτ
  have hvτ_pos : 0 < v * τ := hL_pos.trans hvτ_gt
  have hrad_pos : 0 < (v * τ) ^ 2 - (x₂ - x₁) ^ 2 := by nlinarith
  have hy_pos : 0 < yₛ := by
    dsimp [yₛ]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hrad_pos)
  have hysq : yₛ ^ 2 = (1 / 4) * ((v * τ) ^ 2 - (x₂ - x₁) ^ 2) := by
    dsimp [yₛ]
    rw [mul_pow, Real.sq_sqrt hrad_pos.le]
    ring
  have hd1 : planarDist xₘ yₛ x₁ 0 = v * τ / 2 := by
    rw [planarDist_apply]
    have hsq : (x₁ - xₘ) ^ 2 + (0 - yₛ) ^ 2 = (v * τ / 2) ^ 2 := by
      have hsub : x₁ - xₘ = -(x₂ - x₁) / 2 := by dsimp [xₘ]; ring
      rw [hsub, zero_sub, neg_sq, hysq]
      ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hd2 : planarDist xₘ yₛ x₂ 0 = v * τ / 2 := by
    rw [planarDist_apply]
    have hsq : (x₂ - xₘ) ^ 2 + (0 - yₛ) ^ 2 = (v * τ / 2) ^ 2 := by
      have hsub : x₂ - xₘ = (x₂ - x₁) / 2 := by dsimp [xₘ]; ring
      rw [hsub, zero_sub, neg_sq, hysq]
      ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hd1_pos : 0 < planarDist xₘ yₛ x₁ 0 := by rw [hd1]; positivity
  let c := (xₘ - x₁) / planarDist xₘ yₛ x₁ 0
  have hxm_pos : 0 < xₘ - x₁ := by dsimp [xₘ]; linarith
  have hc_nonneg : 0 ≤ c := div_nonneg hxm_pos.le hd1_pos.le
  have hc_le_one : c ≤ 1 := by
    dsimp [c]
    rw [div_le_one hd1_pos, hd1]
    dsimp [xₘ]
    linarith
  refine ⟨hy_pos, hd1, hd2, Real.arccos c, ?_, ?_⟩
  · rw [Real.cos_arccos (by linarith) hc_le_one]
    dsimp [c]
    field_simp [hd1_pos.ne']
  · rw [Real.sin_arccos]
    have hfrac : 1 - c ^ 2 = (yₛ / planarDist xₘ yₛ x₁ 0) ^ 2 := by
      dsimp [c]
      rw [hd1]
      have hdiv_sq :
          ((xₘ - x₁) / (v * τ / 2)) ^ 2 = ((x₂ - x₁) / 2) ^ 2 / (v * τ / 2) ^ 2 := by
        dsimp [xₘ]
        ring
      rw [hdiv_sq, div_pow, div_pow, div_pow, hysq]
      field_simp [mul_ne_zero_iff.mp hvτ_pos.ne']
      ring
    rw [hfrac, Real.sqrt_sq (div_nonneg hy_pos.le hd1_pos.le)]
    field_simp [hd1_pos.ne']

private lemma hyperbolic_scatter_geometry {v x₁ x₂ τ : ℝ}
    (hv : 0 < v) (hx : x₁ < x₂) (hτ : |τ| < (x₂ - x₁) / v) :
    let L := x₂ - x₁
    let δ := v * τ
    let xₛ := (x₁ + x₂) / 2 - δ
    let yₛ := Real.sqrt ((3 / 4) * (L ^ 2 - δ ^ 2))
    0 < yₛ ∧
      planarDist xₛ yₛ x₂ 0 = L + δ / 2 ∧
      planarDist xₛ yₛ x₁ 0 = L - δ / 2 := by
  intro L δ xₛ yₛ
  have hδ_lt : |δ| < L := by
    dsimp [δ, L]
    rw [abs_mul, abs_of_pos hv]
    exact (lt_div_iff₀' hv).mp hτ
  have hδ_bounds : -L < δ ∧ δ < L := abs_lt.mp hδ_lt
  have hrad_pos : 0 < (3 / 4 : ℝ) * (L ^ 2 - δ ^ 2) := by
    have : 0 < L ^ 2 - δ ^ 2 := by nlinarith
    linarith
  have hy_pos : 0 < yₛ := Real.sqrt_pos.mpr hrad_pos
  have hysq : yₛ ^ 2 = (3 / 4 : ℝ) * (L ^ 2 - δ ^ 2) := Real.sq_sqrt hrad_pos.le
  have hd2 : planarDist xₛ yₛ x₂ 0 = L + δ / 2 := by
    rw [planarDist_apply]
    have hx2_eq : x₂ - xₛ = L / 2 + δ := by dsimp [xₛ, L]; ring
    have hsq : (x₂ - xₛ) ^ 2 + (0 - yₛ) ^ 2 = (L + δ / 2) ^ 2 := by
      rw [hx2_eq, zero_sub, neg_sq, hysq]
      ring
    exact (by rw [hsq, Real.sqrt_sq (by linarith)])
  have hd1 : planarDist xₛ yₛ x₁ 0 = L - δ / 2 := by
    rw [planarDist_apply]
    have hx1_eq : x₁ - xₛ = -L / 2 + δ := by dsimp [xₛ, L]; ring
    have hsq : (x₁ - xₛ) ^ 2 + (0 - yₛ) ^ 2 = (L - δ / 2) ^ 2 := by
      rw [hx1_eq, zero_sub, neg_sq, hysq]
      ring
    exact (by rw [hsq, Real.sqrt_sq (by linarith)])
  exact ⟨hy_pos, hd2, hd1⟩

/-- Full source–medium non-uniqueness theorem (Section 3, `fig:GFneqXCF`): for any homogeneous
velocity `v > 0`, receivers `x₁ < x₂`, and positive amplitude `β > 0`:
1. For any prescribed causal post-ballistic arrival lag `τ > (x₂ - x₁) / v`, a correlated
   primary noise source (`t_c > 0`, `.posSame`) in a **homogeneous** medium, an uncorrelated
   primary source with a single off-axis point scatterer `(xₛ, yₛ)` (`yₛ > 0`), and an
   uncorrelated primary source with a horizontal planar reflector (`α = 0`, `H > 0`) all yield
   the exact same stationary arrival lag `τ` and non-vanishing complex Fourier XCF amplitude.
2. For any prescribed precursory lag `|τ| < (x₂ - x₁) / v`, both a correlated primary source
   (`t_c > 0`, `.negSame`) in a **homogeneous** medium and an uncorrelated primary source with
   a single off-axis point scatterer (`yₛ > 0`) via its all-angle stationary cross-talk
   `scatterCrossTalkPhase` yield the exact same stationary arrival lag `τ` and complex Fourier
   XCF amplitude. -/
theorem source_medium_ambiguity (v x₁ x₂ τ β : ℝ)
    (hv : 0 < v) (hx : x₁ < x₂) (hβ : 0 < β) :
    ((x₂ - x₁) / v < τ →
      ∃ (tc xₛ yₛ θₛ H : ℝ),
        0 < tc ∧ 0 < yₛ ∧
        0 < receiverHeight x₁ 0 H ∧ 0 < receiverHeight x₂ 0 H ∧
        let θₚ := stationaryAngle x₁ x₂ 0 (receiverHeight x₁ 0 H) (receiverHeight x₂ 0 H)
        correlatedStationaryPhase .posSame v x₁ x₂ tc = τ ∧
        deriv (pointScatterPhase v x₁ x₂ xₛ yₛ) θₛ = 0 ∧
        pointScatterPhase v x₁ x₂ xₛ yₛ θₛ = τ ∧
        deriv (planarPhase v x₁ x₂ 0 (receiverHeight x₁ 0 H) (receiverHeight x₂ 0 H)) θₚ = 0 ∧
        planarPhase v x₁ x₂ 0 (receiverHeight x₁ 0 H) (receiverHeight x₂ 0 H) θₚ = τ ∧
        ∀ ω t τ_lag : ℝ,
          let fxcf := (β : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))
          0 < ‖fxcf‖ ∧ ‖fxcf‖ = β ∧
          singleScatterCrossCorr ({0} : Finset ℕ) (fun _ ↦ (1 : ℂ)) (β : ℂ) ω
              (correlatedStationaryPhase .posSame v x₁ x₂ tc) = fxcf ∧
          singleScatterCrossCorr ({0} : Finset ℕ) (fun _ ↦ (1 : ℂ)) (β : ℂ) ω
              (pointScatterPhase v x₁ x₂ xₛ yₛ θₛ) = fxcf ∧
          singleScatterCrossCorr ({0} : Finset ℕ) (fun _ ↦ (1 : ℂ)) (β : ℂ) ω
              (planarPhase v x₁ x₂ 0 (receiverHeight x₁ 0 H) (receiverHeight x₂ 0 H) θₚ) =
            fxcf ∧
          starRingEnd ℂ (primPlaneWave ω v x₁ 0 (Real.pi / 2) t) *
              ((β : ℂ) * primPlaneWave ω v x₂ 0 (Real.pi / 2) (t + τ_lag - tc)) =
            (β : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * ↑(τ_lag - τ)) ∧
          starRingEnd ℂ (primPlaneWave ω v x₁ 0 θₛ t) *
              sctCircularWave (β : ℂ) ω v xₛ yₛ x₂ 0 θₛ (t + τ_lag) =
            (β : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * ↑(τ_lag - τ)) ∧
          starRingEnd ℂ (Complex.exp (-Complex.I * (ω : ℂ) *
                ↑(t - planarPrimTime v θₚ (vec2 x₁ 0)))) *
              planarReflWave (β : ℂ) ω v 0 H θₚ (t + τ_lag) (vec2 x₂ 0) =
            (β : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * ↑(τ_lag - τ))) ∧
    (|τ| < (x₂ - x₁) / v →
      ∃ (tc xₛ yₛ : ℝ),
        0 < tc ∧ 0 < yₛ ∧
        correlatedStationaryPhase .negSame v x₁ x₂ tc = τ ∧
        (∀ θ : ℝ,
          deriv (scatterCrossTalkPhase v x₁ x₂ xₛ yₛ) θ = 0 ∧
          scatterCrossTalkPhase v x₁ x₂ xₛ yₛ θ = τ) ∧
        ∀ θ ω t τ_lag : ℝ,
          let fxcf := (β : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))
          let α_ps : ℂ := ((Real.sqrt β : ℝ) : ℂ)
          singleScatterCrossCorr ({0} : Finset ℕ) (fun _ ↦ (1 : ℂ)) (β : ℂ) ω
              (correlatedStationaryPhase .negSame v x₁ x₂ tc) = fxcf ∧
          singleScatterCrossCorr ({0} : Finset ℕ) (fun _ ↦ (1 : ℂ)) (β : ℂ) ω
              (scatterCrossTalkPhase v x₁ x₂ xₛ yₛ θ) = fxcf ∧
          starRingEnd ℂ (primPlaneWave ω v x₁ 0 (-(Real.pi / 2)) t) *
              ((β : ℂ) * primPlaneWave ω v x₂ 0 (-(Real.pi / 2)) (t + τ_lag - tc)) =
            (β : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * ↑(τ_lag - τ)) ∧
          starRingEnd ℂ (sctCircularWave α_ps ω v xₛ yₛ x₁ 0 θ t) *
              sctCircularWave α_ps ω v xₛ yₛ x₂ 0 θ (t + τ_lag) =
            (β : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * ↑(τ_lag - τ))) := by
  have hnorm_sum : ((∑ _t ∈ ({0} : Finset ℕ), ‖(1 : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by simp
  constructor
  · intro hτ
    let tc := τ - (x₂ - x₁) / v
    let xₘ := (x₁ + x₂) / 2
    let yₛ := (1 / 2) * Real.sqrt ((v * τ) ^ 2 - (x₂ - x₁) ^ 2)
    obtain ⟨hy_pos, hd1, hd2, ψ, hpx, hpy⟩ := midpoint_scatter_geometry hv hx hτ
    have htc_pos : 0 < tc := sub_pos.mpr hτ
    have hcs_lag : correlatedStationaryPhase .posSame v x₁ x₂ tc = τ := by
      rw [correlatedStationaryPhase_posSame]
      dsimp [tc]
      ring
    have hpt := pointScatterPhase_stationary_at_angle (v := v) (x₂ := x₂) hpx hpy
    have hpt_lag : pointScatterPhase v x₁ x₂ xₘ yₛ (ψ + Real.pi / 2) = τ := by
      rw [hpt.2.2, hd1, hd2]
      field_simp [hv.ne']
      ring
    have hh1 : 0 < receiverHeight x₁ 0 yₛ := by
      rw [receiverHeight_apply, Real.sin_zero, mul_zero, zero_add]
      exact hy_pos
    have hh2 : 0 < receiverHeight x₂ 0 yₛ := by
      rw [receiverHeight_apply, Real.sin_zero, mul_zero, zero_add]
      exact hy_pos
    let θₚ := stationaryAngle x₁ x₂ 0 (receiverHeight x₁ 0 yₛ) (receiverHeight x₂ 0 yₛ)
    have hpl_stat :
        deriv (planarPhase v x₁ x₂ 0 (receiverHeight x₁ 0 yₛ) (receiverHeight x₂ 0 yₛ)) θₚ = 0 :=
      (planarPhase_stationary_iff_eq hv.ne' (add_pos hh1 hh2).ne' x₁ x₂ 0
        (stationaryAngle_mem_Ioo x₁ x₂ 0 _ _)).mpr rfl
    have hpl_at := planarPhase_at_stationary_eq hv.ne' hh1.le hh2.le (add_pos hh1 hh2)
    have hvτ_pos : 0 < v * τ := mul_pos hv ((div_pos (sub_pos.mpr hx) hv).trans hτ)
    have hrad_pos : 0 < (v * τ) ^ 2 - (x₂ - x₁) ^ 2 := by
      have : x₂ - x₁ < v * τ := (div_lt_iff₀' hv).mp hτ
      have : 0 < x₂ - x₁ := sub_pos.mpr hx
      nlinarith
    have hpl_dist : dist (vec2 x₂ 0) (mirrorReceiver1 x₁ 0 yₛ) = v * τ := by
      rw [dist_receiver2_mirrorReceiver1, planarStationary_sq_diff]
      simp only [receiverHeight_apply, Real.sin_zero, mul_zero, zero_add]
      have hysq : 4 * yₛ * yₛ = (v * τ) ^ 2 - (x₂ - x₁) ^ 2 := by
        dsimp [yₛ]
        calc
          4 * ((1 / 2) * Real.sqrt ((v * τ) ^ 2 - (x₂ - x₁) ^ 2)) *
              ((1 / 2) * Real.sqrt ((v * τ) ^ 2 - (x₂ - x₁) ^ 2))
            = (Real.sqrt ((v * τ) ^ 2 - (x₂ - x₁) ^ 2)) ^ 2 := by ring
          _ = (v * τ) ^ 2 - (x₂ - x₁) ^ 2 := Real.sq_sqrt hrad_pos.le
      rw [hysq, show (x₂ - x₁) ^ 2 + ((v * τ) ^ 2 - (x₂ - x₁) ^ 2) = (v * τ) ^ 2 by ring,
        Real.sqrt_sq hvτ_pos.le]
    have hpl_lag :
        planarPhase v x₁ x₂ 0 (receiverHeight x₁ 0 yₛ) (receiverHeight x₂ 0 yₛ) θₚ = τ := by
      change planarPhase v x₁ x₂ 0 (receiverHeight x₁ 0 yₛ) (receiverHeight x₂ 0 yₛ)
          (stationaryAngle x₁ x₂ 0 (receiverHeight x₁ 0 yₛ) (receiverHeight x₂ 0 yₛ)) = τ
      rw [hpl_at.2.2.1, hpl_dist]
      field_simp [hv.ne']
    refine ⟨tc, xₘ, yₛ, ψ + Real.pi / 2, yₛ, htc_pos, hy_pos, hh1, hh2,
      hcs_lag, hpt.2.1, hpt_lag, hpl_stat, hpl_lag, fun ω t τ_lag ↦ ?_⟩
    intro fxcf
    have hnorm_eq : ‖fxcf‖ = β := by
      dsimp [fxcf]
      rw [norm_mul, mul_assoc, ← Complex.ofReal_mul, norm_exp_neg_I_mul, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hβ.le]
    refine ⟨hnorm_eq ▸ hβ, hnorm_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [singleScatterCrossCorr_factor, hnorm_sum, mul_one, hcs_lag]
    · rw [singleScatterCrossCorr_factor, hnorm_sum, mul_one, hpt_lag]
    · rw [singleScatterCrossCorr_factor, hnorm_sum, mul_one, hpl_lag]
    · rw [primPlaneWave_xAxis, primPlaneWave_xAxis, Real.sin_pi_div_two, mul_one, mul_one,
        ← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      have htc_eq : τ = tc + (x₂ - x₁) / v := by dsimp [tc]; ring
      rw [htc_eq]
      push_cast
      ring
    · rw [primSctCorr_eq, hpt_lag]
    · rw [planarReflCorr_eq, hpl_lag]
  · intro hτ
    let tc := τ + (x₂ - x₁) / v
    let L := x₂ - x₁
    let δ := v * τ
    let xₛ := (x₁ + x₂) / 2 - δ
    let yₛ := Real.sqrt ((3 / 4) * (L ^ 2 - δ ^ 2))
    obtain ⟨hy_pos, hd2, hd1⟩ := hyperbolic_scatter_geometry hv hx hτ
    have hτ_bounds : -((x₂ - x₁) / v) < τ := (abs_lt.mp hτ).1
    have htc_pos : 0 < tc := by dsimp [tc]; linarith
    have hcs_lag : correlatedStationaryPhase .negSame v x₁ x₂ tc = τ := by
      rw [correlatedStationaryPhase_negSame]
      dsimp [tc]
      ring
    have hxt_lag : ∀ θ : ℝ, scatterCrossTalkPhase v x₁ x₂ xₛ yₛ θ = τ := fun θ ↦ by
      rw [scatterCrossTalkPhase_eq, hd2, hd1]
      field_simp [hv.ne']
      ring
    refine ⟨tc, xₛ, yₛ, htc_pos, hy_pos, hcs_lag, fun θ ↦
      ⟨(hasDerivAt_scatterCrossTalkPhase v x₁ x₂ xₛ yₛ θ).deriv, hxt_lag θ⟩,
      fun θ ω t τ_lag ↦ ?_⟩
    intro fxcf α_ps
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [singleScatterCrossCorr_factor, hnorm_sum, mul_one, hcs_lag]
    · rw [singleScatterCrossCorr_factor, hnorm_sum, mul_one, hxt_lag θ]
    · rw [primPlaneWave_xAxis, primPlaneWave_xAxis, Real.sin_neg, Real.sin_pi_div_two,
        ← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      have htc_eq : τ = tc - (x₂ - x₁) / v := by dsimp [tc]; ring
      rw [htc_eq]
      push_cast
      ring
    · rw [sctCrossTalkCorr_eq, hxt_lag θ]
      have hα_sq : ((‖α_ps‖ ^ 2 : ℝ) : ℂ) = (β : ℂ) := by
        dsimp [α_ps]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg β), Real.sq_sqrt hβ.le]
      rw [hα_sq]

/-- Apparent velocity-shift fallacy (Section 3, line 481, `fig:srcshift`): when the homogeneous
medium velocity `v` stays constant (`Δv = 0`) and only the source correlation lag changes from
`t_c` to `t_c + Δt_c`, the ballistic lags remain strictly invariant (`0` shift) while every
correlated-source non-ballistic branch shifts by `Δτ = Δt_c` (relative shift `Δt_c / τ`),
causing naive coda-velocity inversion `v * τ / (τ + Δt_c)` to report a spurious velocity change
even though `Δv = 0`. -/
theorem apparent_shift_from_source_time_shift
    (b : CorrelatedAngleBranch) (v x₁ x₂ tc Δtc : ℝ) :
    (sameSourcePhase v x₁ x₂ (Real.pi / 2) - sameSourcePhase v x₁ x₂ (Real.pi / 2) = 0 ∧
      sameSourcePhase v x₁ x₂ (-(Real.pi / 2)) -
        sameSourcePhase v x₁ x₂ (-(Real.pi / 2)) = 0) ∧
    correlatedStationaryPhase b v x₁ x₂ (tc + Δtc) -
      correlatedStationaryPhase b v x₁ x₂ tc = Δtc ∧
    (correlatedStationaryPhase b v x₁ x₂ tc ≠ 0 →
      (correlatedStationaryPhase b v x₁ x₂ (tc + Δtc) -
          correlatedStationaryPhase b v x₁ x₂ tc) /
        correlatedStationaryPhase b v x₁ x₂ tc =
        Δtc / correlatedStationaryPhase b v x₁ x₂ tc) ∧
    (v ≠ 0 → Δtc ≠ 0 →
      let τ := correlatedStationaryPhase b v x₁ x₂ tc
      τ ≠ 0 → τ + Δtc ≠ 0 → v * τ / (τ + Δtc) ≠ v) := by
  have hshift :
      correlatedStationaryPhase b v x₁ x₂ (tc + Δtc) -
        correlatedStationaryPhase b v x₁ x₂ tc = Δtc := by
    cases b <;> simp
  refine ⟨⟨sub_self _, sub_self _⟩, hshift, fun hτ ↦ by rw [hshift], ?_⟩
  intro hv hΔ τ _hτ hsum heq
  have hmul : v * τ = v * (τ + Δtc) := (div_eq_iff hsum).mp heq
  have : v * Δtc = 0 := by linarith
  exact (mul_eq_zero.mp this).elim hv hΔ

/-- Deterministic velocity-ratio recovery once external source correlation is ruled out
(`t_c = 0`, Section 3, lines 453, 484): for single point scattering or planar-interface
reflection at fixed geometry across two positive medium velocities `v₁, v₂ > 0`, the travel-time
ratio satisfies `τ₁ / τ₂ = v₂ / v₁`; conversely, any nonzero source correlation lag `t_c ≠ 0`
breaks `τ₁ / τ₂ = v₂ / v₁` whenever `v₁ ≠ v₂`. -/
theorem velocity_ratio_from_scattered_lag_when_uncorrelated
    (v₁ v₂ D tc : ℝ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hD : 0 < D) :
    (tc = 0 →
      (tc + D / v₁) / (tc + D / v₂) = v₂ / v₁ ∧
      ((tc + D / v₁) - (tc + D / v₂)) / (tc + D / v₂) = (v₂ - v₁) / v₁) ∧
    (tc ≠ 0 → v₁ ≠ v₂ → tc + D / v₂ ≠ 0 →
      (tc + D / v₁) / (tc + D / v₂) ≠ v₂ / v₁) := by
  refine ⟨fun htc ↦ ?_, fun htc hv_ne hden heq ↦ ?_⟩
  · subst htc
    have h1 : (0 + D / v₁) / (0 + D / v₂) = v₂ / v₁ := by
      field_simp [hv₁.ne', hv₂.ne', hD.ne']
      ring
    have h2 : ((0 + D / v₁) - (0 + D / v₂)) / (0 + D / v₂) = (v₂ - v₁) / v₁ := by
      field_simp [hv₁.ne', hv₂.ne', hD.ne']
      ring
    exact ⟨h1, h2⟩
  · have hcross : (tc + D / v₁) * v₁ = v₂ * (tc + D / v₂) := by
      have := (div_eq_div_iff hden hv₁.ne').mp heq
      linarith
    have hsimp : tc * v₁ + D = v₂ * tc + D := by
      calc
        tc * v₁ + D = (tc + D / v₁) * v₁ := by field_simp [hv₁.ne']
        _ = v₂ * (tc + D / v₂) := hcross
        _ = v₂ * tc + D := by field_simp [hv₂.ne']
    have hmul : (v₁ - v₂) * tc = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hdiff | htc0
    · exact hv_ne (sub_eq_zero.mp hdiff)
    · exact htc htc0

/-- Instantiation of `velocity_ratio_from_scattered_lag_when_uncorrelated` for single point
scattering (`PointScatter`) and planar-interface reflection (`PlanarInterface`) when `t_c = 0`. -/
theorem scattering_velocity_ratio_recovery
    (v₁ v₂ x₁ x₂ xₛ yₛ ψ α H : ℝ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hy : yₛ ≠ 0) (hpx : xₛ - x₁ = planarDist xₛ yₛ x₁ 0 * Real.cos ψ)
    (hpy : yₛ = planarDist xₛ yₛ x₁ 0 * Real.sin ψ)
    (hh₁ : 0 < receiverHeight x₁ α H) (hh₂ : 0 < receiverHeight x₂ α H) :
    let τ₁_ps := pointScatterPhase v₁ x₁ x₂ xₛ yₛ (ψ + Real.pi / 2)
    let τ₂_ps := pointScatterPhase v₂ x₁ x₂ xₛ yₛ (ψ + Real.pi / 2)
    let h1 := receiverHeight x₁ α H
    let h2 := receiverHeight x₂ α H
    let θₚ := stationaryAngle x₁ x₂ α h1 h2
    let τ₁_pl := planarPhase v₁ x₁ x₂ α h1 h2 θₚ
    let τ₂_pl := planarPhase v₂ x₁ x₂ α h1 h2 θₚ
    (0 < τ₁_ps ∧ 0 < τ₂_ps ∧ τ₁_ps / τ₂_ps = v₂ / v₁) ∧
    (0 < τ₁_pl ∧ 0 < τ₂_pl ∧ τ₁_pl / τ₂_pl = v₂ / v₁) := by
  have hps1 := pointScatterPhase_stationary_at_angle (v := v₁) (x₂ := x₂) hpx hpy
  have hps2 := pointScatterPhase_stationary_at_angle (v := v₂) (x₂ := x₂) hpx hpy
  have hD_ps_pos : 0 < planarDist xₛ yₛ x₁ 0 + planarDist xₛ yₛ x₂ 0 := by
    have hlt := ballistic_lt_pointScatterPhase_stationary hv₁ hy x₁ x₂ xₛ
    have hnonneg : 0 ≤ |x₂ - x₁| / v₁ := div_nonneg (abs_nonneg _) hv₁.le
    exact (div_pos_iff.mp (hnonneg.trans_lt hlt)).elim
      (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_lt.mpr hv₁.le))
  have hrec_ps :=
    (velocity_ratio_from_scattered_lag_when_uncorrelated v₁ v₂ _ 0 hv₁ hv₂ hD_ps_pos).1 rfl
  have hpl1 := planarPhase_at_stationary_eq hv₁.ne' hh₁.le hh₂.le (add_pos hh₁ hh₂)
  have hpl2 := planarPhase_at_stationary_eq hv₂.ne' hh₁.le hh₂.le (add_pos hh₁ hh₂)
  have hD_pl_pos :
      0 < dist (specularPoint x₁ x₂ α H) (vec2 x₁ 0) +
        dist (vec2 x₂ 0) (specularPoint x₁ x₂ α H) := by
    have hlt := ballistic_lt_planarStationaryLag hv₁ hh₁ hh₂
    have hnonneg : 0 ≤ |x₂ - x₁| / v₁ := div_nonneg (abs_nonneg _) hv₁.le
    exact (div_pos_iff.mp (hnonneg.trans_lt hlt)).elim
      (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_lt.mpr hv₁.le))
  have hrec_pl :=
    (velocity_ratio_from_scattered_lag_when_uncorrelated v₁ v₂ _ 0 hv₁ hv₂ hD_pl_pos).1 rfl
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hps1.2.2]
    exact div_pos hD_ps_pos hv₁
  · rw [hps2.2.2]
    exact div_pos hD_ps_pos hv₂
  · rw [hps1.2.2, hps2.2.2]
    simpa only [zero_add] using hrec_ps.1
  · rw [hpl1.2.1]
    exact div_pos hD_pl_pos hv₁
  · rw [hpl2.2.1]
    exact div_pos hD_pl_pos hv₂
  · rw [hpl1.2.1, hpl2.2.1]
    simpa only [zero_add] using hrec_pl.1

end

end Papers.arxiv_2403_07167

end
