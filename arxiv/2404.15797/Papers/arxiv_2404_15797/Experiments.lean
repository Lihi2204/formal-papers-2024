module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Petrocchi, Matthias K. Scharrer,
   Franz Pichler, and Stefan Volkwein, "Optimal Experimental Design for Large-Scale Inverse
   Problems via Multi-PDE-constrained Optimization", arXiv:2404.15797,
   https://arxiv.org/abs/2404.15797. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and properties translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Papers.arxiv_2404_15797.InformationCriterion
public import Papers.arxiv_2404_15797.ParameterEstimation
public import Papers.arxiv_2404_15797.SingleParticleModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Experimental Design Schedules, Error Metrics, and End-to-End SPM–OED Witness (`arXiv:2404.15797`)

Formalization of Sections 2.5, 3.1, 3.2, and 3.3 of Andrea Petrocchi, Matthias K. Scharrer,
Franz Pichler, and Stefan Volkwein, *Optimal Experimental Design for Large-Scale Inverse Problems
via Multi-PDE-constrained Optimization* (`arXiv:2404.15797`,
`main.tex`, lines 450–683), together with a closed-form
Karthikeyan–Sikha–White exchange-current evaluation and an end-to-end witness coupling
`SingleParticleModel`, `InformationCriterion`, and `ParameterEstimation` in `namespace
Papers.«arxiv-2404.15797»`.

## Main declarations

- **Initial alternating input & $L^2$ energy**:
  `Papers.«arxiv-2404.15797».stepCurrent_zero`, `Papers.«arxiv-2404.15797».initialAlternatingInput`,
  `Papers.«arxiv-2404.15797».initialAlternatingInput_def`,
  `Papers.«arxiv-2404.15797».initialAlternatingInput_mem_admissibleInputBox`,
  `Papers.«arxiv-2404.15797».stepDuration_initialAlternatingInput`,
  `Papers.«arxiv-2404.15797».sqNorm_initialAlternatingInput`,
  `Papers.«arxiv-2404.15797».sq_integral_stepCurrent_initialAlternatingInput`,
  `Papers.«arxiv-2404.15797».eLpNorm_stepCurrent_initialAlternatingInput`.
- **Concatenated input schedule & boundary voltage continuity**:
  `Papers.«arxiv-2404.15797».concatIntervalDuration`,
  `Papers.«arxiv-2404.15797».concatIntervalDuration_def`,
  `Papers.«arxiv-2404.15797».concatIntervalDuration_paper`,
  `Papers.«arxiv-2404.15797».concatTotalTime`,
  `Papers.«arxiv-2404.15797».concatTotalTime_def`,
  `Papers.«arxiv-2404.15797».concatTotalTime_eq_mul_concatIntervalDuration`,
  `Papers.«arxiv-2404.15797».concatTotalTime_paper`,
  `Papers.«arxiv-2404.15797».concatTotalTime_paper_minutes`,
  `Papers.«arxiv-2404.15797».concatInitialVoltages`,
  `Papers.«arxiv-2404.15797».sum_sub_concatInitialVoltages`,
  `Papers.«arxiv-2404.15797».concatInitialVoltages_mem_of_mapsTo`.
- **Relative error metrics & real-data benchmark table**:
  `Papers.«arxiv-2404.15797».paramRelError`, `Papers.«arxiv-2404.15797».paramRelError_def`,
  `Papers.«arxiv-2404.15797».paramRelError_nonneg`,
  `Papers.«arxiv-2404.15797».paramRelError_eq_zero_iff`,
  `Papers.«arxiv-2404.15797».paramRelError_le_of_dist_le`,
  `Papers.«arxiv-2404.15797».voltageRelError`, `Papers.«arxiv-2404.15797».voltageRelError_def`,
  `Papers.«arxiv-2404.15797».voltageRelError_eq_zero_iff`,
  `Papers.«arxiv-2404.15797».voltageRelError_eq_neg_relResidual`,
  `Papers.«arxiv-2404.15797».sum_sq_voltageRelError_eq_leastSquaresObj`,
  `Papers.«arxiv-2404.15797».ExperimentalRunMetrics`, `Papers.«arxiv-2404.15797».realDataTestTable`,
  `Papers.«arxiv-2404.15797».realDataTestTable_def`,
  `Papers.«arxiv-2404.15797».realDataTestTable_zero_experimentTimeSec_eq`,
  `Papers.«arxiv-2404.15797».realDataTestTable_two_experimentTimeSec_eq`,
  `Papers.«arxiv-2404.15797».realDataTestTable_four_mul_three_lt_one`,
  `Papers.«arxiv-2404.15797».realDataTestTable_full_vs_cut`.
- **Closed-form exchange current & end-to-end SPM–OED witness**:
  `Papers.«arxiv-2404.15797».integral_redlichKisterTerm`,
  `Papers.«arxiv-2404.15797».exchangeCurrent_eq_closedForm`,
  `Papers.«arxiv-2404.15797».spmNominalMu`, `Papers.«arxiv-2404.15797».spmParamLower`,
  `Papers.«arxiv-2404.15797».spmParamUpper`,
  `Papers.«arxiv-2404.15797».spmParamsWithOhmicOffset`,
  `Papers.«arxiv-2404.15797».spmParamsWithOhmicOffset_nominal`,
  `Papers.«arxiv-2404.15797».spmStepVoltage`,
  `Papers.«arxiv-2404.15797».spmStepVoltage_eq_spmParamsWithOhmicOffset`,
  `Papers.«arxiv-2404.15797».spmSensitivity`, `Papers.«arxiv-2404.15797».spmSampleTimes`,
  `Papers.«arxiv-2404.15797».spmDiscreteVs`, `Papers.«arxiv-2404.15797».spmDiscreteWs`,
  `Papers.«arxiv-2404.15797».spm_oed_initialAlternatingInput_witness`.

## Source correspondence

- `main.tex` (`\label{Section:2.5}`, `\label{Section:3.1}`,
  `\label{Section:3.2}`, `\label{Section:3.3}`, lines 450–683):
  - Concatenated jump-and-rest framework and initial-voltage boundary chaining
    (`\label{Section:2.5}`, lines 450–467; `\label{Section:3.2}`, lines 542–559):
    `Papers.«arxiv-2404.15797».concatIntervalDuration`, `Papers.«arxiv-2404.15797».concatTotalTime`,
    `Papers.«arxiv-2404.15797».concatTotalTime_paper`,
    `Papers.«arxiv-2404.15797».concatTotalTime_paper_minutes`,
    `Papers.«arxiv-2404.15797».concatInitialVoltages`,
    `Papers.«arxiv-2404.15797».sum_sub_concatInitialVoltages`.
  - First input design with 24 jumps and initial alternating input
    `\eqref{3.3:adaptive_initial_input}` (`\label{Section:3.1}`, lines 490–495):
    `Papers.«arxiv-2404.15797».initialAlternatingInput`,
    `Papers.«arxiv-2404.15797».initialAlternatingInput_mem_admissibleInputBox`,
    `Papers.«arxiv-2404.15797».stepDuration_initialAlternatingInput`,
    `Papers.«arxiv-2404.15797».sqNorm_initialAlternatingInput`,
    `Papers.«arxiv-2404.15797».sq_integral_stepCurrent_initialAlternatingInput`,
    `Papers.«arxiv-2404.15797».eLpNorm_stepCurrent_initialAlternatingInput`.
  - Relative parameter estimation error (`\label{Section:3.1}`, line 523) and relative output
    voltage discrepancy (`\label{Section:3.3}`, lines 615–617):
    `Papers.«arxiv-2404.15797».paramRelError`, `Papers.«arxiv-2404.15797».voltageRelError`,
    `Papers.«arxiv-2404.15797».voltageRelError_eq_neg_relResidual`,
    `Papers.«arxiv-2404.15797».sum_sq_voltageRelError_eq_leastSquaresObj`.
  - Real battery data test configurations and runtime/sample counts
    (Tables `\ref{5:different_tests}` and `\ref{5:tests_results}`, lines 565–610, 628–683, 699):
    `Papers.«arxiv-2404.15797».ExperimentalRunMetrics`,
    `Papers.«arxiv-2404.15797».realDataTestTable`,
    `Papers.«arxiv-2404.15797».realDataTestTable_four_mul_three_lt_one`,
    `Papers.«arxiv-2404.15797».realDataTestTable_full_vs_cut`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Interval Matrix Topology

namespace Papers.arxiv_2404_15797

/-! ### 1. Initial Alternating Input and $L^2$ Energy -/

section InitialAlternatingInput

/-- The piecewise-constant current associated with the zero input vector vanishes everywhere. -/
@[simp, grind =]
theorem stepCurrent_zero (tf : ℝ) {nu : ℕ} (t : ℝ) :
    stepCurrent tf (0 : Fin (nu + 1) → ℝ) t = 0 := by
  rw [stepCurrent_def]; simp

/-- Initial alternating 25-dimensional input vector
`[-1, +1, -1, +1, ..., -1, +1, 3.7] : Fin 25 → ℝ` consisting of 24 unit-amplitude alternating
current steps followed by the initial voltage `3.7` V (`37 / 10`). -/
noncomputable def initialAlternatingInput : Fin 25 → ℝ :=
  fun j ↦ if (j : ℕ) < 24 then (if (j : ℕ) % 2 = 0 then -1 else 1) else 37 / 10

theorem initialAlternatingInput_def :
    initialAlternatingInput =
      fun j : Fin 25 ↦ if (j : ℕ) < 24 then (if (j : ℕ) % 2 = 0 then -1 else 1) else 37 / 10 := rfl

@[simp, grind =]
theorem initialAlternatingInput_last : initialAlternatingInput (Fin.last 24) = 37 / 10 := by
  simp [initialAlternatingInput_def]

/-- Evaluation of `initialAlternatingInput` on any of the 24 current-step coordinates
`j.castSucc`. -/
theorem initialAlternatingInput_castSucc (j : Fin 24) :
    initialAlternatingInput j.castSucc = if (j : ℕ) % 2 = 0 then -1 else 1 := by
  simp [initialAlternatingInput_def, j.isLt]

@[simp, grind =]
theorem initialAlternatingInput_castSucc_sq (j : Fin 24) :
    (initialAlternatingInput j.castSucc) ^ 2 = 1 := by
  rw [initialAlternatingInput_castSucc]; split_ifs <;> norm_num

/-- `initialAlternatingInput` belongs to the box-constrained admissible set
`admissibleInputBox 24`. -/
theorem initialAlternatingInput_mem_admissibleInputBox :
    initialAlternatingInput ∈ admissibleInputBox 24 := by
  rw [mem_admissibleInputBox_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [initialAlternatingInput_castSucc]; split_ifs <;> constructor <;> norm_num
  · rw [initialAlternatingInput_last]; constructor <;> norm_num

/-- On a 60-second horizon with 24 constant-current subintervals, each step has duration
`5 / 2` (`2.5` seconds). -/
theorem stepDuration_initialAlternatingInput : stepDuration 60 24 = 5 / 2 := by
  rw [stepDuration_def]; norm_num

/-- Squared Euclidean norm of `initialAlternatingInput` over all 25 entries (`24 + (37/10)^2`). -/
theorem sqNorm_initialAlternatingInput :
    ∑ j : Fin 25, (initialAlternatingInput j) ^ 2 = 3769 / 100 := by
  rw [Fin.sum_univ_castSucc]
  simp only [initialAlternatingInput_castSucc_sq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, initialAlternatingInput_last]
  norm_num

/-- Exact $L^2(0, 60)$ squared integral of the step current generated by
`initialAlternatingInput`. -/
theorem sq_integral_stepCurrent_initialAlternatingInput :
    ∫ t in (0 : ℝ)..60, (stepCurrent 60 initialAlternatingInput t) ^ 2 = 60 := by
  have hsub := sq_integral_stepCurrent_sub (by norm_num : (0 : ℝ) < 60) (by norm_num : 0 < 24)
    initialAlternatingInput 0
  simp only [stepCurrent_zero, sub_zero, Pi.zero_apply, initialAlternatingInput_castSucc_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsub
  rw [hsub, stepDuration_initialAlternatingInput]; norm_num

/-- Exact `MeasureTheory.eLpNorm` on `(0, 60)` of the step current generated by
`initialAlternatingInput`. -/
theorem eLpNorm_stepCurrent_initialAlternatingInput :
    MeasureTheory.eLpNorm (stepCurrent 60 initialAlternatingInput) 2
        (MeasureTheory.volume.restrict (Set.Ioo 0 60)) = ENNReal.ofReal (Real.sqrt 60) := by
  have hsub := eLpNorm_stepCurrent_sub_eq (by norm_num : (0 : ℝ) < 60) (by norm_num : 0 < 24)
    initialAlternatingInput 0
  simp only [stepCurrent_zero, sub_zero, Pi.zero_apply, initialAlternatingInput_castSucc_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsub
  have hfun : (fun t ↦ stepCurrent 60 initialAlternatingInput t) =
      stepCurrent 60 initialAlternatingInput := rfl
  rw [← hfun, hsub, stepDuration_initialAlternatingInput]; norm_num

end InitialAlternatingInput

/-! ### 2. Concatenated Input Schedule and Boundary Continuity -/

section ConcatenatedSchedule

/-- Duration `tJump + tRest` of a single jump-plus-rest block in a concatenated input schedule. -/
def concatIntervalDuration (tJump tRest : ℝ) : ℝ := tJump + tRest
theorem concatIntervalDuration_def (tJump tRest : ℝ) :
    concatIntervalDuration tJump tRest = tJump + tRest := rfl

@[simp, grind =]
theorem concatIntervalDuration_zero_right (tJump : ℝ) : concatIntervalDuration tJump 0 = tJump := by
  simp [concatIntervalDuration_def]

@[simp, grind =]
theorem concatIntervalDuration_zero_left (tRest : ℝ) : concatIntervalDuration 0 tRest = tRest := by
  simp [concatIntervalDuration_def]

/-- A 120-second jump phase followed by a 600-second rest phase lasts 720 seconds. -/
theorem concatIntervalDuration_paper : concatIntervalDuration 120 600 = 720 := by
  rw [concatIntervalDuration_def]; norm_num

/-- Total duration `(nIntervals : ℝ) * (tJump + tRest)` of `nIntervals` concatenated
jump-plus-rest blocks. -/
def concatTotalTime (nIntervals : ℕ) (tJump tRest : ℝ) : ℝ := (nIntervals : ℝ) * (tJump + tRest)
theorem concatTotalTime_def (nIntervals : ℕ) (tJump tRest : ℝ) :
    concatTotalTime nIntervals tJump tRest = (nIntervals : ℝ) * (tJump + tRest) := rfl

@[simp, grind =]
theorem concatTotalTime_zero (tJump tRest : ℝ) : concatTotalTime 0 tJump tRest = 0 := by
  simp [concatTotalTime_def]

@[simp, grind =]
theorem concatTotalTime_succ (nIntervals : ℕ) (tJump tRest : ℝ) :
    concatTotalTime (nIntervals + 1) tJump tRest =
      concatTotalTime nIntervals tJump tRest + concatIntervalDuration tJump tRest := by
  rw [concatTotalTime_def, concatTotalTime_def, concatIntervalDuration_def]; push_cast; ring

/-- `concatTotalTime` equals `nIntervals` times `concatIntervalDuration`. -/
theorem concatTotalTime_eq_mul_concatIntervalDuration (nIntervals : ℕ) (tJump tRest : ℝ) :
    concatTotalTime nIntervals tJump tRest =
      (nIntervals : ℝ) * concatIntervalDuration tJump tRest := rfl

/-- Nine concatenated blocks of 120-second jump and 600-second rest phases last 6,480 seconds. -/
theorem concatTotalTime_paper : concatTotalTime 9 120 600 = 6480 := by
  rw [concatTotalTime_def]; norm_num

/-- Expressed in minutes, nine concatenated 120-second jump and 600-second rest blocks last
108 minutes. -/
theorem concatTotalTime_paper_minutes : concatTotalTime 9 120 600 / 60 = 108 := by
  rw [concatTotalTime_paper]; norm_num

/-- Recursive sequence of interval starting voltages in the concatenated input design: interval `0`
starts at `v0`, and interval `k + 1` starts at the ending voltage `vEnd k` of interval `k`. -/
def concatInitialVoltages (v0 : ℝ) (vEnd : ℕ → ℝ → ℝ) : ℕ → ℝ
  | 0 => v0
  | k + 1 => vEnd k (concatInitialVoltages v0 vEnd k)

@[simp, grind =]
theorem concatInitialVoltages_zero (v0 : ℝ) (vEnd : ℕ → ℝ → ℝ) :
    concatInitialVoltages v0 vEnd 0 = v0 := rfl

@[simp, grind =]
theorem concatInitialVoltages_succ (v0 : ℝ) (vEnd : ℕ → ℝ → ℝ) (k : ℕ) :
    concatInitialVoltages v0 vEnd (k + 1) = vEnd k (concatInitialVoltages v0 vEnd k) := rfl

/-- Telescoping sum of single-interval voltage increments across `nIntervals` concatenated
intervals equals the net voltage change from `v0` to `concatInitialVoltages v0 vEnd nIntervals`. -/
theorem sum_sub_concatInitialVoltages (v0 : ℝ) (vEnd : ℕ → ℝ → ℝ) (nIntervals : ℕ) :
    ∑ k ∈ Finset.range nIntervals,
        (vEnd k (concatInitialVoltages v0 vEnd k) - concatInitialVoltages v0 vEnd k) =
      concatInitialVoltages v0 vEnd nIntervals - v0 := by
  induction nIntervals with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, concatInitialVoltages_succ]; ring

/-- Forward invariance of any admissible voltage region `s` along `concatInitialVoltages` when
each interval transition `vEnd k` maps `s` into `s`. -/
theorem concatInitialVoltages_mem_of_mapsTo {s : Set ℝ} {v0 : ℝ} {vEnd : ℕ → ℝ → ℝ}
    (hv0 : v0 ∈ s) (hEnd : ∀ k v, v ∈ s → vEnd k v ∈ s) (k : ℕ) :
    concatInitialVoltages v0 vEnd k ∈ s := by
  induction k with
  | zero => exact hv0
  | succ n ih => exact hEnd n _ ih

end ConcatenatedSchedule

/-! ### 3. Relative Error Metrics and Real-Data Benchmark Table -/

section ErrorMetricsAndTable

/-- Relative Euclidean parameter estimation error `‖μStar - μn‖ / ‖μStar‖` between the true
parameter `μStar` and an estimated parameter `μn` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def paramRelError {d : ℕ} (μStar μn : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖μStar - μn‖ / ‖μStar‖

theorem paramRelError_def {d : ℕ} (μStar μn : EuclideanSpace ℝ (Fin d)) :
    paramRelError μStar μn = ‖μStar - μn‖ / ‖μStar‖ := rfl

@[simp, grind =]
theorem paramRelError_self {d : ℕ} (μStar : EuclideanSpace ℝ (Fin d)) :
    paramRelError μStar μStar = 0 := by simp [paramRelError_def]

/-- Nonnegativity of `paramRelError`. -/
theorem paramRelError_nonneg {d : ℕ} (μStar μn : EuclideanSpace ℝ (Fin d)) :
    0 ≤ paramRelError μStar μn := div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For a nonzero reference parameter `μStar ≠ 0`, `paramRelError μStar μn = 0` holds if and only
if `μn = μStar`. -/
theorem paramRelError_eq_zero_iff {d : ℕ} {μStar μn : EuclideanSpace ℝ (Fin d)} (hμ : μStar ≠ 0) :
    paramRelError μStar μn = 0 ↔ μn = μStar := by
  rw [paramRelError_def, div_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.elim Eq.symm fun hnorm ↦ absurd (norm_eq_zero.mp hnorm) hμ,
    fun h ↦ Or.inl h.symm⟩

/-- Upper bound on `paramRelError` from a Euclidean distance bound `dist μStar μn ≤ δ` when
`μStar ≠ 0`. -/
theorem paramRelError_le_of_dist_le {d : ℕ} {μStar μn : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hμ : μStar ≠ 0) (hdist : dist μStar μn ≤ δ) :
    paramRelError μStar μn ≤ δ / ‖μStar‖ := by
  rw [paramRelError_def, ← dist_eq_norm]
  exact div_le_div_of_nonneg_right hdist (norm_pos_iff.mpr hμ).le

/-- Pointwise relative voltage discrepancy `(w t - v t) / w t` between measured battery voltage
`w` and simulated model voltage `v` at time `t`. -/
noncomputable def voltageRelError (w v : ℝ → ℝ) (t : ℝ) : ℝ := (w t - v t) / w t
theorem voltageRelError_def (w v : ℝ → ℝ) (t : ℝ) : voltageRelError w v t = (w t - v t) / w t := rfl

@[simp, grind =]
theorem voltageRelError_self (w : ℝ → ℝ) (t : ℝ) : voltageRelError w w t = 0 := by
  simp [voltageRelError_def]

/-- For nonzero measured voltage `w t ≠ 0`, `voltageRelError w v t = 0` holds if and only if
`v t = w t`. -/
theorem voltageRelError_eq_zero_iff {w v : ℝ → ℝ} {t : ℝ} (hw : w t ≠ 0) :
    voltageRelError w v t = 0 ↔ v t = w t := by
  rw [voltageRelError_def, div_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ (h.resolve_right hw).symm, fun h ↦ Or.inl h.symm⟩

/-- Pointwise anti-symmetry bridge between continuous-time `voltageRelError` sampled at node
`t k` and the discrete `relResidual` used in parameter estimation. -/
theorem voltageRelError_eq_neg_relResidual {d K : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (w : ℝ → ℝ) (t : Fin (K + 1) → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (k : Fin (K + 1)) :
    voltageRelError w (v μ) (t k) =
      -relResidual (fun x j ↦ v x (t j)) (fun j ↦ w (t j)) μ k := by
  rw [voltageRelError_def, relResidual_def]; ring

/-- Half the sum of squared `voltageRelError` values across a sample grid `t` coincides
identically with `leastSquaresObj`. -/
theorem sum_sq_voltageRelError_eq_leastSquaresObj {d K : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (w : ℝ → ℝ) (t : Fin (K + 1) → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * ∑ k : Fin (K + 1), (voltageRelError w (v μ) (t k)) ^ 2 =
      leastSquaresObj (fun x j ↦ v x (t j)) (fun j ↦ w (t j)) μ := by
  rw [leastSquaresObj_def]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [voltageRelError_eq_neg_relResidual, neg_sq]

/-- Quantitative metrics recorded for a battery parameter-estimation test run: total experiment
duration in seconds, number of sampled voltage data points, and average parameter-optimization
time in seconds. -/
@[ext]
structure ExperimentalRunMetrics where
  /-- Total experiment duration $t_{\mathsf{f}}$ in seconds. -/
  experimentTimeSec : ℝ
  /-- Number of sampled measurement points used in the optimization. -/
  dataPointCount : ℝ
  /-- Average wall-clock parameter-optimization runtime in seconds. -/
  optimizationTimeSec : ℝ

/-- Four-row table of real-battery experimental test metrics (`Fin 4 → ExperimentalRunMetrics`
indexing Tests 1–4 as `0..3`):
- Test 1 (`0`, collection of inputs, cut data): `(600, 20350, 800)`
- Test 2 (`1`, collection of inputs, full data): `(63362, 83160, 154)`
- Test 3 (`2`, concatenated input, cut data): `(6480, 216002, 550)`
- Test 4 (`3`, concatenated input, full data): `(14199, 223727, 450)`. -/
def realDataTestTable : Fin 4 → ExperimentalRunMetrics
  | ⟨0, _⟩ => ⟨600, 20350, 800⟩
  | ⟨1, _⟩ => ⟨63362, 83160, 154⟩
  | ⟨2, _⟩ => ⟨6480, 216002, 550⟩
  | ⟨3, _⟩ => ⟨14199, 223727, 450⟩

theorem realDataTestTable_def :
    realDataTestTable = fun i : Fin 4 ↦
      match i with
      | ⟨0, _⟩ => ⟨600, 20350, 800⟩
      | ⟨1, _⟩ => ⟨63362, 83160, 154⟩
      | ⟨2, _⟩ => ⟨6480, 216002, 550⟩
      | ⟨3, _⟩ => ⟨14199, 223727, 450⟩ := rfl

@[simp, grind =] theorem realDataTestTable_zero : realDataTestTable 0 = ⟨600, 20350, 800⟩ := rfl
@[simp, grind =] theorem realDataTestTable_one : realDataTestTable 1 = ⟨63362, 83160, 154⟩ := rfl
@[simp, grind =] theorem realDataTestTable_two : realDataTestTable 2 = ⟨6480, 216002, 550⟩ := rfl
@[simp, grind =] theorem realDataTestTable_three : realDataTestTable 3 = ⟨14199, 223727, 450⟩ := rfl

private lemma benchmarkSPMParams_tf_eq : benchmarkSPMParams.tf = 60 := rfl

/-- Test 1 (cut data, collection of 10 one-minute inputs) has experiment duration equal to
`10 * benchmarkSPMParams.tf` (`600` seconds). -/
theorem realDataTestTable_zero_experimentTimeSec_eq :
    (realDataTestTable 0).experimentTimeSec = 10 * benchmarkSPMParams.tf := by
  rw [realDataTestTable_zero, benchmarkSPMParams_tf_eq]; norm_num

/-- Test 3 (cut data, concatenated input of 9 blocks) has experiment duration equal to
`concatTotalTime 9 120 600` (`6480` seconds). -/
theorem realDataTestTable_two_experimentTimeSec_eq :
    (realDataTestTable 2).experimentTimeSec = concatTotalTime 9 120 600 := by
  rw [realDataTestTable_two, concatTotalTime_paper]

/-- Full-data concatenated Test 4 (`14,199` s) is strictly more than four times shorter in total
experiment time than full-data collection Test 2 (`63,362` s). -/
theorem realDataTestTable_four_mul_three_lt_one :
    4 * (realDataTestTable 3).experimentTimeSec < (realDataTestTable 1).experimentTimeSec := by
  simp only [realDataTestTable_three, realDataTestTable_one]; norm_num

/-- Comparison between cut-data and full-data runs in `realDataTestTable`: including preparation
and rest phases strictly increases experiment duration and data-point count in both designs, while
decreasing average optimization runtime (`154 < 800` and `450 < 550`). -/
theorem realDataTestTable_full_vs_cut :
    (realDataTestTable 0).experimentTimeSec < (realDataTestTable 1).experimentTimeSec ∧
      (realDataTestTable 0).dataPointCount < (realDataTestTable 1).dataPointCount ∧
      (realDataTestTable 1).optimizationTimeSec < (realDataTestTable 0).optimizationTimeSec ∧
      (realDataTestTable 2).experimentTimeSec < (realDataTestTable 3).experimentTimeSec ∧
      (realDataTestTable 2).dataPointCount < (realDataTestTable 3).dataPointCount ∧
      (realDataTestTable 3).optimizationTimeSec < (realDataTestTable 2).optimizationTimeSec := by
  simp only [realDataTestTable_zero, realDataTestTable_one, realDataTestTable_two,
    realDataTestTable_three]; norm_num

end ErrorMetricsAndTable

/-! ### 4. Closed-Form Exchange Current and End-to-End SPM–OED Witness -/

section EndToEndWitness

private lemma hasDerivAt_rkAntideriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -y * (1 - y) * (2 * y - 1) ^ k) (redlichKisterTerm x k) x := by
  have hquad := ((hasDerivAt_id' x).neg).mul ((hasDerivAt_id' x).const_sub (1 : ℝ))
  cases k with
  | zero =>
    have hd : -1 * (1 - x) + -x * -1 = redlichKisterTerm x 0 := by rw [redlichKisterTerm_zero]; ring
    rw [← hd]
    exact hquad.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp)
  | succ n =>
    have hlin := ((hasDerivAt_id' x).const_mul (2 : ℝ)).sub_const (1 : ℝ)
    have hprod := hquad.mul ((hasDerivAt_pow (n + 1) (2 * x - 1)).comp x hlin)
    have hd : (-1 * (1 - x) + -x * -1) * (2 * x - 1) ^ (n + 1) +
        -x * (1 - x) * (((n + 1 : ℕ) : ℝ) * (2 * x - 1) ^ (n + 1 - 1) * (2 * 1)) =
        redlichKisterTerm x (n + 1) := by rw [Nat.add_sub_cancel, redlichKisterTerm_succ]; ring
    rw [← hd]
    exact hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma continuous_redlichKisterTerm_aux (k : ℕ) :
    Continuous (fun x : ℝ ↦ redlichKisterTerm x k) := by
  cases k with
  | zero =>
    rw [show (fun x : ℝ ↦ redlichKisterTerm x 0) = fun x ↦ 2 * x - 1 from
      funext redlichKisterTerm_zero]; fun_prop
  | succ n =>
    rw [show (fun x : ℝ ↦ redlichKisterTerm x (n + 1)) =
      fun x ↦ (2 * x - 1) ^ (n + 2) - 2 * x * ((n + 1 : ℕ) : ℝ) * (1 - x) * (2 * x - 1) ^ n from
      funext fun x ↦ redlichKisterTerm_succ x n]; fun_prop

/-- Exact Karthikeyan–Sikha–White polynomial antiderivative identity: for every `ξ : ℝ` and
`k : ℕ`, `∫ x in 0..ξ, redlichKisterTerm x k = -ξ * (1 - ξ) * (2 * ξ - 1) ^ k`. -/
theorem integral_redlichKisterTerm (ξ : ℝ) (k : ℕ) :
    ∫ x in (0 : ℝ)..ξ, redlichKisterTerm x k = -ξ * (1 - ξ) * (2 * ξ - 1) ^ k := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ ↦ -y * (1 - y) * (2 * y - 1) ^ k)
    (f' := fun y : ℝ ↦ redlichKisterTerm y k) (a := 0) (b := ξ)
    (fun x _ ↦ hasDerivAt_rkAntideriv k x)
    ((continuous_redlichKisterTerm_aux k).intervalIntegrable 0 ξ)]; ring

private lemma log_one_sub_div_fun_eq :
    (fun x : ℝ ↦ Real.log ((1 - x) / x)) = fun x ↦ Real.log (1 - x) - Real.log x := by
  ext x
  by_cases hx0 : x = 0
  · subst hx0; simp
  · by_cases hx1 : x = 1
    · subst hx1; simp
    · exact Real.log_div (sub_ne_zero.mpr (Ne.symm hx1)) hx0

private lemma integral_log_one_sub_div_eq (ξ : ℝ) :
    ∫ x in (0 : ℝ)..ξ, Real.log ((1 - x) / x) =
      -(1 - ξ) * Real.log (1 - ξ) - ξ * Real.log ξ := by
  have h1 : IntervalIntegrable (fun x ↦ Real.log (1 - x)) volume 0 ξ := by
    simpa [sub_sub_cancel] using
      (intervalIntegral.intervalIntegrable_log' (a := 1 - 0) (b := 1 - ξ)).comp_sub_left 1
  rw [log_one_sub_div_fun_eq,
    intervalIntegral.integral_sub h1 intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_comp_sub_left Real.log 1, integral_log, integral_log]
  simp only [sub_zero, Real.log_one, mul_zero, Real.log_zero]; ring

/-- Closed-form Karthikeyan–Sikha–White evaluation of `exchangeCurrent p i ξ` for any state of
charge `ξ ∈ (0, 1)`, eliminating the improper Nernst integral in terms of `Real.sqrt (ξ * (1 - ξ))`
and the excess Redlich–Kister polynomial sum. -/
theorem exchangeCurrent_eq_closedForm (p : SPMParams) (i : Electrode) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    exchangeCurrent p i ξ =
      p.reactionRate i * Real.sqrt (ξ * (1 - ξ)) *
        Real.exp (-(p.faradayConst / (2 * p.gasConst * p.temperature)) * p.ocpOffset i +
          ∑ k : Fin (p.rkOrder i + 1), p.rkCoeff i k *
            ((ξ - 1 / 2) * redlichKisterTerm ξ k + ξ * (1 - ξ) * (2 * ξ - 1) ^ (k : ℕ))) := by
  have hF := p.faradayConst_pos
  have hR := p.gasConst_pos
  have hT := p.temperature_pos
  have hk_pos := p.reactionRate_pos i
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ.2
  let tv : ℝ := p.gasConst * p.temperature / p.faradayConst
  have hterm_int : ∀ k ∈ (Finset.univ : Finset (Fin (p.rkOrder i + 1))),
      IntervalIntegrable (fun x ↦ p.rkCoeff i k * redlichKisterTerm x k) volume 0 ξ := fun k _ ↦
    ((continuous_redlichKisterTerm_aux k).const_mul (p.rkCoeff i k)).intervalIntegrable 0 ξ
  have hsum_int : IntervalIntegrable
      (fun x ↦ ∑ k : Fin (p.rkOrder i + 1), p.rkCoeff i k * redlichKisterTerm x k) volume 0 ξ :=
    (continuous_finsetSum (Finset.univ : Finset (Fin (p.rkOrder i + 1))) fun k _ ↦
      continuous_const.mul (continuous_redlichKisterTerm_aux (k : ℕ))).intervalIntegrable 0 ξ
  have hlog_int : IntervalIntegrable (fun x ↦ Real.log ((1 - x) / x)) volume 0 ξ := by
    rw [log_one_sub_div_fun_eq]
    have h1 : IntervalIntegrable (fun x ↦ Real.log (1 - x)) volume 0 ξ := by
      simpa [sub_sub_cancel] using
        (intervalIntegral.intervalIntegrable_log' (a := 1 - 0) (b := 1 - ξ)).comp_sub_left 1
    exact h1.sub intervalIntegral.intervalIntegrable_log'
  have hocp_int : ∫ x in (0 : ℝ)..ξ, redlichKisterOCP p i x =
      p.ocpOffset i * ξ + tv * (-(1 - ξ) * Real.log (1 - ξ) - ξ * Real.log ξ) +
        tv * ∑ k : Fin (p.rkOrder i + 1),
          p.rkCoeff i k * (-ξ * (1 - ξ) * (2 * ξ - 1) ^ (k : ℕ)) := by
    rw [funext (redlichKisterOCP_def p i),
      intervalIntegral.integral_add
        (intervalIntegrable_const.add (hlog_int.const_mul tv)) (hsum_int.const_mul tv),
      intervalIntegral.integral_add intervalIntegrable_const (hlog_int.const_mul tv),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm ξ,
      intervalIntegral.integral_const_mul, integral_log_one_sub_div_eq ξ,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hterm_int]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [intervalIntegral.integral_const_mul, integral_redlichKisterTerm]
  rw [exchangeCurrent_of_mem_Ioo p i hξ, hocp_int, redlichKisterOCP_def,
    Real.log_div h1ξ.ne' hξ.1.ne',
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos (mul_pos hξ.1 h1ξ),
    Real.log_mul hξ.1.ne' h1ξ.ne', ← Real.exp_log hk_pos, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Real.log_exp]
  dsimp only [tv]
  have hpt : ∑ k : Fin (p.rkOrder i + 1),
      p.rkCoeff i k * ((ξ - 1 / 2) * redlichKisterTerm ξ k +
        ξ * (1 - ξ) * (2 * ξ - 1) ^ (k : ℕ)) =
      (ξ - 1 / 2) * (∑ k : Fin (p.rkOrder i + 1), p.rkCoeff i k * redlichKisterTerm ξ k) -
        ∑ k : Fin (p.rkOrder i + 1), p.rkCoeff i k * (-ξ * (1 - ξ) * (2 * ξ - 1) ^ (k : ℕ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpt]; field_simp; ring

/-- Nominal two-parameter vector `μ* = (R_I, U_0) = (1 / 50, 7 / 2)` extracted from
`benchmarkSPMParams`. -/
noncomputable def spmNominalMu : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![benchmarkSPMParams.innerResistance, benchmarkSPMParams.cathodeOffset]

theorem spmNominalMu_def :
    spmNominalMu =
      WithLp.toLp 2 ![benchmarkSPMParams.innerResistance, benchmarkSPMParams.cathodeOffset] := rfl

private lemma benchmarkSPMParams_cathodeOffset_eq : benchmarkSPMParams.cathodeOffset = 7 / 2 := rfl
private lemma benchmarkSPMParams_ocpOffset_cathode_eq :
    benchmarkSPMParams.ocpOffset .cathode = 7 / 2 := rfl

@[simp, grind =] theorem spmNominalMu_zero : spmNominalMu 0 = 1 / 50 := rfl
@[simp, grind =] theorem spmNominalMu_one : spmNominalMu 1 = 7 / 2 := rfl

/-- Physical lower bounds `![3 / 1000, 3]` (`R_I ≥ 0.003`, `U_0 ≥ 3`) on `(R_I, U_0)`. -/
noncomputable def spmParamLower : Fin 2 → ℝ := ![3 / 1000, 3]
theorem spmParamLower_def : spmParamLower = ![3 / 1000, 3] := rfl

/-- Physical upper bounds `![7 / 100, 4]` (`R_I ≤ 0.07`, `U_0 ≤ 4`) on `(R_I, U_0)`. -/
noncomputable def spmParamUpper : Fin 2 → ℝ := ![7 / 100, 4]
theorem spmParamUpper_def : spmParamUpper = ![7 / 100, 4] := rfl

/-- Genuine `SPMParams` family parameterized by `μ = (R_I, U_0)` with `0 ≤ μ 0`, holding the
cathode exchange current invariant via the corresponding reaction-rate shift
`Δ log k_C = (F / (2 R ϑ)) * (U_0 - U_0^*)`. -/
noncomputable def spmParamsWithOhmicOffset (μ : EuclideanSpace ℝ (Fin 2)) (hR : 0 ≤ μ 0) :
    SPMParams :=
  { benchmarkSPMParams with
    innerResistance := μ 0
    ocpOffset := fun i ↦ match i with | .anode => 0 | .cathode => μ 1
    reactionRate := fun i ↦ match i with
      | .anode => benchmarkSPMParams.reactionRate .anode
      | .cathode =>
        benchmarkSPMParams.reactionRate .cathode *
          Real.exp ((benchmarkSPMParams.faradayConst /
            (2 * benchmarkSPMParams.gasConst * benchmarkSPMParams.temperature)) *
              (μ 1 - benchmarkSPMParams.cathodeOffset))
    reactionRate_pos := fun i ↦ by
      cases i with
      | anode => exact benchmarkSPMParams.reactionRate_pos .anode
      | cathode =>
        exact mul_pos (benchmarkSPMParams.reactionRate_pos .cathode) (Real.exp_pos _)
    innerResistance_nonneg := hR }

/-- At `spmNominalMu`, `spmParamsWithOhmicOffset` recovers `benchmarkSPMParams` identically. -/
theorem spmParamsWithOhmicOffset_nominal :
    spmParamsWithOhmicOffset spmNominalMu (by rw [spmNominalMu_zero]; norm_num) =
      benchmarkSPMParams := by
  ext
  · rfl
  · rename_i i; cases i <;> rfl
  · rename_i i; cases i <;> rfl
  · rename_i i; cases i <;> rfl
  · rename_i i; cases i <;> rfl
  · rename_i i; cases i <;> rfl
  · rename_i i
    cases i with
    | anode => rfl
    | cathode =>
      change benchmarkSPMParams.reactionRate .cathode *
          Real.exp ((benchmarkSPMParams.faradayConst /
            (2 * benchmarkSPMParams.gasConst * benchmarkSPMParams.temperature)) *
              (spmNominalMu 1 - benchmarkSPMParams.cathodeOffset)) =
        benchmarkSPMParams.reactionRate .cathode
      rw [spmNominalMu_one, benchmarkSPMParams_cathodeOffset_eq, sub_self, mul_zero,
        Real.exp_zero, mul_one]
  · rename_i i
    cases i with
    | anode => exact benchmarkSPMParams_ocpOffset_anode.symm
    | cathode => exact spmNominalMu_one
  · rename_i i; cases i <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact spmNominalMu_zero

/-- Parameterized Single Particle Model terminal cell voltage driven by
`stepCurrent benchmarkSPMParams.tf initialAlternatingInput` at fixed boundary concentrations
`ξ_A = 1 / 10` and `ξ_C = 3 / 4` as a function of `μ = (R_I, U_0) : EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def spmStepVoltage (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  let ic := stepCurrent benchmarkSPMParams.tf initialAlternatingInput t
  cellVoltage
    (electrodeOverpotential benchmarkSPMParams .cathode (3 / 4) ic +
      (μ 1 - benchmarkSPMParams.cathodeOffset))
    (electrodeOverpotential benchmarkSPMParams .anode (1 / 10) ic)
    ic (μ 0)

theorem spmStepVoltage_def (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    spmStepVoltage μ t =
      let ic := stepCurrent benchmarkSPMParams.tf initialAlternatingInput t
      cellVoltage
        (electrodeOverpotential benchmarkSPMParams .cathode (3 / 4) ic +
          (μ 1 - benchmarkSPMParams.cathodeOffset))
        (electrodeOverpotential benchmarkSPMParams .anode (1 / 10) ic)
        ic (μ 0) := rfl

/-- On the entire physical half-space `0 ≤ μ 0` (in particular throughout
`admissibleParamBox spmParamLower spmParamUpper`), `spmStepVoltage μ t` coincides identically with
the Single Particle Model terminal voltage of `spmParamsWithOhmicOffset μ hR`. -/
theorem spmStepVoltage_eq_spmParamsWithOhmicOffset (μ : EuclideanSpace ℝ (Fin 2))
    (hR : 0 ≤ μ 0) (t : ℝ) :
    let p := spmParamsWithOhmicOffset μ hR
    let ic := stepCurrent p.tf initialAlternatingInput t
    spmStepVoltage μ t =
      cellVoltage (electrodeOverpotential p .cathode (3 / 4) ic)
        (electrodeOverpotential p .anode (1 / 10) ic) ic p.innerResistance := by
  dsimp only
  let p := spmParamsWithOhmicOffset μ hR
  have hξC : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hξA : (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hF : p.faradayConst = benchmarkSPMParams.faradayConst := rfl
  have hG : p.gasConst = benchmarkSPMParams.gasConst := rfl
  have hT : p.temperature = benchmarkSPMParams.temperature := rfl
  have hsumC : (∑ k : Fin (p.rkOrder .cathode + 1),
      p.rkCoeff .cathode k * redlichKisterTerm (3 / 4) k) =
      ∑ k : Fin (benchmarkSPMParams.rkOrder .cathode + 1),
        benchmarkSPMParams.rkCoeff .cathode k * redlichKisterTerm (3 / 4) k := rfl
  have hexC : exchangeCurrent p .cathode (3 / 4) =
      exchangeCurrent benchmarkSPMParams .cathode (3 / 4) := by
    rw [exchangeCurrent_eq_closedForm p .cathode hξC,
      exchangeCurrent_eq_closedForm benchmarkSPMParams .cathode hξC]
    change benchmarkSPMParams.reactionRate .cathode *
        Real.exp ((benchmarkSPMParams.faradayConst /
          (2 * benchmarkSPMParams.gasConst * benchmarkSPMParams.temperature)) *
            (μ 1 - benchmarkSPMParams.cathodeOffset)) *
        Real.sqrt (3 / 4 * (1 - 3 / 4)) *
        Real.exp (-(benchmarkSPMParams.faradayConst /
          (2 * benchmarkSPMParams.gasConst * benchmarkSPMParams.temperature)) * μ 1 + _) = _
    rw [benchmarkSPMParams_cathodeOffset_eq, benchmarkSPMParams_ocpOffset_cathode_eq]
    set S := ∑ k : Fin (benchmarkSPMParams.rkOrder .cathode + 1),
      benchmarkSPMParams.rkCoeff .cathode k *
        ((3 / 4 - 1 / 2) * redlichKisterTerm (3 / 4) k +
          3 / 4 * (1 - 3 / 4) * (2 * (3 / 4) - 1) ^ (k : ℕ))
    set α := benchmarkSPMParams.faradayConst /
      (2 * benchmarkSPMParams.gasConst * benchmarkSPMParams.temperature)
    calc benchmarkSPMParams.reactionRate .cathode * Real.exp (α * (μ 1 - 7 / 2)) *
          Real.sqrt (3 / 4 * (1 - 3 / 4)) * Real.exp (-α * μ 1 + S)
        = benchmarkSPMParams.reactionRate .cathode * Real.sqrt (3 / 4 * (1 - 3 / 4)) *
            (Real.exp (α * (μ 1 - 7 / 2)) * Real.exp (-α * μ 1 + S)) := by ring
      _ = benchmarkSPMParams.reactionRate .cathode * Real.sqrt (3 / 4 * (1 - 3 / 4)) *
            Real.exp (-α * (7 / 2) + S) := by rw [← Real.exp_add]; congr 2; ring
  have hexA : exchangeCurrent p .anode (1 / 10) =
      exchangeCurrent benchmarkSPMParams .anode (1 / 10) := by
    rw [exchangeCurrent_eq_closedForm p .anode hξA,
      exchangeCurrent_eq_closedForm benchmarkSPMParams .anode hξA]
    have hocpA : p.ocpOffset .anode = benchmarkSPMParams.ocpOffset .anode :=
      benchmarkSPMParams_ocpOffset_anode.symm
    rw [hocpA]; rfl
  have hocpC : redlichKisterOCP p .cathode (3 / 4) =
      redlichKisterOCP benchmarkSPMParams .cathode (3 / 4) +
        (μ 1 - benchmarkSPMParams.cathodeOffset) := by
    rw [redlichKisterOCP_def, redlichKisterOCP_def, benchmarkSPMParams_cathodeOffset_eq,
      benchmarkSPMParams_ocpOffset_cathode_eq, hF, hG, hT, hsumC]
    have hc : p.ocpOffset .cathode = μ 1 := rfl
    rw [hc]; ring
  have hocpA : redlichKisterOCP p .anode (1 / 10) =
      redlichKisterOCP benchmarkSPMParams .anode (1 / 10) := by
    rw [redlichKisterOCP_def, redlichKisterOCP_def]
    have h0 : p.ocpOffset .anode = benchmarkSPMParams.ocpOffset .anode :=
      benchmarkSPMParams_ocpOffset_anode.symm
    rw [h0]; rfl
  rw [spmStepVoltage_def]; dsimp only
  have htf : p.tf = benchmarkSPMParams.tf := rfl
  have hRi : p.innerResistance = μ 0 := rfl
  have hρC : p.density .cathode = benchmarkSPMParams.density .cathode := rfl
  have hRC : p.radius .cathode = benchmarkSPMParams.radius .cathode := rfl
  have hmC : p.activeMass .cathode = benchmarkSPMParams.activeMass .cathode := rfl
  have hρA : p.density .anode = benchmarkSPMParams.density .anode := rfl
  have hRA : p.radius .anode = benchmarkSPMParams.radius .anode := rfl
  have hmA : p.activeMass .anode = benchmarkSPMParams.activeMass .anode := rfl
  change _ = cellVoltage
    (electrodeOverpotential p .cathode (3 / 4) (stepCurrent p.tf initialAlternatingInput t))
    (electrodeOverpotential p .anode (1 / 10) (stepCurrent p.tf initialAlternatingInput t))
    (stepCurrent p.tf initialAlternatingInput t) p.innerResistance
  rw [htf, hRi, electrodeOverpotential_def p .cathode,
    electrodeOverpotential_def benchmarkSPMParams .cathode,
    electrodeOverpotential_def p .anode, electrodeOverpotential_def benchmarkSPMParams .anode,
    hocpC, hocpA, hexC, hexA, hF, hG, hT, hρC, hRC, hmC, hρA, hRA, hmA,
    cellVoltage_def, cellVoltage_def]; ring

/-- Analytical sensitivity vector `![stepCurrent benchmarkSPMParams.tf initialAlternatingInput, 1]`
of `spmStepVoltage` with respect to `μ = (R_I, U_0)`. -/
noncomputable def spmSensitivity : Fin 2 → ℝ → ℝ :=
  ![stepCurrent benchmarkSPMParams.tf initialAlternatingInput, fun _ ↦ 1]
theorem spmSensitivity_def :
    spmSensitivity = ![stepCurrent benchmarkSPMParams.tf initialAlternatingInput, fun _ ↦ 1] := rfl

@[simp, grind =] theorem spmSensitivity_zero (t : ℝ) :
    spmSensitivity 0 t = stepCurrent benchmarkSPMParams.tf initialAlternatingInput t := rfl
@[simp, grind =] theorem spmSensitivity_one (t : ℝ) : spmSensitivity 1 t = 1 := rfl

/-- Two-node sample grid `![0, stepDuration benchmarkSPMParams.tf 24]` (`![0, 5 / 2]`) spanning
the first sign reversal of `initialAlternatingInput`. -/
noncomputable def spmSampleTimes : Fin 2 → ℝ := ![0, stepDuration benchmarkSPMParams.tf 24]
theorem spmSampleTimes_def : spmSampleTimes = ![0, stepDuration benchmarkSPMParams.tf 24] := rfl

@[simp, grind =] theorem spmSampleTimes_zero : spmSampleTimes 0 = 0 := rfl
@[simp, grind =] theorem spmSampleTimes_one : spmSampleTimes 1 = 5 / 2 := by
  simp only [spmSampleTimes_def, Matrix.cons_val_one, Matrix.cons_val_zero,
    benchmarkSPMParams_tf_eq, stepDuration_initialAlternatingInput]

/-- Single-experiment discrete voltage forward map evaluating `spmStepVoltage` at
`spmSampleTimes`. -/
noncomputable def spmDiscreteVs : Fin 1 → EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ :=
  fun _ μ k ↦ spmStepVoltage μ (spmSampleTimes k)
theorem spmDiscreteVs_def :
    spmDiscreteVs = fun _ : Fin 1 ↦ fun μ k ↦ spmStepVoltage μ (spmSampleTimes k) := rfl

/-- Noiseless virtual SPM voltage data vector generated at `spmNominalMu` on `spmSampleTimes`. -/
noncomputable def spmDiscreteWs : Fin 1 → Fin 2 → ℝ :=
  fun _ k ↦ spmStepVoltage spmNominalMu (spmSampleTimes k)
theorem spmDiscreteWs_def :
    spmDiscreteWs = fun _ : Fin 1 ↦ fun k ↦ spmStepVoltage spmNominalMu (spmSampleTimes k) := rfl

private lemma stepCurrent_initialAlternatingInput_zero :
    stepCurrent benchmarkSPMParams.tf initialAlternatingInput 0 = -1 := by
  rw [benchmarkSPMParams_tf_eq]
  have hmem : (0 : ℝ) ∈ Set.Ico (((0 : Fin 24) : ℝ) * stepDuration 60 24)
      ((((0 : Fin 24) : ℕ) + 1 : ℝ) * stepDuration 60 24) := by
    rw [stepDuration_initialAlternatingInput]; constructor <;> norm_num
  rw [stepCurrent_eq_of_mem_Ico (by norm_num : (0 : ℝ) < 60) initialAlternatingInput
    (k := 0) (by norm_num) hmem, initialAlternatingInput_castSucc]; norm_num

private lemma stepCurrent_initialAlternatingInput_five_halves :
    stepCurrent benchmarkSPMParams.tf initialAlternatingInput (5 / 2) = 1 := by
  rw [benchmarkSPMParams_tf_eq]
  have hmem : (5 / 2 : ℝ) ∈ Set.Ico (((1 : Fin 24) : ℝ) * stepDuration 60 24)
      ((((1 : Fin 24) : ℕ) + 1 : ℝ) * stepDuration 60 24) := by
    rw [stepDuration_initialAlternatingInput]; constructor <;> norm_num
  rw [stepCurrent_eq_of_mem_Ico (by norm_num : (0 : ℝ) < 60) initialAlternatingInput
    (k := 1) (by norm_num) hmem, initialAlternatingInput_castSucc]; norm_num

private lemma sum_benchmark_rk (i : Electrode) (f : ℕ → ℝ) :
    (∑ k : Fin (benchmarkSPMParams.rkOrder i + 1), benchmarkSPMParams.rkCoeff i k * f k) =
      match i with
      | .anode => (1 / 2) * f 0 + (-1 / 4) * f 1 + (1 / 8) * f 2
      | .cathode => (-1) * f 0 + (1 / 2) * f 1 + (-1 / 4) * f 2 := by
  let e : Fin 3 ≃ Fin (benchmarkSPMParams.rkOrder i + 1) := finCongr (by simp)
  rw [← Equiv.sum_comp e, Fin.sum_univ_three]; cases i <;> rfl

private lemma exp_lt_sinh_add_two {M : ℝ} (hM : 0 ≤ M) : Real.exp M < Real.sinh (M + 2) := by
  rw [Real.sinh_eq]
  have he1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : (729 / 100 : ℝ) < Real.exp 2 := by
    calc (729 / 100 : ℝ) = (27 / 10) ^ 2 := by norm_num
      _ < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_add M 2]
  nlinarith [Real.exp_pos M, Real.one_le_exp hM,
    Real.exp_le_one_iff.mpr (show -(M + 2) ≤ 0 by linarith)]

private lemma abs_arsinh_div_lt {num den M : ℝ} (hnum : |num| ≤ den * Real.exp M)
    (hden : 0 < den) (hM : 0 ≤ M) : |Real.arsinh (num / den)| < M + 2 := by
  have hlt : |num / den| < Real.sinh (M + 2) := by
    rw [abs_div, abs_of_pos hden]
    exact lt_of_le_of_lt ((div_le_iff₀ hden).mpr (by linarith)) (exp_lt_sinh_add_two hM)
  rw [abs_lt] at hlt ⊢
  rw [← Real.sinh_neg] at hlt
  exact ⟨(Real.sinh_lt_sinh).mp (by simpa only [Real.sinh_arsinh] using hlt.1),
    (Real.sinh_lt_sinh).mp (by simpa only [Real.sinh_arsinh] using hlt.2)⟩

private lemma log_three_lt_two : Real.log 3 < 2 := by
  have he1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  refine (Real.log_lt_iff_lt_exp (by norm_num)).mpr ?_
  calc (3 : ℝ) < (27 / 10) ^ 2 := by norm_num
    _ < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num

private lemma spmStepVoltage_nominal_gt_one {t : ℝ}
    (hic : |stepCurrent benchmarkSPMParams.tf initialAlternatingInput t| = 1) :
    1 < spmStepVoltage spmNominalMu t := by
  set ic := stepCurrent benchmarkSPMParams.tf initialAlternatingInput t
  set tv := benchmarkSPMParams.gasConst * benchmarkSPMParams.temperature /
    benchmarkSPMParams.faradayConst
  set β := benchmarkSPMParams.faradayConst /
    (benchmarkSPMParams.gasConst * benchmarkSPMParams.temperature)
  have hG : benchmarkSPMParams.gasConst = 83145 / 10000 := rfl
  have hT : benchmarkSPMParams.temperature = 29815 / 100 := rfl
  have hF : benchmarkSPMParams.faradayConst = 96485 := rfl
  have htv_pos : 0 < tv := by dsimp [tv]; rw [hG, hT, hF]; norm_num
  have htv_lt : tv < 3 / 100 := by dsimp [tv]; rw [hG, hT, hF]; norm_num
  have hβ_pos : 0 < β := by dsimp [β]; rw [hG, hT, hF]; norm_num
  have htv_β : tv * β = 1 := by dsimp [tv, β]; rw [hG, hT, hF]; norm_num
  have hocpC_gt : 33 / 10 < redlichKisterOCP benchmarkSPMParams .cathode (3 / 4) := by
    rw [redlichKisterOCP_def, benchmarkSPMParams_ocpOffset_cathode_eq,
      sum_benchmark_rk .cathode (fun k ↦ redlichKisterTerm (3 / 4) k)]
    have hlogC : Real.log ((1 - 3 / 4 : ℝ) / (3 / 4)) = -Real.log 3 := by
      rw [show ((1 - 3 / 4 : ℝ) / (3 / 4)) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv]
    simp only [redlichKisterTerm_zero, redlichKisterTerm_succ]
    change 33 / 10 < 7 / 2 + tv * Real.log ((1 - 3 / 4) / (3 / 4)) + tv * _
    rw [hlogC]; nlinarith [log_three_lt_two]
  have hocpA_gt : -1 / 5 < redlichKisterOCP benchmarkSPMParams .anode (1 / 10) := by
    rw [redlichKisterOCP_def, benchmarkSPMParams_ocpOffset_anode,
      sum_benchmark_rk .anode (fun k ↦ redlichKisterTerm (1 / 10) k)]
    have hlogA : 0 < Real.log ((1 - 1 / 10 : ℝ) / (1 / 10)) := Real.log_pos (by norm_num)
    simp only [redlichKisterTerm_zero, redlichKisterTerm_succ]
    change -1 / 5 < 0 + tv * Real.log ((1 - 1 / 10) / (1 / 10)) + tv * _; nlinarith
  have hexC_lb : (1 / 4000 : ℝ) * Real.exp (-(7 / 4 * β + 1)) ≤
      exchangeCurrent benchmarkSPMParams .cathode (3 / 4) := by
    rw [exchangeCurrent_eq_closedForm benchmarkSPMParams .cathode (by constructor <;> norm_num),
      sum_benchmark_rk .cathode (fun k ↦
        ((3 / 4 : ℝ) - 1 / 2) * redlichKisterTerm (3 / 4) k +
          (3 / 4) * (1 - 3 / 4) * (2 * (3 / 4) - 1) ^ k),
      benchmarkSPMParams_ocpOffset_cathode_eq]
    have hkC : benchmarkSPMParams.reactionRate .cathode = 1 / 1000 := rfl
    have hsqrtC : (1 / 4 : ℝ) ≤ Real.sqrt ((3 / 4 : ℝ) * (1 - 3 / 4)) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [hkC]
    have hexpC : Real.exp (-(7 / 4 * β + 1)) ≤ Real.exp
        (-(benchmarkSPMParams.faradayConst /
          (2 * benchmarkSPMParams.gasConst * benchmarkSPMParams.temperature)) * (7 / 2) +
          ((-1) * (((3 / 4 : ℝ) - 1 / 2) * redlichKisterTerm (3 / 4) 0 +
              3 / 4 * (1 - 3 / 4) * (2 * (3 / 4) - 1) ^ 0) +
            1 / 2 * (((3 / 4 : ℝ) - 1 / 2) * redlichKisterTerm (3 / 4) 1 +
              3 / 4 * (1 - 3 / 4) * (2 * (3 / 4) - 1) ^ 1) +
            (-1 / 4) * (((3 / 4 : ℝ) - 1 / 2) * redlichKisterTerm (3 / 4) 2 +
              3 / 4 * (1 - 3 / 4) * (2 * (3 / 4) - 1) ^ 2))) := by
      refine Real.exp_le_exp.mpr ?_
      simp only [redlichKisterTerm_zero, redlichKisterTerm_succ]
      have hterm : -(benchmarkSPMParams.faradayConst /
          (2 * benchmarkSPMParams.gasConst * benchmarkSPMParams.temperature)) * (7 / 2) =
          -(7 / 4 * β) := by dsimp [β]; ring
      rw [hterm]; linarith
    calc (1 / 4000 : ℝ) * Real.exp (-(7 / 4 * β + 1))
        = (1 / 1000 * (1 / 4)) * Real.exp (-(7 / 4 * β + 1)) := by ring
      _ ≤ (1 / 1000 * Real.sqrt ((3 / 4 : ℝ) * (1 - 3 / 4))) * _ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrtC (by norm_num)) hexpC
            (Real.exp_pos _).le (by positivity)
  have hkinC_lt : |tv * Real.arsinh
      (-benchmarkSPMParams.density .cathode * benchmarkSPMParams.radius .cathode * ic /
        (3 * benchmarkSPMParams.activeMass .cathode * benchmarkSPMParams.faradayConst *
          exchangeCurrent benchmarkSPMParams .cathode (3 / 4)))| < 184 / 100 := by
    have hρC : benchmarkSPMParams.density .cathode = 4700 := rfl
    have hRC : benchmarkSPMParams.radius .cathode = 1 / 100000 := rfl
    have hmC : benchmarkSPMParams.activeMass .cathode = 3 / 100 := rfl
    have hars := abs_arsinh_div_lt
      (num := -benchmarkSPMParams.density .cathode * benchmarkSPMParams.radius .cathode * ic)
      (den := 3 * benchmarkSPMParams.activeMass .cathode * benchmarkSPMParams.faradayConst *
        exchangeCurrent benchmarkSPMParams .cathode (3 / 4))
      (M := 7 / 4 * β + 1) (by
        rw [abs_mul, abs_mul, abs_neg, hic, mul_one, hρC, hRC, hmC, hF]
        have hmul := mul_le_mul_of_nonneg_right hexC_lb (Real.exp_pos (7 / 4 * β + 1)).le
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul; nlinarith)
      (by
        rw [hmC, hF]
        have hex := exchangeCurrent_pos benchmarkSPMParams .cathode
          (ξ := 3 / 4) (by constructor <;> norm_num)
        positivity)
      (by positivity)
    rw [abs_mul, abs_of_pos htv_pos]
    calc tv * |Real.arsinh _| < tv * (7 / 4 * β + 1 + 2) := mul_lt_mul_of_pos_left hars htv_pos
      _ = 7 / 4 * (tv * β) + 3 * tv := by ring
      _ = 7 / 4 + 3 * tv := by rw [htv_β, mul_one]
      _ < 184 / 100 := by linarith
  have hexA_lb : (3 / 1000 : ℝ) * Real.exp (-1) ≤
      exchangeCurrent benchmarkSPMParams .anode (1 / 10) := by
    rw [exchangeCurrent_eq_closedForm benchmarkSPMParams .anode (by constructor <;> norm_num),
      sum_benchmark_rk .anode (fun k ↦
        ((1 / 10 : ℝ) - 1 / 2) * redlichKisterTerm (1 / 10) k +
          (1 / 10) * (1 - 1 / 10) * (2 * (1 / 10) - 1) ^ k),
      benchmarkSPMParams_ocpOffset_anode]
    have hkA : benchmarkSPMParams.reactionRate .anode = 1 / 100 := rfl
    have hsqrtA : Real.sqrt ((1 / 10 : ℝ) * (1 - 1 / 10)) = 3 / 10 := by
      rw [show ((1 / 10 : ℝ) * (1 - 1 / 10)) = (3 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hkA, hsqrtA]
    refine le_trans (by ring_nf; rfl)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    simp only [mul_zero, zero_add, redlichKisterTerm_zero, redlichKisterTerm_succ]; norm_num
  have hkinA_lt : |tv * Real.arsinh
      (-benchmarkSPMParams.density .anode * benchmarkSPMParams.radius .anode * ic /
        (3 * benchmarkSPMParams.activeMass .anode * benchmarkSPMParams.faradayConst *
          exchangeCurrent benchmarkSPMParams .anode (1 / 10)))| < 9 / 100 := by
    have hρA : benchmarkSPMParams.density .anode = 2200 := rfl
    have hRA : benchmarkSPMParams.radius .anode = 1 / 100000 := rfl
    have hmA : benchmarkSPMParams.activeMass .anode = 1 / 50 := rfl
    have hars := abs_arsinh_div_lt
      (num := -benchmarkSPMParams.density .anode * benchmarkSPMParams.radius .anode * ic)
      (den := 3 * benchmarkSPMParams.activeMass .anode * benchmarkSPMParams.faradayConst *
        exchangeCurrent benchmarkSPMParams .anode (1 / 10))
      (M := 1) (by
        rw [abs_mul, abs_mul, abs_neg, hic, mul_one, hρA, hRA, hmA, hF]
        have hmul := mul_le_mul_of_nonneg_right hexA_lb (Real.exp_pos 1).le
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul; nlinarith)
      (by
        rw [hmA, hF]
        have hex := exchangeCurrent_pos benchmarkSPMParams .anode
          (ξ := 1 / 10) (by constructor <;> norm_num)
        positivity)
      (by norm_num)
    rw [abs_mul, abs_of_pos htv_pos]; nlinarith
  have hohmic : -1 / 50 ≤ ic * spmNominalMu 0 := by
    have habs : |ic * spmNominalMu 0| = 1 / 50 := by rw [abs_mul, hic, spmNominalMu_zero]; norm_num
    linarith [(abs_le.mp habs.le).1]
  rw [spmStepVoltage_def]; dsimp only
  rw [spmNominalMu_one, benchmarkSPMParams_cathodeOffset_eq, sub_self, add_zero,
    cellVoltage_def, electrodeOverpotential_def, electrodeOverpotential_def]
  change 1 < (redlichKisterOCP benchmarkSPMParams .cathode (3 / 4) + tv * _) +
    (redlichKisterOCP benchmarkSPMParams .anode (1 / 10) + tv * _) + ic * spmNominalMu 0
  linarith [(abs_lt.mp hkinC_lt).1, (abs_lt.mp hkinA_lt).1]

private lemma hasFDerivAt_spmStepVoltage (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasFDerivAt (fun x ↦ spmStepVoltage x t)
      (spmSensitivity 0 t • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) μ := by
  set ic := stepCurrent benchmarkSPMParams.tf initialAlternatingInput t
  set c0 : ℝ := electrodeOverpotential benchmarkSPMParams .cathode (3 / 4) ic -
    benchmarkSPMParams.cathodeOffset +
    electrodeOverpotential benchmarkSPMParams .anode (1 / 10) ic
  have hp0 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := μ)
  have hp1 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := μ)
  have hraw := (hasFDerivAt_const c0 μ).add ((hp0.const_mul ic).add hp1)
  have his : spmSensitivity 0 t = ic := rfl
  rw [zero_add, ← his] at hraw
  refine hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  change spmStepVoltage x t = c0 + (ic * x 0 + x 1)
  rw [spmStepVoltage_def]; dsimp only; rw [cellVoltage_def]; dsimp only [ic, c0]; ring

private lemma contDiff_spmStepVoltage (t : ℝ) : ContDiff ℝ 2 (fun x ↦ spmStepVoltage x t) := by
  set ic := stepCurrent benchmarkSPMParams.tf initialAlternatingInput t
  set c0 : ℝ := electrodeOverpotential benchmarkSPMParams .cathode (3 / 4) ic -
    benchmarkSPMParams.cathodeOffset +
    electrodeOverpotential benchmarkSPMParams .anode (1 / 10) ic
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ spmStepVoltage x t) =
      fun x ↦ c0 + (ic * x 0 + x 1) := by
    ext x; rw [spmStepVoltage_def]; dsimp only; rw [cellVoltage_def]; dsimp only [ic, c0]; ring
  rw [hfun]
  have hc0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff.of_le le_top
  have hc1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).contDiff.of_le le_top
  exact contDiff_const.add ((contDiff_const.mul hc0).add hc1)

private lemma gaussNewtonMatrix_spmDiscrete_posDef
    (hw_ne : ∀ m : Fin 1, ∀ k : Fin 2, spmDiscreteWs m k ≠ 0)
    (hsens : ∀ μ : EuclideanSpace ℝ (Fin 2), ∀ j : Fin 2, ∀ t : ℝ,
      fderiv ℝ (fun x ↦ spmStepVoltage x t) μ (EuclideanSpace.single j 1) = spmSensitivity j t) :
    (gaussNewtonMatrix spmDiscreteVs spmDiscreteWs spmNominalMu).PosDef := by
  set H := gaussNewtonMatrix spmDiscreteVs spmDiscreteWs spmNominalMu
  have hJ_entry : ∀ k j : Fin 2,
      residualJacobian (spmDiscreteVs 0) (spmDiscreteWs 0) spmNominalMu k j =
        spmSensitivity j (spmSampleTimes k) / spmDiscreteWs 0 k := by
    intro k j
    have hdiff : DifferentiableAt ℝ (fun x ↦ spmDiscreteVs 0 x k) spmNominalMu := by
      rw [spmDiscreteVs_def]
      exact (contDiff_spmStepVoltage (spmSampleTimes k)).contDiffAt.differentiableAt (by simp)
    rw [residualJacobian_apply_eq_div j (hw_ne 0 k) hdiff]
    exact congrArg (· / spmDiscreteWs 0 k) (hsens spmNominalMu j (spmSampleTimes k))
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨gaussNewtonMatrix_isHermitian _ _ _, fun {x} hx ↦ ?_⟩
  set J : Matrix (Fin 2) (Fin 2) ℝ :=
    residualJacobian (spmDiscreteVs 0) (spmDiscreteWs 0) spmNominalMu
  have hH_single : H = Jᵀ * J := by dsimp only [H, J]; rw [gaussNewtonMatrix_def, Fin.sum_univ_one]
  have hquad : dotProduct (star x) (H.mulVec x) = (J.mulVec x 0) ^ 2 + (J.mulVec x 1) ^ 2 := by
    rw [hH_single]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two]; ring
  rw [hquad]
  have hJx0 : J.mulVec x 0 = (-x 0 + x 1) / spmDiscreteWs 0 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, J, hJ_entry, spmSampleTimes_zero,
      spmSensitivity_zero, spmSensitivity_one, stepCurrent_initialAlternatingInput_zero]; ring
  have hJx1 : J.mulVec x 1 = (x 0 + x 1) / spmDiscreteWs 0 1 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, J, hJ_entry, spmSampleTimes_one,
      spmSensitivity_zero, spmSensitivity_one, stepCurrent_initialAlternatingInput_five_halves]
    ring
  by_contra hnot_pos
  have h0_eq : (-x 0 + x 1) / spmDiscreteWs 0 0 = 0 := by
    rw [← hJx0]; nlinarith [sq_nonneg (J.mulVec x 0), sq_nonneg (J.mulVec x 1)]
  have h1_eq : (x 0 + x 1) / spmDiscreteWs 0 1 = 0 := by
    rw [← hJx1]; nlinarith [sq_nonneg (J.mulVec x 0), sq_nonneg (J.mulVec x 1)]
  have hl0 : -x 0 + x 1 = 0 := (div_eq_zero_iff.mp h0_eq).resolve_right (hw_ne 0 0)
  have hl1 : x 0 + x 1 = 0 := (div_eq_zero_iff.mp h1_eq).resolve_right (hw_ne 0 1)
  apply hx; ext j
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;> simp <;> linarith

/-- **End-to-end SPM + OED witness**: couples the physical `SingleParticleModel`
(`benchmarkSPMParams` and `spmParamsWithOhmicOffset`), the alternating input
`initialAlternatingInput ∈ admissibleInputBox 24`, the trapezoidal Fisher information matrix
`trapInfoMatrix` and `dCriterion` (`InformationCriterion`), and the multi-experiment relative
least-squares objective `multiLeastSquaresObj` with its exact `gaussNewtonMatrix` Hessian
representation (`ParameterEstimation`). -/
theorem spm_oed_initialAlternatingInput_witness :
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    let M := trapInfoMatrix spmSampleTimes (fun j k ↦ spmSensitivity j (spmSampleTimes k))
    let H := gaussNewtonMatrix spmDiscreteVs spmDiscreteWs spmNominalMu
    let hH := gaussNewtonMatrix_isHermitian spmDiscreteVs spmDiscreteWs spmNominalMu
    initialAlternatingInput ∈ admissibleInputBox 24 ∧
      spmNominalMu ∈ admissibleParamBox spmParamLower spmParamUpper ∧
      (∀ μ ∈ admissibleParamBox spmParamLower spmParamUpper, ∃ hR : 0 ≤ μ 0,
        ∀ t : ℝ,
          let p := spmParamsWithOhmicOffset μ hR
          let ic := stepCurrent p.tf initialAlternatingInput t
          spmStepVoltage μ t =
            cellVoltage (electrodeOverpotential p .cathode (3 / 4) ic)
              (electrodeOverpotential p .anode (1 / 10) ic) ic p.innerResistance) ∧
      (∀ μ : EuclideanSpace ℝ (Fin 2), ∀ j : Fin 2, ∀ t : ℝ,
        fderiv ℝ (fun x ↦ spmStepVoltage x t) μ (EuclideanSpace.single j 1) =
          spmSensitivity j t) ∧
      M = (5 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∃ hM : M.PosDef,
        dCriterion M = -Real.log (25 / 4) ∧ dCriterion M = dCriterionEig M hM.isHermitian) ∧
      (∀ k : Fin 2, 1 < spmDiscreteWs 0 k) ∧
      (∀ μ : EuclideanSpace ℝ (Fin 2),
        multiLeastSquaresObj spmDiscreteVs spmDiscreteWs μ = 0 ↔ μ = spmNominalMu) ∧
      IsMinOn (multiLeastSquaresObj spmDiscreteVs spmDiscreteWs)
        (admissibleParamBox spmParamLower spmParamUpper) spmNominalMu ∧
      LinearMap.toMatrix b.toBasis b.toBasis
        (TauCeti.hessianOperator (multiLeastSquaresObj spmDiscreteVs spmDiscreteWs)
          spmNominalMu).toLinearMap = H ∧
      H.PosDef ∧ 0 < minEigenvalue hH ∧ 1 ≤ condNumber hH := by
  dsimp only
  set M := trapInfoMatrix spmSampleTimes (fun j k ↦ spmSensitivity j (spmSampleTimes k))
  set H := gaussNewtonMatrix spmDiscreteVs spmDiscreteWs spmNominalMu
  set hH := gaussNewtonMatrix_isHermitian spmDiscreteVs spmDiscreteWs spmNominalMu
  have hadm_μ : spmNominalMu ∈ admissibleParamBox spmParamLower spmParamUpper := by
    rw [mem_admissibleParamBox_iff]; intro j
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · simp only [spmParamLower_def, spmParamUpper_def, spmNominalMu_zero, Matrix.cons_val_zero]
      constructor <;> norm_num
    · simp only [spmParamLower_def, spmParamUpper_def, spmNominalMu_one, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      constructor <;> norm_num
  have hspm_box : ∀ μ ∈ admissibleParamBox spmParamLower spmParamUpper, ∃ hR : 0 ≤ μ 0,
      ∀ t : ℝ,
        let p := spmParamsWithOhmicOffset μ hR
        let ic := stepCurrent p.tf initialAlternatingInput t
        spmStepVoltage μ t =
          cellVoltage (electrodeOverpotential p .cathode (3 / 4) ic)
            (electrodeOverpotential p .anode (1 / 10) ic) ic p.innerResistance := by
    intro μ hμ
    have h0 := (mem_admissibleParamBox_iff.mp hμ 0).1
    rw [spmParamLower_def, Matrix.cons_val_zero] at h0
    exact ⟨by linarith, fun t ↦ spmStepVoltage_eq_spmParamsWithOhmicOffset μ (by linarith) t⟩
  have hsens : ∀ μ : EuclideanSpace ℝ (Fin 2), ∀ j : Fin 2, ∀ t : ℝ,
      fderiv ℝ (fun x ↦ spmStepVoltage x t) μ (EuclideanSpace.single j 1) =
        spmSensitivity j t := fun μ j t ↦ by
    rw [(hasFDerivAt_spmStepVoltage μ t).fderiv]; fin_cases j <;> simp
  have hM_eq : M = (5 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext j l; dsimp only [M]; rw [trapInfoMatrix_apply, Fin.sum_univ_one]
    have hcs : (0 : Fin 1).castSucc = 0 := rfl
    have hsc : (0 : Fin 1).succ = 1 := rfl
    rw [hcs, hsc, spmSampleTimes_zero, spmSampleTimes_one]
    fin_cases j <;> fin_cases l <;>
      simp [spmSensitivity_zero, spmSensitivity_one,
        stepCurrent_initialAlternatingInput_zero,
        stepCurrent_initialAlternatingInput_five_halves]
  have hM_pd : M.PosDef := by
    rw [hM_eq]; exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 5 / 2)
  have hd_val : dCriterion M = -Real.log (25 / 4) := by
    rw [dCriterion_def, hM_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
  have hw_gt_one : ∀ k : Fin 2, 1 < spmDiscreteWs 0 k := fun k ↦ by
    rw [spmDiscreteWs_def]
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [spmSampleTimes_zero]
      exact spmStepVoltage_nominal_gt_one
        (by rw [stepCurrent_initialAlternatingInput_zero]; norm_num)
    · simp only [spmSampleTimes_one]
      exact spmStepVoltage_nominal_gt_one
        (by rw [stepCurrent_initialAlternatingInput_five_halves]; norm_num)
  have hw_ne : ∀ m : Fin 1, ∀ k : Fin 2, spmDiscreteWs m k ≠ 0 := fun m k ↦ by
    rw [Subsingleton.elim m 0]; linarith [hw_gt_one k]
  have hdata : ∀ m : Fin 1, ∀ k : Fin 2, spmDiscreteVs m spmNominalMu k = spmDiscreteWs m k :=
    fun _ _ ↦ rfl
  have hident : ∀ μ : EuclideanSpace ℝ (Fin 2),
      multiLeastSquaresObj spmDiscreteVs spmDiscreteWs μ = 0 ↔ μ = spmNominalMu := by
    intro μ; rw [multiLeastSquaresObj_eq_zero_iff hw_ne]
    refine ⟨fun h ↦ ?_, fun h m k ↦ by subst h; rfl⟩
    have h0 := h 0 0; have h1 := h 0 1
    rw [spmDiscreteVs_def, spmDiscreteWs_def] at h0 h1; dsimp only at h0 h1
    rw [spmSampleTimes_zero, spmStepVoltage_def μ 0, spmStepVoltage_def spmNominalMu 0] at h0
    rw [spmSampleTimes_one, spmStepVoltage_def μ (5 / 2),
      spmStepVoltage_def spmNominalMu (5 / 2)] at h1
    dsimp only at h0 h1
    rw [stepCurrent_initialAlternatingInput_zero, cellVoltage_def, cellVoltage_def] at h0
    rw [stepCurrent_initialAlternatingInput_five_halves, cellVoltage_def, cellVoltage_def] at h1
    ext j; rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;> linarith
  have hv_C2 : ∀ m : Fin 1, ∀ k : Fin 2,
      ContDiffAt ℝ 2 (fun x ↦ spmDiscreteVs m x k) spmNominalMu := fun _ k ↦ by
    rw [spmDiscreteVs_def]; exact (contDiff_spmStepVoltage (spmSampleTimes k)).contDiffAt
  have hH_pd : H.PosDef := gaussNewtonMatrix_spmDiscrete_posDef hw_ne hsens
  exact ⟨initialAlternatingInput_mem_admissibleInputBox, hadm_μ, hspm_box, hsens, hM_eq,
    ⟨hM_pd, hd_val, dCriterion_eq_dCriterionEig hM_pd⟩, hw_gt_one, hident,
    isMinOn_multiLeastSquaresObj_of_eq hw_ne hdata _,
    toMatrix_hessianOperator_multiLeastSquaresObj_eq_gaussNewton hv_C2 hw_ne hdata,
    hH_pd, minEigenvalue_pos_of_posDef hH_pd hH, one_le_condNumber_of_posDef hH_pd hH⟩

end EndToEndWitness

end Papers.arxiv_2404_15797
