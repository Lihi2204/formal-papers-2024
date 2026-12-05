module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amin Rezaeizadeh and Silvia Mastellone, "Fast and Efficient Estimation of Resonant Modes: A Case
Study of Mechanical Drivelines", arXiv:2409.00123 (v1), https://arxiv.org/abs/2409.00123v1. Original
paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2409_00123/README.md. -/

public import Papers.arxiv_2409_00123.DrivelineIdentifiability
public import Papers.arxiv_2409_00123.RlsConvergence
public import Papers.arxiv_2409_00123.RlsCostBridge
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Offline-Online Driveline Estimation Pipeline and Section II-A Benchmark

This module formalizes the Section III two-stage offline-online resonant mode estimation pipeline
(Figure 6 `\label{fig:flowchart}`) and the Section II-A mechanical driveline simulation benchmark
of Amin Rezaeizadeh and Silvia Mastellone, "Fast and Efficient Estimation of Resonant Modes: A Case
Study of Mechanical Drivelines" (`arXiv:2409.00123v1`), building on
`Papers.arxiv_2409_00123.DrivelineIdentifiability`, `Papers.arxiv_2409_00123.RlsConvergence`,
and `Papers.arxiv_2409_00123.RlsCostBridge`.

## Main definitions

- `Papers.arxiv_2409_00123.DrivelineFrequencySample`: DFT frequency-domain driveline sample
  $(\omega, \Omega_r, \Omega_i, \tau_{er}, \tau_{ei})$ with angular frequency $\omega$ in rad/s.
- `Papers.arxiv_2409_00123.DrivelineFrequencySample.IsInformative`: offline informativity check
  combining window membership (`w.Contains s.ω`), nonzero dynamic excitation, and the Gram
  conditioning bound $\mathrm{tr}(G)^2 \le \kappa_{\mathrm{ratio}} \det(G)$.
- `Papers.arxiv_2409_00123.filterInformativeSamples`,
  `Papers.arxiv_2409_00123.estimationFeasible`: offline frequency-set filtering and full-rank
  estimation feasibility test (`Figure 6`).
- `Papers.arxiv_2409_00123.drivelineOfflineOnlinePipeline`: end-to-end two-stage offline
  informativity filtering followed by online RLS estimation `rlsRun`.
- `Papers.arxiv_2409_00123.simFrequencyWindow`, `Papers.arxiv_2409_00123.simAlpha`,
  `Papers.arxiv_2409_00123.simBeta`, `Papers.arxiv_2409_00123.simBenchmarkSamples`:
  unit-consistent (rad/s) Section II-A benchmark constants ($[8, 12]\text{ Hz} =
  [16\pi, 24\pi]\text{ rad/s}$, $f_r = 9.8\text{ Hz}$, $\zeta = 0.02$ from Figure 5) and
  non-degenerate three-frequency DFT samples.

## Main results

- `Papers.arxiv_2409_00123.drivelineOfflineOnlinePipeline_zero_noise_recovery_of_three`:
  exact finite-step parameter and modal recovery from any prior estimate `x₀` when `R = 0` and
  three informative samples have a nonsingular $6 \times 6$ stacked regressor.
- `Papers.arxiv_2409_00123.drivelineOfflineOnlinePipeline_posDef_error_converges`:
  $O(1/N)$ convergence to the true parameter vector from any prior estimate `x₀` when `P₀` and
  `R` are positive definite and `estimationFeasible` holds.
- `Papers.arxiv_2409_00123.drivelineOfflineOnlinePipeline_isMinOn_rlsCost`: optimality of the
  online pipeline estimate for the canonical regularized least-squares cost `Matrix.rlsCost`.
- `Papers.arxiv_2409_00123.simulation_case_study_benchmark`: full Section II-A benchmark theorem
  establishing unit-consistent window containment, transfer-function realizability, offline
  informativity, and genuine non-preloaded parameter and modal recovery ($f_r = 9.8\text{ Hz}$,
  $\zeta = 0.02$) from an arbitrary prior estimate `x₀`.

## References

- Amin Rezaeizadeh and Silvia Mastellone, "Fast and Efficient Estimation of Resonant Modes: A Case
  Study of Mechanical Drivelines", `arXiv:2409.00123v1` (2024).
-/

public section

namespace Papers.arxiv_2409_00123

open Matrix

/-! ### Section III (Figure 6): Offline Informativity & Online RLS Pipeline -/

section OfflineOnlinePipeline

/-- A single DFT frequency-domain driveline measurement sample consisting of angular frequency
$\omega$ (in rad/s), shaft speed DFT $\Omega(j\omega) = \Omega_r + j\Omega_i$, and electrical
torque DFT $\tau_e(j\omega) = \tau_{er} + j\tau_{ei}$. -/
@[ext]
structure DrivelineFrequencySample where
  /-- Angular frequency $\omega$ in rad/s. -/
  ω : ℝ
  /-- Real part $\Omega_r(\omega)$ of shaft speed DFT. -/
  Ωr : ℝ
  /-- Imaginary part $\Omega_i(\omega)$ of shaft speed DFT. -/
  Ωi : ℝ
  /-- Real part $\tau_{er}(\omega)$ of electrical torque DFT. -/
  τer : ℝ
  /-- Imaginary part $\tau_{ei}(\omega)$ of electrical torque DFT. -/
  τei : ℝ

/-- Frequency-weighted measurement vector $z(\omega) \in \mathbb{R}^2$ associated with sample `s`.
-/
@[expose]
def DrivelineFrequencySample.measurementVec (s : DrivelineFrequencySample) : Fin 2 → ℝ :=
  drivelineMeasurementVec s.ω s.Ωr s.Ωi

/-- $2 \times 6$ regressor matrix $H(\omega) \in \mathbb{R}^{2 \times 6}$ associated with sample
`s`. -/
@[expose]
def DrivelineFrequencySample.regressorMatrix (s : DrivelineFrequencySample) :
    Matrix (Fin 2) (Fin 6) ℝ :=
  drivelineRegressorMatrix s.ω s.Ωr s.Ωi s.τer s.τei

/-- $2 \times 2$ row Gram matrix $G(\omega) = H(\omega) H(\omega)^T$ associated with sample `s`. -/
@[expose]
def DrivelineFrequencySample.gramMatrix (s : DrivelineFrequencySample) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  drivelineGramMatrix s.ω s.Ωr s.Ωi s.τer s.τei

/-- Pair $(z(\omega), H(\omega))$ consumed by `rlsRun` for sample `s`. -/
@[expose]
def DrivelineFrequencySample.rlsPair (s : DrivelineFrequencySample) :
    (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 6) ℝ :=
  (s.measurementVec, s.regressorMatrix)

/-- Offline data-quality and informativity predicate (Section III, Figure 6
`\label{fig:flowchart}`): a frequency sample `s` is informative relative to angular-frequency window
`w` (rad/s) and Gram conditioning bound `condRatioBound`
($\mathrm{tr}(G)^2 / \det(G) \le \mathrm{condRatioBound}$) when
$\omega \in [\omega_{\min}, \omega_{\max}]$, $\omega \neq 0$, both shaft speed and electrical torque
are dynamically excited, and the Gram conditioning ratio is bounded. -/
@[expose]
def DrivelineFrequencySample.IsInformative (w : FrequencyWindow) (condRatioBound : ℝ)
    (s : DrivelineFrequencySample) : Prop :=
  w.Contains s.ω ∧
    s.ω ≠ 0 ∧
    (s.Ωr ≠ 0 ∨ s.Ωi ≠ 0) ∧
    (s.τer ≠ 0 ∨ s.τei ≠ 0) ∧
    s.gramMatrix.trace ^ 2 ≤ condRatioBound * s.gramMatrix.det

/-- Offline filtering step (Figure 6): retains exactly those driveline frequency samples satisfying
`IsInformative w condRatioBound`. -/
@[expose]
noncomputable def filterInformativeSamples (w : FrequencyWindow) (condRatioBound : ℝ)
    (samples : List DrivelineFrequencySample) : List DrivelineFrequencySample :=
  let _ := Classical.propDecidable
  samples.filter (fun s ↦ s.IsInformative w condRatioBound)

@[simp]
theorem mem_filterInformativeSamples_iff (w : FrequencyWindow) (condRatioBound : ℝ)
    (samples : List DrivelineFrequencySample) (s : DrivelineFrequencySample) :
    s ∈ filterInformativeSamples w condRatioBound samples ↔
      s ∈ samples ∧ s.IsInformative w condRatioBound := by
  classical
  simp [filterInformativeSamples]

/-- Every sample retained by `filterInformativeSamples` lies in the angular-frequency window `w`.
-/
theorem filterInformativeSamples_contains {w : FrequencyWindow} {condRatioBound : ℝ}
    {samples : List DrivelineFrequencySample} {s : DrivelineFrequencySample}
    (hs : s ∈ filterInformativeSamples w condRatioBound samples) :
    w.Contains s.ω :=
  ((mem_filterInformativeSamples_iff w condRatioBound samples s).mp hs).2.1

/-- Every sample retained by `filterInformativeSamples` has strictly positive-definite Gram matrix
$H(\omega) H(\omega)^T$. -/
theorem filterInformativeSamples_gram_posDef {w : FrequencyWindow} {condRatioBound : ℝ}
    {samples : List DrivelineFrequencySample} {s : DrivelineFrequencySample}
    (_hs : s ∈ filterInformativeSamples w condRatioBound samples) :
    s.gramMatrix.PosDef :=
  drivelineGramMatrix_posDef s.ω s.Ωr s.Ωi s.τer s.τei

/-- Stacked linear map formed by all samples in a list `samples` of `DrivelineFrequencySample`. -/
@[expose]
def stackedDrivelineMap (samples : List DrivelineFrequencySample) :
    (Fin 6 → ℝ) → (Fin samples.length → Fin 2 → ℝ) :=
  fun x k ↦ samples[k].regressorMatrix *ᵥ x

/-- Offline estimation-feasibility predicate (Figure 6 `Estimation Feasibility`): the informative
frequency set contains at least three frequency samples and its stacked linear regressor has
trivial kernel (full column rank $6$). -/
@[expose]
def estimationFeasible (w : FrequencyWindow) (condRatioBound : ℝ)
    (samples : List DrivelineFrequencySample) : Prop :=
  let inf := filterInformativeSamples w condRatioBound samples
  3 ≤ inf.length ∧ Function.Injective (stackedDrivelineMap inf)

/-- Two-stage offline-online resonant mode estimation pipeline (Section III, Figure 6
`\label{fig:flowchart}`): offline informativity filtering followed by online RLS updates across
the informative frequency set. -/
@[expose]
noncomputable def drivelineOfflineOnlinePipeline (w : FrequencyWindow) (condRatioBound : ℝ)
    (s₀ : RlsState (Fin 6)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (samples : List DrivelineFrequencySample) : RlsState (Fin 6) :=
  rlsRun s₀ R ((filterInformativeSamples w condRatioBound samples).map
    DrivelineFrequencySample.rlsPair)

/-- Resonant frequency $f_r$ (in Hz) decoded from the first two entries $(\hat{\alpha},
\hat{\beta})$ of an `RlsState (Fin 6)`. -/
@[expose]
noncomputable def estimatedResonantFrequency (s : RlsState (Fin 6)) : ℝ :=
  resonantFrequency (s.estimate 0) (s.estimate 1)

/-- Damping factor $\zeta$ decoded from the first two entries $(\hat{\alpha}, \hat{\beta})$ of an
`RlsState (Fin 6)`. -/
@[expose]
noncomputable def estimatedDampingFactor (s : RlsState (Fin 6)) : ℝ :=
  dampingFactor (s.estimate 0) (s.estimate 1)

/-- Positive-semidefiniteness of the RLS covariance matrix is preserved by
`drivelineOfflineOnlinePipeline` whenever `s₀.covariance` and `R` are positive semidefinite. -/
theorem drivelineOfflineOnlinePipeline_covariance_posSemidef
    (w : FrequencyWindow) (condRatioBound : ℝ)
    {s₀ : RlsState (Fin 6)} {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : s₀.covariance.PosSemidef) (hR : R.PosSemidef)
    (samples : List DrivelineFrequencySample) :
    (drivelineOfflineOnlinePipeline w condRatioBound s₀ R samples).covariance.PosSemidef :=
  rlsRun_covariance_posSemidef hR _ hP

/-- When the initial estimate equals `drivelineParamVec α β cer cei dr di` and every sample in
`samples` satisfies the two-input driveline transfer-function response with constant local load
torque `dr + j * di`, `drivelineOfflineOnlinePipeline` preserves the exact parameter vector and
modal parameters `(resonantFrequency α β, dampingFactor α β)`. -/
theorem drivelineOfflineOnlinePipeline_modal_recovery_of_true
    (w : FrequencyWindow) (condRatioBound : ℝ)
    {s₀ : RlsState (Fin 6)} (R : Matrix (Fin 2) (Fin 2) ℝ)
    (α β cer cei clr cli dr di τlr τli : ℝ)
    (hLoad : loadTorqueTerm clr cli τlr τli = (dr : ℂ) + Complex.I * (di : ℂ))
    (samples : List DrivelineFrequencySample)
    (hSamples : ∀ s ∈ samples,
      s.ω ≠ 0 ∧
      resonantDenominator α β s.ω ≠ 0 ∧
      ((s.Ωr : ℂ) + Complex.I * (s.Ωi : ℂ)) =
        drivelineSpeedOutput
          (drivelineTransferFunction α β ((cer : ℂ) + Complex.I * (cei : ℂ)))
          (drivelineTransferFunction α β ((clr : ℂ) + Complex.I * (cli : ℂ)))
          (fun _ ↦ (s.τer : ℂ) + Complex.I * (s.τei : ℂ))
          (fun _ ↦ (τlr : ℂ) + Complex.I * (τli : ℂ)) s.ω)
    (hs₀ : s₀.estimate = drivelineParamVec α β cer cei dr di) :
    let sEnd := drivelineOfflineOnlinePipeline w condRatioBound s₀ R samples
    sEnd.estimate = drivelineParamVec α β cer cei dr di ∧
      estimatedResonantFrequency sEnd = resonantFrequency α β ∧
      estimatedDampingFactor sEnd = dampingFactor α β := by
  have hPairs : ∀ p ∈ (filterInformativeSamples w condRatioBound samples).map
      DrivelineFrequencySample.rlsPair,
      p.1 = p.2.mulVec (drivelineParamVec α β cer cei dr di) := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨s, hs_inf, rfl⟩
    have hs_mem : s ∈ samples :=
      ((mem_filterInformativeSamples_iff w condRatioBound samples s).mp hs_inf).1
    obtain ⟨hω, hDenom, hSpeed⟩ := hSamples s hs_mem
    exact (driveline_speed_eq_iff_measurementVec_eq_mulVec
      s.ω α β cer cei clr cli dr di s.Ωr s.Ωi s.τer s.τei τlr τli
      hω hDenom hLoad).mp hSpeed
  have hEst : (drivelineOfflineOnlinePipeline w condRatioBound s₀ R samples).estimate =
      drivelineParamVec α β cer cei dr di :=
    rlsRun_estimate_of_true (drivelineParamVec α β cer cei dr di) R _ hPairs hs₀
  refine ⟨hEst, ?_, ?_⟩
  · simp [estimatedResonantFrequency, hEst]
  · simp [estimatedDampingFactor, hEst]

private theorem stacked_three_bijective_of_isUnit_det
    (s₁ s₂ s₃ : DrivelineFrequencySample)
    (hDet : IsUnit (drivelineStackedRegressor
      s₁.ω s₁.Ωr s₁.Ωi s₁.τer s₁.τei
      s₂.ω s₂.Ωr s₂.Ωi s₂.τer s₂.τei
      s₃.ω s₃.Ωr s₃.Ωi s₃.τer s₃.τei).det) :
    Function.Bijective (fun (x : Fin 6 → ℝ) (k : Fin 3) ↦
      ![s₁.regressorMatrix, s₂.regressorMatrix, s₃.regressorMatrix] k *ᵥ x) := by
  let M := drivelineStackedRegressor
    s₁.ω s₁.Ωr s₁.Ωi s₁.τer s₁.τei
    s₂.ω s₂.Ωr s₂.Ωi s₂.τer s₂.τei
    s₃.ω s₃.Ωr s₃.Ωi s₃.τer s₃.τei
  let H : Fin 3 → Matrix (Fin 2) (Fin 6) ℝ :=
    ![s₁.regressorMatrix, s₂.regressorMatrix, s₃.regressorMatrix]
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hDet
  constructor
  · intro x₁ x₂ hEq
    apply Matrix.mulVec_injective_of_isUnit hM_unit
    ext i
    fin_cases i
    · exact congrFun (congrFun hEq 0) 0
    · exact congrFun (congrFun hEq 0) 1
    · exact congrFun (congrFun hEq 1) 0
    · exact congrFun (congrFun hEq 1) 1
    · exact congrFun (congrFun hEq 2) 0
    · exact congrFun (congrFun hEq 2) 1
  · intro y
    let y6 : Fin 6 → ℝ := ![y 0 0, y 0 1, y 1 0, y 1 1, y 2 0, y 2 1]
    refine ⟨M⁻¹ *ᵥ y6, ?_⟩
    have hMul : M *ᵥ (M⁻¹ *ᵥ y6) = y6 := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv M hDet, one_mulVec]
    funext k j
    fin_cases k <;> fin_cases j
    · simpa [H, M, DrivelineFrequencySample.regressorMatrix, y6] using congrFun hMul 0
    · simpa [H, M, DrivelineFrequencySample.regressorMatrix, y6] using congrFun hMul 1
    · simpa [H, M, DrivelineFrequencySample.regressorMatrix, y6] using congrFun hMul 2
    · simpa [H, M, DrivelineFrequencySample.regressorMatrix, y6] using congrFun hMul 3
    · simpa [H, M, DrivelineFrequencySample.regressorMatrix, y6] using congrFun hMul 4
    · simpa [H, M, DrivelineFrequencySample.regressorMatrix, y6] using congrFun hMul 5

/-- Non-preloaded finite-step noiseless parameter and modal recovery for three informative
driveline samples: starting from an **arbitrary** prior estimate `x₀ : Fin 6 → ℝ` (with `P₀.PosDef`
and `R = 0`), when three informative samples have nonsingular $6 \times 6$ stacked regressor and
satisfy the two-input driveline transfer-function response, a single pipeline pass recovers
`drivelineParamVec α β cer cei dr di`, `resonantFrequency α β`, and `dampingFactor α β`
exactly. -/
theorem drivelineOfflineOnlinePipeline_zero_noise_recovery_of_three
    (w : FrequencyWindow) (condRatioBound : ℝ)
    (x₀ : Fin 6 → ℝ) {P₀ : Matrix (Fin 6) (Fin 6) ℝ} (hP₀ : P₀.PosDef)
    (α β cer cei clr cli dr di τlr τli : ℝ)
    (hLoad : loadTorqueTerm clr cli τlr τli = (dr : ℂ) + Complex.I * (di : ℂ))
    (s₁ s₂ s₃ : DrivelineFrequencySample)
    (samples : List DrivelineFrequencySample)
    (hInf : filterInformativeSamples w condRatioBound samples = [s₁, s₂, s₃])
    (hDet : IsUnit (drivelineStackedRegressor
      s₁.ω s₁.Ωr s₁.Ωi s₁.τer s₁.τei
      s₂.ω s₂.Ωr s₂.Ωi s₂.τer s₂.τei
      s₃.ω s₃.Ωr s₃.Ωi s₃.τer s₃.τei).det)
    (hSamples : ∀ s ∈ [s₁, s₂, s₃],
      s.ω ≠ 0 ∧
      resonantDenominator α β s.ω ≠ 0 ∧
      ((s.Ωr : ℂ) + Complex.I * (s.Ωi : ℂ)) =
        drivelineSpeedOutput
          (drivelineTransferFunction α β ((cer : ℂ) + Complex.I * (cei : ℂ)))
          (drivelineTransferFunction α β ((clr : ℂ) + Complex.I * (cli : ℂ)))
          (fun _ ↦ (s.τer : ℂ) + Complex.I * (s.τei : ℂ))
          (fun _ ↦ (τlr : ℂ) + Complex.I * (τli : ℂ)) s.ω) :
    let sEnd := drivelineOfflineOnlinePipeline w condRatioBound ⟨x₀, P₀⟩ 0 samples
    sEnd.estimate = drivelineParamVec α β cer cei dr di ∧
      estimatedResonantFrequency sEnd = resonantFrequency α β ∧
      estimatedDampingFactor sEnd = dampingFactor α β := by
  let xTrue := drivelineParamVec α β cer cei dr di
  let H : Fin 3 → Matrix (Fin 2) (Fin 6) ℝ :=
    ![s₁.regressorMatrix, s₂.regressorMatrix, s₃.regressorMatrix]
  have hBij : Function.Bijective (fun (x : Fin 6 → ℝ) (k : Fin 3) ↦ H k *ᵥ x) :=
    stacked_three_bijective_of_isUnit_det s₁ s₂ s₃ hDet
  have hMeas : ∀ s ∈ [s₁, s₂, s₃], s.measurementVec = s.regressorMatrix *ᵥ xTrue := by
    intro s hs
    obtain ⟨hω, hDenom, hSpeed⟩ := hSamples s hs
    exact (driveline_speed_eq_iff_measurementVec_eq_mulVec
      s.ω α β cer cei clr cli dr di s.Ωr s.Ωi s.τer s.τei τlr τli
      hω hDenom hLoad).mp hSpeed
  have hListEq :
      (filterInformativeSamples w condRatioBound samples).map DrivelineFrequencySample.rlsPair =
        List.ofFn (fun k : Fin 3 ↦ (H k *ᵥ xTrue, H k)) := by
    rw [hInf]
    have h₁ : s₁.measurementVec = H 0 *ᵥ xTrue := hMeas s₁ (by simp)
    have h₂ : s₂.measurementVec = H 1 *ᵥ xTrue := hMeas s₂ (by simp)
    have h₃ : s₃.measurementVec = H 2 *ᵥ xTrue := hMeas s₃ (by simp)
    simp [List.ofFn_succ, DrivelineFrequencySample.rlsPair, H, h₁, h₂, h₃]
  have hEst :
      (drivelineOfflineOnlinePipeline w condRatioBound ⟨x₀, P₀⟩ 0 samples).estimate = xTrue := by
    unfold drivelineOfflineOnlinePipeline
    rw [hListEq]
    exact rlsRun_zero_noise_estimate_eq_true x₀ xTrue hP₀ H hBij
  refine ⟨hEst, ?_, ?_⟩
  · simp [estimatedResonantFrequency, hEst, xTrue]
  · simp [estimatedDampingFactor, hEst, xTrue]

/-- Non-preloaded $O(1/N)$ convergence of the positive-definite offline-online RLS pipeline under
repeated sweeps: starting from an **arbitrary** prior estimate `x₀ : Fin 6 → ℝ` with `P₀.PosDef`
and `R.PosDef`, whenever `estimationFeasible w condRatioBound samples` holds and the informative
samples satisfy the two-input driveline transfer-function response, the squared estimation error
converges to zero. -/
theorem drivelineOfflineOnlinePipeline_posDef_error_converges
    (w : FrequencyWindow) (condRatioBound : ℝ)
    (x₀ : Fin 6 → ℝ) {P₀ : Matrix (Fin 6) (Fin 6) ℝ} (hP₀ : P₀.PosDef)
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R.PosDef)
    (α β cer cei clr cli dr di τlr τli : ℝ)
    (hLoad : loadTorqueTerm clr cli τlr τli = (dr : ℂ) + Complex.I * (di : ℂ))
    (samples : List DrivelineFrequencySample)
    (hFeas : estimationFeasible w condRatioBound samples)
    (hSamples : ∀ s ∈ filterInformativeSamples w condRatioBound samples,
      s.ω ≠ 0 ∧
      resonantDenominator α β s.ω ≠ 0 ∧
      ((s.Ωr : ℂ) + Complex.I * (s.Ωi : ℂ)) =
        drivelineSpeedOutput
          (drivelineTransferFunction α β ((cer : ℂ) + Complex.I * (cei : ℂ)))
          (drivelineTransferFunction α β ((clr : ℂ) + Complex.I * (cli : ℂ)))
          (fun _ ↦ (s.τer : ℂ) + Complex.I * (s.τei : ℂ))
          (fun _ ↦ (τlr : ℂ) + Complex.I * (τli : ℂ)) s.ω) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let inf := filterInformativeSamples w condRatioBound samples
      let pairs := inf.map DrivelineFrequencySample.rlsPair
      let sN := rlsRun ⟨x₀, P₀⟩ R (List.replicate N pairs).flatten
      let xTrue := drivelineParamVec α β cer cei dr di
      (sN.estimate - xTrue) ⬝ᵥ (sN.estimate - xTrue) < ε := by
  let inf := filterInformativeSamples w condRatioBound samples
  let xTrue := drivelineParamVec α β cer cei dr di
  let H : Fin inf.length → Matrix (Fin 2) (Fin 6) ℝ := fun k ↦ inf[k].regressorMatrix
  have hInj : Function.Injective (fun (x : Fin 6 → ℝ) (k : Fin inf.length) ↦ H k *ᵥ x) :=
    hFeas.2
  have hPairs : inf.map DrivelineFrequencySample.rlsPair =
      List.ofFn (fun k : Fin inf.length ↦ (H k *ᵥ xTrue, H k)) := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      have hi : i < inf.length := by simpa using hi₁
      simp only [List.getElem_map, List.getElem_ofFn, DrivelineFrequencySample.rlsPair, H]
      have hMem : inf[i]'hi ∈ inf := List.getElem_mem hi
      obtain ⟨hω, hDenom, hSpeed⟩ := hSamples (inf[i]'hi) hMem
      have hReg := (driveline_speed_eq_iff_measurementVec_eq_mulVec
        (inf[i]'hi).ω α β cer cei clr cli dr di (inf[i]'hi).Ωr (inf[i]'hi).Ωi
        (inf[i]'hi).τer (inf[i]'hi).τei τlr τli hω hDenom hLoad).mp hSpeed
      exact Prod.ext hReg rfl
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := rlsRun_posDef_error_converges x₀ xTrue hP₀ hR H hInj ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  let pairs := inf.map DrivelineFrequencySample.rlsPair
  change ((rlsRun ⟨x₀, P₀⟩ R (List.replicate N pairs).flatten).estimate - xTrue) ⬝ᵥ
    ((rlsRun ⟨x₀, P₀⟩ R (List.replicate N pairs).flatten).estimate - xTrue) < ε
  dsimp only [pairs]
  rw [hPairs]
  exact hN₀ N hN

/-- The estimate produced by `drivelineOfflineOnlinePipeline` is the unique global minimizer of
the canonical regularized least-squares objective `Matrix.rlsCost` over the filtered informative
samples. -/
theorem drivelineOfflineOnlinePipeline_isMinOn_rlsCost
    (w : FrequencyWindow) (condRatioBound : ℝ)
    (x₀ : Fin 6 → ℝ) {P₀ : Matrix (Fin 6) (Fin 6) ℝ} (hP₀ : P₀.PosDef)
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R.PosDef)
    (samples : List DrivelineFrequencySample) :
    let inf := filterInformativeSamples w condRatioBound samples
    let H : ℕ → Matrix (Fin 2) (Fin 6) ℝ :=
      fun i ↦ if h : i < inf.length then inf[i].regressorMatrix else 0
    let z : ℕ → Fin 2 → ℝ :=
      fun i ↦ if h : i < inf.length then inf[i].measurementVec else 0
    IsMinOn (Matrix.rlsCost P₀ x₀ H (fun _ ↦ R⁻¹) z inf.length) Set.univ
      (drivelineOfflineOnlinePipeline w condRatioBound ⟨x₀, P₀⟩ R samples).estimate := by
  intro inf H z
  have hMap :
      inf.map DrivelineFrequencySample.rlsPair =
        List.ofFn (fun i : Fin inf.length ↦ (z i, H i)) := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp [H, z, DrivelineFrequencySample.rlsPair]
  change IsMinOn (Matrix.rlsCost P₀ x₀ H (fun _ ↦ R⁻¹) z inf.length) Set.univ
    (rlsRun ⟨x₀, P₀⟩ R (inf.map DrivelineFrequencySample.rlsPair)).estimate
  rw [hMap]
  exact isMinOn_rlsCost_of_rlsRun hP₀ hR x₀ H z inf.length

end OfflineOnlinePipeline

/-! ### Section II-A Simulation Case-Study Benchmark (Unit-Consistent, Non-Preloaded) -/

section SimulationBenchmark

/-- Minimum sweep frequency $f_{\min} = 8\text{ Hz}$ stated in Section II-A (`main.tex` line
255). -/
@[expose]
def simFreqMinHz : ℝ := 8

/-- Maximum sweep frequency $f_{\max} = 12\text{ Hz}$ stated in Section II-A (`main.tex` line
255). -/
@[expose]
def simFreqMaxHz : ℝ := 12

/-- Actual resonant frequency $f_r = 9.8\text{ Hz}$ stated in Section II-A (`main.tex` line 255).
-/
@[expose]
noncomputable def simResonantFreqHz : ℝ := 49 / 5

/-- Steady-state damping factor $\zeta = 0.02$ from Section II-A Figure 5 (`figures/fr_zeta.pdf`).
Note that `main.tex` prose specifies $f_{\min} = 8\text{ Hz}$, $f_{\max} = 12\text{ Hz}$, and
$f_r = 9.8\text{ Hz}$ explicitly while the asymptotic damping factor $\zeta \approx 0.02$ is
read from Figure 5 (`figures/fr_zeta.pdf`). -/
@[expose]
noncomputable def simDampingFactor : ℝ := 1 / 50

/-- Minimum sweep angular frequency $\omega_{\min} = 2\pi f_{\min} = 16\pi\text{ rad/s}$. -/
@[expose]
noncomputable def simFreqMinRad : ℝ := 2 * Real.pi * simFreqMinHz

/-- Maximum sweep angular frequency $\omega_{\max} = 2\pi f_{\max} = 24\pi\text{ rad/s}$. -/
@[expose]
noncomputable def simFreqMaxRad : ℝ := 2 * Real.pi * simFreqMaxHz

/-- Resonant angular frequency $\omega_r = 2\pi f_r = 2\pi \cdot 9.8\text{ rad/s}$. -/
@[expose]
noncomputable def simResonantFreqRad : ℝ := 2 * Real.pi * simResonantFreqHz

/-- Unit-consistent angular-frequency sweep window $[16\pi, 24\pi]\text{ rad/s}$ corresponding to
$[f_{\min}, f_{\max}] = [8, 12]\text{ Hz}$ in Section II-A. -/
@[expose]
noncomputable def simFrequencyWindow : FrequencyWindow where
  ωMin := simFreqMinRad
  ωMax := simFreqMaxRad
  le_max := by
    unfold simFreqMinRad simFreqMaxRad simFreqMinHz simFreqMaxHz
    nlinarith [Real.pi_pos]

/-- The Section II-A resonant angular frequency $2\pi \cdot 9.8\text{ rad/s}$ lies strictly inside
the angular-frequency sweep window $[2\pi \cdot 8, 2\pi \cdot 12]\text{ rad/s}$. -/
theorem simFrequencyWindow_contains_simResonantFreqRad :
    simFrequencyWindow.Contains simResonantFreqRad := by
  rw [FrequencyWindow.contains_iff]
  unfold simFrequencyWindow simFreqMinRad simFreqMaxRad
    simResonantFreqRad simFreqMinHz simFreqMaxHz simResonantFreqHz
  constructor <;> nlinarith [Real.pi_pos]

/-- The Section II-A sweep window $[16\pi, 24\pi]\text{ rad/s}$ equals the symmetric 20% relative
band `FrequencyWindow.ofRelativeBand (2 * Real.pi * 10) (1 / 5)` around $10\text{ Hz}$
($20\pi\text{ rad/s}$). -/
theorem simFrequencyWindow_eq_ofRelativeBand :
    FrequencyWindow.ofRelativeBand (2 * Real.pi * 10) (1 / 5)
      (by positivity) (by norm_num) (by norm_num) = simFrequencyWindow := by
  have hMin : (1 - 1 / 5) * (2 * Real.pi * 10) = simFreqMinRad := by
    unfold simFreqMinRad simFreqMinHz
    ring
  have hMax : (1 + 1 / 5) * (2 * Real.pi * 10) = simFreqMaxRad := by
    unfold simFreqMaxRad simFreqMaxHz
    ring
  change (⟨(1 - 1 / 5) * (2 * Real.pi * 10), (1 + 1 / 5) * (2 * Real.pi * 10), _⟩ :
      FrequencyWindow) = ⟨simFreqMinRad, simFreqMaxRad, _⟩
  simp only [FrequencyWindow.mk.injEq]
  exact ⟨hMin, hMax⟩

/-- Stiffness parameter $\beta = (2\pi f_r)^2 / (1 - \zeta^2)$ for the Section II-A benchmark. -/
@[expose]
noncomputable def simBeta : ℝ :=
  betaOfModal simResonantFreqHz simDampingFactor

/-- Damping parameter $\alpha = \zeta \sqrt{\beta}$ for the Section II-A benchmark. -/
@[expose]
noncomputable def simAlpha : ℝ :=
  alphaOfModal simResonantFreqHz simDampingFactor

theorem simBeta_eq : simBeta = (2 * Real.pi * (49 / 5)) ^ 2 / (2499 / 2500) := by
  change (2 * Real.pi * simResonantFreqHz) ^ 2 / (1 - simDampingFactor ^ 2) =
    (2 * Real.pi * (49 / 5)) ^ 2 / (2499 / 2500)
  unfold simResonantFreqHz simDampingFactor
  norm_num

theorem simAlpha_eq : simAlpha = (2 * Real.pi * (49 / 5)) / Real.sqrt 2499 := by
  change simDampingFactor * Real.sqrt simBeta = (2 * Real.pi * (49 / 5)) / Real.sqrt 2499
  rw [simBeta_eq]
  have h1 : (2 * Real.pi * (49 / 5)) ^ 2 / (2499 / 2500) =
      (2 * Real.pi * (49 / 5) * 50) ^ 2 / 2499 := by ring
  rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  unfold simDampingFactor
  ring

theorem simBeta_pos : 0 < simBeta := by
  rw [simBeta_eq]
  positivity

theorem simAlpha_pos : 0 < simAlpha := by
  rw [simAlpha_eq]
  positivity

theorem simAlpha_sq_lt_simBeta : simAlpha ^ 2 < simBeta := by
  rw [simAlpha_eq, simBeta_eq, div_pow, Real.sq_sqrt (by norm_num)]
  have hPos : 0 < (2 * Real.pi * (49 / 5)) ^ 2 := by positivity
  nlinarith

theorem resonantFrequency_simAlpha_simBeta :
    resonantFrequency simAlpha simBeta = simResonantFreqHz :=
  resonantFrequency_alphaOfModal_betaOfModal (by norm_num [simResonantFreqHz])
    (by norm_num [simDampingFactor])

theorem dampingFactor_simAlpha_simBeta :
    dampingFactor simAlpha simBeta = simDampingFactor :=
  dampingFactor_alphaOfModal_betaOfModal (by norm_num [simResonantFreqHz])
    (by norm_num [simDampingFactor])

/-- True 6-element driveline parameter vector for the Section II-A modal benchmark with electrical
and load torque gains `(cer, cei, dr, di)`. -/
@[expose]
noncomputable def simParamVec (cer cei dr di : ℝ) : Fin 6 → ℝ :=
  drivelineParamVec simAlpha simBeta cer cei dr di

/-- Constructs an exact driveline frequency sample at angular frequency `ω` (rad/s) and shaft
speed DFT `(Ωr, Ωi)` corresponding to `simAlpha, simBeta` and unit gains `c_e = 1, d = 1`. -/
@[expose]
noncomputable def mkSimSample (ω Ωr Ωi : ℝ) : DrivelineFrequencySample where
  ω := ω
  Ωr := Ωr
  Ωi := Ωi
  τer := -2 * simAlpha * ω ^ 2 * Ωr - ω * (simBeta - ω ^ 2) * Ωi - 1
  τei := ω * (simBeta - ω ^ 2) * Ωr - 2 * simAlpha * ω ^ 2 * Ωi

private theorem mkSimSample_speed_eq (ω Ωr Ωi : ℝ) (hω : ω ≠ 0) :
    ((Ωr : ℂ) + Complex.I * (Ωi : ℂ)) =
      drivelineSpeedOutput
        (drivelineTransferFunction simAlpha simBeta ((1 : ℝ) + Complex.I * (0 : ℝ)))
        (drivelineTransferFunction simAlpha simBeta ((1 : ℝ) + Complex.I * (0 : ℝ)))
        (fun _ ↦ (((mkSimSample ω Ωr Ωi).τer : ℝ) : ℂ) +
          Complex.I * (((mkSimSample ω Ωr Ωi).τei : ℝ) : ℂ))
        (fun _ ↦ ((1 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) ω := by
  have hDenom : resonantDenominator simAlpha simBeta ω ≠ 0 :=
    resonantDenominator_ne_zero_of_pos_of_ne_zero simBeta_pos simAlpha_pos.ne' ω
  have hLoad : loadTorqueTerm 1 0 1 0 = ((1 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by
    rw [loadTorqueTerm_eq_iff]
    norm_num
  rw [driveline_speed_eq_iff_measurementVec_eq_mulVec
    ω simAlpha simBeta 1 0 1 0 1 0 Ωr Ωi
    (mkSimSample ω Ωr Ωi).τer (mkSimSample ω Ωr Ωi).τei 1 0 hω hDenom hLoad]
  rw [funext_iff, Fin.forall_fin_two]
  simp only [drivelineMeasurementVec_zero, drivelineMeasurementVec_one,
    drivelineRegressorMatrix_mulVec_zero, drivelineRegressorMatrix_mulVec_one,
    drivelineParamVec_zero, drivelineParamVec_one, drivelineParamVec_two,
    drivelineParamVec_three, drivelineParamVec_four, drivelineParamVec_five, mkSimSample]
  constructor <;> ring

private theorem drivelineGramMatrix_trace_sq_le_five_mul_det
    {ω Ωr Ωi τer τei : ℝ}
    (hBound : (4 * ω ^ 4 - ω ^ 2) ^ 2 * (Ωr ^ 2 + Ωi ^ 2) ^ 2 ≤ (τer ^ 2 + τei ^ 2) ^ 2) :
    (drivelineGramMatrix ω Ωr Ωi τer τei).trace ^ 2 ≤
      5 * (drivelineGramMatrix ω Ωr Ωi τer τei).det := by
  have hId :
      (drivelineGramMatrix ω Ωr Ωi τer τei).trace ^ 2 -
        4 * (drivelineGramMatrix ω Ωr Ωi τer τei).det =
        (4 * ω ^ 4 - ω ^ 2) ^ 2 * (Ωr ^ 2 + Ωi ^ 2) ^ 2 := by
    rw [drivelineGramMatrix_trace, drivelineGramMatrix_det]
    ring
  have hDet : 1 + (τer ^ 2 + τei ^ 2) ^ 2 ≤ (drivelineGramMatrix ω Ωr Ωi τer τei).det :=
    drivelineGramMatrix_det_ge ω Ωr Ωi τer τei
  linarith

private theorem sqrt_2499_gt_49 : (49 : ℝ) < Real.sqrt 2499 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private theorem sqrt_2499_lt_50 : Real.sqrt 2499 < 50 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- First benchmark sample at $9\text{ Hz}$ ($\omega_1 = 18\pi\text{ rad/s}$). -/
@[expose]
noncomputable def simBenchmarkSample₁ : DrivelineFrequencySample :=
  mkSimSample (18 * Real.pi) 0 1

/-- Second benchmark sample at $10\text{ Hz}$ ($\omega_2 = 20\pi\text{ rad/s}$). -/
@[expose]
noncomputable def simBenchmarkSample₂ : DrivelineFrequencySample :=
  mkSimSample (20 * Real.pi) 1 0

/-- Third benchmark sample at $11\text{ Hz}$ ($\omega_3 = 22\pi\text{ rad/s}$). -/
@[expose]
noncomputable def simBenchmarkSample₃ : DrivelineFrequencySample :=
  mkSimSample (22 * Real.pi) 1 1

/-- Three-frequency Section II-A benchmark sample list inside $[16\pi, 24\pi]\text{ rad/s}$. -/
@[expose]
noncomputable def simBenchmarkSamples : List DrivelineFrequencySample :=
  [simBenchmarkSample₁, simBenchmarkSample₂, simBenchmarkSample₃]

private theorem simBeta_lt_3816 : simBeta < 3816 := by
  have hPi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  rw [simBeta_eq]
  have hPi2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
  have hNum : (2 * Real.pi * (49 / 5)) ^ 2 < 3816 * (2499 / 2500 : ℝ) := by nlinarith
  exact (div_lt_iff₀ (by norm_num)).mpr hNum

private theorem simBenchmarkSample₁_informative :
    simBenchmarkSample₁.IsInformative simFrequencyWindow 5 := by
  have hPi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hPi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hSq_lo : (49 : ℝ) < Real.sqrt 2499 := sqrt_2499_gt_49
  have hSq_pos : 0 < Real.sqrt 2499 := lt_trans (by norm_num) hSq_lo
  have hWin : simFrequencyWindow.Contains simBenchmarkSample₁.ω := by
    rw [FrequencyWindow.contains_iff]
    unfold simFrequencyWindow simFreqMinRad simFreqMaxRad
      simFreqMinHz simFreqMaxHz simBenchmarkSample₁ mkSimSample
    constructor <;> nlinarith [Real.pi_pos]
  have hω : simBenchmarkSample₁.ω ≠ 0 := by
    unfold simBenchmarkSample₁ mkSimSample
    positivity
  have hΩ : simBenchmarkSample₁.Ωr ≠ 0 ∨ simBenchmarkSample₁.Ωi ≠ 0 :=
    Or.inr (by norm_num [simBenchmarkSample₁, mkSimSample])
  have hBeta_lo : 3789 < simBeta := by
    rw [simBeta_eq]
    have hPi2 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    have hNum : 3789 * (2499 / 2500 : ℝ) < (2 * Real.pi * (49 / 5)) ^ 2 := by nlinarith
    exact (lt_div_iff₀ (by norm_num)).mpr hNum
  have hBeta_hi : simBeta < 3816 := simBeta_lt_3816
  have hTer_neg : simBenchmarkSample₁.τer < -32400 := by
    unfold simBenchmarkSample₁ mkSimSample
    dsimp only
    have hω_lo : 56.52 < 18 * Real.pi := by linarith
    have hω_hi : 18 * Real.pi < 56.7 := by linarith
    have hω2_hi : (18 * Real.pi) ^ 2 < 56.7 ^ 2 := by nlinarith
    have hDiff : 574 < simBeta - (18 * Real.pi) ^ 2 := by linarith
    have hProd : 56.52 * 574 < 18 * Real.pi * (simBeta - (18 * Real.pi) ^ 2) := by nlinarith
    linarith
  have hTau : simBenchmarkSample₁.τer ≠ 0 ∨ simBenchmarkSample₁.τei ≠ 0 :=
    Or.inl (ne_of_lt (lt_trans hTer_neg (by norm_num)))
  have hDom : 4 * simBenchmarkSample₁.ω ^ 4 ≤ simBenchmarkSample₁.τer ^ 2 := by
    have hω_hi : simBenchmarkSample₁.ω < 56.7 := by
      unfold simBenchmarkSample₁ mkSimSample
      linarith
    have hω_nn : 0 ≤ simBenchmarkSample₁.ω := by
      unfold simBenchmarkSample₁ mkSimSample
      positivity
    have hω2_hi : simBenchmarkSample₁.ω ^ 2 < 56.7 ^ 2 := by nlinarith
    have hω4_hi : simBenchmarkSample₁.ω ^ 4 < 56.7 ^ 4 := by nlinarith
    have hTer2 : (-32400 : ℝ) ^ 2 < simBenchmarkSample₁.τer ^ 2 := by nlinarith [hTer_neg]
    linarith
  exact ⟨hWin, hω, hΩ, hTau, by
    refine drivelineGramMatrix_trace_sq_le_five_mul_det ?_
    have hSq : (4 * simBenchmarkSample₁.ω ^ 4 - simBenchmarkSample₁.ω ^ 2) *
        (simBenchmarkSample₁.Ωr ^ 2 + simBenchmarkSample₁.Ωi ^ 2) ≤
        simBenchmarkSample₁.τer ^ 2 + simBenchmarkSample₁.τei ^ 2 := by
      have h1 : 0 ≤ simBenchmarkSample₁.ω ^ 2 := sq_nonneg _
      have h2 : 0 ≤ simBenchmarkSample₁.τei ^ 2 := sq_nonneg _
      have hΩsq : simBenchmarkSample₁.Ωr ^ 2 + simBenchmarkSample₁.Ωi ^ 2 = 1 := by
        simp [simBenchmarkSample₁, mkSimSample]
      rw [hΩsq, mul_one]
      linarith
    have hLHS_nn : 0 ≤ (4 * simBenchmarkSample₁.ω ^ 4 - simBenchmarkSample₁.ω ^ 2) *
        (simBenchmarkSample₁.Ωr ^ 2 + simBenchmarkSample₁.Ωi ^ 2) := by
      have hω1 : 1 ≤ simBenchmarkSample₁.ω := by
        unfold simBenchmarkSample₁ mkSimSample
        linarith
      have hω2 : 1 ≤ simBenchmarkSample₁.ω ^ 2 := by nlinarith
      have hSub : 0 ≤ 4 * simBenchmarkSample₁.ω ^ 4 - simBenchmarkSample₁.ω ^ 2 := by nlinarith
      positivity
    simpa [mul_pow] using pow_le_pow_left₀ hLHS_nn hSq 2⟩

private theorem simBenchmarkSample₂_informative :
    simBenchmarkSample₂.IsInformative simFrequencyWindow 5 := by
  have hPi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hPi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hWin : simFrequencyWindow.Contains simBenchmarkSample₂.ω := by
    rw [FrequencyWindow.contains_iff]
    unfold simFrequencyWindow simFreqMinRad simFreqMaxRad
      simFreqMinHz simFreqMaxHz simBenchmarkSample₂ mkSimSample
    constructor <;> nlinarith [Real.pi_pos]
  have hω : simBenchmarkSample₂.ω ≠ 0 := by
    unfold simBenchmarkSample₂ mkSimSample
    positivity
  have hΩ : simBenchmarkSample₂.Ωr ≠ 0 ∨ simBenchmarkSample₂.Ωi ≠ 0 :=
    Or.inl (by norm_num [simBenchmarkSample₂, mkSimSample])
  have hBeta_hi : simBeta < 3816 := simBeta_lt_3816
  have hTei_neg : simBenchmarkSample₂.τei < -8028 := by
    unfold simBenchmarkSample₂ mkSimSample
    dsimp only
    have hω_lo : 62.8 < 20 * Real.pi := by linarith
    have hω2_lo : 62.8 ^ 2 < (20 * Real.pi) ^ 2 := by nlinarith
    have hDiff : simBeta - (20 * Real.pi) ^ 2 < -127.84 := by linarith
    have hProd : 20 * Real.pi * (simBeta - (20 * Real.pi) ^ 2) < 62.8 * (-127.84) := by nlinarith
    linarith
  have hTau : simBenchmarkSample₂.τer ≠ 0 ∨ simBenchmarkSample₂.τei ≠ 0 :=
    Or.inr (ne_of_lt (lt_trans hTei_neg (by norm_num)))
  have hDom : 4 * simBenchmarkSample₂.ω ^ 4 ≤ simBenchmarkSample₂.τei ^ 2 := by
    have hω_hi : simBenchmarkSample₂.ω < 63 := by
      unfold simBenchmarkSample₂ mkSimSample
      linarith
    have hω_nn : 0 ≤ simBenchmarkSample₂.ω := by
      unfold simBenchmarkSample₂ mkSimSample
      positivity
    have hω2_hi : simBenchmarkSample₂.ω ^ 2 < 63 ^ 2 := by nlinarith
    have hω4_hi : simBenchmarkSample₂.ω ^ 4 < 63 ^ 4 := by nlinarith
    have hTei2 : (-8028 : ℝ) ^ 2 < simBenchmarkSample₂.τei ^ 2 := by nlinarith [hTei_neg]
    linarith
  exact ⟨hWin, hω, hΩ, hTau, by
    refine drivelineGramMatrix_trace_sq_le_five_mul_det ?_
    have hSq : (4 * simBenchmarkSample₂.ω ^ 4 - simBenchmarkSample₂.ω ^ 2) *
        (simBenchmarkSample₂.Ωr ^ 2 + simBenchmarkSample₂.Ωi ^ 2) ≤
        simBenchmarkSample₂.τer ^ 2 + simBenchmarkSample₂.τei ^ 2 := by
      have h1 : 0 ≤ simBenchmarkSample₂.ω ^ 2 := sq_nonneg _
      have h2 : 0 ≤ simBenchmarkSample₂.τer ^ 2 := sq_nonneg _
      have hΩsq : simBenchmarkSample₂.Ωr ^ 2 + simBenchmarkSample₂.Ωi ^ 2 = 1 := by
        simp [simBenchmarkSample₂, mkSimSample]
      rw [hΩsq, mul_one]
      linarith
    have hLHS_nn : 0 ≤ (4 * simBenchmarkSample₂.ω ^ 4 - simBenchmarkSample₂.ω ^ 2) *
        (simBenchmarkSample₂.Ωr ^ 2 + simBenchmarkSample₂.Ωi ^ 2) := by
      have hω1 : 1 ≤ simBenchmarkSample₂.ω := by
        unfold simBenchmarkSample₂ mkSimSample
        linarith
      have hω2 : 1 ≤ simBenchmarkSample₂.ω ^ 2 := by nlinarith
      have hSub : 0 ≤ 4 * simBenchmarkSample₂.ω ^ 4 - simBenchmarkSample₂.ω ^ 2 := by nlinarith
      positivity
    simpa [mul_pow] using pow_le_pow_left₀ hLHS_nn hSq 2⟩

private theorem simBenchmarkSample₃_informative :
    simBenchmarkSample₃.IsInformative simFrequencyWindow 5 := by
  have hPi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hPi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hWin : simFrequencyWindow.Contains simBenchmarkSample₃.ω := by
    rw [FrequencyWindow.contains_iff]
    unfold simFrequencyWindow simFreqMinRad simFreqMaxRad
      simFreqMinHz simFreqMaxHz simBenchmarkSample₃ mkSimSample
    constructor <;> nlinarith [Real.pi_pos]
  have hω : simBenchmarkSample₃.ω ≠ 0 := by
    unfold simBenchmarkSample₃ mkSimSample
    positivity
  have hΩ : simBenchmarkSample₃.Ωr ≠ 0 ∨ simBenchmarkSample₃.Ωi ≠ 0 :=
    Or.inl (by norm_num [simBenchmarkSample₃, mkSimSample])
  have hBeta_hi : simBeta < 3816 := simBeta_lt_3816
  have hTei_neg : simBenchmarkSample₃.τei < -66000 := by
    unfold simBenchmarkSample₃ mkSimSample
    dsimp only
    have hω_lo : 69.08 < 22 * Real.pi := by linarith
    have hω2_lo : 69.08 ^ 2 < (22 * Real.pi) ^ 2 := by nlinarith
    have hDiff : simBeta - (22 * Real.pi) ^ 2 < -956 := by linarith
    have hAlpha_nn : 0 ≤ 2 * simAlpha * (22 * Real.pi) ^ 2 := by
      have ha := simAlpha_pos.le
      positivity
    have hProd : 22 * Real.pi * (simBeta - (22 * Real.pi) ^ 2) < 69.08 * (-956) := by nlinarith
    linarith
  have hTau : simBenchmarkSample₃.τer ≠ 0 ∨ simBenchmarkSample₃.τei ≠ 0 :=
    Or.inr (ne_of_lt (lt_trans hTei_neg (by norm_num)))
  have hDom : 8 * simBenchmarkSample₃.ω ^ 4 ≤ simBenchmarkSample₃.τei ^ 2 := by
    have hω_hi : simBenchmarkSample₃.ω < 69.3 := by
      unfold simBenchmarkSample₃ mkSimSample
      linarith
    have hω_nn : 0 ≤ simBenchmarkSample₃.ω := by
      unfold simBenchmarkSample₃ mkSimSample
      positivity
    have hω2_hi : simBenchmarkSample₃.ω ^ 2 < 69.3 ^ 2 := by nlinarith
    have hω4_hi : simBenchmarkSample₃.ω ^ 4 < 69.3 ^ 4 := by nlinarith
    have hTei2 : (-66000 : ℝ) ^ 2 < simBenchmarkSample₃.τei ^ 2 := by nlinarith [hTei_neg]
    linarith
  exact ⟨hWin, hω, hΩ, hTau, by
    refine drivelineGramMatrix_trace_sq_le_five_mul_det ?_
    have hSq : (4 * simBenchmarkSample₃.ω ^ 4 - simBenchmarkSample₃.ω ^ 2) *
        (simBenchmarkSample₃.Ωr ^ 2 + simBenchmarkSample₃.Ωi ^ 2) ≤
        simBenchmarkSample₃.τer ^ 2 + simBenchmarkSample₃.τei ^ 2 := by
      have h1 : 0 ≤ simBenchmarkSample₃.ω ^ 2 := sq_nonneg _
      have h2 : 0 ≤ simBenchmarkSample₃.τer ^ 2 := sq_nonneg _
      have hΩsq : simBenchmarkSample₃.Ωr ^ 2 + simBenchmarkSample₃.Ωi ^ 2 = 2 := by
        simp [simBenchmarkSample₃, mkSimSample]
        norm_num
      rw [hΩsq]
      linarith
    have hLHS_nn : 0 ≤ (4 * simBenchmarkSample₃.ω ^ 4 - simBenchmarkSample₃.ω ^ 2) *
        (simBenchmarkSample₃.Ωr ^ 2 + simBenchmarkSample₃.Ωi ^ 2) := by
      have hω1 : 1 ≤ simBenchmarkSample₃.ω := by
        unfold simBenchmarkSample₃ mkSimSample
        linarith
      have hω2 : 1 ≤ simBenchmarkSample₃.ω ^ 2 := by nlinarith
      have hSub : 0 ≤ 4 * simBenchmarkSample₃.ω ^ 4 - simBenchmarkSample₃.ω ^ 2 := by nlinarith
      positivity
    simpa [mul_pow] using pow_le_pow_left₀ hLHS_nn hSq 2⟩

private def benchmarkElimLeftRat : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of
    ![![-1, 0, 1, 0, 0, 0],
      ![0, -1, 0, 1, 0, 0],
      ![-1, 0, 0, 0, 1, 0],
      ![0, -1, 0, 0, 0, 1],
      ![1, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0]]

private def benchmarkElimLeftInvRat : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of
    ![![0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 1],
      ![1, 0, 0, 0, 1, 0],
      ![0, 1, 0, 0, 0, 1],
      ![0, 0, 1, 0, 1, 0],
      ![0, 0, 0, 1, 0, 1]]

private noncomputable def benchmarkElimLeft : Matrix (Fin 6) (Fin 6) ℝ :=
  benchmarkElimLeftRat.map (Rat.castHom ℝ)

private theorem isUnit_benchmarkElimLeft_det : IsUnit benchmarkElimLeft.det := by
  have hRat : benchmarkElimLeftRat * benchmarkElimLeftInvRat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [benchmarkElimLeftRat, benchmarkElimLeftInvRat, Matrix.mul_apply,
        Fin.sum_univ_six]
  have hMul : benchmarkElimLeft * benchmarkElimLeftInvRat.map (Rat.castHom ℝ) = 1 := by
    rw [benchmarkElimLeft, ← Matrix.map_mul, hRat,
      Matrix.map_one (Rat.castHom ℝ) (map_zero _) (map_one _)]
  rw [isUnit_iff_exists_inv]
  refine ⟨(benchmarkElimLeftInvRat.map (Rat.castHom ℝ)).det, ?_⟩
  rw [← Matrix.det_mul, hMul, Matrix.det_one]

private def benchmarkPermEquiv : Fin 4 ⊕ Fin 2 ≃ Fin 6 where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inl 2 => 2
    | Sum.inl 3 => 3
    | Sum.inr 0 => 4
    | Sum.inr 1 => 5
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inl 2
    | 3 => Sum.inl 3
    | 4 => Sum.inr 0
    | 5 => Sum.inr 1
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem det_benchmarkElimLeft_mul_eq
    (M : Matrix (Fin 6) (Fin 6) ℝ)
    (h40 : M 0 4 = 1) (h41 : M 0 5 = 0) (h42 : M 1 4 = 0) (h43 : M 1 5 = 1)
    (h24 : M 2 4 = 1) (h25 : M 2 5 = 0) (h34 : M 3 4 = 0) (h35 : M 3 5 = 1)
    (h44 : M 4 4 = 1) (h45 : M 4 5 = 0) (h54 : M 5 4 = 0) (h55 : M 5 5 = 1) :
    (benchmarkElimLeft * M).det =
      (Matrix.of (fun i j : Fin 4 ↦
        (benchmarkElimLeft * M) (i.castAdd 2) (j.castAdd 2))).det := by
  let N := benchmarkElimLeft * M
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of (fun i j : Fin 4 ↦ N (i.castAdd 2) (j.castAdd 2))
  have hBlocks : N.submatrix benchmarkPermEquiv benchmarkPermEquiv =
      Matrix.fromBlocks A 0
        (Matrix.of fun (i : Fin 2) (j : Fin 4) ↦ N (Fin.natAdd 4 i) (j.castAdd 2))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · fin_cases i <;> fin_cases j <;> simp [A, benchmarkPermEquiv]
    · fin_cases i <;> fin_cases j <;>
        simp [N, benchmarkElimLeft, benchmarkElimLeftRat, benchmarkPermEquiv,
          Matrix.mul_apply, Fin.sum_univ_six, h40, h41, h42, h43, h24, h25, h34, h35,
          h44, h45, h54, h55]
    · fin_cases i <;> fin_cases j <;> simp [benchmarkPermEquiv]
    · fin_cases i <;> fin_cases j <;>
        simp [N, benchmarkElimLeft, benchmarkElimLeftRat, benchmarkPermEquiv,
          Matrix.mul_apply, Fin.sum_univ_six, h40, h41, h42, h43]
  have hDet : (N.submatrix benchmarkPermEquiv benchmarkPermEquiv).det = N.det :=
    Matrix.det_submatrix_equiv_self benchmarkPermEquiv N
  rw [← hDet, hBlocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

private noncomputable def simStackedMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![![2 * simBenchmarkSample₁.ω ^ 2 * simBenchmarkSample₁.Ωr,
        simBenchmarkSample₁.ω * simBenchmarkSample₁.Ωi,
        simBenchmarkSample₁.τer, -simBenchmarkSample₁.τei, 1, 0],
      ![2 * simBenchmarkSample₁.ω ^ 2 * simBenchmarkSample₁.Ωi,
        -simBenchmarkSample₁.ω * simBenchmarkSample₁.Ωr,
        simBenchmarkSample₁.τei, simBenchmarkSample₁.τer, 0, 1],
      ![2 * simBenchmarkSample₂.ω ^ 2 * simBenchmarkSample₂.Ωr,
        simBenchmarkSample₂.ω * simBenchmarkSample₂.Ωi,
        simBenchmarkSample₂.τer, -simBenchmarkSample₂.τei, 1, 0],
      ![2 * simBenchmarkSample₂.ω ^ 2 * simBenchmarkSample₂.Ωi,
        -simBenchmarkSample₂.ω * simBenchmarkSample₂.Ωr,
        simBenchmarkSample₂.τei, simBenchmarkSample₂.τer, 0, 1],
      ![2 * simBenchmarkSample₃.ω ^ 2 * simBenchmarkSample₃.Ωr,
        simBenchmarkSample₃.ω * simBenchmarkSample₃.Ωi,
        simBenchmarkSample₃.τer, -simBenchmarkSample₃.τei, 1, 0],
      ![2 * simBenchmarkSample₃.ω ^ 2 * simBenchmarkSample₃.Ωi,
        -simBenchmarkSample₃.ω * simBenchmarkSample₃.Ωr,
        simBenchmarkSample₃.τei, simBenchmarkSample₃.τer, 0, 1]]

private theorem drivelineStacked_eq_simStackedMatrix :
    drivelineStackedRegressor
      simBenchmarkSample₁.ω simBenchmarkSample₁.Ωr simBenchmarkSample₁.Ωi
        simBenchmarkSample₁.τer simBenchmarkSample₁.τei
      simBenchmarkSample₂.ω simBenchmarkSample₂.Ωr simBenchmarkSample₂.Ωi
        simBenchmarkSample₂.τer simBenchmarkSample₂.τei
      simBenchmarkSample₃.ω simBenchmarkSample₃.Ωr simBenchmarkSample₃.Ωi
        simBenchmarkSample₃.τer simBenchmarkSample₃.τei =
      simStackedMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private noncomputable def simElim4x4 : Matrix (Fin 4) (Fin 4) ℝ :=
  let M := simStackedMatrix
  Matrix.of
    ![![M 2 0 - M 0 0, M 2 1 - M 0 1, M 2 2 - M 0 2, M 2 3 - M 0 3],
      ![M 3 0 - M 1 0, M 3 1 - M 1 1, M 3 2 - M 1 2, M 3 3 - M 1 3],
      ![M 4 0 - M 0 0, M 4 1 - M 0 1, M 4 2 - M 0 2, M 4 3 - M 0 3],
      ![M 5 0 - M 1 0, M 5 1 - M 1 1, M 5 2 - M 1 2, M 5 3 - M 1 3]]

private theorem elim_mul_simStackedMatrix_eq :
    Matrix.of (fun i j : Fin 4 ↦
      (benchmarkElimLeft * simStackedMatrix) (i.castAdd 2) (j.castAdd 2)) = simElim4x4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [simElim4x4, benchmarkElimLeft, benchmarkElimLeftRat,
      Matrix.mul_apply, Fin.sum_univ_six] <;>
    ring

private theorem det_fin4 (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
        A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
        A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
        A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
        A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) -
        A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
        A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) -
        A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
        A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succAbove]
  norm_num
  ring

private theorem simElim4x4_entry_00 : simElim4x4 0 0 = 800 * Real.pi ^ 2 := by
  simp [simElim4x4, simStackedMatrix, simBenchmarkSample₁, simBenchmarkSample₂, mkSimSample]; ring
private theorem simElim4x4_entry_01 : simElim4x4 0 1 = -18 * Real.pi := by
  simp [simElim4x4, simStackedMatrix, simBenchmarkSample₁, simBenchmarkSample₂, mkSimSample]
private theorem simElim4x4_entry_02 : simElim4x4 0 2 =
    -800 * simAlpha * Real.pi ^ 2 + 18 * Real.pi * (simBeta - 324 * Real.pi ^ 2) := by
  simp [simElim4x4, simStackedMatrix, simBenchmarkSample₁, simBenchmarkSample₂, mkSimSample]; ring
private theorem simElim4x4_entry_03 : simElim4x4 0 3 =
    -20 * Real.pi * (simBeta - 400 * Real.pi ^ 2) - 648 * simAlpha * Real.pi ^ 2 := by
  simp [simElim4x4, simStackedMatrix, simBenchmarkSample₁, simBenchmarkSample₂, mkSimSample]; ring
private theorem simElim4x4_entry_10 : simElim4x4 1 0 = -648 * Real.pi ^ 2 := by
  simp [simElim4x4, simStackedMatrix, simBenchmarkSample₁, simBenchmarkSample₂, mkSimSample]; ring
private theorem simElim4x4_entry_11 : simElim4x4 1 1 = -20 * Real.pi := by
  simp [simElim4x4, simStackedMatrix, simBenchmarkSample₁, simBenchmarkSample₂, mkSimSample]
private theorem simElim4x4_entry_12 : simElim4x4 1 2 =
    20 * Real.pi * (simBeta - 400 * Real.pi ^ 2) + 648 * simAlpha * Real.pi ^ 2 := by
  simp [simElim4x4, simStackedMatrix, simBenchmarkSample₁, simBenchmarkSample₂, mkSimSample]; ring
private theorem simElim4x4_entry_13 : simElim4x4 1 3 =
    -800 * simAlpha * Real.pi ^ 2 + 18 * Real.pi * (simBeta - 324 * Real.pi ^ 2) := by
  simp [simElim4x4, simStackedMatrix, simBenchmarkSample₁, simBenchmarkSample₂, mkSimSample]; ring
private theorem simElim4x4_entry_20 : simElim4x4 2 0 = 968 * Real.pi ^ 2 := by
  simp [simElim4x4, simStackedMatrix, simBenchmarkSample₁, simBenchmarkSample₃, mkSimSample]; ring
private theorem simElim4x4_entry_21 : simElim4x4 2 1 = 4 * Real.pi := by
  simp [simElim4x4, simStackedMatrix, simBenchmarkSample₁, simBenchmarkSample₃, mkSimSample]; ring
private theorem simElim4x4_entry_22 : simElim4x4 2 2 =
    -968 * simAlpha * Real.pi ^ 2 - 22 * Real.pi * (simBeta - 484 * Real.pi ^ 2) +
      18 * Real.pi * (simBeta - 324 * Real.pi ^ 2) := by
  simp [simElim4x4, simStackedMatrix, simBenchmarkSample₁, simBenchmarkSample₃, mkSimSample]; ring
private theorem simElim4x4_entry_23 : simElim4x4 2 3 =
    -22 * Real.pi * (simBeta - 484 * Real.pi ^ 2) + 968 * simAlpha * Real.pi ^ 2 -
      648 * simAlpha * Real.pi ^ 2 := by
  simp [simElim4x4, simStackedMatrix, simBenchmarkSample₁, simBenchmarkSample₃, mkSimSample]; ring
private theorem simElim4x4_entry_30 : simElim4x4 3 0 = 320 * Real.pi ^ 2 := by
  simp [simElim4x4, simStackedMatrix, simBenchmarkSample₁, simBenchmarkSample₃, mkSimSample]; ring
private theorem simElim4x4_entry_31 : simElim4x4 3 1 = -22 * Real.pi := by
  simp [simElim4x4, simStackedMatrix, simBenchmarkSample₁, simBenchmarkSample₃, mkSimSample]
private theorem simElim4x4_entry_32 : simElim4x4 3 2 =
    22 * Real.pi * (simBeta - 484 * Real.pi ^ 2) - 968 * simAlpha * Real.pi ^ 2 +
      648 * simAlpha * Real.pi ^ 2 := by
  simp [simElim4x4, simStackedMatrix, simBenchmarkSample₁, simBenchmarkSample₃, mkSimSample]; ring
private theorem simElim4x4_entry_33 : simElim4x4 3 3 =
    -968 * simAlpha * Real.pi ^ 2 - 22 * Real.pi * (simBeta - 484 * Real.pi ^ 2) +
      18 * Real.pi * (simBeta - 324 * Real.pi ^ 2) := by
  simp [simElim4x4, simStackedMatrix, simBenchmarkSample₁, simBenchmarkSample₃, mkSimSample]; ring

private theorem simBenchmarkStacked_isUnit :
    IsUnit (drivelineStackedRegressor
      simBenchmarkSample₁.ω simBenchmarkSample₁.Ωr simBenchmarkSample₁.Ωi
        simBenchmarkSample₁.τer simBenchmarkSample₁.τei
      simBenchmarkSample₂.ω simBenchmarkSample₂.Ωr simBenchmarkSample₂.Ωi
        simBenchmarkSample₂.τer simBenchmarkSample₂.τei
      simBenchmarkSample₃.ω simBenchmarkSample₃.Ωr simBenchmarkSample₃.Ωi
        simBenchmarkSample₃.τer simBenchmarkSample₃.τei).det := by
  rw [drivelineStacked_eq_simStackedMatrix]
  let M := simStackedMatrix
  have hProd : (benchmarkElimLeft * M).det = benchmarkElimLeft.det * M.det :=
    Matrix.det_mul benchmarkElimLeft M
  have hBlock : (benchmarkElimLeft * M).det = simElim4x4.det := by
    rw [det_benchmarkElimLeft_mul_eq M
      (by simp [M, simStackedMatrix]) (by simp [M, simStackedMatrix])
      (by simp [M, simStackedMatrix]) (by simp [M, simStackedMatrix])
      (by simp [M, simStackedMatrix]) (by simp [M, simStackedMatrix])
      (by simp [M, simStackedMatrix]) (by simp [M, simStackedMatrix])
      (by simp [M, simStackedMatrix]) (by simp [M, simStackedMatrix])
      (by simp [M, simStackedMatrix]) (by simp [M, simStackedMatrix])]
    rw [elim_mul_simStackedMatrix_eq]
  have hA_det : simElim4x4.det =
      -28672 * Real.pi ^ 9 * (233362505 * Real.sqrt 2499 - 1437282) /
        (17 * Real.sqrt 2499) := by
    have hSq_ne : Real.sqrt 2499 ≠ 0 := (lt_trans (by norm_num) sqrt_2499_gt_49).ne'
    rw [det_fin4, simElim4x4_entry_00, simElim4x4_entry_01, simElim4x4_entry_02,
      simElim4x4_entry_03, simElim4x4_entry_10, simElim4x4_entry_11, simElim4x4_entry_12,
      simElim4x4_entry_13, simElim4x4_entry_20, simElim4x4_entry_21, simElim4x4_entry_22,
      simElim4x4_entry_23, simElim4x4_entry_30, simElim4x4_entry_31, simElim4x4_entry_32,
      simElim4x4_entry_33, simAlpha_eq, simBeta_eq]
    field_simp [hSq_ne]
    ring
  have hA_ne : simElim4x4.det ≠ 0 := by
    rw [hA_det]
    have hPi : 0 < Real.pi := Real.pi_pos
    have hSq : 49 < Real.sqrt 2499 := sqrt_2499_gt_49
    have hFactor : 0 < 233362505 * Real.sqrt 2499 - 1437282 := by nlinarith
    have hNeg : -28672 * Real.pi ^ 9 * (233362505 * Real.sqrt 2499 - 1437282) /
        (17 * Real.sqrt 2499) < 0 := by
      apply div_neg_of_neg_of_pos
      · nlinarith [pow_pos hPi 9]
      · nlinarith
    exact hNeg.ne
  have hProd_ne : (benchmarkElimLeft * M).det ≠ 0 := by
    rw [hBlock]
    exact hA_ne
  have hM_ne : M.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hProd
    exact hProd_ne hProd
  exact isUnit_iff_ne_zero.mpr hM_ne

/-- Main Section II-A simulation case-study benchmark theorem (unit-consistent, non-preloaded):
for $f_{\min} = 8\text{ Hz}$, $f_{\max} = 12\text{ Hz}$
(`simFrequencyWindow` $= [16\pi, 24\pi]\text{ rad/s}$), $f_r = 9.8\text{ Hz}$, and
$\zeta = 0.02$ (matching Figure 5 `figures/fr_zeta.pdf`):
1. The resonant angular frequency $2\pi f_r$ lies inside `simFrequencyWindow`, and $(\alpha, \beta)$
   is physically underdamped with exact modal invariants $(f_r, \zeta) = (9.8\text{ Hz}, 0.02)$.
2. All three benchmark samples satisfy the Section II two-input driveline transfer-function
   equations at unit electrical and load gains $c_e = 1, d = 1$.
3. The Section III offline informativity filter retains all three samples (`condRatioBound = 5`),
   each having `PosDef` Gram matrix, and `estimationFeasible` holds.
4. Starting from **any** prior estimate `x₀ : Fin 6 → ℝ` (with zero preloading of `simAlpha` or
   `simBeta`) and any `P₀.PosDef`, the noiseless offline-online pipeline (`R = 0`) recovers
   `simParamVec 1 0 1 0`, $f_r = 9.8\text{ Hz}$, and $\zeta = 0.02$ exactly, while for any
   `R.PosDef`, repeated sweeps converge to `simParamVec 1 0 1 0`. -/
theorem simulation_case_study_benchmark :
    0 < simAlpha ∧ simAlpha ^ 2 < simBeta ∧
    resonantFrequency simAlpha simBeta = 49 / 5 ∧
    dampingFactor simAlpha simBeta = 1 / 50 ∧
    simFrequencyWindow.Contains simResonantFreqRad ∧
    (∀ s ∈ simBenchmarkSamples,
      s.ω ≠ 0 ∧
      resonantDenominator simAlpha simBeta s.ω ≠ 0 ∧
      ((s.Ωr : ℂ) + Complex.I * (s.Ωi : ℂ)) =
        drivelineSpeedOutput
          (drivelineTransferFunction simAlpha simBeta ((1 : ℝ) + Complex.I * (0 : ℝ)))
          (drivelineTransferFunction simAlpha simBeta ((1 : ℝ) + Complex.I * (0 : ℝ)))
          (fun _ ↦ ((s.τer : ℝ) : ℂ) + Complex.I * ((s.τei : ℝ) : ℂ))
          (fun _ ↦ ((1 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) s.ω) ∧
    filterInformativeSamples simFrequencyWindow 5 simBenchmarkSamples = simBenchmarkSamples ∧
    estimationFeasible simFrequencyWindow 5 simBenchmarkSamples ∧
    (∀ (x₀ : Fin 6 → ℝ) {P₀ : Matrix (Fin 6) (Fin 6) ℝ}, P₀.PosDef →
      let sEnd := drivelineOfflineOnlinePipeline simFrequencyWindow 5 ⟨x₀, P₀⟩ 0
        simBenchmarkSamples
      sEnd.estimate = simParamVec 1 0 1 0 ∧
        estimatedResonantFrequency sEnd = 49 / 5 ∧
        estimatedDampingFactor sEnd = 1 / 50) ∧
    (∀ (x₀ : Fin 6 → ℝ) {P₀ : Matrix (Fin 6) (Fin 6) ℝ} {R : Matrix (Fin 2) (Fin 2) ℝ},
      P₀.PosDef → R.PosDef →
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        let pairs := (filterInformativeSamples simFrequencyWindow 5 simBenchmarkSamples).map
          DrivelineFrequencySample.rlsPair
        let sN := rlsRun ⟨x₀, P₀⟩ R (List.replicate N pairs).flatten
        (sN.estimate - simParamVec 1 0 1 0) ⬝ᵥ (sN.estimate - simParamVec 1 0 1 0) < ε) := by
  have hSamples : ∀ s ∈ simBenchmarkSamples,
      s.ω ≠ 0 ∧
      resonantDenominator simAlpha simBeta s.ω ≠ 0 ∧
      ((s.Ωr : ℂ) + Complex.I * (s.Ωi : ℂ)) =
        drivelineSpeedOutput
          (drivelineTransferFunction simAlpha simBeta ((1 : ℝ) + Complex.I * (0 : ℝ)))
          (drivelineTransferFunction simAlpha simBeta ((1 : ℝ) + Complex.I * (0 : ℝ)))
          (fun _ ↦ ((s.τer : ℝ) : ℂ) + Complex.I * ((s.τei : ℝ) : ℂ))
          (fun _ ↦ ((1 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) s.ω := by
    intro s hs
    simp only [simBenchmarkSamples, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · have hω : simBenchmarkSample₁.ω ≠ 0 := by
        unfold simBenchmarkSample₁ mkSimSample
        positivity
      exact ⟨hω, resonantDenominator_ne_zero_of_pos_of_ne_zero simBeta_pos simAlpha_pos.ne' _,
        mkSimSample_speed_eq (18 * Real.pi) 0 1 hω⟩
    · have hω : simBenchmarkSample₂.ω ≠ 0 := by
        unfold simBenchmarkSample₂ mkSimSample
        positivity
      exact ⟨hω, resonantDenominator_ne_zero_of_pos_of_ne_zero simBeta_pos simAlpha_pos.ne' _,
        mkSimSample_speed_eq (20 * Real.pi) 1 0 hω⟩
    · have hω : simBenchmarkSample₃.ω ≠ 0 := by
        unfold simBenchmarkSample₃ mkSimSample
        positivity
      exact ⟨hω, resonantDenominator_ne_zero_of_pos_of_ne_zero simBeta_pos simAlpha_pos.ne' _,
        mkSimSample_speed_eq (22 * Real.pi) 1 1 hω⟩
  have hFilter :
      filterInformativeSamples simFrequencyWindow 5 simBenchmarkSamples = simBenchmarkSamples := by
    unfold filterInformativeSamples simBenchmarkSamples
    simp [simBenchmarkSample₁_informative, simBenchmarkSample₂_informative,
      simBenchmarkSample₃_informative]
  have hBij : Function.Bijective (fun (x : Fin 6 → ℝ) (k : Fin 3) ↦
      ![simBenchmarkSample₁.regressorMatrix, simBenchmarkSample₂.regressorMatrix,
        simBenchmarkSample₃.regressorMatrix] k *ᵥ x) :=
    stacked_three_bijective_of_isUnit_det
      simBenchmarkSample₁ simBenchmarkSample₂ simBenchmarkSample₃ simBenchmarkStacked_isUnit
  have hFeas : estimationFeasible simFrequencyWindow 5 simBenchmarkSamples := by
    refine ⟨?_, ?_⟩
    · rw [hFilter]
      simp [simBenchmarkSamples]
    · intro x₁ x₂ hEq
      apply hBij.injective
      funext k
      have hk := congrFun hEq ⟨k.1, by rw [hFilter]; exact k.2⟩
      have hGet : ∀ (l₁ l₂ : List DrivelineFrequencySample) (h : l₁ = l₂) (i : ℕ)
          (hi₁ : i < l₁.length) (hi₂ : i < l₂.length),
          l₁[(⟨i, hi₁⟩ : Fin l₁.length)] = l₂[(⟨i, hi₂⟩ : Fin l₂.length)] := by
        rintro l₁ _ rfl i hi₁ hi₂
        rfl
      dsimp only [stackedDrivelineMap] at hk
      rw [hGet _ _ hFilter k.1 (by rw [hFilter]; exact k.2) k.2] at hk
      fin_cases k <;> simpa [simBenchmarkSamples] using hk
  have hLoad : loadTorqueTerm 1 0 1 0 = ((1 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by
    rw [loadTorqueTerm_eq_iff]
    norm_num
  have hRec : ∀ (x₀ : Fin 6 → ℝ) {P₀ : Matrix (Fin 6) (Fin 6) ℝ}, P₀.PosDef →
      let sEnd := drivelineOfflineOnlinePipeline simFrequencyWindow 5 ⟨x₀, P₀⟩ 0
        simBenchmarkSamples
      sEnd.estimate = simParamVec 1 0 1 0 ∧
        estimatedResonantFrequency sEnd = 49 / 5 ∧
        estimatedDampingFactor sEnd = 1 / 50 := by
    intro x₀ P₀ hP₀
    have h0 := drivelineOfflineOnlinePipeline_zero_noise_recovery_of_three
      simFrequencyWindow 5 x₀ hP₀ simAlpha simBeta 1 0 1 0 1 0 1 0 hLoad
      simBenchmarkSample₁ simBenchmarkSample₂ simBenchmarkSample₃ simBenchmarkSamples
      hFilter simBenchmarkStacked_isUnit
      (fun s hs ↦ hSamples s (by simpa [simBenchmarkSamples] using hs))
    simpa [simParamVec, resonantFrequency_simAlpha_simBeta, dampingFactor_simAlpha_simBeta,
      simResonantFreqHz, simDampingFactor] using h0
  have hConv : ∀ (x₀ : Fin 6 → ℝ) {P₀ : Matrix (Fin 6) (Fin 6) ℝ} {R : Matrix (Fin 2) (Fin 2) ℝ},
      P₀.PosDef → R.PosDef →
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        let pairs := (filterInformativeSamples simFrequencyWindow 5 simBenchmarkSamples).map
          DrivelineFrequencySample.rlsPair
        let sN := rlsRun ⟨x₀, P₀⟩ R (List.replicate N pairs).flatten
        (sN.estimate - simParamVec 1 0 1 0) ⬝ᵥ (sN.estimate - simParamVec 1 0 1 0) < ε := by
    intro x₀ P₀ R hP₀ hR ε hε
    exact drivelineOfflineOnlinePipeline_posDef_error_converges
      simFrequencyWindow 5 x₀ hP₀ hR simAlpha simBeta 1 0 1 0 1 0 1 0 hLoad
      simBenchmarkSamples hFeas
      (fun s hs ↦ hSamples s ((mem_filterInformativeSamples_iff _ _ _ _).mp hs).1) ε hε
  exact ⟨simAlpha_pos, simAlpha_sq_lt_simBeta, resonantFrequency_simAlpha_simBeta,
    dampingFactor_simAlpha_simBeta, simFrequencyWindow_contains_simResonantFreqRad,
    hSamples, hFilter, hFeas, hRec, hConv⟩

end SimulationBenchmark

end Papers.arxiv_2409_00123
end
