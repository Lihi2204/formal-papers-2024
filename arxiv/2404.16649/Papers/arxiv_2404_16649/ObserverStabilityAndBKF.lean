module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rand Asswad, Eugenio Cinquemani, Jean-Luc
   Gouzé, "Kalman-based approaches for online estimation of bioreactor dynamics from fluorescent
   reporter measurements", arXiv:2404.16649, https://arxiv.org/abs/2404.16649. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16649.AsymptoticStabilityAndObservability
public import Papers.arxiv_2404_16649.ConservationKalmanFilter
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon

import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Observer Stability, Discrete Riccati Convergence, BKF Augmentation, and Simulation Witnesses

This module formalizes Subsection 4.3, Section 5, and
Section 6 of Asswad, Cinquemani, and Gouzé (`arXiv:2404.16649`):

1. **Complete detectability of `(F, C)` and complete stabilizability of `(F, N G)`
   (`main.tex:589–606`)**:
   - `ckfDetectabilityGain`: observer gain `K = (0, (1 - \alpha)/(4\alpha), e^{-d\Delta t})ᵀ`,
     factoring `\det(\mu I - (F - K C))` into
     `(\mu - e^{-d\Delta t})(\mu - \frac{1 + e^{-d\Delta t / 2}}{2})
     (\mu - \frac{1 - e^{-d\Delta t / 2}}{2})` (`ckf_closedLoop_detectability_det`) and proving
     `ckf_isDetectable : Matrix.IsDetectable (ckfTransitionMat alpha gamma d dt) fluoOutputMat`.
   - `ckfStabilizabilityGain`: corrected feedback row `Kᵀ = (0, \frac{1}{g(1 - \alpha)}, 0)`
     placing the closed-loop spectrum at `\{e^{-d\Delta t}, 0\}`
     (`ckf_closedLoop_stabilizability_det`), proving
     `ckf_isStabilizable : Matrix.IsStabilizable (ckfTransitionMat alpha gamma d dt)
     (fluoStoichMat alpha gamma * !![g])`.
   - Errata verification (`main.tex:604–606`): disproving Schur stability for the paper's
     `1/\Delta t`-scaled gain when `0 < \Delta t \le 1/2` (`ckf_paperGain_not_isSchurStable`)
     and proving non-controllability (`ckf_not_isControllable`) via `F N = N`.
2. **Discrete algebraic Riccati convergence, uniqueness, and noiseless global observer stability
   (`\eqref{eq:kalman_error}`, `main.tex:589–617`)**:
   - `ckf_existsUnique_dare`: existence and uniqueness of the stabilizing DARE solution `P_\infty`
     for the dual LQR system `(Fᵀ, Cᵀ, (N G)(N G)ᵀ, R)`.
   - `tendsto_ckfRiccatiIter`: convergence `P_{k+1|k} \to P_\infty` for **every** symmetric
     positive-semidefinite initial covariance `P_0 \succeq 0`.
   - `ckf_closedLoop_isSchurStable`: Schur stability of `F - K_\infty C`.
   - `tendsto_ckfNoiselessError` and `ckfNoiselessError_eq_zero_of_eq_zero`: global asymptotic
     convergence and positive invariance of zero error under noiseless measurements (`v_k = 0`).
3. **Bayesian Kalman Filter (BKF) for unknown `\mu(\cdot)` (`\eqref{eq:prior}`,
   `\eqref{eq:augmented}`, Section 5)**:
   - Ornstein–Uhlenbeck prior `ouPriorRhs` with stationary variance
     `ouStationaryVar \theta \kappa = \kappa^2 / (2\theta)` solving the continuous Lyapunov
     equation (`ouStationaryVar_lyapunov`).
   - Augmented `4 \times 4` state matrix `bkfAugmentedMat`, embedding of (`\eqref{eq:fluo}`)
     (`bkfAugmentedRhs_eq_fluoRhs`), characteristic polynomial `(\mu + d)^3 (\mu + \hat{\theta})`
     (`bkfAugmentedMat_det`), closed-form transition matrix `bkfTransitionMat`, and
     detectability of the augmented pair (`bkf_isDetectable`).
4. **Section 6 simulation regime and non-vacuity witnesses (`main.tex:690–694`)**:
   - Verification that the Section 6 benchmark parameters (`\gamma = 1, k_s = 0.2, \alpha = 0.3,
     s_{\mathrm{in}} = 2, \mu_{\max} = \ln 2, d = 0.48`) lie in the washout regime
     `\mu(s_{\mathrm{in}}) \le d / (1 - \alpha)` (`paperSim_washout_regime`,
     `paperSim_tendsto_washout`), plus a concrete coexistence-regime witness
     (`coexistence_witness_joint`) jointly instantiating every main theorem.

## Main declarations

- `Papers.arxiv_2404_16649.ckfDetectabilityGain`,
  `Papers.arxiv_2404_16649.ckf_isDetectable`,
  `Papers.arxiv_2404_16649.ckfStabilizabilityGain`,
  `Papers.arxiv_2404_16649.ckf_isStabilizable`,
  `Papers.arxiv_2404_16649.ckf_paperGain_not_isSchurStable`,
  `Papers.arxiv_2404_16649.ckf_not_isControllable`.
- `Papers.arxiv_2404_16649.ckf_existsUnique_dare`,
  `Papers.arxiv_2404_16649.ckfAsympCov`,
  `Papers.arxiv_2404_16649.ckfAsympGain`,
  `Papers.arxiv_2404_16649.ckf_closedLoop_isSchurStable`,
  `Papers.arxiv_2404_16649.tendsto_ckfRiccatiIter`,
  `Papers.arxiv_2404_16649.tendsto_ckfNoiselessError`,
  `Papers.arxiv_2404_16649.ckfNoiselessError_eq_zero_of_eq_zero`.
- `Papers.arxiv_2404_16649.ouPriorRhs`,
  `Papers.arxiv_2404_16649.ouStationaryVar`,
  `Papers.arxiv_2404_16649.ouStationaryVar_lyapunov`,
  `Papers.arxiv_2404_16649.bkfAugmentedMat`,
  `Papers.arxiv_2404_16649.bkfAugmentedRhs_eq_fluoRhs`,
  `Papers.arxiv_2404_16649.bkfAugmentedMat_det`,
  `Papers.arxiv_2404_16649.bkfTransitionMat`,
  `Papers.arxiv_2404_16649.bkf_isDetectable`.
- `Papers.arxiv_2404_16649.paperSim_washout_regime`,
  `Papers.arxiv_2404_16649.paperSim_tendsto_washout`,
  `Papers.arxiv_2404_16649.coexistence_witness_joint`.

## Source correspondence

Compiled TeX `main.tex` (`arXiv:2404.16649`):
- Subsection 4.3 (`\eqref{eq:kalman_discrete}`, `\eqref{eq:kalman_error}`, `main.tex:585–617`):
  `ckfDetectabilityGain`, `ckf_isDetectable`, `ckfStabilizabilityGain`, `ckf_isStabilizable`,
  `ckf_existsUnique_dare`, `tendsto_ckfRiccatiIter`, `ckf_closedLoop_isSchurStable`,
  `tendsto_ckfNoiselessError`, `ckfNoiselessError_eq_zero_of_eq_zero`.
- Section 5 (`\eqref{eq:prior}`, `\eqref{eq:augmented}`, `main.tex:630–653`): `ouPriorRhs`,
  `ouStationaryVar`, `ouStationaryVar_lyapunov`, `bkfAugmentedMat`, `bkfInflowVec`,
  `bkfNoiseGainVec`, `bkfOutputMat`, `bkfAugmentedRhs_eq_fluoRhs`, `bkfAugmentedMat_det`,
  `bkfTransitionMat`, `bkf_isDetectable`.
- Section 6 (`main.tex:690–694`): `paperSim_washout_regime`, `paperSim_tendsto_washout`.

## Formalization Notes

Two technical typos in Subsection 4.3 (`main.tex:604–606`) are formalized and corrected:
1. For the stabilizability gain `K` of `[F, N G]`, `main.tex:604` writes `1/(G(1-\alpha)\Delta t)`,
   which places an eigenvalue at `1 - 1/\Delta t` (violating Schur stability whenever
   `0 < \Delta t \le 1/2`, including `\Delta t = 1/12` in Section 6); omitting `\Delta t` gives
   `ckfStabilizabilityGain` with spectrum `\{e^{-d\Delta t}, 0\}` (`ckf_isStabilizable`,
   `ckf_paperGain_not_isSchurStable`).
2. `main.tex:605–606` writes `"which proves complete controllability"`, whereas `(F, N G)` is only
   completely stabilizable and not completely controllable because `F N = N` confines the
   controllable subspace to `1` dimension (`ckf_not_isControllable`).
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2404_16649

noncomputable section

/-! ### 1. Complete Detectability of `(F, C)` and Stabilizability of `(F, N G)`
(`main.tex:589–606`) -/

section DetectabilityAndStabilizability

/-- Observer gain `K = (0, \frac{1 - \alpha}{4\alpha}, e^{-d\Delta t})ᵀ` witnessing complete
detectability of `(F, C)` (`main.tex:598–599`). -/
def ckfDetectabilityGain (alpha d dt : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  !![0; (1 - alpha) / (4 * alpha); Real.exp (-d * dt)]

/-- **Characteristic polynomial factorization of `F - K C` (`main.tex:599`)**:
for `\alpha \neq 0`, `1 - \alpha \neq 0`, `\gamma \neq 0`, and `d \neq 0`,
`\det(\mu I - (F - K C)) = (\mu - e^{-d\Delta t})
\bigl(\mu - \frac{1 + e^{-d\Delta t / 2}}{2}\bigr)
\bigl(\mu - \frac{1 - e^{-d\Delta t / 2}}{2}\bigr)`. -/
theorem ckf_closedLoop_detectability_det {alpha gamma d dt : ℝ}
    (halpha : alpha ≠ 0) (halpha1 : 1 - alpha ≠ 0) (hgamma : gamma ≠ 0) (hd : d ≠ 0) (μ : ℂ) :
    ((μ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) -
      ((ckfTransitionMat alpha gamma d dt -
        ckfDetectabilityGain alpha d dt * fluoOutputMat).map Complex.ofRealHom)).det =
      (μ - ↑(Real.exp (-d * dt))) *
        (μ - ↑((1 + Real.exp (-d * dt / 2)) / 2)) *
        (μ - ↑((1 - Real.exp (-d * dt / 2)) / 2)) := by
  have hexp_sq : Real.exp (-d * dt) = (Real.exp (-d * dt / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [ckfTransitionMat_eq halpha1 hgamma hd]
  simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, ckfDetectabilityGain, fluoOutputMat_def,
    Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', smul_eq_mul]
  norm_num
  have hexp_sq_c : Complex.exp (-(↑d * ↑dt)) =
      Complex.exp (↑d * ↑dt * (-1 / 2)) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hexp_sq_c]
  have halpha_c : (alpha : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr halpha
  have halpha1_c : (1 : ℂ) - ↑alpha ≠ 0 := by exact_mod_cast halpha1
  have hgamma_c : (gamma : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgamma
  field_simp [halpha_c, halpha1_c, hgamma_c]
  ring

/-- For `d > 0`, `\Delta t > 0`, `\alpha \neq 0`, `1 - \alpha \neq 0`, and `\gamma \neq 0`,
`F - K C` is Schur stable (`main.tex:599–600`). -/
theorem ckf_closedLoop_detectability_isSchurStable {alpha gamma d dt : ℝ}
    (halpha : alpha ≠ 0) (halpha1 : 1 - alpha ≠ 0) (hgamma : gamma ≠ 0)
    (hd : 0 < d) (hdt : 0 < dt) :
    (ckfTransitionMat alpha gamma d dt -
      ckfDetectabilityGain alpha d dt * fluoOutputMat).IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_ne_iff,
    ckf_closedLoop_detectability_det halpha halpha1 hgamma hd.ne' μ] at hμ
  have hprod : μ - ↑(Real.exp (-d * dt)) = 0 ∨
      μ - ↑((1 + Real.exp (-d * dt / 2)) / 2) = 0 ∨
      μ - ↑((1 - Real.exp (-d * dt / 2)) / 2) = 0 := by
    rcases mul_eq_zero.mp hμ with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  have he1_pos : 0 < Real.exp (-d * dt) := Real.exp_pos _
  have he1_lt : Real.exp (-d * dt) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have he2_pos : 0 < Real.exp (-d * dt / 2) := Real.exp_pos _
  have he2_lt : Real.exp (-d * dt / 2) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  rcases hprod with h1 | h2 | h3
  · rw [sub_eq_zero.mp h1, Complex.norm_real, Real.norm_of_nonneg he1_pos.le]
    exact he1_lt
  · rw [sub_eq_zero.mp h2, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  · rw [sub_eq_zero.mp h3, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith

/-- **Complete detectability of `(F, C)` (`main.tex:596–600`)**: for `0 < \alpha < 1`,
`\gamma \neq 0`, `0 < d`, and `0 < \Delta t`, the pair `(F, C)` is completely detectable. -/
theorem ckf_isDetectable {alpha gamma d dt : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (hgamma : gamma ≠ 0)
    (hd : 0 < d) (hdt : 0 < dt) :
    Matrix.IsDetectable (ckfTransitionMat alpha gamma d dt) fluoOutputMat :=
  ⟨ckfDetectabilityGain alpha d dt,
    ckf_closedLoop_detectability_isSchurStable halpha0.ne' (sub_pos.mpr halpha1).ne'
      hgamma hd hdt⟩

/-- Corrected state-feedback row `Kᵀ = (0, \frac{1}{g(1 - \alpha)}, 0)` witnessing complete
stabilizability of `(F, N G)` (`main.tex:604–605`, with the spurious `\Delta t` factor removed). -/
def ckfStabilizabilityGain (g alpha : ℝ) : Matrix (Fin 1) (Fin 3) ℝ :=
  !![0, 1 / (g * (1 - alpha)), 0]

/-- **Characteristic polynomial factorization of `F - (N G) Kᵀ`**:
for `g \neq 0`, `1 - \alpha \neq 0`, `\gamma \neq 0`, and `d \neq 0`,
`\det(\mu I - (F - (N G) Kᵀ)) = (\mu - e^{-d\Delta t})^2 \mu`. -/
theorem ckf_closedLoop_stabilizability_det {alpha gamma d dt g : ℝ}
    (hg : g ≠ 0) (halpha1 : 1 - alpha ≠ 0) (hgamma : gamma ≠ 0) (hd : d ≠ 0) (μ : ℂ) :
    ((μ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) -
      ((ckfTransitionMat alpha gamma d dt -
        (fluoStoichMat alpha gamma * !![g]) *
          ckfStabilizabilityGain g alpha).map Complex.ofRealHom)).det =
      (μ - ↑(Real.exp (-d * dt))) ^ 2 * μ := by
  rw [ckfTransitionMat_eq halpha1 hgamma hd]
  simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, fluoStoichMat_def, ckfStabilizabilityGain,
    Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', smul_eq_mul]
  norm_num
  have hg_c : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
  have halpha1_c : (1 : ℂ) - ↑alpha ≠ 0 := by exact_mod_cast halpha1
  have hgamma_c : (gamma : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgamma
  field_simp [hg_c, halpha1_c, hgamma_c]
  ring

/-- For `d > 0`, `\Delta t > 0`, `g \neq 0`, `1 - \alpha \neq 0`, and `\gamma \neq 0`,
`F - (N G) Kᵀ` is Schur stable with spectrum `\{e^{-d\Delta t}, 0\}`. -/
theorem ckf_closedLoop_stabilizability_isSchurStable {alpha gamma d dt g : ℝ}
    (hg : g ≠ 0) (halpha1 : 1 - alpha ≠ 0) (hgamma : gamma ≠ 0)
    (hd : 0 < d) (hdt : 0 < dt) :
    (ckfTransitionMat alpha gamma d dt -
      (fluoStoichMat alpha gamma * !![g]) * ckfStabilizabilityGain g alpha).IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_ne_iff,
    ckf_closedLoop_stabilizability_det hg halpha1 hgamma hd.ne' μ] at hμ
  have he1_pos : 0 < Real.exp (-d * dt) := Real.exp_pos _
  have he1_lt : Real.exp (-d * dt) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  rcases mul_eq_zero.mp hμ with hsq | h0
  · have h1 := sq_eq_zero_iff.mp hsq
    rw [sub_eq_zero.mp h1, Complex.norm_real, Real.norm_of_nonneg he1_pos.le]
    exact he1_lt
  · rw [h0, norm_zero]
    exact zero_lt_one

/-- **Complete stabilizability of `(F, N G)` (`main.tex:601–606`)**: for `0 < \alpha < 1`,
`\gamma \neq 0`, `0 < d`, `0 < \Delta t`, and `g \neq 0`, the pair `(F, N G)` is completely
stabilizable. -/
theorem ckf_isStabilizable {alpha gamma d dt g : ℝ}
    (halpha1 : alpha < 1) (hgamma : gamma ≠ 0) (hd : 0 < d) (hdt : 0 < dt) (hg : g ≠ 0) :
    Matrix.IsStabilizable (ckfTransitionMat alpha gamma d dt)
      (fluoStoichMat alpha gamma * !![g]) :=
  ⟨ckfStabilizabilityGain g alpha,
    ckf_closedLoop_stabilizability_isSchurStable hg (sub_pos.mpr halpha1).ne'
      hgamma hd hdt⟩

/-- The literal feedback gain `K_{\mathrm{paper}}ᵀ = (0, \frac{1}{g(1 - \alpha)\Delta t}, 0)`
written in `main.tex:604`. -/
def ckfPaperStabilizabilityGain (g alpha dt : ℝ) : Matrix (Fin 1) (Fin 3) ℝ :=
  !![0, 1 / (g * (1 - alpha) * dt), 0]

/-- **Erratum 1 verification (`main.tex:604–605`)**: the literal gain `K_{\mathrm{paper}}` in
`main.tex:604` places an eigenvalue at `1 - 1/\Delta t`, so `F - (N G) K_{\mathrm{paper}}ᵀ` is
**not** Schur stable whenever `0 < \Delta t \le 1/2` (in particular for the Section 6 step
`\Delta t = 1/12`). -/
theorem ckf_paperGain_not_isSchurStable {alpha gamma d dt g : ℝ}
    (hg : g ≠ 0) (halpha1 : 1 - alpha ≠ 0) (hgamma : gamma ≠ 0)
    (hd : d ≠ 0) (hdt0 : 0 < dt) (hdt_le : dt ≤ 1 / 2) :
    ¬ (ckfTransitionMat alpha gamma d dt -
      (fluoStoichMat alpha gamma * !![g]) *
        ckfPaperStabilizabilityGain g alpha dt).IsSchurStable := by
  intro hstab
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one] at hstab
  let μ₀ : ℂ := ↑(1 - 1 / dt)
  have hmem : μ₀ ∈ spectrum ℂ
      ((ckfTransitionMat alpha gamma d dt -
        (fluoStoichMat alpha gamma * !![g]) *
          ckfPaperStabilizabilityGain g alpha dt).map Complex.ofRealHom) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_ne_iff]
    rw [ckfTransitionMat_eq halpha1 hgamma hd]
    simp only [μ₀, Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, fluoStoichMat_def, ckfPaperStabilizabilityGain,
      Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', smul_eq_mul]
    norm_num
    have hg_c : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
    have halpha1_c : (1 : ℂ) - ↑alpha ≠ 0 := by exact_mod_cast halpha1
    have hgamma_c : (gamma : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgamma
    have hdt_c : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt0.ne'
    field_simp [hg_c, halpha1_c, hgamma_c, hdt_c]
    simp
  have hlt := hstab μ₀ hmem
  have h1_le : (1 : ℝ) ≤ 1 / dt - 1 := by
    have htwo : 2 ≤ 1 / dt := (le_div_iff₀ hdt0).mpr (by linarith)
    linarith
  have hnorm : ‖μ₀‖ = 1 / dt - 1 := by
    simp only [μ₀, Complex.norm_real, Real.norm_of_nonpos (show 1 - 1 / dt ≤ 0 by linarith)]
    ring
  linarith

/-- **Erratum 2 verification (`main.tex:605–606`)**: because `F N = N`, the pair `(F, N G)` is
**not** completely controllable (`\neg \mathrm{IsControllable}(F, N G)`). -/
theorem ckf_not_isControllable {alpha gamma d dt g : ℝ}
    (halpha1 : 1 - alpha ≠ 0) (hgamma : gamma ≠ 0) (hd : d ≠ 0) :
    ¬ Matrix.IsControllable (ckfTransitionMat alpha gamma d dt)
      (fluoStoichMat alpha gamma * !![g]) := by
  intro hctrl
  rw [Matrix.isControllable_iff_forall_exists_control_zero] at hctrl
  let w : Fin 3 → ℝ := ![gamma * (1 - alpha), 1, 0]
  have hFN : ckfTransitionMat alpha gamma d dt * (fluoStoichMat alpha gamma * !![g]) =
      fluoStoichMat alpha gamma * !![g] := by
    rw [← Matrix.mul_assoc, ckfTransitionMat_def, Dynamics.zohStateMat_def,
      exp_smul_ckfAsympMat_mul_fluoStoichMat halpha1 hgamma hd dt]
  have hpow : ∀ k : ℕ,
      (ckfTransitionMat alpha gamma d dt ^ k) * (fluoStoichMat alpha gamma * !![g]) =
        fluoStoichMat alpha gamma * !![g] := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, hFN, ih]
  have horth : ∀ v : Fin 1 → ℝ, w ⬝ᵥ ((fluoStoichMat alpha gamma * !![g]) *ᵥ v) = 0 := by
    intro v
    simp [w, fluoStoichMat_def, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three]
    field_simp [hgamma]
    ring
  obtain ⟨N, u, hu⟩ := hctrl w
  rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add] at hu
  have hw0 : w ⬝ᵥ w = 0 := by
    calc w ⬝ᵥ w
        = w ⬝ᵥ (∑ k ∈ Finset.range N,
            ((ckfTransitionMat alpha gamma d dt ^ (N - 1 - k)) *
              (fluoStoichMat alpha gamma * !![g])) *ᵥ u k) := by rw [hu]
      _ = ∑ k ∈ Finset.range N,
            w ⬝ᵥ (((ckfTransitionMat alpha gamma d dt ^ (N - 1 - k)) *
              (fluoStoichMat alpha gamma * !![g])) *ᵥ u k) := dotProduct_sum _ _ _
      _ = ∑ k ∈ Finset.range N,
            w ⬝ᵥ ((fluoStoichMat alpha gamma * !![g]) *ᵥ u k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hpow (N - 1 - k)]
      _ = 0 := Finset.sum_eq_zero fun k _ ↦ horth (u k)
  have hpos : 0 < w ⬝ᵥ w := by
    simp only [w, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    nlinarith [sq_nonneg (gamma * (1 - alpha))]
  linarith

end DetectabilityAndStabilizability

/-! ### 2. Discrete Riccati Convergence, DARE Uniqueness, and Noiseless Global Stability -/

section RiccatiAndNoiselessObserver

/-- Process noise input matrix `B_w = N G \in \mathbb{R}^{3 \times 1}` for scalar noise gain
`G = (g)`. -/
def ckfNoiseInput (alpha gamma g : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  fluoStoichMat alpha gamma * !![g]

/-- Process noise covariance matrix `Q_w = (N G)(N G)ᵀ \in \mathbb{R}^{3 \times 3}`. -/
def ckfProcessCovMat (alpha gamma g : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ckfNoiseInput alpha gamma g * (ckfNoiseInput alpha gamma g)ᵀ

/-- **Existence and uniqueness of the stabilizing DARE solution (`main.tex:589–595`)**:
for `0 < \alpha < 1`, `\gamma \neq 0`, `0 < d`, `0 < \Delta t`, `g \neq 0`, and `0 < r`,
there exists a unique `P_\infty \succeq 0` solving the discrete-time algebraic Riccati equation
for `(Fᵀ, Cᵀ, (N G)(N G)ᵀ, R)` with Schur-stable closed loop. -/
theorem ckf_existsUnique_dare {alpha gamma d dt g r : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (hgamma : gamma ≠ 0)
    (hd : 0 < d) (hdt : 0 < dt) (hg : g ≠ 0) (hr : 0 < r) :
    ∃! P : Matrix (Fin 3) (Fin 3) ℝ,
      Matrix.IsStabilizingDARE (ckfTransitionMat alpha gamma d dt)ᵀ
        fluoOutputMatᵀ (ckfProcessCovMat alpha gamma g) !![r] P := by
  have hR : (!![r] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x hx ↦ ?_⟩
    have hquad : x ⬝ᵥ ((!![r] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x) = r * x 0 ^ 2 := by
      simp [Matrix.mulVec, dotProduct]; ring
    simp only [star_trivial, hquad]
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    exact mul_pos hr (sq_pos_of_ne_zero hx0)
  have hstab_dual : Matrix.IsStabilizable (ckfTransitionMat alpha gamma d dt)ᵀ fluoOutputMatᵀ :=
    Matrix.isStabilizable_iff_isDetectable_transpose.mpr
      (ckf_isDetectable halpha0 halpha1 hgamma hd hdt)
  have hdet_dual : Matrix.IsDetectable (ckfTransitionMat alpha gamma d dt)ᵀ
      (ckfNoiseInput alpha gamma g)ᵀ :=
    Matrix.isDetectable_iff_isStabilizable_transpose.mpr
      (ckf_isStabilizable halpha1 hgamma hd hdt hg)
  have hQ_eq : (ckfNoiseInput alpha gamma g)ᵀᵀ * (ckfNoiseInput alpha gamma g)ᵀ =
      ckfProcessCovMat alpha gamma g := by
    rw [Matrix.transpose_transpose, ckfProcessCovMat]
  simpa only [hQ_eq] using
    Matrix.existsUnique_isStabilizingDARE hR hstab_dual hdet_dual

/-- Unique stabilizing steady-state Riccati covariance `P_\infty` (`main.tex:592`). -/
def ckfAsympCov (alpha gamma d dt g r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.loewnerLim
    (Matrix.riccatiIter (ckfTransitionMat alpha gamma d dt)ᵀ fluoOutputMatᵀ
      (ckfProcessCovMat alpha gamma g) !![r] 0)

/-- `ckfAsympCov` satisfies `Matrix.IsStabilizingDARE`. -/
theorem isStabilizingDARE_ckfAsympCov {alpha gamma d dt g r : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (hgamma : gamma ≠ 0)
    (hd : 0 < d) (hdt : 0 < dt) (hg : g ≠ 0) (hr : 0 < r) :
    Matrix.IsStabilizingDARE (ckfTransitionMat alpha gamma d dt)ᵀ
      fluoOutputMatᵀ (ckfProcessCovMat alpha gamma g) !![r]
      (ckfAsympCov alpha gamma d dt g r) := by
  have hR : (!![r] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x hx ↦ ?_⟩
    have hquad : x ⬝ᵥ ((!![r] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x) = r * x 0 ^ 2 := by
      simp [Matrix.mulVec, dotProduct]; ring
    simp only [star_trivial, hquad]
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    exact mul_pos hr (sq_pos_of_ne_zero hx0)
  have hstab_dual : Matrix.IsStabilizable (ckfTransitionMat alpha gamma d dt)ᵀ fluoOutputMatᵀ :=
    Matrix.isStabilizable_iff_isDetectable_transpose.mpr
      (ckf_isDetectable halpha0 halpha1 hgamma hd hdt)
  have hdet_dual : Matrix.IsDetectable (ckfTransitionMat alpha gamma d dt)ᵀ
      (ckfNoiseInput alpha gamma g)ᵀ :=
    Matrix.isDetectable_iff_isStabilizable_transpose.mpr
      (ckf_isStabilizable halpha1 hgamma hd hdt hg)
  have hQ_eq : (ckfNoiseInput alpha gamma g)ᵀᵀ * (ckfNoiseInput alpha gamma g)ᵀ =
      ckfProcessCovMat alpha gamma g := by
    rw [Matrix.transpose_transpose, ckfProcessCovMat]
  have hlim := Matrix.isStabilizingDARE_loewnerLim_riccatiIter hR hstab_dual hdet_dual
  simpa only [hQ_eq, ckfAsympCov] using hlim

/-- Asymptotic Kalman predictor gain
`K_\infty = F P_\infty Cᵀ (C P_\infty Cᵀ + R)^{-1}` (`main.tex:594`). -/
def ckfAsympGain (alpha gamma d dt g r : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  kfGain (ckfTransitionMat alpha gamma d dt) (ckfAsympCov alpha gamma d dt g r)
    fluoOutputMat !![r]

/-- Kalman–LQR gain duality: `K_\infty = (K_{\mathrm{LQR}}(Fᵀ, Cᵀ, R, P_\infty))ᵀ` when
`P_\infty` is symmetric. -/
theorem ckfAsympGain_eq_transpose_lqrGain (alpha gamma d dt g r : ℝ)
    (hPsymm : (ckfAsympCov alpha gamma d dt g r).IsSymm) :
    ckfAsympGain alpha gamma d dt g r =
      (Matrix.lqrGain (ckfTransitionMat alpha gamma d dt)ᵀ fluoOutputMatᵀ !![r]
        (ckfAsympCov alpha gamma d dt g r))ᵀ := by
  have hRsymm : (!![r] : Matrix (Fin 1) (Fin 1) ℝ).IsSymm := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hHess : Matrix.lqrControlHessian fluoOutputMatᵀ !![r]
      (ckfAsympCov alpha gamma d dt g r) =
      fluoOutputMat * ckfAsympCov alpha gamma d dt g r * fluoOutputMatᵀ + !![r] := by
    rw [Matrix.lqrControlHessian_def, Matrix.transpose_transpose, add_comm, Matrix.mul_assoc]
  rw [ckfAsympGain, kfGain_def, kfInnovationCov_def, Matrix.lqrGain_def, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv,
    (Matrix.isSymm_lqrControlHessian fluoOutputMatᵀ hRsymm hPsymm).eq, hHess,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, hPsymm.eq]
  simp only [Matrix.mul_assoc]

/-- **Closed-loop Schur stability (`main.tex:595`)**: all eigenvalues `\lambda` of
`F - K_\infty C` verify `|\lambda| < 1`. -/
theorem ckf_closedLoop_isSchurStable {alpha gamma d dt g r : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (hgamma : gamma ≠ 0)
    (hd : 0 < d) (hdt : 0 < dt) (hg : g ≠ 0) (hr : 0 < r) :
    (ckfTransitionMat alpha gamma d dt -
      ckfAsympGain alpha gamma d dt g r * fluoOutputMat).IsSchurStable := by
  have hP := isStabilizingDARE_ckfAsympCov halpha0 halpha1 hgamma hd hdt hg hr
  obtain ⟨hP_psd, -, hstab_dual⟩ := Matrix.isStabilizingDARE_iff.mp hP
  rw [ckfAsympGain_eq_transpose_lqrGain alpha gamma d dt g r hP_psd.isHermitian.isSymm]
  have htr : ckfTransitionMat alpha gamma d dt -
      (Matrix.lqrGain (ckfTransitionMat alpha gamma d dt)ᵀ fluoOutputMatᵀ !![r]
        (ckfAsympCov alpha gamma d dt g r))ᵀ * fluoOutputMat =
      ((ckfTransitionMat alpha gamma d dt)ᵀ -
        fluoOutputMatᵀ * Matrix.lqrGain (ckfTransitionMat alpha gamma d dt)ᵀ fluoOutputMatᵀ !![r]
          (ckfAsympCov alpha gamma d dt g r))ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
  rw [htr]
  exact hstab_dual.transpose

/-- **Global Riccati convergence for arbitrary initial covariance (`main.tex:591–593`)**:
for **every** symmetric positive-semidefinite initial matrix `P_0 \succeq 0`, the discrete Riccati
iterates `P_{k+1|k} = \mathrm{riccatiIter}(Fᵀ, Cᵀ, Q_w, R, P_0, k)` converge entrywise to
`P_\infty = \mathrm{ckfAsympCov}`. -/
theorem tendsto_ckfRiccatiIter {alpha gamma d dt g r : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (hgamma : gamma ≠ 0)
    (hd : 0 < d) (hdt : 0 < dt) (hg : g ≠ 0) (hr : 0 < r)
    {P₀ : Matrix (Fin 3) (Fin 3) ℝ} (hP₀ : P₀.PosSemidef) :
    Tendsto
      (Matrix.riccatiIter (ckfTransitionMat alpha gamma d dt)ᵀ fluoOutputMatᵀ
        (ckfProcessCovMat alpha gamma g) !![r] P₀)
      atTop (𝓝 (ckfAsympCov alpha gamma d dt g r)) := by
  let A := (ckfTransitionMat alpha gamma d dt)ᵀ
  let B := fluoOutputMatᵀ
  let Q := ckfProcessCovMat alpha gamma g
  let R : Matrix (Fin 1) (Fin 1) ℝ := !![r]
  let Pstar := ckfAsympCov alpha gamma d dt g r
  have hQ : Q.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · dsimp only [Q, ckfProcessCovMat]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    · dsimp only [Q, ckfProcessCovMat]
      simp only [star_trivial]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose]
      simp only [dotProduct, Fin.sum_univ_one]
      exact mul_self_nonneg _
  have hR : R.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x hx ↦ ?_⟩
    have hquad : x ⬝ᵥ (R *ᵥ x) = r * x 0 ^ 2 := by
      simp [R, Matrix.mulVec, dotProduct]; ring
    simp only [star_trivial, hquad]
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    exact mul_pos hr (sq_pos_of_ne_zero hx0)
  have hstab_dual : Matrix.IsStabilizable A B :=
    Matrix.isStabilizable_iff_isDetectable_transpose.mpr
      (ckf_isDetectable halpha0 halpha1 hgamma hd hdt)
  have hlim0 : Tendsto (Matrix.riccatiIter A B Q R 0) atTop (𝓝 Pstar) :=
    Matrix.tendsto_riccatiIter_zero hQ hR hstab_dual
  have hPstar := isStabilizingDARE_ckfAsympCov halpha0 halpha1 hgamma hd hdt hg hr
  obtain ⟨hPstar_psd, hdare, hAstar_stab⟩ := Matrix.isStabilizingDARE_iff.mp hPstar
  let Kstar := Matrix.lqrGain A B R Pstar
  let Astar := A - B * Kstar
  have hlow : ∀ k : ℕ,
      (Matrix.riccatiIter A B Q R P₀ k - Matrix.riccatiIter A B Q R 0 k).PosSemidef := by
    intro k
    induction k with
    | zero => simpa using hP₀
    | succ k ih =>
      rw [Matrix.riccatiIter_succ, Matrix.riccatiIter_succ]
      exact Matrix.posSemidef_riccatiStep_sub_riccatiStep A B hQ hR
        (Matrix.posSemidef_riccatiIter A B hQ hR Matrix.PosSemidef.zero k) ih
  have hupp : ∀ k : ℕ,
      ((Astar ^ k)ᵀ * (P₀ - Pstar) * (Astar ^ k) -
        (Matrix.riccatiIter A B Q R P₀ k - Pstar)).PosSemidef := by
    intro k
    induction k with
    | zero =>
      simp only [Matrix.riccatiIter_zero, pow_zero, Matrix.transpose_one, Matrix.one_mul,
        Matrix.mul_one, sub_self]
      exact Matrix.PosSemidef.zero
    | succ k ih =>
      set Pk := Matrix.riccatiIter A B Q R P₀ k
      have hPk : Pk.PosSemidef := Matrix.posSemidef_riccatiIter A B hQ hR hP₀ k
      have hj_k := Matrix.lqr_matrix_joseph_completion_of_squares A B hQ hR hPk Kstar
      have hj_star := Matrix.riccatiStep_eq_joseph A B hQ hR hPstar_psd
      rw [hdare] at hj_star
      have hstep_diff : Astarᵀ * (Pk - Pstar) * Astar -
          (Matrix.riccatiStep A B Q R Pk - Pstar) =
          (Kstar - Matrix.lqrGain A B R Pk)ᵀ * Matrix.lqrControlHessian B R Pk *
            (Kstar - Matrix.lqrGain A B R Pk) := by
        have hlin : Astarᵀ * (Pk - Pstar) * Astar =
            Astarᵀ * Pk * Astar - Astarᵀ * Pstar * Astar := by
          rw [Matrix.mul_sub Astarᵀ Pk Pstar, Matrix.sub_mul]
        change Pstar = Q + Kstarᵀ * R * Kstar + Astarᵀ * Pstar * Astar at hj_star
        rw [hlin, eq_sub_of_add_eq' hj_k.symm]
        nth_rw 2 [hj_star]
        abel
      have hstep_psd : (Astarᵀ * (Pk - Pstar) * Astar -
          (Matrix.riccatiStep A B Q R Pk - Pstar)).PosSemidef := by
        rw [hstep_diff, ← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.posDef_lqrControlHessian B hR hPk).posSemidef.conjTranspose_mul_mul_same _
      have hconj_ih : ((Astar ^ (k + 1))ᵀ * (P₀ - Pstar) * (Astar ^ (k + 1)) -
          Astarᵀ * (Pk - Pstar) * Astar).PosSemidef := by
        have hpow_eq : (Astar ^ (k + 1))ᵀ * (P₀ - Pstar) * (Astar ^ (k + 1)) -
            Astarᵀ * (Pk - Pstar) * Astar =
            Astarᵀ * ((Astar ^ k)ᵀ * (P₀ - Pstar) * (Astar ^ k) - (Pk - Pstar)) * Astar := by
          rw [pow_succ, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (P₀ - Pstar), ← Matrix.mul_assoc ((Astar ^ k)ᵀ),
            ← Matrix.mul_sub Astarᵀ, ← Matrix.sub_mul]
        rw [hpow_eq, ← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact ih.conjTranspose_mul_mul_same Astar
      have hsum := hconj_ih.add hstep_psd
      simpa only [Matrix.riccatiIter_succ, sub_add_sub_cancel] using hsum
  have hquad_lim : ∀ v : Fin 3 → ℝ,
      Tendsto (fun k : ℕ ↦ v ⬝ᵥ (Matrix.riccatiIter A B Q R P₀ k *ᵥ v)) atTop
        (𝓝 (v ⬝ᵥ (Pstar *ᵥ v))) := by
    intro v
    have hlow_v : ∀ k : ℕ,
        v ⬝ᵥ (Matrix.riccatiIter A B Q R 0 k *ᵥ v) ≤
          v ⬝ᵥ (Matrix.riccatiIter A B Q R P₀ k *ᵥ v) := fun k ↦ by
      have h := (hlow k).dotProduct_mulVec_nonneg v
      simpa [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using h
    have hupp_v : ∀ k : ℕ,
        v ⬝ᵥ (Matrix.riccatiIter A B Q R P₀ k *ᵥ v) ≤
          v ⬝ᵥ (Pstar *ᵥ v) +
            ((Astar ^ k) *ᵥ v) ⬝ᵥ ((P₀ - Pstar) *ᵥ ((Astar ^ k) *ᵥ v)) := fun k ↦ by
      have h := (hupp k).dotProduct_mulVec_nonneg v
      have hquad_tr : v ⬝ᵥ (((Astar ^ k)ᵀ * (P₀ - Pstar) * (Astar ^ k)) *ᵥ v) =
          ((Astar ^ k) *ᵥ v) ⬝ᵥ ((P₀ - Pstar) *ᵥ ((Astar ^ k) *ᵥ v)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec v (Astar ^ k)ᵀ, Matrix.vecMul_transpose]
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h
      linarith
    have hlim_lo : Tendsto (fun k : ℕ ↦ v ⬝ᵥ (Matrix.riccatiIter A B Q R 0 k *ᵥ v)) atTop
        (𝓝 (v ⬝ᵥ (Pstar *ᵥ v))) := by
      have hcont : Continuous fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ v ⬝ᵥ (M *ᵥ v) := by fun_prop
      exact (hcont.tendsto Pstar).comp hlim0
    have hvec_zero : Tendsto (fun k : ℕ ↦ (Astar ^ k) *ᵥ v) atTop (𝓝 0) := by
      have hcont : Continuous fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M *ᵥ v := by fun_prop
      have h0 : Tendsto (fun k : ℕ ↦ (Astar ^ k) *ᵥ v) atTop
          (𝓝 ((0 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v)) :=
        (hcont.tendsto 0).comp (Matrix.isSchurStable_iff.mp hAstar_stab)
      simpa using h0
    have hlim_hi : Tendsto
        (fun k : ℕ ↦ v ⬝ᵥ (Pstar *ᵥ v) +
          ((Astar ^ k) *ᵥ v) ⬝ᵥ ((P₀ - Pstar) *ᵥ ((Astar ^ k) *ᵥ v))) atTop
        (𝓝 (v ⬝ᵥ (Pstar *ᵥ v))) := by
      have hcont : Continuous fun w : Fin 3 → ℝ ↦ w ⬝ᵥ ((P₀ - Pstar) *ᵥ w) := by fun_prop
      simpa using tendsto_const_nhds.add ((hcont.tendsto 0).comp hvec_zero)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo hlim_hi hlow_v hupp_v
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hdiag : ∀ a : Fin 3,
      Tendsto (fun k : ℕ ↦ Matrix.riccatiIter A B Q R P₀ k a a) atTop (𝓝 (Pstar a a)) := by
    intro a
    simpa [Pi.single_apply] using hquad_lim (Pi.single a 1)
  rcases eq_or_ne i j with rfl | hij
  · exact hdiag i
  · have hsum := hquad_lim (Pi.single i 1 + Pi.single j 1)
    have hPk_symm : ∀ k : ℕ,
        Matrix.riccatiIter A B Q R P₀ k j i = Matrix.riccatiIter A B Q R P₀ k i j := fun k ↦
      (Matrix.posSemidef_riccatiIter A B hQ hR hP₀ k).isHermitian.isSymm.apply i j
    have hPs_symm : Pstar j i = Pstar i j :=
      hPstar_psd.isHermitian.isSymm.apply i j
    have hquad_pair : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, M j i = M i j →
        (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ
          (M *ᵥ (Pi.single i 1 + Pi.single j 1)) = M i i + 2 * M i j + M j j := by
      intro M hM
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.add_apply, Pi.single_apply]
      fin_cases i <;> fin_cases j <;> simp_all <;> ring
    have hcomb : Tendsto
        (fun k : ℕ ↦ Matrix.riccatiIter A B Q R P₀ k i i +
          2 * Matrix.riccatiIter A B Q R P₀ k i j + Matrix.riccatiIter A B Q R P₀ k j j)
        atTop (𝓝 (Pstar i i + 2 * Pstar i j + Pstar j j)) := by
      rw [← hquad_pair Pstar hPs_symm]
      refine Tendsto.congr' ?_ hsum
      filter_upwards with k
      exact hquad_pair _ (hPk_symm k)
    have hlin := ((hcomb.sub (hdiag i)).sub (hdiag j)).div_const 2
    have hlim_ij : (Pstar i i + 2 * Pstar i j + Pstar j j - Pstar i i - Pstar j j) / 2 =
        Pstar i j := by ring
    rw [hlim_ij] at hlin
    refine Tendsto.congr' (Eventually.of_forall fun k ↦ ?_) hlin
    dsimp only
    ring

/-- Noiseless CKF estimation error trajectory `e_k = (F - K_\infty C)^k e_0`
(`\eqref{eq:kalman_error}`, `v_k = 0`). -/
def ckfNoiselessError (F : Matrix (Fin 3) (Fin 3) ℝ) (K : Matrix (Fin 3) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin 3) ℝ) (e₀ : Fin 3 → ℝ) (k : ℕ) : Fin 3 → ℝ :=
  ((F - K * C) ^ k) *ᵥ e₀

/-- **Global asymptotic convergence of the noiseless CKF observer (`main.tex:608–614`)**:
for any initial estimation error `e_0 = x_0 - \hat{x}_{0|-1} \in \mathbb{R}^3`,
`x_k - \hat{x}_{k|k-1} \to 0` as `k \to \infty`. -/
theorem tendsto_ckfNoiselessError {alpha gamma d dt g r : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (hgamma : gamma ≠ 0)
    (hd : 0 < d) (hdt : 0 < dt) (hg : g ≠ 0) (hr : 0 < r) (e₀ : Fin 3 → ℝ) :
    Tendsto
      (ckfNoiselessError (ckfTransitionMat alpha gamma d dt)
        (ckfAsympGain alpha gamma d dt g r) fluoOutputMat e₀)
      atTop (𝓝 0) := by
  have hstab := ckf_closedLoop_isSchurStable halpha0 halpha1 hgamma hd hdt hg hr
  have hcont : Continuous fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M *ᵥ e₀ := by fun_prop
  have h0 : Tendsto
      (ckfNoiselessError (ckfTransitionMat alpha gamma d dt)
        (ckfAsympGain alpha gamma d dt g r) fluoOutputMat e₀)
      atTop (𝓝 ((0 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ e₀)) :=
    (hcont.tendsto 0).comp (Matrix.isSchurStable_iff.mp hstab)
  simpa using h0

/-- **Positive invariance of zero error (`main.tex:615–617`)**: if `x_k - \hat{x}_{k|k-1} = 0`
at some step `k`, then `x_{k+l} - \hat{x}_{k+l|k+l-1} = 0` for all `l \in \mathbb{N}`. -/
theorem ckfNoiselessError_eq_zero_of_eq_zero (F : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Matrix (Fin 3) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin 3) ℝ) (e₀ : Fin 3 → ℝ)
    {k : ℕ} (hk : ckfNoiselessError F K C e₀ k = 0) (l : ℕ) :
    ckfNoiselessError F K C e₀ (k + l) = 0 := by
  dsimp only [ckfNoiselessError] at hk ⊢
  rw [add_comm, pow_add, ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_zero]

end RiccatiAndNoiselessObserver

/-! ### 3. Bayesian Kalman Filter (BKF) for Unknown `\mu(\cdot)` (Section 5, `main.tex:619–671`) -/

section BayesianKalmanFilter

/-- Ornstein–Uhlenbeck prior drift right-hand side `\dot{r}(t) = -\theta r(t) + \kappa w(t)`
(`\eqref{eq:prior}`, `main.tex:631`). -/
def ouPriorRhs (theta kappa r w : ℝ) : ℝ :=
  -theta * r + kappa * w

/-- Stationary variance `V = \kappa^2 / (2\theta)` of the Ornstein–Uhlenbeck prior
(`main.tex:635`). -/
def ouStationaryVar (theta kappa : ℝ) : ℝ :=
  kappa ^ 2 / (2 * theta)

/-- Stationary continuous-time Lyapunov balance `(-\theta) V + V (-\theta) + \kappa^2 = 0`
for `ouStationaryVar` (`\theta \neq 0`). -/
theorem ouStationaryVar_lyapunov {theta kappa : ℝ} (htheta : theta ≠ 0) :
    (-theta) * ouStationaryVar theta kappa + ouStationaryVar theta kappa * (-theta) +
      kappa ^ 2 = 0 := by
  rw [ouStationaryVar]
  field_simp [htheta]
  ring

/-- Augmented `4 \times 4` BKF drift matrix `A_{\mathrm{aug}} =
\begin{pmatrix} -d I_3 & N \\ 0 & -\hat{\theta} \end{pmatrix}` (`\eqref{eq:augmented}`,
`main.tex:651`). -/
def bkfAugmentedMat (alpha gamma d thetaHat : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-d,  0,  0, -1 / gamma;
      0, -d,  0, 1 - alpha;
      0,  0, -d, alpha;
      0,  0,  0, -thetaHat]

/-- Augmented `4`-dimensional inflow vector `(d s_{\mathrm{in}}, 0, 0, 0)ᵀ`
(`\eqref{eq:augmented}`). -/
def bkfInflowVec (sin d : ℝ) : Fin 4 → ℝ :=
  ![d * sin, 0, 0, 0]

/-- Augmented `4`-dimensional process-noise vector `(0, 0, 0, \hat{\kappa})ᵀ`
(`\eqref{eq:augmented}`). -/
def bkfNoiseGainVec (kappaHat : ℝ) : Fin 4 → ℝ :=
  ![0, 0, 0, kappaHat]

/-- Augmented observation matrix `C_{\mathrm{aug}} = (0, 0, 1, 0)` measuring fluorescence `f(t)`. -/
def bkfOutputMat : Matrix (Fin 1) (Fin 4) ℝ :=
  !![0, 0, 1, 0]

/-- **Exact embedding of (`\eqref{eq:fluo}`) into (`\eqref{eq:augmented}`)**: when
`r = \mu(x, t) e`, the first three coordinates of `A_{\mathrm{aug}} (x, r)ᵀ + b_{\mathrm{aug}}`
equal `f_{\mathrm{fluo}}(x, t)`. -/
theorem bkfAugmentedRhs_eq_fluoRhs (mu : (Fin 3 → ℝ) → ℝ → ℝ)
    (alpha sin gamma d thetaHat : ℝ) (x : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    (bkfAugmentedMat alpha gamma d thetaHat *ᵥ ![x 0, x 1, x 2, mu x t * x 1] +
      bkfInflowVec sin d) i.castSucc =
      fluoRhs mu alpha sin gamma d x t i := by
  fin_cases i <;>
    simp [bkfAugmentedMat, bkfInflowVec] <;>
    ring

/-- **Characteristic polynomial of `A_{\mathrm{aug}}` (`\eqref{eq:augmented}`)**:
`\det(\mu I_4 - A_{\mathrm{aug}}) = (\mu + d)^3 (\mu + \hat{\theta})`. -/
theorem bkfAugmentedMat_det (alpha gamma d thetaHat : ℝ) (μ : ℂ) :
    ((μ • (1 : Matrix (Fin 4) (Fin 4) ℂ)) -
      (bkfAugmentedMat alpha gamma d thetaHat).map Complex.ofRealHom).det =
      (μ + ↑d) ^ 3 * (μ + ↑thetaHat) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.succAbove_zero, Matrix.det_fin_three, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    bkfAugmentedMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.empty_val',
    smul_eq_mul]
  norm_num
  ring

/-- Discrete-time BKF state transition matrix `F_{\mathrm{aug}}(\Delta t) =
\exp(\Delta t A_{\mathrm{aug}})`. -/
def bkfTransitionMat (alpha gamma d thetaHat dt : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Dynamics.zohStateMat (bkfAugmentedMat alpha gamma d thetaHat) dt

/-- Nilpotent-plus-rank-1 factorization `A_{\mathrm{aug}} = (-d) I_4 + B` where
`B^2 = (d - \hat{\theta}) B`. -/
private lemma bkfAugmentedMat_shift_sq (alpha gamma d thetaHat : ℝ) :
    (bkfAugmentedMat alpha gamma d thetaHat + d • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ^ 2 =
      (d - thetaHat) •
        (bkfAugmentedMat alpha gamma d thetaHat + d • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
  have hB : bkfAugmentedMat alpha gamma d thetaHat + d • (1 : Matrix (Fin 4) (Fin 4) ℝ) =
      !![0, 0, 0, -1 / gamma; 0, 0, 0, 1 - alpha; 0, 0, 0, alpha; 0, 0, 0, d - thetaHat] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bkfAugmentedMat, sub_eq_neg_add]
  rw [hB, sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma bkfAugmentedMat_shift_pow_succ (alpha gamma d thetaHat : ℝ) (m : ℕ) :
    (bkfAugmentedMat alpha gamma d thetaHat + d • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ^ (m + 1) =
      ((d - thetaHat) ^ m) •
        (bkfAugmentedMat alpha gamma d thetaHat + d • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, smul_mul_assoc, ← sq, bkfAugmentedMat_shift_sq, smul_smul, pow_succ]

private lemma bkfTransitionMat_eq_shift (alpha gamma d thetaHat dt : ℝ) :
    bkfTransitionMat alpha gamma d thetaHat dt =
      Real.exp (-d * dt) •
        ((1 : Matrix (Fin 4) (Fin 4) ℝ) +
          (∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ * (dt ^ (m + 1) * (d - thetaHat) ^ m)) •
            (bkfAugmentedMat alpha gamma d thetaHat + d • (1 : Matrix (Fin 4) (Fin 4) ℝ))) := by
  set B := bkfAugmentedMat alpha gamma d thetaHat + d • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have hA : dt • bkfAugmentedMat alpha gamma d thetaHat =
      (-d * dt) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + dt • B := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [B, bkfAugmentedMat] <;> ring
  have hcomm : Commute ((-d * dt) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) (dt • B) :=
    (Commute.one_left _).smul_left _
  have hexp_add :
      NormedSpace.exp ((-d * dt) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + dt • B) =
        NormedSpace.exp ((-d * dt) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *
          NormedSpace.exp (dt • B) :=
    NormedSpace.exp_add_of_commute hcomm
  rw [bkfTransitionMat, Dynamics.zohStateMat_def, hA, hexp_add]
  have hexp1 : NormedSpace.exp ((-d * dt) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
      Real.exp (-d * dt) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    dsimp only
    have hpow1 : ∀ k : ℕ,
        (((k.factorial : ℝ)⁻¹) • (((-d * dt) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ^ k)) =
          (((-d * dt) ^ k / (k.factorial : ℝ)) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
      intro k
      rw [smul_pow, one_pow, smul_smul, div_eq_inv_mul]
    simp_rw [hpow1]
    rw [(Real.summable_pow_div_factorial (-d * dt)).tsum_smul_const
      (1 : Matrix (Fin 4) (Fin 4) ℝ)]
    congr 1
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    simp [div_eq_inv_mul]
  rw [hexp1, Matrix.smul_mul, Matrix.one_mul]
  congr 1
  have hterm : ∀ m : ℕ,
      (((m + 1).factorial : ℝ)⁻¹) • ((dt • B) ^ (m + 1)) =
        (((m + 1).factorial : ℝ)⁻¹ * (dt ^ (m + 1) * (d - thetaHat) ^ m)) • B := by
    intro m
    dsimp only [B]
    rw [smul_pow, bkfAugmentedMat_shift_pow_succ, smul_smul, smul_smul]
    congr 1
    ring
  let c : ℝ := max 1 |d - thetaHat|
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_abs : |d - thetaHat| ≤ c := le_max_right _ _
  have hc_nn : 0 ≤ c := zero_le_one.trans hc1
  have hdom : Summable (fun m : ℕ ↦ (c * |dt|) ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (c * |dt|))
  have hscalar_sum : Summable
      (fun m : ℕ ↦ ((m + 1).factorial : ℝ)⁻¹ * (dt ^ (m + 1) * (d - thetaHat) ^ m)) := by
    refine Summable.of_norm_bounded hdom fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, Nat.abs_cast, abs_pow, abs_pow,
      div_eq_inv_mul, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hpow_le : |d - thetaHat| ^ m ≤ c ^ (m + 1) :=
      (pow_le_pow_left₀ (abs_nonneg _) hc_abs m).trans
        (pow_le_pow_right₀ hc1 (Nat.le_succ m))
    calc |dt| ^ (m + 1) * |d - thetaHat| ^ m
        ≤ |dt| ^ (m + 1) * c ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hpow_le (pow_nonneg (abs_nonneg _) _)
      _ = c ^ (m + 1) * |dt| ^ (m + 1) := mul_comm _ _
  have hsum : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • ((dt • B) ^ k)) := by
    rw [← summable_nat_add_iff 1]
    simp_rw [hterm]
    exact hscalar_sum.smul_const B
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  congr 1
  simp_rw [hterm]
  exact hscalar_sum.tsum_smul_const B

/-- **Explicit upper-triangular formula for `bkfTransitionMat`**: `F_{\mathrm{aug}}(\Delta t)` is
upper triangular with diagonal `(e^{-d\Delta t}, e^{-d\Delta t}, e^{-d\Delta t},
e^{-\hat{\theta}\Delta t})`. -/
theorem bkfTransitionMat_diag (alpha gamma d thetaHat dt : ℝ) (i : Fin 4) :
    bkfTransitionMat alpha gamma d thetaHat dt i i =
      if i = 3 then Real.exp (-thetaHat * dt) else Real.exp (-d * dt) := by
  have hB33 : (bkfAugmentedMat alpha gamma d thetaHat + d • (1 : Matrix (Fin 4) (Fin 4) ℝ)) 3 3 =
      d - thetaHat := by
    simp [bkfAugmentedMat]; ring
  rw [bkfTransitionMat_eq_shift]
  fin_cases i
  · simp [bkfAugmentedMat]
  · simp [bkfAugmentedMat]
  · simp [bkfAugmentedMat]
  · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul,
      hB33, Fin.isValue, Fin.reduceFinMk, ↓reduceIte]
    have hfull : Summable (fun k : ℕ ↦ ((d - thetaHat) * dt) ^ k / (k.factorial : ℝ)) :=
      Real.summable_pow_div_factorial ((d - thetaHat) * dt)
    have hexp_series : ∑' k : ℕ, ((d - thetaHat) * dt) ^ k / (k.factorial : ℝ) =
        Real.exp ((d - thetaHat) * dt) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      simp [div_eq_inv_mul]
    have hsplit := hfull.tsum_eq_zero_add
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one] at hsplit
    have hmul_tail : (d - thetaHat) *
        ∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ * (dt ^ (m + 1) * (d - thetaHat) ^ m) =
        Real.exp ((d - thetaHat) * dt) - 1 := by
      rw [← tsum_mul_left]
      have hcongr : (∑' m : ℕ, (d - thetaHat) *
          (((m + 1).factorial : ℝ)⁻¹ * (dt ^ (m + 1) * (d - thetaHat) ^ m))) =
          ∑' m : ℕ, ((d - thetaHat) * dt) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        refine tsum_congr fun m ↦ ?_
        rw [mul_pow, pow_succ']
        ring
      rw [hcongr]
      linarith [hexp_series, hsplit]
    have hcalc : Real.exp (-d * dt) *
        (1 + (∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ * (dt ^ (m + 1) * (d - thetaHat) ^ m)) *
          (d - thetaHat)) =
        Real.exp (-d * dt) * Real.exp ((d - thetaHat) * dt) := by
      congr 1
      linarith
    rw [hcalc, ← Real.exp_add]
    congr 1
    ring

private lemma bkfTransitionMat_strictLower (alpha gamma d thetaHat dt : ℝ)
    {i j : Fin 4} (hij : j < i) :
    bkfTransitionMat alpha gamma d thetaHat dt i j = 0 := by
  rw [bkfTransitionMat_eq_shift]
  fin_cases i <;> fin_cases j <;> simp_all [bkfAugmentedMat]

/-- **Schur stability and complete detectability of the BKF augmented pair
(`\eqref{eq:augmented}`)**: for `0 < d`, `0 < \hat{\theta}`, and `0 < \Delta t`, every eigenvalue
of `F_{\mathrm{aug}}(\Delta t)` lies in `\{e^{-d\Delta t}, e^{-\hat{\theta}\Delta t}\} \subset
(0, 1)`, so `F_{\mathrm{aug}}(\Delta t)` is Schur stable and
`(F_{\mathrm{aug}}(\Delta t), C_{\mathrm{aug}})` is completely detectable. -/
theorem bkfTransitionMat_isSchurStable {alpha gamma d thetaHat dt : ℝ}
    (hd : 0 < d) (htheta : 0 < thetaHat) (hdt : 0 < dt) :
    (bkfTransitionMat alpha gamma d thetaHat dt).IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_ne_iff, Matrix.det_succ_row_zero] at hμ
  have hdet : ((μ • (1 : Matrix (Fin 4) (Fin 4) ℂ)) -
      (bkfTransitionMat alpha gamma d thetaHat dt).map Complex.ofRealHom).det =
      (μ - ↑(Real.exp (-d * dt))) ^ 3 * (μ - ↑(Real.exp (-thetaHat * dt))) := by
    have h10 : bkfTransitionMat alpha gamma d thetaHat dt 1 0 = 0 :=
      bkfTransitionMat_strictLower alpha gamma d thetaHat dt (by decide)
    have h20 : bkfTransitionMat alpha gamma d thetaHat dt 2 0 = 0 :=
      bkfTransitionMat_strictLower alpha gamma d thetaHat dt (by decide)
    have h30 : bkfTransitionMat alpha gamma d thetaHat dt 3 0 = 0 :=
      bkfTransitionMat_strictLower alpha gamma d thetaHat dt (by decide)
    have h21 : bkfTransitionMat alpha gamma d thetaHat dt 2 1 = 0 :=
      bkfTransitionMat_strictLower alpha gamma d thetaHat dt (by decide)
    have h31 : bkfTransitionMat alpha gamma d thetaHat dt 3 1 = 0 :=
      bkfTransitionMat_strictLower alpha gamma d thetaHat dt (by decide)
    have h32 : bkfTransitionMat alpha gamma d thetaHat dt 3 2 = 0 :=
      bkfTransitionMat_strictLower alpha gamma d thetaHat dt (by decide)
    have hdiag := bkfTransitionMat_diag alpha gamma d thetaHat dt
    have hone33 : (1 : Matrix (Fin 4) (Fin 4) ℂ) 3 (Fin.succ 0).succ.succ = 1 := rfl
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.map_apply, Complex.ofRealHom_eq_coe]
    norm_num [Fin.succAbove]
    simp only [hone33, h10, h20, h30, h21, h31, h32, hdiag 0, hdiag 1, hdiag 2, hdiag 3]
    norm_num
    ring
  rw [Matrix.det_succ_row_zero] at hdet
  rw [hdet] at hμ
  have he1_pos : 0 < Real.exp (-d * dt) := Real.exp_pos _
  have he1_lt : Real.exp (-d * dt) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have he2_pos : 0 < Real.exp (-thetaHat * dt) := Real.exp_pos _
  have he2_lt : Real.exp (-thetaHat * dt) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  rcases mul_eq_zero.mp hμ with hcube | h4
  · rw [pow_three] at hcube
    have h1 : μ - ↑(Real.exp (-d * dt)) = 0 := by
      rcases mul_eq_zero.mp hcube with h1 | hsq
      · exact h1
      · rcases mul_eq_zero.mp hsq with h1 | h1 <;> exact h1
    rw [sub_eq_zero.mp h1, Complex.norm_real, Real.norm_of_nonneg he1_pos.le]
    exact he1_lt
  · rw [sub_eq_zero.mp h4, Complex.norm_real, Real.norm_of_nonneg he2_pos.le]
    exact he2_lt

/-- Complete detectability of `(F_{\mathrm{aug}}(\Delta t), C_{\mathrm{aug}})`. -/
theorem bkf_isDetectable {alpha gamma d thetaHat dt : ℝ}
    (hd : 0 < d) (htheta : 0 < thetaHat) (hdt : 0 < dt) :
    Matrix.IsDetectable (bkfTransitionMat alpha gamma d thetaHat dt) bkfOutputMat :=
  (bkfTransitionMat_isSchurStable hd htheta hdt).isDetectable bkfOutputMat

end BayesianKalmanFilter

/-! ### 4. Section 6 Simulation Regime & Non-Vacuity Witnesses (`main.tex:690–694`) -/

section SimulationAndWitnesses

/-- **Section 6 simulation parameter regime (`main.tex:690–692`)**:
for `\gamma = 1`, `k_s = 0.2`, `\alpha = 0.3`, `s_{\mathrm{in}} = 2`, `\mu_{\max} = \ln 2`,
and `d = 0.48`, the parameters satisfy `\mu(s_{\mathrm{in}}) \le d / (1 - \alpha)`
(`0.6301\ldots \le 0.6857\ldots`), placing the Section 6 benchmark in the washout regime. -/
theorem paperSim_washout_regime :
    monodRate (Real.log 2) (1 / 5) 2 ≤ (12 / 25 : ℝ) / (1 - 3 / 10) := by
  have hlog87 : Real.log (8 / 7) < 1 / 7 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 7) (by norm_num)
    linarith
  have hlogrem : Real.log (16807 / 16384) < 423 / 16384 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 16807 / 16384) (by norm_num)
    linarith
  have htwo : (2 : ℝ) = (8 / 7) ^ 5 * (16807 / 16384) := by norm_num
  have hlog2 : Real.log 2 < 84883 / 114688 := by
    rw [htwo, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith
  rw [monodRate_def]
  linarith

/-- Any trajectory of (`\eqref{eq:fluo}`) under the Section 6 benchmark parameters converges
globally to the washout steady state `(s_{\mathrm{in}}, 0, 0)ᵀ = (2, 0, 0)ᵀ`. -/
theorem paperSim_tendsto_washout {t₀ : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsFluoSolution (fun y _ ↦ monodRate (Real.log 2) (1 / 5) (y 0))
      (3 / 10) 2 1 (12 / 25) (Set.Ici t₀) x)
    (hs₀ : 0 ≤ x t₀ 0) (he₀ : 0 ≤ x t₀ 1) (hf₀ : 0 ≤ x t₀ 2) :
    Tendsto x atTop (𝓝 (washoutEquilibrium 2)) :=
  tendsto_washout_of_ge (Real.log_pos (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    paperSim_washout_regime hx hs₀ he₀ hf₀

/-- **Joint coexistence-regime non-vacuity witness**: concrete biological parameter tuple
`(\mu_{\max}, k_s, \alpha, s_{\mathrm{in}}, \gamma, d, \Delta t, g, r, \hat{\theta}) =
(2, 1, 1/2, 3, 1, 1/2, 1/10, 1, 1, 1/5)` simultaneously satisfying:
1. Strict coexistence feasibility `d / (1 - \alpha) < \mu(s_{\mathrm{in}})` and strictly positive
   coexistence equilibrium `x^* \in (0, \infty)^3`.
2. Complete detectability of `(F, C)`, complete stabilizability of `(F, N G)`, unique
   stabilizing DARE covariance `P_\infty`, Schur-stable closed-loop observer `F - K_\infty C`,
   and global noiseless observer convergence.
3. Complete detectability of the BKF augmented pair `(F_{\mathrm{aug}}, C_{\mathrm{aug}})`. -/
theorem coexistence_witness_joint :
    let mumax : ℝ := 2
    let ks : ℝ := 1
    let alpha : ℝ := 1 / 2
    let sin : ℝ := 3
    let gamma : ℝ := 1
    let d : ℝ := 1 / 2
    let dt : ℝ := 1 / 10
    let g : ℝ := 1
    let r : ℝ := 1
    let thetaHat : ℝ := 1 / 5
    d / (1 - alpha) < monodRate mumax ks sin ∧
      (∀ i : Fin 3, 0 < coexistenceEquilibrium mumax ks alpha sin gamma d i) ∧
      Matrix.IsDetectable (ckfTransitionMat alpha gamma d dt) fluoOutputMat ∧
      Matrix.IsStabilizable (ckfTransitionMat alpha gamma d dt)
        (fluoStoichMat alpha gamma * !![g]) ∧
      (ckfTransitionMat alpha gamma d dt -
        ckfAsympGain alpha gamma d dt g r * fluoOutputMat).IsSchurStable ∧
      Matrix.IsDetectable (bkfTransitionMat alpha gamma d thetaHat dt) bkfOutputMat := by
  dsimp only
  have hlt : (1 / 2 : ℝ) / (1 - 1 / 2) < monodRate 2 1 3 := by
    rw [monodRate_def]
    norm_num
  obtain ⟨h0, h1, h2⟩ := (coexistenceEquilibrium_pos_iff (mumax := 2) (ks := 1) (alpha := 1 / 2)
    (sin := 3) (gamma := 1) (d := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).mpr hlt
  refine ⟨hlt, fun i ↦ by fin_cases i <;> assumption, ?_, ?_, ?_, ?_⟩
  · exact ckf_isDetectable (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact ckf_isStabilizable (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact ckf_closedLoop_isSchurStable (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact bkf_isDetectable (by norm_num) (by norm_num) (by norm_num)

end SimulationAndWitnesses

end

end Papers.arxiv_2404_16649
