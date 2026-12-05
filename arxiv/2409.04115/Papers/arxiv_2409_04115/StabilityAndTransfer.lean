module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olle Kjellqvist, Anders Rantzer, "Output
   Feedback Minimax Adaptive Control", arXiv:2409.04115 (v1), https://arxiv.org/abs/2409.04115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.TransferFunction
public import Papers.arxiv_2409_04115.OutputFeedbackRiccati
public import Papers.arxiv_2409_04115.PeriodicBellman

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Jury Stability, Double-Integrator Transfer Functions, and Source-Errata Witnesses

Closed-form `2 × 2` Jury Schur-stability characterization, delayed discrete-time integrator
closed-loop stability conditions, transfer-function realizations and unit-circle Bode magnitude
symmetry for the minimum-phase and nonminimum-phase double-integrator plants, and compiling
counterexamples for all four statement discrepancies identified in `arXiv:2409.04115v1`.

## Main declarations

- `isSchurStable_fin2_iff`: Jury Schur-stability criterion for real `2 × 2` matrices.
- `delayedIntegratorA`, `delayedIntegratorB`, `inputDelayedIntegratorA`,
  `inputDelayedIntegratorB`, `charpoly_delayedIntegrator_sub`,
  `isSchurStable_delayedIntegrator_sub_iff`, `isSchurStable_inputDelayedIntegrator_sub_iff`.
- `doubleIntegratorA`, `doubleIntegratorBVec`, `doubleIntegratorB`, `cMPVec`, `cNMPVec`,
  `sisoDenomPoly_doubleIntegrator`, `sisoTransferFun_doubleIntegrator_mp`,
  `sisoTransferFun_doubleIntegrator_nmp`, `sisoTransferFun_doubleIntegrator_mp_zero`,
  `sisoTransferFun_doubleIntegrator_nmp_zero`,
  `sisoTransferFun_doubleIntegrator_zeros_101_div_100`,
  `norm_sisoTransferFun_doubleIntegrator_mp_eq_nmp`, `mpOutputModel`, `nmpOutputModel`,
  `isRegularOutputFeedbackModel_mpOutputModel`, `isRegularOutputFeedbackModel_nmpOutputModel`.
- `errata_assumption1_rank_swap`, `errataBoundaryProblem`, `errata_lemma1_semidefinite_boundary`,
  `errataPeriodicHessian`, `errataPeriodicProblem`,
  `errata_corollary_periodic1_missing_lower_bound`, `literalAppendixA`,
  `errata_appendix_lemma2_literal_matrix`.

## Source correspondence

Corresponds to `tex/` (`arXiv:2409.04115v1`):
- `tex/appendix.tex` (`\label{lemma:stability_conditions}`, `\eqref{eq:stability_conditions}`,
  `\eqref{eq:stability_conditions_k1}`, `\eqref{eq:stability_conditions_k2}`) and
  `tex/examples.tex` (`\label{sec:examples:statefeedback}`, `\eqref{eq:sf:linear:delay:state}`,
  `\eqref{eq:sf:linear:delay:input}`): `isSchurStable_fin2_iff`, `delayedIntegratorA`,
  `delayedIntegratorB`, `inputDelayedIntegratorA`, `inputDelayedIntegratorB`,
  `charpoly_delayedIntegrator_sub`, `isSchurStable_delayedIntegrator_sub_iff`,
  `isSchurStable_inputDelayedIntegrator_sub_iff`.
- `tex/intro.tex` (`\eqref{eq:intro:mp}`, `\eqref{eq:intro:nmp}`) and `tex/examples.tex`:
  `doubleIntegratorA`, `doubleIntegratorBVec`, `cMPVec`, `cNMPVec`,
  `sisoDenomPoly_doubleIntegrator`, `sisoTransferFun_doubleIntegrator_mp`,
  `sisoTransferFun_doubleIntegrator_nmp`, `sisoTransferFun_doubleIntegrator_mp_zero`,
  `sisoTransferFun_doubleIntegrator_nmp_zero`, `norm_sisoTransferFun_doubleIntegrator_mp_eq_nmp`,
  `mpOutputModel`, `nmpOutputModel`, `isRegularOutputFeedbackModel_mpOutputModel`,
  `isRegularOutputFeedbackModel_nmpOutputModel`.

## Formalization Notes

Four statement discrepancies in `arXiv:2409.04115v1` are documented with compiling witnesses:
1. `tex/output_feedback.tex` lines 28–35: row rank
   and column rank are transposed (`errata_assumption1_rank_swap`).
2. `tex/output_feedback.tex` line 92: at the semidefinite
   boundary `S_0 = Q`, `S_0 ⊁ Q` need not make the minimax value unbounded even when every forward
   Riccati step is nonsingular (`errata_lemma1_semidefinite_boundary`).
3. `tex/bellman_inequalities.tex` lines 101–115: omitting `Vbar ≥ V_0`
   allows constant negative functions `Vbar ≡ -1` to satisfy `B_η Vbar ≤ Vbar` on problems with
   unbounded value iteration and nonnegative worst-case cost
   (`errata_corollary_periodic1_missing_lower_bound`).
4. `tex/appendix.tex` lines 45–64: the displayed open-loop
   matrix `[[1, i], [0, 1]]` with `u_t = K_i x_t` does not match the proof's characteristic
   polynomial `(z - 1)(z + k_2^i) + i k_1^i` (`tex/appendix.tex` line 69), which instead belongs to
   the delayed integrator closed-loop matrix `delayedIntegratorA i - delayedIntegratorB * K_i` used
   in `tex/examples.tex` line 18 (`errata_appendix_lemma2_literal_matrix`).
-/

@[expose] public section

open Matrix Polynomial
open scoped MatrixOrder

namespace Papers.arxiv_2409_04115

/-! ## Jury Stability for 2×2 Real Matrices and Delayed Integrators -/

section JuryAndDelayedIntegrator

private lemma mem_spectrum_fin2_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (A.map Complex.ofRealHom) ↔
      μ ^ 2 - (A.trace : ℂ) * μ + (A.det : ℂ) = 0 := by
  let Aℂ : Matrix (Fin 2) (Fin 2) ℂ := A.map Complex.ofRealHom
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  have h00 : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aℂ) 0 0 = μ - (A 0 0 : ℂ) := by simp [Aℂ]
  have h11 : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aℂ) 1 1 = μ - (A 1 1 : ℂ) := by simp [Aℂ]
  have h01 : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aℂ) 0 1 = -(A 0 1 : ℂ) := by simp [Aℂ]
  have h10 : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aℂ) 1 0 = -(A 1 0 : ℂ) := by simp [Aℂ]
  have hdet : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aℂ).det =
      μ ^ 2 - (A.trace : ℂ) * μ + (A.det : ℂ) := by
    rw [Matrix.det_fin_two, h00, h11, h01, h10, Matrix.trace_fin_two, Matrix.det_fin_two]
    push_cast
    ring
  rw [hdet]

private lemma quadratic_roots_norm_lt_one_iff (t d : ℝ) :
    (∀ μ : ℂ, μ ^ 2 - (t : ℂ) * μ + (d : ℂ) = 0 → ‖μ‖ < 1) ↔
      0 < 1 - t + d ∧ 0 < 1 + t + d ∧ d < 1 := by
  by_cases hΔ : 0 ≤ t ^ 2 - 4 * d
  · let s : ℝ := √(t ^ 2 - 4 * d)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt hΔ
    let r₁ : ℝ := (t + s) / 2
    let r₂ : ℝ := (t - s) / 2
    have hr_le : r₂ ≤ r₁ := by dsimp [r₁, r₂]; linarith
    have hr_sum : r₁ + r₂ = t := by dsimp [r₁, r₂]; ring
    have hr_mul : r₁ * r₂ = d := by
      calc r₁ * r₂ = (t ^ 2 - s ^ 2) / 4 := by dsimp [r₁, r₂]; ring
        _ = d := by rw [hs_sq]; ring
    have hfac : ∀ μ : ℂ,
        μ ^ 2 - (t : ℂ) * μ + (d : ℂ) = (μ - (r₁ : ℂ)) * (μ - (r₂ : ℂ)) := fun μ ↦ by
      rw [← hr_sum, ← hr_mul]; push_cast; ring
    refine ⟨fun hroots ↦ ?_, fun ⟨h1, h2, h3⟩ μ hμ ↦ ?_⟩
    · have h₁ : |r₁| < 1 := by simpa [Complex.norm_real] using hroots (r₁ : ℂ) (by rw [hfac]; simp)
      have h₂ : |r₂| < 1 := by simpa [Complex.norm_real] using hroots (r₂ : ℂ) (by rw [hfac]; simp)
      obtain ⟨hr₁_lo, hr₁_hi⟩ := abs_lt.mp h₁
      obtain ⟨hr₂_lo, hr₂_hi⟩ := abs_lt.mp h₂
      refine ⟨?_, ?_, by nlinarith⟩
      · have hprod : 0 < (1 - r₁) * (1 - r₂) := mul_pos (by linarith) (by linarith)
        nlinarith
      · have hprod : 0 < (1 + r₁) * (1 + r₂) := mul_pos (by linarith) (by linarith)
        nlinarith
    · rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hμ
      have hprod_pos₁ : 0 < (1 - r₁) * (1 - r₂) := by nlinarith
      have hprod_pos₂ : 0 < (1 + r₁) * (1 + r₂) := by nlinarith
      have hr₁_lt : r₁ < 1 := by
        by_contra hge; push Not at hge
        have hr₂_ge : 1 ≤ r₂ := by nlinarith
        nlinarith
      have hr₂_gt : -1 < r₂ := by
        by_contra hle; push Not at hle
        have hr₁_le : r₁ ≤ -1 := by nlinarith
        nlinarith
      rcases hμ with rfl | rfl <;> rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      · exact ⟨by linarith, hr₁_lt⟩
      · exact ⟨hr₂_gt, by linarith⟩
  · push Not at hΔ
    let s : ℝ := √(4 * d - t ^ 2)
    have hs_sq : s ^ 2 = 4 * d - t ^ 2 := Real.sq_sqrt (by linarith)
    let μ₁ : ℂ := ((t / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I
    let μ₂ : ℂ := ((t / 2 : ℝ) : ℂ) - ((s / 2 : ℝ) : ℂ) * Complex.I
    have hfac : ∀ μ : ℂ, μ ^ 2 - (t : ℂ) * μ + (d : ℂ) = (μ - μ₁) * (μ - μ₂) := fun μ ↦ by
      have hd_eq : d = (t ^ 2 + s ^ 2) / 4 := by rw [hs_sq]; ring
      dsimp [μ₁, μ₂]
      calc μ ^ 2 - (t : ℂ) * μ + (d : ℂ)
          = (μ - ((t / 2 : ℝ) : ℂ)) ^ 2 - (((s / 2 : ℝ) : ℂ) * Complex.I) ^ 2 -
              (((t ^ 2 + s ^ 2) / 4 : ℝ) : ℂ) + (d : ℂ) := by
            rw [mul_pow, Complex.I_sq]; push_cast; ring
        _ = (μ - (((t / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I)) *
              (μ - (((t / 2 : ℝ) : ℂ) - ((s / 2 : ℝ) : ℂ) * Complex.I)) := by
            rw [← hd_eq]; ring
    have hnorm₁ : ‖μ₁‖ ^ 2 = d := by
      have hre : μ₁.re = t / 2 := by simp [μ₁]
      have him : μ₁.im = s / 2 := by simp [μ₁]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; nlinarith
    have hnorm₂ : ‖μ₂‖ ^ 2 = d := by
      have hre : μ₂.re = t / 2 := by simp [μ₂]
      have him : μ₂.im = -(s / 2) := by simp [μ₂]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; nlinarith
    refine ⟨fun hroots ↦ ?_, fun ⟨_, _, hd_lt⟩ μ hμ ↦ ?_⟩
    · have hμ₁ : ‖μ₁‖ < 1 := hroots μ₁ (by rw [hfac]; simp)
      refine ⟨by nlinarith [sq_nonneg (1 - t / 2)], by nlinarith [sq_nonneg (1 + t / 2)], ?_⟩
      nlinarith [norm_nonneg μ₁]
    · rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hμ
      rcases hμ with rfl | rfl
      · nlinarith [norm_nonneg μ₁]
      · nlinarith [norm_nonneg μ₂]

/-- Jury Schur-stability criterion for real `2 × 2` matrices: `A` is Schur stable if and only if
`0 < 1 - A.trace + A.det`, `0 < 1 + A.trace + A.det`, and `A.det < 1`. -/
theorem isSchurStable_fin2_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.IsSchurStable ↔
      0 < 1 - A.trace + A.det ∧ 0 < 1 + A.trace + A.det ∧ A.det < 1 := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  simp_rw [mem_spectrum_fin2_iff]
  exact quadratic_roots_norm_lt_one_iff A.trace A.det

/-- State-transition matrix `[[1, s], [0, 0]]` of the discrete-time delayed integrator with gain
sign parameter `s` in the state matrix. -/
def delayedIntegratorA (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, s], ![0, 0]]

/-- Definitional unfolding of `delayedIntegratorA`. -/
theorem delayedIntegratorA_def (s : ℝ) :
    delayedIntegratorA s = Matrix.of ![![1, s], ![0, 0]] := rfl

/-- Input matrix `[[0], [1]]` of the discrete-time delayed integrator with state-matrix sign
uncertainty. -/
def delayedIntegratorB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![1]]

/-- Definitional unfolding of `delayedIntegratorB`. -/
theorem delayedIntegratorB_def :
    delayedIntegratorB = Matrix.of ![![0], ![1]] := rfl

/-- State-transition matrix `[[1, 1], [0, 0]]` of the discrete-time delayed integrator with sign
uncertainty placed in the input matrix. -/
def inputDelayedIntegratorA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![0, 0]]

/-- Definitional unfolding of `inputDelayedIntegratorA`. -/
theorem inputDelayedIntegratorA_def :
    inputDelayedIntegratorA = Matrix.of ![![1, 1], ![0, 0]] := rfl

/-- Input matrix `[[0], [s]]` of the discrete-time delayed integrator with input-gain sign
parameter `s`. -/
def inputDelayedIntegratorB (s : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![s]]

/-- Definitional unfolding of `inputDelayedIntegratorB`. -/
theorem inputDelayedIntegratorB_def (s : ℝ) :
    inputDelayedIntegratorB s = Matrix.of ![![0], ![s]] := rfl

private lemma col_mul_fin2_entries (s : ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) :
    (inputDelayedIntegratorB s * K) 0 0 = 0 ∧
      (inputDelayedIntegratorB s * K) 0 1 = 0 ∧
      (inputDelayedIntegratorB s * K) 1 0 = s * K 0 0 ∧
      (inputDelayedIntegratorB s * K) 1 1 = s * K 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [inputDelayedIntegratorB, vecMul, dotProduct]

private lemma delayedIntegrator_sub_entries (s : ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) :
    (delayedIntegratorA s - delayedIntegratorB * K) 0 0 = 1 ∧
      (delayedIntegratorA s - delayedIntegratorB * K) 0 1 = s ∧
      (delayedIntegratorA s - delayedIntegratorB * K) 1 0 = -K 0 0 ∧
      (delayedIntegratorA s - delayedIntegratorB * K) 1 1 = -K 0 1 := by
  have hb : delayedIntegratorB = inputDelayedIntegratorB 1 := rfl
  obtain ⟨hb00, hb01, hb10, hb11⟩ := col_mul_fin2_entries 1 K
  rw [hb]
  exact ⟨by simp [delayedIntegratorA, hb00], by simp [delayedIntegratorA, hb01],
    by simp [delayedIntegratorA, hb10], by simp [delayedIntegratorA, hb11]⟩

/-- Closed-loop characteristic polynomial of `delayedIntegratorA s - delayedIntegratorB * K`:
`X ^ 2 + (K 0 1 - 1) X + (s * K 0 0 - K 0 1)`. -/
theorem charpoly_delayedIntegrator_sub (s : ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) :
    (delayedIntegratorA s - delayedIntegratorB * K).charpoly =
      X ^ 2 + C (K 0 1 - 1) * X + C (s * K 0 0 - K 0 1) := by
  obtain ⟨h00, h01, h10, h11⟩ := delayedIntegrator_sub_entries s K
  set M := delayedIntegratorA s - delayedIntegratorB * K
  have hc00 : M.charmatrix 0 0 = X - 1 := by simp [Matrix.charmatrix, h00]
  have hc01 : M.charmatrix 0 1 = -C s := by simp [Matrix.charmatrix, h01]
  have hc10 : M.charmatrix 1 0 = C (K 0 0) := by simp [Matrix.charmatrix, h10]
  have hc11 : M.charmatrix 1 1 = X + C (K 0 1) := by simp [Matrix.charmatrix, h11]
  rw [Matrix.charpoly, Matrix.det_fin_two, hc00, hc01, hc10, hc11]
  simp only [map_sub, map_one, map_mul]
  ring

/-- Closed-loop Schur-stability characterization for the delayed integrator
`delayedIntegratorA s - delayedIntegratorB * K` with `s = 1 ∨ s = -1`. -/
theorem isSchurStable_delayedIntegrator_sub_iff {s : ℝ} (hs : s = 1 ∨ s = -1)
    (K : Matrix (Fin 1) (Fin 2) ℝ) :
    (delayedIntegratorA s - delayedIntegratorB * K).IsSchurStable ↔
      0 < s * K 0 0 ∧ s * K 0 0 - 1 < K 0 1 ∧ K 0 1 < 1 + s * K 0 0 / 2 := by
  obtain ⟨h00, h01, h10, h11⟩ := delayedIntegrator_sub_entries s K
  rw [isSchurStable_fin2_iff, Matrix.trace_fin_two, Matrix.det_fin_two, h00, h01, h10, h11]
  rcases hs with rfl | rfl <;> constructor <;> rintro ⟨h1, h2, h3⟩ <;>
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Closed-loop Schur-stability characterization for the input-uncertain delayed integrator
`inputDelayedIntegratorA - inputDelayedIntegratorB s * K` with `s = 1 ∨ s = -1`. -/
theorem isSchurStable_inputDelayedIntegrator_sub_iff {s : ℝ} (hs : s = 1 ∨ s = -1)
    (K : Matrix (Fin 1) (Fin 2) ℝ) :
    (inputDelayedIntegratorA - inputDelayedIntegratorB s * K).IsSchurStable ↔
      0 < s * K 0 0 ∧ s * K 0 0 - 1 < s * K 0 1 ∧ s * K 0 1 < 1 + s * K 0 0 / 2 := by
  obtain ⟨hb00, hb01, hb10, hb11⟩ := col_mul_fin2_entries s K
  set M := inputDelayedIntegratorA - inputDelayedIntegratorB s * K
  have h00 : M 0 0 = 1 := by simp [M, inputDelayedIntegratorA, hb00]
  have h01 : M 0 1 = 1 := by simp [M, inputDelayedIntegratorA, hb01]
  have h10 : M 1 0 = -(s * K 0 0) := by simp [M, inputDelayedIntegratorA, hb10]
  have h11 : M 1 1 = -(s * K 0 1) := by simp [M, inputDelayedIntegratorA, hb11]
  rw [isSchurStable_fin2_iff, Matrix.trace_fin_two, Matrix.det_fin_two, h00, h01, h10, h11]
  rcases hs with rfl | rfl <;> constructor <;> rintro ⟨h1, h2, h3⟩ <;>
    exact ⟨by linarith, by linarith, by linarith⟩

end JuryAndDelayedIntegrator

/-! ## Double-Integrator Transfer Functions, Zeros, Bode Magnitude, and Plant Regularity -/

section DoubleIntegratorTransfer

/-- Discrete-time double-integrator state matrix `[[1, 1], [0, 1]]`. -/
def doubleIntegratorA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![0, 1]]

/-- Definitional unfolding of `doubleIntegratorA`. -/
theorem doubleIntegratorA_def :
    doubleIntegratorA = Matrix.of ![![1, 1], ![0, 1]] := rfl

/-- Discrete-time double-integrator input vector `![0, 1]`. -/
def doubleIntegratorBVec : Fin 2 → ℝ :=
  ![0, 1]

/-- Definitional unfolding of `doubleIntegratorBVec`. -/
theorem doubleIntegratorBVec_def :
    doubleIntegratorBVec = ![0, 1] := rfl

/-- Discrete-time double-integrator input matrix `[[0], [1]]`. -/
def doubleIntegratorB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![1]]

/-- Definitional unfolding of `doubleIntegratorB`. -/
theorem doubleIntegratorB_def :
    doubleIntegratorB = Matrix.of ![![0], ![1]] := rfl

/-- Minimum-phase output row vector `![-1 / z₀ + z₀, z₀]` parameterized by `z₀`. -/
noncomputable def cMPVec (z₀ : ℝ) : Fin 2 → ℝ :=
  ![-1 / z₀ + z₀, z₀]

/-- Definitional unfolding of `cMPVec`. -/
theorem cMPVec_def (z₀ : ℝ) :
    cMPVec z₀ = ![-1 / z₀ + z₀, z₀] := rfl

/-- Nonminimum-phase output row vector `![-z₀ + 1 / z₀, 1 / z₀]` parameterized by `z₀`. -/
noncomputable def cNMPVec (z₀ : ℝ) : Fin 2 → ℝ :=
  ![-z₀ + 1 / z₀, 1 / z₀]

/-- Definitional unfolding of `cNMPVec`. -/
theorem cNMPVec_def (z₀ : ℝ) :
    cNMPVec z₀ = ![-z₀ + 1 / z₀, 1 / z₀] := rfl

/-- Characteristic denominator polynomial `(X - 1) ^ 2` of the complexified double integrator. -/
theorem sisoDenomPoly_doubleIntegrator :
    (doubleIntegratorA.map Complex.ofRealHom).sisoDenomPoly = (Polynomial.X - 1) ^ 2 := by
  let Aℂ := doubleIntegratorA.map Complex.ofRealHom
  have h00 : Aℂ.charmatrix 0 0 = X - 1 := by simp [Aℂ, doubleIntegratorA, Matrix.charmatrix]
  have h01 : Aℂ.charmatrix 0 1 = -1 := by simp [Aℂ, doubleIntegratorA, Matrix.charmatrix]
  have h10 : Aℂ.charmatrix 1 0 = 0 := by simp [Aℂ, doubleIntegratorA, Matrix.charmatrix]
  have h11 : Aℂ.charmatrix 1 1 = X - 1 := by simp [Aℂ, doubleIntegratorA, Matrix.charmatrix]
  rw [Matrix.sisoDenomPoly_def, Matrix.charpoly, Matrix.det_fin_two, h00, h01, h10, h11]
  ring

private lemma eval_sisoDenomPoly_doubleIntegrator_ne_zero {z : ℂ} (hz : z ≠ 1) :
    (doubleIntegratorA.map Complex.ofRealHom).sisoDenomPoly.eval z ≠ 0 := by
  rw [sisoDenomPoly_doubleIntegrator, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one]
  exact pow_ne_zero 2 (sub_ne_zero.mpr hz)

private lemma eval_sisoNumerPoly_doubleIntegrator (z : ℂ) (c : Fin 2 → ℝ) :
    (Matrix.sisoNumerPoly (doubleIntegratorA.map Complex.ofRealHom)
        (Complex.ofRealHom ∘ doubleIntegratorBVec) (Complex.ofRealHom ∘ c)).eval z =
      (c 0 : ℂ) + (c 1 : ℂ) * (z - 1) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := z • 1 - doubleIntegratorA.map Complex.ofRealHom
  have h00 : M 0 0 = z - 1 := by simp [M, doubleIntegratorA]
  have h01 : M 0 1 = -1 := by simp [M, doubleIntegratorA]
  have h10 : M 1 0 = 0 := by simp [M, doubleIntegratorA]
  have h11 : M 1 1 = z - 1 := by simp [M, doubleIntegratorA]
  have hadj0 : (M.adjugate *ᵥ (Complex.ofRealHom ∘ doubleIntegratorBVec)) 0 = 1 := by
    rw [Matrix.adjugate_fin_two]
    simp [doubleIntegratorBVec, mulVec, dotProduct, Fin.sum_univ_two, h01, h11]
  have hadj1 : (M.adjugate *ᵥ (Complex.ofRealHom ∘ doubleIntegratorBVec)) 1 = z - 1 := by
    rw [Matrix.adjugate_fin_two]
    simp [doubleIntegratorBVec, mulVec, dotProduct, Fin.sum_univ_two, h00, h10]
  rw [Matrix.sisoNumerPoly_eval]
  change (Complex.ofRealHom ∘ c) ⬝ᵥ (M.adjugate *ᵥ (Complex.ofRealHom ∘ doubleIntegratorBVec)) = _
  simp only [dotProduct, Fin.sum_univ_two, Function.comp_apply, hadj0, hadj1, mul_one]
  rfl

/-- Transfer function `G_mp(z) = (z₀ z - 1 / z₀) / (z - 1) ^ 2` of the minimum-phase double
integrator realization away from the double pole `z = 1`. -/
theorem sisoTransferFun_doubleIntegrator_mp {z : ℂ} (hz : z ≠ 1) {z₀ : ℝ} (hz₀ : z₀ ≠ 0) :
    Matrix.sisoTransferFun (doubleIntegratorA.map Complex.ofRealHom)
        (Complex.ofRealHom ∘ doubleIntegratorBVec) (Complex.ofRealHom ∘ cMPVec z₀) z =
      ((z₀ : ℂ) * z - 1 / (z₀ : ℂ)) / (z - 1) ^ 2 := by
  have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hz₀' : (z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₀
  rw [Matrix.sisoTransferFun_eq_div _ _ _ (eval_sisoDenomPoly_doubleIntegrator_ne_zero hz),
    sisoDenomPoly_doubleIntegrator, eval_sisoNumerPoly_doubleIntegrator]
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  have hc0 : cMPVec z₀ 0 = -1 / z₀ + z₀ := rfl
  have hc1 : cMPVec z₀ 1 = z₀ := rfl
  rw [hc0, hc1]
  push_cast
  field_simp [hz', hz₀']
  ring

/-- Transfer function `G_nmp(z) = (z / z₀ - z₀) / (z - 1) ^ 2` of the nonminimum-phase double
integrator realization away from the double pole `z = 1`. -/
theorem sisoTransferFun_doubleIntegrator_nmp {z : ℂ} (hz : z ≠ 1) {z₀ : ℝ} (hz₀ : z₀ ≠ 0) :
    Matrix.sisoTransferFun (doubleIntegratorA.map Complex.ofRealHom)
        (Complex.ofRealHom ∘ doubleIntegratorBVec) (Complex.ofRealHom ∘ cNMPVec z₀) z =
      (z / (z₀ : ℂ) - (z₀ : ℂ)) / (z - 1) ^ 2 := by
  have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hz₀' : (z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₀
  rw [Matrix.sisoTransferFun_eq_div _ _ _ (eval_sisoDenomPoly_doubleIntegrator_ne_zero hz),
    sisoDenomPoly_doubleIntegrator, eval_sisoNumerPoly_doubleIntegrator]
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  have hc0 : cNMPVec z₀ 0 = -z₀ + 1 / z₀ := rfl
  have hc1 : cNMPVec z₀ 1 = 1 / z₀ := rfl
  rw [hc0, hc1]
  push_cast
  field_simp [hz', hz₀']
  ring

/-- For `1 < |z₀|`, the minimum-phase transfer function `G_mp` has a strictly minimum-phase zero
inside the open unit disk at `z_mp = 1 / z₀ ^ 2`. -/
theorem sisoTransferFun_doubleIntegrator_mp_zero {z₀ : ℝ} (hz₀ : 1 < |z₀|) :
    let z_mp : ℂ := 1 / (z₀ : ℂ) ^ 2
    ‖z_mp‖ < 1 ∧ z_mp ≠ 1 ∧
      Matrix.sisoTransferFun (doubleIntegratorA.map Complex.ofRealHom)
        (Complex.ofRealHom ∘ doubleIntegratorBVec) (Complex.ofRealHom ∘ cMPVec z₀) z_mp = 0 := by
  intro z_mp
  have hz₀_ne : z₀ ≠ 0 := by rintro rfl; norm_num at hz₀
  have hz₀_sq : 1 < |z₀| ^ 2 := by nlinarith
  have hnorm : ‖z_mp‖ < 1 := by
    dsimp [z_mp]
    rw [norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact (div_lt_one (by positivity)).mpr hz₀_sq
  have hne : z_mp ≠ 1 := fun h ↦ by rw [h, norm_one] at hnorm; exact lt_irrefl 1 hnorm
  refine ⟨hnorm, hne, ?_⟩
  rw [sisoTransferFun_doubleIntegrator_mp hne hz₀_ne]
  have hz₀ℂ : (z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₀_ne
  dsimp [z_mp]
  have hnum : (z₀ : ℂ) * (1 / (z₀ : ℂ) ^ 2) - 1 / (z₀ : ℂ) = 0 := by field_simp [hz₀ℂ]; ring
  rw [hnum, zero_div]

/-- For `1 < |z₀|`, the nonminimum-phase transfer function `G_nmp` has a strictly nonminimum-phase
zero outside the closed unit disk at `z_nmp = z₀ ^ 2`. -/
theorem sisoTransferFun_doubleIntegrator_nmp_zero {z₀ : ℝ} (hz₀ : 1 < |z₀|) :
    let z_nmp : ℂ := (z₀ : ℂ) ^ 2
    1 < ‖z_nmp‖ ∧ z_nmp ≠ 1 ∧
      Matrix.sisoTransferFun (doubleIntegratorA.map Complex.ofRealHom)
        (Complex.ofRealHom ∘ doubleIntegratorBVec) (Complex.ofRealHom ∘ cNMPVec z₀) z_nmp = 0 := by
  intro z_nmp
  have hz₀_ne : z₀ ≠ 0 := by rintro rfl; norm_num at hz₀
  have hnorm : 1 < ‖z_nmp‖ := by
    dsimp [z_nmp]
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    nlinarith
  have hne : z_nmp ≠ 1 := fun h ↦ by rw [h, norm_one] at hnorm; exact lt_irrefl 1 hnorm
  refine ⟨hnorm, hne, ?_⟩
  rw [sisoTransferFun_doubleIntegrator_nmp hne hz₀_ne]
  have hz₀ℂ : (z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₀_ne
  dsimp [z_nmp]
  have hnum : (z₀ : ℂ) ^ 2 / (z₀ : ℂ) - (z₀ : ℂ) = 0 := by field_simp [hz₀ℂ]; ring
  rw [hnum, zero_div]

/-- At the benchmark parameter `z₀ = 101 / 100`, `G_mp` has a minimum-phase zero at
`1 / (101 / 100) ^ 2`, `G_nmp` has a nonminimum-phase zero at `(101 / 100) ^ 2`, and the two zeros
are reciprocal reflections across the unit circle. -/
theorem sisoTransferFun_doubleIntegrator_zeros_101_div_100 :
    let z₀ : ℝ := 101 / 100
    let z_mp : ℂ := 1 / (z₀ : ℂ) ^ 2
    let z_nmp : ℂ := (z₀ : ℂ) ^ 2
    ‖z_mp‖ < 1 ∧ 1 < ‖z_nmp‖ ∧ z_mp * z_nmp = 1 ∧
      Matrix.sisoTransferFun (doubleIntegratorA.map Complex.ofRealHom)
        (Complex.ofRealHom ∘ doubleIntegratorBVec) (Complex.ofRealHom ∘ cMPVec z₀) z_mp = 0 ∧
      Matrix.sisoTransferFun (doubleIntegratorA.map Complex.ofRealHom)
        (Complex.ofRealHom ∘ doubleIntegratorBVec) (Complex.ofRealHom ∘ cNMPVec z₀) z_nmp = 0 := by
  intro z₀ z_mp z_nmp
  have hz₀ : 1 < |z₀| := by norm_num [z₀]
  obtain ⟨hmp_norm, -, hmp_zero⟩ := sisoTransferFun_doubleIntegrator_mp_zero hz₀
  obtain ⟨hnmp_norm, -, hnmp_zero⟩ := sisoTransferFun_doubleIntegrator_nmp_zero hz₀
  have hprod : z_mp * z_nmp = 1 := by dsimp [z_mp, z_nmp, z₀]; norm_num
  exact ⟨hmp_norm, hnmp_norm, hprod, hmp_zero, hnmp_zero⟩

/-- On the unit circle `‖z‖ = 1` away from `z = 1`, the minimum-phase and nonminimum-phase double
integrator transfer functions have identical Bode magnitude response for every `z₀ ≠ 0`. -/
theorem norm_sisoTransferFun_doubleIntegrator_mp_eq_nmp {z : ℂ} (hnorm : ‖z‖ = 1) (hz : z ≠ 1)
    {z₀ : ℝ} (hz₀ : z₀ ≠ 0) :
    ‖Matrix.sisoTransferFun (doubleIntegratorA.map Complex.ofRealHom)
        (Complex.ofRealHom ∘ doubleIntegratorBVec) (Complex.ofRealHom ∘ cMPVec z₀) z‖ =
      ‖Matrix.sisoTransferFun (doubleIntegratorA.map Complex.ofRealHom)
        (Complex.ofRealHom ∘ doubleIntegratorBVec) (Complex.ofRealHom ∘ cNMPVec z₀) z‖ := by
  rw [sisoTransferFun_doubleIntegrator_mp hz hz₀, sisoTransferFun_doubleIntegrator_nmp hz hz₀,
    norm_div, norm_div]
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
      Complex.ofReal_one]
  have hstar_z₀ : star (z₀ : ℂ) = (z₀ : ℂ) := by
    rw [Complex.star_def]; exact Complex.conj_ofReal z₀
  have hnum : (z₀ : ℂ) * z - 1 / (z₀ : ℂ) = -z * star (z / (z₀ : ℂ) - (z₀ : ℂ)) := by
    rw [star_sub, star_div₀, hstar_z₀]
    calc (z₀ : ℂ) * z - 1 / (z₀ : ℂ)
        = (z₀ : ℂ) * z - (z * star z) / (z₀ : ℂ) := by rw [hzz]
      _ = -z * (star z / (z₀ : ℂ) - (z₀ : ℂ)) := by ring
  rw [hnum, norm_mul, norm_neg, hnorm, one_mul, norm_star]

/-- Full minimum-phase output-feedback plant model `(A, B, G, C_mp, D)` with `G = (1 / 100) • 1`
and `D = (1 / 10) • 1`. -/
noncomputable def mpOutputModel (z₀ : ℝ) :
    OutputFeedbackModel (Fin 2) (Fin 1) (Fin 2) (Fin 1) (Fin 1) where
  A := doubleIntegratorA
  B := doubleIntegratorB
  G := (1 / 100 : ℝ) • 1
  C := Matrix.of ![![-1 / z₀ + z₀, z₀]]
  D := (1 / 10 : ℝ) • 1

/-- Definitional unfolding of `mpOutputModel`. -/
theorem mpOutputModel_def (z₀ : ℝ) :
    mpOutputModel z₀ =
      { A := doubleIntegratorA, B := doubleIntegratorB, G := (1 / 100 : ℝ) • 1,
        C := Matrix.of ![![-1 / z₀ + z₀, z₀]], D := (1 / 10 : ℝ) • 1 } := rfl

/-- Full nonminimum-phase output-feedback plant model `(A, B, G, C_nmp, D)` with
`G = (1 / 100) • 1` and `D = (1 / 10) • 1`. -/
noncomputable def nmpOutputModel (z₀ : ℝ) :
    OutputFeedbackModel (Fin 2) (Fin 1) (Fin 2) (Fin 1) (Fin 1) where
  A := doubleIntegratorA
  B := doubleIntegratorB
  G := (1 / 100 : ℝ) • 1
  C := Matrix.of ![![-z₀ + 1 / z₀, 1 / z₀]]
  D := (1 / 10 : ℝ) • 1

/-- Definitional unfolding of `nmpOutputModel`. -/
theorem nmpOutputModel_def (z₀ : ℝ) :
    nmpOutputModel z₀ =
      { A := doubleIntegratorA, B := doubleIntegratorB, G := (1 / 100 : ℝ) • 1,
        C := Matrix.of ![![-z₀ + 1 / z₀, 1 / z₀]], D := (1 / 10 : ℝ) • 1 } := rfl

private lemma isRegularOutputFeedbackModel_of_scaled_one (C : Matrix (Fin 1) (Fin 2) ℝ) :
    IsRegularOutputFeedbackModel
      ({ A := doubleIntegratorA, B := doubleIntegratorB,
         G := (1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), C := C,
         D := (1 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) } :
        OutputFeedbackModel (Fin 2) (Fin 1) (Fin 2) (Fin 1) (Fin 1)) := by
  refine ⟨?_, ?_⟩
  · have hAA : (doubleIntegratorA * doubleIntegratorAᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_self_mul_conjTranspose doubleIntegratorA
    have hGG : (((1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        ((1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ).PosDef := by
      rw [transpose_smul, transpose_one, smul_mul_smul, Matrix.mul_one]
      exact PosDef.one.smul (by norm_num)
    rw [add_comm]
    exact hGG.add_posSemidef hAA
  · dsimp only
    rw [transpose_smul, transpose_one, smul_mul_smul, Matrix.mul_one]
    exact PosDef.one.smul (by norm_num)

/-- Regularity (`IsRegularOutputFeedbackModel`) of `mpOutputModel z₀` for every `z₀ : ℝ`. -/
theorem isRegularOutputFeedbackModel_mpOutputModel (z₀ : ℝ) :
    IsRegularOutputFeedbackModel (mpOutputModel z₀) :=
  isRegularOutputFeedbackModel_of_scaled_one _

/-- Regularity (`IsRegularOutputFeedbackModel`) of `nmpOutputModel z₀` for every `z₀ : ℝ`. -/
theorem isRegularOutputFeedbackModel_nmpOutputModel (z₀ : ℝ) :
    IsRegularOutputFeedbackModel (nmpOutputModel z₀) :=
  isRegularOutputFeedbackModel_of_scaled_one _

end DoubleIntegratorTransfer

/-! ## Source-Errata Counterexamples on Genuine Carriers -/

section SourceErrataCounterexamples

/-- Source-errata witness for the transposed row-rank and column-rank conditions:
(a) for nonempty finite index types `ιX` and `ιW`, `[A  G] : Matrix ιX (ιX ⊕ ιW) ℝ` can never have
full column rank (`Function.Injective`) and `[Aᵀ  S]ᵀ : Matrix (ιX ⊕ ιX) ιX ℝ` can never have full
row rank (`Function.Surjective`);
(b) `D = [[1], [0]] : Matrix (Fin 2) (Fin 1) ℝ` has full column rank while `D * Dᵀ` is singular. -/
theorem errata_assumption1_rank_swap {ιX ιW : Type*} [Fintype ιX] [Fintype ιW]
    [Nonempty ιX] [Nonempty ιW] :
    (¬ ∃ (A : Matrix ιX ιX ℝ) (G : Matrix ιX ιW ℝ),
        Function.Injective (Matrix.fromCols A G).mulVecLin) ∧
      (¬ ∃ (A S : Matrix ιX ιX ℝ),
        Function.Surjective (Matrix.fromCols Aᵀ S)ᵀ.mulVecLin) ∧
      (let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
       Function.Injective D.mulVecLin ∧ (D * Dᵀ).det = 0 ∧ ¬ IsUnit (D * Dᵀ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, G, hinj⟩
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_sum] at hle
    have hw : 0 < Fintype.card ιW := Fintype.card_pos
    omega
  · rintro ⟨A, S, hsurj⟩
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_sum] at hle
    have hx : 0 < Fintype.card ιX := Fintype.card_pos
    omega
  · dsimp only
    let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
    have hinj : Function.Injective D.mulVecLin := by
      intro u v huv; ext i; fin_cases i
      simpa [D, mulVec, dotProduct] using congrFun huv 0
    have hdet : (D * Dᵀ).det = 0 := by rw [Matrix.det_fin_two]; simp [D, Matrix.mul_apply]
    have hnu : ¬ IsUnit (D * Dᵀ) := by
      rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero
    exact ⟨hinj, hdet, hnu⟩

/-- Concrete scalar output-feedback problem at the semidefinite boundary `S₀ = Q = 1` with `R = 1`,
`γ = 2`, and singleton plant `⟨0, 1, 1, 1, 1⟩`. -/
def errataBoundaryProblem :
    OutputFeedbackProblem (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  Q := 1
  R := 1
  hQ := PosDef.one
  hR := PosDef.one
  γ := 2
  hγ := by norm_num
  M := {⟨0, 1, 1, 1, 1⟩}
  nonempty_M := Set.singleton_nonempty _
  S₀ := fun _ ↦ 1
  hS₀ := fun _ ↦ PosDef.one.posSemidef

/-- Definitional unfolding of `errataBoundaryProblem`. -/
theorem errataBoundaryProblem_def :
    errataBoundaryProblem =
      { Q := 1, R := 1, hQ := PosDef.one, hR := PosDef.one, γ := 2, hγ := by norm_num,
        M := {⟨0, 1, 1, 1, 1⟩}, nonempty_M := Set.singleton_nonempty _,
        S₀ := fun _ ↦ 1, hS₀ := fun _ ↦ PosDef.one.posSemidef } := rfl

/-- Source-errata witness at the semidefinite boundary `S₀ = Q`: the plant `⟨0, 1, 1, 1, 1⟩` is
regular, `S₀ - Q = 0` is not positive definite, every forward Riccati matrix `X_t` is positive
definite, and yet `outputFeedbackValue errataBoundaryProblem (fun _ _ ↦ 0) = 0` is finite. -/
theorem errata_lemma1_semidefinite_boundary :
    let M₀ : OutputFeedbackModel (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) := ⟨0, 1, 1, 1, 1⟩
    IsRegularOutputFeedbackModel M₀ ∧
      ¬ (riccatiSeq M₀ 1 2 1 0 - 1).PosDef ∧
      (∀ t, (riccatiX M₀ 1 2 (riccatiSeq M₀ 1 2 1 t)).PosDef) ∧
      outputFeedbackValue errataBoundaryProblem (fun _ _ ↦ 0) = 0 := by
  intro M₀
  have hreg : IsRegularOutputFeedbackModel M₀ := by
    refine ⟨?_, ?_⟩
    · simp only [M₀, transpose_zero, Matrix.mul_zero, zero_add, transpose_one, Matrix.mul_one]
      exact PosDef.one
    · simp only [M₀, transpose_one, Matrix.mul_one]
      exact PosDef.one
  have hnot_posDef : ¬ (riccatiSeq M₀ 1 2 1 0 - 1).PosDef := by
    rw [riccatiSeq_zero, sub_self]
    intro h0
    have hv : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hpos := vecQuadForm_pos_of_posDef h0 hv
    simp at hpos
  have hinv_one : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := inv_one
  have hinv_quarter : (((4 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)))⁻¹ =
      (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    inv_eq_right_inv (by rw [smul_mul_smul, Matrix.mul_one]; norm_num)
  have hriccati_succ : ∀ t,
      riccatiSeq M₀ 1 2 1 (t + 1) = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun t ↦ by
    rw [riccatiSeq_succ, riccatiNextS_def]
    have h2 : ((2 : ℝ) ^ 2)⁻¹ = (4 : ℝ)⁻¹ := by norm_num
    simp only [M₀, Matrix.zero_mul, transpose_zero, zero_add, transpose_one, Matrix.mul_one, h2]
    exact hinv_quarter
  have hX_posDef : ∀ t, (riccatiX M₀ 1 2 (riccatiSeq M₀ 1 2 1 t)).PosDef := by
    intro t
    cases t with
    | zero =>
      rw [riccatiSeq_zero, riccatiX_def]
      simp only [M₀, transpose_one, Matrix.mul_one, hinv_one, add_sub_cancel_left]
      exact PosDef.one.smul (by norm_num)
    | succ t =>
      rw [hriccati_succ t, riccatiX_def]
      simp only [M₀, transpose_one, Matrix.mul_one, hinv_one]
      have heq : (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (2 : ℝ) ^ 2 • 1 - 1 =
          (7 : ℝ) • 1 := by
        ext i j; fin_cases i; fin_cases j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          ↓reduceIte, smul_eq_mul]
        norm_num
      rw [heq]
      exact PosDef.one.smul (by norm_num)
  have hval : outputFeedbackValue errataBoundaryProblem (fun _ _ ↦ 0) = 0 := by
    refine le_antisymm ?_ ?_
    · let μ₀ : OutputFeedbackPolicy (Fin 1) (Fin 1) := fun _ _ _ ↦ 0
      refine (iInf_le _ μ₀).trans ?_
      rw [outputFeedbackWorstCost_def]
      refine iSup_le fun m ↦ iSup_le fun N ↦ iSup_le fun x₀ ↦ iSup_le fun w ↦ iSup_le fun v ↦ ?_
      have hm : m.1 = M₀ := m.2
      have hu_zero : ∀ t, outputFeedbackControl m.1 μ₀ x₀ w v t = 0 := fun t ↦ by
        rw [outputFeedbackControl_eq]
      have hbound : ∀ k,
          outputFeedbackCost errataBoundaryProblem (fun _ _ ↦ 0) μ₀ m k x₀ w v ≤
            -(outputFeedbackState m.1 μ₀ x₀ w v k 0) ^ 2 := by
        intro k
        induction k with
        | zero =>
          rw [outputFeedbackCost_def]
          simp [errataBoundaryProblem, vecQuadForm_def, dotProduct, sq]
        | succ k ih =>
          have hcost_succ :
              outputFeedbackCost errataBoundaryProblem (fun _ _ ↦ 0) μ₀ m (k + 1) x₀ w v =
                outputFeedbackCost errataBoundaryProblem (fun _ _ ↦ 0) μ₀ m k x₀ w v +
                  (vecQuadForm 1 (outputFeedbackState m.1 μ₀ x₀ w v k) +
                    vecQuadForm 1 (outputFeedbackControl m.1 μ₀ x₀ w v k) -
                    (2 : ℝ) ^ 2 * (w k ⬝ᵥ w k + v k ⬝ᵥ v k)) := by
            rw [outputFeedbackCost_def, outputFeedbackCost_def, Finset.sum_range_succ]
            dsimp only [errataBoundaryProblem]
            ring
          have hx_succ : outputFeedbackState m.1 μ₀ x₀ w v (k + 1) 0 = w k 0 := by
            rw [outputFeedbackState_succ, hu_zero k, hm]; simp [M₀]
          have hstage :
              vecQuadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) (outputFeedbackState m.1 μ₀ x₀ w v k) +
                vecQuadForm (1 : Matrix (Fin 1) (Fin 1) ℝ)
                  (outputFeedbackControl m.1 μ₀ x₀ w v k) -
                (2 : ℝ) ^ 2 * (w k ⬝ᵥ w k + v k ⬝ᵥ v k) =
                (outputFeedbackState m.1 μ₀ x₀ w v k 0) ^ 2 -
                  4 * ((w k 0) ^ 2 + (v k 0) ^ 2) := by
            rw [hu_zero k]
            simp only [vecQuadForm_def, one_mulVec, dotProduct, Fin.sum_univ_one, Pi.zero_apply,
              mul_zero]
            ring
          rw [hcost_succ, hstage, hx_succ]
          nlinarith [sq_nonneg (w k 0), sq_nonneg (v k 0)]
      exact EReal.coe_le_coe_iff.mpr ((hbound N).trans (by nlinarith))
    · rw [outputFeedbackValue_def]
      refine le_iInf fun μ ↦ ?_
      let m₀ : errataBoundaryProblem.M := ⟨M₀, rfl⟩
      have hsub : (0 : Fin 1 → ℝ) - (fun _ ↦ 0) = 0 := sub_zero 0
      have h0 : outputFeedbackCost errataBoundaryProblem (fun _ _ ↦ 0) μ m₀ 0 0 0 0 = 0 := by
        simp [outputFeedbackCost_def, hsub]
      calc (0 : EReal)
          = (outputFeedbackCost errataBoundaryProblem (fun _ _ ↦ 0) μ m₀ 0 0 0 0 : EReal) := by
            rw [h0]; rfl
        _ ≤ outputFeedbackWorstCost errataBoundaryProblem (fun _ _ ↦ 0) μ :=
            le_iSup_of_le m₀ (le_iSup_of_le 0 (le_iSup_of_le 0 (le_iSup_of_le 0
              (le_iSup (fun v ↦
                (outputFeedbackCost errataBoundaryProblem (fun _ _ ↦ 0) μ m₀ 0 0 0 v : EReal)) 0))))
  exact ⟨hreg, hnot_posDef, hX_posDef, hval⟩

/-- Diagonal stage-cost Hessian `diag(1, 1, -1)` on `((Fin 1 ⊕ Fin 1) ⊕ Fin 1)`. -/
def errataPeriodicHessian :
    Matrix ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) ℝ :=
  fromBlocks (fromBlocks 1 0 0 1) 0 0 (-1)

/-- Definitional unfolding of `errataPeriodicHessian`. -/
theorem errataPeriodicHessian_def :
    errataPeriodicHessian = fromBlocks (fromBlocks 1 0 0 1) 0 0 (-1) := rfl

/-- Admissibility (`IsAdmissibleHessian`) of `errataPeriodicHessian`. -/
theorem isAdmissibleHessian_errataPeriodicHessian :
    IsAdmissibleHessian errataPeriodicHessian := by
  have hschur : schurComplementDD errataPeriodicHessian =
      fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1 := by
    simp [errataPeriodicHessian, schurComplementDD_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [errataPeriodicHessian, fromBlocks_one]
    exact IsSymm.fromBlocks isSymm_one (by simp) isSymm_one.neg
  · simp only [errataPeriodicHessian, toBlocks_fromBlocks₂₂, neg_neg]
    exact PosDef.one
  · rw [hschur, fromBlocks_one]
    exact PosDef.one.posSemidef
  · rw [hschur]
    exact PosDef.one

/-- Uncontrollable unstable scalar `PrincipalProblem` (`Â = 2 I`, `B̂ = 0`, `Ĝ = 0`) with singleton
admissible Hessian `{errataPeriodicHessian}`. -/
def errataPeriodicProblem : PrincipalProblem (Fin 1) (Fin 1) (Fin 1) where
  Ahat := (2 : ℝ) • 1
  Bhat := 0
  Ghat := 0
  M := {errataPeriodicHessian}
  nonempty_M := Set.singleton_nonempty _
  compact_M := isCompact_singleton
  admissible_M := by rintro _ rfl; exact isAdmissibleHessian_errataPeriodicHessian

/-- Definitional unfolding of `errataPeriodicProblem`. -/
theorem errataPeriodicProblem_def :
    errataPeriodicProblem =
      { Ahat := (2 : ℝ) • 1, Bhat := 0, Ghat := 0, M := {errataPeriodicHessian},
        nonempty_M := Set.singleton_nonempty _, compact_M := isCompact_singleton,
        admissible_M := by rintro _ rfl; exact isAdmissibleHessian_errataPeriodicHessian } := rfl

/-- Source-errata witness for the stationary `1`-periodic Bellman inequality without
`valueInit P ≤ Vbar`: for `Vbar ≡ -1` and `η ≡ 0`, the inequality
`bellmanLawOp errataPeriodicProblem η Vbar ≤ Vbar` holds, yet value iteration diverges
(`valueLimit = ⊤` at `z₀ = 1`) and `Vbar 0 0 = -1 < 0 ≤ principalWorstCost`. -/
theorem errata_corollary_periodic1_missing_lower_bound :
    let P := errataPeriodicProblem
    let Vbar : ValueFun P := fun _ _ ↦ ((-1 : ℝ) : EReal)
    let η : FeedbackLaw P := fun _ _ ↦ 0
    bellmanLawOp P η Vbar ≤ Vbar ∧
      valueLimit P (fun _ ↦ 1) 0 = ⊤ ∧
      Vbar (fun _ ↦ 0) 0 <
        principalWorstCost P (feedbackCausalPolicy P (fun _ ↦ η)) (fun _ ↦ 0) := by
  intro P Vbar η
  have hbellman : bellmanLawOp P η Vbar ≤ Vbar := fun _ _ ↦ iSup_le fun _ ↦ le_rfl
  have hstate : ∀ (μ : CausalPolicy (Fin 1) (Fin 1) (Fin 1)) (t : ℕ),
      principalState P μ (fun _ ↦ 1) 0 t = fun _ ↦ (2 : ℝ) ^ t := by
    intro μ t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [principalState_succ, ih]; ext i
      simp [P, errataPeriodicProblem, smul_mulVec, pow_succ']
  have hquad_ge : ∀ (z u : Fin 1 → ℝ),
      (z 0) ^ 2 ≤ quadForm₃ errataPeriodicHessian z u 0 := by
    intro z u
    simp only [quadForm₃_def, errataPeriodicHessian, vecQuadForm_def, fromBlocks_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, one_mulVec, neg_mulVec, add_zero,
      zero_add, neg_zero]
    have hsum : ∀ (a b : Fin 1 ⊕ Fin 1 → ℝ) (c d : Fin 1 → ℝ),
        Sum.elim a c ⬝ᵥ Sum.elim b d = a ⬝ᵥ b + c ⬝ᵥ d := fun a b c d ↦ by
      simp [dotProduct, Fintype.sum_sum_type]
    have hsum' : ∀ (a b c d : Fin 1 → ℝ),
        Sum.elim a c ⬝ᵥ Sum.elim b d = a ⬝ᵥ b + c ⬝ᵥ d := fun a b c d ↦ by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hsum, dotProduct_zero, add_zero, hsum']
    simp only [dotProduct, Fin.sum_univ_one]
    nlinarith [sq_nonneg (u 0)]
  have hiter_ge : ∀ N : ℕ, (N : EReal) ≤ valueIter P N (fun _ ↦ 1) 0 := by
    intro N
    rw [← iInf_iSup_principalCost_eq_valueIter P N (fun _ ↦ 1)]
    refine le_iInf fun μ ↦ ?_
    let H₀ : P.M := ⟨errataPeriodicHessian, rfl⟩
    have hcost_ge : (N : ℝ) ≤ principalCost P μ (fun _ ↦ 1) H₀.1 0 N := by
      rw [principalCost_def]
      have hterm : ∀ t ∈ Finset.range N, (1 : ℝ) ≤
          quadForm₃ errataPeriodicHessian (principalState P μ (fun _ ↦ 1) 0 t)
            (principalControl P μ (fun _ ↦ 1) 0 t) 0 := fun t _ ↦ by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
        have hpow : (1 : ℝ) ≤ ((2 : ℝ) ^ t) ^ 2 := by nlinarith
        exact hpow.trans (by
          simpa [hstate μ t] using
            hquad_ge (principalState P μ (fun _ ↦ 1) 0 t) (principalControl P μ (fun _ ↦ 1) 0 t))
      calc (N : ℝ) = ∑ _ ∈ Finset.range N, (1 : ℝ) := by simp
        _ ≤ ∑ t ∈ Finset.range N,
              quadForm₃ errataPeriodicHessian (principalState P μ (fun _ ↦ 1) 0 t)
                (principalControl P μ (fun _ ↦ 1) 0 t) 0 := Finset.sum_le_sum hterm
    have hcast : (N : EReal) = ((N : ℝ) : EReal) := by norm_cast
    rw [hcast]
    exact (EReal.coe_le_coe_iff.mpr hcost_ge).trans
      (le_iSup_of_le H₀ (le_iSup (fun d ↦ (principalCost P μ (fun _ ↦ 1) H₀.1 d N : EReal)) 0))
  have hlimit_top : valueLimit P (fun _ ↦ 1) 0 = ⊤ := by
    cases hlim : valueLimit P (fun _ ↦ 1) 0 with
    | bot =>
      have h0 : ((0 : ℕ) : EReal) ≤ valueLimit P (fun _ ↦ 1) 0 :=
        (hiter_ge 0).trans (le_iSup (fun k ↦ valueIter P k (fun _ ↦ 1) 0) 0)
      rw [Nat.cast_zero, hlim] at h0
      exact absurd h0 (by simp)
    | coe x =>
      obtain ⟨N, hN⟩ := exists_nat_gt x
      have hle : (N : EReal) ≤ (x : EReal) := by
        rw [← hlim]
        exact (hiter_ge N).trans (le_iSup (fun k ↦ valueIter P k (fun _ ↦ 1) 0) N)
      have hcast : ((N : ℝ) : EReal) ≤ (x : EReal) := by exact_mod_cast hle
      exact absurd (EReal.coe_le_coe_iff.mp hcast) (not_le.mpr hN)
    | top => rfl
  have hworst : Vbar (fun _ ↦ 0) 0 <
      principalWorstCost P (feedbackCausalPolicy P (fun _ ↦ η)) (fun _ ↦ 0) := by
    let H₀ : P.M := ⟨errataPeriodicHessian, rfl⟩
    let μ := feedbackCausalPolicy P (fun _ ↦ η)
    have hc0 : principalCost P μ (fun _ ↦ 0) H₀.1 0 0 = 0 := principalCost_zero _ _ _ _ _
    have h0 : (0 : EReal) ≤ principalWorstCost P μ (fun _ ↦ 0) := by
      calc (0 : EReal) = (principalCost P μ (fun _ ↦ 0) H₀.1 0 0 : EReal) := by rw [hc0]; rfl
        _ ≤ principalWorstCost P μ (fun _ ↦ 0) :=
            le_iSup_of_le H₀ (le_iSup_of_le 0
              (le_iSup (fun k ↦ (principalCost P μ (fun _ ↦ 0) H₀.1 0 k : EReal)) 0))
    have hlt : Vbar (fun _ ↦ 0) 0 < (0 : EReal) := EReal.coe_lt_coe_iff.mpr (by norm_num)
    exact hlt.trans_le h0
  exact ⟨hbellman, hlimit_top, hworst⟩

/-- Literal open-loop matrix `[[1, s], [0, 1]]` printed in the appendix `2 × 2` closed-loop
stability statement. -/
def literalAppendixA (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, s], ![0, 1]]

/-- Definitional unfolding of `literalAppendixA`. -/
theorem literalAppendixA_def (s : ℝ) :
    literalAppendixA s = Matrix.of ![![1, s], ![0, 1]] := rfl

/-- Source-errata witness for the appendix `2 × 2` closed-loop stability statement: for `s = 1`
and `K = [[1 / 2, 0]]`, the inequalities `0 < s K₁₁`, `s K₁₁ - 1 < K₁₂ < 1 + s K₁₁ / 2` hold and
`delayedIntegratorA 1 - delayedIntegratorB * K` is Schur stable, whereas neither
`literalAppendixA 1 + delayedIntegratorB * K` nor `literalAppendixA 1 - delayedIntegratorB * K`
is Schur stable. -/
theorem errata_appendix_lemma2_literal_matrix :
    let s : ℝ := 1
    let K : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 0]]
    (0 < s * K 0 0 ∧ s * K 0 0 - 1 < K 0 1 ∧ K 0 1 < 1 + s * K 0 0 / 2) ∧
      (delayedIntegratorA 1 - delayedIntegratorB * K).IsSchurStable ∧
      ¬ (literalAppendixA 1 + delayedIntegratorB * K).IsSchurStable ∧
      ¬ (literalAppendixA 1 - delayedIntegratorB * K).IsSchurStable := by
  intro s K
  have hk0 : K 0 0 = 1 / 2 := rfl
  have hk1 : K 0 1 = 0 := rfl
  have hineq : 0 < s * K 0 0 ∧ s * K 0 0 - 1 < K 0 1 ∧ K 0 1 < 1 + s * K 0 0 / 2 := by
    rw [hk0, hk1]; dsimp [s]; exact ⟨by norm_num, by norm_num, by norm_num⟩
  have hdelayed : (delayedIntegratorA 1 - delayedIntegratorB * K).IsSchurStable :=
    (isSchurStable_delayedIntegrator_sub_iff (Or.inl rfl) K).mpr hineq
  have hb : delayedIntegratorB = inputDelayedIntegratorB 1 := rfl
  obtain ⟨hb00, hb01, hb10, hb11⟩ := col_mul_fin2_entries 1 K
  have hnot_add : ¬ (literalAppendixA 1 + delayedIntegratorB * K).IsSchurStable := by
    set M := literalAppendixA 1 + delayedIntegratorB * K
    have h00 : M 0 0 = 1 := by simp [M, literalAppendixA, hb, hb00]
    have h01 : M 0 1 = 1 := by simp [M, literalAppendixA, hb, hb01]
    have h10 : M 1 0 = 1 / 2 := by simp [M, literalAppendixA, hb, hb10, hk0]
    have h11 : M 1 1 = 1 := by simp [M, literalAppendixA, hb, hb11, hk1]
    rw [isSchurStable_fin2_iff, Matrix.trace_fin_two, Matrix.det_fin_two, h00, h01, h10, h11]
    rintro ⟨h1, -, -⟩; norm_num at h1
  have hnot_sub : ¬ (literalAppendixA 1 - delayedIntegratorB * K).IsSchurStable := by
    set M := literalAppendixA 1 - delayedIntegratorB * K
    have h00 : M 0 0 = 1 := by simp [M, literalAppendixA, hb, hb00]
    have h01 : M 0 1 = 1 := by simp [M, literalAppendixA, hb, hb01]
    have h10 : M 1 0 = -(1 / 2 : ℝ) := by simp [M, literalAppendixA, hb, hb10, hk0]
    have h11 : M 1 1 = 1 := by simp [M, literalAppendixA, hb, hb11, hk1]
    rw [isSchurStable_fin2_iff, Matrix.trace_fin_two, Matrix.det_fin_two, h00, h01, h10, h11]
    rintro ⟨-, -, h3⟩; norm_num at h3
  exact ⟨hineq, hdelayed, hnot_add, hnot_sub⟩

end SourceErrataCounterexamples

end Papers.arxiv_2409_04115
