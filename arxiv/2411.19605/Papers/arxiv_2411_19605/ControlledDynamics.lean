module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Kumar Sar, Md Sayeed Anwar, Martin
   Moriamé, Dibakar Ghosh, Timoteo Carletti, "A strategy to control synchronized dynamics in
   swarmalator systems", arXiv:2411.19605 (v1), https://arxiv.org/abs/2411.19605v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19605.ControlOrderParameters

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tunable, Minimally Invasive, and Truncated Controlled Swarmalator Dynamics

This module formalizes the mathematical definitions, exact specializations, parameter-regime
inequalities, and control-law comparisons in Section 5 of Sar, Anwar,
Moriamé, Ghosh, and Carletti (`arXiv:2411.19605v1`).

## Main declarations

- `Papers.arxiv_2411_19605.tunablePhaseVel`: controlled phase velocity field
  $\dot{\theta}_i = \omega_i + \frac{K}{N}\sum_{j=1}^N \sin(\theta_j - \theta_i)
  \cos(x_j - x_i) + \gamma\,\theta_i^C$ (`CarlettiEtAl.tex:206`).
- `Papers.arxiv_2411_19605.tunablePhaseVel_gamma_zero`,
  `Papers.arxiv_2411_19605.tunablePhaseVel_coupling_zero`: exact recovery of uncontrolled
  dynamics at $\gamma = 0$ and at $K = 0$ (even for $\gamma \neq 0$, explaining §5.2 at $K = 0$).
- `Papers.arxiv_2411_19605.PhaseWaveThreshold`,
  `Papers.arxiv_2411_19605.SyncStabilityCondition`,
  `Papers.arxiv_2411_19605.AsyncRegimeCondition`: coupling parameter-regime inequalities
  from §2 and §5.1, verified on the paper's benchmark points $(J, K) = (9, 5)$ and $(9, -6)$.
- `Papers.arxiv_2411_19605.restrictedLocalMeanFieldPlus`,
  `Papers.arxiv_2411_19605.restrictedLocalMeanFieldMinus`,
  `Papers.arxiv_2411_19605.restrictedControlFeedbackTerm`,
  `Papers.arxiv_2411_19605.restrictedPhaseControlTerm`,
  `Papers.arxiv_2411_19605.minimallyInvasivePhaseVel`: minimally invasive $M$-of-$N$ control
  (`CarlettiEtAl.tex:253-260`), with exact recovery of full control at $M = N$.
- `Papers.arxiv_2411_19605.truncatedControlTerm`,
  `Papers.arxiv_2411_19605.truncatedControlTermLiteral`: comparison between omitting
  $\mathcal{P}_i$ inside `\eqref{ctrl_term_op}` (giving $\theta_i^C - \frac{K^2}{16}\mathcal{P}_i$)
  and the literal printed formula $\theta_i^C - \mathcal{P}_i$ (`CarlettiEtAl.tex:269`), with a
  compiling $N = 2$, $K = 0$ counterexample `truncatedControlTermLiteral_ne_counterexample`.
- `Papers.arxiv_2411_19605.nondegenerate_controlled_joint_witness`: joint non-vacuity witness
  verifying non-resonance, Kuramoto torus membership, sync-regime inequality, Hamiltonian
  invariance, and controlled phase dynamics simultaneously on a concrete non-degenerate $N = 3$
  configuration.

## Source correspondence

- Tunable control strength $\gamma\theta_i^C$ (`CarlettiEtAl.tex:206`) → `tunablePhaseVel`,
  `tunablePhaseVel_gamma_zero`, `tunablePhaseVel_coupling_zero`
- Coupling-regime inequalities (`CarlettiEtAl.tex:117,209,236,245`) → `PhaseWaveThreshold`,
  `SyncStabilityCondition`, `AsyncRegimeCondition`, `benchmark_sync_nine_five`,
  `benchmark_async_nine_neg_six`
- Minimally invasive $M$-of-$N$ local order parameters (`CarlettiEtAl.tex:255-260`) →
  `restrictedLocalMeanFieldPlus`, `restrictedLocalMeanFieldMinus`, `restrictedPhaseControlTerm`,
  `minimallyInvasivePhaseVel`, `restrictedPhaseControlTerm_eq_full_of_eq`
- Truncated control term (`CarlettiEtAl.tex:269`) → `truncatedControlTerm`,
  `truncatedControlTermLiteral`, `truncatedControlTerm_eq_sub`,
  `truncatedControlTermLiteral_ne_counterexample`

## Formalization Notes

In Section 5.4 (`CarlettiEtAl.tex:269`), neglecting $\mathcal{P}_i$ inside `\eqref{ctrl_term_op}`
yields $\theta_i^{\mathrm{tr}} = \theta_i^C - \frac{K^2}{16}\mathcal{P}_i$, whereas the text
prints $\theta_i^{\mathrm{tr}} = \theta_i^C - \mathcal{P}_i$ (omitting the prefactor
$\frac{K^2}{16}$). At $K = 0$ on $N = 2$, $x = (0, 0)$, $\theta = (0, \pi/2)$, $\omega = (1, 2)$,
`truncatedControlTermLiteral` equals $1$ whereas `truncatedControlTerm` equals $0$
(`truncatedControlTermLiteral_ne_counterexample`).
-/

public section

namespace Papers.arxiv_2411_19605

open scoped BigOperators

section TunableControl

variable (N : ℕ)

/-- Controlled phase velocity field with tunable positive gain $\gamma$:
$$\dot{\theta}_i = \omega_i + \frac{K}{N}\sum_{j=1}^N \sin(\theta_j - \theta_i)\cos(x_j - x_i)
  + \gamma\,\theta_i^C$$
(`CarlettiEtAl.tex:206`). -/
noncomputable def tunablePhaseVel (ω : ConfigSpace N) (K γ : ℝ) (x θ : ConfigSpace N)
    (i : Fin N) : ℝ :=
  phaseVel N ω K x θ i + γ * phaseControlTerm N ω K x θ i

theorem tunablePhaseVel_def (ω : ConfigSpace N) (K γ : ℝ) (x θ : ConfigSpace N) (i : Fin N) :
    tunablePhaseVel N ω K γ x θ i =
      phaseVel N ω K x θ i + γ * phaseControlTerm N ω K x θ i := by
  dsimp [tunablePhaseVel]

/-- At $\gamma = 1$, `tunablePhaseVel` coincides with `controlledPhaseVelPrinted`. -/
theorem tunablePhaseVel_gamma_one (ω : ConfigSpace N) (K : ℝ) (x θ : ConfigSpace N)
    (i : Fin N) :
    tunablePhaseVel N ω K 1 x θ i = controlledPhaseVelPrinted N ω K x θ i := by
  rw [tunablePhaseVel_def, controlledPhaseVelPrinted_def, one_mul]

/-- When $\gamma = 0$, the tunable controlled system coincides identically with the uncontrolled
phase velocity (`CarlettiEtAl.tex:206,209`). -/
theorem tunablePhaseVel_gamma_zero (ω : ConfigSpace N) (K : ℝ) (x θ : ConfigSpace N)
    (i : Fin N) :
    tunablePhaseVel N ω K 0 x θ i = phaseVel N ω K x θ i := by
  rw [tunablePhaseVel_def, zero_mul, add_zero]

/-- When $K = 0$, the control term vanishes identically and `tunablePhaseVel` reduces to
$\omega_i$ regardless of $\gamma$ (`CarlettiEtAl.tex:245`, explaining why $K = 0$ recovers the
uncontrolled dynamics even with $\gamma = 1$). -/
theorem tunablePhaseVel_coupling_zero (ω : ConfigSpace N) (γ : ℝ) (x θ : ConfigSpace N)
    (i : Fin N) :
    tunablePhaseVel N ω 0 γ x θ i = phaseVel N ω 0 x θ i := by
  rw [tunablePhaseVel_def, phaseControlTerm_def]
  simp

/-- Order-parameter expression for `tunablePhaseVel` via `\eqref{sw_phase_eq2}` and
`\eqref{ctrl_term_op}`. -/
theorem tunablePhaseVel_eq_orderParam (ω : ConfigSpace N) (K γ : ℝ) (x θ : ConfigSpace N)
    (i : Fin N) :
    tunablePhaseVel N ω K γ x θ i =
      ω i +
        (K / 2) *
          (globalOrderParamPlus N x θ *
              Real.sin (globalOrderPhasePlus N x θ - (x i + θ i)) -
            globalOrderParamMinus N x θ *
              Real.sin (globalOrderPhaseMinus N x θ - (x i - θ i))) +
        γ * phaseControlTermOrderParam N ω K x θ i := by
  rw [tunablePhaseVel_def, phaseVel_eq_orderParam, phaseControlTerm_eq_orderParam]

end TunableControl

section CouplingRegimes

/-- Phase-wave critical coupling boundary $J + K = 4(\Delta_u + \Delta_\omega)$
(`CarlettiEtAl.tex:117`). -/
def PhaseWaveThreshold (Δu Δω J K : ℝ) : Prop :=
  J + K = 4 * (Δu + Δω)

/-- Synchronization stability condition $\frac{\Delta_u}{J} + \frac{\Delta_\omega}{K} < \frac{1}{2}$
for positive couplings $J, K > 0$ (`CarlettiEtAl.tex:117,209`). -/
def SyncStabilityCondition (Δu Δω J K : ℝ) : Prop :=
  0 < J ∧ 0 < K ∧ Δu / J + Δω / K < 1 / 2

/-- Asynchronous parameter regime $J + K < 4(\Delta_u + \Delta_\omega)$
(`CarlettiEtAl.tex:117,236`). -/
def AsyncRegimeCondition (Δu Δω J K : ℝ) : Prop :=
  J + K < 4 * (Δu + Δω)

/-- Equivalence of `SyncStabilityCondition` at $\Delta_u = \Delta_\omega = 1$ with the paper's
printed condition $\frac{J + K}{JK} < \frac{1}{2}$ (`CarlettiEtAl.tex:209`). -/
theorem syncStabilityCondition_unit_iff {J K : ℝ} :
    SyncStabilityCondition 1 1 J K ↔ 0 < J ∧ 0 < K ∧ (J + K) / (J * K) < 1 / 2 := by
  dsimp [SyncStabilityCondition]
  constructor
  · rintro ⟨hJ, hK, h⟩
    refine ⟨hJ, hK, ?_⟩
    have hEq : (J + K) / (J * K) = 1 / J + 1 / K := by
      field_simp [hJ.ne', hK.ne']
      ring
    linarith
  · rintro ⟨hJ, hK, h⟩
    refine ⟨hJ, hK, ?_⟩
    have hEq : (J + K) / (J * K) = 1 / J + 1 / K := by
      field_simp [hJ.ne', hK.ne']
      ring
    linarith

/-- Verification that the paper's primary sync benchmark $(J, K) = (9, 5)$ with
$\Delta_u = \Delta_\omega = 1$ satisfies `SyncStabilityCondition`. -/
theorem benchmark_sync_nine_five :
    SyncStabilityCondition 1 1 9 5 := by
  rw [syncStabilityCondition_unit_iff]
  norm_num

/-- Verification that the paper's async benchmark $(J, K) = (9, -6)$ with
$\Delta_u = \Delta_\omega = 1$ satisfies `AsyncRegimeCondition`. -/
theorem benchmark_async_nine_neg_six :
    AsyncRegimeCondition 1 1 9 (-6) := by
  dsimp [AsyncRegimeCondition]
  norm_num

/-- Verification that for $(J, K) = (9, 5)$ with $\Delta_u = \Delta_\omega = 1$, changing $K$ from
$5$ to $-6$ moves the system past the critical phase-wave boundary into `AsyncRegimeCondition`. -/
theorem benchmark_sync_async_separation :
    SyncStabilityCondition 1 1 9 5 ∧
      ¬ AsyncRegimeCondition 1 1 9 5 ∧
      AsyncRegimeCondition 1 1 9 (-6) ∧
      PhaseWaveThreshold 1 1 9 (-1) := by
  refine ⟨benchmark_sync_nine_five, ?_, benchmark_async_nine_neg_six, ?_⟩
  · dsimp [AsyncRegimeCondition]
    norm_num
  · dsimp [PhaseWaveThreshold]
    norm_num

end CouplingRegimes

section MinimallyInvasive

variable (N : ℕ)

/-- Restricted positive local order parameter $\hat{W}^k_+$ computed over the first $M$
controlled swarmalators (`CarlettiEtAl.tex:255-259`):
$$\hat{W}^k_+ = \frac{1}{M}\sum_{j=1}^M
  \frac{e^{\mathrm{i}(x_j + \theta_j)}}{\omega_j - \omega_k}.$$ -/
noncomputable def restrictedLocalMeanFieldPlus (M : ℕ) (ω x θ : ConfigSpace N)
    (k : Fin N) : ℂ :=
  ((M : ℝ)⁻¹ : ℂ) * ∑ j : Fin N,
    if (j : ℕ) < M then
      Complex.exp (Complex.I * ((x j + θ j : ℝ) : ℂ)) / ((ω j - ω k : ℝ) : ℂ)
    else 0

theorem restrictedLocalMeanFieldPlus_def (M : ℕ) (ω x θ : ConfigSpace N) (k : Fin N) :
    restrictedLocalMeanFieldPlus N M ω x θ k =
      ((M : ℝ)⁻¹ : ℂ) * ∑ j : Fin N,
        if (j : ℕ) < M then
          Complex.exp (Complex.I * ((x j + θ j : ℝ) : ℂ)) / ((ω j - ω k : ℝ) : ℂ)
        else 0 := by
  dsimp [restrictedLocalMeanFieldPlus]

/-- Restricted negative local order parameter $\hat{W}^k_-$ computed over the first $M$
controlled swarmalators (`CarlettiEtAl.tex:255-259`):
$$\hat{W}^k_- = \frac{1}{M}\sum_{j=1}^M
  \frac{e^{\mathrm{i}(x_j - \theta_j)}}{\omega_j - \omega_k}.$$ -/
noncomputable def restrictedLocalMeanFieldMinus (M : ℕ) (ω x θ : ConfigSpace N)
    (k : Fin N) : ℂ :=
  ((M : ℝ)⁻¹ : ℂ) * ∑ j : Fin N,
    if (j : ℕ) < M then
      Complex.exp (Complex.I * ((x j - θ j : ℝ) : ℂ)) / ((ω j - ω k : ℝ) : ℂ)
    else 0

theorem restrictedLocalMeanFieldMinus_def (M : ℕ) (ω x θ : ConfigSpace N) (k : Fin N) :
    restrictedLocalMeanFieldMinus N M ω x θ k =
      ((M : ℝ)⁻¹ : ℂ) * ∑ j : Fin N,
        if (j : ℕ) < M then
          Complex.exp (Complex.I * ((x j - θ j : ℝ) : ℂ)) / ((ω j - ω k : ℝ) : ℂ)
        else 0 := by
  dsimp [restrictedLocalMeanFieldMinus]

/-- Magnitude $\hat{S}^k_+ = \lvert \hat{W}^k_+ \rvert$ for $M$-of-$N$ control. -/
noncomputable def restrictedLocalOrderParamPlus (M : ℕ) (ω x θ : ConfigSpace N)
    (k : Fin N) : ℝ :=
  ‖restrictedLocalMeanFieldPlus N M ω x θ k‖

theorem restrictedLocalOrderParamPlus_def (M : ℕ) (ω x θ : ConfigSpace N) (k : Fin N) :
    restrictedLocalOrderParamPlus N M ω x θ k = ‖restrictedLocalMeanFieldPlus N M ω x θ k‖ := by
  dsimp [restrictedLocalOrderParamPlus]

/-- Magnitude $\hat{S}^k_- = \lvert \hat{W}^k_- \rvert$ for $M$-of-$N$ control. -/
noncomputable def restrictedLocalOrderParamMinus (M : ℕ) (ω x θ : ConfigSpace N)
    (k : Fin N) : ℝ :=
  ‖restrictedLocalMeanFieldMinus N M ω x θ k‖

theorem restrictedLocalOrderParamMinus_def (M : ℕ) (ω x θ : ConfigSpace N) (k : Fin N) :
    restrictedLocalOrderParamMinus N M ω x θ k =
      ‖restrictedLocalMeanFieldMinus N M ω x θ k‖ := by
  dsimp [restrictedLocalOrderParamMinus]

/-- Argument $\hat{\psi}^k_+ = \arg(\hat{W}^k_+)$ for $M$-of-$N$ control. -/
noncomputable def restrictedLocalOrderPhasePlus (M : ℕ) (ω x θ : ConfigSpace N)
    (k : Fin N) : ℝ :=
  Complex.arg (restrictedLocalMeanFieldPlus N M ω x θ k)

theorem restrictedLocalOrderPhasePlus_def (M : ℕ) (ω x θ : ConfigSpace N) (k : Fin N) :
    restrictedLocalOrderPhasePlus N M ω x θ k =
      Complex.arg (restrictedLocalMeanFieldPlus N M ω x θ k) := by
  dsimp [restrictedLocalOrderPhasePlus]

/-- Argument $\hat{\psi}^k_- = \arg(\hat{W}^k_-)$ for $M$-of-$N$ control. -/
noncomputable def restrictedLocalOrderPhaseMinus (M : ℕ) (ω x θ : ConfigSpace N)
    (k : Fin N) : ℝ :=
  Complex.arg (restrictedLocalMeanFieldMinus N M ω x θ k)

theorem restrictedLocalOrderPhaseMinus_def (M : ℕ) (ω x θ : ConfigSpace N) (k : Fin N) :
    restrictedLocalOrderPhaseMinus N M ω x θ k =
      Complex.arg (restrictedLocalMeanFieldMinus N M ω x θ k) := by
  dsimp [restrictedLocalOrderPhaseMinus]

/-- When $M = N$, $\hat{W}^k_\pm$ agrees identically with the full local order parameter
$\tilde{W}^k_\pm$. -/
theorem restrictedLocalMeanFieldPlus_eq_full_of_eq {M : ℕ} (hM : M = N) (ω x θ : ConfigSpace N)
    (k : Fin N) :
    restrictedLocalMeanFieldPlus N M ω x θ k = localMeanFieldPlus N ω x θ k := by
  subst hM
  rw [restrictedLocalMeanFieldPlus_def, localMeanFieldPlus_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [j.isLt]

/-- When $M = N$, $\hat{W}^k_-$ agrees identically with $\tilde{W}^k_-$. -/
theorem restrictedLocalMeanFieldMinus_eq_full_of_eq {M : ℕ} (hM : M = N) (ω x θ : ConfigSpace N)
    (k : Fin N) :
    restrictedLocalMeanFieldMinus N M ω x θ k = localMeanFieldMinus N ω x θ k := by
  subst hM
  rw [restrictedLocalMeanFieldMinus_def, localMeanFieldMinus_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [j.isLt]

/-- Restricted feedback sum $\hat{\mathcal{P}}_i$ over the $M$ controlled indices
(`CarlettiEtAl.tex:259-260`). -/
noncomputable def restrictedControlFeedbackTerm (M : ℕ) (ω x θ : ConfigSpace N)
    (i : Fin N) : ℝ :=
  (1 / (M : ℝ)) * ∑ l : Fin N,
    if (l : ℕ) < M then
      ((Real.cos ((x i + θ i) - (x l + θ l)) + Real.cos ((x i - θ i) - (x l - θ l))) *
          (restrictedLocalOrderParamPlus N M ω x θ l *
              Real.cos (restrictedLocalOrderPhasePlus N M ω x θ l - (x l + θ l)) +
            restrictedLocalOrderParamMinus N M ω x θ l *
              Real.cos (restrictedLocalOrderPhaseMinus N M ω x θ l - (x l - θ l))) +
        (1 / (ω i - ω l)) *
          (Real.sin ((x i + θ i) - (x l + θ l)) - Real.sin ((x i - θ i) - (x l - θ l))) *
          (globalOrderParamPlus N x θ *
              Real.sin (globalOrderPhasePlus N x θ - (x l + θ l)) -
            globalOrderParamMinus N x θ *
              Real.sin (globalOrderPhaseMinus N x θ - (x l - θ l))))
    else 0

theorem restrictedControlFeedbackTerm_def (M : ℕ) (ω x θ : ConfigSpace N) (i : Fin N) :
    restrictedControlFeedbackTerm N M ω x θ i =
      (1 / (M : ℝ)) * ∑ l : Fin N,
        if (l : ℕ) < M then
          ((Real.cos ((x i + θ i) - (x l + θ l)) + Real.cos ((x i - θ i) - (x l - θ l))) *
              (restrictedLocalOrderParamPlus N M ω x θ l *
                  Real.cos (restrictedLocalOrderPhasePlus N M ω x θ l - (x l + θ l)) +
                restrictedLocalOrderParamMinus N M ω x θ l *
                  Real.cos (restrictedLocalOrderPhaseMinus N M ω x θ l - (x l - θ l))) +
            (1 / (ω i - ω l)) *
              (Real.sin ((x i + θ i) - (x l + θ l)) - Real.sin ((x i - θ i) - (x l - θ l))) *
              (globalOrderParamPlus N x θ *
                  Real.sin (globalOrderPhasePlus N x θ - (x l + θ l)) -
                globalOrderParamMinus N x θ *
                  Real.sin (globalOrderPhaseMinus N x θ - (x l - θ l))))
        else 0 := by
  dsimp [restrictedControlFeedbackTerm]

/-- Restricted control term $\hat{\theta}_i^C$ obtained by replacing $\tilde{W}^k_\pm$ by
$\hat{W}^k_\pm$ in `\eqref{ctrl_term_op}` (`CarlettiEtAl.tex:259-260`). -/
noncomputable def restrictedPhaseControlTerm (M : ℕ) (ω : ConfigSpace N) (K : ℝ)
    (x θ : ConfigSpace N) (i : Fin N) : ℝ :=
  -(K ^ 2 / 16) *
    (globalOrderParamPlus N x θ * restrictedLocalOrderParamPlus N M ω x θ i *
        Real.cos (globalOrderPhasePlus N x θ - restrictedLocalOrderPhasePlus N M ω x θ i) +
      globalOrderParamPlus N x θ * restrictedLocalOrderParamMinus N M ω x θ i *
        Real.cos
          (globalOrderPhasePlus N x θ + restrictedLocalOrderPhaseMinus N M ω x θ i - 2 * x i) +
      globalOrderParamMinus N x θ * restrictedLocalOrderParamPlus N M ω x θ i *
        Real.cos
          (globalOrderPhaseMinus N x θ + restrictedLocalOrderPhasePlus N M ω x θ i - 2 * x i) +
      globalOrderParamMinus N x θ * restrictedLocalOrderParamMinus N M ω x θ i *
        Real.cos (globalOrderPhaseMinus N x θ - restrictedLocalOrderPhaseMinus N M ω x θ i) -
      restrictedControlFeedbackTerm N M ω x θ i)

theorem restrictedPhaseControlTerm_def (M : ℕ) (ω : ConfigSpace N) (K : ℝ)
    (x θ : ConfigSpace N) (i : Fin N) :
    restrictedPhaseControlTerm N M ω K x θ i =
      -(K ^ 2 / 16) *
        (globalOrderParamPlus N x θ * restrictedLocalOrderParamPlus N M ω x θ i *
            Real.cos (globalOrderPhasePlus N x θ - restrictedLocalOrderPhasePlus N M ω x θ i) +
          globalOrderParamPlus N x θ * restrictedLocalOrderParamMinus N M ω x θ i *
            Real.cos
              (globalOrderPhasePlus N x θ + restrictedLocalOrderPhaseMinus N M ω x θ i -
                2 * x i) +
          globalOrderParamMinus N x θ * restrictedLocalOrderParamPlus N M ω x θ i *
            Real.cos
              (globalOrderPhaseMinus N x θ + restrictedLocalOrderPhasePlus N M ω x θ i -
                2 * x i) +
          globalOrderParamMinus N x θ * restrictedLocalOrderParamMinus N M ω x θ i *
            Real.cos (globalOrderPhaseMinus N x θ - restrictedLocalOrderPhaseMinus N M ω x θ i) -
          restrictedControlFeedbackTerm N M ω x θ i) := by
  dsimp [restrictedPhaseControlTerm]

/-- Minimally invasive controlled phase dynamics acting only on the first $M$ swarmalators,
while indices $i \ge M$ evolve by the uncontrolled law `phaseVel` (`CarlettiEtAl.tex:254-260`). -/
noncomputable def minimallyInvasivePhaseVel (M : ℕ) (ω : ConfigSpace N) (K γ : ℝ)
    (x θ : ConfigSpace N) (i : Fin N) : ℝ :=
  if (i : ℕ) < M then
    phaseVel N ω K x θ i + γ * restrictedPhaseControlTerm N M ω K x θ i
  else
    phaseVel N ω K x θ i

theorem minimallyInvasivePhaseVel_def (M : ℕ) (ω : ConfigSpace N) (K γ : ℝ)
    (x θ : ConfigSpace N) (i : Fin N) :
    minimallyInvasivePhaseVel N M ω K γ x θ i =
      if (i : ℕ) < M then
        phaseVel N ω K x θ i + γ * restrictedPhaseControlTerm N M ω K x θ i
      else
        phaseVel N ω K x θ i := by
  dsimp [minimallyInvasivePhaseVel]

/-- When $M = N$, `restrictedPhaseControlTerm` agrees identically with
`phaseControlTermOrderParam` (and hence with `phaseControlTerm`). -/
theorem restrictedPhaseControlTerm_eq_full_of_eq {M : ℕ} (hM : M = N) (ω : ConfigSpace N)
    (K : ℝ) (x θ : ConfigSpace N) (i : Fin N) :
    restrictedPhaseControlTerm N M ω K x θ i = phaseControlTermOrderParam N ω K x θ i := by
  rcases hM with rfl
  have hp : ∀ k : Fin M,
      restrictedLocalOrderParamPlus M M ω x θ k = localOrderParamPlus M ω x θ k := fun k ↦ by
    rw [restrictedLocalOrderParamPlus_def, localOrderParamPlus_def,
      restrictedLocalMeanFieldPlus_eq_full_of_eq M rfl]
  have hm : ∀ k : Fin M,
      restrictedLocalOrderParamMinus M M ω x θ k = localOrderParamMinus M ω x θ k := fun k ↦ by
    rw [restrictedLocalOrderParamMinus_def, localOrderParamMinus_def,
      restrictedLocalMeanFieldMinus_eq_full_of_eq M rfl]
  have hap : ∀ k : Fin M,
      restrictedLocalOrderPhasePlus M M ω x θ k = localOrderPhasePlus M ω x θ k := fun k ↦ by
    rw [restrictedLocalOrderPhasePlus_def, localOrderPhasePlus_def,
      restrictedLocalMeanFieldPlus_eq_full_of_eq M rfl]
  have ham : ∀ k : Fin M,
      restrictedLocalOrderPhaseMinus M M ω x θ k = localOrderPhaseMinus M ω x θ k := fun k ↦ by
    rw [restrictedLocalOrderPhaseMinus_def, localOrderPhaseMinus_def,
      restrictedLocalMeanFieldMinus_eq_full_of_eq M rfl]
  have hP : restrictedControlFeedbackTerm M M ω x θ i = controlFeedbackTerm M ω x θ i := by
    rw [restrictedControlFeedbackTerm_def, controlFeedbackTerm_def]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [l.isLt, hp l, hm l, hap l, ham l]
  rw [restrictedPhaseControlTerm_def, phaseControlTermOrderParam_def, hp i, hm i, hap i, ham i, hP]

/-- When $M = N$, `minimallyInvasivePhaseVel` agrees identically with `tunablePhaseVel`. -/
theorem minimallyInvasivePhaseVel_eq_tunable_of_eq {M : ℕ} (hM : M = N) (ω : ConfigSpace N)
    (K γ : ℝ) (x θ : ConfigSpace N) (i : Fin N) :
    minimallyInvasivePhaseVel N M ω K γ x θ i = tunablePhaseVel N ω K γ x θ i := by
  rcases hM with rfl
  simp [minimallyInvasivePhaseVel_def, i.isLt, restrictedPhaseControlTerm_eq_full_of_eq M rfl,
    tunablePhaseVel_def, phaseControlTerm_eq_orderParam]

end MinimallyInvasive

section TruncatedControl

variable (N : ℕ)

/-- Truncated control term obtained by neglecting $\mathcal{P}_i$ inside `\eqref{ctrl_term_op}`
(`CarlettiEtAl.tex:269`):
$$\theta_i^{\mathrm{tr}} = -\frac{K^2}{16}\Big[S_+\tilde{S}^i_+ \cos(\psi_+ - \psi^i_+) +
  S_+\tilde{S}^i_- \cos(\psi_+ + \psi^i_- - 2x_i) +
  S_-\tilde{S}^i_+ \cos(\psi_- + \psi^i_+ - 2x_i) +
  S_-\tilde{S}^i_- \cos(\psi_- - \psi^i_-)\Big].$$ -/
noncomputable def truncatedControlTerm (ω : ConfigSpace N) (K : ℝ)
    (x θ : ConfigSpace N) (i : Fin N) : ℝ :=
  -(K ^ 2 / 16) *
    (globalOrderParamPlus N x θ * localOrderParamPlus N ω x θ i *
        Real.cos (globalOrderPhasePlus N x θ - localOrderPhasePlus N ω x θ i) +
      globalOrderParamPlus N x θ * localOrderParamMinus N ω x θ i *
        Real.cos (globalOrderPhasePlus N x θ + localOrderPhaseMinus N ω x θ i - 2 * x i) +
      globalOrderParamMinus N x θ * localOrderParamPlus N ω x θ i *
        Real.cos (globalOrderPhaseMinus N x θ + localOrderPhasePlus N ω x θ i - 2 * x i) +
      globalOrderParamMinus N x θ * localOrderParamMinus N ω x θ i *
        Real.cos (globalOrderPhaseMinus N x θ - localOrderPhaseMinus N ω x θ i))

theorem truncatedControlTerm_def (ω : ConfigSpace N) (K : ℝ) (x θ : ConfigSpace N) (i : Fin N) :
    truncatedControlTerm N ω K x θ i =
      -(K ^ 2 / 16) *
        (globalOrderParamPlus N x θ * localOrderParamPlus N ω x θ i *
            Real.cos (globalOrderPhasePlus N x θ - localOrderPhasePlus N ω x θ i) +
          globalOrderParamPlus N x θ * localOrderParamMinus N ω x θ i *
            Real.cos (globalOrderPhasePlus N x θ + localOrderPhaseMinus N ω x θ i - 2 * x i) +
          globalOrderParamMinus N x θ * localOrderParamPlus N ω x θ i *
            Real.cos (globalOrderPhaseMinus N x θ + localOrderPhasePlus N ω x θ i - 2 * x i) +
          globalOrderParamMinus N x θ * localOrderParamMinus N ω x θ i *
            Real.cos (globalOrderPhaseMinus N x θ - localOrderPhaseMinus N ω x θ i)) := by
  dsimp [truncatedControlTerm]

/-- Exact relation between the full control term `\eqref{ctrl_term_op}` and its $\mathcal{P}_i$-
omitted truncation: $\theta_i^{\mathrm{tr}} = \theta_i^C - \frac{K^2}{16}\mathcal{P}_i$. -/
theorem truncatedControlTerm_eq_sub (ω : ConfigSpace N) (K : ℝ) (x θ : ConfigSpace N)
    (i : Fin N) :
    truncatedControlTerm N ω K x θ i =
      phaseControlTerm N ω K x θ i - (K ^ 2 / 16) * controlFeedbackTerm N ω x θ i := by
  rw [truncatedControlTerm_def, phaseControlTerm_eq_orderParam, phaseControlTermOrderParam_def]
  ring

/-- The literal printed expression $\theta_i^C - \mathcal{P}_i$ from `CarlettiEtAl.tex:269`. -/
noncomputable def truncatedControlTermLiteral (ω : ConfigSpace N) (K : ℝ)
    (x θ : ConfigSpace N) (i : Fin N) : ℝ :=
  phaseControlTerm N ω K x θ i - controlFeedbackTerm N ω x θ i

theorem truncatedControlTermLiteral_def (ω : ConfigSpace N) (K : ℝ) (x θ : ConfigSpace N)
    (i : Fin N) :
    truncatedControlTermLiteral N ω K x θ i =
      phaseControlTerm N ω K x θ i - controlFeedbackTerm N ω x θ i := by
  dsimp [truncatedControlTermLiteral]

/-- Disproof of the literal printed identity $\theta_i^{\mathrm{tr}} = \theta_i^C - \mathcal{P}_i$
(`CarlettiEtAl.tex:269`): for $N = 2$, $x = (0, 0)$, $\theta = (0, \pi/2)$, $\omega = (1, 2)$,
and $K = 0$, the $\mathcal{P}_0$-omitted truncation `truncatedControlTerm` vanishes whereas
`truncatedControlTermLiteral` equals $1$. -/
theorem truncatedControlTermLiteral_ne_counterexample :
    let ω : ConfigSpace 2 := WithLp.toLp 2 ![1, 2]
    let x : ConfigSpace 2 := WithLp.toLp 2 ![0, 0]
    let θ : ConfigSpace 2 := WithLp.toLp 2 ![0, Real.pi / 2]
    NonResonantFrequencies 2 ω ∧
      truncatedControlTerm 2 ω 0 x θ 0 = 0 ∧
      truncatedControlTermLiteral 2 ω 0 x θ 0 = 1 ∧
      truncatedControlTerm 2 ω 0 x θ 0 ≠ truncatedControlTermLiteral 2 ω 0 x θ 0 := by
  dsimp only
  set ω : ConfigSpace 2 := WithLp.toLp 2 ![1, 2]
  set x : ConfigSpace 2 := WithLp.toLp 2 ![0, 0]
  set θ : ConfigSpace 2 := WithLp.toLp 2 ![0, Real.pi / 2]
  have hω : NonResonantFrequencies 2 ω := by
    rw [nonResonantFrequencies_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ω]
  have htr : truncatedControlTerm 2 ω 0 x θ 0 = 0 := by
    rw [truncatedControlTerm_def]
    simp
  have hC0 : phaseControlTerm 2 ω 0 x θ 0 = 0 := by
    rw [phaseControlTerm_def]
    simp
  have hP0 : controlFeedbackTerm 2 ω x θ 0 = -1 := by
    rw [controlFeedbackTerm_eq_double_sum]
    simp [ω, x, θ, Fin.sum_univ_two]
    norm_num
  have hlit : truncatedControlTermLiteral 2 ω 0 x θ 0 = 1 := by
    rw [truncatedControlTermLiteral_def, hC0, hP0]
    norm_num
  refine ⟨hω, htr, hlit, ?_⟩
  rw [htr, hlit]
  norm_num

end TruncatedControl

section JointWitness

/-- Concrete non-degenerate $N = 3$ intended-domain witness satisfying pairwise non-resonance
`NonResonantFrequencies`, Kuramoto torus membership `kuramotoTorus`, coupling sync condition
`SyncStabilityCondition`, Hamiltonian action invariance on $\mathcal{T}^K$, and exact controlled
phase flow matching `phaseControlTermOrderParam`. -/
theorem nondegenerate_controlled_joint_witness :
    let ω : ConfigSpace 3 := WithLp.toLp 2 ![1, 2, 4]
    let x : ConfigSpace 3 := WithLp.toLp 2 ![0, Real.pi / 3, Real.pi / 2]
    let θ : ConfigSpace 3 := WithLp.toLp 2 ![0, Real.pi / 4, Real.pi / 2]
    let z : PhaseSpace 3 := (θ, WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2])
    NonResonantFrequencies 3 ω ∧
      z ∈ kuramotoTorus 3 ∧
      SyncStabilityCondition 1 1 9 5 ∧
      ((phaseSymplecticForm 3).hamiltonianVectorField
          (controlledHamiltonian 3 ω 5 x) z).2 = 0 ∧
      ((phaseSymplecticForm 3).hamiltonianVectorField
          (controlledHamiltonian 3 ω 5 x) z).1 0 =
        phaseVel 3 ω 5 x θ 0 + 2 * phaseControlTermOrderParam 3 ω 5 x θ 0 := by
  dsimp only
  set ω : ConfigSpace 3 := WithLp.toLp 2 ![1, 2, 4]
  set x : ConfigSpace 3 := WithLp.toLp 2 ![0, Real.pi / 3, Real.pi / 2]
  set θ : ConfigSpace 3 := WithLp.toLp 2 ![0, Real.pi / 4, Real.pi / 2]
  set z : PhaseSpace 3 := (θ, WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2])
  have hω : NonResonantFrequencies 3 ω := by
    rw [nonResonantFrequencies_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ω]
  have hz : z ∈ kuramotoTorus 3 := by
    rw [mem_kuramotoTorus_iff]
    intro i
    fin_cases i <;> simp [z]
  have hz_unif : z ∈ uniformActionTorus 3 (1 / 2) := by
    rwa [← kuramotoTorus_eq_uniformActionTorus]
  refine ⟨hω, hz, benchmark_sync_nine_five,
    uniformActionTorus_invariant_controlled 3 ω 5 x (by norm_num) hz_unif, ?_⟩
  rw [kuramotoTorus_controlled_angle_dynamics 3 ω 5 x hz 0, phaseControlTerm_eq_orderParam]

end JointWitness

end Papers.arxiv_2411_19605
