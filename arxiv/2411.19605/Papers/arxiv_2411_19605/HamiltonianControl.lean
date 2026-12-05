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

public import Papers.arxiv_2411_19605.HamiltonianFormulation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Vittot Hamiltonian Control of the 1D Swarmalator System

This module formalizes Section 4 (`\label{sec:hamctrl}`, up to `\eqref{phase_control_term}`) of
Sar, Anwar, Moriamé, Ghosh, and Carletti (`arXiv:2411.19605v1`), constructing Vittot's
homological pseudoinverse $\Gamma V$, the first-order control term $f_1 = \frac{1}{2}\{-\Gamma V,
V\}$, the controlled Hamiltonian $H_{\mathrm{ctrl}} = H_0 + V + f_1$, invariance of uniform-action
tori, and the resulting controlled phase flow on the Kuramoto torus $\mathcal{T}^K$.

## Main declarations

- `Papers.arxiv_2411_19605.vittotOperator`: adjoint Poisson operator $\{H_0\}F = \{H_0, F\}$.
- `Papers.arxiv_2411_19605.NonResonantFrequencies`: pairwise non-resonance condition
  $\omega_i \neq \omega_j$ for $i \neq j$.
- `Papers.arxiv_2411_19605.pseudoinversePotential`: Vittot homological inverse $\Gamma V$ on
  `PhaseSpace N`.
- `Papers.arxiv_2411_19605.vittotOperator_pseudoinversePotential`: exact homological equation
  $\{H_0, \Gamma V\} = V$ on the positive action orthant under pairwise non-resonance.
- `Papers.arxiv_2411_19605.firstOrderControlHamiltonian`,
  `Papers.arxiv_2411_19605.controlledHamiltonian`: truncated Vittot control term $f_1 =
  \frac{1}{2}\{-\Gamma V, V\}$ and $H_{\mathrm{ctrl}} = H_0 + V + f_1$ (`CarlettiEtAl.tex:154-160`).
- `Papers.arxiv_2411_19605.phaseControlTerm`: the explicit printed phase control term
  $\theta_i^C$ (`\eqref{phase_control_term}`), and `controlledPhaseVelPrinted`
  (`\eqref{eq:ctrlswarm}`).
- `Papers.arxiv_2411_19605.uniformActionTorus_invariant_controlled`,
  `Papers.arxiv_2411_19605.kuramotoTorus_controlled_angle_dynamics`: invariance of
  $\{I_i = c > 0\}$ under $H_{\mathrm{ctrl}}$ and exact computation of $\dot{\theta}_i$ along
  $X_{H_{\mathrm{ctrl}}}$ on $\mathcal{T}^K$, showing $\partial_{I_i} f_1|_{\mathcal{T}^K} =
  2\,\theta_i^C$.
- `Papers.arxiv_2411_19605.phaseControlTerm_factor_two_counterexample`: explicit $N = 2$
  witness showing the printed prefactor $-K^2/(4N^2)$ in `\eqref{phase_control_term}` equals half
  the exact derivative $\partial_{I_i} f_1|_{\mathcal{T}^K}$.

## Source correspondence

- Operator $\{H_0\}f := \{H_0, f\}$ (`CarlettiEtAl.tex:156`) → `vittotOperator`
- Homological pseudoinverse $\Gamma V$ (`CarlettiEtAl.tex:157-160`) → `pseudoinversePotential`,
  `vittotOperator_pseudoinversePotential`
- First-order Vittot control $f_1$ (`CarlettiEtAl.tex:154,158`) →
  `firstOrderControlHamiltonian`, `controlledHamiltonian`
- Controlled phase equation (`\eqref{eq:ctrlswarm}`, `\eqref{phase_control_term}`,
  `CarlettiEtAl.tex:162-182`) → `phaseControlTerm`, `controlledPhaseVelPrinted`,
  `uniformActionTorus_invariant_controlled`, `kuramotoTorus_controlled_angle_dynamics`

## Formalization Notes

Under `swarmalatorHamiltonian` (`\eqref{hamiltonian-1}`), `f_1 = \frac{1}{2}\{-\Gamma V, V\}`
(`CarlettiEtAl.tex:158`), and `H_{ctrl} = H_0 + V + f_1` (`CarlettiEtAl.tex:154`), the exact
first-order control contribution to $\dot{\theta}_i|_{\mathcal{T}^K} = \partial_{I_i}
H_{\mathrm{ctrl}}|_{\mathcal{T}^K}$ has prefactor $-K^2 / (2N^2)$, which is twice the printed
expression `\eqref{phase_control_term}` with prefactor $-K^2 / (4N^2)$ (certified by
`kuramotoTorus_controlled_angle_dynamics` and `phaseControlTerm_factor_two_counterexample`).
-/

public section

namespace Papers.arxiv_2411_19605

open scoped BigOperators

section VittotControl

variable (N : ℕ)

/-- Vittot's adjoint Poisson operator $\{H_0\}F = \{H_0, F\}$ acting on functions
$F : \mathrm{PhaseSpace}\ N \to \mathbb{R}$ (`CarlettiEtAl.tex:156`). -/
noncomputable def vittotOperator (ω : ConfigSpace N) (F : PhaseSpace N → ℝ)
    (z : PhaseSpace N) : ℝ :=
  (phaseSymplecticForm N).poissonBracket (freeHamiltonian N ω) F z

theorem vittotOperator_def (ω : ConfigSpace N) (F : PhaseSpace N → ℝ) (z : PhaseSpace N) :
    vittotOperator N ω F z =
      (phaseSymplecticForm N).poissonBracket (freeHamiltonian N ω) F z := by
  dsimp [vittotOperator]

/-- Pairwise non-resonance condition on natural frequencies: $\omega_i \neq \omega_j$ whenever
$i \neq j$. (Note that $\omega_j - \omega_i \neq 0$ ensures all off-diagonal homological
denominators are nonzero, so the resonant projection $\mathcal{R}V$ vanishes.) -/
def NonResonantFrequencies (ω : ConfigSpace N) : Prop :=
  ∀ i j : Fin N, i ≠ j → ω i ≠ ω j

theorem nonResonantFrequencies_iff (ω : ConfigSpace N) :
    NonResonantFrequencies N ω ↔ ∀ i j : Fin N, i ≠ j → ω i ≠ ω j :=
  Iff.rfl

/-- Homological pseudoinverse potential $\Gamma V$ solving $\{H_0, \Gamma V\} = V$:
$$(\Gamma V)(\theta, I) = -\frac{K}{N}\sum_{i,j=1}^N \sqrt{I_i I_j}(I_j - I_i)
  \frac{W_{ij}}{\omega_j - \omega_i} \cos(\theta_j - \theta_i)$$
(with diagonal $i = j$ terms vanishing cleanly by Lean's convention `x / 0 = 0` and
$I_i - I_i = 0$). -/
noncomputable def pseudoinversePotential (K : ℝ) (ω x : ConfigSpace N)
    (z : PhaseSpace N) : ℝ :=
  -(K / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
    Real.sqrt (z.2 i * z.2 j) * (z.2 j - z.2 i) * spatialWeight N x i j *
      Real.cos (z.1 j - z.1 i) / (ω j - ω i)

theorem pseudoinversePotential_def (K : ℝ) (ω x : ConfigSpace N) (z : PhaseSpace N) :
    pseudoinversePotential N K ω x z =
      -(K / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
        Real.sqrt (z.2 i * z.2 j) * (z.2 j - z.2 i) * spatialWeight N x i j *
          Real.cos (z.1 j - z.1 i) / (ω j - ω i) := by
  dsimp [pseudoinversePotential]

/-- First-order Vittot control Hamiltonian $f_1 = \frac{1}{2}\{-\Gamma V, V\}$ obtained from the
$n = 1$ truncation of `CarlettiEtAl.tex:158` when $\mathcal{R}V = 0$. -/
noncomputable def firstOrderControlHamiltonian (K : ℝ) (ω x : ConfigSpace N)
    (z : PhaseSpace N) : ℝ :=
  (1 / 2 : ℝ) *
    (phaseSymplecticForm N).poissonBracket (fun w ↦ -pseudoinversePotential N K ω x w)
      (interactionPotential N K x) z

theorem firstOrderControlHamiltonian_def (K : ℝ) (ω x : ConfigSpace N)
    (z : PhaseSpace N) :
    firstOrderControlHamiltonian N K ω x z =
      (1 / 2 : ℝ) *
        (phaseSymplecticForm N).poissonBracket (fun w ↦ -pseudoinversePotential N K ω x w)
          (interactionPotential N K x) z := by
  dsimp [firstOrderControlHamiltonian]

/-- First-order Vittot-controlled Hamiltonian $H_{\mathrm{ctrl}} = H_0 + V + f_1$
(`CarlettiEtAl.tex:154`). -/
noncomputable def controlledHamiltonian (ω : ConfigSpace N) (K : ℝ) (x : ConfigSpace N)
    (z : PhaseSpace N) : ℝ :=
  swarmalatorHamiltonian N ω K x z + firstOrderControlHamiltonian N K ω x z

theorem controlledHamiltonian_def (ω : ConfigSpace N) (K : ℝ) (x : ConfigSpace N)
    (z : PhaseSpace N) :
    controlledHamiltonian N ω K x z =
      swarmalatorHamiltonian N ω K x z + firstOrderControlHamiltonian N K ω x z := by
  dsimp [controlledHamiltonian]

/-- The printed first-order phase control term $\theta_i^C$ from `\eqref{phase_control_term}`
(`CarlettiEtAl.tex:170-181`). -/
noncomputable def phaseControlTerm (ω : ConfigSpace N) (K : ℝ) (x θ : ConfigSpace N)
    (i : Fin N) : ℝ :=
  -(K ^ 2 / (4 * (N : ℝ) ^ 2)) *
    ((∑ j : Fin N, Real.cos (x j - x i) * Real.cos (θ j - θ i)) *
        (∑ l : Fin N, (1 / (ω l - ω i)) * Real.cos (x l - x i) * Real.cos (θ l - θ i)) +
      (∑ j : Fin N, (1 / (ω j - ω i)) * Real.cos (x j - x i) * Real.sin (θ j - θ i)) *
        (∑ l : Fin N, Real.cos (x l - x i) * Real.sin (θ l - θ i)) -
      ∑ l : Fin N,
        (Real.cos (x l - x i) * Real.cos (θ i - θ l) *
            (∑ j : Fin N, (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (θ j - θ l)) +
          (1 / (ω i - ω l)) * Real.cos (x l - x i) * Real.sin (θ i - θ l) *
            (∑ j : Fin N, Real.cos (x l - x j) * Real.sin (θ j - θ l))))

theorem phaseControlTerm_def (ω : ConfigSpace N) (K : ℝ) (x θ : ConfigSpace N) (i : Fin N) :
    phaseControlTerm N ω K x θ i =
      -(K ^ 2 / (4 * (N : ℝ) ^ 2)) *
        ((∑ j : Fin N, Real.cos (x j - x i) * Real.cos (θ j - θ i)) *
            (∑ l : Fin N, (1 / (ω l - ω i)) * Real.cos (x l - x i) * Real.cos (θ l - θ i)) +
          (∑ j : Fin N, (1 / (ω j - ω i)) * Real.cos (x j - x i) * Real.sin (θ j - θ i)) *
            (∑ l : Fin N, Real.cos (x l - x i) * Real.sin (θ l - θ i)) -
          ∑ l : Fin N,
            (Real.cos (x l - x i) * Real.cos (θ i - θ l) *
                (∑ j : Fin N, (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (θ j - θ l)) +
              (1 / (ω i - ω l)) * Real.cos (x l - x i) * Real.sin (θ i - θ l) *
                (∑ j : Fin N, Real.cos (x l - x j) * Real.sin (θ j - θ l)))) := by
  dsimp [phaseControlTerm]

/-- Printed controlled phase velocity field (`\eqref{eq:ctrlswarm}`, `CarlettiEtAl.tex:163-167`):
$$\dot{\theta}_i = \omega_i + \frac{K}{N}\sum_{j=1}^N \sin(\theta_j - \theta_i)\cos(x_j - x_i)
  + \theta_i^C.$$ -/
noncomputable def controlledPhaseVelPrinted (ω : ConfigSpace N) (K : ℝ) (x θ : ConfigSpace N)
    (i : Fin N) : ℝ :=
  phaseVel N ω K x θ i + phaseControlTerm N ω K x θ i

theorem controlledPhaseVelPrinted_def (ω : ConfigSpace N) (K : ℝ) (x θ : ConfigSpace N)
    (i : Fin N) :
    controlledPhaseVelPrinted N ω K x θ i =
      phaseVel N ω K x θ i + phaseControlTerm N ω K x θ i := by
  dsimp [controlledPhaseVelPrinted]

end VittotControl

section HomologicalAndFlow

variable (N : ℕ)

private lemma hasFDerivAt_actionCoord_local (i : Fin N) (z : PhaseSpace N) :
    HasFDerivAt (fun w : PhaseSpace N ↦ w.2 i) (actionCoord N i) z := by
  have h : (fun w : PhaseSpace N ↦ w.2 i) = actionCoord N i := by
    ext w
    simp
  rw [h]
  exact (actionCoord N i).hasFDerivAt

private lemma hasFDerivAt_thetaCoord_local (i : Fin N) (z : PhaseSpace N) :
    HasFDerivAt (fun w : PhaseSpace N ↦ w.1 i) (thetaCoord N i) z := by
  have h : (fun w : PhaseSpace N ↦ w.1 i) = thetaCoord N i := by
    ext w
    simp
  rw [h]
  exact (thetaCoord N i).hasFDerivAt

private lemma hasFDerivAt_sqrt_action_mul_local {z : PhaseSpace N}
    (hz : PositiveAction N z.2) (a b : Fin N) :
    HasFDerivAt (fun w : PhaseSpace N ↦ Real.sqrt (w.2 a * w.2 b))
      ((1 / (2 * Real.sqrt (z.2 a * z.2 b))) •
        (z.2 b • actionCoord N a + z.2 a • actionCoord N b)) z := by
  have hz' : ∀ i : Fin N, 0 < z.2 i := (positiveAction_iff N z.2).mp hz
  have hprod : HasFDerivAt (fun w : PhaseSpace N ↦ w.2 a * w.2 b)
      (z.2 a • actionCoord N b + z.2 b • actionCoord N a) z :=
    (hasFDerivAt_actionCoord_local N a z).mul (hasFDerivAt_actionCoord_local N b z)
  have hpos : z.2 a * z.2 b ≠ 0 := (mul_pos (hz' a) (hz' b)).ne'
  refine (HasFDerivAt.sqrt hprod hpos).congr_fderiv ?_
  rw [add_comm]

private lemma hasFDerivAt_pair_cos_term {z : PhaseSpace N} (hz : PositiveAction N z.2)
    (a b : Fin N) :
    HasFDerivAt
      (fun w : PhaseSpace N ↦
        Real.sqrt (w.2 a * w.2 b) * (w.2 b - w.2 a) * Real.cos (w.1 b - w.1 a))
      ((-(Real.sqrt (z.2 a * z.2 b) * (z.2 b - z.2 a) * Real.sin (z.1 b - z.1 a))) •
          (thetaCoord N b - thetaCoord N a) +
        (((1 / 2) * Real.sqrt (z.2 b / z.2 a) * (z.2 b - z.2 a) -
            Real.sqrt (z.2 a * z.2 b)) * Real.cos (z.1 b - z.1 a)) • actionCoord N a +
        (((1 / 2) * Real.sqrt (z.2 a / z.2 b) * (z.2 b - z.2 a) +
            Real.sqrt (z.2 b * z.2 a)) * Real.cos (z.1 b - z.1 a)) • actionCoord N b) z := by
  have hz' : ∀ i : Fin N, 0 < z.2 i := (positiveAction_iff N z.2).mp hz
  have hsqrt := hasFDerivAt_sqrt_action_mul_local N hz a b
  have hdiff : HasFDerivAt (fun w : PhaseSpace N ↦ w.2 b - w.2 a)
      (actionCoord N b - actionCoord N a) z :=
    (hasFDerivAt_actionCoord_local N b z).sub (hasFDerivAt_actionCoord_local N a z)
  have hcos : HasFDerivAt (fun w : PhaseSpace N ↦ Real.cos (w.1 b - w.1 a))
      ((-Real.sin (z.1 b - z.1 a)) • (thetaCoord N b - thetaCoord N a)) z := by
    have h1 := (Real.hasDerivAt_cos (z.1 b - z.1 a)).comp_hasFDerivAt z
      ((hasFDerivAt_thetaCoord_local N b z).sub (hasFDerivAt_thetaCoord_local N a z))
    refine h1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp
  have hprod := (hsqrt.mul hdiff).mul hcos
  refine hprod.congr_fderiv ?_
  have ha_pos : 0 < z.2 a := hz' a
  have hb_pos : 0 < z.2 b := hz' b
  have hsq_a : Real.sqrt (z.2 a) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
  have hsq_b : Real.sqrt (z.2 b) ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
  have hsq_ab : Real.sqrt (z.2 a * z.2 b) = Real.sqrt (z.2 a) * Real.sqrt (z.2 b) :=
    Real.sqrt_mul ha_pos.le (z.2 b)
  have hsq_ba : Real.sqrt (z.2 b * z.2 a) = Real.sqrt (z.2 b) * Real.sqrt (z.2 a) :=
    Real.sqrt_mul hb_pos.le (z.2 a)
  have hdiv_ba : Real.sqrt (z.2 b / z.2 a) = Real.sqrt (z.2 b) / Real.sqrt (z.2 a) :=
    Real.sqrt_div hb_pos.le (z.2 a)
  have hdiv_ab : Real.sqrt (z.2 a / z.2 b) = Real.sqrt (z.2 a) / Real.sqrt (z.2 b) :=
    Real.sqrt_div ha_pos.le (z.2 b)
  have hzb_sq : z.2 b = Real.sqrt (z.2 b) * Real.sqrt (z.2 b) :=
    (Real.mul_self_sqrt hb_pos.le).symm
  have hza_sq : z.2 a = Real.sqrt (z.2 a) * Real.sqrt (z.2 a) :=
    (Real.mul_self_sqrt ha_pos.le).symm
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, sub_apply, smul_apply, thetaCoord_apply, actionCoord_apply,
    Pi.mul_apply, smul_eq_mul]
  rw [hsq_ab, hsq_ba, hdiv_ba, hdiv_ab]
  have h1 : (z.2 b - z.2 a) *
      ((1 / (2 * (Real.sqrt (z.2 a) * Real.sqrt (z.2 b)))) *
        (z.2 b * v.2 a + z.2 a * v.2 b)) =
      ((1 / 2) * (Real.sqrt (z.2 b) / Real.sqrt (z.2 a)) * (z.2 b - z.2 a)) * v.2 a +
        ((1 / 2) * (Real.sqrt (z.2 a) / Real.sqrt (z.2 b)) * (z.2 b - z.2 a)) * v.2 b := by
    have ha1 : (Real.sqrt (z.2 b) * Real.sqrt (z.2 b)) /
        (Real.sqrt (z.2 a) * Real.sqrt (z.2 b)) = Real.sqrt (z.2 b) / Real.sqrt (z.2 a) :=
      mul_div_mul_right _ _ hsq_b
    have hb1 : (Real.sqrt (z.2 a) * Real.sqrt (z.2 a)) /
        (Real.sqrt (z.2 a) * Real.sqrt (z.2 b)) = Real.sqrt (z.2 a) / Real.sqrt (z.2 b) :=
      mul_div_mul_left _ _ hsq_a
    calc
      (z.2 b - z.2 a) *
          ((1 / (2 * (Real.sqrt (z.2 a) * Real.sqrt (z.2 b)))) *
            (z.2 b * v.2 a + z.2 a * v.2 b))
        = (1 / 2) * ((Real.sqrt (z.2 b) * Real.sqrt (z.2 b)) /
            (Real.sqrt (z.2 a) * Real.sqrt (z.2 b))) * (z.2 b - z.2 a) * v.2 a +
          (1 / 2) * ((Real.sqrt (z.2 a) * Real.sqrt (z.2 a)) /
            (Real.sqrt (z.2 a) * Real.sqrt (z.2 b))) * (z.2 b - z.2 a) * v.2 b := by
            conv_lhs =>
              arg 2
              arg 2
              rw [hzb_sq, hza_sq]
            ring
      _ = ((1 / 2) * (Real.sqrt (z.2 b) / Real.sqrt (z.2 a)) * (z.2 b - z.2 a)) * v.2 a +
          ((1 / 2) * (Real.sqrt (z.2 a) / Real.sqrt (z.2 b)) * (z.2 b - z.2 a)) * v.2 b := by
            rw [ha1, hb1]
  refine Eq.symm ?_
  calc
    (-(Real.sqrt (z.2 a) * Real.sqrt (z.2 b) * (z.2 b - z.2 a) * Real.sin (z.1 b - z.1 a))) *
        (v.1 b - v.1 a) +
      (((1 / 2) * (Real.sqrt (z.2 b) / Real.sqrt (z.2 a)) * (z.2 b - z.2 a) -
          Real.sqrt (z.2 a) * Real.sqrt (z.2 b)) * Real.cos (z.1 b - z.1 a)) * v.2 a +
      (((1 / 2) * (Real.sqrt (z.2 a) / Real.sqrt (z.2 b)) * (z.2 b - z.2 a) +
          Real.sqrt (z.2 b) * Real.sqrt (z.2 a)) * Real.cos (z.1 b - z.1 a)) * v.2 b
    _ = (Real.sqrt (z.2 a) * Real.sqrt (z.2 b) * (z.2 b - z.2 a)) *
          (-Real.sin (z.1 b - z.1 a) * (v.1 b - v.1 a)) +
        Real.cos (z.1 b - z.1 a) *
          (Real.sqrt (z.2 a) * Real.sqrt (z.2 b) * (v.2 b - v.2 a) +
            (z.2 b - z.2 a) *
              ((1 / (2 * (Real.sqrt (z.2 a) * Real.sqrt (z.2 b)))) *
                (z.2 b * v.2 a + z.2 a * v.2 b))) := by
          rw [h1]
          ring

private noncomputable def potentialThetaCoeff (K : ℝ) (x : ConfigSpace N)
    (z : PhaseSpace N) (i : Fin N) : ℝ :=
  -hamiltonianActionRHS N K x z i

private noncomputable def potentialActionCoeff (K : ℝ) (x : ConfigSpace N)
    (z : PhaseSpace N) (i : Fin N) : ℝ :=
  (K / (N : ℝ)) * ∑ j : Fin N,
    (2 * Real.sqrt (z.2 i * z.2 j) * spatialWeight N x i j * Real.sin (z.1 j - z.1 i) -
      Real.sqrt (z.2 j / z.2 i) * (z.2 j - z.2 i) * spatialWeight N x i j *
        Real.sin (z.1 j - z.1 i))

private noncomputable def pseudoinvThetaCoeff (K : ℝ) (ω x : ConfigSpace N)
    (z : PhaseSpace N) (i : Fin N) : ℝ :=
  -2 * (K / (N : ℝ)) * ∑ j : Fin N,
    Real.sqrt (z.2 i * z.2 j) * (z.2 j - z.2 i) * spatialWeight N x i j *
      Real.sin (z.1 j - z.1 i) / (ω j - ω i)

private noncomputable def pseudoinvActionCoeff (K : ℝ) (ω x : ConfigSpace N)
    (z : PhaseSpace N) (i : Fin N) : ℝ :=
  (K / (N : ℝ)) * ∑ j : Fin N,
    (2 * Real.sqrt (z.2 i * z.2 j) - Real.sqrt (z.2 j / z.2 i) * (z.2 j - z.2 i)) *
      spatialWeight N x i j * Real.cos (z.1 j - z.1 i) / (ω j - ω i)

/-- Fréchet derivative of the homological pseudoinverse $\Gamma V$ on the positive action
orthant. -/
private lemma hasFDerivAt_pseudoinversePotential (K : ℝ) (ω x : ConfigSpace N)
    {z : PhaseSpace N} (hz : PositiveAction N z.2) :
    HasFDerivAt (pseudoinversePotential N K ω x)
      (∑ i : Fin N, pseudoinvThetaCoeff N K ω x z i • thetaCoord N i +
        ∑ i : Fin N, pseudoinvActionCoeff N K ω x z i • actionCoord N i) z := by
  have hfn : pseudoinversePotential N K ω x = fun w : PhaseSpace N ↦
      -(K / (N : ℝ)) * ∑ a : Fin N, ∑ b : Fin N,
        (spatialWeight N x a b / (ω b - ω a)) *
          (Real.sqrt (w.2 a * w.2 b) * (w.2 b - w.2 a) * Real.cos (w.1 b - w.1 a)) := by
    ext w
    rw [pseudoinversePotential_def]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hfn]
  have hsum := (HasFDerivAt.sum (u := Finset.univ) fun a _ ↦
    HasFDerivAt.sum (u := Finset.univ) fun b _ ↦
      (hasFDerivAt_pair_cos_term N hz a b).const_mul
        (spatialWeight N x a b / (ω b - ω a))).const_mul (-(K / (N : ℝ)))
  convert hsum using 1
  · ext w
    simp [Finset.sum_apply]
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, sub_apply, sum_apply, smul_apply, thetaCoord_apply,
      actionCoord_apply, smul_eq_mul, pseudoinvThetaCoeff, pseudoinvActionCoeff]
    have htheta :
        (∑ i : Fin N,
          (-2 * (K / (N : ℝ)) * ∑ j : Fin N,
            Real.sqrt (z.2 i * z.2 j) * (z.2 j - z.2 i) * spatialWeight N x i j *
              Real.sin (z.1 j - z.1 i) / (ω j - ω i)) * v.1 i) =
        -(K / (N : ℝ)) * ∑ a : Fin N, ∑ b : Fin N,
          (spatialWeight N x a b / (ω b - ω a)) *
            (-(Real.sqrt (z.2 a * z.2 b) * (z.2 b - z.2 a) * Real.sin (z.1 b - z.1 a)) *
              (v.1 b - v.1 a)) := by
      have hsplit :
          (∑ a : Fin N, ∑ b : Fin N,
            (spatialWeight N x a b / (ω b - ω a)) *
              (-(Real.sqrt (z.2 a * z.2 b) * (z.2 b - z.2 a) * Real.sin (z.1 b - z.1 a)) *
                (v.1 b - v.1 a))) =
          -(∑ a : Fin N, ∑ b : Fin N,
            (spatialWeight N x a b / (ω b - ω a)) *
              Real.sqrt (z.2 a * z.2 b) * (z.2 b - z.2 a) * Real.sin (z.1 b - z.1 a) * v.1 b) +
          (∑ a : Fin N, ∑ b : Fin N,
            (spatialWeight N x a b / (ω b - ω a)) *
              Real.sqrt (z.2 a * z.2 b) * (z.2 b - z.2 a) * Real.sin (z.1 b - z.1 a) * v.1 a) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hsplit]
      conv_rhs =>
        arg 2
        arg 1
        arg 1
        rw [Finset.sum_comm]
      have hflip :
          (∑ i : Fin N, ∑ j : Fin N,
            (spatialWeight N x j i / (ω i - ω j)) *
              Real.sqrt (z.2 j * z.2 i) * (z.2 i - z.2 j) * Real.sin (z.1 i - z.1 j) * v.1 i) =
          (∑ i : Fin N, ∑ j : Fin N,
            -(spatialWeight N x i j / (ω j - ω i) *
              Real.sqrt (z.2 i * z.2 j) * (z.2 j - z.2 i) * Real.sin (z.1 j - z.1 i) *
                v.1 i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hsin : Real.sin (z.1 i - z.1 j) = -Real.sin (z.1 j - z.1 i) := by
          rw [← Real.sin_neg]
          congr 1
          ring
        have hdiv : (ω i - ω j)⁻¹ = -((ω j - ω i)⁻¹) := by
          have hsub : ω i - ω j = -(ω j - ω i) := by ring
          rw [hsub, inv_neg]
        simp only [div_eq_mul_inv]
        rw [spatialWeight_symm, hsin, hdiv, mul_comm (z.2 j) (z.2 i)]
        ring
      rw [hflip]
      have hdouble :
          -(∑ i : Fin N, ∑ j : Fin N,
              -(spatialWeight N x i j / (ω j - ω i) *
                Real.sqrt (z.2 i * z.2 j) * (z.2 j - z.2 i) * Real.sin (z.1 j - z.1 i) *
                  v.1 i)) +
            (∑ a : Fin N, ∑ b : Fin N,
              (spatialWeight N x a b / (ω b - ω a)) *
                Real.sqrt (z.2 a * z.2 b) * (z.2 b - z.2 a) * Real.sin (z.1 b - z.1 a) *
                  v.1 a) =
          2 * ∑ i : Fin N, ∑ j : Fin N,
            spatialWeight N x i j / (ω j - ω i) *
              Real.sqrt (z.2 i * z.2 j) * (z.2 j - z.2 i) * Real.sin (z.1 j - z.1 i) *
                v.1 i := by
        simp only [Finset.sum_neg_distrib, neg_neg]
        ring
      rw [hdouble]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hact :
        (∑ i : Fin N,
          ((K / (N : ℝ)) * ∑ j : Fin N,
            (2 * Real.sqrt (z.2 i * z.2 j) - Real.sqrt (z.2 j / z.2 i) * (z.2 j - z.2 i)) *
              spatialWeight N x i j * Real.cos (z.1 j - z.1 i) / (ω j - ω i)) * v.2 i) =
        -(K / (N : ℝ)) * ∑ a : Fin N, ∑ b : Fin N,
          (spatialWeight N x a b / (ω b - ω a)) *
            ((((1 / 2) * Real.sqrt (z.2 b / z.2 a) * (z.2 b - z.2 a) -
                Real.sqrt (z.2 a * z.2 b)) * Real.cos (z.1 b - z.1 a)) * v.2 a +
              (((1 / 2) * Real.sqrt (z.2 a / z.2 b) * (z.2 b - z.2 a) +
                Real.sqrt (z.2 b * z.2 a)) * Real.cos (z.1 b - z.1 a)) * v.2 b) := by
      have hsplit :
          (∑ a : Fin N, ∑ b : Fin N,
            (spatialWeight N x a b / (ω b - ω a)) *
              ((((1 / 2) * Real.sqrt (z.2 b / z.2 a) * (z.2 b - z.2 a) -
                  Real.sqrt (z.2 a * z.2 b)) * Real.cos (z.1 b - z.1 a)) * v.2 a +
                (((1 / 2) * Real.sqrt (z.2 a / z.2 b) * (z.2 b - z.2 a) +
                  Real.sqrt (z.2 b * z.2 a)) * Real.cos (z.1 b - z.1 a)) * v.2 b)) =
          (∑ a : Fin N, ∑ b : Fin N,
            (spatialWeight N x a b / (ω b - ω a)) *
              (((1 / 2) * Real.sqrt (z.2 b / z.2 a) * (z.2 b - z.2 a) -
                Real.sqrt (z.2 a * z.2 b)) * Real.cos (z.1 b - z.1 a)) * v.2 a) +
          (∑ a : Fin N, ∑ b : Fin N,
            (spatialWeight N x a b / (ω b - ω a)) *
              (((1 / 2) * Real.sqrt (z.2 a / z.2 b) * (z.2 b - z.2 a) +
                Real.sqrt (z.2 b * z.2 a)) * Real.cos (z.1 b - z.1 a)) * v.2 b) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hsplit, mul_add]
      conv_rhs =>
        arg 2
        arg 2
        rw [Finset.sum_comm]
      rw [← mul_add, ← Finset.sum_add_distrib]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcos : Real.cos (z.1 i - z.1 j) = Real.cos (z.1 j - z.1 i) := by
        rw [← Real.cos_neg]
        congr 1
        ring
      have hdiv : (ω i - ω j)⁻¹ = -((ω j - ω i)⁻¹) := by
        have hsub : ω i - ω j = -(ω j - ω i) := by ring
        rw [hsub, inv_neg]
      simp only [div_eq_mul_inv]
      rw [spatialWeight_symm N x j i, hcos, hdiv]
      ring
    rw [htheta, hact, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring

/-- Homological equation $\{H_0, \Gamma V\} = V$ on the positive action orthant under pairwise
non-resonant frequencies $\omega_i \neq \omega_j$ ($i \neq j$), showing the resonant part
$\mathcal{R}V = 0$ (`CarlettiEtAl.tex:157-160`). -/
theorem vittotOperator_pseudoinversePotential {ω : ConfigSpace N}
    (hω : NonResonantFrequencies N ω) (K : ℝ) (x : ConfigSpace N)
    {z : PhaseSpace N} (hz : PositiveAction N z.2) :
    vittotOperator N ω (pseudoinversePotential N K ω x) z =
      interactionPotential N K x z := by
  rw [vittotOperator_def,
    poissonBracket_of_hasFDerivAt_coords N (hasFDerivAt_freeHamiltonian N ω z)
      (hasFDerivAt_pseudoinversePotential N K ω x hz)]
  simp only [zero_mul, zero_sub, pseudoinvThetaCoeff, neg_mul,
    Finset.sum_neg_distrib, interactionPotential_def]
  have hterm :
      (∑ k : Fin N,
        ω k * (2 * (K / (N : ℝ)) * ∑ j : Fin N,
          Real.sqrt (z.2 k * z.2 j) * (z.2 j - z.2 k) * spatialWeight N x k j *
            Real.sin (z.1 j - z.1 k) / (ω j - ω k))) =
      -(K / (N : ℝ)) * ∑ k : Fin N, ∑ j : Fin N,
        Real.sqrt (z.2 k * z.2 j) * (z.2 j - z.2 k) * spatialWeight N x k j *
          Real.sin (z.1 j - z.1 k) := by
    have hsplit :
        (∑ k : Fin N,
          ω k * (2 * (K / (N : ℝ)) * ∑ j : Fin N,
            Real.sqrt (z.2 k * z.2 j) * (z.2 j - z.2 k) * spatialWeight N x k j *
              Real.sin (z.1 j - z.1 k) / (ω j - ω k))) =
        (K / (N : ℝ)) *
          ((∑ k : Fin N, ∑ j : Fin N,
              ω k * Real.sqrt (z.2 k * z.2 j) * (z.2 j - z.2 k) * spatialWeight N x k j *
                Real.sin (z.1 j - z.1 k) / (ω j - ω k)) +
            (∑ k : Fin N, ∑ j : Fin N,
              ω k * Real.sqrt (z.2 k * z.2 j) * (z.2 j - z.2 k) * spatialWeight N x k j *
                Real.sin (z.1 j - z.1 k) / (ω j - ω k))) := by
      have h2 : ∀ k : Fin N,
          ω k * (2 * (K / (N : ℝ)) * ∑ j : Fin N,
            Real.sqrt (z.2 k * z.2 j) * (z.2 j - z.2 k) * spatialWeight N x k j *
              Real.sin (z.1 j - z.1 k) / (ω j - ω k)) =
          (K / (N : ℝ)) * (∑ j : Fin N,
            ω k * Real.sqrt (z.2 k * z.2 j) * (z.2 j - z.2 k) * spatialWeight N x k j *
              Real.sin (z.1 j - z.1 k) / (ω j - ω k)) +
          (K / (N : ℝ)) * (∑ j : Fin N,
            ω k * Real.sqrt (z.2 k * z.2 j) * (z.2 j - z.2 k) * spatialWeight N x k j *
              Real.sin (z.1 j - z.1 k) / (ω j - ω k)) := fun k ↦ by
        simp only [Finset.mul_sum]
        rw [← two_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp_rw [h2]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← mul_add]
    rw [hsplit]
    conv_lhs =>
      arg 2
      arg 2
      rw [Finset.sum_comm]
    have hswap :
        (∑ k : Fin N, ∑ j : Fin N,
          ω j * Real.sqrt (z.2 j * z.2 k) * (z.2 k - z.2 j) * spatialWeight N x j k *
            Real.sin (z.1 k - z.1 j) / (ω k - ω j)) =
        (∑ k : Fin N, ∑ j : Fin N,
          -(ω j * Real.sqrt (z.2 k * z.2 j) * (z.2 j - z.2 k) * spatialWeight N x k j *
            Real.sin (z.1 j - z.1 k) / (ω j - ω k))) := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hsin : Real.sin (z.1 k - z.1 j) = -Real.sin (z.1 j - z.1 k) := by
        rw [← Real.sin_neg]
        congr 1
        ring
      have hdiv : (ω k - ω j)⁻¹ = -((ω j - ω k)⁻¹) := by
        have hsub : ω k - ω j = -(ω j - ω k) := by ring
        rw [hsub, inv_neg]
      simp only [div_eq_mul_inv]
      rw [spatialWeight_symm N x j k, hsin, hdiv, mul_comm (z.2 j) (z.2 k)]
      ring
    rw [hswap, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj
      simp
    · have hne : ω j - ω k ≠ 0 := sub_ne_zero.mpr (Ne.symm (hω k j hkj))
      have hcomb :
          ω k * Real.sqrt (z.2 k * z.2 j) * (z.2 j - z.2 k) * spatialWeight N x k j *
              Real.sin (z.1 j - z.1 k) / (ω j - ω k) +
            -(ω j * Real.sqrt (z.2 k * z.2 j) * (z.2 j - z.2 k) * spatialWeight N x k j *
              Real.sin (z.1 j - z.1 k) / (ω j - ω k)) =
          -(Real.sqrt (z.2 k * z.2 j) * (z.2 j - z.2 k) * spatialWeight N x k j *
            Real.sin (z.1 j - z.1 k)) := by
        field_simp [hne]
        ring
      rw [hcomb]
      ring
  have hneg : ∀ a b : ℝ, a = b → -(-a) = b := fun a b h ↦ by linarith
  have hterm' :
      -(∑ k : Fin N,
        ω k * -(2 * (K / (N : ℝ)) * ∑ j : Fin N,
          Real.sqrt (z.2 k * z.2 j) * (z.2 j - z.2 k) * spatialWeight N x k j *
            Real.sin (z.1 j - z.1 k) / (ω j - ω k))) =
      -(K / (N : ℝ) * ∑ k : Fin N, ∑ j : Fin N,
        Real.sqrt (z.2 k * z.2 j) * (z.2 j - z.2 k) * spatialWeight N x k j *
          Real.sin (z.1 j - z.1 k)) := by
    have hs :
        (∑ k : Fin N,
          ω k * -(2 * (K / (N : ℝ)) * ∑ j : Fin N,
            Real.sqrt (z.2 k * z.2 j) * (z.2 j - z.2 k) * spatialWeight N x k j *
              Real.sin (z.1 j - z.1 k) / (ω j - ω k))) =
        -(∑ k : Fin N,
          ω k * (2 * (K / (N : ℝ)) * ∑ j : Fin N,
            Real.sqrt (z.2 k * z.2 j) * (z.2 j - z.2 k) * spatialWeight N x k j *
              Real.sin (z.1 j - z.1 k) / (ω j - ω k))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hs]
    have hterm_eq :
        (∑ k : Fin N,
          ω k * (2 * (K / (N : ℝ)) * ∑ j : Fin N,
            Real.sqrt (z.2 k * z.2 j) * (z.2 j - z.2 k) * spatialWeight N x k j *
              Real.sin (z.1 j - z.1 k) / (ω j - ω k))) =
        -(K / (N : ℝ) * ∑ k : Fin N, ∑ j : Fin N,
          Real.sqrt (z.2 k * z.2 j) * (z.2 j - z.2 k) * spatialWeight N x k j *
            Real.sin (z.1 j - z.1 k)) := by
      simpa [neg_mul] using hterm
    exact hneg _ _ hterm_eq
  exact hterm'

private noncomputable def firstOrderControlFormula (K : ℝ) (ω x : ConfigSpace N)
    (z : PhaseSpace N) : ℝ :=
  -(1 / 2 : ℝ) * ∑ k : Fin N,
    (pseudoinvThetaCoeff N K ω x z k * potentialActionCoeff N K x z k -
      pseudoinvActionCoeff N K ω x z k * potentialThetaCoeff N K x z k)

private lemma firstOrderControlHamiltonian_eq_formula (K : ℝ) (ω x : ConfigSpace N)
    {z : PhaseSpace N} (hz : PositiveAction N z.2) :
    firstOrderControlHamiltonian N K ω x z =
      firstOrderControlFormula N K ω x z := by
  rw [firstOrderControlHamiltonian_def, firstOrderControlFormula]
  have hnegG :
      HasFDerivAt (fun w ↦ -pseudoinversePotential N K ω x w)
        (∑ i : Fin N, (-pseudoinvThetaCoeff N K ω x z i) • thetaCoord N i +
          ∑ i : Fin N, (-pseudoinvActionCoeff N K ω x z i) • actionCoord N i) z := by
    have h1 := (hasFDerivAt_pseudoinversePotential N K ω x hz).neg
    refine h1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [Finset.sum_neg_distrib]
    ring
  have hV :
      HasFDerivAt (interactionPotential N K x)
        (∑ i : Fin N, potentialThetaCoeff N K x z i • thetaCoord N i +
          ∑ i : Fin N, potentialActionCoeff N K x z i • actionCoord N i) z := by
    have h1 := hasFDerivAt_interactionPotential N K x hz
    refine h1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [potentialThetaCoeff, potentialActionCoeff, hamiltonianActionRHS_def]
  rw [poissonBracket_of_hasFDerivAt_coords N hnegG hV]
  have hsum :
      (∑ k : Fin N,
        ((-pseudoinvThetaCoeff N K ω x z k) * potentialActionCoeff N K x z k -
          (-pseudoinvActionCoeff N K ω x z k) * potentialThetaCoeff N K x z k)) =
      -(∑ k : Fin N,
        (pseudoinvThetaCoeff N K ω x z k * potentialActionCoeff N K x z k -
          pseudoinvActionCoeff N K ω x z k * potentialThetaCoeff N K x z k)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum]
  ring

private lemma positiveAction_mem_nhds {z : PhaseSpace N} (hz : PositiveAction N z.2) :
    {w : PhaseSpace N | PositiveAction N w.2} ∈ nhds z := by
  have hopen : IsOpen {w : PhaseSpace N | PositiveAction N w.2} := by
    have heq : {w : PhaseSpace N | PositiveAction N w.2} =
        ⋂ i : Fin N, {w : PhaseSpace N | 0 < w.2 i} := by
      ext w
      simp [positiveAction_iff]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ by
      have hcont : Continuous (fun w : PhaseSpace N ↦ w.2 i) := by
        have h : (fun w : PhaseSpace N ↦ w.2 i) = actionCoord N i := by
          ext w
          simp
        rw [h]
        exact (actionCoord N i).continuous
      exact isOpen_lt continuous_const hcont
  exact hopen.mem_nhds hz

private lemma hasFDerivAt_firstOrderControlFormula_at_uniformTorus
    (K : ℝ) (ω x : ConfigSpace N) {c : ℝ} (hc : 0 < c)
    {z : PhaseSpace N} (hz : z ∈ uniformActionTorus N c) :
    HasFDerivAt (firstOrderControlFormula N K ω x)
      ((2 * c ^ 2 * (K / (N : ℝ)) ^ 2) •
        ∑ k : Fin N,
          ((∑ j : Fin N, spatialWeight N x k j * Real.sin (z.1 j - z.1 k)) •
              ∑ l : Fin N, (spatialWeight N x k l * Real.sin (z.1 l - z.1 k) / (ω l - ω k)) •
                (actionCoord N l - actionCoord N k) +
            (∑ j : Fin N, spatialWeight N x k j * Real.cos (z.1 j - z.1 k) / (ω j - ω k)) •
              ∑ l : Fin N, (spatialWeight N x k l * Real.cos (z.1 l - z.1 k)) •
                (actionCoord N l - actionCoord N k))) z := by
  have hzc : ∀ i : Fin N, z.2 i = c := (mem_uniformActionTorus_iff N c z).mp hz
  have hpos : ∀ i : Fin N, 0 < z.2 i := fun i ↦ by
    rw [hzc i]
    exact hc
  have hDiff_BV : ∀ k : Fin N, DifferentiableAt ℝ (fun w ↦ potentialActionCoeff N K x w k) z := by
    intro k
    have hfn : (fun w ↦ potentialActionCoeff N K x w k) = fun w ↦
        (K / (N : ℝ)) * ∑ j ∈ (Finset.univ : Finset (Fin N)),
          (2 * Real.sqrt (w.2 k * w.2 j) * spatialWeight N x k j * Real.sin (w.1 j - w.1 k) -
            Real.sqrt (w.2 j / w.2 k) * (w.2 j - w.2 k) * spatialWeight N x k j *
              Real.sin (w.1 j - w.1 k)) := rfl
    rw [hfn]
    refine DifferentiableAt.const_mul ?_ _
    refine DifferentiableAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun j _ ↦ ?_
    have hmul : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ w.2 k * w.2 j) z :=
      (hasFDerivAt_actionCoord_local N k z).differentiableAt.mul
        (hasFDerivAt_actionCoord_local N j z).differentiableAt
    have hdiv : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ w.2 j / w.2 k) z := by
      have hinv : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ (w.2 k)⁻¹) z :=
        DifferentiableAt.inv (hasFDerivAt_actionCoord_local N k z).differentiableAt (hpos k).ne'
      exact (hasFDerivAt_actionCoord_local N j z).differentiableAt.mul hinv
    have hsin : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ Real.sin (w.1 j - w.1 k)) z :=
      ((Real.hasDerivAt_sin _).comp_hasFDerivAt z
        ((hasFDerivAt_thetaCoord_local N j z).sub
          (hasFDerivAt_thetaCoord_local N k z))).differentiableAt
    have h1 : DifferentiableAt ℝ
        (fun w : PhaseSpace N ↦ 2 * Real.sqrt (w.2 k * w.2 j) *
          spatialWeight N x k j * Real.sin (w.1 j - w.1 k)) z :=
      (((hmul.sqrt (mul_pos (hpos k) (hpos j)).ne').const_mul 2).mul_const _).mul hsin
    have h2 : DifferentiableAt ℝ
        (fun w : PhaseSpace N ↦ Real.sqrt (w.2 j / w.2 k) * (w.2 j - w.2 k) *
          spatialWeight N x k j * Real.sin (w.1 j - w.1 k)) z :=
      ((((hdiv.sqrt (div_pos (hpos j) (hpos k)).ne').mul
        ((hasFDerivAt_actionCoord_local N j z).sub
          (hasFDerivAt_actionCoord_local N k z)).differentiableAt).mul_const _).mul hsin)
    exact h1.sub h2
  have hDiff_BG : ∀ k : Fin N,
      DifferentiableAt ℝ (fun w ↦ pseudoinvActionCoeff N K ω x w k) z := by
    intro k
    have hfn : (fun w ↦ pseudoinvActionCoeff N K ω x w k) = fun w ↦
        (K / (N : ℝ)) * ∑ j ∈ (Finset.univ : Finset (Fin N)),
          (2 * Real.sqrt (w.2 k * w.2 j) - Real.sqrt (w.2 j / w.2 k) * (w.2 j - w.2 k)) *
            spatialWeight N x k j * Real.cos (w.1 j - w.1 k) / (ω j - ω k) := rfl
    rw [hfn]
    refine DifferentiableAt.const_mul ?_ _
    refine DifferentiableAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun j _ ↦ ?_
    have hmul : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ w.2 k * w.2 j) z :=
      (hasFDerivAt_actionCoord_local N k z).differentiableAt.mul
        (hasFDerivAt_actionCoord_local N j z).differentiableAt
    have hdiv : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ w.2 j / w.2 k) z := by
      have hinv : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ (w.2 k)⁻¹) z :=
        DifferentiableAt.inv (hasFDerivAt_actionCoord_local N k z).differentiableAt (hpos k).ne'
      exact (hasFDerivAt_actionCoord_local N j z).differentiableAt.mul hinv
    have hcos : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ Real.cos (w.1 j - w.1 k)) z :=
      ((Real.hasDerivAt_cos _).comp_hasFDerivAt z
        ((hasFDerivAt_thetaCoord_local N j z).sub
          (hasFDerivAt_thetaCoord_local N k z))).differentiableAt
    exact ((((hmul.sqrt (mul_pos (hpos k) (hpos j)).ne').const_mul 2).sub
      ((hdiv.sqrt (div_pos (hpos j) (hpos k)).ne').mul
        ((hasFDerivAt_actionCoord_local N j z).sub
          (hasFDerivAt_actionCoord_local N k z)).differentiableAt)).mul_const
      (spatialWeight N x k j) |>.mul hcos).mul_const (ω j - ω k)⁻¹
  have hAV : ∀ k : Fin N,
      HasFDerivAt (fun w ↦ potentialThetaCoeff N K x w k)
        ((2 * (K / (N : ℝ)) * c) •
          ∑ l : Fin N, (spatialWeight N x k l * Real.cos (z.1 l - z.1 k)) •
            (actionCoord N l - actionCoord N k)) z := by
    intro k
    have hfn : (fun w ↦ potentialThetaCoeff N K x w k) = fun w ↦
        (2 * (K / (N : ℝ))) * ∑ l : Fin N,
          (Real.sqrt (w.2 k * w.2 l) * spatialWeight N x k l * Real.cos (w.1 l - w.1 k)) *
            (w.2 l - w.2 k) := by
      ext w
      simp only [potentialThetaCoeff, hamiltonianActionRHS_def, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hfn]
    have hterm_l : ∀ l : Fin N,
        HasFDerivAt
          (fun w : PhaseSpace N ↦
            (Real.sqrt (w.2 k * w.2 l) * spatialWeight N x k l * Real.cos (w.1 l - w.1 k)) *
              (w.2 l - w.2 k))
          ((c * spatialWeight N x k l * Real.cos (z.1 l - z.1 k)) •
            (actionCoord N l - actionCoord N k)) z := by
      intro l
      have hphi : DifferentiableAt ℝ (fun w : PhaseSpace N ↦
          Real.sqrt (w.2 k * w.2 l) * spatialWeight N x k l * Real.cos (w.1 l - w.1 k)) z := by
        have hmul : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ w.2 k * w.2 l) z :=
          (hasFDerivAt_actionCoord_local N k z).differentiableAt.mul
            (hasFDerivAt_actionCoord_local N l z).differentiableAt
        have hcos : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ Real.cos (w.1 l - w.1 k)) z :=
          ((Real.hasDerivAt_cos _).comp_hasFDerivAt z
            ((hasFDerivAt_thetaCoord_local N l z).sub
              (hasFDerivAt_thetaCoord_local N k z))).differentiableAt
        exact ((hmul.sqrt (mul_pos (hpos k) (hpos l)).ne').mul_const _).mul hcos
      have hdiff := (hasFDerivAt_actionCoord_local N l z).sub
        (hasFDerivAt_actionCoord_local N k z)
      have hprod := hphi.hasFDerivAt.mul hdiff
      refine hprod.congr_fderiv ?_
      have hzero : z.2 l - z.2 k = 0 := by rw [hzc l, hzc k, sub_self]
      have hsqrt : Real.sqrt (z.2 k * z.2 l) = c := by
        rw [hzc k, hzc l, ← sq, Real.sqrt_sq hc.le]
      simp only [Pi.sub_apply]
      rw [hzero, zero_smul, add_zero, hsqrt]
    have hsum := (HasFDerivAt.sum (u := Finset.univ) fun l _ ↦ hterm_l l).const_mul
      (2 * (K / (N : ℝ)))
    convert hsum.congr_fderiv ?_ using 1
    · ext w
      simp [Finset.sum_apply]
    · rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [smul_smul, smul_smul]
      congr 1
      ring
  have hAG : ∀ k : Fin N,
      HasFDerivAt (fun w ↦ pseudoinvThetaCoeff N K ω x w k)
        ((-2 * (K / (N : ℝ)) * c) •
          ∑ l : Fin N, (spatialWeight N x k l * Real.sin (z.1 l - z.1 k) / (ω l - ω k)) •
            (actionCoord N l - actionCoord N k)) z := by
    intro k
    have hfn : (fun w ↦ pseudoinvThetaCoeff N K ω x w k) = fun w ↦
        (-2 * (K / (N : ℝ))) * ∑ l : Fin N,
          (Real.sqrt (w.2 k * w.2 l) * spatialWeight N x k l *
            Real.sin (w.1 l - w.1 k) / (ω l - ω k)) * (w.2 l - w.2 k) := by
      ext w
      simp only [pseudoinvThetaCoeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hfn]
    have hterm_l : ∀ l : Fin N,
        HasFDerivAt
          (fun w : PhaseSpace N ↦
            (Real.sqrt (w.2 k * w.2 l) * spatialWeight N x k l *
              Real.sin (w.1 l - w.1 k) / (ω l - ω k)) * (w.2 l - w.2 k))
          ((c * spatialWeight N x k l * Real.sin (z.1 l - z.1 k) / (ω l - ω k)) •
            (actionCoord N l - actionCoord N k)) z := by
      intro l
      have hphi : DifferentiableAt ℝ (fun w : PhaseSpace N ↦
          Real.sqrt (w.2 k * w.2 l) * spatialWeight N x k l *
            Real.sin (w.1 l - w.1 k) / (ω l - ω k)) z := by
        have hmul : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ w.2 k * w.2 l) z :=
          (hasFDerivAt_actionCoord_local N k z).differentiableAt.mul
            (hasFDerivAt_actionCoord_local N l z).differentiableAt
        have hsin : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ Real.sin (w.1 l - w.1 k)) z :=
          ((Real.hasDerivAt_sin _).comp_hasFDerivAt z
            ((hasFDerivAt_thetaCoord_local N l z).sub
              (hasFDerivAt_thetaCoord_local N k z))).differentiableAt
        exact (((hmul.sqrt (mul_pos (hpos k) (hpos l)).ne').mul_const _).mul hsin).mul_const
          (ω l - ω k)⁻¹
      have hdiff := (hasFDerivAt_actionCoord_local N l z).sub
        (hasFDerivAt_actionCoord_local N k z)
      have hprod := hphi.hasFDerivAt.mul hdiff
      refine hprod.congr_fderiv ?_
      have hzero : z.2 l - z.2 k = 0 := by rw [hzc l, hzc k, sub_self]
      have hsqrt : Real.sqrt (z.2 k * z.2 l) = c := by
        rw [hzc k, hzc l, ← sq, Real.sqrt_sq hc.le]
      simp only [Pi.sub_apply]
      rw [hzero, zero_smul, add_zero, hsqrt]
    have hsum := (HasFDerivAt.sum (u := Finset.univ) fun l _ ↦ hterm_l l).const_mul
      (-2 * (K / (N : ℝ)))
    convert hsum.congr_fderiv ?_ using 1
    · ext w
      simp [Finset.sum_apply]
    · rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [smul_smul, smul_smul]
      congr 1
      ring
  have hAV_zero : ∀ k : Fin N, potentialThetaCoeff N K x z k = 0 := fun k ↦ by
    simp [potentialThetaCoeff, hamiltonianActionRHS_def, hzc]
  have hAG_zero : ∀ k : Fin N, pseudoinvThetaCoeff N K ω x z k = 0 := fun k ↦ by
    simp [pseudoinvThetaCoeff, hzc]
  have hBV_val : ∀ k : Fin N, potentialActionCoeff N K x z k =
      2 * (K / (N : ℝ)) * c * ∑ j : Fin N, spatialWeight N x k j * Real.sin (z.1 j - z.1 k) := by
    intro k
    have hsqrt : Real.sqrt (c ^ 2) = c := Real.sqrt_sq hc.le
    simp only [potentialActionCoeff, hzc, sub_self, mul_zero, zero_mul, sub_zero]
    rw [← sq, hsqrt, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hBG_val : ∀ k : Fin N, pseudoinvActionCoeff N K ω x z k =
      2 * (K / (N : ℝ)) * c *
        ∑ j : Fin N, spatialWeight N x k j * Real.cos (z.1 j - z.1 k) / (ω j - ω k) := by
    intro k
    have hsqrt : Real.sqrt (c ^ 2) = c := Real.sqrt_sq hc.le
    simp only [pseudoinvActionCoeff, hzc, sub_self, mul_zero, sub_zero]
    rw [← sq, hsqrt, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hterm : ∀ k : Fin N,
      HasFDerivAt (fun w ↦ pseudoinvThetaCoeff N K ω x w k * potentialActionCoeff N K x w k -
        pseudoinvActionCoeff N K ω x w k * potentialThetaCoeff N K x w k)
      ((-4 * c ^ 2 * (K / (N : ℝ)) ^ 2) •
        ((∑ j : Fin N, spatialWeight N x k j * Real.sin (z.1 j - z.1 k)) •
            ∑ l : Fin N, (spatialWeight N x k l * Real.sin (z.1 l - z.1 k) / (ω l - ω k)) •
              (actionCoord N l - actionCoord N k) +
          (∑ j : Fin N, spatialWeight N x k j * Real.cos (z.1 j - z.1 k) / (ω j - ω k)) •
            ∑ l : Fin N, (spatialWeight N x k l * Real.cos (z.1 l - z.1 k)) •
              (actionCoord N l - actionCoord N k))) z := by
    intro k
    have h1 := ((hAG k).mul (hDiff_BV k).hasFDerivAt).sub ((hDiff_BG k).hasFDerivAt.mul (hAV k))
    refine h1.congr_fderiv ?_
    rw [hAG_zero k, hAV_zero k, zero_smul, zero_add, zero_smul, add_zero, hBV_val k, hBG_val k]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, sub_apply, smul_apply, sum_apply, actionCoord_apply, smul_eq_mul]
    ring
  have hfull_base := (HasFDerivAt.sum (u := Finset.univ) fun k _ ↦ hterm k).const_mul (-(1 / 2 : ℝ))
  have hfull : HasFDerivAt (firstOrderControlFormula N K ω x)
      ((-(1 / 2 : ℝ)) • ∑ k ∈ Finset.univ,
        (-4 * c ^ 2 * (K / (N : ℝ)) ^ 2) •
          ((∑ j : Fin N, spatialWeight N x k j * Real.sin (z.1 j - z.1 k)) •
              ∑ l : Fin N, (spatialWeight N x k l * Real.sin (z.1 l - z.1 k) / (ω l - ω k)) •
                (actionCoord N l - actionCoord N k) +
            (∑ j : Fin N, spatialWeight N x k j * Real.cos (z.1 j - z.1 k) / (ω j - ω k)) •
              ∑ l : Fin N, (spatialWeight N x k l * Real.cos (z.1 l - z.1 k)) •
                (actionCoord N l - actionCoord N k))) z := by
    refine hfull_base.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
    ext w
    simp [firstOrderControlFormula, Finset.sum_apply]
  refine hfull.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, sub_apply, smul_apply, sum_apply, actionCoord_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma hasFDerivAt_firstOrderControlHamiltonian_at_uniformTorus
    (K : ℝ) (ω x : ConfigSpace N) {c : ℝ} (hc : 0 < c)
    {z : PhaseSpace N} (hz : z ∈ uniformActionTorus N c) :
    HasFDerivAt (firstOrderControlHamiltonian N K ω x)
      (∑ i : Fin N, (0 : ℝ) • thetaCoord N i +
        ∑ i : Fin N,
          ((2 * c) ^ 2 * (2 * phaseControlTerm N ω K x z.1 i)) • actionCoord N i) z := by
  have hzc : ∀ i : Fin N, z.2 i = c := (mem_uniformActionTorus_iff N c z).mp hz
  have hpos : PositiveAction N z.2 := (positiveAction_iff N z.2).mpr fun i ↦ by
    rw [hzc i]
    exact hc
  have hev : firstOrderControlHamiltonian N K ω x =ᶠ[nhds z]
      firstOrderControlFormula N K ω x := by
    filter_upwards [positiveAction_mem_nhds N hpos] with w hw
    exact firstOrderControlHamiltonian_eq_formula N K ω x hw
  have hf :=
    (hasFDerivAt_firstOrderControlFormula_at_uniformTorus N K ω x hc hz).congr_of_eventuallyEq hev
  refine hf.congr_fderiv ?_
  simp only [zero_smul, Finset.sum_const_zero, zero_add]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, smul_apply, sum_apply, actionCoord_apply, smul_eq_mul, phaseControlTerm_def,
    spatialWeight_def]
  have hrhs :
      (∑ i : Fin N,
        ((2 * c) ^ 2 * (2 * (-(K ^ 2 / (4 * (N : ℝ) ^ 2)) *
          ((∑ j : Fin N, Real.cos (x j - x i) * Real.cos (z.1 j - z.1 i)) *
              (∑ l : Fin N,
                (1 / (ω l - ω i)) * Real.cos (x l - x i) * Real.cos (z.1 l - z.1 i)) +
            (∑ j : Fin N,
                (1 / (ω j - ω i)) * Real.cos (x j - x i) * Real.sin (z.1 j - z.1 i)) *
              (∑ l : Fin N, Real.cos (x l - x i) * Real.sin (z.1 l - z.1 i)) -
            ∑ l : Fin N,
              (Real.cos (x l - x i) * Real.cos (z.1 i - z.1 l) *
                  (∑ j : Fin N,
                    (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (z.1 j - z.1 l)) +
                (1 / (ω i - ω l)) * Real.cos (x l - x i) * Real.sin (z.1 i - z.1 l) *
                  (∑ j : Fin N, Real.cos (x l - x j) * Real.sin (z.1 j - z.1 l))))))) * v.2 i) =
      2 * c ^ 2 * (K / (N : ℝ)) ^ 2 *
        ∑ k : Fin N,
          ((∑ j : Fin N, Real.cos (x j - x k) * Real.sin (z.1 j - z.1 k)) *
              ∑ l : Fin N, (Real.cos (x l - x k) * Real.sin (z.1 l - z.1 k) / (ω l - ω k)) *
                (v.2 l - v.2 k) +
            (∑ j : Fin N, Real.cos (x j - x k) * Real.cos (z.1 j - z.1 k) / (ω j - ω k)) *
              ∑ l : Fin N, (Real.cos (x l - x k) * Real.cos (z.1 l - z.1 k)) *
                (v.2 l - v.2 k)) := by
    have hpref : ∀ i : Fin N,
        (2 * c) ^ 2 * (2 * (-(K ^ 2 / (4 * (N : ℝ) ^ 2)) *
          ((∑ j : Fin N, Real.cos (x j - x i) * Real.cos (z.1 j - z.1 i)) *
              (∑ l : Fin N,
                (1 / (ω l - ω i)) * Real.cos (x l - x i) * Real.cos (z.1 l - z.1 i)) +
            (∑ j : Fin N,
                (1 / (ω j - ω i)) * Real.cos (x j - x i) * Real.sin (z.1 j - z.1 i)) *
              (∑ l : Fin N, Real.cos (x l - x i) * Real.sin (z.1 l - z.1 i)) -
            ∑ l : Fin N,
              (Real.cos (x l - x i) * Real.cos (z.1 i - z.1 l) *
                  (∑ j : Fin N,
                    (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (z.1 j - z.1 l)) +
                (1 / (ω i - ω l)) * Real.cos (x l - x i) * Real.sin (z.1 i - z.1 l) *
                  (∑ j : Fin N, Real.cos (x l - x j) * Real.sin (z.1 j - z.1 l)))))) * v.2 i =
        (2 * c ^ 2 * (K / (N : ℝ)) ^ 2) *
          (-((∑ j : Fin N, Real.cos (x j - x i) * Real.cos (z.1 j - z.1 i)) *
              (∑ l : Fin N, (1 / (ω l - ω i)) * Real.cos (x l - x i) * Real.cos (z.1 l - z.1 i)) *
              v.2 i) -
            ((∑ j : Fin N,
                (1 / (ω j - ω i)) * Real.cos (x j - x i) * Real.sin (z.1 j - z.1 i)) *
              (∑ l : Fin N, Real.cos (x l - x i) * Real.sin (z.1 l - z.1 i)) * v.2 i) +
            ∑ l : Fin N,
              (Real.cos (x l - x i) * Real.cos (z.1 i - z.1 l) *
                  (∑ j : Fin N,
                    (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (z.1 j - z.1 l)) *
                  v.2 i +
                (1 / (ω i - ω l)) * Real.cos (x l - x i) * Real.sin (z.1 i - z.1 l) *
                  (∑ j : Fin N, Real.cos (x l - x j) * Real.sin (z.1 j - z.1 l)) * v.2 i)) := by
      intro i
      have hl :
          (∑ l : Fin N,
            (Real.cos (x l - x i) * Real.cos (z.1 i - z.1 l) *
                (∑ j : Fin N, (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (z.1 j - z.1 l)) +
              (1 / (ω i - ω l)) * Real.cos (x l - x i) * Real.sin (z.1 i - z.1 l) *
                (∑ j : Fin N, Real.cos (x l - x j) * Real.sin (z.1 j - z.1 l)))) * v.2 i =
          ∑ l : Fin N,
            (Real.cos (x l - x i) * Real.cos (z.1 i - z.1 l) *
                (∑ j : Fin N, (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (z.1 j - z.1 l)) *
                v.2 i +
              (1 / (ω i - ω l)) * Real.cos (x l - x i) * Real.sin (z.1 i - z.1 l) *
                (∑ j : Fin N, Real.cos (x l - x j) * Real.sin (z.1 j - z.1 l)) * v.2 i) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      calc
        (2 * c) ^ 2 * (2 * (-(K ^ 2 / (4 * (N : ℝ) ^ 2)) *
          ((∑ j : Fin N, Real.cos (x j - x i) * Real.cos (z.1 j - z.1 i)) *
              (∑ l : Fin N, (1 / (ω l - ω i)) * Real.cos (x l - x i) * Real.cos (z.1 l - z.1 i)) +
            (∑ j : Fin N, (1 / (ω j - ω i)) * Real.cos (x j - x i) * Real.sin (z.1 j - z.1 i)) *
              (∑ l : Fin N, Real.cos (x l - x i) * Real.sin (z.1 l - z.1 i)) -
            ∑ l : Fin N,
              (Real.cos (x l - x i) * Real.cos (z.1 i - z.1 l) *
                  (∑ j : Fin N,
                    (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (z.1 j - z.1 l)) +
                (1 / (ω i - ω l)) * Real.cos (x l - x i) * Real.sin (z.1 i - z.1 l) *
                  (∑ j : Fin N, Real.cos (x l - x j) * Real.sin (z.1 j - z.1 l)))))) * v.2 i
          = (2 * c ^ 2 * (K / (N : ℝ)) ^ 2) *
              (-((∑ j : Fin N, Real.cos (x j - x i) * Real.cos (z.1 j - z.1 i)) *
                  (∑ l : Fin N,
                    (1 / (ω l - ω i)) * Real.cos (x l - x i) * Real.cos (z.1 l - z.1 i)) *
                  v.2 i) -
                ((∑ j : Fin N,
                    (1 / (ω j - ω i)) * Real.cos (x j - x i) * Real.sin (z.1 j - z.1 i)) *
                  (∑ l : Fin N, Real.cos (x l - x i) * Real.sin (z.1 l - z.1 i)) * v.2 i) +
                (∑ l : Fin N,
                  (Real.cos (x l - x i) * Real.cos (z.1 i - z.1 l) *
                      (∑ j : Fin N,
                        (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (z.1 j - z.1 l)) +
                    (1 / (ω i - ω l)) * Real.cos (x l - x i) * Real.sin (z.1 i - z.1 l) *
                      (∑ j : Fin N, Real.cos (x l - x j) * Real.sin (z.1 j - z.1 l)))) *
                  v.2 i) := by
              ring
        _ = _ := by rw [hl]
    simp_rw [hpref, ← Finset.mul_sum]
    congr 1
    have hrhs_split :
        (∑ k : Fin N,
          ((∑ j : Fin N, Real.cos (x j - x k) * Real.sin (z.1 j - z.1 k)) *
              ∑ l : Fin N, (Real.cos (x l - x k) * Real.sin (z.1 l - z.1 k) / (ω l - ω k)) *
                (v.2 l - v.2 k) +
            (∑ j : Fin N, Real.cos (x j - x k) * Real.cos (z.1 j - z.1 k) / (ω j - ω k)) *
              ∑ l : Fin N, (Real.cos (x l - x k) * Real.cos (z.1 l - z.1 k)) *
                (v.2 l - v.2 k))) =
        ((∑ k : Fin N,
          ((∑ j : Fin N, Real.cos (x j - x k) * Real.sin (z.1 j - z.1 k)) *
            ∑ l : Fin N, (Real.cos (x l - x k) * Real.sin (z.1 l - z.1 k) / (ω l - ω k)) *
              v.2 l)) -
        (∑ k : Fin N,
          ((∑ j : Fin N, Real.cos (x j - x k) * Real.sin (z.1 j - z.1 k)) *
            ∑ l : Fin N, (Real.cos (x l - x k) * Real.sin (z.1 l - z.1 k) / (ω l - ω k)) *
              v.2 k))) +
        ((∑ k : Fin N,
          ((∑ j : Fin N, Real.cos (x j - x k) * Real.cos (z.1 j - z.1 k) / (ω j - ω k)) *
            ∑ l : Fin N, (Real.cos (x l - x k) * Real.cos (z.1 l - z.1 k)) * v.2 l)) -
          (∑ k : Fin N,
            ((∑ j : Fin N, Real.cos (x j - x k) * Real.cos (z.1 j - z.1 k) / (ω j - ω k)) *
              ∑ l : Fin N, (Real.cos (x l - x k) * Real.cos (z.1 l - z.1 k)) * v.2 k))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hrhs_split]
    have hcos_part :
        -(∑ i : Fin N,
          (∑ j : Fin N, Real.cos (x j - x i) * Real.cos (z.1 j - z.1 i)) *
            (∑ l : Fin N, (1 / (ω l - ω i)) * Real.cos (x l - x i) * Real.cos (z.1 l - z.1 i)) *
            v.2 i) +
        (∑ i : Fin N, ∑ l : Fin N,
          Real.cos (x l - x i) * Real.cos (z.1 i - z.1 l) *
            (∑ j : Fin N, (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (z.1 j - z.1 l)) *
            v.2 i) =
        (∑ k : Fin N,
          (∑ j : Fin N, Real.cos (x j - x k) * Real.cos (z.1 j - z.1 k) / (ω j - ω k)) *
            ∑ l : Fin N, (Real.cos (x l - x k) * Real.cos (z.1 l - z.1 k)) * v.2 l) -
          (∑ k : Fin N,
            (∑ j : Fin N, Real.cos (x j - x k) * Real.cos (z.1 j - z.1 k) / (ω j - ω k)) *
              ∑ l : Fin N, (Real.cos (x l - x k) * Real.cos (z.1 l - z.1 k)) * v.2 k) := by
      have h1 :
          (∑ i : Fin N,
            (∑ j : Fin N, Real.cos (x j - x i) * Real.cos (z.1 j - z.1 i)) *
              (∑ l : Fin N, (1 / (ω l - ω i)) * Real.cos (x l - x i) * Real.cos (z.1 l - z.1 i)) *
              v.2 i) =
          ∑ k : Fin N,
            (∑ j : Fin N, Real.cos (x j - x k) * Real.cos (z.1 j - z.1 k) / (ω j - ω k)) *
              ∑ l : Fin N, (Real.cos (x l - x k) * Real.cos (z.1 l - z.1 k)) * v.2 k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsum_j :
            (∑ l : Fin N, (1 / (ω l - ω k)) * Real.cos (x l - x k) * Real.cos (z.1 l - z.1 k)) =
            ∑ j : Fin N, Real.cos (x j - x k) * Real.cos (z.1 j - z.1 k) / (ω j - ω k) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hsum_j, ← Finset.sum_mul, mul_comm (∑ j : Fin N, Real.cos (x j - x k) *
          Real.cos (z.1 j - z.1 k))]
        ring
      have h2 :
          (∑ i : Fin N, ∑ l : Fin N,
            Real.cos (x l - x i) * Real.cos (z.1 i - z.1 l) *
              (∑ j : Fin N, (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (z.1 j - z.1 l)) *
              v.2 i) =
          ∑ k : Fin N,
            (∑ j : Fin N, Real.cos (x j - x k) * Real.cos (z.1 j - z.1 k) / (ω j - ω k)) *
              ∑ i : Fin N, (Real.cos (x i - x k) * Real.cos (z.1 i - z.1 k)) * v.2 i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hx : Real.cos (x k - x i) = Real.cos (x i - x k) := by
          rw [← Real.cos_neg]
          congr 1
          ring
        have hsum_j :
            (∑ j : Fin N, (1 / (ω j - ω k)) * Real.cos (x k - x j) * Real.cos (z.1 j - z.1 k)) =
            ∑ j : Fin N, Real.cos (x j - x k) * Real.cos (z.1 j - z.1 k) / (ω j - ω k) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hxj : Real.cos (x k - x j) = Real.cos (x j - x k) := by
            rw [← Real.cos_neg]
            congr 1
            ring
          rw [hxj]
          ring
        rw [hx, hsum_j]
        ring
      rw [h1, h2]
      ring
    have hsin_part :
        -(∑ i : Fin N,
          (∑ j : Fin N, (1 / (ω j - ω i)) * Real.cos (x j - x i) * Real.sin (z.1 j - z.1 i)) *
            (∑ l : Fin N, Real.cos (x l - x i) * Real.sin (z.1 l - z.1 i)) * v.2 i) +
        (∑ i : Fin N, ∑ l : Fin N,
          (1 / (ω i - ω l)) * Real.cos (x l - x i) * Real.sin (z.1 i - z.1 l) *
            (∑ j : Fin N, Real.cos (x l - x j) * Real.sin (z.1 j - z.1 l)) * v.2 i) =
        (∑ k : Fin N,
          (∑ j : Fin N, Real.cos (x j - x k) * Real.sin (z.1 j - z.1 k)) *
            ∑ l : Fin N, (Real.cos (x l - x k) * Real.sin (z.1 l - z.1 k) / (ω l - ω k)) *
              v.2 l) -
        (∑ k : Fin N,
          (∑ j : Fin N, Real.cos (x j - x k) * Real.sin (z.1 j - z.1 k)) *
            ∑ l : Fin N, (Real.cos (x l - x k) * Real.sin (z.1 l - z.1 k) / (ω l - ω k)) *
              v.2 k) := by
      have h1 :
          (∑ i : Fin N,
            (∑ j : Fin N, (1 / (ω j - ω i)) * Real.cos (x j - x i) * Real.sin (z.1 j - z.1 i)) *
              (∑ l : Fin N, Real.cos (x l - x i) * Real.sin (z.1 l - z.1 i)) * v.2 i) =
          (∑ k : Fin N,
            (∑ j : Fin N, Real.cos (x j - x k) * Real.sin (z.1 j - z.1 k)) *
              ∑ l : Fin N, (Real.cos (x l - x k) * Real.sin (z.1 l - z.1 k) / (ω l - ω k)) *
                v.2 k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsum_j :
            (∑ j : Fin N, (1 / (ω j - ω k)) * Real.cos (x j - x k) * Real.sin (z.1 j - z.1 k)) =
            ∑ l : Fin N, Real.cos (x l - x k) * Real.sin (z.1 l - z.1 k) / (ω l - ω k) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
        rw [hsum_j, ← Finset.sum_mul, mul_comm (∑ l : Fin N,
          Real.cos (x l - x k) * Real.sin (z.1 l - z.1 k) / (ω l - ω k))]
        ring
      have h2 :
          (∑ i : Fin N, ∑ l : Fin N,
            (1 / (ω i - ω l)) * Real.cos (x l - x i) * Real.sin (z.1 i - z.1 l) *
              (∑ j : Fin N, Real.cos (x l - x j) * Real.sin (z.1 j - z.1 l)) * v.2 i) =
          ∑ k : Fin N,
            (∑ j : Fin N, Real.cos (x j - x k) * Real.sin (z.1 j - z.1 k)) *
              ∑ i : Fin N, (Real.cos (x i - x k) * Real.sin (z.1 i - z.1 k) / (ω i - ω k)) *
                v.2 i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hx : Real.cos (x k - x i) = Real.cos (x i - x k) := by
          rw [← Real.cos_neg]
          congr 1
          ring
        have hsin : Real.sin (z.1 i - z.1 k) = -Real.sin (z.1 k - z.1 i) := by
          rw [← Real.sin_neg]
          congr 1
          ring
        have hsum_j :
            (∑ j : Fin N, Real.cos (x k - x j) * Real.sin (z.1 j - z.1 k)) =
            ∑ j : Fin N, Real.cos (x j - x k) * Real.sin (z.1 j - z.1 k) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hxj : Real.cos (x k - x j) = Real.cos (x j - x k) := by
            rw [← Real.cos_neg]
            congr 1
            ring
          rw [hxj]
        have hdiv : (ω i - ω k)⁻¹ = -((ω k - ω i)⁻¹) := by
          have hsub : ω i - ω k = -(ω k - ω i) := by ring
          rw [hsub, inv_neg]
        simp only [div_eq_mul_inv]
        rw [hx, hsum_j, hsin, hdiv]
        ring
      rw [h1, h2]
      ring
    have hreorder :
        (∑ i : Fin N,
          (-((∑ j : Fin N, Real.cos (x j - x i) * Real.cos (z.1 j - z.1 i)) *
              (∑ l : Fin N, (1 / (ω l - ω i)) * Real.cos (x l - x i) * Real.cos (z.1 l - z.1 i)) *
              v.2 i) -
            ((∑ j : Fin N, (1 / (ω j - ω i)) * Real.cos (x j - x i) * Real.sin (z.1 j - z.1 i)) *
              (∑ l : Fin N, Real.cos (x l - x i) * Real.sin (z.1 l - z.1 i)) * v.2 i) +
            ∑ l : Fin N,
              (Real.cos (x l - x i) * Real.cos (z.1 i - z.1 l) *
                  (∑ j : Fin N,
                    (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (z.1 j - z.1 l)) *
                  v.2 i +
                (1 / (ω i - ω l)) * Real.cos (x l - x i) * Real.sin (z.1 i - z.1 l) *
                  (∑ j : Fin N, Real.cos (x l - x j) * Real.sin (z.1 j - z.1 l)) * v.2 i))) =
        (-(∑ i : Fin N,
            (∑ j : Fin N, Real.cos (x j - x i) * Real.cos (z.1 j - z.1 i)) *
              (∑ l : Fin N, (1 / (ω l - ω i)) * Real.cos (x l - x i) * Real.cos (z.1 l - z.1 i)) *
              v.2 i) +
          (∑ i : Fin N, ∑ l : Fin N,
            Real.cos (x l - x i) * Real.cos (z.1 i - z.1 l) *
              (∑ j : Fin N, (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (z.1 j - z.1 l)) *
              v.2 i)) +
        (-(∑ i : Fin N,
            (∑ j : Fin N, (1 / (ω j - ω i)) * Real.cos (x j - x i) * Real.sin (z.1 j - z.1 i)) *
              (∑ l : Fin N, Real.cos (x l - x i) * Real.sin (z.1 l - z.1 i)) * v.2 i) +
          (∑ i : Fin N, ∑ l : Fin N,
            (1 / (ω i - ω l)) * Real.cos (x l - x i) * Real.sin (z.1 i - z.1 l) *
              (∑ j : Fin N, Real.cos (x l - x j) * Real.sin (z.1 j - z.1 l)) * v.2 i)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      ring
    rw [hreorder, hcos_part, hsin_part]
    ring
  simpa [Finset.sum_apply, smul_apply, sub_apply, actionCoord_apply, smul_eq_mul] using hrhs.symm

/-- Fréchet derivative of the controlled Hamiltonian $H_{\mathrm{ctrl}} = H_0 + V + f_1$ along
any uniform-action torus $\{I_i = c\}$ with $c > 0$. -/
theorem hasFDerivAt_controlledHamiltonian_at_uniformTorus (ω : ConfigSpace N) (K : ℝ)
    (x : ConfigSpace N) {c : ℝ} (hc : 0 < c) {z : PhaseSpace N}
    (hz : z ∈ uniformActionTorus N c) :
    HasFDerivAt (controlledHamiltonian N ω K x)
      (∑ i : Fin N, (-hamiltonianActionRHS N K x z i) • thetaCoord N i +
        ∑ i : Fin N,
          (hamiltonianAngleRHS N ω K x z i +
            (2 * c) ^ 2 * (2 * phaseControlTerm N ω K x z.1 i)) • actionCoord N i) z := by
  have hzc : ∀ i : Fin N, z.2 i = c := (mem_uniformActionTorus_iff N c z).mp hz
  have hpos : PositiveAction N z.2 := (positiveAction_iff N z.2).mpr fun i ↦ by
    rw [hzc i]
    exact hc
  have hfn : controlledHamiltonian N ω K x =
      fun w ↦ swarmalatorHamiltonian N ω K x w + firstOrderControlHamiltonian N K ω x w := by
    ext w
    exact controlledHamiltonian_def N ω K x w
  rw [hfn]
  have hadd := (hasFDerivAt_swarmalatorHamiltonian N ω K x hpos).add
    (hasFDerivAt_firstOrderControlHamiltonian_at_uniformTorus N K ω x hc hz)
  refine hadd.congr_fderiv ?_
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [zero_smul, zero_add, add_smul]
  abel

/-- Every uniform-action torus $\{I_i = c\}$ ($c > 0$) remains invariant under the first-order
Vittot-controlled Hamiltonian vector field $X_{H_{\mathrm{ctrl}}}$: $\dot{I}_i = 0$ for all $i$. -/
theorem uniformActionTorus_invariant_controlled (ω : ConfigSpace N) (K : ℝ)
    (x : ConfigSpace N) {c : ℝ} (hc : 0 < c) {z : PhaseSpace N}
    (hz : z ∈ uniformActionTorus N c) :
    ((phaseSymplecticForm N).hamiltonianVectorField
        (controlledHamiltonian N ω K x) z).2 = 0 := by
  have hzc : ∀ i : Fin N, z.2 i = c := (mem_uniformActionTorus_iff N c z).mp hz
  ext i
  rw [hamiltonianVectorField_of_hasFDerivAt_coords N
    (hasFDerivAt_controlledHamiltonian_at_uniformTorus N ω K x hc hz)]
  simp [hamiltonianActionRHS_def, hzc]

/-- Exact controlled phase flow on the Kuramoto invariant torus $\mathcal{T}^K = \{I_i = 1/2\}$:
$$\big(X_{H_{\mathrm{ctrl}}}(\theta, I)\big)_{1,i} = \omega_i +
  \frac{K}{N}\sum_{j=1}^N \sin(\theta_j - \theta_i)\cos(x_j - x_i) + 2\,\theta_i^C,$$
showing that $\partial_{I_i} f_1|_{\mathcal{T}^K} = 2\,\theta_i^C$ (exact prefactor $-K^2/(2N^2)$,
twice the printed prefactor $-K^2/(4N^2)$ in `\eqref{phase_control_term}`). -/
theorem kuramotoTorus_controlled_angle_dynamics (ω : ConfigSpace N) (K : ℝ)
    (x : ConfigSpace N) {z : PhaseSpace N} (hz : z ∈ kuramotoTorus N) (i : Fin N) :
    ((phaseSymplecticForm N).hamiltonianVectorField
        (controlledHamiltonian N ω K x) z).1 i =
      phaseVel N ω K x z.1 i + 2 * phaseControlTerm N ω K x z.1 i := by
  have hz' : z ∈ uniformActionTorus N (1 / 2) := by
    rwa [← kuramotoTorus_eq_uniformActionTorus]
  rw [hamiltonianVectorField_of_hasFDerivAt_coords N
    (hasFDerivAt_controlledHamiltonian_at_uniformTorus N ω K x (by norm_num) hz')]
  have hzi : ∀ j : Fin N, z.2 j = 1 / 2 := (mem_kuramotoTorus_iff N z).mp hz
  have hangle : hamiltonianAngleRHS N ω K x z i = phaseVel N ω K x z.1 i := by
    rw [hamiltonianAngleRHS_def, phaseVel_def]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hzi i, hzi j, spatialWeight_def]
    have hsqrt : Real.sqrt ((1 / 2 : ℝ) * (1 / 2 : ℝ)) = 1 / 2 := by
      rw [← sq, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    ring
  simp only [hangle]
  ring

/-- Exact $N = 2$ non-resonant witness showing that the Hamiltonian-derived phase velocity
$(X_{H_{\mathrm{ctrl}}})_{1,0}$ on $\mathcal{T}^K$ differs from the printed expression
`controlledPhaseVelPrinted` (`\eqref{eq:ctrlswarm}` + `\eqref{phase_control_term}`). -/
theorem phaseControlTerm_factor_two_counterexample :
    let ω : ConfigSpace 2 := WithLp.toLp 2 ![1, 2]
    let x : ConfigSpace 2 := WithLp.toLp 2 ![0, 0]
    let θ : ConfigSpace 2 := WithLp.toLp 2 ![0, 0]
    let z : PhaseSpace 2 := (θ, WithLp.toLp 2 ![1 / 2, 1 / 2])
    NonResonantFrequencies 2 ω ∧
      z ∈ kuramotoTorus 2 ∧
      ((phaseSymplecticForm 2).hamiltonianVectorField
          (controlledHamiltonian 2 ω 1 x) z).1 0 = 3 / 4 ∧
      controlledPhaseVelPrinted 2 ω 1 x θ 0 = 7 / 8 ∧
      ((phaseSymplecticForm 2).hamiltonianVectorField
          (controlledHamiltonian 2 ω 1 x) z).1 0 ≠
        controlledPhaseVelPrinted 2 ω 1 x θ 0 := by
  dsimp only
  set ω : ConfigSpace 2 := WithLp.toLp 2 ![1, 2]
  set x : ConfigSpace 2 := WithLp.toLp 2 ![0, 0]
  set θ : ConfigSpace 2 := WithLp.toLp 2 ![0, 0]
  set z : PhaseSpace 2 := (θ, WithLp.toLp 2 ![1 / 2, 1 / 2])
  have hω : NonResonantFrequencies 2 ω := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ω]
  have hz : z ∈ kuramotoTorus 2 := by
    rw [mem_kuramotoTorus_iff]
    intro i
    fin_cases i <;> simp [z]
  have hθC : phaseControlTerm 2 ω 1 x θ 0 = -(1 / 8 : ℝ) := by
    rw [phaseControlTerm_def]
    simp [ω, x, θ, Fin.sum_univ_two]
    norm_num
  have hpv : phaseVel 2 ω 1 x θ 0 = 1 := by
    rw [phaseVel_def]
    simp [ω, x, θ, Fin.sum_univ_two]
  have hflow : ((phaseSymplecticForm 2).hamiltonianVectorField
      (controlledHamiltonian 2 ω 1 x) z).1 0 = 3 / 4 := by
    rw [kuramotoTorus_controlled_angle_dynamics 2 ω 1 x hz 0]
    change phaseVel 2 ω 1 x θ 0 + 2 * phaseControlTerm 2 ω 1 x θ 0 = 3 / 4
    rw [hpv, hθC]
    norm_num
  have hprinted : controlledPhaseVelPrinted 2 ω 1 x θ 0 = 7 / 8 := by
    rw [controlledPhaseVelPrinted_def, hpv, hθC]
    norm_num
  refine ⟨hω, hz, hflow, hprinted, ?_⟩
  rw [hflow, hprinted]
  norm_num

end HomologicalAndFlow

end Papers.arxiv_2411_19605
