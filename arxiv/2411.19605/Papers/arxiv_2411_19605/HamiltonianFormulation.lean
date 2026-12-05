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

public import Papers.arxiv_2411_19605.SwarmalatorModel
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.StandardCompatible

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hamiltonian Formulation of the 1D Swarmalator Model and Invariant Kuramoto Torus

This module formalizes Section 3 of Sar, Anwar, Moriamé, Ghosh, and Carletti
(`arXiv:2411.19605v1`), embedding the 1D swarmalator phase dynamics on an invariant torus inside
an $N$-degree-of-freedom canonical Hamiltonian system parameterized by the spatial positions.

## Main declarations

- `Papers.arxiv_2411_19605.PhaseSpace`, `Papers.arxiv_2411_19605.phaseSymplecticForm`:
  canonical phase space $\mathbb{R}^N \times \mathbb{R}^N$ with standard symplectic form
  $\omega_0((\delta\theta_1, \delta I_1), (\delta\theta_2, \delta I_2)) =
  \langle\delta\theta_1, \delta I_2\rangle - \langle\delta I_1, \delta\theta_2\rangle$.
- `Papers.arxiv_2411_19605.spatialWeight`: symmetric position-dependent interaction weight
  $W_{ij} = \cos(x_j - x_i)$.
- `Papers.arxiv_2411_19605.freeHamiltonian`, `Papers.arxiv_2411_19605.interactionPotential`,
  `Papers.arxiv_2411_19605.swarmalatorHamiltonian`: $H(\theta, I) = H_0(I) + V(\theta, I)$
  (`\eqref{hamiltonian}`, `\eqref{hamiltonian-1}`).
- `Papers.arxiv_2411_19605.hamiltonianVectorField_snd_eq`,
  `Papers.arxiv_2411_19605.hamiltonianVectorField_fst_eq`: Hamilton's canonical equations for
  $\dot{I}_i = -\partial_{\theta_i} H$ and $\dot{\theta}_i = \partial_{I_i} H$ on the positive
  action orthant $I_i > 0$.
- `Papers.arxiv_2411_19605.uniformActionTorus`, `Papers.arxiv_2411_19605.kuramotoTorus`,
  `Papers.arxiv_2411_19605.uniformActionTorus_invariant`,
  `Papers.arxiv_2411_19605.kuramotoTorus_angle_dynamics_eq_phaseVel`: invariance of uniform-action
  tori $\{I_i = c > 0\}$ and exact restriction of the Hamiltonian phase flow on
  $\mathcal{T}^K = \{I_i = 1/2 \ \forall i\}$ to the 1D swarmalator phase dynamics.

## Source correspondence

- `\eqref{hamiltonian}` (`CarlettiEtAl.tex:129-132`) → `swarmalatorHamiltonian`
- `\eqref{hamiltonian-1}` (`CarlettiEtAl.tex:134-138`) → `freeHamiltonian`, `interactionPotential`,
  `swarmalatorHamiltonian_eq_add`
- Hamilton's equations (`CarlettiEtAl.tex:142-147`) → `hamiltonianActionRHS`,
  `hamiltonianAngleRHS`, `hamiltonianVectorField_snd_eq`, `hamiltonianVectorField_fst_eq`
- Invariant Kuramoto torus $\mathcal{T}^K$ (`CarlettiEtAl.tex:148`) → `uniformActionTorus`,
  `kuramotoTorus`, `uniformActionTorus_invariant`, `kuramotoTorus_angle_dynamics_eq_phaseVel`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_19605

open scoped BigOperators RealInnerProductSpace

section Definitions

variable (N : ℕ)

/-- Canonical angle-action phase space $(\theta, I) \in \mathbb{R}^N \times \mathbb{R}^N$. -/
abbrev PhaseSpace := ConfigSpace N × ConfigSpace N

/-- Standard symplectic form $\omega_0((\delta\theta_1, \delta I_1), (\delta\theta_2, \delta I_2))
= \langle\delta\theta_1, \delta I_2\rangle - \langle\delta I_1, \delta\theta_2\rangle$ on
`PhaseSpace N`. -/
noncomputable def phaseSymplecticForm : TauCeti.SymplecticForm (PhaseSpace N) :=
  TauCeti.stdSymplecticForm

theorem phaseSymplecticForm_apply (u v : PhaseSpace N) :
    phaseSymplecticForm N u v = ⟪u.1, v.2⟫ - ⟪u.2, v.1⟫ :=
  TauCeti.stdSymplecticForm_apply u v

/-- Position-dependent symmetric coupling weight $W_{ij} = \cos(x_j - x_i)$. -/
noncomputable def spatialWeight (x : ConfigSpace N) (i j : Fin N) : ℝ :=
  Real.cos (x j - x i)

theorem spatialWeight_def (x : ConfigSpace N) (i j : Fin N) :
    spatialWeight N x i j = Real.cos (x j - x i) := by
  dsimp [spatialWeight]

/-- Symmetry $W_{ji} = W_{ij}$. -/
theorem spatialWeight_symm (x : ConfigSpace N) (i j : Fin N) :
    spatialWeight N x j i = spatialWeight N x i j := by
  rw [spatialWeight_def, spatialWeight_def, ← Real.cos_neg]
  congr 1
  ring

/-- Unit diagonal $W_{ii} = 1$. -/
@[simp]
theorem spatialWeight_diag (x : ConfigSpace N) (i : Fin N) :
    spatialWeight N x i i = 1 := by
  simp [spatialWeight_def]

/-- Integrable uncoupled phase Hamiltonian $H_0(I) = \sum_{i=1}^N \omega_i I_i$. -/
noncomputable def freeHamiltonian (ω : ConfigSpace N) (z : PhaseSpace N) : ℝ :=
  ∑ i : Fin N, ω i * z.2 i

theorem freeHamiltonian_def (ω : ConfigSpace N) (z : PhaseSpace N) :
    freeHamiltonian N ω z = ∑ i : Fin N, ω i * z.2 i := by
  dsimp [freeHamiltonian]

/-- Nonlinear phase interaction Hamiltonian
$$V(\theta, I) = -\frac{K}{N}\sum_{i,j=1}^N \sqrt{I_i I_j}(I_j - I_i) W_{ij}
  \sin(\theta_j - \theta_i).$$ -/
noncomputable def interactionPotential (K : ℝ) (x : ConfigSpace N) (z : PhaseSpace N) : ℝ :=
  -(K / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
    Real.sqrt (z.2 i * z.2 j) * (z.2 j - z.2 i) * spatialWeight N x i j *
      Real.sin (z.1 j - z.1 i)

theorem interactionPotential_def (K : ℝ) (x : ConfigSpace N) (z : PhaseSpace N) :
    interactionPotential N K x z =
      -(K / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
        Real.sqrt (z.2 i * z.2 j) * (z.2 j - z.2 i) * spatialWeight N x i j *
          Real.sin (z.1 j - z.1 i) := by
  dsimp [interactionPotential]

/-- Full swarmalator phase Hamiltonian $H(\theta, I) = H_0(I) + V(\theta, I)$
(`\eqref{hamiltonian}`, `\eqref{hamiltonian-1}`). -/
noncomputable def swarmalatorHamiltonian (ω : ConfigSpace N) (K : ℝ) (x : ConfigSpace N)
    (z : PhaseSpace N) : ℝ :=
  freeHamiltonian N ω z + interactionPotential N K x z

theorem swarmalatorHamiltonian_eq_add (ω : ConfigSpace N) (K : ℝ) (x : ConfigSpace N)
    (z : PhaseSpace N) :
    swarmalatorHamiltonian N ω K x z =
      freeHamiltonian N ω z + interactionPotential N K x z := by
  dsimp [swarmalatorHamiltonian]

/-- Positive action orthant $\{I \in \mathbb{R}^N : \forall i, I_i > 0\}$. -/
def PositiveAction (I : ConfigSpace N) : Prop :=
  ∀ i : Fin N, 0 < I i

@[simp]
theorem positiveAction_iff (I : ConfigSpace N) :
    PositiveAction N I ↔ ∀ i : Fin N, 0 < I i := by
  dsimp [PositiveAction]
  exact Iff.rfl

/-- Uniform-action invariant torus $\{(\theta, I) : \forall i, I_i = c\}$. -/
def uniformActionTorus (c : ℝ) : Set (PhaseSpace N) :=
  {z | ∀ i : Fin N, z.2 i = c}

@[simp]
theorem mem_uniformActionTorus_iff (c : ℝ) (z : PhaseSpace N) :
    z ∈ uniformActionTorus N c ↔ ∀ i : Fin N, z.2 i = c := by
  dsimp [uniformActionTorus]
  exact Iff.rfl

/-- The Kuramoto invariant torus $\mathcal{T}^K = \{(\theta, I) : \forall i, I_i = 1/2\}$. -/
noncomputable def kuramotoTorus : Set (PhaseSpace N) :=
  uniformActionTorus N (1 / 2)

@[simp]
theorem mem_kuramotoTorus_iff (z : PhaseSpace N) :
    z ∈ kuramotoTorus N ↔ ∀ i : Fin N, z.2 i = 1 / 2 := by
  dsimp [kuramotoTorus]
  exact mem_uniformActionTorus_iff N (1 / 2) z

theorem kuramotoTorus_eq_uniformActionTorus :
    kuramotoTorus N = uniformActionTorus N (1 / 2) := by
  dsimp [kuramotoTorus]

/-- Right-hand side of Hamilton's action equation $\dot{I}_i = -\partial_{\theta_i} H$:
$$-2\frac{K}{N}\sum_{j=1}^N \sqrt{I_i I_j}(I_j - I_i) W_{ij}\cos(\theta_j - \theta_i).$$ -/
noncomputable def hamiltonianActionRHS (K : ℝ) (x : ConfigSpace N) (z : PhaseSpace N)
    (i : Fin N) : ℝ :=
  -2 * (K / (N : ℝ)) * ∑ j : Fin N,
    Real.sqrt (z.2 i * z.2 j) * (z.2 j - z.2 i) * spatialWeight N x i j *
      Real.cos (z.1 j - z.1 i)

theorem hamiltonianActionRHS_def (K : ℝ) (x : ConfigSpace N) (z : PhaseSpace N) (i : Fin N) :
    hamiltonianActionRHS N K x z i =
      -2 * (K / (N : ℝ)) * ∑ j : Fin N,
        Real.sqrt (z.2 i * z.2 j) * (z.2 j - z.2 i) * spatialWeight N x i j *
          Real.cos (z.1 j - z.1 i) := by
  dsimp [hamiltonianActionRHS]

/-- Right-hand side of Hamilton's angle equation $\dot{\theta}_i = \partial_{I_i} H$:
$$\omega_i + \frac{K}{N}\sum_{j=1}^N \left[2\sqrt{I_i I_j} W_{ij}\sin(\theta_j - \theta_i)
  - \sqrt{\frac{I_j}{I_i}}(I_j - I_i) W_{ij}\sin(\theta_j - \theta_i)\right].$$ -/
noncomputable def hamiltonianAngleRHS (ω : ConfigSpace N) (K : ℝ) (x : ConfigSpace N)
    (z : PhaseSpace N) (i : Fin N) : ℝ :=
  ω i + (K / (N : ℝ)) * ∑ j : Fin N,
    (2 * Real.sqrt (z.2 i * z.2 j) * spatialWeight N x i j * Real.sin (z.1 j - z.1 i) -
      Real.sqrt (z.2 j / z.2 i) * (z.2 j - z.2 i) * spatialWeight N x i j *
        Real.sin (z.1 j - z.1 i))

theorem hamiltonianAngleRHS_def (ω : ConfigSpace N) (K : ℝ) (x : ConfigSpace N)
    (z : PhaseSpace N) (i : Fin N) :
    hamiltonianAngleRHS N ω K x z i =
      ω i + (K / (N : ℝ)) * ∑ j : Fin N,
        (2 * Real.sqrt (z.2 i * z.2 j) * spatialWeight N x i j * Real.sin (z.1 j - z.1 i) -
          Real.sqrt (z.2 j / z.2 i) * (z.2 j - z.2 i) * spatialWeight N x i j *
            Real.sin (z.1 j - z.1 i)) := by
  dsimp [hamiltonianAngleRHS]

/-- Coordinate projection $\delta\theta_i$ on `PhaseSpace N`. -/
noncomputable def thetaCoord (i : Fin N) : PhaseSpace N →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ (ConfigSpace N) (ConfigSpace N))

@[simp]
theorem thetaCoord_apply (i : Fin N) (v : PhaseSpace N) :
    thetaCoord N i v = v.1 i := by
  simp [thetaCoord]

/-- Coordinate projection $\delta I_i$ on `PhaseSpace N`. -/
noncomputable def actionCoord (i : Fin N) : PhaseSpace N →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ (ConfigSpace N) (ConfigSpace N))

@[simp]
theorem actionCoord_apply (i : Fin N) (v : PhaseSpace N) :
    actionCoord N i v = v.2 i := by
  simp [actionCoord]

end Definitions

section CanonicalCalculus

variable (N : ℕ)

/-- If $H$ has Fréchet derivative $\sum_i A_i\,d\theta_i + \sum_i B_i\,dI_i$ at $z$, then its
canonical Hamiltonian vector field is $(B, -A)$. -/
theorem hamiltonianVectorField_of_hasFDerivAt_coords
    {H : PhaseSpace N → ℝ} {z : PhaseSpace N} {A B : Fin N → ℝ}
    (hH : HasFDerivAt H
      (∑ i : Fin N, A i • thetaCoord N i + ∑ i : Fin N, B i • actionCoord N i) z) :
    (phaseSymplecticForm N).hamiltonianVectorField H z =
      (WithLp.toLp 2 B, WithLp.toLp 2 (fun i ↦ -A i)) := by
  rw [eq_comm, (phaseSymplecticForm N).eq_hamiltonianVectorField_iff]
  intro v
  rw [hH.fderiv, phaseSymplecticForm_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp only [add_apply, sum_apply, smul_apply, thetaCoord_apply,
    actionCoord_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Canonical coordinate formula for the Poisson bracket $\{F, G\}(z) =
\sum_k (\partial_{\theta_k} F \partial_{I_k} G - \partial_{I_k} F \partial_{\theta_k} G)$. -/
theorem poissonBracket_of_hasFDerivAt_coords
    {F G : PhaseSpace N → ℝ} {z : PhaseSpace N} {AF BF AG BG : Fin N → ℝ}
    (hF : HasFDerivAt F
      (∑ i : Fin N, AF i • thetaCoord N i + ∑ i : Fin N, BF i • actionCoord N i) z)
    (hG : HasFDerivAt G
      (∑ i : Fin N, AG i • thetaCoord N i + ∑ i : Fin N, BG i • actionCoord N i) z) :
    (phaseSymplecticForm N).poissonBracket F G z =
      ∑ k : Fin N, (AF k * BG k - BF k * AG k) := by
  rw [TauCeti.SymplecticForm.poissonBracket_def,
    hamiltonianVectorField_of_hasFDerivAt_coords N hF,
    hamiltonianVectorField_of_hasFDerivAt_coords N hG,
    phaseSymplecticForm_apply, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma hasFDerivAt_thetaCoord (i : Fin N) (z : PhaseSpace N) :
    HasFDerivAt (fun w : PhaseSpace N ↦ w.1 i) (thetaCoord N i) z :=
  (thetaCoord N i).hasFDerivAt

private lemma hasFDerivAt_actionCoord (i : Fin N) (z : PhaseSpace N) :
    HasFDerivAt (fun w : PhaseSpace N ↦ w.2 i) (actionCoord N i) z :=
  (actionCoord N i).hasFDerivAt

/-- Fréchet derivative of the uncoupled Hamiltonian $H_0(I) = \sum_i \omega_i I_i$. -/
theorem hasFDerivAt_freeHamiltonian (ω : ConfigSpace N) (z : PhaseSpace N) :
    HasFDerivAt (freeHamiltonian N ω)
      (∑ i : Fin N, (0 : ℝ) • thetaCoord N i + ∑ i : Fin N, ω i • actionCoord N i) z := by
  simp only [zero_smul, Finset.sum_const_zero, zero_add]
  have hfn : freeHamiltonian N ω = fun w : PhaseSpace N ↦ ∑ i : Fin N, ω i * w.2 i := by
    ext w
    exact freeHamiltonian_def N ω w
  rw [hfn]
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
    (hasFDerivAt_actionCoord N i z).const_mul (ω i)
  convert hsum using 1
  ext w
  simp

private lemma hasFDerivAt_sqrt_action_mul {z : PhaseSpace N} (hz : PositiveAction N z.2)
    (a b : Fin N) :
    HasFDerivAt (fun w : PhaseSpace N ↦ Real.sqrt (w.2 a * w.2 b))
      ((1 / (2 * Real.sqrt (z.2 a * z.2 b))) •
        (z.2 b • actionCoord N a + z.2 a • actionCoord N b)) z := by
  have hprod : HasFDerivAt (fun w : PhaseSpace N ↦ w.2 a * w.2 b)
      (z.2 a • actionCoord N b + z.2 b • actionCoord N a) z :=
    (hasFDerivAt_actionCoord N a z).mul (hasFDerivAt_actionCoord N b z)
  have hpos : z.2 a * z.2 b ≠ 0 := (mul_pos (hz a) (hz b)).ne'
  have hsqrt := HasFDerivAt.sqrt hprod hpos
  refine hsqrt.congr_fderiv ?_
  rw [add_comm]

private lemma hasFDerivAt_pair_term {z : PhaseSpace N} (hz : PositiveAction N z.2)
    (a b : Fin N) :
    HasFDerivAt
      (fun w : PhaseSpace N ↦
        Real.sqrt (w.2 a * w.2 b) * (w.2 b - w.2 a) * Real.sin (w.1 b - w.1 a))
      ((Real.sqrt (z.2 a * z.2 b) * (z.2 b - z.2 a) * Real.cos (z.1 b - z.1 a)) •
          (thetaCoord N b - thetaCoord N a) +
        (((1 / 2) * Real.sqrt (z.2 b / z.2 a) * (z.2 b - z.2 a) -
            Real.sqrt (z.2 a * z.2 b)) * Real.sin (z.1 b - z.1 a)) • actionCoord N a +
        (((1 / 2) * Real.sqrt (z.2 a / z.2 b) * (z.2 b - z.2 a) +
            Real.sqrt (z.2 b * z.2 a)) * Real.sin (z.1 b - z.1 a)) • actionCoord N b) z := by
  have hsqrt := hasFDerivAt_sqrt_action_mul N hz a b
  have hdiff : HasFDerivAt (fun w : PhaseSpace N ↦ w.2 b - w.2 a)
      (actionCoord N b - actionCoord N a) z :=
    (hasFDerivAt_actionCoord N b z).sub (hasFDerivAt_actionCoord N a z)
  have hsin : HasFDerivAt (fun w : PhaseSpace N ↦ Real.sin (w.1 b - w.1 a))
      (Real.cos (z.1 b - z.1 a) • (thetaCoord N b - thetaCoord N a)) z := by
    have h1 := (Real.hasDerivAt_sin (z.1 b - z.1 a)).comp_hasFDerivAt z
      ((hasFDerivAt_thetaCoord N b z).sub (hasFDerivAt_thetaCoord N a z))
    refine h1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp
  have hprod := (hsqrt.mul hdiff).mul hsin
  refine hprod.congr_fderiv ?_
  have ha_pos : 0 < z.2 a := hz a
  have hb_pos : 0 < z.2 b := hz b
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
  have h1 : (1 / (2 * (Real.sqrt (z.2 a) * Real.sqrt (z.2 b)))) *
      (z.2 b * v.2 a + z.2 a * v.2 b) * (z.2 b - z.2 a) =
      ((1 / 2) * (Real.sqrt (z.2 b) / Real.sqrt (z.2 a)) * (z.2 b - z.2 a)) * v.2 a +
        ((1 / 2) * (Real.sqrt (z.2 a) / Real.sqrt (z.2 b)) * (z.2 b - z.2 a)) * v.2 b := by
    have ha1 : (Real.sqrt (z.2 b) * Real.sqrt (z.2 b)) /
        (Real.sqrt (z.2 a) * Real.sqrt (z.2 b)) = Real.sqrt (z.2 b) / Real.sqrt (z.2 a) :=
      mul_div_mul_right _ _ hsq_b
    have hb1 : (Real.sqrt (z.2 a) * Real.sqrt (z.2 a)) /
        (Real.sqrt (z.2 a) * Real.sqrt (z.2 b)) = Real.sqrt (z.2 a) / Real.sqrt (z.2 b) :=
      mul_div_mul_left _ _ hsq_a
    calc
      (1 / (2 * (Real.sqrt (z.2 a) * Real.sqrt (z.2 b)))) *
          (z.2 b * v.2 a + z.2 a * v.2 b) * (z.2 b - z.2 a)
        = (1 / 2) * ((Real.sqrt (z.2 b) * Real.sqrt (z.2 b)) /
            (Real.sqrt (z.2 a) * Real.sqrt (z.2 b))) * (z.2 b - z.2 a) * v.2 a +
          (1 / 2) * ((Real.sqrt (z.2 a) * Real.sqrt (z.2 a)) /
            (Real.sqrt (z.2 a) * Real.sqrt (z.2 b))) * (z.2 b - z.2 a) * v.2 b := by
            conv_lhs =>
              arg 1
              arg 2
              rw [hzb_sq, hza_sq]
            ring
      _ = ((1 / 2) * (Real.sqrt (z.2 b) / Real.sqrt (z.2 a)) * (z.2 b - z.2 a)) * v.2 a +
          ((1 / 2) * (Real.sqrt (z.2 a) / Real.sqrt (z.2 b)) * (z.2 b - z.2 a)) * v.2 b := by
            rw [ha1, hb1]
  refine Eq.symm ?_
  calc
    (Real.sqrt (z.2 a) * Real.sqrt (z.2 b) * (z.2 b - z.2 a) * Real.cos (z.1 b - z.1 a)) *
        (v.1 b - v.1 a) +
      (((1 / 2) * (Real.sqrt (z.2 b) / Real.sqrt (z.2 a)) * (z.2 b - z.2 a) -
          Real.sqrt (z.2 a) * Real.sqrt (z.2 b)) * Real.sin (z.1 b - z.1 a)) * v.2 a +
      (((1 / 2) * (Real.sqrt (z.2 a) / Real.sqrt (z.2 b)) * (z.2 b - z.2 a) +
          Real.sqrt (z.2 b) * Real.sqrt (z.2 a)) * Real.sin (z.1 b - z.1 a)) * v.2 b
    _ = (Real.sqrt (z.2 a) * Real.sqrt (z.2 b) * (z.2 b - z.2 a)) *
          (Real.cos (z.1 b - z.1 a) * (v.1 b - v.1 a)) +
        Real.sin (z.1 b - z.1 a) *
          (Real.sqrt (z.2 a) * Real.sqrt (z.2 b) * (v.2 b - v.2 a) +
            (z.2 b - z.2 a) *
              ((1 / (2 * (Real.sqrt (z.2 a) * Real.sqrt (z.2 b)))) *
                (z.2 b * v.2 a + z.2 a * v.2 b))) := by
          have h1' : (z.2 b - z.2 a) *
              ((1 / (2 * (Real.sqrt (z.2 a) * Real.sqrt (z.2 b)))) *
                (z.2 b * v.2 a + z.2 a * v.2 b)) =
              ((1 / 2) * (Real.sqrt (z.2 b) / Real.sqrt (z.2 a)) * (z.2 b - z.2 a)) * v.2 a +
                ((1 / 2) * (Real.sqrt (z.2 a) / Real.sqrt (z.2 b)) * (z.2 b - z.2 a)) *
                  v.2 b := by
            calc
              (z.2 b - z.2 a) *
                  ((1 / (2 * (Real.sqrt (z.2 a) * Real.sqrt (z.2 b)))) *
                    (z.2 b * v.2 a + z.2 a * v.2 b))
                = (1 / (2 * (Real.sqrt (z.2 a) * Real.sqrt (z.2 b)))) *
                    (z.2 b * v.2 a + z.2 a * v.2 b) * (z.2 b - z.2 a) := by ring
              _ = _ := h1
          rw [h1']
          ring

/-- Fréchet derivative of the interaction potential $V(\theta, I)$ on the positive action
orthant. -/
theorem hasFDerivAt_interactionPotential (K : ℝ) (x : ConfigSpace N) {z : PhaseSpace N}
    (hz : PositiveAction N z.2) :
    HasFDerivAt (interactionPotential N K x)
      (∑ i : Fin N, (-hamiltonianActionRHS N K x z i) • thetaCoord N i +
        ∑ i : Fin N,
          ((K / (N : ℝ)) * ∑ j : Fin N,
            (2 * Real.sqrt (z.2 i * z.2 j) * spatialWeight N x i j * Real.sin (z.1 j - z.1 i) -
              Real.sqrt (z.2 j / z.2 i) * (z.2 j - z.2 i) * spatialWeight N x i j *
                Real.sin (z.1 j - z.1 i))) • actionCoord N i) z := by
  have hfn : interactionPotential N K x = fun w : PhaseSpace N ↦
      -(K / (N : ℝ)) * ∑ a : Fin N, ∑ b : Fin N,
        spatialWeight N x a b *
          (Real.sqrt (w.2 a * w.2 b) * (w.2 b - w.2 a) * Real.sin (w.1 b - w.1 a)) := by
    ext w
    rw [interactionPotential_def]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hfn]
  have hsum := (HasFDerivAt.sum (u := Finset.univ) fun a _ ↦
    HasFDerivAt.sum (u := Finset.univ) fun b _ ↦
      (hasFDerivAt_pair_term N hz a b).const_mul (spatialWeight N x a b)).const_mul
    (-(K / (N : ℝ)))
  convert hsum using 1
  · ext w
    simp [Finset.sum_apply]
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, sub_apply, sum_apply, smul_apply,
      thetaCoord_apply, actionCoord_apply, smul_eq_mul, hamiltonianActionRHS]
    have htheta :
        (∑ i : Fin N,
          -(-2 * (K / (N : ℝ)) * ∑ j : Fin N,
            Real.sqrt (z.2 i * z.2 j) * (z.2 j - z.2 i) * spatialWeight N x i j *
              Real.cos (z.1 j - z.1 i)) * v.1 i) =
        -(K / (N : ℝ)) * ∑ a : Fin N, ∑ b : Fin N,
          spatialWeight N x a b *
            (Real.sqrt (z.2 a * z.2 b) * (z.2 b - z.2 a) * Real.cos (z.1 b - z.1 a) *
              (v.1 b - v.1 a)) := by
      have hsplit :
          (∑ a : Fin N, ∑ b : Fin N,
            spatialWeight N x a b *
              (Real.sqrt (z.2 a * z.2 b) * (z.2 b - z.2 a) * Real.cos (z.1 b - z.1 a) *
                (v.1 b - v.1 a))) =
          (∑ a : Fin N, ∑ b : Fin N,
            spatialWeight N x a b *
              Real.sqrt (z.2 a * z.2 b) * (z.2 b - z.2 a) * Real.cos (z.1 b - z.1 a) * v.1 b) -
          (∑ a : Fin N, ∑ b : Fin N,
            spatialWeight N x a b *
              Real.sqrt (z.2 a * z.2 b) * (z.2 b - z.2 a) * Real.cos (z.1 b - z.1 a) * v.1 a) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hsplit, Finset.sum_comm]
      have hflip :
          (∑ i : Fin N, ∑ j : Fin N,
            spatialWeight N x j i *
              Real.sqrt (z.2 j * z.2 i) * (z.2 i - z.2 j) * Real.cos (z.1 i - z.1 j) * v.1 i) =
          -(∑ i : Fin N, ∑ j : Fin N,
            spatialWeight N x i j *
              Real.sqrt (z.2 i * z.2 j) * (z.2 j - z.2 i) * Real.cos (z.1 j - z.1 i) * v.1 i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcos : Real.cos (z.1 i - z.1 j) = Real.cos (z.1 j - z.1 i) := by
          rw [← Real.cos_neg]
          congr 1
          ring
        rw [spatialWeight_symm, hcos, mul_comm (z.2 j) (z.2 i)]
        ring
      have hdouble :
          -(∑ i : Fin N, ∑ j : Fin N,
              spatialWeight N x i j *
                Real.sqrt (z.2 i * z.2 j) * (z.2 j - z.2 i) * Real.cos (z.1 j - z.1 i) * v.1 i) -
            (∑ a : Fin N, ∑ b : Fin N,
              spatialWeight N x a b *
                Real.sqrt (z.2 a * z.2 b) * (z.2 b - z.2 a) * Real.cos (z.1 b - z.1 a) * v.1 a) =
          -2 * ∑ i : Fin N, ∑ j : Fin N,
            spatialWeight N x i j *
              Real.sqrt (z.2 i * z.2 j) * (z.2 j - z.2 i) * Real.cos (z.1 j - z.1 i) * v.1 i := by
        ring
      rw [hflip, hdouble]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hact :
        (∑ i : Fin N,
          ((K / (N : ℝ)) * ∑ j : Fin N,
            (2 * Real.sqrt (z.2 i * z.2 j) * spatialWeight N x i j * Real.sin (z.1 j - z.1 i) -
              Real.sqrt (z.2 j / z.2 i) * (z.2 j - z.2 i) * spatialWeight N x i j *
                Real.sin (z.1 j - z.1 i))) * v.2 i) =
        -(K / (N : ℝ)) * ∑ a : Fin N, ∑ b : Fin N,
          spatialWeight N x a b *
            ((((1 / 2) * Real.sqrt (z.2 b / z.2 a) * (z.2 b - z.2 a) -
                Real.sqrt (z.2 a * z.2 b)) * Real.sin (z.1 b - z.1 a)) * v.2 a +
              (((1 / 2) * Real.sqrt (z.2 a / z.2 b) * (z.2 b - z.2 a) +
                Real.sqrt (z.2 b * z.2 a)) * Real.sin (z.1 b - z.1 a)) * v.2 b) := by
      have hsplit :
          (∑ a : Fin N, ∑ b : Fin N,
            spatialWeight N x a b *
              ((((1 / 2) * Real.sqrt (z.2 b / z.2 a) * (z.2 b - z.2 a) -
                  Real.sqrt (z.2 a * z.2 b)) * Real.sin (z.1 b - z.1 a)) * v.2 a +
                (((1 / 2) * Real.sqrt (z.2 a / z.2 b) * (z.2 b - z.2 a) +
                  Real.sqrt (z.2 b * z.2 a)) * Real.sin (z.1 b - z.1 a)) * v.2 b)) =
          (∑ a : Fin N, ∑ b : Fin N,
            spatialWeight N x a b *
              (((1 / 2) * Real.sqrt (z.2 b / z.2 a) * (z.2 b - z.2 a) -
                Real.sqrt (z.2 a * z.2 b)) * Real.sin (z.1 b - z.1 a)) * v.2 a) +
          (∑ a : Fin N, ∑ b : Fin N,
            spatialWeight N x a b *
              (((1 / 2) * Real.sqrt (z.2 a / z.2 b) * (z.2 b - z.2 a) +
                Real.sqrt (z.2 b * z.2 a)) * Real.sin (z.1 b - z.1 a)) * v.2 b) := by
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
      have hsin : Real.sin (z.1 i - z.1 j) = -Real.sin (z.1 j - z.1 i) := by
        rw [← Real.sin_neg]
        congr 1
        ring
      rw [spatialWeight_symm N x j i, hsin]
      ring
    rw [htheta, hact, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring

/-- Fréchet derivative of the full swarmalator Hamiltonian $H = H_0 + V$ on the positive action
orthant. -/
theorem hasFDerivAt_swarmalatorHamiltonian (ω : ConfigSpace N) (K : ℝ) (x : ConfigSpace N)
    {z : PhaseSpace N} (hz : PositiveAction N z.2) :
    HasFDerivAt (swarmalatorHamiltonian N ω K x)
      (∑ i : Fin N, (-hamiltonianActionRHS N K x z i) • thetaCoord N i +
        ∑ i : Fin N, hamiltonianAngleRHS N ω K x z i • actionCoord N i) z := by
  have hadd := (hasFDerivAt_freeHamiltonian N ω z).add
    (hasFDerivAt_interactionPotential N K x hz)
  refine hadd.congr_fderiv ?_
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hamiltonianAngleRHS, zero_smul, zero_add, add_smul]
  abel

/-- Hamilton's action equation (`\eqref{hamiltonian-1}` / Eq. 8):
$$\dot{I}_i = \big(X_H(\theta, I)\big)_{2,i} = -\frac{\partial H}{\partial \theta_i} =
  -2\frac{K}{N}\sum_{j=1}^N \sqrt{I_i I_j}(I_j - I_i) W_{ij}\cos(\theta_j - \theta_i)$$
on the positive action orthant $I_i > 0$. -/
theorem hamiltonianVectorField_snd_eq (ω : ConfigSpace N) (K : ℝ) (x : ConfigSpace N)
    {z : PhaseSpace N} (hz : PositiveAction N z.2) (i : Fin N) :
    ((phaseSymplecticForm N).hamiltonianVectorField
        (swarmalatorHamiltonian N ω K x) z).2 i =
      hamiltonianActionRHS N K x z i := by
  rw [hamiltonianVectorField_of_hasFDerivAt_coords N
    (hasFDerivAt_swarmalatorHamiltonian N ω K x hz)]
  simp

/-- Hamilton's angle equation (Eq. 9):
$$\dot{\theta}_i = \big(X_H(\theta, I)\big)_{1,i} = \frac{\partial H}{\partial I_i} =
  \omega_i + \frac{K}{N}\sum_{j=1}^N \left[2\sqrt{I_i I_j} W_{ij}\sin(\theta_j - \theta_i)
  - \sqrt{\frac{I_j}{I_i}}(I_j - I_i) W_{ij}\sin(\theta_j - \theta_i)\right]$$
on the positive action orthant $I_i > 0$. -/
theorem hamiltonianVectorField_fst_eq (ω : ConfigSpace N) (K : ℝ) (x : ConfigSpace N)
    {z : PhaseSpace N} (hz : PositiveAction N z.2) (i : Fin N) :
    ((phaseSymplecticForm N).hamiltonianVectorField
        (swarmalatorHamiltonian N ω K x) z).1 i =
      hamiltonianAngleRHS N ω K x z i := by
  rw [hamiltonianVectorField_of_hasFDerivAt_coords N
    (hasFDerivAt_swarmalatorHamiltonian N ω K x hz)]

end CanonicalCalculus

section KuramotoTorus

variable (N : ℕ)

/-- Conservation of the swarmalator Hamiltonian $H(\theta, I)$ along any integral curve in the
positive action orthant. -/
theorem swarmalatorHamiltonian_const_along_flow (ω : ConfigSpace N) (K : ℝ)
    (x : ConfigSpace N) {γ : ℝ → PhaseSpace N} {s : Set ℝ} (hs : IsPreconnected s)
    (hpos : ∀ t ∈ s, PositiveAction N (γ t).2)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ
      ((phaseSymplecticForm N).hamiltonianVectorField
        (swarmalatorHamiltonian N ω K x) (γ t)) s t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    swarmalatorHamiltonian N ω K x (γ t) = swarmalatorHamiltonian N ω K x (γ t₀) :=
  (phaseSymplecticForm N).apply_eq_of_hasDerivWithinAt_hamiltonianVectorField hs hγ
    (fun r hr ↦ (hasFDerivAt_swarmalatorHamiltonian N ω K x (hpos r hr)).differentiableAt)
    ht₀ ht

/-- Every uniform-action torus $\{(\theta, I) : \forall i, I_i = c\}$ with $c > 0$ is invariant
under the Hamiltonian vector field: $\dot{I}_i = 0$ for all $i$. -/
theorem uniformActionTorus_invariant (ω : ConfigSpace N) (K : ℝ) (x : ConfigSpace N)
    {c : ℝ} (hc : 0 < c) {z : PhaseSpace N} (hz : z ∈ uniformActionTorus N c) :
    ((phaseSymplecticForm N).hamiltonianVectorField
        (swarmalatorHamiltonian N ω K x) z).2 = 0 := by
  have hzi : ∀ j : Fin N, z.2 j = c := hz
  have hpos : PositiveAction N z.2 := fun i ↦ by
    rw [hzi i]
    exact hc
  ext i
  rw [hamiltonianVectorField_snd_eq N ω K x hpos i, hamiltonianActionRHS]
  simp [hzi]

/-- On the invariant Kuramoto torus $\mathcal{T}^K = \{I_i = 1/2 \ \forall i\}$, the Hamiltonian
phase vector field coincides identically with the 1D swarmalator phase velocity
(`\eqref{sw_phase_eq}`):
$$\big(X_H(\theta, I)\big)_{1,i} = \omega_i + \frac{K}{N}\sum_{j=1}^N \sin(\theta_j - \theta_i)
  \cos(x_j - x_i).$$ -/
theorem kuramotoTorus_angle_dynamics_eq_phaseVel (ω : ConfigSpace N) (K : ℝ)
    (x : ConfigSpace N) {z : PhaseSpace N} (hz : z ∈ kuramotoTorus N) (i : Fin N) :
    ((phaseSymplecticForm N).hamiltonianVectorField
        (swarmalatorHamiltonian N ω K x) z).1 i =
      phaseVel N ω K x z.1 i := by
  have hzi : ∀ j : Fin N, z.2 j = 1 / 2 := hz
  have hpos : PositiveAction N z.2 := fun j ↦ by
    rw [hzi j]
    norm_num
  rw [hamiltonianVectorField_fst_eq N ω K x hpos i, hamiltonianAngleRHS, phaseVel_def]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hzi i, hzi j, spatialWeight_def]
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) * (1 / 2 : ℝ)) = 1 / 2 := by
    rw [← sq, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  ring

end KuramotoTorus

end Papers.arxiv_2411_19605
