module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sriramkrishnan Muralikrishnan, Robert
   Speck, "Error Analysis and Parallel Scaling Study of a Parareal Parallel-in-Time Integration
   Algorithm for Particle-in-Fourier Schemes", arXiv:2407.00485,
   https://arxiv.org/abs/2407.00485, DOI: https://doi.org/10.1137/24m1673097. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00485.ParticleOperators
public import Papers.arxiv_2407_00485.VlasovBenchmarks
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Phase-Space Dynamics and Exact Continuous-Time Propagators for PIF

Formalization under standard Lean axioms of the six-dimensional `N_p`-particle phase-space
carrier, matrix-induced self-consistent electrostatic forces and their Euclidean `L²` and
Fréchet-derivative perturbation bounds, smooth NUDFT Particle-in-Fourier (PIF) electrostatic
fields, Newton–Lorentz phase-space vector fields, and exact continuous-time PIF slice propagators
from Sections 2, 3, and 5 of Muralikrishnan and Speck, *Error Analysis and Parallel Scaling Study
of a Parareal Parallel-in-Time Integration Algorithm for Particle-in-Fourier Schemes*
(`arXiv:2407.00485`).

## Main declarations

- **Canonical 3D-3V `N_p`-particle phase-space carrier (`ParticleInFourier` namespace)**:
  `ParticleConfig3D`, `PhaseSpace3D`, `phasePos`, `phaseVel`, `mkPhaseState`,
  `constParticleConfig`, `norm_sq_phaseState`, `norm_phasePos_sub_le`, `norm_phaseVel_sub_le`,
  `phasePosCLM`, `phaseVelCLM`, and `mkPhaseStateCLM`.
- **Matrix-induced electrostatic field and perturbation bounds (`ParticleInFourier` namespace)**:
  `matrixElectrostaticField`, `norm_matrixElectrostaticField_sub_le`,
  `norm_matrixElectrostaticField_modeWavevec_sub_le`, and
  `norm_fderiv_matrixElectrostaticField_sub_le`.
- **Exact NUDFT-PIF electrostatic field (`ParticleInFourier` namespace)**:
  `pifElectrostaticField`, `pifElectrostaticField_apply_of_real_shape`,
  `pifElectrostaticField_constParticleConfig`, `contDiff_pifElectrostaticField`,
  `norm_pifElectrostaticField_le`, `pifFieldLipschitzConst`,
  `lipschitzWith_pifElectrostaticField`, and `norm_fderiv_pifElectrostaticField_sub_le`.
- **Phase-space Newton–Lorentz vector field and exact PIF propagator
  (`ParticleInFourier` namespace)**:
  `lorentzPhaseVectorField`, `lorentzPhaseLipschitzConst`, `lipschitzWith_lorentzPhaseVectorField`,
  `contDiff_lorentzPhaseVectorField`, `norm_fderiv_lorentzPhaseVectorField_sub_le`,
  `pifPhaseVectorField`, `pifPhaseLipschitzConst`, `lipschitzWith_pifPhaseVectorField`,
  `contDiff_pifPhaseVectorField`, `norm_fderiv_pifPhaseVectorField_sub_le`, `pifExactPropagator`,
  `hasDerivAt_pifExactPropagator`, and `pifExactPropagator_constParticleConfig`.

## Source correspondence

- Section 2 (`parapif.tex`, lines 191--195): `\eqnlab{velposPIF}` (`PhaseSpace3D`,
  `lorentzPhaseVectorField`, `pifPhaseVectorField`, `pifExactPropagator`).
- Section 3 (`parapif.tex`, lines 203--218): `\eqnlab{scatter_pif}`--`\eqnlab{gather_pif}`
  (`pifElectrostaticField`, `pifElectrostaticField_apply_of_real_shape`).
- Section 5.1 (`parapif.tex`, lines 320--337): `\eqnlab{ppif}`, `\eqnlab{posPIFmatrix}`,
  `\eqnlab{velPIFmatrix}` (`matrixElectrostaticField`, `pifElectrostaticField`).
- Sections 5.2 and 5.4 (`parapif.tex`, lines 345--432): `\lemlab{rhs_bound}`, `\theolab{conv_pic}`,
  `\eqnlab{space_bound_1}` (`norm_matrixElectrostaticField_sub_le`,
  `norm_matrixElectrostaticField_modeWavevec_sub_le`,
  `norm_fderiv_matrixElectrostaticField_sub_le`, `lipschitzWith_pifPhaseVectorField`,
  `contDiff_pifPhaseVectorField`, `norm_fderiv_pifPhaseVectorField_sub_le`).

## Formalization Notes

None.
-/

public section

open Set WithLp
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2407_00485

namespace ParticleInFourier

/-! ### 1. Canonical 3D-3V `N_p`-Particle Phase-Space Carrier -/

/-- Three-dimensional `N_p`-particle configuration space equipped with the Euclidean `ℓ²` norm. -/
abbrev ParticleConfig3D (N_p : ℕ) : Type := PiLp 2 (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3))

/-- Six-dimensional `N_p`-particle phase space `ParticleConfig3D N_p × ParticleConfig3D N_p`
equipped with the Euclidean `ℓ²` product norm. -/
abbrev PhaseSpace3D (N_p : ℕ) : Type := WithLp 2 (ParticleConfig3D N_p × ParticleConfig3D N_p)

/-- Configuration-space position projection `u ↦ x` on `PhaseSpace3D N_p`. -/
def phasePos {N_p : ℕ} (u : PhaseSpace3D N_p) : ParticleConfig3D N_p := u.fst
/-- Definitional unfolding of `phasePos`. -/
lemma phasePos_def {N_p : ℕ} (u : PhaseSpace3D N_p) : phasePos u = u.fst := by rfl

/-- Velocity-space projection `u ↦ v` on `PhaseSpace3D N_p`. -/
def phaseVel {N_p : ℕ} (u : PhaseSpace3D N_p) : ParticleConfig3D N_p := u.snd
/-- Definitional unfolding of `phaseVel`. -/
lemma phaseVel_def {N_p : ℕ} (u : PhaseSpace3D N_p) : phaseVel u = u.snd := by rfl

/-- Phase-space constructor assembling position `x` and velocity `v` into `PhaseSpace3D N_p`. -/
def mkPhaseState {N_p : ℕ} (x v : ParticleConfig3D N_p) : PhaseSpace3D N_p := toLp 2 (x, v)
/-- Definitional unfolding of `mkPhaseState`. -/
lemma mkPhaseState_def {N_p : ℕ} (x v : ParticleConfig3D N_p) :
    mkPhaseState x v = toLp 2 (x, v) := by rfl

/-- Co-located `N_p`-particle configuration placing every particle at `a ∈ ℝ³`. -/
def constParticleConfig (N_p : ℕ) (a : EuclideanSpace ℝ (Fin 3)) : ParticleConfig3D N_p :=
  toLp 2 (fun _ : Fin N_p ↦ a)
/-- Definitional unfolding of `constParticleConfig`. -/
lemma constParticleConfig_def (N_p : ℕ) (a : EuclideanSpace ℝ (Fin 3)) :
    constParticleConfig N_p a = toLp 2 (fun _ : Fin N_p ↦ a) := by rfl
/-- Particle evaluation of `constParticleConfig`. -/
@[simp, grind =] lemma constParticleConfig_apply (N_p : ℕ) (a : EuclideanSpace ℝ (Fin 3))
    (i : Fin N_p) : constParticleConfig N_p a i = a := by rfl
/-- Co-located configuration at the origin is the zero configuration. -/
@[simp, grind =] lemma constParticleConfig_zero (N_p : ℕ) : constParticleConfig N_p 0 = 0 := by
  ext i d; rfl
/-- Additivity of `constParticleConfig`. -/
lemma constParticleConfig_add (N_p : ℕ) (a b : EuclideanSpace ℝ (Fin 3)) :
    constParticleConfig N_p (a + b) = constParticleConfig N_p a + constParticleConfig N_p b := by
  ext i d; rfl
/-- Scalar-multiplication compatibility of `constParticleConfig`. -/
lemma constParticleConfig_smul (N_p : ℕ) (c : ℝ) (a : EuclideanSpace ℝ (Fin 3)) :
    constParticleConfig N_p (c • a) = c • constParticleConfig N_p a := by ext i d; rfl

/-- Position component of `mkPhaseState x v`. -/
@[simp, grind =] lemma phasePos_mkPhaseState {N_p : ℕ} (x v : ParticleConfig3D N_p) :
    phasePos (mkPhaseState x v) = x := by rfl
/-- Velocity component of `mkPhaseState x v`. -/
@[simp, grind =] lemma phaseVel_mkPhaseState {N_p : ℕ} (x v : ParticleConfig3D N_p) :
    phaseVel (mkPhaseState x v) = v := by rfl
/-- Eta-reconstruction of a phase-space state from its position and velocity projections. -/
@[simp, grind =] lemma mkPhaseState_phasePos_phaseVel {N_p : ℕ} (u : PhaseSpace3D N_p) :
    mkPhaseState (phasePos u) (phaseVel u) = u := by rfl
/-- Position projection of the zero phase-space state. -/
@[simp, grind =] lemma phasePos_zero {N_p : ℕ} : phasePos (0 : PhaseSpace3D N_p) = 0 := by rfl
/-- Velocity projection of the zero phase-space state. -/
@[simp, grind =] lemma phaseVel_zero {N_p : ℕ} : phaseVel (0 : PhaseSpace3D N_p) = 0 := by rfl
/-- Additivity of `phasePos`. -/
@[simp, grind =] lemma phasePos_add {N_p : ℕ} (u w : PhaseSpace3D N_p) :
    phasePos (u + w) = phasePos u + phasePos w := by rfl
/-- Additivity of `phaseVel`. -/
@[simp, grind =] lemma phaseVel_add {N_p : ℕ} (u w : PhaseSpace3D N_p) :
    phaseVel (u + w) = phaseVel u + phaseVel w := by rfl
/-- Subtraction compatibility of `phasePos`. -/
@[simp, grind =] lemma phasePos_sub {N_p : ℕ} (u w : PhaseSpace3D N_p) :
    phasePos (u - w) = phasePos u - phasePos w := by rfl
/-- Subtraction compatibility of `phaseVel`. -/
@[simp, grind =] lemma phaseVel_sub {N_p : ℕ} (u w : PhaseSpace3D N_p) :
    phaseVel (u - w) = phaseVel u - phaseVel w := by rfl
/-- Negation compatibility of `phasePos`. -/
@[simp, grind =] lemma phasePos_neg {N_p : ℕ} (u : PhaseSpace3D N_p) :
    phasePos (-u) = -phasePos u := by rfl
/-- Negation compatibility of `phaseVel`. -/
@[simp, grind =] lemma phaseVel_neg {N_p : ℕ} (u : PhaseSpace3D N_p) :
    phaseVel (-u) = -phaseVel u := by rfl
/-- Scalar-multiplication compatibility of `phasePos`. -/
@[simp, grind =] lemma phasePos_smul {N_p : ℕ} (c : ℝ) (u : PhaseSpace3D N_p) :
    phasePos (c • u) = c • phasePos u := by rfl
/-- Scalar-multiplication compatibility of `phaseVel`. -/
@[simp, grind =] lemma phaseVel_smul {N_p : ℕ} (c : ℝ) (u : PhaseSpace3D N_p) :
    phaseVel (c • u) = c • phaseVel u := by rfl
/-- Assembling zero position and zero velocity gives `0`. -/
@[simp, grind =] lemma mkPhaseState_zero {N_p : ℕ} :
    mkPhaseState (0 : ParticleConfig3D N_p) 0 = 0 := by rfl
/-- Componentwise addition of `mkPhaseState`. -/
lemma mkPhaseState_add {N_p : ℕ} (x₁ v₁ x₂ v₂ : ParticleConfig3D N_p) :
    mkPhaseState (x₁ + x₂) (v₁ + v₂) = mkPhaseState x₁ v₁ + mkPhaseState x₂ v₂ := by rfl
/-- Componentwise subtraction of `mkPhaseState`. -/
lemma mkPhaseState_sub {N_p : ℕ} (x₁ v₁ x₂ v₂ : ParticleConfig3D N_p) :
    mkPhaseState (x₁ - x₂) (v₁ - v₂) = mkPhaseState x₁ v₁ - mkPhaseState x₂ v₂ := by rfl
/-- Componentwise scalar multiplication of `mkPhaseState`. -/
lemma mkPhaseState_smul {N_p : ℕ} (c : ℝ) (x v : ParticleConfig3D N_p) :
    mkPhaseState (c • x) (c • v) = c • mkPhaseState x v := by rfl

/-- Extensionality for `PhaseSpace3D N_p` via `phasePos` and `phaseVel`. -/
lemma phaseState_ext {N_p : ℕ} {u w : PhaseSpace3D N_p}
    (hx : phasePos u = phasePos w) (hv : phaseVel u = phaseVel w) : u = w := by
  rw [← mkPhaseState_phasePos_phaseVel u, ← mkPhaseState_phasePos_phaseVel w, hx, hv]

/-- Squared `L²` phase-space norm identity `‖u‖² = ‖phasePos u‖² + ‖phaseVel u‖²`. -/
theorem norm_sq_phaseState {N_p : ℕ} (u : PhaseSpace3D N_p) :
    ‖u‖ ^ 2 = ‖phasePos u‖ ^ 2 + ‖phaseVel u‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 u

/-- Position-projection `L²` contraction `‖phasePos u - phasePos w‖ ≤ ‖u - w‖`. -/
theorem norm_phasePos_sub_le {N_p : ℕ} (u w : PhaseSpace3D N_p) :
    ‖phasePos u - phasePos w‖ ≤ ‖u - w‖ := by
  have hsq : ‖phasePos (u - w)‖ ^ 2 ≤ ‖u - w‖ ^ 2 := by
    nlinarith [norm_sq_phaseState (u - w), sq_nonneg ‖phaseVel (u - w)‖]
  simpa only [phasePos_sub] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Velocity-projection `L²` contraction `‖phaseVel u - phaseVel w‖ ≤ ‖u - w‖`. -/
theorem norm_phaseVel_sub_le {N_p : ℕ} (u w : PhaseSpace3D N_p) :
    ‖phaseVel u - phaseVel w‖ ≤ ‖u - w‖ := by
  have hsq : ‖phaseVel (u - w)‖ ^ 2 ≤ ‖u - w‖ ^ 2 := by
    nlinarith [norm_sq_phaseState (u - w), sq_nonneg ‖phasePos (u - w)‖]
  simpa only [phaseVel_sub] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Continuous linear position projection `PhaseSpace3D N_p →L[ℝ] ParticleConfig3D N_p`. -/
noncomputable def phasePosCLM (N_p : ℕ) : PhaseSpace3D N_p →L[ℝ] ParticleConfig3D N_p :=
  WithLp.fstL 2 ℝ (ParticleConfig3D N_p) (ParticleConfig3D N_p)

/-- Definitional unfolding of `phasePosCLM`. -/
lemma phasePosCLM_def (N_p : ℕ) :
    phasePosCLM N_p = WithLp.fstL 2 ℝ (ParticleConfig3D N_p) (ParticleConfig3D N_p) := by rfl

/-- Evaluation of `phasePosCLM` agrees with `phasePos`. -/
@[simp, grind =] lemma phasePosCLM_apply {N_p : ℕ} (u : PhaseSpace3D N_p) :
    phasePosCLM N_p u = phasePos u := by rfl

/-- Continuous linear velocity projection `PhaseSpace3D N_p →L[ℝ] ParticleConfig3D N_p`. -/
noncomputable def phaseVelCLM (N_p : ℕ) : PhaseSpace3D N_p →L[ℝ] ParticleConfig3D N_p :=
  WithLp.sndL 2 ℝ (ParticleConfig3D N_p) (ParticleConfig3D N_p)

/-- Definitional unfolding of `phaseVelCLM`. -/
lemma phaseVelCLM_def (N_p : ℕ) :
    phaseVelCLM N_p = WithLp.sndL 2 ℝ (ParticleConfig3D N_p) (ParticleConfig3D N_p) := by rfl

/-- Evaluation of `phaseVelCLM` agrees with `phaseVel`. -/
@[simp, grind =] lemma phaseVelCLM_apply {N_p : ℕ} (u : PhaseSpace3D N_p) :
    phaseVelCLM N_p u = phaseVel u := by rfl

/-- Continuous linear constructor mapping `(x, v)` to `mkPhaseState x v` in `PhaseSpace3D N_p`. -/
noncomputable def mkPhaseStateCLM (N_p : ℕ) :
    (ParticleConfig3D N_p × ParticleConfig3D N_p) →L[ℝ] PhaseSpace3D N_p :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (ParticleConfig3D N_p) (ParticleConfig3D N_p)).symm.toContinuousLinearMap

/-- Definitional unfolding of `mkPhaseStateCLM`. -/
lemma mkPhaseStateCLM_def (N_p : ℕ) :
    mkPhaseStateCLM N_p = (WithLp.prodContinuousLinearEquiv 2 ℝ
      (ParticleConfig3D N_p) (ParticleConfig3D N_p)).symm.toContinuousLinearMap := by rfl

/-- Evaluation of `mkPhaseStateCLM` agrees with `mkPhaseState`. -/
@[simp, grind =] lemma mkPhaseStateCLM_apply {N_p : ℕ}
    (p : ParticleConfig3D N_p × ParticleConfig3D N_p) :
    mkPhaseStateCLM N_p p = mkPhaseState p.1 p.2 := by rfl

/-! ### 2. Matrix-Induced Electrostatic Field & Fréchet Derivative Perturbation -/

/-- Three-dimensional `N_p`-particle electrostatic field induced by an arbitrary particle-to-Fourier
interpolation matrix `P : Matrix (Mode3D N) (Fin N_p) ℂ`, with `(i, d)`-component
`(((Pᴴ * poissonFourierMatrix wavevec d * P) *ᵥ fun _ ↦ (q_e : ℂ)) i).re`. -/
noncomputable def matrixElectrostaticField {N N_p : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (q_e : ℝ)
    (P : Matrix (Mode3D N) (Fin N_p) ℂ) : ParticleConfig3D N_p :=
  toLp 2 fun i ↦ toLp 2 fun d ↦
    (((Pᴴ * poissonFourierMatrix wavevec d * P) *ᵥ fun _ ↦ (q_e : ℂ)) i).re

/-- Definitional unfolding of `matrixElectrostaticField`. -/
lemma matrixElectrostaticField_def {N N_p : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (q_e : ℝ)
    (P : Matrix (Mode3D N) (Fin N_p) ℂ) :
    matrixElectrostaticField wavevec q_e P =
      toLp 2 fun i ↦ toLp 2 fun d ↦
        (((Pᴴ * poissonFourierMatrix wavevec d * P) *ᵥ fun _ ↦ (q_e : ℂ)) i).re := by rfl

/-- Coordinatewise formula for `matrixElectrostaticField`. -/
@[simp, grind =]
lemma matrixElectrostaticField_apply {N N_p : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (q_e : ℝ)
    (P : Matrix (Mode3D N) (Fin N_p) ℂ) (i : Fin N_p) (d : Fin 3) :
    matrixElectrostaticField wavevec q_e P i d =
      (((Pᴴ * poissonFourierMatrix wavevec d * P) *ᵥ fun _ ↦ (q_e : ℂ)) i).re := by rfl

/-- Zero particle charge produces zero electrostatic field. -/
@[simp, grind =]
lemma matrixElectrostaticField_zero_charge {N N_p : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (P : Matrix (Mode3D N) (Fin N_p) ℂ) :
    matrixElectrostaticField wavevec 0 P = 0 := by
  ext i d
  have hzero : (fun _ : Fin N_p ↦ ((0 : ℝ) : ℂ)) = 0 := by ext; simp
  rw [matrixElectrostaticField_apply, hzero, Matrix.mulVec_zero, Pi.zero_apply, Complex.zero_re]
  rfl

/-- The zero interpolation matrix produces zero electrostatic field. -/
@[simp, grind =]
lemma matrixElectrostaticField_zero_matrix {N N_p : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (q_e : ℝ) :
    matrixElectrostaticField wavevec q_e (0 : Matrix (Mode3D N) (Fin N_p) ℂ) = 0 := by
  ext i d; simp [matrixElectrostaticField_apply]

private lemma matrixElectrostaticField_apply_eq_sum {N N_p : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (q_e : ℝ)
    (P : Matrix (Mode3D N) (Fin N_p) ℂ) (i : Fin N_p) (d : Fin 3) :
    matrixElectrostaticField wavevec q_e P i d =
      q_e * ∑ l : Mode3D N,
        (star (P l i) * poissonFourierEntry (wavevec l) d * (∑ j : Fin N_p, P l j)).re := by
  rw [matrixElectrostaticField_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  have hterm : ∀ l : Mode3D N,
      (Pᴴ i l * ((poissonFourierMatrix wavevec d *ᵥ (P *ᵥ fun _ : Fin N_p ↦ (q_e : ℂ))) l)) =
        (q_e : ℂ) * (star (P l i) * poissonFourierEntry (wavevec l) d * ∑ j : Fin N_p, P l j) := by
    intro l
    rw [Matrix.conjTranspose_apply, poissonFourierMatrix_def, Matrix.mulVec_diagonal]
    have hPq : (P *ᵥ fun _ : Fin N_p ↦ (q_e : ℂ)) l = (q_e : ℂ) * ∑ j : Fin N_p, P l j := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul]; ring
    rw [hPq]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]

section MatrixL2Perturbation

open scoped Matrix.Norms.L2Operator

/-- `L²` force perturbation bound between two matrix-induced electrostatic fields in terms of the
Euclidean `ℓ² → ℓ²` operator norm. -/
theorem norm_matrixElectrostaticField_sub_le {N N_p : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (q_e : ℝ)
    (P P_h : Matrix (Mode3D N) (Fin N_p) ℂ) :
    ‖matrixElectrostaticField wavevec q_e P - matrixElectrostaticField wavevec q_e P_h‖ ≤
      Real.sqrt (3 * (N_p : ℝ)) * |q_e| * (∑ d : Fin 3, ‖poissonFourierMatrix wavevec d‖) *
        ‖P - P_h‖ * (‖P‖ + ‖P_h‖) := by
  let qVec : EuclideanSpace ℂ (Fin N_p) := toLp 2 (fun _ : Fin N_p ↦ (q_e : ℂ))
  have hq_norm : ‖qVec‖ ≤ Real.sqrt (N_p : ℝ) * |q_e| := by
    have hsq : ‖qVec‖ ^ 2 = (N_p : ℝ) * |q_e| ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [qVec]
    have hrhs : (Real.sqrt (N_p : ℝ) * |q_e|) ^ 2 = (N_p : ℝ) * |q_e| ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N_p)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq.trans_le hrhs.symm.le)
  have hcoord : ∀ d : Fin 3, ∑ i : Fin N_p,
      (matrixElectrostaticField wavevec q_e P i d -
        matrixElectrostaticField wavevec q_e P_h i d) ^ 2 ≤
      ‖poissonFourierMatrix wavevec d‖ ^ 2 *
        (‖P - P_h‖ * (‖P‖ + ‖P_h‖) * (Real.sqrt (N_p : ℝ) * |q_e|)) ^ 2 := fun d ↦ by
    let M := Pᴴ * poissonFourierMatrix wavevec d * P - P_hᴴ * poissonFourierMatrix wavevec d * P_h
    let w : EuclideanSpace ℂ (Fin N_p) := (EuclideanSpace.equiv (Fin N_p) ℂ).symm (M *ᵥ qVec.ofLp)
    have hre : ∀ i : Fin N_p, (matrixElectrostaticField wavevec q_e P i d -
        matrixElectrostaticField wavevec q_e P_h i d) ^ 2 ≤ ‖w i‖ ^ 2 := fun i ↦ by
      have hwi : (w i).re = matrixElectrostaticField wavevec q_e P i d -
          matrixElectrostaticField wavevec q_e P_h i d := by simp [w, M, qVec, Matrix.sub_mulVec]
      rw [← hwi, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (w i)) 2
    have hw_le : ‖w‖ ≤ ‖poissonFourierMatrix wavevec d‖ *
        (‖P - P_h‖ * (‖P‖ + ‖P_h‖) * (Real.sqrt (N_p : ℝ) * |q_e|)) :=
      ((M.l2_opNorm_mulVec qVec).trans (mul_le_mul
        (l2_opNorm_conjTranspose_mul_sub_le _ P P_h) hq_norm
        (norm_nonneg _) (by positivity))).trans_eq (by ring)
    exact (Finset.sum_le_sum fun i _ ↦ hre i).trans
      (((EuclideanSpace.norm_sq_eq w).symm.trans_le
        (pow_le_pow_left₀ (norm_nonneg w) hw_le 2)).trans_eq (mul_pow _ _ 2))
  have hnorm_sq :
      ‖matrixElectrostaticField wavevec q_e P - matrixElectrostaticField wavevec q_e P_h‖ ^ 2 =
        ∑ d : Fin 3, ∑ i : Fin N_p,
          (matrixElectrostaticField wavevec q_e P i d -
            matrixElectrostaticField wavevec q_e P_h i d) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [PiLp.sub_apply, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_comm
  let S := ∑ d : Fin 3, ‖poissonFourierMatrix wavevec d‖
  have hsum_sq_le : (∑ d : Fin 3, ‖poissonFourierMatrix wavevec d‖ ^ 2) ≤ S ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  have hsqrt_le : Real.sqrt (N_p : ℝ) ≤ Real.sqrt (3 * (N_p : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) N_p])
  set R := Real.sqrt (3 * (N_p : ℝ)) * |q_e| * S * ‖P - P_h‖ * (‖P‖ + ‖P_h‖)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hnorm_sq]
  calc
    ∑ d : Fin 3, ∑ i : Fin N_p,
        (matrixElectrostaticField wavevec q_e P i d -
          matrixElectrostaticField wavevec q_e P_h i d) ^ 2
      ≤ (∑ d : Fin 3, ‖poissonFourierMatrix wavevec d‖ ^ 2) *
          (‖P - P_h‖ * (‖P‖ + ‖P_h‖) * (Real.sqrt (N_p : ℝ) * |q_e|)) ^ 2 :=
        (Finset.sum_le_sum fun d _ ↦ hcoord d).trans_eq (Finset.sum_mul _ _ _).symm
    _ ≤ S ^ 2 * (‖P - P_h‖ * (‖P‖ + ‖P_h‖) * (Real.sqrt (3 * (N_p : ℝ)) * |q_e|)) ^ 2 :=
        mul_le_mul hsum_sq_le (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg q_e)) (by positivity)) 2)
          (by positivity) (sq_nonneg S)
    _ = R ^ 2 := by dsimp [R]; ring

/-- Resolution-independent `L²` force perturbation bound for `modeWavevec L` (`0 < L`). -/
theorem norm_matrixElectrostaticField_modeWavevec_sub_le {N N_p : ℕ} {L : ℝ} (hL : 0 < L)
    (q_e : ℝ) (P P_h : Matrix (Mode3D N) (Fin N_p) ℂ) :
    ‖matrixElectrostaticField (modeWavevec L) q_e P -
        matrixElectrostaticField (modeWavevec L) q_e P_h‖ ≤
      (3 * Real.sqrt (3 * (N_p : ℝ)) * |q_e| * (L / (2 * Real.pi))) *
        ‖P - P_h‖ * (‖P‖ + ‖P_h‖) := by
  have hsum : (∑ d : Fin 3, ‖poissonFourierMatrix (modeWavevec (N := N) L) d‖) ≤
      3 * (L / (2 * Real.pi)) :=
    (Finset.sum_le_sum fun d _ ↦
      l2_opNorm_poissonFourierMatrix_modeWavevec_le hL d).trans_eq (by simp)
  have hle : Real.sqrt (3 * (N_p : ℝ)) * |q_e| *
      (∑ d : Fin 3, ‖poissonFourierMatrix (modeWavevec (N := N) L) d‖) *
      ‖P - P_h‖ * (‖P‖ + ‖P_h‖) ≤
      Real.sqrt (3 * (N_p : ℝ)) * |q_e| * (3 * (L / (2 * Real.pi))) *
      ‖P - P_h‖ * (‖P‖ + ‖P_h‖) := by gcongr
  exact ((norm_matrixElectrostaticField_sub_le (modeWavevec L) q_e P P_h).trans hle).trans_eq
    (by ring)

end MatrixL2Perturbation

private noncomputable def particleConfigBasisSum {N_p : ℕ}
    (c : Fin N_p → Fin 3 → (ParticleConfig3D N_p →L[ℝ] ℝ)) :
    ParticleConfig3D N_p →L[ℝ] ParticleConfig3D N_p :=
  (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin N_p ↦
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun d : Fin 3 ↦ c i d))

private lemma particleConfigBasisSum_apply {N_p : ℕ}
    (c : Fin N_p → Fin 3 → (ParticleConfig3D N_p →L[ℝ] ℝ))
    (h : ParticleConfig3D N_p) (i : Fin N_p) (d : Fin 3) :
    particleConfigBasisSum c h i d = c i d h := rfl

private lemma hasFDerivAt_particleConfig {N_p : ℕ}
    {F : ParticleConfig3D N_p → ParticleConfig3D N_p}
    {c : Fin N_p → Fin 3 → (ParticleConfig3D N_p →L[ℝ] ℝ)} {x : ParticleConfig3D N_p}
    (hc : ∀ i d, HasFDerivAt (fun y ↦ F y i d) (c i d) x) :
    HasFDerivAt F (particleConfigBasisSum c) x := by
  have heq : F = fun y ↦
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3))).symm
        (fun i ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun d ↦ F y i d)) := by ext y i d; rfl
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hasFDerivAt_pi.mpr fun i ↦
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x
        (hasFDerivAt_pi.mpr fun d ↦ hc i d))

private lemma norm_particleConfigBasisSum_le {N_p : ℕ}
    (c : Fin N_p → Fin 3 → (ParticleConfig3D N_p →L[ℝ] ℝ)) {A : ℝ} (hA : 0 ≤ A)
    (hc : ∀ i d, ‖c i d‖ ≤ A) :
    ‖particleConfigBasisSum c‖ ≤ Real.sqrt (3 * (N_p : ℝ)) * A := by
  refine (particleConfigBasisSum c).opNorm_le_bound (by positivity) fun h ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2]; simp_rw [EuclideanSpace.norm_sq_eq, particleConfigBasisSum_apply]
  calc
    ∑ i : Fin N_p, ∑ d : Fin 3, ‖c i d h‖ ^ 2
      ≤ ∑ _i : Fin N_p, ∑ _d : Fin 3, (A * ‖h‖) ^ 2 := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun d _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          (((c i d).le_opNorm h).trans (mul_le_mul_of_nonneg_right (hc i d) (norm_nonneg h))) 2
    _ = 3 * (N_p : ℝ) * (A * ‖h‖) ^ 2 := by simp; ring
    _ = (Real.sqrt (3 * (N_p : ℝ)) * A * ‖h‖) ^ 2 := by
        rw [mul_pow (Real.sqrt _ * A), mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]; ring

private lemma particleConfigBasisSum_sub {N_p : ℕ}
    (c₁ c₂ : Fin N_p → Fin 3 → (ParticleConfig3D N_p →L[ℝ] ℝ)) :
    particleConfigBasisSum c₁ - particleConfigBasisSum c₂ =
      particleConfigBasisSum (fun i d ↦ c₁ i d - c₂ i d) := by
  ext h i d; simp only [sub_apply, PiLp.sub_apply, particleConfigBasisSum_apply]

private noncomputable def matrixFieldEntryCLM {N N_p : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (P : ParticleConfig3D N_p → Matrix (Mode3D N) (Fin N_p) ℂ)
    (x : ParticleConfig3D N_p) (i : Fin N_p) (d : Fin 3) (l : Mode3D N) :
    ParticleConfig3D N_p →L[ℝ] ℂ :=
  (poissonFourierEntry (wavevec l) d * ∑ j : Fin N_p, P x l j) •
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (fun y ↦ P y l i) x)) +
    (star (P x l i) * poissonFourierEntry (wavevec l) d) •
      ∑ j : Fin N_p, fderiv ℝ (fun y ↦ P y l j) x

private noncomputable def matrixFieldCoordCLM {N N_p : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (q_e : ℝ)
    (P : ParticleConfig3D N_p → Matrix (Mode3D N) (Fin N_p) ℂ)
    (x : ParticleConfig3D N_p) (i : Fin N_p) (d : Fin 3) :
    ParticleConfig3D N_p →L[ℝ] ℝ :=
  q_e • ∑ l : Mode3D N, Complex.reCLM.comp (matrixFieldEntryCLM wavevec P x i d l)

private lemma hasFDerivAt_matrixField_coord {N N_p : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (q_e : ℝ)
    {P : ParticleConfig3D N_p → Matrix (Mode3D N) (Fin N_p) ℂ}
    {x : ParticleConfig3D N_p} (hdiff : ∀ l j, DifferentiableAt ℝ (fun y ↦ P y l j) x)
    (i : Fin N_p) (d : Fin 3) :
    HasFDerivAt (fun y ↦ matrixElectrostaticField wavevec q_e (P y) i d)
      (matrixFieldCoordCLM wavevec q_e P x i d) x := by
  simp_rw [matrixElectrostaticField_apply_eq_sum]
  refine (HasFDerivAt.fun_sum (A' := fun l ↦
    Complex.reCLM.comp (matrixFieldEntryCLM wavevec P x i d l)) fun l _ ↦ ?_).const_mul q_e
  have hstar := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (hdiff l i).hasFDerivAt
  have hsum := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (hdiff l j).hasFDerivAt
  have hprod1 : HasFDerivAt (fun y ↦ star (P y l i) * poissonFourierEntry (wavevec l) d)
      (poissonFourierEntry (wavevec l) d •
        (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (fun y ↦ P y l i) x))) x := by
    simpa [mul_comm] using hstar.mul_const (poissonFourierEntry (wavevec l) d)
  refine (Complex.reCLM.hasFDerivAt.comp x (hprod1.mul hsum)).congr_fderiv ?_
  ext h; simp only [matrixFieldEntryCLM, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    smul_eq_mul]; congr 1; ring

private lemma norm_quadDerivTerm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (κ z₁ z₂ s₁ s₂ : ℂ) (a₁ a₂ ds₁ ds₂ : E →L[ℝ] ℂ)
    {N_r M D ε₀ ε₁ : ℝ} (hNr : 0 ≤ N_r) (hM : 0 ≤ M) (hε₀ : 0 ≤ ε₀)
    (hz₁ : ‖z₁‖ ≤ M) (hz_sub : ‖z₁ - z₂‖ ≤ ε₀)
    (hs₁ : ‖s₁‖ ≤ N_r * M) (hs_sub : ‖s₁ - s₂‖ ≤ N_r * ε₀)
    (ha₂ : ‖a₂‖ ≤ D) (ha_sub : ‖a₁ - a₂‖ ≤ ε₁)
    (hds₂ : ‖ds₂‖ ≤ N_r * D) (hds_sub : ‖ds₁ - ds₂‖ ≤ N_r * ε₁) :
    ‖((κ * s₁) • a₁ + (star z₁ * κ) • ds₁) - ((κ * s₂) • a₂ + (star z₂ * κ) • ds₂)‖ ≤
      2 * N_r * ‖κ‖ * (M * ε₁ + D * ε₀) := by
  have hdecomp : ((κ * s₁) • a₁ + (star z₁ * κ) • ds₁) - ((κ * s₂) • a₂ + (star z₂ * κ) • ds₂) =
      ((κ * s₁) • (a₁ - a₂) + (κ * (s₁ - s₂)) • a₂) +
        ((star z₁ * κ) • (ds₁ - ds₂) + (star (z₁ - z₂) * κ) • ds₂) := by
    ext h; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, star_sub]; ring
  have ht1 : ‖(κ * s₁) • (a₁ - a₂)‖ ≤ ‖κ‖ * (N_r * M) * ε₁ := by
    rw [norm_smul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs₁ (norm_nonneg _)) ha_sub
      (norm_nonneg _) (by positivity)
  have ht2 : ‖(κ * (s₁ - s₂)) • a₂‖ ≤ ‖κ‖ * (N_r * ε₀) * D := by
    rw [norm_smul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs_sub (norm_nonneg _)) ha₂
      (norm_nonneg _) (by positivity)
  have ht3 : ‖(star z₁ * κ) • (ds₁ - ds₂)‖ ≤ M * ‖κ‖ * (N_r * ε₁) := by
    rw [norm_smul, norm_mul, norm_star]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hz₁ (norm_nonneg _)) hds_sub
      (norm_nonneg _) (by positivity)
  have ht4 : ‖(star (z₁ - z₂) * κ) • ds₂‖ ≤ ε₀ * ‖κ‖ * (N_r * D) := by
    rw [norm_smul, norm_mul, norm_star]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hz_sub (norm_nonneg _)) hds₂
      (norm_nonneg _) (by positivity)
  rw [hdecomp]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2))
    ((norm_add_le _ _).trans (add_le_add ht3 ht4)))).trans_eq (by ring)

/-- Fréchet-derivative perturbation bound between two differentiable matrix-induced electrostatic
field maps `y ↦ matrixElectrostaticField wavevec q_e (P₁ y)` and
`y ↦ matrixElectrostaticField wavevec q_e (P₂ y)` at `x : ParticleConfig3D N_p`. -/
theorem norm_fderiv_matrixElectrostaticField_sub_le {N N_p : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (q_e : ℝ)
    {P₁ P₂ : ParticleConfig3D N_p → Matrix (Mode3D N) (Fin N_p) ℂ}
    {x : ParticleConfig3D N_p} {M D ε₀ ε₁ : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hdiff₁ : ∀ l j, DifferentiableAt ℝ (fun y ↦ P₁ y l j) x)
    (hdiff₂ : ∀ l j, DifferentiableAt ℝ (fun y ↦ P₂ y l j) x)
    (hP₁_le : ∀ l j, ‖P₁ x l j‖ ≤ M) (hP_sub : ∀ l j, ‖P₁ x l j - P₂ x l j‖ ≤ ε₀)
    (hDP₂_le : ∀ l j, ‖fderiv ℝ (fun y ↦ P₂ y l j) x‖ ≤ D)
    (hDP_sub : ∀ l j, ‖fderiv ℝ (fun y ↦ P₁ y l j) x - fderiv ℝ (fun y ↦ P₂ y l j) x‖ ≤ ε₁) :
    ‖fderiv ℝ (fun y ↦ matrixElectrostaticField wavevec q_e (P₁ y)) x -
        fderiv ℝ (fun y ↦ matrixElectrostaticField wavevec q_e (P₂ y)) x‖ ≤
      2 * Real.sqrt (3 * ((N_p : ℝ) ^ 3)) * |q_e| *
        (∑ l : Mode3D N, ∑ d : Fin 3, ‖poissonFourierEntry (wavevec l) d‖) *
        (M * ε₁ + D * ε₀) := by
  rw [(hasFDerivAt_particleConfig (hasFDerivAt_matrixField_coord wavevec q_e hdiff₁)).fderiv,
    (hasFDerivAt_particleConfig (hasFDerivAt_matrixField_coord wavevec q_e hdiff₂)).fderiv,
    particleConfigBasisSum_sub]
  set W := ∑ l : Mode3D N, ∑ d : Fin 3, ‖poissonFourierEntry (wavevec l) d‖
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set A := 2 * (N_p : ℝ) * |q_e| * W * (M * ε₁ + D * ε₀)
  have hA_nonneg : 0 ≤ A := by positivity
  have hre1 : ‖Complex.reCLM‖ ≤ 1 := Complex.reCLM.opNorm_le_bound zero_le_one fun z ↦ by
    simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have hconj1 : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 :=
    Complex.conjCLE.toContinuousLinearMap.opNorm_le_bound zero_le_one fun _ ↦ by simp
  have hc_bound : ∀ (i : Fin N_p) (d : Fin 3),
      ‖matrixFieldCoordCLM wavevec q_e P₁ x i d -
        matrixFieldCoordCLM wavevec q_e P₂ x i d‖ ≤ A := fun i d ↦ by
    have hc_sub : matrixFieldCoordCLM wavevec q_e P₁ x i d -
        matrixFieldCoordCLM wavevec q_e P₂ x i d =
        q_e • ∑ l : Mode3D N, Complex.reCLM.comp
          (matrixFieldEntryCLM wavevec P₁ x i d l - matrixFieldEntryCLM wavevec P₂ x i d l) := by
      ext h; simp [matrixFieldCoordCLM, mul_sub]
    rw [hc_sub, norm_smul, Real.norm_eq_abs]
    have hsum_le : ‖∑ l : Mode3D N, Complex.reCLM.comp
          (matrixFieldEntryCLM wavevec P₁ x i d l - matrixFieldEntryCLM wavevec P₂ x i d l)‖ ≤
        ∑ l : Mode3D N, 2 * (N_p : ℝ) * ‖poissonFourierEntry (wavevec l) d‖ *
          (M * ε₁ + D * ε₀) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) hre1)).trans
          (norm_quadDerivTerm_sub_le (D := D) (ε₁ := ε₁) (poissonFourierEntry (wavevec l) d)
            (P₁ x l i) (P₂ x l i) (∑ j : Fin N_p, P₁ x l j) (∑ j : Fin N_p, P₂ x l j)
            (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (fun y ↦ P₁ y l i) x))
            (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (fun y ↦ P₂ y l i) x))
            (∑ j : Fin N_p, fderiv ℝ (fun y ↦ P₁ y l j) x)
            (∑ j : Fin N_p, fderiv ℝ (fun y ↦ P₂ y l j) x)
            (Nat.cast_nonneg N_p) hM hε₀ (hP₁_le l i) (hP_sub l i)
            ((norm_sum_le _ _).trans
              (by simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hP₁_le l j))
            (by rw [← Finset.sum_sub_distrib]; exact (norm_sum_le _ _).trans
                  (by simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hP_sub l j))
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              ((mul_le_of_le_one_left (norm_nonneg _) hconj1).trans (hDP₂_le l i)))
            (by rw [← ContinuousLinearMap.comp_sub]
                exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  ((mul_le_of_le_one_left (norm_nonneg _) hconj1).trans (hDP_sub l i)))
            ((norm_sum_le _ _).trans
              (by simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hDP₂_le l j))
            (by rw [← Finset.sum_sub_distrib]; exact (norm_sum_le _ _).trans
                  (by simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hDP_sub l j))))
    have hle_W : (∑ l : Mode3D N, ‖poissonFourierEntry (wavevec l) d‖) ≤ W :=
      Finset.sum_le_sum fun l _ ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ d)
    calc
      |q_e| * ‖∑ l : Mode3D N, Complex.reCLM.comp
          (matrixFieldEntryCLM wavevec P₁ x i d l - matrixFieldEntryCLM wavevec P₂ x i d l)‖
        ≤ |q_e| * ∑ l : Mode3D N,
            2 * (N_p : ℝ) * ‖poissonFourierEntry (wavevec l) d‖ * (M * ε₁ + D * ε₀) :=
          mul_le_mul_of_nonneg_left hsum_le (abs_nonneg q_e)
      _ = 2 * (N_p : ℝ) * |q_e| *
            (∑ l : Mode3D N, ‖poissonFourierEntry (wavevec l) d‖) * (M * ε₁ + D * ε₀) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ A := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle_W (by positivity)) (by positivity)
  refine (norm_particleConfigBasisSum_le _ hA_nonneg hc_bound).trans_eq ?_
  have hsqrt_eq : Real.sqrt (3 * (N_p : ℝ)) * (N_p : ℝ) = Real.sqrt (3 * ((N_p : ℝ) ^ 3)) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp
      (by rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring)
  dsimp [A]
  calc
    Real.sqrt (3 * (N_p : ℝ)) * (2 * (N_p : ℝ) * |q_e| * W * (M * ε₁ + D * ε₀))
      = 2 * (Real.sqrt (3 * (N_p : ℝ)) * (N_p : ℝ)) * |q_e| * W * (M * ε₁ + D * ε₀) := by ring
    _ = 2 * Real.sqrt (3 * ((N_p : ℝ) ^ 3)) * |q_e| * W * (M * ε₁ + D * ε₀) := by rw [hsqrt_eq]

/-! ### 2b. Exact NUDFT-PIF Electrostatic Field, Phase-Space Vector Field, and Exact Flow -/

/-- Exact NUDFT Particle-in-Fourier self-consistent electrostatic field
`matrixElectrostaticField wavevec q_e (nudftMatrix L S_k wavevec (fun j ↦ x j))` on
`ParticleConfig3D N_p`. -/
noncomputable def pifElectrostaticField {N N_p : ℕ} (L q_e : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (x : ParticleConfig3D N_p) : ParticleConfig3D N_p :=
  matrixElectrostaticField wavevec q_e (nudftMatrix L S_k wavevec (fun j ↦ x j))

/-- Definitional unfolding of `pifElectrostaticField`. -/
lemma pifElectrostaticField_def {N N_p : ℕ} (L q_e : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (x : ParticleConfig3D N_p) :
    pifElectrostaticField L q_e S_k wavevec x =
      matrixElectrostaticField wavevec q_e (nudftMatrix L S_k wavevec (fun j ↦ x j)) := by rfl

/-- Coordinatewise formula for `pifElectrostaticField`. -/
@[simp, grind =]
lemma pifElectrostaticField_apply {N N_p : ℕ} (L q_e : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (x : ParticleConfig3D N_p)
    (i : Fin N_p) (d : Fin 3) :
    pifElectrostaticField L q_e S_k wavevec x i d =
      ((((nudftMatrix L S_k wavevec (fun j ↦ x j))ᴴ *
        poissonFourierMatrix wavevec d *
        nudftMatrix L S_k wavevec (fun j ↦ x j)) *ᵥ fun _ ↦ (q_e : ℂ)) i).re := by rfl

/-- Explicit real trigonometric expansion of `pifElectrostaticField` for real-valued Fourier shape
weights `S_k = fun l ↦ (s l : ℂ)` on a cubic domain of side length `0 < L`. -/
theorem pifElectrostaticField_apply_of_real_shape {N N_p : ℕ} {L : ℝ} (hL : 0 < L) (q_e : ℝ)
    (s : Mode3D N → ℝ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (x : ParticleConfig3D N_p) (i : Fin N_p) (d : Fin 3) :
    pifElectrostaticField L q_e (fun l ↦ (s l : ℂ)) wavevec x i d =
      (q_e / L ^ 3) * ∑ l : Mode3D N,
        if wavevec l = 0 then 0
        else ((s l) ^ 2 * wavevec l d / ‖wavevec l‖ ^ 2) *
          ∑ j : Fin N_p, Real.sin ⟪wavevec l, x i - x j⟫_ℝ := by
  have hL3 : 0 < L ^ 3 := pow_pos hL 3
  have hinv_mul : (Real.sqrt (L ^ 3) : ℂ)⁻¹ * (Real.sqrt (L ^ 3) : ℂ)⁻¹ = ((L ^ 3 : ℝ) : ℂ)⁻¹ := by
    rw [← mul_inv]; congr 1; exact_mod_cast Real.mul_self_sqrt hL3.le
  rw [pifElectrostaticField_def, matrixElectrostaticField_apply_eq_sum]
  have hterm : ∀ l : Mode3D N,
      (star (nudftMatrix L (fun m ↦ (s m : ℂ)) wavevec (fun j ↦ x j) l i) *
        poissonFourierEntry (wavevec l) d *
        ∑ j : Fin N_p, nudftMatrix L (fun m ↦ (s m : ℂ)) wavevec (fun r ↦ x r) l j).re =
      (L ^ 3)⁻¹ * (if wavevec l = 0 then 0
        else ((s l) ^ 2 * wavevec l d / ‖wavevec l‖ ^ 2) *
          ∑ j : Fin N_p, Real.sin ⟪wavevec l, x i - x j⟫_ℝ) := fun l ↦ by
    rw [nudftMatrix_apply]; simp_rw [nudftMatrix_apply]
    by_cases hk : wavevec l = 0
    · simp [poissonFourierEntry_def, hk]
    · simp only [hk, ↓reduceIte, poissonFourierEntry_def]
      have hconj_exp : star (Complex.exp (-Complex.I * ((⟪wavevec l, x i⟫_ℝ : ℝ) : ℂ))) =
          Complex.exp (Complex.I * ((⟪wavevec l, x i⟫_ℝ : ℝ) : ℂ)) := by
        rw [RCLike.star_def, ← Complex.exp_conj]; congr 1; simp
      rw [star_mul', star_mul', star_inv₀, hconj_exp]
      simp only [RCLike.star_def, Complex.conj_ofReal]
      have hexp_pair : ∀ j : Fin N_p,
          Complex.exp (Complex.I * ((⟪wavevec l, x i⟫_ℝ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ)) =
          Complex.exp ((((⟪wavevec l, x i - x j⟫_ℝ : ℝ)) : ℂ) * Complex.I) := fun j ↦ by
        rw [← Complex.exp_add]; congr 1; rw [inner_sub_right]; push_cast; ring
      have halg : (Real.sqrt (L ^ 3) : ℂ)⁻¹ * (s l : ℂ) *
            Complex.exp (Complex.I * ((⟪wavevec l, x i⟫_ℝ : ℝ) : ℂ)) *
            (-Complex.I * (wavevec l d : ℂ) / ((‖wavevec l‖ ^ 2 : ℝ) : ℂ)) *
            ∑ j : Fin N_p, (Real.sqrt (L ^ 3) : ℂ)⁻¹ * (s l : ℂ) *
              Complex.exp (-Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ)) =
          (((L ^ 3)⁻¹ * ((s l) ^ 2 * wavevec l d / ‖wavevec l‖ ^ 2) : ℝ) : ℂ) *
            ∑ j : Fin N_p, (-Complex.I) *
              Complex.exp ((((⟪wavevec l, x i - x j⟫_ℝ : ℝ)) : ℂ) * Complex.I) := by
        calc
          _ = (((Real.sqrt (L ^ 3) : ℂ)⁻¹ * (Real.sqrt (L ^ 3) : ℂ)⁻¹) *
                (((s l) ^ 2 * wavevec l d / ‖wavevec l‖ ^ 2 : ℝ) : ℂ)) *
              ∑ j : Fin N_p, (-Complex.I) *
                (Complex.exp (Complex.I * ((⟪wavevec l, x i⟫_ℝ : ℝ) : ℂ)) *
                  Complex.exp (-Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ))) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
          _ = _ := by
              rw [hinv_mul]; congr 1
              · push_cast; ring
              · exact Finset.sum_congr rfl fun j _ ↦ by rw [hexp_pair j]
      rw [halg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum, mul_assoc]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.exp_ofReal_mul_I]; simp [Complex.mul_re, Complex.sin_ofReal_re]
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-- Co-located particle configurations exert zero net self-consistent PIF electrostatic force when
the Fourier shape weights are real-valued and `0 < L`. -/
theorem pifElectrostaticField_constParticleConfig {N N_p : ℕ} {L : ℝ} (hL : 0 < L) (q_e : ℝ)
    (s : Mode3D N → ℝ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (a : EuclideanSpace ℝ (Fin 3)) :
    pifElectrostaticField L q_e (fun l ↦ (s l : ℂ)) wavevec (constParticleConfig N_p a) = 0 := by
  ext i d; rw [pifElectrostaticField_apply_of_real_shape hL]; simp [constParticleConfig_apply]

private lemma contDiff_particleConfig_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N_p : ℕ} {n : WithTop ℕ∞} {f : E → ParticleConfig3D N_p} :
    ContDiff ℝ n f ↔ ∀ (i : Fin N_p) (d : Fin 3), ContDiff ℝ n (fun z ↦ f z i d) := by
  refine ⟨fun hf i d ↦ (EuclideanSpace.proj (𝕜 := ℝ) d).contDiff.comp
    (((PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) i).contDiff).comp hf), fun h ↦ ?_⟩
  have heq : f = fun z ↦ (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3))).symm
        (fun i ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun d ↦ f z i d)) := by ext z i d; rfl
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3))).symm.contDiff.comp (contDiff_pi.mpr fun i ↦
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun d ↦ h i d))

private lemma contDiff_nudftMatrix_entry {N N_p : ℕ} (L : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (l : Mode3D N) (j : Fin N_p) :
    ContDiff ℝ ⊤ (fun x : ParticleConfig3D N_p ↦ nudftMatrix L S_k wavevec (fun r ↦ x r) l j) := by
  let L_real : ParticleConfig3D N_p →L[ℝ] ℝ := (innerSL ℝ (wavevec l)).comp
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) j)
  have harg : ContDiff ℝ ⊤ (fun x : ParticleConfig3D N_p ↦
      -Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ)) :=
    (contDiff_const (c := -Complex.I)).mul (Complex.ofRealCLM.contDiff.comp L_real.contDiff)
  have heq : (fun x : ParticleConfig3D N_p ↦ nudftMatrix L S_k wavevec (fun r ↦ x r) l j) =
      fun x ↦ ((Real.sqrt (L ^ 3) : ℂ)⁻¹ * S_k l) *
        Complex.exp (-Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ)) :=
    funext fun x ↦ nudftMatrix_apply L S_k wavevec (fun r ↦ x r) l j
  rw [heq]; exact (contDiff_const (c := (Real.sqrt (L ^ 3) : ℂ)⁻¹ * S_k l)).mul
    (Complex.contDiff_exp.comp harg)

/-- The exact NUDFT-PIF electrostatic field is `C^∞`-smooth on `ParticleConfig3D N_p`. -/
theorem contDiff_pifElectrostaticField {N N_p : ℕ} (L q_e : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ⊤ (pifElectrostaticField (N_p := N_p) L q_e S_k wavevec) := by
  rw [contDiff_particleConfig_iff]; intro i d
  have heq : (fun x : ParticleConfig3D N_p ↦ pifElectrostaticField L q_e S_k wavevec x i d) =
      fun x ↦ q_e * ∑ l : Mode3D N,
        (star (nudftMatrix L S_k wavevec (fun r ↦ x r) l i) * poissonFourierEntry (wavevec l) d *
          ∑ j : Fin N_p, nudftMatrix L S_k wavevec (fun r ↦ x r) l j).re :=
    funext fun x ↦ matrixElectrostaticField_apply_eq_sum wavevec q_e _ i d
  rw [heq]; refine (contDiff_const (c := q_e)).mul (ContDiff.sum fun l _ ↦ ?_)
  exact Complex.reCLM.contDiff.comp
    (((Complex.conjCLE.contDiff.comp (contDiff_nudftMatrix_entry L S_k wavevec l i)).mul
      (contDiff_const (c := poissonFourierEntry (wavevec l) d))).mul
      (ContDiff.sum fun j _ ↦ contDiff_nudftMatrix_entry L S_k wavevec l j))

private lemma norm_exp_sub_le_norm {θ₁ θ₂ : ℝ} :
    ‖Complex.exp (-Complex.I * (θ₁ : ℂ)) - Complex.exp (-Complex.I * (θ₂ : ℂ))‖ ≤ |θ₁ - θ₂| := by
  set μ : ℝ := (θ₁ + θ₂) / 2; set δ : ℝ := (θ₁ - θ₂) / 2
  have hmean : Complex.exp (-Complex.I * (θ₁ : ℂ)) - Complex.exp (-Complex.I * (θ₂ : ℂ)) =
      Complex.exp (-Complex.I * (μ : ℂ)) * ((-2 * Complex.I) * ((Real.sin δ : ℝ) : ℂ)) := by
    have h1 : -Complex.I * (θ₁ : ℂ) = -Complex.I * (μ : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I := by
      dsimp [μ, δ]; push_cast; ring
    have h2 : -Complex.I * (θ₂ : ℂ) = -Complex.I * (μ : ℂ) + (δ : ℂ) * Complex.I := by
      dsimp [μ, δ]; push_cast; ring
    rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_sub]; congr 1
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  have hunit : ‖Complex.exp (-Complex.I * (μ : ℂ))‖ = 1 := by
    rw [show -Complex.I * (μ : ℂ) = ((-μ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hn2 : ‖(-2 : ℂ) * Complex.I‖ = 2 := by
    rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
  rw [hmean, norm_mul, hunit, one_mul, norm_mul, hn2, Complex.norm_real, Real.norm_eq_abs]
  have hsin : |Real.sin δ| ≤ |δ| := Real.abs_sin_le_abs
  have hδ : |δ| = |θ₁ - θ₂| / 2 := by
    dsimp [δ]; rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  linarith

section PifFieldBounds

open scoped Matrix.Norms.L2Operator

/-- Global `L²` bound on `pifElectrostaticField` for `0 < L`. -/
theorem norm_pifElectrostaticField_le {N N_p : ℕ} {L : ℝ} (hL : 0 < L) (q_e : ℝ)
    (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (x : ParticleConfig3D N_p) :
    ‖pifElectrostaticField L q_e S_k wavevec x‖ ≤
      Real.sqrt (3 * (N_p : ℝ)) * |q_e| * (∑ d : Fin 3, ‖poissonFourierMatrix wavevec d‖) *
        ((N_p : ℝ) / L ^ 3 * ∑ l : Mode3D N, ‖S_k l‖ ^ 2) := by
  have hsub := norm_matrixElectrostaticField_sub_le wavevec q_e
    (nudftMatrix L S_k wavevec (fun j ↦ x j)) 0
  rw [matrixElectrostaticField_zero_matrix, sub_zero, sub_zero, norm_zero, add_zero] at hsub
  have hP := l2_opNorm_nudftMatrix_le hL S_k wavevec (fun j ↦ x j)
  have hP_sq : ‖nudftMatrix L S_k wavevec (fun j ↦ x j)‖ *
      ‖nudftMatrix L S_k wavevec (fun j ↦ x j)‖ ≤
      (N_p : ℝ) / L ^ 3 * ∑ l : Mode3D N, ‖S_k l‖ ^ 2 :=
    (mul_self_le_mul_self (norm_nonneg _) hP).trans_eq
      (Real.mul_self_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  rw [pifElectrostaticField_def]; refine hsub.trans ?_
  rw [mul_assoc (Real.sqrt (3 * (N_p : ℝ)) * |q_e| * ∑ d : Fin 3, ‖poissonFourierMatrix wavevec d‖)]
  exact mul_le_mul_of_nonneg_left hP_sq
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

private lemma l2_opNorm_nudftMatrix_sub_le {N N_p : ℕ} {L : ℝ} (hL : 0 < L)
    (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (x y : ParticleConfig3D N_p) :
    ‖nudftMatrix L S_k wavevec (fun j ↦ x j) - nudftMatrix L S_k wavevec (fun j ↦ y j)‖ ≤
      Real.sqrt ((L ^ 3)⁻¹ * ∑ l : Mode3D N, ‖S_k l‖ ^ 2 * ‖wavevec l‖ ^ 2) * ‖x - y‖ := by
  classical
  set D := nudftMatrix L S_k wavevec (fun j ↦ x j) - nudftMatrix L S_k wavevec (fun j ↦ y j)
  set T := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Mode3D N) (n := Fin N_p)).trans
    LinearMap.toContinuousLinearMap D
  set C := Real.sqrt ((L ^ 3)⁻¹ * ∑ l : Mode3D N, ‖S_k l‖ ^ 2 * ‖wavevec l‖ ^ 2) * ‖x - y‖
  have hL3 : 0 < L ^ 3 := pow_pos hL 3
  have hC_nonneg : 0 ≤ C := by positivity
  rw [Matrix.l2_opNorm_def]; refine T.opNorm_le_bound hC_nonneg fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nonneg (norm_nonneg v))).mp ?_
  have hTv_apply (l : Mode3D N) : (T v) l = (D *ᵥ v.ofLp) l := rfl
  have hentry : ∀ (l : Mode3D N) (j : Fin N_p),
      ‖D l j‖ ≤ (Real.sqrt (L ^ 3))⁻¹ * ‖S_k l‖ * ‖wavevec l‖ * ‖x j - y j‖ := fun l j ↦ by
    have hsub_apply : D l j = (Real.sqrt (L ^ 3) : ℂ)⁻¹ * S_k l *
        (Complex.exp (-Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((⟪wavevec l, y j⟫_ℝ : ℝ) : ℂ))) := by
      simp only [D, Matrix.sub_apply, nudftMatrix_apply]; ring
    rw [hsub_apply, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hexp := norm_exp_sub_le_norm (θ₁ := ⟪wavevec l, x j⟫_ℝ) (θ₂ := ⟪wavevec l, y j⟫_ℝ)
    rw [← inner_sub_right] at hexp
    exact (mul_le_mul_of_nonneg_left (hexp.trans (abs_real_inner_le_norm _ _))
      (by positivity)).trans_eq (by ring)
  have hrow_sq : ∀ l : Mode3D N, ∑ j : Fin N_p, ‖D l j‖ ^ 2 ≤
      (L ^ 3)⁻¹ * (‖S_k l‖ ^ 2 * ‖wavevec l‖ ^ 2) * ‖x - y‖ ^ 2 := fun l ↦ by
    calc
      ∑ j : Fin N_p, ‖D l j‖ ^ 2
        ≤ ∑ j : Fin N_p, ((Real.sqrt (L ^ 3))⁻¹ * ‖S_k l‖ * ‖wavevec l‖ * ‖x j - y j‖) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hentry l j) 2
      _ = ((Real.sqrt (L ^ 3))⁻¹) ^ 2 * (‖S_k l‖ ^ 2 * ‖wavevec l‖ ^ 2) *
            ∑ j : Fin N_p, ‖(x - y) j‖ ^ 2 := by
          simp_rw [PiLp.sub_apply, mul_pow]; rw [← Finset.mul_sum]; ring
      _ = (L ^ 3)⁻¹ * (‖S_k l‖ ^ 2 * ‖wavevec l‖ ^ 2) * ‖x - y‖ ^ 2 := by
          rw [inv_pow, Real.sq_sqrt hL3.le, ← PiLp.norm_sq_eq_of_L2]
  have hC_sq : C ^ 2 = ((L ^ 3)⁻¹ * ∑ l : Mode3D N, ‖S_k l‖ ^ 2 * ‖wavevec l‖ ^ 2) *
      ‖x - y‖ ^ 2 := by
    dsimp [C]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by positivity))]
  rw [EuclideanSpace.norm_sq_eq, mul_pow, hC_sq]
  calc
    ∑ l : Mode3D N, ‖(T v) l‖ ^ 2
      ≤ ∑ l : Mode3D N, (∑ j : Fin N_p, ‖D l j‖ ^ 2) * ∑ j : Fin N_p, ‖v j‖ ^ 2 :=
        Finset.sum_le_sum fun l _ ↦ by
          rw [hTv_apply, Matrix.mulVec, dotProduct]
          exact (pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ le_of_eq (norm_mul _ _)))
            2).trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖D l j‖) (fun j ↦ ‖v j‖))
    _ ≤ ∑ l : Mode3D N, ((L ^ 3)⁻¹ * (‖S_k l‖ ^ 2 * ‖wavevec l‖ ^ 2) * ‖x - y‖ ^ 2) *
          ‖v‖ ^ 2 := Finset.sum_le_sum fun l _ ↦ by
        rw [← EuclideanSpace.norm_sq_eq v]
        exact mul_le_mul_of_nonneg_right (hrow_sq l) (sq_nonneg _)
    _ = ((L ^ 3)⁻¹ * ∑ l : Mode3D N, ‖S_k l‖ ^ 2 * ‖wavevec l‖ ^ 2) *
          ‖x - y‖ ^ 2 * ‖v‖ ^ 2 := by simp_rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Nonnegative global Lipschitz constant for `pifElectrostaticField`. -/
noncomputable def pifFieldLipschitzConst {N : ℕ} (N_p : ℕ) (L q_e : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) : ℝ≥0 :=
  (2 * Real.sqrt (3 * (N_p : ℝ)) * |q_e| * (∑ d : Fin 3, ‖poissonFourierMatrix wavevec d‖) *
    Real.sqrt ((N_p : ℝ) / L ^ 3 * ∑ l : Mode3D N, ‖S_k l‖ ^ 2) *
    Real.sqrt ((L ^ 3)⁻¹ * ∑ l : Mode3D N, ‖S_k l‖ ^ 2 * ‖wavevec l‖ ^ 2)).toNNReal

/-- Definitional unfolding of `pifFieldLipschitzConst`. -/
lemma pifFieldLipschitzConst_def {N : ℕ} (N_p : ℕ) (L q_e : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) :
    pifFieldLipschitzConst N_p L q_e S_k wavevec =
      (2 * Real.sqrt (3 * (N_p : ℝ)) * |q_e| * (∑ d : Fin 3, ‖poissonFourierMatrix wavevec d‖) *
        Real.sqrt ((N_p : ℝ) / L ^ 3 * ∑ l : Mode3D N, ‖S_k l‖ ^ 2) *
        Real.sqrt ((L ^ 3)⁻¹ * ∑ l : Mode3D N, ‖S_k l‖ ^ 2 * ‖wavevec l‖ ^ 2)).toNNReal := by rfl

/-- Global Lipschitz continuity of `pifElectrostaticField` on `ParticleConfig3D N_p` for `0 < L`. -/
theorem lipschitzWith_pifElectrostaticField {N : ℕ} (N_p : ℕ) {L : ℝ} (hL : 0 < L) (q_e : ℝ)
    (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) :
    LipschitzWith (pifFieldLipschitzConst N_p L q_e S_k wavevec)
      (pifElectrostaticField (N_p := N_p) L q_e S_k wavevec) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, pifFieldLipschitzConst_def,
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))]
  have hP_sum : ‖nudftMatrix L S_k wavevec (fun j ↦ x j)‖ +
      ‖nudftMatrix L S_k wavevec (fun j ↦ y j)‖ ≤
      2 * Real.sqrt ((N_p : ℝ) / L ^ 3 * ∑ l : Mode3D N, ‖S_k l‖ ^ 2) := by
    linarith [l2_opNorm_nudftMatrix_le hL S_k wavevec (fun j ↦ x j),
      l2_opNorm_nudftMatrix_le hL S_k wavevec (fun j ↦ y j)]
  exact ((norm_matrixElectrostaticField_sub_le wavevec q_e _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (l2_opNorm_nudftMatrix_sub_le hL S_k wavevec x y)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
      hP_sum (by positivity) (mul_nonneg
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
        (by positivity)))).trans_eq (by ring)

end PifFieldBounds

private lemma hasFDerivAt_nudftMatrix_entry {N N_p : ℕ} (L : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (x : ParticleConfig3D N_p) (l : Mode3D N) (j : Fin N_p) :
    HasFDerivAt (fun y : ParticleConfig3D N_p ↦ nudftMatrix L S_k wavevec (fun r ↦ y r) l j)
      (((Real.sqrt (L ^ 3) : ℂ)⁻¹ * S_k l * (-Complex.I) *
          Complex.exp (-Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ))) •
        (Complex.ofRealCLM.comp ((innerSL ℝ (wavevec l)).comp
          (PiLp.proj (p := 2) (𝕜 := ℝ)
            (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) j)))) x := by
  let L_real : ParticleConfig3D N_p →L[ℝ] ℝ := (innerSL ℝ (wavevec l)).comp
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) j)
  have harg : HasFDerivAt
      (fun y : ParticleConfig3D N_p ↦ -Complex.I * ((⟪wavevec l, y j⟫_ℝ : ℝ) : ℂ))
      ((-Complex.I) • (Complex.ofRealCLM.comp L_real)) x :=
    ((Complex.ofRealCLM.comp L_real).hasFDerivAt).const_mul (-Complex.I)
  have hmul := (harg.cexp).const_mul ((Real.sqrt (L ^ 3) : ℂ)⁻¹ * S_k l)
  have hfun : (fun y : ParticleConfig3D N_p ↦ nudftMatrix L S_k wavevec (fun r ↦ y r) l j) =
      fun y ↦ ((Real.sqrt (L ^ 3) : ℂ)⁻¹ * S_k l) *
        Complex.exp (-Complex.I * ((⟪wavevec l, y j⟫_ℝ : ℝ) : ℂ)) :=
    funext fun y ↦ nudftMatrix_apply L S_k wavevec (fun r ↦ y r) l j
  rw [hfun]; refine hmul.congr_fderiv ?_; ext h; simp only [L_real, smul_apply, smul_eq_mul]; ring

/-- Global Lipschitz bound on the Fréchet derivative `fderiv ℝ (pifElectrostaticField ...)` for
`0 < L`: bounds `‖fderiv ℝ E x - fderiv ℝ E y‖` uniformly across `ParticleConfig3D N_p`. -/
theorem norm_fderiv_pifElectrostaticField_sub_le {N N_p : ℕ} {L : ℝ} (hL : 0 < L) (q_e : ℝ)
    (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (x y : ParticleConfig3D N_p) :
    ‖fderiv ℝ (pifElectrostaticField L q_e S_k wavevec) x -
        fderiv ℝ (pifElectrostaticField L q_e S_k wavevec) y‖ ≤
      (4 * Real.sqrt (3 * ((N_p : ℝ) ^ 3)) * |q_e| *
        (∑ l : Mode3D N, ∑ d : Fin 3, ‖poissonFourierEntry (wavevec l) d‖) *
        ((L ^ 3)⁻¹ * (⨆ l : Mode3D N, ‖S_k l‖) ^ 2 * (⨆ l : Mode3D N, ‖wavevec l‖) ^ 2)) *
        ‖x - y‖ := by
  have hL3 : 0 < L ^ 3 := pow_pos hL 3
  set S_sup : ℝ := ⨆ l : Mode3D N, ‖S_k l‖
  set K_sup : ℝ := ⨆ l : Mode3D N, ‖wavevec l‖
  have hS_nonneg : 0 ≤ S_sup := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hK_nonneg : 0 ≤ K_sup := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hS_le : ∀ l : Mode3D N, ‖S_k l‖ ≤ S_sup :=
    fun l ↦ le_ciSup (f := fun m : Mode3D N ↦ ‖S_k m‖) (Finite.bddAbove_range _) l
  have hK_le : ∀ l : Mode3D N, ‖wavevec l‖ ≤ K_sup :=
    fun l ↦ le_ciSup (f := fun m : Mode3D N ↦ ‖wavevec m‖) (Finite.bddAbove_range _) l
  let P₁ : ParticleConfig3D N_p → Matrix (Mode3D N) (Fin N_p) ℂ :=
    fun z ↦ nudftMatrix L S_k wavevec (fun r ↦ z r)
  let P₂ : ParticleConfig3D N_p → Matrix (Mode3D N) (Fin N_p) ℂ :=
    fun z ↦ nudftMatrix L S_k wavevec (fun r ↦ (z + (y - x)) r)
  have hshift_eq : fderiv ℝ (pifElectrostaticField L q_e S_k wavevec) y =
      fderiv ℝ (fun z ↦ matrixElectrostaticField wavevec q_e (P₂ z)) x := by
    have hcomp : (fun z ↦ matrixElectrostaticField wavevec q_e (P₂ z)) =
        (pifElectrostaticField L q_e S_k wavevec) ∘ (fun z ↦ z + (y - x)) := by ext z i d; rfl
    have hdiffE : DifferentiableAt ℝ (pifElectrostaticField L q_e S_k wavevec) (x + (y - x)) :=
      (contDiff_pifElectrostaticField L q_e S_k wavevec).differentiable (by simp) _
    have htrans : HasFDerivAt (fun z : ParticleConfig3D N_p ↦ z + (y - x))
        (ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)) x := (hasFDerivAt_id x).add_const (y - x)
    have hchain := (hdiffE.hasFDerivAt.comp x htrans).fderiv
    rw [add_sub_cancel] at hchain; rw [hcomp, hchain, ContinuousLinearMap.comp_id]
  rw [hshift_eq, show pifElectrostaticField L q_e S_k wavevec =
    fun z ↦ matrixElectrostaticField wavevec q_e (P₁ z) from rfl]
  set M := (Real.sqrt (L ^ 3))⁻¹ * S_sup
  set D := (Real.sqrt (L ^ 3))⁻¹ * S_sup * K_sup
  set ε₀ := (Real.sqrt (L ^ 3))⁻¹ * S_sup * K_sup * ‖x - y‖
  set ε₁ := (Real.sqrt (L ^ 3))⁻¹ * S_sup * K_sup ^ 2 * ‖x - y‖
  have hL_proj_norm : ∀ (l : Mode3D N) (j : Fin N_p),
      ‖Complex.ofRealCLM.comp ((innerSL ℝ (wavevec l)).comp
        (PiLp.proj (p := 2) (𝕜 := ℝ)
          (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) j))‖ ≤ ‖wavevec l‖ := fun l j ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h ↦ by
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
        PiLp.proj_apply, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (wavevec l) (h j)).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le h j) (norm_nonneg _))
  have hhas_P₂ : ∀ l j, HasFDerivAt (fun z ↦ P₂ z l j)
      (((Real.sqrt (L ^ 3) : ℂ)⁻¹ * S_k l * (-Complex.I) *
          Complex.exp (-Complex.I * ((⟪wavevec l, y j⟫_ℝ : ℝ) : ℂ))) •
        (Complex.ofRealCLM.comp ((innerSL ℝ (wavevec l)).comp
          (PiLp.proj (p := 2) (𝕜 := ℝ)
            (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) j)))) x := fun l j ↦ by
    have htrans : HasFDerivAt (fun z : ParticleConfig3D N_p ↦ z + (y - x))
        (ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)) x := (hasFDerivAt_id x).add_const (y - x)
    have hcomp := (hasFDerivAt_nudftMatrix_entry L S_k wavevec (x + (y - x)) l j).comp x htrans
    rw [add_sub_cancel] at hcomp; exact hcomp.congr_fderiv (ContinuousLinearMap.comp_id _)
  have hexp_norm : ∀ θ : ℝ, ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := fun θ ↦ by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hexp_diff : ∀ (l : Mode3D N) (j : Fin N_p),
      ‖Complex.exp (-Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((⟪wavevec l, y j⟫_ℝ : ℝ) : ℂ))‖ ≤ K_sup * ‖x - y‖ := fun l j ↦ by
    have hexp := norm_exp_sub_le_norm (θ₁ := ⟪wavevec l, x j⟫_ℝ) (θ₂ := ⟪wavevec l, y j⟫_ℝ)
    rw [← inner_sub_right] at hexp
    exact hexp.trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hK_le l) (PiLp.norm_apply_le (x - y) j) (norm_nonneg _) hK_nonneg))
  have hbound := norm_fderiv_matrixElectrostaticField_sub_le wavevec q_e
    (M := M) (D := D) (ε₀ := ε₀) (ε₁ := ε₁)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (fun l j ↦ (hasFDerivAt_nudftMatrix_entry L S_k wavevec x l j).differentiableAt)
    (fun l j ↦ (hhas_P₂ l j).differentiableAt)
    (fun l j ↦ by
      dsimp only [P₁]
      simp only [nudftMatrix_apply, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), hexp_norm, mul_one, M]
      exact mul_le_mul_of_nonneg_left (hS_le l) (by positivity))
    (fun l j ↦ by
      have hsub_eq : P₁ x l j - P₂ x l j = (Real.sqrt (L ^ 3) : ℂ)⁻¹ * S_k l *
          (Complex.exp (-Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ)) -
            Complex.exp (-Complex.I * ((⟪wavevec l, y j⟫_ℝ : ℝ) : ℂ))) := by
        simp only [P₁, P₂, nudftMatrix_apply, add_sub_cancel]; ring
      rw [hsub_eq, norm_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hS_le l) (by positivity)) (hexp_diff l j)
        (norm_nonneg _) (by positivity)).trans_eq (by dsimp [ε₀]; ring))
    (fun l j ↦ by
      rw [(hhas_P₂ l j).fderiv, norm_smul]
      simp only [norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_neg, Complex.norm_I, mul_one, hexp_norm]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hS_le l) (by positivity))
        ((hL_proj_norm l j).trans (hK_le l)) (norm_nonneg _) (by positivity))
    (fun l j ↦ by
      rw [(hasFDerivAt_nudftMatrix_entry L S_k wavevec x l j).fderiv, (hhas_P₂ l j).fderiv,
        ← sub_smul, norm_smul]
      have hcoef : (Real.sqrt (L ^ 3) : ℂ)⁻¹ * S_k l * (-Complex.I) *
            Complex.exp (-Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ)) -
          (Real.sqrt (L ^ 3) : ℂ)⁻¹ * S_k l * (-Complex.I) *
            Complex.exp (-Complex.I * ((⟪wavevec l, y j⟫_ℝ : ℝ) : ℂ)) =
          (Real.sqrt (L ^ 3) : ℂ)⁻¹ * S_k l * (-Complex.I) *
            (Complex.exp (-Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ)) -
              Complex.exp (-Complex.I * ((⟪wavevec l, y j⟫_ℝ : ℝ) : ℂ))) := by ring
      rw [hcoef]
      simp only [norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_neg, Complex.norm_I, mul_one]
      exact (mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (hS_le l) (by positivity)) (hexp_diff l j)
          (norm_nonneg _) (by positivity))
        ((hL_proj_norm l j).trans (hK_le l)) (norm_nonneg _) (by positivity)).trans_eq
        (by dsimp [ε₁]; ring))
  refine hbound.trans_eq ?_
  have hsq_inv : (Real.sqrt (L ^ 3))⁻¹ * (Real.sqrt (L ^ 3))⁻¹ = (L ^ 3)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hL3.le]
  dsimp [M, D, ε₀, ε₁]
  exact (by ring : _ = 4 * Real.sqrt (3 * ((N_p : ℝ) ^ 3)) * |q_e| *
      (∑ l : Mode3D N, ∑ d : Fin 3, ‖poissonFourierEntry (wavevec l) d‖) *
      (((Real.sqrt (L ^ 3))⁻¹ * (Real.sqrt (L ^ 3))⁻¹) * S_sup ^ 2 * K_sup ^ 2) *
      ‖x - y‖).trans (by rw [hsq_inv])

/-- Phase-space Newton–Lorentz vector field `(v, (q_e / m_e) • (E_self(x) + E_ext(x) + v × B_ext))`
on `PhaseSpace3D N_p`. -/
noncomputable def lorentzPhaseVectorField {N_p : ℕ} (q_e m_e : ℝ)
    (E_self : ParticleConfig3D N_p → ParticleConfig3D N_p)
    (E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (B_ext : EuclideanSpace ℝ (Fin 3)) (u : PhaseSpace3D N_p) : PhaseSpace3D N_p :=
  mkPhaseState (phaseVel u)
    (toLp 2 fun i ↦ VlasovPoisson.lorentzAccel q_e m_e
      (E_self (phasePos u) i + E_ext (phasePos u i)) B_ext (phaseVel u i))

/-- Definitional unfolding of `lorentzPhaseVectorField`. -/
lemma lorentzPhaseVectorField_def {N_p : ℕ} (q_e m_e : ℝ)
    (E_self : ParticleConfig3D N_p → ParticleConfig3D N_p)
    (E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (B_ext : EuclideanSpace ℝ (Fin 3)) (u : PhaseSpace3D N_p) :
    lorentzPhaseVectorField q_e m_e E_self E_ext B_ext u =
      mkPhaseState (phaseVel u)
        (toLp 2 fun i ↦ VlasovPoisson.lorentzAccel q_e m_e
          (E_self (phasePos u) i + E_ext (phasePos u i)) B_ext (phaseVel u i)) := by rfl

/-- Position component of `lorentzPhaseVectorField` equals `phaseVel u`. -/
@[simp, grind =] lemma phasePos_lorentzPhaseVectorField {N_p : ℕ} (q_e m_e : ℝ)
    (E_self : ParticleConfig3D N_p → ParticleConfig3D N_p)
    (E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (B_ext : EuclideanSpace ℝ (Fin 3)) (u : PhaseSpace3D N_p) :
    phasePos (lorentzPhaseVectorField q_e m_e E_self E_ext B_ext u) = phaseVel u := by rfl

/-- Particlewise velocity component of `lorentzPhaseVectorField`. -/
@[simp, grind =] lemma phaseVel_lorentzPhaseVectorField_apply {N_p : ℕ} (q_e m_e : ℝ)
    (E_self : ParticleConfig3D N_p → ParticleConfig3D N_p)
    (E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (B_ext : EuclideanSpace ℝ (Fin 3)) (u : PhaseSpace3D N_p) (i : Fin N_p) :
    phaseVel (lorentzPhaseVectorField q_e m_e E_self E_ext B_ext u) i =
      VlasovPoisson.lorentzAccel q_e m_e
        (E_self (phasePos u) i + E_ext (phasePos u i)) B_ext (phaseVel u i) := by rfl

/-- Nonnegative global Lipschitz constant for `lorentzPhaseVectorField`. -/
noncomputable def lorentzPhaseLipschitzConst (q_e m_e : ℝ) (K_self K_ext : ℝ≥0)
    (B_ext : EuclideanSpace ℝ (Fin 3)) : ℝ≥0 :=
  1 + (|q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ) + ‖B_ext‖)).toNNReal

/-- Definitional unfolding of `lorentzPhaseLipschitzConst`. -/
lemma lorentzPhaseLipschitzConst_def (q_e m_e : ℝ) (K_self K_ext : ℝ≥0)
    (B_ext : EuclideanSpace ℝ (Fin 3)) :
    lorentzPhaseLipschitzConst q_e m_e K_self K_ext B_ext =
      1 + (|q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ) + ‖B_ext‖)).toNNReal := by rfl

/-- Global Lipschitz continuity of `lorentzPhaseVectorField` whenever `E_self` is
`K_self`-Lipschitz and `E_ext` is `K_ext`-Lipschitz. -/
theorem lipschitzWith_lorentzPhaseVectorField {N_p : ℕ} (q_e m_e : ℝ)
    {E_self : ParticleConfig3D N_p → ParticleConfig3D N_p} {K_self : ℝ≥0}
    (hself : LipschitzWith K_self E_self)
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K_ext : ℝ≥0}
    (hext : LipschitzWith K_ext E_ext) (B_ext : EuclideanSpace ℝ (Fin 3)) :
    LipschitzWith (lorentzPhaseLipschitzConst q_e m_e K_self K_ext B_ext)
      (lorentzPhaseVectorField q_e m_e E_self E_ext B_ext) := by
  refine LipschitzWith.of_dist_le_mul fun u w ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, lorentzPhaseLipschitzConst_def, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity)]
  set c := |q_e| / |m_e|
  have hc : 0 ≤ c := by positivity
  let diffSelf : ParticleConfig3D N_p := E_self (phasePos u) - E_self (phasePos w)
  let diffExt : ParticleConfig3D N_p := toLp 2 fun i ↦ E_ext (phasePos u i) - E_ext (phasePos w i)
  let diffMag : ParticleConfig3D N_p :=
    toLp 2 fun i ↦ VlasovPoisson.euclidCross (phaseVel u i - phaseVel w i) B_ext
  have hvel_eq : phaseVel (lorentzPhaseVectorField q_e m_e E_self E_ext B_ext u -
      lorentzPhaseVectorField q_e m_e E_self E_ext B_ext w) =
      (q_e / m_e) • (diffSelf + diffExt + diffMag) := by
    ext i d
    simp only [phaseVel_sub, PiLp.sub_apply, phaseVel_lorentzPhaseVectorField_apply,
      VlasovPoisson.lorentzAccel_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      diffSelf, diffExt, diffMag, VlasovPoisson.euclidCross_sub_left]; ring
  have hself_le : ‖diffSelf‖ ≤ (K_self : ℝ) * ‖u - w‖ :=
    (hself.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left (norm_phasePos_sub_le u w) K_self.2)
  have hext_le : ‖diffExt‖ ≤ (K_ext : ℝ) * ‖u - w‖ := by
    have hsq : ‖diffExt‖ ^ 2 ≤ ((K_ext : ℝ) * ‖phasePos u - phasePos w‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa only [diffExt, PiLp.toLp_apply, PiLp.sub_apply, mul_pow] using
          pow_le_pow_left₀ (norm_nonneg _) (hext.norm_sub_le (phasePos u i) (phasePos w i)) 2
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq).trans
      (mul_le_mul_of_nonneg_left (norm_phasePos_sub_le u w) K_ext.2)
  have hmag_le : ‖diffMag‖ ≤ ‖B_ext‖ * ‖u - w‖ := by
    have hsq : ‖diffMag‖ ^ 2 ≤ (‖B_ext‖ * ‖phaseVel u - phaseVel w‖) ^ 2 := by
      calc
        ‖diffMag‖ ^ 2 = ∑ i : Fin N_p, ‖diffMag i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
        _ ≤ ∑ i : Fin N_p, ‖B_ext‖ ^ 2 * ‖(phaseVel u - phaseVel w) i‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ (pow_le_pow_left₀ (norm_nonneg _)
              (by simpa only [mul_comm, PiLp.sub_apply] using
                    VlasovPoisson.norm_euclidCross_le (phaseVel u i - phaseVel w i) B_ext)
              2).trans_eq (mul_pow _ _ 2)
        _ = (‖B_ext‖ * ‖phaseVel u - phaseVel w‖) ^ 2 := by
            rw [← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2, mul_pow]
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq).trans
      (mul_le_mul_of_nonneg_left (norm_phaseVel_sub_le u w) (norm_nonneg _))
  have hvel_norm :
      ‖phaseVel (lorentzPhaseVectorField q_e m_e E_self E_ext B_ext u -
        lorentzPhaseVectorField q_e m_e E_self E_ext B_ext w)‖ ≤
      c * ((K_self : ℝ) + (K_ext : ℝ) + ‖B_ext‖) * ‖u - w‖ := by
    rw [hvel_eq, norm_smul, Real.norm_eq_abs, abs_div]
    exact ((mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) hc).trans
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hself_le hext_le) hmag_le) hc)).trans_eq
      (by ring)
  set ΔV := lorentzPhaseVectorField q_e m_e E_self E_ext B_ext u -
    lorentzPhaseVectorField q_e m_e E_self E_ext B_ext w
  have hpos_norm : ‖phasePos ΔV‖ ≤ ‖u - w‖ := by
    simpa only [ΔV, phasePos_sub, phasePos_lorentzPhaseVectorField] using norm_phaseVel_sub_le u w
  have htot : ‖ΔV‖ ≤ ‖phasePos ΔV‖ + ‖phaseVel ΔV‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (by nlinarith [norm_sq_phaseState ΔV, norm_nonneg (phasePos ΔV), norm_nonneg (phaseVel ΔV)])
  linarith [htot, hpos_norm, hvel_norm]

/-- Smoothness (`C^∞`) of `lorentzPhaseVectorField` whenever `E_self` and `E_ext` are `C^∞`. -/
theorem contDiff_lorentzPhaseVectorField {N_p : ℕ} (q_e m_e : ℝ)
    {E_self : ParticleConfig3D N_p → ParticleConfig3D N_p} (hself : ContDiff ℝ ⊤ E_self)
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hext : ContDiff ℝ ⊤ E_ext)
    (B_ext : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ⊤ (lorentzPhaseVectorField q_e m_e E_self E_ext B_ext) := by
  have hpos : ContDiff ℝ ⊤ (fun u : PhaseSpace3D N_p ↦ phasePos u) := (phasePosCLM N_p).contDiff
  have hvel : ContDiff ℝ ⊤ (fun u : PhaseSpace3D N_p ↦ phaseVel u) := (phaseVelCLM N_p).contDiff
  refine (mkPhaseStateCLM N_p).contDiff.comp (hvel.prodMk (contDiff_particleConfig_iff.mpr ?_))
  intro i d
  have hproj_i : ContDiff ℝ ⊤ (fun x : ParticleConfig3D N_p ↦ x i) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) i).contDiff
  have hE_i : ContDiff ℝ ⊤ (fun u : PhaseSpace3D N_p ↦
      E_self (phasePos u) i + E_ext (phasePos u i)) :=
    (hproj_i.comp (hself.comp hpos)).add (hext.comp (hproj_i.comp hpos))
  have hcross_i : ContDiff ℝ ⊤ (fun u : PhaseSpace3D N_p ↦
      VlasovPoisson.euclidCross (phaseVel u i) B_ext) :=
    VlasovPoisson.contDiff_euclidCross.comp
      ((hproj_i.comp hvel).prodMk (contDiff_const (c := B_ext)))
  have heq : (fun u : PhaseSpace3D N_p ↦ VlasovPoisson.lorentzAccel q_e m_e
      (E_self (phasePos u) i + E_ext (phasePos u i)) B_ext (phaseVel u i)) =
      fun u ↦ (q_e / m_e) •
        ((E_self (phasePos u) i + E_ext (phasePos u i)) +
          VlasovPoisson.euclidCross (phaseVel u i) B_ext) :=
    funext fun _ ↦ VlasovPoisson.lorentzAccel_def _ _ _ _ _
  exact (EuclideanSpace.proj (𝕜 := ℝ) d).contDiff.comp
    (heq ▸ (contDiff_const (c := q_e / m_e)).smul (hE_i.add hcross_i))

private noncomputable def euclidCrossRightCLM (B_ext : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ VlasovPoisson.euclidCross z B_ext
      map_add' := fun z₁ z₂ ↦ VlasovPoisson.euclidCross_add_left z₁ z₂ B_ext
      map_smul' := fun r z ↦ by simp [VlasovPoisson.euclidCross_smul_left] }
    ‖B_ext‖ (fun z ↦ by simpa [mul_comm] using VlasovPoisson.norm_euclidCross_le z B_ext)

@[simp] private lemma euclidCrossRightCLM_apply (B_ext z : EuclideanSpace ℝ (Fin 3)) :
    euclidCrossRightCLM B_ext z = VlasovPoisson.euclidCross z B_ext := rfl

/-- Global Lipschitz bound on `fderiv ℝ (lorentzPhaseVectorField ...)` whenever `E_self` and
`E_ext` are differentiable with Lipschitz Fréchet derivatives. -/
theorem norm_fderiv_lorentzPhaseVectorField_sub_le {N_p : ℕ} {q_e m_e : ℝ}
    {E_self : ParticleConfig3D N_p → ParticleConfig3D N_p}
    (hd_self : Differentiable ℝ E_self) {L_self : ℝ} (hL_self : 0 ≤ L_self)
    (hlip_self : ∀ x y : ParticleConfig3D N_p,
      ‖fderiv ℝ E_self x - fderiv ℝ E_self y‖ ≤ L_self * ‖x - y‖)
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hd_ext : Differentiable ℝ E_ext) {L_ext : ℝ} (hL_ext : 0 ≤ L_ext)
    (hlip_ext : ∀ a b : EuclideanSpace ℝ (Fin 3),
      ‖fderiv ℝ E_ext a - fderiv ℝ E_ext b‖ ≤ L_ext * ‖a - b‖)
    (B_ext : EuclideanSpace ℝ (Fin 3)) (u w : PhaseSpace3D N_p) :
    ‖fderiv ℝ (lorentzPhaseVectorField q_e m_e E_self E_ext B_ext) u -
        fderiv ℝ (lorentzPhaseVectorField q_e m_e E_self E_ext B_ext) w‖ ≤
      (|q_e| / |m_e| * (L_self + L_ext)) * ‖u - w‖ := by
  let linPart : PhaseSpace3D N_p →L[ℝ] PhaseSpace3D N_p :=
    (mkPhaseStateCLM N_p).comp ((phaseVelCLM N_p).prod ((q_e / m_e) •
      ((PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin N_p ↦ (euclidCrossRightCLM B_ext).comp
          ((PiLp.proj (p := 2) (𝕜 := ℝ)
            (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) i).comp (phaseVelCLM N_p))))))
  let extMap : ParticleConfig3D N_p → ParticleConfig3D N_p := fun x ↦ toLp 2 fun i ↦ E_ext (x i)
  have hasFDeriv_extMap : ∀ x : ParticleConfig3D N_p, HasFDerivAt extMap
      ((PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin N_p ↦ (fderiv ℝ E_ext (x i)).comp
          (PiLp.proj (p := 2) (𝕜 := ℝ)
            (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) i))) x := fun x ↦ by
    have heq : extMap = fun y ↦ (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3))).symm (fun i ↦ E_ext (y i)) := by
      ext y i d; rfl
    rw [heq]
    exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearMap.hasFDerivAt.comp x
      (hasFDerivAt_pi.mpr fun i ↦ (hd_ext (x i)).hasFDerivAt.comp x
        (PiLp.proj (p := 2) (𝕜 := ℝ)
          (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) i).hasFDerivAt)
  let inrPhase : ParticleConfig3D N_p →L[ℝ] PhaseSpace3D N_p :=
    (mkPhaseStateCLM N_p).comp (ContinuousLinearMap.inr ℝ _ _)
  have hinr_norm : ∀ z : ParticleConfig3D N_p, ‖inrPhase z‖ = ‖z‖ := fun z ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hsq := norm_sq_phaseState (inrPhase z); simpa [inrPhase] using hsq
  have hV_decomp : lorentzPhaseVectorField q_e m_e E_self E_ext B_ext =
      fun z ↦ linPart z + inrPhase ((q_e / m_e) • (E_self (phasePos z) + extMap (phasePos z))) := by
    ext z : 1; refine phaseState_ext (by simp [linPart, inrPhase]) (by
      ext i d
      have hl : phaseVel (linPart z) i =
          (q_e / m_e) • VlasovPoisson.euclidCross (phaseVel z i) B_ext := by simp [linPart]
      have hr : phaseVel (inrPhase ((q_e / m_e) • (E_self (phasePos z) + extMap (phasePos z)))) i =
          (q_e / m_e) • (E_self (phasePos z) i + E_ext (phasePos z i)) := by simp [inrPhase, extMap]
      rw [phaseVel_add, PiLp.add_apply, hl, hr, phaseVel_lorentzPhaseVectorField_apply,
        VlasovPoisson.lorentzAccel_def]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have hfderiv_V : ∀ z : PhaseSpace3D N_p,
      fderiv ℝ (lorentzPhaseVectorField q_e m_e E_self E_ext B_ext) z = linPart +
        inrPhase.comp ((q_e / m_e) •
          ((fderiv ℝ E_self (phasePos z) + fderiv ℝ extMap (phasePos z)).comp (phasePosCLM N_p))) :=
    fun z ↦ by
      rw [hV_decomp]
      have h1 := (hd_self (phasePos z)).hasFDerivAt.comp z (phasePosCLM N_p).hasFDerivAt
      have h2 := (hasFDeriv_extMap (phasePos z)).comp z (phasePosCLM N_p).hasFDerivAt
      refine (linPart.hasFDerivAt.add (inrPhase.hasFDerivAt.comp z
        ((h1.add h2).const_smul (q_e / m_e)))).fderiv.trans ?_
      congr 2; rw [(hasFDeriv_extMap (phasePos z)).fderiv]; ext h i d; simp
  rw [hfderiv_V u, hfderiv_V w]
  have hcancel : (linPart + inrPhase.comp ((q_e / m_e) •
        ((fderiv ℝ E_self (phasePos u) + fderiv ℝ extMap (phasePos u)).comp (phasePosCLM N_p)))) -
      (linPart + inrPhase.comp ((q_e / m_e) •
        ((fderiv ℝ E_self (phasePos w) + fderiv ℝ extMap (phasePos w)).comp (phasePosCLM N_p)))) =
      inrPhase.comp ((q_e / m_e) •
        (((fderiv ℝ E_self (phasePos u) - fderiv ℝ E_self (phasePos w)) +
          (fderiv ℝ extMap (phasePos u) - fderiv ℝ extMap (phasePos w))).comp
          (phasePosCLM N_p))) := by
    ext h : 1
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply]
    rw [add_sub_add_comm, sub_self, zero_add, ← map_sub, ← smul_sub]; congr 2; abel
  rw [hcancel]
  have hext_diff_norm :
      ‖fderiv ℝ extMap (phasePos u) - fderiv ℝ extMap (phasePos w)‖ ≤
        L_ext * ‖phasePos u - phasePos w‖ := by
    rw [(hasFDeriv_extMap (phasePos u)).fderiv, (hasFDeriv_extMap (phasePos w)).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by
      rw [← Finset.mul_sum,
          ← PiLp.norm_sq_eq_of_L2 (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) h, mul_pow])
    simpa using (pow_le_pow_left₀ (norm_nonneg _)
      ((ContinuousLinearMap.le_opNorm _ (h i)).trans
        (mul_le_mul_of_nonneg_right ((hlip_ext (phasePos u i) (phasePos w i)).trans
          (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (phasePos u - phasePos w) i) hL_ext))
          (norm_nonneg _))) 2).trans_eq (mul_pow _ _ 2)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply, hinr_norm, norm_smul, Real.norm_eq_abs,
    abs_div, phasePosCLM_apply]
  have hpos_h : ‖phasePos h‖ ≤ ‖h‖ := by simpa using norm_phasePos_sub_le h 0
  have hsum_op :
      ‖((fderiv ℝ E_self (phasePos u) - fderiv ℝ E_self (phasePos w)) +
        (fderiv ℝ extMap (phasePos u) - fderiv ℝ extMap (phasePos w))) (phasePos h)‖ ≤
      (L_self + L_ext) * ‖u - w‖ * ‖h‖ := by
    refine ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ((norm_add_le _ _).trans (add_le_add (hlip_self _ _) hext_diff_norm))
        hpos_h (norm_nonneg _) (by positivity))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_phasePos_sub_le u w) (by positivity)) (norm_nonneg h)
  exact (mul_le_mul_of_nonneg_left hsum_op (by positivity)).trans_eq (by ring)

/-- Exact NUDFT Particle-in-Fourier phase-space vector field on `PhaseSpace3D N_p`. -/
noncomputable def pifPhaseVectorField {N N_p : ℕ} (L q_e m_e : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (B_ext : EuclideanSpace ℝ (Fin 3)) (u : PhaseSpace3D N_p) : PhaseSpace3D N_p :=
  lorentzPhaseVectorField q_e m_e (pifElectrostaticField L q_e S_k wavevec) E_ext B_ext u

/-- Definitional unfolding of `pifPhaseVectorField`. -/
lemma pifPhaseVectorField_def {N N_p : ℕ} (L q_e m_e : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (B_ext : EuclideanSpace ℝ (Fin 3)) (u : PhaseSpace3D N_p) :
    pifPhaseVectorField L q_e m_e S_k wavevec E_ext B_ext u =
      lorentzPhaseVectorField q_e m_e (pifElectrostaticField L q_e S_k wavevec) E_ext B_ext u := by
  rfl

/-- Position component of `pifPhaseVectorField` equals `phaseVel u`. -/
@[simp, grind =] lemma phasePos_pifPhaseVectorField {N N_p : ℕ} (L q_e m_e : ℝ)
    (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (B_ext : EuclideanSpace ℝ (Fin 3)) (u : PhaseSpace3D N_p) :
    phasePos (pifPhaseVectorField L q_e m_e S_k wavevec E_ext B_ext u) = phaseVel u := by rfl

/-- Particlewise velocity component of `pifPhaseVectorField`. -/
@[simp, grind =] lemma phaseVel_pifPhaseVectorField_apply {N N_p : ℕ} (L q_e m_e : ℝ)
    (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (B_ext : EuclideanSpace ℝ (Fin 3)) (u : PhaseSpace3D N_p) (i : Fin N_p) :
    phaseVel (pifPhaseVectorField L q_e m_e S_k wavevec E_ext B_ext u) i =
      VlasovPoisson.lorentzAccel q_e m_e
        (pifElectrostaticField L q_e S_k wavevec (phasePos u) i + E_ext (phasePos u i))
        B_ext (phaseVel u i) := by rfl

/-- Nonnegative global Lipschitz constant for `pifPhaseVectorField`. -/
noncomputable def pifPhaseLipschitzConst {N : ℕ} (N_p : ℕ) (L q_e m_e : ℝ)
    (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (K_ext : ℝ≥0)
    (B_ext : EuclideanSpace ℝ (Fin 3)) : ℝ≥0 :=
  lorentzPhaseLipschitzConst q_e m_e (pifFieldLipschitzConst N_p L q_e S_k wavevec) K_ext B_ext

/-- Definitional unfolding of `pifPhaseLipschitzConst`. -/
lemma pifPhaseLipschitzConst_def {N : ℕ} (N_p : ℕ) (L q_e m_e : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (K_ext : ℝ≥0)
    (B_ext : EuclideanSpace ℝ (Fin 3)) :
    pifPhaseLipschitzConst N_p L q_e m_e S_k wavevec K_ext B_ext =
      lorentzPhaseLipschitzConst q_e m_e (pifFieldLipschitzConst N_p L q_e S_k wavevec)
        K_ext B_ext := by rfl

/-- Global Lipschitz continuity of `pifPhaseVectorField` on `PhaseSpace3D N_p` for `0 < L` and
`K_ext`-Lipschitz `E_ext`. -/
theorem lipschitzWith_pifPhaseVectorField {N : ℕ} (N_p : ℕ) {L : ℝ} (hL : 0 < L)
    (q_e m_e : ℝ) (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K_ext : ℝ≥0}
    (hext : LipschitzWith K_ext E_ext) (B_ext : EuclideanSpace ℝ (Fin 3)) :
    LipschitzWith (pifPhaseLipschitzConst N_p L q_e m_e S_k wavevec K_ext B_ext)
      (pifPhaseVectorField (N_p := N_p) L q_e m_e S_k wavevec E_ext B_ext) :=
  lipschitzWith_lorentzPhaseVectorField q_e m_e
    (lipschitzWith_pifElectrostaticField N_p hL q_e S_k wavevec) hext B_ext

/-- Smoothness (`C^∞`) of `pifPhaseVectorField` whenever `E_ext` is `C^∞`. -/
theorem contDiff_pifPhaseVectorField {N N_p : ℕ} (L q_e m_e : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hext : ContDiff ℝ ⊤ E_ext)
    (B_ext : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ⊤ (pifPhaseVectorField (N_p := N_p) L q_e m_e S_k wavevec E_ext B_ext) :=
  contDiff_lorentzPhaseVectorField q_e m_e
    (contDiff_pifElectrostaticField L q_e S_k wavevec) hext B_ext

/-- Global Lipschitz bound on `fderiv ℝ (pifPhaseVectorField ...)` for `0 < L` whenever `E_ext` is
differentiable with `L_ext`-Lipschitz Fréchet derivative. -/
theorem norm_fderiv_pifPhaseVectorField_sub_le {N N_p : ℕ} {L : ℝ} (hL : 0 < L)
    (q_e m_e : ℝ) (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hd_ext : Differentiable ℝ E_ext) {L_ext : ℝ} (hL_ext : 0 ≤ L_ext)
    (hlip_ext : ∀ a b : EuclideanSpace ℝ (Fin 3),
      ‖fderiv ℝ E_ext a - fderiv ℝ E_ext b‖ ≤ L_ext * ‖a - b‖)
    (B_ext : EuclideanSpace ℝ (Fin 3)) (u w : PhaseSpace3D N_p) :
    ‖fderiv ℝ (pifPhaseVectorField L q_e m_e S_k wavevec E_ext B_ext) u -
        fderiv ℝ (pifPhaseVectorField L q_e m_e S_k wavevec E_ext B_ext) w‖ ≤
      (|q_e| / |m_e| *
        (4 * Real.sqrt (3 * ((N_p : ℝ) ^ 3)) * |q_e| *
          (∑ l : Mode3D N, ∑ d : Fin 3, ‖poissonFourierEntry (wavevec l) d‖) *
          ((L ^ 3)⁻¹ * (⨆ l : Mode3D N, ‖S_k l‖) ^ 2 * (⨆ l : Mode3D N, ‖wavevec l‖) ^ 2) +
          L_ext)) * ‖u - w‖ := by
  have hS : 0 ≤ ⨆ l : Mode3D N, ‖S_k l‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hK : 0 ≤ ⨆ l : Mode3D N, ‖wavevec l‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hW : 0 ≤ ∑ l : Mode3D N, ∑ d : Fin 3, ‖poissonFourierEntry (wavevec l) d‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  exact norm_fderiv_lorentzPhaseVectorField_sub_le
    ((contDiff_pifElectrostaticField L q_e S_k wavevec).differentiable (by simp))
    (by positivity) (norm_fderiv_pifElectrostaticField_sub_le hL q_e S_k wavevec)
    hd_ext hL_ext hlip_ext B_ext u w

/-- Exact continuous-time NUDFT-PIF slice propagator on `PhaseSpace3D N_p` over slice duration
`ΔT : ℝ`, defined via `TauCeti.flowOfLipschitz`. -/
noncomputable def pifExactPropagator {N N_p : ℕ} {L : ℝ} (hL : 0 < L)
    (q_e m_e : ℝ) (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K_ext : ℝ≥0}
    (hext : LipschitzWith K_ext E_ext) (B_ext : EuclideanSpace ℝ (Fin 3))
    (ΔT : ℝ) (u : PhaseSpace3D N_p) : PhaseSpace3D N_p :=
  TauCeti.flowOfLipschitz (pifPhaseVectorField L q_e m_e S_k wavevec E_ext B_ext)
    (lipschitzWith_pifPhaseVectorField N_p hL q_e m_e S_k wavevec hext B_ext) ΔT u

/-- Definitional unfolding of `pifExactPropagator`. -/
lemma pifExactPropagator_def {N N_p : ℕ} {L : ℝ} (hL : 0 < L) (q_e m_e : ℝ)
    (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K_ext : ℝ≥0}
    (hext : LipschitzWith K_ext E_ext) (B_ext : EuclideanSpace ℝ (Fin 3))
    (ΔT : ℝ) (u : PhaseSpace3D N_p) :
    pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT u =
      TauCeti.flowOfLipschitz (pifPhaseVectorField L q_e m_e S_k wavevec E_ext B_ext)
        (lipschitzWith_pifPhaseVectorField N_p hL q_e m_e S_k wavevec hext B_ext) ΔT u := by rfl

/-- At zero elapsed time `ΔT = 0`, `pifExactPropagator` is the identity on `PhaseSpace3D N_p`. -/
@[simp, grind =] lemma pifExactPropagator_zero {N N_p : ℕ} {L : ℝ} (hL : 0 < L) (q_e m_e : ℝ)
    (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K_ext : ℝ≥0}
    (hext : LipschitzWith K_ext E_ext) (B_ext : EuclideanSpace ℝ (Fin 3)) (u : PhaseSpace3D N_p) :
    pifExactPropagator hL q_e m_e S_k wavevec hext B_ext 0 u = u := by
  rw [pifExactPropagator_def, Flow.map_zero_apply]

/-- Flow composition (semigroup) law `Φ(t₁ + t₂, u) = Φ(t₁, Φ(t₂, u))` for `pifExactPropagator`. -/
lemma pifExactPropagator_add {N N_p : ℕ} {L : ℝ} (hL : 0 < L) (q_e m_e : ℝ)
    (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K_ext : ℝ≥0}
    (hext : LipschitzWith K_ext E_ext) (B_ext : EuclideanSpace ℝ (Fin 3))
    (t₁ t₂ : ℝ) (u : PhaseSpace3D N_p) :
    pifExactPropagator hL q_e m_e S_k wavevec hext B_ext (t₁ + t₂) u =
      pifExactPropagator hL q_e m_e S_k wavevec hext B_ext t₁
        (pifExactPropagator hL q_e m_e S_k wavevec hext B_ext t₂ u) := by
  rw [pifExactPropagator_def, pifExactPropagator_def, pifExactPropagator_def, Flow.map_add]

/-- Every trajectory `t ↦ pifExactPropagator ... t u` satisfies the exact NUDFT-PIF Newton–Lorentz
differential equation `γ'(t) = pifPhaseVectorField ... (γ(t))`. -/
theorem hasDerivAt_pifExactPropagator {N N_p : ℕ} {L : ℝ} (hL : 0 < L) (q_e m_e : ℝ)
    (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K_ext : ℝ≥0}
    (hext : LipschitzWith K_ext E_ext) (B_ext : EuclideanSpace ℝ (Fin 3))
    (u : PhaseSpace3D N_p) (t : ℝ) :
    HasDerivAt (fun s ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext s u)
      (pifPhaseVectorField L q_e m_e S_k wavevec E_ext B_ext
        (pifExactPropagator hL q_e m_e S_k wavevec hext B_ext t u)) t := by
  simp_rw [pifExactPropagator_def]
  exact TauCeti.hasDerivAt_flowOfLipschitz
    (lipschitzWith_pifPhaseVectorField N_p hL q_e m_e S_k wavevec hext B_ext) u t

/-- Exact free-streaming along co-located states: when `E_ext = 0`, `B_ext = 0`, and the Fourier
shape weights are real-valued (`0 < L`), co-located particles move inertially along `a + ΔT • w`
with constant velocity `w` under `pifExactPropagator`. -/
theorem pifExactPropagator_constParticleConfig {N N_p : ℕ} {L : ℝ} (hL : 0 < L)
    (q_e m_e : ℝ) (s : Mode3D N → ℝ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    {K_ext : ℝ≥0}
    (hext : LipschitzWith K_ext (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))
    (ΔT : ℝ) (a w : EuclideanSpace ℝ (Fin 3)) :
    pifExactPropagator hL q_e m_e (fun l ↦ (s l : ℂ)) wavevec hext 0 ΔT
        (mkPhaseState (constParticleConfig N_p a) (constParticleConfig N_p w)) =
      mkPhaseState (constParticleConfig N_p (a + ΔT • w)) (constParticleConfig N_p w) := by
  let γ : ℝ → PhaseSpace3D N_p := fun t ↦
    mkPhaseState (constParticleConfig N_p a + t • constParticleConfig N_p w)
      (constParticleConfig N_p w)
  have hγ0 : γ 0 = mkPhaseState (constParticleConfig N_p a) (constParticleConfig N_p w) := by
    simp [γ]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ
      (pifPhaseVectorField L q_e m_e (fun l ↦ (s l : ℂ)) wavevec 0 0 (γ t)) t := fun t ↦ by
    have hpos_t : constParticleConfig N_p a + t • constParticleConfig N_p w =
        constParticleConfig N_p (a + t • w) := by
      rw [constParticleConfig_add, constParticleConfig_smul]
    have hV : pifPhaseVectorField L q_e m_e (fun l ↦ (s l : ℂ)) wavevec 0 0 (γ t) =
        mkPhaseState (constParticleConfig N_p w) 0 := phaseState_ext rfl
      (by ext i d; simp [γ, hpos_t, pifElectrostaticField_constParticleConfig hL])
    rw [hV]
    have hsmul := (hasDerivAt_id t).smul_const (F := ParticleConfig3D N_p)
      (constParticleConfig N_p w)
    rw [one_smul] at hsmul
    exact (mkPhaseStateCLM N_p).hasFDerivAt.comp_hasDerivAt t
      ((hsmul.const_add (constParticleConfig N_p a)).prodMk
        (hasDerivAt_const t (constParticleConfig N_p w)))
  have heq := TauCeti.eq_flowOfLipschitz
    (lipschitzWith_pifPhaseVectorField N_p hL q_e m_e (fun l ↦ (s l : ℂ)) wavevec hext 0)
    hγ_deriv ΔT
  rw [hγ0, ← pifExactPropagator_def hL q_e m_e (fun l ↦ (s l : ℂ)) wavevec hext 0] at heq
  rw [← heq]; simp only [γ, constParticleConfig_add, constParticleConfig_smul]

end ParticleInFourier

end Papers.arxiv_2407_00485

end
