module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agissilaos Athanassoulis, Theodoros
   Katsaounis, Irene Kyza, "Efficient numerical approximations for a non-conservative Nonlinear
   Schrodinger equation appearing in wind-forced ocean waves", arXiv:2401.16835,
   https://arxiv.org/abs/2401.16835. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Continuous Mass and Energy Balance Laws for the Non-Conservative NLS

This module formalizes the continuous formulation, augmented relaxation reformulation, and
continuous mass and energy balance laws for the non-conservative nonlinear Schrödinger equation
(NCNLS) with time-dependent coefficients $p(t), q(t), r(t) \in \mathbb{R}$,
$$\mathrm{i} u_t + p(t)\Delta u + q(t)|u|^2 u + \mathrm{i} r(t) u = 0,$$
modeling wind-forced surface water waves on a spatial domain $\Omega \subseteq \mathbb{R}^d$
with homogeneous Dirichlet or periodic boundary conditions.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Definitions and Results

* `euclideanVolume`, `gradC`: canonical $d$-dimensional Lebesgue measure on
  `EuclideanSpace ℝ (Fin d)` and complex spatial gradient $\nabla v(x) \in \mathbb{C}^d$.
* `continuousMass`, `continuousKineticEnergy`, `continuousPotentialEnergy`: the continuous mass
  $\mathcal{M}(t) = \|u(t)\|_{L^2(\Omega)}^2$, kinetic energy
  $\mathcal{E}_\kappa(t) = \|\nabla u(t)\|_{L^2(\Omega)}^2$, and potential energy
  $\mathcal{E}_p(t) = \|u(t)\|_{L^4(\Omega)}^4$.
* `IsNCNLSPDEAt`, `IsAugmentedNCNLSPDEAt`, `isNCNLSPDEAt_iff_exists_augmented`: pointwise NCNLS
  equation and equivalence with the enlarged relaxation system introducing $\phi = |u|^2$.
* `continuous_mass_balance`, `continuous_energy_balance`: exact time evolution of mass and
  kinetic/potential energies via differentiation under the integral sign and Green's identity.
* `continuous_mass_exponential_solution`, `continuous_mass_const_coeff`,
  `continuous_energy_const_coeff`, `continuous_mass_energy_conservative`: explicit exponential
  integration of the mass ODE, time-independent coefficient specialization, and conservative limit
  ($r_0 = 0$).
* `green_first_identity_Ioo_of_boundary_zero`: concrete one-dimensional Green's first identity on
  $(a, b)$ covering both homogeneous Dirichlet and periodic endpoint conditions.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16835

open MeasureTheory Filter Topology
open scoped InnerProductSpace Interval

/-! ### Spatial Measure, Complex Gradient, and Continuous Mass/Energy Functionals -/

/-- Canonical `d`-dimensional Lebesgue measure on `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def euclideanVolume (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).map (WithLp.toLp 2)

theorem euclideanVolume_def (d : ℕ) :
    euclideanVolume d = (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).map (WithLp.toLp 2) :=
  rfl

/-- Complex spatial gradient of a complex-valued function on `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def gradC {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ fderiv ℝ v x (EuclideanSpace.single i 1)

theorem gradC_def {d : ℕ} :
    @gradC d = fun v x ↦ WithLp.toLp 2 fun i : Fin d ↦
      fderiv ℝ v x (EuclideanSpace.single i 1) := rfl

@[simp]
theorem gradC_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradC v x i = fderiv ℝ v x (EuclideanSpace.single i 1) := rfl

/-- Squared Euclidean norm of `gradC v x` as the sum of squared coordinate derivatives. -/
theorem norm_gradC_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradC v x‖ ^ 2 = ∑ i : Fin d, ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp only [gradC_apply]

/-- Coordinate expansion of the complex inner product of two spatial gradients. -/
theorem inner_gradC {d : ℕ} (v w : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪gradC v x, gradC w x⟫_ℂ =
      ∑ i : Fin d, fderiv ℝ w x (EuclideanSpace.single i 1) *
        starRingEnd ℂ (fderiv ℝ v x (EuclideanSpace.single i 1)) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gradC_apply, gradC_apply, RCLike.inner_apply, starRingEnd_apply]

/-- Continuous mass functional `∫ x in Ω, ‖u t x‖ ^ 2 ∂μ`. -/
@[expose]
def continuousMass {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) : ℝ :=
  ∫ x in Ω, ‖u t x‖ ^ 2 ∂μ

theorem continuousMass_def {d : ℕ} :
    @continuousMass d = fun μ Ω u t ↦ ∫ x in Ω, ‖u t x‖ ^ 2 ∂μ := rfl

@[simp]
theorem continuousMass_apply {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) :
    continuousMass μ Ω u t = ∫ x in Ω, ‖u t x‖ ^ 2 ∂μ := rfl

/-- Continuous kinetic energy functional `∫ x in Ω, ‖gradC (u t) x‖ ^ 2 ∂μ`. -/
@[expose]
def continuousKineticEnergy {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) : ℝ :=
  ∫ x in Ω, ‖gradC (u t) x‖ ^ 2 ∂μ

theorem continuousKineticEnergy_def {d : ℕ} :
    @continuousKineticEnergy d = fun μ Ω u t ↦ ∫ x in Ω, ‖gradC (u t) x‖ ^ 2 ∂μ := rfl

@[simp]
theorem continuousKineticEnergy_apply {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) :
    continuousKineticEnergy μ Ω u t = ∫ x in Ω, ‖gradC (u t) x‖ ^ 2 ∂μ := rfl

/-- Continuous potential energy functional `∫ x in Ω, ‖u t x‖ ^ 4 ∂μ`. -/
@[expose]
def continuousPotentialEnergy {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) : ℝ :=
  ∫ x in Ω, ‖u t x‖ ^ 4 ∂μ

theorem continuousPotentialEnergy_def {d : ℕ} :
    @continuousPotentialEnergy d = fun μ Ω u t ↦ ∫ x in Ω, ‖u t x‖ ^ 4 ∂μ := rfl

@[simp]
theorem continuousPotentialEnergy_apply {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) :
    continuousPotentialEnergy μ Ω u t = ∫ x in Ω, ‖u t x‖ ^ 4 ∂μ := rfl

/-! ### Non-Conservative NLS PDE and Augmented Relaxation Reformulation -/

/-- Pointwise non-conservative nonlinear Schrödinger equation
`i * u_t + p(t) * Δu + q(t) * |u|^2 * u + i * r(t) * u = 0` at `(x, t)`. -/
@[expose]
def IsNCNLSPDEAt {d : ℕ} (p q r : ℝ → ℝ)
    (u u_t lap_u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop :=
  Complex.I * u_t t x + (p t : ℂ) * lap_u t x +
    (q t : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x +
    Complex.I * (r t : ℂ) * u t x = 0

theorem isNCNLSPDEAt_def {d : ℕ} :
    @IsNCNLSPDEAt d = fun p q r u u_t lap_u x t ↦
      Complex.I * u_t t x + (p t : ℂ) * lap_u t x +
        (q t : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x +
        Complex.I * (r t : ℂ) * u t x = 0 := rfl

@[simp]
theorem isNCNLSPDEAt_iff {d : ℕ} (p q r : ℝ → ℝ)
    (u u_t lap_u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsNCNLSPDEAt p q r u u_t lap_u x t ↔
      Complex.I * u_t t x + (p t : ℂ) * lap_u t x +
        (q t : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x +
        Complex.I * (r t : ℂ) * u t x = 0 := Iff.rfl

/-- Pointwise enlarged relaxation system introducing the real auxiliary variable `φ = |u|^2`:
`u_t - i * p(t) * Δu - i * q(t) * φ * u + r(t) * u = 0` and `φ = |u|^2`. -/
@[expose]
def IsAugmentedNCNLSPDEAt {d : ℕ} (p q r : ℝ → ℝ)
    (u u_t lap_u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ)
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop :=
  u_t t x - Complex.I * (p t : ℂ) * lap_u t x -
    Complex.I * (q t : ℂ) * (φ t x : ℂ) * u t x +
    (r t : ℂ) * u t x = 0 ∧ φ t x = ‖u t x‖ ^ 2

theorem isAugmentedNCNLSPDEAt_def {d : ℕ} :
    @IsAugmentedNCNLSPDEAt d = fun p q r u u_t lap_u φ x t ↦
      u_t t x - Complex.I * (p t : ℂ) * lap_u t x -
        Complex.I * (q t : ℂ) * (φ t x : ℂ) * u t x +
        (r t : ℂ) * u t x = 0 ∧ φ t x = ‖u t x‖ ^ 2 := rfl

theorem isAugmentedNCNLSPDEAt_iff {d : ℕ} (p q r : ℝ → ℝ)
    (u u_t lap_u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ)
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsAugmentedNCNLSPDEAt p q r u u_t lap_u φ x t ↔
      u_t t x - Complex.I * (p t : ℂ) * lap_u t x -
        Complex.I * (q t : ℂ) * (φ t x : ℂ) * u t x +
        (r t : ℂ) * u t x = 0 ∧ φ t x = ‖u t x‖ ^ 2 := Iff.rfl

/-- Equivalence between the pointwise NCNLS PDE and the existence of an auxiliary relaxation
field `φ` solving the enlarged system. -/
theorem isNCNLSPDEAt_iff_exists_augmented {d : ℕ} (p q r : ℝ → ℝ)
    (u u_t lap_u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsNCNLSPDEAt p q r u u_t lap_u x t ↔
      ∃ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        IsAugmentedNCNLSPDEAt p q r u u_t lap_u φ x t := by
  constructor
  · intro h
    refine ⟨fun s y ↦ ‖u s y‖ ^ 2, ?_, rfl⟩
    rw [isNCNLSPDEAt_iff] at h
    have hmul := congr_arg (-Complex.I * ·) h
    simp only [mul_zero] at hmul
    calc
      u_t t x - Complex.I * (p t : ℂ) * lap_u t x -
          Complex.I * (q t : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x + (r t : ℂ) * u t x
        = -Complex.I * (Complex.I * u_t t x + (p t : ℂ) * lap_u t x +
            (q t : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x +
            Complex.I * (r t : ℂ) * u t x) := by ring_nf; simp [Complex.I_sq]
      _ = 0 := hmul
  · rintro ⟨φ, hsys, hφ⟩
    rw [isNCNLSPDEAt_iff]; rw [hφ] at hsys
    have hmul := congr_arg (Complex.I * ·) hsys
    simp only [mul_zero] at hmul
    calc
      Complex.I * u_t t x + (p t : ℂ) * lap_u t x +
          (q t : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x + Complex.I * (r t : ℂ) * u t x
        = Complex.I * (u_t t x - Complex.I * (p t : ℂ) * lap_u t x -
            Complex.I * (q t : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x +
            (r t : ℂ) * u t x) := by ring_nf; simp [Complex.I_sq]
      _ = 0 := hmul

/-! ### Pointwise Differentiation and Algebraic Identities -/

/-- Time derivative of `‖f s‖ ^ 2` for a complex-valued differentiable function `f : ℝ → ℂ`. -/
theorem hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (f' * starRingEnd ℂ (f t)).re) t := by
  have h := hf.norm_sq
  have hinner : ⟪f t, f'⟫_ℝ = (f' * starRingEnd ℂ (f t)).re := by
    change RCLike.re (⟪f t, f'⟫_ℂ) = (f' * starRingEnd ℂ (f t)).re
    simp only [RCLike.inner_apply]; rfl
  rwa [hinner] at h

/-- Time derivative of `‖f s‖ ^ 4` for a complex-valued differentiable function `f : ℝ → ℂ`. -/
theorem hasDerivAt_norm_four_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 4)
      (4 * (‖f t‖ ^ 2 * (f' * starRingEnd ℂ (f t)).re)) t := by
  have hpow : HasDerivAt (fun s ↦ (‖f s‖ ^ 2) ^ 2)
      (((2 : ℕ) : ℝ) * (‖f t‖ ^ 2) ^ (2 - 1) *
        (2 * (f' * starRingEnd ℂ (f t)).re)) t :=
    (hasDerivAt_norm_sq_complex hf).pow 2
  convert hpow using 1
  · ext s; ring
  · norm_num; ring

/-- Time derivative of `‖gradC (u s) x‖ ^ 2` assuming equality of mixed space-time partial
derivatives at `(x, t)`. -/
theorem hasDerivAt_norm_gradC_sq {d : ℕ}
    {u u_t : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hgrad : ∀ i : Fin d, HasDerivAt
      (fun s ↦ fderiv ℝ (u s) x (EuclideanSpace.single i 1))
      (fderiv ℝ (u_t t) x (EuclideanSpace.single i 1)) t) :
    HasDerivAt (fun s ↦ ‖gradC (u s) x‖ ^ 2)
      (2 * (⟪gradC (u_t t) x, gradC (u t) x⟫_ℂ).re) t := by
  have hterm : ∀ i : Fin d, HasDerivAt
      (fun s ↦ ‖fderiv ℝ (u s) x (EuclideanSpace.single i 1)‖ ^ 2)
      (2 * (fderiv ℝ (u t) x (EuclideanSpace.single i 1) *
        starRingEnd ℂ (fderiv ℝ (u_t t) x (EuclideanSpace.single i 1))).re) t := by
    intro i
    have hi := hasDerivAt_norm_sq_complex (hgrad i)
    have hstar := congr_arg Complex.re
      (map_mul (starRingEnd ℂ) (fderiv ℝ (u_t t) x (EuclideanSpace.single i 1))
        (starRingEnd ℂ (fderiv ℝ (u t) x (EuclideanSpace.single i 1))))
    simp only [Complex.conj_re, starRingEnd_self_apply] at hstar
    have hconj :
        (fderiv ℝ (u_t t) x (EuclideanSpace.single i 1) *
          starRingEnd ℂ (fderiv ℝ (u t) x (EuclideanSpace.single i 1))).re =
        (fderiv ℝ (u t) x (EuclideanSpace.single i 1) *
          starRingEnd ℂ (fderiv ℝ (u_t t) x (EuclideanSpace.single i 1))).re := by
      simpa only [mul_comm] using hstar
    rwa [hconj] at hi
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  convert hsum using 1
  · ext s; exact norm_gradC_sq (u s) x
  · rw [inner_gradC]
    change 2 * Complex.reAddGroupHom (∑ i, _) = _
    rw [map_sum, Finset.mul_sum]; rfl

private lemma complex_mul_conj_normSq (z : ℂ) :
    z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Pointwise identity obtained by multiplying the NCNLS PDE by `starRingEnd ℂ (u t x)`. -/
theorem ncnls_mul_conj_u {d : ℕ} {p q r : ℝ → ℝ}
    {u u_t lap_u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hpde : IsNCNLSPDEAt p q r u u_t lap_u x t) :
    Complex.I * (u_t t x * starRingEnd ℂ (u t x)) +
      (p t : ℂ) * (lap_u t x * starRingEnd ℂ (u t x)) +
      (q t : ℂ) * ((‖u t x‖ ^ 4 : ℝ) : ℂ) +
      Complex.I * (r t : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) = 0 := by
  rw [isNCNLSPDEAt_iff] at hpde
  have hmul := congr_arg (· * starRingEnd ℂ (u t x)) hpde
  simp only [zero_mul] at hmul
  have h4 : ((‖u t x‖ ^ 2 : ℝ) : ℂ) * (u t x * starRingEnd ℂ (u t x)) =
      ((‖u t x‖ ^ 4 : ℝ) : ℂ) := by
    rw [complex_mul_conj_normSq, ← Complex.ofReal_mul]; congr 1; ring
  calc
    Complex.I * (u_t t x * starRingEnd ℂ (u t x)) +
        (p t : ℂ) * (lap_u t x * starRingEnd ℂ (u t x)) +
        (q t : ℂ) * ((‖u t x‖ ^ 4 : ℝ) : ℂ) +
        Complex.I * (r t : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ)
      = (Complex.I * u_t t x + (p t : ℂ) * lap_u t x +
          (q t : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x +
          Complex.I * (r t : ℂ) * u t x) * starRingEnd ℂ (u t x) := by
        rw [← h4, ← complex_mul_conj_normSq]; ring
    _ = 0 := hmul

/-- Pointwise identity obtained by multiplying the NCNLS PDE by `starRingEnd ℂ (u_t t x)`. -/
theorem ncnls_mul_conj_ut {d : ℕ} {p q r : ℝ → ℝ}
    {u u_t lap_u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hpde : IsNCNLSPDEAt p q r u u_t lap_u x t) :
    Complex.I * ((‖u_t t x‖ ^ 2 : ℝ) : ℂ) +
      (p t : ℂ) * (lap_u t x * starRingEnd ℂ (u_t t x)) +
      (q t : ℂ) * (((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x * starRingEnd ℂ (u_t t x)) +
      Complex.I * (r t : ℂ) * (u t x * starRingEnd ℂ (u_t t x)) = 0 := by
  rw [isNCNLSPDEAt_iff] at hpde
  have hmul := congr_arg (· * starRingEnd ℂ (u_t t x)) hpde
  simp only [zero_mul] at hmul
  calc
    Complex.I * ((‖u_t t x‖ ^ 2 : ℝ) : ℂ) +
        (p t : ℂ) * (lap_u t x * starRingEnd ℂ (u_t t x)) +
        (q t : ℂ) * (((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x * starRingEnd ℂ (u_t t x)) +
        Complex.I * (r t : ℂ) * (u t x * starRingEnd ℂ (u_t t x))
      = (Complex.I * u_t t x + (p t : ℂ) * lap_u t x +
          (q t : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x +
          Complex.I * (r t : ℂ) * u t x) * starRingEnd ℂ (u_t t x) := by
        rw [← complex_mul_conj_normSq]; ring
    _ = 0 := hmul

private lemma integral_add_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℂ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    (∫ x, (f₁ x + f₂ x + f₃ x + f₄ x) ∂μ) =
      (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ) := by
  have h12 : Integrable (fun x ↦ f₁ x + f₂ x) μ := h₁.add h₂
  have h123 : Integrable (fun x ↦ f₁ x + f₂ x + f₃ x) μ := h12.add h₃
  rw [integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

/-! ### Continuous Mass and Energy Balance Laws -/

/-- Continuous balance of mass for solutions of the non-conservative NLS equation:
`d/dt M(t) = -2 * r(t) * M(t)`. -/
theorem continuous_mass_balance {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {p q r : ℝ → ℝ} {u u_t lap_u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {t : ℝ} {s₀ : Set ℝ} (hs₀ : s₀ ∈ 𝓝 t) {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x ↦ ‖u s x‖ ^ 2) (μ.restrict Ω))
    (hF_int : Integrable (fun x ↦ ‖u t x‖ ^ 2) (μ.restrict Ω))
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦ 2 * (u_t t x * starRingEnd ℂ (u t x)).re) (μ.restrict Ω))
    (h_bound : ∀ᵐ x ∂(μ.restrict Ω), ∀ s ∈ s₀,
      ‖2 * (u_t s x * starRingEnd ℂ (u s x)).re‖ ≤ bound x)
    (hbound_int : Integrable bound (μ.restrict Ω))
    (hu_diff : ∀ x ∈ Ω, ∀ s ∈ s₀, HasDerivAt (fun τ ↦ u τ x) (u_t s x) s)
    (hpde : ∀ x ∈ Ω, IsNCNLSPDEAt p q r u u_t lap_u x t)
    (hint_ut_u : Integrable (fun x ↦ u_t t x * starRingEnd ℂ (u t x)) (μ.restrict Ω))
    (hint_lap_u : Integrable (fun x ↦ lap_u t x * starRingEnd ℂ (u t x)) (μ.restrict Ω))
    (hint_u4 : Integrable (fun x ↦ ‖u t x‖ ^ 4) (μ.restrict Ω))
    (hGreen_u : ∫ x in Ω, lap_u t x * starRingEnd ℂ (u t x) ∂μ =
      -∫ x in Ω, ((‖gradC (u t) x‖ ^ 2 : ℝ) : ℂ) ∂μ) :
    HasDerivAt (continuousMass μ Ω u) (-2 * r t * continuousMass μ Ω u t) t := by
  have hdiff_ae : ∀ᵐ x ∂(μ.restrict Ω), ∀ s ∈ s₀,
      HasDerivAt (fun τ ↦ ‖u τ x‖ ^ 2) (2 * (u_t s x * starRingEnd ℂ (u s x)).re) s := by
    filter_upwards [ae_restrict_mem hΩ] with x hx s hs
    exact hasDerivAt_norm_sq_complex (hu_diff x hx s hs)
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs₀ hF_meas hF_int
    hF'_meas h_bound hbound_int hdiff_ae).2
  have hderiv_pull :
      (∫ x in Ω, 2 * (u_t t x * starRingEnd ℂ (u t x)).re ∂μ) =
        2 * ∫ x in Ω, (u_t t x * starRingEnd ℂ (u t x)).re ∂μ := integral_const_mul 2 _
  have hre_comm :
      (∫ x in Ω, (u_t t x * starRingEnd ℂ (u t x)).re ∂μ) =
        (∫ x in Ω, u_t t x * starRingEnd ℂ (u t x) ∂μ).re :=
    ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_ut_u
  have h1 : Integrable (fun x ↦ Complex.I * (u_t t x * starRingEnd ℂ (u t x)))
      (μ.restrict Ω) := hint_ut_u.const_mul Complex.I
  have h2 : Integrable (fun x ↦ (p t : ℂ) * (lap_u t x * starRingEnd ℂ (u t x)))
      (μ.restrict Ω) := hint_lap_u.const_mul (p t : ℂ)
  have h3 : Integrable (fun x ↦ (q t : ℂ) * ((‖u t x‖ ^ 4 : ℝ) : ℂ))
      (μ.restrict Ω) := hint_u4.ofReal.const_mul (q t : ℂ)
  have h4 : Integrable (fun x ↦ Complex.I * (r t : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ))
      (μ.restrict Ω) := hF_int.ofReal.const_mul (Complex.I * (r t : ℂ))
  have hint_zero :
      (∫ x in Ω, (Complex.I * (u_t t x * starRingEnd ℂ (u t x)) +
        (p t : ℂ) * (lap_u t x * starRingEnd ℂ (u t x)) +
        (q t : ℂ) * ((‖u t x‖ ^ 4 : ℝ) : ℂ) +
        Complex.I * (r t : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ)) ∂μ) = 0 := by
    rw [setIntegral_congr_fun hΩ (fun x hx ↦ ncnls_mul_conj_u (hpde x hx)), integral_zero]
  rw [integral_add_four h1 h2 h3 h4, integral_const_mul Complex.I,
    integral_const_mul (p t : ℂ), integral_const_mul (q t : ℂ),
    integral_const_mul (Complex.I * (r t : ℂ)), hGreen_u] at hint_zero
  simp only [integral_complex_ofReal] at hint_zero
  have him := congr_arg Complex.im hint_zero
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.zero_im,
    zero_mul, one_mul, sub_zero, zero_add, add_zero] at him
  have hre_val : (∫ x in Ω, u_t t x * starRingEnd ℂ (u t x) ∂μ).re =
      -r t * continuousMass μ Ω u t := by rw [continuousMass_apply]; linarith
  have hrate : (∫ x in Ω, 2 * (u_t t x * starRingEnd ℂ (u t x)).re ∂μ) =
      -2 * r t * continuousMass μ Ω u t := by rw [hderiv_pull, hre_comm, hre_val]; ring
  simpa only [continuousMass_def, hrate] using hderiv_int

/-- Time derivative of the continuous kinetic energy functional. -/
theorem continuous_kineticEnergy_hasDerivAt {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {u u_t : ℝ → EuclideanSpace ℝ (Fin d) → ℂ} {t : ℝ} {s₀ : Set ℝ} (hs₀ : s₀ ∈ 𝓝 t)
    {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun x ↦ ‖gradC (u s) x‖ ^ 2) (μ.restrict Ω))
    (hF_int : Integrable (fun x ↦ ‖gradC (u t) x‖ ^ 2) (μ.restrict Ω))
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦ 2 * (⟪gradC (u_t t) x, gradC (u t) x⟫_ℂ).re) (μ.restrict Ω))
    (h_bound : ∀ᵐ x ∂(μ.restrict Ω), ∀ s ∈ s₀,
      ‖2 * (⟪gradC (u_t s) x, gradC (u s) x⟫_ℂ).re‖ ≤ bound x)
    (hbound_int : Integrable bound (μ.restrict Ω))
    (hgrad_diff : ∀ x ∈ Ω, ∀ i : Fin d, ∀ s ∈ s₀, HasDerivAt
      (fun τ ↦ fderiv ℝ (u τ) x (EuclideanSpace.single i 1))
      (fderiv ℝ (u_t s) x (EuclideanSpace.single i 1)) s) :
    HasDerivAt (continuousKineticEnergy μ Ω u)
      (2 * ∫ x in Ω, (⟪gradC (u_t t) x, gradC (u t) x⟫_ℂ).re ∂μ) t := by
  have hdiff_ae : ∀ᵐ x ∂(μ.restrict Ω), ∀ s ∈ s₀,
      HasDerivAt (fun τ ↦ ‖gradC (u τ) x‖ ^ 2)
        (2 * (⟪gradC (u_t s) x, gradC (u s) x⟫_ℂ).re) s := by
    filter_upwards [ae_restrict_mem hΩ] with x hx s hs
    exact hasDerivAt_norm_gradC_sq (fun i ↦ hgrad_diff x hx i s hs)
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs₀ hF_meas hF_int
    hF'_meas h_bound hbound_int hdiff_ae).2
  have hpull :
      (∫ x in Ω, 2 * (⟪gradC (u_t t) x, gradC (u t) x⟫_ℂ).re ∂μ) =
        2 * ∫ x in Ω, (⟪gradC (u_t t) x, gradC (u t) x⟫_ℂ).re ∂μ := integral_const_mul 2 _
  simpa only [continuousKineticEnergy_def, hpull] using hderiv_int

/-- Time derivative of the continuous potential energy functional. -/
theorem continuous_potentialEnergy_hasDerivAt {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {u u_t : ℝ → EuclideanSpace ℝ (Fin d) → ℂ} {t : ℝ} {s₀ : Set ℝ} (hs₀ : s₀ ∈ 𝓝 t)
    {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x ↦ ‖u s x‖ ^ 4) (μ.restrict Ω))
    (hF_int : Integrable (fun x ↦ ‖u t x‖ ^ 4) (μ.restrict Ω))
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦ 4 * (‖u t x‖ ^ 2 * (u_t t x * starRingEnd ℂ (u t x)).re))
      (μ.restrict Ω))
    (h_bound : ∀ᵐ x ∂(μ.restrict Ω), ∀ s ∈ s₀,
      ‖4 * (‖u s x‖ ^ 2 * (u_t s x * starRingEnd ℂ (u s x)).re)‖ ≤ bound x)
    (hbound_int : Integrable bound (μ.restrict Ω))
    (hu_diff : ∀ x ∈ Ω, ∀ s ∈ s₀, HasDerivAt (fun τ ↦ u τ x) (u_t s x) s) :
    HasDerivAt (continuousPotentialEnergy μ Ω u)
      (4 * ∫ x in Ω, ‖u t x‖ ^ 2 * (u_t t x * starRingEnd ℂ (u t x)).re ∂μ) t := by
  have hdiff_ae : ∀ᵐ x ∂(μ.restrict Ω), ∀ s ∈ s₀,
      HasDerivAt (fun τ ↦ ‖u τ x‖ ^ 4)
        (4 * (‖u s x‖ ^ 2 * (u_t s x * starRingEnd ℂ (u s x)).re)) s := by
    filter_upwards [ae_restrict_mem hΩ] with x hx s hs
    exact hasDerivAt_norm_four_complex (hu_diff x hx s hs)
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs₀ hF_meas hF_int
    hF'_meas h_bound hbound_int hdiff_ae).2
  have hpull :
      (∫ x in Ω, 4 * (‖u t x‖ ^ 2 * (u_t t x * starRingEnd ℂ (u t x)).re) ∂μ) =
        4 * ∫ x in Ω, ‖u t x‖ ^ 2 * (u_t t x * starRingEnd ℂ (u t x)).re ∂μ :=
    integral_const_mul 4 _
  simpa only [continuousPotentialEnergy_def, hpull] using hderiv_int

-- Note on sign in the energy balance law (`main.tex:213, 235, 256`):
-- Multiplying `i u_t + p Δu + q |u|^2 u + i r u = 0` by `u_t*` and taking real parts yields
-- `-1/2 p d/dt ‖∇u‖^2 + 1/4 q d/dt ‖u‖_{L^4}^4 + Re(i r ∫ u u_t*) = 0`, where
-- `Re(i r ∫ u u_t*) = r (-p ‖∇u‖^2 + q ‖u‖_{L^4}^4)`, so the true Hamiltonian balance law is
-- `1/2 p(t) d/dt E_κ(t) - 1/4 q(t) d/dt E_p(t) = -r(t) (p(t) E_κ(t) - q(t) E_p(t))`.
/-- Continuous balance of energy for solutions of the non-conservative NLS equation:
`1/2 * p(t) * d/dt E_κ(t) - 1/4 * q(t) * d/dt E_p(t) = -r(t) * (p(t) * E_κ(t) - q(t) * E_p(t))`. -/
theorem continuous_energy_balance {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {p q r : ℝ → ℝ} {u u_t lap_u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ} {t : ℝ} {dEκ dEp : ℝ}
    (hdEκ : HasDerivAt (continuousKineticEnergy μ Ω u) dEκ t)
    (hdEp : HasDerivAt (continuousPotentialEnergy μ Ω u) dEp t)
    (hEκ_val : dEκ = 2 * ∫ x in Ω, (⟪gradC (u_t t) x, gradC (u t) x⟫_ℂ).re ∂μ)
    (hEp_val : dEp = 4 * ∫ x in Ω, ‖u t x‖ ^ 2 * (u_t t x * starRingEnd ℂ (u t x)).re ∂μ)
    (hpde : ∀ x ∈ Ω, IsNCNLSPDEAt p q r u u_t lap_u x t)
    (hint_ut2 : Integrable (fun x ↦ ‖u_t t x‖ ^ 2) (μ.restrict Ω))
    (hint_lap_ut : Integrable (fun x ↦ lap_u t x * starRingEnd ℂ (u_t t x)) (μ.restrict Ω))
    (hint_grad_ut_u : Integrable
      (fun x ↦ ⟪gradC (u_t t) x, gradC (u t) x⟫_ℂ) (μ.restrict Ω))
    (hint_u2_u_ut : Integrable
      (fun x ↦ ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x * starRingEnd ℂ (u_t t x)) (μ.restrict Ω))
    (hint_u_ut : Integrable (fun x ↦ u t x * starRingEnd ℂ (u_t t x)) (μ.restrict Ω))
    (hint_lap_u : Integrable (fun x ↦ lap_u t x * starRingEnd ℂ (u t x)) (μ.restrict Ω))
    (hint_u4 : Integrable (fun x ↦ ‖u t x‖ ^ 4) (μ.restrict Ω))
    (hint_u2 : Integrable (fun x ↦ ‖u t x‖ ^ 2) (μ.restrict Ω))
    (hGreen_ut : ∫ x in Ω, lap_u t x * starRingEnd ℂ (u_t t x) ∂μ =
      -∫ x in Ω, ⟪gradC (u_t t) x, gradC (u t) x⟫_ℂ ∂μ)
    (hGreen_u : ∫ x in Ω, lap_u t x * starRingEnd ℂ (u t x) ∂μ =
      -∫ x in Ω, ((‖gradC (u t) x‖ ^ 2 : ℝ) : ℂ) ∂μ) :
    HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * p t * continuousKineticEnergy μ Ω u s -
        (1 / 4 : ℝ) * q t * continuousPotentialEnergy μ Ω u s)
      (-r t * (p t * continuousKineticEnergy μ Ω u t -
        q t * continuousPotentialEnergy μ Ω u t)) t := by
  have hcomb := (hdEκ.const_mul ((1 / 2 : ℝ) * p t)).sub (hdEp.const_mul ((1 / 4 : ℝ) * q t))
  have h1 : Integrable (fun x ↦ Complex.I * ((‖u_t t x‖ ^ 2 : ℝ) : ℂ))
      (μ.restrict Ω) := hint_ut2.ofReal.const_mul Complex.I
  have h2 : Integrable (fun x ↦ (p t : ℂ) * (lap_u t x * starRingEnd ℂ (u_t t x)))
      (μ.restrict Ω) := hint_lap_ut.const_mul (p t : ℂ)
  have h3 : Integrable
      (fun x ↦ (q t : ℂ) * (((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x * starRingEnd ℂ (u_t t x)))
      (μ.restrict Ω) := hint_u2_u_ut.const_mul (q t : ℂ)
  have h4 : Integrable (fun x ↦ Complex.I * (r t : ℂ) * (u t x * starRingEnd ℂ (u_t t x)))
      (μ.restrict Ω) := hint_u_ut.const_mul (Complex.I * (r t : ℂ))
  have hint_zero :
      (∫ x in Ω, (Complex.I * ((‖u_t t x‖ ^ 2 : ℝ) : ℂ) +
        (p t : ℂ) * (lap_u t x * starRingEnd ℂ (u_t t x)) +
        (q t : ℂ) * (((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x * starRingEnd ℂ (u_t t x)) +
        Complex.I * (r t : ℂ) * (u t x * starRingEnd ℂ (u_t t x))) ∂μ) = 0 := by
    rw [setIntegral_congr_fun hΩ (fun x hx ↦ ncnls_mul_conj_ut (hpde x hx)), integral_zero]
  rw [integral_add_four h1 h2 h3 h4, integral_const_mul Complex.I,
    integral_const_mul (p t : ℂ), integral_const_mul (q t : ℂ),
    integral_const_mul (Complex.I * (r t : ℂ)), hGreen_ut] at hint_zero
  simp only [integral_complex_ofReal] at hint_zero
  have hre_ut := congr_arg Complex.re hint_zero
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.I_re, Complex.I_im, Complex.zero_re,
    zero_mul, one_mul, sub_zero, zero_add] at hre_ut
  have hre_grad :
      (∫ x in Ω, ⟪gradC (u_t t) x, gradC (u t) x⟫_ℂ ∂μ).re =
        ∫ x in Ω, (⟪gradC (u_t t) x, gradC (u t) x⟫_ℂ).re ∂μ :=
    (ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_grad_ut_u).symm
  have hre_pot_comm :
      (∫ x in Ω, ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x * starRingEnd ℂ (u_t t x) ∂μ).re =
        ∫ x in Ω, ‖u t x‖ ^ 2 * (u_t t x * starRingEnd ℂ (u t x)).re ∂μ := by
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_u2_u_ut
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    refine setIntegral_congr_fun hΩ fun x _ ↦ ?_
    have hstar := congr_arg Complex.re
      (map_mul (starRingEnd ℂ) (u t x) (starRingEnd ℂ (u_t t x)))
    simp only [Complex.conj_re, starRingEnd_self_apply] at hstar
    have hmul_assoc :
        ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x * starRingEnd ℂ (u_t t x) =
          ((‖u t x‖ ^ 2 : ℝ) : ℂ) * (u t x * starRingEnd ℂ (u_t t x)) := by ring
    rw [hmul_assoc, Complex.re_ofReal_mul]; congr 1
    simpa only [mul_comm] using hstar
  have hg1 : Integrable (fun x ↦ Complex.I * (u_t t x * starRingEnd ℂ (u t x)))
      (μ.restrict Ω) :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_u_ut).const_mul Complex.I
      |>.congr (ae_of_all _ fun x ↦ by
        simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
          starRingEnd_self_apply, mul_comm])
  have hg2 : Integrable (fun x ↦ (p t : ℂ) * (lap_u t x * starRingEnd ℂ (u t x)))
      (μ.restrict Ω) := hint_lap_u.const_mul (p t : ℂ)
  have hg3 : Integrable (fun x ↦ (q t : ℂ) * ((‖u t x‖ ^ 4 : ℝ) : ℂ))
      (μ.restrict Ω) := hint_u4.ofReal.const_mul (q t : ℂ)
  have hg4 : Integrable (fun x ↦ Complex.I * (r t : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ))
      (μ.restrict Ω) := hint_u2.ofReal.const_mul (Complex.I * (r t : ℂ))
  have hpde_u_int :
      (∫ x in Ω, (Complex.I * (u_t t x * starRingEnd ℂ (u t x)) +
        (p t : ℂ) * (lap_u t x * starRingEnd ℂ (u t x)) +
        (q t : ℂ) * ((‖u t x‖ ^ 4 : ℝ) : ℂ) +
        Complex.I * (r t : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ)) ∂μ) = 0 := by
    rw [setIntegral_congr_fun hΩ (fun x hx ↦ ncnls_mul_conj_u (hpde x hx)), integral_zero]
  rw [integral_add_four hg1 hg2 hg3 hg4, integral_const_mul Complex.I,
    integral_const_mul (p t : ℂ), integral_const_mul (q t : ℂ),
    integral_const_mul (Complex.I * (r t : ℂ)), hGreen_u] at hpde_u_int
  simp only [integral_complex_ofReal] at hpde_u_int
  have hconj_int :
      starRingEnd ℂ (∫ x in Ω, u_t t x * starRingEnd ℂ (u t x) ∂μ) =
        ∫ x in Ω, u t x * starRingEnd ℂ (u_t t x) ∂μ := by
    rw [← integral_conj]; refine setIntegral_congr_fun hΩ fun x _ ↦ ?_; simp [mul_comm]
  have hpde_conj := congr_arg (starRingEnd ℂ) hpde_u_int
  simp only [map_add, map_mul, map_neg, map_zero, Complex.conj_I, Complex.conj_ofReal,
    hconj_int] at hpde_conj
  have hthird :
      0 - r t * (∫ x in Ω, u t x * starRingEnd ℂ (u_t t x) ∂μ).im =
        r t * (-p t * continuousKineticEnergy μ Ω u t +
          q t * continuousPotentialEnergy μ Ω u t) := by
    have hre_eq :
        0 - r t * (∫ x in Ω, u t x * starRingEnd ℂ (u_t t x) ∂μ).im =
          (Complex.I * (r t : ℂ) * ∫ x in Ω, u t x * starRingEnd ℂ (u_t t x) ∂μ).re := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, zero_add]
    have halg :
        Complex.I * (r t : ℂ) * ∫ x in Ω, u t x * starRingEnd ℂ (u_t t x) ∂μ =
          (r t : ℂ) * (-(p t : ℂ) * ((∫ x in Ω, ‖gradC (u t) x‖ ^ 2 ∂μ : ℝ) : ℂ) +
            (q t : ℂ) * ((∫ x in Ω, ‖u t x‖ ^ 4 ∂μ : ℝ) : ℂ) +
            -Complex.I * (r t : ℂ) * ((∫ x in Ω, ‖u t x‖ ^ 2 ∂μ : ℝ) : ℂ)) := by
      linear_combination -(r t : ℂ) * hpde_conj
    rw [hre_eq, halg, Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, zero_mul, sub_zero,
      continuousKineticEnergy_apply, continuousPotentialEnergy_apply]
    ring
  have hval :
      (1 / 2 : ℝ) * p t * dEκ - (1 / 4 : ℝ) * q t * dEp =
        -r t * (p t * continuousKineticEnergy μ Ω u t -
          q t * continuousPotentialEnergy μ Ω u t) := by
    rw [hEκ_val, hEp_val]; rw [hre_grad, hre_pot_comm, hthird] at hre_ut
    have hk : (1 / 2 : ℝ) * p t *
        (2 * ∫ x in Ω, (⟪gradC (u_t t) x, gradC (u t) x⟫_ℂ).re ∂μ) =
        p t * ∫ x in Ω, (⟪gradC (u_t t) x, gradC (u t) x⟫_ℂ).re ∂μ := by ring
    have hp : (1 / 4 : ℝ) * q t *
        (4 * ∫ x in Ω, ‖u t x‖ ^ 2 * (u_t t x * starRingEnd ℂ (u t x)).re ∂μ) =
        q t * ∫ x in Ω, ‖u t x‖ ^ 2 * (u_t t x * starRingEnd ℂ (u t x)).re ∂μ := by ring
    have hrhs : r t * (-p t * continuousKineticEnergy μ Ω u t +
        q t * continuousPotentialEnergy μ Ω u t) =
        -r t * (p t * continuousKineticEnergy μ Ω u t -
          q t * continuousPotentialEnergy μ Ω u t) := by ring
    rw [hk, hp]; rw [mul_neg, hrhs] at hre_ut; linear_combination -hre_ut
  rwa [hval] at hcomb

/-! ### Explicit Exponential Mass Formula, Constant Coefficients, and 1D Green Identity -/

/-- Integrating factor solution of the continuous mass balance ODE `M'(s) = -2 r(s) M(s)` on
`[0, t]`: `M(t) = M(0) * exp(-2 * ∫_0^t r(s) ds)`. -/
theorem continuous_mass_exponential_solution {r M : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hr : Continuous r) (hM : ∀ s ∈ Set.Icc 0 t, HasDerivAt M (-2 * r s * M s) s) :
    M t = M 0 * Real.exp (-2 * ∫ s in (0 : ℝ)..t, r s) := by
  let g : ℝ → ℝ := fun s ↦ M s * Real.exp (2 * ∫ τ in (0 : ℝ)..s, r τ)
  have hg_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt g 0 s := by
    intro s hs
    have hint_s : HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, r u) (r s) s :=
      intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable 0 s)
        hr.aestronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt
    have hprod := (hM s hs).mul (hint_s.const_mul 2).exp
    convert hprod using 1; ring
  have hg_const : ‖g t - g 0‖ ≤ 0 * ‖t - 0‖ :=
    (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt) (fun _ _ ↦ by simp)
      (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hg_const
  have hg0 : g 0 = M 0 := by simp [g]
  rw [hg0] at hg_const
  calc
    M t = g t * Real.exp (-2 * ∫ s in (0 : ℝ)..t, r s) := by
      simp only [g, mul_assoc, ← Real.exp_add]
      have hzero : (2 * ∫ τ in (0 : ℝ)..t, r τ) + -2 * ∫ s in (0 : ℝ)..t, r s = 0 := by ring
      rw [hzero, Real.exp_zero, mul_one]
    _ = M 0 * Real.exp (-2 * ∫ s in (0 : ℝ)..t, r s) := by rw [hg_const]

/-- Specialization of the continuous mass formula to a time-independent damping/growth rate
`r(t) ≡ r₀`: `M(t) = M(0) * exp(-2 * r₀ * t)`. -/
theorem continuous_mass_const_coeff {r₀ : ℝ} {M : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hM : ∀ s ∈ Set.Icc 0 t, HasDerivAt M (-2 * r₀ * M s) s) :
    M t = M 0 * Real.exp (-2 * r₀ * t) := by
  have hexp := continuous_mass_exponential_solution (r := fun _ ↦ r₀) ht continuous_const hM
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hexp
  convert hexp using 2; ring

/-- Specialization of the continuous energy balance law to time-independent coefficients
`p(t) ≡ p₀`, `q(t) ≡ q₀`, `r(t) ≡ r₀`. -/
theorem continuous_energy_const_coeff {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {p₀ q₀ r₀ : ℝ} {u u_t lap_u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ} {t : ℝ} {dEκ dEp : ℝ}
    (hdEκ : HasDerivAt (continuousKineticEnergy μ Ω u) dEκ t)
    (hdEp : HasDerivAt (continuousPotentialEnergy μ Ω u) dEp t)
    (hEκ_val : dEκ = 2 * ∫ x in Ω, (⟪gradC (u_t t) x, gradC (u t) x⟫_ℂ).re ∂μ)
    (hEp_val : dEp = 4 * ∫ x in Ω, ‖u t x‖ ^ 2 * (u_t t x * starRingEnd ℂ (u t x)).re ∂μ)
    (hpde : ∀ x ∈ Ω, IsNCNLSPDEAt (fun _ ↦ p₀) (fun _ ↦ q₀) (fun _ ↦ r₀) u u_t lap_u x t)
    (hint_ut2 : Integrable (fun x ↦ ‖u_t t x‖ ^ 2) (μ.restrict Ω))
    (hint_lap_ut : Integrable (fun x ↦ lap_u t x * starRingEnd ℂ (u_t t x)) (μ.restrict Ω))
    (hint_grad_ut_u : Integrable
      (fun x ↦ ⟪gradC (u_t t) x, gradC (u t) x⟫_ℂ) (μ.restrict Ω))
    (hint_u2_u_ut : Integrable
      (fun x ↦ ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x * starRingEnd ℂ (u_t t x)) (μ.restrict Ω))
    (hint_u_ut : Integrable (fun x ↦ u t x * starRingEnd ℂ (u_t t x)) (μ.restrict Ω))
    (hint_lap_u : Integrable (fun x ↦ lap_u t x * starRingEnd ℂ (u t x)) (μ.restrict Ω))
    (hint_u4 : Integrable (fun x ↦ ‖u t x‖ ^ 4) (μ.restrict Ω))
    (hint_u2 : Integrable (fun x ↦ ‖u t x‖ ^ 2) (μ.restrict Ω))
    (hGreen_ut : ∫ x in Ω, lap_u t x * starRingEnd ℂ (u_t t x) ∂μ =
      -∫ x in Ω, ⟪gradC (u_t t) x, gradC (u t) x⟫_ℂ ∂μ)
    (hGreen_u : ∫ x in Ω, lap_u t x * starRingEnd ℂ (u t x) ∂μ =
      -∫ x in Ω, ((‖gradC (u t) x‖ ^ 2 : ℝ) : ℂ) ∂μ) :
    HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * p₀ * continuousKineticEnergy μ Ω u s -
        (1 / 4 : ℝ) * q₀ * continuousPotentialEnergy μ Ω u s)
      (-r₀ * (p₀ * continuousKineticEnergy μ Ω u t -
        q₀ * continuousPotentialEnergy μ Ω u t)) t :=
  continuous_energy_balance hΩ hdEκ hdEp hEκ_val hEp_val hpde hint_ut2 hint_lap_ut
    hint_grad_ut_u hint_u2_u_ut hint_u_ut hint_lap_u hint_u4 hint_u2
    hGreen_ut hGreen_u

/-- Conservative limit (`r₀ = 0`, time-independent `p₀, q₀`): both the continuous mass and the
continuous NLS Hamiltonian energy are conserved in time. -/
theorem continuous_mass_energy_conservative {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {p₀ q₀ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hM : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt (continuousMass μ Ω u) (-2 * (0 : ℝ) * continuousMass μ Ω u s) s)
    (hE : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt
        (fun τ ↦ (1 / 2 : ℝ) * p₀ * continuousKineticEnergy μ Ω u τ -
          (1 / 4 : ℝ) * q₀ * continuousPotentialEnergy μ Ω u τ)
        ((0 : ℝ) * (p₀ * continuousKineticEnergy μ Ω u s -
          q₀ * continuousPotentialEnergy μ Ω u s)) s) :
    continuousMass μ Ω u t = continuousMass μ Ω u 0 ∧
      (1 / 2 : ℝ) * p₀ * continuousKineticEnergy μ Ω u t -
        (1 / 4 : ℝ) * q₀ * continuousPotentialEnergy μ Ω u t =
      (1 / 2 : ℝ) * p₀ * continuousKineticEnergy μ Ω u 0 -
        (1 / 4 : ℝ) * q₀ * continuousPotentialEnergy μ Ω u 0 := by
  refine ⟨?_, ?_⟩
  · have hm := continuous_mass_const_coeff (r₀ := 0) ht hM
    norm_num at hm; exact hm
  · let E : ℝ → ℝ := fun τ ↦
      (1 / 2 : ℝ) * p₀ * continuousKineticEnergy μ Ω u τ -
        (1 / 4 : ℝ) * q₀ * continuousPotentialEnergy μ Ω u τ
    have hE0 : ∀ s ∈ Set.Icc 0 t, HasDerivAt E 0 s := fun s hs ↦ by
      simpa only [zero_mul] using hE s hs
    have hconst : ‖E t - E 0‖ ≤ 0 * ‖t - 0‖ :=
      (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hE0 s hs).hasDerivWithinAt) (fun _ _ ↦ by simp)
        (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst; exact hconst

/-- One-dimensional Green's first identity on `(a, b)` when the boundary flux
`v'(b) * conj(w(b)) - v'(a) * conj(w(a))` vanishes (covering both homogeneous Dirichlet and
periodic boundary conditions). -/
theorem green_first_identity_Ioo_of_boundary_zero {a b : ℝ} (hab : a ≤ b)
    {v' v'' w w' : ℝ → ℂ}
    (hv' : ∀ x ∈ [[a, b]], HasDerivAt v' (v'' x) x)
    (hw : ∀ x ∈ [[a, b]], HasDerivAt w (w' x) x)
    (hv'' : IntervalIntegrable v'' volume a b)
    (hw' : IntervalIntegrable w' volume a b)
    (hbc : v' b * starRingEnd ℂ (w b) = v' a * starRingEnd ℂ (w a)) :
    ∫ x in Set.Ioo a b, v'' x * starRingEnd ℂ (w x) =
      -∫ x in Set.Ioo a b, v' x * starRingEnd ℂ (w' x) := by
  have hw_conj : ∀ x ∈ [[a, b]],
      HasDerivAt (fun y ↦ starRingEnd ℂ (w y)) (starRingEnd ℂ (w' x)) x := fun x hx ↦
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hw x hx)
  have hw_conj_int : IntervalIntegrable (fun x ↦ starRingEnd ℂ (w' x)) volume a b :=
    ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hw'.1,
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hw'.2⟩
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hv' hw_conj hv'' hw_conj_int
  rw [hbc, sub_self, zero_sub] at hibp
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact neg_eq_iff_eq_neg.mp hibp.symm

end Papers.arxiv_2401_16835
