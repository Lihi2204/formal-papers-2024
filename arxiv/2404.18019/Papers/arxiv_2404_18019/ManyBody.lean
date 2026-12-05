module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyasu Koizumi, "Constrained Hamiltonian
   dynamics for electrons in magnetic field and additional forces besides the Lorentz force
   acting on electrons", arXiv:2404.18019 (v1), https://arxiv.org/abs/2404.18019, DOI:
   https://doi.org/10.1088/1751-8121/ad8199. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Many-Body Wave Functions, Probability Current, and Berry Connection

Formalization of Appendix A and Equation (`\ref{Berry}`) of Hiroyasu Koizumi, *Constrained
Hamiltonian dynamics for electrons in magnetic field and additional forces besides the Lorentz
force acting on electrons* (`arXiv:2404.18019v1`).

## Main declarations

* `insertFirstParticle`, `restConfigMeasure`, `phaseTwistFactor`, `twistedWaveFun`:
  $N$-electron position-spin configuration splitting, product Lebesgue-counting measure on the
  remaining $N - 1$ coordinates, and phase-twisted wave functions.
* `manyBodyNumberDensity`, `manyBodyNumberDensity_twisted_eq`:
  one-particle number density $\rho(\mathbf{r})$ and its invariance under the phase twist
  $\exp(-\frac{i}{2}\sum_{j=1}^N \chi(\mathbf{r}_j))$.
* `complexSpatialGrad`, `probCurrentDensityVec`, `singleParticleProbCurrentDensity`,
  `singleParticleProbCurrentDensity_twisted_eq`, `manyBodyVelocityField`,
  `manyBodyVelocityField_twisted_eq`:
  single-particle probability current density $\mathbf{j}(\mathbf{r})$ and velocity field
  $\mathbf{v}(\mathbf{r}) = -\frac{\hbar}{2m_e}\nabla\chi(\mathbf{r})$.
* `manyBodyBerryConnection`, `manyBodyBerryConnection_twisted_eq`,
  `exists_two_electron_berry_normalization_counterexample`, `repaired_berry_velocity_relation`:
  the many-body Berry connection $\mathbf{A}^{\mathrm{MB}}_\Psi(\mathbf{r})$, its exact
  evaluation $-\frac{1}{2N}\nabla\chi(\mathbf{r})$, an explicit $N = 2$ Gaussian witness
  demonstrating the factor-of-$N$ normalization discrepancy, and the repaired velocity relation.

## Source correspondence

* Section 2.1 (`\label{Berry}`, lines 203–214): `manyBodyBerryConnection`,
  `manyBodyBerryConnection_twisted_eq`.
* Section 2.2 (`\label{gamma1}`, lines 330–364):
  `phaseTwistFactor`, `twistedWaveFun`, `repaired_berry_velocity_relation`.
* Appendix A (lines 1095–1148): `manyBodyNumberDensity`, `manyBodyNumberDensity_twisted_eq`,
  `singleParticleProbCurrentDensity`, `singleParticleProbCurrentDensity_twisted_eq`,
  `manyBodyVelocityField`, `manyBodyVelocityField_twisted_eq`.

## Formalization Notes

* Equation (`\ref{Berry}`) omits the particle-number factor $N$ in its numerator relative to the
  number density $\rho(\mathbf{r})$ in Appendix A, giving
  $\mathbf{A}^{\mathrm{MB}}_\Psi = -\frac{1}{2N}\nabla\chi$ rather than $-\frac{1}{2}\nabla\chi$
  for $N \ge 2$. Both `exists_two_electron_berry_normalization_counterexample` and
  `repaired_berry_velocity_relation` are formalized under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_18019.ManyBody

open Complex EuclideanSpace IncompressibleNavierStokes InnerProductSpace MeasureTheory
open scoped Gradient RealInnerProductSpace

/-! ### 1. Configuration space, particle splitting, and phase-twisted wave functions -/

section Configurations

/-- Insert a distinguished particle `(r, σ₁)` at index `0` before the remaining `N - 1`
particle coordinates and spins `y : Fin (N - 1) → Vec3 × Spin` when `1 ≤ N`. -/
@[expose] def insertFirstParticle {N : ℕ} {Spin : Type*} (hN : 1 ≤ N) (r : Vec3) (σ₁ : Spin)
    (y : Fin (N - 1) → Vec3 × Spin) : Fin N → Vec3 × Spin :=
  fun i ↦ Fin.cons (α := fun _ ↦ Vec3 × Spin) (r, σ₁) y
    (Fin.cast (Nat.sub_add_cancel hN).symm i)

theorem insertFirstParticle_def {N : ℕ} {Spin : Type*} (hN : 1 ≤ N) (r : Vec3) (σ₁ : Spin)
    (y : Fin (N - 1) → Vec3 × Spin) :
    insertFirstParticle hN r σ₁ y =
      fun i ↦ Fin.cons (α := fun _ ↦ Vec3 × Spin) (r, σ₁) y
        (Fin.cast (Nat.sub_add_cancel hN).symm i) := rfl

@[simp] theorem insertFirstParticle_apply {N : ℕ} {Spin : Type*} (hN : 1 ≤ N) (r : Vec3)
    (σ₁ : Spin) (y : Fin (N - 1) → Vec3 × Spin) (i : Fin N) :
    insertFirstParticle hN r σ₁ y i =
      Fin.cons (α := fun _ ↦ Vec3 × Spin) (r, σ₁) y
        (Fin.cast (Nat.sub_add_cancel hN).symm i) := rfl

theorem insertFirstParticle_zero {N : ℕ} {Spin : Type*} (hN : 1 ≤ N) (r : Vec3)
    (σ₁ : Spin) (y : Fin (N - 1) → Vec3 × Spin) :
    insertFirstParticle hN r σ₁ y ⟨0, hN⟩ = (r, σ₁) :=
  Fin.cons_zero _ _

theorem insertFirstParticle_succ {n : ℕ} {Spin : Type*} (r : Vec3) (σ₁ : Spin)
    (y : Fin n → Vec3 × Spin) (k : Fin n) :
    insertFirstParticle (Nat.succ_pos n) r σ₁ y k.succ = y k :=
  Fin.cons_succ _ _ _

/-- Product of Lebesgue measure on spatial coordinates and counting measure on spins for the
remaining `N - 1` electrons in an `N`-electron configuration. -/
@[expose] def restConfigMeasure (N : ℕ) (Spin : Type*) [MeasurableSpace Spin] :
    Measure (Fin (N - 1) → Vec3 × Spin) :=
  Measure.pi fun _ : Fin (N - 1) ↦ (volume : Measure Vec3).prod Measure.count

theorem restConfigMeasure_def (N : ℕ) (Spin : Type*) [MeasurableSpace Spin] :
    restConfigMeasure N Spin =
      Measure.pi fun _ : Fin (N - 1) ↦ (volume : Measure Vec3).prod Measure.count := rfl

/-- Symmetric phase-twist factor $\exp\left(-\frac{i}{2}\sum_{k=1}^N \chi(\mathbf{r}_k)\right)$
on an $N$-electron position-spin configuration. -/
@[expose] def phaseTwistFactor (N : ℕ) {Spin : Type*} (χ : Vec3 → ℝ)
    (x : Fin N → Vec3 × Spin) : ℂ :=
  Complex.exp (-(Complex.I / 2) * ∑ k : Fin N, (χ (x k).1 : ℂ))

theorem phaseTwistFactor_def (N : ℕ) {Spin : Type*} (χ : Vec3 → ℝ) :
    phaseTwistFactor N (Spin := Spin) χ =
      fun x ↦ Complex.exp (-(Complex.I / 2) * ∑ k : Fin N, (χ (x k).1 : ℂ)) := rfl

@[simp] theorem phaseTwistFactor_apply (N : ℕ) {Spin : Type*} (χ : Vec3 → ℝ)
    (x : Fin N → Vec3 × Spin) :
    phaseTwistFactor N χ x =
      Complex.exp (-(Complex.I / 2) * ∑ k : Fin N, (χ (x k).1 : ℂ)) := rfl

/-- Phase-twisted $N$-electron wave function
$\Psi(\mathbf{x}_1,\dots,\mathbf{x}_N) = \Psi_0(\mathbf{x}_1,\dots,\mathbf{x}_N)
\exp\left(-\frac{i}{2}\sum_{k=1}^N \chi(\mathbf{r}_k)\right)$. -/
@[expose] def twistedWaveFun (N : ℕ) {Spin : Type*} (Ψ₀ : (Fin N → Vec3 × Spin) → ℂ)
    (χ : Vec3 → ℝ) (x : Fin N → Vec3 × Spin) : ℂ :=
  Ψ₀ x * phaseTwistFactor N χ x

theorem twistedWaveFun_def (N : ℕ) {Spin : Type*} (Ψ₀ : (Fin N → Vec3 × Spin) → ℂ)
    (χ : Vec3 → ℝ) :
    twistedWaveFun N Ψ₀ χ = fun x ↦ Ψ₀ x * phaseTwistFactor N χ x := rfl

@[simp] theorem twistedWaveFun_apply (N : ℕ) {Spin : Type*} (Ψ₀ : (Fin N → Vec3 × Spin) → ℂ)
    (χ : Vec3 → ℝ) (x : Fin N → Vec3 × Spin) :
    twistedWaveFun N Ψ₀ χ x = Ψ₀ x * phaseTwistFactor N χ x := rfl

theorem norm_phaseTwistFactor (N : ℕ) {Spin : Type*} (χ : Vec3 → ℝ)
    (x : Fin N → Vec3 × Spin) :
    ‖phaseTwistFactor N χ x‖ = 1 := by
  have hsum : (∑ k : Fin N, (χ (x k).1 : ℂ)) = ((∑ k : Fin N, χ (x k).1 : ℝ) : ℂ) := by
    simp
  rw [phaseTwistFactor_apply, hsum, Complex.norm_exp]
  simp

theorem norm_twistedWaveFun (N : ℕ) {Spin : Type*} (Ψ₀ : (Fin N → Vec3 × Spin) → ℂ)
    (χ : Vec3 → ℝ) (x : Fin N → Vec3 × Spin) :
    ‖twistedWaveFun N Ψ₀ χ x‖ = ‖Ψ₀ x‖ := by
  rw [twistedWaveFun_apply, norm_mul, norm_phaseTwistFactor, mul_one]

private lemma sum_insertFirstParticle {N : ℕ} {Spin : Type*} {M : Type*} [AddCommMonoid M]
    (hN : 1 ≤ N) (f : Vec3 × Spin → M) (r : Vec3) (σ₁ : Spin)
    (y : Fin (N - 1) → Vec3 × Spin) :
    (∑ i : Fin N, f (insertFirstParticle hN r σ₁ y i)) =
      f (r, σ₁) + ∑ k : Fin (N - 1), f (y k) := by
  let e : Fin (N - 1 + 1) ≃ Fin N := finCongr (Nat.sub_add_cancel hN)
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
  rfl

private lemma phaseTwistFactor_insertFirstParticle {N : ℕ} {Spin : Type*} (hN : 1 ≤ N)
    (χ : Vec3 → ℝ) (r : Vec3) (σ₁ : Spin) (y : Fin (N - 1) → Vec3 × Spin) :
    phaseTwistFactor N χ (insertFirstParticle hN r σ₁ y) =
      Complex.exp (-(Complex.I / 2) *
        ((χ r : ℂ) + ((∑ k : Fin (N - 1), χ (y k).1 : ℝ) : ℂ))) := by
  rw [phaseTwistFactor_apply]
  have hsum := sum_insertFirstParticle hN (fun p : Vec3 × Spin ↦ (χ p.1 : ℂ)) r σ₁ y
  rw [hsum]
  simp

end Configurations

/-! ### 2. Many-body number density and twist invariance -/

section NumberDensity

/-- One-particle spatial number density
$\rho(\mathbf{r}) = N \sum_{\sigma_1} \int d\mathbf{x}_2 \cdots d\mathbf{x}_N\,
|\Psi(\mathbf{r}, \sigma_1, \mathbf{x}_2, \dots, \mathbf{x}_N)|^2$ (Appendix A, Eq. 39). -/
@[expose] def manyBodyNumberDensity (N : ℕ) {Spin : Type*} [Fintype Spin] [MeasurableSpace Spin]
    (Ψ : (Fin N → Vec3 × Spin) → ℂ) (r : Vec3) : ℝ :=
  if hN : 1 ≤ N then
    (N : ℝ) * ∑ σ₁ : Spin,
      ∫ y : Fin (N - 1) → Vec3 × Spin,
        ‖Ψ (insertFirstParticle hN r σ₁ y)‖ ^ 2 ∂restConfigMeasure N Spin
  else 0

theorem manyBodyNumberDensity_def (N : ℕ) {Spin : Type*} [Fintype Spin] [MeasurableSpace Spin] :
    manyBodyNumberDensity N (Spin := Spin) = fun Ψ r ↦
      if hN : 1 ≤ N then
        (N : ℝ) * ∑ σ₁ : Spin,
          ∫ y : Fin (N - 1) → Vec3 × Spin,
            ‖Ψ (insertFirstParticle hN r σ₁ y)‖ ^ 2 ∂restConfigMeasure N Spin
      else 0 := rfl

@[simp] theorem manyBodyNumberDensity_apply_of_one_le {N : ℕ} (hN : 1 ≤ N) {Spin : Type*}
    [Fintype Spin] [MeasurableSpace Spin] (Ψ : (Fin N → Vec3 × Spin) → ℂ) (r : Vec3) :
    manyBodyNumberDensity N Ψ r =
      (N : ℝ) * ∑ σ₁ : Spin,
        ∫ y : Fin (N - 1) → Vec3 × Spin,
          ‖Ψ (insertFirstParticle hN r σ₁ y)‖ ^ 2 ∂restConfigMeasure N Spin := by
  unfold manyBodyNumberDensity
  split_ifs
  rfl

@[simp] theorem manyBodyNumberDensity_zero {Spin : Type*} [Fintype Spin] [MeasurableSpace Spin]
    (Ψ : (Fin 0 → Vec3 × Spin) → ℂ) (r : Vec3) :
    manyBodyNumberDensity 0 Ψ r = 0 := by
  simp [manyBodyNumberDensity]

theorem manyBodyNumberDensity_nonneg (N : ℕ) {Spin : Type*} [Fintype Spin] [MeasurableSpace Spin]
    (Ψ : (Fin N → Vec3 × Spin) → ℂ) (r : Vec3) :
    0 ≤ manyBodyNumberDensity N Ψ r := by
  by_cases hN : 1 ≤ N
  · rw [manyBodyNumberDensity_apply_of_one_le hN]
    refine mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg fun σ₁ _ ↦ ?_)
    exact integral_nonneg fun y ↦ sq_nonneg _
  · simp [manyBodyNumberDensity, hN]

/-- The spatial number density $\rho(\mathbf{r})$ is invariant under the symmetric phase twist
$\Psi = \Psi_0 \exp(-\frac{i}{2}\sum_{k=1}^N \chi(\mathbf{r}_k))$ (Appendix A, Eq. 39). -/
theorem manyBodyNumberDensity_twisted_eq (N : ℕ) {Spin : Type*} [Fintype Spin]
    [MeasurableSpace Spin] (Ψ₀ : (Fin N → Vec3 × Spin) → ℂ) (χ : Vec3 → ℝ) (r : Vec3) :
    manyBodyNumberDensity N (twistedWaveFun N Ψ₀ χ) r = manyBodyNumberDensity N Ψ₀ r := by
  by_cases hN : 1 ≤ N
  · rw [manyBodyNumberDensity_apply_of_one_le hN, manyBodyNumberDensity_apply_of_one_le hN]
    simp only [norm_twistedWaveFun]
  · simp [manyBodyNumberDensity, hN]

end NumberDensity

/-! ### 3. Probability current density and velocity field -/

section ProbabilityCurrent

/-- Componentwise spatial gradient $(\partial_1 \psi(\mathbf{r}), \partial_2 \psi(\mathbf{r}),
\partial_3 \psi(\mathbf{r})) \in \mathbb{C}^3$ of a complex scalar field $\psi : \mathbb{R}^3 \to
\mathbb{C}$. -/
@[expose] def complexSpatialGrad (ψ : Vec3 → ℂ) (r : Vec3) : Fin 3 → ℂ :=
  fun i ↦ fderiv ℝ ψ r (EuclideanSpace.single i 1)

theorem complexSpatialGrad_def (ψ : Vec3 → ℂ) :
    complexSpatialGrad ψ = fun r i ↦ fderiv ℝ ψ r (EuclideanSpace.single i 1) := rfl

@[simp] theorem complexSpatialGrad_apply (ψ : Vec3 → ℂ) (r : Vec3) (i : Fin 3) :
    complexSpatialGrad ψ r i = fderiv ℝ ψ r (EuclideanSpace.single i 1) := rfl

/-- Single-particle local probability-current integrand
$\mathrm{Re}\!\left(\psi^*(\mathbf{r}) (-i\hbar \nabla\psi(\mathbf{r}))\right)
\in \mathbb{R}^3$. -/
@[expose] def probCurrentDensityVec (hbar : ℝ) (ψ : Vec3 → ℂ) (r : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    ((starRingEnd ℂ (ψ r)) * (-Complex.I * (hbar : ℂ)) * complexSpatialGrad ψ r i).re

theorem probCurrentDensityVec_def (hbar : ℝ) (ψ : Vec3 → ℂ) :
    probCurrentDensityVec hbar ψ = fun r ↦ WithLp.toLp 2 fun i : Fin 3 ↦
      ((starRingEnd ℂ (ψ r)) * (-Complex.I * (hbar : ℂ)) * complexSpatialGrad ψ r i).re := rfl

@[simp] theorem probCurrentDensityVec_apply (hbar : ℝ) (ψ : Vec3 → ℂ) (r : Vec3) (i : Fin 3) :
    probCurrentDensityVec hbar ψ r i =
      ((starRingEnd ℂ (ψ r)) * (-Complex.I * (hbar : ℂ)) * complexSpatialGrad ψ r i).re := rfl

/-- Any real-valued wave slice has identically vanishing local probability current. -/
theorem probCurrentDensityVec_eq_zero_of_im_eq_zero {hbar : ℝ} {ψ : Vec3 → ℂ} {r : Vec3}
    (hDiff : DifferentiableAt ℝ ψ r) (hReal : ∀ z, (ψ z).im = 0) :
    probCurrentDensityVec hbar ψ r = 0 := by
  have hψ : ψ = fun z ↦ ((ψ z).re : ℂ) := by
    ext z
    exact Complex.ext rfl (hReal z)
  have hreDiff : DifferentiableAt ℝ (fun z ↦ (ψ z).re) r :=
    Complex.reCLM.differentiableAt.comp r hDiff
  ext i
  rw [probCurrentDensityVec_apply, PiLp.zero_apply]
  have hfderiv : fderiv ℝ ψ r = Complex.ofRealCLM.comp (fderiv ℝ (fun z ↦ (ψ z).re) r) := by
    have hcomp : HasFDerivAt (fun z ↦ ((ψ z).re : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun z ↦ (ψ z).re) r)) r :=
      Complex.ofRealCLM.hasFDerivAt.comp r hreDiff.hasFDerivAt
    rw [hψ]
    exact hcomp.fderiv
  have hgradReal : (complexSpatialGrad ψ r i).im = 0 := by
    simp [complexSpatialGrad_apply, hfderiv]
  have hψeq : ψ r = ((ψ r).re : ℂ) := Complex.ext rfl (hReal r)
  have hgeq : complexSpatialGrad ψ r i = ((complexSpatialGrad ψ r i).re : ℂ) :=
    Complex.ext rfl hgradReal
  rw [hψeq, hgeq]
  simp [Complex.mul_re, Complex.mul_im]

private lemma fderiv_real_apply_single (χ : Vec3 → ℝ) (r : Vec3) (i : Fin 3) :
    fderiv ℝ χ r (EuclideanSpace.single i 1) = (∇ χ r) i := by
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_single_right]
  simp

private lemma complexSpatialGrad_mul_cexp_twist {ψ₀ : Vec3 → ℂ} {χ : Vec3 → ℝ} {r : Vec3}
    (c₀ : ℝ) (hψ₀ : DifferentiableAt ℝ ψ₀ r) (hχ : DifferentiableAt ℝ χ r) (i : Fin 3) :
    complexSpatialGrad
        (fun z ↦ ψ₀ z * Complex.exp (-(Complex.I / 2) * ((χ z : ℂ) + (c₀ : ℂ)))) r i =
      Complex.exp (-(Complex.I / 2) * ((χ r : ℂ) + (c₀ : ℂ))) *
        (complexSpatialGrad ψ₀ r i + ψ₀ r * (-(Complex.I / 2)) * ((∇ χ r i : ℝ) : ℂ)) := by
  let Lχ : Vec3 →L[ℝ] ℂ := (-(Complex.I / 2)) • (Complex.ofRealCLM.comp (fderiv ℝ χ r))
  have hφ : HasFDerivAt (fun z ↦ -(Complex.I / 2) * ((χ z : ℂ) + (c₀ : ℂ))) Lχ r := by
    have h1 : HasFDerivAt (fun z ↦ (χ z : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ χ r)) r :=
      Complex.ofRealCLM.hasFDerivAt.comp r hχ.hasFDerivAt
    have h2 : HasFDerivAt (fun z ↦ (χ z : ℂ) + (c₀ : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ χ r)) r :=
      h1.add_const (c₀ : ℂ)
    exact h2.const_mul (-(Complex.I / 2))
  have hexp : HasFDerivAt (fun z ↦ Complex.exp (-(Complex.I / 2) * ((χ z : ℂ) + (c₀ : ℂ))))
      (Complex.exp (-(Complex.I / 2) * ((χ r : ℂ) + (c₀ : ℂ))) • Lχ) r :=
    hφ.cexp
  have hprod :
      HasFDerivAt (fun z ↦ ψ₀ z * Complex.exp (-(Complex.I / 2) * ((χ z : ℂ) + (c₀ : ℂ))))
        (ψ₀ r • (Complex.exp (-(Complex.I / 2) * ((χ r : ℂ) + (c₀ : ℂ))) • Lχ) +
          Complex.exp (-(Complex.I / 2) * ((χ r : ℂ) + (c₀ : ℂ))) • fderiv ℝ ψ₀ r) r :=
    hψ₀.hasFDerivAt.mul hexp
  rw [complexSpatialGrad_apply, hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, Lχ,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, fderiv_real_apply_single,
    complexSpatialGrad_apply]
  ring

private lemma star_mul_cexp_twist_self (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (-(Complex.I / 2) * (θ : ℂ))) *
      Complex.exp (-(Complex.I / 2) * (θ : ℂ)) = 1 := by
  have hnorm : ‖Complex.exp (-(Complex.I / 2) * (θ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm]
  norm_num

/-- Transformation of the local probability-current integrand under a spatial phase twist. -/
theorem probCurrentDensityVec_mul_cexp_twist {hbar : ℝ} {ψ₀ : Vec3 → ℂ} {χ : Vec3 → ℝ}
    {r : Vec3} (c₀ : ℝ) (hψ₀ : DifferentiableAt ℝ ψ₀ r) (hχ : DifferentiableAt ℝ χ r) :
    probCurrentDensityVec hbar
        (fun z ↦ ψ₀ z * Complex.exp (-(Complex.I / 2) * ((χ z : ℂ) + (c₀ : ℂ)))) r =
      probCurrentDensityVec hbar ψ₀ r + ‖ψ₀ r‖ ^ 2 • (-(hbar / 2) • ∇ χ r) := by
  ext i
  rw [probCurrentDensityVec_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    probCurrentDensityVec_apply, smul_eq_mul, smul_eq_mul]
  rw [complexSpatialGrad_mul_cexp_twist c₀ hψ₀ hχ i]
  set E := Complex.exp (-(Complex.I / 2) * ((χ r : ℂ) + (c₀ : ℂ)))
  have hE : starRingEnd ℂ E * E = 1 := by
    have hθ : ((χ r : ℂ) + (c₀ : ℂ)) = ((χ r + c₀ : ℝ) : ℂ) := by simp
    dsimp [E]
    rw [hθ]
    exact star_mul_cexp_twist_self (χ r + c₀)
  have halg :
      starRingEnd ℂ (ψ₀ r * E) * (-Complex.I * (hbar : ℂ)) *
          (E * (complexSpatialGrad ψ₀ r i + ψ₀ r * (-(Complex.I / 2)) * ((∇ χ r i : ℝ) : ℂ))) =
        starRingEnd ℂ (ψ₀ r) * (-Complex.I * (hbar : ℂ)) * complexSpatialGrad ψ₀ r i +
          (((‖ψ₀ r‖ ^ 2) * (-(hbar / 2) * ∇ χ r i) : ℝ) : ℂ) := by
    have hconj : starRingEnd ℂ (ψ₀ r * E) = starRingEnd ℂ (ψ₀ r) * starRingEnd ℂ E := map_mul _ _ _
    have hnormSq : starRingEnd ℂ (ψ₀ r) * ψ₀ r = ((‖ψ₀ r‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    calc
      starRingEnd ℂ (ψ₀ r * E) * (-Complex.I * (hbar : ℂ)) *
          (E * (complexSpatialGrad ψ₀ r i + ψ₀ r * (-(Complex.I / 2)) * ((∇ χ r i : ℝ) : ℂ)))
        = (starRingEnd ℂ E * E) * (starRingEnd ℂ (ψ₀ r) * (-Complex.I * (hbar : ℂ)) *
            complexSpatialGrad ψ₀ r i) +
          (starRingEnd ℂ E * E) * (starRingEnd ℂ (ψ₀ r) * ψ₀ r) *
            ((-Complex.I * (hbar : ℂ)) * (-(Complex.I / 2)) * ((∇ χ r i : ℝ) : ℂ)) := by
          rw [hconj]
          ring
      _ = starRingEnd ℂ (ψ₀ r) * (-Complex.I * (hbar : ℂ)) * complexSpatialGrad ψ₀ r i +
            (((‖ψ₀ r‖ ^ 2) * (-(hbar / 2) * ∇ χ r i) : ℝ) : ℂ) := by
          rw [hE, one_mul, hnormSq]
          have hi : (-Complex.I * (hbar : ℂ)) * (-(Complex.I / 2)) = ((-(hbar / 2) : ℝ) : ℂ) := by
            calc
              (-Complex.I * (hbar : ℂ)) * (-(Complex.I / 2))
                = (Complex.I ^ 2) * ((hbar : ℂ) / 2) := by ring
              _ = (-1) * ((hbar : ℂ) / 2) := by rw [Complex.I_sq]
              _ = ((-(hbar / 2) : ℝ) : ℂ) := by push_cast; ring
          rw [hi]
          push_cast
          ring
  rw [halg, Complex.add_re, Complex.ofReal_re]

/-- Single-particle probability current density
$\mathbf{j}(\mathbf{r}) = \frac{N}{m_e}\mathrm{Re}\!\left\{\sum_{\sigma_1}\int
d\mathbf{x}_2\cdots d\mathbf{x}_N\,\Psi^*(\mathbf{r},\sigma_1,\mathbf{x}_2,\dots,\mathbf{x}_N)
(-i\hbar\nabla_{\mathbf{r}})\Psi(\mathbf{r},\sigma_1,\mathbf{x}_2,\dots,\mathbf{x}_N)\right\}$
(Appendix A, Eq. 42). -/
@[expose] def singleParticleProbCurrentDensity (N : ℕ) {Spin : Type*} [Fintype Spin]
    [MeasurableSpace Spin] (hbar m_e : ℝ) (Ψ : (Fin N → Vec3 × Spin) → ℂ) (r : Vec3) : Vec3 :=
  if hN : 1 ≤ N then
    ((N : ℝ) / m_e) • ∑ σ₁ : Spin,
      ∫ y : Fin (N - 1) → Vec3 × Spin,
        probCurrentDensityVec hbar (fun z ↦ Ψ (insertFirstParticle hN z σ₁ y)) r
          ∂restConfigMeasure N Spin
  else 0

theorem singleParticleProbCurrentDensity_def (N : ℕ) {Spin : Type*} [Fintype Spin]
    [MeasurableSpace Spin] :
    singleParticleProbCurrentDensity N (Spin := Spin) = fun hbar m_e Ψ r ↦
      if hN : 1 ≤ N then
        ((N : ℝ) / m_e) • ∑ σ₁ : Spin,
          ∫ y : Fin (N - 1) → Vec3 × Spin,
            probCurrentDensityVec hbar (fun z ↦ Ψ (insertFirstParticle hN z σ₁ y)) r
              ∂restConfigMeasure N Spin
      else 0 := rfl

@[simp] theorem singleParticleProbCurrentDensity_apply_of_one_le {N : ℕ} (hN : 1 ≤ N)
    {Spin : Type*} [Fintype Spin] [MeasurableSpace Spin] (hbar m_e : ℝ)
    (Ψ : (Fin N → Vec3 × Spin) → ℂ) (r : Vec3) :
    singleParticleProbCurrentDensity N hbar m_e Ψ r =
      ((N : ℝ) / m_e) • ∑ σ₁ : Spin,
        ∫ y : Fin (N - 1) → Vec3 × Spin,
          probCurrentDensityVec hbar (fun z ↦ Ψ (insertFirstParticle hN z σ₁ y)) r
            ∂restConfigMeasure N Spin := by
  unfold singleParticleProbCurrentDensity
  split_ifs
  rfl

/-- Probability current density of a phase-twisted wave function $\Psi = \Psi_0 \exp(-\frac{i}{2}
\sum_{k=1}^N \chi(\mathbf{r}_k))$ when $\Psi_0$ carries zero background current
(Appendix A, Eq. 42): $\mathbf{j}(\mathbf{r}) = \rho(\mathbf{r})\left(-\frac{\hbar\nabla\chi
(\mathbf{r})}{2m_e}\right)$. -/
theorem singleParticleProbCurrentDensity_twisted_eq {N : ℕ} (hN : 1 ≤ N) {Spin : Type*}
    [Fintype Spin] [MeasurableSpace Spin] (hbar m_e : ℝ)
    (Ψ₀ : (Fin N → Vec3 × Spin) → ℂ) (χ : Vec3 → ℝ) (r : Vec3)
    (hDiffΨ₀ : ∀ σ₁ y, DifferentiableAt ℝ (fun z ↦ Ψ₀ (insertFirstParticle hN z σ₁ y)) r)
    (hZeroCurr : ∀ σ₁ y,
      probCurrentDensityVec hbar (fun z ↦ Ψ₀ (insertFirstParticle hN z σ₁ y)) r = 0)
    (hDiffχ : DifferentiableAt ℝ χ r) :
    singleParticleProbCurrentDensity N hbar m_e (twistedWaveFun N Ψ₀ χ) r =
      manyBodyNumberDensity N Ψ₀ r • (-(hbar / (2 * m_e)) • ∇ χ r) := by
  rw [singleParticleProbCurrentDensity_apply_of_one_le hN, manyBodyNumberDensity_apply_of_one_le hN]
  have hsum :
      (∑ σ₁ : Spin, ∫ y : Fin (N - 1) → Vec3 × Spin,
        probCurrentDensityVec hbar
          (fun z ↦ twistedWaveFun N Ψ₀ χ (insertFirstParticle hN z σ₁ y)) r
          ∂restConfigMeasure N Spin) =
      (∑ σ₁ : Spin, ∫ y : Fin (N - 1) → Vec3 × Spin,
        ‖Ψ₀ (insertFirstParticle hN r σ₁ y)‖ ^ 2 ∂restConfigMeasure N Spin) •
          (-(hbar / 2) • ∇ χ r) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    have hfun :
        (fun y ↦ probCurrentDensityVec hbar
          (fun z ↦ twistedWaveFun N Ψ₀ χ (insertFirstParticle hN z σ₁ y)) r) =
        fun y ↦ ‖Ψ₀ (insertFirstParticle hN r σ₁ y)‖ ^ 2 • (-(hbar / 2) • ∇ χ r) := by
      ext y
      have hslice :
          (fun z ↦ twistedWaveFun N Ψ₀ χ (insertFirstParticle hN z σ₁ y)) =
          fun z ↦ Ψ₀ (insertFirstParticle hN z σ₁ y) *
            Complex.exp (-(Complex.I / 2) *
              ((χ z : ℂ) + ((∑ k : Fin (N - 1), χ (y k).1 : ℝ) : ℂ))) := by
        ext z
        rw [twistedWaveFun_apply, phaseTwistFactor_insertFirstParticle]
      rw [hslice, probCurrentDensityVec_mul_cexp_twist _ (hDiffΨ₀ σ₁ y) hDiffχ,
        hZeroCurr σ₁ y, zero_add]
    rw [hfun, integral_smul_const]
  rw [hsum, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

/-- Special case of `singleParticleProbCurrentDensity_twisted_eq` when the reference wave
function $\Psi_0$ is real-valued. -/
theorem singleParticleProbCurrentDensity_twisted_eq_of_real {N : ℕ} (hN : 1 ≤ N) {Spin : Type*}
    [Fintype Spin] [MeasurableSpace Spin] (hbar m_e : ℝ)
    (Ψ₀ : (Fin N → Vec3 × Spin) → ℂ) (χ : Vec3 → ℝ) (r : Vec3)
    (hDiffΨ₀ : ∀ σ₁ y, DifferentiableAt ℝ (fun z ↦ Ψ₀ (insertFirstParticle hN z σ₁ y)) r)
    (hReal : ∀ x, (Ψ₀ x).im = 0)
    (hDiffχ : DifferentiableAt ℝ χ r) :
    singleParticleProbCurrentDensity N hbar m_e (twistedWaveFun N Ψ₀ χ) r =
      manyBodyNumberDensity N Ψ₀ r • (-(hbar / (2 * m_e)) • ∇ χ r) :=
  singleParticleProbCurrentDensity_twisted_eq hN hbar m_e Ψ₀ χ r hDiffΨ₀
    (fun σ₁ y ↦ probCurrentDensityVec_eq_zero_of_im_eq_zero (hDiffΨ₀ σ₁ y)
      (fun z ↦ hReal (insertFirstParticle hN z σ₁ y)))
    hDiffχ

/-- Hydrodynamic electron velocity field $\mathbf{v}(\mathbf{r}) = \frac{\mathbf{j}(\mathbf{r})}
{\rho(\mathbf{r})}$ (Appendix A, Eq. 43). -/
@[expose] def manyBodyVelocityField (N : ℕ) {Spin : Type*} [Fintype Spin] [MeasurableSpace Spin]
    (hbar m_e : ℝ) (Ψ : (Fin N → Vec3 × Spin) → ℂ) (r : Vec3) : Vec3 :=
  (manyBodyNumberDensity N Ψ r)⁻¹ • singleParticleProbCurrentDensity N hbar m_e Ψ r

theorem manyBodyVelocityField_def (N : ℕ) {Spin : Type*} [Fintype Spin] [MeasurableSpace Spin] :
    manyBodyVelocityField N (Spin := Spin) = fun hbar m_e Ψ r ↦
      (manyBodyNumberDensity N Ψ r)⁻¹ • singleParticleProbCurrentDensity N hbar m_e Ψ r := rfl

@[simp] theorem manyBodyVelocityField_apply (N : ℕ) {Spin : Type*} [Fintype Spin]
    [MeasurableSpace Spin] (hbar m_e : ℝ) (Ψ : (Fin N → Vec3 × Spin) → ℂ) (r : Vec3) :
    manyBodyVelocityField N hbar m_e Ψ r =
      (manyBodyNumberDensity N Ψ r)⁻¹ • singleParticleProbCurrentDensity N hbar m_e Ψ r := rfl

/-- Velocity field $\mathbf{v}(\mathbf{r}) = -\frac{\hbar\nabla\chi(\mathbf{r})}{2m_e}$
induced by a phase twist at any point where $\rho(\mathbf{r}) \ne 0$ (Appendix A, Eq. 43). -/
theorem manyBodyVelocityField_twisted_eq {N : ℕ} (hN : 1 ≤ N) {Spin : Type*}
    [Fintype Spin] [MeasurableSpace Spin] (hbar m_e : ℝ)
    (Ψ₀ : (Fin N → Vec3 × Spin) → ℂ) (χ : Vec3 → ℝ) (r : Vec3)
    (hρ : manyBodyNumberDensity N Ψ₀ r ≠ 0)
    (hDiffΨ₀ : ∀ σ₁ y, DifferentiableAt ℝ (fun z ↦ Ψ₀ (insertFirstParticle hN z σ₁ y)) r)
    (hZeroCurr : ∀ σ₁ y,
      probCurrentDensityVec hbar (fun z ↦ Ψ₀ (insertFirstParticle hN z σ₁ y)) r = 0)
    (hDiffχ : DifferentiableAt ℝ χ r) :
    manyBodyVelocityField N hbar m_e (twistedWaveFun N Ψ₀ χ) r =
      -(hbar / (2 * m_e)) • ∇ χ r := by
  rw [manyBodyVelocityField_apply, manyBodyNumberDensity_twisted_eq,
    singleParticleProbCurrentDensity_twisted_eq hN hbar m_e Ψ₀ χ r hDiffΨ₀ hZeroCurr hDiffχ,
    smul_smul, inv_mul_cancel₀ hρ, one_smul]

end ProbabilityCurrent

/-! ### 4. Many-body Berry connection and factor-of-N normalization erratum -/

section BerryConnection

/-- Many-body Berry connection
$\mathbf{A}^{\mathrm{MB}}_\Psi(\mathbf{r}) = \frac{\mathrm{Re}\!\left\{\sum_{\sigma_1}
\int d\mathbf{x}_2\cdots d\mathbf{x}_N\,\Psi^*(\mathbf{r},\sigma_1,\mathbf{x}_2,\dots,
\mathbf{x}_N)(-i\hbar\nabla_{\mathbf{r}})\Psi(\mathbf{r},\sigma_1,\mathbf{x}_2,\dots,
\mathbf{x}_N)\right\}}{\hbar\rho(\mathbf{r})}$ defined verbatim by Equation (`\ref{Berry}`). -/
@[expose] def manyBodyBerryConnection (N : ℕ) {Spin : Type*} [Fintype Spin]
    [MeasurableSpace Spin] (hbar : ℝ) (Ψ : (Fin N → Vec3 × Spin) → ℂ) (r : Vec3) : Vec3 :=
  if hN : 1 ≤ N then
    (hbar * manyBodyNumberDensity N Ψ r)⁻¹ • ∑ σ₁ : Spin,
      ∫ y : Fin (N - 1) → Vec3 × Spin,
        probCurrentDensityVec hbar (fun z ↦ Ψ (insertFirstParticle hN z σ₁ y)) r
          ∂restConfigMeasure N Spin
  else 0

theorem manyBodyBerryConnection_def (N : ℕ) {Spin : Type*} [Fintype Spin]
    [MeasurableSpace Spin] :
    manyBodyBerryConnection N (Spin := Spin) = fun hbar Ψ r ↦
      if hN : 1 ≤ N then
        (hbar * manyBodyNumberDensity N Ψ r)⁻¹ • ∑ σ₁ : Spin,
          ∫ y : Fin (N - 1) → Vec3 × Spin,
            probCurrentDensityVec hbar (fun z ↦ Ψ (insertFirstParticle hN z σ₁ y)) r
              ∂restConfigMeasure N Spin
      else 0 := rfl

@[simp] theorem manyBodyBerryConnection_apply_of_one_le {N : ℕ} (hN : 1 ≤ N) {Spin : Type*}
    [Fintype Spin] [MeasurableSpace Spin] (hbar : ℝ) (Ψ : (Fin N → Vec3 × Spin) → ℂ)
    (r : Vec3) :
    manyBodyBerryConnection N hbar Ψ r =
      (hbar * manyBodyNumberDensity N Ψ r)⁻¹ • ∑ σ₁ : Spin,
        ∫ y : Fin (N - 1) → Vec3 × Spin,
          probCurrentDensityVec hbar (fun z ↦ Ψ (insertFirstParticle hN z σ₁ y)) r
            ∂restConfigMeasure N Spin := by
  unfold manyBodyBerryConnection
  split_ifs
  rfl

/-- Exact relation between the single-particle probability current density $\mathbf{j}(\mathbf{r})$
and the many-body Berry connection $\mathbf{A}^{\mathrm{MB}}_\Psi(\mathbf{r})$ of Equation
(`\ref{Berry}`), exposing the extra factor of $N$ from $\rho(\mathbf{r})$. -/
theorem singleParticleProbCurrentDensity_eq_smul_manyBodyBerryConnection {N : ℕ} (hN : 1 ≤ N)
    {Spin : Type*} [Fintype Spin] [MeasurableSpace Spin] {hbar m_e : ℝ}
    (Ψ : (Fin N → Vec3 × Spin) → ℂ) (r : Vec3)
    (hhbar : hbar ≠ 0) (hρ : manyBodyNumberDensity N Ψ r ≠ 0) :
    singleParticleProbCurrentDensity N hbar m_e Ψ r =
      ((N : ℝ) * hbar / m_e * manyBodyNumberDensity N Ψ r) •
        manyBodyBerryConnection N hbar Ψ r := by
  rw [singleParticleProbCurrentDensity_apply_of_one_le hN,
    manyBodyBerryConnection_apply_of_one_le hN, smul_smul]
  congr 1
  field_simp

/-- Evaluation of Equation (`\ref{Berry}`) on a phase-twisted wave function $\Psi = \Psi_0
\exp(-\frac{i}{2}\sum_{k=1}^N \chi(\mathbf{r}_k))$: because $\rho(\mathbf{r})$ carries a
factor of $N$ while the numerator of Equation (`\ref{Berry}`) does not,
$\mathbf{A}^{\mathrm{MB}}_\Psi(\mathbf{r}) = -\frac{1}{2N}\nabla\chi(\mathbf{r})$. -/
theorem manyBodyBerryConnection_twisted_eq {N : ℕ} (hN : 1 ≤ N) {Spin : Type*}
    [Fintype Spin] [MeasurableSpace Spin] (hbar : ℝ)
    (Ψ₀ : (Fin N → Vec3 × Spin) → ℂ) (χ : Vec3 → ℝ) (r : Vec3)
    (hhbar : hbar ≠ 0) (hρ : manyBodyNumberDensity N Ψ₀ r ≠ 0)
    (hDiffΨ₀ : ∀ σ₁ y, DifferentiableAt ℝ (fun z ↦ Ψ₀ (insertFirstParticle hN z σ₁ y)) r)
    (hZeroCurr : ∀ σ₁ y,
      probCurrentDensityVec hbar (fun z ↦ Ψ₀ (insertFirstParticle hN z σ₁ y)) r = 0)
    (hDiffχ : DifferentiableAt ℝ χ r) :
    manyBodyBerryConnection N hbar (twistedWaveFun N Ψ₀ χ) r =
      -(1 / (2 * (N : ℝ))) • ∇ χ r := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcurr :=
    singleParticleProbCurrentDensity_twisted_eq hN hbar 1 Ψ₀ χ r hDiffΨ₀ hZeroCurr hDiffχ
  rw [singleParticleProbCurrentDensity_apply_of_one_le hN, div_one] at hcurr
  rw [manyBodyBerryConnection_apply_of_one_le hN, manyBodyNumberDensity_twisted_eq]
  have hint :
      (∑ σ₁ : Spin, ∫ y : Fin (N - 1) → Vec3 × Spin,
        probCurrentDensityVec hbar
          (fun z ↦ twistedWaveFun N Ψ₀ χ (insertFirstParticle hN z σ₁ y)) r
          ∂restConfigMeasure N Spin) =
      (N : ℝ)⁻¹ • (manyBodyNumberDensity N Ψ₀ r • (-(hbar / (2 * 1)) • ∇ χ r)) := by
    rw [← hcurr, smul_smul, inv_mul_cancel₀ hNpos, one_smul]
  rw [hint, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

private def gaussianTwoElectronWaveFun (x : Fin 2 → Vec3 × Unit) : ℂ :=
  ((Real.exp (-(‖(x 0).1‖ ^ 2 + ‖(x 1).1‖ ^ 2)) : ℝ) : ℂ)

private lemma norm_sq_gaussianTwoElectron_slice (y : Fin 1 → Vec3 × Unit) :
    ‖gaussianTwoElectronWaveFun (insertFirstParticle (by decide : 1 ≤ 2) 0 () y)‖ ^ 2 =
      Real.exp (-2 * ‖(y 0).1‖ ^ 2) := by
  have h0 : (insertFirstParticle (by decide : 1 ≤ 2) 0 () y 0).1 = 0 :=
    congr_arg Prod.fst (insertFirstParticle_zero (by decide : 1 ≤ 2) 0 () y)
  have h1 : (insertFirstParticle (by decide : 1 ≤ 2) 0 () y 1).1 = (y 0).1 :=
    congr_arg Prod.fst (insertFirstParticle_succ 0 () y 0)
  rw [gaussianTwoElectronWaveFun, h0, h1, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
  simp only [Nat.cast_ofNat, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add]
  congr 1
  ring

private lemma differentiableAt_gaussianTwoElectron_slice (σ₁ : Unit)
    (y : Fin 1 → Vec3 × Unit) (r : Vec3) :
    DifferentiableAt ℝ
      (fun z ↦ gaussianTwoElectronWaveFun (insertFirstParticle (by decide : 1 ≤ 2) z σ₁ y)) r := by
  have hfun :
      (fun z ↦ gaussianTwoElectronWaveFun (insertFirstParticle (by decide : 1 ≤ 2) z σ₁ y)) =
      fun z ↦ ((Real.exp (-((z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + ‖(y 0).1‖ ^ 2)) : ℝ) : ℂ) := by
    ext z
    have h0 : (insertFirstParticle (by decide : 1 ≤ 2) z σ₁ y 0).1 = z :=
      congr_arg Prod.fst (insertFirstParticle_zero (by decide : 1 ≤ 2) z σ₁ y)
    have h1 : (insertFirstParticle (by decide : 1 ≤ 2) z σ₁ y 1).1 = (y 0).1 :=
      congr_arg Prod.fst (insertFirstParticle_succ z σ₁ y 0)
    rw [gaussianTwoElectronWaveFun, h0, h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, add_assoc]
  rw [hfun]
  have hd0 : DifferentiableAt ℝ (fun z : Vec3 ↦ (z 0) ^ 2) r :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).differentiableAt.pow 2
  have hd1 : DifferentiableAt ℝ (fun z : Vec3 ↦ (z 1) ^ 2) r :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1).differentiableAt.pow 2
  have hd2 : DifferentiableAt ℝ (fun z : Vec3 ↦ (z 2) ^ 2) r :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2).differentiableAt.pow 2
  have hexp : DifferentiableAt ℝ
      (fun z : Vec3 ↦ Real.exp (-((z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + ‖(y 0).1‖ ^ 2))) r :=
    ((((hd0.add hd1).add hd2).add_const _).neg).exp
  exact Complex.ofRealCLM.differentiableAt.comp r hexp

private lemma integral_gaussian_vec3 :
    (∫ v : Vec3, Real.exp (-2 * ‖v‖ ^ 2)) = (Real.sqrt (Real.pi / 2)) ^ 3 := by
  have hmpVec : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  rw [← hmpVec.integral_comp']
  have hfun :
      (fun x : Fin 3 → ℝ ↦ Real.exp (-2 * ‖(MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) x‖ ^ 2)) =
      fun x : Fin 3 → ℝ ↦
        Real.exp (-2 * (x 0) ^ 2) * (Real.exp (-2 * (x 1) ^ 2) * Real.exp (-2 * (x 2) ^ 2)) := by
    ext x
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [MeasurableEquiv.coe_toLp, Real.norm_eq_abs, sq_abs]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hfun]
  have hmp0 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
      volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  rw [← hmp0.symm.integral_comp']
  have hfun0 :
      (fun p : ℝ × (Fin 2 → ℝ) ↦
        let x := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm p
        Real.exp (-2 * (x 0) ^ 2) * (Real.exp (-2 * (x 1) ^ 2) * Real.exp (-2 * (x 2) ^ 2))) =
      fun p : ℝ × (Fin 2 → ℝ) ↦
        Real.exp (-2 * p.1 ^ 2) * (Real.exp (-2 * (p.2 0) ^ 2) * Real.exp (-2 * (p.2 1) ^ 2)) := by
    ext ⟨a, w⟩
    rfl
  rw [hfun0,
    integral_prod_mul (fun a : ℝ ↦ Real.exp (-2 * a ^ 2))
      (fun w : Fin 2 → ℝ ↦ Real.exp (-2 * (w 0) ^ 2) * Real.exp (-2 * (w 1) ^ 2)),
    integral_gaussian (2 : ℝ)]
  have hmp1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0)
      volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
  rw [← hmp1.symm.integral_comp']
  have hfun1 :
      (fun p : ℝ × (Fin 1 → ℝ) ↦
        let w := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm p
        Real.exp (-2 * (w 0) ^ 2) * Real.exp (-2 * (w 1) ^ 2)) =
      fun p : ℝ × (Fin 1 → ℝ) ↦
        Real.exp (-2 * p.1 ^ 2) * Real.exp (-2 * (p.2 0) ^ 2) := by
    ext ⟨b, u⟩
    rfl
  rw [hfun1,
    integral_prod_mul (fun b : ℝ ↦ Real.exp (-2 * b ^ 2))
      (fun u : Fin 1 → ℝ ↦ Real.exp (-2 * (u 0) ^ 2)),
    integral_gaussian (2 : ℝ)]
  have hmp2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  rw [← hmp2.symm.integral_comp']
  have hfun2 :
      (fun c : ℝ ↦ Real.exp (-2 * ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm c 0) ^ 2)) =
      fun c : ℝ ↦ Real.exp (-2 * c ^ 2) := by
    ext c
    rfl
  rw [hfun2, integral_gaussian (2 : ℝ)]
  ring

private lemma integral_gaussian_restConfig :
    (∫ y : Fin 1 → Vec3 × Unit,
      ‖gaussianTwoElectronWaveFun (insertFirstParticle (by decide : 1 ≤ 2) 0 () y)‖ ^ 2
        ∂restConfigMeasure 2 Unit) =
      (Real.sqrt (Real.pi / 2)) ^ 3 := by
  simp_rw [norm_sq_gaussianTwoElectron_slice]
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (Vec3 × Unit))
      (restConfigMeasure 2 Unit) ((volume : Measure Vec3).prod Measure.count) :=
    measurePreserving_funUnique ((volume : Measure Vec3).prod Measure.count) (Fin 1)
  rw [← hmp.symm.integral_comp']
  have hfun :
      (fun p : Vec3 × Unit ↦
        Real.exp (-2 * ‖(((MeasurableEquiv.funUnique (Fin 1) (Vec3 × Unit)).symm p) 0).1‖ ^ 2)) =
      fun p : Vec3 × Unit ↦ Real.exp (-2 * ‖p.1‖ ^ 2) * (1 : ℝ) := by
    ext ⟨v, u⟩
    simp [MeasurableEquiv.funUnique]
  rw [hfun,
    integral_prod_mul (fun v : Vec3 ↦ Real.exp (-2 * ‖v‖ ^ 2)) (fun _ : Unit ↦ (1 : ℝ)),
    integral_gaussian_vec3]
  have hunit : (∫ _ : Unit, (1 : ℝ) ∂(Measure.count : Measure Unit)) = 1 := by
    simp
  rw [hunit, mul_one]

/-- Explicit $N = 2$ Gaussian counterexample demonstrating the factor-of-$N$ normalization
discrepancy between Equation (`\ref{Berry}`) + Appendix A Eq. (39) and Equations (`\ref{gamma1}`)
/ (`\ref{eq12v2}`): for two electrons in the ground-state Gaussian $\Psi_0(\mathbf{r}_1,
\mathbf{r}_2) = \exp(-(\|\mathbf{r}_1\|^2 + \|\mathbf{r}_2\|^2))$ with $\chi(\mathbf{r}) = r_x$
and $\hbar = 1$, $\rho(\mathbf{0}) = 2(\pi/2)^{3/2} > 0$, yet Equation (`\ref{Berry}`) yields
$\mathbf{A}^{\mathrm{MB}}_\Psi(\mathbf{0}) = -\frac{1}{4}\nabla\chi(\mathbf{0}) \ne
-\frac{1}{2}\nabla\chi(\mathbf{0})$. -/
theorem exists_two_electron_berry_normalization_counterexample :
    ∃ (Ψ₀ : (Fin 2 → Vec3 × Unit) → ℂ) (χ : Vec3 → ℝ),
      0 < manyBodyNumberDensity 2 Ψ₀ 0 ∧
      manyBodyBerryConnection 2 1 (twistedWaveFun 2 Ψ₀ χ) 0 = -(1 / 4 : ℝ) • ∇ χ 0 ∧
      manyBodyBerryConnection 2 1 (twistedWaveFun 2 Ψ₀ χ) 0 ≠ -(1 / 2 : ℝ) • ∇ χ 0 := by
  let χ : Vec3 → ℝ := fun r ↦ r 0
  have hρpos : 0 < manyBodyNumberDensity 2 gaussianTwoElectronWaveFun 0 := by
    rw [manyBodyNumberDensity_apply_of_one_le (by decide : 1 ≤ 2), Fintype.sum_unique,
      integral_gaussian_restConfig]
    have hpi : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hDiffχ : DifferentiableAt ℝ χ 0 :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).differentiableAt
  have hZeroCurr : ∀ (σ₁ : Unit) (y : Fin 1 → Vec3 × Unit),
      probCurrentDensityVec 1
        (fun z ↦ gaussianTwoElectronWaveFun (insertFirstParticle (by decide : 1 ≤ 2) z σ₁ y)) 0 =
      0 := by
    intro σ₁ y
    exact probCurrentDensityVec_eq_zero_of_im_eq_zero
      (differentiableAt_gaussianTwoElectron_slice σ₁ y 0) (fun _ ↦ rfl)
  have hConn :
      manyBodyBerryConnection 2 1 (twistedWaveFun 2 gaussianTwoElectronWaveFun χ) 0 =
        -(1 / 4 : ℝ) • ∇ χ 0 := by
    rw [manyBodyBerryConnection_twisted_eq (by decide : 1 ≤ 2) 1
      gaussianTwoElectronWaveFun χ 0 one_ne_zero hρpos.ne'
      (fun σ₁ y ↦ differentiableAt_gaussianTwoElectron_slice σ₁ y 0) hZeroCurr hDiffχ]
    congr 1
    norm_num
  refine ⟨gaussianTwoElectronWaveFun, χ, hρpos, hConn, ?_⟩
  rw [hConn]
  have hgrad0 : (∇ χ 0) 0 = 1 := by
    rw [← fderiv_real_apply_single]
    have hlin : χ = (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0 : Vec3 →L[ℝ] ℝ) := rfl
    rw [hlin, ContinuousLinearMap.fderiv]
    simp
  intro heq
  have h0 := congr_arg (fun v : Vec3 ↦ v 0) heq
  simp only [PiLp.smul_apply, smul_eq_mul, hgrad0] at h0
  norm_num at h0

/-- Repaired velocity relation: restoring the missing factor of $N$ on Equation (`\ref{Berry}`)
reconciles the many-body Berry connection with the electron velocity field in Equation
(`\ref{eq12v2}`):
$\frac{e}{m_e}\mathbf{A} + \frac{N\hbar}{m_e}\mathbf{A}^{\mathrm{MB}}_\Psi(\mathbf{r}) =
\frac{e}{m_e}\left(\mathbf{A} - \frac{\hbar}{2e}\nabla\chi(\mathbf{r})\right)$. -/
theorem repaired_berry_velocity_relation {N : ℕ} (hN : 1 ≤ N) {Spin : Type*}
    [Fintype Spin] [MeasurableSpace Spin] (e m_e hbar : ℝ) (A : Vec3)
    (Ψ₀ : (Fin N → Vec3 × Spin) → ℂ) (χ : Vec3 → ℝ) (r : Vec3)
    (he : e ≠ 0) (hm : m_e ≠ 0) (hhbar : hbar ≠ 0)
    (hρ : manyBodyNumberDensity N Ψ₀ r ≠ 0)
    (hDiffΨ₀ : ∀ σ₁ y, DifferentiableAt ℝ (fun z ↦ Ψ₀ (insertFirstParticle hN z σ₁ y)) r)
    (hZeroCurr : ∀ σ₁ y,
      probCurrentDensityVec hbar (fun z ↦ Ψ₀ (insertFirstParticle hN z σ₁ y)) r = 0)
    (hDiffχ : DifferentiableAt ℝ χ r) :
    (e / m_e) • A + ((N : ℝ) * hbar / m_e) •
        manyBodyBerryConnection N hbar (twistedWaveFun N Ψ₀ χ) r =
      (e / m_e) • (A - (hbar / (2 * e)) • ∇ χ r) := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [manyBodyBerryConnection_twisted_eq hN hbar Ψ₀ χ r hhbar hρ hDiffΨ₀ hZeroCurr hDiffχ,
    smul_sub, smul_smul, smul_smul]
  have hcoeff : ((N : ℝ) * hbar / m_e) * -(1 / (2 * (N : ℝ))) =
      -((e / m_e) * (hbar / (2 * e))) := by
    field_simp
  rw [hcoeff, neg_smul, sub_eq_add_neg]

end BerryConnection

end Papers.arxiv_2404_18019.ManyBody
