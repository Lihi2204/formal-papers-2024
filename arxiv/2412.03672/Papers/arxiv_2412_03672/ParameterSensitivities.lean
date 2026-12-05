module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Christine M.
   Isborn, "Nonlinear Optimal Control of Electron Dynamics within Hartree-Fock Theory",
   arXiv:2412.03672, https://arxiv.org/abs/2412.03672v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2412_03672.AdjointRecursion
public import Papers.arxiv_2412_03672.ContinuousTDHF
public import Papers.arxiv_2412_03672.DipoleControl
public import Papers.arxiv_2412_03672.DiscreteLagrangian
public import Papers.arxiv_2412_03672.DiscreteMMUT
public import Papers.arxiv_2412_03672.FrobeniusAndTensors
public import Papers.arxiv_2412_03672.PropagatorSensitivity
public import Papers.arxiv_2412_03672.RealRepresentation
public import TauCeti.Analysis.Matrix.Exponential.Derivative

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Parameter-Space Propagator Sensitivities and Lagrangian Parameter Gradient Definitions

This module formalizes the parameter-space partial derivatives of the external dipole potential and
MMUT unitary propagators (`∂V^{ext}/∂θ_m`, `∂U^k/∂θ_m`, and `∂(U^k)ᴴ/∂θ_m`), together with the
discrete-time Lagrangian parameter gradient `∇_θ L(P, Λ, θ)` and its running-cost weighted variant
(Bhat, Bassi, and Isborn, 2024, Section 3.4, Eq. 26–27, and Section 4.2).

## Main declarations

* `Papers.arxiv_2412_03672.externalPotentialParamPartial`,
  `Papers.arxiv_2412_03672.isHermitian_externalPotentialParamPartial`,
  `Papers.arxiv_2412_03672.hasDerivAt_externalPotential_param`: partial derivatives
  `∂V^{ext}(P; θ) / ∂θ_m` and directional derivative with respect to `θ`.
* `Papers.arxiv_2412_03672.propagatorParamPartial`,
  `Papers.arxiv_2412_03672.conjTransposePropagatorParamPartial`,
  `Papers.arxiv_2412_03672.conjTransposePropagatorParamPartial_eq_conjTranspose`,
  `Papers.arxiv_2412_03672.hasDerivAt_propagator_param`,
  `Papers.arxiv_2412_03672.hasDerivAt_conjTranspose_propagator_param`: parameter derivatives
  `∂U^k / ∂θ_m` and `∂(U^k)ᴴ / ∂θ_m` for `k = 0` (`-i Δt`) and `k ≥ 1` (`-2i Δt`).
* `Papers.arxiv_2412_03672.weightedLagrangian`,
  `Papers.arxiv_2412_03672.weightedRepairedAdjointSeq`,
  `Papers.arxiv_2412_03672.rescaledRepairedAdjointSeq`,
  `Papers.arxiv_2412_03672.lagrangianParamPartial`,
  `Papers.arxiv_2412_03672.lagrangianParamGrad`,
  `Papers.arxiv_2412_03672.rescaledLagrangianParamGrad`: parameter gradient of the discrete-time
  Lagrangian (Eq. 26) and its mean-rescaled variant.
-/

public section

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_03672

section ParameterSensitivities

variable {N M : ℕ}

private def conjTransposeLM (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun := Matrix.conjTranspose
  map_add' := Matrix.conjTranspose_add
  map_smul' := fun r A ↦ by simp

private def conjTransposeCLM (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toLinearMap := conjTransposeLM N
  cont :=
    have : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) ℂ) :=
      inferInstanceAs (FiniteDimensional ℝ (Fin N → Fin N → ℂ))
    LinearMap.continuous_of_finiteDimensional (conjTransposeLM N)

private def dipoleCombLM {N M : ℕ} (model : DipoleControlModel N M) :
    (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun a := ∑ j ∈ model.active, (a j : ℂ) • (model.dipole j : Matrix (Fin N) (Fin N) ℂ)
  map_add' a b := by
    simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.coe_smul, smul_smul]

private def dipoleCombCLM {N M : ℕ} (model : DipoleControlModel N M) :
    (Fin 3 → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toLinearMap := dipoleCombLM model
  cont :=
    have : FiniteDimensional ℝ (Fin 3 → ℝ) := inferInstance
    LinearMap.continuous_of_finiteDimensional (dipoleCombLM model)

private theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P Y : E) :
    HasDerivAt (fun ε : ℝ ↦ P + ε • Y) Y 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add P

private theorem hasDerivAt_comp_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {P Y : E}
    (hf : DifferentiableAt ℝ f P) :
    HasDerivAt (fun ε : ℝ ↦ f (P + ε • Y)) (fderiv ℝ f P Y) 0 :=
  (by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f P) (P + (0 : ℝ) • Y)).comp_hasDerivAt
    0 (hasDerivAt_line P Y)

/-- Parameter partial derivative `∂V^{ext}(P; θ) / ∂θ_m` of the dipole feedback potential
with respect to the `m`-th parameter coordinate. -/
@[expose]
def externalPotentialParamPartial (model : DipoleControlModel N M)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (m : Fin M) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ j ∈ model.active,
    ((fderiv ℝ (fun φ ↦ model.control (unvecEuclidean P) φ) θ
      (EuclideanSpace.single m 1) j : ℝ) : ℂ) •
      (model.dipole j : Matrix (Fin N) (Fin N) ℂ)

/-- Unfolding lemma for `externalPotentialParamPartial`. -/
theorem externalPotentialParamPartial_def (model : DipoleControlModel N M)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (m : Fin M) :
    externalPotentialParamPartial model P θ m =
      ∑ j ∈ model.active,
        ((fderiv ℝ (fun φ ↦ model.control (unvecEuclidean P) φ) θ
          (EuclideanSpace.single m 1) j : ℝ) : ℂ) •
          (model.dipole j : Matrix (Fin N) (Fin N) ℂ) :=
  rfl

/-- `externalPotentialParamPartial model P θ m` is Hermitian for every `P`, `θ`, and `m`. -/
theorem isHermitian_externalPotentialParamPartial (model : DipoleControlModel N M)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (m : Fin M) :
    (externalPotentialParamPartial model P θ m).IsHermitian := by
  rw [externalPotentialParamPartial_def]
  refine Finset.sum_induction _ (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A.IsHermitian)
    (fun _ _ h1 h2 ↦ h1.add h2) Matrix.isHermitian_zero fun j _ ↦ ?_
  exact (isHermitian_coe (model.dipole j)).smul (Complex.conj_ofReal _)

/-- Directional derivative of `φ ↦ externalPotential model P φ` at `θ` along `δθ`. -/
theorem hasDerivAt_externalPotential_param (model : DipoleControlModel N M)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ δθ : EuclideanSpace ℝ (Fin M))
    (hctrl : DifferentiableAt ℝ (fun φ ↦ model.control (unvecEuclidean P) φ) θ) :
    HasDerivAt (fun ε : ℝ ↦ externalPotential model P (θ + ε • δθ))
      (∑ m : Fin M, (δθ m : ℂ) • externalPotentialParamPartial model P θ m) 0 := by
  have hcomp : HasDerivAt (fun ε : ℝ ↦ externalPotential model P (θ + ε • δθ))
      (dipoleCombCLM model (fderiv ℝ (fun φ ↦ model.control (unvecEuclidean P) φ) θ δθ)) 0 := by
    simp_rw [externalPotential_def]
    change HasDerivAt
      (⇑(dipoleCombCLM model) ∘ fun ε : ℝ ↦ model.control (unvecEuclidean P) (θ + ε • δθ))
      (dipoleCombCLM model (fderiv ℝ (fun φ ↦ model.control (unvecEuclidean P) φ) θ δθ)) 0
    exact (dipoleCombCLM model).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_comp_line (Y := δθ) hctrl)
  refine hcomp.congr_deriv ?_
  have hrepr :
      δθ = ∑ m : Fin M, δθ m • EuclideanSpace.single m (1 : ℝ) := by
    have hsum := (EuclideanSpace.basisFun (Fin M) ℝ).sum_repr δθ
    simpa [EuclideanSpace.basisFun_apply] using hsum.symm
  have hL :
      fderiv ℝ (fun φ ↦ model.control (unvecEuclidean P) φ) θ δθ =
        ∑ m : Fin M, δθ m •
          fderiv ℝ (fun φ ↦ model.control (unvecEuclidean P) φ) θ (EuclideanSpace.single m 1) := by
    conv_lhs => rw [hrepr]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ map_smul _ _ _
  change dipoleCombLM model (fderiv ℝ (fun φ ↦ model.control (unvecEuclidean P) φ) θ δθ) = _
  rw [hL]
  simp only [dipoleCombLM, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_sum, externalPotentialParamPartial_def, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm :
      (∑ x : Fin M,
          ((δθ x * fderiv ℝ (fun φ ↦ model.control (unvecEuclidean P) φ) θ
            (EuclideanSpace.single x 1) j : ℝ) : ℂ)) •
          (model.dipole j : Matrix (Fin N) (Fin N) ℂ) =
        ∑ x : Fin M,
          (δθ x : ℂ) •
            ((fderiv ℝ (fun φ ↦ model.control (unvecEuclidean P) φ) θ
              (EuclideanSpace.single x 1) j : ℝ) : ℂ) •
              (model.dipole j : Matrix (Fin N) (Fin N) ℂ) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Complex.ofReal_mul, smul_smul]
  exact hterm

/-- Parameter partial derivative `∂U^k / ∂θ_m` of the `k`-th MMUT propagator (`k = 0` uses
`-i Δt`, while `k ≥ 1` uses `-2i Δt`). -/
@[expose]
def propagatorParamPartial
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (k : ℕ) (m : Fin M) :
    Matrix (Fin N) (Fin N) ℂ :=
  let c : ℂ := match k with
    | 0 => -Complex.I * (dt : ℂ)
    | _ + 1 => -2 * Complex.I * (dt : ℂ)
  c • leftContract (expDerivTensor (c • totalHamiltonian H0 model θ P 0))
    (externalPotentialParamPartial model P θ m)

/-- Unfolding lemma for `propagatorParamPartial`. -/
theorem propagatorParamPartial_def
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (k : ℕ) (m : Fin M) :
    propagatorParamPartial H0 model dt P θ k m =
      (let c : ℂ := match k with
        | 0 => -Complex.I * (dt : ℂ)
        | _ + 1 => -2 * Complex.I * (dt : ℂ)
      c • leftContract (expDerivTensor (c • totalHamiltonian H0 model θ P 0))
        (externalPotentialParamPartial model P θ m)) :=
  rfl

/-- Parameter partial derivative `∂(U^k)ᴴ / ∂θ_m` of the adjoint `k`-th MMUT propagator
(`i ↦ -i`). -/
@[expose]
def conjTransposePropagatorParamPartial
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (k : ℕ) (m : Fin M) :
    Matrix (Fin N) (Fin N) ℂ :=
  let c : ℂ := match k with
    | 0 => Complex.I * (dt : ℂ)
    | _ + 1 => 2 * Complex.I * (dt : ℂ)
  c • leftContract (expDerivTensor (c • totalHamiltonian H0 model θ P 0))
    (externalPotentialParamPartial model P θ m)

/-- Unfolding lemma for `conjTransposePropagatorParamPartial`. -/
theorem conjTransposePropagatorParamPartial_def
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (k : ℕ) (m : Fin M) :
    conjTransposePropagatorParamPartial H0 model dt P θ k m =
      (let c : ℂ := match k with
        | 0 => Complex.I * (dt : ℂ)
        | _ + 1 => 2 * Complex.I * (dt : ℂ)
      c • leftContract (expDerivTensor (c • totalHamiltonian H0 model θ P 0))
        (externalPotentialParamPartial model P θ m)) :=
  rfl

/-- Conjugate-transpose symmetry
`conjTransposePropagatorParamPartial = (propagatorParamPartial)ᴴ`. -/
theorem conjTransposePropagatorParamPartial_eq_conjTranspose
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hH0 : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → (H0 Q).IsHermitian)
    (model : DipoleControlModel N M) (dt : ℝ)
    {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.IsHermitian)
    (θ : EuclideanSpace ℝ (Fin M)) (k : ℕ) (m : Fin M) :
    conjTransposePropagatorParamPartial H0 model dt P θ k m =
      (propagatorParamPartial H0 model dt P θ k m)ᴴ := by
  have hH : (totalHamiltonian H0 model θ P 0).IsHermitian :=
    isHermitian_totalHamiltonian hH0 model θ hP 0
  have hW : (externalPotentialParamPartial model P θ m).IsHermitian :=
    isHermitian_externalPotentialParamPartial model P θ m
  cases k
  · simp only [conjTransposePropagatorParamPartial, propagatorParamPartial,
      leftContract_expDerivTensor, Matrix.conjTranspose_smul, conjTranspose_expFDeriv,
      hH.eq, hW.eq]
    congr 1
    · simp [star_mul', Complex.conj_I]
    · congr 2
      simp [star_mul', Complex.conj_I, mul_comm]
  · simp only [conjTransposePropagatorParamPartial, propagatorParamPartial,
      leftContract_expDerivTensor, Matrix.conjTranspose_smul, conjTranspose_expFDeriv,
      hH.eq, hW.eq]
    congr 1
    · simp [star_mul', Complex.conj_I]
    · congr 2
      simp [star_mul', Complex.conj_I, mul_comm]

private def smulLM (N : ℕ) (c : ℂ) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun A := c • A
  map_add' A B := smul_add c A B
  map_smul' r A := (smul_comm r c A).symm

private theorem hasDerivAt_exp_hamiltonian_param
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (P : Matrix (Fin N) (Fin N) ℂ)
    (θ δθ : EuclideanSpace ℝ (Fin M)) (t : ℝ) (c : ℂ)
    (hctrl : DifferentiableAt ℝ (fun φ ↦ model.control (unvecEuclidean P) φ) θ) :
    HasDerivAt
      (fun ε : ℝ ↦ NormedSpace.exp (c • totalHamiltonian H0 model (θ + ε • δθ) P t))
      (∑ m : Fin M, (δθ m : ℂ) •
        (c • leftContract (expDerivTensor (c • totalHamiltonian H0 model θ P 0))
          (externalPotentialParamPartial model P θ m))) 0 := by
  let smulC : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    { toLinearMap := smulLM N c
      cont :=
        have : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) ℂ) :=
          inferInstanceAs (FiniteDimensional ℝ (Fin N → Fin N → ℂ))
        LinearMap.continuous_of_finiteDimensional (smulLM N c) }
  have hH : HasDerivAt (fun ε : ℝ ↦ totalHamiltonian H0 model (θ + ε • δθ) P t)
      (∑ m : Fin M, (δθ m : ℂ) • externalPotentialParamPartial model P θ m) 0 := by
    refine ((hasDerivAt_const 0 (H0 P)).add
      (hasDerivAt_externalPotential_param model P θ δθ hctrl)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ rfl) |>.congr_deriv (zero_add _)
  have hexp := hasDerivAt_exp_comp
    (show c • totalHamiltonian H0 model (θ + (0 : ℝ) • δθ) P t =
        c • totalHamiltonian H0 model θ P 0 by simp [totalHamiltonian_def])
    (smulC.hasFDerivAt.comp_hasDerivAt 0 hH)
  refine hexp.congr_deriv ?_
  change (TauCeti.expFDeriv ℂ (c • totalHamiltonian H0 model θ P 0))
      (c • ∑ m : Fin M, (δθ m : ℂ) • externalPotentialParamPartial model P θ m) = _
  rw [Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_comm (δθ m : ℂ) c, map_smul, map_smul, leftContract_expDerivTensor]

/-- Directional derivative of
`ε ↦ mmutPropagator (totalHamiltonian H0 model (θ + ε • δθ)) dt Pseq k` with respect to `θ`. -/
theorem hasDerivAt_propagator_param
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (Pseq : ℕ → Matrix (Fin N) (Fin N) ℂ)
    (θ δθ : EuclideanSpace ℝ (Fin M)) (k : ℕ)
    (hctrl : DifferentiableAt ℝ (fun φ ↦ model.control (unvecEuclidean (Pseq k)) φ) θ) :
    HasDerivAt
      (fun ε : ℝ ↦ mmutPropagator (totalHamiltonian H0 model (θ + ε • δθ)) dt Pseq k)
      (∑ m : Fin M, (δθ m : ℂ) • propagatorParamPartial H0 model dt (Pseq k) θ k m) 0 := by
  cases k with
  | zero =>
      simp only [mmutPropagator_zero, propagatorParamPartial_def]
      exact hasDerivAt_exp_hamiltonian_param H0 model (Pseq 0) θ δθ 0 (-Complex.I * (dt : ℂ))
        hctrl
  | succ j =>
      simp only [mmutPropagator_succ, propagatorParamPartial_def]
      exact hasDerivAt_exp_hamiltonian_param H0 model (Pseq (j + 1)) θ δθ
        (((j + 1 : ℕ) : ℝ) * dt) (-2 * Complex.I * (dt : ℂ)) hctrl

/-- Directional derivative of
`ε ↦ (mmutPropagator (totalHamiltonian H0 model (θ + ε • δθ)) dt Pseq k)ᴴ` with respect to `θ`. -/
theorem hasDerivAt_conjTranspose_propagator_param
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hH0 : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → (H0 Q).IsHermitian)
    (model : DipoleControlModel N M) (dt : ℝ) (Pseq : ℕ → Matrix (Fin N) (Fin N) ℂ)
    (θ δθ : EuclideanSpace ℝ (Fin M)) (k : ℕ)
    (hPk : (Pseq k).IsHermitian)
    (hctrl : DifferentiableAt ℝ (fun φ ↦ model.control (unvecEuclidean (Pseq k)) φ) θ) :
    HasDerivAt
      (fun ε : ℝ ↦ (mmutPropagator (totalHamiltonian H0 model (θ + ε • δθ)) dt Pseq k)ᴴ)
      (∑ m : Fin M, (δθ m : ℂ) •
        conjTransposePropagatorParamPartial H0 model dt (Pseq k) θ k m) 0 := by
  change HasDerivAt
    (⇑(conjTransposeCLM N) ∘ fun ε : ℝ ↦
      mmutPropagator (totalHamiltonian H0 model (θ + ε • δθ)) dt Pseq k) _ 0
  refine ((conjTransposeCLM N).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_propagator_param H0 model dt Pseq θ δθ k hctrl)).congr_deriv ?_
  change (∑ m : Fin M, (δθ m : ℂ) • propagatorParamPartial H0 model dt (Pseq k) θ k m)ᴴ = _
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    conjTransposePropagatorParamPartial_eq_conjTranspose hH0 model dt hPk θ k m]

end ParameterSensitivities

section WeightedDefinitions

variable {N M K : ℕ}

/-- Running-cost weighted discrete-time optimal control Lagrangian `L_w(P, Λ, θ)`. -/
@[expose]
def weightedLagrangian (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (w ρ : ℝ) (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) : ℝ :=
  let Pseq := stateSeq P0 P
  let Λseq := adjointSeq Λ
  let U := mmutPropagator (totalHamiltonian H0 model θ) dt Pseq
  (w / 2 : ℝ) * ∑ k ∈ Finset.range K, ‖externalPotential model (Pseq k) θ‖ ^ 2 -
    (ρ / 2) * (fidelity (Pseq K) PT) ^ 2 -
    (if 0 < K then (frobeniusInner (Λseq 1) (Pseq 1 - U 0 * P0 * (U 0)ᴴ)).re else 0) -
    ∑ k ∈ Finset.Ico 1 K,
      (frobeniusInner (Λseq (k + 1)) (Pseq (k + 1) - U k * Pseq (k - 1) * (U k)ᴴ)).re

/-- Difference decomposition between `weightedLagrangian` and `lagrangian`. -/
theorem weightedLagrangian_eq_lagrangian_add
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (w ρ : ℝ) (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) :
    weightedLagrangian H0 model dt P0 PT K w ρ P Λ θ =
      lagrangian H0 model dt P0 PT K ρ P Λ θ +
        (w - 1) * ((1 / 2 : ℝ) *
          ∑ k ∈ Finset.range K, ‖externalPotential model (stateSeq P0 P k) θ‖ ^ 2) := by
  rw [weightedLagrangian, lagrangian_def]
  ring

/-- Weighted backward adjoint step with running-cost weight `w`. -/
@[expose]
def weightedAdjointStep (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ) (w : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (m : ℕ) (lamNext1 lamNext2 : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  adjointStep H0 H0Jac model dt P0 P θ m lamNext1 lamNext2 +
    ((w - 1 : ℝ) : ℂ) •
      rightContract (externalPotential model (stateSeq P0 P (m + 1)) θ)
        (conjTensor4 (externalPotentialJac model (stateSeq P0 P (m + 1)) θ))

/-- Unfolding lemma for `weightedAdjointStep`. -/
theorem weightedAdjointStep_def (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ) (w : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (m : ℕ) (lamNext1 lamNext2 : Matrix (Fin N) (Fin N) ℂ) :
    weightedAdjointStep H0 H0Jac model dt P0 w P θ m lamNext1 lamNext2 =
      adjointStep H0 H0Jac model dt P0 P θ m lamNext1 lamNext2 +
        ((w - 1 : ℝ) : ℂ) •
          rightContract (externalPotential model (stateSeq P0 P (m + 1)) θ)
            (conjTensor4 (externalPotentialJac model (stateSeq P0 P (m + 1)) θ)) :=
  rfl

/-- Weighted backward auxiliary recursion with running-cost weight `w`. -/
@[expose]
def weightedRepairedAdjointSeqAux
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (w ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    ℕ → Matrix (Fin N) (Fin N) ℂ
  | 0 => 0
  | 1 => - fidelityGrad (stateSeq P0 P K) PT ρ
  | d + 2 => weightedAdjointStep H0 H0Jac model dt P0 w P θ (K - (d + 2))
      (weightedRepairedAdjointSeqAux H0 H0Jac model dt P0 PT w ρ P θ (d + 1))
      (weightedRepairedAdjointSeqAux H0 H0Jac model dt P0 PT w ρ P θ d)

/-- Base case `d = 0` for `weightedRepairedAdjointSeqAux`. -/
@[simp]
theorem weightedRepairedAdjointSeqAux_zero
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (w ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    weightedRepairedAdjointSeqAux H0 H0Jac model dt P0 PT w ρ P θ 0 = 0 :=
  rfl

/-- Base case `d = 1` for `weightedRepairedAdjointSeqAux`. -/
@[simp]
theorem weightedRepairedAdjointSeqAux_one
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (w ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    weightedRepairedAdjointSeqAux H0 H0Jac model dt P0 PT w ρ P θ 1 =
      - fidelityGrad (stateSeq P0 P K) PT ρ :=
  rfl

/-- Recursive step `d + 2` for `weightedRepairedAdjointSeqAux`. -/
@[simp]
theorem weightedRepairedAdjointSeqAux_succ_succ
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (w ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (d : ℕ) :
    weightedRepairedAdjointSeqAux H0 H0Jac model dt P0 PT w ρ P θ (d + 2) =
      weightedAdjointStep H0 H0Jac model dt P0 w P θ (K - (d + 2))
        (weightedRepairedAdjointSeqAux H0 H0Jac model dt P0 PT w ρ P θ (d + 1))
        (weightedRepairedAdjointSeqAux H0 H0Jac model dt P0 PT w ρ P θ d) :=
  rfl

/-- Weighted finite backward adjoint sequence with running-cost weight `w`. -/
@[expose]
def weightedRepairedAdjointSeq
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (w ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    Fin K → Matrix (Fin N) (Fin N) ℂ :=
  fun m ↦ weightedRepairedAdjointSeqAux H0 H0Jac model dt P0 PT w ρ P θ (K - m.1)

/-- Unfolding lemma for `weightedRepairedAdjointSeq`. -/
theorem weightedRepairedAdjointSeq_def
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (w ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (m : Fin K) :
    weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT w ρ P θ m =
      weightedRepairedAdjointSeqAux H0 H0Jac model dt P0 PT w ρ P θ (K - m.1) :=
  rfl

/-- At `w = 1`, `weightedRepairedAdjointSeq` coincides with `repairedAdjointSeq`. -/
theorem weightedRepairedAdjointSeq_one
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT 1 ρ P θ =
      repairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ := by
  have haux : ∀ d : ℕ,
      weightedRepairedAdjointSeqAux H0 H0Jac model dt P0 PT 1 ρ P θ d =
        repairedAdjointSeqAux H0 H0Jac model dt P0 PT ρ P θ d := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
        rcases d with _ | _ | d
        · rfl
        · rfl
        · rw [weightedRepairedAdjointSeqAux_succ_succ, repairedAdjointSeqAux_succ_succ,
            weightedAdjointStep_def]
          simp [ih (d + 1) (by omega), ih d (by omega)]
  ext m i j
  exact congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) (haux (K - m.1))

/-- Mean-rescaled backward adjoint sequence for Section 4.2 (`w = 1 / ((N * N : ℝ) * K)`). -/
@[expose]
def rescaledRepairedAdjointSeq
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    Fin K → Matrix (Fin N) (Fin N) ℂ :=
  weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT (1 / ((N * N : ℝ) * K)) ρ P θ

/-- Unfolding lemma for `rescaledRepairedAdjointSeq`. -/
theorem rescaledRepairedAdjointSeq_def
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    rescaledRepairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ =
      weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT (1 / ((N * N : ℝ) * K)) ρ P θ :=
  rfl

/-- Weighted `m`-th parameter partial derivative `∂L_w / ∂θ_m(P, Λ, θ)` of the discrete-time
Lagrangian with running-cost weight `w`. -/
@[expose]
def weightedLagrangianParamPartial
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    {K : ℕ} (w : ℝ) (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (m : Fin M) : ℝ :=
  let Pseq := stateSeq P0 P
  let Λseq := adjointSeq Λ
  let U := mmutPropagator (totalHamiltonian H0 model θ) dt Pseq
  w * (∑ k ∈ Finset.range K,
      (frobeniusInner (externalPotential model (Pseq k) θ)
        (externalPotentialParamPartial model (Pseq k) θ m)).re) +
    (if 0 < K then
      (frobeniusInner (Λseq 1)
        (propagatorParamPartial H0 model dt P0 θ 0 m * P0 * (U 0)ᴴ)).re +
      (frobeniusInner (Λseq 1)
        (U 0 * P0 * conjTransposePropagatorParamPartial H0 model dt P0 θ 0 m)).re
    else 0) +
    ∑ k ∈ Finset.Ico 1 K,
      ((frobeniusInner (Λseq (k + 1))
          (propagatorParamPartial H0 model dt (Pseq k) θ k m * Pseq (k - 1) * (U k)ᴴ)).re +
        (frobeniusInner (Λseq (k + 1))
          (U k * Pseq (k - 1) *
            conjTransposePropagatorParamPartial H0 model dt (Pseq k) θ k m)).re)

/-- Unfolding lemma for `weightedLagrangianParamPartial`. -/
theorem weightedLagrangianParamPartial_def
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    {K : ℕ} (w : ℝ) (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (m : Fin M) :
    weightedLagrangianParamPartial H0 model dt P0 w P Λ θ m =
      (let Pseq := stateSeq P0 P
       let Λseq := adjointSeq Λ
       let U := mmutPropagator (totalHamiltonian H0 model θ) dt Pseq
       w * (∑ k ∈ Finset.range K,
           (frobeniusInner (externalPotential model (Pseq k) θ)
             (externalPotentialParamPartial model (Pseq k) θ m)).re) +
         (if 0 < K then
           (frobeniusInner (Λseq 1)
             (propagatorParamPartial H0 model dt P0 θ 0 m * P0 * (U 0)ᴴ)).re +
           (frobeniusInner (Λseq 1)
             (U 0 * P0 * conjTransposePropagatorParamPartial H0 model dt P0 θ 0 m)).re
         else 0) +
         ∑ k ∈ Finset.Ico 1 K,
           ((frobeniusInner (Λseq (k + 1))
               (propagatorParamPartial H0 model dt (Pseq k) θ k m * Pseq (k - 1) * (U k)ᴴ)).re +
             (frobeniusInner (Λseq (k + 1))
               (U k * Pseq (k - 1) *
                 conjTransposePropagatorParamPartial H0 model dt (Pseq k) θ k m)).re)) :=
  rfl

/-- `m`-th parameter partial derivative `∂L / ∂θ_m(P, Λ, θ)` of the discrete-time TDHF
Lagrangian (Eq. 26 of Bhat, Bassi, and Isborn, 2024). -/
@[expose]
def lagrangianParamPartial
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    {K : ℕ} (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (m : Fin M) : ℝ :=
  weightedLagrangianParamPartial H0 model dt P0 1 P Λ θ m

/-- Characterization of `lagrangianParamPartial` as `weightedLagrangianParamPartial` at `w = 1`. -/
theorem lagrangianParamPartial_eq_weighted
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    {K : ℕ} (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (m : Fin M) :
    lagrangianParamPartial H0 model dt P0 P Λ θ m =
      weightedLagrangianParamPartial H0 model dt P0 1 P Λ θ m :=
  rfl

/-- Unfolding lemma for `lagrangianParamPartial` matching Eq. (26) term for term. -/
theorem lagrangianParamPartial_def
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    {K : ℕ} (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (m : Fin M) :
    lagrangianParamPartial H0 model dt P0 P Λ θ m =
      (let Pseq := stateSeq P0 P
       let Λseq := adjointSeq Λ
       let U := mmutPropagator (totalHamiltonian H0 model θ) dt Pseq
       (∑ k ∈ Finset.range K,
           (frobeniusInner (externalPotential model (Pseq k) θ)
             (externalPotentialParamPartial model (Pseq k) θ m)).re) +
         (if 0 < K then
           (frobeniusInner (Λseq 1)
             (propagatorParamPartial H0 model dt P0 θ 0 m * P0 * (U 0)ᴴ)).re +
           (frobeniusInner (Λseq 1)
             (U 0 * P0 * conjTransposePropagatorParamPartial H0 model dt P0 θ 0 m)).re
         else 0) +
         ∑ k ∈ Finset.Ico 1 K,
           ((frobeniusInner (Λseq (k + 1))
               (propagatorParamPartial H0 model dt (Pseq k) θ k m * Pseq (k - 1) * (U k)ᴴ)).re +
             (frobeniusInner (Λseq (k + 1))
               (U k * Pseq (k - 1) *
                 conjTransposePropagatorParamPartial H0 model dt (Pseq k) θ k m)).re)) := by
  rw [lagrangianParamPartial, weightedLagrangianParamPartial, one_mul]

/-- Parameter gradient `∇_θ L(P, Λ, θ)` of the discrete-time TDHF Lagrangian (Eq. 26). -/
@[expose]
def lagrangianParamGrad
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    {K : ℕ} (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun m : Fin M ↦ lagrangianParamPartial H0 model dt P0 P Λ θ m)

/-- Unfolding lemma for `lagrangianParamGrad`. -/
theorem lagrangianParamGrad_def
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    {K : ℕ} (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) :
    lagrangianParamGrad H0 model dt P0 P Λ θ =
      WithLp.toLp 2 (fun m : Fin M ↦ lagrangianParamPartial H0 model dt P0 P Λ θ m) :=
  rfl

/-- Mean-rescaled parameter gradient `∇_θ L_{rescaled}(P, Λ, θ)` for Section 4.2. -/
@[expose]
def rescaledLagrangianParamGrad
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    {K : ℕ} (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2
    (fun m : Fin M ↦
      weightedLagrangianParamPartial H0 model dt P0 (1 / ((N * N : ℝ) * K)) P Λ θ m)

/-- Unfolding lemma for `rescaledLagrangianParamGrad`. -/
theorem rescaledLagrangianParamGrad_def
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    {K : ℕ} (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) :
    rescaledLagrangianParamGrad H0 model dt P0 P Λ θ =
      WithLp.toLp 2
        (fun m : Fin M ↦
          weightedLagrangianParamPartial H0 model dt P0 (1 / ((N * N : ℝ) * K)) P Λ θ m) :=
  rfl

end WeightedDefinitions

end Papers.arxiv_2412_03672
