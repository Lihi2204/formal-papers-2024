module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sohail Reddy, Hillary Fairbanks,
   "Accelerating Multilevel Markov Chain Monte Carlo Using Machine Learning Models",
   arXiv:2405.11179 (v1), https://arxiv.org/abs/2405.11179. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Mixed Variational Darcy Flow, Saddle-Point Systems, and Gaussian Forward Likelihood

Under standard Lean axioms, this module formalizes the subsurface groundwater Darcy flow forward
problem, its mixed finite-element variational and block saddle-point formulations, the boundary
mass-flux quantity of interest, the multilevel parameter-to-observable forward map composition,
the Gaussian observation likelihood, and the structured three-dimensional hexahedral mesh
hierarchy from Reddy and Fairbanks (`arXiv:2405.11179v1`).

## Main declarations

- **Strong-form Darcy operators, log-normal permeability, and boundary mass-flux QoI**:
  `logNormalPermeability`, `logNormalPermeability_pos`, `inv_logNormalPermeability`,
  `inv_logNormalPermeability_bounds`, `darcyFluxResidual`, `vectorDivergence`,
  `SatisfiesStrongDarcyBVP`, `inv_permeability_darcy_eq`, `strongDarcyBVP_unitSquare_witness`,
  `boundaryMassFlux`, `boundaryMassFlux_zero_of_noFlux`, `boundaryMassFlux_smul`,
  `boundaryMassFlux_add`, `boundaryMassFlux_const_of_eqOn`, `abs_boundaryMassFlux_le`.
- **Weak mixed variational formulation and weighted $L^2$ permeability bilinear form**:
  `darcyMassFormL2`, `darcyMassFormL2_symm`, `abs_darcyMassFormL2_apply_le`,
  `darcyMassFormL2_coercive`, `IsWeakMixedDarcySolution`, `existsUnique_weakMixedDarcySolution`,
  `weakMixedDarcySolution`, `weakMixedDarcyVelocity`, `weakMixedDarcyPressure`,
  `norm_weakMixedDarcyVelocity_le`, `norm_weakMixedDarcyVelocity_le_of_logNormalBound`,
  `norm_weakMixedDarcyPressure_le`, `weakMixedDarcyVelocity_divOp_eq_zero`.
- **Discrete Darcy saddle-point matrix system and Schur-complement solution**:
  `darcySaddleMatrix`, `darcySaddleMatrix_mulVec_eq_iff`, `darcySchurMatrix`,
  `injective_transpose_mulVec_of_surjective_mulVec`, `posDef_darcySchurMatrix`,
  `posDef_darcySchurMatrix_of_surjective`, `isUnit_darcySaddleMatrix_iff`,
  `isUnit_darcySaddleMatrix`, `darcyDiscretePressure`, `darcyDiscreteVelocity`,
  `darcySaddleMatrix_mulVec_discreteSolution`, `existsUnique_darcySaddleSolution`.
- **Multilevel forward composition, Gaussian likelihood, mesh hierarchy, and witness**:
  `forwardMap`, `gaussianMisfitPotential`, `gaussianObsLikelihood`, `gaussianObsLikelihood_pos`,
  `gaussianObsLikelihood_ne_top`, `measurable_gaussianObsLikelihood`,
  `multivariateGaussianPDF_eq_mul_gaussianObsLikelihood`, `tendsto_gaussianObsLikelihood`,
  `hexahedralMeshElementCount`, `hexahedralMeshElementCount_succ`,
  `hexahedralMeshElementCount_hierarchy`, `darcyWitnessTheta`, `darcyWitnessMassMatrix`,
  `darcyWitnessDivMatrix`, `darcyWitnessForcing`, `darcyWitnessMassForm`, `darcyWitnessDivForm`,
  `darcyWitness_nonvacuity`.

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{sec:MCMC}`, lines 541–542): `forwardMap`.
  - Section 3 (`\label{sec:Darcy}`, lines 752–786):
    - `\eqref{GovEq}`, `\eqref{Darcy}`, `\eqref{Mass}`, `\eqref{BC:P}`, `\eqref{BC:NoFlux}`:
      `logNormalPermeability`, `darcyFluxResidual`, `vectorDivergence`, `SatisfiesStrongDarcyBVP`,
      `inv_permeability_darcy_eq`, `strongDarcyBVP_unitSquare_witness`.
    - Problem 2 (`\eqref{GovEq:Mixed}`): `darcyMassFormL2`, `IsWeakMixedDarcySolution`,
      `existsUnique_weakMixedDarcySolution`, `weakMixedDarcySolution`, `weakMixedDarcyVelocity`,
      `weakMixedDarcyPressure`, `norm_weakMixedDarcyVelocity_le`,
      `norm_weakMixedDarcyVelocity_le_of_logNormalBound`, `norm_weakMixedDarcyPressure_le`,
      `weakMixedDarcyVelocity_divOp_eq_zero`.
    - `\eqref{GovEq:Saddle}`: `darcySaddleMatrix`, `darcySaddleMatrix_mulVec_eq_iff`,
      `darcySchurMatrix`, `posDef_darcySchurMatrix`, `isUnit_darcySaddleMatrix`,
      `darcyDiscretePressure`, `darcyDiscreteVelocity`,
      `darcySaddleMatrix_mulVec_discreteSolution`, `existsUnique_darcySaddleSolution`.
    - `\eqref{MassFlux}`: `boundaryMassFlux`, `boundaryMassFlux_zero_of_noFlux`,
      `boundaryMassFlux_smul`, `boundaryMassFlux_add`, `boundaryMassFlux_const_of_eqOn`,
      `abs_boundaryMassFlux_le`.
  - Section 4.1 (`\label{subsec:Results:Problem}`, lines 796–800 & Footnote 1):
    `gaussianMisfitPotential`, `gaussianObsLikelihood`,
    `multivariateGaussianPDF_eq_mul_gaussianObsLikelihood`, `tendsto_gaussianObsLikelihood`,
    `hexahedralMeshElementCount`, `hexahedralMeshElementCount_hierarchy`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11179

open Filter MeasureTheory Matrix Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Strong-Form Darcy System, Log-Normal Permeability, and Boundary Mass-Flux QoI -/

section StrongDarcy

/-- Pointwise log-normal permeability coefficient `k(x) = exp(θ(x))` induced by a scalar log-field
`θ : X → ℝ`. -/
def logNormalPermeability {X : Type*} (θ : X → ℝ) (x : X) : ℝ := Real.exp (θ x)

/-- Unapplied definitional form of `logNormalPermeability`. -/
theorem logNormalPermeability_def {X : Type*} (θ : X → ℝ) :
    logNormalPermeability θ = fun x ↦ Real.exp (θ x) := by rfl

/-- Pointwise evaluation of `logNormalPermeability`. -/
@[simp, grind =]
theorem logNormalPermeability_apply {X : Type*} (θ : X → ℝ) (x : X) :
    logNormalPermeability θ x = Real.exp (θ x) := by rfl

/-- Pointwise strict positivity of the log-normal permeability field. -/
theorem logNormalPermeability_pos {X : Type*} (θ : X → ℝ) (x : X) :
    0 < logNormalPermeability θ x := by
  rw [logNormalPermeability_apply]
  exact Real.exp_pos (θ x)

/-- The log-normal permeability coefficient is everywhere nonzero. -/
theorem logNormalPermeability_ne_zero {X : Type*} (θ : X → ℝ) (x : X) :
    logNormalPermeability θ x ≠ 0 :=
  (logNormalPermeability_pos θ x).ne'

/-- Reciprocal of `logNormalPermeability` as the exponential of the negated log-field. -/
theorem inv_logNormalPermeability {X : Type*} (θ : X → ℝ) (x : X) :
    (logNormalPermeability θ x)⁻¹ = Real.exp (-θ x) := by
  rw [logNormalPermeability_apply]
  exact (Real.exp_neg (θ x)).symm

/-- Uniform positive lower and upper bounds on the inverse log-normal permeability whenever
`|θ x| ≤ M`. -/
theorem inv_logNormalPermeability_bounds {X : Type*} {θ : X → ℝ} {M : ℝ} {x : X}
    (hθ : |θ x| ≤ M) :
    Real.exp (-M) ≤ (logNormalPermeability θ x)⁻¹ ∧
      (logNormalPermeability θ x)⁻¹ ≤ Real.exp M := by
  obtain ⟨hlow, hhigh⟩ := abs_le.mp hθ
  rw [inv_logNormalPermeability]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

/-- Left-hand constitutive operator `u(x) + k(x) • ∇p(x)` of Darcy's law on a real Hilbert space
`E`. -/
def darcyFluxResidual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (k : E → ℝ) (u : E → E) (p : E → ℝ) (x : E) : E :=
  u x + k x • gradient p x

/-- Unapplied definitional form of `darcyFluxResidual`. -/
theorem darcyFluxResidual_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (k : E → ℝ) (u : E → E) (p : E → ℝ) :
    darcyFluxResidual k u p = fun x ↦ u x + k x • gradient p x := by rfl

/-- Pointwise evaluation of `darcyFluxResidual`. -/
@[simp, grind =]
theorem darcyFluxResidual_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (k : E → ℝ) (u : E → E) (p : E → ℝ) (x : E) :
    darcyFluxResidual k u p x = u x + k x • gradient p x := by rfl

/-- Spatial divergence of a vector field `u : E → E` on a finite-dimensional real normed space `E`,
defined as the matrix trace of its Fréchet derivative `fderiv ℝ u x` in `Module.finBasis ℝ E`. -/
def vectorDivergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (u : E → E) (x : E) : ℝ :=
  Matrix.trace (LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E)
    (fderiv ℝ u x).toLinearMap)

/-- Unapplied definitional form of `vectorDivergence`. -/
theorem vectorDivergence_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (u : E → E) :
    vectorDivergence u = fun x ↦ Matrix.trace
      (LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E)
        (fderiv ℝ u x).toLinearMap) := by rfl

/-- Pointwise evaluation of `vectorDivergence`. -/
@[simp, grind =]
theorem vectorDivergence_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (u : E → E) (x : E) :
    vectorDivergence u x = Matrix.trace
      (LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E)
        (fderiv ℝ u x).toLinearMap) := by rfl

/-- Basis-independence of `vectorDivergence`: equals `LinearMap.trace ℝ E (fderiv ℝ u x)`. -/
theorem vectorDivergence_eq_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (u : E → E) (x : E) :
    vectorDivergence u x = LinearMap.trace ℝ E (fderiv ℝ u x).toLinearMap :=
  (LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ E) (fderiv ℝ u x).toLinearMap).symm

/-- Strong-form boundary-value system for incompressible Darcy groundwater flow on a domain `Ω` in
a finite-dimensional real inner-product space `E` with pointwise differentiability of `(u, p)` on
`Ω`, Dirichlet pressure data `p_s` on `Γ_D`, and no-flux Neumann condition on `Γ_N`. -/
def SatisfiesStrongDarcyBVP {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω Γ_D Γ_N : Set E) (k : E → ℝ) (f n_vec : E → E) (p_s : E → ℝ)
    (u : E → E) (p : E → ℝ) : Prop :=
  (∀ x ∈ Ω, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ p x) ∧
    (∀ x ∈ Ω, darcyFluxResidual k u p x = f x) ∧
    (∀ x ∈ Ω, vectorDivergence u x = 0) ∧
    (∀ x ∈ Γ_D, p x = p_s x) ∧
    (∀ x ∈ Γ_N, ⟪u x, n_vec x⟫_ℝ = 0)

/-- Definitional form of `SatisfiesStrongDarcyBVP`. -/
theorem satisfiesStrongDarcyBVP_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω Γ_D Γ_N : Set E) (k : E → ℝ) (f n_vec : E → E) (p_s : E → ℝ)
    (u : E → E) (p : E → ℝ) :
    SatisfiesStrongDarcyBVP Ω Γ_D Γ_N k f n_vec p_s u p =
      ((∀ x ∈ Ω, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ p x) ∧
        (∀ x ∈ Ω, darcyFluxResidual k u p x = f x) ∧
        (∀ x ∈ Ω, vectorDivergence u x = 0) ∧
        (∀ x ∈ Γ_D, p x = p_s x) ∧
        (∀ x ∈ Γ_N, ⟪u x, n_vec x⟫_ℝ = 0)) := by rfl

/-- Equivalence characterization of `SatisfiesStrongDarcyBVP`. -/
@[simp, grind =]
theorem satisfiesStrongDarcyBVP_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω Γ_D Γ_N : Set E} {k : E → ℝ} {f n_vec : E → E} {p_s : E → ℝ}
    {u : E → E} {p : E → ℝ} :
    SatisfiesStrongDarcyBVP Ω Γ_D Γ_N k f n_vec p_s u p ↔
      (∀ x ∈ Ω, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ p x) ∧
        (∀ x ∈ Ω, darcyFluxResidual k u p x = f x) ∧
        (∀ x ∈ Ω, vectorDivergence u x = 0) ∧
        (∀ x ∈ Γ_D, p x = p_s x) ∧
        (∀ x ∈ Γ_N, ⟪u x, n_vec x⟫_ℝ = 0) := by rfl

/-- Dividing the constitutive Darcy relation `u(x) + k(x) • ∇p(x) = f(x)` by a nonzero
permeability `k(x) ≠ 0` yields `k(x)⁻¹ • u(x) + ∇p(x) = k(x)⁻¹ • f(x)`. -/
theorem inv_permeability_darcy_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {k : E → ℝ} {u f : E → E} {p : E → ℝ} {x : E}
    (hk : k x ≠ 0) (hdarcy : darcyFluxResidual k u p x = f x) :
    (k x)⁻¹ • u x + gradient p x = (k x)⁻¹ • f x := by
  have hsmul := congr_arg ((k x)⁻¹ • ·) hdarcy
  simpa [darcyFluxResidual_apply, smul_add, smul_smul, inv_mul_cancel₀ hk] using hsmul

/-- Concrete strong-form Darcy flow witness on the open unit square `(0, 1)²` in
`EuclideanSpace ℝ (Fin 2)`: horizontal uniform channel flow `u = e₀` driven by linear pressure drop
`p(x) = 1 - x₀` under unit log-normal permeability `k = exp(0) = 1`, vertical Dirichlet boundaries
`Γ_D = {0, 1} × [0, 1]`, and horizontal no-flux boundaries `Γ_N = [0, 1] × {0, 1}`. -/
theorem strongDarcyBVP_unitSquare_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}
    let Γ_D : Set (EuclideanSpace ℝ (Fin 2)) := {x | (x 0 = 0 ∨ x 0 = 1) ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
    let Γ_N : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ (x 1 = 0 ∨ x 1 = 1)}
    let k : EuclideanSpace ℝ (Fin 2) → ℝ := logNormalPermeability (fun _ ↦ 0)
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - x 0
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let n_vec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single (1 : Fin 2) 1
    let p_s : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - x 0
    SatisfiesStrongDarcyBVP Ω Γ_D Γ_N k f n_vec p_s u p := by
  intro Ω Γ_D Γ_N k u p f n_vec p_s
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hp_fderiv : ∀ x : EuclideanSpace ℝ (Fin 2), HasFDerivAt p (-L0) x := fun x ↦ by
    have hsub := (hasFDerivAt_const (1 : ℝ) x).sub (L0.hasFDerivAt (x := x))
    rw [zero_sub] at hsub
    exact hsub
  refine ⟨fun x _ ↦ ⟨differentiableAt_const _, (hp_fderiv x).differentiableAt⟩,
    fun x _ ↦ ?_, fun x _ ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ ?_⟩
  · have hgrad : gradient p x = -EuclideanSpace.single (0 : Fin 2) 1 := by
      have hg := (hp_fderiv x).hasGradientAt.gradient
      rw [hg]
      apply ext_inner_right ℝ
      intro v
      rw [InnerProductSpace.toDual_symm_apply]
      simp [L0, EuclideanSpace.inner_single_left]
    rw [darcyFluxResidual_apply, hgrad]
    simp [k, u, f, logNormalPermeability_apply]
  · rw [vectorDivergence_eq_trace]
    have hu : fderiv ℝ u x = 0 := fderiv_const_apply (EuclideanSpace.single (0 : Fin 2) 1)
    rw [hu]
    simp
  · simp [u, n_vec, EuclideanSpace.inner_single_right]

/-- Surface-averaged normal boundary mass-flux quantity of interest
`|Γ_out|⁻¹ * ∫ x in Γ_out, ⟪u x, n_vec x⟫_ℝ ∂μΓ`. -/
def boundaryMassFlux {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace X] (μΓ : Measure X) (Γ_out : Set X) (n_vec : X → E) (u : X → E) : ℝ :=
  (μΓ.real Γ_out)⁻¹ * ∫ x in Γ_out, ⟪u x, n_vec x⟫_ℝ ∂μΓ

/-- Unapplied definitional form of `boundaryMassFlux`. -/
theorem boundaryMassFlux_def {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace X] (μΓ : Measure X) (Γ_out : Set X) (n_vec : X → E) :
    boundaryMassFlux μΓ Γ_out n_vec =
      fun u ↦ (μΓ.real Γ_out)⁻¹ * ∫ x in Γ_out, ⟪u x, n_vec x⟫_ℝ ∂μΓ := by rfl

/-- Evaluation of `boundaryMassFlux` on a velocity field `u`. -/
@[simp, grind =]
theorem boundaryMassFlux_apply {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace X] (μΓ : Measure X) (Γ_out : Set X) (n_vec : X → E) (u : X → E) :
    boundaryMassFlux μΓ Γ_out n_vec u =
      (μΓ.real Γ_out)⁻¹ * ∫ x in Γ_out, ⟪u x, n_vec x⟫_ℝ ∂μΓ := by rfl

/-- Across any measurable boundary subset carrying a pointwise no-flux condition
`⟪u x, n_vec x⟫_ℝ = 0`, `boundaryMassFlux` vanishes. -/
theorem boundaryMassFlux_zero_of_noFlux {X E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace X] (μΓ : Measure X) {Γ_out : Set X}
    (hΓ : MeasurableSet Γ_out) {n_vec u : X → E}
    (hnoflux : ∀ x ∈ Γ_out, ⟪u x, n_vec x⟫_ℝ = 0) :
    boundaryMassFlux μΓ Γ_out n_vec u = 0 := by
  rw [boundaryMassFlux_apply, setIntegral_congr_fun hΓ fun x hx ↦ hnoflux x hx]
  simp

/-- Scalar homogeneity of `boundaryMassFlux` in the velocity field `u`. -/
theorem boundaryMassFlux_smul {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace X] (μΓ : Measure X) (Γ_out : Set X) (n_vec : X → E)
    (c : ℝ) (u : X → E) :
    boundaryMassFlux μΓ Γ_out n_vec (c • u) = c * boundaryMassFlux μΓ Γ_out n_vec u := by
  simp only [boundaryMassFlux_apply, Pi.smul_apply, real_inner_smul_left, integral_const_mul]
  ring

/-- Additivity of `boundaryMassFlux` in the velocity field `u` under integrability on `Γ_out`. -/
theorem boundaryMassFlux_add {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace X] (μΓ : Measure X) (Γ_out : Set X) (n_vec : X → E) {u₁ u₂ : X → E}
    (hu₁ : IntegrableOn (fun x ↦ ⟪u₁ x, n_vec x⟫_ℝ) Γ_out μΓ)
    (hu₂ : IntegrableOn (fun x ↦ ⟪u₂ x, n_vec x⟫_ℝ) Γ_out μΓ) :
    boundaryMassFlux μΓ Γ_out n_vec (u₁ + u₂) =
      boundaryMassFlux μΓ Γ_out n_vec u₁ + boundaryMassFlux μΓ Γ_out n_vec u₂ := by
  simp only [boundaryMassFlux_apply, Pi.add_apply, inner_add_left]
  rw [integral_add hu₁ hu₂, mul_add]

/-- When `Γ_out` has nonzero finite boundary measure and constant normal velocity `c` on `Γ_out`,
`boundaryMassFlux` evaluates to `c`. -/
theorem boundaryMassFlux_const_of_eqOn {X E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace X] (μΓ : Measure X) {Γ_out : Set X}
    (hΓ : MeasurableSet Γ_out) (h0 : μΓ Γ_out ≠ 0) (htop : μΓ Γ_out ≠ ⊤)
    {n_vec u : X → E} {c : ℝ} (hc : ∀ x ∈ Γ_out, ⟪u x, n_vec x⟫_ℝ = c) :
    boundaryMassFlux μΓ Γ_out n_vec u = c := by
  have hreal_ne : μΓ.real Γ_out ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨h0, htop⟩
  rw [boundaryMassFlux_apply, setIntegral_congr_fun hΓ fun x hx ↦ hc x hx, setIntegral_const,
    smul_eq_mul, inv_mul_cancel_left₀ hreal_ne]

/-- Stability bound on `boundaryMassFlux` under sub-unit normal vectors `‖n_vec x‖ ≤ 1`. -/
theorem abs_boundaryMassFlux_le {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace X] (μΓ : Measure X) {Γ_out : Set X} (hΓ : MeasurableSet Γ_out)
    {n_vec u : X → E} (hint_inner : IntegrableOn (fun x ↦ ⟪u x, n_vec x⟫_ℝ) Γ_out μΓ)
    (hint_norm : IntegrableOn (fun x ↦ ‖u x‖) Γ_out μΓ) (hn : ∀ x ∈ Γ_out, ‖n_vec x‖ ≤ 1) :
    |boundaryMassFlux μΓ Γ_out n_vec u| ≤
      (μΓ.real Γ_out)⁻¹ * ∫ x in Γ_out, ‖u x‖ ∂μΓ := by
  rw [boundaryMassFlux_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
  calc |∫ x in Γ_out, ⟪u x, n_vec x⟫_ℝ ∂μΓ|
      = ‖∫ x in Γ_out, ⟪u x, n_vec x⟫_ℝ ∂μΓ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in Γ_out, ‖⟪u x, n_vec x⟫_ℝ‖ ∂μΓ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Γ_out, ‖u x‖ ∂μΓ := by
        refine setIntegral_mono_on hint_inner.norm hint_norm hΓ fun x hx ↦ ?_
        calc ‖⟪u x, n_vec x⟫_ℝ‖ ≤ ‖u x‖ * ‖n_vec x‖ := norm_inner_le_norm _ _
          _ ≤ ‖u x‖ * 1 := mul_le_mul_of_nonneg_left (hn x hx) (norm_nonneg _)
          _ = ‖u x‖ := mul_one _

end StrongDarcy

/-! ### 2. Permeability-Weighted $L^2$ Mass Form and Brezzi Mixed Darcy Well-Posedness -/

section WeakMixedDarcy

private lemma integral_norm_mul_norm_le_L2 {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {ν : Measure X} (u v : Lp E 2 ν) :
    ∫ x, ‖u x‖ * ‖v x‖ ∂ν ≤ ‖u‖ * ‖v‖ := by
  let hu : MemLp (fun x ↦ ‖u x‖) 2 ν := (Lp.memLp u).norm
  let hv : MemLp (fun x ↦ ‖v x‖) 2 ν := (Lp.memLp v).norm
  let nu : Lp ℝ 2 ν := hu.toLp (fun x ↦ ‖u x‖)
  let nv : Lp ℝ 2 ν := hv.toLp (fun x ↦ ‖v x‖)
  have hnu_norm : ‖nu‖ = ‖u‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]
    exact Lp.aestronglyMeasurable u
  have hnv_norm : ‖nv‖ = ‖v‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]
    exact Lp.aestronglyMeasurable v
  have hcongr : ∫ x, ‖u x‖ * ‖v x‖ ∂ν = ⟪nu, nv⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hxu hxv
    simp [nu, nv, hxu, hxv, mul_comm]
  rw [hcongr, ← hnu_norm, ← hnv_norm]
  exact real_inner_le_norm nu nv

private lemma integrable_invPermeability_inner {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X} {Ω : Set X}
    {θ : X → ℝ} {M : ℝ} (hθ_meas : AEStronglyMeasurable θ (μ.restrict Ω))
    (hθ_bdd : ∀ᵐ x ∂(μ.restrict Ω), |θ x| ≤ M) (u v : Lp E 2 (μ.restrict Ω)) :
    Integrable (fun x ↦ (logNormalPermeability θ x)⁻¹ * ⟪u x, v x⟫_ℝ) (μ.restrict Ω) := by
  have hinv_meas : AEStronglyMeasurable (fun x ↦ (logNormalPermeability θ x)⁻¹)
      (μ.restrict Ω) := by
    have hcomp : (fun x ↦ (logNormalPermeability θ x)⁻¹) = fun x ↦ Real.exp (-θ x) := by
      ext x; exact inv_logNormalPermeability θ x
    rw [hcomp]
    exact (Real.continuous_exp.comp continuous_neg).comp_aestronglyMeasurable hθ_meas
  have hinv_bdd : ∀ᵐ x ∂(μ.restrict Ω), ‖(logNormalPermeability θ x)⁻¹‖ ≤ Real.exp M := by
    filter_upwards [hθ_bdd] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (logNormalPermeability_pos θ x))]
    exact (inv_logNormalPermeability_bounds hx).2
  exact (MeasureTheory.L2.integrable_inner u v).bdd_mul hinv_meas hinv_bdd

private lemma abs_integral_invPermeability_inner_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X} {Ω : Set X}
    {θ : X → ℝ} {M : ℝ} (hθ_meas : AEStronglyMeasurable θ (μ.restrict Ω))
    (hθ_bdd : ∀ᵐ x ∂(μ.restrict Ω), |θ x| ≤ M) (u v : Lp E 2 (μ.restrict Ω)) :
    |∫ x in Ω, (logNormalPermeability θ x)⁻¹ * ⟪u x, v x⟫_ℝ ∂μ| ≤ Real.exp M * ‖u‖ * ‖v‖ := by
  have hint := integrable_invPermeability_inner hθ_meas hθ_bdd u v
  let hu : MemLp (fun x ↦ ‖u x‖) 2 (μ.restrict Ω) := (Lp.memLp u).norm
  let hv : MemLp (fun x ↦ ‖v x‖) 2 (μ.restrict Ω) := (Lp.memLp v).norm
  let nu : Lp ℝ 2 (μ.restrict Ω) := hu.toLp (fun y ↦ ‖u y‖)
  let nv : Lp ℝ 2 (μ.restrict Ω) := hv.toLp (fun y ↦ ‖v y‖)
  have hnorm_prod_int : Integrable (fun x ↦ ‖u x‖ * ‖v x‖) (μ.restrict Ω) := by
    have hcongr : (fun x ↦ ⟪nu x, nv x⟫_ℝ) =ᵐ[μ.restrict Ω] fun x ↦ ‖u x‖ * ‖v x‖ := by
      filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hxu hxv
      simp [nu, nv, hxu, hxv, mul_comm]
    exact (MeasureTheory.L2.integrable_inner nu nv).congr hcongr
  calc |∫ x in Ω, (logNormalPermeability θ x)⁻¹ * ⟪u x, v x⟫_ℝ ∂μ|
      = ‖∫ x in Ω, (logNormalPermeability θ x)⁻¹ * ⟪u x, v x⟫_ℝ ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in Ω, ‖(logNormalPermeability θ x)⁻¹ * ⟪u x, v x⟫_ℝ‖ ∂μ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ω, Real.exp M * (‖u x‖ * ‖v x‖) ∂μ := by
          refine integral_mono_ae hint.norm (hnorm_prod_int.const_mul (Real.exp M)) ?_
          filter_upwards [hθ_bdd] with x hx
          rw [norm_mul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (logNormalPermeability_pos θ x))]
          exact mul_le_mul (inv_logNormalPermeability_bounds hx).2 (norm_inner_le_norm _ _)
            (norm_nonneg _) (Real.exp_pos M).le
    _ = Real.exp M * ∫ x in Ω, ‖u x‖ * ‖v x‖ ∂μ := integral_const_mul _ _
    _ ≤ Real.exp M * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le_L2 u v) (Real.exp_pos M).le
    _ = Real.exp M * ‖u‖ * ‖v‖ := by ring

/-- Concrete permeability-weighted $L^2(\Omega, E)$ bilinear form
`(u, v) ↦ ∫ x in Ω, (logNormalPermeability θ x)⁻¹ * ⟪u x, v x⟫_ℝ ∂μ` on `Lp E 2 (μ.restrict Ω)`
for an a.e. bounded measurable log-permeability field `θ`. -/
def darcyMassFormL2 {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure X) (Ω : Set X) (θ : X → ℝ) (M : ℝ)
    (hθ_meas : AEStronglyMeasurable θ (μ.restrict Ω))
    (hθ_bdd : ∀ᵐ x ∂(μ.restrict Ω), |θ x| ≤ M) :
    Lp E 2 (μ.restrict Ω) →L[ℝ] Lp E 2 (μ.restrict Ω) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ∫ x in Ω, (logNormalPermeability θ x)⁻¹ * ⟪u x, v x⟫_ℝ ∂μ
          map_add' := fun v₁ v₂ ↦ by
            have h1 := integrable_invPermeability_inner hθ_meas hθ_bdd u v₁
            have h2 := integrable_invPermeability_inner hθ_meas hθ_bdd u v₂
            rw [← integral_add h1 h2]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_add v₁ v₂] with x hx
            change (logNormalPermeability θ x)⁻¹ *
                ⟪u x, ((v₁ + v₂ : Lp E 2 (μ.restrict Ω)) : X → E) x⟫_ℝ =
              (logNormalPermeability θ x)⁻¹ * ⟪u x, v₁ x⟫_ℝ +
                (logNormalPermeability θ x)⁻¹ * ⟪u x, v₂ x⟫_ℝ
            rw [hx, Pi.add_apply, inner_add_right, mul_add]
          map_smul' := fun c v ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul c v] with x hx
            change (logNormalPermeability θ x)⁻¹ *
                ⟪u x, ((c • v : Lp E 2 (μ.restrict Ω)) : X → E) x⟫_ℝ =
              c * ((logNormalPermeability θ x)⁻¹ * ⟪u x, v x⟫_ℝ)
            rw [hx, Pi.smul_apply, inner_smul_right]
            ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        have h1 := integrable_invPermeability_inner hθ_meas hθ_bdd u₁ v
        have h2 := integrable_invPermeability_inner hθ_meas hθ_bdd u₂ v
        change ∫ x in Ω, (logNormalPermeability θ x)⁻¹ *
            ⟪((u₁ + u₂ : Lp E 2 (μ.restrict Ω)) : X → E) x, v x⟫_ℝ ∂μ =
          (∫ x in Ω, (logNormalPermeability θ x)⁻¹ * ⟪u₁ x, v x⟫_ℝ ∂μ) +
            ∫ x in Ω, (logNormalPermeability θ x)⁻¹ * ⟪u₂ x, v x⟫_ℝ ∂μ
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u₁ u₂] with x hx
        rw [hx, Pi.add_apply, inner_add_left, mul_add]
      map_smul' := fun c u ↦ by
        ext v
        change ∫ x in Ω, (logNormalPermeability θ x)⁻¹ *
            ⟪((c • u : Lp E 2 (μ.restrict Ω)) : X → E) x, v x⟫_ℝ ∂μ =
          c * ∫ x in Ω, (logNormalPermeability θ x)⁻¹ * ⟪u x, v x⟫_ℝ ∂μ
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c u] with x hx
        rw [hx, Pi.smul_apply, real_inner_smul_left]
        ring }
    (Real.exp M)
    fun u v ↦ by
      rw [Real.norm_eq_abs]
      exact abs_integral_invPermeability_inner_le hθ_meas hθ_bdd u v

/-- Evaluation formula for `darcyMassFormL2`. -/
@[simp, grind =]
theorem darcyMassFormL2_apply {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure X) (Ω : Set X) (θ : X → ℝ) (M : ℝ)
    (hθ_meas : AEStronglyMeasurable θ (μ.restrict Ω))
    (hθ_bdd : ∀ᵐ x ∂(μ.restrict Ω), |θ x| ≤ M) (u v : Lp E 2 (μ.restrict Ω)) :
    darcyMassFormL2 μ Ω θ M hθ_meas hθ_bdd u v =
      ∫ x in Ω, (logNormalPermeability θ x)⁻¹ * ⟪u x, v x⟫_ℝ ∂μ := by rfl

/-- Symmetry of the permeability-weighted $L^2$ bilinear form `darcyMassFormL2`. -/
theorem darcyMassFormL2_symm {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure X) (Ω : Set X) (θ : X → ℝ) (M : ℝ)
    (hθ_meas : AEStronglyMeasurable θ (μ.restrict Ω))
    (hθ_bdd : ∀ᵐ x ∂(μ.restrict Ω), |θ x| ≤ M) (u v : Lp E 2 (μ.restrict Ω)) :
    darcyMassFormL2 μ Ω θ M hθ_meas hθ_bdd u v =
      darcyMassFormL2 μ Ω θ M hθ_meas hθ_bdd v u := by
  simp only [darcyMassFormL2_apply]
  congr 1; ext x; rw [real_inner_comm]

/-- Bilinear boundedness `|darcyMassFormL2 ... u v| ≤ exp M * ‖u‖ * ‖v‖` on
`Lp E 2 (μ.restrict Ω)`. -/
theorem abs_darcyMassFormL2_apply_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure X) (Ω : Set X) (θ : X → ℝ)
    (M : ℝ) (hθ_meas : AEStronglyMeasurable θ (μ.restrict Ω))
    (hθ_bdd : ∀ᵐ x ∂(μ.restrict Ω), |θ x| ≤ M) (u v : Lp E 2 (μ.restrict Ω)) :
    |darcyMassFormL2 μ Ω θ M hθ_meas hθ_bdd u v| ≤ Real.exp M * ‖u‖ * ‖v‖ := by
  rw [darcyMassFormL2_apply]
  exact abs_integral_invPermeability_inner_le hθ_meas hθ_bdd u v

/-- Global $L^2$-coercivity of `darcyMassFormL2` with constant `exp (-M) > 0`. -/
theorem darcyMassFormL2_coercive {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure X) (Ω : Set X) (θ : X → ℝ) (M : ℝ)
    (hθ_meas : AEStronglyMeasurable θ (μ.restrict Ω))
    (hθ_bdd : ∀ᵐ x ∂(μ.restrict Ω), |θ x| ≤ M) (v : Lp E 2 (μ.restrict Ω)) :
    Real.exp (-M) * ‖v‖ ^ 2 ≤ darcyMassFormL2 μ Ω θ M hθ_meas hθ_bdd v v := by
  rw [darcyMassFormL2_apply, ← real_inner_self_eq_norm_sq v,
    MeasureTheory.L2.inner_def, ← integral_const_mul]
  refine integral_mono_ae ((MeasureTheory.L2.integrable_inner v v).const_mul _)
    (integrable_invPermeability_inner hθ_meas hθ_bdd v v) ?_
  filter_upwards [hθ_bdd] with x hx
  exact mul_le_mul_of_nonneg_right (inv_logNormalPermeability_bounds hx).1
    (real_inner_self_nonneg (x := v x))

variable {R_h Θ_h : Type*} [NormedAddCommGroup R_h] [InnerProductSpace ℝ R_h] [CompleteSpace R_h]
  [NormedAddCommGroup Θ_h] [InnerProductSpace ℝ Θ_h] [CompleteSpace Θ_h]

omit [CompleteSpace R_h] [CompleteSpace Θ_h] in
/-- Weak mixed variational formulation of incompressible Darcy flow on `R_h × Θ_h`:
`a u_h v_h - divForm v_h p_h = f_rhs v_h` for all `v_h : R_h` and `divForm u_h q_h = 0` for all
`q_h : Θ_h`. -/
def IsWeakMixedDarcySolution (a : R_h →L[ℝ] R_h →L[ℝ] ℝ)
    (divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ) (f_rhs : StrongDual ℝ R_h) (up : R_h × Θ_h) : Prop :=
  (∀ v_h : R_h, a up.1 v_h - divForm v_h up.2 = f_rhs v_h) ∧ (∀ q_h : Θ_h, divForm up.1 q_h = 0)

omit [CompleteSpace R_h] [CompleteSpace Θ_h] in
/-- Definitional form of `IsWeakMixedDarcySolution`. -/
theorem isWeakMixedDarcySolution_def (a : R_h →L[ℝ] R_h →L[ℝ] ℝ)
    (divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ) (f_rhs : StrongDual ℝ R_h) (up : R_h × Θ_h) :
    IsWeakMixedDarcySolution a divForm f_rhs up =
      ((∀ v_h : R_h, a up.1 v_h - divForm v_h up.2 = f_rhs v_h) ∧
        (∀ q_h : Θ_h, divForm up.1 q_h = 0)) := by rfl

omit [CompleteSpace R_h] [CompleteSpace Θ_h] in
/-- Equivalence characterization of `IsWeakMixedDarcySolution`. -/
@[simp, grind =]
theorem isWeakMixedDarcySolution_iff {a : R_h →L[ℝ] R_h →L[ℝ] ℝ}
    {divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ} {f_rhs : StrongDual ℝ R_h} {up : R_h × Θ_h} :
    IsWeakMixedDarcySolution a divForm f_rhs up ↔
      (∀ v_h : R_h, a up.1 v_h - divForm v_h up.2 = f_rhs v_h) ∧
        (∀ q_h : Θ_h, divForm up.1 q_h = 0) := by rfl

omit [CompleteSpace R_h] [CompleteSpace Θ_h] in
private lemma neg_divForm_coercive {a : R_h →L[ℝ] R_h →L[ℝ] ℝ}
    {divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ} {α : ℝ} (ha : ∀ v ∈ divForm.ker, α * ‖v‖ ^ 2 ≤ a v v) :
    ∀ v ∈ (-divForm).ker, α * ‖v‖ ^ 2 ≤ a v v := by
  intro v hv
  apply ha v
  rw [LinearMap.mem_ker] at hv ⊢
  simpa using hv

omit [CompleteSpace R_h] [CompleteSpace Θ_h] in
private lemma neg_divForm_satisfiesInfSupWith {divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ} {β : ℝ}
    (hb : divForm.flip.SatisfiesInfSupWith β) : (-divForm).flip.SatisfiesInfSupWith β := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff] at hb ⊢
  refine ⟨hb.1, fun q ↦ ?_⟩
  have hflip : (-divForm).flip q = -(divForm.flip q) := by ext v; simp
  rw [hflip, norm_neg]
  exact hb.2 q

/-- **Existence and Uniqueness of the Weak Mixed Darcy Solution.** Under coercivity of `a` on
`divForm.ker` with constant `α > 0` and the LBB inf–sup condition
`divForm.flip.SatisfiesInfSupWith β`, there exists a unique `(u_h, p_h) : R_h × Θ_h` solving the
weak mixed Darcy system. -/
theorem existsUnique_weakMixedDarcySolution {a : R_h →L[ℝ] R_h →L[ℝ] ℝ}
    {divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ} {α β : ℝ} (hα : 0 < α)
    (ha : ∀ v ∈ divForm.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : divForm.flip.SatisfiesInfSupWith β) (f_rhs : StrongDual ℝ R_h) :
    ∃! up : R_h × Θ_h, IsWeakMixedDarcySolution a divForm f_rhs up := by
  have hequiv : ∀ up : R_h × Θ_h, IsWeakMixedDarcySolution a divForm f_rhs up ↔
      (∀ v : R_h, a up.1 v + (-divForm) v up.2 = f_rhs v) ∧
        (∀ q : Θ_h, (-divForm) up.1 q = (0 : StrongDual ℝ Θ_h) q) := by
    intro up; simp [IsWeakMixedDarcySolution, sub_eq_add_neg]
  simp_rw [hequiv]
  exact ContinuousLinearMap.existsUnique_saddlePoint hα (neg_divForm_coercive ha)
    (neg_divForm_satisfiesInfSupWith hb) f_rhs 0

/-- Unique velocity–pressure pair `(u_h, p_h) : R_h × Θ_h` solving the weak mixed Darcy
problem. -/
def weakMixedDarcySolution (a : R_h →L[ℝ] R_h →L[ℝ] ℝ) (divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ divForm.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : divForm.flip.SatisfiesInfSupWith β) (f_rhs : StrongDual ℝ R_h) : R_h × Θ_h :=
  (existsUnique_weakMixedDarcySolution hα ha hb f_rhs).choose

/-- Definitional form of `weakMixedDarcySolution`. -/
theorem weakMixedDarcySolution_def (a : R_h →L[ℝ] R_h →L[ℝ] ℝ) (divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ divForm.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : divForm.flip.SatisfiesInfSupWith β) (f_rhs : StrongDual ℝ R_h) :
    weakMixedDarcySolution a divForm hα ha hb f_rhs =
      (existsUnique_weakMixedDarcySolution hα ha hb f_rhs).choose := by rfl

/-- Velocity component `u_h : R_h` of `weakMixedDarcySolution`. -/
def weakMixedDarcyVelocity (a : R_h →L[ℝ] R_h →L[ℝ] ℝ) (divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ divForm.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : divForm.flip.SatisfiesInfSupWith β) (f_rhs : StrongDual ℝ R_h) : R_h :=
  (weakMixedDarcySolution a divForm hα ha hb f_rhs).1

/-- Definitional form of `weakMixedDarcyVelocity`. -/
theorem weakMixedDarcyVelocity_def (a : R_h →L[ℝ] R_h →L[ℝ] ℝ) (divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ divForm.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : divForm.flip.SatisfiesInfSupWith β) (f_rhs : StrongDual ℝ R_h) :
    weakMixedDarcyVelocity a divForm hα ha hb f_rhs =
      (weakMixedDarcySolution a divForm hα ha hb f_rhs).1 := by rfl

/-- Pressure component `p_h : Θ_h` of `weakMixedDarcySolution`. -/
def weakMixedDarcyPressure (a : R_h →L[ℝ] R_h →L[ℝ] ℝ) (divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ divForm.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : divForm.flip.SatisfiesInfSupWith β) (f_rhs : StrongDual ℝ R_h) : Θ_h :=
  (weakMixedDarcySolution a divForm hα ha hb f_rhs).2

/-- Definitional form of `weakMixedDarcyPressure`. -/
theorem weakMixedDarcyPressure_def (a : R_h →L[ℝ] R_h →L[ℝ] ℝ) (divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ divForm.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : divForm.flip.SatisfiesInfSupWith β) (f_rhs : StrongDual ℝ R_h) :
    weakMixedDarcyPressure a divForm hα ha hb f_rhs =
      (weakMixedDarcySolution a divForm hα ha hb f_rhs).2 := by rfl

/-- First projection of `weakMixedDarcySolution`. -/
@[simp, grind =]
theorem weakMixedDarcySolution_fst (a : R_h →L[ℝ] R_h →L[ℝ] ℝ) (divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ divForm.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : divForm.flip.SatisfiesInfSupWith β) (f_rhs : StrongDual ℝ R_h) :
    (weakMixedDarcySolution a divForm hα ha hb f_rhs).1 =
      weakMixedDarcyVelocity a divForm hα ha hb f_rhs := by rfl

/-- Second projection of `weakMixedDarcySolution`. -/
@[simp, grind =]
theorem weakMixedDarcySolution_snd (a : R_h →L[ℝ] R_h →L[ℝ] ℝ) (divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ divForm.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : divForm.flip.SatisfiesInfSupWith β) (f_rhs : StrongDual ℝ R_h) :
    (weakMixedDarcySolution a divForm hα ha hb f_rhs).2 =
      weakMixedDarcyPressure a divForm hα ha hb f_rhs := by rfl

/-- `weakMixedDarcySolution` satisfies the weak mixed Darcy variational system. -/
theorem isWeakMixedDarcySolution_weakMixedDarcySolution (a : R_h →L[ℝ] R_h →L[ℝ] ℝ)
    (divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ) {α β : ℝ} (hα : 0 < α)
    (ha : ∀ v ∈ divForm.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : divForm.flip.SatisfiesInfSupWith β) (f_rhs : StrongDual ℝ R_h) :
    IsWeakMixedDarcySolution a divForm f_rhs
      (weakMixedDarcySolution a divForm hα ha hb f_rhs) := by
  rw [weakMixedDarcySolution_def]
  exact (existsUnique_weakMixedDarcySolution hα ha hb f_rhs).choose_spec.1

/-- First weak Darcy variational equation: `a u_h v_h - divForm v_h p_h = f_rhs v_h`. -/
@[simp, grind =]
theorem weakMixedDarcyVelocity_eq (a : R_h →L[ℝ] R_h →L[ℝ] ℝ) (divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ divForm.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : divForm.flip.SatisfiesInfSupWith β) (f_rhs : StrongDual ℝ R_h) (v_h : R_h) :
    a (weakMixedDarcyVelocity a divForm hα ha hb f_rhs) v_h -
      divForm v_h (weakMixedDarcyPressure a divForm hα ha hb f_rhs) = f_rhs v_h :=
  (isWeakMixedDarcySolution_weakMixedDarcySolution a divForm hα ha hb f_rhs).1 v_h

/-- Second weak Darcy variational equation (weak incompressibility): `divForm u_h q_h = 0`. -/
@[simp, grind =]
theorem weakMixedDarcyConstraint_eq (a : R_h →L[ℝ] R_h →L[ℝ] ℝ)
    (divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ) {α β : ℝ} (hα : 0 < α)
    (ha : ∀ v ∈ divForm.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : divForm.flip.SatisfiesInfSupWith β) (f_rhs : StrongDual ℝ R_h) (q_h : Θ_h) :
    divForm (weakMixedDarcyVelocity a divForm hα ha hb f_rhs) q_h = 0 :=
  (isWeakMixedDarcySolution_weakMixedDarcySolution a divForm hα ha hb f_rhs).2 q_h

private lemma weakMixedDarcySolution_eq_brezziSolution (a : R_h →L[ℝ] R_h →L[ℝ] ℝ)
    (divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ) {α β : ℝ} (hα : 0 < α)
    (ha : ∀ v ∈ divForm.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : divForm.flip.SatisfiesInfSupWith β) (f_rhs : StrongDual ℝ R_h) :
    weakMixedDarcySolution a divForm hα ha hb f_rhs =
      ContinuousLinearMap.brezziSolution a (-divForm) hα (neg_divForm_coercive ha)
        (neg_divForm_satisfiesInfSupWith hb) f_rhs 0 := by
  obtain ⟨h1, h2⟩ := isWeakMixedDarcySolution_weakMixedDarcySolution a divForm hα ha hb f_rhs
  refine ContinuousLinearMap.eq_brezziSolution hα (neg_divForm_coercive ha)
    (neg_divForm_satisfiesInfSupWith hb) (fun v ↦ ?_) (fun q ↦ ?_)
  · simpa [sub_eq_add_neg] using h1 v
  · simp

/-- When `divForm` is represented by `divOp : R_h →L[ℝ] Θ_h` via `⟪divOp v_h, q_h⟫_ℝ`, the weak
Darcy velocity is exactly divergence-free (`divOp u_h = 0`). -/
theorem weakMixedDarcyVelocity_divOp_eq_zero (a : R_h →L[ℝ] R_h →L[ℝ] ℝ)
    (divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ) {divOp : R_h →L[ℝ] Θ_h}
    (hdiv : ∀ (v_h : R_h) (q_h : Θ_h), divForm v_h q_h = ⟪divOp v_h, q_h⟫_ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ divForm.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : divForm.flip.SatisfiesInfSupWith β) (f_rhs : StrongDual ℝ R_h) :
    divOp (weakMixedDarcyVelocity a divForm hα ha hb f_rhs) = 0 := by
  let u_h := weakMixedDarcyVelocity a divForm hα ha hb f_rhs
  have h0 : ⟪divOp u_h, divOp u_h⟫_ℝ = 0 := by
    rw [← hdiv u_h (divOp u_h)]
    exact weakMixedDarcyConstraint_eq a divForm hα ha hb f_rhs (divOp u_h)
  exact inner_self_eq_zero.mp h0

/-- **Brezzi Primal Stability for Weak Mixed Darcy Velocity:** `‖u_h‖ ≤ (1 / α) * ‖f_rhs‖`. -/
theorem norm_weakMixedDarcyVelocity_le (a : R_h →L[ℝ] R_h →L[ℝ] ℝ)
    (divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ) {α β : ℝ} (hα : 0 < α)
    (ha : ∀ v ∈ divForm.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : divForm.flip.SatisfiesInfSupWith β) (f_rhs : StrongDual ℝ R_h) :
    ‖weakMixedDarcyVelocity a divForm hα ha hb f_rhs‖ ≤ (1 / α) * ‖f_rhs‖ := by
  have h := ContinuousLinearMap.norm_brezziPrimal_le a (-divForm) hα (neg_divForm_coercive ha)
    (neg_divForm_satisfiesInfSupWith hb) f_rhs 0
  rw [weakMixedDarcyVelocity_def, weakMixedDarcySolution_eq_brezziSolution]
  simpa using h

/-- **Log-Normal Permeability Velocity Stability Bound:** when `a` is coercive with constant
`exp (-M)`, the weak mixed Darcy velocity satisfies `‖u_h‖ ≤ exp M * ‖f_rhs‖`. -/
theorem norm_weakMixedDarcyVelocity_le_of_logNormalBound (a : R_h →L[ℝ] R_h →L[ℝ] ℝ)
    (divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ) {M β : ℝ}
    (ha : ∀ v : R_h, Real.exp (-M) * ‖v‖ ^ 2 ≤ a v v)
    (hb : divForm.flip.SatisfiesInfSupWith β) (f_rhs : StrongDual ℝ R_h) :
    ‖weakMixedDarcyVelocity a divForm (Real.exp_pos (-M)) (fun v _ ↦ ha v) hb f_rhs‖ ≤
      Real.exp M * ‖f_rhs‖ := by
  have h := norm_weakMixedDarcyVelocity_le a divForm (Real.exp_pos (-M)) (fun v _ ↦ ha v) hb f_rhs
  simpa [one_div, Real.exp_neg, inv_inv] using h

/-- **Brezzi Multiplier Stability for Weak Mixed Darcy Pressure:**
`‖p_h‖ ≤ (1 / β) * (1 + ‖a‖ / α) * ‖f_rhs‖`. -/
theorem norm_weakMixedDarcyPressure_le (a : R_h →L[ℝ] R_h →L[ℝ] ℝ)
    (divForm : R_h →L[ℝ] Θ_h →L[ℝ] ℝ) {α β : ℝ} (hα : 0 < α)
    (ha : ∀ v ∈ divForm.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : divForm.flip.SatisfiesInfSupWith β) (f_rhs : StrongDual ℝ R_h) :
    ‖weakMixedDarcyPressure a divForm hα ha hb f_rhs‖ ≤
      (1 / β) * (1 + ‖a‖ / α) * ‖f_rhs‖ := by
  have h := ContinuousLinearMap.norm_brezziMultiplier_le a (-divForm) hα (neg_divForm_coercive ha)
    (neg_divForm_satisfiesInfSupWith hb) f_rhs 0
  rw [weakMixedDarcyPressure_def, weakMixedDarcySolution_eq_brezziSolution]
  simpa using h

end WeakMixedDarcy

/-! ### 3. Discrete Darcy Saddle-Point Matrix System and Schur-Complement Solution -/

section DiscreteSaddleSystem

/-- Block 2×2 discrete Darcy saddle-point matrix `fromBlocks M_k B_hᵀ B_h 0` on `(ι ⊕ κ)`. -/
def darcySaddleMatrix {ι κ : Type*} (M_k : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks M_k B_hᵀ B_h 0

/-- Definitional form of `darcySaddleMatrix`. -/
theorem darcySaddleMatrix_def {ι κ : Type*} (M_k : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) :
    darcySaddleMatrix M_k B_h = Matrix.fromBlocks M_k B_hᵀ B_h 0 := by rfl

/-- Action of `darcySaddleMatrix` on a block vector `Sum.elim u_h p_h`. -/
@[simp, grind =]
theorem darcySaddleMatrix_mulVec_elim {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M_k : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) (u_h : ι → ℝ) (p_h : κ → ℝ) :
    darcySaddleMatrix M_k B_h *ᵥ Sum.elim u_h p_h =
      Sum.elim (M_k *ᵥ u_h + B_hᵀ *ᵥ p_h) (B_h *ᵥ u_h) := by
  simp [darcySaddleMatrix_def, Matrix.fromBlocks_mulVec]

/-- Equivalence between `darcySaddleMatrix M_k B_h *ᵥ Sum.elim u_h p_h = Sum.elim f_h 0` and the
coupled discrete Darcy equations `M_k *ᵥ u_h + B_hᵀ *ᵥ p_h = f_h` and `B_h *ᵥ u_h = 0`. -/
theorem darcySaddleMatrix_mulVec_eq_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M_k : Matrix ι ι ℝ} {B_h : Matrix κ ι ℝ} {u_h f_h : ι → ℝ} {p_h : κ → ℝ} :
    darcySaddleMatrix M_k B_h *ᵥ Sum.elim u_h p_h = Sum.elim f_h 0 ↔
      M_k *ᵥ u_h + B_hᵀ *ᵥ p_h = f_h ∧ B_h *ᵥ u_h = 0 := by
  rw [darcySaddleMatrix_mulVec_elim]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  · funext i; simpa using congr_fun h (Sum.inl i)
  · funext j; simpa using congr_fun h (Sum.inr j)

/-- Symmetric positive-definite pressure Schur-complement matrix `B_h * M_k⁻¹ * B_hᵀ`. -/
def darcySchurMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M_k : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) : Matrix κ κ ℝ :=
  B_h * M_k⁻¹ * B_hᵀ

/-- Definitional form of `darcySchurMatrix`. -/
theorem darcySchurMatrix_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M_k : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) :
    darcySchurMatrix M_k B_h = B_h * M_k⁻¹ * B_hᵀ := by rfl

/-- Matrix-vector action of `darcySchurMatrix`. -/
@[simp, grind =]
theorem darcySchurMatrix_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M_k : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) (p_h : κ → ℝ) :
    darcySchurMatrix M_k B_h *ᵥ p_h = B_h *ᵥ (M_k⁻¹ *ᵥ (B_hᵀ *ᵥ p_h)) := by
  simp [darcySchurMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Full row rank (surjectivity of `B_h.mulVec`) implies injectivity of `B_hᵀ.mulVec`. -/
theorem injective_transpose_mulVec_of_surjective_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B_h : Matrix κ ι ℝ} (hsurj : Function.Surjective B_h.mulVec) :
    Function.Injective B_hᵀ.mulVec := by
  intro q₁ q₂ hq
  have hdiff : B_hᵀ *ᵥ (q₁ - q₂) = 0 := by
    rw [Matrix.mulVec_sub, sub_eq_zero]; exact hq
  obtain ⟨v, hv⟩ := hsurj (q₁ - q₂)
  have hdot : (q₁ - q₂) ⬝ᵥ (q₁ - q₂) = 0 := by
    calc (q₁ - q₂) ⬝ᵥ (q₁ - q₂) = (q₁ - q₂) ⬝ᵥ (B_h *ᵥ v) := by rw [hv]
      _ = (q₁ - q₂) ᵥ* B_h ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
      _ = (B_hᵀ *ᵥ (q₁ - q₂)) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = 0 ⬝ᵥ v := by rw [hdiff]
      _ = 0 := zero_dotProduct v
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdot)

/-- Whenever `M_k` is positive definite and `B_hᵀ.mulVec` is injective, `darcySchurMatrix M_k B_h`
is positive definite. -/
theorem posDef_darcySchurMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {M_k : Matrix ι ι ℝ} {B_h : Matrix κ ι ℝ}
    (hM : M_k.PosDef) (hB : Function.Injective B_hᵀ.mulVec) :
    (darcySchurMatrix M_k B_h).PosDef := by
  have hpd := hM.inv.conjTranspose_mul_mul_same hB
  simpa [darcySchurMatrix_def, conjTranspose_eq_transpose_of_trivial] using hpd

/-- Positive definiteness of `darcySchurMatrix` when `M_k` is positive definite and `B_h.mulVec`
is surjective. -/
theorem posDef_darcySchurMatrix_of_surjective {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Finite κ] {M_k : Matrix ι ι ℝ} {B_h : Matrix κ ι ℝ}
    (hM : M_k.PosDef) (hB : Function.Surjective B_h.mulVec) :
    (darcySchurMatrix M_k B_h).PosDef := by
  let _ := Fintype.ofFinite κ
  exact posDef_darcySchurMatrix hM (injective_transpose_mulVec_of_surjective_mulVec hB)

/-- For an invertible mass matrix `M_k`, `darcySaddleMatrix M_k B_h` is invertible if and only if
its Schur complement `darcySchurMatrix M_k B_h` is invertible. -/
theorem isUnit_darcySaddleMatrix_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M_k : Matrix ι ι ℝ} (hM : IsUnit M_k) (B_h : Matrix κ ι ℝ) :
    IsUnit (darcySaddleMatrix M_k B_h) ↔ IsUnit (darcySchurMatrix M_k B_h) := by
  let _ : Invertible M_k := hM.invertible
  rw [darcySaddleMatrix_def, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁,
    Matrix.invOf_eq_nonsing_inv, zero_sub, ← darcySchurMatrix_def]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨-u, by simp [Units.val_neg, hu]⟩,
    fun ⟨u, hu⟩ ↦ ⟨-u, by simp [Units.val_neg, hu]⟩⟩

/-- **Invertibility of the Discrete Darcy Saddle-Point Matrix.** When `M_k` is positive definite
and `B_hᵀ.mulVec` is injective, `darcySaddleMatrix M_k B_h` is a unit. -/
theorem isUnit_darcySaddleMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M_k : Matrix ι ι ℝ} {B_h : Matrix κ ι ℝ}
    (hM : M_k.PosDef) (hB : Function.Injective B_hᵀ.mulVec) :
    IsUnit (darcySaddleMatrix M_k B_h) :=
  (isUnit_darcySaddleMatrix_iff hM.isUnit B_h).mpr (posDef_darcySchurMatrix hM hB).isUnit

/-- Closed-form Schur-complement discrete Darcy pressure vector
`(B_h * M_k⁻¹ * B_hᵀ)⁻¹ *ᵥ (B_h *ᵥ (M_k⁻¹ *ᵥ f_h))`. -/
def darcyDiscretePressure {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M_k : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) (f_h : ι → ℝ) : κ → ℝ :=
  (darcySchurMatrix M_k B_h)⁻¹ *ᵥ (B_h *ᵥ (M_k⁻¹ *ᵥ f_h))

/-- Unapplied definitional form of `darcyDiscretePressure`. -/
theorem darcyDiscretePressure_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M_k : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) :
    darcyDiscretePressure M_k B_h =
      fun f_h ↦ (darcySchurMatrix M_k B_h)⁻¹ *ᵥ (B_h *ᵥ (M_k⁻¹ *ᵥ f_h)) := by rfl

/-- Coordinate evaluation of `darcyDiscretePressure`. -/
@[simp, grind =]
theorem darcyDiscretePressure_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M_k : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ)
    (f_h : ι → ℝ) (j : κ) :
    darcyDiscretePressure M_k B_h f_h j =
      ((darcySchurMatrix M_k B_h)⁻¹ *ᵥ (B_h *ᵥ (M_k⁻¹ *ᵥ f_h))) j := by rfl

/-- Closed-form discrete Darcy velocity vector
`M_k⁻¹ *ᵥ (f_h - B_hᵀ *ᵥ darcyDiscretePressure M_k B_h f_h)`. -/
def darcyDiscreteVelocity {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M_k : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) (f_h : ι → ℝ) : ι → ℝ :=
  M_k⁻¹ *ᵥ (f_h - B_hᵀ *ᵥ darcyDiscretePressure M_k B_h f_h)

/-- Unapplied definitional form of `darcyDiscreteVelocity`. -/
theorem darcyDiscreteVelocity_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M_k : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) :
    darcyDiscreteVelocity M_k B_h =
      fun f_h ↦ M_k⁻¹ *ᵥ (f_h - B_hᵀ *ᵥ darcyDiscretePressure M_k B_h f_h) := by rfl

/-- Coordinate evaluation of `darcyDiscreteVelocity`. -/
@[simp, grind =]
theorem darcyDiscreteVelocity_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M_k : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ)
    (f_h : ι → ℝ) (i : ι) :
    darcyDiscreteVelocity M_k B_h f_h i =
      (M_k⁻¹ *ᵥ (f_h - B_hᵀ *ᵥ darcyDiscretePressure M_k B_h f_h)) i := by rfl

/-- **Exact Schur-Complement Verification:** `(darcyDiscreteVelocity, darcyDiscretePressure)`
solves the discrete Darcy saddle-point matrix system. -/
theorem darcySaddleMatrix_mulVec_discreteSolution {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M_k : Matrix ι ι ℝ} {B_h : Matrix κ ι ℝ}
    (hM : M_k.PosDef) (hB : Function.Injective B_hᵀ.mulVec) (f_h : ι → ℝ) :
    darcySaddleMatrix M_k B_h *ᵥ
      Sum.elim (darcyDiscreteVelocity M_k B_h f_h) (darcyDiscretePressure M_k B_h f_h) =
        Sum.elim f_h 0 := by
  have hMdet : IsUnit M_k.det := (Matrix.isUnit_iff_isUnit_det M_k).mp hM.isUnit
  have hSdet : IsUnit (darcySchurMatrix M_k B_h).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_darcySchurMatrix hM hB).isUnit
  rw [darcySaddleMatrix_mulVec_eq_iff]
  let p_h := darcyDiscretePressure M_k B_h f_h
  refine ⟨?_, ?_⟩
  · change M_k *ᵥ (M_k⁻¹ *ᵥ (f_h - B_hᵀ *ᵥ p_h)) + B_hᵀ *ᵥ p_h = f_h
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M_k hMdet, Matrix.one_mulVec, sub_add_cancel]
  · let rhs : κ → ℝ := B_h *ᵥ (M_k⁻¹ *ᵥ f_h)
    change B_h *ᵥ (M_k⁻¹ *ᵥ (f_h - B_hᵀ *ᵥ ((darcySchurMatrix M_k B_h)⁻¹ *ᵥ rhs))) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, ← darcySchurMatrix_mulVec,
      Matrix.mulVec_mulVec rhs, Matrix.mul_nonsing_inv _ hSdet, Matrix.one_mulVec, sub_self]

/-- **Unique Solvability of the Discrete Darcy Saddle-Point System:** for positive-definite `M_k`
and injective `B_hᵀ.mulVec`, `(darcyDiscreteVelocity, darcyDiscretePressure)` is the unique
solution pair `(u_h, p_h)` of the block saddle-point system. -/
theorem existsUnique_darcySaddleSolution {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M_k : Matrix ι ι ℝ} {B_h : Matrix κ ι ℝ}
    (hM : M_k.PosDef) (hB : Function.Injective B_hᵀ.mulVec) (f_h : ι → ℝ) :
    ∃! up : (ι → ℝ) × (κ → ℝ),
      darcySaddleMatrix M_k B_h *ᵥ Sum.elim up.1 up.2 = Sum.elim f_h 0 := by
  classical
  refine ⟨(darcyDiscreteVelocity M_k B_h f_h, darcyDiscretePressure M_k B_h f_h),
    darcySaddleMatrix_mulVec_discreteSolution hM hB f_h, fun up hup ↦ ?_⟩
  have hinj := Matrix.mulVec_injective_of_isUnit (isUnit_darcySaddleMatrix hM hB)
  have heq := hinj (hup.trans (darcySaddleMatrix_mulVec_discreteSolution hM hB f_h).symm)
  refine Prod.ext ?_ ?_
  · funext i; simpa using congr_fun heq (Sum.inl i)
  · funext j; simpa using congr_fun heq (Sum.inr j)

end DiscreteSaddleSystem

/-! ### 4. Forward Composition, Gaussian Likelihood, Hexahedral Mesh Hierarchy, and Witness -/

section ForwardLikelihoodAndHierarchy

/-- Multilevel parameter-to-observable forward model composition `ℱ_ℓ := 𝒟_ℓ ∘ 𝒮_ℓ`, combining a
random-field sampler `S_level : Z → T` with a PDE forward map `D_level : T → Y`. -/
def forwardMap {Z T Y : Type*} (S_level : Z → T) (D_level : T → Y) : Z → Y := D_level ∘ S_level

/-- Unapplied definitional form of `forwardMap`. -/
theorem forwardMap_def {Z T Y : Type*} (S_level : Z → T) (D_level : T → Y) :
    forwardMap S_level D_level = D_level ∘ S_level := by rfl

/-- Pointwise evaluation of `forwardMap`. -/
@[simp, grind =]
theorem forwardMap_apply {Z T Y : Type*} (S_level : Z → T) (D_level : T → Y) (ζ : Z) :
    forwardMap S_level D_level ζ = D_level (S_level ζ) := by rfl

/-- Measurability of `forwardMap` under measurable factors `S_level` and `D_level`. -/
@[fun_prop]
theorem measurable_forwardMap {Z T Y : Type*} [MeasurableSpace Z] [MeasurableSpace T]
    [MeasurableSpace Y] {S_level : Z → T} {D_level : T → Y}
    (hS : Measurable S_level) (hD : Measurable D_level) :
    Measurable (forwardMap S_level D_level) := by
  rw [forwardMap_def]
  exact hD.comp hS

/-- Quadratic Gaussian observation misfit potential `‖y - y_obs‖ ^ 2 / (2 * σ_η ^ 2)`. -/
def gaussianMisfitPotential {Y : Type*} [SeminormedAddCommGroup Y]
    (y_obs : Y) (σ_η : ℝ) (y : Y) : ℝ :=
  ‖y - y_obs‖ ^ 2 / (2 * σ_η ^ 2)

/-- Unapplied definitional form of `gaussianMisfitPotential`. -/
theorem gaussianMisfitPotential_def {Y : Type*} [SeminormedAddCommGroup Y]
    (y_obs : Y) (σ_η : ℝ) :
    gaussianMisfitPotential y_obs σ_η = fun y ↦ ‖y - y_obs‖ ^ 2 / (2 * σ_η ^ 2) := by rfl

/-- Pointwise evaluation of `gaussianMisfitPotential`. -/
@[simp, grind =]
theorem gaussianMisfitPotential_apply {Y : Type*} [SeminormedAddCommGroup Y]
    (y_obs : Y) (σ_η : ℝ) (y : Y) :
    gaussianMisfitPotential y_obs σ_η y = ‖y - y_obs‖ ^ 2 / (2 * σ_η ^ 2) := by rfl

/-- Nonnegativity of `gaussianMisfitPotential`. -/
theorem gaussianMisfitPotential_nonneg {Y : Type*} [SeminormedAddCommGroup Y]
    (y_obs : Y) (σ_η : ℝ) (y : Y) :
    0 ≤ gaussianMisfitPotential y_obs σ_η y := by
  rw [gaussianMisfitPotential_apply]
  positivity

/-- Continuity of `gaussianMisfitPotential` on `Y`. -/
@[fun_prop]
theorem continuous_gaussianMisfitPotential {Y : Type*} [SeminormedAddCommGroup Y]
    (y_obs : Y) (σ_η : ℝ) :
    Continuous (gaussianMisfitPotential y_obs σ_η) := by
  rw [gaussianMisfitPotential_def]
  fun_prop

/-- Unnormalized `ℝ≥0∞`-valued Gaussian observation likelihood
`ENNReal.ofReal (exp (-‖F ζ - y_obs‖ ^ 2 / (2 * σ_η ^ 2)))`. -/
def gaussianObsLikelihood {Z Y : Type*} [SeminormedAddCommGroup Y]
    (F : Z → Y) (y_obs : Y) (σ_η : ℝ) (ζ : Z) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-gaussianMisfitPotential y_obs σ_η (F ζ)))

/-- Unapplied definitional form of `gaussianObsLikelihood`. -/
theorem gaussianObsLikelihood_def {Z Y : Type*} [SeminormedAddCommGroup Y]
    (F : Z → Y) (y_obs : Y) (σ_η : ℝ) :
    gaussianObsLikelihood F y_obs σ_η =
      fun ζ ↦ ENNReal.ofReal (Real.exp (-gaussianMisfitPotential y_obs σ_η (F ζ))) := by rfl

/-- Pointwise evaluation of `gaussianObsLikelihood`. -/
@[simp, grind =]
theorem gaussianObsLikelihood_apply {Z Y : Type*} [SeminormedAddCommGroup Y]
    (F : Z → Y) (y_obs : Y) (σ_η : ℝ) (ζ : Z) :
    gaussianObsLikelihood F y_obs σ_η ζ =
      ENNReal.ofReal (Real.exp (-gaussianMisfitPotential y_obs σ_η (F ζ))) := by rfl

/-- Strict positivity of `gaussianObsLikelihood` everywhere on the parameter space. -/
theorem gaussianObsLikelihood_pos {Z Y : Type*} [SeminormedAddCommGroup Y]
    (F : Z → Y) (y_obs : Y) (σ_η : ℝ) (ζ : Z) :
    0 < gaussianObsLikelihood F y_obs σ_η ζ := by
  rw [gaussianObsLikelihood_apply]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

/-- `gaussianObsLikelihood` is everywhere finite (`≠ ⊤`). -/
theorem gaussianObsLikelihood_ne_top {Z Y : Type*} [SeminormedAddCommGroup Y]
    (F : Z → Y) (y_obs : Y) (σ_η : ℝ) (ζ : Z) :
    gaussianObsLikelihood F y_obs σ_η ζ ≠ ⊤ := by
  rw [gaussianObsLikelihood_apply]
  exact ENNReal.ofReal_ne_top

/-- `gaussianObsLikelihood` is bounded above by `1`. -/
theorem gaussianObsLikelihood_le_one {Z Y : Type*} [SeminormedAddCommGroup Y]
    (F : Z → Y) (y_obs : Y) (σ_η : ℝ) (ζ : Z) :
    gaussianObsLikelihood F y_obs σ_η ζ ≤ 1 := by
  rw [gaussianObsLikelihood_apply, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (gaussianMisfitPotential_nonneg y_obs σ_η (F ζ))))

/-- Real projection of `gaussianObsLikelihood`. -/
theorem toReal_gaussianObsLikelihood {Z Y : Type*} [SeminormedAddCommGroup Y]
    (F : Z → Y) (y_obs : Y) (σ_η : ℝ) (ζ : Z) :
    (gaussianObsLikelihood F y_obs σ_η ζ).toReal =
      Real.exp (-gaussianMisfitPotential y_obs σ_η (F ζ)) := by
  rw [gaussianObsLikelihood_apply, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Measurability of `gaussianObsLikelihood` whenever the forward map `F : Z → Y` is
measurable. -/
@[fun_prop]
theorem measurable_gaussianObsLikelihood {Z Y : Type*} [MeasurableSpace Z]
    [SeminormedAddCommGroup Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {F : Z → Y} (hF : Measurable F) (y_obs : Y) (σ_η : ℝ) :
    Measurable (gaussianObsLikelihood F y_obs σ_η) := by
  rw [gaussianObsLikelihood_def]
  exact ((Real.continuous_exp.comp
    (continuous_gaussianMisfitPotential y_obs σ_η).neg).measurable.comp hF).ennreal_ofReal

/-- **Proportionality Bridge to `TauCeti.Probability.multivariateGaussianPDF`.** On
`EuclideanSpace ℝ (Fin m)` with noise standard deviation `σ_η > 0`, the normalized multivariate
Gaussian observation density with mean `y_obs` and isotropic covariance `(σ_η ^ 2) • 1` equals
`(2 * π * σ_η ^ 2) ^ (-m / 2)` times `gaussianObsLikelihood`. -/
theorem multivariateGaussianPDF_eq_mul_gaussianObsLikelihood {Z : Type*} {m : ℕ}
    (F : Z → EuclideanSpace ℝ (Fin m)) (y_obs : EuclideanSpace ℝ (Fin m))
    {σ_η : ℝ} (hσ : 0 < σ_η) (ζ : Z) :
    TauCeti.Probability.multivariateGaussianPDF y_obs
        ((σ_η ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) (F ζ) =
      ENNReal.ofReal ((2 * Real.pi * σ_η ^ 2) ^ (-(m : ℝ) / 2)) *
        gaussianObsLikelihood F y_obs σ_η ζ := by
  have hσ2 : 0 < σ_η ^ 2 := sq_pos_of_pos hσ
  have hinv : ((σ_η ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ =
      (σ_η ^ 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hσ2.ne', one_smul]
  have hdet_rpow : ((σ_η ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)).det ^ (-(1 : ℝ) / 2) =
      (σ_η ^ 2) ^ (-(m : ℝ) / 2) := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      ← Real.rpow_natCast (σ_η ^ 2) m, ← Real.rpow_mul hσ2.le]
    congr 1; ring
  have hconst : (2 * Real.pi) ^ (-(m : ℝ) / 2) * (σ_η ^ 2) ^ (-(m : ℝ) / 2) =
      (2 * Real.pi * σ_η ^ 2) ^ (-(m : ℝ) / 2) :=
    (Real.mul_rpow (by positivity) hσ2.le).symm
  have hone : (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin (F ζ - y_obs) = F ζ - y_obs := by
    ext i
    simp
  have hquad : -⟪F ζ - y_obs,
        ((σ_η ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹.toEuclideanLin (F ζ - y_obs)⟫_ℝ / 2 =
      -gaussianMisfitPotential y_obs σ_η (F ζ) := by
    rw [hinv, map_smul, LinearMap.smul_apply, hone,
      inner_smul_right, real_inner_self_eq_norm_sq, gaussianMisfitPotential_apply]
    ring
  rw [TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, hdet_rpow, hconst, hquad, gaussianObsLikelihood_apply,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]

/-- **Surrogate Likelihood Convergence:** for noise standard deviation `σ_η > 0`, whenever
surrogate forward evaluations `F_approx k ζ` converge to `F ζ`, the corresponding unnormalized
Gaussian likelihoods converge to `gaussianObsLikelihood F y_obs σ_η ζ`. -/
theorem tendsto_gaussianObsLikelihood {ι Z Y : Type*} [SeminormedAddCommGroup Y]
    {l : Filter ι} {F_approx : ι → Z → Y} {F : Z → Y} (y_obs : Y) {σ_η : ℝ} (hσ : 0 < σ_η) {ζ : Z}
    (hF : Tendsto (fun k ↦ F_approx k ζ) l (𝓝 (F ζ))) :
    Tendsto (fun k ↦ gaussianObsLikelihood (F_approx k) y_obs σ_η ζ) l
      (𝓝 (gaussianObsLikelihood F y_obs σ_η ζ)) := by
  have hden_ne : 2 * σ_η ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hcont : Continuous (fun y : Y ↦
      ENNReal.ofReal (Real.exp (-‖y - y_obs‖ ^ 2 / (2 * σ_η ^ 2)))) :=
    ENNReal.continuous_ofReal.comp (by fun_prop (disch := exact hden_ne))
  have heq : (fun k ↦ gaussianObsLikelihood (F_approx k) y_obs σ_η ζ) =
      (fun y : Y ↦ ENNReal.ofReal (Real.exp (-‖y - y_obs‖ ^ 2 / (2 * σ_η ^ 2)))) ∘
        fun k ↦ F_approx k ζ := by
    ext k
    rw [Function.comp_apply, gaussianObsLikelihood_apply, gaussianMisfitPotential_apply, neg_div]
  have hlim : gaussianObsLikelihood F y_obs σ_η ζ =
      ENNReal.ofReal (Real.exp (-‖F ζ - y_obs‖ ^ 2 / (2 * σ_η ^ 2))) := by
    rw [gaussianObsLikelihood_apply, gaussianMisfitPotential_apply, neg_div]
  rw [heq, hlim]
  exact hcont.continuousAt.tendsto.comp hF

/-- Element count `(16 * 2 ^ ℓ) ^ 3` of the three-dimensional structured hexahedral unit-cube mesh
at multigrid level `ℓ`, starting from `16` elements per coordinate direction on level `0` with
uniform refinement factor `2`. -/
def hexahedralMeshElementCount (ℓ : ℕ) : ℕ := (16 * 2 ^ ℓ) ^ 3

/-- Unapplied definitional form of `hexahedralMeshElementCount`. -/
theorem hexahedralMeshElementCount_def :
    hexahedralMeshElementCount = fun ℓ ↦ (16 * 2 ^ ℓ) ^ 3 := by rfl

/-- Evaluation of `hexahedralMeshElementCount` at refinement level `ℓ`. -/
@[simp, grind =]
theorem hexahedralMeshElementCount_apply (ℓ : ℕ) :
    hexahedralMeshElementCount ℓ = (16 * 2 ^ ℓ) ^ 3 := by rfl

/-- Uniform three-dimensional octree mesh refinement multiplies the hexahedral element count by
`8` at each level. -/
theorem hexahedralMeshElementCount_succ (ℓ : ℕ) :
    hexahedralMeshElementCount (ℓ + 1) = 8 * hexahedralMeshElementCount ℓ := by
  simp only [hexahedralMeshElementCount_apply, pow_succ]
  ring

/-- Exact element counts on the four-level MLMCMC mesh hierarchy (`ℓ = 0, 1, 2, 3`) and the fine
synthetic-observation reference mesh (`ℓ = 4`). -/
theorem hexahedralMeshElementCount_hierarchy :
    hexahedralMeshElementCount 0 = 4096 ∧
      hexahedralMeshElementCount 1 = 32768 ∧
      hexahedralMeshElementCount 2 = 262144 ∧
      hexahedralMeshElementCount 3 = 2097152 ∧
      hexahedralMeshElementCount 4 = 16777216 := by
  simp only [hexahedralMeshElementCount_apply]
  norm_num

/-! ### 5. Concrete Non-Vacuity Witness for Mixed Darcy Flow -/

/-- Spatially inhomogeneous two-DOF log-permeability witness `![0, log 2]`, inducing inverse
permeabilities `1` and `1 / 2`. -/
def darcyWitnessTheta : Fin 2 → ℝ := ![0, Real.log 2]

/-- Unapplied definitional form of `darcyWitnessTheta`. -/
theorem darcyWitnessTheta_def : darcyWitnessTheta = ![0, Real.log 2] := by rfl

/-- Coordinate evaluation of `darcyWitnessTheta`. -/
@[simp, grind =]
theorem darcyWitnessTheta_apply (i : Fin 2) :
    darcyWitnessTheta i = (![0, Real.log 2] : Fin 2 → ℝ) i := by rfl

/-- Permeability-weighted 2×2 diagonal mass matrix `diag(1, 1/2)` induced by
`darcyWitnessTheta`. -/
def darcyWitnessMassMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i ↦ (logNormalPermeability darcyWitnessTheta i)⁻¹

/-- Definitional form of `darcyWitnessMassMatrix`. -/
theorem darcyWitnessMassMatrix_def :
    darcyWitnessMassMatrix =
      Matrix.diagonal fun i ↦ (logNormalPermeability darcyWitnessTheta i)⁻¹ := by rfl

/-- Entry evaluation of `darcyWitnessMassMatrix`. -/
@[simp, grind =]
theorem darcyWitnessMassMatrix_apply (i j : Fin 2) :
    darcyWitnessMassMatrix i j =
      Matrix.diagonal (fun k ↦ (logNormalPermeability darcyWitnessTheta k)⁻¹) i j := by rfl

/-- Concrete 1×2 discrete divergence matrix `[1, -1]` enforcing flux conservation
`u 0 - u 1 = 0`. -/
def darcyWitnessDivMatrix : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, -1]]

/-- Definitional form of `darcyWitnessDivMatrix`. -/
theorem darcyWitnessDivMatrix_def : darcyWitnessDivMatrix = Matrix.of ![![1, -1]] := by rfl

/-- Entry evaluation of `darcyWitnessDivMatrix`. -/
@[simp, grind =]
theorem darcyWitnessDivMatrix_apply (i : Fin 1) (j : Fin 2) :
    darcyWitnessDivMatrix i j = (![![1, -1]] : Fin 1 → Fin 2 → ℝ) i j := by rfl

/-- Concrete discrete forcing vector `![3, 0]`. -/
def darcyWitnessForcing : Fin 2 → ℝ := ![3, 0]

/-- Definitional form of `darcyWitnessForcing`. -/
theorem darcyWitnessForcing_def : darcyWitnessForcing = ![3, 0] := by rfl

/-- Coordinate evaluation of `darcyWitnessForcing`. -/
@[simp, grind =]
theorem darcyWitnessForcing_apply (i : Fin 2) :
    darcyWitnessForcing i = (![3, 0] : Fin 2 → ℝ) i := by rfl

/-- Continuous bilinear mass form `(u, v) ↦ u 0 * v 0 + (1 / 2) * (u 1 * v 1)` on
`EuclideanSpace ℝ (Fin 2)` matching `darcyWitnessMassMatrix`. -/
def darcyWitnessMassForm :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
    ((1 / 2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

/-- Definitional form of `darcyWitnessMassForm`. -/
theorem darcyWitnessMassForm_def :
    darcyWitnessMassForm =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        ((1 / 2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by rfl

/-- Coordinate evaluation of `darcyWitnessMassForm`. -/
@[simp, grind =]
theorem darcyWitnessMassForm_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    darcyWitnessMassForm u v = u 0 * v 0 + (1 / 2) * (u 1 * v 1) := by
  simp [darcyWitnessMassForm_def]
  ring

/-- Continuous bilinear divergence form `(v, q) ↦ (v 0 - v 1) * q` on
`EuclideanSpace ℝ (Fin 2) × ℝ` matching `darcyWitnessDivMatrix`. -/
def darcyWitnessDivForm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
    EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ContinuousLinearMap.id ℝ ℝ)

/-- Definitional form of `darcyWitnessDivForm`. -/
theorem darcyWitnessDivForm_def :
    darcyWitnessDivForm =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ContinuousLinearMap.id ℝ ℝ) := by rfl

/-- Coordinate evaluation of `darcyWitnessDivForm`. -/
@[simp, grind =]
theorem darcyWitnessDivForm_apply (v : EuclideanSpace ℝ (Fin 2)) (q : ℝ) :
    darcyWitnessDivForm v q = (v 0 - v 1) * q := by
  simp [darcyWitnessDivForm_def, mul_comm]

/-- **Joint Non-Vacuity Theorem:** the concrete spatially varying log-normal Darcy system
simultaneously satisfies positive definiteness of `darcyWitnessMassMatrix`, surjectivity of
`darcyWitnessDivMatrix.mulVec`, positive definiteness of the pressure Schur complement, global and
kernel coercivity of `darcyWitnessMassForm` with constant `1 / 2`, the Brezzi LBB inf–sup
condition with constant `1`, unique discrete velocity `![2, 2]` and pressure `![1]`, and strictly
positive boundary mass-flux QoI equal to `2`. -/
theorem darcyWitness_nonvacuity :
    darcyWitnessMassMatrix.PosDef ∧
      Function.Surjective darcyWitnessDivMatrix.mulVec ∧
      (darcySchurMatrix darcyWitnessMassMatrix darcyWitnessDivMatrix).PosDef ∧
      IsUnit (darcySaddleMatrix darcyWitnessMassMatrix darcyWitnessDivMatrix) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ darcyWitnessMassForm v v) ∧
      darcyWitnessDivForm.flip.SatisfiesInfSupWith 1 ∧
      darcyDiscreteVelocity darcyWitnessMassMatrix darcyWitnessDivMatrix darcyWitnessForcing =
        ![2, 2] ∧
      darcyDiscretePressure darcyWitnessMassMatrix darcyWitnessDivMatrix darcyWitnessForcing =
        ![1] ∧
      boundaryMassFlux (Measure.dirac (1 : Fin 2)) {1} (fun _ ↦ (1 : ℝ))
        (darcyDiscreteVelocity darcyWitnessMassMatrix darcyWitnessDivMatrix darcyWitnessForcing) =
          2 := by
  have hM : darcyWitnessMassMatrix.PosDef := by
    rw [darcyWitnessMassMatrix_def, Matrix.posDef_diagonal_iff]
    intro i
    exact inv_pos.mpr (logNormalPermeability_pos darcyWitnessTheta i)
  have hsurj : Function.Surjective darcyWitnessDivMatrix.mulVec := by
    intro q
    refine ⟨![q 0, 0], ?_⟩
    ext i; fin_cases i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hS : (darcySchurMatrix darcyWitnessMassMatrix darcyWitnessDivMatrix).PosDef :=
    posDef_darcySchurMatrix_of_surjective hM hsurj
  have hU : IsUnit (darcySaddleMatrix darcyWitnessMassMatrix darcyWitnessDivMatrix) :=
    isUnit_darcySaddleMatrix hM (injective_transpose_mulVec_of_surjective_mulVec hsurj)
  have hcoercive : ∀ v : EuclideanSpace ℝ (Fin 2),
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ darcyWitnessMassForm v v := by
    intro v
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, darcyWitnessMassForm_apply]
    change (1 / 2 : ℝ) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ≤ v 0 * v 0 + (1 / 2) * (v 1 * v 1)
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v 0)]
  have hinfsup : darcyWitnessDivForm.flip.SatisfiesInfSupWith 1 := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨zero_lt_one, fun q ↦ ?_⟩
    rw [one_mul]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        change ‖e₀ 0‖ ^ 2 + ‖e₀ 1‖ ^ 2 = 1
        simp [e₀]
      nlinarith [norm_nonneg e₀, sq_nonneg (‖e₀‖ - 1)]
    calc ‖q‖ = ‖darcyWitnessDivForm.flip q e₀‖ := by simp [e₀]
      _ ≤ ‖darcyWitnessDivForm.flip q‖ * ‖e₀‖ := (darcyWitnessDivForm.flip q).le_opNorm e₀
      _ = ‖darcyWitnessDivForm.flip q‖ := by rw [he₀_norm, mul_one]
  have hsol_eq : (darcyDiscreteVelocity darcyWitnessMassMatrix darcyWitnessDivMatrix
        darcyWitnessForcing,
      darcyDiscretePressure darcyWitnessMassMatrix darcyWitnessDivMatrix darcyWitnessForcing) =
        (![2, 2], ![1]) := by
    have hu_check : darcySaddleMatrix darcyWitnessMassMatrix darcyWitnessDivMatrix *ᵥ
        Sum.elim (![2, 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) =
          Sum.elim darcyWitnessForcing 0 := by
      rw [darcySaddleMatrix_mulVec_eq_iff]
      refine ⟨?_, ?_⟩
      · ext i; fin_cases i
        · norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.exp_log two_pos]
      · ext j; fin_cases j
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hex := existsUnique_darcySaddleSolution hM
      (injective_transpose_mulVec_of_surjective_mulVec hsurj) darcyWitnessForcing
    exact hex.unique (darcySaddleMatrix_mulVec_discreteSolution hM
      (injective_transpose_mulVec_of_surjective_mulVec hsurj) darcyWitnessForcing) hu_check
  have hvel : darcyDiscreteVelocity darcyWitnessMassMatrix darcyWitnessDivMatrix
      darcyWitnessForcing = ![2, 2] := congr_arg Prod.fst hsol_eq
  have hpres : darcyDiscretePressure darcyWitnessMassMatrix darcyWitnessDivMatrix
      darcyWitnessForcing = ![1] := congr_arg Prod.snd hsol_eq
  have hflux : boundaryMassFlux (Measure.dirac (1 : Fin 2)) {1} (fun _ ↦ (1 : ℝ))
      (darcyDiscreteVelocity darcyWitnessMassMatrix darcyWitnessDivMatrix darcyWitnessForcing) =
        2 := by
    rw [hvel, boundaryMassFlux_const_of_eqOn (Measure.dirac (1 : Fin 2))
      (measurableSet_singleton (1 : Fin 2))]
    · simp
    · simp
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      simp
  exact ⟨hM, hsurj, hS, hU, hcoercive, hinfsup, hvel, hpres, hflux⟩

end ForwardLikelihoodAndHierarchy

end Papers.arxiv_2405_11179

end
