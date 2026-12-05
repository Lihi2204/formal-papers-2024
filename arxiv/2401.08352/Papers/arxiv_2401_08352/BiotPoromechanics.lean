module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Zabegaev, Eirik Keilegavlen, Einar
   Iversen, Inga Berre, "Automated solver selection for simulation of multiphysics processes in
   porous media", arXiv:2401.08352, https://arxiv.org/abs/2401.08352v1, DOI:
   https://doi.org/10.1016/j.cma.2024.117031. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.BiotPoroelasticity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Linear Biot Poromechanics, Block Schur Preconditioning, and Mandel Parameters

Lean 4 formalization under standard Lean axioms of the poromechanical model problem, block
Jacobian Schur-complement preconditioning, Fixed-Stress stabilization bounds, and Appendix A
Mandel benchmark parameters from Yury Zabegaev, Eirik Keilegavlen, Einar Iversen, and Inga Berre,
*Automated solver selection for simulation of multiphysics processes in porous media*
(`arXiv:2401.08352`).

## Main declarations

- **Boundary partition, tensor Darcy law, and quasi-static linear Biot PDEs**:
  `SolverSelection.IsBoundaryPartition`, `SolverSelection.isBoundaryPartition_Ioo_zero_one`,
  `SolverSelection.tensorDarcyVelocity`,
  `SolverSelection.tensorDarcyVelocity_smul_one_eq_darcyVelocity`,
  `SolverSelection.biotPorosity`, `SolverSelection.IsBiotPoromechanicsSolution`,
  `SolverSelection.divMatrix_biotStressField_eq_zero_iff`,
  `SolverSelection.IsBiotPoromechanicsSolution.divMatrix_hookeStressField_eq`,
  `SolverSelection.IsBiotPoromechanicsSolution.isotropic_mass_balance`,
  `SolverSelection.exists_nontrivial_biotPoromechanicsSolution_fin_two`.
- **Block Jacobian $LDU$ factorization and upper-triangular Schur preconditioning**:
  `SolverSelection.biotSchurComplement`, `SolverSelection.biotBlockL`,
  `SolverSelection.biotBlockD`, `SolverSelection.biotBlockU`,
  `SolverSelection.blockUpperTriInv`, `SolverSelection.fromBlocks_eq_biotBlockLDU`,
  `SolverSelection.det_fromBlocks_eq_mul_det_biotSchurComplement`,
  `SolverSelection.isUnit_fromBlocks_iff_isUnit_biotSchurComplement`,
  `SolverSelection.biotBlockD_mul_biotBlockU`,
  `SolverSelection.inv_biotBlockU_mul_inv_biotBlockD`,
  `SolverSelection.fromBlocks_zero₂₁_mul_blockUpperTriInv`,
  `SolverSelection.blockUpperTriInv_mul_fromBlocks_zero₂₁`,
  `SolverSelection.fromBlocks_mul_blockUpperTriInv_eq_biotBlockL`,
  `SolverSelection.sq_fromBlocks_mul_blockUpperTriInv_sub_one_eq_zero`.
- **Fixed-Stress Schur approximation, Storvik stabilization bounds, and Mandel benchmark**:
  `SolverSelection.fixedStressDiagTerm`, `SolverSelection.fixedStressSchur`,
  `SolverSelection.isSymm_fixedStressSchur`, `SolverSelection.posDef_fixedStressSchur`,
  `SolverSelection.isUnit_fixedStressSchur`, `SolverSelection.fixedStressLMin`,
  `SolverSelection.fixedStressLPhys`, `SolverSelection.fixedStressLMin_nonneg`,
  `SolverSelection.two_mul_fixedStressLMin_le_fixedStressLPhys`,
  `SolverSelection.fixedStressLMin_le_fixedStressLPhys`,
  `SolverSelection.fixedStressLMin_pos`,
  `SolverSelection.fixedStressLMin_lt_fixedStressLPhys`,
  `SolverSelection.fixedStressUnscale`,
  `SolverSelection.mandelDim`, `SolverSelection.mandelMuR`, `SolverSelection.mandelLambda`,
  `SolverSelection.mandelInvM`, `SolverSelection.mandelPerm`, `SolverSelection.mandelBiotCoeff`,
  `SolverSelection.mandelFluidDensity`, `SolverSelection.mandelViscosity`,
  `SolverSelection.mandelDt`, `SolverSelection.mandelSteps`,
  `SolverSelection.mandel_fixedStressLMin_pos`,
  `SolverSelection.mandel_fixedStressLMin_lt_fixedStressLPhys`,
  `SolverSelection.mandel_fixedStressLPhys_eq_mul_fixedStressLMin`,
  `SolverSelection.mandel_fixedStressUnscale_opt_eq`,
  `SolverSelection.mandel_fixedStressUnscale_opt_mem_Ioo`,
  `SolverSelection.mandel_fixedStress_preconditioner_invertible`.

## Source correspondence

- `3.1_physics_new.tex`:
  -  (line 9): `SolverSelection.IsBoundaryPartition`,
    `SolverSelection.isBoundaryPartition_Ioo_zero_one`.
  - , ,  (lines 14–54):
    `SolverSelection.tensorDarcyVelocity`,
    `SolverSelection.tensorDarcyVelocity_smul_one_eq_darcyVelocity`,
    `SolverSelection.biotPorosity`, `SolverSelection.IsBiotPoromechanicsSolution`,
    `SolverSelection.divMatrix_biotStressField_eq_zero_iff`,
    `SolverSelection.IsBiotPoromechanicsSolution.divMatrix_hookeStressField_eq`,
    `SolverSelection.IsBiotPoromechanicsSolution.isotropic_mass_balance`,
    `SolverSelection.exists_nontrivial_biotPoromechanicsSolution_fin_two`.
  -  (lines 60–110):
    `SolverSelection.biotSchurComplement`, `SolverSelection.biotBlockL`,
    `SolverSelection.biotBlockD`, `SolverSelection.biotBlockU`,
    `SolverSelection.blockUpperTriInv`, `SolverSelection.fromBlocks_eq_biotBlockLDU`,
    `SolverSelection.inv_biotBlockU_mul_inv_biotBlockD`,
    `SolverSelection.fromBlocks_mul_blockUpperTriInv_eq_biotBlockL`,
    `SolverSelection.sq_fromBlocks_mul_blockUpperTriInv_sub_one_eq_zero`,
    `SolverSelection.fixedStressDiagTerm`, `SolverSelection.fixedStressSchur`,
    `SolverSelection.posDef_fixedStressSchur`, `SolverSelection.fixedStressLMin`,
    `SolverSelection.fixedStressLPhys`, `SolverSelection.fixedStressLMin_lt_fixedStressLPhys`.
- `6_appendix.tex`,  (lines 3–13) and
  `4.2_experiments.tex`,
  (lines 48–59):
  `SolverSelection.mandelDim`, `SolverSelection.mandelMuR`, `SolverSelection.mandelLambda`,
  `SolverSelection.mandelInvM`, `SolverSelection.mandelPerm`, `SolverSelection.mandelBiotCoeff`,
  `SolverSelection.mandelFluidDensity`, `SolverSelection.mandelViscosity`,
  `SolverSelection.mandelDt`, `SolverSelection.mandelSteps`,
  `SolverSelection.fixedStressUnscale`,
  `SolverSelection.mandel_fixedStressLPhys_eq_mul_fixedStressLMin`,
  `SolverSelection.mandel_fixedStressUnscale_opt_eq`,
  `SolverSelection.mandel_fixedStressUnscale_opt_mem_Ioo`,
  `SolverSelection.mandel_fixedStress_preconditioner_invertible`.

## Formalization Notes

- In `3.1_physics_new.tex` line 9, $\Omega \in \mathbb{R}^d$ is a minor typographical notation for
  subset inclusion $\Omega \subseteq \mathbb{R}^d$, formalized via
  `Ω : Set (EuclideanSpace ℝ (Fin d))`.
-/

@[expose] public section

namespace SolverSelection

open ContinuousLinearMap Laplacian Matrix Set PaperLib.Analysis.PDE
open scoped Matrix Topology

/-! ### 1. Continuum Quasi-Static Linear Biot PDEs and Constitutive Laws -/

section BoundaryPartition

/-- Partition of the topological boundary $\partial \Omega$ of a domain $\Omega$ into disjoint
Neumann and Dirichlet boundary subsets $\Gamma_N$ and $\Gamma_D$. -/
def IsBoundaryPartition {X : Type*} [TopologicalSpace X] (Ω ΓN ΓD : Set X) : Prop :=
  frontier Ω = ΓN ∪ ΓD ∧ Disjoint ΓN ΓD

theorem isBoundaryPartition_def {X : Type*} [TopologicalSpace X] (Ω ΓN ΓD : Set X) :
    IsBoundaryPartition Ω ΓN ΓD = (frontier Ω = ΓN ∪ ΓD ∧ Disjoint ΓN ΓD) := rfl

@[simp, grind =]
theorem isBoundaryPartition_iff {X : Type*} [TopologicalSpace X] {Ω ΓN ΓD : Set X} :
    IsBoundaryPartition Ω ΓN ΓD ↔ frontier Ω = ΓN ∪ ΓD ∧ Disjoint ΓN ΓD := Iff.rfl

/-- Symmetry of boundary partitions under swapping the Neumann and Dirichlet subsets. -/
theorem IsBoundaryPartition.symm {X : Type*} [TopologicalSpace X] {Ω ΓN ΓD : Set X}
    (h : IsBoundaryPartition Ω ΓN ΓD) : IsBoundaryPartition Ω ΓD ΓN :=
  ⟨by rw [Set.union_comm, ← h.1], h.2.symm⟩

/-- Equivalence of `IsBoundaryPartition` under swapping the two boundary subsets. -/
theorem isBoundaryPartition_comm {X : Type*} [TopologicalSpace X] {Ω ΓN ΓD : Set X} :
    IsBoundaryPartition Ω ΓN ΓD ↔ IsBoundaryPartition Ω ΓD ΓN :=
  ⟨IsBoundaryPartition.symm, IsBoundaryPartition.symm⟩

/-- Every topological frontier admits the trivial boundary partition with empty Neumann part. -/
theorem isBoundaryPartition_empty_left {X : Type*} [TopologicalSpace X] (Ω : Set X) :
    IsBoundaryPartition Ω ∅ (frontier Ω) :=
  ⟨(Set.empty_union _).symm, Set.empty_disjoint _⟩

/-- Every topological frontier admits the trivial boundary partition with empty Dirichlet part. -/
theorem isBoundaryPartition_empty_right {X : Type*} [TopologicalSpace X] (Ω : Set X) :
    IsBoundaryPartition Ω (frontier Ω) ∅ :=
  (isBoundaryPartition_empty_left Ω).symm

/-- Non-degenerate boundary partition of the open unit interval $(0, 1) \subset \mathbb{R}$ into
singleton Neumann and Dirichlet endpoints $\{0\}$ and $\{1\}$. -/
theorem isBoundaryPartition_Ioo_zero_one :
    IsBoundaryPartition (Set.Ioo (0 : ℝ) 1) {(0 : ℝ)} {(1 : ℝ)} := by
  refine ⟨?_, Set.disjoint_singleton.mpr zero_ne_one⟩
  rw [frontier_Ioo zero_lt_one]
  ext x
  simp [or_comm]

end BoundaryPartition

section ContinuumConstitutive

variable {d : ℕ}

/-- Tensor-permeability Darcy seepage velocity
$q(p)(x) = -(1 / \mu_f)\, K \nabla p(x)$ on $\mathbb{R}^d$. -/
noncomputable def tensorDarcyVelocity (K : Matrix (Fin d) (Fin d) ℝ) (μf : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -(1 / μf) • Matrix.toEuclideanLin K (spatialGrad p x)

theorem tensorDarcyVelocity_def (K : Matrix (Fin d) (Fin d) ℝ) (μf : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tensorDarcyVelocity K μf p x =
      -(1 / μf) • Matrix.toEuclideanLin K (spatialGrad p x) := rfl

@[simp, grind =]
theorem tensorDarcyVelocity_apply (K : Matrix (Fin d) (Fin d) ℝ) (μf : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    tensorDarcyVelocity K μf p x i =
      -(1 / μf) * ∑ j : Fin d, K i j * partialDeriv j p x := by
  rw [tensorDarcyVelocity_def, PiLp.smul_apply, smul_eq_mul]
  congr 1

@[simp, grind =]
theorem tensorDarcyVelocity_zero_left (μf : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorDarcyVelocity (0 : Matrix (Fin d) (Fin d) ℝ) μf p x = 0 := by
  ext i; simp

@[simp]
theorem tensorDarcyVelocity_const (K : Matrix (Fin d) (Fin d) ℝ) (μf c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorDarcyVelocity K μf (fun _ ↦ c) x = 0 := by
  ext i; simp

/-- Adding a constant hydrostatic shift to the pressure field leaves `tensorDarcyVelocity`
unchanged at every differentiability point. -/
theorem tensorDarcyVelocity_add_const (K : Matrix (Fin d) (Fin d) ℝ) (μf c : ℝ)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : DifferentiableAt ℝ p x) :
    tensorDarcyVelocity K μf (fun y ↦ p y + c) x = tensorDarcyVelocity K μf p x := by
  ext i
  simp only [tensorDarcyVelocity_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialDeriv_add j hp (differentiableAt_const c), partialDeriv_const, add_zero]

/-- Additivity of `tensorDarcyVelocity` in the pressure field at a common differentiability
point. -/
theorem tensorDarcyVelocity_add (K : Matrix (Fin d) (Fin d) ℝ) (μf : ℝ)
    {p q : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    tensorDarcyVelocity K μf (fun y ↦ p y + q y) x =
      tensorDarcyVelocity K μf p x + tensorDarcyVelocity K μf q x := by
  ext i
  simp only [tensorDarcyVelocity_apply, PiLp.add_apply]
  have hsum : ∑ j : Fin d, K i j * partialDeriv j (fun y ↦ p y + q y) x =
      (∑ j : Fin d, K i j * partialDeriv j p x) +
        ∑ j : Fin d, K i j * partialDeriv j q x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [partialDeriv_add j hp hq, mul_add]
  rw [hsum]; ring

/-- Homogeneous linearity of `tensorDarcyVelocity` with respect to scalar multiplication of the
pressure field. -/
theorem tensorDarcyVelocity_smul (K : Matrix (Fin d) (Fin d) ℝ) (μf c : ℝ)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : DifferentiableAt ℝ p x) :
    tensorDarcyVelocity K μf (fun y ↦ c * p y) x = c • tensorDarcyVelocity K μf p x := by
  ext i
  simp only [tensorDarcyVelocity_apply, PiLp.smul_apply, smul_eq_mul]
  have hsmul : (fun y ↦ c * p y) = fun y ↦ c • p y := rfl
  have hsum : ∑ j : Fin d, K i j * partialDeriv j (fun y ↦ c * p y) x =
      c * ∑ j : Fin d, K i j * partialDeriv j p x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsmul, partialDeriv_const_smul j c hp, smul_eq_mul]; ring
  rw [hsum]; ring

/-- For an isotropic permeability tensor $K = \kappa I$, `tensorDarcyVelocity` coincides with
`Elasticity.darcyVelocity`. -/
@[simp, grind =]
theorem tensorDarcyVelocity_smul_one_eq_darcyVelocity (κ μf : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tensorDarcyVelocity (κ • (1 : Matrix (Fin d) (Fin d) ℝ)) μf p x =
      Elasticity.darcyVelocity κ μf p x := by
  ext i
  rw [tensorDarcyVelocity_apply, Elasticity.darcyVelocity_apply, Elasticity.hydraulicMobility_def]
  have hsum : ∑ j : Fin d, (κ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j * partialDeriv j p x =
      κ * partialDeriv i p x := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]; ring

/-- Linearized Biot porosity field $\phi(p, u)(x) = m^{-1} p(x) + b\, \mathrm{div}\, u(x)$ from
specific storage $m^{-1}$ and Biot coefficient $b$. -/
noncomputable def biotPorosity (invM b : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  invM * p x + b * spatialDiv u x

theorem biotPorosity_def (invM b : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    biotPorosity invM b p u x = invM * p x + b * spatialDiv u x := rfl

/-- Linearized Biot porosity vanishes at zero pressure and zero displacement. -/
@[grind =]
theorem biotPorosity_zero (invM b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    biotPorosity invM b (0 : EuclideanSpace ℝ (Fin d) → ℝ)
      (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
  rw [biotPorosity_def, Pi.zero_apply, mul_zero, zero_add, spatialDiv_apply]; simp

@[simp, grind =]
theorem biotPorosity_zero_left (invM b : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    biotPorosity invM b (0 : EuclideanSpace ℝ (Fin d) → ℝ) u x = b * spatialDiv u x := by
  rw [biotPorosity_def, Pi.zero_apply, mul_zero, zero_add]

@[simp, grind =]
theorem biotPorosity_zero_right (invM b : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    biotPorosity invM b p (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x =
      invM * p x := by
  rw [biotPorosity_def, spatialDiv_apply]; simp

/-- Additivity of `biotPorosity` in `(p, u)` at a common differentiability point of the
displacements. -/
theorem biotPorosity_add (invM b : ℝ)
    {p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x) :
    biotPorosity invM b (p₁ + p₂) (u₁ + u₂) x =
      biotPorosity invM b p₁ u₁ x + biotPorosity invM b p₂ u₂ x := by
  have hdiv : spatialDiv (u₁ + u₂) x = spatialDiv u₁ x + spatialDiv u₂ x := by
    rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ partialDeriv_add i
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu₁)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu₂)
  rw [biotPorosity_def, biotPorosity_def, biotPorosity_def, Pi.add_apply, hdiv]; ring

/-- Scalar homogeneity of `biotPorosity` in `(p, u)` at a differentiability point of the
displacement. -/
theorem biotPorosity_smul (invM b c : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    biotPorosity invM b (c • p) (c • u) x = c * biotPorosity invM b p u x := by
  have hdiv : spatialDiv (c • u) x = c * spatialDiv u x := by
    rw [spatialDiv_apply, spatialDiv_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : DifferentiableAt ℝ (fun y ↦ u y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu
    simpa only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul] using partialDeriv_const_smul i c hi
  rw [biotPorosity_def, biotPorosity_def, Pi.smul_apply, smul_eq_mul, hdiv]; ring

/-- Pointwise quasi-static linear Biot poromechanics solution predicate on
$\Omega \times [0, t_{\mathrm{end}}]$, combining differentiability guards with momentum balance
$\mathrm{div}\, \sigma(u, p) = 0$ and fluid mass conservation
$\rho\, \partial_t \phi(p, u) + \rho\, \mathrm{div}\, q(p) = f$. -/
def IsBiotPoromechanicsSolution (lam μr b invM ρ μf tEnd : ℝ)
    (K : Matrix (Fin d) (Fin d) ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ tEnd ∧ μf ≠ 0 ∧
    ∀ t ∈ Set.Icc 0 tEnd, ∀ x ∈ Ω,
      DifferentiableAt ℝ (u t) x ∧
      (∀ i j : Fin d,
        DifferentiableAt ℝ (fun y ↦ Elasticity.hookeStressField lam μr (u t) y i j) x) ∧
      DifferentiableAt ℝ (p t) x ∧
      DifferentiableAt ℝ (fun s ↦ biotPorosity invM b (p s) (u s) x) t ∧
      (∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ tensorDarcyVelocity K μf (p t) y i) x) ∧
      divMatrix (Elasticity.biotStressField lam μr b (u t) (p t)) x = 0 ∧
      ρ * deriv (fun s ↦ biotPorosity invM b (p s) (u s) x) t +
        ρ * spatialDiv (tensorDarcyVelocity K μf (p t)) x = f t x

theorem isBiotPoromechanicsSolution_def (lam μr b invM ρ μf tEnd : ℝ)
    (K : Matrix (Fin d) (Fin d) ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsBiotPoromechanicsSolution lam μr b invM ρ μf tEnd K Ω u p f =
      (0 ≤ tEnd ∧ μf ≠ 0 ∧
        ∀ t ∈ Set.Icc 0 tEnd, ∀ x ∈ Ω,
          DifferentiableAt ℝ (u t) x ∧
          (∀ i j : Fin d,
            DifferentiableAt ℝ (fun y ↦ Elasticity.hookeStressField lam μr (u t) y i j) x) ∧
          DifferentiableAt ℝ (p t) x ∧
          DifferentiableAt ℝ (fun s ↦ biotPorosity invM b (p s) (u s) x) t ∧
          (∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ tensorDarcyVelocity K μf (p t) y i) x) ∧
          divMatrix (Elasticity.biotStressField lam μr b (u t) (p t)) x = 0 ∧
          ρ * deriv (fun s ↦ biotPorosity invM b (p s) (u s) x) t +
            ρ * spatialDiv (tensorDarcyVelocity K μf (p t)) x = f t x) := rfl

@[simp, grind =]
theorem isBiotPoromechanicsSolution_iff {lam μr b invM ρ μf tEnd : ℝ}
    {K : Matrix (Fin d) (Fin d) ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsBiotPoromechanicsSolution lam μr b invM ρ μf tEnd K Ω u p f ↔
      0 ≤ tEnd ∧ μf ≠ 0 ∧
        ∀ t ∈ Set.Icc 0 tEnd, ∀ x ∈ Ω,
          DifferentiableAt ℝ (u t) x ∧
          (∀ i j : Fin d,
            DifferentiableAt ℝ (fun y ↦ Elasticity.hookeStressField lam μr (u t) y i j) x) ∧
          DifferentiableAt ℝ (p t) x ∧
          DifferentiableAt ℝ (fun s ↦ biotPorosity invM b (p s) (u s) x) t ∧
          (∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ tensorDarcyVelocity K μf (p t) y i) x) ∧
          divMatrix (Elasticity.biotStressField lam μr b (u t) (p t)) x = 0 ∧
          ρ * deriv (fun s ↦ biotPorosity invM b (p s) (u s) x) t +
            ρ * spatialDiv (tensorDarcyVelocity K μf (p t)) x = f t x := Iff.rfl

/-- Domain monotonicity of `IsBiotPoromechanicsSolution`. -/
theorem IsBiotPoromechanicsSolution.mono_domain
    {lam μr b invM ρ μf tEnd : ℝ} {K : Matrix (Fin d) (Fin d) ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsBiotPoromechanicsSolution lam μr b invM ρ μf tEnd K Ω₂ u p f)
    (hsub : Ω₁ ⊆ Ω₂) :
    IsBiotPoromechanicsSolution lam μr b invM ρ μf tEnd K Ω₁ u p f :=
  ⟨hsol.1, hsol.2.1, fun t ht x hx ↦ hsol.2.2 t ht x (hsub hx)⟩

/-- Pointwise Navier–Biot force-balance equivalence: vanishing divergence of the Biot total stress
is equivalent to $\mathrm{div}\, \sigma_{\mathrm{el}}(u) = b \nabla p$. -/
theorem divMatrix_biotStressField_eq_zero_iff (lam μr b : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ Elasticity.hookeStressField lam μr u y i j) x)
    (hp : DifferentiableAt ℝ p x) :
    divMatrix (Elasticity.biotStressField lam μr b u p) x = 0 ↔
      divMatrix (Elasticity.hookeStressField lam μr u) x = b • spatialGrad p x := by
  rw [Elasticity.divMatrix_biotStressField lam μr b hu hp, sub_eq_zero]

/-- Every solution of the quasi-static Biot system satisfies the Navier–Biot effective-stress
balance $\mathrm{div}\, \sigma_{\mathrm{el}}(u(t))(x) = b \nabla p(t)(x)$ on
$\Omega \times [0, t_{\mathrm{end}}]$. -/
theorem IsBiotPoromechanicsSolution.divMatrix_hookeStressField_eq
    {lam μr b invM ρ μf tEnd : ℝ} {K : Matrix (Fin d) (Fin d) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsBiotPoromechanicsSolution lam μr b invM ρ μf tEnd K Ω u p f)
    {t : ℝ} (ht : t ∈ Set.Icc 0 tEnd) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    divMatrix (Elasticity.hookeStressField lam μr (u t)) x = b • spatialGrad (p t) x := by
  obtain ⟨_, hσ, hp, _, _, hfb, _⟩ := hsol.2.2 t ht x hx
  exact (divMatrix_biotStressField_eq_zero_iff lam μr b hσ hp).mp hfb

/-- For isotropic permeability $K = \kappa I$ and $C^2$ spatial pressure $p(t)$ at $x \in \Omega$,
the Biot mass conservation law reduces to the pressure-diffusion equation
$\rho\, \partial_t \phi(p, u) - \rho (\kappa / \mu_f) \Delta p = f$. -/
theorem IsBiotPoromechanicsSolution.isotropic_mass_balance
    {lam μr b invM ρ μf κ tEnd : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsBiotPoromechanicsSolution lam μr b invM ρ μf tEnd
      (κ • (1 : Matrix (Fin d) (Fin d) ℝ)) Ω u p f)
    {t : ℝ} (ht : t ∈ Set.Icc 0 tEnd) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    (hp₂ : ContDiffAt ℝ 2 (p t) x) :
    ρ * deriv (fun s ↦ biotPorosity invM b (p s) (u s) x) t -
      ρ * Elasticity.hydraulicMobility κ μf * Δ (p t) x = f t x := by
  obtain ⟨_, _, _, _, _, _, hmass⟩ := hsol.2.2 t ht x hx
  have hvel : tensorDarcyVelocity (κ • (1 : Matrix (Fin d) (Fin d) ℝ)) μf (p t) =
      Elasticity.darcyVelocity κ μf (p t) :=
    funext fun y ↦ tensorDarcyVelocity_smul_one_eq_darcyVelocity κ μf (p t) y
  rw [hvel, Elasticity.spatialDiv_darcyVelocity κ μf hp₂] at hmass
  linarith

end ContinuumConstitutive

/-! ### 2. Block Jacobian $LDU$ Factorization, Schur Complement, and Preconditioning -/

section BlockPreconditioning

/-- Schur complement $S_A = C - B_2 A^{-1} B_1$ of a $2 \times 2$ block Jacobian matrix with
respect to its top-left block $A$. -/
noncomputable def biotSchurComplement {m n R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (B₁ : Matrix m n R) (B₂ : Matrix n m R) (C : Matrix n n R) :
    Matrix n n R :=
  C - B₂ * A⁻¹ * B₁

theorem biotSchurComplement_def {m n R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (B₁ : Matrix m n R) (B₂ : Matrix n m R) (C : Matrix n n R) :
    biotSchurComplement A B₁ B₂ C = C - B₂ * A⁻¹ * B₁ := rfl

@[simp, grind =]
theorem biotSchurComplement_zero_B₁ {m n R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (B₂ : Matrix n m R) (C : Matrix n n R) :
    biotSchurComplement A 0 B₂ C = C := by
  rw [biotSchurComplement_def, Matrix.mul_zero, sub_zero]

@[simp, grind =]
theorem biotSchurComplement_zero_B₂ {m n R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (B₁ : Matrix m n R) (C : Matrix n n R) :
    biotSchurComplement A B₁ 0 C = C := by
  rw [biotSchurComplement_def, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

/-- Unit lower-triangular block factor $L = \begin{bmatrix} I & 0 \\ B_2 A^{-1} & I \end{bmatrix}$
in the block $LDU$ decomposition. -/
noncomputable def biotBlockL {m n R : Type*} [Fintype m] [DecidableEq m] [DecidableEq n]
    [CommRing R] (A : Matrix m m R) (B₂ : Matrix n m R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.fromBlocks 1 0 (B₂ * A⁻¹) 1

theorem biotBlockL_def {m n R : Type*} [Fintype m] [DecidableEq m] [DecidableEq n] [CommRing R]
    (A : Matrix m m R) (B₂ : Matrix n m R) :
    biotBlockL A B₂ = Matrix.fromBlocks 1 0 (B₂ * A⁻¹) 1 := rfl

/-- Block-diagonal factor $D = \begin{bmatrix} A & 0 \\ 0 & S \end{bmatrix}$ in the block $LDU$
decomposition. -/
noncomputable def biotBlockD {m n R : Type*} [CommRing R]
    (A : Matrix m m R) (S : Matrix n n R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.fromBlocks A 0 0 S

theorem biotBlockD_def {m n R : Type*} [CommRing R]
    (A : Matrix m m R) (S : Matrix n n R) :
    biotBlockD A S = Matrix.fromBlocks A 0 0 S := rfl

/-- Unit upper-triangular block factor $U = \begin{bmatrix} I & A^{-1} B_1 \\ 0 & I \end{bmatrix}$
in the block $LDU$ decomposition. -/
noncomputable def biotBlockU {m n R : Type*} [Fintype m] [DecidableEq m] [DecidableEq n]
    [CommRing R] (A : Matrix m m R) (B₁ : Matrix m n R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.fromBlocks 1 (A⁻¹ * B₁) 0 1

theorem biotBlockU_def {m n R : Type*} [Fintype m] [DecidableEq m] [DecidableEq n] [CommRing R]
    (A : Matrix m m R) (B₁ : Matrix m n R) :
    biotBlockU A B₁ = Matrix.fromBlocks 1 (A⁻¹ * B₁) 0 1 := rfl

/-- Block upper-triangular inverse preconditioner
$\begin{bmatrix} A^{-1} & -A^{-1} B_1 S^{-1} \\ 0 & S^{-1} \end{bmatrix}$. -/
noncomputable def blockUpperTriInv {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [CommRing R]
    (A : Matrix m m R) (B₁ : Matrix m n R) (S : Matrix n n R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.fromBlocks A⁻¹ (-(A⁻¹ * B₁ * S⁻¹)) 0 S⁻¹

theorem blockUpperTriInv_def {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [CommRing R]
    (A : Matrix m m R) (B₁ : Matrix m n R) (S : Matrix n n R) :
    blockUpperTriInv A B₁ S = Matrix.fromBlocks A⁻¹ (-(A⁻¹ * B₁ * S⁻¹)) 0 S⁻¹ := rfl

section BlockIdentities

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]

private lemma mul_inv_of_isUnit {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k R} (hM : IsUnit M) : M * M⁻¹ = 1 := by
  cases hM.nonempty_invertible
  rw [← invOf_eq_nonsing_inv, mul_invOf_self]

private lemma inv_mul_of_isUnit {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k R} (hM : IsUnit M) : M⁻¹ * M = 1 := by
  cases hM.nonempty_invertible
  rw [← invOf_eq_nonsing_inv, invOf_mul_self]

/-- Product of the block-diagonal and unit upper-triangular $LDU$ factors equals the block
upper-triangular matrix $\begin{bmatrix} A & B_1 \\ 0 & S \end{bmatrix}$ whenever $A$ is a unit. -/
theorem biotBlockD_mul_biotBlockU {A : Matrix m m R} (hA : IsUnit A)
    (B₁ : Matrix m n R) (S : Matrix n n R) :
    biotBlockD A S * biotBlockU A B₁ = Matrix.fromBlocks A B₁ 0 S := by
  rw [biotBlockD_def, biotBlockU_def, Matrix.fromBlocks_multiply]
  simp [← Matrix.mul_assoc, mul_inv_of_isUnit hA]

/-- Exact block $LDU$ factorization of a $2 \times 2$ block matrix with invertible top-left block
$A$ and Schur complement `biotSchurComplement A B₁ B₂ C`. -/
theorem fromBlocks_eq_biotBlockLDU {A : Matrix m m R} (hA : IsUnit A)
    (B₁ : Matrix m n R) (B₂ : Matrix n m R) (C : Matrix n n R) :
    Matrix.fromBlocks A B₁ B₂ C =
      biotBlockL A B₂ * biotBlockD A (biotSchurComplement A B₁ B₂ C) * biotBlockU A B₁ := by
  cases hA.nonempty_invertible
  simpa only [biotBlockL_def, biotBlockD_def, biotBlockU_def, biotSchurComplement_def,
    invOf_eq_nonsing_inv] using Matrix.fromBlocks_eq_of_invertible₁₁ A B₁ B₂ C

/-- Determinant identity $\det \begin{bmatrix} A & B_1 \\ B_2 & C \end{bmatrix} =
\det(A) \det(S_A)$ when $A$ is a unit. -/
theorem det_fromBlocks_eq_mul_det_biotSchurComplement {A : Matrix m m R} (hA : IsUnit A)
    (B₁ : Matrix m n R) (B₂ : Matrix n m R) (C : Matrix n n R) :
    (Matrix.fromBlocks A B₁ B₂ C).det =
      A.det * (biotSchurComplement A B₁ B₂ C).det := by
  cases hA.nonempty_invertible
  simpa only [biotSchurComplement_def, invOf_eq_nonsing_inv] using
    Matrix.det_fromBlocks₁₁ A B₁ B₂ C

/-- When $A$ is invertible, the $2 \times 2$ block Jacobian is invertible if and only if its Schur
complement `biotSchurComplement A B₁ B₂ C` is invertible. -/
theorem isUnit_fromBlocks_iff_isUnit_biotSchurComplement {A : Matrix m m R} (hA : IsUnit A)
    (B₁ : Matrix m n R) (B₂ : Matrix n m R) (C : Matrix n n R) :
    IsUnit (Matrix.fromBlocks A B₁ B₂ C) ↔ IsUnit (biotSchurComplement A B₁ B₂ C) := by
  cases hA.nonempty_invertible
  simpa only [biotSchurComplement_def, invOf_eq_nonsing_inv] using
    (Matrix.isUnit_fromBlocks_iff_of_invertible₁₁ (A := A) (B := B₁) (C := B₂) (D := C))

/-- Exact inverse of the unit upper-triangular factor `biotBlockU A B₁`. -/
@[simp]
theorem inv_biotBlockU (A : Matrix m m R) (B₁ : Matrix m n R) :
    (biotBlockU A B₁)⁻¹ = Matrix.fromBlocks 1 (-(A⁻¹ * B₁)) 0 1 := by
  rw [biotBlockU_def, Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff 1 (A⁻¹ * B₁) 1
    (by simp [isUnit_one])]
  simp

/-- Exact inverse of the block-diagonal factor `biotBlockD A S` when $A$ and $S$ are units. -/
theorem inv_biotBlockD {A : Matrix m m R} {S : Matrix n n R} (hA : IsUnit A) (hS : IsUnit S) :
    (biotBlockD A S)⁻¹ = Matrix.fromBlocks A⁻¹ 0 0 S⁻¹ := by
  rw [biotBlockD_def, Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff A 0 S ⟨fun _ ↦ hS, fun _ ↦ hA⟩]
  simp

/-- The upper-triangular inverse preconditioner factors as $U^{-1} D^{-1}$ whenever $A$ and $S$
are units. -/
theorem inv_biotBlockU_mul_inv_biotBlockD {A : Matrix m m R} {S : Matrix n n R}
    (hA : IsUnit A) (hS : IsUnit S) (B₁ : Matrix m n R) :
    (biotBlockU A B₁)⁻¹ * (biotBlockD A S)⁻¹ = blockUpperTriInv A B₁ S := by
  rw [inv_biotBlockU, inv_biotBlockD hA hS, blockUpperTriInv_def, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc]

/-- Right-inverse identity $\begin{bmatrix} A & B_1 \\ 0 & S \end{bmatrix}
\mathrm{blockUpperTriInv}(A, B_1, S) = I$ when $A$ and $S$ are units. -/
theorem fromBlocks_zero₂₁_mul_blockUpperTriInv {A : Matrix m m R} {S : Matrix n n R}
    (hA : IsUnit A) (hS : IsUnit S) (B₁ : Matrix m n R) :
    Matrix.fromBlocks A B₁ 0 S * blockUpperTriInv A B₁ S = 1 := by
  rw [blockUpperTriInv_def, Matrix.fromBlocks_multiply]
  have htop : -(A * (A⁻¹ * B₁ * S⁻¹)) + B₁ * S⁻¹ = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_inv_of_isUnit hA, Matrix.one_mul,
      neg_add_cancel]
  simp [mul_inv_of_isUnit hA, mul_inv_of_isUnit hS, htop]

/-- Left-inverse identity $\mathrm{blockUpperTriInv}(A, B_1, S)
\begin{bmatrix} A & B_1 \\ 0 & S \end{bmatrix} = I$ when $A$ and $S$ are units. -/
theorem blockUpperTriInv_mul_fromBlocks_zero₂₁ {A : Matrix m m R} {S : Matrix n n R}
    (hA : IsUnit A) (hS : IsUnit S) (B₁ : Matrix m n R) :
    blockUpperTriInv A B₁ S * Matrix.fromBlocks A B₁ 0 S = 1 := by
  rw [blockUpperTriInv_def, Matrix.fromBlocks_multiply]
  have htop : A⁻¹ * B₁ + -(A⁻¹ * B₁ * S⁻¹ * S) = 0 := by
    rw [Matrix.mul_assoc (A⁻¹ * B₁) S⁻¹ S, inv_mul_of_isUnit hS, Matrix.mul_one, add_neg_cancel]
  simp [inv_mul_of_isUnit hA, inv_mul_of_isUnit hS, htop]

/-- Exact inverse and invertibility of the block upper-triangular approximation when $A$ and $S$
are units. -/
theorem inv_fromBlocks_zero₂₁_eq_blockUpperTriInv {A : Matrix m m R} {S : Matrix n n R}
    (hA : IsUnit A) (hS : IsUnit S) (B₁ : Matrix m n R) :
    (Matrix.fromBlocks A B₁ 0 S)⁻¹ = blockUpperTriInv A B₁ S ∧
      IsUnit (blockUpperTriInv A B₁ S) :=
  ⟨Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff A B₁ S ⟨fun _ ↦ hS, fun _ ↦ hA⟩,
    IsUnit.of_mul_eq_one _ (blockUpperTriInv_mul_fromBlocks_zero₂₁ hA hS B₁)⟩

/-- Right-preconditioning the full $2 \times 2$ block Jacobian by the exact upper-triangular Schur
preconditioner collapses it to the unit lower-triangular factor `biotBlockL A B₂`. -/
theorem fromBlocks_mul_blockUpperTriInv_eq_biotBlockL
    {A : Matrix m m R} {B₁ : Matrix m n R} {B₂ : Matrix n m R} {C : Matrix n n R}
    (hA : IsUnit A) (hS : IsUnit (biotSchurComplement A B₁ B₂ C)) :
    Matrix.fromBlocks A B₁ B₂ C *
      blockUpperTriInv A B₁ (biotSchurComplement A B₁ B₂ C) = biotBlockL A B₂ := by
  rw [fromBlocks_eq_biotBlockLDU hA B₁ B₂ C,
    Matrix.mul_assoc (biotBlockL A B₂) (biotBlockD A _) (biotBlockU A B₁),
    biotBlockD_mul_biotBlockU hA, Matrix.mul_assoc (biotBlockL A B₂),
    fromBlocks_zero₂₁_mul_blockUpperTriInv hA hS B₁, Matrix.mul_one]

/-- The strictly lower-triangular residual `biotBlockL A B₂ - 1` has square zero. -/
@[simp]
theorem sq_biotBlockL_sub_one_eq_zero (A : Matrix m m R) (B₂ : Matrix n m R) :
    (biotBlockL A B₂ - 1) ^ 2 = 0 := by
  have hsub : biotBlockL A B₂ - 1 = Matrix.fromBlocks 0 0 (B₂ * A⁻¹) 0 := by
    ext (i | i) (j | j) <;> simp [biotBlockL_def, Matrix.one_apply]
  rw [hsub, sq, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_zero]

/-- **Two-step Krylov nilpotency of exact upper-triangular Schur preconditioning**: when $A$ and
the Schur complement $S_A$ are invertible, $(J P^{-1} - I)^2 = 0$, so the minimal polynomial of
the right-preconditioned Jacobian divides $(\lambda - 1)^2$. -/
theorem sq_fromBlocks_mul_blockUpperTriInv_sub_one_eq_zero
    {A : Matrix m m R} {B₁ : Matrix m n R} {B₂ : Matrix n m R} {C : Matrix n n R}
    (hA : IsUnit A) (hS : IsUnit (biotSchurComplement A B₁ B₂ C)) :
    (Matrix.fromBlocks A B₁ B₂ C *
      blockUpperTriInv A B₁ (biotSchurComplement A B₁ B₂ C) - 1) ^ 2 = 0 := by
  rw [fromBlocks_mul_blockUpperTriInv_eq_biotBlockL hA hS, sq_biotBlockL_sub_one_eq_zero]

end BlockIdentities

end BlockPreconditioning

/-! ### 3. Fixed-Stress Schur Approximation, Storvik Analytical Bounds, and Mandel Benchmark -/

section FixedStressAndStorvik

/-- Cellwise Fixed-Stress diagonal stabilization entry $L (\rho V / \Delta t)$ approximating the
mechanics coupling contribution $-B_2 A^{-1} B_1$ in finite-volume discretizations. -/
noncomputable def fixedStressDiagTerm (L ρ vol dt : ℝ) : ℝ :=
  L * (ρ * vol / dt)

theorem fixedStressDiagTerm_def (L ρ vol dt : ℝ) :
    fixedStressDiagTerm L ρ vol dt = L * (ρ * vol / dt) := rfl

@[simp, grind =]
theorem fixedStressDiagTerm_zero_left (ρ vol dt : ℝ) :
    fixedStressDiagTerm 0 ρ vol dt = 0 := by
  rw [fixedStressDiagTerm_def, zero_mul]

/-- Strict positivity of `fixedStressDiagTerm L ρ vol dt` when $L, \rho, V, \Delta t > 0$. -/
theorem fixedStressDiagTerm_pos {L ρ vol dt : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hvol : 0 < vol)
    (hdt : 0 < dt) : 0 < fixedStressDiagTerm L ρ vol dt := by
  rw [fixedStressDiagTerm_def]
  exact mul_pos hL (div_pos (mul_pos hρ hvol) hdt)

/-- Nonnegativity of `fixedStressDiagTerm L ρ vol dt` when $L, \rho, V \ge 0$ and $\Delta t > 0$. -/
theorem fixedStressDiagTerm_nonneg {L ρ vol dt : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hvol : 0 ≤ vol)
    (hdt : 0 < dt) : 0 ≤ fixedStressDiagTerm L ρ vol dt := by
  rw [fixedStressDiagTerm_def]
  exact mul_nonneg hL (div_nonneg (mul_nonneg hρ hvol) hdt.le)

/-- Fixed-Stress approximated Schur complement matrix
$\widetilde{S}_A = C + \mathrm{diag}_i\bigl(L \rho V_i / \Delta t\bigr)$. -/
noncomputable def fixedStressSchur {n : Type*} [DecidableEq n]
    (C : Matrix n n ℝ) (L ρ dt : ℝ) (vol : n → ℝ) : Matrix n n ℝ :=
  C + Matrix.diagonal (fun i ↦ fixedStressDiagTerm L ρ (vol i) dt)

theorem fixedStressSchur_def {n : Type*} [DecidableEq n]
    (C : Matrix n n ℝ) (L ρ dt : ℝ) (vol : n → ℝ) :
    fixedStressSchur C L ρ dt vol =
      C + Matrix.diagonal (fun i ↦ fixedStressDiagTerm L ρ (vol i) dt) := rfl

@[simp, grind =]
theorem fixedStressSchur_apply_same {n : Type*} [DecidableEq n]
    (C : Matrix n n ℝ) (L ρ dt : ℝ) (vol : n → ℝ) (i : n) :
    fixedStressSchur C L ρ dt vol i i = C i i + fixedStressDiagTerm L ρ (vol i) dt := by
  simp [fixedStressSchur_def]

@[simp, grind =]
theorem fixedStressSchur_apply_of_ne {n : Type*} [DecidableEq n]
    (C : Matrix n n ℝ) (L ρ dt : ℝ) (vol : n → ℝ) {i j : n} (hij : i ≠ j) :
    fixedStressSchur C L ρ dt vol i j = C i j := by
  simp [fixedStressSchur_def, hij]

@[simp, grind =]
theorem fixedStressSchur_zero_param {n : Type*} [DecidableEq n]
    (C : Matrix n n ℝ) (ρ dt : ℝ) (vol : n → ℝ) :
    fixedStressSchur C 0 ρ dt vol = C := by
  rw [fixedStressSchur_def]; simp

/-- Symmetry of `fixedStressSchur` whenever the flow-pressure block $C$ is symmetric. -/
theorem isSymm_fixedStressSchur {n : Type*} [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) (L ρ dt : ℝ) (vol : n → ℝ) :
    (fixedStressSchur C L ρ dt vol).IsSymm := by
  rw [fixedStressSchur_def]
  exact hC.add (Matrix.isSymm_diagonal _)

/-- Strict positive definiteness of `fixedStressSchur` whenever $C$ is positive semidefinite and
$L, \rho, \Delta t$, and all cell volumes $V_i$ are strictly positive. -/
theorem posDef_fixedStressSchur {n : Type*} [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) {L ρ dt : ℝ} {vol : n → ℝ}
    (hL : 0 < L) (hρ : 0 < ρ) (hdt : 0 < dt) (hvol : ∀ i, 0 < vol i) :
    (fixedStressSchur C L ρ dt vol).PosDef := by
  rw [fixedStressSchur_def]
  exact Matrix.PosDef.posSemidef_add hC
    (Matrix.PosDef.diagonal fun i ↦ fixedStressDiagTerm_pos hL hρ (hvol i) hdt)

/-- Invertibility (`IsUnit`) of `fixedStressSchur` on a finite index set whenever $C$ is positive
semidefinite and $L, \rho, \Delta t, V_i > 0$. -/
theorem isUnit_fixedStressSchur {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) {L ρ dt : ℝ} {vol : n → ℝ}
    (hL : 0 < L) (hρ : 0 < ρ) (hdt : 0 < dt) (hvol : ∀ i, 0 < vol i) :
    IsUnit (fixedStressSchur C L ρ dt vol) :=
  (posDef_fixedStressSchur hC hL hρ hdt hvol).isUnit

/-- Lower analytical Storvik Fixed-Stress stabilization limit
$L_{\min} = b^2 / (4 \mu_r + 2 \lambda)$. -/
noncomputable def fixedStressLMin (b μr lam : ℝ) : ℝ :=
  b ^ 2 / (4 * μr + 2 * lam)

theorem fixedStressLMin_def (b μr lam : ℝ) :
    fixedStressLMin b μr lam = b ^ 2 / (4 * μr + 2 * lam) := rfl

@[simp, grind =]
theorem fixedStressLMin_zero_left (μr lam : ℝ) : fixedStressLMin 0 μr lam = 0 := by
  rw [fixedStressLMin_def, sq, zero_mul, zero_div]

/-- Physical bulk-modulus Fixed-Stress stabilization parameter
$L_{\mathrm{phys}} = b^2 / (2 \mu_r / d + \lambda)$ in spatial dimension $d$. -/
noncomputable def fixedStressLPhys (d : ℕ) (b μr lam : ℝ) : ℝ :=
  b ^ 2 / (2 * μr / (d : ℝ) + lam)

theorem fixedStressLPhys_def (d : ℕ) (b μr lam : ℝ) :
    fixedStressLPhys d b μr lam = b ^ 2 / (2 * μr / (d : ℝ) + lam) := rfl

@[simp, grind =]
theorem fixedStressLPhys_zero_left (d : ℕ) (μr lam : ℝ) :
    fixedStressLPhys d 0 μr lam = 0 := by
  rw [fixedStressLPhys_def, sq, zero_mul, zero_div]

/-- Thermodynamic positivity of the bulk modulus $2 \mu_r / d + \lambda > 0$ together with
$d \ge 1$ and $\mu_r > 0$ implies $2 (2 \mu_r / d + \lambda) \le 4 \mu_r + 2 \lambda$. -/
theorem two_mul_bulkModulus_le_fixedStressLMin_denom {d : ℕ} {μr lam : ℝ}
    (hd : 1 ≤ d) (hμr : 0 < μr) :
    2 * (2 * μr / (d : ℝ) + lam) ≤ 4 * μr + 2 * lam := by
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hdiv : 2 * μr / (d : ℝ) ≤ 2 * μr := div_le_self (by linarith) hd_one
  linarith

/-- Strict positivity of the denominator $4 \mu_r + 2 \lambda$ of `fixedStressLMin` whenever
$d \ge 1$, $\mu_r > 0$, and $2 \mu_r / d + \lambda > 0$. -/
theorem fixedStressLMin_denom_pos {d : ℕ} {μr lam : ℝ}
    (hd : 1 ≤ d) (hμr : 0 < μr) (hbulk : 0 < 2 * μr / (d : ℝ) + lam) :
    0 < 4 * μr + 2 * lam := by
  have hle := two_mul_bulkModulus_le_fixedStressLMin_denom (lam := lam) hd hμr
  linarith

/-- Nonnegativity of `fixedStressLMin b μr lam` whenever $d \ge 1$, $\mu_r > 0$, and
$2 \mu_r / d + \lambda > 0$. -/
theorem fixedStressLMin_nonneg {d : ℕ} (b : ℝ) {μr lam : ℝ}
    (hd : 1 ≤ d) (hμr : 0 < μr) (hbulk : 0 < 2 * μr / (d : ℝ) + lam) :
    0 ≤ fixedStressLMin b μr lam := by
  rw [fixedStressLMin_def]
  exact div_nonneg (sq_nonneg b) (fixedStressLMin_denom_pos hd hμr hbulk).le

/-- Quantitative factor-of-two separation $2 L_{\min} \le L_{\mathrm{phys}}$ for all $d \ge 1$,
$\mu_r > 0$, and $2 \mu_r / d + \lambda > 0$ (with equality at $d = 1$). -/
theorem two_mul_fixedStressLMin_le_fixedStressLPhys {d : ℕ} (b : ℝ) {μr lam : ℝ}
    (hd : 1 ≤ d) (hμr : 0 < μr) (hbulk : 0 < 2 * μr / (d : ℝ) + lam) :
    2 * fixedStressLMin b μr lam ≤ fixedStressLPhys d b μr lam := by
  have hden_le : 2 * μr / (d : ℝ) + lam ≤ 2 * μr + lam := by
    have hd_one : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have hdiv : 2 * μr / (d : ℝ) ≤ 2 * μr := div_le_self (by linarith) hd_one
    linarith
  have hrew : 2 * fixedStressLMin b μr lam = b ^ 2 / (2 * μr + lam) := by
    rw [fixedStressLMin_def, show 4 * μr + 2 * lam = 2 * (2 * μr + lam) by ring, mul_div_assoc',
      mul_div_mul_left (b ^ 2) (2 * μr + lam) (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hrew, fixedStressLPhys_def]
  exact div_le_div_of_nonneg_left (sq_nonneg b) hbulk hden_le

/-- Ordering $L_{\min} \le L_{\mathrm{phys}}$ of the Storvik Fixed-Stress interval endpoints for all
$d \ge 1$, $\mu_r > 0$, and $2 \mu_r / d + \lambda > 0$. -/
theorem fixedStressLMin_le_fixedStressLPhys {d : ℕ} (b : ℝ) {μr lam : ℝ}
    (hd : 1 ≤ d) (hμr : 0 < μr) (hbulk : 0 < 2 * μr / (d : ℝ) + lam) :
    fixedStressLMin b μr lam ≤ fixedStressLPhys d b μr lam := by
  have hnonneg := fixedStressLMin_nonneg b hd hμr hbulk
  have htwo := two_mul_fixedStressLMin_le_fixedStressLPhys b hd hμr hbulk
  linarith

/-- Strict positivity $0 < L_{\min}$ whenever $d \ge 1$, $\mu_r > 0$, $2 \mu_r / d + \lambda > 0$,
and $b \neq 0$. -/
theorem fixedStressLMin_pos {d : ℕ} {b μr lam : ℝ}
    (hd : 1 ≤ d) (hμr : 0 < μr) (hbulk : 0 < 2 * μr / (d : ℝ) + lam) (hb : b ≠ 0) :
    0 < fixedStressLMin b μr lam := by
  rw [fixedStressLMin_def]
  exact div_pos (sq_pos_of_ne_zero hb) (fixedStressLMin_denom_pos hd hμr hbulk)

/-- Strict inequality $L_{\min} < L_{\mathrm{phys}}$ for non-degenerate Biot coupling $b \neq 0$,
$d \ge 1$, $\mu_r > 0$, and $2 \mu_r / d + \lambda > 0$. -/
theorem fixedStressLMin_lt_fixedStressLPhys {d : ℕ} {b μr lam : ℝ}
    (hd : 1 ≤ d) (hμr : 0 < μr) (hbulk : 0 < 2 * μr / (d : ℝ) + lam) (hb : b ≠ 0) :
    fixedStressLMin b μr lam < fixedStressLPhys d b μr lam := by
  have hpos := fixedStressLMin_pos hd hμr hbulk hb
  have htwo := two_mul_fixedStressLMin_le_fixedStressLPhys b hd hμr hbulk
  linarith

/-- Affine parameterization $\theta \mapsto L_{\min} + \theta (L_{\mathrm{phys}} - L_{\min})$
mapping normalized tuning coordinates $\theta \in [0, 1]$ onto $[L_{\min}, L_{\mathrm{phys}}]$. -/
noncomputable def fixedStressUnscale (LMin LPhys θ : ℝ) : ℝ :=
  LMin + θ * (LPhys - LMin)

theorem fixedStressUnscale_def (LMin LPhys θ : ℝ) :
    fixedStressUnscale LMin LPhys θ = LMin + θ * (LPhys - LMin) := rfl

@[simp, grind =]
theorem fixedStressUnscale_zero (LMin LPhys : ℝ) :
    fixedStressUnscale LMin LPhys 0 = LMin := by
  rw [fixedStressUnscale_def, zero_mul, add_zero]

@[simp, grind =]
theorem fixedStressUnscale_one (LMin LPhys : ℝ) :
    fixedStressUnscale LMin LPhys 1 = LPhys := by
  rw [fixedStressUnscale_def, one_mul, add_sub_cancel]

/-- Whenever $L_{\min} < L_{\mathrm{phys}}$, `fixedStressUnscale` maps $(0, 1)$ into
$(L_{\min}, L_{\mathrm{phys}})$. -/
theorem fixedStressUnscale_mem_Ioo {LMin LPhys θ : ℝ} (hL : LMin < LPhys)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    fixedStressUnscale LMin LPhys θ ∈ Set.Ioo LMin LPhys := by
  rw [fixedStressUnscale_def]
  have hdiff : 0 < LPhys - LMin := sub_pos.mpr hL
  exact ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩

/-- Whenever $L_{\min} \le L_{\mathrm{phys}}$, `fixedStressUnscale` maps $[0, 1]$ into
$[L_{\min}, L_{\mathrm{phys}}]$. -/
theorem fixedStressUnscale_mem_Icc {LMin LPhys θ : ℝ} (hL : LMin ≤ LPhys)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    fixedStressUnscale LMin LPhys θ ∈ Set.Icc LMin LPhys := by
  rw [fixedStressUnscale_def]
  have hdiff : 0 ≤ LPhys - LMin := sub_nonneg.mpr hL
  exact ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩

end FixedStressAndStorvik

/-! ### 4. Mandel Consolidation Benchmark Parameters and Concrete Space-Time Witness -/

section MandelBenchmark

/-- Spatial dimension $d = 2$ of the Mandel poromechanics benchmark. -/
def mandelDim : ℕ := 2

theorem mandelDim_def : mandelDim = 2 := rfl

/-- Rock Lamé shear modulus $\mu_r = 2.475 \times 10^9\,\mathrm{Pa}$ in the Mandel benchmark. -/
noncomputable def mandelMuR : ℝ := 2.475 * 10 ^ 9

theorem mandelMuR_def : mandelMuR = 2.475 * 10 ^ 9 := rfl

/-- Rock Lamé first parameter $\lambda = 1.65 \times 10^9\,\mathrm{Pa}$ in the Mandel benchmark. -/
noncomputable def mandelLambda : ℝ := 1.65 * 10 ^ 9

theorem mandelLambda_def : mandelLambda = 1.65 * 10 ^ 9 := rfl

/-- Specific storage $m^{-1} = 6.0606 \times 10^{-11}\,\mathrm{Pa}^{-1}$ in the Mandel
benchmark. -/
noncomputable def mandelInvM : ℝ := 6.0606 * 10 ^ (-11 : ℤ)

theorem mandelInvM_def : mandelInvM = 6.0606 * 10 ^ (-11 : ℤ) := rfl

/-- Homogeneous isotropic scalar permeability $\kappa = 9.869 \times 10^{-14}\,\mathrm{m}^2$ in the
Mandel benchmark. -/
noncomputable def mandelPerm : ℝ := (9.869 : ℝ) / 10 ^ 14

theorem mandelPerm_def : mandelPerm = (9.869 : ℝ) / 10 ^ 14 := rfl

/-- Biot–Willis coupling coefficient $b = 1$ in the Mandel benchmark. -/
noncomputable def mandelBiotCoeff : ℝ := 1

theorem mandelBiotCoeff_def : mandelBiotCoeff = 1 := rfl

/-- Pore-fluid density $\rho = 10^3\,\mathrm{kg}\,\mathrm{m}^{-3}$ in the Mandel benchmark. -/
noncomputable def mandelFluidDensity : ℝ := 10 ^ 3

theorem mandelFluidDensity_def : mandelFluidDensity = 10 ^ 3 := rfl

/-- Pore-fluid dynamic viscosity $\mu = 10^{-3}\,\mathrm{Pa}\,\mathrm{s}$ in the Mandel
benchmark. -/
noncomputable def mandelViscosity : ℝ := 1 / 10 ^ 3

theorem mandelViscosity_def : mandelViscosity = 1 / 10 ^ 3 := rfl

/-- Constant simulation time step $\Delta t = 10\,\mathrm{s}$ in the Mandel benchmark. -/
noncomputable def mandelDt : ℝ := 10

theorem mandelDt_def : mandelDt = 10 := rfl

/-- Total number of simulation time steps ($100$) in the Mandel benchmark. -/
def mandelSteps : ℕ := 100

theorem mandelSteps_def : mandelSteps = 100 := rfl

/-- Exact value $L_{\min} = (5 / 66) \times 10^{-9}\,\mathrm{Pa}^{-1}$ for the Mandel benchmark
parameters. -/
theorem mandel_fixedStressLMin_eq :
    fixedStressLMin mandelBiotCoeff mandelMuR mandelLambda =
      (5 / 66 : ℝ) * 10 ^ (-9 : ℤ) := by
  rw [fixedStressLMin_def, mandelBiotCoeff_def, mandelMuR_def, mandelLambda_def]
  norm_num

/-- Exact value $L_{\mathrm{phys}} = (8 / 33) \times 10^{-9}\,\mathrm{Pa}^{-1}$ for the Mandel
benchmark parameters. -/
theorem mandel_fixedStressLPhys_eq :
    fixedStressLPhys mandelDim mandelBiotCoeff mandelMuR mandelLambda =
      (8 / 33 : ℝ) * 10 ^ (-9 : ℤ) := by
  rw [fixedStressLPhys_def, mandelDim_def, mandelBiotCoeff_def, mandelMuR_def, mandelLambda_def]
  norm_num

/-- Strict positivity $0 < L_{\min}$ for the Mandel benchmark parameters. -/
theorem mandel_fixedStressLMin_pos :
    0 < fixedStressLMin mandelBiotCoeff mandelMuR mandelLambda := by
  rw [mandel_fixedStressLMin_eq]; norm_num

/-- Strict ordering $L_{\min} < L_{\mathrm{phys}}$ for the Mandel benchmark parameters. -/
theorem mandel_fixedStressLMin_lt_fixedStressLPhys :
    fixedStressLMin mandelBiotCoeff mandelMuR mandelLambda <
      fixedStressLPhys mandelDim mandelBiotCoeff mandelMuR mandelLambda := by
  rw [mandel_fixedStressLMin_eq, mandel_fixedStressLPhys_eq]; norm_num

/-- Exact ratio $L_{\mathrm{phys}} = (16 / 5) L_{\min}$ for the 2D Mandel benchmark parameters. -/
theorem mandel_fixedStressLPhys_eq_mul_fixedStressLMin :
    fixedStressLPhys mandelDim mandelBiotCoeff mandelMuR mandelLambda =
      (16 / 5 : ℝ) * fixedStressLMin mandelBiotCoeff mandelMuR mandelLambda := by
  rw [mandel_fixedStressLMin_eq, mandel_fixedStressLPhys_eq]; norm_num

/-- Unscaling the empirically optimal normalized parameter $\theta = 0.6 \in [0, 1]$ on the Mandel
benchmark yields $(29 / 165) \times 10^{-9}\,\mathrm{Pa}^{-1}$. -/
theorem mandel_fixedStressUnscale_opt_eq :
    fixedStressUnscale
      (fixedStressLMin mandelBiotCoeff mandelMuR mandelLambda)
      (fixedStressLPhys mandelDim mandelBiotCoeff mandelMuR mandelLambda)
      (0.6 : ℝ) = (29 / 165 : ℝ) * 10 ^ (-9 : ℤ) := by
  rw [fixedStressUnscale_def, mandel_fixedStressLMin_eq, mandel_fixedStressLPhys_eq]
  norm_num

/-- The unscaled empirical optimum $\theta = 0.6$ lies strictly inside the open Storvik interval
$(L_{\min}, L_{\mathrm{phys}})$ for the Mandel benchmark. -/
theorem mandel_fixedStressUnscale_opt_mem_Ioo :
    fixedStressUnscale
      (fixedStressLMin mandelBiotCoeff mandelMuR mandelLambda)
      (fixedStressLPhys mandelDim mandelBiotCoeff mandelMuR mandelLambda)
      (0.6 : ℝ) ∈
      Set.Ioo
        (fixedStressLMin mandelBiotCoeff mandelMuR mandelLambda)
        (fixedStressLPhys mandelDim mandelBiotCoeff mandelMuR mandelLambda) :=
  fixedStressUnscale_mem_Ioo mandel_fixedStressLMin_lt_fixedStressLPhys ⟨by norm_num, by norm_num⟩

/-- End-to-end invertibility and positive definiteness of the Mandel Fixed-Stress block
upper-triangular preconditioner across the entire normalized parameter interval
$\theta \in [0, 1]$. -/
theorem mandel_fixedStress_preconditioner_invertible
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℝ} (hA : A.PosDef) (B₁ : Matrix m n ℝ)
    {C : Matrix n n ℝ} (hC : C.PosSemidef)
    {vol : n → ℝ} (hvol : ∀ i, 0 < vol i)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    let L := fixedStressUnscale
      (fixedStressLMin mandelBiotCoeff mandelMuR mandelLambda)
      (fixedStressLPhys mandelDim mandelBiotCoeff mandelMuR mandelLambda) θ
    let S := fixedStressSchur C L mandelFluidDensity mandelDt vol
    S.PosDef ∧ IsUnit S ∧
      Matrix.fromBlocks A B₁ 0 S * blockUpperTriInv A B₁ S = 1 ∧
      blockUpperTriInv A B₁ S * Matrix.fromBlocks A B₁ 0 S = 1 := by
  intro L S
  have hL_mem : L ∈ Set.Icc
      (fixedStressLMin mandelBiotCoeff mandelMuR mandelLambda)
      (fixedStressLPhys mandelDim mandelBiotCoeff mandelMuR mandelLambda) :=
    fixedStressUnscale_mem_Icc mandel_fixedStressLMin_lt_fixedStressLPhys.le hθ
  have hL_pos : 0 < L := lt_of_lt_of_le mandel_fixedStressLMin_pos hL_mem.1
  have hρ_pos : 0 < mandelFluidDensity := by rw [mandelFluidDensity_def]; norm_num
  have hdt_pos : 0 < mandelDt := by rw [mandelDt_def]; norm_num
  have hS_pd : S.PosDef := posDef_fixedStressSchur hC hL_pos hρ_pos hdt_pos hvol
  have hS_unit : IsUnit S := hS_pd.isUnit
  exact ⟨hS_pd, hS_unit,
    fromBlocks_zero₂₁_mul_blockUpperTriInv hA.isUnit hS_unit B₁,
    blockUpperTriInv_mul_fromBlocks_zero₂₁ hA.isUnit hS_unit B₁⟩

private lemma euclideanSingle_apply (i j : Fin 2) (r : ℝ) :
    (EuclideanSpace.single i r : EuclideanSpace ℝ (Fin 2)) j = if j = i then r else 0 :=
  Pi.single_apply i r j

private lemma partialDeriv_coord0_pow (n : ℕ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv i (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ n) x =
      if i = 0 then (n : ℝ) * (x 0) ^ (n - 1) else 0 := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ n)
      (((n : ℝ) * (x 0) ^ (n - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    simpa only [nsmul_eq_mul] using hproj.pow n
  rw [partialDeriv_apply, hpow.fderiv, smul_apply, smul_eq_mul]
  change (n : ℝ) * (x 0) ^ (n - 1) * (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2)) 0 = _
  rw [euclideanSingle_apply]
  by_cases hi : i = 0
  · subst hi; simp
  · simp [Ne.symm hi, hi]

private lemma partialDeriv_smul_coord0_pow (a : ℝ) (n : ℕ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv i (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * (y 0) ^ n) x =
      if i = 0 then a * ((n : ℝ) * (x 0) ^ (n - 1)) else 0 := by
  have hpow : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ n) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.pow n
  have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * (y 0) ^ n) =
      fun y ↦ a • (y 0) ^ n := rfl
  rw [hfn, partialDeriv_const_smul i a hpow, partialDeriv_coord0_pow n i x, smul_eq_mul]
  by_cases hi : i = 0 <;> simp [hi]

/-- Non-degenerate 2D space-time solution witness `(u, p, f)` of the quasi-static linear Biot
poromechanics PDE system on $\mathbb{R}^2 \times [0, t_{\mathrm{end}}]$ with the Mandel material
parameters, exhibiting non-constant space-time displacement $u$, non-constant space-time pressure
$p$, and non-zero Darcy velocity divergence. -/
theorem exists_nontrivial_biotPoromechanicsSolution_fin_two :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (p f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsBiotPoromechanicsSolution mandelLambda mandelMuR mandelBiotCoeff mandelInvM
        mandelFluidDensity mandelViscosity (mandelDt * (mandelSteps : ℝ))
        (mandelPerm • (1 : Matrix (Fin 2) (Fin 2) ℝ)) Set.univ u p f ∧
      u 0 (EuclideanSpace.single 0 1) ≠ u 0 0 ∧
      u 1 (EuclideanSpace.single 0 1) ≠ u 0 (EuclideanSpace.single 0 1) ∧
      p 0 (EuclideanSpace.single 0 1) ≠ p 0 0 ∧
      p 1 (EuclideanSpace.single 0 1) ≠ p 0 (EuclideanSpace.single 0 1) ∧
      spatialDiv
        (tensorDarcyVelocity (mandelPerm • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          mandelViscosity (p 0)) 0 ≠ 0 := by
  let c : ℝ := mandelBiotCoeff / (2 * mandelMuR + mandelLambda)
  have hc_mul : (2 * mandelMuR + mandelLambda) * c = mandelBiotCoeff := by
    dsimp only [c]
    rw [mul_div_cancel₀ _ (by rw [mandelMuR_def, mandelLambda_def]; norm_num)]
  have hc_pos : 0 < c := by
    dsimp only [c]; rw [mandelBiotCoeff_def, mandelMuR_def, mandelLambda_def]; norm_num
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t x ↦ (c * (1 + t) * (1 / 6 : ℝ) * (x 0) ^ 3) • e₀
  let p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun t x ↦ (1 + t) * (1 / 2 : ℝ) * (x 0) ^ 2
  let κμ : ℝ := mandelPerm / mandelViscosity
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun t x ↦ mandelFluidDensity * ((mandelInvM + mandelBiotCoeff * c) * ((1 / 2 : ℝ) * (x 0) ^ 2))
      - mandelFluidDensity * κμ * (1 + t)
  have hproj0_diff : ∀ x : EuclideanSpace ℝ (Fin 2),
      DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x :=
    fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  have hdu0 : ∀ (t : ℝ) (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      partialDeriv j (fun y ↦ u t y 0) x =
        if j = 0 then c * (1 + t) * (1 / 2 : ℝ) * (x 0) ^ 2 else 0 := by
    intro t j x
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ u t y 0) =
        fun y ↦ (c * (1 + t) * (1 / 6 : ℝ)) * (y 0) ^ 3 := by
      funext y; simp [u, e₀]
    rw [hfun, partialDeriv_smul_coord0_pow]
    by_cases hj : j = 0
    · subst hj; simp; ring
    · simp [hj]
  have hdu1 : ∀ (t : ℝ) (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      partialDeriv j (fun y ↦ u t y 1) x = 0 := by
    intro t j x
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ u t y 1) = fun _ ↦ 0 := by
      funext y; simp [u, e₀, hne10]
    rw [hfun, partialDeriv_const]
  have hdiv_u : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      spatialDiv (u t) x = c * (1 + t) * (1 / 2 : ℝ) * (x 0) ^ 2 := by
    intro t x; rw [spatialDiv_apply, Fin.sum_univ_two, hdu0, hdu1]; simp
  have hdp : ∀ (t : ℝ) (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      partialDeriv j (p t) x = if j = 0 then (1 + t) * x 0 else 0 := by
    intro t j x
    rw [show p t = fun y : EuclideanSpace ℝ (Fin 2) ↦ ((1 + t) * (1 / 2 : ℝ)) * (y 0) ^ 2 from rfl,
      partialDeriv_smul_coord0_pow]
    by_cases hj : j = 0
    · subst hj; simp; ring
    · simp [hj]
  have hhooke_eq : ∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2),
      Elasticity.hookeStressField mandelLambda mandelMuR (u t) y i j =
        (if i = 0 ∧ j = 0 then mandelBiotCoeff * (1 + t) * (1 / 2 : ℝ) * (y 0) ^ 2
          else if i = 1 ∧ j = 1 then mandelLambda * c * (1 + t) * (1 / 2 : ℝ) * (y 0) ^ 2
          else 0) := by
    intro t y i j
    rw [Elasticity.hookeStressField_apply, symmGrad_apply, hdiv_u]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · simp only [and_self, ite_true, hdu0, Matrix.one_apply_eq]
      calc
        2 * mandelMuR *
              (1 / 2 * (c * (1 + t) * (1 / 2) * y 0 ^ 2 + c * (1 + t) * (1 / 2) * y 0 ^ 2)) +
            mandelLambda * (c * (1 + t) * (1 / 2) * y 0 ^ 2) * 1
            = ((2 * mandelMuR + mandelLambda) * c) * (1 + t) * (1 / 2) * y 0 ^ 2 := by ring
        _ = mandelBiotCoeff * (1 + t) * (1 / 2) * y 0 ^ 2 := by rw [hc_mul]
    · simp [hdu0, hdu1, hne10, hne10.symm]
    · simp [hdu0, hdu1, hne10, hne10.symm]
    · simp only [hne10, and_self, ite_false, ite_true, hdu1, Matrix.one_apply_eq]; ring
  have hvel_eq : ∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      tensorDarcyVelocity (mandelPerm • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        mandelViscosity (p t) y i =
        if i = 0 then -κμ * (1 + t) * y 0 else 0 := by
    intro t y i
    rw [tensorDarcyVelocity_smul_one_eq_darcyVelocity, Elasticity.darcyVelocity_apply,
      Elasticity.hydraulicMobility_def, hdp]
    by_cases hi : i = 0
    · subst hi; simp only [ite_true, κμ]; ring
    · simp [hi]
  have hdiv_vel : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      spatialDiv
        (tensorDarcyVelocity (mandelPerm • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          mandelViscosity (p t)) x = -κμ * (1 + t) := by
    intro t x
    rw [spatialDiv_apply, Fin.sum_univ_two]
    have h0 : (fun y ↦ tensorDarcyVelocity (mandelPerm • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        mandelViscosity (p t) y 0) = fun y ↦ (-κμ * (1 + t)) * (y 0) ^ 1 := by
      funext y; rw [hvel_eq]; simp
    have h1 : (fun y ↦ tensorDarcyVelocity (mandelPerm • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        mandelViscosity (p t) y 1) = fun _ ↦ 0 := by
      funext y; rw [hvel_eq]; simp [hne10]
    rw [h0, h1, partialDeriv_const, add_zero, partialDeriv_smul_coord0_pow]
    simp
  refine ⟨u, p, f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [mandelDt_def, mandelSteps_def]; norm_num,
      by rw [mandelViscosity_def]; norm_num, fun t _ x _ ↦ ?_⟩
    have hu_diff : DifferentiableAt ℝ (u t) x :=
      ((differentiableAt_const (c * (1 + t) * (1 / 6 : ℝ))).mul
        ((hproj0_diff x).pow 3)).smul (differentiableAt_const e₀)
    have hp_diff : DifferentiableAt ℝ (p t) x :=
      (differentiableAt_const ((1 + t) * (1 / 2 : ℝ))).mul ((hproj0_diff x).pow 2)
    have hσ_diff : ∀ i j : Fin 2,
        DifferentiableAt ℝ
          (fun y ↦ Elasticity.hookeStressField mandelLambda mandelMuR (u t) y i j) x := by
      intro i j
      have hfn : (fun y ↦ Elasticity.hookeStressField mandelLambda mandelMuR (u t) y i j) =
          fun y ↦ if i = 0 ∧ j = 0 then mandelBiotCoeff * (1 + t) * (1 / 2 : ℝ) * (y 0) ^ 2
            else if i = 1 ∧ j = 1 then mandelLambda * c * (1 + t) * (1 / 2 : ℝ) * (y 0) ^ 2
            else 0 := funext fun y ↦ hhooke_eq t y i j
      rw [hfn]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · simp only [and_self, ite_true]
        exact (differentiableAt_const _).mul ((hproj0_diff x).pow 2)
      · simp [hne10.symm]
      · simp [hne10]
      · simp only [hne10, and_self, ite_false, ite_true]
        exact (differentiableAt_const _).mul ((hproj0_diff x).pow 2)
    have hporo_eq : (fun s ↦ biotPorosity mandelInvM mandelBiotCoeff (p s) (u s) x) =
        fun s ↦ ((mandelInvM + mandelBiotCoeff * c) * ((1 / 2 : ℝ) * (x 0) ^ 2)) * (1 + s) := by
      funext s; rw [biotPorosity_def, hdiv_u]; simp only [p]; ring
    have hporo_hasDeriv :
        HasDerivAt (fun s ↦ biotPorosity mandelInvM mandelBiotCoeff (p s) (u s) x)
          ((mandelInvM + mandelBiotCoeff * c) * ((1 / 2 : ℝ) * (x 0) ^ 2)) t := by
      rw [hporo_eq]
      have hd := ((hasDerivAt_id' t).const_add (1 : ℝ)).const_mul
        ((mandelInvM + mandelBiotCoeff * c) * ((1 / 2 : ℝ) * (x 0) ^ 2))
      rwa [mul_one] at hd
    have hvel_diff : ∀ i : Fin 2,
        DifferentiableAt ℝ
          (fun y ↦ tensorDarcyVelocity (mandelPerm • (1 : Matrix (Fin 2) (Fin 2) ℝ))
            mandelViscosity (p t) y i) x := by
      intro i
      have hfn : (fun y ↦ tensorDarcyVelocity (mandelPerm • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          mandelViscosity (p t) y i) =
          fun y ↦ if i = 0 then -κμ * (1 + t) * y 0 else 0 := funext fun y ↦ hvel_eq t y i
      rw [hfn]
      by_cases hi : i = 0
      · subst hi; simp only [ite_true]; exact (differentiableAt_const _).mul (hproj0_diff x)
      · simp [hi]
    have hfb : divMatrix (Elasticity.biotStressField mandelLambda mandelMuR
        mandelBiotCoeff (u t) (p t)) x = 0 := by
      rw [divMatrix_biotStressField_eq_zero_iff mandelLambda mandelMuR
        mandelBiotCoeff hσ_diff hp_diff]
      ext i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [divMatrix_apply, Fin.sum_univ_two, PiLp.smul_apply, spatialGrad_apply, smul_eq_mul,
          hdp]
        have h00 : (fun y ↦ Elasticity.hookeStressField mandelLambda mandelMuR (u t) y 0 0) =
            fun y ↦ (mandelBiotCoeff * (1 + t) * (1 / 2 : ℝ)) * (y 0) ^ 2 := by
          funext y; rw [hhooke_eq]; simp
        have h01 : (fun y ↦ Elasticity.hookeStressField mandelLambda mandelMuR (u t) y 0 1) =
            fun _ ↦ 0 := by
          funext y; rw [hhooke_eq]; simp [hne10.symm]
        rw [h00, h01, partialDeriv_const, add_zero, partialDeriv_smul_coord0_pow]
        simp only [ite_true]; ring
      · rw [divMatrix_apply, Fin.sum_univ_two, PiLp.smul_apply, spatialGrad_apply, smul_eq_mul,
          hdp]
        have h10 : (fun y ↦ Elasticity.hookeStressField mandelLambda mandelMuR (u t) y 1 0) =
            fun _ ↦ 0 := by
          funext y; rw [hhooke_eq]; simp [hne10]
        have h11 : (fun y ↦ Elasticity.hookeStressField mandelLambda mandelMuR (u t) y 1 1) =
            fun y ↦ (mandelLambda * c * (1 + t) * (1 / 2 : ℝ)) * (y 0) ^ 2 := by
          funext y; rw [hhooke_eq]; simp [hne10]
        rw [h10, h11, partialDeriv_const, zero_add, partialDeriv_smul_coord0_pow]
        simp [hne10]
    refine ⟨hu_diff, hσ_diff, hp_diff, hporo_hasDeriv.differentiableAt, hvel_diff, hfb, ?_⟩
    rw [hporo_hasDeriv.deriv, hdiv_vel]; dsimp only [f]; ring
  · intro hEq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
    simp only [u, e₀, PiLp.smul_apply, PiLp.zero_apply, euclideanSingle_apply, ite_true,
      smul_eq_mul] at h0
    linarith
  · intro hEq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
    simp only [u, e₀, PiLp.smul_apply, euclideanSingle_apply, ite_true, smul_eq_mul] at h0
    linarith
  · simp [p]
  · simp [p]
  · rw [hdiv_vel]; dsimp only [κμ]; rw [mandelPerm_def, mandelViscosity_def]; norm_num

end MandelBenchmark

end SolverSelection
