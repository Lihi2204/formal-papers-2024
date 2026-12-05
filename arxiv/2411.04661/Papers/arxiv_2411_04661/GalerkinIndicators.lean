module

/- Source paper attribution (adapted work):
Title: A novel splitting strategy to accelerate solving generalized eigenvalue problem from
  Kohn--Sham density functional theory
Authors: Yang Kuang, Guanghui Hu
Source: arXiv:2411.04661 (2024-11-07), https://arxiv.org/abs/2411.04661v1
Copyright: Copyright (c) 2024 Yang Kuang, Guanghui Hu
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2411_04661.Defs
import TauCeti.Analysis.Calculus.Gradient

/-!
# Finite Element Galerkin Discretization and Residual Error Indicators

This module formalizes the finite element Galerkin discretization (Section 2.2) and the
residual-based *a posteriori* error indicators and their core--valence splitting (Sections 2.3 and
3.2) from Yang Kuang and Guanghui Hu (`arXiv:2411.04661v1`):

1. **Finite element expansion and Galerkin matrices** (`galerkinExpand`, `galerkinStiffnessMatrix`,
   `galerkinMassMatrix`, `galerkinHamiltonianMatrix`, `galerkinPoissonRhs`): basis expansion
   $\psi^h(\mathbf{r}) = \sum_{k=1}^n x_k \varphi_k(\mathbf{r})$, symmetric stiffness matrix
   $S_{ij} = \int_\Omega \frac{1}{2}\langle \nabla\varphi_j, \nabla\varphi_i\rangle$, mass matrix
   $M_{ij} = \int_\Omega \varphi_j\varphi_i$, Hamiltonian matrix
   $A_{ij} = \int_\Omega (\frac{1}{2}\langle \nabla\varphi_j, \nabla\varphi_i\rangle +
   V\varphi_j\varphi_i)$, and Poisson load vector $b_i = \int_\Omega 4\pi\rho\varphi_i$.
2. **Quadratic forms, definiteness, and variational equivalence**: exact quadratic form identities
   for $M$, $S$, and $A$, positive semidefiniteness of $M$ and $S$, positive definiteness of $M$
   under $L^2(\Omega)$-nondegeneracy of basis combinations, equivalence between the discrete weak
   equations and $A x = \varepsilon M x$ / $S \Phi = \mathbf{b}$, and $M$-orthogonality of
   generalized eigenvectors with distinct eigenvalues.
3. **Residual-based *a posteriori* error indicators** (`ksElementResidual`,
   `hartreeElementResidual`, `faceNormalJump`, `ksElementIndicator`, `hartreeElementIndicator`,
   `combinedElementIndicator`): element and jump norms for the Kohn--Sham and Hartree Poisson
   equations, nonnegativity, vanishing characterization, Euclidean/triangle bounds for
   $\eta_{K,\mathrm{KS+Har}}$, and the exact core--valence Pythagorean identity
   $\eta_{K,\mathrm{KS}}^2 = \eta_{K,\mathrm{KS},1}^2 + \eta_{K,\mathrm{KS},2}^2$.

## Main declarations

* `galerkinExpand`, `galerkinStiffnessMatrix`, `galerkinMassMatrix`, `galerkinHamiltonianMatrix`,
  `galerkinPoissonRhs`.
* `isSymm_galerkinStiffnessMatrix`, `isSymm_galerkinMassMatrix`,
  `isSymm_galerkinHamiltonianMatrix`.
* `dotProduct_galerkinMassMatrix_mulVec`, `dotProduct_galerkinStiffnessMatrix_mulVec`,
  `dotProduct_galerkinHamiltonianMatrix_mulVec`.
* `posSemidef_galerkinMassMatrix`, `posDef_galerkinMassMatrix`,
  `posSemidef_galerkinStiffnessMatrix`.
* `forall_ksEnergyForm_eq_iff_mulVec_eq`, `forall_ksEnergyForm_zero_eq_iff_mulVec_eq`,
  `dotProduct_mulVec_eq_zero_of_isSymm_eigenpair`.
* `ksElementResidual`, `hartreeElementResidual`, `faceNormalJump`, `ksElementIndicator`,
  `hartreeElementIndicator`, `combinedElementIndicator`.
* `ksElementIndicator_nonneg`, `hartreeElementIndicator_nonneg`, `combinedElementIndicator_nonneg`,
  `ksElementIndicator_eq_zero_iff`, `hartreeElementIndicator_eq_zero_iff`,
  `max_le_combinedElementIndicator`, `combinedElementIndicator_le_abs_add_abs`,
  `ksElementIndicator_sq_add_split`, `ksElementIndicator_eq_combinedElementIndicator`.

## Source correspondence

* Section 2.2 (`eq:x-fem`, `eq:evp-vh`, `eq:matA`, `eq:matM`, `eq:ls-har`, `eq:matS`):
  `galerkinExpand`, `galerkinHamiltonianMatrix`, `galerkinMassMatrix`, `galerkinStiffnessMatrix`,
  `galerkinPoissonRhs`, `forall_ksEnergyForm_eq_iff_mulVec_eq`,
  `forall_ksEnergyForm_zero_eq_iff_mulVec_eq`.
* Section 2.3 (`eq:indi-ks`, `eq:indi-poisson`, `eq:indi-kshar`): `ksElementResidual`,
  `hartreeElementResidual`, `faceNormalJump`, `ksElementIndicator`, `hartreeElementIndicator`,
  `combinedElementIndicator`, `ksElementIndicator_eq_zero_iff`,
  `hartreeElementIndicator_eq_zero_iff`, `max_le_combinedElementIndicator`,
  `combinedElementIndicator_le_abs_add_abs`.
* Section 3.2 (`eq:indi-ks-1`, `eq:indi-ks-2`): `ksElementIndicator_sq_add_split`,
  `ksElementIndicator_eq_combinedElementIndicator`.

## Formalization Notes

* In Section 2.2 (`eq:evp-vh`) of `arXiv:2411.04661v1`, the generalized matrix eigenvalue problem
  is printed as $A X = \varepsilon M Y$ with $Y$ in place of $X$; the discrete variational form
  for $\psi_i^h = \sum_{k=1}^n X_{k,i} \varphi_k$ yields $A X = \varepsilon M X$ (as in
  `eq:mul-ksevp1`--`eq:mul-ksevp2`), formalized in `forall_ksEnergyForm_eq_iff_mulVec_eq`.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_04661

open InnerProductSpace MeasureTheory Matrix Set
open scoped RealInnerProductSpace

/-! ### 1. Finite Element Expansion and Galerkin Matrices -/

/-- Finite element basis expansion
$\psi^h(\mathbf{r}) = \sum_{k=1}^n x_k \varphi_k(\mathbf{r})$ in terms of `n` scalar basis
functions `φ` and coefficient vector `x`. -/
@[expose] def galerkinExpand {n : ℕ} (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) (x : Fin n → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ k : Fin n, x k * φ k r

/-- Function-level unfolding equation for `galerkinExpand`. -/
theorem galerkinExpand_def {n : ℕ} (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) (x : Fin n → ℝ) :
    galerkinExpand φ x = fun r ↦ ∑ k : Fin n, x k * φ k r :=
  rfl

@[simp, grind =]
theorem galerkinExpand_apply {n : ℕ} (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) (x : Fin n → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    galerkinExpand φ x r = ∑ k : Fin n, x k * φ k r :=
  rfl

/-- Evaluating `galerkinExpand` on the zero coefficient vector gives `0`. -/
theorem galerkinExpand_zero_right {n : ℕ} (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    galerkinExpand φ 0 r = 0 := by
  simp [galerkinExpand_apply]

/-- Evaluating `galerkinExpand` on the zero basis family gives `0`. -/
theorem galerkinExpand_zero_left {n : ℕ} (x : Fin n → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    galerkinExpand 0 x r = 0 := by
  simp [galerkinExpand_apply]

/-- Additivity of `galerkinExpand` in the coefficient vector. -/
theorem galerkinExpand_add {n : ℕ} (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x y : Fin n → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    galerkinExpand φ (x + y) r = galerkinExpand φ x r + galerkinExpand φ y r := by
  simp only [galerkinExpand_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `galerkinExpand` in the coefficient vector. -/
theorem galerkinExpand_smul {n : ℕ} (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) (c : ℝ)
    (x : Fin n → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    galerkinExpand φ (c • x) r = c * galerkinExpand φ x r := by
  simp only [galerkinExpand_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Differentiability at `r` of a finite element linear combination `galerkinExpand φ x`. -/
theorem differentiableAt_galerkinExpand {n : ℕ} {φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} (hdiff : ∀ k, DifferentiableAt ℝ (φ k) r) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (galerkinExpand φ x) r := by
  rw [galerkinExpand_def]
  exact DifferentiableAt.fun_sum fun k _ ↦ (hdiff k).const_mul (x k)

/-- Global differentiability of `galerkinExpand φ x` when every basis function is
differentiable. -/
theorem differentiable_galerkinExpand {n : ℕ} {φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : ∀ k, Differentiable ℝ (φ k)) (x : Fin n → ℝ) :
    Differentiable ℝ (galerkinExpand φ x) :=
  fun r ↦ differentiableAt_galerkinExpand (fun k ↦ hdiff k r) x

private theorem gradient_finsetSum {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 3) → ℝ) {r : EuclideanSpace ℝ (Fin 3)}
    (hdiff : ∀ k ∈ s, DifferentiableAt ℝ (f k) r) :
    gradient (fun y ↦ ∑ k ∈ s, f k y) r = ∑ k ∈ s, gradient (f k) r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) r := hdiff a (Finset.mem_insert_self a s)
    have hfs : DifferentiableAt ℝ (fun y ↦ ∑ k ∈ s, f k y) r :=
      DifferentiableAt.fun_sum fun k hk ↦ hdiff k (Finset.mem_insert_of_mem hk)
    have heq : (fun y ↦ ∑ k ∈ insert a s, f k y) = f a + fun y ↦ ∑ k ∈ s, f k y := by
      ext y
      exact Finset.sum_insert ha
    rw [heq, TauCeti.gradient_add hfa hfs, Finset.sum_insert ha,
      ih fun k hk ↦ hdiff k (Finset.mem_insert_of_mem hk)]

/-- Gradient of a finite element expansion `galerkinExpand φ x` at a point `r` where all basis
functions are differentiable:
$\nabla (\sum_k x_k \varphi_k)(\mathbf{r}) = \sum_k x_k \nabla \varphi_k(\mathbf{r})$. -/
theorem gradient_galerkinExpand {n : ℕ} {φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} (hdiff : ∀ k, DifferentiableAt ℝ (φ k) r) (x : Fin n → ℝ) :
    gradient (galerkinExpand φ x) r = ∑ k : Fin n, x k • gradient (φ k) r := by
  rw [galerkinExpand_def,
    gradient_finsetSum Finset.univ (fun k y ↦ x k * φ k y) fun k _ ↦ (hdiff k).const_mul (x k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change gradient (x k • φ k) r = x k • gradient (φ k) r
  rw [TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]

/-- Finite element stiffness matrix $S \in \mathbb{R}^{n \times n}$ with entries
$S_{ij} = \int_\Omega \frac{1}{2}\langle \nabla\varphi_j, \nabla\varphi_i\rangle$
$= \mathrm{ksEnergyForm}(0, \Omega, \varphi_j, \varphi_i)$. -/
@[expose] def galerkinStiffnessMatrix {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ksEnergyForm 0 Ω (φ j) (φ i)

/-- Function-level unfolding equation for `galerkinStiffnessMatrix`. -/
theorem galerkinStiffnessMatrix_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) :
    galerkinStiffnessMatrix Ω φ = Matrix.of fun i j ↦ ksEnergyForm 0 Ω (φ j) (φ i) :=
  rfl

@[simp, grind =]
theorem galerkinStiffnessMatrix_apply {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) (i j : Fin n) :
    galerkinStiffnessMatrix Ω φ i j = ksEnergyForm 0 Ω (φ j) (φ i) :=
  rfl

/-- Finite element mass matrix $M \in \mathbb{R}^{n \times n}$ with entries
$M_{ij} = \int_\Omega \varphi_j(\mathbf{r})\varphi_i(\mathbf{r})\,\mathrm{d}\mathbf{r}$. -/
@[expose] def galerkinMassMatrix {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ r in Ω, φ j r * φ i r

/-- Function-level unfolding equation for `galerkinMassMatrix`. -/
theorem galerkinMassMatrix_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) :
    galerkinMassMatrix Ω φ = Matrix.of fun i j ↦ ∫ r in Ω, φ j r * φ i r :=
  rfl

@[simp, grind =]
theorem galerkinMassMatrix_apply {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) (i j : Fin n) :
    galerkinMassMatrix Ω φ i j = ∫ r in Ω, φ j r * φ i r :=
  rfl

/-- Finite element Kohn--Sham Hamiltonian matrix $A \in \mathbb{R}^{n \times n}$ for effective
potential `V` on `Ω`, with entries
$A_{ij} = \int_\Omega \left(\frac{1}{2}\langle \nabla\varphi_j, \nabla\varphi_i\rangle +
V\varphi_j\varphi_i\right)\mathrm{d}\mathbf{r}
= \mathrm{ksEnergyForm}(V, \Omega, \varphi_j, \varphi_i)$. -/
@[expose] def galerkinHamiltonianMatrix {n : ℕ} (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ksEnergyForm V Ω (φ j) (φ i)

/-- Function-level unfolding equation for `galerkinHamiltonianMatrix`. -/
theorem galerkinHamiltonianMatrix_def {n : ℕ} (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) :
    galerkinHamiltonianMatrix V Ω φ = Matrix.of fun i j ↦ ksEnergyForm V Ω (φ j) (φ i) :=
  rfl

@[simp, grind =]
theorem galerkinHamiltonianMatrix_apply {n : ℕ} (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ)
    (i j : Fin n) :
    galerkinHamiltonianMatrix V Ω φ i j = ksEnergyForm V Ω (φ j) (φ i) :=
  rfl

@[simp, grind =]
theorem galerkinHamiltonianMatrix_zero {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) :
    galerkinHamiltonianMatrix 0 Ω φ = galerkinStiffnessMatrix Ω φ :=
  rfl

/-- Finite element Poisson right-hand side load vector $\mathbf{b} \in \mathbb{R}^n$ with
components $b_i = \int_\Omega 4\pi \rho(\mathbf{r})\varphi_i(\mathbf{r})\,\mathrm{d}\mathbf{r}$. -/
@[expose] def galerkinPoissonRhs {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) :
    Fin n → ℝ :=
  fun i ↦ ∫ r in Ω, 4 * Real.pi * ρ r * φ i r

/-- Function-level unfolding equation for `galerkinPoissonRhs`. -/
theorem galerkinPoissonRhs_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) :
    galerkinPoissonRhs Ω ρ φ = fun i ↦ ∫ r in Ω, 4 * Real.pi * ρ r * φ i r :=
  rfl

@[simp, grind =]
theorem galerkinPoissonRhs_apply {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin n) :
    galerkinPoissonRhs Ω ρ φ i = ∫ r in Ω, 4 * Real.pi * ρ r * φ i r :=
  rfl

/-! ### 2. Symmetry, Quadratic Forms, Definiteness, and Variational Equivalence -/

/-- Symmetry of the Galerkin stiffness matrix `galerkinStiffnessMatrix Ω φ`. -/
@[simp]
theorem isSymm_galerkinStiffnessMatrix {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) :
    (galerkinStiffnessMatrix Ω φ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, galerkinStiffnessMatrix_apply]
  exact ksEnergyForm_comm 0 Ω (φ i) (φ j)

/-- Symmetry of the Galerkin mass matrix `galerkinMassMatrix Ω φ`. -/
@[simp]
theorem isSymm_galerkinMassMatrix {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) :
    (galerkinMassMatrix Ω φ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, galerkinMassMatrix_apply]
  exact congrArg (integral (volume.restrict Ω)) (funext fun _ ↦ mul_comm _ _)

/-- Symmetry of the Galerkin Kohn--Sham Hamiltonian matrix `galerkinHamiltonianMatrix V Ω φ`. -/
@[simp]
theorem isSymm_galerkinHamiltonianMatrix {n : ℕ} (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) :
    (galerkinHamiltonianMatrix V Ω φ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, galerkinHamiltonianMatrix_apply]
  exact ksEnergyForm_comm V Ω (φ i) (φ j)

/-- Exact mass matrix quadratic form identity:
$x^\top M x = \int_\Omega \left(\sum_{k=1}^n x_k \varphi_k(\mathbf{r})\right)^2
\mathrm{d}\mathbf{r}$
when pairwise basis products are integrable on `Ω`. -/
theorem dotProduct_galerkinMassMatrix_mulVec {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hint : ∀ i j, IntegrableOn (fun r ↦ φ i r * φ j r) Ω volume) (x : Fin n → ℝ) :
    x ⬝ᵥ (galerkinMassMatrix Ω φ *ᵥ x) = ∫ r in Ω, (galerkinExpand φ x r) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, galerkinMassMatrix_apply, Finset.mul_sum,
    ← integral_mul_const, ← integral_const_mul]
  have hint_term : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun r ↦ ∑ j : Fin n, x i * (x j * (φ j r * φ i r))) (volume.restrict Ω) :=
    fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((hint j i).const_mul (x j)).const_mul (x i)
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, ∫ r in Ω, x i * (φ j r * φ i r * x j)) =
        ∫ r in Ω, ∑ j : Fin n, x i * (x j * (φ j r * φ i r)) := by
    intro i
    have hcomm : (∑ j : Fin n, ∫ r in Ω, x i * (φ j r * φ i r * x j)) =
        ∑ j : Fin n, ∫ r in Ω, x i * (x j * (φ j r * φ i r)) :=
      Finset.sum_congr rfl fun j _ ↦
        congrArg (integral (volume.restrict Ω)) (funext fun _ ↦ by ring)
    rw [hcomm, ← integral_finsetSum Finset.univ fun j _ ↦
      ((hint j i).const_mul (x j)).const_mul (x i)]
  simp_rw [hinner]
  rw [← integral_finsetSum Finset.univ hint_term]
  refine congrArg (integral (volume.restrict Ω)) (funext fun r ↦ ?_)
  simp only [galerkinExpand_apply, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact stiffness matrix quadratic form identity:
$x^\top S x = \int_\Omega \frac{1}{2} \left\|\nabla \left(\sum_{k=1}^n x_k
\varphi_k\right)(\mathbf{r})\right\|^2 \mathrm{d}\mathbf{r}$
when every basis function is differentiable and pairwise gradient inner products are integrable
on `Ω`. -/
theorem dotProduct_galerkinStiffnessMatrix_mulVec {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ} (hdiff : ∀ k, Differentiable ℝ (φ k))
    (hint : ∀ i j, IntegrableOn (fun r ↦ ⟪gradient (φ i) r, gradient (φ j) r⟫_ℝ) Ω volume)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (galerkinStiffnessMatrix Ω φ *ᵥ x) =
      ∫ r in Ω, (1 / 2 : ℝ) * ‖gradient (galerkinExpand φ x) r‖ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, galerkinStiffnessMatrix_apply,
    ksEnergyForm_zero_potential, Finset.mul_sum, ← integral_mul_const, ← integral_const_mul]
  have hint_term : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun r ↦ ∑ j : Fin n,
        x i * (x j * ((1 / 2 : ℝ) * ⟪gradient (φ j) r, gradient (φ i) r⟫_ℝ)))
        (volume.restrict Ω) :=
    fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (((hint j i).const_mul (1 / 2 : ℝ)).const_mul (x j)).const_mul (x i)
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, ∫ r in Ω,
        x i * ((1 / 2 : ℝ) * ⟪gradient (φ j) r, gradient (φ i) r⟫_ℝ * x j)) =
        ∫ r in Ω, ∑ j : Fin n,
          x i * (x j * ((1 / 2 : ℝ) * ⟪gradient (φ j) r, gradient (φ i) r⟫_ℝ)) := by
    intro i
    have hcomm : (∑ j : Fin n, ∫ r in Ω,
        x i * ((1 / 2 : ℝ) * ⟪gradient (φ j) r, gradient (φ i) r⟫_ℝ * x j)) =
        ∑ j : Fin n, ∫ r in Ω,
          x i * (x j * ((1 / 2 : ℝ) * ⟪gradient (φ j) r, gradient (φ i) r⟫_ℝ)) :=
      Finset.sum_congr rfl fun j _ ↦
        congrArg (integral (volume.restrict Ω)) (funext fun _ ↦ by ring)
    rw [hcomm, ← integral_finsetSum Finset.univ fun j _ ↦
      (((hint j i).const_mul (1 / 2 : ℝ)).const_mul (x j)).const_mul (x i)]
  simp_rw [hinner]
  rw [← integral_finsetSum Finset.univ hint_term]
  refine congrArg (integral (volume.restrict Ω)) (funext fun r ↦ ?_)
  rw [← real_inner_self_eq_norm_sq, gradient_galerkinExpand (fun k ↦ hdiff k r) x]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm]
  ring

/-- Exact Kohn--Sham Hamiltonian matrix quadratic form identity:
$x^\top A x = \mathrm{ksEnergyForm}(V, \Omega, \psi^h, \psi^h)$ where
$\psi^h = \sum_{k=1}^n x_k \varphi_k$. -/
theorem dotProduct_galerkinHamiltonianMatrix_mulVec {n : ℕ}
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ} (hdiff : ∀ k, Differentiable ℝ (φ k))
    (hint : ∀ i j, IntegrableOn
      (fun r ↦ (1 / 2 : ℝ) * ⟪gradient (φ i) r, gradient (φ j) r⟫_ℝ + V r * φ i r * φ j r)
      Ω volume)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (galerkinHamiltonianMatrix V Ω φ *ᵥ x) =
      ksEnergyForm V Ω (galerkinExpand φ x) (galerkinExpand φ x) := by
  simp only [dotProduct, Matrix.mulVec, galerkinHamiltonianMatrix_apply, ksEnergyForm_def,
    Finset.mul_sum, ← integral_mul_const, ← integral_const_mul]
  have hint_term : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun r ↦ ∑ j : Fin n, x i * (x j *
        ((1 / 2 : ℝ) * ⟪gradient (φ j) r, gradient (φ i) r⟫_ℝ + V r * φ j r * φ i r)))
        (volume.restrict Ω) :=
    fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((hint j i).const_mul (x j)).const_mul (x i)
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, ∫ r in Ω, x i *
        (((1 / 2 : ℝ) * ⟪gradient (φ j) r, gradient (φ i) r⟫_ℝ + V r * φ j r * φ i r) * x j)) =
        ∫ r in Ω, ∑ j : Fin n, x i * (x j *
          ((1 / 2 : ℝ) * ⟪gradient (φ j) r, gradient (φ i) r⟫_ℝ + V r * φ j r * φ i r)) := by
    intro i
    have hcomm : (∑ j : Fin n, ∫ r in Ω, x i *
        (((1 / 2 : ℝ) * ⟪gradient (φ j) r, gradient (φ i) r⟫_ℝ + V r * φ j r * φ i r) * x j)) =
        ∑ j : Fin n, ∫ r in Ω, x i * (x j *
          ((1 / 2 : ℝ) * ⟪gradient (φ j) r, gradient (φ i) r⟫_ℝ + V r * φ j r * φ i r)) :=
      Finset.sum_congr rfl fun j _ ↦
        congrArg (integral (volume.restrict Ω)) (funext fun _ ↦ by ring)
    rw [hcomm, ← integral_finsetSum Finset.univ fun j _ ↦
      ((hint j i).const_mul (x j)).const_mul (x i)]
  simp_rw [hinner]
  rw [← integral_finsetSum Finset.univ hint_term]
  refine congrArg (integral (volume.restrict Ω)) (funext fun r ↦ ?_)
  rw [gradient_galerkinExpand (fun k ↦ hdiff k r) x]
  simp only [galerkinExpand_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm]
  ring

/-- The Galerkin mass matrix `galerkinMassMatrix Ω φ` is positive semidefinite whenever pairwise
basis products are integrable on `Ω`. -/
theorem posSemidef_galerkinMassMatrix {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hint : ∀ i j, IntegrableOn (fun r ↦ φ i r * φ j r) Ω volume) :
    (galerkinMassMatrix Ω φ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, galerkinMassMatrix_apply]
    exact congrArg (integral (volume.restrict Ω)) (funext fun _ ↦ mul_comm _ _)
  · rw [star_trivial, dotProduct_galerkinMassMatrix_mulVec hint x]
    exact integral_nonneg fun _ ↦ sq_nonneg _

/-- The Galerkin mass matrix `galerkinMassMatrix Ω φ` is positive definite whenever pairwise
basis products are integrable on `Ω` and every nonzero coefficient vector produces a strictly
positive $L^2(\Omega)$ squared norm. -/
theorem posDef_galerkinMassMatrix {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hint : ∀ i j, IntegrableOn (fun r ↦ φ i r * φ j r) Ω volume)
    (hpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < ∫ r in Ω, (galerkinExpand φ x r) ^ 2) :
    (galerkinMassMatrix Ω φ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, galerkinMassMatrix_apply]
    exact congrArg (integral (volume.restrict Ω)) (funext fun _ ↦ mul_comm _ _)
  · rw [star_trivial, dotProduct_galerkinMassMatrix_mulVec hint x]
    exact hpos x hx

/-- The Galerkin stiffness matrix `galerkinStiffnessMatrix Ω φ` is positive semidefinite when all
basis functions are differentiable and pairwise gradient inner products are integrable on `Ω`. -/
theorem posSemidef_galerkinStiffnessMatrix {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ} (hdiff : ∀ k, Differentiable ℝ (φ k))
    (hint : ∀ i j, IntegrableOn (fun r ↦ ⟪gradient (φ i) r, gradient (φ j) r⟫_ℝ) Ω volume) :
    (galerkinStiffnessMatrix Ω φ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, galerkinStiffnessMatrix_apply]
    exact ksEnergyForm_comm 0 Ω (φ i) (φ j)
  · rw [star_trivial, dotProduct_galerkinStiffnessMatrix_mulVec hdiff hint x]
    exact integral_nonneg fun _ ↦ by positivity

/-- Testing `ksEnergyForm V Ω (φ i) ·` against a Galerkin expansion `galerkinExpand φ x` yields
the `i`-th entry of `galerkinHamiltonianMatrix V Ω φ *ᵥ x`. -/
theorem ksEnergyForm_galerkinExpand_right {n : ℕ} {V : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : ∀ k, Differentiable ℝ (φ k))
    (hintA : ∀ i j, IntegrableOn
      (fun r ↦ (1 / 2 : ℝ) * ⟪gradient (φ i) r, gradient (φ j) r⟫_ℝ + V r * φ i r * φ j r)
      Ω volume)
    (x : Fin n → ℝ) (i : Fin n) :
    ksEnergyForm V Ω (φ i) (galerkinExpand φ x) = (galerkinHamiltonianMatrix V Ω φ *ᵥ x) i := by
  simp only [Matrix.mulVec, dotProduct, galerkinHamiltonianMatrix_apply, ksEnergyForm_def,
    ← integral_mul_const]
  have hcomm : (∑ j : Fin n, ∫ r in Ω,
      ((1 / 2 : ℝ) * ⟪gradient (φ j) r, gradient (φ i) r⟫_ℝ + V r * φ j r * φ i r) * x j) =
      ∑ j : Fin n, ∫ r in Ω,
        x j * ((1 / 2 : ℝ) * ⟪gradient (φ j) r, gradient (φ i) r⟫_ℝ + V r * φ j r * φ i r) :=
    congrArg (Finset.sum (Finset.univ : Finset (Fin n)) (M := ℝ)) (funext fun _ ↦
      congrArg (integral (volume.restrict Ω)) (funext fun _ ↦ mul_comm _ _))
  rw [hcomm, ← integral_finsetSum (Finset.univ : Finset (Fin n))
    fun j _ ↦ (hintA j i).const_mul (x j)]
  refine congrArg (integral (volume.restrict Ω)) (funext fun r ↦ ?_)
  rw [gradient_galerkinExpand (fun k ↦ hdiff k r) x]
  simp only [galerkinExpand_apply, inner_sum, inner_smul_right, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm]
  ring

/-- Testing `∫ r in Ω, φ i r * ·` against a Galerkin expansion `galerkinExpand φ x` yields the
`i`-th entry of `galerkinMassMatrix Ω φ *ᵥ x`. -/
theorem integral_mul_galerkinExpand {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hintM : ∀ i j, IntegrableOn (fun r ↦ φ i r * φ j r) Ω volume)
    (x : Fin n → ℝ) (i : Fin n) :
    ∫ r in Ω, φ i r * galerkinExpand φ x r = (galerkinMassMatrix Ω φ *ᵥ x) i := by
  simp only [Matrix.mulVec, dotProduct, galerkinMassMatrix_apply, ← integral_mul_const]
  have hcomm : (∑ j : Fin n, ∫ r in Ω, φ j r * φ i r * x j) =
      ∑ j : Fin n, ∫ r in Ω, x j * (φ j r * φ i r) :=
    congrArg (Finset.sum (Finset.univ : Finset (Fin n)) (M := ℝ)) (funext fun _ ↦
      congrArg (integral (volume.restrict Ω)) (funext fun _ ↦ mul_comm _ _))
  rw [hcomm, ← integral_finsetSum (Finset.univ : Finset (Fin n))
    fun j _ ↦ (hintM j i).const_mul (x j)]
  refine congrArg (integral (volume.restrict Ω)) (funext fun r ↦ ?_)
  simp only [galerkinExpand_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact discrete Galerkin equivalence for the Kohn--Sham eigenvalue problem (`eq:evp-vh`):
testing the weak form against every finite element basis function $\varphi_i$ is equivalent to
the generalized matrix eigenvalue equation $A x = \varepsilon M x$. -/
theorem forall_ksEnergyForm_eq_iff_mulVec_eq {n : ℕ} {V : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : ∀ k, Differentiable ℝ (φ k))
    (hintA : ∀ i j, IntegrableOn
      (fun r ↦ (1 / 2 : ℝ) * ⟪gradient (φ i) r, gradient (φ j) r⟫_ℝ + V r * φ i r * φ j r)
      Ω volume)
    (hintM : ∀ i j, IntegrableOn (fun r ↦ φ i r * φ j r) Ω volume)
    (x : Fin n → ℝ) (ε : ℝ) :
    (∀ i, ksEnergyForm V Ω (φ i) (galerkinExpand φ x) =
      ε * ∫ r in Ω, φ i r * galerkinExpand φ x r) ↔
      galerkinHamiltonianMatrix V Ω φ *ᵥ x = ε • (galerkinMassMatrix Ω φ *ᵥ x) := by
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [ksEnergyForm_galerkinExpand_right hdiff hintA, integral_mul_galerkinExpand hintM,
    Pi.smul_apply, smul_eq_mul]

/-- Exact discrete Galerkin equivalence for the Hartree Poisson linear system (`eq:ls-har`):
testing the zero-potential weak form against every basis function $\varphi_i$ is equivalent to
$S \Phi = \mathbf{b}$. -/
theorem forall_ksEnergyForm_zero_eq_iff_mulVec_eq {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {φ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : ∀ k, Differentiable ℝ (φ k))
    (hint : ∀ i j, IntegrableOn (fun r ↦ ⟪gradient (φ i) r, gradient (φ j) r⟫_ℝ) Ω volume)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (Φ : Fin n → ℝ) :
    (∀ i, ksEnergyForm 0 Ω (φ i) (galerkinExpand φ Φ) = galerkinPoissonRhs Ω ρ φ i) ↔
      galerkinStiffnessMatrix Ω φ *ᵥ Φ = galerkinPoissonRhs Ω ρ φ := by
  have hint0 : ∀ i j, IntegrableOn
      (fun r ↦ (1 / 2 : ℝ) * ⟪gradient (φ i) r, gradient (φ j) r⟫_ℝ +
        (0 : EuclideanSpace ℝ (Fin 3) → ℝ) r * φ i r * φ j r)
      Ω volume := by
    intro i j
    refine ((hint i j).const_mul (1 / 2 : ℝ)).congr (Filter.Eventually.of_forall fun _ ↦ ?_)
    simp
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [ksEnergyForm_galerkinExpand_right (V := 0) hdiff hint0, galerkinHamiltonianMatrix_zero]

/-- Generalized $M$-orthogonality of eigenvectors with distinct eigenvalues for symmetric matrices
`A` and `M`: if $A x_1 = \varepsilon_1 M x_1$, $A x_2 = \varepsilon_2 M x_2$, and
$\varepsilon_1 \neq \varepsilon_2$, then $x_1^\top M x_2 = 0$. -/
theorem dotProduct_mulVec_eq_zero_of_isSymm_eigenpair {n : Type*} [Fintype n]
    {A M : Matrix n n ℝ} (hA : A.IsSymm) (hM : M.IsSymm) {x₁ x₂ : n → ℝ} {ε₁ ε₂ : ℝ}
    (heig₁ : A *ᵥ x₁ = ε₁ • (M *ᵥ x₁)) (heig₂ : A *ᵥ x₂ = ε₂ • (M *ᵥ x₂))
    (hne : ε₁ ≠ ε₂) :
    x₁ ⬝ᵥ (M *ᵥ x₂) = 0 := by
  have hsymm_dot : ∀ (B : Matrix n n ℝ) (u v : n → ℝ),
      B.IsSymm → (B *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (B *ᵥ v) := by
    intro B u v hB
    calc (B *ᵥ u) ⬝ᵥ v = (Bᵀ *ᵥ u) ⬝ᵥ v := by rw [hB.eq]
      _ = (u ᵥ* B) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = u ⬝ᵥ (B *ᵥ v) := (Matrix.dotProduct_mulVec u B v).symm
  have h1 : (A *ᵥ x₁) ⬝ᵥ x₂ = ε₁ * (x₁ ⬝ᵥ (M *ᵥ x₂)) := by
    rw [heig₁, smul_dotProduct, smul_eq_mul, hsymm_dot M x₁ x₂ hM]
  have h2 : (A *ᵥ x₁) ⬝ᵥ x₂ = ε₂ * (x₁ ⬝ᵥ (M *ᵥ x₂)) := by
    rw [hsymm_dot A x₁ x₂ hA, heig₂, dotProduct_smul, smul_eq_mul]
  have hdiff : (ε₁ - ε₂) * (x₁ ⬝ᵥ (M *ᵥ x₂)) = 0 := by linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

/-! ### 3. Residual-Based A Posteriori Error Indicators and Core--Valence Splitting -/

/-- Element residual $\mathcal{R}_{K,\mathrm{KS}}(\psi)(\mathbf{r}) = (\hat{H}\psi)(\mathbf{r}) -
\varepsilon \psi(\mathbf{r})$ for the Kohn--Sham eigenvalue equation (`eq:indi-ks`). -/
@[expose] def ksElementResidual (Hψ ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Hψ r - ε * ψ r

/-- Function-level unfolding equation for `ksElementResidual`. -/
theorem ksElementResidual_def (Hψ ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ) :
    ksElementResidual Hψ ψ ε = fun r ↦ Hψ r - ε * ψ r :=
  rfl

@[simp, grind =]
theorem ksElementResidual_apply (Hψ ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    ksElementResidual Hψ ψ ε r = Hψ r - ε * ψ r :=
  rfl

/-- Element residual $\mathcal{R}_{K,\mathrm{Har}}(\phi)(\mathbf{r}) = \nabla^2\phi(\mathbf{r}) +
4\pi\rho(\mathbf{r})$ for the Hartree Poisson equation (`eq:indi-poisson`). -/
@[expose] def hartreeElementResidual (laplacianφ ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  laplacianφ r + 4 * Real.pi * ρ r

/-- Function-level unfolding equation for `hartreeElementResidual`. -/
theorem hartreeElementResidual_def (laplacianφ ρ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    hartreeElementResidual laplacianφ ρ = fun r ↦ laplacianφ r + 4 * Real.pi * ρ r :=
  rfl

@[simp, grind =]
theorem hartreeElementResidual_apply (laplacianφ ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    hartreeElementResidual laplacianφ ρ r = laplacianφ r + 4 * Real.pi * ρ r :=
  rfl

/-- Normal gradient jump $\mathcal{J}_e(u)(\mathbf{r}) =
\langle \nabla u|_K(\mathbf{r}) - \nabla u|_J(\mathbf{r}), \mathbf{n}_e(\mathbf{r})\rangle$ across
an inter-element face `e` with outward unit normal `n`. -/
@[expose] def faceNormalJump (gradK gradJ n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪gradK r - gradJ r, n r⟫_ℝ

/-- Function-level unfolding equation for `faceNormalJump`. -/
theorem faceNormalJump_def (gradK gradJ n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    faceNormalJump gradK gradJ n = fun r ↦ ⟪gradK r - gradJ r, n r⟫_ℝ :=
  rfl

@[simp, grind =]
theorem faceNormalJump_apply (gradK gradJ n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    faceNormalJump gradK gradJ n r = ⟪gradK r - gradJ r, n r⟫_ℝ :=
  rfl

/-- Residual-based *a posteriori* error indicator $\eta_{K,\mathrm{KS}}$ (`eq:indi-ks`,
`eq:indi-ks-1`, `eq:indi-ks-2`) on element `K` of diameter `hK` with faces indexed by `ι` of
diameters `he`, summed over `p` orbitals with element residuals `res` and face jumps `jump`. -/
@[expose] def ksElementIndicator {ι : Type*} [Fintype ι] (p : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (face : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hK : ℝ) (he : ι → ℝ)
    (res : Fin p → EuclideanSpace ℝ (Fin 3) → ℝ)
    (jump : ι → Fin p → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  Real.sqrt
    (hK ^ 2 * (∑ l : Fin p, ∫ r in K, (res l r) ^ 2) +
      ∑ e : ι, (1 / 2 : ℝ) * he e * (∑ l : Fin p, ∫ r in face e, (jump e l r) ^ 2))

/-- Unfolding equation for `ksElementIndicator`. -/
theorem ksElementIndicator_def {ι : Type*} [Fintype ι] (p : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (face : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hK : ℝ) (he : ι → ℝ)
    (res : Fin p → EuclideanSpace ℝ (Fin 3) → ℝ)
    (jump : ι → Fin p → EuclideanSpace ℝ (Fin 3) → ℝ) :
    ksElementIndicator p K face hK he res jump =
      Real.sqrt
        (hK ^ 2 * (∑ l : Fin p, ∫ r in K, (res l r) ^ 2) +
          ∑ e : ι, (1 / 2 : ℝ) * he e * (∑ l : Fin p, ∫ r in face e, (jump e l r) ^ 2)) :=
  rfl

/-- Residual-based *a posteriori* error indicator $\eta_{K,\mathrm{Har}}$ (`eq:indi-poisson`)
for the Hartree Poisson equation on element `K`. -/
@[expose] def hartreeElementIndicator {ι : Type*} [Fintype ι]
    (K : Set (EuclideanSpace ℝ (Fin 3))) (face : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hK : ℝ) (he : ι → ℝ)
    (res : EuclideanSpace ℝ (Fin 3) → ℝ)
    (jump : ι → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  Real.sqrt
    (hK ^ 2 * (∫ r in K, (res r) ^ 2) +
      ∑ e : ι, (1 / 2 : ℝ) * he e * (∫ r in face e, (jump e r) ^ 2))

/-- Unfolding equation for `hartreeElementIndicator`. -/
theorem hartreeElementIndicator_def {ι : Type*} [Fintype ι]
    (K : Set (EuclideanSpace ℝ (Fin 3))) (face : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hK : ℝ) (he : ι → ℝ)
    (res : EuclideanSpace ℝ (Fin 3) → ℝ)
    (jump : ι → EuclideanSpace ℝ (Fin 3) → ℝ) :
    hartreeElementIndicator K face hK he res jump =
      Real.sqrt
        (hK ^ 2 * (∫ r in K, (res r) ^ 2) +
          ∑ e : ι, (1 / 2 : ℝ) * he e * (∫ r in face e, (jump e r) ^ 2)) :=
  rfl

/-- `hartreeElementIndicator` coincides with the single-orbital (`p = 1`) specialization of
`ksElementIndicator`. -/
theorem hartreeElementIndicator_eq_ksElementIndicator_one {ι : Type*} [Fintype ι]
    (K : Set (EuclideanSpace ℝ (Fin 3))) (face : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hK : ℝ) (he : ι → ℝ)
    (res : EuclideanSpace ℝ (Fin 3) → ℝ)
    (jump : ι → EuclideanSpace ℝ (Fin 3) → ℝ) :
    hartreeElementIndicator K face hK he res jump =
      ksElementIndicator 1 K face hK he (fun _ ↦ res) (fun e _ ↦ jump e) := by
  simp [hartreeElementIndicator_def, ksElementIndicator_def]

/-- Combined Kohn--Sham + Hartree *a posteriori* error indicator
$\eta_{K,\mathrm{KS+Har}} = \sqrt{\eta_{K,\mathrm{Har}}^2 + \eta_{K,\mathrm{KS}}^2}$
(`eq:indi-kshar`). -/
@[expose] def combinedElementIndicator (ηHar ηKS : ℝ) : ℝ :=
  Real.sqrt (ηHar ^ 2 + ηKS ^ 2)

/-- Unfolding equation for `combinedElementIndicator`. -/
theorem combinedElementIndicator_def (ηHar ηKS : ℝ) :
    combinedElementIndicator ηHar ηKS = Real.sqrt (ηHar ^ 2 + ηKS ^ 2) :=
  rfl

/-- Nonnegativity of `ksElementIndicator`. -/
theorem ksElementIndicator_nonneg {ι : Type*} [Fintype ι] (p : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (face : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hK : ℝ) (he : ι → ℝ)
    (res : Fin p → EuclideanSpace ℝ (Fin 3) → ℝ)
    (jump : ι → Fin p → EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ ksElementIndicator p K face hK he res jump :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `hartreeElementIndicator`. -/
theorem hartreeElementIndicator_nonneg {ι : Type*} [Fintype ι]
    (K : Set (EuclideanSpace ℝ (Fin 3))) (face : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hK : ℝ) (he : ι → ℝ)
    (res : EuclideanSpace ℝ (Fin 3) → ℝ)
    (jump : ι → EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ hartreeElementIndicator K face hK he res jump :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `combinedElementIndicator`. -/
theorem combinedElementIndicator_nonneg (ηHar ηKS : ℝ) :
    0 ≤ combinedElementIndicator ηHar ηKS :=
  Real.sqrt_nonneg _

/-- Squared formula for `ksElementIndicator` when face diameters are nonnegative. -/
theorem ksElementIndicator_sq {ι : Type*} [Fintype ι] (p : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (face : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hK : ℝ) {he : ι → ℝ} (hhe : ∀ e, 0 ≤ he e)
    (res : Fin p → EuclideanSpace ℝ (Fin 3) → ℝ)
    (jump : ι → Fin p → EuclideanSpace ℝ (Fin 3) → ℝ) :
    (ksElementIndicator p K face hK he res jump) ^ 2 =
      hK ^ 2 * (∑ l : Fin p, ∫ r in K, (res l r) ^ 2) +
        ∑ e : ι, (1 / 2 : ℝ) * he e * (∑ l : Fin p, ∫ r in face e, (jump e l r) ^ 2) := by
  rw [ksElementIndicator_def]
  refine Real.sq_sqrt (add_nonneg ?_ ?_)
  · exact mul_nonneg (sq_nonneg hK)
      (Finset.sum_nonneg fun l _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  · refine Finset.sum_nonneg fun e _ ↦ mul_nonneg ?_ ?_
    · exact mul_nonneg (by norm_num) (hhe e)
    · exact Finset.sum_nonneg fun l _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Vanishing characterization of `ksElementIndicator`: for strictly positive element and face
diameters, $\eta_{K,\mathrm{KS}} = 0$ if and only if every orbital element residual has zero
$L^2(K)$ integral and every face normal jump has zero $L^2(e)$ integral. -/
theorem ksElementIndicator_eq_zero_iff {ι : Type*} [Fintype ι] (p : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (face : ι → Set (EuclideanSpace ℝ (Fin 3)))
    {hK : ℝ} (hhK : 0 < hK) {he : ι → ℝ} (hhe : ∀ e, 0 < he e)
    (res : Fin p → EuclideanSpace ℝ (Fin 3) → ℝ)
    (jump : ι → Fin p → EuclideanSpace ℝ (Fin 3) → ℝ) :
    ksElementIndicator p K face hK he res jump = 0 ↔
      (∀ l, ∫ r in K, (res l r) ^ 2 = 0) ∧
        (∀ e l, ∫ r in face e, (jump e l r) ^ 2 = 0) := by
  have hhe0 : ∀ e, 0 ≤ he e := fun e ↦ (hhe e).le
  constructor
  · intro h0
    have hsq0 : (ksElementIndicator p K face hK he res jump) ^ 2 = 0 := by simp [h0]
    rw [ksElementIndicator_sq p K face hK hhe0 res jump] at hsq0
    have hA_nonneg : 0 ≤ hK ^ 2 * (∑ l : Fin p, ∫ r in K, (res l r) ^ 2) :=
      mul_nonneg (sq_nonneg hK)
        (Finset.sum_nonneg fun l _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    have hB_nonneg : 0 ≤ ∑ e : ι,
        (1 / 2 : ℝ) * he e * (∑ l : Fin p, ∫ r in face e, (jump e l r) ^ 2) := by
      refine Finset.sum_nonneg fun e _ ↦ mul_nonneg (mul_nonneg (by norm_num) (hhe0 e)) ?_
      exact Finset.sum_nonneg fun l _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hA0 : hK ^ 2 * (∑ l : Fin p, ∫ r in K, (res l r) ^ 2) = 0 := by linarith
    have hB0 : ∑ e : ι,
        (1 / 2 : ℝ) * he e * (∑ l : Fin p, ∫ r in face e, (jump e l r) ^ 2) = 0 := by linarith
    have hsumK : ∑ l : Fin p, ∫ r in K, (res l r) ^ 2 = 0 :=
      (mul_eq_zero.mp hA0).resolve_left (pow_ne_zero 2 hhK.ne')
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
        at hsumK
      exact fun l ↦ hsumK l (Finset.mem_univ l)
    · rw [Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ mul_nonneg
        (mul_nonneg (by norm_num) (hhe0 e))
        (Finset.sum_nonneg fun l _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))] at hB0
      intro e
      have he_term := hB0 e (Finset.mem_univ e)
      have hc : (1 / 2 : ℝ) * he e ≠ 0 := mul_ne_zero (by norm_num) (hhe e).ne'
      have hsume : ∑ l : Fin p, ∫ r in face e, (jump e l r) ^ 2 = 0 :=
        (mul_eq_zero.mp he_term).resolve_left hc
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
        at hsume
      exact fun l ↦ hsume l (Finset.mem_univ l)
  · rintro ⟨hres, hjump⟩
    rw [ksElementIndicator_def]
    simp [hres, hjump]

/-- Vanishing characterization of `hartreeElementIndicator` for strictly positive element and
face diameters. -/
theorem hartreeElementIndicator_eq_zero_iff {ι : Type*} [Fintype ι]
    (K : Set (EuclideanSpace ℝ (Fin 3))) (face : ι → Set (EuclideanSpace ℝ (Fin 3)))
    {hK : ℝ} (hhK : 0 < hK) {he : ι → ℝ} (hhe : ∀ e, 0 < he e)
    (res : EuclideanSpace ℝ (Fin 3) → ℝ)
    (jump : ι → EuclideanSpace ℝ (Fin 3) → ℝ) :
    hartreeElementIndicator K face hK he res jump = 0 ↔
      (∫ r in K, (res r) ^ 2 = 0) ∧ (∀ e, ∫ r in face e, (jump e r) ^ 2 = 0) := by
  rw [hartreeElementIndicator_eq_ksElementIndicator_one,
    ksElementIndicator_eq_zero_iff 1 K face hhK hhe]
  simp

/-- Lower bound $\max(\eta_{\mathrm{Har}}, \eta_{\mathrm{KS}}) \le \eta_{\mathrm{KS+Har}}$. -/
theorem max_le_combinedElementIndicator (ηHar ηKS : ℝ) :
    max ηHar ηKS ≤ combinedElementIndicator ηHar ηKS := by
  rw [combinedElementIndicator_def, max_le_iff]
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.le_sqrt_of_sq_le ?_⟩
  · linarith [sq_nonneg ηKS]
  · linarith [sq_nonneg ηHar]

/-- Triangle-inequality upper bound
$\eta_{\mathrm{KS+Har}} \le |\eta_{\mathrm{Har}}| + |\eta_{\mathrm{KS}}|$. -/
theorem combinedElementIndicator_le_abs_add_abs (ηHar ηKS : ℝ) :
    combinedElementIndicator ηHar ηKS ≤ |ηHar| + |ηKS| := by
  rw [combinedElementIndicator_def]
  refine Real.sqrt_le_left (by positivity) |>.mpr ?_
  nlinarith [sq_abs ηHar, sq_abs ηKS, abs_nonneg ηHar, abs_nonneg ηKS]

/-- Exact core--valence Pythagorean splitting identity (`eq:indi-ks-1`, `eq:indi-ks-2`):
splitting $p_1 + p_2$ Kohn--Sham orbitals into a first group of size $p_1$ and a second group of
size $p_2$ partitions the squared element error indicator additively:
$\eta_{K,\mathrm{KS}}^2 = \eta_{K,\mathrm{KS},1}^2 + \eta_{K,\mathrm{KS},2}^2$. -/
theorem ksElementIndicator_sq_add_split {ι : Type*} [Fintype ι] (p₁ p₂ : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (face : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hK : ℝ) {he : ι → ℝ} (hhe : ∀ e, 0 ≤ he e)
    (res : Fin (p₁ + p₂) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (jump : ι → Fin (p₁ + p₂) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    (ksElementIndicator (p₁ + p₂) K face hK he res jump) ^ 2 =
      (ksElementIndicator p₁ K face hK he
        (fun l ↦ res (Fin.castAdd p₂ l)) (fun e l ↦ jump e (Fin.castAdd p₂ l))) ^ 2 +
      (ksElementIndicator p₂ K face hK he
        (fun l ↦ res (Fin.natAdd p₁ l)) (fun e l ↦ jump e (Fin.natAdd p₁ l))) ^ 2 := by
  rw [ksElementIndicator_sq (p₁ + p₂) K face hK hhe res jump,
    ksElementIndicator_sq p₁ K face hK hhe, ksElementIndicator_sq p₂ K face hK hhe]
  have hK_split :
      (∑ l : Fin (p₁ + p₂), ∫ r in K, (res l r) ^ 2) =
        (∑ l : Fin p₁, ∫ r in K, (res (Fin.castAdd p₂ l) r) ^ 2) +
          ∑ l : Fin p₂, ∫ r in K, (res (Fin.natAdd p₁ l) r) ^ 2 :=
    Fin.sum_univ_add _
  have he_split :
      (∑ e : ι, (1 / 2 : ℝ) * he e * (∑ l : Fin (p₁ + p₂), ∫ r in face e, (jump e l r) ^ 2)) =
        (∑ e : ι, (1 / 2 : ℝ) * he e *
            (∑ l : Fin p₁, ∫ r in face e, (jump e (Fin.castAdd p₂ l) r) ^ 2)) +
          ∑ e : ι, (1 / 2 : ℝ) * he e *
            (∑ l : Fin p₂, ∫ r in face e, (jump e (Fin.natAdd p₁ l) r) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Fin.sum_univ_add (fun l : Fin (p₁ + p₂) ↦ ∫ r in face e, (jump e l r) ^ 2), mul_add]
  rw [hK_split, he_split]
  ring

/-- Combined-indicator representation of the core--valence orbital splitting:
$\eta_{K,\mathrm{KS}} = \sqrt{\eta_{K,\mathrm{KS},1}^2 + \eta_{K,\mathrm{KS},2}^2}$. -/
theorem ksElementIndicator_eq_combinedElementIndicator {ι : Type*} [Fintype ι] (p₁ p₂ : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (face : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hK : ℝ) {he : ι → ℝ} (hhe : ∀ e, 0 ≤ he e)
    (res : Fin (p₁ + p₂) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (jump : ι → Fin (p₁ + p₂) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    ksElementIndicator (p₁ + p₂) K face hK he res jump =
      combinedElementIndicator
        (ksElementIndicator p₁ K face hK he
          (fun l ↦ res (Fin.castAdd p₂ l)) (fun e l ↦ jump e (Fin.castAdd p₂ l)))
        (ksElementIndicator p₂ K face hK he
          (fun l ↦ res (Fin.natAdd p₁ l)) (fun e l ↦ jump e (Fin.natAdd p₁ l))) := by
  rw [combinedElementIndicator_def,
    ← ksElementIndicator_sq_add_split p₁ p₂ K face hK hhe res jump,
    Real.sqrt_sq (ksElementIndicator_nonneg _ _ _ _ _ _ _)]

end Papers.arxiv_2411_04661
