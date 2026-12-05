module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodhinanda Chandra, Ryota Hashimoto, Ken
   Kamrin, Kenichi Soga, "Mixed material point method formulation, stabilization, and validation
   for a unified analysis of free-surface and seepage flow", arXiv:2402.11719 (v1),
   https://arxiv.org/abs/2402.11719, DOI: https://doi.org/10.1016/j.jcp.2024.113457. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
public import Papers.arxiv_2402_11719.ContinuumBalance
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Weak Variational Formulation of Unified Free-Surface and Seepage Flow

This module formalizes the boundary conditions and Galerkin weak variational formulation for
coupled free-surface and seepage flow in `arXiv:2402.11719v1` (Chandra, Hashimoto, Kamrin, and
Soga) under standard Lean axioms, building on `Papers.«arxiv-2402.11719».ContinuumBalance`:

1. **Boundary conditions and Frobenius tensor contractions**: Dirichlet displacement boundary
   condition $\boldsymbol{u} = \overline{\boldsymbol{u}}$ on $\Gamma_D$, Cauchy boundary traction
   $\boldsymbol{\sigma} \cdot \boldsymbol{n}$ and Neumann traction condition
   $\boldsymbol{\sigma} \cdot \boldsymbol{n} = \overline{\boldsymbol{t}}$ on $\Gamma_N$, virtual
   displacements vanishing on $\Gamma_D$, symmetric strain-rate projection under the Frobenius
   matrix inner product $\langle \boldsymbol{A}, \boldsymbol{B} \rangle_{\mathbb{R}}$, Brinkman
   viscous dissipation nonnegativity, Cauchy stress contraction, and the pointwise tensor
   divergence-by-parts identity.
2. **Galerkin weak momentum and mass residuals**: the six-term weak momentum residual
   $R^{\mathrm{mom}}(\boldsymbol{u}, p, \delta \boldsymbol{u})$, the weak mass residual
   $R^{\mathrm{mass}}(\boldsymbol{u}, \delta p)$, and the saddle-point skew-adjoint pressure
   coupling identity relating the pressure–divergence and Drumheller buoyancy terms of
   $R^{\mathrm{mom}}$ to $-R^{\mathrm{mass}}(\delta \boldsymbol{u}, p)$.
3. **Strong-to-weak Gauss–Green consistency and 3D Euclidean ball instantiation**: exact integral
   representation $R^{\mathrm{mom}}(\boldsymbol{u}, p, \delta \boldsymbol{u}) = \int_\Omega
   \langle \mathrm{unifiedEquilibriumResidual}(x), \delta \boldsymbol{u}(x) \rangle \,
   \mathrm{d}x$ and vanishing of $R^{\mathrm{mom}}$ and $R^{\mathrm{mass}}$ on any
   `MeasureTheory.IsGaussGreenBoundaryDomain` with measurable disjoint boundary partition
   $\partial \Omega = \Gamma_D \cup \Gamma_N$, together with a concrete non-degenerate
   three-dimensional instantiation on `MeasureTheory.ballGaussGreenBundle3 x₀ R` for a spatially
   varying porous hydrostatic state with mixed hemisphere boundary conditions.

## Main declarations

* `IsDirichletBCOn`, `cauchyTraction`, `IsNeumannTractionBCOn`, `IsVirtualDisplacementOn`
* `inner_velGradMatrix_eq_strainRateMatrix`, `inner_brinkmanShearStress_velGradMatrix`,
  `inner_brinkmanShearStress_nonneg`, `inner_cauchyStress_velGradMatrix`,
  `fderivDivergence_cauchyTraction_transpose`, `fderivDivergence_cauchyTraction_of_isSymm`
* `weakMomentumResidual`, `weakMassResidual`, `pressure_coupling_eq_neg_weakMassResidual`
* `weakMomentumResidual_eq_integral_unifiedEquilibriumResidual`,
  `weakMomentumResidual_eq_zero_of_strong`, `weakMomentumResidual_eq_zero_of_isBounded`,
  `weakMassResidual_eq_zero_of_continuityResidual`, `ball3_hydrostatic_weak_consistency`,
  `ball3_mixed_hemisphere_witness`

## Source correspondence

Corresponds to `article.tex` (`arXiv:2402.11719v1`):
* `\label{eq:dir_BC}` — `IsDirichletBCOn`, `IsVirtualDisplacementOn`,
  `IsDirichletBCOn.sub_isVirtualDisplacementOn`.
* `\label{eq:neu_BC}` — `cauchyTraction`, `IsNeumannTractionBCOn`,
  `inner_cauchyTraction_transpose`.
* `\label{eq:weak_form_momentum}` — `inner_velGradMatrix_eq_strainRateMatrix`,
  `inner_brinkmanShearStress_velGradMatrix`, `inner_brinkmanShearStress_nonneg`,
  `inner_cauchyStress_velGradMatrix`, `fderivDivergence_cauchyTraction_transpose`,
  `fderivDivergence_cauchyTraction_of_isSymm`, `weakMomentumResidual`,
  `pressure_coupling_eq_neg_weakMassResidual`,
  `weakMomentumResidual_eq_integral_unifiedEquilibriumResidual`,
  `weakMomentumResidual_eq_zero_of_strong`, `weakMomentumResidual_eq_zero_of_isBounded`,
  `ball3_hydrostatic_weak_consistency`, `ball3_mixed_hemisphere_witness`.
* `\label{eq:weak_form_mass}` — `weakMassResidual`,
  `weakMassResidual_eq_integral_continuityResidual`,
  `pressure_coupling_eq_neg_weakMassResidual`,
  `weakMassResidual_eq_zero_of_continuityResidual`.

-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2402_11719

/-! ### Boundary Conditions and Frobenius Tensor Contractions -/

section BoundaryAndTensorContractions

variable {d : ℕ}

/-- Pointwise Dirichlet displacement boundary condition
$\boldsymbol{u} = \overline{\boldsymbol{u}}$ on $\Gamma_D \subseteq \mathbb{R}^d$. -/
def IsDirichletBCOn (Γ_D : Set (EuclideanSpace ℝ (Fin d)))
    (u uBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x ∈ Γ_D, u x = uBar x

theorem isDirichletBCOn_def (Γ_D : Set (EuclideanSpace ℝ (Fin d)))
    (u uBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsDirichletBCOn Γ_D u uBar = (∀ x ∈ Γ_D, u x = uBar x) := by rfl

@[simp, grind =] theorem isDirichletBCOn_iff {Γ_D : Set (EuclideanSpace ℝ (Fin d))}
    {u uBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsDirichletBCOn Γ_D u uBar ↔ ∀ x ∈ Γ_D, u x = uBar x := by rfl

/-- Admissible virtual displacement test field vanishing on the Dirichlet boundary $\Gamma_D$:
$\delta \boldsymbol{u}(x) = 0$ for all $x \in \Gamma_D$. -/
def IsVirtualDisplacementOn (Γ_D : Set (EuclideanSpace ℝ (Fin d)))
    (δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x ∈ Γ_D, δu x = 0

theorem isVirtualDisplacementOn_def (Γ_D : Set (EuclideanSpace ℝ (Fin d)))
    (δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsVirtualDisplacementOn Γ_D δu = (∀ x ∈ Γ_D, δu x = 0) := by rfl

@[simp, grind =] theorem isVirtualDisplacementOn_iff {Γ_D : Set (EuclideanSpace ℝ (Fin d))}
    {δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsVirtualDisplacementOn Γ_D δu ↔ ∀ x ∈ Γ_D, δu x = 0 := by rfl

/-- The difference of two displacement fields satisfying the same Dirichlet data on $\Gamma_D$ is
an admissible virtual displacement on $\Gamma_D$. -/
theorem IsDirichletBCOn.sub_isVirtualDisplacementOn {Γ_D : Set (EuclideanSpace ℝ (Fin d))}
    {u₁ u₂ uBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu₁ : IsDirichletBCOn Γ_D u₁ uBar) (hu₂ : IsDirichletBCOn Γ_D u₂ uBar) :
    IsVirtualDisplacementOn Γ_D (fun x ↦ u₁ x - u₂ x) := by
  rw [isVirtualDisplacementOn_iff]
  rw [isDirichletBCOn_iff] at hu₁ hu₂
  intro x hx; rw [hu₁ x hx, hu₂ x hx, sub_self]

/-- Cauchy boundary traction vector $(\boldsymbol{\sigma} \cdot \boldsymbol{n})_i =
\sum_j \sigma_{ij} n_j$ exerted across a surface with outward normal $\boldsymbol{n}$. -/
def cauchyTraction (σ : Matrix (Fin d) (Fin d) ℝ)
    (nVec : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ ∑ j : Fin d, σ i j * nVec j

theorem cauchyTraction_def :
    cauchyTraction (d := d) =
      fun σ nVec ↦ WithLp.toLp 2 fun i : Fin d ↦ ∑ j : Fin d, σ i j * nVec j := by rfl

@[simp, grind =] theorem cauchyTraction_apply (σ : Matrix (Fin d) (Fin d) ℝ)
    (nVec : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    cauchyTraction σ nVec i = ∑ j : Fin d, σ i j * nVec j := by rfl

@[simp] theorem cauchyTraction_zero_left (nVec : EuclideanSpace ℝ (Fin d)) :
    cauchyTraction (0 : Matrix (Fin d) (Fin d) ℝ) nVec = 0 := by ext i; simp

@[simp] theorem cauchyTraction_zero_right (σ : Matrix (Fin d) (Fin d) ℝ) :
    cauchyTraction σ (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext i; simp

/-- For a symmetric stress tensor $\boldsymbol{\sigma}$, `cauchyTraction` is invariant under
matrix transposition. -/
theorem cauchyTraction_transpose_of_isSymm {σ : Matrix (Fin d) (Fin d) ℝ} (hσ : σ.IsSymm)
    (v : EuclideanSpace ℝ (Fin d)) :
    cauchyTraction σ.transpose v = cauchyTraction σ v := by rw [hσ.eq]

/-- Decomposition of Cauchy traction into hydrostatic normal pressure reaction and deviatoric
shear traction. -/
theorem cauchyTraction_cauchyStress (θ p : ℝ) (s : Matrix (Fin d) (Fin d) ℝ)
    (nVec : EuclideanSpace ℝ (Fin d)) :
    cauchyTraction (cauchyStress θ p s) nVec = -(θ * p) • nVec + cauchyTraction s nVec := by
  ext i
  simp only [cauchyTraction_apply, cauchyStress_apply, PiLp.add_apply, PiLp.smul_apply, add_mul,
    Finset.sum_add_distrib, Matrix.one_apply, ite_mul, mul_one, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_eq_mul, neg_mul]

/-- Transpose duality for `cauchyTraction` without symmetry assumptions:
$\langle \boldsymbol{\sigma}^{\mathsf{T}} \delta \boldsymbol{u}, \boldsymbol{n} \rangle =
\langle \boldsymbol{\sigma} \cdot \boldsymbol{n}, \delta \boldsymbol{u} \rangle$. -/
theorem inner_cauchyTraction_transpose (σ : Matrix (Fin d) (Fin d) ℝ)
    (δu nVec : EuclideanSpace ℝ (Fin d)) :
    ⟪cauchyTraction σ.transpose δu, nVec⟫_ℝ = ⟪cauchyTraction σ nVec, δu⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, cauchyTraction_apply,
    Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Pointwise Neumann traction boundary condition
$\boldsymbol{\sigma} \cdot \boldsymbol{n} = \overline{\boldsymbol{t}}$ on
$\Gamma_N \subseteq \mathbb{R}^d$. -/
def IsNeumannTractionBCOn (Γ_N : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (nVec tBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x ∈ Γ_N, cauchyTraction (σ x) (nVec x) = tBar x

theorem isNeumannTractionBCOn_def (Γ_N : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (nVec tBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsNeumannTractionBCOn Γ_N σ nVec tBar =
      (∀ x ∈ Γ_N, cauchyTraction (σ x) (nVec x) = tBar x) := by rfl

@[simp, grind =] theorem isNeumannTractionBCOn_iff {Γ_N : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {nVec tBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsNeumannTractionBCOn Γ_N σ nVec tBar ↔
      ∀ x ∈ Γ_N, cauchyTraction (σ x) (nVec x) = tBar x := by rfl

/-- Contracting any symmetric tensor $\boldsymbol{A}$ against the full velocity gradient
$\nabla \delta \boldsymbol{u}$ under the Frobenius inner product equals its contraction against
the symmetric strain-rate tensor $\dot{\boldsymbol{\varepsilon}}(\delta \boldsymbol{u})$. -/
theorem inner_velGradMatrix_eq_strainRateMatrix
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪A, velGradMatrix δu x⟫_ℝ = ⟪A, strainRateMatrix δu x⟫_ℝ := by
  have htrans : (∑ i : Fin d, ∑ j : Fin d, A i j * velGradMatrix δu x j i) =
      ∑ i : Fin d, ∑ j : Fin d, A i j * velGradMatrix δu x i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA.apply i j]
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, strainRateMatrix_apply]
  have hlin : (∑ i : Fin d, ∑ j : Fin d,
      A i j * (1 / 2 * (velGradMatrix δu x i j + velGradMatrix δu x j i))) =
      (1 / 2 : ℝ) * ((∑ i : Fin d, ∑ j : Fin d, A i j * velGradMatrix δu x i j) +
        (∑ i : Fin d, ∑ j : Fin d, A i j * velGradMatrix δu x j i)) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hlin, htrans]; ring

/-- Brinkman viscous dissipation identity:
$\langle \boldsymbol{s}(\boldsymbol{v}), \nabla \boldsymbol{v} \rangle_{\mathbb{R}} =
2 \mu_e \langle \dot{\boldsymbol{\varepsilon}}(\boldsymbol{v}),
\dot{\boldsymbol{\varepsilon}}(\boldsymbol{v}) \rangle_{\mathbb{R}}$. -/
theorem inner_brinkmanShearStress_velGradMatrix (μ_e : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪brinkmanShearStress μ_e v x, velGradMatrix v x⟫_ℝ =
      2 * μ_e * ⟪strainRateMatrix v x, strainRateMatrix v x⟫_ℝ := by
  rw [inner_velGradMatrix_eq_strainRateMatrix (brinkmanShearStress_isSymm μ_e v x),
    brinkmanShearStress_eq_two_smul_strainRateMatrix, Matrix.frobenius_inner_smul_left,
    RCLike.conj_to_real]

/-- Nonnegativity of Brinkman viscous power dissipation
$\langle \boldsymbol{s}(\boldsymbol{v}), \nabla \boldsymbol{v} \rangle_{\mathbb{R}} \ge 0$ for
$\mu_e \ge 0$. -/
theorem inner_brinkmanShearStress_nonneg {μ_e : ℝ} (hμ : 0 ≤ μ_e)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪brinkmanShearStress μ_e v x, velGradMatrix v x⟫_ℝ := by
  rw [inner_brinkmanShearStress_velGradMatrix]
  exact mul_nonneg (by linarith) real_inner_self_nonneg

/-- Frobenius inner product of the porous Cauchy stress tensor
$\boldsymbol{\sigma} = -\theta p \boldsymbol{I} + \boldsymbol{s}$ with
$\nabla \delta \boldsymbol{u}$ separates into volumetric pressure work
$-\theta p (\nabla \cdot \delta \boldsymbol{u})$ and deviatoric shear work
$\langle \boldsymbol{s}, \nabla \delta \boldsymbol{u} \rangle_{\mathbb{R}}$. -/
theorem inner_cauchyStress_velGradMatrix (θ p : ℝ)
    (s : Matrix (Fin d) (Fin d) ℝ)
    (δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪cauchyStress θ p s, velGradMatrix δu x⟫_ℝ =
      -(θ * p) * fderivDivergence δu x + ⟪s, velGradMatrix δu x⟫_ℝ := by
  have h1 : ⟪(1 : Matrix (Fin d) (Fin d) ℝ), velGradMatrix δu x⟫_ℝ =
      Matrix.trace (velGradMatrix δu x) := by
    simp [Matrix.trace, Matrix.one_apply]
  rw [cauchyStress_def, inner_add_left, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, h1,
    velGradMatrix_trace]

/-- Pointwise divergence-by-parts identity for tensor–vector contraction (general matrix field):
$\nabla \cdot (\boldsymbol{\sigma}^{\mathsf{T}} \delta \boldsymbol{u}) =
\langle \nabla \cdot \boldsymbol{\sigma}, \delta \boldsymbol{u} \rangle +
\langle \boldsymbol{\sigma}, \nabla \delta \boldsymbol{u} \rangle_{\mathbb{R}}$. -/
theorem fderivDivergence_cauchyTraction_transpose
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hσ : ∀ i j, DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hδu : DifferentiableAt ℝ δu x) :
    fderivDivergence (fun y ↦ cauchyTraction (σ y).transpose (δu y)) x =
      ⟪tensorDiv σ x, δu x⟫_ℝ + ⟪σ x, velGradMatrix δu x⟫_ℝ := by
  rw [fderivDivergence_apply]
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ cauchyTraction (σ y).transpose (δu y) j) x (EuclideanSpace.single j 1) =
        ∑ i : Fin d, (fderiv ℝ (fun y ↦ σ y i j) x (EuclideanSpace.single j 1) * δu x i +
          σ x i j * velGradMatrix δu x i j) := by
    intro j
    have hδu_coord : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ δu y i) x := fun i ↦ by
      let pi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
      exact pi.differentiableAt.comp x hδu
    have hsum_diff : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        DifferentiableAt ℝ (fun y ↦ σ y i j * δu y i) x := fun i _ ↦
      (hσ i j).mul (hδu_coord i)
    have hfn : (fun y ↦ cauchyTraction (σ y).transpose (δu y) j) =
        fun y ↦ ∑ i : Fin d, σ y i j * δu y i := by ext y; simp
    rw [hfn, fderiv_fun_sum hsum_diff]
    let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))
    change ev (∑ i : Fin d, fderiv ℝ (fun y ↦ σ y i j * δu y i) x) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change fderiv ℝ ((fun y ↦ σ y i j) * (fun y ↦ δu y i)) x (EuclideanSpace.single j 1) = _
    rw [fderiv_mul (hσ i j) (hδu_coord i)]
    simp only [add_apply, smul_apply, smul_eq_mul, velGradMatrix_apply]
    ring
  simp only [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i ↦ fderiv ℝ (fun y ↦ σ y i j) x (EuclideanSpace.single j 1) *
    δu x i), Finset.sum_comm (f := fun j i ↦ σ x i j * velGradMatrix δu x i j)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, tensorDiv_apply,
    Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_mul, mul_comm (δu x _)]

/-- Pointwise divergence-by-parts identity for a pointwise symmetric stress field
$\boldsymbol{\sigma}$:
$\nabla \cdot (\boldsymbol{\sigma} \cdot \delta \boldsymbol{u}) =
\langle \nabla \cdot \boldsymbol{\sigma}, \delta \boldsymbol{u} \rangle +
\langle \boldsymbol{\sigma}, \nabla \delta \boldsymbol{u} \rangle_{\mathbb{R}}$. -/
theorem fderivDivergence_cauchyTraction_of_isSymm
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hsym : ∀ y, (σ y).IsSymm)
    (hσ : ∀ i j, DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hδu : DifferentiableAt ℝ δu x) :
    fderivDivergence (fun y ↦ cauchyTraction (σ y) (δu y)) x =
      ⟪tensorDiv σ x, δu x⟫_ℝ + ⟪σ x, velGradMatrix δu x⟫_ℝ := by
  have heq : (fun y ↦ cauchyTraction (σ y) (δu y)) =
      fun y ↦ cauchyTraction (σ y).transpose (δu y) := by
    ext y i; rw [cauchyTraction_transpose_of_isSymm (hsym y)]
  rw [heq]
  exact fderivDivergence_cauchyTraction_transpose hσ hδu

end BoundaryAndTensorContractions

/-! ### Galerkin Weak Momentum and Mass Residuals -/

section WeakResiduals

variable {d : ℕ}

/-- Galerkin weak momentum residual $R^{\mathrm{mom}}(\boldsymbol{u}, p, \delta \boldsymbol{u})$
combining inertia/body force, volumetric pressure–divergence coupling, deviatoric shear work,
Drumheller buoyancy work, Neumann boundary traction work, and Darcy–Forchheimer drag work. -/
def weakMomentumResidual
    (Ω Γ_N : Set (EuclideanSpace ℝ (Fin d)))
    (μ_bdry : Measure (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (uDDot b uDot δu tBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, (θ x * ρ) * ⟪uDDot x - b x, δu x⟫_ℝ) -
    (∫ x in Ω, θ x * p x * fderivDivergence δu x) +
    (∫ x in Ω, ⟪s x, velGradMatrix δu x⟫_ℝ) -
    (∫ x in Ω, p x * ⟪gradient θ x, δu x⟫_ℝ) -
    (∫ x in Γ_N, ⟪tBar x, δu x⟫_ℝ ∂μ_bdry) +
    (∫ x in Ω, (θ x * ρ * (A_tilde x + B_tilde x * ‖uDot x‖)) * ⟪uDot x, δu x⟫_ℝ)

theorem weakMomentumResidual_def
    (Ω Γ_N : Set (EuclideanSpace ℝ (Fin d)))
    (μ_bdry : Measure (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (uDDot b uDot δu tBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    weakMomentumResidual Ω Γ_N μ_bdry θ ρ uDDot b uDot δu tBar p s =
      fun A_tilde B_tilde ↦
        (∫ x in Ω, (θ x * ρ) * ⟪uDDot x - b x, δu x⟫_ℝ) -
          (∫ x in Ω, θ x * p x * fderivDivergence δu x) +
          (∫ x in Ω, ⟪s x, velGradMatrix δu x⟫_ℝ) -
          (∫ x in Ω, p x * ⟪gradient θ x, δu x⟫_ℝ) -
          (∫ x in Γ_N, ⟪tBar x, δu x⟫_ℝ ∂μ_bdry) +
          (∫ x in Ω, (θ x * ρ * (A_tilde x + B_tilde x * ‖uDot x‖)) *
            ⟪uDot x, δu x⟫_ℝ) := by rfl

@[grind =] theorem weakMomentumResidual_apply
    (Ω Γ_N : Set (EuclideanSpace ℝ (Fin d)))
    (μ_bdry : Measure (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (uDDot b uDot δu tBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ) :
    weakMomentumResidual Ω Γ_N μ_bdry θ ρ uDDot b uDot δu tBar p s A_tilde B_tilde =
      (∫ x in Ω, (θ x * ρ) * ⟪uDDot x - b x, δu x⟫_ℝ) -
        (∫ x in Ω, θ x * p x * fderivDivergence δu x) +
        (∫ x in Ω, ⟪s x, velGradMatrix δu x⟫_ℝ) -
        (∫ x in Ω, p x * ⟪gradient θ x, δu x⟫_ℝ) -
        (∫ x in Γ_N, ⟪tBar x, δu x⟫_ℝ ∂μ_bdry) +
        (∫ x in Ω, (θ x * ρ * (A_tilde x + B_tilde x * ‖uDot x‖)) *
          ⟪uDot x, δu x⟫_ℝ) := by rfl

@[simp] theorem weakMomentumResidual_zero_test
    (Ω Γ_N : Set (EuclideanSpace ℝ (Fin d)))
    (μ_bdry : Measure (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (uDDot b uDot tBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ) :
    weakMomentumResidual Ω Γ_N μ_bdry θ ρ uDDot b uDot (fun _ ↦ 0) tBar p s
      A_tilde B_tilde = 0 := by
  have hv0 : ∀ x : EuclideanSpace ℝ (Fin d),
      velGradMatrix (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) x = 0 := by intro x; ext i j; simp
  simp [weakMomentumResidual_apply, fderivDivergence_apply, hv0]

/-- Galerkin weak mass-conservation residual
$R^{\mathrm{mass}}(\boldsymbol{u}, \delta p) = \int_\Omega (\theta \nabla \cdot
\dot{\boldsymbol{u}} + \dot{\boldsymbol{u}} \cdot \nabla \theta) \, \delta p \, \mathrm{d}\Omega$.
-/
def weakMassResidual (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (uDot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δp : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, (θ x * fderivDivergence uDot x + ⟪uDot x, gradient θ x⟫_ℝ) * δp x

theorem weakMassResidual_def (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    weakMassResidual Ω = fun θ uDot δp ↦
      ∫ x in Ω, (θ x * fderivDivergence uDot x + ⟪uDot x, gradient θ x⟫_ℝ) * δp x := by rfl

@[grind =] theorem weakMassResidual_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (uDot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δp : EuclideanSpace ℝ (Fin d) → ℝ) :
    weakMassResidual Ω θ uDot δp =
      ∫ x in Ω, (θ x * fderivDivergence uDot x + ⟪uDot x, gradient θ x⟫_ℝ) * δp x := by rfl

@[simp] theorem weakMassResidual_zero_test (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (uDot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    weakMassResidual Ω θ uDot (fun _ ↦ 0) = 0 := by simp [weakMassResidual_apply]

@[simp] theorem weakMassResidual_zero_vel (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (θ δp : EuclideanSpace ℝ (Fin d) → ℝ) :
    weakMassResidual Ω θ (fun _ ↦ 0) δp = 0 := by
  simp [weakMassResidual_apply, fderivDivergence_apply]

/-- For differentiable porosity $\theta$ and velocity $\dot{\boldsymbol{u}}$ on a measurable
domain $\Omega$, `weakMassResidual` equals the $L^2(\Omega)$ pairing of
`continuityResidual θ uDot` with $\delta p$. -/
theorem weakMassResidual_eq_integral_continuityResidual
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    {uDot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ x ∈ Ω, DifferentiableAt ℝ θ x)
    (hu : ∀ x ∈ Ω, DifferentiableAt ℝ uDot x)
    (δp : EuclideanSpace ℝ (Fin d) → ℝ) :
    weakMassResidual Ω θ uDot δp = ∫ x in Ω, continuityResidual θ uDot x * δp x := by
  rw [weakMassResidual_apply]
  exact setIntegral_congr_fun hΩ fun x hx ↦ by rw [continuityResidual_eq_add (hθ x hx) (hu x hx)]

/-- Saddle-point skew-adjoint coupling identity: the sum of the pressure–divergence and Drumheller
buoyancy integrals in `weakMomentumResidual` equals `-weakMassResidual Ω θ δu p`, establishing
exact skew-symmetry of the mixed displacement–pressure coupling prior to stabilization. -/
theorem pressure_coupling_eq_neg_weakMassResidual
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {θ p : EuclideanSpace ℝ (Fin d) → ℝ}
    {δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hIntDiv : IntegrableOn (fun x ↦ θ x * p x * fderivDivergence δu x) Ω volume)
    (hIntBuoy : IntegrableOn (fun x ↦ p x * ⟪gradient θ x, δu x⟫_ℝ) Ω volume) :
    -(∫ x in Ω, θ x * p x * fderivDivergence δu x) -
        (∫ x in Ω, p x * ⟪gradient θ x, δu x⟫_ℝ) =
      -weakMassResidual Ω θ δu p := by
  rw [weakMassResidual_apply, sub_eq_add_neg, ← neg_add, ← integral_add hIntDiv hIntBuoy]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [real_inner_comm (gradient θ x) (δu x)]
  ring

end WeakResiduals

/-! ### Strong-to-Weak Gauss–Green Consistency and 3D Ball Instantiation -/

section StrongToWeakAndBallWitness

variable {d : ℕ}

private lemma contDiff_cauchyTraction_transpose
    {θ p : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hθ : ContDiff ℝ 1 θ) (hp : ContDiff ℝ 1 p)
    (hs : ∀ i j, ContDiff ℝ 1 (fun x ↦ s x i j))
    (hδu : ContDiff ℝ 1 δu) :
    ContDiff ℝ 1 (fun x ↦ cauchyTraction (cauchyStress (θ x) (p x) (s x)).transpose (δu x)) := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  have hg : ContDiff ℝ 1 (fun x (j : Fin d) ↦
      ∑ i : Fin d, (cauchyStress (θ x) (p x) (s x)).transpose j i * δu x i) := by
    refine contDiff_pi.mpr fun j ↦ ContDiff.sum fun i _ ↦ ?_
    have hσ_ij : ContDiff ℝ 1 (fun x ↦ (cauchyStress (θ x) (p x) (s x)).transpose j i) := by
      have hentry : (fun x ↦ (cauchyStress (θ x) (p x) (s x)).transpose j i) =
          fun x ↦ -(θ x * p x) * (1 : Matrix (Fin d) (Fin d) ℝ) i j + s x i j := by
        ext x; simp
      rw [hentry]
      exact (((hθ.mul hp).neg).mul contDiff_const).add (hs i j)
    let pi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    exact hσ_ij.mul (pi.contDiff.comp hδu)
  exact e.symm.contDiff.comp hg

private lemma continuous_fderivDivergence_of_contDiff
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ContDiff ℝ 1 v) :
    Continuous (fderivDivergence v) := by
  rw [fderivDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hv).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_velGradMatrix_entry
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ContDiff ℝ 1 v)
    (i j : Fin d) :
    Continuous (fun x ↦ velGradMatrix v x i j) := by
  have heq : (fun x ↦ velGradMatrix v x i j) =
      fun x ↦ fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single j 1) := by ext x; simp
  rw [heq]
  let pi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  exact ((pi.contDiff.comp hv).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_gradient_of_contDiff
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (gradient φ) := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  have heq : gradient φ =
      fun x ↦ e.symm fun i : Fin d ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    ext x i; simp [e, gradient_euclidean_apply]
  rw [heq]
  exact e.symm.continuous.comp
    (continuous_pi fun i ↦ (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- Fundamental variational representation of `weakMomentumResidual` on any
`IsGaussGreenBoundaryDomain` with measurable disjoint boundary split
$\partial \Omega = \Gamma_D \cup \Gamma_N$: under virtual displacement $\delta \boldsymbol{u} = 0$
on $\Gamma_D$ and Neumann traction $\boldsymbol{\sigma} \cdot \boldsymbol{n} =
\overline{\boldsymbol{t}}$ on $\Gamma_N$, `weakMomentumResidual` equals the $L^2(\Omega)$ inner
product of `unifiedEquilibriumResidual` against $\delta \boldsymbol{u}$. -/
theorem weakMomentumResidual_eq_integral_unifiedEquilibriumResidual
    {Ω Γ_D Γ_N : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D)
    (hpart : frontier Ω = Γ_D ∪ Γ_N) (hdisj : Disjoint Γ_D Γ_N)
    (hΓN : MeasurableSet Γ_N)
    {θ p A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ}
    {uDDot b uDot δu tBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hθ : ContDiff ℝ 1 θ) (hp : ContDiff ℝ 1 p)
    (hs : ∀ i j, ContDiff ℝ 1 (fun x ↦ s x i j))
    (hδu : ContDiff ℝ 1 δu)
    (hBC_D : IsVirtualDisplacementOn Γ_D δu)
    (hBC_N : IsNeumannTractionBCOn Γ_N (fun x ↦ cauchyStress (θ x) (p x) (s x))
      D.outwardNormal tBar)
    (hI_inert : IntegrableOn (fun x ↦ (θ x * ρ) * ⟪uDDot x - b x, δu x⟫_ℝ) Ω volume)
    (hI_pdiv : IntegrableOn (fun x ↦ θ x * p x * fderivDivergence δu x) Ω volume)
    (hI_visc : IntegrableOn (fun x ↦ ⟪s x, velGradMatrix δu x⟫_ℝ) Ω volume)
    (hI_buoy : IntegrableOn (fun x ↦ p x * ⟪gradient θ x, δu x⟫_ℝ) Ω volume)
    (hI_drag : IntegrableOn
      (fun x ↦ (θ x * ρ * (A_tilde x + B_tilde x * ‖uDot x‖)) * ⟪uDot x, δu x⟫_ℝ) Ω volume) :
    weakMomentumResidual Ω Γ_N D.boundaryMeasure θ ρ uDDot b uDot δu tBar p s
        A_tilde B_tilde =
      ∫ x in Ω,
        ⟪unifiedEquilibriumResidual θ ρ uDDot b uDot p s A_tilde B_tilde x, δu x⟫_ℝ := by
  let σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun x ↦ cauchyStress (θ x) (p x) (s x)
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ cauchyTraction (σ x).transpose (δu x)
  have hF_cd : ContDiff ℝ 1 F := contDiff_cauchyTraction_transpose hθ hp hs hδu
  obtain ⟨hI_divF, hI_bdry, hGG⟩ := (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 F hF_cd
  have hbdry_eq : (∫ x in frontier Ω, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) =
      ∫ x in Γ_N, ⟪tBar x, δu x⟫_ℝ ∂D.boundaryMeasure := by
    rw [hpart] at hI_bdry ⊢
    rw [setIntegral_union hdisj hΓN (hI_bdry.mono_set subset_union_left)
      (hI_bdry.mono_set subset_union_right)]
    have hD_zero : (∫ x in Γ_D, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) = 0 := by
      have h0 : ∀ x ∈ Γ_D, ⟪F x, D.outwardNormal x⟫_ℝ = 0 := fun x hx ↦ by
        simp [F, isVirtualDisplacementOn_iff.mp hBC_D x hx]
      exact setIntegral_eq_zero_of_forall_eq_zero h0
    have hN_eq : (∫ x in Γ_N, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) =
        ∫ x in Γ_N, ⟪tBar x, δu x⟫_ℝ ∂D.boundaryMeasure :=
      setIntegral_congr_fun hΓN fun x hx ↦ by
        dsimp only [F]
        rw [inner_cauchyTraction_transpose, isNeumannTractionBCOn_iff.mp hBC_N x hx]
    rw [hD_zero, zero_add, hN_eq]
  rw [weakMomentumResidual_apply, ← hbdry_eq, ← hGG]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      (θ x * ρ) * ⟪uDDot x - b x, δu x⟫_ℝ - θ x * p x * fderivDivergence δu x +
        ⟪s x, velGradMatrix δu x⟫_ℝ - p x * ⟪gradient θ x, δu x⟫_ℝ -
        fderivDivergence F x +
        (θ x * ρ * (A_tilde x + B_tilde x * ‖uDot x‖)) * ⟪uDot x, δu x⟫_ℝ =
      ⟪unifiedEquilibriumResidual θ ρ uDDot b uDot p s A_tilde B_tilde x, δu x⟫_ℝ := by
    intro x
    have hθx : DifferentiableAt ℝ θ x := hθ.differentiable one_ne_zero x
    have hpx : DifferentiableAt ℝ p x := hp.differentiable one_ne_zero x
    have hsx : ∀ i j, DifferentiableAt ℝ (fun y ↦ s y i j) x := fun i j ↦
      (hs i j).differentiable one_ne_zero x
    have hδux : DifferentiableAt ℝ δu x := hδu.differentiable one_ne_zero x
    have hσx : ∀ i j, DifferentiableAt ℝ (fun y ↦ σ y i j) x := fun i j ↦ by
      have hentry : (fun y ↦ σ y i j) =
          fun y ↦ -(θ y * p y) * (1 : Matrix (Fin d) (Fin d) ℝ) i j + s y i j := by
        ext y; simp [σ]
      rw [hentry]
      exact (((hθx.mul hpx).neg).mul_const _).add (hsx i j)
    have hdivF : fderivDivergence F x =
        ⟪-(θ x) • gradient p x + tensorDiv s x - buoyancyForce p θ x, δu x⟫_ℝ +
          (-(θ x * p x) * fderivDivergence δu x + ⟪s x, velGradMatrix δu x⟫_ℝ) := by
      dsimp only [F]
      rw [fderivDivergence_cauchyTraction_transpose hσx hδux]
      have htdiv : tensorDiv σ x =
          -(θ x) • gradient p x + tensorDiv s x - buoyancyForce p θ x :=
        eq_sub_of_add_eq (tensorDiv_cauchyStress_add_buoyancyForce hθx hpx hsx)
      rw [htdiv, inner_cauchyStress_velGradMatrix]
    rw [hdivF, unifiedEquilibriumResidual_def, buoyancyForce_def]
    dsimp only
    simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    ring
  have hI12 : IntegrableOn (fun x ↦ (θ x * ρ) * ⟪uDDot x - b x, δu x⟫_ℝ -
      θ x * p x * fderivDivergence δu x) Ω volume := hI_inert.sub hI_pdiv
  have hI123 : IntegrableOn (fun x ↦ (θ x * ρ) * ⟪uDDot x - b x, δu x⟫_ℝ -
      θ x * p x * fderivDivergence δu x +
      ⟪s x, velGradMatrix δu x⟫_ℝ) Ω volume := hI12.add hI_visc
  have hI1234 : IntegrableOn (fun x ↦ (θ x * ρ) * ⟪uDDot x - b x, δu x⟫_ℝ -
      θ x * p x * fderivDivergence δu x +
      ⟪s x, velGradMatrix δu x⟫_ℝ -
      p x * ⟪gradient θ x, δu x⟫_ℝ) Ω volume := hI123.sub hI_buoy
  have hI12345 : IntegrableOn (fun x ↦ (θ x * ρ) * ⟪uDDot x - b x, δu x⟫_ℝ -
      θ x * p x * fderivDivergence δu x +
      ⟪s x, velGradMatrix δu x⟫_ℝ -
      p x * ⟪gradient θ x, δu x⟫_ℝ - fderivDivergence F x) Ω volume := hI1234.sub hI_divF
  rw [← integral_sub hI_inert hI_pdiv, ← integral_add hI12 hI_visc,
    ← integral_sub hI123 hI_buoy, ← integral_sub hI1234 hI_divF,
    ← integral_add hI12345 hI_drag]
  exact integral_congr_ae (ae_of_all _ hpt)

/-- Strong-to-weak momentum consistency: if the strong unified momentum residual vanishes on
$\Omega$, the Neumann traction condition holds on $\Gamma_N$, and $\delta \boldsymbol{u}$ vanishes
on $\Gamma_D$, then `weakMomentumResidual = 0`. -/
theorem weakMomentumResidual_eq_zero_of_strong
    {Ω Γ_D Γ_N : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D)
    (hpart : frontier Ω = Γ_D ∪ Γ_N) (hdisj : Disjoint Γ_D Γ_N)
    (hΓN : MeasurableSet Γ_N)
    {θ p A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ}
    {uDDot b uDot δu tBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hθ : ContDiff ℝ 1 θ) (hp : ContDiff ℝ 1 p)
    (hs : ∀ i j, ContDiff ℝ 1 (fun x ↦ s x i j))
    (hδu : ContDiff ℝ 1 δu)
    (hStrong : ∀ x ∈ Ω,
      unifiedEquilibriumResidual θ ρ uDDot b uDot p s A_tilde B_tilde x = 0)
    (hBC_D : IsVirtualDisplacementOn Γ_D δu)
    (hBC_N : IsNeumannTractionBCOn Γ_N (fun x ↦ cauchyStress (θ x) (p x) (s x))
      D.outwardNormal tBar)
    (hI_inert : IntegrableOn (fun x ↦ (θ x * ρ) * ⟪uDDot x - b x, δu x⟫_ℝ) Ω volume)
    (hI_pdiv : IntegrableOn (fun x ↦ θ x * p x * fderivDivergence δu x) Ω volume)
    (hI_visc : IntegrableOn (fun x ↦ ⟪s x, velGradMatrix δu x⟫_ℝ) Ω volume)
    (hI_buoy : IntegrableOn (fun x ↦ p x * ⟪gradient θ x, δu x⟫_ℝ) Ω volume)
    (hI_drag : IntegrableOn
      (fun x ↦ (θ x * ρ * (A_tilde x + B_tilde x * ‖uDot x‖)) * ⟪uDot x, δu x⟫_ℝ) Ω volume) :
    weakMomentumResidual Ω Γ_N D.boundaryMeasure θ ρ uDDot b uDot δu tBar p s
        A_tilde B_tilde = 0 := by
  rw [weakMomentumResidual_eq_integral_unifiedEquilibriumResidual hD hpart hdisj hΓN hθ hp hs hδu
    hBC_D hBC_N hI_inert hI_pdiv hI_visc hI_buoy hI_drag]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hStrong x hx, inner_zero_left]

/-- Bounded-domain strong-to-weak momentum consistency: on any bounded
`IsGaussGreenBoundaryDomain Ω D` with $C^1$ fields $(\theta, p, \boldsymbol{s},
\delta \boldsymbol{u})$ and continuous fields
$(\ddot{\boldsymbol{u}}, \boldsymbol{b}, \dot{\boldsymbol{u}}, \widetilde{A}, \widetilde{B})$, all
volume integrability conditions hold automatically and strong equilibrium implies
`weakMomentumResidual = 0`. -/
theorem weakMomentumResidual_eq_zero_of_isBounded
    {Ω Γ_D Γ_N : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hBdd : Bornology.IsBounded Ω)
    (hpart : frontier Ω = Γ_D ∪ Γ_N) (hdisj : Disjoint Γ_D Γ_N)
    (hΓN : MeasurableSet Γ_N)
    {θ p A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ}
    {uDDot b uDot δu tBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hθ : ContDiff ℝ 1 θ) (hp : ContDiff ℝ 1 p)
    (hs : ∀ i j, ContDiff ℝ 1 (fun x ↦ s x i j))
    (hδu : ContDiff ℝ 1 δu)
    (huDDot : Continuous uDDot) (hb : Continuous b) (huDot : Continuous uDot)
    (hA : Continuous A_tilde) (hB : Continuous B_tilde)
    (hStrong : ∀ x ∈ Ω,
      unifiedEquilibriumResidual θ ρ uDDot b uDot p s A_tilde B_tilde x = 0)
    (hBC_D : IsVirtualDisplacementOn Γ_D δu)
    (hBC_N : IsNeumannTractionBCOn Γ_N (fun x ↦ cauchyStress (θ x) (p x) (s x))
      D.outwardNormal tBar) :
    weakMomentumResidual Ω Γ_N D.boundaryMeasure θ ρ uDDot b uDot δu tBar p s
        A_tilde B_tilde = 0 := by
  obtain ⟨R_b, hsub⟩ := hBdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hint : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous g → IntegrableOn g Ω volume :=
    fun hg ↦ (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 R_b)).mono_set hsub
  have hc_visc : Continuous (fun x ↦ ⟪s x, velGradMatrix δu x⟫_ℝ) := by
    rw [show (fun x ↦ ⟪s x, velGradMatrix δu x⟫_ℝ) =
        fun x ↦ ∑ i : Fin d, ∑ j : Fin d, s x i j * velGradMatrix δu x i j by
      ext x; rw [Matrix.frobenius_real_inner_eq_sum_mul]]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (hs i j).continuous.mul (continuous_velGradMatrix_entry hδu i j)
  exact weakMomentumResidual_eq_zero_of_strong hD hpart hdisj hΓN hθ hp hs hδu hStrong hBC_D hBC_N
    (hint ((hθ.continuous.mul continuous_const).mul ((huDDot.sub hb).inner hδu.continuous)))
    (hint ((hθ.continuous.mul hp.continuous).mul (continuous_fderivDivergence_of_contDiff hδu)))
    (hint hc_visc)
    (hint (hp.continuous.mul ((continuous_gradient_of_contDiff hθ).inner hδu.continuous)))
    (hint (((hθ.continuous.mul continuous_const).mul
      (hA.add (hB.mul huDot.norm))).mul (huDot.inner hδu.continuous)))

/-- Strong-to-weak mass consistency: if `continuityResidual θ uDot` vanishes pointwise on a
measurable domain $\Omega$ where $\theta$ and $\dot{\boldsymbol{u}}$ are differentiable, then
`weakMassResidual Ω θ uDot δp = 0` for every scalar test function $\delta p$. -/
theorem weakMassResidual_eq_zero_of_continuityResidual
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    {uDot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ x ∈ Ω, DifferentiableAt ℝ θ x)
    (hu : ∀ x ∈ Ω, DifferentiableAt ℝ uDot x)
    (hCont : ∀ x ∈ Ω, continuityResidual θ uDot x = 0)
    (δp : EuclideanSpace ℝ (Fin d) → ℝ) :
    weakMassResidual Ω θ uDot δp = 0 := by
  rw [weakMassResidual_eq_integral_continuityResidual hΩ hθ hu]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hCont x hx, zero_mul]

/-- Concrete three-dimensional Euclidean ball consistency on `ballGaussGreenBundle 3 x₀ R`
($R > 0$): for any constant body-force vector $\boldsymbol{b}_0 \in \mathbb{R}^3$, hydrostatic
pressure $p(x) = \rho \langle \boldsymbol{b}_0, x - x_0 \rangle$, and smooth spatially varying
porosity $\theta(x) = \tfrac{1}{2} + \tfrac{1}{4}\sin(x_2 - (x_0)_2) \in (0, 1)$, all strong
governing equations and boundary conditions hold on $B(x_0, R)$ and both weak residuals
`weakMomentumResidual` and `weakMassResidual` vanish identically. -/
theorem ball3_hydrostatic_weak_consistency
    (x₀ b₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) (ρ μ_e : ℝ)
    {Γ_D Γ_N : Set (EuclideanSpace ℝ (Fin 3))}
    (hpart : frontier (ball x₀ R) = Γ_D ∪ Γ_N) (hdisj : Disjoint Γ_D Γ_N)
    (hΓN : MeasurableSet Γ_N)
    {A_tilde B_tilde : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hA : Continuous A_tilde) (hB : Continuous B_tilde)
    {δu : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hδu : ContDiff ℝ 1 δu) (hBC_D : IsVirtualDisplacementOn Γ_D δu)
    (δp : EuclideanSpace ℝ (Fin 3) → ℝ) :
    let D := ballGaussGreenBundle3 x₀ R
    let θ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ 1 / 2 + (1 / 4 : ℝ) * Real.sin (x 2 - x₀ 2)
    let p : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ρ * ⟪b₀, x - x₀⟫_ℝ
    let vZero : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    let bField : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ b₀
    let s := brinkmanShearStress μ_e vZero
    let tBar : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ -(θ x * p x) • D.outwardNormal x
    IsGaussGreenBoundaryDomain (ball x₀ R) D ∧
      (∀ x, θ x ∈ Ioo (0 : ℝ) 1) ∧
      gradient θ x₀ ≠ 0 ∧
      IsNeumannTractionBCOn Γ_N (fun x ↦ cauchyStress (θ x) (p x) (s x))
        D.outwardNormal tBar ∧
      weakMomentumResidual (ball x₀ R) Γ_N D.boundaryMeasure θ ρ vZero bField vZero δu tBar p s
        A_tilde B_tilde = 0 ∧
      weakMassResidual (ball x₀ R) θ vZero δp = 0 := by
  intro D θ p vZero bField s tBar
  have hGG : IsGaussGreenBoundaryDomain (ball x₀ R) D :=
    isGaussGreenBoundaryDomain_ball3 x₀ hR
  let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hθ_cd : ContDiff ℝ 1 θ :=
    contDiff_const.add (contDiff_const.mul
      (Real.contDiff_sin.comp (p₂.contDiff.sub contDiff_const)))
  have hp_cd : ContDiff ℝ 1 p :=
    contDiff_const.mul ((innerSL ℝ b₀).contDiff.comp (contDiff_id.sub contDiff_const))
  have hs_zero : s = fun _ ↦ (0 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext x i j; simp [s, vZero]
  have hs_cd : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x ↦ s x i j) := fun i j ↦ by
    rw [hs_zero]; exact contDiff_const
  have hθ_Ioo : ∀ x, θ x ∈ Ioo (0 : ℝ) 1 := fun x ↦ by
    have hsin := Real.sin_mem_Icc (x 2 - x₀ 2)
    dsimp only [θ]
    exact ⟨by linarith [hsin.1], by linarith [hsin.2]⟩
  have hθ_nonconst : gradient θ x₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) h0
    have hf : HasFDerivAt θ (0 + (1 / 4 : ℝ) • ((Real.cos (x₀ 2 - x₀ 2)) • (p₂ - 0))) x₀ :=
      (hasFDerivAt_const (1 / 2 : ℝ) x₀).add
        (((Real.hasDerivAt_sin (x₀ 2 - x₀ 2)).comp_hasFDerivAt x₀
          (p₂.hasFDerivAt.sub (hasFDerivAt_const (x₀ 2) x₀))).const_mul (1 / 4 : ℝ))
    rw [gradient_euclidean_apply, hf.fderiv] at hc
    simp [p₂] at hc
  have hBC_N : IsNeumannTractionBCOn Γ_N (fun x ↦ cauchyStress (θ x) (p x) (s x))
      D.outwardNormal tBar := by
    rw [isNeumannTractionBCOn_iff]
    intro x _
    rw [hs_zero, cauchyTraction_cauchyStress, cauchyTraction_zero_left, add_zero]
  have hgrad_p : ∀ x, gradient p x = ρ • b₀ := fun x ↦ by
    ext i
    have hf : HasFDerivAt p (ρ • ((innerSL ℝ b₀).comp (ContinuousLinearMap.id ℝ _ - 0))) x :=
      (((innerSL ℝ b₀).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub (hasFDerivAt_const x₀ x))).const_mul ρ)
    rw [gradient_euclidean_apply, hf.fderiv]
    simp [PiLp.inner_apply]
  have hStrong : ∀ x ∈ ball x₀ R,
      unifiedEquilibriumResidual θ ρ vZero bField vZero p s A_tilde B_tilde x = 0 := by
    intro x _
    ext i
    rw [unifiedEquilibriumResidual_apply, hgrad_p x, hs_zero, tensorDiv_const]
    simp only [vZero, bField, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, norm_zero, mul_zero,
      add_zero]
    ring
  refine ⟨hGG, hθ_Ioo, hθ_nonconst, hBC_N, ?_, weakMassResidual_zero_vel _ _ _⟩
  exact weakMomentumResidual_eq_zero_of_isBounded hGG isBounded_ball hpart hdisj hΓN
    hθ_cd hp_cd hs_cd hδu continuous_const continuous_const continuous_const hA hB hStrong hBC_D
    hBC_N

/-- Explicit non-degenerate mixed hemisphere witness on $B(x_0, R) \subset \mathbb{R}^3$
($R > 0$): partitioning $\partial B(x_0, R)$ into the closed lower hemisphere $\Gamma_D = \{x \in
\partial B(x_0, R) \mid x_2 \le (x_0)_2\}$ and open upper hemisphere $\Gamma_N = \{x \in \partial
B(x_0, R) \mid (x_0)_2 < x_2\}$ yields nonempty disjoint measurable boundary pieces together with
a smooth virtual displacement $\delta \boldsymbol{u} \in C^1(\mathbb{R}^3, \mathbb{R}^3)$
vanishing on $\Gamma_D$, nonvanishing on both $B(x_0, R)$ and $\Gamma_N$, and satisfying
`weakMomentumResidual = 0`. -/
theorem ball3_mixed_hemisphere_witness
    (x₀ b₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) (ρ μ_e : ℝ) :
    let Γ_D : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ frontier (ball x₀ R) | x 2 ≤ x₀ 2}
    let Γ_N : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ frontier (ball x₀ R) | x₀ 2 < x 2}
    Γ_D.Nonempty ∧ Γ_N.Nonempty ∧
      frontier (ball x₀ R) = Γ_D ∪ Γ_N ∧ Disjoint Γ_D Γ_N ∧
      MeasurableSet Γ_D ∧ MeasurableSet Γ_N ∧
      ∃ δu : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        ContDiff ℝ 1 δu ∧ IsVirtualDisplacementOn Γ_D δu ∧
        (∃ x ∈ ball x₀ R, δu x ≠ 0) ∧ (∃ y ∈ Γ_N, δu y ≠ 0) ∧
        weakMomentumResidual (ball x₀ R) Γ_N (ballGaussGreenBundle3 x₀ R).boundaryMeasure
          (fun x ↦ 1 / 2 + (1 / 4 : ℝ) * Real.sin (x 2 - x₀ 2)) ρ
          (fun _ ↦ 0) (fun _ ↦ b₀) (fun _ ↦ 0) δu
          (fun x ↦ -((1 / 2 + (1 / 4 : ℝ) * Real.sin (x 2 - x₀ 2)) *
            (ρ * ⟪b₀, x - x₀⟫_ℝ)) • (ballGaussGreenBundle3 x₀ R).outwardNormal x)
          (fun x ↦ ρ * ⟪b₀, x - x₀⟫_ℝ)
          (brinkmanShearStress μ_e (fun _ ↦ 0)) (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
  intro Γ_D Γ_N
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂, PiLp.norm_single]
  have hfr : frontier (ball x₀ R) = sphere x₀ R := frontier_ball x₀ hR.ne'
  have hsouth : x₀ - R • e₂ ∈ Γ_D := by
    refine ⟨?_, ?_⟩
    · rw [hfr, mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he₂_norm,
        mul_one, Real.norm_of_nonneg hR.le]
    · simp [e₂, hR.le]
  have hnorth : x₀ + R • e₂ ∈ Γ_N := by
    refine ⟨?_, ?_⟩
    · rw [hfr, mem_sphere, dist_self_add_left, norm_smul, he₂_norm, mul_one,
        Real.norm_of_nonneg hR.le]
    · simp [e₂, hR]
  have hpart : frontier (ball x₀ R) = Γ_D ∪ Γ_N := by
    ext x; constructor
    · intro hx
      rcases le_or_gt (x 2) (x₀ 2) with hle | hgt
      · exact Or.inl ⟨hx, hle⟩
      · exact Or.inr ⟨hx, hgt⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint Γ_D Γ_N :=
    disjoint_left.mpr fun x hxD hxN ↦ not_lt_of_ge hxD.2 hxN.2
  let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hΓD_meas : MeasurableSet Γ_D :=
    isClosed_frontier.measurableSet.inter
      (measurableSet_le p₂.continuous.measurable measurable_const)
  have hΓN_meas : MeasurableSet Γ_N :=
    isClosed_frontier.measurableSet.inter
      (measurableSet_lt measurable_const p₂.continuous.measurable)
  let c : EuclideanSpace ℝ (Fin 3) := x₀ + R • e₂
  let bump : ContDiffBump c := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let δu : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ bump x • e₂
  have hδu_cd : ContDiff ℝ 1 δu :=
    (bump.contDiff.of_le (mod_cast le_top)).smul contDiff_const
  have hBC_D : IsVirtualDisplacementOn Γ_D δu := by
    rw [isVirtualDisplacementOn_iff]
    intro x hx
    have hdist : R ≤ dist x c := by
      have hcoord : R ≤ |x 2 - c 2| := by
        have hc2 : c 2 = x₀ 2 + R := by simp [c, e₂]
        rw [hc2, abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
      exact hcoord.trans (PiLp.norm_apply_le (x - c) 2)
    simp [δu, bump.zero_of_le_dist hdist]
  have hx_in : x₀ + (3 * R / 4) • e₂ ∈ ball x₀ R := by
    rw [mem_ball, dist_self_add_left, norm_smul, he₂_norm, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hδu_in : δu (x₀ + (3 * R / 4) • e₂) ≠ 0 := by
    have hlt : x₀ + (3 * R / 4) • e₂ ∈ ball c R := by
      rw [mem_ball, dist_eq_norm]
      have hsub : (x₀ + (3 * R / 4) • e₂) - c = (-(R / 4)) • e₂ := by
        ext i
        simp only [c, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hsub, norm_smul, he₂_norm, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity)]
      linarith
    have hpos : 0 < bump (x₀ + (3 * R / 4) • e₂) := bump.pos_of_mem_ball hlt
    intro hz
    have hc2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hz
    simp [δu, e₂] at hc2
    linarith
  have hδu_north : δu c ≠ 0 := by
    have hone : bump c = 1 := bump.one_of_mem_closedBall (mem_closedBall_self (half_pos hR).le)
    intro hz
    have hc2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hz
    simp [δu, hone, e₂] at hc2
  obtain ⟨_, _, _, _, hmom, _⟩ :=
    ball3_hydrostatic_weak_consistency x₀ b₀ hR ρ μ_e hpart hdisj hΓN_meas
      continuous_const continuous_const hδu_cd hBC_D (fun _ ↦ 0)
  exact ⟨⟨_, hsouth⟩, ⟨_, hnorth⟩, hpart, hdisj, hΓD_meas, hΓN_meas,
    δu, hδu_cd, hBC_D, ⟨_, hx_in, hδu_in⟩, ⟨c, hnorth, hδu_north⟩, hmom⟩

end StrongToWeakAndBallWitness

end Papers.arxiv_2402_11719

end
