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

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuum Balance Laws and Drag-Force Parameterizations

This module formalizes the continuum governing equations and drag-force parameterizations for
coupled free-surface and porous-media seepage flow in `arXiv:2402.11719v1` (Chandra, Hashimoto,
Kamrin, and Soga) under standard Lean axioms:

1. **Geometrical decomposition, macroscopic porosity, and MPM particle quadrature**: free-fluid and
   pore-fluid interface/free-surface boundary partition ($\Gamma_i = \partial \Omega_{ff} \cap
   \partial \Omega_{fp}$, $\Gamma_{ff} = \partial \Omega_{ff} \setminus \Gamma_i$, $\Gamma_{fp} =
   \partial \Omega_{fp} \setminus \Gamma_i$), void-to-total volume porosity ratio, material-point
   volume quadrature, initial particle mass, and intrinsic-to-effective fluid density scaling
   $\bar{\rho} = \theta \rho$.
2. **Euclidean scalar gradient, divergence product rule, and mass continuity**: coordinate
   evaluation of Mathlib's `gradient` ($\nabla \varphi$) on `EuclideanSpace ℝ (Fin d)`, the
   divergence product identity
   $\nabla \cdot (\varphi \boldsymbol{v}) = \varphi \nabla \cdot \boldsymbol{v} +
   \boldsymbol{v} \cdot \nabla \varphi$, the continuum mass-balance residual, and its reduction to
   $\nabla \cdot (\theta \boldsymbol{v}) = 0$ for constant intrinsic density and static porosity.
3. **Cauchy stress, Brinkman shear stress, porosity-dependent viscosity, and buoyancy
   cancellation**: velocity-gradient and symmetric strain-rate matrices, Brinkman shear stress
   $\boldsymbol{s} = \mu_e (\nabla \boldsymbol{v} + \nabla \boldsymbol{v}^{\mathsf{T}}) =
   2 \mu_e \dot{\boldsymbol{\varepsilon}}$, porous Cauchy stress
   $\boldsymbol{\sigma} = -\theta p \boldsymbol{I} + \boldsymbol{s}$, row-wise tensor divergence,
   linear blurred-interface viscosity $\widetilde{\mu}(\theta)$, Drumheller buoyancy force
   $\boldsymbol{f}_b = p \nabla \theta$, and the stress–buoyancy cancellation
   $\nabla \cdot (-\theta p \boldsymbol{I}) + p \nabla \theta = -\theta \nabla p$.
4. **Darcy–Forchheimer drag, Kozeny–Carman / Ergun closures, input conversions, and unified
   momentum equilibrium**: exact reduction of Darcy–Forchheimer drag under the Ergun closure to
   $\widetilde{A}$ and $\widetilde{B}$, algebraic equivalence across all three input
   parameterizations (reference permeability, reference hydraulic conductivity, and effective
   grain size), equivalence between the Cauchy momentum balance and the unified Navier–Stokes /
   Darcy–Brinkman–Forchheimer residual, free-fluid and zero-inertia reductions, and
   three-dimensional hydrostatic equilibrium across spatially varying porosity fields.

## Main declarations

* `porousInterface`, `freeFluidSurface`, `poreFluidSurface`, `porosityRatio`, `mpmQuadratureVolume`,
  `initialParticleMass`, `effectiveDensity`
* `gradient_euclidean_apply`, `fderivDivergence_smul_eq`, `fderivDivergence_smul_eq'`,
  `massBalanceResidual`, `continuityResidual`, `massBalanceResidual_effectiveDensity`
* `velGradMatrix`, `strainRateMatrix`, `brinkmanShearStress`, `cauchyStress`, `tensorDiv`,
  `viscositySlope`, `porosityViscosity`, `buoyancyForce`, `tensorDiv_cauchyStress_add_buoyancyForce`
* `darcyForchheimerDrag`, `kozenyCarmanPerm`, `ergunRefPerm`, `ergunBetaF`, `linearDragCoeff`,
  `nonlinearDragCoeff`, `simplifiedDragForce`, `darcyForchheimerDrag_eq_simplifiedDragForce`
* `kozenyCarmanPermFromRef`, `kozenyCarmanHydCondFromRef`, `kozenyCarmanPermFromGrain`,
  `linearDragFromHydCond`, `nonlinearDragFromHydCond`, `linearDragFromGrain`,
  `nonlinearDragFromGrain`
* `unifiedEquilibriumResidual`, `unifiedEquilibriumResidual_eq_zero_iff_momentumBalance`,
  `navierStokes_reduction_iff`, `darcyBrinkmanForchheimer_eq_zero_iff`,
  `hydrostatic_porous_equilibrium_3d`

## Source correspondence

Corresponds to `article.tex` (`arXiv:2402.11719v1`):
* `\label{sec:stab_mixed_MPM}`, `\label{fig:2_porous_flow_MPM}`, `\label{eq:mpm_quadrature}` —
  `porousInterface`, `freeFluidSurface`, `poreFluidSurface`, `porosityRatio`, `mpmQuadratureVolume`,
  `initialParticleMass`.
* `\label{eq:fluid_mass_balance}`, `\label{eq:continuity}` — `effectiveDensity`,
  `gradient_euclidean_apply`, `fderivDivergence_smul_eq`, `fderivDivergence_smul_eq'`,
  `massBalanceResidual`, `continuityResidual`, `massBalanceResidual_effectiveDensity`,
  `massBalanceResidual_effectiveDensity_eq_zero_iff`, `continuityResidual_eq_add`,
  `continuityResidual_const_one`.
* `\label{eq:mpm_fluid_momentum_balance}` —
  `unifiedEquilibriumResidual_eq_zero_iff_momentumBalance`.
* `\label{eq:cauchy_stress}`, `\label{eq:molecular_shear_stress}`,
  `\label{eq:brinkman_shear_stress}` — `velGradMatrix`, `strainRateMatrix`, `brinkmanShearStress`,
  `brinkmanShearStress_eq_two_smul_strainRateMatrix`, `brinkmanShearStress_trace`, `cauchyStress`,
  `tensorDiv`.
* `\label{eq:porosity_dependent_visc}` — `viscositySlope`, `porosityViscosity`,
  `porosityViscosity_one`, `porosityViscosity_ref`, `viscositySlope_four_half`.
* `\label{eq:buoyancy_force}` — `buoyancyForce`, `tensorDiv_hydrostatic_add_buoyancyForce`,
  `tensorDiv_cauchyStress_add_buoyancyForce`.
* `\label{eq:drag_force}`, `\label{eq:kozeny-carman}`, `\label{eq:ergun}`,
  `\label{eq:drag_force_simplifed}` — `darcyForchheimerDrag`, `kozenyCarmanPerm`, `ergunRefPerm`,
  `ergunBetaF`, `linearDragCoeff`, `nonlinearDragCoeff`, `simplifiedDragForce`,
  `darcyForchheimerDrag_eq_simplifiedDragForce`.
* `\label{eq:equilibrium}` — `unifiedEquilibriumResidual`,
  `unifiedEquilibriumResidual_eq_zero_iff_momentumBalance`, `navierStokes_reduction_iff`,
  `darcyBrinkmanForchheimer_eq_zero_iff`, `hydrostatic_porous_equilibrium_3d`,
  `hydrostatic_blurred_witness_3d`.
* `\label{app:drag_force_coeff}`, `\label{eq:drag_force_coefficients_form_1}`,
  `\label{tab:drag_force_coeff}` — `kozenyCarmanPermFromRef`, `kozenyCarmanHydCondFromRef`,
  `kozenyCarmanPermFromGrain`, `linearDragFromHydCond`, `nonlinearDragFromHydCond`,
  `linearDragFromGrain`, `nonlinearDragFromGrain`, `dragCoeff_input2_equiv`,
  `dragCoeff_input3_equiv`.

-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2402_11719

/-! ### Geometrical Domain Partition, Macroscopic Porosity, and Particle Mass Quadrature -/

section MacroscopicPorosity

/-- Free-fluid / porous-flow shared interface surface
$\Gamma_i = \partial \Omega_{ff} \cap \partial \Omega_{fp}$ in $\mathbb{R}^d$. -/
def porousInterface {d : ℕ} (Ω_ff Ω_fp : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  frontier Ω_ff ∩ frontier Ω_fp

theorem porousInterface_def {d : ℕ} (Ω_ff Ω_fp : Set (EuclideanSpace ℝ (Fin d))) :
    porousInterface Ω_ff Ω_fp = frontier Ω_ff ∩ frontier Ω_fp := by rfl

@[simp, grind =] theorem mem_porousInterface {d : ℕ}
    {Ω_ff Ω_fp : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ porousInterface Ω_ff Ω_fp ↔ x ∈ frontier Ω_ff ∧ x ∈ frontier Ω_fp := by rfl

/-- Exterior free-fluid boundary surface $\Gamma_{ff} = \partial \Omega_{ff} \setminus \Gamma_i$. -/
def freeFluidSurface {d : ℕ} (Ω_ff Ω_fp : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  frontier Ω_ff \ porousInterface Ω_ff Ω_fp

theorem freeFluidSurface_def {d : ℕ} (Ω_ff Ω_fp : Set (EuclideanSpace ℝ (Fin d))) :
    freeFluidSurface Ω_ff Ω_fp = frontier Ω_ff \ porousInterface Ω_ff Ω_fp := by rfl

/-- Exterior pore-fluid boundary surface $\Gamma_{fp} = \partial \Omega_{fp} \setminus \Gamma_i$. -/
def poreFluidSurface {d : ℕ} (Ω_ff Ω_fp : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  frontier Ω_fp \ porousInterface Ω_ff Ω_fp

theorem poreFluidSurface_def {d : ℕ} (Ω_ff Ω_fp : Set (EuclideanSpace ℝ (Fin d))) :
    poreFluidSurface Ω_ff Ω_fp = frontier Ω_fp \ porousInterface Ω_ff Ω_fp := by rfl

/-- Exact disjoint partition $\partial \Omega_{ff} = \Gamma_{ff} \sqcup \Gamma_i$ of the free-fluid
region boundary. -/
theorem freeFluidSurface_partition {d : ℕ} (Ω_ff Ω_fp : Set (EuclideanSpace ℝ (Fin d))) :
    Disjoint (freeFluidSurface Ω_ff Ω_fp) (porousInterface Ω_ff Ω_fp) ∧
      freeFluidSurface Ω_ff Ω_fp ∪ porousInterface Ω_ff Ω_fp = frontier Ω_ff := by
  rw [freeFluidSurface_def, porousInterface_def]
  exact ⟨Set.disjoint_sdiff_left, Set.sdiff_union_of_subset Set.inter_subset_left⟩

/-- Exact disjoint partition $\partial \Omega_{fp} = \Gamma_{fp} \sqcup \Gamma_i$ of the pore-fluid
region boundary. -/
theorem poreFluidSurface_partition {d : ℕ} (Ω_ff Ω_fp : Set (EuclideanSpace ℝ (Fin d))) :
    Disjoint (poreFluidSurface Ω_ff Ω_fp) (porousInterface Ω_ff Ω_fp) ∧
      poreFluidSurface Ω_ff Ω_fp ∪ porousInterface Ω_ff Ω_fp = frontier Ω_fp := by
  rw [poreFluidSurface_def, porousInterface_def]
  exact ⟨Set.disjoint_sdiff_left, Set.sdiff_union_of_subset Set.inter_subset_right⟩

/-- Macroscopic porosity $\theta = \Omega_v / \Omega$ defined as the ratio of pore void volume to
total control volume. -/
def porosityRatio (voidVol totalVol : ℝ) : ℝ := voidVol / totalVol

theorem porosityRatio_def : porosityRatio = fun voidVol totalVol ↦ voidVol / totalVol := by rfl

@[grind =] theorem porosityRatio_apply (voidVol totalVol : ℝ) :
    porosityRatio voidVol totalVol = voidVol / totalVol := by rfl

@[simp, grind =] theorem porosityRatio_zero_left (totalVol : ℝ) :
    porosityRatio 0 totalVol = 0 := by simp [porosityRatio_apply]

/-- Macroscopic porosity is strictly positive when void and total volumes are positive. -/
theorem porosityRatio_pos {voidVol totalVol : ℝ} (hvoid : 0 < voidVol) (htot : 0 < totalVol) :
    0 < porosityRatio voidVol totalVol := div_pos hvoid htot

/-- Macroscopic porosity is strictly less than $1$ when void volume is strictly smaller than a
positive total control volume. -/
theorem porosityRatio_lt_one {voidVol totalVol : ℝ} (htot : 0 < totalVol)
    (hlt : voidVol < totalVol) :
    porosityRatio voidVol totalVol < 1 := (div_lt_one htot).mpr hlt

/-- In a saturated porous medium with $0 < \Omega_v < \Omega$, the porosity lies in $(0, 1)$. -/
theorem porosityRatio_mem_Ioo {voidVol totalVol : ℝ} (hvoid : 0 < voidVol)
    (hlt : voidVol < totalVol) :
    porosityRatio voidVol totalVol ∈ Set.Ioo 0 1 :=
  ⟨porosityRatio_pos hvoid (hvoid.trans hlt), porosityRatio_lt_one (hvoid.trans hlt) hlt⟩

/-- In a free-fluid control volume where void volume equals total positive volume, $\theta = 1$. -/
theorem porosityRatio_self {totalVol : ℝ} (htot : 0 < totalVol) :
    porosityRatio totalVol totalVol = 1 := div_self htot.ne'

/-- Material-point quadrature approximation $\sum_{p} \theta_p V_p$ of the fluid-occupied volume
across $n$ material points. -/
def mpmQuadratureVolume {n : ℕ} (θ V : Fin n → ℝ) : ℝ := ∑ p : Fin n, θ p * V p

theorem mpmQuadratureVolume_def {n : ℕ} :
    mpmQuadratureVolume (n := n) = fun θ V ↦ ∑ p : Fin n, θ p * V p := by rfl

@[grind =] theorem mpmQuadratureVolume_apply {n : ℕ} (θ V : Fin n → ℝ) :
    mpmQuadratureVolume θ V = ∑ p : Fin n, θ p * V p := by rfl

@[simp, grind =] theorem mpmQuadratureVolume_const_one {n : ℕ} (V : Fin n → ℝ) :
    mpmQuadratureVolume (fun _ ↦ 1) V = ∑ p : Fin n, V p := by simp [mpmQuadratureVolume_apply]

@[simp, grind =] theorem mpmQuadratureVolume_zero_left {n : ℕ} (V : Fin n → ℝ) :
    mpmQuadratureVolume (fun _ ↦ 0) V = 0 := by simp [mpmQuadratureVolume_apply]

@[simp, grind =] theorem mpmQuadratureVolume_zero_right {n : ℕ} (θ : Fin n → ℝ) :
    mpmQuadratureVolume θ (fun _ ↦ 0) = 0 := by simp [mpmQuadratureVolume_apply]

/-- Material-point quadrature fluid volume is nonnegative and bounded above by total particle
volume whenever $0 \le \theta_p \le 1$ and $0 \le V_p$. -/
theorem mpmQuadratureVolume_bounds {n : ℕ} {θ V : Fin n → ℝ}
    (hθ₀ : ∀ p, 0 ≤ θ p) (hθ₁ : ∀ p, θ p ≤ 1) (hV : ∀ p, 0 ≤ V p) :
    0 ≤ mpmQuadratureVolume θ V ∧ mpmQuadratureVolume θ V ≤ ∑ p : Fin n, V p := by
  rw [mpmQuadratureVolume_apply]
  refine ⟨Finset.sum_nonneg fun p _ ↦ mul_nonneg (hθ₀ p) (hV p),
    Finset.sum_le_sum fun p _ ↦ ?_⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hθ₁ p) (hV p)

/-- Initial mass $m_p = \theta_p^{t_0} \rho_p V_p^{t_0}$ assigned to a fluid material point. -/
def initialParticleMass (θ₀ ρ V₀ : ℝ) : ℝ := θ₀ * ρ * V₀

theorem initialParticleMass_def : initialParticleMass = fun θ₀ ρ V₀ ↦ θ₀ * ρ * V₀ := by rfl

@[simp, grind =] theorem initialParticleMass_apply (θ₀ ρ V₀ : ℝ) :
    initialParticleMass θ₀ ρ V₀ = θ₀ * ρ * V₀ := by rfl

/-- Initial particle mass is strictly positive for positive porosity, density, and volume. -/
theorem initialParticleMass_pos {θ₀ ρ V₀ : ℝ} (hθ : 0 < θ₀) (hρ : 0 < ρ) (hV : 0 < V₀) :
    0 < initialParticleMass θ₀ ρ V₀ := mul_pos (mul_pos hθ hρ) hV

/-- Effective (bulk-averaged) fluid mass density $\bar{\rho}(x) = \theta(x) \rho$ on
$\mathbb{R}^d$. -/
def effectiveDensity {d : ℕ} (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := θ x * ρ

theorem effectiveDensity_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ) :
    effectiveDensity θ ρ = fun x ↦ θ x * ρ := by rfl

@[simp, grind =] theorem effectiveDensity_apply {d : ℕ} (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    effectiveDensity θ ρ x = θ x * ρ := by rfl

end MacroscopicPorosity

/-! ### Euclidean Gradient, Divergence Product Rule, and Mass Continuity -/

section EuclideanCalculusAndMassBalance

variable {d : ℕ}

private lemma fderiv_const_mul_all {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : E → ℝ) (x : E) :
    fderiv ℝ (fun y ↦ c * f y) x = c • fderiv ℝ f x := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : DifferentiableAt ℝ f x
    · exact fderiv_const_mul hf c
    · have hcf : ¬DifferentiableAt ℝ (fun y ↦ c * f y) x := fun h ↦ by
        have heq : f = fun y ↦ c⁻¹ * (c * f y) := by
          ext y; simp [← mul_assoc, inv_mul_cancel₀ hc]
        exact hf (heq ▸ h.const_mul c⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hcf,
        smul_zero]

/-- Coordinate evaluation of `gradient φ x` along the $i$-th standard basis direction on
`EuclideanSpace ℝ (Fin d)`. -/
theorem gradient_euclidean_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradient φ x i = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left (𝕜 := ℝ) (f := φ) (x := x) (y := EuclideanSpace.single i 1),
    EuclideanSpace.inner_single_right]
  simp

/-- Product rule for the Euclidean divergence of a scalar multiple of a vector field:
$\nabla \cdot (\varphi \boldsymbol{v})(x) = \varphi(x) \nabla \cdot \boldsymbol{v}(x) +
\langle \boldsymbol{v}(x), \nabla \varphi(x) \rangle$. -/
theorem fderivDivergence_smul_eq {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hv : DifferentiableAt ℝ v x) :
    MeasureTheory.fderivDivergence (fun y ↦ φ y • v y) x =
      φ x * MeasureTheory.fderivDivergence v x + ⟪v x, gradient φ x⟫_ℝ := by
  rw [MeasureTheory.fderivDivergence_apply, MeasureTheory.fderivDivergence_apply, PiLp.inner_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hvj : DifferentiableAt ℝ (fun y ↦ v y j) x := pj.differentiableAt.comp x hv
  have hprod : fderiv ℝ (fun y ↦ (φ y • v y) j) x (EuclideanSpace.single j 1) =
      φ x * fderiv ℝ (fun y ↦ v y j) x (EuclideanSpace.single j 1) +
        v x j * fderiv ℝ φ x (EuclideanSpace.single j 1) := by
    change fderiv ℝ (φ * fun y ↦ v y j) x (EuclideanSpace.single j 1) = _
    rw [fderiv_mul hφ hvj]
    simp only [add_apply, smul_apply, smul_eq_mul]
  rw [hprod, RCLike.inner_apply, conj_trivial, gradient_euclidean_apply]
  ring

/-- Symmetric inner-product variant of `fderivDivergence_smul_eq` with `gradient φ x` on the
left of the inner product. -/
theorem fderivDivergence_smul_eq' {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hv : DifferentiableAt ℝ v x) :
    MeasureTheory.fderivDivergence (fun y ↦ φ y • v y) x =
      φ x * MeasureTheory.fderivDivergence v x + ⟪gradient φ x, v x⟫_ℝ := by
  rw [real_inner_comm, fderivDivergence_smul_eq hφ hv]

/-- Continuum fluid mass-balance residual
$\partial_t \bar{\rho}(t, x) + \nabla \cdot (\bar{\rho}(t, \cdot) \boldsymbol{v}(t, \cdot))(x)$. -/
def massBalanceResidual (ρBar : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s ↦ ρBar s x) t + MeasureTheory.fderivDivergence (fun y ↦ ρBar t y • v t y) x

theorem massBalanceResidual_def (ρBar : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    massBalanceResidual ρBar v = fun t x ↦
      deriv (fun s ↦ ρBar s x) t +
        MeasureTheory.fderivDivergence (fun y ↦ ρBar t y • v t y) x := by rfl

@[grind =] theorem massBalanceResidual_apply (ρBar : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    massBalanceResidual ρBar v t x =
      deriv (fun s ↦ ρBar s x) t +
        MeasureTheory.fderivDivergence (fun y ↦ ρBar t y • v t y) x := by rfl

/-- Porosity-weighted incompressible continuity residual $\nabla \cdot (\theta \boldsymbol{v})(x)$
on $\mathbb{R}^d$. -/
def continuityResidual (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MeasureTheory.fderivDivergence (fun y ↦ θ y • v y) x

theorem continuityResidual_def (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    continuityResidual θ v =
      fun x ↦ MeasureTheory.fderivDivergence (fun y ↦ θ y • v y) x := by rfl

@[grind =] theorem continuityResidual_apply (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    continuityResidual θ v x = MeasureTheory.fderivDivergence (fun y ↦ θ y • v y) x := by rfl

/-- In the free-fluid region ($\theta \equiv 1$), `continuityResidual` reduces to the classical
divergence $\nabla \cdot \boldsymbol{v}$. -/
@[simp, grind =] theorem continuityResidual_const_one
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    continuityResidual (fun _ ↦ 1) v x = MeasureTheory.fderivDivergence v x := by
  simp [continuityResidual_apply]

@[simp] theorem continuityResidual_zero_right (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    continuityResidual θ (fun _ ↦ 0) x = 0 := by
  simp [continuityResidual_apply, MeasureTheory.fderivDivergence_apply]

/-- For a static porosity field $\theta(x)$ and constant intrinsic fluid density $\rho$, the
continuum mass-balance residual equals $\rho \, \nabla \cdot (\theta \boldsymbol{v})$. -/
theorem massBalanceResidual_effectiveDensity (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    massBalanceResidual (fun _ y ↦ effectiveDensity θ ρ y) v t x =
      ρ * continuityResidual θ (v t) x := by
  rw [massBalanceResidual_apply, deriv_const, zero_add, continuityResidual_apply,
    MeasureTheory.fderivDivergence_apply, MeasureTheory.fderivDivergence_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun y ↦ (effectiveDensity θ ρ y • v t y) j) =
      fun y ↦ ρ * (θ y • v t y) j := by
    ext y; simp [mul_comm, mul_assoc]
  rw [hfun, fderiv_const_mul_all]; rfl

/-- When the constant intrinsic fluid density $\rho$ is nonzero and porosity is static in time,
the fluid mass-balance equation holds at $(t, x)$ if and only if
$\nabla \cdot (\theta \boldsymbol{v}) = 0$ holds at $x$. -/
theorem massBalanceResidual_effectiveDensity_eq_zero_iff {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ} (hρ : ρ ≠ 0) (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    massBalanceResidual (fun _ y ↦ effectiveDensity θ ρ y) v t x = 0 ↔
      continuityResidual θ (v t) x = 0 := by
  rw [massBalanceResidual_effectiveDensity, mul_eq_zero]
  exact or_iff_right hρ

/-- Expanded product-rule form of the porous continuity residual:
$\nabla \cdot (\theta \boldsymbol{v})(x) = \theta(x) \nabla \cdot \boldsymbol{v}(x) +
\langle \boldsymbol{v}(x), \nabla \theta(x) \rangle$. -/
theorem continuityResidual_eq_add {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hθ : DifferentiableAt ℝ θ x) (hv : DifferentiableAt ℝ v x) :
    continuityResidual θ v x =
      θ x * MeasureTheory.fderivDivergence v x + ⟪v x, gradient θ x⟫_ℝ := by
  rw [continuityResidual_apply]
  exact fderivDivergence_smul_eq hθ hv

end EuclideanCalculusAndMassBalance

/-! ### Cauchy Stress, Brinkman Shear Stress, Porosity-Dependent Viscosity, and Buoyancy -/

section StressViscosityAndBuoyancy

variable {d : ℕ}

/-- Spatial velocity-gradient matrix $(\nabla \boldsymbol{v})_{ij}(x) = \partial_j v_i(x)$ on
$\mathbb{R}^d$. -/
def velGradMatrix (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single j 1)

theorem velGradMatrix_def (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    velGradMatrix v = fun x ↦
      Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single j 1) := by rfl

@[simp, grind =] theorem velGradMatrix_apply
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    velGradMatrix v x i j = fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single j 1) := by rfl

/-- The matrix trace of `velGradMatrix v x` equals the velocity divergence
$\nabla \cdot \boldsymbol{v}(x)$. -/
@[simp, grind =] theorem velGradMatrix_trace
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (velGradMatrix v x) = MeasureTheory.fderivDivergence v x := by
  simp [Matrix.trace, MeasureTheory.fderivDivergence_apply]

/-- Symmetric infinitesimal strain-rate tensor
$\dot{\boldsymbol{\varepsilon}}(x) = \tfrac{1}{2}(\nabla \boldsymbol{v}(x) +
\nabla \boldsymbol{v}(x)^{\mathsf{T}})$. -/
def strainRateMatrix (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (velGradMatrix v x + (velGradMatrix v x).transpose)

theorem strainRateMatrix_def (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    strainRateMatrix v = fun x ↦
      (1 / 2 : ℝ) • (velGradMatrix v x + (velGradMatrix v x).transpose) := by rfl

@[simp, grind =] theorem strainRateMatrix_apply
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    strainRateMatrix v x i j =
      (1 / 2 : ℝ) * (velGradMatrix v x i j + velGradMatrix v x j i) := by
  simp [strainRateMatrix_def]

/-- The strain-rate tensor `strainRateMatrix v x` is symmetric. -/
theorem strainRateMatrix_isSymm (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (strainRateMatrix v x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [add_comm]

/-- The trace of the strain-rate tensor equals the velocity divergence. -/
@[simp, grind =] theorem strainRateMatrix_trace
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (strainRateMatrix v x) = MeasureTheory.fderivDivergence v x := by
  rw [strainRateMatrix_def, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose,
    velGradMatrix_trace]
  ring

/-- Viscous / Brinkman deviatoric shear-stress tensor
$\boldsymbol{s}(x) = \mu_e (\nabla \boldsymbol{v}(x) + \nabla \boldsymbol{v}(x)^{\mathsf{T}})$,
reducing to molecular fluid shear stress when $\mu_e = \mu$. -/
def brinkmanShearStress (μ_e : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  μ_e • (velGradMatrix v x + (velGradMatrix v x).transpose)

theorem brinkmanShearStress_def (μ_e : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    brinkmanShearStress μ_e v = fun x ↦
      μ_e • (velGradMatrix v x + (velGradMatrix v x).transpose) := by rfl

@[simp, grind =] theorem brinkmanShearStress_apply (μ_e : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    brinkmanShearStress μ_e v x i j =
      μ_e * (velGradMatrix v x i j + velGradMatrix v x j i) := by
  simp [brinkmanShearStress_def]

@[simp] theorem brinkmanShearStress_zero_visc
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    brinkmanShearStress 0 v x = 0 := by ext i j; simp

@[simp] theorem brinkmanShearStress_zero_vel (μ_e : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    brinkmanShearStress μ_e (fun _ ↦ 0) x = 0 := by ext i j; simp

/-- Constitutive identity $\boldsymbol{s} = 2 \mu_e \dot{\boldsymbol{\varepsilon}}$ relating
Brinkman shear stress to the symmetric strain-rate tensor. -/
theorem brinkmanShearStress_eq_two_smul_strainRateMatrix (μ_e : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    brinkmanShearStress μ_e v x = (2 * μ_e) • strainRateMatrix v x := by
  ext i j
  simp only [brinkmanShearStress_apply, Matrix.smul_apply, strainRateMatrix_apply, smul_eq_mul]
  ring

/-- Brinkman shear stress is symmetric for all effective viscosities and velocity fields. -/
theorem brinkmanShearStress_isSymm (μ_e : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (brinkmanShearStress μ_e v x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [add_comm]

/-- The matrix trace of Brinkman shear stress equals $2 \mu_e \nabla \cdot \boldsymbol{v}(x)$. -/
theorem brinkmanShearStress_trace (μ_e : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (brinkmanShearStress μ_e v x) =
      2 * μ_e * MeasureTheory.fderivDivergence v x := by
  rw [brinkmanShearStress_eq_two_smul_strainRateMatrix, Matrix.trace_smul, strainRateMatrix_trace,
    smul_eq_mul]

/-- Porous-fluid Cauchy stress tensor $\boldsymbol{\sigma} = -\theta p \boldsymbol{I} +
\boldsymbol{s}$, decomposed into porosity-weighted compressive fluid pressure and deviatoric shear
stress. -/
def cauchyStress (θ p : ℝ) (s : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  -(θ * p) • (1 : Matrix (Fin d) (Fin d) ℝ) + s

theorem cauchyStress_def :
    cauchyStress (d := d) = fun θ p s ↦ -(θ * p) • (1 : Matrix (Fin d) (Fin d) ℝ) + s := by rfl

@[simp, grind =] theorem cauchyStress_apply (θ p : ℝ) (s : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    cauchyStress θ p s i j =
      -(θ * p) * (1 : Matrix (Fin d) (Fin d) ℝ) i j + s i j := by simp [cauchyStress_def]

/-- Cauchy stress is symmetric whenever its deviatoric shear-stress component is symmetric. -/
theorem cauchyStress_isSymm {θ p : ℝ} {s : Matrix (Fin d) (Fin d) ℝ} (hs : s.IsSymm) :
    (cauchyStress θ p s).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    have hij : s j i = s i j := hs.apply i j
    simp [Matrix.one_apply, eq_comm, hij]

/-- Row-wise spatial divergence $(\nabla \cdot \boldsymbol{T})_i(x) =
\sum_{j} \partial_j T_{ij}(x)$ of a matrix-valued tensor field on $\mathbb{R}^d$. -/
def tensorDiv (T : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    ∑ j : Fin d, fderiv ℝ (fun y ↦ T y i j) x (EuclideanSpace.single j 1)

theorem tensorDiv_def (T : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    tensorDiv T = fun x ↦ WithLp.toLp 2 fun i : Fin d ↦
      ∑ j : Fin d, fderiv ℝ (fun y ↦ T y i j) x (EuclideanSpace.single j 1) := by rfl

@[simp, grind =] theorem tensorDiv_apply
    (T : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    tensorDiv T x i =
      ∑ j : Fin d, fderiv ℝ (fun y ↦ T y i j) x (EuclideanSpace.single j 1) := by rfl

@[simp] theorem tensorDiv_const (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorDiv (fun _ ↦ A) x = 0 := by ext i; simp

/-- Negation commutes with `tensorDiv`. -/
theorem tensorDiv_neg (T : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorDiv (fun y ↦ -T y) x = -tensorDiv T x := by
  ext i
  rw [tensorDiv_apply, PiLp.neg_apply, tensorDiv_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hneg : (fun y ↦ (-T y) i j) = -(fun y ↦ T y i j) := rfl
  rw [hneg, fderiv_neg, neg_apply]

/-- Linearity of `tensorDiv` under entrywise differentiable matrix addition at $x$. -/
theorem tensorDiv_add {T S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hT : ∀ i j, DifferentiableAt ℝ (fun y ↦ T y i j) x)
    (hS : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) x) :
    tensorDiv (fun y ↦ T y + S y) x = tensorDiv T x + tensorDiv S x := by
  ext i
  rw [tensorDiv_apply, PiLp.add_apply, tensorDiv_apply, tensorDiv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hadd : (fun y ↦ (T y + S y) i j) = (fun y ↦ T y i j) + (fun y ↦ S y i j) := rfl
  rw [hadd, fderiv_add (hT i j) (hS i j), add_apply]

/-- The row-wise divergence of an isotropic scalar multiple $\varphi(y) \boldsymbol{I}$ of the
identity matrix equals the gradient $\nabla \varphi(x)$. -/
theorem tensorDiv_smul_one (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorDiv (fun y ↦ φ y • (1 : Matrix (Fin d) (Fin d) ℝ)) x = gradient φ x := by
  ext i
  rw [tensorDiv_apply, gradient_euclidean_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hzero : (fun y ↦ (φ y • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) = fun _ ↦ 0 := by
      ext y; simp [Matrix.one_apply_ne hji.symm]
    rw [hzero]; simp
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Precomputed slope $\eta = (\mu_e - \mu) / (\mu (1 - \theta_{\mathrm{ref}}))$ for the linear
porosity-dependent viscosity across a blurred porous interface. -/
def viscositySlope (μ μ_e θ_ref : ℝ) : ℝ := (μ_e - μ) / (μ * (1 - θ_ref))

theorem viscositySlope_def :
    viscositySlope = fun μ μ_e θ_ref ↦ (μ_e - μ) / (μ * (1 - θ_ref)) := by rfl

@[grind =] theorem viscositySlope_apply (μ μ_e θ_ref : ℝ) :
    viscositySlope μ μ_e θ_ref = (μ_e - μ) / (μ * (1 - θ_ref)) := by rfl

/-- Linear porosity-dependent effective viscosity
$\widetilde{\mu}(\theta) = (1 + \eta (1 - \theta)) \mu$ interpolating between free-fluid molecular
viscosity $\mu$ at $\theta = 1$ and Brinkman viscosity $\mu_e$ at $\theta_{\mathrm{ref}}$. -/
def porosityViscosity (μ η θ : ℝ) : ℝ := (1 + η * (1 - θ)) * μ

theorem porosityViscosity_def :
    porosityViscosity = fun μ η θ ↦ (1 + η * (1 - θ)) * μ := by rfl

@[grind =] theorem porosityViscosity_apply (μ η θ : ℝ) :
    porosityViscosity μ η θ = (1 + η * (1 - θ)) * μ := by rfl

/-- At free-fluid porosity $\theta = 1$, `porosityViscosity` recovers $\mu$. -/
@[simp, grind =] theorem porosityViscosity_one (μ η : ℝ) :
    porosityViscosity μ η 1 = μ := by rw [porosityViscosity_apply]; ring

/-- At the reference porosity $\theta_{\mathrm{ref}} \neq 1$, `porosityViscosity` with slope
`viscositySlope μ μ_e θ_ref` recovers the Brinkman effective viscosity $\mu_e$. -/
theorem porosityViscosity_ref {μ μ_e θ_ref : ℝ} (hμ : μ ≠ 0) (hθ : θ_ref ≠ 1) :
    porosityViscosity μ (viscositySlope μ μ_e θ_ref) θ_ref = μ_e := by
  have h1 : 1 - θ_ref ≠ 0 := sub_ne_zero.mpr hθ.symm
  rw [porosityViscosity_apply, viscositySlope_apply]
  field_simp [hμ, h1]; ring

/-- Positivity of `porosityViscosity` on $(-\infty, 1]$ for $\mu > 0$ and $\eta \ge 0$. -/
theorem porosityViscosity_pos_of_nonneg_slope {μ η θ : ℝ} (hμ : 0 < μ) (hη : 0 ≤ η)
    (hθ : θ ≤ 1) :
    0 < porosityViscosity μ η θ := by
  rw [porosityViscosity_apply]
  have hterm : 0 ≤ η * (1 - θ) := mul_nonneg hη (sub_nonneg.mpr hθ)
  exact mul_pos (by linarith) hμ

/-- Positivity of `porosityViscosity` with `viscositySlope μ μ_e θ_ref` across $[0, 1]$ whenever
$0 < \mu \le \mu_e$ and $\theta_{\mathrm{ref}} < 1$. -/
theorem porosityViscosity_pos_on_Icc_zero_one {μ μ_e θ_ref θ : ℝ}
    (hμ : 0 < μ) (hμe : μ ≤ μ_e) (href : θ_ref < 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 < porosityViscosity μ (viscositySlope μ μ_e θ_ref) θ := by
  refine porosityViscosity_pos_of_nonneg_slope hμ ?_ hθ.2
  rw [viscositySlope_apply]
  exact div_nonneg (sub_nonneg.mpr hμe) (mul_pos hμ (sub_pos.mpr href)).le

/-- Positivity of `porosityViscosity` with `viscositySlope μ μ_e θ_ref` across
$[\theta_{\mathrm{ref}}, 1]$ for any $0 < \mu$, $0 < \mu_e$, and $\theta_{\mathrm{ref}} < 1$. -/
theorem porosityViscosity_pos_on_Icc_ref {μ μ_e θ_ref θ : ℝ}
    (hμ : 0 < μ) (hμe : 0 < μ_e) (href : θ_ref < 1) (hθ : θ ∈ Set.Icc θ_ref 1) :
    0 < porosityViscosity μ (viscositySlope μ μ_e θ_ref) θ := by
  have h1 : 0 < 1 - θ_ref := sub_pos.mpr href
  set t : ℝ := (1 - θ) / (1 - θ_ref)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hθ.2) h1.le
  have ht1 : t ≤ 1 := (div_le_one h1).mpr (sub_le_sub_left hθ.1 1)
  have hconv : porosityViscosity μ (viscositySlope μ μ_e θ_ref) θ =
      (1 - t) * μ + t * μ_e := by
    rw [porosityViscosity_apply, viscositySlope_apply]
    dsimp only [t]; field_simp [hμ.ne', h1.ne']; ring
  rw [hconv]
  rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
  · rw [← ht_zero]; simp [hμ]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) hμ.le) (mul_pos ht_pos hμe)

/-- For $\mu_e = 4 \mu$ and $\theta_{\mathrm{ref}} = 1/2$, `viscositySlope` equals $6$. -/
theorem viscositySlope_four_half {μ : ℝ} (hμ : μ ≠ 0) :
    viscositySlope μ (4 * μ) (1 / 2) = 6 := by
  rw [viscositySlope_apply]; field_simp [hμ]; ring

/-- Drumheller solid-skeleton buoyancy interaction force
$\boldsymbol{f}_b(x) = p(x) \nabla \theta(x)$ arising from spatial porosity gradients. -/
def buoyancyForce (p θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  p x • gradient θ x

theorem buoyancyForce_def (p θ : EuclideanSpace ℝ (Fin d) → ℝ) :
    buoyancyForce p θ = fun x ↦ p x • gradient θ x := by rfl

@[simp, grind =] theorem buoyancyForce_apply (p θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    buoyancyForce p θ x i = p x * gradient θ x i := by rfl

@[simp] theorem buoyancyForce_const_porosity (p : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    buoyancyForce p (fun _ ↦ θ₀) x = 0 := by simp [buoyancyForce_def, gradient_fun_const]

/-- Drumheller hydrostatic stress–buoyancy cancellation:
$\nabla \cdot (-\theta p \boldsymbol{I}) + p \nabla \theta = -\theta \nabla p$. -/
theorem tensorDiv_hydrostatic_add_buoyancyForce {θ p : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hθ : DifferentiableAt ℝ θ x) (hp : DifferentiableAt ℝ p x) :
    tensorDiv (fun y ↦ -(θ y * p y) • (1 : Matrix (Fin d) (Fin d) ℝ)) x +
        buoyancyForce p θ x =
      -(θ x) • gradient p x := by
  have heq : (fun y ↦ -(θ y * p y) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      fun y ↦ (-(θ y * p y)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by ext y i j; simp
  rw [heq, tensorDiv_smul_one, buoyancyForce_def]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradient_euclidean_apply]
  have hneg : (fun y ↦ -(θ y * p y)) = -(θ * p) := rfl
  rw [hneg, fderiv_neg, fderiv_mul hθ hp]
  simp only [neg_apply, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Full Cauchy stress–buoyancy identity: combining $\nabla \cdot \boldsymbol{\sigma}$ with
$\boldsymbol{f}_b = p \nabla \theta$ yields $-\theta \nabla p + \nabla \cdot \boldsymbol{s}$. -/
theorem tensorDiv_cauchyStress_add_buoyancyForce {θ p : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hθ : DifferentiableAt ℝ θ x) (hp : DifferentiableAt ℝ p x)
    (hs : ∀ i j, DifferentiableAt ℝ (fun y ↦ s y i j) x) :
    tensorDiv (fun y ↦ cauchyStress (θ y) (p y) (s y)) x + buoyancyForce p θ x =
      -(θ x) • gradient p x + tensorDiv s x := by
  have hhyd : ∀ i j : Fin d,
      DifferentiableAt ℝ (fun y ↦ (-(θ y * p y) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) x := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hdiag : (fun y ↦ (-(θ y * p y) • (1 : Matrix (Fin d) (Fin d) ℝ)) i i) = -(θ * p) := by
        ext y; simp
      rw [hdiag]
      exact (hθ.mul hp).neg
    · have hzero : (fun y ↦ (-(θ y * p y) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) = fun _ ↦ 0 := by
        ext y; simp [Matrix.one_apply_ne hij]
      rw [hzero]; exact differentiableAt_const 0
  have hsplit : tensorDiv (fun y ↦ cauchyStress (θ y) (p y) (s y)) x =
      tensorDiv (fun y ↦ -(θ y * p y) • (1 : Matrix (Fin d) (Fin d) ℝ)) x + tensorDiv s x :=
    tensorDiv_add hhyd hs
  rw [hsplit, add_right_comm, tensorDiv_hydrostatic_add_buoyancyForce hθ hp]

end StressViscosityAndBuoyancy

/-! ### Darcy–Forchheimer Drag, Kozeny–Carman, Ergun, and Input Parameter Conversions -/

section DragForceAndConversions

variable {d : ℕ}

/-- Isotropic Darcy–Forchheimer drag force per unit bulk volume
$\boldsymbol{f}_d = -(\theta^2 \mu / k) \boldsymbol{v} - \beta_F \theta^3 \rho \|\boldsymbol{v}\|
\boldsymbol{v}$. -/
def darcyForchheimerDrag (θ μ k β_F ρ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(θ ^ 2 * μ / k) • v - (β_F * θ ^ 3 * ρ * ‖v‖) • v

theorem darcyForchheimerDrag_def (θ μ k β_F ρ : ℝ) :
    darcyForchheimerDrag (d := d) θ μ k β_F ρ =
      fun v ↦ -(θ ^ 2 * μ / k) • v - (β_F * θ ^ 3 * ρ * ‖v‖) • v := by rfl

@[simp, grind =] theorem darcyForchheimerDrag_apply (θ μ k β_F ρ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    darcyForchheimerDrag θ μ k β_F ρ v i =
      -(θ ^ 2 * μ / k) * v i - (β_F * θ ^ 3 * ρ * ‖v‖) * v i := by simp [darcyForchheimerDrag_def]

@[simp] theorem darcyForchheimerDrag_zero (θ μ k β_F ρ : ℝ) :
    darcyForchheimerDrag θ μ k β_F ρ (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [darcyForchheimerDrag_def]

/-- Kozeny–Carman isotropic permeability $k = (\theta^3 / (1 - \theta)^2) \kappa$. -/
def kozenyCarmanPerm (θ κ : ℝ) : ℝ := θ ^ 3 / (1 - θ) ^ 2 * κ

theorem kozenyCarmanPerm_def : kozenyCarmanPerm = fun θ κ ↦ θ ^ 3 / (1 - θ) ^ 2 * κ := by rfl

@[grind =] theorem kozenyCarmanPerm_apply (θ κ : ℝ) :
    kozenyCarmanPerm θ κ = θ ^ 3 / (1 - θ) ^ 2 * κ := by rfl

/-- Kozeny–Carman permeability is strictly positive for $0 < \theta < 1$ and $\kappa > 0$. -/
theorem kozenyCarmanPerm_pos {θ κ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ : 0 < κ) :
    0 < kozenyCarmanPerm θ κ :=
  mul_pos (div_pos (pow_pos hθ₀ 3) (pow_pos (sub_pos.mpr hθ₁) 2)) hκ

/-- Ergun reference permeability $\kappa = d_{\mathrm{grain}}^2 / A$. -/
def ergunRefPerm (d_grain A : ℝ) : ℝ := d_grain ^ 2 / A

theorem ergunRefPerm_def : ergunRefPerm = fun d_grain A ↦ d_grain ^ 2 / A := by rfl

@[grind =] theorem ergunRefPerm_apply (d_grain A : ℝ) :
    ergunRefPerm d_grain A = d_grain ^ 2 / A := by rfl

/-- Ergun non-Darcy Forchheimer coefficient
$\beta_F = B / (\sqrt{A} \, \theta^{3/2} \sqrt{k})$. -/
def ergunBetaF (A B θ k : ℝ) : ℝ := B / (Real.sqrt A * θ ^ (3 / 2 : ℝ) * Real.sqrt k)

theorem ergunBetaF_def :
    ergunBetaF = fun A B θ k ↦ B / (Real.sqrt A * θ ^ (3 / 2 : ℝ) * Real.sqrt k) := by rfl

@[grind =] theorem ergunBetaF_apply (A B θ k : ℝ) :
    ergunBetaF A B θ k = B / (Real.sqrt A * θ ^ (3 / 2 : ℝ) * Real.sqrt k) := by rfl

@[simp, grind =] theorem ergunBetaF_zero_B (A θ k : ℝ) :
    ergunBetaF A 0 θ k = 0 := by simp [ergunBetaF_apply]

/-- Simplified linear drag coefficient $\widetilde{A} = \theta \mu / (\rho k)$. -/
def linearDragCoeff (θ μ ρ k : ℝ) : ℝ := θ * μ / (ρ * k)

theorem linearDragCoeff_def : linearDragCoeff = fun θ μ ρ k ↦ θ * μ / (ρ * k) := by rfl

@[grind =] theorem linearDragCoeff_apply (θ μ ρ k : ℝ) :
    linearDragCoeff θ μ ρ k = θ * μ / (ρ * k) := by rfl

/-- Simplified nonlinear Forchheimer drag coefficient
$\widetilde{B} = B \sqrt{\theta} / \sqrt{A k}$. -/
def nonlinearDragCoeff (A B θ k : ℝ) : ℝ := B * Real.sqrt θ / Real.sqrt (A * k)

theorem nonlinearDragCoeff_def :
    nonlinearDragCoeff = fun A B θ k ↦ B * Real.sqrt θ / Real.sqrt (A * k) := by rfl

@[grind =] theorem nonlinearDragCoeff_apply (A B θ k : ℝ) :
    nonlinearDragCoeff A B θ k = B * Real.sqrt θ / Real.sqrt (A * k) := by rfl

@[simp, grind =] theorem nonlinearDragCoeff_zero_B (A θ k : ℝ) :
    nonlinearDragCoeff A 0 θ k = 0 := by simp [nonlinearDragCoeff_apply]

/-- Simplified drag force parameterization
$\boldsymbol{f}_d = -\theta \rho (\widetilde{A} + \widetilde{B} \|\boldsymbol{v}\|)
\boldsymbol{v}$. -/
def simplifiedDragForce (θ ρ A_tilde B_tilde : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(θ * ρ * (A_tilde + B_tilde * ‖v‖)) • v

theorem simplifiedDragForce_def (θ ρ A_tilde B_tilde : ℝ) :
    simplifiedDragForce (d := d) θ ρ A_tilde B_tilde =
      fun v ↦ -(θ * ρ * (A_tilde + B_tilde * ‖v‖)) • v := by rfl

@[simp, grind =] theorem simplifiedDragForce_apply (θ ρ A_tilde B_tilde : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    simplifiedDragForce θ ρ A_tilde B_tilde v i =
      -(θ * ρ * (A_tilde + B_tilde * ‖v‖)) * v i := by simp [simplifiedDragForce_def]

@[simp] theorem simplifiedDragForce_zero (θ ρ A_tilde B_tilde : ℝ) :
    simplifiedDragForce θ ρ A_tilde B_tilde (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [simplifiedDragForce_def]

/-- Substituting Ergun's non-Darcy coefficient $\beta_F$ into `darcyForchheimerDrag` recovers
`simplifiedDragForce` with coefficients $\widetilde{A} = \theta \mu / (\rho k)$ and
$\widetilde{B} = B \sqrt{\theta} / \sqrt{A k}$. -/
theorem darcyForchheimerDrag_eq_simplifiedDragForce {θ μ k A B ρ : ℝ}
    (hθ : 0 < θ) (hρ : 0 < ρ) (hA : 0 < A) (hk : 0 < k)
    (v : EuclideanSpace ℝ (Fin d)) :
    darcyForchheimerDrag θ μ k (ergunBetaF A B θ k) ρ v =
      simplifiedDragForce θ ρ (linearDragCoeff θ μ ρ k) (nonlinearDragCoeff A B θ k) v := by
  have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hsk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have hsθ : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
  have hrpow : θ ^ (3 / 2 : ℝ) = θ * Real.sqrt θ := by
    have hsplit : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add hθ, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hlin : θ ^ 2 * μ / k = θ * ρ * linearDragCoeff θ μ ρ k := by
    rw [linearDragCoeff_apply]; field_simp [hρ.ne', hk.ne']
  have hnonlin : ergunBetaF A B θ k * θ ^ 3 * ρ = θ * ρ * nonlinearDragCoeff A B θ k := by
    rw [ergunBetaF_apply, nonlinearDragCoeff_apply, Real.sqrt_mul hA.le k, hrpow]
    field_simp [hsA, hsk, hsθ, hθ.ne']
    rw [Real.sq_sqrt hθ.le]
  ext i
  rw [darcyForchheimerDrag_apply, simplifiedDragForce_apply, hlin, hnonlin]
  ring

/-- Setting $B = 0$ eliminates quadratic Forchheimer resistance and recovers linear Darcy drag
$-(\theta^2 \mu / k) \boldsymbol{v}$. -/
theorem simplifiedDragForce_darcian {θ μ ρ k A : ℝ} (hρ : ρ ≠ 0) (hk : k ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) :
    simplifiedDragForce θ ρ (linearDragCoeff θ μ ρ k) (nonlinearDragCoeff A 0 θ k) v =
      -(θ ^ 2 * μ / k) • v := by
  ext i
  rw [simplifiedDragForce_apply, nonlinearDragCoeff_zero_B, zero_mul, add_zero,
    linearDragCoeff_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hρ, hk]

/-- Input 1 Kozeny–Carman permeability conversion from reference $(k_{\mathrm{ref}},
\theta_{\mathrm{ref}})$:
$k = (\theta^3 / \theta_{\mathrm{ref}}^3) ((1 - \theta_{\mathrm{ref}})^2 / (1 - \theta)^2)
k_{\mathrm{ref}}$. -/
def kozenyCarmanPermFromRef (θ θ_ref k_ref : ℝ) : ℝ :=
  (θ ^ 3 / θ_ref ^ 3) * ((1 - θ_ref) ^ 2 / (1 - θ) ^ 2) * k_ref

theorem kozenyCarmanPermFromRef_def :
    kozenyCarmanPermFromRef =
      fun θ θ_ref k_ref ↦ (θ ^ 3 / θ_ref ^ 3) * ((1 - θ_ref) ^ 2 / (1 - θ) ^ 2) * k_ref := by rfl

@[grind =] theorem kozenyCarmanPermFromRef_apply (θ θ_ref k_ref : ℝ) :
    kozenyCarmanPermFromRef θ θ_ref k_ref =
      (θ ^ 3 / θ_ref ^ 3) * ((1 - θ_ref) ^ 2 / (1 - θ) ^ 2) * k_ref := by rfl

/-- Evaluating `kozenyCarmanPermFromRef` on $k_{\mathrm{ref}} = \mathrm{kozenyCarmanPerm}
(\theta_{\mathrm{ref}}, \kappa)$ reproduces `kozenyCarmanPerm θ κ`. -/
theorem kozenyCarmanPermFromRef_eq_kozenyCarmanPerm {θ θ_ref κ : ℝ}
    (hθ₀ : θ_ref ≠ 0) (hθ₁ : θ_ref ≠ 1) :
    kozenyCarmanPermFromRef θ θ_ref (kozenyCarmanPerm θ_ref κ) = kozenyCarmanPerm θ κ := by
  have hsub : 1 - θ_ref ≠ 0 := sub_ne_zero.mpr hθ₁.symm
  rw [kozenyCarmanPermFromRef_apply, kozenyCarmanPerm_apply, kozenyCarmanPerm_apply]
  by_cases h1 : 1 - θ = 0
  · rw [h1]; simp
  · field_simp [hθ₀, hsub, h1]

/-- Input 2 Kozeny–Carman hydraulic-conductivity conversion from reference $(K_{\mathrm{ref}},
\theta_{\mathrm{ref}})$:
$K = (\theta^3 / \theta_{\mathrm{ref}}^3) ((1 - \theta_{\mathrm{ref}})^2 / (1 - \theta)^2)
K_{\mathrm{ref}}$. -/
def kozenyCarmanHydCondFromRef (θ θ_ref K_ref : ℝ) : ℝ :=
  (θ ^ 3 / θ_ref ^ 3) * ((1 - θ_ref) ^ 2 / (1 - θ) ^ 2) * K_ref

theorem kozenyCarmanHydCondFromRef_def :
    kozenyCarmanHydCondFromRef =
      fun θ θ_ref K_ref ↦ (θ ^ 3 / θ_ref ^ 3) * ((1 - θ_ref) ^ 2 / (1 - θ) ^ 2) * K_ref := by rfl

@[grind =] theorem kozenyCarmanHydCondFromRef_apply (θ θ_ref K_ref : ℝ) :
    kozenyCarmanHydCondFromRef θ θ_ref K_ref =
      (θ ^ 3 / θ_ref ^ 3) * ((1 - θ_ref) ^ 2 / (1 - θ) ^ 2) * K_ref := by rfl

/-- Input 3 Kozeny–Carman–Ergun permeability from effective reference grain size $d_{\mathrm{ref}}$:
$k = (\theta^3 / (1 - \theta)^2) (d_{\mathrm{ref}}^2 / A)$. -/
def kozenyCarmanPermFromGrain (θ d_ref A : ℝ) : ℝ :=
  (θ ^ 3 / (1 - θ) ^ 2) * (d_ref ^ 2 / A)

theorem kozenyCarmanPermFromGrain_def :
    kozenyCarmanPermFromGrain =
      fun θ d_ref A ↦ (θ ^ 3 / (1 - θ) ^ 2) * (d_ref ^ 2 / A) := by rfl

@[grind =] theorem kozenyCarmanPermFromGrain_apply (θ d_ref A : ℝ) :
    kozenyCarmanPermFromGrain θ d_ref A = (θ ^ 3 / (1 - θ) ^ 2) * (d_ref ^ 2 / A) := by rfl

/-- `kozenyCarmanPermFromGrain` equals `kozenyCarmanPerm` with Ergun reference permeability. -/
theorem kozenyCarmanPermFromGrain_eq_kozenyCarmanPerm (θ d_ref A : ℝ) :
    kozenyCarmanPermFromGrain θ d_ref A = kozenyCarmanPerm θ (ergunRefPerm d_ref A) := by rfl

/-- Input 2 linear drag coefficient $\widetilde{A} = \theta g / K$ from hydraulic conductivity. -/
def linearDragFromHydCond (θ g K : ℝ) : ℝ := θ * g / K

theorem linearDragFromHydCond_def : linearDragFromHydCond = fun θ g K ↦ θ * g / K := by rfl

@[grind =] theorem linearDragFromHydCond_apply (θ g K : ℝ) :
    linearDragFromHydCond θ g K = θ * g / K := by rfl

/-- Input 2 nonlinear drag coefficient $\widetilde{B} = B \sqrt{\theta \rho g} / \sqrt{A K \mu}$
from hydraulic conductivity $K$. -/
def nonlinearDragFromHydCond (A B θ ρ g K μ : ℝ) : ℝ :=
  B * Real.sqrt (θ * ρ * g) / Real.sqrt (A * K * μ)

theorem nonlinearDragFromHydCond_def :
    nonlinearDragFromHydCond =
      fun A B θ ρ g K μ ↦ B * Real.sqrt (θ * ρ * g) / Real.sqrt (A * K * μ) := by rfl

@[grind =] theorem nonlinearDragFromHydCond_apply (A B θ ρ g K μ : ℝ) :
    nonlinearDragFromHydCond A B θ ρ g K μ =
      B * Real.sqrt (θ * ρ * g) / Real.sqrt (A * K * μ) := by rfl

/-- Input 3 linear drag coefficient
$\widetilde{A} = A \mu (1 - \theta)^2 / (\theta^2 \rho d_{\mathrm{ref}}^2)$ from grain size
$d_{\mathrm{ref}}$. -/
def linearDragFromGrain (A μ θ ρ d_ref : ℝ) : ℝ :=
  A * μ * (1 - θ) ^ 2 / (θ ^ 2 * ρ * d_ref ^ 2)

theorem linearDragFromGrain_def :
    linearDragFromGrain =
      fun A μ θ ρ d_ref ↦ A * μ * (1 - θ) ^ 2 / (θ ^ 2 * ρ * d_ref ^ 2) := by rfl

@[grind =] theorem linearDragFromGrain_apply (A μ θ ρ d_ref : ℝ) :
    linearDragFromGrain A μ θ ρ d_ref =
      A * μ * (1 - θ) ^ 2 / (θ ^ 2 * ρ * d_ref ^ 2) := by rfl

/-- Input 3 nonlinear drag coefficient
$\widetilde{B} = B (1 - \theta) / (\theta d_{\mathrm{ref}})$ from grain size $d_{\mathrm{ref}}$. -/
def nonlinearDragFromGrain (B θ d_ref : ℝ) : ℝ := B * (1 - θ) / (θ * d_ref)

theorem nonlinearDragFromGrain_def :
    nonlinearDragFromGrain = fun B θ d_ref ↦ B * (1 - θ) / (θ * d_ref) := by rfl

@[grind =] theorem nonlinearDragFromGrain_apply (B θ d_ref : ℝ) :
    nonlinearDragFromGrain B θ d_ref = B * (1 - θ) / (θ * d_ref) := by rfl

/-- Under $K_{\mathrm{ref}} = (\rho g / \mu) k_{\mathrm{ref}}$, `kozenyCarmanHydCondFromRef` scales
`kozenyCarmanPermFromRef` by $\rho g / \mu$. -/
theorem kozenyCarmanHydCondFromRef_eq_mul_permFromRef (θ θ_ref ρ g μ k_ref : ℝ) :
    kozenyCarmanHydCondFromRef θ θ_ref (ρ * g / μ * k_ref) =
      ρ * g / μ * kozenyCarmanPermFromRef θ θ_ref k_ref := by
  rw [kozenyCarmanHydCondFromRef_apply, kozenyCarmanPermFromRef_apply]; ring

/-- Algebraic equivalence of Input 2 (hydraulic conductivity $K = (\rho g / \mu) k$) with Input 1
for both $\widetilde{A}$ and $\widetilde{B}$. -/
theorem dragCoeff_input2_equiv {A B θ ρ g μ k : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hμ : 0 < μ) (hk : 0 < k) (hA : 0 < A) (hθ : 0 ≤ θ) :
    linearDragFromHydCond θ g (ρ * g / μ * k) = linearDragCoeff θ μ ρ k ∧
      nonlinearDragFromHydCond A B θ ρ g (ρ * g / μ * k) μ = nonlinearDragCoeff A B θ k := by
  refine ⟨?_, ?_⟩
  · rw [linearDragFromHydCond_apply, linearDragCoeff_apply]
    field_simp [hρ.ne', hg.ne', hμ.ne', hk.ne']
  · rw [nonlinearDragFromHydCond_apply, nonlinearDragCoeff_apply]
    have hsrg : Real.sqrt (ρ * g) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hρ hg)).ne'
    have hAk : 0 < A * k := mul_pos hA hk
    have hsAk : Real.sqrt (A * k) ≠ 0 := (Real.sqrt_pos.mpr hAk).ne'
    have hnum : θ * ρ * g = θ * (ρ * g) := by ring
    have hden : A * (ρ * g / μ * k) * μ = (A * k) * (ρ * g) := by field_simp [hμ.ne']
    rw [hnum, hden, Real.sqrt_mul hθ, Real.sqrt_mul hAk.le]
    field_simp [hsrg, hsAk]

/-- Algebraic equivalence of Input 3 (effective grain diameter $d_{\mathrm{ref}}$ with
$k = \mathrm{kozenyCarmanPermFromGrain}(\theta, d_{\mathrm{ref}}, A)$) with Input 1 for
$\widetilde{A}$, $\widetilde{B}$, and the Darcy–Forchheimer drag vector. -/
theorem dragCoeff_input3_equiv {A B μ θ ρ d_ref : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hd : 0 < d_ref) (hA : 0 < A) (hρ : 0 < ρ)
    (v : EuclideanSpace ℝ (Fin d)) :
    let k := kozenyCarmanPermFromGrain θ d_ref A
    linearDragFromGrain A μ θ ρ d_ref = linearDragCoeff θ μ ρ k ∧
      nonlinearDragFromGrain B θ d_ref = nonlinearDragCoeff A B θ k ∧
      darcyForchheimerDrag θ μ k (ergunBetaF A B θ k) ρ v =
        simplifiedDragForce θ ρ
          (linearDragFromGrain A μ θ ρ d_ref) (nonlinearDragFromGrain B θ d_ref) v := by
  intro k
  have h1 : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hk : 0 < k := kozenyCarmanPerm_pos hθ₀ hθ₁ (div_pos (pow_pos hd 2) hA)
  have hlin : linearDragFromGrain A μ θ ρ d_ref = linearDragCoeff θ μ ρ k := by
    rw [linearDragFromGrain_apply, linearDragCoeff_apply]
    dsimp only [k]; rw [kozenyCarmanPermFromGrain_apply]
    field_simp [hθ₀.ne', h1.ne', hd.ne', hA.ne', hρ.ne']
  have hnonlin : nonlinearDragFromGrain B θ d_ref = nonlinearDragCoeff A B θ k := by
    rw [nonlinearDragFromGrain_apply, nonlinearDragCoeff_apply]
    have hAk_eq : A * k = θ * (θ * d_ref / (1 - θ)) ^ 2 := by
      dsimp only [k]; rw [kozenyCarmanPermFromGrain_apply]; field_simp [hA.ne', h1.ne']
    have hq_pos : 0 < θ * d_ref / (1 - θ) := div_pos (mul_pos hθ₀ hd) h1
    have hsθ : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ₀).ne'
    rw [hAk_eq, Real.sqrt_mul hθ₀.le, Real.sqrt_sq hq_pos.le]
    field_simp [hsθ, hθ₀.ne', hd.ne', h1.ne']
  refine ⟨hlin, hnonlin, ?_⟩
  rw [hlin, hnonlin]
  exact darcyForchheimerDrag_eq_simplifiedDragForce hθ₀ hρ hA hk v

end DragForceAndConversions

/-! ### Unified Momentum Balance, Regime Specializations, and 3D Hydrostatic Equilibrium -/

section UnifiedMomentumBalance

variable {d : ℕ}

/-- Unified Navier–Stokes / Darcy–Brinkman–Forchheimer momentum residual
$\theta \rho (\dot{\boldsymbol{v}} - \boldsymbol{b}) + \theta \nabla p - \nabla \cdot \boldsymbol{s}
+ \theta \rho (\widetilde{A} + \widetilde{B} \|\boldsymbol{v}\|) \boldsymbol{v}$. -/
def unifiedEquilibriumResidual
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (vDot b v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (θ x * ρ) • (vDot x - b x) + θ x • gradient p x - tensorDiv s x +
    (θ x * ρ * (A_tilde x + B_tilde x * ‖v x‖)) • v x

theorem unifiedEquilibriumResidual_def
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (vDot b v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ) :
    unifiedEquilibriumResidual θ ρ vDot b v p s A_tilde B_tilde = fun x ↦
      (θ x * ρ) • (vDot x - b x) + θ x • gradient p x - tensorDiv s x +
        (θ x * ρ * (A_tilde x + B_tilde x * ‖v x‖)) • v x := by rfl

@[simp, grind =] theorem unifiedEquilibriumResidual_apply
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (vDot b v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    unifiedEquilibriumResidual θ ρ vDot b v p s A_tilde B_tilde x i =
      (θ x * ρ) * (vDot x i - b x i) + θ x * gradient p x i - tensorDiv s x i +
        (θ x * ρ * (A_tilde x + B_tilde x * ‖v x‖)) * v x i := by
  simp [unifiedEquilibriumResidual_def]

/-- Exact vector identity equating `unifiedEquilibriumResidual` to the difference between the
left-hand and right-hand sides of the Cauchy momentum balance equation. -/
theorem unifiedEquilibriumResidual_eq_momentumBalance_sub
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ}
    {vDot b v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hθ : DifferentiableAt ℝ θ x) (hp : DifferentiableAt ℝ p x)
    (hs : ∀ i j, DifferentiableAt ℝ (fun y ↦ s y i j) x) :
    unifiedEquilibriumResidual θ ρ vDot b v p s A_tilde B_tilde x =
      (θ x * ρ) • vDot x -
        (tensorDiv (fun y ↦ cauchyStress (θ y) (p y) (s y)) x + (θ x * ρ) • b x +
          buoyancyForce p θ x +
          simplifiedDragForce (θ x) ρ (A_tilde x) (B_tilde x) (v x)) := by
  have hcauchy : tensorDiv (fun y ↦ cauchyStress (θ y) (p y) (s y)) x +
      (θ x * ρ) • b x + buoyancyForce p θ x =
      -(θ x) • gradient p x + tensorDiv s x + (θ x * ρ) • b x := by
    rw [add_right_comm, tensorDiv_cauchyStress_add_buoyancyForce hθ hp hs]
  rw [hcauchy]
  ext i
  simp only [unifiedEquilibriumResidual_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    simplifiedDragForce_apply, smul_eq_mul]
  ring

/-- Exact equivalence between vanishing of `unifiedEquilibriumResidual` and the porous-fluid Cauchy
linear momentum balance
$\bar{\rho} \dot{\boldsymbol{v}} = \nabla \cdot \boldsymbol{\sigma} + \bar{\rho} \boldsymbol{b} +
\boldsymbol{f}_b + \boldsymbol{f}_d$. -/
theorem unifiedEquilibriumResidual_eq_zero_iff_momentumBalance
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ}
    {vDot b v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hθ : DifferentiableAt ℝ θ x) (hp : DifferentiableAt ℝ p x)
    (hs : ∀ i j, DifferentiableAt ℝ (fun y ↦ s y i j) x) :
    unifiedEquilibriumResidual θ ρ vDot b v p s A_tilde B_tilde x = 0 ↔
      (θ x * ρ) • vDot x =
        tensorDiv (fun y ↦ cauchyStress (θ y) (p y) (s y)) x + (θ x * ρ) • b x +
          buoyancyForce p θ x +
          simplifiedDragForce (θ x) ρ (A_tilde x) (B_tilde x) (v x) := by
  rw [unifiedEquilibriumResidual_eq_momentumBalance_sub hθ hp hs, sub_eq_zero]

/-- In the free-fluid regime ($\theta \equiv 1$ and $\widetilde{A} = \widetilde{B} = 0$), the
unified mass and momentum residuals reduce to the incompressible Navier–Stokes system
$\nabla \cdot \boldsymbol{v} = 0$ and
$\rho \dot{\boldsymbol{v}} + \nabla p - \nabla \cdot \boldsymbol{s} = \rho \boldsymbol{b}$. -/
theorem navierStokes_reduction_iff (ρ μ : ℝ)
    (vDot b v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (continuityResidual (fun _ ↦ 1) v x = 0 ∧
      unifiedEquilibriumResidual (fun _ ↦ 1) ρ vDot b v p (brinkmanShearStress μ v)
        (fun _ ↦ 0) (fun _ ↦ 0) x = 0) ↔
      (MeasureTheory.fderivDivergence v x = 0 ∧
        ρ • vDot x + gradient p x - tensorDiv (brinkmanShearStress μ v) x = ρ • b x) := by
  rw [continuityResidual_const_one]
  refine and_congr_right' ?_
  have hres : unifiedEquilibriumResidual (fun _ ↦ 1) ρ vDot b v p (brinkmanShearStress μ v)
      (fun _ ↦ 0) (fun _ ↦ 0) x =
      (ρ • vDot x + gradient p x - tensorDiv (brinkmanShearStress μ v) x) - ρ • b x := by
    ext i
    simp only [unifiedEquilibriumResidual_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  rw [hres, sub_eq_zero]

/-- Omitting fluid inertia ($\dot{\boldsymbol{v}} \equiv 0$) reduces `unifiedEquilibriumResidual`
with Brinkman shear stress to the steady Darcy–Brinkman–Forchheimer equation
$\theta \nabla p - \nabla \cdot \boldsymbol{s} +
\theta \rho (\widetilde{A} + \widetilde{B} \|\boldsymbol{v}\|) \boldsymbol{v} =
\theta \rho \boldsymbol{b}$. -/
theorem darcyBrinkmanForchheimer_eq_zero_iff
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ μ_e : ℝ)
    (b v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    unifiedEquilibriumResidual θ ρ (fun _ ↦ 0) b v p (brinkmanShearStress μ_e v)
        A_tilde B_tilde x = 0 ↔
      θ x • gradient p x - tensorDiv (brinkmanShearStress μ_e v) x +
        (θ x * ρ * (A_tilde x + B_tilde x * ‖v x‖)) • v x = (θ x * ρ) • b x := by
  have hres : unifiedEquilibriumResidual θ ρ (fun _ ↦ 0) b v p (brinkmanShearStress μ_e v)
      A_tilde B_tilde x =
      (θ x • gradient p x - tensorDiv (brinkmanShearStress μ_e v) x +
        (θ x * ρ * (A_tilde x + B_tilde x * ‖v x‖)) • v x) - (θ x * ρ) • b x := by
    ext i
    simp only [unifiedEquilibriumResidual_apply, PiLp.zero_apply, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hres, sub_eq_zero]

/-- Three-dimensional hydrostatic porous equilibrium: for any spatially differentiable porosity
field $\theta : \mathbb{R}^3 \to \mathbb{R}$, linear hydrostatic pressure
$p(x) = p_0 - \rho g x_2$, and downward gravity $\boldsymbol{b}(x) = -g \boldsymbol{e}_2$, the
quiescent state $\boldsymbol{v} = \dot{\boldsymbol{v}} = 0$ satisfies both continuity and the full
Cauchy momentum balance identically across porosity gradients without spurious parasitic flow. -/
theorem hydrostatic_porous_equilibrium_3d
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ} (ρ g p₀ μ_e : ℝ)
    (A_tilde B_tilde : EuclideanSpace ℝ (Fin 3) → ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hθ : DifferentiableAt ℝ θ x) :
    let p : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ p₀ - ρ * g * y 2
    let b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ ↦ (-g) • EuclideanSpace.single 2 1
    let vZero : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    let s := brinkmanShearStress μ_e vZero
    continuityResidual θ vZero x = 0 ∧
      unifiedEquilibriumResidual θ ρ vZero b vZero p s A_tilde B_tilde x = 0 ∧
      (θ x * ρ) • vZero x =
        tensorDiv (fun y ↦ cauchyStress (θ y) (p y) (s y)) x + (θ x * ρ) • b x +
          buoyancyForce p θ x +
          simplifiedDragForce (θ x) ρ (A_tilde x) (B_tilde x) (vZero x) := by
  intro p b vZero s
  let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hp_diff : DifferentiableAt ℝ p x :=
    (differentiableAt_const p₀).sub (p₂.differentiableAt.const_mul (ρ * g))
  have hs_zero : s = fun _ ↦ (0 : Matrix (Fin 3) (Fin 3) ℝ) := by ext y i j; simp [s, vZero]
  have hs_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ s y i j) x := by
    intro i j; rw [hs_zero]; exact differentiableAt_const 0
  have hgrad_p : gradient p x = (-(ρ * g)) • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i
    have h1 : HasFDerivAt p (0 - (ρ * g) • p₂) x :=
      (hasFDerivAt_const p₀ x).sub (p₂.hasFDerivAt.const_mul (ρ * g))
    rw [gradient_euclidean_apply, h1.fderiv]
    by_cases hi : i = 2 <;> simp [p₂, hi]
  have hres : unifiedEquilibriumResidual θ ρ vZero b vZero p s A_tilde B_tilde x = 0 := by
    ext i
    rw [unifiedEquilibriumResidual_apply, hgrad_p, hs_zero, tensorDiv_const]
    simp only [vZero, b, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, norm_zero, mul_zero,
      add_zero]
    ring
  exact ⟨continuityResidual_zero_right θ x, hres,
    (unifiedEquilibriumResidual_eq_zero_iff_momentumBalance hθ hp_diff hs_diff).mp hres⟩

/-- Concrete non-degenerate three-dimensional smooth variable-porosity hydrostatic benchmark
$\theta(x) = \tfrac{1}{2} + \tfrac{1}{4}\sin(x_2)$ on $\mathbb{R}^3$: the porosity takes values in
$(0, 1)$, exhibits a nonvanishing Drumheller buoyancy force $p(0) \nabla \theta(0) \neq 0$ and
nonvanishing pressure gradient $\nabla p(0) \neq 0$, yet satisfies exact continuity and Cauchy
momentum equilibrium everywhere on $\mathbb{R}^3$. -/
theorem hydrostatic_blurred_witness_3d {ρ g p₀ : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hp₀ : p₀ ≠ 0) (μ_e : ℝ)
    (A_tilde B_tilde : EuclideanSpace ℝ (Fin 3) → ℝ) :
    let θ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ 1 / 2 + (1 / 4 : ℝ) * Real.sin (y 2)
    let p : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ p₀ - ρ * g * y 2
    let b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ ↦ (-g) • EuclideanSpace.single 2 1
    let vZero : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    (∀ x, 0 < θ x ∧ θ x < 1) ∧
      buoyancyForce p θ 0 ≠ 0 ∧
      gradient p 0 ≠ 0 ∧
      (∀ x, continuityResidual θ vZero x = 0 ∧
        unifiedEquilibriumResidual θ ρ vZero b vZero p (brinkmanShearStress μ_e vZero)
          A_tilde B_tilde x = 0) := by
  intro θ p b vZero
  let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hθ_diff : ∀ x, DifferentiableAt ℝ θ x := fun x ↦
    (differentiableAt_const (1 / 2 : ℝ)).add
      ((Real.differentiableAt_sin.comp x p₂.differentiableAt).const_mul (1 / 4 : ℝ))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have hsin := Real.sin_mem_Icc (x 2)
    dsimp only [θ]
    exact ⟨by linarith [hsin.1], by linarith [hsin.2]⟩
  · intro hbuoy
    have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) hbuoy
    have hgrad_θ2 : gradient θ 0 2 = 1 / 4 := by
      have hf : HasFDerivAt θ (0 + (1 / 4 : ℝ) • ((Real.cos (0 : ℝ)) • p₂)) 0 :=
        (hasFDerivAt_const (1 / 2 : ℝ) 0).add
          (((Real.hasDerivAt_sin 0).comp_hasFDerivAt 0 p₂.hasFDerivAt).const_mul (1 / 4 : ℝ))
      rw [gradient_euclidean_apply, hf.fderiv]
      simp [p₂]
    have hp0_val : p 0 = p₀ := by simp [p]
    rw [buoyancyForce_apply, hp0_val, hgrad_θ2] at hcoord
    exact hp₀ (by linarith [show p₀ * (1 / 4 : ℝ) = 0 from hcoord])
  · intro hgp
    have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) hgp
    have hf : HasFDerivAt p (0 - (ρ * g) • p₂) 0 :=
      (hasFDerivAt_const p₀ 0).sub (p₂.hasFDerivAt.const_mul (ρ * g))
    rw [gradient_euclidean_apply, hf.fderiv] at hcoord
    have hrg : -(ρ * g) = 0 := by simpa [p₂] using hcoord
    linarith [mul_pos hρ hg]
  · intro x
    obtain ⟨hc, hu, _⟩ := hydrostatic_porous_equilibrium_3d ρ g p₀ μ_e A_tilde B_tilde (hθ_diff x)
    exact ⟨hc, hu⟩

end UnifiedMomentumBalance

end Papers.arxiv_2402_11719
