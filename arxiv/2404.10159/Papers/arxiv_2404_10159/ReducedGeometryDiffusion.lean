module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10159.ContinuumBDF

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Reduced Geometry RTEs and Diffusion Equation Sign Analysis

Formalizes Sections 2.1 (`\eqref{eq:diffusion}`) and 2.2 (`subsec:reduced-geometry`) of
`arXiv:2404.10159v1`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **1D Slab Geometry `\eqref{eq:1d}`**: angular integral reduction
   `⟨u⟩ = (1/2) ∫_{-1}^1 u(z, μ) dμ`, equivalence between `IsSteadyRTESolution` and
   `IsRepaired1DSlabRTESolution` (restoring the factor `ε` on the source), and a witness
   disproving equivalence for the literal unscaled source at `prelim.tex:122`.
2. **2D Plane-Parallel Model `\eqref{eq:2d}`**: coordinate equivalence in spherical angles
   `(θ, φ)` with `μ = cos θ`.
3. **Periodic Divergence Theorem & Diffusion Sign Analysis**: integration by parts on
   $\mathbb{T}^3$, coercivity and uniqueness of the repaired diffusion operator
   $-\nabla\cdot(\frac{1}{3\sigma_{\mathrm{t}}}\nabla u) + \sigma_{\mathrm{a}} u$, and explicit
   Fourier witnesses refuting uniqueness and positivity for the literal `+\nabla\cdot(...)`
   operator at `prelim.tex:88,95`.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped Real Topology

namespace Papers.arxiv_2404_10159

local notation "T3" => UnitAddTorus (Fin 3)
local notation "T2" => UnitAddTorus (Fin 2)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: 1D Slab Geometry Reduction and `\eqref{eq:1d}` Source Erratum -/

/-- For any continuous `g : ℝ → ℝ`, the 3D spherical average of `ω ↦ g (ω₂)` reduces to the 1D
slab average $\frac{1}{2} \int_{-1}^1 g(\mu)\,\mathrm{d}\mu$. -/
theorem angularAvg_comp_coordTwo {g : ℝ → ℝ} (hg : Continuous g) :
    angularAvg (fun ω : S2 ↦ g ((ω : E3) 2)) = (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, g μ := by
  have hint : Integrable (fun ω : S2 ↦ g ((ω : E3) 2)) sphereMeas :=
    integrable_of_continuous_sphereMeas
      (hg.comp ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_subtype_val))
  rw [sphereMeas_def] at hint
  rw [angularAvg_def, sphereMeas_def, SphericalHarmonic.integral_unitSphere3D_real hint]
  have hinner (θ : ℝ) (_ : θ ∈ Set.uIcc 0 Real.pi) :
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        g ((SphericalHarmonic.colatSpherePoint θ φ : E3) 2)) * Real.sin θ =
      (2 * Real.pi) * (g (Real.cos θ) * Real.sin θ) := by
    have hcongr :
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          g ((SphericalHarmonic.colatSpherePoint θ φ : E3) 2)) =
        ∫ _ in (0 : ℝ)..(2 * Real.pi), g (Real.cos θ) := by
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [SphericalHarmonic.coe_colatSpherePoint, SphericalHarmonic.polarPoint3D_two, one_mul]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have houter :
      (∫ θ in (0 : ℝ)..Real.pi,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          g ((SphericalHarmonic.colatSpherePoint θ φ : E3) 2)) * Real.sin θ) =
      (2 * Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ := by
    rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul]
  have hcos :
      ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ =
        ∫ μ in (-1 : ℝ)..1, g μ := by
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := Real.pi)
      (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := g)
      (fun θ _ ↦ Real.hasDerivAt_cos θ) Real.continuous_sin.neg.continuousOn hg.continuousOn
    simp only [Function.comp_def, Real.cos_zero, Real.cos_pi, mul_neg] at hsub
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm (-1) 1] at hsub
    linarith
  rw [houter, hcos]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- 1D directional derivative $\partial_z v(z)$ on the unit circle `UnitAddCircle`. -/
def circleDeriv (v : UnitAddCircle → ℝ) (z : UnitAddCircle) : ℝ :=
  deriv (fun t : ℝ ↦ v (z + (t : UnitAddCircle))) 0

lemma circleDeriv_def (v : UnitAddCircle → ℝ) (z : UnitAddCircle) :
    circleDeriv v z = deriv (fun t : ℝ ↦ v (z + (t : UnitAddCircle))) 0 := by rfl

/-- Lifting a 1D spatial field $\sigma(z)$ to $\mathbb{T}^3$ via $z = x_2$. -/
def lift1DSpatial (σ : UnitAddCircle → ℝ) (x : T3) : ℝ := σ (x 2)

lemma lift1DSpatial_def (σ : UnitAddCircle → ℝ) (x : T3) : lift1DSpatial σ x = σ (x 2) := by rfl

/-- Lifting a 1D slab angular function $u_1(z, \mu)$ to $\mathbb{T}^3 \times \mathbb{S}^2$ via
$(x, \boldsymbol{\omega}) \mapsto u_1(x_2, \omega_2)$. -/
def lift1DToT3 (u₁ : UnitAddCircle → ℝ → ℝ) (x : T3) (ω : S2) : ℝ :=
  u₁ (x 2) ((ω : E3) 2)

lemma lift1DToT3_def (u₁ : UnitAddCircle → ℝ → ℝ) (x : T3) (ω : S2) :
    lift1DToT3 u₁ x ω = u₁ (x 2) ((ω : E3) 2) := by rfl

/-- Repaired 1D slab RTE (`prelim.tex:122` `\eqref{eq:1d}` with the diffusive scaling factor
$\varepsilon$ restored on $\varepsilon f$). -/
def IsRepaired1DSlabRTESolution (ε : ℝ) (σ_t σ_a : UnitAddCircle → ℝ)
    (f₁ u₁ : UnitAddCircle → ℝ → ℝ) : Prop :=
  (∀ z, Continuous (u₁ z)) ∧
  (∀ z : UnitAddCircle, ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
    DifferentiableAt ℝ (fun t : ℝ ↦ u₁ (z + (t : UnitAddCircle)) μ) 0) ∧
  ∀ z : UnitAddCircle, ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
    μ * circleDeriv (fun z' ↦ u₁ z' μ) z + (σ_t z / ε) * u₁ z μ =
      (1 / 2 : ℝ) * (σ_t z / ε - ε * σ_a z) * (∫ μ' in (-1 : ℝ)..1, u₁ z μ') + ε * f₁ z μ

/-- Literal 1D slab RTE printed in `prelim.tex:122` `\eqref{eq:1d}`, omitting the factor
$\varepsilon$ on the source term $f$. -/
def IsLiteral1DSlabRTESolution (ε : ℝ) (σ_t σ_a : UnitAddCircle → ℝ)
    (f₁ u₁ : UnitAddCircle → ℝ → ℝ) : Prop :=
  (∀ z, Continuous (u₁ z)) ∧
  (∀ z : UnitAddCircle, ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
    DifferentiableAt ℝ (fun t : ℝ ↦ u₁ (z + (t : UnitAddCircle)) μ) 0) ∧
  ∀ z : UnitAddCircle, ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
    μ * circleDeriv (fun z' ↦ u₁ z' μ) z + (σ_t z / ε) * u₁ z μ =
      (1 / 2 : ℝ) * (σ_t z / ε - ε * σ_a z) * (∫ μ' in (-1 : ℝ)..1, u₁ z μ') + f₁ z μ

private lemma hasFDerivAt_lift1D {v : UnitAddCircle → ℝ} {x : T3}
    (hv : DifferentiableAt ℝ (fun t : ℝ ↦ v (x 2 + (t : UnitAddCircle))) 0) :
    HasFDerivAt (fun h : E3 ↦ v ((x + toUnitAddTorus h) 2))
      ((circleDeriv v (x 2)) • (EuclideanSpace.proj (𝕜 := ℝ) 2 : E3 →L[ℝ] ℝ)) 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ v (x 2 + (t : UnitAddCircle))) (circleDeriv v (x 2)) 0 :=
    hv.hasDerivAt
  have hp : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2 : E3 → ℝ)
      (EuclideanSpace.proj (𝕜 := ℝ) 2) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt
  have hcomp := hd.comp_hasFDerivAt (0 : E3) hp
  convert hcomp using 1
  ext h
  simp [MeasureTheory.toUnitAddTorus_apply]

private lemma coordTwo_mem_Icc (ω : S2) : (ω : E3) 2 ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 : ‖(ω : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hnorm : |(ω : E3) 2| ≤ 1 := by
    calc |(ω : E3) 2| = ‖(ω : E3) 2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(ω : E3)‖ := PiLp.norm_apply_le _ _
      _ = 1 := h1
  exact abs_le.mp hnorm

private lemma exists_coordTwo_eq {μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ ω : S2, (ω : E3) 2 = μ := by
  refine ⟨SphericalHarmonic.colatSpherePoint (Real.arccos μ) 0, ?_⟩
  rw [SphericalHarmonic.coe_colatSpherePoint, SphericalHarmonic.polarPoint3D_two,
    Real.cos_arccos hμ.1 hμ.2, one_mul]

/-- Exact equivalence between the 3D steady-state RTE `IsSteadyRTESolution` on lifted 1D slab
data and `IsRepaired1DSlabRTESolution`. -/
theorem isSteadyRTESolution_lift1DToT3_iff {ε : ℝ} (σ_t σ_a : UnitAddCircle → ℝ)
    (f₁ u₁ : UnitAddCircle → ℝ → ℝ) (hcont : ∀ z, Continuous (u₁ z)) :
    IsSteadyRTESolution ε (lift1DSpatial σ_t) (lift1DSpatial σ_a)
        (lift1DToT3 f₁) (lift1DToT3 u₁) ↔
      IsRepaired1DSlabRTESolution ε σ_t σ_a f₁ u₁ := by
  rw [isSteadyRTESolution_iff]
  constructor
  · intro ⟨hdiff, _, hpde⟩
    have hdiff1 : ∀ z : UnitAddCircle, ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
        DifferentiableAt ℝ (fun t : ℝ ↦ u₁ (z + (t : UnitAddCircle)) μ) 0 := by
      intro z μ hμ
      obtain ⟨ω, rfl⟩ := exists_coordTwo_eq hμ
      let x : T3 := fun _ ↦ z
      have hline :
          DifferentiableAt ℝ (fun t : ℝ ↦ t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 :=
        differentiableAt_id.smul_const _
      have hfun : (fun t : ℝ ↦ u₁ (z + (t : UnitAddCircle)) ((ω : E3) 2)) =
          (fun h : E3 ↦ lift1DToT3 u₁ (x + toUnitAddTorus h) ω) ∘
            (fun t : ℝ ↦ t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
        ext t
        simp [lift1DToT3, toUnitAddTorus_apply, EuclideanSpace.single, x]
      rw [hfun]
      have hd := hdiff x ω
      rw [← zero_smul ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))] at hd
      convert hd.comp (f := fun t : ℝ ↦ t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 hline
    refine ⟨hcont, hdiff1, fun z μ hμ ↦ ?_⟩
    obtain ⟨ω, rfl⟩ := exists_coordTwo_eq hμ
    let x : T3 := fun _ ↦ z
    have hdx := hpde x ω
    have hfderiv := (hasFDerivAt_lift1D (v := fun z' ↦ u₁ z' ((ω : E3) 2))
      (hdiff1 (x 2) ((ω : E3) 2) (coordTwo_mem_Icc ω))).fderiv
    have hfn : lift1DToT3 u₁ x = fun ω' : S2 ↦ u₁ z ((ω' : E3) 2) := funext fun _ ↦ rfl
    have havg : angularAvg (lift1DToT3 u₁ x) = (1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, u₁ z μ' := by
      rw [hfn]; exact angularAvg_comp_coordTwo (hcont z)
    have hderiv_eq : torusFDeriv (fun y ↦ lift1DToT3 u₁ y ω) x (ω : E3) =
        (ω : E3) 2 * circleDeriv (fun z' ↦ u₁ z' ((ω : E3) 2)) z := by
      rw [MeasureTheory.torusFDeriv_def]
      have hfun : (fun h : E3 ↦ lift1DToT3 u₁ (x + toUnitAddTorus h) ω) =
          fun h : E3 ↦ u₁ ((x + toUnitAddTorus h) 2) ((ω : E3) 2) := rfl
      rw [hfun, hfderiv]
      simp [circleDeriv_def, mul_comm, x]
    rw [hderiv_eq, havg] at hdx
    simp only [lift1DSpatial, lift1DToT3, x] at hdx
    linarith
  · intro ⟨_, hdiff1, hpde1⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x ω
      exact (hasFDerivAt_lift1D (v := fun z' ↦ u₁ z' ((ω : E3) 2))
        (hdiff1 (x 2) ((ω : E3) 2) (coordTwo_mem_Icc ω))).differentiableAt
    · intro x
      exact integrable_of_continuous_sphereMeas
        ((hcont (x 2)).comp
          ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_subtype_val))
    · intro x ω
      have hfderiv := (hasFDerivAt_lift1D (v := fun z' ↦ u₁ z' ((ω : E3) 2))
        (hdiff1 (x 2) ((ω : E3) 2) (coordTwo_mem_Icc ω))).fderiv
      have hderiv_eq : torusFDeriv (fun y ↦ lift1DToT3 u₁ y ω) x (ω : E3) =
          (ω : E3) 2 * circleDeriv (fun z' ↦ u₁ z' ((ω : E3) 2)) (x 2) := by
        rw [MeasureTheory.torusFDeriv_def]
        have hfun : (fun h : E3 ↦ lift1DToT3 u₁ (x + toUnitAddTorus h) ω) =
            fun h : E3 ↦ u₁ ((x + toUnitAddTorus h) 2) ((ω : E3) 2) := rfl
        rw [hfun, hfderiv]
        simp [circleDeriv_def, mul_comm]
      have hfn : lift1DToT3 u₁ x = fun ω' : S2 ↦ u₁ (x 2) ((ω' : E3) 2) := funext fun _ ↦ rfl
      have havg : angularAvg (lift1DToT3 u₁ x) =
          (1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, u₁ (x 2) μ' := by
        rw [hfn]; exact angularAvg_comp_coordTwo (hcont (x 2))
      rw [hderiv_eq, havg]
      have hp := hpde1 (x 2) ((ω : E3) 2) (coordTwo_mem_Icc ω)
      simp only [lift1DSpatial, lift1DToT3]
      linarith

/-- Counterexample refuting the literal `\eqref{eq:1d}` source equation (`prelim.tex:122`, missing
$\varepsilon$ on $f$): the spatially constant solution `u₁ = 1` solves both the 3D RTE and
`IsRepaired1DSlabRTESolution` under constant unit parameters with `ε = 1/2`, yet fails
`IsLiteral1DSlabRTESolution`. -/
theorem literal1DSlabRTE_discrepancy :
    let ε : ℝ := 1 / 2
    let σ_t : UnitAddCircle → ℝ := fun _ ↦ 1
    let σ_a : UnitAddCircle → ℝ := fun _ ↦ 1
    let f₁ : UnitAddCircle → ℝ → ℝ := fun _ _ ↦ 1
    let u₁ : UnitAddCircle → ℝ → ℝ := fun _ _ ↦ 1
    RTEStandingAssumptions ε (lift1DSpatial σ_t) (lift1DSpatial σ_a) (lift1DToT3 f₁) ∧
    IsSteadyRTESolution ε (lift1DSpatial σ_t) (lift1DSpatial σ_a)
      (lift1DToT3 f₁) (lift1DToT3 u₁) ∧
    IsRepaired1DSlabRTESolution ε σ_t σ_a f₁ u₁ ∧
    ¬ IsLiteral1DSlabRTESolution ε σ_t σ_a f₁ u₁ := by
  intro ε σ_t σ_a f₁ u₁
  have hassump :
      RTEStandingAssumptions ε (lift1DSpatial σ_t) (lift1DSpatial σ_a) (lift1DToT3 f₁) :=
    { eps_pos := by norm_num [ε]
      eps_lt_one := by norm_num [ε]
      sigmaT_memLp_top := memLp_const _
      sigmaA_memLp_top := memLp_const _
      sigmaS_pos_bound := ⟨1 / 2, by norm_num, Filter.Eventually.of_forall fun _ ↦ by
        simp [sigmaScattEps_apply, lift1DSpatial, ε, σ_t, σ_a]; norm_num⟩
      sigmaA_pos_bound := ⟨1, by norm_num, Filter.Eventually.of_forall fun _ ↦ by
        simp [lift1DSpatial, σ_a]⟩
      source_memLp_two := by
        have := isFiniteMeasure_sphereMeas
        exact memLp_const _ }
  have hrep : IsRepaired1DSlabRTESolution ε σ_t σ_a f₁ u₁ := by
    refine ⟨fun _ ↦ continuous_const, fun _ _ _ ↦ differentiableAt_const _, fun z μ _ ↦ ?_⟩
    simp [circleDeriv_def, u₁, f₁, σ_t, σ_a, ε]
    norm_num
  have h3d : IsSteadyRTESolution ε (lift1DSpatial σ_t) (lift1DSpatial σ_a)
      (lift1DToT3 f₁) (lift1DToT3 u₁) :=
    (isSteadyRTESolution_lift1DToT3_iff σ_t σ_a f₁ u₁ (fun _ ↦ continuous_const)).mpr hrep
  have hnotlit : ¬ IsLiteral1DSlabRTESolution ε σ_t σ_a f₁ u₁ := by
    intro ⟨_, _, hpde⟩
    have h0 := hpde 0 0 ⟨by norm_num, by norm_num⟩
    simp [circleDeriv_def, u₁, f₁, σ_t, σ_a, ε] at h0
    norm_num at h0
  exact ⟨hassump, h3d, hrep, hnotlit⟩

/-! ### Section 2: 2D Plane-Parallel Model `\eqref{eq:2d}` -/

/-- Projection `(x₀, x₁, x₂) ↦ (x₀, x₂)` from $\mathbb{T}^3$ onto the 2D plane-parallel torus
$\mathbb{T}^2$. -/
def proj2D (x : T3) : T2 := ![x 0, x 2]

lemma proj2D_def (x : T3) : proj2D x = ![x 0, x 2] := by rfl

/-- Lifting a 2D spatial field $\sigma(x, z)$ to $\mathbb{T}^3$ via `(x₀, x₂) = proj2D x`. -/
def lift2DSpatial (σ : T2 → ℝ) (x : T3) : ℝ := σ (proj2D x)

/-- Lifting a 2D plane-parallel angular function $u_2(x, z, \boldsymbol{\omega})$ to
$\mathbb{T}^3 \times \mathbb{S}^2$ via `proj2D`. -/
def lift2DToT3 (u₂ : T2 → S2 → ℝ) (x : T3) (ω : S2) : ℝ := u₂ (proj2D x) ω

lemma lift2DSpatial_def (σ : T2 → ℝ) (x : T3) : lift2DSpatial σ x = σ (proj2D x) := by rfl

lemma lift2DToT3_def (u₂ : T2 → S2 → ℝ) (x : T3) (ω : S2) :
    lift2DToT3 u₂ x ω = u₂ (proj2D x) ω := by rfl

/-- Partial derivative $\partial_x v$ in the first coordinate of $\mathbb{T}^2$. -/
def torus2DerivX (v : T2 → ℝ) (xz : T2) : ℝ :=
  torusFDeriv v xz (EuclideanSpace.single 0 1)

/-- Partial derivative $\partial_z v$ in the second coordinate of $\mathbb{T}^2$. -/
def torus2DerivZ (v : T2 → ℝ) (xz : T2) : ℝ :=
  torusFDeriv v xz (EuclideanSpace.single 1 1)

/-- 2D plane-parallel RTE `\eqref{eq:2d}` (`prelim.tex:137-143`) parameterized by polar angle
$\theta \in [0, \pi]$ ($\mu = \cos\theta$) and azimuthal angle $\varphi \in \mathbb{R}$. -/
def Is2DPlaneParallelRTESolution (ε : ℝ) (σ_t σ_a : T2 → ℝ)
    (f₂ u₂ : T2 → S2 → ℝ) : Prop :=
  (∀ xz ω, DifferentiableAt ℝ (fun h : E2 ↦ u₂ (xz + toUnitAddTorus h) ω) 0) ∧
  (∀ xz, Integrable (u₂ xz) sphereMeas) ∧
  ∀ (xz : T2) (θ : ℝ), θ ∈ Set.Icc 0 Real.pi → ∀ φ : ℝ,
    let μ := Real.cos θ
    let ω := SphericalHarmonic.colatSpherePoint θ φ
    Real.sqrt (1 - μ ^ 2) * Real.cos φ * torus2DerivX (fun p ↦ u₂ p ω) xz +
        μ * torus2DerivZ (fun p ↦ u₂ p ω) xz + (σ_t xz / ε) * u₂ xz ω =
      (σ_t xz / ε - ε * σ_a xz) * angularAvg (u₂ xz) + ε * f₂ xz ω

private def proj2DEucl : E3 →L[ℝ] E2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) 2).smulRight (EuclideanSpace.single 1 1)

private lemma proj2DEucl_apply (h : E3) (i : Fin 2) :
    proj2DEucl h i = if i = 0 then h 0 else h 2 := by
  fin_cases i <;> simp [proj2DEucl]

private lemma proj2D_add_toUnitAddTorus (x : T3) (h : E3) :
    proj2D (x + toUnitAddTorus h) = proj2D x + toUnitAddTorus (proj2DEucl h) := by
  ext i
  fin_cases i <;> simp [proj2D_def, proj2DEucl_apply, MeasureTheory.toUnitAddTorus_apply]

private lemma torusFDeriv_lift2D {v : T2 → ℝ} {x : T3}
    (hv : DifferentiableAt ℝ (fun h : E2 ↦ v (proj2D x + toUnitAddTorus h)) 0) :
    HasFDerivAt (fun h : E3 ↦ v (proj2D (x + toUnitAddTorus h)))
      ((torusFDeriv v (proj2D x)).comp proj2DEucl) 0 := by
  have hfun : (fun h : E3 ↦ v (proj2D (x + toUnitAddTorus h))) =
      (fun k : E2 ↦ v (proj2D x + toUnitAddTorus k)) ∘ proj2DEucl := by
    ext h; rw [Function.comp_apply, proj2D_add_toUnitAddTorus]
  rw [hfun]
  have hf := hv.hasFDerivAt
  rw [← MeasureTheory.torusFDeriv_def, ← proj2DEucl.map_zero] at hf
  convert hf.comp (f := ⇑proj2DEucl) (0 : E3) (proj2DEucl.hasFDerivAt (x := (0 : E3))) using 1

/-- Exact equivalence between the 3D steady-state RTE `IsSteadyRTESolution` on $x_1$-independent
data and `Is2DPlaneParallelRTESolution` (`\eqref{eq:2d}`). -/
theorem isSteadyRTESolution_lift2DToT3_iff {ε : ℝ} (σ_t σ_a : T2 → ℝ)
    (f₂ u₂ : T2 → S2 → ℝ) :
    IsSteadyRTESolution ε (lift2DSpatial σ_t) (lift2DSpatial σ_a)
        (lift2DToT3 f₂) (lift2DToT3 u₂) ↔
      Is2DPlaneParallelRTESolution ε σ_t σ_a f₂ u₂ := by
  let embed : E2 →L[ℝ] E3 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.single 0 1) +
      (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.single 2 1)
  have hproj_embed (k : E2) : proj2DEucl (embed k) = k := by
    ext i; fin_cases i <;> simp [proj2DEucl_apply, embed]
  have hlift_embed (xz : T2) (k : E2) :
      proj2D ((![xz 0, 0, xz 1] : T3) + toUnitAddTorus (embed k)) = xz + toUnitAddTorus k := by
    rw [proj2D_add_toUnitAddTorus, hproj_embed]
    congr 1; ext i; fin_cases i <;> simp [proj2D_def]
  have hlift_eq (xz : T2) (g : T2 → S2 → ℝ) : lift2DToT3 g (![xz 0, 0, xz 1] : T3) = g xz := by
    ext ω; simp only [lift2DToT3, proj2D_def]
    congr 1; ext i; fin_cases i <;> rfl
  have hcoord_theta (θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi) (φ : ℝ) :
      Real.sqrt (1 - Real.cos θ ^ 2) * Real.cos φ =
        (SphericalHarmonic.colatSpherePoint θ φ : E3) 0 ∧
      Real.cos θ = (SphericalHarmonic.colatSpherePoint θ φ : E3) 2 := by
    rw [SphericalHarmonic.coe_colatSpherePoint, SphericalHarmonic.polarPoint3D_zero,
      SphericalHarmonic.polarPoint3D_two]
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
      rw [← Real.sin_sq, Real.sqrt_sq hsin]
    exact ⟨by rw [hsq]; ring, (one_mul _).symm⟩
  have hderiv_apply (xz : T2) (v : T2 → ℝ) (ω : S2) :
      (torusFDeriv v xz) (proj2DEucl (ω : E3)) =
        (ω : E3) 0 * torus2DerivX v xz + (ω : E3) 2 * torus2DerivZ v xz := by
    have hvec : proj2DEucl (ω : E3) =
        (ω : E3) 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (ω : E3) 2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [proj2DEucl_apply]
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rfl
  rw [isSteadyRTESolution_iff]
  constructor
  · intro ⟨hdiff, hint, hpde⟩
    have hdiff2 : ∀ xz ω, DifferentiableAt ℝ (fun h : E2 ↦ u₂ (xz + toUnitAddTorus h) ω) 0 := by
      intro xz ω
      have heq_f : (fun h : E2 ↦ u₂ (xz + toUnitAddTorus h) ω) =
          (fun h : E3 ↦ lift2DToT3 u₂ (![xz 0, 0, xz 1] + toUnitAddTorus h) ω) ∘
            (embed : E2 → E3) := by
        ext k; simp only [Function.comp_apply, lift2DToT3_def, hlift_embed]
      rw [heq_f]
      have hd0 := hdiff (![xz 0, 0, xz 1] : T3) ω
      rw [← embed.map_zero] at hd0
      convert hd0.comp (f := (embed : E2 → E3)) (0 : E2) (embed.differentiableAt (x := (0 : E2)))
    refine ⟨hdiff2, fun xz ↦ by simpa [hlift_eq] using hint (![xz 0, 0, xz 1] : T3),
      fun xz θ hθ φ ↦ ?_⟩
    set ω := SphericalHarmonic.colatSpherePoint θ φ
    let x : T3 := ![xz 0, 0, xz 1]
    have hxz : proj2D x = xz := by ext i; fin_cases i <;> simp [proj2D_def, x]
    have hx := hpde x ω
    have hf := (torusFDeriv_lift2D (x := x) (v := fun p ↦ u₂ p ω)
      (by simpa [hxz] using hdiff2 xz ω)).fderiv
    have hder : torusFDeriv (fun y ↦ lift2DToT3 u₂ y ω) x (ω : E3) =
        (ω : E3) 0 * torus2DerivX (fun p ↦ u₂ p ω) xz +
          (ω : E3) 2 * torus2DerivZ (fun p ↦ u₂ p ω) xz := by
      rw [MeasureTheory.torusFDeriv_def]
      have hfun : (fun h : E3 ↦ lift2DToT3 u₂ (x + toUnitAddTorus h) ω) =
          fun h : E3 ↦ u₂ (proj2D (x + toUnitAddTorus h)) ω := rfl
      rw [hfun, hf]
      simp only [ContinuousLinearMap.comp_apply, hxz]
      exact hderiv_apply xz _ ω
    obtain ⟨hc0, hc2⟩ := hcoord_theta θ hθ φ
    rw [hder, ← hc0, ← hc2, hlift_eq] at hx
    simpa [lift2DSpatial, lift2DToT3, hxz] using hx
  · intro ⟨hdiff2, hint2, hpde2⟩
    refine ⟨?_, fun x ↦ hint2 (proj2D x), fun x ω ↦ ?_⟩
    · intro x ω
      exact (torusFDeriv_lift2D (x := x) (v := fun p ↦ u₂ p ω)
        (hdiff2 (proj2D x) ω)).differentiableAt
    · obtain ⟨θ, hθ, φ, _, rfl⟩ := SphericalHarmonic.exists_colatSpherePoint_eq ω
      set ω' := SphericalHarmonic.colatSpherePoint θ φ
      have hf := (torusFDeriv_lift2D (x := x) (v := fun p ↦ u₂ p ω') (hdiff2 (proj2D x) ω')).fderiv
      have hder : torusFDeriv (fun y ↦ lift2DToT3 u₂ y ω') x (ω' : E3) =
          (ω' : E3) 0 * torus2DerivX (fun p ↦ u₂ p ω') (proj2D x) +
            (ω' : E3) 2 * torus2DerivZ (fun p ↦ u₂ p ω') (proj2D x) := by
        rw [MeasureTheory.torusFDeriv_def]
        have hfun : (fun h : E3 ↦ lift2DToT3 u₂ (x + toUnitAddTorus h) ω') =
            fun h : E3 ↦ u₂ (proj2D (x + toUnitAddTorus h)) ω' := rfl
        rw [hfun, hf]
        exact hderiv_apply (proj2D x) _ ω'
      obtain ⟨hc0, hc2⟩ := hcoord_theta θ hθ φ
      rw [hder, ← hc0, ← hc2]
      exact hpde2 (proj2D x) θ hθ φ

/-! ### Section 3: Periodic Divergence Theorem and Diffusion Sign Erratum -/

/-- Periodic divergence / gradient integral theorem on $\mathbb{T}^3$: the integral of any
directional derivative of a periodic $C^1$ function vanishes. -/
theorem integral_torusFDeriv_eq_zero {F : T3 → ℝ} (hFc : Continuous F)
    (hFd : ∀ x, Differentiable ℝ (fun h : E3 ↦ F (x + toUnitAddTorus h)))
    (v : E3) (hFdc : Continuous (fun x ↦ torusFDeriv F x v)) :
    ∫ x : T3, torusFDeriv F x v = 0 := by
  let g : ℝ → ℝ := fun t ↦ ∫ x : T3, F (x + toUnitAddTorus (t • v))
  have hg_const : ∀ t : ℝ, g t = ∫ x : T3, F x := fun t ↦
    integral_add_right_eq_self F (toUnitAddTorus (t • v))
  have hg_deriv0 : HasDerivAt g 0 0 := by
    have h1 : g = fun _ ↦ ∫ x : T3, F x := funext hg_const
    rw [h1]
    exact hasDerivAt_const 0 _
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ : Set T3)).exists_bound_of_continuousOn
    hFdc.continuousOn
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun x : T3 ↦ F (x + toUnitAddTorus (t • v))) volume :=
    Filter.Eventually.of_forall fun t ↦
      (hFc.comp (Continuous.add continuous_id continuous_const)).aestronglyMeasurable
  have hF_int : Integrable (fun x : T3 ↦ F (x + toUnitAddTorus ((0 : ℝ) • v))) volume :=
    (hFc.comp (Continuous.add continuous_id continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable (fun x : T3 ↦ torusFDeriv F x v) volume :=
    hFdc.aestronglyMeasurable
  have hdiff : ∀ x : T3, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ F (x + toUnitAddTorus (s • v)))
        (torusFDeriv F (x + toUnitAddTorus (t • v)) v) t := by
    intro x t
    set y : T3 := x + toUnitAddTorus (t • v)
    have hfun : (fun s : ℝ ↦ F (x + toUnitAddTorus (s • v))) =
        (fun h : E3 ↦ F (y + toUnitAddTorus h)) ∘ (fun s : ℝ ↦ (s - t) • v) := by
      ext s
      simp only [Function.comp_apply, y, add_assoc, ← toUnitAddTorus_add, ← add_smul,
        add_sub_cancel]
    rw [hfun]
    have hf := (hFd y 0).hasFDerivAt
    rw [← MeasureTheory.torusFDeriv_def] at hf
    have hlin : HasDerivAt (fun s : ℝ ↦ (s - t) • v) v t := by
      simpa using ((hasDerivAt_id t).sub_const t).smul_const v
    rw [show (0 : E3) = (t - t) • v by simp] at hf
    exact hf.comp_hasDerivAt t hlin
  have hbound : ∀ᵐ x : T3 ∂volume, ∀ t ∈ (Set.univ : Set ℝ),
      ‖torusFDeriv F (x + toUnitAddTorus (t • v)) v‖ ≤ M :=
    Filter.Eventually.of_forall fun x t _ ↦ hM _ (Set.mem_univ _)
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t x ↦
      F (x + toUnitAddTorus (t • v)))
    (F' := fun t x ↦ torusFDeriv F (x + toUnitAddTorus (t • v)) v)
    (x₀ := (0 : ℝ)) (s := Set.univ) Filter.univ_mem hF_meas hF_int
    (by simpa using hF'_meas) hbound (integrable_const M)
    (Filter.Eventually.of_forall fun x t _ ↦ hdiff x t)
  have hd_eq : HasDerivAt g (∫ x : T3, torusFDeriv F x v) 0 := by
    simpa [g] using hdom.2
  exact (hd_eq.unique hg_deriv0)

/-- Integration by parts on $\mathbb{T}^3$ for periodic $C^1$ scalar functions. -/
theorem integral_torusFDeriv_mul_eq {A B : T3 → ℝ} (hAc : Continuous A) (hBc : Continuous B)
    (hAd : ∀ x, Differentiable ℝ (fun h : E3 ↦ A (x + toUnitAddTorus h)))
    (hBd : ∀ x, Differentiable ℝ (fun h : E3 ↦ B (x + toUnitAddTorus h)))
    (v : E3) (hAdc : Continuous (fun x ↦ torusFDeriv A x v))
    (hBdc : Continuous (fun x ↦ torusFDeriv B x v)) :
    ∫ x : T3, torusFDeriv A x v * B x = -∫ x : T3, A x * torusFDeriv B x v := by
  have hprod_d (x : T3) : Differentiable ℝ (fun h : E3 ↦ (A * B) (x + toUnitAddTorus h)) :=
    (hAd x).mul (hBd x)
  have hprod_rule (x : T3) :
      torusFDeriv (A * B) x v =
        torusFDeriv A x v * B x + A x * torusFDeriv B x v := by
    have hfm := ((hAd x 0).hasFDerivAt.mul (hBd x 0).hasFDerivAt).fderiv
    rw [MeasureTheory.torusFDeriv_def, MeasureTheory.torusFDeriv_def,
      MeasureTheory.torusFDeriv_def]
    change fderiv ℝ ((fun h : E3 ↦ A (x + toUnitAddTorus h)) *
      (fun h : E3 ↦ B (x + toUnitAddTorus h))) 0 v = _
    rw [hfm]
    simp; ring
  have hprod_cont : Continuous (fun x ↦ torusFDeriv (A * B) x v) := by
    simp_rw [hprod_rule]
    exact (hAdc.mul hBc).add (hAc.mul hBdc)
  have h0 := integral_torusFDeriv_eq_zero (hAc.mul hBc) hprod_d v hprod_cont
  simp_rw [hprod_rule] at h0
  have hint1 : Integrable (fun x : T3 ↦ torusFDeriv A x v * B x) volume :=
    (hAdc.mul hBc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x : T3 ↦ A x * torusFDeriv B x v) volume :=
    (hAc.mul hBdc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add hint1 hint2] at h0
  linarith

/-- Repaired steady diffusion operator
$-\nabla\cdot\left(\frac{1}{3\sigma_{\mathrm{t}}}\nabla u\right) + \sigma_{\mathrm{a}} u$. -/
def repairedDiffusionOp (σ_t σ_a : T3 → ℝ) (u : T3 → ℝ) (x : T3) : ℝ :=
  -(∑ i : Fin 3, torusFDeriv (fun y ↦ (1 / (3 * σ_t y)) *
    torusFDeriv u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) +
    σ_a x * u x

lemma repairedDiffusionOp_def (σ_t σ_a : T3 → ℝ) (u : T3 → ℝ) (x : T3) :
    repairedDiffusionOp σ_t σ_a u x =
      -(∑ i : Fin 3, torusFDeriv (fun y ↦ (1 / (3 * σ_t y)) *
        torusFDeriv u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) +
        σ_a x * u x := by rfl

/-- Literal steady diffusion operator printed in `\eqref{eq:diffusion}` (`prelim.tex:88`),
omitting the leading minus sign on the divergence term. -/
def literalDiffusionOp (σ_t σ_a : T3 → ℝ) (u : T3 → ℝ) (x : T3) : ℝ :=
  (∑ i : Fin 3, torusFDeriv (fun y ↦ (1 / (3 * σ_t y)) *
    torusFDeriv u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) +
    σ_a x * u x

lemma literalDiffusionOp_def (σ_t σ_a : T3 → ℝ) (u : T3 → ℝ) (x : T3) :
    literalDiffusionOp σ_t σ_a u x =
      (∑ i : Fin 3, torusFDeriv (fun y ↦ (1 / (3 * σ_t y)) *
        torusFDeriv u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) +
        σ_a x * u x := by rfl

/-- Symmetric coercive variational identity for `repairedDiffusionOp` on $\mathbb{T}^3$. -/
theorem integral_repairedDiffusionOp_mul {σ_t σ_a u v : T3 → ℝ}
    (hσc : Continuous σ_t)
    (hσne : ∀ x, σ_t x ≠ 0) (hσa : Continuous σ_a)
    (huc : Continuous u)
    (hvc : Continuous v) (hvd : ∀ x, Differentiable ℝ (fun h : E3 ↦ v (x + toUnitAddTorus h)))
    (hu_grad_c : ∀ i : Fin 3, Continuous (fun x ↦ torusFDeriv u x (EuclideanSpace.single i 1)))
    (hv_grad_c : ∀ i : Fin 3, Continuous (fun x ↦ torusFDeriv v x (EuclideanSpace.single i 1)))
    (hflux_d : ∀ i : Fin 3, ∀ x, Differentiable ℝ (fun h : E3 ↦
      (1 / (3 * σ_t (x + toUnitAddTorus h))) *
        torusFDeriv u (x + toUnitAddTorus h) (EuclideanSpace.single i 1)))
    (hflux_dc : ∀ i : Fin 3, Continuous (fun x ↦
      torusFDeriv (fun y ↦ (1 / (3 * σ_t y)) * torusFDeriv u y (EuclideanSpace.single i 1))
        x (EuclideanSpace.single i 1))) :
    ∫ x : T3, repairedDiffusionOp σ_t σ_a u x * v x =
      ∫ x : T3, (1 / (3 * σ_t x)) *
          (∑ i : Fin 3, torusFDeriv u x (EuclideanSpace.single i 1) *
            torusFDeriv v x (EuclideanSpace.single i 1)) +
          σ_a x * u x * v x := by
  let flux (i : Fin 3) (y : T3) : ℝ :=
    (1 / (3 * σ_t y)) * torusFDeriv u y (EuclideanSpace.single i 1)
  have hflux_c (i : Fin 3) : Continuous (flux i) :=
    (continuous_const.div (continuous_const.mul hσc) fun x ↦ mul_ne_zero (by norm_num) (hσne x)).mul
      (hu_grad_c i)
  have hibp (i : Fin 3) :
      ∫ x : T3, -(torusFDeriv (flux i) x (EuclideanSpace.single i 1) * v x) =
        ∫ x : T3, (1 / (3 * σ_t x)) *
          (torusFDeriv u x (EuclideanSpace.single i 1) *
            torusFDeriv v x (EuclideanSpace.single i 1)) := by
    rw [integral_neg, integral_torusFDeriv_mul_eq (hflux_c i) hvc (hflux_d i) hvd _ (hflux_dc i)
      (hv_grad_c i), neg_neg]
    congr 1; ext x; simp [flux]; ring
  have hL : (fun x : T3 ↦ repairedDiffusionOp σ_t σ_a u x * v x) =
      (fun x : T3 ↦ (∑ i : Fin 3, -(torusFDeriv (flux i) x (EuclideanSpace.single i 1) * v x)) +
        σ_a x * u x * v x) := by
    ext x
    rw [repairedDiffusionOp, add_mul, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  have hR : (fun x : T3 ↦ (1 / (3 * σ_t x)) *
      (∑ i : Fin 3, torusFDeriv u x (EuclideanSpace.single i 1) *
        torusFDeriv v x (EuclideanSpace.single i 1)) + σ_a x * u x * v x) =
      (fun x : T3 ↦ (∑ i : Fin 3, (1 / (3 * σ_t x)) *
        (torusFDeriv u x (EuclideanSpace.single i 1) *
          torusFDeriv v x (EuclideanSpace.single i 1))) + σ_a x * u x * v x) := by
    ext x; rw [Finset.mul_sum]
  have hint_t (i : Fin 3) :
      Integrable (fun x : T3 ↦ -(torusFDeriv (flux i) x (EuclideanSpace.single i 1) * v x))
        volume :=
    ((hflux_dc i).mul hvc).neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_r (i : Fin 3) :
      Integrable (fun x : T3 ↦ (1 / (3 * σ_t x)) *
        (torusFDeriv u x (EuclideanSpace.single i 1) *
          torusFDeriv v x (EuclideanSpace.single i 1))) volume :=
    (((continuous_const.div (continuous_const.mul hσc) fun x ↦
      mul_ne_zero (by norm_num) (hσne x))).mul
      ((hu_grad_c i).mul (hv_grad_c i))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_a : Integrable (fun x : T3 ↦ σ_a x * u x * v x) volume :=
    ((hσa.mul huc).mul hvc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hL, hR, integral_add (MeasureTheory.integrable_finsetSum _ fun i _ ↦ hint_t i) hint_a,
    integral_add (MeasureTheory.integrable_finsetSum _ fun i _ ↦ hint_r i) hint_a,
    MeasureTheory.integral_finsetSum _ fun i _ ↦ hint_t i,
    MeasureTheory.integral_finsetSum _ fun i _ ↦ hint_r i]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hibp i

/-- Uniqueness for the homogeneous repaired diffusion equation on $\mathbb{T}^3$ when
$\sigma_{\mathrm{t}} > 0$ and $\sigma_{\mathrm{a}} > 0$. -/
theorem repairedDiffusionOp_eq_zero_imp_eq_zero {σ_t σ_a u : T3 → ℝ}
    (hσc : Continuous σ_t)
    (hσpos : ∀ x, 0 < σ_t x) (hσa : Continuous σ_a) (hσapos : ∀ x, 0 < σ_a x)
    (huc : Continuous u) (hud : ∀ x, Differentiable ℝ (fun h : E3 ↦ u (x + toUnitAddTorus h)))
    (hu_grad_c : ∀ i : Fin 3, Continuous (fun x ↦ torusFDeriv u x (EuclideanSpace.single i 1)))
    (hflux_d : ∀ i : Fin 3, ∀ x, Differentiable ℝ (fun h : E3 ↦
      (1 / (3 * σ_t (x + toUnitAddTorus h))) *
        torusFDeriv u (x + toUnitAddTorus h) (EuclideanSpace.single i 1)))
    (hflux_dc : ∀ i : Fin 3, Continuous (fun x ↦
      torusFDeriv (fun y ↦ (1 / (3 * σ_t y)) * torusFDeriv u y (EuclideanSpace.single i 1))
        x (EuclideanSpace.single i 1)))
    (hzero : ∀ x, repairedDiffusionOp σ_t σ_a u x = 0) : u = 0 := by
  have hint := integral_repairedDiffusionOp_mul hσc (fun x ↦ (hσpos x).ne') hσa
    huc huc hud hu_grad_c hu_grad_c hflux_d hflux_dc
  simp_rw [hzero, zero_mul, integral_zero] at hint
  have hnonneg : ∀ x : T3, 0 ≤ (1 / (3 * σ_t x)) *
      (∑ i : Fin 3, torusFDeriv u x (EuclideanSpace.single i 1) *
        torusFDeriv u x (EuclideanSpace.single i 1)) + σ_a x * u x * u x := by
    intro x
    have h1 : 0 ≤ 1 / (3 * σ_t x) := div_nonneg zero_le_one (mul_pos (by norm_num) (hσpos x)).le
    have h2 : 0 ≤ ∑ i : Fin 3, torusFDeriv u x (EuclideanSpace.single i 1) *
        torusFDeriv u x (EuclideanSpace.single i 1) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have h3 : 0 ≤ σ_a x * u x * u x := by
      simpa [mul_assoc] using mul_nonneg (hσapos x).le (mul_self_nonneg (u x))
    exact add_nonneg (mul_nonneg h1 h2) h3
  have hcont : Continuous (fun x : T3 ↦ (1 / (3 * σ_t x)) *
      (∑ i : Fin 3, torusFDeriv u x (EuclideanSpace.single i 1) *
        torusFDeriv u x (EuclideanSpace.single i 1)) + σ_a x * u x * u x) :=
    ((continuous_const.div (continuous_const.mul hσc)
      fun x ↦ mul_ne_zero (by norm_num) (hσpos x).ne').mul
      (continuous_finsetSum _ fun i _ ↦ (hu_grad_c i).mul (hu_grad_c i))).add
      ((hσa.mul huc).mul huc)
  have hint_pos : Integrable (fun x : T3 ↦ (1 / (3 * σ_t x)) *
      (∑ i : Fin 3, torusFDeriv u x (EuclideanSpace.single i 1) *
        torusFDeriv u x (EuclideanSpace.single i 1)) + σ_a x * u x * u x) volume :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae : ∀ᵐ x : T3 ∂volume,
      (1 / (3 * σ_t x)) * (∑ i : Fin 3, torusFDeriv u x (EuclideanSpace.single i 1) *
        torusFDeriv u x (EuclideanSpace.single i 1)) + σ_a x * u x * u x = 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg hint_pos).mp hint.symm
  have hdense : ∀ x : T3, σ_a x * u x ^ 2 = 0 := by
    have hsub : ∀ᵐ x : T3 ∂volume, σ_a x * u x ^ 2 = 0 := by
      filter_upwards [hae] with x hx
      have h1 : 0 ≤ (1 / (3 * σ_t x)) * (∑ i : Fin 3, torusFDeriv u x (EuclideanSpace.single i 1) *
          torusFDeriv u x (EuclideanSpace.single i 1)) :=
        mul_nonneg (div_nonneg zero_le_one (mul_pos (by norm_num) (hσpos x)).le)
          (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      have h2 : 0 ≤ σ_a x * u x ^ 2 := mul_nonneg (hσapos x).le (sq_nonneg _)
      linarith [show σ_a x * u x * u x = σ_a x * u x ^ 2 by ring]
    exact fun x ↦ congrFun ((Continuous.ae_eq_iff_eq volume (hσa.mul (huc.pow 2))
      continuous_const).mp hsub) x
  ext x
  have hx := hdense x
  rcases mul_eq_zero.mp hx with h0 | h0
  · exact absurd h0 (hσapos x).ne'
  · exact sq_eq_zero_iff.mp h0

private def k0Mode : Fin 3 → ℤ := fun i ↦ if i = 0 then 1 else 0

private def cosMode (x : T3) : ℝ := (UnitAddTorus.mFourier (-k0Mode) x).re

private def sinMode (x : T3) : ℝ := (UnitAddTorus.mFourier (-k0Mode) x).im

private lemma cosMode_add_toUnitAddTorus (x : T3) (h : E3) :
    cosMode (x + toUnitAddTorus h) =
      cosMode x * Real.cos (2 * Real.pi * h 0) + sinMode x * Real.sin (2 * Real.pi * h 0) ∧
    sinMode (x + toUnitAddTorus h) =
      sinMode x * Real.cos (2 * Real.pi * h 0) - cosMode x * Real.sin (2 * Real.pi * h 0) := by
  have hmF : UnitAddTorus.mFourier (-k0Mode) (x + toUnitAddTorus h) =
      UnitAddTorus.mFourier (-k0Mode) x * UnitAddTorus.mFourier (-k0Mode) (toUnitAddTorus h) := by
    simp [UnitAddTorus.mFourier, AddCircle.toCircle_add, Finset.prod_mul_distrib]
  rw [MeasureTheory.mFourier_neg_toUnitAddTorus] at hmF
  have hinner : inner ℝ (intModeToEuclid k0Mode) h = h 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      MeasureTheory.intModeToEuclid_apply, k0Mode]
  rw [hinner] at hmF
  have hexp : Complex.exp (-2 * Real.pi * Complex.I * (h 0 : ℂ)) =
      (Real.cos (2 * Real.pi * h 0) : ℂ) - (Real.sin (2 * Real.pi * h 0) : ℂ) * Complex.I := by
    rw [show (-2 : ℂ) * Real.pi * Complex.I * (h 0 : ℂ) = (-(2 * Real.pi * h 0 : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  rw [hexp] at hmF
  have hre := congrArg Complex.re hmF
  have him := congrArg Complex.im hmF
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero] at hre him
  exact ⟨by simpa [cosMode, sinMode] using hre,
    by simpa [cosMode, sinMode, sub_eq_neg_add] using him⟩

private lemma torusFDeriv_cosMode (x : T3) (i : Fin 3) :
    torusFDeriv cosMode x (EuclideanSpace.single i 1) =
      if i = 0 then 2 * Real.pi * sinMode x else 0 := by
  let L : E3 →L[ℝ] ℝ := (2 * Real.pi * sinMode x) • (EuclideanSpace.proj (𝕜 := ℝ) 0)
  have hL : HasFDerivAt (fun h : E3 ↦ cosMode (x + toUnitAddTorus h)) L 0 := by
    have hcos_at : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 0 0 := by
      have h1 := (Real.hasDerivAt_cos (2 * Real.pi * 0)).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi))
      exact h1.congr_deriv (by simp)
    have hsin_at : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t)) (2 * Real.pi) 0 := by
      have h1 := (Real.hasDerivAt_sin (2 * Real.pi * 0)).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi))
      exact h1.congr_deriv (by simp)
    have h1d : HasDerivAt (fun t : ℝ ↦ cosMode x * Real.cos (2 * Real.pi * t) +
        sinMode x * Real.sin (2 * Real.pi * t)) (2 * Real.pi * sinMode x) 0 :=
      ((hcos_at.const_mul (cosMode x)).add (hsin_at.const_mul (sinMode x))).congr_deriv (by ring)
    have hfun : (fun h : E3 ↦ cosMode (x + toUnitAddTorus h)) =
        (fun t : ℝ ↦ cosMode x * Real.cos (2 * Real.pi * t) +
          sinMode x * Real.sin (2 * Real.pi * t)) ∘ (EuclideanSpace.proj (𝕜 := ℝ) 0) := by
      ext h; exact (cosMode_add_toUnitAddTorus x h).1
    rw [hfun]
    have hc := h1d.comp_hasFDerivAt (0 : E3)
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := (0 : E3)))
    simpa [L] using hc
  rw [MeasureTheory.torusFDeriv_def, hL.fderiv]
  fin_cases i <;> simp [L]

private lemma torusFDeriv_sinMode (x : T3) (i : Fin 3) :
    torusFDeriv sinMode x (EuclideanSpace.single i 1) =
      if i = 0 then -(2 * Real.pi * cosMode x) else 0 := by
  let L : E3 →L[ℝ] ℝ := (-(2 * Real.pi * cosMode x)) • (EuclideanSpace.proj (𝕜 := ℝ) 0)
  have hL : HasFDerivAt (fun h : E3 ↦ sinMode (x + toUnitAddTorus h)) L 0 := by
    have hcos_at : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 0 0 := by
      have h1 := (Real.hasDerivAt_cos (2 * Real.pi * 0)).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi))
      exact h1.congr_deriv (by simp)
    have hsin_at : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t)) (2 * Real.pi) 0 := by
      have h1 := (Real.hasDerivAt_sin (2 * Real.pi * 0)).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi))
      exact h1.congr_deriv (by simp)
    have h1d : HasDerivAt (fun t : ℝ ↦ sinMode x * Real.cos (2 * Real.pi * t) -
        cosMode x * Real.sin (2 * Real.pi * t)) (-(2 * Real.pi * cosMode x)) 0 :=
      ((hcos_at.const_mul (sinMode x)).sub (hsin_at.const_mul (cosMode x))).congr_deriv (by ring)
    have hfun : (fun h : E3 ↦ sinMode (x + toUnitAddTorus h)) =
        (fun t : ℝ ↦ sinMode x * Real.cos (2 * Real.pi * t) -
          cosMode x * Real.sin (2 * Real.pi * t)) ∘ (EuclideanSpace.proj (𝕜 := ℝ) 0) := by
      ext h; exact (cosMode_add_toUnitAddTorus x h).2
    rw [hfun]
    have hc := h1d.comp_hasFDerivAt (0 : E3)
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := (0 : E3)))
    simpa [L] using hc
  rw [MeasureTheory.torusFDeriv_def, hL.fderiv]
  fin_cases i <;> simp [L]

private lemma literalDiffusionOp_cosMode (c : ℝ) (x : T3) :
    literalDiffusionOp (fun _ ↦ 1 / 3) (fun _ ↦ c) cosMode x =
      (c - 4 * Real.pi ^ 2) * cosMode x := by
  rw [literalDiffusionOp, Fin.sum_univ_three]
  have hd0 : torusFDeriv (fun y ↦ (1 / (3 * (1 / 3 : ℝ))) *
      torusFDeriv cosMode y (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) =
      -(4 * Real.pi ^ 2 * cosMode x) := by
    have hfun : (fun y ↦ (1 / (3 * (1 / 3 : ℝ))) *
        torusFDeriv cosMode y (EuclideanSpace.single 0 1)) =
        fun y ↦ (2 * Real.pi) * sinMode y := by
      ext y; rw [torusFDeriv_cosMode]; simp
    rw [hfun, MeasureTheory.torusFDeriv_def]
    have hmul : (fun h : E3 ↦ (2 * Real.pi) * sinMode (x + toUnitAddTorus h)) =
        (2 * Real.pi) • (fun h : E3 ↦ sinMode (x + toUnitAddTorus h)) := rfl
    have hsin_d : DifferentiableAt ℝ (fun h : E3 ↦ sinMode (x + toUnitAddTorus h)) 0 := by
      have hfun2 : (fun h : E3 ↦ sinMode (x + toUnitAddTorus h)) =
          (fun t : ℝ ↦ sinMode x * Real.cos (2 * Real.pi * t) -
            cosMode x * Real.sin (2 * Real.pi * t)) ∘ (EuclideanSpace.proj (𝕜 := ℝ) 0) := by
        ext h; exact (cosMode_add_toUnitAddTorus x h).2
      rw [hfun2]
      exact (((Real.differentiable_cos.comp (differentiable_id.const_mul _)).const_mul _).sub
        ((Real.differentiable_sin.comp (differentiable_id.const_mul _)).const_mul _)).comp
        (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiable 0
    rw [hmul, fderiv_const_smul hsin_d]
    change (2 * Real.pi) * torusFDeriv sinMode x (EuclideanSpace.single 0 1) = _
    rw [torusFDeriv_sinMode]; simp; ring
  have hd1 : torusFDeriv (fun y ↦ (1 / (3 * (1 / 3 : ℝ))) *
      torusFDeriv cosMode y (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 1 1) = 0 := by
    have hfun : ∀ y, (1 / (3 * (1 / 3 : ℝ))) *
        torusFDeriv cosMode y (EuclideanSpace.single 1 1) = 0 := fun y ↦ by
      rw [torusFDeriv_cosMode]; simp
    simp_rw [hfun, MeasureTheory.torusFDeriv_def]
    simp
  have hd2 : torusFDeriv (fun y ↦ (1 / (3 * (1 / 3 : ℝ))) *
      torusFDeriv cosMode y (EuclideanSpace.single 2 1)) x (EuclideanSpace.single 2 1) = 0 := by
    have hfun : ∀ y, (1 / (3 * (1 / 3 : ℝ))) *
        torusFDeriv cosMode y (EuclideanSpace.single 2 1) = 0 := fun y ↦ by
      rw [torusFDeriv_cosMode]; simp
    simp_rw [hfun, MeasureTheory.torusFDeriv_def]
    simp
  rw [hd0, hd1, hd2]
  ring

/-- Counterexample refuting uniqueness for the literal `\eqref{eq:diffusion}` operator
(`prelim.tex:88,95`, missing minus sign): with $\sigma_{\mathrm{t}} = 1/3 > 0$ and
$\sigma_{\mathrm{a}} = 4\pi^2 > 0$, the non-zero cosine mode `u(x) = cos(2π x₀)` lies in the
kernel of `literalDiffusionOp`. -/
theorem literalDiffusionOp_nonunique_witness :
    ∃ (σ_t σ_a u : T3 → ℝ),
      (∀ x, 0 < σ_t x) ∧ (∀ x, 0 < σ_a x) ∧ Continuous u ∧ u ≠ 0 ∧
      ∀ x, literalDiffusionOp σ_t σ_a u x = 0 := by
  refine ⟨fun _ ↦ 1 / 3, fun _ ↦ 4 * Real.pi ^ 2, cosMode,
    fun _ ↦ by norm_num, fun _ ↦ by positivity, ?_, ?_, ?_⟩
  · exact Complex.continuous_re.comp (UnitAddTorus.mFourier (-k0Mode)).continuous
  · intro h0
    have hval := congrFun h0 0
    have hcos0 : cosMode 0 = 1 := by simp [cosMode, UnitAddTorus.mFourier]
    rw [hcos0] at hval
    norm_num at hval
  · intro x
    rw [literalDiffusionOp_cosMode]
    ring

/-- Counterexample refuting positivity/coercivity for the literal `\eqref{eq:diffusion}` operator
(`prelim.tex:88,95`): for $\sigma_{\mathrm{t}} = 1/3$ and $\sigma_{\mathrm{a}} = 1$, the same
non-zero cosine mode yields strictly negative quadratic energy. -/
theorem literalDiffusionOp_neg_energy_witness :
    ∃ (σ_t σ_a u : T3 → ℝ),
      (∀ x, 0 < σ_t x) ∧ (∀ x, 0 < σ_a x) ∧ Continuous u ∧
      ∫ x : T3, literalDiffusionOp σ_t σ_a u x * u x < 0 := by
  refine ⟨fun _ ↦ 1 / 3, fun _ ↦ 1, cosMode,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    Complex.continuous_re.comp (UnitAddTorus.mFourier (-k0Mode)).continuous, ?_⟩
  have heq : (fun x : T3 ↦ literalDiffusionOp (fun _ ↦ 1 / 3) (fun _ ↦ 1) cosMode x * cosMode x) =
      fun x : T3 ↦ (1 - 4 * Real.pi ^ 2) * cosMode x ^ 2 := by
    ext x; rw [literalDiffusionOp_cosMode]; ring
  rw [heq, integral_const_mul]
  have hneg : 1 - 4 * Real.pi ^ 2 < 0 := by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    nlinarith
  have hcont_sq : Continuous (fun x : T3 ↦ cosMode x ^ 2) :=
    (Complex.continuous_re.comp (UnitAddTorus.mFourier (-k0Mode)).continuous).pow 2
  have hcos0 : cosMode 0 = 1 := by simp [cosMode, UnitAddTorus.mFourier]
  have hpos_int : 0 < ∫ x : T3, cosMode x ^ 2 :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hcont_sq
      (hcont_sq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun x ↦ sq_nonneg _) (x := (0 : T3)) (by rw [hcos0]; norm_num)
  exact mul_neg_of_neg_of_pos hneg hpos_int

end Papers.arxiv_2404_10159
