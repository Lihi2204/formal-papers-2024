module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Pollock, Leo G. Rebholz, Xuemin Tu,
   Mengying Xiao, "Analysis of the Picard-Newton Iteration for the Navier-Stokes Equations:
   Global Stability and Quadratic Convergence", arXiv:2402.12304 (v1),
   https://arxiv.org/abs/2402.12304, DOI: https://doi.org/10.1007/s10915-025-02946-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Papers.arxiv_2402_12304.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Distribution.TestFunction.Dilation
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Section 3.3.1 Analytical Navier--Stokes Benchmark and Unit-Disk Curl Test Fields

Exact planar steady Navier--Stokes benchmark solution from Section 3.3.1 (lines 678--690) and
compactly supported solenoidal curl test fields (with 2D concentration dilation) on the unit disk
$B(0, 1) \subset \mathbb{R}^2$ for Pollock--Rebholz--Tu--Xiao (`arXiv:2402.12304v1`,
`PicardNewton_2_19_24.tex`).

## Main declarations

- `analyticalVelocity`, `analyticalPressure`, `analyticalForcing`,
  `isClassicalDivergenceFreeOn_analyticalVelocity`, `isClassicalNavierStokesOn_analyticalVelocity`,
  `isClassicalNavierStokesOn_analyticalVelocity_re1000`.
- `ballTwo`, `isBounded_ballTwo`, `nonempty_ballTwo`, `isConnected_ballTwo`, `curlTestVec`,
  `curlTestVec_value_ae`, `curlTestVec_partialDeriv_ae`, `exists_curlTestVec_ballTwo_temam_pos`,
  `exists_solenoidal_ballTwo_temam_pos`, `nontrivial_solenoidal_ballTwo`,
  `exists_curlTestVec_dilate_ballTwo`.

## Source correspondence

Section 2 domain/convective setup (lines 205--265) and Section 3.3.1 (`Analytical test`,
lines 678--690) of `PicardNewton_2_19_24.tex` (`arXiv:2402.12304v1`).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2402_12304

open Bornology Filter MeasureTheory Metric Set SteadyNavierStokes TopologicalSpace TauCeti
  TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian LineDeriv NNReal
  Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private abbrev e2_0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
private abbrev e2_1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
private abbrev p2_0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
private abbrev p2_1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1

private theorem lp_add_eq_zero_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : Lp ℝ 2 μ} {F G : α → ℝ} (hf : ∀ᵐ x ∂μ, f x = F x) (hg : ∀ᵐ x ∂μ, g x = G x)
    (h : ∀ x, F x + G x = 0) : f + g = 0 := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add f g, hf, hg, Lp.coeFn_zero ℝ 2 μ] with x hadd hx hy hz
  rw [hadd, Pi.add_apply, hx, hy, hz, Pi.zero_apply, h x]

/-! ### Section 3.3.1: Analytical Exact Navier--Stokes Solution -/

section AnalyticalTest

/-- Local `NormedAddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instBenchSobolevNormed {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `InnerProductSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instBenchSobolevInner {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `NormedSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instBenchSobolevNormedSpace {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `AddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instBenchSobolevAddCommGroup {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : AddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `Module` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instBenchSobolevModule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : Module ℝ (SobolevH10Vec Ω) := inferInstance

/-- Planar steady analytical velocity field
$(t, x) \mapsto (\cos(x_0)\sin(x_1), -\sin(x_0)\cos(x_1))$. -/
def analyticalVelocity (q : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (q.2 0) * Real.sin (q.2 1), -(Real.sin (q.2 0) * Real.cos (q.2 1))]
/-- Definitional formula unfolding `analyticalVelocity`. -/
theorem analyticalVelocity_def (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    analyticalVelocity q = WithLp.toLp 2
      ![Real.cos (q.2 0) * Real.sin (q.2 1), -(Real.sin (q.2 0) * Real.cos (q.2 1))] := by rfl
/-- First component of `analyticalVelocity`. -/
@[simp, grind =]
theorem analyticalVelocity_apply_zero (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    analyticalVelocity q 0 = Real.cos (q.2 0) * Real.sin (q.2 1) := by rfl
/-- Second component of `analyticalVelocity`. -/
@[simp, grind =]
theorem analyticalVelocity_apply_one (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    analyticalVelocity q 1 = -(Real.sin (q.2 0) * Real.cos (q.2 1)) := by rfl

/-- Planar steady analytical pressure field
$(t, x) \mapsto -\frac{1}{4}(\cos(2 x_0) + \cos(2 x_1)) + x_0 + x_1$. -/
def analyticalPressure (q : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 4 : ℝ) * (Real.cos (2 * q.2 0) + Real.cos (2 * q.2 1)) + q.2 0 + q.2 1
/-- Definitional formula unfolding `analyticalPressure`. -/
@[simp, grind =]
theorem analyticalPressure_apply (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    analyticalPressure q = -(1 / 4 : ℝ) * (Real.cos (2 * q.2 0) + Real.cos (2 * q.2 1)) +
      q.2 0 + q.2 1 := by rfl

/-- Planar steady Navier--Stokes body force at kinematic viscosity $\nu \in \mathbb{R}$ matching
`(analyticalVelocity, analyticalPressure)`. -/
def analyticalForcing (ν : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * ν * Real.cos (q.2 0) * Real.sin (q.2 1) + 1,
    -(2 * ν * Real.sin (q.2 0) * Real.cos (q.2 1)) + 1]
/-- Definitional formula unfolding `analyticalForcing`. -/
theorem analyticalForcing_def (ν : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    analyticalForcing ν q = WithLp.toLp 2 ![2 * ν * Real.cos (q.2 0) * Real.sin (q.2 1) + 1,
      -(2 * ν * Real.sin (q.2 0) * Real.cos (q.2 1)) + 1] := by rfl
/-- First component of `analyticalForcing`. -/
@[simp, grind =]
theorem analyticalForcing_apply_zero (ν : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    analyticalForcing ν q 0 = 2 * ν * Real.cos (q.2 0) * Real.sin (q.2 1) + 1 := by rfl
/-- Second component of `analyticalForcing`. -/
@[simp, grind =]
theorem analyticalForcing_apply_one (ν : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    analyticalForcing ν q 1 = -(2 * ν * Real.sin (q.2 0) * Real.cos (q.2 1)) + 1 := by rfl

private theorem analyticalVelocity_eq_smul (t : ℝ) : (fun x : EuclideanSpace ℝ (Fin 2) ↦
    analyticalVelocity (t, x)) = fun x ↦ (Real.cos (x 0) * Real.sin (x 1)) • e2_0 +
      (-(Real.sin (x 0) * Real.cos (x 1))) • e2_1 := by
  funext x; ext i; fin_cases i <;> simp [e2_0, e2_1]
private theorem hasFDerivAt_cos_proj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y i))
    ((-Real.sin (x i)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  simpa [neg_smul] using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.cos
private theorem hasFDerivAt_sin_proj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y i))
    ((Real.cos (x i)) • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sin

private theorem fderiv_analyticalVelocity (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ analyticalVelocity (t, y)) x =
      ((-Real.sin (x 0) * Real.sin (x 1)) • p2_0 +
          (Real.cos (x 0) * Real.cos (x 1)) • p2_1).smulRight e2_0 +
        (-(Real.cos (x 0) * Real.cos (x 1)) • p2_0 +
          (Real.sin (x 0) * Real.sin (x 1)) • p2_1).smulRight e2_1 := by
  have h1 := ((hasFDerivAt_cos_proj 0 x).fun_mul (hasFDerivAt_sin_proj 1 x)).smul_const e2_0
  have h2 :=
    (((hasFDerivAt_sin_proj 0 x).fun_mul (hasFDerivAt_cos_proj 1 x)).fun_neg).smul_const e2_1
  rw [analyticalVelocity_eq_smul]; refine (h1.fun_add h2).fderiv.trans ?_
  ext v i; fin_cases i <;> simp [p2_0, p2_1] <;> ring

private theorem contDiff_analyticalVelocity (t : ℝ) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ analyticalVelocity (t, x)) := by
  rw [analyticalVelocity_eq_smul]
  exact (((Real.contDiff_cos.comp p2_0.contDiff).mul (Real.contDiff_sin.comp p2_1.contDiff)).smul
    contDiff_const).add ((((Real.contDiff_sin.comp p2_0.contDiff).mul
      (Real.contDiff_cos.comp p2_1.contDiff)).neg).smul contDiff_const)

/-- The analytical benchmark velocity field is classically divergence-free everywhere on
$\mathbb{R}^2$. -/
theorem isClassicalDivergenceFreeOn_analyticalVelocity (t : ℝ) :
    IsClassicalDivergenceFreeOn Set.univ
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ analyticalVelocity (t, x)) := by
  refine ⟨((contDiff_analyticalVelocity t).differentiable (by simp)).differentiableOn, fun x _ ↦ ?_⟩
  rw [pointwiseDiv_apply, fderiv_analyticalVelocity]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      ((((-Real.sin (x 0) * Real.sin (x 1)) • p2_0 + (Real.cos (x 0) * Real.cos (x 1)) •
          p2_1).smulRight e2_0 + ((-(Real.cos (x 0) * Real.cos (x 1))) • p2_0 +
          (Real.sin (x 0) * Real.sin (x 1)) • p2_1).smulRight e2_1 : _ →L[ℝ] _) : _ →ₗ[ℝ] _) = 0
  rw [ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.coe_smulRight,
    ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight, LinearMap.trace_smulRight]
  simp [p2_0, p2_1]

/-- For every viscosity $\nu \in \mathbb{R}$, `(analyticalVelocity, analyticalPressure)` is a
classical Navier--Stokes solution on $\mathbb{R} \times \mathbb{R}^2$ with body force
`analyticalForcing ν`. -/
theorem isClassicalNavierStokesOn_analyticalVelocity (ν : ℝ) :
    IsClassicalNavierStokesOn ν (analyticalForcing ν) Set.univ Set.univ
      analyticalVelocity analyticalPressure := by
  intro t _
  have hp_has (x : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ analyticalPressure (t, y))
      ((1 / 2 * Real.sin (2 * x 0) + 1) • p2_0 + (1 / 2 * Real.sin (2 * x 1) + 1) • p2_1) x := by
    have hf := (((((p2_0.hasFDerivAt (x := x)).const_mul 2).cos.fun_add
      ((p2_1.hasFDerivAt (x := x)).const_mul 2).cos).const_mul (-(1 / 4 : ℝ))).fun_add
      (p2_0.hasFDerivAt (x := x))).fun_add (p2_1.hasFDerivAt (x := x))
    refine (hf.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      rw [analyticalPressure_apply]; rfl)).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, p2_0, p2_1]; ring
  refine ⟨(contDiff_analyticalVelocity t).contDiffOn, isClassicalDivergenceFreeOn_analyticalVelocity
    t, fun x _ ↦ (hp_has x).differentiableAt.differentiableWithinAt, fun x _ ↦ ?_⟩
  refine ⟨differentiableAt_const (analyticalVelocity (t, x)), ?_⟩
  have hdt : deriv (fun s : ℝ ↦ analyticalVelocity (s, x)) t = 0 := by
    change deriv (fun _ : ℝ ↦ analyticalVelocity (t, x)) t = 0; exact deriv_const t _
  have hconv : directionalConvection (fun y ↦ analyticalVelocity (t, y))
      (fun y ↦ analyticalVelocity (t, y)) x =
      (-(1 / 2 * Real.sin (2 * x 0))) • e2_0 + (-(1 / 2 * Real.sin (2 * x 1))) • e2_1 := by
    rw [directionalConvection_apply, fderiv_analyticalVelocity]; ext i; fin_cases i
    · simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
        PiLp.add_apply, PiLp.smul_apply, PiLp.proj_apply, analyticalVelocity_apply_zero,
        analyticalVelocity_apply_one, e2_0, e2_1, PiLp.single_apply]; norm_num
      rw [show -(Real.sin (x 0) * Real.sin (x 1) * (Real.cos (x 0) * Real.sin (x 1))) +
          -(Real.cos (x 0) * Real.cos (x 1) * (Real.sin (x 0) * Real.cos (x 1))) =
          -(Real.sin (x 0) * Real.cos (x 0)) * (Real.sin (x 1) ^ 2 + Real.cos (x 1) ^ 2) by ring,
        Real.sin_sq_add_cos_sq, Real.sin_two_mul]; ring
    · simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
        PiLp.add_apply, PiLp.smul_apply, PiLp.proj_apply, analyticalVelocity_apply_zero,
        analyticalVelocity_apply_one, e2_0, e2_1, PiLp.single_apply]; norm_num
      rw [show -(Real.cos (x 0) * Real.cos (x 1) * (Real.cos (x 0) * Real.sin (x 1))) +
          -(Real.sin (x 0) * Real.sin (x 1) * (Real.sin (x 0) * Real.cos (x 1))) =
          -(Real.sin (x 1) * Real.cos (x 1)) * (Real.sin (x 0) ^ 2 + Real.cos (x 0) ^ 2) by ring,
        Real.sin_sq_add_cos_sq, Real.sin_two_mul]; ring
  have hfd_diff := ((contDiff_analyticalVelocity t).fderiv_right (m := 1) le_rfl).differentiable
    one_ne_zero x
  have hlap : Δ (fun y ↦ analyticalVelocity (t, y)) x =
      (-2 * Real.cos (x 0) * Real.sin (x 1)) • e2_0 +
        (2 * Real.sin (x 0) * Real.cos (x 1)) • e2_1 := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hfd_diff,
      Fin.sum_univ_two]; simp only [EuclideanSpace.basisFun_apply]
    change fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ analyticalVelocity (t, z)) y e2_0) x e2_0 +
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ analyticalVelocity (t, z)) y e2_1) x e2_1 = _
    rw [show (fun y ↦ fderiv ℝ (fun z ↦ analyticalVelocity (t, z)) y e2_0) = fun y ↦
        (-Real.sin (y 0) * Real.sin (y 1)) • e2_0 + (-(Real.cos (y 0) * Real.cos (y 1))) • e2_1
        from funext fun y ↦ by rw [fderiv_analyticalVelocity]; simp [p2_0, p2_1],
      show (fun y ↦ fderiv ℝ (fun z ↦ analyticalVelocity (t, z)) y e2_1) = fun y ↦
        (Real.cos (y 0) * Real.cos (y 1)) • e2_0 + (Real.sin (y 0) * Real.sin (y 1)) • e2_1
        from funext fun y ↦ by rw [fderiv_analyticalVelocity]; simp [p2_0, p2_1]]
    have hc0 := hasFDerivAt_cos_proj 0 x; have hs0 := hasFDerivAt_sin_proj 0 x
    have hc1 := hasFDerivAt_cos_proj 1 x; have hs1 := hasFDerivAt_sin_proj 1 x
    rw [(((hs0.fun_neg.fun_mul hs1).smul_const e2_0).fun_add
      (((hc0.fun_mul hc1).fun_neg).smul_const e2_1)).fderiv,
      (((hc0.fun_mul hc1).smul_const e2_0).fun_add
        ((hs0.fun_mul hs1).smul_const e2_1)).fderiv]; ext i; fin_cases i <;> simp <;> ring
  have hgrad_p : ∇ (fun y ↦ analyticalPressure (t, y)) x =
      (1 / 2 * Real.sin (2 * x 0) + 1) • e2_0 + (1 / 2 * Real.sin (2 * x 1) + 1) • e2_1 := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, (hp_has x).fderiv, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply,
      conj_trivial, e2_0, e2_1, PiLp.single_apply, add_apply, smul_apply, PiLp.proj_apply,
      p2_0, p2_1]; norm_num; ring
  rw [hdt, hconv, hlap, hgrad_p]
  ext i; fin_cases i <;>
    simp [e2_0, e2_1, analyticalForcing_apply_zero, analyticalForcing_apply_one] <;> ring

/-- Specialization of `isClassicalNavierStokesOn_analyticalVelocity` to Reynolds number
$\mathrm{Re} = 1 / \nu = 1000$ ($\nu = 1 / 1000$). -/
theorem isClassicalNavierStokesOn_analyticalVelocity_re1000 :
    IsClassicalNavierStokesOn (1 / 1000 : ℝ) (analyticalForcing (1 / 1000 : ℝ)) Set.univ Set.univ
      analyticalVelocity analyticalPressure :=
  isClassicalNavierStokesOn_analyticalVelocity (1 / 1000 : ℝ)

/-! ### Unit Disk $B(0, 1) \subset \mathbb{R}^2$, Solenoidal Curl Test Fields, and Positivity -/

private def curlVecOfTests (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (ψ₀ ψ₁ : 𝓓(Ω, ℝ)) :
    SobolevH10Vec Ω := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then
  ⟨W1p.ofTestFunctionₗ volume Ω 2 ψ₀, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ₀⟩
  else ⟨W1p.ofTestFunctionₗ volume Ω 2 ψ₁, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ₁⟩

private theorem mem_solenoidal_curlVecOfTests (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (ψ₀ ψ₁ : 𝓓(Ω, ℝ)) (hdiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (ψ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single 0 (1 : ℝ)) +
        fderiv ℝ (ψ₁ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single 1 (1 : ℝ)) = 0) :
    curlVecOfTests Ω ψ₀ ψ₁ ∈ solenoidalH10Submodule Ω := by
  rw [mem_solenoidalH10Submodule_iff, sobolevDivH10L_apply, sobolevDivL_apply, Fin.sum_univ_two]
  have h0 : w1pPartialDerivL 0 (sobolevH10VecInclL (curlVecOfTests Ω ψ₀ ψ₁) 0) =
      w1pPartialDerivL 0 (W1p.ofTestFunctionₗ volume Ω 2 ψ₀) := by
    rw [sobolevH10VecInclL_apply]; rfl
  have h1 : w1pPartialDerivL 1 (sobolevH10VecInclL (curlVecOfTests Ω ψ₀ ψ₁) 1) =
      w1pPartialDerivL 1 (W1p.ofTestFunctionₗ volume Ω 2 ψ₁) := by
    rw [sobolevH10VecInclL_apply]; rfl
  exact (congrArg₂ (· + ·) h0 h1).trans (lp_add_eq_zero_of_ae
    (w1pPartialDerivL_ofTestFunctionₗ_ae 0 ψ₀) (w1pPartialDerivL_ofTestFunctionₗ_ae 1 ψ₁) hdiv)

private theorem sobolevConvectiveForm_fin2_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (u v w : SobolevH10Vec Ω)
    {a b c d_val : ℝ}
    (h00 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), W1p.value (u 0 : W1p volume Ω 2) x *
      w1pPartialDerivL 0 (v 0 : W1p volume Ω 2) x * W1p.value (w 0 : W1p volume Ω 2) x = a)
    (h01 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), W1p.value (u 0 : W1p volume Ω 2) x *
      w1pPartialDerivL 0 (v 1 : W1p volume Ω 2) x * W1p.value (w 1 : W1p volume Ω 2) x = b)
    (h10 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), W1p.value (u 1 : W1p volume Ω 2) x *
      w1pPartialDerivL 1 (v 0 : W1p volume Ω 2) x * W1p.value (w 0 : W1p volume Ω 2) x = c)
    (h11 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), W1p.value (u 1 : W1p volume Ω 2) x *
      w1pPartialDerivL 1 (v 1 : W1p volume Ω 2) x * W1p.value (w 1 : W1p volume Ω 2) x = d_val) :
    sobolevConvectiveForm hb (by omega) (by omega) u v w = (a + b) + (c + d_val) := by
  rw [sobolevConvectiveForm_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h00 h01) (congrArg₂ (· + ·) h10 h11)

private theorem galerkinTemamForm_fin2_eq_of_terms {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (u w : solenoidalH10Submodule Ω) (I : ℝ)
    (h00 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), W1p.value (u.1 0 : W1p volume Ω 2) x *
      w1pPartialDerivL 0 (u.1 0 : W1p volume Ω 2) x * W1p.value (w.1 0 : W1p volume Ω 2) x = 0)
    (h11 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), W1p.value (u.1 1 : W1p volume Ω 2) x *
      w1pPartialDerivL 1 (u.1 1 : W1p volume Ω 2) x * W1p.value (w.1 1 : W1p volume Ω 2) x = 0)
    (h10 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), W1p.value (u.1 1 : W1p volume Ω 2) x *
      w1pPartialDerivL 1 (u.1 0 : W1p volume Ω 2) x * W1p.value (w.1 0 : W1p volume Ω 2) x = 0)
    (h01 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), W1p.value (u.1 0 : W1p volume Ω 2) x *
      w1pPartialDerivL 0 (u.1 1 : W1p volume Ω 2) x * W1p.value (w.1 1 : W1p volume Ω 2) x = I) :
    galerkinTemamForm hb (by omega) (by omega) (solenoidalH10Submodule Ω) u u w = I := by
  rw [galerkinTemamForm_apply, temamTrilinearForm_eq_convective_of_mem_solenoidal hb
    (by omega) (by omega) u.2]
  exact (sobolevConvectiveForm_fin2_eq hb u.1 u.1 w.1 h00 h01 h10 h11).trans (by simp)

/-- The open unit disk $B(0, 1) \subset \mathbb{R}^2$. -/
def ballTwo : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
/-- Carrier set of `ballTwo`. -/
@[simp, grind =]
theorem coe_ballTwo : (ballTwo : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1 := by rfl
/-- Boundedness of `ballTwo`. -/
theorem isBounded_ballTwo : IsBounded (ballTwo : Set (EuclideanSpace ℝ (Fin 2))) := isBounded_ball
/-- Nonemptiness of `ballTwo`. -/
theorem nonempty_ballTwo : (ballTwo : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨0, mem_ball_self zero_lt_one⟩
/-- Connectedness of the open unit disk `ballTwo`. -/
theorem isConnected_ballTwo : IsConnected (ballTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
  isConnected_ball zero_lt_one

/-- Solenoidal velocity field $(-\partial_1 \varphi, \partial_0 \varphi) \in V(B(0, 1))$ associated
to a smooth compactly supported stream function $\varphi \in \mathcal{D}(B(0, 1), \mathbb{R})$. -/
def curlTestVec (φ : 𝓓(ballTwo, ℝ)) : solenoidalH10Submodule ballTwo :=
  ⟨curlVecOfTests ballTwo (-(∂_{e2_1} φ)) (∂_{e2_0} φ),
    mem_solenoidal_curlVecOfTests ballTwo (-(∂_{e2_1} φ)) (∂_{e2_0} φ) fun x ↦ by
      have hd : DifferentiableAt ℝ ((∂_{e2_1} φ : 𝓓(ballTwo, ℝ)) :
          EuclideanSpace ℝ (Fin 2) → ℝ) x :=
        (TestFunction.contDiff (∂_{e2_1} φ : 𝓓(ballTwo, ℝ))).differentiable (by simp) x
      have hf0 : fderiv ℝ ((-(∂_{e2_1} φ) : 𝓓(ballTwo, ℝ)) : EuclideanSpace ℝ (Fin 2) → ℝ) x e2_0 =
          -(∂_{e2_0} (∂_{e2_1} φ) x) := by
        change fderiv ℝ (fun y ↦ -((∂_{e2_1} φ : 𝓓(ballTwo, ℝ)) y)) x e2_0 = _
        rw [hd.hasFDerivAt.fun_neg.fderiv, neg_apply, ← TestFunction.lineDerivOp_apply_eq_fderiv]
      rw [hf0, (TestFunction.lineDerivOp_apply_eq_fderiv (∂_{e2_0} φ) e2_1 x).symm, congrArg
        (fun ξ : 𝓓(ballTwo, ℝ) ↦ ξ x) (TestFunction.lineDerivOp_comm φ e2_0 e2_1), neg_add_cancel]⟩

/-- Almost-everywhere component evaluation of `W1p.value` on `curlTestVec φ`. -/
theorem curlTestVec_value_ae (φ : 𝓓(ballTwo, ℝ)) (i : Fin 2) :
    ∀ᵐ x ∂volume.restrict (ballTwo : Set (EuclideanSpace ℝ (Fin 2))),
      W1p.value ((curlTestVec φ).1 i : W1p volume ballTwo 2) x =
        if i = 0 then -(fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single 1 1))
        else fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single 0 1) := by
  fin_cases i
  · change W1p.value (W1p.ofTestFunctionₗ volume ballTwo 2 (-(∂_{e2_1} φ))) =ᵐ[_] _
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) (-(∂_{e2_1} φ))] with x hx
    rw [hx]; change -((∂_{e2_1} φ : 𝓓(ballTwo, ℝ)) x) = _
    rw [TestFunction.lineDerivOp_apply_eq_fderiv]; rfl
  · change W1p.value (W1p.ofTestFunctionₗ volume ballTwo 2 (∂_{e2_0} φ)) =ᵐ[_] _
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) (∂_{e2_0} φ)] with x hx
    rw [hx, TestFunction.lineDerivOp_apply_eq_fderiv]; rfl

/-- Almost-everywhere component evaluation of `w1pPartialDerivL` on `curlTestVec φ`. -/
theorem curlTestVec_partialDeriv_ae (φ : 𝓓(ballTwo, ℝ)) (i j : Fin 2) :
    ∀ᵐ x ∂volume.restrict (ballTwo : Set (EuclideanSpace ℝ (Fin 2))),
      w1pPartialDerivL i ((curlTestVec φ).1 j : W1p volume ballTwo 2) x =
        if j = 0 then -(fderiv ℝ (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y
          (EuclideanSpace.single 1 1)) x (EuclideanSpace.single i 1))
        else fderiv ℝ (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y
          (EuclideanSpace.single 0 1)) x (EuclideanSpace.single i 1) := by
  fin_cases j
  · change w1pPartialDerivL i (W1p.ofTestFunctionₗ volume ballTwo 2 (-(∂_{e2_1} φ))) =ᵐ[_] _
    filter_upwards [w1pPartialDerivL_ofTestFunctionₗ_ae i (-(∂_{e2_1} φ))] with x hx
    have hfun : ⇑(-(∂_{e2_1} φ)) =
        fun y ↦ -(fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y e2_1) := by
      ext y; change -((∂_{e2_1} φ : 𝓓(ballTwo, ℝ)) y) = _
      rw [TestFunction.lineDerivOp_apply_eq_fderiv]
    rw [hx, hfun]
    have hd : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y e2_1) x :=
      ((φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const).differentiable one_ne_zero x
    rw [hd.hasFDerivAt.fun_neg.fderiv, neg_apply]; rfl
  · change w1pPartialDerivL i (W1p.ofTestFunctionₗ volume ballTwo 2 (∂_{e2_0} φ)) =ᵐ[_] _
    filter_upwards [w1pPartialDerivL_ofTestFunctionₗ_ae i (∂_{e2_0} φ)] with x hx
    rw [hx, show ((∂_{e2_0} φ : 𝓓(ballTwo, ℝ)) : EuclideanSpace ℝ (Fin 2) → ℝ) =
      fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y e2_0 from
        funext fun y ↦ TestFunction.lineDerivOp_apply_eq_fderiv _ _ _]; rfl

private theorem integral_mul_fderiv_bump_eq {c : EuclideanSpace ℝ (Fin 2)} (φ : ContDiffBump c)
    (f f' : EuclideanSpace ℝ (Fin 2) → ℝ) (e : EuclideanSpace ℝ (Fin 2)) (hf_cont : Continuous f)
    (hf'_cont : Continuous f') (hf_diff : Differentiable ℝ f)
    (hderiv : ∀ x, fderiv ℝ f x e = f' x) :
    ∫ x, f x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x e =
      -∫ x, f' x * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
  have h1 : Integrable (fun x ↦ fderiv ℝ f x e * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) volume := by
    simp_rw [hderiv]
    exact (hf'_cont.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have h2 : Integrable (fun x ↦ f x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x e) volume :=
    (hf_cont.mul (((φ.contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) e).mul_left
  have h3 : Integrable (fun x ↦ f x * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) volume :=
    (hf_cont.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  simpa only [hderiv] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x _ ↦ hf_diff x) (fun x _ ↦ (φ.contDiff (n := 1)).differentiable one_ne_zero x)

private theorem poly_fderiv (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 3 + y 1 ^ 2) x =
      (3 * x 0 ^ 2) • p2_0 + (2 * x 1) • p2_1 := by
  refine (((p2_0.hasFDerivAt (x := x)).pow 3).fun_add
    ((p2_1.hasFDerivAt (x := x)).pow 2)).fderiv.trans ?_; ext y; simp [p2_0, p2_1]
private theorem poly_fderiv_dir0 (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 3 + z 1 ^ 2) y e2_0) x = (6 * x 0) • p2_0 := by
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 3 + z 1 ^ 2) y e2_0) =
    fun y ↦ 3 * y 0 ^ 2 from funext fun y ↦ by rw [poly_fderiv]; simp [p2_0, p2_1]]
  refine ((((p2_0.hasFDerivAt (x := x)).pow 2).const_mul 3).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).fderiv.trans ?_; ext y; simp [p2_0]; ring
private theorem poly_fderiv_dir1 (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 3 + z 1 ^ 2) y e2_1) x = (2 : ℝ) • p2_1 := by
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 3 + z 1 ^ 2) y e2_1) =
    fun y ↦ 2 * y 1 from funext fun y ↦ by rw [poly_fderiv]; simp [p2_0, p2_1]]
  exact (((p2_1.hasFDerivAt (x := x)).const_mul 2).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).fderiv
private theorem poly_near_derivs {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hnear : ψ =ᶠ[𝓝 x] fun y ↦ y 0 ^ 3 + y 1 ^ 2) :
    fderiv ℝ ψ x e2_0 = 3 * x 0 ^ 2 ∧ fderiv ℝ ψ x e2_1 = 2 * x 1 ∧
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y e2_0) x e2_0 = 6 * x 0 ∧
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y e2_1) x e2_1 = 2 ∧
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y e2_1) x e2_0 = 0 ∧
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y e2_0) x e2_1 = 0 := by
  have hfd (e : EuclideanSpace ℝ (Fin 2)) : (fun y ↦ fderiv ℝ ψ y e) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 3 + z 1 ^ 2) y e :=
    hnear.fderiv.mono fun _ hy ↦ congrArg (fun L : _ →L[ℝ] ℝ ↦ L e) hy
  exact ⟨by rw [hnear.fderiv_eq, poly_fderiv]; simp [p2_0, p2_1],
    by rw [hnear.fderiv_eq, poly_fderiv]; simp [p2_0, p2_1],
    by rw [(hfd e2_0).fderiv_eq, poly_fderiv_dir0]; simp [p2_0],
    by rw [(hfd e2_1).fderiv_eq, poly_fderiv_dir1]; simp [p2_1],
    by rw [(hfd e2_1).fderiv_eq, poly_fderiv_dir1]; simp [p2_1],
    by rw [(hfd e2_0).fderiv_eq, poly_fderiv_dir0]; simp [p2_0]⟩

private theorem ballTwo_conv_00_11 {c : EuclideanSpace ℝ (Fin 2)} (φ_bump : ContDiffBump c)
    (ψw Φ : 𝓓(ballTwo, ℝ)) (hΦ : (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) = φ_bump)
    (hnear : ∀ x ∈ tsupport (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ),
      (ψw : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 x] fun y ↦ y 0 ^ 3 + y 1 ^ 2) :
    (∫ x in (ballTwo : Set (EuclideanSpace ℝ (Fin 2))),
        W1p.value ((curlTestVec ψw).1 0 : W1p volume ballTwo 2) x *
          w1pPartialDerivL 0 ((curlTestVec ψw).1 0 : W1p volume ballTwo 2) x *
          W1p.value ((curlTestVec Φ).1 0 : W1p volume ballTwo 2) x = 0) ∧
    (∫ x in (ballTwo : Set (EuclideanSpace ℝ (Fin 2))),
        W1p.value ((curlTestVec ψw).1 1 : W1p volume ballTwo 2) x *
          w1pPartialDerivL 1 ((curlTestVec ψw).1 1 : W1p volume ballTwo 2) x *
          W1p.value ((curlTestVec Φ).1 1 : W1p volume ballTwo 2) x = 0) := by
  refine ⟨integral_eq_zero_of_ae ?_, integral_eq_zero_of_ae ?_⟩
  · filter_upwards [curlTestVec_value_ae ψw 0, curlTestVec_partialDeriv_ae ψw 0 0,
      curlTestVec_value_ae Φ 0] with x hw0 hdw hv0
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) hw0 hdw) hv0).trans ?_; simp only [↓reduceIte,
      Pi.zero_apply]; by_cases hx : x ∈ tsupport (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ)
    · rw [(poly_near_derivs (hnear x hx)).2.2.2.2.1]; ring
    · rw [hΦ, show fderiv ℝ (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ) x e2_1 = 0 by
        rw [fderiv_of_notMem_tsupport ℝ hx]; simp, neg_zero, mul_zero]
  · filter_upwards [curlTestVec_value_ae ψw 1, curlTestVec_partialDeriv_ae ψw 1 1,
      curlTestVec_value_ae Φ 1] with x hw1 hdw hv1
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) hw1 hdw) hv1).trans ?_; simp only [show (1 : Fin 2)
      ≠ 0 by decide, ↓reduceIte, Pi.zero_apply]; by_cases hx :
      x ∈ tsupport (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ)
    · rw [(poly_near_derivs (hnear x hx)).2.2.2.2.2]; ring
    · rw [hΦ, show fderiv ℝ (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ) x e2_0 = 0 by
        rw [fderiv_of_notMem_tsupport ℝ hx]; simp, mul_zero]

private theorem ballTwo_conv_10 {c : EuclideanSpace ℝ (Fin 2)} (φ_bump : ContDiffBump c)
    (ψw Φ : 𝓓(ballTwo, ℝ)) (hΦ : (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) = φ_bump)
    (hφ_supp : tsupport (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆
      (ballTwo : Set (EuclideanSpace ℝ (Fin 2))))
    (hnear : ∀ x ∈ tsupport (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ),
      (ψw : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 x] fun y ↦ y 0 ^ 3 + y 1 ^ 2) :
    ∫ x in (ballTwo : Set (EuclideanSpace ℝ (Fin 2))),
      W1p.value ((curlTestVec ψw).1 1 : W1p volume ballTwo 2) x *
        w1pPartialDerivL 1 ((curlTestVec ψw).1 0 : W1p volume ballTwo 2) x *
        W1p.value ((curlTestVec Φ).1 0 : W1p volume ballTwo 2) x = 0 := by
  have hae : (fun x ↦ W1p.value ((curlTestVec ψw).1 1 : W1p volume ballTwo 2) x *
        w1pPartialDerivL 1 ((curlTestVec ψw).1 0 : W1p volume ballTwo 2) x *
        W1p.value ((curlTestVec Φ).1 0 : W1p volume ballTwo 2) x) =ᵐ[
        volume.restrict (ballTwo : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ (6 * x 0 ^ 2) * fderiv ℝ (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ) x e2_1 := by
    filter_upwards [curlTestVec_value_ae ψw 1, curlTestVec_partialDeriv_ae ψw 1 0,
      curlTestVec_value_ae Φ 0] with x hw1 hdw hv0
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) hw1 hdw) hv0).trans ?_
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    by_cases hx : x ∈ tsupport (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ)
    · have hd := poly_near_derivs (hnear x hx); rw [hΦ, hd.1, hd.2.2.2.1]; ring
    · rw [hΦ, show fderiv ℝ (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ) x e2_1 = 0 by
        rw [fderiv_of_notMem_tsupport ℝ hx]; simp, neg_zero, mul_zero, mul_zero]
  rw [integral_congr_ae hae, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hφ_supp h))]; simp]
  rw [integral_mul_fderiv_bump_eq φ_bump (fun x ↦ 6 * x 0 ^ 2) (fun _ ↦ 0) e2_1
    ((p2_0.continuous.pow 2).const_mul 6) continuous_const ((p2_0.differentiable.pow 2).const_mul 6)
    fun x ↦ by
      have hfd := (((p2_0.hasFDerivAt (x := x)).pow 2).const_mul 6).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.fderiv
      change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ 6 * p2_0 y ^ 2) x e2_1 = 0
      rw [hfd]; simp [p2_0]]; simp

private theorem ballTwo_conv_01 {c : EuclideanSpace ℝ (Fin 2)} (φ_bump : ContDiffBump c)
    (ψw Φ : 𝓓(ballTwo, ℝ)) (hΦ : (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) = φ_bump)
    (hφ_supp : tsupport (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆
      (ballTwo : Set (EuclideanSpace ℝ (Fin 2))))
    (hnear : ∀ x ∈ tsupport (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ),
      (ψw : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 x] fun y ↦ y 0 ^ 3 + y 1 ^ 2) :
    ∫ x in (ballTwo : Set (EuclideanSpace ℝ (Fin 2))),
      W1p.value ((curlTestVec ψw).1 0 : W1p volume ballTwo 2) x *
        w1pPartialDerivL 0 ((curlTestVec ψw).1 1 : W1p volume ballTwo 2) x *
        W1p.value ((curlTestVec Φ).1 1 : W1p volume ballTwo 2) x =
      ∫ x : EuclideanSpace ℝ (Fin 2), (12 * x 1) * (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
  have hae : (fun x ↦ W1p.value ((curlTestVec ψw).1 0 : W1p volume ballTwo 2) x *
        w1pPartialDerivL 0 ((curlTestVec ψw).1 1 : W1p volume ballTwo 2) x *
        W1p.value ((curlTestVec Φ).1 1 : W1p volume ballTwo 2) x) =ᵐ[
        volume.restrict (ballTwo : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ -(12 * x 0 * x 1) * fderiv ℝ (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ) x e2_0 := by
    filter_upwards [curlTestVec_value_ae ψw 0, curlTestVec_partialDeriv_ae ψw 0 1,
      curlTestVec_value_ae Φ 1] with x hw0 hdw hv1
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) hw0 hdw) hv1).trans ?_
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    by_cases hx : x ∈ tsupport (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ)
    · have hd := poly_near_derivs (hnear x hx); rw [hΦ, hd.2.1, hd.2.2.1]; ring
    · rw [hΦ, show fderiv ℝ (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ) x e2_0 = 0 by
        rw [fderiv_of_notMem_tsupport ℝ hx]; simp, mul_zero, mul_zero]
  rw [integral_congr_ae hae, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hφ_supp h))]; simp]
  rw [integral_mul_fderiv_bump_eq φ_bump (fun x ↦ -(12 * x 0 * x 1)) (fun x ↦ -(12 * x 1)) e2_0
    (((p2_0.continuous.const_mul 12).mul p2_1.continuous).neg) (p2_1.continuous.const_mul 12).neg
    (((p2_0.differentiable.const_mul 12).mul p2_1.differentiable).neg) fun x ↦ by
      have hmul := ((p2_0.hasFDerivAt (x := x)).const_mul (-12)).fun_mul (p2_1.hasFDerivAt (x := x))
      rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(12 * y 0 * y 1)) =
        fun y ↦ -12 * p2_0 y * p2_1 y from funext fun y ↦ by
          simp only [p2_0, p2_1, PiLp.proj_apply]; ring, hmul.fderiv]; simp [p2_0, p2_1]; ring]
  simp_rw [neg_mul, integral_neg, neg_neg]

private theorem ballTwo_conv_total {c : EuclideanSpace ℝ (Fin 2)} (φ_bump : ContDiffBump c)
    (ψw Φ : 𝓓(ballTwo, ℝ)) (hΦ : (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) = φ_bump)
    (hφ_supp : tsupport (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆
      (ballTwo : Set (EuclideanSpace ℝ (Fin 2))))
    (hnear : ∀ x ∈ tsupport (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ),
      (ψw : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 x] fun y ↦ y 0 ^ 3 + y 1 ^ 2) :
    galerkinTemamForm isBounded_ballTwo (by omega) (by omega) (solenoidalH10Submodule ballTwo)
        (curlTestVec ψw) (curlTestVec ψw) (curlTestVec Φ) =
      ∫ x : EuclideanSpace ℝ (Fin 2), (12 * x 1) * (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ) x :=
  galerkinTemamForm_fin2_eq_of_terms isBounded_ballTwo (curlTestVec ψw) (curlTestVec Φ) _
    (ballTwo_conv_00_11 φ_bump ψw Φ hΦ hnear).1 (ballTwo_conv_00_11 φ_bump ψw Φ hΦ hnear).2
    (ballTwo_conv_10 φ_bump ψw Φ hΦ hφ_supp hnear) (ballTwo_conv_01 φ_bump ψw Φ hΦ hφ_supp hnear)

private theorem ballTwo_conv_integral_pos {c : EuclideanSpace ℝ (Fin 2)} (φ_bump : ContDiffBump c)
    (hc1 : c 1 = 1 / 8) (hr : φ_bump.rOut = 1 / 16) :
    0 < ∫ x : EuclideanSpace ℝ (Fin 2), (12 * x 1) * (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
  let g_pos := fun x : EuclideanSpace ℝ (Fin 2) ↦ (12 * x 1) * (φ_bump : _ → ℝ) x
  have hg_nn : ∀ x, 0 ≤ g_pos x := fun x ↦ by
    by_cases hx : x ∈ Metric.ball c (1 / 16)
    · have hcoord : |x 1 - c 1| ≤ ‖x - c‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) 1
      have hlt := (abs_lt.mp (hcoord.trans_lt (Metric.mem_ball.mp hx))).1
      exact mul_nonneg (by linarith) φ_bump.nonneg
    · have hzero : (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
        Function.notMem_support.mp (by rw [φ_bump.support_eq, hr]; exact hx)
      simp [g_pos, hzero]
  have hg_cont : Continuous g_pos := (p2_1.continuous.const_mul 12).mul φ_bump.continuous
  have hg_ne : g_pos c ≠ 0 := by
    have h1 : (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ) c = 1 :=
      φ_bump.one_of_mem_closedBall (Metric.mem_closedBall_self φ_bump.rIn_pos.le)
    dsimp only [g_pos]; rw [h1, hc1]; norm_num
  exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hg_cont
    (hg_cont.integrable_of_hasCompactSupport φ_bump.hasCompactSupport.mul_left) hg_nn hg_ne

/-- Smooth stream-function witness on `ballTwo`: there exist test functions
$\psi_w, \Phi \in \mathcal{D}(B(0, 1), \mathbb{R})$ whose solenoidal curls satisfy
$b^*(\mathrm{curl}\,\psi_w, \mathrm{curl}\,\psi_w, \mathrm{curl}\,\Phi) > 0$. -/
theorem exists_curlTestVec_ballTwo_temam_pos :
    ∃ (ψw Φ : 𝓓(ballTwo, ℝ)), 0 < galerkinTemamForm isBounded_ballTwo
      (by omega) (by omega) (solenoidalH10Submodule ballTwo)
      (curlTestVec ψw) (curlTestVec ψw) (curlTestVec Φ) := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let c : EuclideanSpace ℝ (Fin 2) := (1 / 8 : ℝ) • EuclideanSpace.single 1 1
  let φ_bump : ContDiffBump c := ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩
  have hψw_supp : tsupport (fun x ↦ χ x * (x 0 ^ 3 + x 1 ^ 2)) ⊆
      (ballTwo : Set (EuclideanSpace ℝ (Fin 2))) := (tsupport_mul_subset_left (f :=
      (χ : EuclideanSpace ℝ (Fin 2) → ℝ)) (g := fun x ↦ x 0 ^ 3 + x 1 ^ 2)).trans <| by
    rw [χ.tsupport_eq]; exact fun x hx ↦
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by norm_num))
  have hφ_sub_ball : tsupport (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) χ.rIn := by
    rw [φ_bump.tsupport_eq]; intro x hx; have hxc : ‖x - c‖ ≤ 1 / 16 := Metric.mem_closedBall.mp hx
    have hc_norm : ‖c‖ = 1 / 8 := by dsimp only [c]; rw [norm_smul,
      Real.norm_of_nonneg (by norm_num), (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 1, mul_one]
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_le_norm_add_norm_sub' x c).trans_lt (by change _ < 1 / 4; linarith)
  let ψw : 𝓓(ballTwo, ℝ) := ⟨fun x ↦ χ x * (x 0 ^ 3 + x 1 ^ 2), χ.contDiff.mul
    ((p2_0.contDiff.pow 3).add (p2_1.contDiff.pow 2)), χ.hasCompactSupport.mul_right, hψw_supp⟩
  have hφ_supp := hφ_sub_ball.trans (Metric.ball_subset_ball (by change (1 / 4 : ℝ) ≤ 1; norm_num))
  let Φ : 𝓓(ballTwo, ℝ) := ⟨φ_bump, φ_bump.contDiff, φ_bump.hasCompactSupport, hφ_supp⟩
  have hnear : ∀ x ∈ tsupport (φ_bump : EuclideanSpace ℝ (Fin 2) → ℝ),
      (ψw : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 x] fun y ↦ y 0 ^ 3 + y 1 ^ 2 := fun x hx ↦ by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (hφ_sub_ball hx)] with y hy
    have hy1 : χ y = 1 := hy; change χ y * (y 0 ^ 3 + y 1 ^ 2) = _; rw [hy1, one_mul]
  refine ⟨ψw, Φ, ?_⟩
  rw [ballTwo_conv_total φ_bump ψw Φ rfl hφ_supp hnear]
  exact ballTwo_conv_integral_pos φ_bump (by simp [c]) rfl

/-- Constructive non-vanishing nonlinear witness on `ballTwo`: there exist solenoidal fields
$w, v \in V(B(0, 1))$ with strictly positive Temam convection $b^*(w, w, v) > 0$. -/
theorem exists_solenoidal_ballTwo_temam_pos :
    ∃ (w v : solenoidalH10Submodule ballTwo), 0 < galerkinTemamForm isBounded_ballTwo
      (by omega) (by omega) (solenoidalH10Submodule ballTwo) w w v :=
  exists_curlTestVec_ballTwo_temam_pos.elim fun ψw h ↦ h.elim fun Φ hpos ↦
    ⟨curlTestVec ψw, curlTestVec Φ, hpos⟩

/-- Nonzero solenoidal velocity witness on `ballTwo`. -/
theorem nontrivial_solenoidal_ballTwo : ∃ u : solenoidalH10Submodule ballTwo, u ≠ 0 :=
  exists_solenoidal_ballTwo_temam_pos.elim fun w hw ↦ hw.elim fun _ hpos ↦ ⟨w, fun hw0 ↦ by
    rw [hw0, galerkinTemamForm_apply, Submodule.coe_zero, map_zero] at hpos
    exact lt_irrefl 0 hpos⟩

end AnalyticalTest

/-! ### 2D Stream-Function Dilation Scaling on `ballTwo` -/

section CurlDilation

private theorem eq_of_sq_eq_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := (sq_eq_sq₀ ha hb).mp h
private theorem piLp2_piLp2_norm_sq {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup X] (G : PiLp 2 (fun _ : ι ↦ PiLp 2 (fun _ : κ ↦ X))) :
    ‖G‖ ^ 2 = ∑ i : ι, ∑ j : κ, ‖G i j‖ ^ 2 :=
  (PiLp.norm_sq_eq_of_L2 _ G).trans <|
    Finset.sum_congr rfl fun i _ ↦ PiLp.norm_sq_eq_of_L2 (fun _ : κ ↦ X) (G i)
private theorem mapsTo_smul_ballTwo {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    MapsTo (fun x : EuclideanSpace ℝ (Fin 2) ↦ r • x) ballTwo ballTwo := fun x hx ↦ by
  rw [coe_ballTwo, Metric.mem_ball, dist_zero_right] at hx ⊢
  rw [norm_smul, Real.norm_of_nonneg hr0.le]; nlinarith [norm_nonneg x]

private theorem toReal_eLpNorm_dilate_two {r : ℝ} (hr0 : 0 < r) {c : ℝ} (hc : 0 ≤ c)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (eLpNorm (fun x : EuclideanSpace ℝ (Fin 2) ↦ c * g (r⁻¹ • x)) 2 volume).toReal =
      c * r * (eLpNorm g 2 volume).toReal := by
  change (eLpNorm (c • fun x : EuclideanSpace ℝ (Fin 2) ↦ g (r⁻¹ • x)) 2 volume).toReal = _
  rw [eLpNorm_const_smul, MeasureTheory.Measure.eLpNorm_comp_inv_smul volume g hr0.ne' 2,
    finrank_euclideanSpace_fin, Nat.cast_ofNat, ENNReal.toReal_ofNat, div_self two_ne_zero,
    Real.rpow_one, abs_of_pos hr0, Real.eNorm_eq_ofReal hc, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hr0.le, mul_assoc]

private def curlValRep (φ : 𝓓(ballTwo, ℝ)) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then -(fderiv ℝ (φ : _ → ℝ) x e2_1) else fderiv ℝ (φ : _ → ℝ) x e2_0
private def curlPdRep (φ : 𝓓(ballTwo, ℝ)) (j i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then -(fderiv ℝ (fun y ↦ fderiv ℝ (φ : _ → ℝ) y e2_1) x (EuclideanSpace.single j 1))
  else fderiv ℝ (fun y ↦ fderiv ℝ (φ : _ → ℝ) y e2_0) x (EuclideanSpace.single j 1)

private theorem lp_restrict_norm_eq_of_ae (φ : 𝓓(ballTwo, ℝ))
    {u : Lp ℝ 2 (volume.restrict (ballTwo : Set (EuclideanSpace ℝ (Fin 2))))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hae : ∀ᵐ x ∂volume.restrict (ballTwo : Set (EuclideanSpace ℝ (Fin 2))), u x = f x)
    (hcont : Continuous f) (hzero : ∀ x, x ∉ tsupport (φ : _ → ℝ) → f x = 0) :
    ‖u‖ = (eLpNorm f 2 volume).toReal := by
  have hsupp : Function.support f ⊆ (ballTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun x hx ↦ by by_contra hn; exact hx (hzero x fun hm ↦ hn (φ.tsupport_subset hm))
  rw [Lp.norm_def, eLpNorm_congr_ae hae]
  exact congrArg ENNReal.toReal
    (eLpNorm_restrict_eq_of_support_subset hcont.aestronglyMeasurable hsupp)

private theorem norm_value_curlTestVec_eq (φ : 𝓓(ballTwo, ℝ)) (i : Fin 2) :
    ‖W1p.value ((curlTestVec φ).1 i : W1p volume ballTwo 2)‖ =
      (eLpNorm (curlValRep φ i) 2 volume).toReal :=
  lp_restrict_norm_eq_of_ae φ (curlTestVec_value_ae φ i)
    (by unfold curlValRep; split_ifs
        · exact ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).neg
        · exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
    fun x ht ↦ by unfold curlValRep; rw [fderiv_of_notMem_tsupport ℝ ht]; split_ifs <;> simp

private theorem norm_partialDeriv_curlTestVec_eq (φ : 𝓓(ballTwo, ℝ)) (j i : Fin 2) :
    ‖w1pPartialDerivL j ((curlTestVec φ).1 i : W1p volume ballTwo 2)‖ =
      (eLpNorm (curlPdRep φ j i) 2 volume).toReal := by
  have hsm (e : EuclideanSpace ℝ (Fin 2)) :
      ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y e) :=
    (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  refine lp_restrict_norm_eq_of_ae φ (curlTestVec_partialDeriv_ae φ j i)
    (by unfold curlPdRep; split_ifs
        · exact (((hsm _).continuous_fderiv (by simp)).clm_apply continuous_const).neg
        · exact ((hsm _).continuous_fderiv (by simp)).clm_apply continuous_const) fun x ht ↦ ?_
  have hn (e : EuclideanSpace ℝ (Fin 2)) : x ∉ tsupport (fun y ↦ fderiv ℝ (φ : _ → ℝ) y e) :=
    fun hm ↦ ht (closure_minimal (fun z hz ↦ by
      by_contra hzf; exact hz (by dsimp only; rw [fderiv_of_notMem_tsupport ℝ hzf]; simp))
      isClosed_closure hm)
  unfold curlPdRep; split_ifs <;>
    [rw [fderiv_of_notMem_tsupport ℝ (hn _)]; rw [fderiv_of_notMem_tsupport ℝ (hn _)]] <;> simp

private theorem curlValRep_dilate {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (ψ : 𝓓(ballTwo, ℝ))
    (i : Fin 2) : curlValRep (dilateTestFunction hr0.ne' (mapsTo_smul_ballTwo hr0 hr1) ψ) i =
      fun x ↦ r⁻¹ * curlValRep ψ i (r⁻¹ • x) := by
  ext x; unfold curlValRep; rw [fderiv_dilateTestFunction]; split_ifs <;> simp [smul_eq_mul]

private theorem curlPdRep_dilate {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (ψ : 𝓓(ballTwo, ℝ))
    (j i : Fin 2) : curlPdRep (dilateTestFunction hr0.ne' (mapsTo_smul_ballTwo hr0 hr1) ψ) j i =
      fun x ↦ (r⁻¹ * r⁻¹) * curlPdRep ψ j i (r⁻¹ • x) := by
  ext x; unfold curlPdRep
  have h1 (e : EuclideanSpace ℝ (Fin 2)) :
      (fun y ↦ fderiv ℝ (dilateTestFunction hr0.ne' (mapsTo_smul_ballTwo hr0 hr1) ψ : _ → ℝ) y e) =
        fun y ↦ r⁻¹ • (fun z ↦ fderiv ℝ (ψ : _ → ℝ) z e) (r⁻¹ • y) := by
    ext y; rw [fderiv_dilateTestFunction, smul_apply]
  have hdiff (e z : EuclideanSpace ℝ (Fin 2)) :
      DifferentiableAt ℝ (fun w ↦ fderiv ℝ (ψ : _ → ℝ) w e) z :=
    ((ψ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const).differentiable one_ne_zero z
  have h2 (e : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (fun y ↦ r⁻¹ • (fun z ↦ fderiv ℝ (ψ : _ → ℝ) z e) (r⁻¹ • y)) x =
        (r⁻¹ * r⁻¹) • fderiv ℝ (fun z ↦ fderiv ℝ (ψ : _ → ℝ) z e) (r⁻¹ • x) :=
    (((hdiff e (r⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul r⁻¹)).const_smul r⁻¹).fderiv.trans
        (by ext v; simp [smul_eq_mul]; ring)
  split_ifs <;> [rw [h1, h2]; rw [h1, h2]] <;> simp [smul_eq_mul]

private theorem norm_sobolevH10VecValueL_curlTestVec_sq (φ : 𝓓(ballTwo, ℝ)) :
    ‖sobolevH10VecValueL (curlTestVec φ).1‖ ^ 2 =
      ∑ i : Fin 2, (eLpNorm (curlValRep φ i) 2 volume).toReal ^ 2 :=
  (norm_sobolevH10VecValueL_sq_eq (curlTestVec φ).1).trans
    (Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (norm_value_curlTestVec_eq φ i))
private theorem norm_sobolevH10VecGradL_curlTestVec_sq (φ : 𝓓(ballTwo, ℝ)) :
    ‖sobolevH10VecGradL (curlTestVec φ).1‖ ^ 2 =
      ∑ i : Fin 2, ∑ j : Fin 2, (eLpNorm (curlPdRep φ j i) 2 volume).toReal ^ 2 :=
  (piLp2_piLp2_norm_sq (sobolevH10VecGradL (curlTestVec φ).1)).trans <|
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      congrArg (· ^ 2) ((congrArg norm (sobolevH10VecGradL_apply (curlTestVec φ).1 i j)).trans
        (norm_partialDeriv_curlTestVec_eq φ j i))

private theorem formNorm_velocityL2_of_val_dilate {r : ℝ} (hr0 : 0 < r) (Ψ ψ : 𝓓(ballTwo, ℝ))
    (hval : ∀ i, curlValRep Ψ i = fun x ↦ r⁻¹ * curlValRep ψ i (r⁻¹ • x)) :
    formNorm (velocityL2Form ballTwo) (curlTestVec Ψ).1 =
      formNorm (velocityL2Form ballTwo) (curlTestVec ψ).1 :=
  (formNorm_velocityL2Form_eq (curlTestVec Ψ).1).trans <|
    (eq_of_sq_eq_sq_nonneg (norm_nonneg _) (norm_nonneg _) <|
      (norm_sobolevH10VecValueL_curlTestVec_sq Ψ).trans <|
        (Finset.sum_congr rfl fun i _ ↦ by
          rw [hval i, toReal_eLpNorm_dilate_two hr0 (inv_nonneg.mpr hr0.le),
            inv_mul_cancel₀ hr0.ne', one_mul]).trans
          (norm_sobolevH10VecValueL_curlTestVec_sq ψ).symm).trans
      (formNorm_velocityL2Form_eq (curlTestVec ψ).1).symm

private theorem formNorm_velocityGrad_of_pd_dilate {r : ℝ} (hr0 : 0 < r) (Ψ ψ : 𝓓(ballTwo, ℝ))
    (hpd : ∀ j i, curlPdRep Ψ j i = fun x ↦ (r⁻¹ * r⁻¹) * curlPdRep ψ j i (r⁻¹ • x)) :
    formNorm (velocityGradForm ballTwo) (curlTestVec Ψ).1 =
      r⁻¹ * formNorm (velocityGradForm ballTwo) (curlTestVec ψ).1 :=
  (formNorm_velocityGradForm_eq (curlTestVec Ψ).1).trans <|
    (eq_of_sq_eq_sq_nonneg (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hr0.le) (norm_nonneg _)) <|
      (norm_sobolevH10VecGradL_curlTestVec_sq Ψ).trans <|
        ((Finset.sum_congr rfl fun i _ ↦ (Finset.sum_congr rfl fun j _ ↦ by
          rw [hpd j i, toReal_eLpNorm_dilate_two hr0 (by positivity), mul_assoc r⁻¹ r⁻¹ r,
            inv_mul_cancel₀ hr0.ne', mul_one, mul_pow]).trans
            (Finset.mul_sum _ _ (r⁻¹ ^ 2)).symm).trans
          (Finset.mul_sum _ _ (r⁻¹ ^ 2)).symm).trans <|
          (congrArg (r⁻¹ ^ 2 * ·) (norm_sobolevH10VecGradL_curlTestVec_sq ψ).symm).trans
            (mul_pow r⁻¹ _ 2).symm).trans
      (congrArg (r⁻¹ * ·) (formNorm_velocityGradForm_eq (curlTestVec ψ).1).symm)

/-- Stream-function concentration scaling on `ballTwo`: for $\psi \in \mathcal{D}(B(0, 1),
\mathbb{R})$ and $0 < r \le 1$, there exists a dilated solenoidal curl field $u_r \in V(B(0, 1))$
preserving the $L^2$ velocity norm while scaling the $H^1_0$ gradient norm by $r^{-1}$. -/
theorem exists_curlTestVec_dilate_ballTwo (ψ : 𝓓(ballTwo, ℝ)) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) : ∃ u_r : solenoidalH10Submodule ballTwo,
      formNorm (velocityL2Form ballTwo) u_r.1 =
        formNorm (velocityL2Form ballTwo) (curlTestVec ψ).1 ∧
      formNorm (velocityGradForm ballTwo) u_r.1 =
        r⁻¹ * formNorm (velocityGradForm ballTwo) (curlTestVec ψ).1 :=
  ⟨curlTestVec (dilateTestFunction hr0.ne' (mapsTo_smul_ballTwo hr0 hr1) ψ),
    formNorm_velocityL2_of_val_dilate hr0 _ ψ (curlValRep_dilate hr0 hr1 ψ),
    formNorm_velocityGrad_of_pd_dilate hr0 _ ψ (curlPdRep_dilate hr0 hr1 ψ)⟩

end CurlDilation

end Papers.arxiv_2402_12304
