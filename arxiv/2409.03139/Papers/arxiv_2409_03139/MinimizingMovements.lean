module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliott Ginder, Karel Svadlenka, Takuma
   Muramatsu, "Approximation and application of minimizing movements for surface PDE",
   arXiv:2409.03139 (v1), https://arxiv.org/abs/2409.03139v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2409_03139.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Minimizing Movements, Euler–Lagrange Equations, and Discrete Narrow-Band Schemes

Variational derivation of implicit Closest Point Method minimizing movement (CPM-MM) schemes for
surface heat and wave equations, narrow-band stencil containment, and 3D discrete narrow-band MM
functionals with strict convexity and unique global minimizers, under standard Lean axioms.

## Main declarations

- `flatHeatMMFunctional`, `flatWaveMMFunctional`, `cpmHeatMMFunctional_id`, `cpmWaveMMFunctional_id`
- `hasDerivAt_cpmHeatMMFunctional`, `hasDerivAt_cpmWaveMMFunctional`,
  `firstVariation_cpmHeatMMFunctional_zero`, `firstVariation_cpmWaveMMFunctional_zero`
- `cpmHeatMM_eulerLagrange`, `cpmWaveMM_eulerLagrange`, `cpmHeatMM_le_of_eulerLagrange`,
  `cpmWaveMM_le_of_eulerLagrange`, `sphereHeatSol_eulerLagrange_and_minimizes`
- `dist_closestPoint_le_cpmBandwidth`, `twoDim_linear_cpmBandwidth_bounds`
- `gridPoint`, `cartesianGrid`, `discreteBand`, `bandCharFun`, `discreteCentralGrad`,
  `discreteBandBoundary`, `extendedDiscreteBand`, `discreteInitialExt`, `discreteWaveGhost`
- `discreteHeatMMFunctional`, `discreteWaveMMFunctional`,
  `strictConvexOn_discreteHeatMMFunctional`, `strictConvexOn_discreteWaveMMFunctional`,
  `discreteHeatMMFunctional_isMin_iff`, `discreteWaveMMFunctional_isMin_iff`,
  `exists_unique_minimizer_discreteHeatMMFunctional`,
  `exists_unique_minimizer_discreteWaveMMFunctional`

## Source correspondence

All declarations correspond to `arXiv:2409.03139v1` (`main.tex`):
- Flat MM functionals `\label{mmheat_flat}`, `\label{mmwave_flat}` (`main.tex:178-186`).
- Continuous CPM-MM variations and Euler–Lagrange `\label{mmheat1}`–`\label{ELwave}` (`284-366`).
- Narrow-band radius `\label{lambda}` (`main.tex:421-432`).
- Discrete narrow-band schemes `\label{get_dxdydz}`–`\label{functional2}` (`main.tex:378-549`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2409_03139

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace Laplacian Topology

/-! ### Flat Euclidean minimizing-movement functionals -/

section FlatMMFunctionals

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [MeasurableSpace F]

/-- Flat Euclidean minimizing-movement functional for one implicit step of the heat equation. -/
def flatHeatMMFunctional (Ω : Set F) (h α : ℝ) (uPrev u : F → ℝ)
    (μ : Measure F := by volume_tac) : ℝ :=
  ∫ x in Ω, ((u x - uPrev x) ^ 2 / (2 * h) + α * ‖∇ u x‖ ^ 2 / 2) ∂μ

theorem flatHeatMMFunctional_def (Ω : Set F) (h α : ℝ) (uPrev u : F → ℝ) (μ : Measure F) :
    flatHeatMMFunctional Ω h α uPrev u μ =
      ∫ x in Ω, ((u x - uPrev x) ^ 2 / (2 * h) + α * ‖∇ u x‖ ^ 2 / 2) ∂μ := by rfl

/-- When `c = id`, `cpmHeatMMFunctional` reduces to `flatHeatMMFunctional`. -/
@[simp] theorem cpmHeatMMFunctional_id (Ω : Set F) (h α : ℝ) (uPrev u : F → ℝ) (μ : Measure F) :
    cpmHeatMMFunctional Ω id h α uPrev u μ = flatHeatMMFunctional Ω h α uPrev u μ := by
  rw [cpmHeatMMFunctional_def, flatHeatMMFunctional_def]; rfl

/-- Flat Euclidean minimizing-movement functional for one implicit step of the wave equation. -/
def flatWaveMMFunctional (Ω : Set F) (h α : ℝ) (uCurr uPrev u : F → ℝ)
    (μ : Measure F := by volume_tac) : ℝ :=
  ∫ x in Ω, ((u x - 2 * uCurr x + uPrev x) ^ 2 / (2 * h ^ 2) + α * ‖∇ u x‖ ^ 2 / 2) ∂μ

theorem flatWaveMMFunctional_def (Ω : Set F) (h α : ℝ) (uCurr uPrev u : F → ℝ) (μ : Measure F) :
    flatWaveMMFunctional Ω h α uCurr uPrev u μ =
      ∫ x in Ω, ((u x - 2 * uCurr x + uPrev x) ^ 2 / (2 * h ^ 2) + α * ‖∇ u x‖ ^ 2 / 2) ∂μ := by rfl

/-- When `c = id`, `cpmWaveMMFunctional` reduces to `flatWaveMMFunctional`. -/
@[simp] theorem cpmWaveMMFunctional_id (Ω : Set F) (h α : ℝ) (uCurr uPrev u : F → ℝ)
    (μ : Measure F) :
    cpmWaveMMFunctional Ω id h α uCurr uPrev u μ = flatWaveMMFunctional Ω h α uCurr uPrev u μ := by
  rw [cpmWaveMMFunctional_def, flatWaveMMFunctional_def]; rfl

private lemma cpmWaveMMFunctional_eq_cpmHeatMMFunctional (Ω : Set F) (c : F → F) (h α : ℝ)
    (u_n u_prev u : F → ℝ) (μ : Measure F) :
    cpmWaveMMFunctional Ω c h α u_n u_prev u μ =
      cpmHeatMMFunctional Ω c (h ^ 2) α (fun y ↦ 2 * u_n y - u_prev y) u μ := by
  rw [cpmWaveMMFunctional_def, cpmHeatMMFunctional_def]; congr with x; ring_nf

private lemma integrableOn_wave {Ω : Set F} (hΩ : MeasurableSet Ω) {c : F → F} {h α : ℝ}
    {u_n u_prev u : F → ℝ} {μ : Measure F} (hint : IntegrableOn
      (fun x ↦ (u x - 2 * u_n (c x) + u_prev (c x)) ^ 2 / (2 * h ^ 2) + α * ‖∇ u x‖ ^ 2 / 2) Ω μ) :
    IntegrableOn (fun x ↦
      (u x - (2 * u_n (c x) - u_prev (c x))) ^ 2 / (2 * h ^ 2) + α * ‖∇ u x‖ ^ 2 / 2) Ω μ :=
  hint.congr_fun (fun _ _ ↦ by ring) hΩ

end FlatMMFunctionals

/-! ### Variational derivation of implicit CPM-MM Euler–Lagrange equations -/

section VariationalHelpers

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma gradient_add_smul_on_open {Ω : Set F} (hΩ : IsOpen Ω) {u φ : F → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) (hφ : ContDiff ℝ 1 φ) (t : ℝ) {x : F} (hx : x ∈ Ω) :
    ∇ (u + t • φ) x = ∇ u x + t • ∇ φ x := by
  have hu_d := (hu.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
  rw [TauCeti.gradient_add hu_d ((hφ.differentiable one_ne_zero x).const_smul t),
    TauCeti.gradient_const_smul]
  simp only [conj_trivial]

end VariationalHelpers

section VariationalDerivation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure]

private lemma integrableOn_fidVar {Ω : Set F} (hΩ : IsOpen Ω) {c : F → F} {h : ℝ}
    {u_n u φ : F → ℝ} (hu : ContDiffOn ℝ 1 u Ω) (hun : LocallyIntegrableOn (u_n ∘ c) Ω μ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    IntegrableOn (fun x ↦ ((u x - u_n (c x)) / h) * φ x) Ω μ := by
  have hu_loc : LocallyIntegrableOn u Ω μ := hu.continuousOn.locallyIntegrableOn hΩ.measurableSet
  have h1 := hu_loc.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc hφs
  have h2 := hun.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc hφs
  rw [show (fun x ↦ ((u x - u_n (c x)) / h) * φ x) =
    fun x ↦ h⁻¹ * (φ x • u x - φ x • (u_n ∘ c) x) by
      ext x; simp only [Function.comp_apply, smul_eq_mul]; ring]
  exact ((h1.sub h2).const_mul h⁻¹).integrableOn

private lemma integrableOn_gradInner {Ω : Set F} (hΩ : IsOpen Ω) {u φ : F → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) : IntegrableOn (fun x ↦ ⟪∇ u x, ∇ φ x⟫_ℝ) Ω μ := by
  have hgu : ContinuousOn (∇ u) Ω :=
    (toDual ℝ F).symm.continuous.comp_continuousOn (hu.continuousOn_fderiv_of_isOpen hΩ le_rfl)
  exact (((hgu.inner (hφ.continuous_gradient one_ne_zero).continuousOn).mono
    hφs).integrableOn_compact hφc).integrable_of_forall_notMem_eq_zero
      (fun x hx ↦ by simp [TauCeti.gradient_of_notMem_tsupport hx]) |>.integrableOn

private lemma integrableOn_quadVar {Ω : Set F} {h α : ℝ} {φ : F → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    IntegrableOn (fun x ↦ φ x ^ 2 / h + α * ‖∇ φ x‖ ^ 2) Ω μ :=
  ((((hφ.continuous.pow 2).div_const h).add
    (continuous_const.mul ((hφ.continuous_gradient one_ne_zero).norm.pow
      2))).integrable_of_hasCompactSupport
    (hφc.mono_of_forall_gradient fun x hx hgx ↦ by simp [hx, hgx])).integrableOn

private lemma cpmHeatMMFunctional_add_smul {Ω : Set F} (hΩ : IsOpen Ω) {c : F → F} {h α : ℝ}
    (hh : h ≠ 0) {u_n u φ : F → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (hun : LocallyIntegrableOn (u_n ∘ c) Ω μ)
    (hint : IntegrableOn (fun x ↦ (u x - u_n (c x)) ^ 2 / (2 * h) + α * ‖∇ u x‖ ^ 2 / 2) Ω μ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) (t : ℝ) :
    cpmHeatMMFunctional Ω c h α u_n (u + t • φ) μ =
      cpmHeatMMFunctional Ω c h α u_n u μ +
        t * (∫ x in Ω, (((u x - u_n (c x)) / h) * φ x + α * ⟪∇ u x, ∇ φ x⟫_ℝ) ∂μ) +
        (t ^ 2 / 2) * ∫ x in Ω, (φ x ^ 2 / h + α * ‖∇ φ x‖ ^ 2) ∂μ := by
  have hL : IntegrableOn (fun x ↦ ((u x - u_n (c x)) / h) * φ x + α * ⟪∇ u x, ∇ φ x⟫_ℝ) Ω μ :=
    (integrableOn_fidVar hΩ hu hun hφ hφc hφs).add
      ((integrableOn_gradInner hΩ hu hφ hφc hφs).const_mul α)
  have hQ : IntegrableOn (fun x ↦ φ x ^ 2 / h + α * ‖∇ φ x‖ ^ 2) Ω μ := integrableOn_quadVar hφ hφc
  have hLQ : IntegrableOn
      (fun x ↦ t * (((u x - u_n (c x)) / h) * φ x + α * ⟪∇ u x, ∇ φ x⟫_ℝ) +
        (t ^ 2 / 2) * (φ x ^ 2 / h + α * ‖∇ φ x‖ ^ 2)) Ω μ :=
    (hL.const_mul t).add (hQ.const_mul (t ^ 2 / 2))
  have hpt : ∀ x ∈ Ω, (((u + t • φ) x - u_n (c x)) ^ 2 / (2 * h) + α * ‖∇ (u + t • φ) x‖ ^ 2 / 2) =
      ((u x - u_n (c x)) ^ 2 / (2 * h) + α * ‖∇ u x‖ ^ 2 / 2) +
        (t * (((u x - u_n (c x)) / h) * φ x + α * ⟪∇ u x, ∇ φ x⟫_ℝ) +
          (t ^ 2 / 2) * (φ x ^ 2 / h + α * ‖∇ φ x‖ ^ 2)) := fun x hx ↦ by
    rw [gradient_add_smul_on_open hΩ hu hφ t hx, @norm_add_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
  rw [cpmHeatMMFunctional_def, cpmHeatMMFunctional_def, setIntegral_congr_fun hΩ.measurableSet hpt,
    integral_add hint hLQ, integral_add (hL.const_mul t) (hQ.const_mul (t ^ 2 / 2)),
    integral_const_mul, integral_const_mul, add_assoc]

private lemma setIntegral_linearVar_eq_laplacian {Ω : Set F} (hΩ : IsOpen Ω) {c : F → F}
    {h α : ℝ} {u_n u φ : F → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hun : LocallyIntegrableOn (u_n ∘ c) Ω μ) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    ∫ x in Ω, (((u x - u_n (c x)) / h) * φ x + α * ⟪∇ u x, ∇ φ x⟫_ℝ) ∂μ =
      ∫ x in Ω, ((u x - u_n (c x)) / h - α * Δ u x) * φ x ∂μ := by
  obtain ⟨g, hg, -, -, -, hgu⟩ :=
    hu.exists_contDiff_eventuallyEq_on_isCompact (n := (2 : ℕ∞)) hφc hΩ hφs
  have hgrad_ibp : ∫ x in Ω, ⟪∇ u x, ∇ φ x⟫_ℝ ∂μ = -∫ x in Ω, Δ u x * φ x ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [TauCeti.gradient_of_notMem_tsupport fun m ↦ hx (hφs m)],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun m ↦ hx (hφs m)],
      show (fun x ↦ ⟪∇ u x, ∇ φ x⟫_ℝ) = fun x ↦ ⟪∇ g x, ∇ φ x⟫_ℝ by
        ext x; by_cases hx : x ∈ tsupport φ
        · simp [gradient, (hgu x hx).fderiv_eq]
        · simp [TauCeti.gradient_of_notMem_tsupport hx],
      show (fun x ↦ Δ u x * φ x) = fun x ↦ φ x * Δ g x by
        ext x; by_cases hx : x ∈ tsupport φ
        · rw [(laplacian_congr_nhds (hgu x hx)).eq_of_nhds, mul_comm]
        · simp [image_eq_zero_of_notMem_tsupport hx]]
    exact TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian hg hφ hφc
  have hu1 : ContDiffOn ℝ 1 u Ω := hu.of_le (by norm_num)
  have hfid := integrableOn_fidVar (μ := μ) (h := h) hΩ hu1 hun hφ hφc hφs
  have hgrad := integrableOn_gradInner (μ := μ) hΩ hu1 hφ hφc hφs
  have hlap : IntegrableOn (fun x ↦ Δ u x * φ x) Ω μ :=
    ((((hu.continuousOn_laplacian hΩ).mul hφ.continuous.continuousOn).mono
      hφs).integrableOn_compact hφc).integrable_of_forall_notMem_eq_zero
        (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]) |>.integrableOn
  rw [integral_add hfid (hgrad.const_mul α), integral_const_mul, hgrad_ibp]
  have hsub : ∫ x in Ω, ((u x - u_n (c x)) / h - α * Δ u x) * φ x ∂μ =
      (∫ x in Ω, ((u x - u_n (c x)) / h) * φ x ∂μ) - α * ∫ x in Ω, Δ u x * φ x ∂μ := by
    simp_rw [sub_mul, mul_assoc]; rw [integral_sub hfid (hlap.const_mul α), integral_const_mul]
  linarith

/-- Exact first-variation formula for `cpmHeatMMFunctional` along any compactly supported smooth
perturbation `φ` supported in `Ω` at an arbitrary step amplitude `ε : ℝ`. -/
theorem hasDerivAt_cpmHeatMMFunctional {Ω : Set F} (hΩ : IsOpen Ω) {c : F → F} {h α : ℝ}
    (hh : h ≠ 0) {u_n u φ : F → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (hun : LocallyIntegrableOn (u_n ∘ c) Ω μ)
    (hint : IntegrableOn (fun x ↦ (u x - u_n (c x)) ^ 2 / (2 * h) + α * ‖∇ u x‖ ^ 2 / 2) Ω μ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) (ε : ℝ) :
    HasDerivAt (fun t ↦ cpmHeatMMFunctional Ω c h α u_n (u + t • φ) μ)
      (∫ x in Ω, (((u x + ε * φ x - u_n (c x)) / h) * φ x + α * ⟪∇ (u + ε • φ) x, ∇ φ x⟫_ℝ) ∂μ)
      ε := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  set C₀ := cpmHeatMMFunctional Ω c h α u_n u μ
  set C₁ := ∫ x in Ω, (((u x - u_n (c x)) / h) * φ x + α * ⟪∇ u x, ∇ φ x⟫_ℝ) ∂μ
  set C₂ := ∫ x in Ω, (φ x ^ 2 / h + α * ‖∇ φ x‖ ^ 2) ∂μ
  rw [show (fun t ↦ cpmHeatMMFunctional Ω c h α u_n (u + t • φ) μ) =
      fun t ↦ C₀ + t * C₁ + (t ^ 2 / 2) * C₂ from
    funext fun t ↦ cpmHeatMMFunctional_add_smul hΩ hh hu hun hint hφ1 hφc hφs t]
  refine ((((hasDerivAt_id ε).mul_const C₁).const_add C₀).add
    (((hasDerivAt_pow 2 ε).div_const 2).mul_const C₂)).congr_deriv ?_
  have hL : IntegrableOn (fun x ↦ ((u x - u_n (c x)) / h) * φ x + α * ⟪∇ u x, ∇ φ x⟫_ℝ) Ω μ :=
    (integrableOn_fidVar hΩ hu hun hφ1 hφc hφs).add
      ((integrableOn_gradInner hΩ hu hφ1 hφc hφs).const_mul α)
  have hQ : IntegrableOn (fun x ↦ φ x ^ 2 / h + α * ‖∇ φ x‖ ^ 2) Ω μ := integrableOn_quadVar hφ1 hφc
  have hpt : ∀ x ∈ Ω, (((u x + ε * φ x - u_n (c x)) / h) * φ x + α * ⟪∇ (u + ε • φ) x, ∇ φ x⟫_ℝ) =
      (((u x - u_n (c x)) / h) * φ x + α * ⟪∇ u x, ∇ φ x⟫_ℝ) +
        ε * (φ x ^ 2 / h + α * ‖∇ φ x‖ ^ 2) := fun x hx ↦ by
    rw [gradient_add_smul_on_open hΩ hu hφ1 ε hx, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; ring
  rw [setIntegral_congr_fun hΩ.measurableSet hpt, integral_add hL (hQ.const_mul ε),
    integral_const_mul]
  ring

/-- Exact first-variation formula for `cpmWaveMMFunctional` along any compactly supported smooth
perturbation `φ` supported in `Ω` at an arbitrary step amplitude `ε : ℝ`. -/
theorem hasDerivAt_cpmWaveMMFunctional {Ω : Set F} (hΩ : IsOpen Ω) {c : F → F} {h α : ℝ}
    (hh : h ≠ 0) {u_n u_prev u φ : F → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (hun : LocallyIntegrableOn (u_n ∘ c) Ω μ) (huprev : LocallyIntegrableOn (u_prev ∘ c) Ω μ)
    (hint : IntegrableOn
      (fun x ↦ (u x - 2 * u_n (c x) + u_prev (c x)) ^ 2 / (2 * h ^ 2) + α * ‖∇ u x‖ ^ 2 / 2) Ω μ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) (ε : ℝ) :
    HasDerivAt (fun t ↦ cpmWaveMMFunctional Ω c h α u_n u_prev (u + t • φ) μ)
      (∫ x in Ω, (((u x + ε * φ x - 2 * u_n (c x) + u_prev (c x)) / h ^ 2) * φ x +
        α * ⟪∇ (u + ε • φ) x, ∇ φ x⟫_ℝ) ∂μ) ε := by
  have hun' : LocallyIntegrableOn ((fun y ↦ 2 * u_n y - u_prev y) ∘ c) Ω μ :=
    (hun.smul (2 : ℝ)).sub huprev
  have hd := hasDerivAt_cpmHeatMMFunctional (c := c) (u_n := fun y ↦ 2 * u_n y - u_prev y)
    hΩ (pow_ne_zero 2 hh) hu hun' (integrableOn_wave hΩ.measurableSet hint) hφ hφc hφs ε
  simp_rw [← cpmWaveMMFunctional_eq_cpmHeatMMFunctional] at hd
  exact hd.congr_deriv (setIntegral_congr_fun hΩ.measurableSet fun _ _ ↦ by ring)

/-- Integration-by-parts form of the first variation of `cpmHeatMMFunctional` at `ε = 0` when `u`
is `C²` on `Ω`: the boundary integral vanishes because `φ` has compact support inside `Ω`. -/
theorem firstVariation_cpmHeatMMFunctional_zero {Ω : Set F} (hΩ : IsOpen Ω) {c : F → F} {h α : ℝ}
    (hh : h ≠ 0) {u_n u φ : F → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hun : LocallyIntegrableOn (u_n ∘ c) Ω μ)
    (hint : IntegrableOn (fun x ↦ (u x - u_n (c x)) ^ 2 / (2 * h) + α * ‖∇ u x‖ ^ 2 / 2) Ω μ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    HasDerivAt (fun ε : ℝ ↦ cpmHeatMMFunctional Ω c h α u_n (u + ε • φ) μ)
      (∫ x in Ω, ((u x - u_n (c x)) / h - α * Δ u x) * φ x ∂μ) 0 := by
  refine (hasDerivAt_cpmHeatMMFunctional hΩ hh (hu.of_le (by norm_num)) hun hint
    hφ hφc hφs 0).congr_deriv ?_
  simp only [zero_mul, add_zero, zero_smul]
  exact setIntegral_linearVar_eq_laplacian hΩ hu hun (hφ.of_le (by simp)) hφc hφs

/-- Integration-by-parts form of the first variation of `cpmWaveMMFunctional` at `ε = 0` when `u`
is `C²` on `Ω`. -/
theorem firstVariation_cpmWaveMMFunctional_zero {Ω : Set F} (hΩ : IsOpen Ω) {c : F → F} {h α : ℝ}
    (hh : h ≠ 0) {u_n u_prev u φ : F → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hun : LocallyIntegrableOn (u_n ∘ c) Ω μ) (huprev : LocallyIntegrableOn (u_prev ∘ c) Ω μ)
    (hint : IntegrableOn
      (fun x ↦ (u x - 2 * u_n (c x) + u_prev (c x)) ^ 2 / (2 * h ^ 2) + α * ‖∇ u x‖ ^ 2 / 2) Ω μ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    HasDerivAt (fun ε : ℝ ↦ cpmWaveMMFunctional Ω c h α u_n u_prev (u + ε • φ) μ)
      (∫ x in Ω, ((u x - 2 * u_n (c x) + u_prev (c x)) / h ^ 2 - α * Δ u x) * φ x ∂μ) 0 := by
  have hun' : LocallyIntegrableOn ((fun y ↦ 2 * u_n y - u_prev y) ∘ c) Ω μ :=
    (hun.smul (2 : ℝ)).sub huprev
  have hd := firstVariation_cpmHeatMMFunctional_zero (c := c) (u_n := fun y ↦ 2 * u_n y - u_prev y)
    hΩ (pow_ne_zero 2 hh) hu hun' (integrableOn_wave hΩ.measurableSet hint) hφ hφc hφs
  simp_rw [← cpmWaveMMFunctional_eq_cpmHeatMMFunctional] at hd
  exact hd.congr_deriv (setIntegral_congr_fun hΩ.measurableSet fun _ _ ↦ by ring)

/-- Strong Euler–Lagrange theorem for `cpmHeatMMFunctional`: stationarity along every compactly
supported smooth perturbation in `Ω` implies `u x = u_n (c x) + h * α * Δ u x` for all `x ∈ Ω`. -/
theorem cpmHeatMM_eulerLagrange {Ω : Set F} (hΩ : IsOpen Ω) {c : F → F} {h α : ℝ} (hh : 0 < h)
    {u_n u : F → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hun : ContinuousOn (u_n ∘ c) Ω)
    (hint : IntegrableOn (fun x ↦ (u x - u_n (c x)) ^ 2 / (2 * h) + α * ‖∇ u x‖ ^ 2 / 2) Ω μ)
    (hstat : ∀ φ : F → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      deriv (fun ε : ℝ ↦ cpmHeatMMFunctional Ω c h α u_n (u + ε • φ) μ) 0 = 0) :
    ∀ x ∈ Ω, u x = u_n (c x) + h * α * Δ u x := by
  set f : F → ℝ := fun x ↦ (u x - u_n (c x)) / h - α * Δ u x
  have hf_cont : ContinuousOn f Ω := ((hu.continuousOn.sub hun).div_const h).sub
    ((continuousOn_const (c := α)).mul (hu.continuousOn_laplacian hΩ))
  have hzero := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf_cont.locallyIntegrableOn hΩ.measurableSet) fun φ hφ hφc hφs ↦ by
    have hd := firstVariation_cpmHeatMMFunctional_zero hΩ hh.ne' hu
      (hun.locallyIntegrableOn hΩ.measurableSet) hint hφ hφc hφs
    have h0 : ∫ x in Ω, f x * φ x ∂μ = 0 := hd.deriv ▸ hstat φ hφ hφc hφs
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun m ↦ hx (hφs m)]] at h0
    simpa only [smul_eq_mul, mul_comm (φ _)] using h0
  have hae : f =ᵐ[μ.restrict Ω] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [hzero] with x hx hxΩ using hx hxΩ
  intro x hx
  have hsub := sub_eq_zero.mp (Measure.eqOn_open_of_ae_eq hae hΩ hf_cont continuousOn_const hx)
  rw [div_eq_iff hh.ne'] at hsub; linarith

/-- Local-minimizer corollary for `cpmHeatMMFunctional`. -/
theorem cpmHeatMM_eulerLagrange_of_isLocalMin {Ω : Set F} (hΩ : IsOpen Ω) {c : F → F} {h α : ℝ}
    (hh : 0 < h) {u_n u : F → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hun : ContinuousOn (u_n ∘ c) Ω)
    (hint : IntegrableOn (fun x ↦ (u x - u_n (c x)) ^ 2 / (2 * h) + α * ‖∇ u x‖ ^ 2 / 2) Ω μ)
    (hmin : ∀ φ : F → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      IsLocalMin (fun ε : ℝ ↦ cpmHeatMMFunctional Ω c h α u_n (u + ε • φ) μ) 0) :
    ∀ x ∈ Ω, u x = u_n (c x) + h * α * Δ u x :=
  cpmHeatMM_eulerLagrange hΩ hh hu hun hint fun φ hφ hφc hφs ↦ (hmin φ hφ hφc hφs).deriv_eq_zero

/-- Strong Euler–Lagrange theorem for `cpmWaveMMFunctional`: stationarity along every compactly
supported smooth perturbation in `Ω` implies
`u x = 2 * u_n (c x) - u_prev (c x) + h ^ 2 * α * Δ u x` for all `x ∈ Ω`. -/
theorem cpmWaveMM_eulerLagrange {Ω : Set F} (hΩ : IsOpen Ω) {c : F → F} {h α : ℝ} (hh : 0 < h)
    {u_n u_prev u : F → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hun : ContinuousOn (u_n ∘ c) Ω) (huprev : ContinuousOn (u_prev ∘ c) Ω)
    (hint : IntegrableOn
      (fun x ↦ (u x - 2 * u_n (c x) + u_prev (c x)) ^ 2 / (2 * h ^ 2) + α * ‖∇ u x‖ ^ 2 / 2) Ω μ)
    (hstat : ∀ φ : F → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      deriv (fun ε : ℝ ↦ cpmWaveMMFunctional Ω c h α u_n u_prev (u + ε • φ) μ) 0 = 0) :
    ∀ x ∈ Ω, u x = 2 * u_n (c x) - u_prev (c x) + h ^ 2 * α * Δ u x := by
  have hun' : ContinuousOn ((fun y ↦ 2 * u_n y - u_prev y) ∘ c) Ω :=
    ((continuousOn_const (c := (2 : ℝ))).mul hun).sub huprev
  exact cpmHeatMM_eulerLagrange (c := c) (u_n := fun y ↦ 2 * u_n y - u_prev y)
    hΩ (sq_pos_of_pos hh) hu hun' (integrableOn_wave hΩ.measurableSet hint) fun φ hφ hφc hφs ↦ by
      simpa only [← cpmWaveMMFunctional_eq_cpmHeatMMFunctional] using hstat φ hφ hφc hφs

/-- Local-minimizer corollary for `cpmWaveMMFunctional`. -/
theorem cpmWaveMM_eulerLagrange_of_isLocalMin {Ω : Set F} (hΩ : IsOpen Ω) {c : F → F} {h α : ℝ}
    (hh : 0 < h) {u_n u_prev u : F → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hun : ContinuousOn (u_n ∘ c) Ω) (huprev : ContinuousOn (u_prev ∘ c) Ω)
    (hint : IntegrableOn
      (fun x ↦ (u x - 2 * u_n (c x) + u_prev (c x)) ^ 2 / (2 * h ^ 2) + α * ‖∇ u x‖ ^ 2 / 2) Ω μ)
    (hmin : ∀ φ : F → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      IsLocalMin (fun ε : ℝ ↦ cpmWaveMMFunctional Ω c h α u_n u_prev (u + ε • φ) μ) 0) :
    ∀ x ∈ Ω, u x = 2 * u_n (c x) - u_prev (c x) + h ^ 2 * α * Δ u x :=
  cpmWaveMM_eulerLagrange hΩ hh hu hun huprev hint fun φ hφ hφc hφs ↦
    (hmin φ hφ hφc hφs).deriv_eq_zero

/-- Convex global optimality converse for `cpmHeatMMFunctional`: any `C²` solution of the implicit
CPM heat Euler–Lagrange equation minimizes `cpmHeatMMFunctional` over all compactly supported `C¹`
perturbations `φ` supported in `Ω`, with equality if and only if `φ = 0`. -/
theorem cpmHeatMM_le_of_eulerLagrange {Ω : Set F} (hΩ : IsOpen Ω) {c : F → F} {h α : ℝ}
    (hh : 0 < h) (hα : 0 ≤ α) {u_n u φ : F → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hint : IntegrableOn (fun x ↦ (u x - u_n (c x)) ^ 2 / (2 * h) + α * ‖∇ u x‖ ^ 2 / 2) Ω μ)
    (hEL : ∀ x ∈ Ω, u x = u_n (c x) + h * α * Δ u x)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    cpmHeatMMFunctional Ω c h α u_n u μ ≤ cpmHeatMMFunctional Ω c h α u_n (u + φ) μ ∧
      (cpmHeatMMFunctional Ω c h α u_n (u + φ) μ = cpmHeatMMFunctional Ω c h α u_n u μ ↔
        φ = 0) := by
  have hun_loc : LocallyIntegrableOn (u_n ∘ c) Ω μ :=
    ((hu.continuousOn.sub ((continuousOn_const (c := h * α)).mul
      (hu.continuousOn_laplacian hΩ))).congr fun x hx ↦ by
        simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply]
        linarith [hEL x hx]).locallyIntegrableOn hΩ.measurableSet
  have h1 := cpmHeatMMFunctional_add_smul hΩ hh.ne' (hu.of_le (by norm_num)) hun_loc hint
    hφ hφc hφs 1
  rw [one_smul, one_mul, one_pow, setIntegral_linearVar_eq_laplacian hΩ hu hun_loc hφ hφc hφs,
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [show u x - u_n (c x) = h * α * Δ u x by linarith [hEL x hx]]; field_simp; ring,
    add_zero] at h1
  have hI_nn : 0 ≤ ∫ x in Ω, (φ x ^ 2 / h + α * ‖∇ φ x‖ ^ 2) ∂μ :=
    integral_nonneg fun _ ↦ by positivity
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h0 ↦ by rw [h0, add_zero]⟩⟩
  have hae : (fun x ↦ φ x ^ 2 / h + α * ‖∇ φ x‖ ^ 2) =ᵐ[μ.restrict Ω] fun _ ↦ (0 : ℝ) :=
    ((setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (integrableOn_quadVar hφ hφc)).mp (by linarith)).mono fun _ hx ↦ hx
  have heqOn := Measure.eqOn_open_of_ae_eq hae hΩ
    ((((hφ.continuous.pow 2).div_const h).add
      (continuous_const.mul ((hφ.continuous_gradient one_ne_zero).norm.pow 2))).continuousOn)
    (continuousOn_const (c := (0 : ℝ)))
  ext x; by_cases hx : x ∈ Ω
  · have hm := mul_le_mul_of_nonneg_right
      (by linarith [heqOn hx, show 0 ≤ α * ‖∇ φ x‖ ^ 2 by positivity] : φ x ^ 2 / h ≤ 0) hh.le
    rw [zero_mul, div_mul_cancel₀ _ hh.ne'] at hm
    exact sq_eq_zero_iff.mp (le_antisymm hm (sq_nonneg _))
  · exact image_eq_zero_of_notMem_tsupport fun m ↦ hx (hφs m)

/-- Convex global optimality converse for `cpmWaveMMFunctional`. -/
theorem cpmWaveMM_le_of_eulerLagrange {Ω : Set F} (hΩ : IsOpen Ω) {c : F → F} {h α : ℝ}
    (hh : 0 < h) (hα : 0 ≤ α) {u_n u_prev u φ : F → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hint : IntegrableOn
      (fun x ↦ (u x - 2 * u_n (c x) + u_prev (c x)) ^ 2 / (2 * h ^ 2) + α * ‖∇ u x‖ ^ 2 / 2) Ω μ)
    (hEL : ∀ x ∈ Ω, u x = 2 * u_n (c x) - u_prev (c x) + h ^ 2 * α * Δ u x)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    cpmWaveMMFunctional Ω c h α u_n u_prev u μ ≤
        cpmWaveMMFunctional Ω c h α u_n u_prev (u + φ) μ ∧
      (cpmWaveMMFunctional Ω c h α u_n u_prev (u + φ) μ =
          cpmWaveMMFunctional Ω c h α u_n u_prev u μ ↔ φ = 0) := by
  simpa only [cpmWaveMMFunctional_eq_cpmHeatMMFunctional] using
    cpmHeatMM_le_of_eulerLagrange (u_n := fun y ↦ 2 * u_n y - u_prev y)
      hΩ (sq_pos_of_pos hh) hα hu (integrableOn_wave hΩ.measurableSet hint) hEL hφ hφc hφs

end VariationalDerivation

/-! ### Non-vacuous intended-domain solution on `Metric.ball 0 2` around the unit sphere -/

section SphereSol

/-- Non-constant smooth function `x ↦ 1 + exp (x 0)` solving `u = 1 + Δ u` on `Metric.ball 0 2`. -/
def sphereHeatSol (x : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 + Real.exp (x 0)

theorem sphereHeatSol_def (x : EuclideanSpace ℝ (Fin 3)) :
    sphereHeatSol x = 1 + Real.exp (x 0) := by rfl

/-- Intended-domain non-vacuity check: `Ω = Metric.ball 0 2` strictly encloses `Metric.sphere 0 1`,
`sphereHeatSol` is genuinely non-constant on `Metric.sphere 0 1`, and with closest-point map
`sphereClosestPoint p₀` it satisfies all hypotheses of both `cpmHeatMM_le_of_eulerLagrange` and
`cpmHeatMM_eulerLagrange` at `h = 1`, `α = 1`, and `u_n = 1`. -/
theorem sphereHeatSol_eulerLagrange_and_minimizes
    (p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 2
    let c := sphereClosestPoint p₀
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ Ω ∧
      sphereHeatSol 0 ≠ sphereHeatSol (WithLp.toLp 2 ![1, 0, 0]) ∧
      (∀ x ∈ Ω, sphereHeatSol x = (fun _ ↦ (1 : ℝ)) (c x) + 1 * 1 * Δ sphereHeatSol x) ∧
      ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        cpmHeatMMFunctional Ω c 1 1 (fun _ ↦ 1) sphereHeatSol ≤
          cpmHeatMMFunctional Ω c 1 1 (fun _ ↦ 1) (sphereHeatSol + φ) := by
  intro Ω c
  have hsub_ball : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ Ω := fun _ hx ↦ by
    rw [Metric.mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hx]; norm_num
  have hnonconst : sphereHeatSol 0 ≠ sphereHeatSol (WithLp.toLp 2 ![1, 0, 0]) := by
    rw [sphereHeatSol_def, sphereHeatSol_def, show (0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 by simp,
      show (WithLp.toLp 2 ![(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 = 1 by simp, Real.exp_zero]
    linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let q : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ e₀
  have hq_apply : ∀ x : EuclideanSpace ℝ (Fin 3), q x = x 0 := fun x ↦ by
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp
  have hF : ContDiff ℝ ∞ (fun t : ℝ ↦ 1 + Real.exp t) := contDiff_const.add Real.contDiff_exp
  have hw_eq : sphereHeatSol = (fun t : ℝ ↦ 1 + Real.exp t) ∘ (q : _ → ℝ) := by
    ext x; simp [sphereHeatSol_def, hq_apply]
  have hw_smooth : ContDiff ℝ ∞ sphereHeatSol := hw_eq ▸ hF.comp q.contDiff
  have hgrad_q : ∀ x, ∇ (q : EuclideanSpace ℝ (Fin 3) → ℝ) x = e₀ := fun x ↦ by
    apply (toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
    rw [toDual_gradient, q.fderiv]; ext v; simp [q]
  have hlap_q : ∀ x, Δ (q : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := fun x ↦ by
    rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (q : _ → ℝ) = fun _ ↦ q from
      funext fun _ ↦ q.fderiv, fderiv_const_apply q, map_zero]
  have hEL₀ : ∀ x ∈ Ω, sphereHeatSol x = (fun _ ↦ (1 : ℝ)) (c x) + 1 * 1 * Δ sphereHeatSol x :=
    fun x _ ↦ by
      have hd1 : deriv (fun t : ℝ ↦ 1 + Real.exp t) = Real.exp := by
        ext t
        exact ((hasDerivAt_const t (1 : ℝ)).add (Real.hasDerivAt_exp t)).deriv.trans (by ring)
      rw [sphereHeatSol_def, hw_eq, ((hF.of_le (by norm_num)).contDiffAt).laplacian_comp
        q.contDiff.contDiffAt, hd1, Real.deriv_exp, hq_apply, hgrad_q, hlap_q,
        show ‖e₀‖ = 1 by simp [e₀]]
      ring
  have hint : IntegrableOn (fun x ↦ (sphereHeatSol x - (fun _ ↦ (1 : ℝ)) (c x)) ^ 2 / (2 * 1) +
      1 * ‖∇ sphereHeatSol x‖ ^ 2 / 2) Ω volume := by
    have hcont : Continuous (fun x ↦ (sphereHeatSol x - 1) ^ 2 / (2 * 1) +
        1 * ‖∇ sphereHeatSol x‖ ^ 2 / 2) :=
      (((hw_smooth.continuous.sub continuous_const).pow 2).div_const _).add
        ((continuous_const.mul (((hw_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
          ).continuous_gradient one_ne_zero).norm.pow 2)).div_const _)
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2)).mono_set
        Metric.ball_subset_closedBall
  have hmin_all : ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      cpmHeatMMFunctional Ω c 1 1 (fun _ ↦ 1) sphereHeatSol ≤
        cpmHeatMMFunctional Ω c 1 1 (fun _ ↦ 1) (sphereHeatSol + φ) := fun φ hφ hφc hφs ↦
    (cpmHeatMM_le_of_eulerLagrange (u_n := fun _ ↦ 1) Metric.isOpen_ball zero_lt_one zero_le_one
      (hw_smooth.of_le (by norm_num)).contDiffOn hint hEL₀ hφ hφc hφs).1
  refine ⟨hsub_ball, hnonconst, cpmHeatMM_eulerLagrange_of_isLocalMin (u_n := fun _ ↦ 1)
    Metric.isOpen_ball zero_lt_one (hw_smooth.of_le (by norm_num)).contDiffOn
    (continuousOn_const (c := (1 : ℝ))) hint (fun φ hφ hφc hφs ↦
      Filter.Eventually.of_forall fun ε ↦ by
        simpa only [zero_smul, add_zero] using hmin_all (ε • φ)
          ((hφ.of_le (by simp)).const_smul ε) hφc.smul_left
          ((tsupport_smul_subset_right (fun _ ↦ ε) φ).trans hφs)), hmin_all⟩

end SphereSol

/-! ### Narrow-band stencil containment and 2D linear bandwidth comparison -/

section BandwidthStencil

/-- Any point `z` in `d`-dimensional Euclidean space within a 1-step central-difference shift
along one axis `k` and a degree-`p` Lagrange stencil half-width `((p + 1) / 2) * dx` along all
other axes from `y ∈ S` satisfies `‖z - c z‖ ≤ cpmBandwidth d p dx`. -/
theorem dist_closestPoint_le_cpmBandwidth {d p : ℕ} {dx : ℝ} (hdx : 0 ≤ dx)
    {S : Set (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hc : IsClosestPointMap S c) {y z : EuclideanSpace ℝ (Fin d)} (hy : y ∈ S)
    (hstencil : ∃ k : Fin d, |z k - y k| ≤ (1 + ((p : ℝ) + 1) / 2) * dx ∧
      ∀ j ≠ k, |z j - y j| ≤ (((p : ℝ) + 1) / 2) * dx) :
    ‖z - c z‖ ≤ cpmBandwidth d p dx := by
  obtain ⟨k, hk, hj⟩ := hstencil
  have hd1 : 1 ≤ d := Nat.succ_le_of_lt k.pos
  refine (hc.norm_sub_le z hy).trans ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (cpmBandwidth_nonneg d p hdx), EuclideanSpace.norm_sq_eq,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hterm_k : ‖(z - y) k‖ ^ 2 ≤ ((1 + ((p : ℝ) + 1) / 2) * dx) ^ 2 := by
    rw [Real.norm_eq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hk
  have hterm_j : ∑ j ∈ Finset.univ.erase k, ‖(z - y) j‖ ^ 2 ≤
      ((d : ℝ) - 1) * ((((p : ℝ) + 1) / 2) * dx) ^ 2 := by
    calc ∑ j ∈ Finset.univ.erase k, ‖(z - y) j‖ ^ 2
        ≤ ∑ _j ∈ Finset.univ.erase k, ((((p : ℝ) + 1) / 2) * dx) ^ 2 :=
          Finset.sum_le_sum fun j hjk ↦ by
            rw [Real.norm_eq_abs]
            exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
              (hj j (Finset.ne_of_mem_erase hjk))
      _ = ((d : ℝ) - 1) * ((((p : ℝ) + 1) / 2) * dx) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ k),
            Finset.card_univ, Fintype.card_fin, Nat.cast_sub hd1, Nat.cast_one]
  have hrad : 0 ≤ ((d : ℝ) - 1) * (((p : ℝ) + 1) / 2) ^ 2 + (1 + ((p : ℝ) + 1) / 2) ^ 2 := by
    have : 0 ≤ (d : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ d from Nat.one_le_cast.mpr hd1]
    positivity
  have hrhs : cpmBandwidth d p dx ^ 2 =
      (((d : ℝ) - 1) * (((p : ℝ) + 1) / 2) ^ 2 + (1 + ((p : ℝ) + 1) / 2) ^ 2) * dx ^ 2 := by
    rw [cpmBandwidth_def, mul_pow, Real.sq_sqrt hrad]
  linarith [hterm_k, hterm_j, hrhs, (by ring : ((1 + ((p : ℝ) + 1) / 2) * dx) ^ 2 +
    ((d : ℝ) - 1) * ((((p : ℝ) + 1) / 2) * dx) ^ 2 =
      (((d : ℝ) - 1) * (((p : ℝ) + 1) / 2) ^ 2 + (1 + ((p : ℝ) + 1) / 2) ^ 2) * dx ^ 2)]

/-- In ambient dimension `d = 2` with linear interpolation (`p = 1`) and `0 < dx`, the 2D linear
choice `√(dx² + 2 dx²) = √3 * dx` strictly exceeds `√(2 dx²)` and is bounded above by
`cpmBandwidth 2 1 dx = √5 * dx`. -/
theorem twoDim_linear_cpmBandwidth_bounds {dx : ℝ} (hdx : 0 < dx) :
    Real.sqrt (dx ^ 2 + 2 * dx ^ 2) = Real.sqrt 3 * dx ∧
      Real.sqrt (2 * dx ^ 2) < Real.sqrt (dx ^ 2 + 2 * dx ^ 2) ∧
      Real.sqrt (dx ^ 2 + 2 * dx ^ 2) < cpmBandwidth 2 1 dx := by
  have heq : Real.sqrt (dx ^ 2 + 2 * dx ^ 2) = Real.sqrt 3 * dx := by
    rw [show dx ^ 2 + 2 * dx ^ 2 = 3 * dx ^ 2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hdx.le]
  have hcpm : cpmBandwidth 2 1 dx = Real.sqrt 5 * dx := by
    rw [cpmBandwidth_def]; exact congrArg (· * dx) (congrArg Real.sqrt (by norm_num))
  refine ⟨heq, Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos hdx]), ?_⟩
  rw [heq, hcpm]; exact mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) hdx

end BandwidthStencil

/-! ### 3D Cartesian grid, narrow band, discrete boundary, and discrete CPM-MM functionals -/

section DiscreteCPMMM

/-- 3D Cartesian grid point `(xmin + i * dx, ymin + j * dx, zmin + k * dx)` at `idx = (i, j, k)`. -/
def gridPoint (xmin ymin zmin dx : ℝ) (idx : ℤ × ℤ × ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![xmin + (idx.1 : ℝ) * dx, ymin + (idx.2.1 : ℝ) * dx, zmin + (idx.2.2 : ℝ) * dx]

theorem gridPoint_def (xmin ymin zmin dx : ℝ) (idx : ℤ × ℤ × ℤ) :
    gridPoint xmin ymin zmin dx idx = WithLp.toLp 2
      ![xmin + (idx.1 : ℝ) * dx, ymin + (idx.2.1 : ℝ) * dx, zmin + (idx.2.2 : ℝ) * dx] := by rfl

/-- Finite 3D Cartesian index box `[0, Nx] × [0, Ny] × [0, Nz]` in `ℤ × ℤ × ℤ`. -/
def cartesianGrid (Nx Ny Nz : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (0 : ℤ) (Nx : ℤ) ×ˢ (Finset.Icc (0 : ℤ) (Ny : ℤ) ×ˢ Finset.Icc (0 : ℤ) (Nz : ℤ))
theorem cartesianGrid_def (Nx Ny Nz : ℕ) :
    cartesianGrid Nx Ny Nz = Finset.Icc (0 : ℤ) (Nx : ℤ) ×ˢ
      (Finset.Icc (0 : ℤ) (Ny : ℤ) ×ˢ Finset.Icc (0 : ℤ) (Nz : ℤ)) := by rfl
@[simp] theorem mem_cartesianGrid {Nx Ny Nz : ℕ} {idx : ℤ × ℤ × ℤ} :
    idx ∈ cartesianGrid Nx Ny Nz ↔
      (0 ≤ idx.1 ∧ idx.1 ≤ Nx) ∧ (0 ≤ idx.2.1 ∧ idx.2.1 ≤ Ny) ∧ (0 ≤ idx.2.2 ∧ idx.2.2 ≤ Nz) := by
  simp [cartesianGrid]

/-- Discrete narrow band `{idx ∈ grid | ‖x_{idx} - c(x_{idx})‖ ≤ lam}`. -/
def discreteBand (xmin ymin zmin dx : ℝ)
    (c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (lam : ℝ)
    (grid : Finset (ℤ × ℤ × ℤ)) : Finset (ℤ × ℤ × ℤ) := by
  classical exact grid.filter fun idx ↦
    ‖gridPoint xmin ymin zmin dx idx - c (gridPoint xmin ymin zmin dx idx)‖ ≤ lam
@[simp] theorem mem_discreteBand {xmin ymin zmin dx : ℝ}
    {c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {lam : ℝ}
    {grid : Finset (ℤ × ℤ × ℤ)} {idx : ℤ × ℤ × ℤ} :
    idx ∈ discreteBand xmin ymin zmin dx c lam grid ↔ idx ∈ grid ∧
      ‖gridPoint xmin ymin zmin dx idx - c (gridPoint xmin ymin zmin dx idx)‖ ≤ lam := by
  simp [discreteBand]

/-- Exterior indicator `φ_{i,j,k}` equal to `0` on `band` and `1` outside `band`. -/
def bandCharFun (band : Finset (ℤ × ℤ × ℤ)) (idx : ℤ × ℤ × ℤ) : ℝ := if idx ∈ band then 0 else 1
theorem bandCharFun_def (band : Finset (ℤ × ℤ × ℤ)) (idx : ℤ × ℤ × ℤ) :
    bandCharFun band idx = if idx ∈ band then 0 else 1 := by rfl
@[simp] theorem bandCharFun_of_mem {band : Finset (ℤ × ℤ × ℤ)} {idx : ℤ × ℤ × ℤ} (h : idx ∈ band) :
    bandCharFun band idx = 0 := by simp [bandCharFun, h]
@[simp] theorem bandCharFun_of_notMem {band : Finset (ℤ × ℤ × ℤ)} {idx : ℤ × ℤ × ℤ}
    (h : idx ∉ band) : bandCharFun band idx = 1 := by simp [bandCharFun, h]

/-- Centered finite-difference gradient `∇_D u` at `idx = (i, j, k)` with spacing `dx`. -/
def discreteCentralGrad (dx : ℝ) (u : (ℤ × ℤ × ℤ) → ℝ) (idx : ℤ × ℤ × ℤ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(u (idx.1 + 1, idx.2.1, idx.2.2) - u (idx.1 - 1, idx.2.1, idx.2.2)) / (2 * dx),
      (u (idx.1, idx.2.1 + 1, idx.2.2) - u (idx.1, idx.2.1 - 1, idx.2.2)) / (2 * dx),
      (u (idx.1, idx.2.1, idx.2.2 + 1) - u (idx.1, idx.2.1, idx.2.2 - 1)) / (2 * dx)]
theorem discreteCentralGrad_def (dx : ℝ) (u : (ℤ × ℤ × ℤ) → ℝ) (idx : ℤ × ℤ × ℤ) :
    discreteCentralGrad dx u idx = WithLp.toLp 2
      ![(u (idx.1 + 1, idx.2.1, idx.2.2) - u (idx.1 - 1, idx.2.1, idx.2.2)) / (2 * dx),
        (u (idx.1, idx.2.1 + 1, idx.2.2) - u (idx.1, idx.2.1 - 1, idx.2.2)) / (2 * dx),
        (u (idx.1, idx.2.1, idx.2.2 + 1) - u (idx.1, idx.2.1, idx.2.2 - 1)) / (2 * dx)] := by rfl

/-- Squared Euclidean norm `(∇_{D,x} u)² + (∇_{D,y} u)² + (∇_{D,z} u)²` of `discreteCentralGrad`. -/
theorem norm_discreteCentralGrad_sq (dx : ℝ) (u : (ℤ × ℤ × ℤ) → ℝ) (idx : ℤ × ℤ × ℤ) :
    ‖discreteCentralGrad dx u idx‖ ^ 2 =
      ((u (idx.1 + 1, idx.2.1, idx.2.2) - u (idx.1 - 1, idx.2.1, idx.2.2)) / (2 * dx)) ^ 2 +
        ((u (idx.1, idx.2.1 + 1, idx.2.2) - u (idx.1, idx.2.1 - 1, idx.2.2)) / (2 * dx)) ^ 2 +
        ((u (idx.1, idx.2.1, idx.2.2 + 1) - u (idx.1, idx.2.1, idx.2.2 - 1)) / (2 * dx)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [discreteCentralGrad_def, div_pow, mul_pow, sq_abs, add_assoc]

/-- Linearity of `discreteCentralGrad` under addition. -/
theorem discreteCentralGrad_add (dx : ℝ) (u v : (ℤ × ℤ × ℤ) → ℝ) (idx : ℤ × ℤ × ℤ) :
    discreteCentralGrad dx (u + v) idx =
      discreteCentralGrad dx u idx + discreteCentralGrad dx v idx := by
  ext m; fin_cases m <;>
    simp only [discreteCentralGrad_def, Pi.add_apply, WithLp.ofLp_toLp, WithLp.ofLp_add,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> ring

/-- Linearity of `discreteCentralGrad` under scalar multiplication. -/
theorem discreteCentralGrad_smul (dx a : ℝ) (u : (ℤ × ℤ × ℤ) → ℝ) (idx : ℤ × ℤ × ℤ) :
    discreteCentralGrad dx (a • u) idx = a • discreteCentralGrad dx u idx := by
  ext m; fin_cases m <;>
    simp only [discreteCentralGrad_def, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> ring

/-- Discrete narrow-band boundary `{idx ∈ grid | φ_{idx} ‖∇_D φ_{idx}‖ ≠ 0}`. -/
def discreteBandBoundary (dx : ℝ) (grid band : Finset (ℤ × ℤ × ℤ)) : Finset (ℤ × ℤ × ℤ) := by
  classical exact grid.filter fun idx ↦
    bandCharFun band idx * ‖discreteCentralGrad dx (bandCharFun band) idx‖ ≠ 0
@[simp] theorem mem_discreteBandBoundary {dx : ℝ} {grid band : Finset (ℤ × ℤ × ℤ)}
    {idx : ℤ × ℤ × ℤ} :
    idx ∈ discreteBandBoundary dx grid band ↔ idx ∈ grid ∧
      bandCharFun band idx * ‖discreteCentralGrad dx (bandCharFun band) idx‖ ≠ 0 := by
  simp [discreteBandBoundary]

/-- `band` and `discreteBandBoundary` are disjoint because `bandCharFun band` vanishes on `band`. -/
theorem disjoint_discreteBandBoundary (dx : ℝ) (grid band : Finset (ℤ × ℤ × ℤ)) :
    Disjoint band (discreteBandBoundary dx grid band) :=
  Finset.disjoint_left.mpr fun _ hmem hbdr ↦ (mem_discreteBandBoundary.mp hbdr).2 (by simp [hmem])

/-- Extended discrete narrow band `Ω̂_λ^D = Ω_λ^D ∪ ∂Ω_λ^D`. -/
def extendedDiscreteBand (dx : ℝ) (grid band : Finset (ℤ × ℤ × ℤ)) : Finset (ℤ × ℤ × ℤ) :=
  band ∪ discreteBandBoundary dx grid band
theorem extendedDiscreteBand_def (dx : ℝ) (grid band : Finset (ℤ × ℤ × ℤ)) :
    extendedDiscreteBand dx grid band = band ∪ discreteBandBoundary dx grid band := by rfl
@[simp] theorem mem_extendedDiscreteBand {dx : ℝ} {grid band : Finset (ℤ × ℤ × ℤ)}
    {idx : ℤ × ℤ × ℤ} :
    idx ∈ extendedDiscreteBand dx grid band ↔
      idx ∈ band ∨ idx ∈ discreteBandBoundary dx grid band := by simp [extendedDiscreteBand]

/-- Initial grid extension `u⁰_{i,j,k}` equal to `u₀(c(x_{i,j,k}))` on `extBand` and `0` outside. -/
def discreteInitialExt (xmin ymin zmin dx : ℝ)
    (c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (extBand : Finset (ℤ × ℤ × ℤ))
    (u₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (idx : ℤ × ℤ × ℤ) : ℝ :=
  if idx ∈ extBand then u₀ (c (gridPoint xmin ymin zmin dx idx)) else 0
theorem discreteInitialExt_def (xmin ymin zmin dx : ℝ)
    (c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (extBand : Finset (ℤ × ℤ × ℤ))
    (u₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (idx : ℤ × ℤ × ℤ) :
    discreteInitialExt xmin ymin zmin dx c extBand u₀ idx =
      if idx ∈ extBand then u₀ (c (gridPoint xmin ymin zmin dx idx)) else 0 := by rfl
@[simp] theorem discreteInitialExt_of_mem {xmin ymin zmin dx : ℝ}
    {c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {extBand : Finset (ℤ × ℤ × ℤ)}
    {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ} {idx : ℤ × ℤ × ℤ} (h : idx ∈ extBand) :
    discreteInitialExt xmin ymin zmin dx c extBand u₀ idx =
      u₀ (c (gridPoint xmin ymin zmin dx idx)) := by simp [discreteInitialExt, h]
@[simp] theorem discreteInitialExt_of_notMem {xmin ymin zmin dx : ℝ}
    {c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {extBand : Finset (ℤ × ℤ × ℤ)}
    {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ} {idx : ℤ × ℤ × ℤ} (h : idx ∉ extBand) :
    discreteInitialExt xmin ymin zmin dx c extBand u₀ idx = 0 := by simp [discreteInitialExt, h]

/-- Backward-difference ghost step `u⁻¹_{i,j,k} = u⁰_{i,j,k} - h * V₀(x_{i,j,k})` at `t = -h`. -/
def discreteWaveGhost (xmin ymin zmin dx h : ℝ)
    (u₀ : (ℤ × ℤ × ℤ) → ℝ) (V₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (idx : ℤ × ℤ × ℤ) : ℝ :=
  u₀ idx - h * V₀ (gridPoint xmin ymin zmin dx idx)
theorem discreteWaveGhost_def (xmin ymin zmin dx h : ℝ)
    (u₀ : (ℤ × ℤ × ℤ) → ℝ) (V₀ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    discreteWaveGhost xmin ymin zmin dx h u₀ V₀ =
      fun idx ↦ u₀ idx - h * V₀ (gridPoint xmin ymin zmin dx idx) := by rfl
@[simp] theorem discreteWaveGhost_apply (xmin ymin zmin dx h : ℝ)
    (u₀ : (ℤ × ℤ × ℤ) → ℝ) (V₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (idx : ℤ × ℤ × ℤ) :
    discreteWaveGhost xmin ymin zmin dx h u₀ V₀ idx =
      u₀ idx - h * V₀ (gridPoint xmin ymin zmin dx idx) := by rfl

/-- Discrete heat minimizing-movement functional
`dx³ * ∑ idx ∈ band, ((u idx - uPrev idx)² / (2 h) + α ‖∇_D u idx‖² / 2)`. -/
def discreteHeatMMFunctional (dx h α : ℝ) (band : Finset (ℤ × ℤ × ℤ))
    (uPrev u : (ℤ × ℤ × ℤ) → ℝ) : ℝ :=
  dx ^ 3 * ∑ idx ∈ band,
    ((u idx - uPrev idx) ^ 2 / (2 * h) + α * ‖discreteCentralGrad dx u idx‖ ^ 2 / 2)
theorem discreteHeatMMFunctional_def (dx h α : ℝ) (band : Finset (ℤ × ℤ × ℤ))
    (uPrev u : (ℤ × ℤ × ℤ) → ℝ) :
    discreteHeatMMFunctional dx h α band uPrev u = dx ^ 3 * ∑ idx ∈ band,
      ((u idx - uPrev idx) ^ 2 / (2 * h) + α * ‖discreteCentralGrad dx u idx‖ ^ 2 / 2) := by rfl

/-- For `0 ≤ dx`, `0 < h`, and `0 ≤ α`, `discreteHeatMMFunctional` is nonnegative. -/
theorem discreteHeatMMFunctional_nonneg {dx h α : ℝ} (hdx : 0 ≤ dx) (hh : 0 < h) (hα : 0 ≤ α)
    (band : Finset (ℤ × ℤ × ℤ)) (uPrev u : (ℤ × ℤ × ℤ) → ℝ) :
    0 ≤ discreteHeatMMFunctional dx h α band uPrev u := by
  rw [discreteHeatMMFunctional_def]
  exact mul_nonneg (pow_nonneg hdx 3) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Discrete wave minimizing-movement functional
`dx³ * ∑ idx ∈ band, ((u idx - 2 uCurr idx + uPrev idx)² / (2 h²) + α ‖∇_D u idx‖² / 2)`. -/
def discreteWaveMMFunctional (dx h α : ℝ) (band : Finset (ℤ × ℤ × ℤ))
    (uCurr uPrev u : (ℤ × ℤ × ℤ) → ℝ) : ℝ :=
  dx ^ 3 * ∑ idx ∈ band, ((u idx - 2 * uCurr idx + uPrev idx) ^ 2 / (2 * h ^ 2) +
    α * ‖discreteCentralGrad dx u idx‖ ^ 2 / 2)
theorem discreteWaveMMFunctional_def (dx h α : ℝ) (band : Finset (ℤ × ℤ × ℤ))
    (uCurr uPrev u : (ℤ × ℤ × ℤ) → ℝ) :
    discreteWaveMMFunctional dx h α band uCurr uPrev u = dx ^ 3 * ∑ idx ∈ band,
      ((u idx - 2 * uCurr idx + uPrev idx) ^ 2 / (2 * h ^ 2) +
        α * ‖discreteCentralGrad dx u idx‖ ^ 2 / 2) := by rfl

private lemma discreteWaveMMFunctional_eq_discreteHeatMMFunctional (dx h α : ℝ)
    (band : Finset (ℤ × ℤ × ℤ)) (uCurr uPrev u : (ℤ × ℤ × ℤ) → ℝ) :
    discreteWaveMMFunctional dx h α band uCurr uPrev u =
      discreteHeatMMFunctional dx (h ^ 2) α band (fun idx ↦ 2 * uCurr idx - uPrev idx) u := by
  rw [discreteWaveMMFunctional_def, discreteHeatMMFunctional_def]
  exact congrArg (dx ^ 3 * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- For `0 ≤ dx`, `0 < h`, and `0 ≤ α`, `discreteWaveMMFunctional` is nonnegative. -/
theorem discreteWaveMMFunctional_nonneg {dx h α : ℝ} (hdx : 0 ≤ dx) (hh : 0 < h) (hα : 0 ≤ α)
    (band : Finset (ℤ × ℤ × ℤ)) (uCurr uPrev u : (ℤ × ℤ × ℤ) → ℝ) :
    0 ≤ discreteWaveMMFunctional dx h α band uCurr uPrev u := by
  rw [discreteWaveMMFunctional_eq_discreteHeatMMFunctional]
  exact discreteHeatMMFunctional_nonneg hdx (sq_pos_of_pos hh) hα band _ u

private lemma discreteHeatMMFunctional_add_smul {dx h α : ℝ} (hh : h ≠ 0)
    (band : Finset (ℤ × ℤ × ℤ)) (uPrev u η : (ℤ × ℤ × ℤ) → ℝ) (t : ℝ) :
    discreteHeatMMFunctional dx h α band uPrev (u + t • η) =
      discreteHeatMMFunctional dx h α band uPrev u + t * (dx ^ 3 * ∑ idx ∈ band,
        (((u idx - uPrev idx) / h) * η idx +
          α * ⟪discreteCentralGrad dx u idx, discreteCentralGrad dx η idx⟫_ℝ)) +
        t ^ 2 * discreteHeatMMFunctional dx h α band 0 η := by
  have hsum : ∑ idx ∈ band, (((u + t • η) idx - uPrev idx) ^ 2 / (2 * h) +
        α * ‖discreteCentralGrad dx (u + t • η) idx‖ ^ 2 / 2) =
      (∑ idx ∈ band, ((u idx - uPrev idx) ^ 2 / (2 * h) + α * ‖discreteCentralGrad dx u idx‖ ^ 2 /
        2)) + t * (∑ idx ∈ band, (((u idx - uPrev idx) / h) * η idx +
          α * ⟪discreteCentralGrad dx u idx, discreteCentralGrad dx η idx⟫_ℝ)) +
        t ^ 2 * ∑ idx ∈ band, (η idx ^ 2 / (2 * h) + α * ‖discreteCentralGrad dx η idx‖ ^ 2 / 2) :=
    by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [discreteCentralGrad_add, discreteCentralGrad_smul, @norm_add_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
  simp only [discreteHeatMMFunctional_def, Pi.zero_apply, sub_zero]; rw [hsum]; ring

/-- Strict convexity of `discreteHeatMMFunctional` when boundary values outside `band` equal `g`. -/
theorem strictConvexOn_discreteHeatMMFunctional {dx h α : ℝ} (hdx : 0 < dx) (hh : 0 < h)
    (hα : 0 ≤ α) (band : Finset (ℤ × ℤ × ℤ)) (uPrev g : (ℤ × ℤ × ℤ) → ℝ) :
    StrictConvexOn ℝ {u : (ℤ × ℤ × ℤ) → ℝ | ∀ idx ∉ band, u idx = g idx}
      (discreteHeatMMFunctional dx h α band uPrev) := by
  refine ⟨fun u hu w hw a b _ _ hab idx hidx ↦ ?_, fun u hu w hw huw a b ha hb hab ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu idx hidx, hw idx hidx]
    linarith [congrArg (· * g idx) hab]
  · obtain ⟨idx₀, hidx₀, hne⟩ : ∃ idx₀ ∈ band, u idx₀ ≠ w idx₀ := by
      by_contra hall; push Not at hall; apply huw; ext idx
      by_cases hmem : idx ∈ band
      · exact hall idx hmem
      · rw [hu idx hmem, hw idx hmem]
    set z := a • u + b • w; set δ := u - w
    have hu_eq : u = z + b • δ := by
      ext q; simp only [z, δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linarith [congrArg (· * u q) hab]
    have hw_eq : w = z + (-a) • δ := by
      ext q; simp only [z, δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linarith [congrArg (· * w q) hab]
    have h1 := hu_eq ▸ discreteHeatMMFunctional_add_smul (dx := dx) (α := α) hh.ne' band uPrev z δ b
    have h2 := hw_eq ▸
      discreteHeatMMFunctional_add_smul (dx := dx) (α := α) hh.ne' band uPrev z δ (-a)
    have hcomb : a * discreteHeatMMFunctional dx h α band uPrev u +
        b * discreteHeatMMFunctional dx h α band uPrev w -
        discreteHeatMMFunctional dx h α band uPrev z =
          a * b * discreteHeatMMFunctional dx h α band 0 δ := by
      linear_combination a * h1 + b * h2 +
        (discreteHeatMMFunctional dx h α band uPrev z +
          a * b * discreteHeatMMFunctional dx h α band 0 δ) * hab
    have hδ_pos : 0 < discreteHeatMMFunctional dx h α band 0 δ := by
      rw [discreteHeatMMFunctional_def]
      refine mul_pos (pow_pos hdx 3) (lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun idx ↦ (δ idx - (0 : (ℤ × ℤ × ℤ) → ℝ) idx) ^ 2 / (2 * h) +
          α * ‖discreteCentralGrad dx δ idx‖ ^ 2 / 2) (fun _ _ ↦ by positivity) hidx₀))
      simp only [δ, Pi.sub_apply, Pi.zero_apply, sub_zero]
      linarith [div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity : 0 < 2 * h),
        show 0 ≤ α * ‖discreteCentralGrad dx δ idx₀‖ ^ 2 / 2 by positivity]
    simp only [smul_eq_mul]; nlinarith [mul_pos (mul_pos ha hb) hδ_pos]

/-- Strict convexity of `discreteWaveMMFunctional` when boundary values outside `band` equal `g`. -/
theorem strictConvexOn_discreteWaveMMFunctional {dx h α : ℝ} (hdx : 0 < dx) (hh : 0 < h)
    (hα : 0 ≤ α) (band : Finset (ℤ × ℤ × ℤ)) (uCurr uPrev g : (ℤ × ℤ × ℤ) → ℝ) :
    StrictConvexOn ℝ {u : (ℤ × ℤ × ℤ) → ℝ | ∀ idx ∉ band, u idx = g idx}
      (discreteWaveMMFunctional dx h α band uCurr uPrev) := by
  rw [show discreteWaveMMFunctional dx h α band uCurr uPrev =
    discreteHeatMMFunctional dx (h ^ 2) α band (fun idx ↦ 2 * uCurr idx - uPrev idx) from
      funext fun u ↦ discreteWaveMMFunctional_eq_discreteHeatMMFunctional dx h α band uCurr uPrev u]
  exact strictConvexOn_discreteHeatMMFunctional hdx (sq_pos_of_pos hh) hα band _ g

/-- Discrete Euler–Lagrange characterization for `discreteHeatMMFunctional`: global optimality
fixing `g` outside `band` is equivalent to vanishing discrete first variation on `band`. -/
theorem discreteHeatMMFunctional_isMin_iff {dx h α : ℝ} (hdx : 0 < dx) (hh : 0 < h) (hα : 0 ≤ α)
    {band : Finset (ℤ × ℤ × ℤ)} {uPrev g u : (ℤ × ℤ × ℤ) → ℝ}
    (hu : ∀ idx ∉ band, u idx = g idx) :
    (∀ w : (ℤ × ℤ × ℤ) → ℝ, (∀ idx ∉ band, w idx = g idx) →
        discreteHeatMMFunctional dx h α band uPrev u ≤
          discreteHeatMMFunctional dx h α band uPrev w) ↔
      ∀ η : (ℤ × ℤ × ℤ) → ℝ, (∀ idx ∉ band, η idx = 0) →
        ∑ idx ∈ band, (((u idx - uPrev idx) / h) * η idx +
          α * ⟪discreteCentralGrad dx u idx, discreteCentralGrad dx η idx⟫_ℝ) = 0 := by
  refine ⟨fun hmin η hη ↦ ?_, fun hstat w hw ↦ ?_⟩
  · set L : ℝ := ∑ idx ∈ band, (((u idx - uPrev idx) / h) * η idx +
      α * ⟪discreteCentralGrad dx u idx, discreteCentralGrad dx η idx⟫_ℝ)
    have hloc : IsLocalMin (fun t : ℝ ↦ discreteHeatMMFunctional dx h α band uPrev (u + t • η))
        0 := Filter.Eventually.of_forall fun t ↦ by
      simpa only [zero_smul, add_zero] using hmin (u + t • η) fun idx hidx ↦ by
        simp [hu idx hidx, hη idx hidx]
    have hd : HasDerivAt
        (fun t : ℝ ↦ discreteHeatMMFunctional dx h α band uPrev (u + t • η)) (dx ^ 3 * L) 0 := by
      rw [show (fun t : ℝ ↦ discreteHeatMMFunctional dx h α band uPrev (u + t • η)) = fun t ↦
          discreteHeatMMFunctional dx h α band uPrev u + t * (dx ^ 3 * L) +
            t ^ 2 * discreteHeatMMFunctional dx h α band 0 η from
        funext fun t ↦ discreteHeatMMFunctional_add_smul hh.ne' band uPrev u η t]
      exact ((((hasDerivAt_id (0 : ℝ)).mul_const (dx ^ 3 * L)).const_add _).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)).congr_deriv (by ring)
    exact (mul_eq_zero.mp (hd.deriv ▸ hloc.deriv_eq_zero)).resolve_left (pow_ne_zero 3 hdx.ne')
  · have hexp := discreteHeatMMFunctional_add_smul (dx := dx) (α := α) hh.ne' band uPrev u (w - u) 1
    rw [one_smul, add_sub_cancel, one_mul, one_pow, one_mul,
      hstat (w - u) fun idx hidx ↦ by simp [hw idx hidx, hu idx hidx], mul_zero, add_zero] at hexp
    linarith [discreteHeatMMFunctional_nonneg hdx.le hh hα band 0 (w - u)]

/-- Discrete Euler–Lagrange characterization for `discreteWaveMMFunctional`. -/
theorem discreteWaveMMFunctional_isMin_iff {dx h α : ℝ} (hdx : 0 < dx) (hh : 0 < h) (hα : 0 ≤ α)
    {band : Finset (ℤ × ℤ × ℤ)} {uCurr uPrev g u : (ℤ × ℤ × ℤ) → ℝ}
    (hu : ∀ idx ∉ band, u idx = g idx) :
    (∀ w : (ℤ × ℤ × ℤ) → ℝ, (∀ idx ∉ band, w idx = g idx) →
        discreteWaveMMFunctional dx h α band uCurr uPrev u ≤
          discreteWaveMMFunctional dx h α band uCurr uPrev w) ↔
      ∀ η : (ℤ × ℤ × ℤ) → ℝ, (∀ idx ∉ band, η idx = 0) →
        ∑ idx ∈ band, (((u idx - 2 * uCurr idx + uPrev idx) / h ^ 2) * η idx +
          α * ⟪discreteCentralGrad dx u idx, discreteCentralGrad dx η idx⟫_ℝ) = 0 := by
  simp_rw [discreteWaveMMFunctional_eq_discreteHeatMMFunctional,
    discreteHeatMMFunctional_isMin_iff hdx (sq_pos_of_pos hh) hα hu,
    show ∀ η : (ℤ × ℤ × ℤ) → ℝ,
      (∑ idx ∈ band, (((u idx - (2 * uCurr idx - uPrev idx)) / h ^ 2) * η idx +
        α * ⟪discreteCentralGrad dx u idx, discreteCentralGrad dx η idx⟫_ℝ)) =
      ∑ idx ∈ band, (((u idx - 2 * uCurr idx + uPrev idx) / h ^ 2) * η idx +
        α * ⟪discreteCentralGrad dx u idx, discreteCentralGrad dx η idx⟫_ℝ) from
      fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]

private def extendFromBand (band : Finset (ℤ × ℤ × ℤ)) (g : (ℤ × ℤ × ℤ) → ℝ)
    (v : band → ℝ) (idx : ℤ × ℤ × ℤ) : ℝ := by
  classical exact if h : idx ∈ band then v ⟨idx, h⟩ else g idx

private lemma continuous_finsetSum_band {X : Type*} [TopologicalSpace X]
    (s : Finset (ℤ × ℤ × ℤ)) {f : (ℤ × ℤ × ℤ) → X → ℝ}
    (hf : ∀ idx ∈ s, Continuous (f idx)) : Continuous (fun v : X ↦ ∑ idx ∈ s, f idx v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun idx hidx ↦ hf idx (Finset.mem_insert_of_mem hidx))

/-- Existence and uniqueness of the global minimizer of `discreteHeatMMFunctional` over all grid
functions agreeing with `g` outside `band`. -/
theorem exists_unique_minimizer_discreteHeatMMFunctional {dx h α : ℝ} (hdx : 0 < dx) (hh : 0 < h)
    (hα : 0 ≤ α) (band : Finset (ℤ × ℤ × ℤ)) (uPrev g : (ℤ × ℤ × ℤ) → ℝ) :
    ∃! u : (ℤ × ℤ × ℤ) → ℝ, (∀ idx ∉ band, u idx = g idx) ∧
      ∀ w : (ℤ × ℤ × ℤ) → ℝ, (∀ idx ∉ band, w idx = g idx) →
        discreteHeatMMFunctional dx h α band uPrev u ≤
          discreteHeatMMFunctional dx h α band uPrev w := by
  classical
  let J : (band → ℝ) → ℝ :=
    fun v ↦ discreteHeatMMFunctional dx h α band uPrev (extendFromBand band g v)
  have hval_c : ∀ q : ℤ × ℤ × ℤ, Continuous (fun v : band → ℝ ↦ extendFromBand band g v q) := by
    intro q; by_cases hq : q ∈ band
    · simpa [extendFromBand, hq] using continuous_apply (⟨q, hq⟩ : band)
    · simpa [extendFromBand, hq] using continuous_const
  have hJ_cont : Continuous J := by
    refine continuous_const.mul (continuous_finsetSum_band band fun idx _ ↦ ?_)
    simp_rw [norm_discreteCentralGrad_sq]
    exact ((((hval_c idx).sub continuous_const).pow 2).div_const _).add
      ((continuous_const.mul ((((((hval_c _).sub (hval_c _)).div_const _).pow 2).add
        ((((hval_c _).sub (hval_c _)).div_const _).pow 2)).add
        ((((hval_c _).sub (hval_c _)).div_const _).pow 2))).div_const _)
  let v₀ : band → ℝ := fun p ↦ uPrev p.1
  let M : ℝ := Real.sqrt (2 * h * J v₀ / dx ^ 3) + 1
  have hJ0_nn : 0 ≤ J v₀ := discreteHeatMMFunctional_nonneg hdx.le hh hα band uPrev _
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  let K : Set (band → ℝ) := Set.pi Set.univ fun p : band ↦ Set.Icc (uPrev p.1 - M) (uPrev p.1 + M)
  have hv₀K : v₀ ∈ K := fun p _ ↦ ⟨by dsimp [v₀]; linarith, by dsimp [v₀]; linarith⟩
  obtain ⟨vStar, _, hvStarMin⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn ⟨v₀, hv₀K⟩ hJ_cont.continuousOn
  have hvStar_all : ∀ v : band → ℝ, J vStar ≤ J v := fun v ↦ by
    by_cases hvK : v ∈ K
    · exact hvStarMin hvK
    · obtain ⟨p, hp⟩ : ∃ p : band, M < |v p - uPrev p.1| := by
        by_contra hall; apply hvK; intro p _; push Not at hall
        exact ⟨by linarith [(abs_le.mp (hall p)).1], by linarith [(abs_le.mp (hall p)).2]⟩
      have hdx3 : 0 < dx ^ 3 := pow_pos hdx 3
      have hM_sq : 2 * h * J v₀ / dx ^ 3 < M ^ 2 := by
        have h2 := (sq_lt_sq₀ (Real.sqrt_nonneg _) hM_pos.le).mpr
          (by dsimp [M]; linarith : Real.sqrt (2 * h * J v₀ / dx ^ 3) < M)
        rwa [Real.sq_sqrt (by positivity)] at h2
      have hJ0_lt_M : J v₀ < dx ^ 3 * (M ^ 2 / (2 * h)) := by
        have := (lt_div_iff₀' (by positivity : 0 < 2 * h)).mpr ((div_lt_iff₀ hdx3).mp hM_sq)
        linarith [(by ring : M ^ 2 * dx ^ 3 / (2 * h) = dx ^ 3 * (M ^ 2 / (2 * h)))]
      have hsingle := Finset.single_le_sum
        (f := fun idx ↦ (extendFromBand band g v idx - uPrev idx) ^ 2 / (2 * h) +
          α * ‖discreteCentralGrad dx (extendFromBand band g v) idx‖ ^ 2 / 2)
        (fun _ _ ↦ by positivity) p.2
      have hdiv : M ^ 2 / (2 * h) < (extendFromBand band g v p.1 - uPrev p.1) ^ 2 / (2 * h) := by
        rw [show extendFromBand band g v p.1 = v p by simp [extendFromBand, p.2]]
        exact div_lt_div_of_pos_right
          (by simpa only [sq_abs] using (sq_lt_sq₀ hM_pos.le (abs_nonneg _)).mpr hp) (by positivity)
      have hterm : dx ^ 3 * (M ^ 2 / (2 * h)) < J v := by
        dsimp [J]; rw [discreteHeatMMFunctional_def]
        exact mul_lt_mul_of_pos_left
          (by linarith [show 0 ≤ α * ‖discreteCentralGrad dx (extendFromBand band g v) p.1‖ ^ 2 /
            2 by positivity]) hdx3
      exact (hvStarMin hv₀K).trans (hJ0_lt_M.trans hterm).le
  let uStar := extendFromBand band g vStar
  have huStar_out : ∀ idx ∉ band, uStar idx = g idx := fun idx hidx ↦ by
    simp [uStar, extendFromBand, hidx]
  have huStar_min : ∀ w : (ℤ × ℤ × ℤ) → ℝ, (∀ idx ∉ band, w idx = g idx) →
      discreteHeatMMFunctional dx h α band uPrev uStar ≤
        discreteHeatMMFunctional dx h α band uPrev w := fun w hw ↦ by
    have hw_eq : extendFromBand band g (fun p : band ↦ w p.1) = w := by
      ext idx; by_cases hidx : idx ∈ band <;> simp [extendFromBand, hidx, hw]
    simpa only [J, uStar, hw_eq] using hvStar_all (fun p ↦ w p.1)
  refine ⟨uStar, ⟨huStar_out, huStar_min⟩, fun u₂ ⟨hu₂_out, hu₂_min⟩ ↦ ?_⟩
  by_contra hne
  have hsc := (strictConvexOn_discreteHeatMMFunctional hdx hh hα band uPrev g).2
    hu₂_out huStar_out hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hmid_ge := huStar_min ((1 / 2 : ℝ) • u₂ + (1 / 2 : ℝ) • uStar) fun idx hidx ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu₂_out idx hidx, huStar_out idx hidx]
    ring
  simp only [smul_eq_mul] at hsc; linarith [hu₂_min uStar huStar_out]

/-- Existence and uniqueness of the global minimizer of `discreteWaveMMFunctional` over all grid
functions agreeing with `g` outside `band`. -/
theorem exists_unique_minimizer_discreteWaveMMFunctional {dx h α : ℝ} (hdx : 0 < dx) (hh : 0 < h)
    (hα : 0 ≤ α) (band : Finset (ℤ × ℤ × ℤ)) (uCurr uPrev g : (ℤ × ℤ × ℤ) → ℝ) :
    ∃! u : (ℤ × ℤ × ℤ) → ℝ, (∀ idx ∉ band, u idx = g idx) ∧
      ∀ w : (ℤ × ℤ × ℤ) → ℝ, (∀ idx ∉ band, w idx = g idx) →
        discreteWaveMMFunctional dx h α band uCurr uPrev u ≤
          discreteWaveMMFunctional dx h α band uCurr uPrev w := by
  simp_rw [discreteWaveMMFunctional_eq_discreteHeatMMFunctional]
  exact exists_unique_minimizer_discreteHeatMMFunctional hdx (sq_pos_of_pos hh) hα band _ g

end DiscreteCPMMM

end Papers.arxiv_2409_03139
