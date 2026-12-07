module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Grinfeld, Robin
   J. Knops, Marshall Slemrod, "On singular behaviour in a plane linear elastostatics problem",
   arXiv:2409.07954, https://arxiv.org/abs/2409.07954, DOI:
   https://doi.org/10.1177/10812865241305565. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2409_07954.Preliminaries
public import Papers.arxiv_2409_07954.PuncturedLens

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded Plane Sector Laplace Problem and Infinite-Energy Harmonic Modes

This module formalizes in Lean under standard Lean axioms the unbounded plane sector Laplace
boundary value problem discussed as a model singular problem by Gimperlein, Grinfeld, Knops, and
Slemrod (`arXiv:2409.07954v2`): the scale-invariant bounded angular harmonic solution, its local
Dirichlet energy finiteness on truncated sectors versus logarithmic divergence on the unbounded ray,
the logarithmic harmonic mode and its boundary-trace counterexample, the homogeneous Dirichlet
power-law eigenmodes and their infinite radial Dirichlet energy, and Fourier-sine uniqueness of
arbitrary finite eigenmode superpositions under subcritical growth at `r = 0` and `r = ∞`.

## Main declarations

* `Papers.arxiv_2409_07954.planarLaplacian`, `Papers.arxiv_2409_07954.polarLaplacian`,
  `Papers.arxiv_2409_07954.openSector`: Cartesian and polar planar Laplacians and the unbounded
  open plane sector `D = {(r cos θ, r sin θ) : 0 < r, 0 < θ < α}` of opening angle `α`.
* `Papers.arxiv_2409_07954.sectorAngleSolution`,
  `Papers.arxiv_2409_07954.polarDirichletIntegrand`,
  `Papers.arxiv_2409_07954.polarDirichletEnergy_sectorAngleSolution_bounded`,
  `Papers.arxiv_2409_07954.not_integrableOn_sectorAngleSolution_radial`,
  `Papers.arxiv_2409_07954.not_integrableOn_sectorAngleSolution_quarterPlane`:
  the bounded angular harmonic solution `v₀ + (v₁ - v₀) (θ / α)`, its Dirichlet boundary values,
  polar and Cartesian harmonicity, exact Dirichlet energy `(v₁ - v₀)² / α * log(r₂ / r₁)` on every
  truncated sector `[r₁, r₂] × [0, α]`, and `r⁻¹` non-integrability on `(0, ∞)` when `v₀ ≠ v₁`.
* `Papers.arxiv_2409_07954.sectorLogMode`,
  `Papers.arxiv_2409_07954.polarDirichletIntegrand_sectorLogMode`,
  `Papers.arxiv_2409_07954.not_integrableOn_sectorLogMode_radial`,
  `Papers.arxiv_2409_07954.sectorSuperposition_logMode_boundary_ne`,
  `Papers.arxiv_2409_07954.sectorSuperposition_logMode_boundary_ne_two`:
  the radial logarithmic harmonic mode `log r`, its `1 / r` polar Dirichlet energy density, its
  infinite radial Dirichlet energy on `(0, ∞)`, and counterexamples showing `c_log log r`
  (`c_log ≠ 0`) alters the constant ray Dirichlet values whenever `r ≠ 1`.
* `Papers.arxiv_2409_07954.sectorEigenMode`,
  `Papers.arxiv_2409_07954.polarDirichletIntegrand_sectorEigenMode`,
  `Papers.arxiv_2409_07954.not_integrableOn_sectorEigenMode_radial`,
  `Papers.arxiv_2409_07954.sectorModeSum`,
  `Papers.arxiv_2409_07954.sectorSuperposition_boundary_eq`,
  `Papers.arxiv_2409_07954.integral_sin_mode_mul_sin_mode`,
  `Papers.arxiv_2409_07954.coeff_eq_zero_of_subcritical_growth_sectorModeSum`,
  `Papers.arxiv_2409_07954.coeff_eq_zero_of_bounded_sectorModeSum`,
  `Papers.arxiv_2409_07954.unbounded_sectorAngleSolution_add_sectorModeSum`:
  the homogeneous Dirichlet eigenmodes `r ^ (π k / α) sin(π k θ / α)` (`k ∈ ℤ`), their
  `θ`-independent polar Dirichlet integrand `(π k / α)² r ^ (2 π k / α - 1)` and radial
  non-integrability for `k ≠ 0`, Fourier-sine orthogonality on `[0, α]`, and uniqueness of `v`
  among all finite eigenmode superpositions under `o(r ^ (π / α))` (`r → ∞`) and
  `o(r ^ (-π / α))` (`r → 0⁺`) growth bounds.

## Source correspondence

* Section 8 (`\label{concl}`, Remark 1, line 1554 of `main.tex` in `arXiv:2409.07954v2`):
  Laplace equation `Δv = 0` in the unbounded plane sector `D` of opening angle `α ∈ (0, 2π)` with
  constant ray boundary values `v₀, v₁`, the bounded angular solution `v₀ + (v₁ - v₀) θ / α`,
  infinite-energy harmonic modes `log r` and `r ^ (π k / α) sin(π k θ / α)` (`k ∈ ℤ \ {0}`), and
  recovery of uniqueness under growth bounds at `r = 0` and `r = ∞`.

## Formalization Notes

* Section 8, Remark 1 (`main.tex` line 1554 in `arXiv:2409.07954v2`): first, while
  `v = v₀ + (v₁ - v₀) (θ / α)` is bounded and has finite Dirichlet energy
  `(v₁ - v₀)² / α * log(r₂ / r₁)` on every truncated sector `0 < r₁ < r₂`, its polar Dirichlet
  energy density `((v₁ - v₀) / α)² / r` is not integrable over `r ∈ (0, ∞)` whenever `v₁ ≠ v₀`
  (`not_integrableOn_sectorAngleSolution_radial`,
  `not_integrableOn_sectorAngleSolution_quarterPlane`); second, adding `c_log * log r` with
  `c_log ≠ 0` alters the constant ray boundary values `v₀, v₁` for all `r > 0` with `r ≠ 1`
  (`sectorSuperposition_logMode_boundary_ne`, `sectorSuperposition_logMode_boundary_ne_two`),
  leaving linear combinations of `sectorEigenMode α k` (`k ≠ 0`) as the homogeneous Dirichlet modes
  (recorded in `README.md#formalization-notes` Item 6).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology ContDiff

namespace Papers.arxiv_2409_07954

/-! ### 1. Planar Laplacians and the Unbounded Plane Sector -/

/-- Cartesian planar Laplacian `Δv(x) = v_{,11}(x) + v_{,22}(x)`. -/
def planarLaplacian (v : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  partialDeriv₂nd 0 0 v x + partialDeriv₂nd 1 1 v x

theorem planarLaplacian_def (v : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    planarLaplacian v x = partialDeriv₂nd 0 0 v x + partialDeriv₂nd 1 1 v x := by rfl

/-- Polar planar Laplacian `∂_{rr} V + r⁻¹ ∂_r V + r⁻² ∂_{θθ} V`. -/
def polarLaplacian (V : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  deriv (fun ρ ↦ deriv (fun s ↦ V s θ) ρ) r + r⁻¹ * deriv (fun ρ ↦ V ρ θ) r +
    r⁻¹ ^ 2 * deriv (fun φ ↦ deriv (fun ψ ↦ V r ψ) φ) θ

theorem polarLaplacian_def (V : ℝ → ℝ → ℝ) (r θ : ℝ) :
    polarLaplacian V r θ =
      deriv (fun ρ ↦ deriv (fun s ↦ V s θ) ρ) r + r⁻¹ * deriv (fun ρ ↦ V ρ θ) r +
        r⁻¹ ^ 2 * deriv (fun φ ↦ deriv (fun ψ ↦ V r ψ) φ) θ := by rfl

/-- Unbounded open plane sector `D = {(r cos θ, r sin θ) : 0 < r, 0 < θ < α}` of opening
angle `α`. -/
def openSector (α : ℝ) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ ↦ (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) ''
    (Set.Ioi 0 ×ˢ Set.Ioo 0 α)

theorem openSector_def (α : ℝ) :
    openSector α =
      (fun p : ℝ × ℝ ↦ (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) ''
        (Set.Ioi 0 ×ˢ Set.Ioo 0 α) := by rfl

/-- Membership characterization for `openSector α` in polar coordinates `(r, θ)`. -/
theorem mem_openSector_iff {α : ℝ} {x : ℝ × ℝ} :
    x ∈ openSector α ↔
      ∃ r θ : ℝ, 0 < r ∧ 0 < θ ∧ θ < α ∧ x = (r * Real.cos θ, r * Real.sin θ) := by
  constructor
  · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
    exact ⟨r, θ, hr, hθ.1, hθ.2, rfl⟩
  · rintro ⟨r, θ, hr, hθ0, hθα, rfl⟩
    exact ⟨(r, θ), ⟨hr, ⟨hθ0, hθα⟩⟩, rfl⟩

/-- Every sector `openSector α` with positive opening angle `0 < α` is nonempty. -/
theorem openSector_nonempty {α : ℝ} (hα : 0 < α) : (openSector α).Nonempty :=
  ⟨(Real.cos (α / 2), Real.sin (α / 2)),
    ⟨(1, α / 2), ⟨zero_lt_one, ⟨half_pos hα, half_lt_self hα⟩⟩, by simp⟩⟩

/-- Polar ray coordinates `(r, θ)` with `0 < r` and `0 < θ < α` map into `openSector α`. -/
theorem polar_mem_openSector {α r θ : ℝ} (hr : 0 < r) (hθ0 : 0 < θ) (hθα : θ < α) :
    (r * Real.cos θ, r * Real.sin θ) ∈ openSector α :=
  mem_openSector_iff.mpr ⟨r, θ, hr, hθ0, hθα, rfl⟩

/-! ### 2. Bounded Angular Harmonic Solution and Dirichlet Energy -/

/-- Angular harmonic solution `v(r, θ) = v₀ + (v₁ - v₀) * (θ / α)` on the sector of opening
angle `α`. -/
def sectorAngleSolution (v₀ v₁ α : ℝ) (_r θ : ℝ) : ℝ :=
  v₀ + (v₁ - v₀) * (θ / α)

theorem sectorAngleSolution_def (v₀ v₁ α r θ : ℝ) :
    sectorAngleSolution v₀ v₁ α r θ = v₀ + (v₁ - v₀) * (θ / α) := by rfl

/-- Boundary value of `sectorAngleSolution` along the ray `θ = 0` (`α ≠ 0`). -/
theorem sectorAngleSolution_zero (v₀ v₁ : ℝ) {α : ℝ} (hα : α ≠ 0) (r : ℝ) :
    sectorAngleSolution v₀ v₁ α r 0 = v₀ := by
  rw [sectorAngleSolution_def, (div_eq_iff hα).mpr (zero_mul α).symm, mul_zero, add_zero]

/-- Boundary value of `sectorAngleSolution` along the ray `θ = α` when `α ≠ 0`. -/
theorem sectorAngleSolution_angle (v₀ v₁ : ℝ) {α : ℝ} (hα : α ≠ 0) (r : ℝ) :
    sectorAngleSolution v₀ v₁ α r α = v₁ := by
  rw [sectorAngleSolution_def, div_self hα, mul_one]
  ring

/-- Radial scale-invariance of `sectorAngleSolution`. -/
theorem sectorAngleSolution_radial_indep (v₀ v₁ α r₁ r₂ θ : ℝ) :
    sectorAngleSolution v₀ v₁ α r₁ θ = sectorAngleSolution v₀ v₁ α r₂ θ := by
  simp [sectorAngleSolution_def]

/-- Uniform boundedness `min v₀ v₁ ≤ v ≤ max v₀ v₁` of `sectorAngleSolution` on `[0, α]`. -/
theorem sectorAngleSolution_bounds {v₀ v₁ α : ℝ} (hα : 0 < α) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 α)
    (r : ℝ) :
    min v₀ v₁ ≤ sectorAngleSolution v₀ v₁ α r θ ∧
      sectorAngleSolution v₀ v₁ α r θ ≤ max v₀ v₁ := by
  rw [sectorAngleSolution_def]
  have ht0 : 0 ≤ θ / α := div_nonneg hθ.1 hα.le
  have ht1 : θ / α ≤ 1 := (div_le_one hα).mpr hθ.2
  rcases le_total v₀ v₁ with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
    exact ⟨by nlinarith [sub_nonneg.mpr hle], by nlinarith [sub_nonneg.mpr hle]⟩
  · rw [min_eq_right hle, max_eq_left hle]
    exact ⟨by nlinarith [sub_nonpos.mpr hle], by nlinarith [sub_nonpos.mpr hle]⟩

private theorem hasDerivAt_sectorAngleSolution_angle (v₀ v₁ α r φ : ℝ) :
    HasDerivAt (fun ψ : ℝ ↦ sectorAngleSolution v₀ v₁ α r ψ) ((v₁ - v₀) / α) φ := by
  have hfun : (fun ψ : ℝ ↦ sectorAngleSolution v₀ v₁ α r ψ) =
      fun ψ : ℝ ↦ v₀ + ((v₁ - v₀) / α) * ψ := by ext ψ; simp only [sectorAngleSolution_def]; ring
  rw [hfun]
  exact ((hasDerivAt_const φ v₀).add
    ((hasDerivAt_id φ).const_mul ((v₁ - v₀) / α))).congr_deriv (by ring)

/-- Polar harmonicity of `sectorAngleSolution` for `0 < α` and `0 < r`. -/
theorem polarLaplacian_sectorAngleSolution (v₀ v₁ : ℝ) {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (θ : ℝ) :
    polarLaplacian (sectorAngleSolution v₀ v₁ α) r θ = 0 := by
  have hr₀ : deriv (fun s ↦ sectorAngleSolution v₀ v₁ α s θ) r = 0 :=
    deriv_const r (v₀ + (v₁ - v₀) * (θ / α))
  have hr₂ : (fun ρ : ℝ ↦ deriv (fun s ↦ sectorAngleSolution v₀ v₁ α s θ) ρ) = fun _ ↦ 0 :=
    funext fun ρ ↦ deriv_const ρ (v₀ + (v₁ - v₀) * (θ / α))
  have hθ₁ : (fun φ : ℝ ↦ deriv (fun ψ ↦ sectorAngleSolution v₀ v₁ α r ψ) φ) =
      fun _ ↦ (v₁ - v₀) / α :=
    funext fun φ ↦ (hasDerivAt_sectorAngleSolution_angle v₀ v₁ α r φ).deriv
  have hmul : α * r * polarLaplacian (sectorAngleSolution v₀ v₁ α) r θ = 0 := by
    rw [polarLaplacian_def, hr₂, hr₀, hθ₁, deriv_const, deriv_const]; ring
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hα.ne' hr.ne')

private theorem differentiableAt_div_fst {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.2 / y.1) x :=
  ((contDiff_snd.contDiffAt (n := 1)).div (contDiff_fst.contDiffAt (n := 1)) hx₁).differentiableAt
    one_ne_zero

private theorem partialDeriv_polarAngle {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    partialDeriv 0 polarAngle x = -x.2 / (x.1 ^ 2 + x.2 ^ 2) ∧
      partialDeriv 1 polarAngle x = x.1 / (x.1 ^ 2 + x.2 ^ 2) := by
  have hnorm : x.1 ^ 2 + x.2 ^ 2 ≠ 0 := by positivity
  have hf : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.2 / y.1) x := differentiableAt_div_fst hx₁.ne'
  have hfun : polarAngle = Real.arctan ∘ fun y : ℝ × ℝ ↦ y.2 / y.1 := funext polarAngle_def
  constructor
  · rw [hfun, partialDeriv_comp_real Real.differentiable_arctan.differentiableAt hf 0,
      Real.deriv_arctan, partialDeriv_div differentiable_snd.differentiableAt
        differentiable_fst.differentiableAt hx₁.ne' 0,
      partialDeriv_zero_snd, partialDeriv_zero_fst, smul_eq_mul]
    field_simp [hx₁.ne', hnorm]; ring
  · rw [hfun, partialDeriv_comp_real Real.differentiable_arctan.differentiableAt hf 1,
      Real.deriv_arctan, partialDeriv_div differentiable_snd.differentiableAt
        differentiable_fst.differentiableAt hx₁.ne' 1,
      partialDeriv_one_snd, partialDeriv_one_fst, smul_eq_mul]
    field_simp [hx₁.ne', hnorm]; ring

private theorem planarLaplacian_polarAngle {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    planarLaplacian polarAngle x = 0 := by
  have hnorm : x.1 ^ 2 + x.2 ^ 2 ≠ 0 := by positivity
  have hnhds : {y : ℝ × ℝ | 0 < y.1} ∈ 𝓝 x :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hx₁
  have hev0 : partialDeriv 0 polarAngle =ᶠ[𝓝 x]
      fun y : ℝ × ℝ ↦ (-1 : ℝ) * y.2 / (y.1 ^ 2 + y.2 ^ 2) := by
    filter_upwards [hnhds] with y hy; simpa [neg_mul, one_mul] using (partialDeriv_polarAngle hy).1
  have hev1 : partialDeriv 1 polarAngle =ᶠ[𝓝 x]
      fun y : ℝ × ℝ ↦ y.1 / (y.1 ^ 2 + y.2 ^ 2) := by
    filter_upwards [hnhds] with y hy; exact (partialDeriv_polarAngle hy).2
  have hd_denom : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2) x :=
    (differentiable_fst.differentiableAt.fun_pow 2).add
      (differentiable_snd.differentiableAt.fun_pow 2)
  have h00 : partialDeriv₂nd 0 0 polarAngle x = 2 * x.1 * x.2 / (x.1 ^ 2 + x.2 ^ 2) ^ 2 := by
    rw [partialDeriv₂nd_def, partialDeriv_congr_of_eventuallyEq hev0 0,
      partialDeriv_div (differentiable_snd.differentiableAt.const_mul (-1)) hd_denom hnorm 0,
      partialDeriv_const_mul, partialDeriv_zero_snd,
      partialDeriv_add (differentiable_fst.differentiableAt.fun_pow 2)
        (differentiable_snd.differentiableAt.fun_pow 2) 0,
      partialDeriv_pow differentiable_fst.differentiableAt 2 0,
      partialDeriv_pow differentiable_snd.differentiableAt 2 0,
      partialDeriv_zero_fst, partialDeriv_zero_snd]
    field_simp [hnorm]; ring
  have h11 : partialDeriv₂nd 1 1 polarAngle x = -(2 * x.1 * x.2 / (x.1 ^ 2 + x.2 ^ 2) ^ 2) := by
    rw [partialDeriv₂nd_def, partialDeriv_congr_of_eventuallyEq hev1 1,
      partialDeriv_div differentiable_fst.differentiableAt hd_denom hnorm 1, partialDeriv_one_fst,
      partialDeriv_add (differentiable_fst.differentiableAt.fun_pow 2)
        (differentiable_snd.differentiableAt.fun_pow 2) 1,
      partialDeriv_pow differentiable_fst.differentiableAt 2 1,
      partialDeriv_pow differentiable_snd.differentiableAt 2 1,
      partialDeriv_one_fst, partialDeriv_one_snd]
    field_simp [hnorm]; ring
  rw [planarLaplacian_def, h00, h11, add_neg_cancel]

private theorem planarLaplacian_const_add_mul {c a : ℝ} {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ y ∈ U, DifferentiableAt ℝ f y) :
    planarLaplacian (fun y ↦ c + a * f y) x = a * planarLaplacian f x := by
  have hev : ∀ α : Fin 2,
      partialDeriv α (fun y ↦ c + a * f y) =ᶠ[𝓝 x] fun y ↦ a * partialDeriv α f y := fun α ↦ by
    filter_upwards [hU.mem_nhds hx] with y hy
    change partialDeriv α (fun z ↦ (fun _ ↦ c) z + (fun w ↦ a * f w) z) y = _
    rw [partialDeriv_add (differentiableAt_const c) ((hf y hy).const_mul a) α,
      partialDeriv_const, zero_add, partialDeriv_const_mul]
  rw [planarLaplacian_def, partialDeriv₂nd_def, partialDeriv₂nd_def,
    partialDeriv_congr_of_eventuallyEq (hev 0) 0, partialDeriv_congr_of_eventuallyEq (hev 1) 1,
    partialDeriv_const_mul, partialDeriv_const_mul, planarLaplacian_def,
    partialDeriv₂nd_def, partialDeriv₂nd_def]; ring

/-- Cartesian harmonicity of the angular sector solution `v₀ + (v₁ - v₀) (polarAngle x / α)` for
`0 < α` on the open right half-plane `0 < x₁`. -/
theorem planarLaplacian_sectorAngleSolution_cartesian (v₀ v₁ : ℝ) {α : ℝ} (hα : 0 < α)
    {x : ℝ × ℝ} (hx₁ : 0 < x.1) :
    planarLaplacian (fun y ↦ v₀ + (v₁ - v₀) * (polarAngle y / α)) x = 0 := by
  have hfun : (fun y : ℝ × ℝ ↦ v₀ + (v₁ - v₀) * (polarAngle y / α)) =
      fun y : ℝ × ℝ ↦ v₀ + ((v₁ - v₀) / α) * polarAngle y := by ext y; ring
  have hopen : IsOpen {y : ℝ × ℝ | 0 < y.1} := isOpen_lt continuous_const continuous_fst
  have hdiff : ∀ y ∈ {y : ℝ × ℝ | 0 < y.1}, DifferentiableAt ℝ polarAngle y := fun y hy ↦ by
    rw [show polarAngle = Real.arctan ∘ fun z : ℝ × ℝ ↦ z.2 / z.1 from funext polarAngle_def]
    exact Real.differentiable_arctan.differentiableAt.comp y (differentiableAt_div_fst hy.ne')
  have hmul : α * planarLaplacian (fun y ↦ v₀ + (v₁ - v₀) * (polarAngle y / α)) x = 0 := by
    rw [hfun, planarLaplacian_const_add_mul hopen hx₁ hdiff, planarLaplacian_polarAngle hx₁]; ring
  exact (mul_eq_zero.mp hmul).resolve_left hα.ne'

/-- Polar Dirichlet energy integrand `r ((∂_r V)² + r⁻² (∂_θ V)²)` in polar coordinates. -/
def polarDirichletIntegrand (V : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  r * (deriv (fun ρ ↦ V ρ θ) r ^ 2 + r⁻¹ ^ 2 * deriv (fun φ ↦ V r φ) θ ^ 2)

theorem polarDirichletIntegrand_def (V : ℝ → ℝ → ℝ) (r θ : ℝ) :
    polarDirichletIntegrand V r θ =
      r * (deriv (fun ρ ↦ V ρ θ) r ^ 2 + r⁻¹ ^ 2 * deriv (fun φ ↦ V r φ) θ ^ 2) := by rfl

/-- Exact evaluation of the polar Dirichlet integrand of `sectorAngleSolution` for `0 < α` and
`0 < r`. -/
theorem polarDirichletIntegrand_sectorAngleSolution (v₀ v₁ : ℝ) {α r : ℝ} (hα : 0 < α)
    (hr : 0 < r) (θ : ℝ) :
    polarDirichletIntegrand (sectorAngleSolution v₀ v₁ α) r θ =
      ((v₁ - v₀) / α) ^ 2 / r := by
  have hr₀ : deriv (fun ρ ↦ sectorAngleSolution v₀ v₁ α ρ θ) r = 0 :=
    deriv_const r (v₀ + (v₁ - v₀) * (θ / α))
  rw [polarDirichletIntegrand_def, hr₀, (hasDerivAt_sectorAngleSolution_angle v₀ v₁ α r θ).deriv]
  field_simp [hα.ne', hr.ne']; ring

/-- Local finiteness, exact value `(v₁ - v₀)² / α * log(r₂ / r₁)`, and nonnegativity of the polar
Dirichlet integral of `sectorAngleSolution` on every bounded truncated sector `[r₁, r₂] × [0, α]`
(`0 < r₁ < r₂`, `0 < α`). -/
theorem polarDirichletEnergy_sectorAngleSolution_bounded {v₀ v₁ α r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hα : 0 < α) :
    IntegrableOn (fun p : ℝ × ℝ ↦ polarDirichletIntegrand (sectorAngleSolution v₀ v₁ α) p.1 p.2)
      (Set.Icc r₁ r₂ ×ˢ Set.Icc 0 α) ∧
      (∫ θ in (0 : ℝ)..α, ∫ r in r₁..r₂,
        polarDirichletIntegrand (sectorAngleSolution v₀ v₁ α) r θ) =
        (v₁ - v₀) ^ 2 / α * Real.log (r₂ / r₁) ∧
      0 ≤ (∫ θ in (0 : ℝ)..α, ∫ r in r₁..r₂,
        polarDirichletIntegrand (sectorAngleSolution v₀ v₁ α) r θ) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ polarDirichletIntegrand (sectorAngleSolution v₀ v₁ α) p.1 p.2)
      (Set.Icc r₁ r₂ ×ˢ Set.Icc 0 α) := by
    have heq : EqOn
        (fun p : ℝ × ℝ ↦ polarDirichletIntegrand (sectorAngleSolution v₀ v₁ α) p.1 p.2)
        (fun p : ℝ × ℝ ↦ ((v₁ - v₀) / α) ^ 2 / p.1)
        (Set.Icc r₁ r₂ ×ˢ Set.Icc 0 α) := fun p hp ↦
      polarDirichletIntegrand_sectorAngleSolution v₀ v₁ hα (hr₁.trans_le hp.1.1) p.2
    have hdiv : ContinuousOn (fun p : ℝ × ℝ ↦ ((v₁ - v₀) / α) ^ 2 / p.1)
        (Set.Icc r₁ r₂ ×ˢ Set.Icc 0 α) :=
      continuousOn_const.div continuousOn_fst fun p hp ↦ (hr₁.trans_le hp.1.1).ne'
    exact hdiv.congr heq
  have hcongr_θ : ∀ θ,
      (∫ r in r₁..r₂, polarDirichletIntegrand (sectorAngleSolution v₀ v₁ α) r θ) =
        ((v₁ - v₀) / α) ^ 2 * Real.log (r₂ / r₁) := fun θ ↦ by
    have hEq : Set.EqOn
        (fun r ↦ polarDirichletIntegrand (sectorAngleSolution v₀ v₁ α) r θ)
        (fun r ↦ ((v₁ - v₀) / α) ^ 2 * r⁻¹) (Set.uIcc r₁ r₂) := by
      intro r hr
      rw [uIcc_of_le hr₁₂.le] at hr
      dsimp only
      rw [polarDirichletIntegrand_sectorAngleSolution v₀ v₁ hα (hr₁.trans_le hr.1) θ,
        div_eq_mul_inv]
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hr₁ hr₂]
  have hval : (∫ θ in (0 : ℝ)..α, ∫ r in r₁..r₂,
      polarDirichletIntegrand (sectorAngleSolution v₀ v₁ α) r θ) =
      (v₁ - v₀) ^ 2 / α * Real.log (r₂ / r₁) := by
    simp_rw [hcongr_θ, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hα.ne']
  have hnonneg : 0 ≤ (v₁ - v₀) ^ 2 / α * Real.log (r₂ / r₁) :=
    mul_nonneg (div_nonneg (sq_nonneg _) hα.le) (Real.log_nonneg ((one_le_div hr₁).mpr hr₁₂.le))
  exact ⟨hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc), hval, hval ▸ hnonneg⟩

/-- On the unbounded ray `(0, ∞)`, `polarDirichletIntegrand (sectorAngleSolution v₀ v₁ α)` is not
integrable whenever `0 < α` and `v₀ ≠ v₁`. -/
theorem not_integrableOn_sectorAngleSolution_radial {v₀ v₁ α : ℝ} (hα : 0 < α)
    (hv : v₀ ≠ v₁) (θ : ℝ) :
    ¬ IntegrableOn (fun r ↦ polarDirichletIntegrand (sectorAngleSolution v₀ v₁ α) r θ)
      (Set.Ioi 0) := by
  have hc : ((v₁ - v₀) / α) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (div_ne_zero (sub_ne_zero.mpr hv.symm) hα.ne')
  intro hint
  have heq : EqOn (fun r ↦ polarDirichletIntegrand (sectorAngleSolution v₀ v₁ α) r θ)
      (fun r : ℝ ↦ ((v₁ - v₀) / α) ^ 2 / r) (Set.Ioi 0) := fun r hr ↦
    polarDirichletIntegrand_sectorAngleSolution v₀ v₁ hα (mem_Ioi.mp hr) θ
  have hdiv : IntegrableOn (fun r : ℝ ↦ ((v₁ - v₀) / α) ^ 2 / r) (Set.Ioi 0) :=
    hint.congr_fun heq measurableSet_Ioi
  have hinv : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Set.Ioi 0) := by
    have hmul := hdiv.const_mul (((v₁ - v₀) / α) ^ 2)⁻¹
    have hfun : (fun r : ℝ ↦ (((v₁ - v₀) / α) ^ 2)⁻¹ * (((v₁ - v₀) / α) ^ 2 / r)) =
        fun r : ℝ ↦ r⁻¹ := by
      ext r; field_simp [hc]
    rwa [hfun] at hmul
  exact not_integrableOn_Ioi_inv hinv

/-- Concrete quarter-plane counterexample (`α = π / 2 ∈ (0, 2π)`, `v₀ = 0`, `v₁ = 1`):
`sectorAngleSolution 0 1 (π / 2)` is harmonic on `openSector (π / 2)` and satisfies the ray
Dirichlet data `0` and `1`, yet its radial polar Dirichlet integral over `(0, ∞)` diverges. -/
theorem not_integrableOn_sectorAngleSolution_quarterPlane :
    0 < Real.pi / 2 ∧ Real.pi / 2 < 2 * Real.pi ∧
      sectorAngleSolution 0 1 (Real.pi / 2) 1 0 = 0 ∧
      sectorAngleSolution 0 1 (Real.pi / 2) 1 (Real.pi / 2) = 1 ∧
      ¬ IntegrableOn
        (fun r ↦ polarDirichletIntegrand (sectorAngleSolution 0 1 (Real.pi / 2)) r (Real.pi / 4))
        (Set.Ioi 0) := by
  have hα : 0 < Real.pi / 2 := half_pos Real.pi_pos
  exact ⟨hα, by linarith [Real.pi_pos], sectorAngleSolution_zero 0 1 hα.ne' 1,
    sectorAngleSolution_angle 0 1 hα.ne' 1,
    not_integrableOn_sectorAngleSolution_radial hα zero_ne_one (Real.pi / 4)⟩

/-! ### 3. Logarithmic and Power-Law Infinite-Energy Harmonic Modes -/

/-- Radial logarithmic harmonic mode `log r` on the plane sector. -/
def sectorLogMode (r _θ : ℝ) : ℝ := Real.log r

theorem sectorLogMode_def (r θ : ℝ) : sectorLogMode r θ = Real.log r := by rfl

/-- Evaluation of `sectorLogMode` along the unit circle `r = 1`. -/
@[simp, grind =] theorem sectorLogMode_one (θ : ℝ) : sectorLogMode 1 θ = 0 := by
  simp [sectorLogMode_def]

/-- Polar harmonicity of `sectorLogMode` for `0 < r`. -/
theorem polarLaplacian_sectorLogMode {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    polarLaplacian sectorLogMode r θ = 0 := by
  have hev : (fun s : ℝ ↦ deriv (fun t ↦ sectorLogMode t θ) s) =ᶠ[𝓝 r] fun s ↦ s⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    exact (Real.hasDerivAt_log hs.ne').deriv
  have hd₁ : deriv (fun s ↦ sectorLogMode s θ) r = r⁻¹ := (Real.hasDerivAt_log hr.ne').deriv
  have hd₂ : deriv (fun s ↦ deriv (fun t ↦ sectorLogMode t θ) s) r = -(r ^ 2)⁻¹ := by
    rw [hev.deriv_eq]
    exact (hasDerivAt_inv hr.ne').deriv
  have hθ : (fun φ : ℝ ↦ deriv (fun ψ ↦ sectorLogMode r ψ) φ) = fun _ ↦ 0 :=
    funext fun φ ↦ deriv_const φ (Real.log r)
  rw [polarLaplacian_def, hd₂, hd₁, hθ, deriv_const]
  field_simp [hr.ne']
  ring

/-- Polar Dirichlet energy density `1 / r` of `sectorLogMode` for `0 < r`. -/
theorem polarDirichletIntegrand_sectorLogMode {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    polarDirichletIntegrand sectorLogMode r θ = 1 / r := by
  have hd₁ : deriv (fun ρ ↦ sectorLogMode ρ θ) r = r⁻¹ := (Real.hasDerivAt_log hr.ne').deriv
  have hθ : deriv (fun φ ↦ sectorLogMode r φ) θ = 0 := deriv_const θ (Real.log r)
  rw [polarDirichletIntegrand_def, hd₁, hθ]
  field_simp [hr.ne']
  ring

/-- Infinite radial Dirichlet energy of `sectorLogMode` along `(0, ∞)` for every ray angle `θ`. -/
theorem not_integrableOn_sectorLogMode_radial (θ : ℝ) :
    ¬ IntegrableOn (fun r ↦ polarDirichletIntegrand sectorLogMode r θ) (Set.Ioi 0) := by
  intro hint
  have heq : EqOn (fun r ↦ polarDirichletIntegrand sectorLogMode r θ) (fun r : ℝ ↦ r⁻¹)
      (Set.Ioi 0) := fun r hr ↦
    (polarDirichletIntegrand_sectorLogMode (mem_Ioi.mp hr) θ).trans (one_div r)
  exact not_integrableOn_Ioi_inv (hint.congr_fun heq measurableSet_Ioi)

/-- Sector homogeneous-Dirichlet eigenmode `r ^ (π k / α) * sin(π k θ / α)` (`k : ℤ`). -/
def sectorEigenMode (α : ℝ) (k : ℤ) (r θ : ℝ) : ℝ :=
  r ^ (Real.pi * (k : ℝ) / α) * Real.sin (Real.pi * (k : ℝ) * θ / α)

theorem sectorEigenMode_def (α : ℝ) (k : ℤ) (r θ : ℝ) :
    sectorEigenMode α k r θ =
      r ^ (Real.pi * (k : ℝ) / α) * Real.sin (Real.pi * (k : ℝ) * θ / α) := by rfl

/-- Homogeneous Dirichlet condition `sectorEigenMode α k r 0 = 0` on `θ = 0` (`0 < α`, `0 < r`). -/
theorem sectorEigenMode_zero {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (k : ℤ) :
    sectorEigenMode α k r 0 = 0 := by
  have hsin : Real.sin (Real.pi * (k : ℝ) * 0 / α) = 0 := by
    rw [mul_zero, (div_eq_iff hα.ne').mpr (zero_mul α).symm, Real.sin_zero]
  rw [sectorEigenMode_def, Real.rpow_def_of_pos hr, hsin, mul_zero]

/-- Homogeneous Dirichlet condition `sectorEigenMode α k r α = 0` on `θ = α` (`0 < α`, `0 < r`). -/
theorem sectorEigenMode_angle {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (k : ℤ) :
    sectorEigenMode α k r α = 0 := by
  rw [sectorEigenMode_def, Real.rpow_def_of_pos hr, mul_div_cancel_right₀ _ hα.ne',
    mul_comm Real.pi (k : ℝ), Real.sin_int_mul_pi, mul_zero]

/-- Polar harmonicity of every eigenmode `sectorEigenMode α k` for `0 < α` and `0 < r`. -/
theorem polarLaplacian_sectorEigenMode {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (k : ℤ) (θ : ℝ) :
    polarLaplacian (sectorEigenMode α k) r θ = 0 := by
  set μ : ℝ := Real.pi * (k : ℝ) / α
  set S : ℝ := Real.sin (μ * θ)
  have harg : ∀ φ : ℝ, Real.pi * (k : ℝ) * φ / α = μ * φ := fun φ ↦ by
    dsimp only [μ]; ring
  have hr_eq : (fun s : ℝ ↦ sectorEigenMode α k s θ) = fun s ↦ s ^ μ * S := by
    ext s; simp only [sectorEigenMode_def, harg θ, S, μ]
  have hd_r : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun t : ℝ ↦ t ^ μ * S) (μ * s ^ (μ - 1) * S) s := fun s hs ↦
    (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).mul_const S
  have hd_r_val : deriv (fun s ↦ sectorEigenMode α k s θ) r = μ * r ^ (μ - 1) * S := by
    rw [hr_eq]; exact (hd_r r hr).deriv
  have hev_r : (fun s : ℝ ↦ deriv (fun t ↦ sectorEigenMode α k t θ) s) =ᶠ[𝓝 r]
      fun s ↦ μ * s ^ (μ - 1) * S := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    rw [hr_eq]; exact (hd_r s hs).deriv
  have hd_rr : HasDerivAt (fun s : ℝ ↦ μ * s ^ (μ - 1) * S)
      (μ * (μ - 1) * r ^ (μ - 2) * S) r := by
    have hmul :=
      ((Real.hasDerivAt_rpow_const (p := μ - 1) (Or.inl hr.ne')).const_mul μ).mul_const S
    convert hmul using 1
    rw [show μ - 1 - 1 = μ - 2 by ring]
    ring
  have hd_rr_val : deriv (fun ρ ↦ deriv (fun s ↦ sectorEigenMode α k s θ) ρ) r =
      μ * (μ - 1) * r ^ (μ - 2) * S := by
    rw [hev_r.deriv_eq]; exact hd_rr.deriv
  have hθ_eq : (fun φ : ℝ ↦ sectorEigenMode α k r φ) = fun φ ↦ r ^ μ * Real.sin (μ * φ) := by
    ext φ; simp only [sectorEigenMode_def, harg φ, μ]
  have hd_θ : ∀ φ : ℝ, HasDerivAt (fun ψ : ℝ ↦ r ^ μ * Real.sin (μ * ψ))
      (r ^ μ * (Real.cos (μ * φ) * μ)) φ := fun φ ↦ by
    have hlin : HasDerivAt (fun ψ : ℝ ↦ μ * ψ) μ φ := by
      simpa using (hasDerivAt_id φ).const_mul μ
    exact hlin.sin.const_mul (r ^ μ)
  have hθ₁ : (fun φ : ℝ ↦ deriv (fun ψ ↦ sectorEigenMode α k r ψ) φ) =
      fun φ ↦ r ^ μ * (Real.cos (μ * φ) * μ) := funext fun φ ↦ by
    rw [hθ_eq]; exact (hd_θ φ).deriv
  have hd_θθ : HasDerivAt (fun φ : ℝ ↦ r ^ μ * (Real.cos (μ * φ) * μ))
      (r ^ μ * ((-Real.sin (μ * θ) * μ) * μ)) θ := by
    have hlin : HasDerivAt (fun φ : ℝ ↦ μ * φ) μ θ := by
      simpa using (hasDerivAt_id θ).const_mul μ
    exact (hlin.cos.mul_const μ).const_mul (r ^ μ)
  have hd_θθ_val : deriv (fun φ ↦ deriv (fun ψ ↦ sectorEigenMode α k r ψ) φ) θ =
      -(μ ^ 2 * r ^ μ * S) := by
    rw [hθ₁, hd_θθ.deriv]
    dsimp only [S]
    ring
  have hr1 : r ^ (μ - 1) = r ^ μ * r⁻¹ := by
    rw [Real.rpow_sub hr, Real.rpow_one, div_eq_mul_inv]
  have hr2 : r ^ (μ - 2) = r ^ μ * r⁻¹ ^ 2 := by
    rw [Real.rpow_sub hr, Real.rpow_two, div_eq_mul_inv, inv_pow]
  have hmul_zero : α * polarLaplacian (sectorEigenMode α k) r θ = 0 := by
    rw [polarLaplacian_def, hd_rr_val, hd_r_val, hd_θθ_val, hr1, hr2]; ring
  exact (mul_eq_zero.mp hmul_zero).resolve_left hα.ne'

/-- Exact polar Dirichlet energy integrand `(π k / α)² * r ^ (2 π k / α - 1)` of
`sectorEigenMode α k` for `0 < α` and `0 < r` (independent of `θ`). -/
theorem polarDirichletIntegrand_sectorEigenMode {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (k : ℤ)
    (θ : ℝ) :
    polarDirichletIntegrand (sectorEigenMode α k) r θ =
      (Real.pi * (k : ℝ) / α) ^ 2 * r ^ (2 * Real.pi * (k : ℝ) / α - 1) := by
  set μ : ℝ := Real.pi * (k : ℝ) / α
  have harg : ∀ φ : ℝ, Real.pi * (k : ℝ) * φ / α = μ * φ := fun φ ↦ by
    dsimp only [μ]; ring
  have hr_eq : (fun s : ℝ ↦ sectorEigenMode α k s θ) = fun s ↦ s ^ μ * Real.sin (μ * θ) := by
    ext s; simp only [sectorEigenMode_def, harg θ, μ]
  have hd_r : deriv (fun s ↦ sectorEigenMode α k s θ) r = μ * r ^ (μ - 1) * Real.sin (μ * θ) := by
    rw [hr_eq]
    exact ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).mul_const (Real.sin (μ * θ))).deriv
  have hθ_eq : (fun φ : ℝ ↦ sectorEigenMode α k r φ) = fun φ ↦ r ^ μ * Real.sin (μ * φ) := by
    ext φ; simp only [sectorEigenMode_def, harg φ, μ]
  have hd_θ : deriv (fun φ ↦ sectorEigenMode α k r φ) θ = r ^ μ * (Real.cos (μ * θ) * μ) := by
    rw [hθ_eq]
    exact (((hasDerivAt_id θ).const_mul μ |>.congr_deriv (by ring)).sin.const_mul (r ^ μ)).deriv
  have hr_sub : r ^ (μ - 1) = r ^ μ * r⁻¹ := by
    rw [Real.rpow_sub hr, Real.rpow_one, div_eq_mul_inv]
  have hr_pow : r * (r ^ μ) ^ 2 * r⁻¹ ^ 2 = r ^ (2 * μ - 1) := by
    have hsq : (r ^ μ) ^ 2 = r ^ (2 * μ) := by
      rw [← Real.rpow_natCast (r ^ μ) 2, ← Real.rpow_mul hr.le]; push_cast; ring_nf
    rw [hsq, Real.rpow_sub hr, Real.rpow_one]
    field_simp [hr.ne']
  have h2μ : 2 * Real.pi * (k : ℝ) / α - 1 = 2 * μ - 1 := by
    dsimp only [μ]; field_simp [hα.ne']
  rw [polarDirichletIntegrand_def, hd_r, hd_θ, hr_sub, h2μ]
  calc r * ((μ * (r ^ μ * r⁻¹) * Real.sin (μ * θ)) ^ 2 +
        r⁻¹ ^ 2 * (r ^ μ * (Real.cos (μ * θ) * μ)) ^ 2)
      = μ ^ 2 * (r * (r ^ μ) ^ 2 * r⁻¹ ^ 2) * (Real.sin (μ * θ) ^ 2 + Real.cos (μ * θ) ^ 2) := by
          ring
    _ = μ ^ 2 * r ^ (2 * μ - 1) := by rw [hr_pow, Real.sin_sq_add_cos_sq, mul_one]

/-- Infinite radial Dirichlet energy of every nonzero eigenmode `sectorEigenMode α k` (`0 < α`,
`k ≠ 0`) along `(0, ∞)` for every ray angle `θ`. -/
theorem not_integrableOn_sectorEigenMode_radial {α : ℝ} (hα : 0 < α) {k : ℤ} (hk : k ≠ 0)
    (θ : ℝ) :
    ¬ IntegrableOn (fun r ↦ polarDirichletIntegrand (sectorEigenMode α k) r θ) (Set.Ioi 0) := by
  have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  set c : ℝ := (Real.pi * (k : ℝ) / α) ^ 2
  have hc : c ≠ 0 := pow_ne_zero 2 (div_ne_zero (mul_ne_zero Real.pi_ne_zero hk_ne) hα.ne')
  set s : ℝ := 2 * Real.pi * (k : ℝ) / α - 1
  intro hint
  have heq : EqOn (fun r ↦ polarDirichletIntegrand (sectorEigenMode α k) r θ)
      (fun r : ℝ ↦ c * r ^ s) (Set.Ioi 0) := fun r hr ↦
    polarDirichletIntegrand_sectorEigenMode hα (mem_Ioi.mp hr) k θ
  have hcrpow : IntegrableOn (fun r : ℝ ↦ c * r ^ s) (Set.Ioi 0) :=
    hint.congr_fun heq measurableSet_Ioi
  have hrpow : IntegrableOn (fun r : ℝ ↦ r ^ s) (Set.Ioi 0) := by
    have hmul := hcrpow.const_mul c⁻¹
    have hfun : (fun r : ℝ ↦ c⁻¹ * (c * r ^ s)) = fun r : ℝ ↦ r ^ s := by
      ext r; field_simp [hc]
    rwa [hfun] at hmul
  exact not_integrableOn_Ioi_rpow s hrpow

private def PolarDiff2 (V : ℝ → ℝ → ℝ) (r θ : ℝ) : Prop :=
  (∃ U ∈ 𝓝 r, ∀ ρ ∈ U, DifferentiableAt ℝ (fun s ↦ V s θ) ρ) ∧
    DifferentiableAt ℝ (fun ρ ↦ deriv (fun s ↦ V s θ) ρ) r ∧
    (∃ U ∈ 𝓝 θ, ∀ φ ∈ U, DifferentiableAt ℝ (fun ψ ↦ V r ψ) φ) ∧
    DifferentiableAt ℝ (fun φ ↦ deriv (fun ψ ↦ V r ψ) φ) θ

private theorem PolarDiff2.zero (r θ : ℝ) : PolarDiff2 (fun _ _ ↦ 0) r θ := by
  have hd0r : (fun ρ : ℝ ↦ deriv (fun _ : ℝ ↦ (0 : ℝ)) ρ) = fun _ ↦ 0 :=
    funext fun ρ ↦ deriv_const ρ 0
  have hd0θ : (fun φ : ℝ ↦ deriv (fun _ : ℝ ↦ (0 : ℝ)) φ) = fun _ ↦ 0 :=
    funext fun φ ↦ deriv_const φ 0
  exact ⟨⟨univ, univ_mem, fun _ _ ↦ differentiableAt_const 0⟩,
    by rw [hd0r]; exact differentiableAt_const 0,
    ⟨univ, univ_mem, fun _ _ ↦ differentiableAt_const 0⟩,
    by rw [hd0θ]; exact differentiableAt_const 0⟩

private theorem PolarDiff2.const_mul (c : ℝ) {V : ℝ → ℝ → ℝ} {r θ : ℝ}
    (hV : PolarDiff2 V r θ) : PolarDiff2 (fun ρ φ ↦ c * V ρ φ) r θ := by
  rcases hV with ⟨⟨Ur, hUr, hdUr⟩, hdr, ⟨Uθ, hUθ, hdUθ⟩, hdθ⟩
  have h1 : (fun ρ ↦ deriv (fun s ↦ c * V s θ) ρ) = fun ρ ↦ c * deriv (fun s ↦ V s θ) ρ :=
    funext fun _ ↦ deriv_const_mul_field c
  have h2 : (fun φ ↦ deriv (fun ψ ↦ c * V r ψ) φ) = fun φ ↦ c * deriv (fun ψ ↦ V r ψ) φ :=
    funext fun _ ↦ deriv_const_mul_field c
  exact ⟨⟨Ur, hUr, fun ρ hρ ↦ (hdUr ρ hρ).const_mul c⟩, by rw [h1]; exact hdr.const_mul c,
    ⟨Uθ, hUθ, fun φ hφ ↦ (hdUθ φ hφ).const_mul c⟩, by rw [h2]; exact hdθ.const_mul c⟩

private theorem PolarDiff2.add {V W : ℝ → ℝ → ℝ} {r θ : ℝ}
    (hV : PolarDiff2 V r θ) (hW : PolarDiff2 W r θ) :
    PolarDiff2 (fun ρ φ ↦ V ρ φ + W ρ φ) r θ := by
  rcases hV with ⟨⟨UrV, hUrV, hdUrV⟩, hV_rr, ⟨UθV, hUθV, hdUθV⟩, hV_θθ⟩
  rcases hW with ⟨⟨UrW, hUrW, hdUrW⟩, hW_rr, ⟨UθW, hUθW, hdUθW⟩, hW_θθ⟩
  have hr_ev : (fun ρ ↦ deriv (fun s ↦ V s θ + W s θ) ρ) =ᶠ[𝓝 r]
      fun ρ ↦ deriv (fun s ↦ V s θ) ρ + deriv (fun s ↦ W s θ) ρ := by
    filter_upwards [hUrV, hUrW] with ρ hρV hρW; exact deriv_add (hdUrV ρ hρV) (hdUrW ρ hρW)
  have hθ_ev : (fun φ ↦ deriv (fun ψ ↦ V r ψ + W r ψ) φ) =ᶠ[𝓝 θ]
      fun φ ↦ deriv (fun ψ ↦ V r ψ) φ + deriv (fun ψ ↦ W r ψ) φ := by
    filter_upwards [hUθV, hUθW] with φ hφV hφW; exact deriv_add (hdUθV φ hφV) (hdUθW φ hφW)
  exact ⟨⟨UrV ∩ UrW, inter_mem hUrV hUrW, fun ρ hρ ↦ (hdUrV ρ hρ.1).add (hdUrW ρ hρ.2)⟩,
    (hV_rr.add hW_rr).congr_of_eventuallyEq hr_ev,
    ⟨UθV ∩ UθW, inter_mem hUθV hUθW, fun φ hφ ↦ (hdUθV φ hφ.1).add (hdUθW φ hφ.2)⟩,
    (hV_θθ.add hW_θθ).congr_of_eventuallyEq hθ_ev⟩

private theorem polarLaplacian_add {V W : ℝ → ℝ → ℝ} {r θ : ℝ}
    (hV : PolarDiff2 V r θ) (hW : PolarDiff2 W r θ) :
    polarLaplacian (fun ρ φ ↦ V ρ φ + W ρ φ) r θ =
      polarLaplacian V r θ + polarLaplacian W r θ := by
  rcases hV with ⟨⟨UrV, hUrV, hdUrV⟩, hV_rr, ⟨UθV, hUθV, hdUθV⟩, hV_θθ⟩
  rcases hW with ⟨⟨UrW, hUrW, hdUrW⟩, hW_rr, ⟨UθW, hUθW, hdUθW⟩, hW_θθ⟩
  have hr_ev : (fun ρ ↦ deriv (fun s ↦ V s θ + W s θ) ρ) =ᶠ[𝓝 r]
      fun ρ ↦ deriv (fun s ↦ V s θ) ρ + deriv (fun s ↦ W s θ) ρ := by
    filter_upwards [hUrV, hUrW] with ρ hρV hρW; exact deriv_add (hdUrV ρ hρV) (hdUrW ρ hρW)
  have hθ_ev : (fun φ ↦ deriv (fun ψ ↦ V r ψ + W r ψ) φ) =ᶠ[𝓝 θ]
      fun φ ↦ deriv (fun ψ ↦ V r ψ) φ + deriv (fun ψ ↦ W r ψ) φ := by
    filter_upwards [hUθV, hUθW] with φ hφV hφW; exact deriv_add (hdUθV φ hφV) (hdUθW φ hφW)
  have hd_r0 : deriv (fun s ↦ V s θ + W s θ) r =
      deriv (fun s ↦ V s θ) r + deriv (fun s ↦ W s θ) r :=
    deriv_add (hdUrV r (mem_of_mem_nhds hUrV)) (hdUrW r (mem_of_mem_nhds hUrW))
  have hd_rr : deriv (fun ρ ↦ deriv (fun s ↦ V s θ + W s θ) ρ) r =
      deriv (fun ρ ↦ deriv (fun s ↦ V s θ) ρ) r +
        deriv (fun ρ ↦ deriv (fun s ↦ W s θ) ρ) r :=
    hr_ev.deriv_eq.trans (deriv_add hV_rr hW_rr)
  have hd_θθ : deriv (fun φ ↦ deriv (fun ψ ↦ V r ψ + W r ψ) φ) θ =
      deriv (fun φ ↦ deriv (fun ψ ↦ V r ψ) φ) θ +
        deriv (fun φ ↦ deriv (fun ψ ↦ W r ψ) φ) θ :=
    hθ_ev.deriv_eq.trans (deriv_add hV_θθ hW_θθ)
  rw [polarLaplacian_def, hd_rr, hd_r0, hd_θθ, polarLaplacian_def, polarLaplacian_def]; ring

private theorem polarLaplacian_const_mul (c : ℝ) (V : ℝ → ℝ → ℝ) (r θ : ℝ) :
    polarLaplacian (fun ρ φ ↦ c * V ρ φ) r θ = c * polarLaplacian V r θ := by
  have h1 : (fun ρ ↦ deriv (fun s ↦ c * V s θ) ρ) = fun ρ ↦ c * deriv (fun s ↦ V s θ) ρ :=
    funext fun _ ↦ deriv_const_mul_field c
  have h2 : (fun φ ↦ deriv (fun ψ ↦ c * V r ψ) φ) = fun φ ↦ c * deriv (fun ψ ↦ V r ψ) φ :=
    funext fun _ ↦ deriv_const_mul_field c
  rw [polarLaplacian_def, h1, h2, deriv_const_mul_field, deriv_const_mul_field,
    deriv_const_mul_field, polarLaplacian_def]
  ring

private theorem sectorAngleSolution_reg (v₀ v₁ α r θ : ℝ) :
    PolarDiff2 (sectorAngleSolution v₀ v₁ α) r θ := by
  have hr_const : (fun s : ℝ ↦ sectorAngleSolution v₀ v₁ α s θ) =
      fun _ ↦ v₀ + (v₁ - v₀) * (θ / α) := rfl
  have hr_dconst : (fun ρ : ℝ ↦ deriv (fun s ↦ sectorAngleSolution v₀ v₁ α s θ) ρ) =
      fun _ ↦ 0 := funext fun _ ↦ by rw [hr_const, deriv_const]
  have hθ_fun : (fun ψ : ℝ ↦ sectorAngleSolution v₀ v₁ α r ψ) =
      fun ψ ↦ v₀ + ((v₁ - v₀) / α) * ψ := by ext ψ; simp only [sectorAngleSolution_def]; ring
  have hθ_dconst : (fun φ : ℝ ↦ deriv (fun ψ ↦ sectorAngleSolution v₀ v₁ α r ψ) φ) =
      fun _ ↦ (v₁ - v₀) / α := funext fun φ ↦ by
    rw [hθ_fun]
    exact ((hasDerivAt_const φ v₀).add ((hasDerivAt_id φ).const_mul ((v₁ - v₀) / α))).deriv.trans
      (by ring)
  exact ⟨⟨univ, univ_mem, fun _ _ ↦ by rw [hr_const]; exact differentiableAt_const _⟩,
    by rw [hr_dconst]; exact differentiableAt_const _,
    ⟨univ, univ_mem, fun _ _ ↦ by
      rw [hθ_fun]; exact (differentiableAt_const _).add (differentiableAt_id.const_mul _)⟩,
    by rw [hθ_dconst]; exact differentiableAt_const _⟩

private theorem sectorLogMode_reg {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    PolarDiff2 sectorLogMode r θ := by
  have hθ_dconst : (fun φ : ℝ ↦ deriv (fun ψ ↦ sectorLogMode r ψ) φ) = fun _ ↦ 0 :=
    funext fun φ ↦ deriv_const φ (Real.log r)
  have hev : (fun ρ : ℝ ↦ deriv (fun s ↦ sectorLogMode s θ) ρ) =ᶠ[𝓝 r] fun ρ ↦ ρ⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with ρ hρ; exact (Real.hasDerivAt_log hρ.ne').deriv
  exact ⟨⟨Set.Ioi 0, isOpen_Ioi.mem_nhds hr, fun _ hρ ↦ Real.differentiableAt_log hρ.ne'⟩,
    ((hasDerivAt_inv hr.ne').differentiableAt).congr_of_eventuallyEq hev,
    ⟨univ, univ_mem, fun _ _ ↦ differentiableAt_const _⟩,
    by rw [hθ_dconst]; exact differentiableAt_const _⟩

private theorem sectorEigenMode_reg {r : ℝ} (hr : 0 < r) (α : ℝ) (k : ℤ) (θ : ℝ) :
    PolarDiff2 (sectorEigenMode α k) r θ := by
  set μ : ℝ := Real.pi * (k : ℝ) / α
  set S : ℝ := Real.sin (μ * θ)
  have harg : ∀ φ : ℝ, Real.pi * (k : ℝ) * φ / α = μ * φ := fun φ ↦ by dsimp only [μ]; ring
  have hr_eq : (fun s : ℝ ↦ sectorEigenMode α k s θ) = fun s ↦ s ^ μ * S := by
    ext s; simp only [sectorEigenMode_def, harg θ, S, μ]
  have hev_r : (fun ρ : ℝ ↦ deriv (fun s ↦ sectorEigenMode α k s θ) ρ) =ᶠ[𝓝 r]
      fun ρ ↦ μ * ρ ^ (μ - 1) * S := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with ρ hρ
    rw [hr_eq]; exact ((Real.hasDerivAt_rpow_const (Or.inl hρ.ne')).mul_const S).deriv
  have hθ_eq : (fun ψ : ℝ ↦ sectorEigenMode α k r ψ) = fun ψ ↦ r ^ μ * Real.sin (μ * ψ) := by
    ext ψ; simp only [sectorEigenMode_def, harg ψ, μ]
  have hθ_deriv : (fun φ : ℝ ↦ deriv (fun ψ ↦ sectorEigenMode α k r ψ) φ) =
      fun φ ↦ r ^ μ * (Real.cos (μ * φ) * μ) := funext fun φ ↦ by
    rw [hθ_eq]
    exact (((hasDerivAt_id φ).const_mul μ |>.congr_deriv (by ring)).sin.const_mul (r ^ μ)).deriv
  exact ⟨⟨Set.Ioi 0, isOpen_Ioi.mem_nhds hr, fun _ hρ ↦ by
      rw [hr_eq]; exact (Real.hasDerivAt_rpow_const (Or.inl hρ.ne')).differentiableAt.mul_const S⟩,
    (((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).differentiableAt.const_mul μ).mul_const
      S).congr_of_eventuallyEq hev_r,
    ⟨univ, univ_mem, fun φ _ ↦ by
      rw [hθ_eq]
      exact (Real.differentiable_sin.differentiableAt.comp φ
        (differentiableAt_id.const_mul μ)).const_mul (r ^ μ)⟩,
    by rw [hθ_deriv]; exact ((Real.differentiable_cos.differentiableAt.comp θ
        (differentiableAt_id.const_mul μ)).mul_const μ).const_mul (r ^ μ)⟩

/-! ### 4. Harmonic Superpositions, Boundary Values, and Unboundedness -/

/-- Finite linear combination of homogeneous sector eigenmodes `sectorEigenMode α k`. -/
def sectorModeSum (α : ℝ) (modes : List (ℤ × ℝ)) (r θ : ℝ) : ℝ :=
  (modes.map fun p ↦ p.2 * sectorEigenMode α p.1 r θ).sum

theorem sectorModeSum_def (α : ℝ) (modes : List (ℤ × ℝ)) (r θ : ℝ) :
    sectorModeSum α modes r θ = (modes.map fun p ↦ p.2 * sectorEigenMode α p.1 r θ).sum := by rfl

private theorem sectorModeSum_cons (α : ℝ) (p : ℤ × ℝ) (modes : List (ℤ × ℝ)) (r θ : ℝ) :
    sectorModeSum α (p :: modes) r θ =
      p.2 * sectorEigenMode α p.1 r θ + sectorModeSum α modes r θ := by
  simp [sectorModeSum_def]

private theorem sectorModeSum_reg {r : ℝ} (hr : 0 < r) (α : ℝ) (modes : List (ℤ × ℝ)) (θ : ℝ) :
    PolarDiff2 (sectorModeSum α modes) r θ := by
  induction modes with
  | nil => exact PolarDiff2.zero r θ
  | cons p ms ih =>
    have h1 : sectorModeSum α (p :: ms) =
        fun ρ φ ↦ p.2 * sectorEigenMode α p.1 ρ φ + sectorModeSum α ms ρ φ :=
      funext fun ρ ↦ funext fun φ ↦ sectorModeSum_cons α p ms ρ φ
    rw [h1]
    exact ((sectorEigenMode_reg hr α p.1 θ).const_mul p.2).add ih

/-- Any finite linear combination of sector eigenmodes is polar-harmonic for `0 < α` and
`0 < r`. -/
theorem polarLaplacian_sectorModeSum {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (modes : List (ℤ × ℝ)) (θ : ℝ) :
    polarLaplacian (sectorModeSum α modes) r θ = 0 := by
  induction modes with
  | nil =>
    have h0 : sectorModeSum α [] = fun _ _ ↦ 0 := rfl
    have hmul : α * r * polarLaplacian (sectorModeSum α []) r θ = 0 := by
      rw [h0, polarLaplacian_def]; simp
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hα.ne' hr.ne')
  | cons p ms ih =>
    have h1 : sectorModeSum α (p :: ms) =
        fun ρ φ ↦ p.2 * sectorEigenMode α p.1 ρ φ + sectorModeSum α ms ρ φ :=
      funext fun ρ ↦ funext fun φ ↦ sectorModeSum_cons α p ms ρ φ
    rw [h1, polarLaplacian_add ((sectorEigenMode_reg hr α p.1 θ).const_mul p.2)
      (sectorModeSum_reg hr α ms θ), polarLaplacian_const_mul,
      polarLaplacian_sectorEigenMode hα hr p.1 θ, ih]
    ring

/-- Superposition of the bounded angular solution, logarithmic mode, and eigenmode sum solves the
polar Laplace equation for `0 < α` and `0 < r`. -/
theorem polarLaplacian_sectorSuperposition (v₀ v₁ : ℝ) {α : ℝ} (hα : 0 < α) (c_log : ℝ)
    {r : ℝ} (hr : 0 < r) (modes : List (ℤ × ℝ)) (θ : ℝ) :
    polarLaplacian
        (fun ρ φ ↦ sectorAngleSolution v₀ v₁ α ρ φ + c_log * sectorLogMode ρ φ +
          sectorModeSum α modes ρ φ) r θ = 0 := by
  have hV := sectorAngleSolution_reg v₀ v₁ α r θ
  have hL := (sectorLogMode_reg hr θ).const_mul c_log
  rw [polarLaplacian_add (hV.add hL) (sectorModeSum_reg hr α modes θ), polarLaplacian_add hV hL,
    polarLaplacian_sectorAngleSolution v₀ v₁ hα hr θ, polarLaplacian_const_mul,
    polarLaplacian_sectorLogMode hr θ, polarLaplacian_sectorModeSum hα hr modes θ]
  ring

/-- Every finite eigenmode sum vanishes on both rays `θ = 0` and `θ = α` (`0 < α`, `0 < r`). -/
theorem sectorModeSum_boundary {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (modes : List (ℤ × ℝ)) :
    sectorModeSum α modes r 0 = 0 ∧ sectorModeSum α modes r α = 0 := by
  induction modes with
  | nil =>
    have hne : α * r ≠ 0 := mul_ne_zero hα.ne' hr.ne'
    exact ⟨(mul_eq_zero.mp (by simp [sectorModeSum_def])).resolve_left hne,
      (mul_eq_zero.mp (by simp [sectorModeSum_def])).resolve_left hne⟩
  | cons p ms ih =>
    rw [sectorModeSum_cons, sectorModeSum_cons, sectorEigenMode_zero hα hr p.1,
      sectorEigenMode_angle hα hr p.1, ih.1, ih.2]
    exact ⟨by ring, by ring⟩

/-- Adding any finite linear combination of sector eigenmodes preserves the Dirichlet boundary
values `v₀` at `θ = 0` and `v₁` at `θ = α` (`0 < α`, `0 < r`). -/
theorem sectorSuperposition_boundary_eq (v₀ v₁ : ℝ) {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (modes : List (ℤ × ℝ)) :
    (sectorAngleSolution v₀ v₁ α r 0 + sectorModeSum α modes r 0 = v₀) ∧
      (sectorAngleSolution v₀ v₁ α r α + sectorModeSum α modes r α = v₁) := by
  rcases sectorModeSum_boundary hα hr modes with ⟨h0, hα_eq⟩
  rw [h0, hα_eq, sectorAngleSolution_zero v₀ v₁ hα.ne' r,
    sectorAngleSolution_angle v₀ v₁ hα.ne' r]
  exact ⟨add_zero v₀, add_zero v₁⟩

/-- Boundary-trace counterexample for `c_log * sectorLogMode`: whenever `0 < α`, `c_log ≠ 0`,
`0 < r`, and `r ≠ 1`, adding `c_log * log r` alters the constant ray Dirichlet values `v₀` at
`θ = 0` and `v₁` at `θ = α`. -/
theorem sectorSuperposition_logMode_boundary_ne (v₀ v₁ : ℝ) {α c_log r : ℝ}
    (hα : 0 < α) (hc : c_log ≠ 0) (hr : 0 < r) (hr1 : r ≠ 1) (modes : List (ℤ × ℝ)) :
    sectorAngleSolution v₀ v₁ α r 0 + c_log * sectorLogMode r 0 + sectorModeSum α modes r 0 ≠ v₀ ∧
      sectorAngleSolution v₀ v₁ α r α + c_log * sectorLogMode r α +
        sectorModeSum α modes r α ≠ v₁ := by
  rcases sectorSuperposition_boundary_eq v₀ v₁ hα hr modes with ⟨hb0, hbα⟩
  have hlog : c_log * Real.log r ≠ 0 :=
    mul_ne_zero hc (Real.log_ne_zero_of_pos_of_ne_one hr hr1)
  constructor
  · intro heq
    rw [sectorLogMode_def] at heq
    exact hlog (by linarith)
  · intro heq
    rw [sectorLogMode_def] at heq
    exact hlog (by linarith)

/-- Concrete quarter-plane counterexample (`α = π / 2 ∈ (0, 2π)`, `v₀ = 0`, `v₁ = 1`, `c_log = 1`,
`r = 2`): `sectorAngleSolution 0 1 (π / 2) + sectorLogMode` is polar-harmonic on `{r > 0}` yet fails
both ray Dirichlet conditions `v(2, 0) = 0` and `v(2, π / 2) = 1`. -/
theorem sectorSuperposition_logMode_boundary_ne_two :
    0 < Real.pi / 2 ∧ Real.pi / 2 < 2 * Real.pi ∧ (0 : ℝ) < 2 ∧
      polarLaplacian
        (fun ρ φ ↦ sectorAngleSolution 0 1 (Real.pi / 2) ρ φ + sectorLogMode ρ φ)
        2 (Real.pi / 4) = 0 ∧
      sectorAngleSolution 0 1 (Real.pi / 2) 2 0 + sectorLogMode 2 0 ≠ 0 ∧
      sectorAngleSolution 0 1 (Real.pi / 2) 2 (Real.pi / 2) +
        sectorLogMode 2 (Real.pi / 2) ≠ 1 := by
  have hα : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hr : (0 : ℝ) < 2 := two_pos
  have hlap := polarLaplacian_sectorSuperposition 0 1 hα 1 hr [] (Real.pi / 4)
  simp only [one_mul, sectorModeSum_def, List.map_nil, List.sum_nil, add_zero] at hlap
  have hne := sectorSuperposition_logMode_boundary_ne 0 1 hα one_ne_zero hr (by norm_num) []
  simp only [one_mul, sectorModeSum_def, List.map_nil, List.sum_nil, add_zero] at hne
  exact ⟨hα, by linarith [Real.pi_pos], hr, hlap, hne.1, hne.2⟩

private theorem lt_abs_sectorAngleSolution_add {v₀ v₁ α r θ W M : ℝ}
    (h : M + |sectorAngleSolution v₀ v₁ α 1 θ| < |W|) :
    M < |sectorAngleSolution v₀ v₁ α r θ + W| := by
  have htri : |W| - |sectorAngleSolution v₀ v₁ α 1 θ| ≤
      |sectorAngleSolution v₀ v₁ α r θ + W| := by
    have hconst : |sectorAngleSolution v₀ v₁ α 1 θ| = |sectorAngleSolution v₀ v₁ α r θ| := rfl
    rw [hconst]
    simpa [sub_neg_eq_add, add_comm, abs_neg] using
      abs_sub_abs_le_abs_sub W (-sectorAngleSolution v₀ v₁ α r θ)
  linarith

/-- Logarithmic-mode unboundedness both near the vertex `r = 0` and as `r → ∞`: for `0 < α` and
`c_log ≠ 0`, `sectorAngleSolution v₀ v₁ α + c_log * sectorLogMode` exceeds every bound `M` on
`(0, δ) × (0, α)` (`0 < δ`) and on `(R₀, ∞) × (0, α)` (`0 < R₀`). -/
theorem unbounded_sectorAngleSolution_add_logMode {v₀ v₁ α c_log δ R₀ : ℝ}
    (hα : 0 < α) (hc : c_log ≠ 0) (hδ : 0 < δ) (hR₀ : 0 < R₀) (M : ℝ) :
    (∃ r ∈ Set.Ioo (0 : ℝ) δ, ∃ θ ∈ Set.Ioo (0 : ℝ) α,
      M < |sectorAngleSolution v₀ v₁ α r θ + c_log * sectorLogMode r θ|) ∧
      (∃ r ∈ Set.Ioi R₀, ∃ θ ∈ Set.Ioo (0 : ℝ) α,
        M < |sectorAngleSolution v₀ v₁ α r θ + c_log * sectorLogMode r θ|) := by
  let θ₀ : ℝ := α / 2
  have hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) α := ⟨half_pos hα, half_lt_self hα⟩
  set v_bnd : ℝ := |sectorAngleSolution v₀ v₁ α 1 θ₀|
  have hc_pos : 0 < |c_log| := abs_pos.mpr hc
  let B : ℝ := (max M 0 + v_bnd + 1) / |c_log|
  have hB_pos : 0 < B := div_pos (by positivity) hc_pos
  have hB_mul : M + v_bnd < |c_log| * B := by
    linarith [mul_div_cancel₀ (max M 0 + v_bnd + 1) hc_pos.ne', le_max_left M 0]
  constructor
  · let T₁ : ℝ := max B (-Real.log (δ / 2) + 1)
    have hT₁_pos : 0 < T₁ := lt_of_lt_of_le hB_pos (le_max_left _ _)
    have hr₁_lt : Real.exp (-T₁) < δ := calc
      Real.exp (-T₁) < Real.exp (Real.log (δ / 2)) :=
        Real.exp_lt_exp.mpr (by linarith [le_max_right B (-Real.log (δ / 2) + 1)])
      _ = δ / 2 := Real.exp_log (half_pos hδ)
      _ < δ := half_lt_self hδ
    refine ⟨Real.exp (-T₁), ⟨Real.exp_pos (-T₁), hr₁_lt⟩, θ₀, hθ₀,
      lt_abs_sectorAngleSolution_add ?_⟩
    rw [sectorLogMode_def, abs_mul, Real.log_exp, abs_neg, abs_of_pos hT₁_pos]
    exact hB_mul.trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) hc_pos.le)
  · let T₂ : ℝ := max B (Real.log R₀ + 1)
    have hT₂_pos : 0 < T₂ := lt_of_lt_of_le hB_pos (le_max_left _ _)
    have hr₂_gt : R₀ < Real.exp T₂ := calc
      R₀ = Real.exp (Real.log R₀) := (Real.exp_log hR₀).symm
      _ < Real.exp T₂ := Real.exp_lt_exp.mpr (by linarith [le_max_right B (Real.log R₀ + 1)])
    refine ⟨Real.exp T₂, hr₂_gt, θ₀, hθ₀, lt_abs_sectorAngleSolution_add ?_⟩
    rw [sectorLogMode_def, abs_mul, Real.log_exp, abs_of_pos hT₂_pos]
    exact hB_mul.trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) hc_pos.le)

/-- Unboundedness of `sectorAngleSolution + c * sectorEigenMode α k` on `Ioi 0 ×ˢ Ioo 0 α`
whenever `0 < α`, `k ≠ 0`, and `c ≠ 0` (witnessing non-uniqueness without growth bounds). -/
theorem unbounded_sectorAngleSolution_add_eigenMode {v₀ v₁ α c : ℝ} (hα : 0 < α)
    {k : ℤ} (hk : k ≠ 0) (hc : c ≠ 0) (M : ℝ) :
    ∃ r ∈ Set.Ioi (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) α,
      M < |sectorAngleSolution v₀ v₁ α r θ + c * sectorEigenMode α k r θ| := by
  have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  let θ₀ : ℝ := α / (2 * |(k : ℝ)|)
  have hk_abs_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hθ₀_pos : 0 < θ₀ := by dsimp [θ₀]; positivity
  have hθ₀_lt : θ₀ < α := div_lt_self hα (by linarith)
  have hsin_abs : |Real.sin (Real.pi * (k : ℝ) * θ₀ / α)| = 1 := by
    dsimp [θ₀]
    rcases lt_or_gt_of_ne hk_ne with hneg | hpos
    · rw [show Real.pi * (k : ℝ) * (α / (2 * |(k : ℝ)|)) / α = -(Real.pi / 2) by
        rw [abs_of_neg hneg]; field_simp [hα.ne', hk_ne],
        Real.sin_neg, Real.sin_pi_div_two, abs_neg, abs_one]
    · rw [show Real.pi * (k : ℝ) * (α / (2 * |(k : ℝ)|)) / α = Real.pi / 2 by
        rw [abs_of_pos hpos]; field_simp [hα.ne', hk_ne], Real.sin_pi_div_two, abs_one]
  set v_bnd : ℝ := |sectorAngleSolution v₀ v₁ α 1 θ₀|
  let μ : ℝ := Real.pi * (k : ℝ) / α
  have hμ_ne : μ ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero hk_ne) hα.ne'
  have hpow_unb : ∃ r : ℝ, 0 < r ∧ (M + v_bnd) / |c| < r ^ μ := by
    let T : ℝ := max 1 ((M + v_bnd) / |c| + 1)
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hT_gt : (M + v_bnd) / |c| < T := by linarith [le_max_right 1 ((M + v_bnd) / |c| + 1)]
    rcases lt_or_gt_of_ne hk_ne with hneg | hpos
    · refine ⟨T ^ μ⁻¹, Real.rpow_pos_of_pos hT_pos μ⁻¹, ?_⟩
      rwa [← Real.rpow_mul hT_pos.le, inv_mul_cancel₀ hμ_ne, Real.rpow_one]
    · have hμ_pos : 0 < μ := div_pos (mul_pos Real.pi_pos hpos) hα
      rcases ((tendsto_rpow_atTop hμ_pos).eventually_gt_atTop ((M + v_bnd) / |c|)).and
        (Ioi_mem_atTop 0) |>.exists with ⟨r, hr_gt, hr_pos⟩
      exact ⟨r, hr_pos, hr_gt⟩
  rcases hpow_unb with ⟨r, hr_pos, hr_big⟩
  refine ⟨r, hr_pos, θ₀, ⟨hθ₀_pos, hθ₀_lt⟩, lt_abs_sectorAngleSolution_add ?_⟩
  rw [sectorEigenMode_def, abs_mul, abs_mul, hsin_abs, mul_one,
    abs_of_pos (Real.rpow_pos_of_pos hr_pos μ), ← div_lt_iff₀' (abs_pos.mpr hc)]
  exact hr_big

/-! ### 5. Fourier-Sine Orthogonality and Growth Uniqueness for General Mode Sums -/

private theorem integral_cos_int_mul_pi_div {α : ℝ} (hα : 0 < α) (n : ℤ) :
    (∫ θ in (0 : ℝ)..α, Real.cos (Real.pi * (n : ℝ) * θ / α)) = if n = 0 then α else 0 := by
  split_ifs with hn
  · subst hn
    have hEq : EqOn (fun θ : ℝ ↦ Real.cos (Real.pi * ((0 : ℤ) : ℝ) * θ / α))
        (fun _ ↦ 1) (Set.uIcc 0 α) := fun θ _ ↦ by
      dsimp only
      rw [Int.cast_zero, mul_zero, zero_mul, (div_eq_iff hα.ne').mpr (zero_mul α).symm,
        Real.cos_zero]
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one]
  · have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    set w : ℝ := Real.pi * (n : ℝ) / α
    have hw : w ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero hn_ne) hα.ne'
    have harg : ∀ θ : ℝ, Real.pi * (n : ℝ) * θ / α = w * θ := fun θ ↦ by dsimp [w]; ring
    simp_rw [harg]
    have hderiv : ∀ θ ∈ Set.uIcc 0 α,
        HasDerivAt (fun φ : ℝ ↦ Real.sin (w * φ) / w) (Real.cos (w * θ)) θ := fun θ _ ↦
      (((hasDerivAt_id θ).const_mul w |>.congr_deriv (by ring)).sin.div_const w).congr_deriv
        (mul_div_cancel_right₀ _ hw)
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.cos (w * θ)) volume 0 α :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 α
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, Real.sin_zero,
      zero_div, sub_zero, show w * α = (n : ℝ) * Real.pi by dsimp [w]; field_simp [hα.ne'],
      Real.sin_int_mul_pi, zero_div]

/-- Fourier-sine orthogonality on `[0, α]` (`0 < α`) for integer mode indices `k, m` with
`m ≠ 0`. -/
theorem integral_sin_mode_mul_sin_mode {α : ℝ} (hα : 0 < α) (k : ℤ) {m : ℤ} (hm : m ≠ 0) :
    (∫ θ in (0 : ℝ)..α,
      Real.sin (Real.pi * (k : ℝ) * θ / α) * Real.sin (Real.pi * (m : ℝ) * θ / α)) =
      if k = m then α / 2 else if k = -m then -(α / 2) else 0 := by
  have hprod : (fun θ : ℝ ↦
      Real.sin (Real.pi * (k : ℝ) * θ / α) * Real.sin (Real.pi * (m : ℝ) * θ / α)) =
      fun θ : ℝ ↦ (1 / 2) * Real.cos (Real.pi * ((k - m : ℤ) : ℝ) * θ / α) -
        (1 / 2) * Real.cos (Real.pi * ((k + m : ℤ) : ℝ) * θ / α) := by
    ext θ
    have ha : Real.pi * (k : ℝ) * θ / α - Real.pi * (m : ℝ) * θ / α =
        Real.pi * ((k - m : ℤ) : ℝ) * θ / α := by push_cast; ring
    have hb : Real.pi * (k : ℝ) * θ / α + Real.pi * (m : ℝ) * θ / α =
        Real.pi * ((k + m : ℤ) : ℝ) * θ / α := by push_cast; ring
    have hcs := Real.cos_sub (Real.pi * (k : ℝ) * θ / α) (Real.pi * (m : ℝ) * θ / α)
    have hca := Real.cos_add (Real.pi * (k : ℝ) * θ / α) (Real.pi * (m : ℝ) * θ / α)
    rw [ha] at hcs; rw [hb] at hca; linarith
  have hi1 : IntervalIntegrable
      (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (Real.pi * ((k - m : ℤ) : ℝ) * θ / α)) volume 0 α :=
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const α))).intervalIntegrable 0 α
  have hi2 : IntervalIntegrable
      (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (Real.pi * ((k + m : ℤ) : ℝ) * θ / α)) volume 0 α :=
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const α))).intervalIntegrable 0 α
  rw [hprod, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_int_mul_pi_div hα (k - m),
    integral_cos_int_mul_pi_div hα (k + m)]
  by_cases hkm : k = m
  · subst hkm
    have hsum : k + k ≠ 0 := by omega
    simp [hsum]; ring
  · by_cases hknm : k = -m
    · subst hknm
      have hdiff : -m - m ≠ 0 := by omega
      simp [hkm, hdiff]; ring
    · have hdiff : k - m ≠ 0 := by omega
      have hsum : k + m ≠ 0 := by omega
      simp [hkm, hknm, hdiff, hsum]

/-- Total coefficient of mode index `k : ℤ` in a finite list `modes : List (ℤ × ℝ)`. -/
def modeCoeff (modes : List (ℤ × ℝ)) (k : ℤ) : ℝ :=
  match modes with
  | [] => 0
  | p :: ms => (if p.1 = k then p.2 else 0) + modeCoeff ms k

private theorem modeCoeff_eq_zero_of_notMem {modes : List (ℤ × ℝ)} {k : ℤ}
    (h : k ∉ modes.map Prod.fst) : modeCoeff modes k = 0 := by
  induction modes with
  | nil => rfl
  | cons p ms ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : p.1 ≠ k := Ne.symm h.1
    simp [modeCoeff, hne, ih h.2]

private theorem modeCoeff_eq_snd_of_nodup {modes : List (ℤ × ℝ)}
    (hnodup : (modes.map Prod.fst).Nodup) {p : ℤ × ℝ} (hp : p ∈ modes) :
    modeCoeff modes p.1 = p.2 := by
  induction modes with
  | nil => cases hp
  | cons q ms ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp [modeCoeff, modeCoeff_eq_zero_of_notMem hnodup.1]
    · have hq_ne : q.1 ≠ p.1 := fun heq ↦ hnodup.1 (heq ▸ List.mem_map_of_mem hmem)
      simp [modeCoeff, hq_ne, ih hnodup.2 hmem]

private theorem continuous_sectorModeSum_angle (α : ℝ) (modes : List (ℤ × ℝ)) (r : ℝ) :
    Continuous (fun θ : ℝ ↦ sectorModeSum α modes r θ) := by
  induction modes with
  | nil =>
    have h0 : (fun θ : ℝ ↦ sectorModeSum α [] r θ) = fun _ ↦ 0 := rfl
    rw [h0]; exact continuous_const
  | cons p ms ih =>
    have h1 : (fun θ : ℝ ↦ sectorModeSum α (p :: ms) r θ) =
        fun θ ↦ p.2 * (r ^ (Real.pi * (p.1 : ℝ) / α) *
          Real.sin (Real.pi * (p.1 : ℝ) * θ / α)) + sectorModeSum α ms r θ :=
      funext fun θ ↦ sectorModeSum_cons α p ms r θ
    rw [h1]
    exact (continuous_const.mul (continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).div_const α)))).add ih

private theorem fourier_sin_sectorModeSum {α : ℝ} (hα : 0 < α) (r : ℝ)
    (modes : List (ℤ × ℝ)) {m : ℤ} (hm : m ≠ 0) :
    (2 / α) * (∫ θ in (0 : ℝ)..α,
        sectorModeSum α modes r θ * Real.sin (Real.pi * (m : ℝ) * θ / α)) =
      modeCoeff modes m * r ^ (Real.pi * (m : ℝ) / α) -
        modeCoeff modes (-m) * r ^ (-(Real.pi * (m : ℝ) / α)) := by
  induction modes with
  | nil =>
    have h0 : (fun θ : ℝ ↦ sectorModeSum α [] r θ * Real.sin (Real.pi * (m : ℝ) * θ / α)) =
        fun _ ↦ 0 := by ext θ; simp [sectorModeSum_def]
    rw [h0, intervalIntegral.integral_zero, mul_zero]; simp [modeCoeff]
  | cons p ms ih =>
    have hsplit : (fun θ : ℝ ↦ sectorModeSum α (p :: ms) r θ *
          Real.sin (Real.pi * (m : ℝ) * θ / α)) =
        fun θ : ℝ ↦ (p.2 * r ^ (Real.pi * (p.1 : ℝ) / α)) *
          (Real.sin (Real.pi * (p.1 : ℝ) * θ / α) * Real.sin (Real.pi * (m : ℝ) * θ / α)) +
          sectorModeSum α ms r θ * Real.sin (Real.pi * (m : ℝ) * θ / α) := by
      ext θ; rw [sectorModeSum_cons, sectorEigenMode_def]; ring
    have hsin_cont : Continuous (fun θ : ℝ ↦ Real.sin (Real.pi * (m : ℝ) * θ / α)) :=
      Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const α)
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦ (p.2 * r ^ (Real.pi * (p.1 : ℝ) / α)) *
        (Real.sin (Real.pi * (p.1 : ℝ) * θ / α) * Real.sin (Real.pi * (m : ℝ) * θ / α)))
        volume 0 α :=
      (continuous_const.mul ((Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).div_const α)).mul hsin_cont)).intervalIntegrable 0 α
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ sectorModeSum α ms r θ *
        Real.sin (Real.pi * (m : ℝ) * θ / α)) volume 0 α :=
      ((continuous_sectorModeSum_angle α ms r).mul hsin_cont).intervalIntegrable 0 α
    rw [hsplit, intervalIntegral.integral_add hi1 hi2, mul_add, ih,
      intervalIntegral.integral_const_mul, integral_sin_mode_mul_sin_mode hα p.1 hm]
    change _ = ((if p.1 = m then p.2 else 0) + modeCoeff ms m) * r ^ (Real.pi * (m : ℝ) / α) -
      ((if p.1 = -m then p.2 else 0) + modeCoeff ms (-m)) * r ^ (-(Real.pi * (m : ℝ) / α))
    by_cases hpm : p.1 = m
    · have hpnm : p.1 ≠ -m := by omega
      rw [ite_eq_left hpm, ite_eq_left hpm, ite_eq_right hpnm, hpm]
      field_simp [hα.ne']; ring
    · by_cases hpnm : p.1 = -m
      · rw [ite_eq_right hpm, ite_eq_left hpnm, ite_eq_right hpm, ite_eq_left hpnm, hpnm,
          Int.cast_neg]
        rw [show Real.pi * -(m : ℝ) / α = -(Real.pi * (m : ℝ) / α) by ring]
        field_simp [hα.ne']; ring
      · rw [ite_eq_right hpm, ite_eq_right hpnm, ite_eq_right hpm, ite_eq_right hpnm]; ring

private theorem modeCoeff_pos_neg_eq_zero_of_subcritical_growth {v₀ v₁ α : ℝ} (hα : 0 < α)
    {modes : List (ℤ × ℝ)} {B : ℝ → ℝ}
    (hB_inf : Tendsto (fun r ↦ B r * r ^ (-(Real.pi / α))) atTop (nhds 0))
    (hB_zero : Tendsto (fun r ↦ B r * r ^ (Real.pi / α)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (h_est : ∀ r > 0, ∀ θ ∈ Set.Ioo 0 α,
      |sectorAngleSolution v₀ v₁ α r θ + sectorModeSum α modes r θ| ≤ B r)
    {m : ℤ} (hm : 0 < m) :
    modeCoeff modes m = 0 ∧ modeCoeff modes (-m) = 0 := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hm
  set μ : ℝ := Real.pi * (m : ℝ) / α
  have hπ_div : 0 < Real.pi / α := div_pos Real.pi_pos hα
  have hμ_ge : Real.pi / α ≤ μ := by
    dsimp [μ]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right Real.pi_pos.le hm_ge) hα.le
  have hμ_pos : 0 < μ := hπ_div.trans_le hμ_ge
  let u : ℝ → ℝ → ℝ := fun r θ ↦ sectorAngleSolution v₀ v₁ α r θ + sectorModeSum α modes r θ
  let s : ℝ → ℝ := fun θ ↦ Real.sin (Real.pi * (m : ℝ) * θ / α)
  have hs_cont : Continuous s :=
    Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const α)
  set a₀ : ℝ := (2 / α) * ∫ θ in (0 : ℝ)..α, sectorAngleSolution v₀ v₁ α 1 θ * s θ
  let I : ℝ → ℝ := fun r ↦ (2 / α) * ∫ θ in (0 : ℝ)..α, u r θ * s θ
  have hI_eq : ∀ r : ℝ,
      I r = a₀ + modeCoeff modes m * r ^ μ - modeCoeff modes (-m) * r ^ (-μ) := fun r ↦ by
    have hsplit : (fun θ ↦ u r θ * s θ) =
        fun θ ↦ sectorAngleSolution v₀ v₁ α 1 θ * s θ + sectorModeSum α modes r θ * s θ := by
      ext θ; dsimp [u]; rw [sectorAngleSolution_radial_indep v₀ v₁ α r 1 θ]; ring
    have hi1 : IntervalIntegrable (fun θ ↦ sectorAngleSolution v₀ v₁ α 1 θ * s θ) volume 0 α :=
      ((continuous_const.add (continuous_const.mul (continuous_id.div_const α))).mul
        hs_cont).intervalIntegrable 0 α
    have hi2 : IntervalIntegrable (fun θ ↦ sectorModeSum α modes r θ * s θ) volume 0 α :=
      ((continuous_sectorModeSum_angle α modes r).mul hs_cont).intervalIntegrable 0 α
    dsimp only [I]
    rw [hsplit, intervalIntegral.integral_add hi1 hi2, mul_add,
      fourier_sin_sectorModeSum hα r modes hm_ne]
    dsimp only [a₀, μ]; ring
  have hB_nonneg : ∀ {r : ℝ}, 0 < r → 0 ≤ B r := fun {r} hr ↦
    (abs_nonneg _).trans (h_est r hr (α / 2) ⟨half_pos hα, half_lt_self hα⟩)
  have hI_le : ∀ {r : ℝ}, 0 < r → |I r| ≤ 2 * B r := fun {r} hr ↦ by
    have h_uIoc : ∀ θ ∈ Set.uIoc 0 α, ‖u r θ * s θ‖ ≤ B r := fun θ hθ ↦ by
      rw [Set.uIoc_of_le hα.le] at hθ
      rw [Real.norm_eq_abs, abs_mul]
      rcases lt_or_eq_of_le hθ.2 with hlt | hθ_eq
      · calc |u r θ| * |s θ| ≤ B r * 1 :=
              mul_le_mul (h_est r hr θ ⟨hθ.1, hlt⟩) (Real.abs_sin_le_one _)
                (abs_nonneg _) (hB_nonneg hr)
          _ = B r := mul_one _
      · have hsα : s α = 0 := by
          dsimp [s]
          rw [mul_div_cancel_right₀ _ hα.ne', mul_comm Real.pi (m : ℝ), Real.sin_int_mul_pi]
        rw [hθ_eq, hsα, abs_zero, mul_zero]; exact hB_nonneg hr
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const h_uIoc
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hα] at hnorm
    dsimp only [I]
    rw [abs_mul, abs_of_pos (div_pos two_pos hα)]
    calc (2 / α) * |∫ θ in (0 : ℝ)..α, u r θ * s θ|
        ≤ (2 / α) * (B r * α) := mul_le_mul_of_nonneg_left hnorm (div_nonneg zero_le_two hα.le)
      _ = 2 * B r := by field_simp [hα.ne']
  have hrpow_neg_tend : ∀ {p : ℝ}, 0 < p → Tendsto (fun r : ℝ ↦ r ^ (-p)) atTop (nhds 0) :=
    fun {p} hp ↦ by
      refine ((tendsto_rpow_atTop hp).inv_tendsto_atTop).congr' ?_
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr
      exact (Real.rpow_neg (mem_Ioi.mp hr).le p).symm
  have h_cm : modeCoeff modes m = 0 := by
    have hsqz : Tendsto (fun r : ℝ ↦ |I r * r ^ (-μ)|) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hB_inf.const_mul 2)
        (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      filter_upwards [Ici_mem_atTop (1 : ℝ)] with r hr1
      have hr : 0 < r := zero_lt_one.trans_le hr1
      have hpow_le : r ^ (-μ) ≤ r ^ (-(Real.pi / α)) := by
        rw [Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (neg_le_neg hμ_ge) (Real.log_nonneg hr1))
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr (-μ))]
      calc |I r| * r ^ (-μ) ≤ (2 * B r) * r ^ (-(Real.pi / α)) :=
            mul_le_mul (hI_le hr) hpow_le (Real.rpow_pos_of_pos hr (-μ)).le
              (mul_nonneg zero_le_two (hB_nonneg hr))
        _ = 2 * (B r * r ^ (-(Real.pi / α))) := by ring
    have hlim0 : Tendsto (fun r : ℝ ↦ I r * r ^ (-μ)) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hsqz
    have hlim_alg : Tendsto (fun r : ℝ ↦ I r * r ^ (-μ)) atTop (nhds (modeCoeff modes m)) := by
      have htarget : Tendsto
          (fun r : ℝ ↦ a₀ * r ^ (-μ) + modeCoeff modes m - modeCoeff modes (-m) * r ^ (-(2 * μ)))
          atTop (nhds (modeCoeff modes m)) := by
        simpa using (((hrpow_neg_tend hμ_pos).const_mul a₀).add tendsto_const_nhds).sub
          ((hrpow_neg_tend (by linarith : 0 < 2 * μ)).const_mul (modeCoeff modes (-m)))
      refine htarget.congr' ?_
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr
      have hr_pos : 0 < r := mem_Ioi.mp hr
      have h1 : r ^ μ * r ^ (-μ) = 1 := by
        rw [← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero]
      have h2 : r ^ (-μ) * r ^ (-μ) = r ^ (-(2 * μ)) := by
        rw [← Real.rpow_add hr_pos, show -μ + -μ = -(2 * μ) by ring]
      rw [hI_eq r]
      linear_combination -modeCoeff modes m * h1 + modeCoeff modes (-m) * h2
    exact tendsto_nhds_unique hlim_alg hlim0
  have h_cnm : modeCoeff modes (-m) = 0 := by
    have hsqz : Tendsto (fun r : ℝ ↦ |I r * r ^ μ|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hB_zero.const_mul 2)
        (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have hpow_le : r ^ μ ≤ r ^ (Real.pi / α) := by
        rw [Real.rpow_def_of_pos hr.1, Real.rpow_def_of_pos hr.1]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hμ_ge (Real.log_nonpos hr.1.le hr.2.le))
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr.1 μ)]
      calc |I r| * r ^ μ ≤ (2 * B r) * r ^ (Real.pi / α) :=
            mul_le_mul (hI_le hr.1) hpow_le (Real.rpow_pos_of_pos hr.1 μ).le
              (mul_nonneg zero_le_two (hB_nonneg hr.1))
        _ = 2 * (B r * r ^ (Real.pi / α)) := by ring
    have hlim0 : Tendsto (fun r : ℝ ↦ I r * r ^ μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hsqz
    have hrpow0 : Tendsto (fun r : ℝ ↦ r ^ μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc0 : Tendsto (fun r : ℝ ↦ r ^ μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ μ)) :=
        (Real.continuousAt_rpow_const 0 μ (Or.inr hμ_pos.le)).tendsto.mono_left nhdsWithin_le_nhds
      rwa [Real.zero_rpow hμ_pos.ne'] at hc0
    have hlim_alg : Tendsto (fun r : ℝ ↦ I r * r ^ μ) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-modeCoeff modes (-m))) := by
      have htarget : Tendsto (fun r : ℝ ↦ a₀ * r ^ μ - modeCoeff modes (-m))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-modeCoeff modes (-m))) := by
        simpa using (hrpow0.const_mul a₀).sub tendsto_const_nhds
      refine htarget.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr_pos : 0 < r := mem_Ioi.mp hr
      have h1 : r ^ (-μ) * r ^ μ = 1 := by
        rw [← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero]
      rw [hI_eq r, h_cm, zero_mul, add_zero]
      linear_combination modeCoeff modes (-m) * h1
    have hneg : -modeCoeff modes (-m) = 0 := tendsto_nhds_unique hlim_alg hlim0
    linarith
  exact ⟨h_cm, h_cnm⟩

private theorem sectorModeSum_eq_zero_of_all_coeff_zero (α : ℝ) {modes : List (ℤ × ℝ)}
    (h : ∀ p ∈ modes, p.2 = 0) (r θ : ℝ) :
    sectorModeSum α modes r θ = 0 := by
  induction modes with
  | nil => rfl
  | cons p ms ih =>
    rw [sectorModeSum_cons, h p (List.mem_cons_self ..), zero_mul, zero_add]
    exact ih fun q hq ↦ h q (List.mem_cons_of_mem p hq)

/-- Growth uniqueness for general finite eigenmode linear combinations (`main.tex` line 1554): if
`modes` has pairwise distinct nonzero integer indices and
`sectorAngleSolution v₀ v₁ α + sectorModeSum α modes` is `o(r ^ (π / α))` as `r → ∞` and
`o(r ^ (-π / α))` as `r → 0⁺` uniformly in `θ ∈ (0, α)`, then every coefficient in `modes` vanishes
and the perturbation is identically zero on `{r > 0}`. -/
theorem coeff_eq_zero_of_subcritical_growth_sectorModeSum {v₀ v₁ α : ℝ} (hα : 0 < α)
    {modes : List (ℤ × ℝ)} (hnodup : (modes.map Prod.fst).Nodup)
    (hnonzero : ∀ p ∈ modes, p.1 ≠ 0) {B : ℝ → ℝ}
    (hB_inf : Tendsto (fun r ↦ B r * r ^ (-(Real.pi / α))) atTop (nhds 0))
    (hB_zero : Tendsto (fun r ↦ B r * r ^ (Real.pi / α)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (h_est : ∀ r > 0, ∀ θ ∈ Set.Ioo 0 α,
      |sectorAngleSolution v₀ v₁ α r θ + sectorModeSum α modes r θ| ≤ B r) :
    (∀ p ∈ modes, p.2 = 0) ∧ ∀ r > 0, ∀ θ : ℝ, sectorModeSum α modes r θ = 0 := by
  have hcoeff : ∀ p ∈ modes, p.2 = 0 := fun p hp ↦ by
    have hp_ne : p.1 ≠ 0 := hnonzero p hp
    rw [← modeCoeff_eq_snd_of_nodup hnodup hp]
    rcases lt_or_gt_of_ne hp_ne with hneg | hpos
    · have hm : 0 < -p.1 := neg_pos.mpr hneg
      have hpair := modeCoeff_pos_neg_eq_zero_of_subcritical_growth hα hB_inf hB_zero h_est hm
      simpa using hpair.2
    · exact (modeCoeff_pos_neg_eq_zero_of_subcritical_growth hα hB_inf hB_zero h_est hpos).1
  exact ⟨hcoeff, fun r _ θ ↦ sectorModeSum_eq_zero_of_all_coeff_zero α hcoeff r θ⟩

/-- Boundedness uniqueness for general finite eigenmode linear combinations: if `modes` has pairwise
distinct nonzero integer indices and `sectorAngleSolution v₀ v₁ α + sectorModeSum α modes` is
bounded on `Ioi 0 ×ˢ Ioo 0 α`, then every coefficient in `modes` is zero. -/
theorem coeff_eq_zero_of_bounded_sectorModeSum {v₀ v₁ α M : ℝ} (hα : 0 < α)
    {modes : List (ℤ × ℝ)} (hnodup : (modes.map Prod.fst).Nodup)
    (hnonzero : ∀ p ∈ modes, p.1 ≠ 0)
    (hbnd : ∀ r > 0, ∀ θ ∈ Set.Ioo 0 α,
      |sectorAngleSolution v₀ v₁ α r θ + sectorModeSum α modes r θ| ≤ M) :
    (∀ p ∈ modes, p.2 = 0) ∧ ∀ r > 0, ∀ θ : ℝ, sectorModeSum α modes r θ = 0 := by
  have hπ_div : 0 < Real.pi / α := div_pos Real.pi_pos hα
  have h_inf : Tendsto (fun r : ℝ ↦ M * r ^ (-(Real.pi / α))) atTop (nhds 0) := by
    have hrpow : Tendsto (fun r : ℝ ↦ r ^ (-(Real.pi / α))) atTop (nhds 0) := by
      refine ((tendsto_rpow_atTop hπ_div).inv_tendsto_atTop).congr' ?_
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr
      exact (Real.rpow_neg (mem_Ioi.mp hr).le (Real.pi / α)).symm
    simpa using hrpow.const_mul M
  have h_zero :
      Tendsto (fun r : ℝ ↦ M * r ^ (Real.pi / α)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc0 :
        Tendsto (fun r : ℝ ↦ r ^ (Real.pi / α)) (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((0 : ℝ) ^ (Real.pi / α))) :=
      (Real.continuousAt_rpow_const 0 (Real.pi / α) (Or.inr hπ_div.le)).tendsto.mono_left
        nhdsWithin_le_nhds
    rw [Real.zero_rpow hπ_div.ne'] at hc0
    simpa using hc0.const_mul M
  exact coeff_eq_zero_of_subcritical_growth_sectorModeSum hα hnodup hnonzero h_inf h_zero hbnd

/-- Every nontrivial finite linear combination of nonzero sector eigenmodes produces an unbounded
solution `sectorAngleSolution v₀ v₁ α + sectorModeSum α modes` on `Ioi 0 ×ˢ Ioo 0 α`. -/
theorem unbounded_sectorAngleSolution_add_sectorModeSum {v₀ v₁ α : ℝ} (hα : 0 < α)
    {modes : List (ℤ × ℝ)} (hnodup : (modes.map Prod.fst).Nodup)
    (hnonzero : ∀ p ∈ modes, p.1 ≠ 0) (hne : ∃ p ∈ modes, p.2 ≠ 0) (M : ℝ) :
    ∃ r ∈ Set.Ioi (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) α,
      M < |sectorAngleSolution v₀ v₁ α r θ + sectorModeSum α modes r θ| := by
  by_contra hnot
  push Not at hnot
  have hzero := (coeff_eq_zero_of_bounded_sectorModeSum hα hnodup hnonzero
    fun r hr θ hθ ↦ hnot r hr θ hθ).1
  rcases hne with ⟨p, hp, hp2⟩
  exact hp2 (hzero p hp)

end Papers.arxiv_2409_07954

end
