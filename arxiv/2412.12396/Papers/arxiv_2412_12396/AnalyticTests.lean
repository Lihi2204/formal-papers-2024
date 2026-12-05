module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Golo A. Wimmer, Ben S. Southworth, Koki Sagiyama, Xian-Zhu Tang, "An accurate SUPG-stabilized
continuous Galerkin discretization for anisotropic heat flux in magnetic confinement fusion",
arXiv:2412.12396, https://arxiv.org/abs/2412.12396. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_12396.Operators

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Test Solutions, Tokamak Limiter, and Braginskii Non-Dimensionalization

This module formalizes the exact analytical PDE solutions, physical tokamak parameterizations,
Braginskii plasma transport non-dimensionalization identities, and errata counterexamples from
Section 4 and Appendix A of `arXiv:2412.12396`:

1. **Convergence test**:
   - Transverse profile `f(y) = (1 - cos(2π y)) / 2`, repaired Gaussian profile
     `f(y) exp(-(x - 1/2)^2 / σ^2)` (and symmetry about `x = 1/2`), counterexample showing the
     un-squared literal exponent in `\eqref{Gaussian_analytic}` breaks reflection symmetry,
     1D separated-variables Fourier series `fourierSeries1D`, exact verification of
     `∂_t T_F = κ_∥ ∂_x^2 T_F`, counterexample showing the missing `n^2` factor in the literal
     source formula `fourierSeries1DOrig` violates the 1D heat equation, and relative $L^2$ error.
2. **Magnetic flux surface exact solution**:
   - Exact 1D similarity heat-kernel solution `fluxSurfaceExactTemp` along field lines `ζ ∈ (-1, 1)`
     with background temperature `T_b` outside `(-1, 1)`, exact verification of
     `∂_t T = κ_∥ ∂_ξ^2 T`, and explicit counterexample showing the extra square root in the
     exponent denominator of literal `\eqref{flux_solution}` (`fluxSurfaceExactTempOrig`) violates
     `∂_t T = κ_∥ ∂_ξ^2 T` for `t > 0`.
3. **Tokamak equilibrium**:
   - Smooth Braginskii upper limiter `tokamakLimiter` and parallel conductivity `tokamakKappaPar`,
     upper bounds `f(T) < T_l` and `f(T) < T`, asymptotic bounds `T_l - σ_l log 2 ≤ f(T) < T_l`
     for `T ≥ T_l` and `T - σ_l log 2 ≤ f(T) < T` for `T ≤ T_l`, steady-state invariance of
     flux-aligned temperature profiles when `κ_⊥ = 0`, and relative total available temperature
     `relTotalAvailableTemp`.
4. **Tokamak perturbation**:
   - Smooth `tanh` temporal ramp and compactly supported cosine-bell spatial forcing source,
     boundedness in `(0, 1)`, nonnegativity, and compact support outside `ρ < 1 / f_ρ`.
5. **Braginskii non-dimensionalization**:
   - Exact non-dimensional scaling identities for collisional time `τ_i`, gyrofrequency `ω_i`,
     parallel conductivity `κ_{i_∥} = κ_{i_{∥0}} T̃^{5/2}`, perpendicular conductivity
     `κ_{i_⊥} = κ_{i_{⊥0}} ñ^2 T̃^{-1/2} |B̃|^{-2}`, diffusive time scale parameters `K_∥`, `K_⊥`,
     and explicit counterexample `4^{5/2} ≠ 4^{3/2}` documenting the exponent typo in eq. (A.7b).

## Main declarations

- Section 4.1: `gaussianTransverseProfile`, `gaussianInitialTempOrig`,
  `gaussianInitialTempRepaired`, `gaussianInitialTempRepaired_symm`,
  `gaussianInitialTempOrig_not_symm`, `fourierSeries1DOrig`, `fourierSeries1D`,
  `hasDerivAt_fourierSeries1D_t`, `hasDerivAt_fourierSeries1D_xx`,
  `fourierSeries1D_satisfies_heat_eq`, `fourierSeries1DOrig_not_heat_eq`, `relL2Error`,
  `relL2Error_nonneg`, `relL2Error_self`.
- Section 4.2: `fluxSurfaceExactTempOrig`, `fluxSurfaceExactTemp`,
  `fluxSurfaceExactTemp_eq_background_outside`, `hasDerivAt_fluxSurfaceExactTemp_t`,
  `hasDerivAt_fluxSurfaceExactTemp_ξ`, `hasDerivAt_fluxSurfaceExactTemp_ξξ`,
  `fluxSurfaceExactTemp_satisfies_heat_eq`, `fluxSurfaceExactTempOrig_not_heat_eq`.
- Section 4.3: `tokamakLimiter`, `tokamakKappaPar`, `tokamakLimiter_lt_Tl`,
  `tokamakLimiter_lt_self`, `tokamakLimiter_sub_Tl_bounds`, `tokamakLimiter_sub_self_bounds`,
  `isStrongAnisotropicHeatSol_of_fluxAligned`, `relTotalAvailableTemp`,
  `relTotalAvailableTemp_initial`, `relTotalAvailableTemp_background`.
- Section 4.4: `perturbationTimeFactor`, `perturbationSpaceFactor`, `perturbationSource`,
  `perturbationTimeFactor_mem_Ioo`, `perturbationSpaceFactor_nonneg`,
  `perturbationSpaceFactor_zero_of_ge`, `perturbationSource_nonneg`.
- Appendix A: `braginskiiTau`, `braginskiiOmega`, `braginskiiKappaPar`, `braginskiiKappaPerp`,
  `nondimParallelFactor`, `nondimPerpFactor`, `braginskiiTau_nondim`, `braginskiiOmega_nondim`,
  `braginskiiKappaPar_nondim`, `braginskiiKappaPerp_nondim`,
  `braginskiiKappaPar_nondim_erratum_counterexample`.

## Source correspondence

Corresponds to `Anisotropic_CG_SUPG.tex` (arXiv:2412.12396):
- `\label{Gaussian_analytic}`: `gaussianTransverseProfile`, `gaussianInitialTempOrig`,
  `gaussianInitialTempRepaired`, `gaussianInitialTempRepaired_symm`,
  `gaussianInitialTempOrig_not_symm`, `fourierSeries1DOrig`, `fourierSeries1D`,
  `fourierSeries1D_satisfies_heat_eq`, `fourierSeries1DOrig_not_heat_eq`.
- `\label{relative_L2_error}`: `relL2Error`, `relL2Error_nonneg`, `relL2Error_self`.
- `\label{flux_solution}`: `fluxSurfaceExactTempOrig`, `fluxSurfaceExactTemp`,
  `fluxSurfaceExactTemp_eq_background_outside`, `fluxSurfaceExactTemp_satisfies_heat_eq`,
  `fluxSurfaceExactTempOrig_not_heat_eq`.
- `\label{k_par_tokamak}`: `tokamakLimiter`, `tokamakKappaPar`, `tokamakLimiter_lt_Tl`,
  `tokamakLimiter_lt_self`, `tokamakLimiter_sub_Tl_bounds`, `tokamakLimiter_sub_self_bounds`,
  `isStrongAnisotropicHeatSol_of_fluxAligned`.
- `\label{rel_tot_t}`: `relTotalAvailableTemp`, `relTotalAvailableTemp_initial`,
  `relTotalAvailableTemp_background`.
- `\label{pert_sexpr}`: `perturbationTimeFactor`, `perturbationSpaceFactor`,
  `perturbationSource`, `perturbationTimeFactor_mem_Ioo`, `perturbationSpaceFactor_nonneg`,
  `perturbationSpaceFactor_zero_of_ge`, `perturbationSource_nonneg`.
- `\label{p_eqn_full}`,
  `\label{T_eqn_orig_nondim}`: `braginskiiTau`, `braginskiiOmega`, `braginskiiKappaPar`,
  `braginskiiKappaPerp`, `nondimParallelFactor`, `nondimPerpFactor`, `braginskiiTau_nondim`,
  `braginskiiOmega_nondim`, `braginskiiKappaPar_nondim`, `braginskiiKappaPerp_nondim`,
  `braginskiiKappaPar_nondim_erratum_counterexample`.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2412_12396

/-! ### 1. Section 4.1 Convergence Test: Gaussian Profile & 1D Fourier Solution -/

section ConvergenceTest

/-- Transverse profile `f(y) = (1 - cos(2π y)) / 2` in `\eqref{Gaussian_analytic}`. -/
noncomputable def gaussianTransverseProfile (y : ℝ) : ℝ :=
  (1 - Real.cos (2 * Real.pi * y)) / 2

/-- Literal initial temperature expression `f(y) exp(-(x - 1/2) / σ^2)` printed in
`\eqref{Gaussian_analytic}` (without the square on `x - 1/2`). -/
noncomputable def gaussianInitialTempOrig (σ x y : ℝ) : ℝ :=
  gaussianTransverseProfile y * Real.exp (-(x - 1 / 2) / σ ^ 2)

/-- Repaired Gaussian initial temperature `f(y) exp(-(x - 1/2)^2 / σ^2)` symmetric about
`x = 1/2`. -/
noncomputable def gaussianInitialTempRepaired (σ x y : ℝ) : ℝ :=
  gaussianTransverseProfile y * Real.exp (-((x - 1 / 2) ^ 2) / σ ^ 2)

/-- The repaired Gaussian profile is symmetric under reflection `x ↦ 1 - x` about `x = 1/2`. -/
theorem gaussianInitialTempRepaired_symm (σ x y : ℝ) :
    gaussianInitialTempRepaired σ (1 - x) y = gaussianInitialTempRepaired σ x y := by
  simp only [gaussianInitialTempRepaired]
  have hsq : (1 - x - 1 / 2) ^ 2 = (x - 1 / 2) ^ 2 := by ring
  rw [hsq]

/-- Erratum counterexample (`\eqref{Gaussian_analytic}`, line 502): with `σ = 1/5` and `y = 1/4`,
the literal un-squared formula `gaussianInitialTempOrig` takes distinct values at `x = 1` and
`x = 0`, contradicting symmetry of a Gaussian centered at `x = 0.5`. -/
theorem gaussianInitialTempOrig_not_symm :
    gaussianInitialTempOrig (1 / 5) 1 (1 / 4) ≠ gaussianInitialTempOrig (1 / 5) 0 (1 / 4) := by
  simp only [gaussianInitialTempOrig, gaussianTransverseProfile]
  have hcos : Real.cos (2 * Real.pi * (1 / 4 : ℝ)) = 0 := by
    have heq : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    rw [heq, Real.cos_pi_div_two]
  rw [hcos]
  norm_num

/-- Literal 1D Fourier series formula printed on line 504 (omitting `n^2` in the exponential
decay factor `exp(-κ_∥ π^2 t)`). -/
noncomputable def fourierSeries1DOrig (a₀ : ℝ) (b : ℕ → ℝ) (m : ℕ) (κPar x t : ℝ) : ℝ :=
  a₀ + ∑ n ∈ Finset.Icc 1 m,
    b n * Real.sin (Real.pi * (n : ℝ) * x) * Real.exp (-κPar * Real.pi ^ 2 * t)

/-- Exact separated-variables 1D Fourier series solution
`T_F(x, t) = a_0 + ∑_{n=1}^m b_n sin(π n x) exp(-κ_∥ π^2 n^2 t)`. -/
noncomputable def fourierSeries1D (a₀ : ℝ) (b : ℕ → ℝ) (m : ℕ) (κPar x t : ℝ) : ℝ :=
  a₀ + ∑ n ∈ Finset.Icc 1 m,
    b n * Real.sin (Real.pi * (n : ℝ) * x) * Real.exp (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2 * t)

/-- Time derivative of `fourierSeries1D`. -/
theorem hasDerivAt_fourierSeries1D_t (a₀ : ℝ) (b : ℕ → ℝ) (m : ℕ) (κPar x t : ℝ) :
    HasDerivAt (fun s ↦ fourierSeries1D a₀ b m κPar x s)
      (∑ n ∈ Finset.Icc 1 m,
        b n * Real.sin (Real.pi * (n : ℝ) * x) *
          (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2 *
            Real.exp (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2 * t))) t := by
  have hsum : HasDerivAt
      (fun s ↦ ∑ n ∈ Finset.Icc 1 m,
        b n * Real.sin (Real.pi * (n : ℝ) * x) * Real.exp (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2 * s))
      (∑ n ∈ Finset.Icc 1 m,
        b n * Real.sin (Real.pi * (n : ℝ) * x) *
          (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2 *
            Real.exp (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2 * t))) t := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    have hlin : HasDerivAt (fun s ↦ -κPar * Real.pi ^ 2 * (n : ℝ) ^ 2 * s)
        (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2) t := by
      convert (hasDerivAt_id t).const_mul (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2) using 1
      · ext s; simp [id_eq]
      · ring
    have hexp : HasDerivAt (fun s ↦ Real.exp (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2 * s))
        (Real.exp (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2 * t) * (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2))
        t :=
      hlin.exp
    have hmul := hexp.const_mul (b n * Real.sin (Real.pi * (n : ℝ) * x))
    refine hmul.congr_deriv ?_
    ring
  simpa only [fourierSeries1D] using hsum.const_add a₀

/-- Second spatial derivative `∂_x^2 T_F` of `fourierSeries1D`. -/
theorem hasDerivAt_fourierSeries1D_xx (b : ℕ → ℝ) (m : ℕ) (κPar x t : ℝ) :
    HasDerivAt
      (fun y ↦ ∑ n ∈ Finset.Icc 1 m,
        b n * (Real.pi * (n : ℝ) * Real.cos (Real.pi * (n : ℝ) * y)) *
          Real.exp (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2 * t))
      (∑ n ∈ Finset.Icc 1 m,
        b n * (-(Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.sin (Real.pi * (n : ℝ) * x))) *
          Real.exp (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2 * t)) x := by
  refine HasDerivAt.fun_sum fun n _ ↦ ?_
  have hlin : HasDerivAt (fun y ↦ Real.pi * (n : ℝ) * y) (Real.pi * (n : ℝ)) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.pi * (n : ℝ))
  have hcos : HasDerivAt (fun y ↦ Real.cos (Real.pi * (n : ℝ) * y))
      (-Real.sin (Real.pi * (n : ℝ) * x) * (Real.pi * (n : ℝ))) x :=
    hlin.cos
  have h1 := (hcos.const_mul (Real.pi * (n : ℝ))).const_mul (b n)
  have h2 := h1.mul_const (Real.exp (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2 * t))
  refine h2.congr_deriv ?_
  ring

/-- Exact 1D heat equation `∂_t T_F = κ_∥ ∂_x^2 T_F` satisfied by `fourierSeries1D`. -/
theorem fourierSeries1D_satisfies_heat_eq (a₀ : ℝ) (b : ℕ → ℝ) (m : ℕ) (κPar x t : ℝ) :
    deriv (fun s ↦ fourierSeries1D a₀ b m κPar x s) t =
      κPar * deriv (fun y ↦ deriv (fun z ↦ fourierSeries1D a₀ b m κPar z t) y) x := by
  have hdt := (hasDerivAt_fourierSeries1D_t a₀ b m κPar x t).deriv
  have hdx_fn :
      (fun y ↦ deriv (fun z ↦ fourierSeries1D a₀ b m κPar z t) y) =
        fun y ↦ ∑ n ∈ Finset.Icc 1 m,
          b n * (Real.pi * (n : ℝ) * Real.cos (Real.pi * (n : ℝ) * y)) *
            Real.exp (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2 * t) := by
    ext y
    have hdx : HasDerivAt (fun z ↦ fourierSeries1D a₀ b m κPar z t)
        (∑ n ∈ Finset.Icc 1 m,
          b n * (Real.pi * (n : ℝ) * Real.cos (Real.pi * (n : ℝ) * y)) *
            Real.exp (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2 * t)) y := by
      have hs : HasDerivAt
          (fun z ↦ ∑ n ∈ Finset.Icc 1 m,
            b n * Real.sin (Real.pi * (n : ℝ) * z) *
              Real.exp (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2 * t))
          (∑ n ∈ Finset.Icc 1 m,
            b n * (Real.pi * (n : ℝ) * Real.cos (Real.pi * (n : ℝ) * y)) *
              Real.exp (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2 * t)) y := by
        refine HasDerivAt.fun_sum fun n _ ↦ ?_
        have hlin : HasDerivAt (fun z ↦ Real.pi * (n : ℝ) * z) (Real.pi * (n : ℝ)) y := by
          simpa using (hasDerivAt_id y).const_mul (Real.pi * (n : ℝ))
        have hsin : HasDerivAt (fun z ↦ Real.sin (Real.pi * (n : ℝ) * z))
            (Real.cos (Real.pi * (n : ℝ) * y) * (Real.pi * (n : ℝ))) y :=
          hlin.sin
        have hm := (hsin.const_mul (b n)).mul_const
          (Real.exp (-κPar * Real.pi ^ 2 * (n : ℝ) ^ 2 * t))
        refine hm.congr_deriv ?_
        ring
      simpa only [fourierSeries1D] using hs.const_add a₀
    exact hdx.deriv
  rw [hdt, hdx_fn, (hasDerivAt_fourierSeries1D_xx b m κPar x t).deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Erratum counterexample (line 504): for the single `n = 2` mode (`a_0 = 0`, `b_1 = 0`,
`b_2 = 1`, `m = 2`, `κ_∥ = 1`) at `(x, t) = (1/4, 0)`, the literal source formula
`fourierSeries1DOrig` has `∂_t T_{F, orig} = -π^2` whereas `κ_∥ ∂_x^2 T_{F, orig} = -4π^2`. -/
theorem fourierSeries1DOrig_not_heat_eq :
    let b : ℕ → ℝ := fun n ↦ if n = 2 then 1 else 0
    deriv (fun s ↦ fourierSeries1DOrig 0 b 2 1 (1 / 4) s) 0 ≠
      1 * deriv (fun y ↦ deriv (fun z ↦ fourierSeries1DOrig 0 b 2 1 z 0) y) (1 / 4) := by
  intro b
  have hfun_t :
      (fun s ↦ fourierSeries1DOrig 0 b 2 1 (1 / 4) s) =
        fun s ↦ Real.exp (-Real.pi ^ 2 * s) := by
    ext s
    have hicc : Finset.Icc 1 2 = {1, 2} := by decide
    have hsin : Real.sin (Real.pi * 2 * (4⁻¹ : ℝ)) = 1 := by
      have heq : Real.pi * 2 * (4⁻¹ : ℝ) = Real.pi / 2 := by ring
      rw [heq, Real.sin_pi_div_two]
    simp [fourierSeries1DOrig, b, hicc, hsin]
  have hdt : deriv (fun s ↦ fourierSeries1DOrig 0 b 2 1 (1 / 4) s) 0 = -Real.pi ^ 2 := by
    rw [hfun_t]
    have hlin : HasDerivAt (fun s ↦ -Real.pi ^ 2 * s) (-Real.pi ^ 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-Real.pi ^ 2)
    simpa using hlin.exp.deriv
  have hfun_z :
      (fun z ↦ fourierSeries1DOrig 0 b 2 1 z 0) = fun z ↦ Real.sin (2 * Real.pi * z) := by
    ext z
    have hicc : Finset.Icc 1 2 = {1, 2} := by decide
    simp [fourierSeries1DOrig, b, hicc]
    ring_nf
  have hdx_fn :
      (fun y ↦ deriv (fun z ↦ fourierSeries1DOrig 0 b 2 1 z 0) y) =
        fun y ↦ 2 * Real.pi * Real.cos (2 * Real.pi * y) := by
    ext y
    rw [hfun_z]
    have hlin : HasDerivAt (fun z ↦ 2 * Real.pi * z) (2 * Real.pi) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * Real.pi)
    have hsin := hlin.sin
    rw [hsin.deriv]
    ring
  have hdxx :
      deriv (fun y ↦ deriv (fun z ↦ fourierSeries1DOrig 0 b 2 1 z 0) y) (1 / 4) =
        -4 * Real.pi ^ 2 := by
    rw [hdx_fn]
    have hlin : HasDerivAt (fun y ↦ 2 * Real.pi * y) (2 * Real.pi) (1 / 4) := by
      simpa using (hasDerivAt_id (1 / 4 : ℝ)).const_mul (2 * Real.pi)
    have hcos := hlin.cos.const_mul (2 * Real.pi)
    rw [hcos.deriv]
    have hsin : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
      have heq : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
      rw [heq, Real.sin_pi_div_two]
    rw [hsin]
    ring
  rw [hdt, hdxx]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  nlinarith [sq_pos_of_pos hpi]

/-- Relative $L^2$ error `e = ‖T_h - T_ref‖ / ‖T_ref‖`. -/
noncomputable def relL2Error {E : Type*} [NormedAddCommGroup E] (Th Tref : E) : ℝ :=
  ‖Th - Tref‖ / ‖Tref‖

/-- Nonnegativity of `relL2Error`. -/
theorem relL2Error_nonneg {E : Type*} [NormedAddCommGroup E] (Th Tref : E) :
    0 ≤ relL2Error Th Tref :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- `relL2Error Tref Tref = 0`. -/
@[simp]
theorem relL2Error_self {E : Type*} [NormedAddCommGroup E] (Tref : E) :
    relL2Error Tref Tref = 0 := by
  simp [relL2Error]

end ConvergenceTest

/-! ### 2. Section 4.2 Magnetic Flux Surface Exact Similarity Solution -/

section MagneticFluxSurface

/-- Literal expression printed in `\eqref{flux_solution}` (line 527), which has
`√(1 + 4 κ_∥ ξ_0^2 t)` in the exponential denominator. -/
noncomputable def fluxSurfaceExactTempOrig (Tb κPar ξ₀ ξ ζ t : ℝ) : ℝ :=
  if ζ ∈ Set.Ioo (-1 : ℝ) 1 then
    Tb + (1 + 4 * κPar * ξ₀ ^ 2 * t) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((ξ₀ * ξ) ^ 2) / Real.sqrt (1 + 4 * κPar * ξ₀ ^ 2 * t)) *
      ((1 + Real.cos (Real.pi * ζ)) / 2)
  else
    Tb

/-- Repaired exact 1D heat-kernel similarity solution `\eqref{flux_solution}` along magnetic
field lines `ζ ∈ (-1, 1)` with background temperature `T_b` outside `(-1, 1)`. -/
noncomputable def fluxSurfaceExactTemp (Tb κPar ξ₀ ξ ζ t : ℝ) : ℝ :=
  if ζ ∈ Set.Ioo (-1 : ℝ) 1 then
    Tb + (1 + 4 * κPar * ξ₀ ^ 2 * t) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((ξ₀ * ξ) ^ 2) / (1 + 4 * κPar * ξ₀ ^ 2 * t)) *
      ((1 + Real.cos (Real.pi * ζ)) / 2)
  else
    Tb

/-- Outside `ζ ∈ (-1, 1)` (in particular along the unperturbed field line `ζ = 1`),
`fluxSurfaceExactTemp` equals the constant background temperature `T_b` for all `t`. -/
theorem fluxSurfaceExactTemp_eq_background_outside (Tb κPar ξ₀ ξ ζ t : ℝ)
    (hζ : ζ ∉ Set.Ioo (-1 : ℝ) 1) :
    fluxSurfaceExactTemp Tb κPar ξ₀ ξ ζ t = Tb := by
  simp [fluxSurfaceExactTemp, hζ]

/-- Time derivative `∂_t T` of `fluxSurfaceExactTemp` for `ζ ∈ (-1, 1)` and
`0 < 1 + 4 κ_∥ ξ_0^2 t`. -/
theorem hasDerivAt_fluxSurfaceExactTemp_t {Tb κPar ξ₀ ξ ζ t : ℝ}
    (hζ : ζ ∈ Set.Ioo (-1 : ℝ) 1) (ha : 0 < 1 + 4 * κPar * ξ₀ ^ 2 * t) :
    let a := 1 + 4 * κPar * ξ₀ ^ 2 * t
    let c := (1 + Real.cos (Real.pi * ζ)) / 2
    HasDerivAt (fun s ↦ fluxSurfaceExactTemp Tb κPar ξ₀ ξ ζ s)
      (c * (2 * κPar * ξ₀ ^ 2 * a ^ (-(3 / 2 : ℝ)) *
        Real.exp (-((ξ₀ * ξ) ^ 2) / a) * (2 * (ξ₀ * ξ) ^ 2 / a - 1))) t := by
  intro a c
  have hfun :
      (fun s ↦ fluxSurfaceExactTemp Tb κPar ξ₀ ξ ζ s) =
        fun s ↦ Tb + c * ((1 + 4 * κPar * ξ₀ ^ 2 * s) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((ξ₀ * ξ) ^ 2) / (1 + 4 * κPar * ξ₀ ^ 2 * s))) := by
    ext s
    simp only [fluxSurfaceExactTemp, hζ, ↓reduceIte, c]
    ring
  rw [hfun]
  have ha_deriv : HasDerivAt (fun s ↦ 1 + 4 * κPar * ξ₀ ^ 2 * s) (4 * κPar * ξ₀ ^ 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (4 * κPar * ξ₀ ^ 2)).const_add 1
  have hrpow := ha_deriv.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ha.ne')
  have hdiv := HasDerivAt.div (hasDerivAt_const t (-((ξ₀ * ξ) ^ 2))) ha_deriv ha.ne'
  have hexp := hdiv.exp
  have hprod := (hrpow.mul hexp).const_mul c |>.const_add Tb
  refine hprod.congr_deriv ?_
  have hrpow_rel : a ^ (-(1 / 2 : ℝ) - 1) = a ^ (-(3 / 2 : ℝ)) := by norm_num
  have hrpow_half : a ^ (-(1 / 2 : ℝ)) = a * a ^ (-(3 / 2 : ℝ)) := by
    calc
      a ^ (-(1 / 2 : ℝ)) = a ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := by norm_num
      _ = a ^ (1 : ℝ) * a ^ (-(3 / 2 : ℝ)) := Real.rpow_add ha 1 (-(3 / 2 : ℝ))
      _ = a * a ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
  rw [hrpow_rel, hrpow_half]
  simp only [Pi.div_apply, a]
  field_simp [ha.ne']
  ring

/-- First spatial derivative `∂_ξ T` of `fluxSurfaceExactTemp` for `ζ ∈ (-1, 1)`. -/
theorem hasDerivAt_fluxSurfaceExactTemp_ξ {Tb κPar ξ₀ ξ ζ t : ℝ}
    (hζ : ζ ∈ Set.Ioo (-1 : ℝ) 1) :
    let a := 1 + 4 * κPar * ξ₀ ^ 2 * t
    let c := (1 + Real.cos (Real.pi * ζ)) / 2
    HasDerivAt (fun y ↦ fluxSurfaceExactTemp Tb κPar ξ₀ y ζ t)
      (c * a ^ (-(1 / 2 : ℝ)) * (-2 * ξ₀ ^ 2 * ξ / a) *
        Real.exp (-((ξ₀ * ξ) ^ 2) / a)) ξ := by
  intro a c
  have hfun :
      (fun y ↦ fluxSurfaceExactTemp Tb κPar ξ₀ y ζ t) =
        fun y ↦ Tb + c * a ^ (-(1 / 2 : ℝ)) * Real.exp (-((ξ₀ * y) ^ 2) / a) := by
    ext y
    simp only [fluxSurfaceExactTemp, hζ, ↓reduceIte, a, c]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun y ↦ ξ₀ * y) ξ₀ ξ := by
    simpa using (hasDerivAt_id ξ).const_mul ξ₀
  have hsq : HasDerivAt (fun y ↦ -((ξ₀ * y) ^ 2) / a)
      (-(2 * (ξ₀ * ξ) ^ (2 - 1) * ξ₀) / a) ξ :=
    ((hlin.pow 2).neg).div_const a
  have hexp :
      HasDerivAt (fun y ↦ Real.exp (-((ξ₀ * y) ^ 2) / a))
        (Real.exp (-((ξ₀ * ξ) ^ 2) / a) * (-(2 * (ξ₀ * ξ) ^ (2 - 1) * ξ₀) / a)) ξ :=
    hsq.exp
  have hfull := (hexp.const_mul (c * a ^ (-(1 / 2 : ℝ)))).const_add Tb
  refine hfull.congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one]
  ring

/-- Second spatial derivative `∂_ξ^2 T` of `fluxSurfaceExactTemp` for `ζ ∈ (-1, 1)` and
`0 < 1 + 4 κ_∥ ξ_0^2 t`. -/
theorem hasDerivAt_fluxSurfaceExactTemp_ξξ {Tb κPar ξ₀ ξ ζ t : ℝ}
    (hζ : ζ ∈ Set.Ioo (-1 : ℝ) 1) (ha : 0 < 1 + 4 * κPar * ξ₀ ^ 2 * t) :
    let a := 1 + 4 * κPar * ξ₀ ^ 2 * t
    let c := (1 + Real.cos (Real.pi * ζ)) / 2
    HasDerivAt (fun y ↦ deriv (fun z ↦ fluxSurfaceExactTemp Tb κPar ξ₀ z ζ t) y)
      (c * (2 * ξ₀ ^ 2 * a ^ (-(3 / 2 : ℝ)) *
        Real.exp (-((ξ₀ * ξ) ^ 2) / a) * (2 * (ξ₀ * ξ) ^ 2 / a - 1))) ξ := by
  intro a c
  have hdx_fn :
      (fun y ↦ deriv (fun z ↦ fluxSurfaceExactTemp Tb κPar ξ₀ z ζ t) y) =
        fun y ↦ (c * a ^ (-(1 / 2 : ℝ))) *
          ((-2 * ξ₀ ^ 2 * y / a) * Real.exp (-((ξ₀ * y) ^ 2) / a)) := by
    ext y
    rw [(hasDerivAt_fluxSurfaceExactTemp_ξ (Tb := Tb) (κPar := κPar) (ξ₀ := ξ₀) hζ).deriv]
    dsimp only [a, c]
    ring
  rw [hdx_fn]
  have hlin1 : HasDerivAt (fun y ↦ -2 * ξ₀ ^ 2 * y / a) (-2 * ξ₀ ^ 2 / a) ξ := by
    convert ((hasDerivAt_id ξ).const_mul (-2 * ξ₀ ^ 2)).div_const a using 1
    · ext y; simp [id_eq]
    · ring
  have hlin2 : HasDerivAt (fun y ↦ ξ₀ * y) ξ₀ ξ := by
    simpa using (hasDerivAt_id ξ).const_mul ξ₀
  have hsq : HasDerivAt (fun y ↦ -((ξ₀ * y) ^ 2) / a)
      (-(2 * (ξ₀ * ξ) ^ (2 - 1) * ξ₀) / a) ξ :=
    ((hlin2.pow 2).neg).div_const a
  have hexp :
      HasDerivAt (fun y ↦ Real.exp (-((ξ₀ * y) ^ 2) / a))
        (Real.exp (-((ξ₀ * ξ) ^ 2) / a) * (-(2 * (ξ₀ * ξ) ^ (2 - 1) * ξ₀) / a)) ξ :=
    hsq.exp
  have hfull := (hlin1.mul hexp).const_mul (c * a ^ (-(1 / 2 : ℝ)))
  refine hfull.congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one]
  have hrpow_half : a ^ (-(1 / 2 : ℝ)) = a * a ^ (-(3 / 2 : ℝ)) := by
    calc
      a ^ (-(1 / 2 : ℝ)) = a ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := by norm_num
      _ = a ^ (1 : ℝ) * a ^ (-(3 / 2 : ℝ)) := Real.rpow_add ha 1 (-(3 / 2 : ℝ))
      _ = a * a ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
  rw [hrpow_half]
  field_simp [ha.ne']
  rw [mul_div_assoc, add_div, neg_div, div_self ha.ne']
  ring

/-- **Exact parallel heat equation**: for every `ζ ∈ (-1, 1)` and
`0 < 1 + 4 κ_∥ ξ_0^2 t`, `fluxSurfaceExactTemp` satisfies `∂_t T = κ_∥ ∂_ξ^2 T`. -/
theorem fluxSurfaceExactTemp_satisfies_heat_eq {Tb κPar ξ₀ ξ ζ t : ℝ}
    (hζ : ζ ∈ Set.Ioo (-1 : ℝ) 1) (ha : 0 < 1 + 4 * κPar * ξ₀ ^ 2 * t) :
    deriv (fun s ↦ fluxSurfaceExactTemp Tb κPar ξ₀ ξ ζ s) t =
      κPar * deriv (fun y ↦ deriv (fun z ↦ fluxSurfaceExactTemp Tb κPar ξ₀ z ζ t) y) ξ := by
  rw [(hasDerivAt_fluxSurfaceExactTemp_t (Tb := Tb) (ξ := ξ) hζ ha).deriv,
    (hasDerivAt_fluxSurfaceExactTemp_ξξ (Tb := Tb) (ξ := ξ) hζ ha).deriv]
  ring

/-- **Erratum counterexample (`\eqref{flux_solution}`, line 527)**: with the paper's parameter
values `T_b = 0.2`, `κ_∥ = 10`, `ξ_0 = 2.5` at `(ξ, ζ) = (0, 0)` and
`t = 3 / (4 κ_∥ ξ_0^2)` (where `1 + 4 κ_∥ ξ_0^2 t = 4`), the literal source formula
`fluxSurfaceExactTempOrig` (with `√(1 + 4 κ_∥ ξ_0^2 t)` in the exponential denominator) fails
`∂_t T = κ_∥ ∂_ξ^2 T`. -/
theorem fluxSurfaceExactTempOrig_not_heat_eq :
    let Tb : ℝ := 1 / 5
    let κPar : ℝ := 10
    let ξ₀ : ℝ := 5 / 2
    let t₀ : ℝ := 3 / (4 * κPar * ξ₀ ^ 2)
    deriv (fun s ↦ fluxSurfaceExactTempOrig Tb κPar ξ₀ 0 0 s) t₀ ≠
      κPar * deriv (fun y ↦ deriv (fun z ↦ fluxSurfaceExactTempOrig Tb κPar ξ₀ z 0 t₀) y) 0 := by
  intro Tb κPar ξ₀ t₀
  have hζ : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hcos : Real.cos (Real.pi * 0) = 1 := by simp
  have ha_val : 1 + 4 * κPar * ξ₀ ^ 2 * t₀ = 4 := by
    norm_num [t₀, κPar, ξ₀]
  have ha_pos : (0 : ℝ) < 1 + 4 * κPar * ξ₀ ^ 2 * t₀ := by linarith
  have hfun_t :
      (fun s ↦ fluxSurfaceExactTempOrig Tb κPar ξ₀ 0 0 s) =
        fun s ↦ Tb + (1 + 4 * κPar * ξ₀ ^ 2 * s) ^ (-(1 / 2 : ℝ)) := by
    ext s
    simp only [fluxSurfaceExactTempOrig, hζ, ↓reduceIte, hcos]
    norm_num
  have hdt :
      deriv (fun s ↦ fluxSurfaceExactTempOrig Tb κPar ξ₀ 0 0 s) t₀ =
        -(1 / 2 : ℝ) * (4 : ℝ) ^ (-(3 / 2 : ℝ)) * (4 * κPar * ξ₀ ^ 2) := by
    rw [hfun_t]
    have ha_deriv : HasDerivAt (fun s ↦ 1 + 4 * κPar * ξ₀ ^ 2 * s) (4 * κPar * ξ₀ ^ 2) t₀ := by
      simpa using ((hasDerivAt_id t₀).const_mul (4 * κPar * ξ₀ ^ 2)).const_add 1
    have hrpow := ha_deriv.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ha_pos.ne')
    rw [(hrpow.const_add Tb).deriv, ha_val]
    ring
  have hfun_z :
      (fun z ↦ fluxSurfaceExactTempOrig Tb κPar ξ₀ z 0 t₀) =
        fun z ↦ Tb + (4 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((ξ₀ * z) ^ 2) / 2) := by
    ext z
    simp only [fluxSurfaceExactTempOrig, hζ, ↓reduceIte, hcos, ha_val]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4]
    norm_num
  have hdx_fn :
      (fun y ↦ deriv (fun z ↦ fluxSurfaceExactTempOrig Tb κPar ξ₀ z 0 t₀) y) =
        fun y ↦ (4 : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((-(ξ₀ ^ 2) * y) * Real.exp (-((ξ₀ * y) ^ 2) / 2)) := by
    ext y
    rw [hfun_z]
    have hlin : HasDerivAt (fun z ↦ ξ₀ * z) ξ₀ y := by
      simpa using (hasDerivAt_id y).const_mul ξ₀
    have hsq : HasDerivAt (fun z ↦ -((ξ₀ * z) ^ 2) / 2)
        (-(2 * (ξ₀ * y) ^ (2 - 1) * ξ₀) / 2) y :=
      ((hlin.pow 2).neg).div_const 2
    have hfull := (hsq.exp.const_mul ((4 : ℝ) ^ (-(1 / 2 : ℝ)))).const_add Tb
    rw [hfull.deriv]
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have hdxx :
      deriv (fun y ↦ deriv (fun z ↦ fluxSurfaceExactTempOrig Tb κPar ξ₀ z 0 t₀) y) 0 =
        (4 : ℝ) ^ (-(1 / 2 : ℝ)) * (-(ξ₀ ^ 2)) := by
    rw [hdx_fn]
    have hlin1 : HasDerivAt (fun y ↦ -(ξ₀ ^ 2) * y) (-(ξ₀ ^ 2)) 0 := by
      convert (hasDerivAt_id (0 : ℝ)).const_mul (-(ξ₀ ^ 2)) using 1
      · ext y; simp [id_eq]
      · ring
    have hlin2 : HasDerivAt (fun y ↦ ξ₀ * y) ξ₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ξ₀
    have hsq : HasDerivAt (fun y ↦ -((ξ₀ * y) ^ 2) / 2)
        (-(2 * (ξ₀ * 0) ^ (2 - 1) * ξ₀) / 2) 0 :=
      ((hlin2.pow 2).neg).div_const 2
    have hfull := (hlin1.mul hsq.exp).const_mul ((4 : ℝ) ^ (-(1 / 2 : ℝ)))
    change deriv (fun y : ℝ ↦ (4 : ℝ) ^ (-(1 / 2 : ℝ)) *
      ((fun z : ℝ ↦ -(ξ₀ ^ 2) * z) * fun z : ℝ ↦ Real.exp (-((ξ₀ * z) ^ 2) / 2)) y) 0 = _
    rw [hfull.deriv]
    simp
  have h4_half : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h4_3half : (4 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hdt, hdxx, h4_half, h4_3half]
  norm_num [κPar, ξ₀]

end MagneticFluxSurface

/-! ### 3. Section 4.3 Tokamak Limiter, Equilibrium Invariance & Available Temperature -/

section TokamakEquilibrium

/-- Smooth Braginskii parallel conductivity limiter
`f(T) = T_l - σ_l ln(1 + exp(-(T - T_l) / σ_l))` in `\eqref{k_par_tokamak}`. -/
noncomputable def tokamakLimiter (Tl σl T : ℝ) : ℝ :=
  Tl - σl * Real.log (1 + Real.exp (-(T - Tl) / σl))

/-- Limited tokamak parallel conductivity `κ_∥ = 8.8 × 10^3 f(T)^{5/2}` in
`\eqref{k_par_tokamak}`. -/
noncomputable def tokamakKappaPar (Tl σl T : ℝ) : ℝ :=
  8800 * (tokamakLimiter Tl σl T) ^ (5 / 2 : ℝ)

/-- For `σ_l > 0`, the limited temperature satisfies `f(T) < T_l` everywhere. -/
theorem tokamakLimiter_lt_Tl {Tl σl T : ℝ} (hσ : 0 < σl) :
    tokamakLimiter Tl σl T < Tl := by
  have hexp : 0 < Real.exp (-(T - Tl) / σl) := Real.exp_pos _
  have hlog : 0 < Real.log (1 + Real.exp (-(T - Tl) / σl)) :=
    Real.log_pos (by linarith)
  have hmul : 0 < σl * Real.log (1 + Real.exp (-(T - Tl) / σl)) :=
    mul_pos hσ hlog
  unfold tokamakLimiter
  linarith

/-- For `σ_l > 0`, the limited temperature satisfies `f(T) < T` everywhere. -/
theorem tokamakLimiter_lt_self {Tl σl T : ℝ} (hσ : 0 < σl) :
    tokamakLimiter Tl σl T < T := by
  have hexp_pos : 0 < Real.exp (-(T - Tl) / σl) := Real.exp_pos _
  have hlt : Real.exp (-(T - Tl) / σl) < 1 + Real.exp (-(T - Tl) / σl) := by linarith
  have hlog : -(T - Tl) / σl < Real.log (1 + Real.exp (-(T - Tl) / σl)) := by
    calc
      -(T - Tl) / σl = Real.log (Real.exp (-(T - Tl) / σl)) := (Real.log_exp _).symm
      _ < Real.log (1 + Real.exp (-(T - Tl) / σl)) := Real.log_lt_log hexp_pos hlt
  have hmul : -(T - Tl) < σl * Real.log (1 + Real.exp (-(T - Tl) / σl)) := by
    have h1 := mul_lt_mul_of_pos_left hlog hσ
    rwa [mul_div_cancel₀ _ hσ.ne'] at h1
  unfold tokamakLimiter
  linarith

/-- Asymptotic upper-limit regime (`T ≥ T_l`, `σ_l > 0`):
`T_l - σ_l ln 2 ≤ f(T) < T_l`, showing `f(T) ≈ T_l` above the limiter threshold. -/
theorem tokamakLimiter_sub_Tl_bounds {Tl σl T : ℝ} (hσ : 0 < σl) (hT : Tl ≤ T) :
    Tl - σl * Real.log 2 ≤ tokamakLimiter Tl σl T ∧ tokamakLimiter Tl σl T < Tl := by
  refine ⟨?_, tokamakLimiter_lt_Tl hσ⟩
  have hnonpos : -(T - Tl) / σl ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le
  have hexp_le : Real.exp (-(T - Tl) / σl) ≤ 1 := Real.exp_le_one_iff.mpr hnonpos
  have hlog_le : Real.log (1 + Real.exp (-(T - Tl) / σl)) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) (by linarith)
  have hmul_le : σl * Real.log (1 + Real.exp (-(T - Tl) / σl)) ≤ σl * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog_le hσ.le
  unfold tokamakLimiter
  linarith

/-- Asymptotic linear regime (`T ≤ T_l`, `σ_l > 0`):
`T - σ_l ln 2 ≤ f(T) < T`, showing `f(T) ≈ T` below the limiter threshold. -/
theorem tokamakLimiter_sub_self_bounds {Tl σl T : ℝ} (hσ : 0 < σl) (hT : T ≤ Tl) :
    T - σl * Real.log 2 ≤ tokamakLimiter Tl σl T ∧ tokamakLimiter Tl σl T < T := by
  refine ⟨?_, tokamakLimiter_lt_self hσ⟩
  have hnonneg : 0 ≤ -(T - Tl) / σl := div_nonneg (by linarith) hσ.le
  have hexp_ge : 1 ≤ Real.exp (-(T - Tl) / σl) := Real.one_le_exp hnonneg
  have hle : 1 + Real.exp (-(T - Tl) / σl) ≤ 2 * Real.exp (-(T - Tl) / σl) := by linarith
  have hlog_le :
      Real.log (1 + Real.exp (-(T - Tl) / σl)) ≤ Real.log 2 + -(T - Tl) / σl := by
    calc
      Real.log (1 + Real.exp (-(T - Tl) / σl)) ≤
          Real.log (2 * Real.exp (-(T - Tl) / σl)) := Real.log_le_log (by positivity) hle
      _ = Real.log 2 + Real.log (Real.exp (-(T - Tl) / σl)) :=
          Real.log_mul (by norm_num) (Real.exp_ne_zero _)
      _ = Real.log 2 + -(T - Tl) / σl := by rw [Real.log_exp]
  have hmul_le :
      σl * Real.log (1 + Real.exp (-(T - Tl) / σl)) ≤ σl * Real.log 2 - (T - Tl) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_le hσ.le
    rw [mul_add, mul_div_cancel₀ _ hσ.ne'] at h1
    linarith
  unfold tokamakLimiter
  linarith

/-- **Flux-surface equilibrium steady-state invariance**: when perpendicular conductivity vanishes
(`κ_⊥ = 0`) and `T` is constant along magnetic field lines (`b · ∇T = 0` everywhere), the
anisotropic heat flux vanishes identically (`q = 0`), so `T` (`∂_t T = 0`) is an exact steady
strong solution of the homogeneous (`S = 0`) anisotropic heat conduction PDE. -/
theorem isStrongAnisotropicHeatSol_of_fluxAligned {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (κDelta : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) → ℝ)
    (haligned : ∀ x, ⟪unitMagneticField B x, gradient T x⟫_ℝ = 0) :
    IsStrongAnisotropicHeatSol Ω κDelta 0 B 0 0 T := by
  have hq0 : anisotropicHeatFlux κDelta 0 B T = 0 := by
    ext x i
    rw [anisotropicHeatFlux_apply, haligned x]
    simp
  rw [isStrongAnisotropicHeatSol_iff]
  intro x _
  rw [hq0, fderivDivergence_apply]
  simp

/-- Relative total available temperature `(‖T(t)‖_1 - ‖T_{bc}‖_1) / (‖T(0)‖_1 - ‖T_{bc}‖_1)`
in `\eqref{rel_tot_t}`. -/
noncomputable def relTotalAvailableTemp (l1T l1Tbc l1T0 : ℝ) : ℝ :=
  (l1T - l1Tbc) / (l1T0 - l1Tbc)

/-- At initial time `l1T = l1T0` (`l1T0 ≠ l1Tbc`), `relTotalAvailableTemp = 1`. -/
theorem relTotalAvailableTemp_initial {l1Tbc l1T0 : ℝ} (hne : l1T0 ≠ l1Tbc) :
    relTotalAvailableTemp l1T0 l1Tbc l1T0 = 1 :=
  div_self (sub_ne_zero.mpr hne)

/-- When all available thermal energy has diffused to the background profile (`l1T = l1Tbc`),
`relTotalAvailableTemp = 0`. -/
@[simp]
theorem relTotalAvailableTemp_background (l1Tbc l1T0 : ℝ) :
    relTotalAvailableTemp l1Tbc l1Tbc l1T0 = 0 := by
  simp [relTotalAvailableTemp]

end TokamakEquilibrium

/-! ### 4. Section 4.4 Tokamak Perturbation Forcing Term -/

section TokamakPerturbation

/-- Smooth temporal ramp `S_t(t) = (tanh((t - t_s) / t_σ) + 1) / 2` in `\eqref{pert_sexpr}`. -/
noncomputable def perturbationTimeFactor (ts tσ t : ℝ) : ℝ :=
  (Real.tanh ((t - ts) / tσ) + 1) / 2

/-- Compactly supported cosine-bell spatial profile `S_p(ρ)` in `\eqref{pert_sexpr}`. -/
noncomputable def perturbationSpaceFactor (sm fρ ρ : ℝ) : ℝ :=
  if ρ < 1 / fρ then sm * (1 + Real.cos (fρ * Real.pi * ρ)) / 2 else 0

/-- Axisymmetric localized heating source `S(R, Z, t) = S_p(ρ) S_t(t)` in `\eqref{pert_sexpr}`. -/
noncomputable def perturbationSource (ts tσ sm fρ R₀ Z₀ R Z t : ℝ) : ℝ :=
  perturbationSpaceFactor sm fρ (Real.sqrt ((R - R₀) ^ 2 + (Z - Z₀) ^ 2)) *
    perturbationTimeFactor ts tσ t

/-- The temporal ramp `S_t(t)` takes values strictly inside `(0, 1)` for all `t : ℝ`. -/
theorem perturbationTimeFactor_mem_Ioo (ts tσ t : ℝ) :
    perturbationTimeFactor ts tσ t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hlt1 : Real.tanh ((t - ts) / tσ) < 1 := Real.tanh_lt_one _
  have hgt1 : -1 < Real.tanh ((t - ts) / tσ) := Real.neg_one_lt_tanh _
  constructor <;> unfold perturbationTimeFactor <;> linarith

/-- For `s_m ≥ 0`, the spatial profile `S_p(ρ)` is everywhere nonnegative. -/
theorem perturbationSpaceFactor_nonneg {sm : ℝ} (hsm : 0 ≤ sm) (fρ ρ : ℝ) :
    0 ≤ perturbationSpaceFactor sm fρ ρ := by
  unfold perturbationSpaceFactor
  split_ifs with hρ
  · have hcos : -1 ≤ Real.cos (fρ * Real.pi * ρ) := Real.neg_one_le_cos _
    have h1 : 0 ≤ sm * (1 + Real.cos (fρ * Real.pi * ρ)) :=
      mul_nonneg hsm (by linarith)
    linarith
  · exact le_rfl

/-- Outside the support radius `ρ < 1 / f_ρ`, `S_p(ρ) = 0`. -/
theorem perturbationSpaceFactor_zero_of_ge {sm fρ ρ : ℝ} (hρ : 1 / fρ ≤ ρ) :
    perturbationSpaceFactor sm fρ ρ = 0 := by
  unfold perturbationSpaceFactor
  rw [ite_eq_right_iff]
  intro hlt
  linarith

/-- For `s_m ≥ 0`, the full perturbation source `S(R, Z, t)` is everywhere nonnegative. -/
theorem perturbationSource_nonneg {sm : ℝ} (hsm : 0 ≤ sm) (ts tσ fρ R₀ Z₀ R Z t : ℝ) :
    0 ≤ perturbationSource ts tσ sm fρ R₀ Z₀ R Z t :=
  mul_nonneg (perturbationSpaceFactor_nonneg hsm fρ _)
    (perturbationTimeFactor_mem_Ioo ts tσ t).1.le

end TokamakPerturbation

/-! ### 5. Appendix A Braginskii Non-Dimensionalization Identities -/

section BraginskiiNonDim

/-- Braginskii ion collisional time `\eqref{tau_omega}`:
`τ_i = 12 π^{3/2} ε_0^2 √m_i T_i^{3/2} / (n_i Z^4 e^4 ln Λ)`. -/
noncomputable def braginskiiTau (ε₀ mᵢ e lnΛ Z nᵢ Tᵢ : ℝ) : ℝ :=
  12 * Real.pi ^ (3 / 2 : ℝ) * ε₀ ^ 2 * Real.sqrt mᵢ * Tᵢ ^ (3 / 2 : ℝ) /
    (nᵢ * Z ^ 4 * e ^ 4 * lnΛ)

/-- Braginskii ion gyrofrequency `\eqref{tau_omega}`: `ω_i = Z e |B| / m_i`. -/
noncomputable def braginskiiOmega (mᵢ e Z Bmag : ℝ) : ℝ :=
  Z * e * Bmag / mᵢ

/-- Braginskii parallel ion thermal conductivity `\eqref{kappa_braginskii}`:
`κ_{i_∥} = 3.9 n_i T_i τ_i / m_i`. -/
noncomputable def braginskiiKappaPar (ε₀ mᵢ e lnΛ Z nᵢ Tᵢ : ℝ) : ℝ :=
  (39 / 10 : ℝ) * nᵢ * Tᵢ * braginskiiTau ε₀ mᵢ e lnΛ Z nᵢ Tᵢ / mᵢ

/-- Braginskii perpendicular ion thermal conductivity `\eqref{kappa_braginskii}`:
`κ_{i_⊥} = 2 n_i T_i / (m_i ω_i^2 τ_i)`. -/
noncomputable def braginskiiKappaPerp (ε₀ mᵢ e lnΛ Z nᵢ Tᵢ Bmag : ℝ) : ℝ :=
  2 * nᵢ * Tᵢ / (mᵢ * (braginskiiOmega mᵢ e Z Bmag) ^ 2 * braginskiiTau ε₀ mᵢ e lnΛ Z nᵢ Tᵢ)

/-- Non-dimensional parallel conductivity parameter `K_∥ = (γ - 1) t_A / t_∥` where
`t_∥ = L_0^2 n_0 / κ_{i_{∥0}}`. -/
noncomputable def nondimParallelFactor (γ tA L₀ n₀ κPar₀ : ℝ) : ℝ :=
  (γ - 1) * tA / (L₀ ^ 2 * n₀ / κPar₀)

/-- Non-dimensional perpendicular conductivity parameter `K_⊥ = (γ - 1) t_A / t_⊥` where
`t_⊥ = L_0^2 n_0 / κ_{i_{⊥0}}`. -/
noncomputable def nondimPerpFactor (γ tA L₀ n₀ κPerp₀ : ℝ) : ℝ :=
  (γ - 1) * tA / (L₀ ^ 2 * n₀ / κPerp₀)

/-- Non-dimensional scaling of the ion collisional time (eq. A.7a):
`τ_i(n_0 ñ, T_0 T̃) = τ_i(n_0, T_0) ñ^{-1} T̃^{3/2}` for `0 < T_0`, `0 < T̃`, `n_0 ≠ 0`,
`ñ ≠ 0`. -/
theorem braginskiiTau_nondim {ε₀ mᵢ e lnΛ Z n₀ T₀ nTilde TTilde : ℝ}
    (hT₀ : 0 < T₀) (hTTilde : 0 < TTilde) (hn₀ : n₀ ≠ 0) (hnTilde : nTilde ≠ 0) :
    braginskiiTau ε₀ mᵢ e lnΛ Z (n₀ * nTilde) (T₀ * TTilde) =
      braginskiiTau ε₀ mᵢ e lnΛ Z n₀ T₀ * nTilde⁻¹ * TTilde ^ (3 / 2 : ℝ) := by
  unfold braginskiiTau
  rw [Real.mul_rpow hT₀.le hTTilde.le]
  field_simp [hn₀, hnTilde]

/-- Non-dimensional scaling of the ion gyrofrequency (eq. A.7a):
`ω_i(B_0 B̃) = ω_i(B_0) B̃`. -/
theorem braginskiiOmega_nondim (mᵢ e Z B₀ BTilde : ℝ) :
    braginskiiOmega mᵢ e Z (B₀ * BTilde) = braginskiiOmega mᵢ e Z B₀ * BTilde := by
  unfold braginskiiOmega
  ring

/-- **Corrected non-dimensional scaling of parallel Braginskii conductivity (eqs. A.9 & A.11a)**:
`κ_{i_∥}(n_0 ñ, T_0 T̃) = κ_{i_∥}(n_0, T_0) T̃^{5/2}` for `0 < T_0`, `0 < T̃`, `n_0 ≠ 0`,
`ñ ≠ 0`, `m_i ≠ 0`. -/
theorem braginskiiKappaPar_nondim {ε₀ mᵢ e lnΛ Z n₀ T₀ nTilde TTilde : ℝ}
    (hT₀ : 0 < T₀) (hTTilde : 0 < TTilde) (hn₀ : n₀ ≠ 0) (hnTilde : nTilde ≠ 0) (hm : mᵢ ≠ 0) :
    braginskiiKappaPar ε₀ mᵢ e lnΛ Z (n₀ * nTilde) (T₀ * TTilde) =
      braginskiiKappaPar ε₀ mᵢ e lnΛ Z n₀ T₀ * TTilde ^ (5 / 2 : ℝ) := by
  unfold braginskiiKappaPar
  rw [braginskiiTau_nondim hT₀ hTTilde hn₀ hnTilde]
  have hpow : TTilde * TTilde ^ (3 / 2 : ℝ) = TTilde ^ (5 / 2 : ℝ) := by
    calc
      TTilde * TTilde ^ (3 / 2 : ℝ) = TTilde ^ (1 : ℝ) * TTilde ^ (3 / 2 : ℝ) := by
        rw [Real.rpow_one]
      _ = TTilde ^ ((1 : ℝ) + (3 / 2 : ℝ)) := (Real.rpow_add hTTilde 1 (3 / 2 : ℝ)).symm
      _ = TTilde ^ (5 / 2 : ℝ) := by norm_num
  calc
    (39 / 10 : ℝ) * (n₀ * nTilde) * (T₀ * TTilde) *
        (braginskiiTau ε₀ mᵢ e lnΛ Z n₀ T₀ * nTilde⁻¹ * TTilde ^ (3 / 2 : ℝ)) / mᵢ =
      ((39 / 10 : ℝ) * n₀ * T₀ * braginskiiTau ε₀ mᵢ e lnΛ Z n₀ T₀ / mᵢ) *
        (nTilde * nTilde⁻¹) * (TTilde * TTilde ^ (3 / 2 : ℝ)) := by
          field_simp [hm]
    _ = ((39 / 10 : ℝ) * n₀ * T₀ * braginskiiTau ε₀ mᵢ e lnΛ Z n₀ T₀ / mᵢ) *
          TTilde ^ (5 / 2 : ℝ) := by
          rw [mul_inv_cancel₀ hnTilde, mul_one, hpow]

/-- **Erratum counterexample (eq. A.7b, line 830)**: at `T̃ = 4`, the true scaling exponent
`T̃^{5/2} = 32` differs from the literal eq. (A.7b) exponent `T̃^{3/2} = 8` (whereas eqs. (A.9)
and (A.11a) use the corrected `T̃^{5/2}`). -/
theorem braginskiiKappaPar_nondim_erratum_counterexample :
    (4 : ℝ) ^ (5 / 2 : ℝ) ≠ (4 : ℝ) ^ (3 / 2 : ℝ) := by
  have h5 : (4 : ℝ) ^ (5 / 2 : ℝ) = 32 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h5, h3]
  norm_num

/-- Non-dimensional scaling of perpendicular Braginskii conductivity (eqs. A.7b, A.9 & A.11b):
`κ_{i_⊥}(n_0 ñ, T_0 T̃, B_0 B̃) = κ_{i_⊥}(n_0, T_0, B_0) ñ^2 T̃^{-1/2} B̃^{-2}` when all
reference and scaled parameters are positive. -/
theorem braginskiiKappaPerp_nondim {ε₀ mᵢ e lnΛ Z n₀ T₀ B₀ nTilde TTilde BTilde : ℝ}
    (hε : 0 < ε₀) (hm : 0 < mᵢ) (he : 0 < e) (hln : 0 < lnΛ) (hZ : 0 < Z)
    (hn₀ : 0 < n₀) (hT₀ : 0 < T₀) (hB₀ : 0 < B₀)
    (hnTilde : 0 < nTilde) (hTTilde : 0 < TTilde) (hBTilde : 0 < BTilde) :
    braginskiiKappaPerp ε₀ mᵢ e lnΛ Z (n₀ * nTilde) (T₀ * TTilde) (B₀ * BTilde) =
      braginskiiKappaPerp ε₀ mᵢ e lnΛ Z n₀ T₀ B₀ *
        nTilde ^ 2 * TTilde ^ (-(1 / 2 : ℝ)) * BTilde ^ (-2 : ℤ) := by
  unfold braginskiiKappaPerp
  rw [braginskiiTau_nondim hT₀ hTTilde hn₀.ne' hnTilde.ne', braginskiiOmega_nondim]
  have hω₀ : braginskiiOmega mᵢ e Z B₀ ≠ 0 := by
    unfold braginskiiOmega
    positivity
  have hτ₀ : braginskiiTau ε₀ mᵢ e lnΛ Z n₀ T₀ ≠ 0 := by
    unfold braginskiiTau
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    positivity
  have hpow_T : TTilde * (TTilde ^ (3 / 2 : ℝ))⁻¹ = TTilde ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg hTTilde.le]
    calc
      TTilde * TTilde ^ (-(3 / 2 : ℝ)) = TTilde ^ (1 : ℝ) * TTilde ^ (-(3 / 2 : ℝ)) := by
        rw [Real.rpow_one]
      _ = TTilde ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add hTTilde 1 (-(3 / 2 : ℝ))).symm
      _ = TTilde ^ (-(1 / 2 : ℝ)) := by norm_num
  rw [zpow_neg, zpow_ofNat]
  calc
    2 * (n₀ * nTilde) * (T₀ * TTilde) /
        (mᵢ * (braginskiiOmega mᵢ e Z B₀ * BTilde) ^ 2 *
          (braginskiiTau ε₀ mᵢ e lnΛ Z n₀ T₀ * nTilde⁻¹ * TTilde ^ (3 / 2 : ℝ))) =
      (2 * n₀ * T₀ / (mᵢ * (braginskiiOmega mᵢ e Z B₀) ^ 2 * braginskiiTau ε₀ mᵢ e lnΛ Z n₀ T₀)) *
        nTilde ^ 2 * (TTilde * (TTilde ^ (3 / 2 : ℝ))⁻¹) * (BTilde ^ 2)⁻¹ := by
          field_simp [hm.ne', hω₀, hτ₀, hnTilde.ne', hTTilde.ne', hBTilde.ne']
    _ = (2 * n₀ * T₀ / (mᵢ * (braginskiiOmega mᵢ e Z B₀) ^ 2 * braginskiiTau ε₀ mᵢ e lnΛ Z n₀ T₀)) *
          nTilde ^ 2 * TTilde ^ (-(1 / 2 : ℝ)) * (BTilde ^ 2)⁻¹ := by
          rw [hpow_T]

end BraginskiiNonDim

end Papers.arxiv_2412_12396
